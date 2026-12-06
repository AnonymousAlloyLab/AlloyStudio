"""Historical and model-based cold start, independent of live learner outcomes."""
from concurrent.futures import ThreadPoolExecutor
import io
import json
from pathlib import Path
import tempfile
import threading
import unittest
from unittest.mock import Mock, patch

import ai_provider
import difficulty_seeds as seeds
from exercise_store import content_version
from scripts import seed_exercise_difficulty as command

ROOT = Path(__file__).resolve().parents[1]


class DifficultySeedTests(unittest.TestCase):
    def setUp(self):
        scratch = ROOT / 'build/difficulty-tests'
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix='seeds-', dir=scratch)
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        (self.root / 'exercises').mkdir()
        self.record = dict(id='new-inv1', group='new', title='Membership', predicate='inv1',
                           description='Does the relation reach every node?', environmentBefore='sig A {}',
                           environmentAfter='', predicateHeader='pred inv1 ', starter='',
                           oracleBody='PRIVATE_ORACLE_SENTINEL', originalSource='PRIVATE_MODULE_SENTINEL')
        self.key = (self.record['id'], content_version(self.record))

    def test_every_bundled_exercise_is_version_bound_to_the_entire_corrected_corpus(self):
        catalogue = json.loads((ROOT / 'exercises/catalogue.json').read_text(encoding='utf-8'))['exercises']
        data = json.loads((ROOT / 'exercises' / seeds.HISTORY_FILE).read_text(encoding='utf-8'))
        actual = dict(seeds.read_seed_row(row, 'alloy4fun') for row in data['exercises'])
        self.assertEqual(len(actual), 181)
        self.assertEqual(set(actual), {(r['id'], content_version(r)) for r in catalogue})
        self.assertEqual(sum(s['attempts'] for s in actual.values()), 66_080)
        self.assertEqual(sum(s['correct'] for s in actual.values()), 23_692)
        self.assertEqual(data['cohort']['includedTeacherIdentical'], 4482)
        self.assertEqual(data['cohort']['correctedLabels'], 2)
        by_id = {k[0]: s for k, s in actual.items()}
        self.assertEqual(by_id['classroom_fol-inv2'], dict(source='alloy4fun', attempts=161, correct=157, rating=998))
        self.assertEqual(by_id['coursesOld-inv7'], dict(source='alloy4fun', attempts=763, correct=5, rating=2253))

    def test_smoothing_anchors_increasing_difficulty(self):
        self.assertEqual(seeds.historical_rating(0, 0), 1500)
        self.assertEqual(seeds.historical_rating(10, 20), 1500)
        self.assertLess(seeds.historical_rating(1, 1), 1500)
        self.assertGreater(seeds.historical_rating(0, 1), 1500)
        self.assertEqual(seeds.historical_rating(0, 999_999), 2400)
        self.assertEqual(seeds.historical_rating(999_999, 999_999), 600)

    def test_judge_only_sees_public_metadata_and_validates_provider_result(self):
        profile = ai_provider.Profile(protocol='openai', model='test-judge',
                                      endpoint='https://api.openai.com/v1/responses', key='test-only', effort='low')
        raw = {'status': 'completed', 'output': [
            {'id': 'rs_test', 'type': 'reasoning', 'summary': [
                {'type': 'summary_text', 'text': 'Considered an alternative estimate of 1200.'}]},
            {'id': 'msg_test', 'type': 'message', 'role': 'assistant', 'status': 'completed',
             'content': [{'type': 'output_text', 'text': '{"rating":1740}', 'annotations': []}]}]}
        with patch.dict('os.environ', {'OPENAI_DISABLED': '0', 'ALLOY_AI_DISABLED': '0'}), \
                patch.object(ai_provider, 'select_profile', return_value=profile), \
                patch.object(command, 'urlopen', return_value=io.BytesIO(json.dumps(raw).encode())) as network:
            self.assertEqual(command.seed_with_ai(self.root, self.record), ('ai', 1740))
        sent = json.loads(network.call_args.args[0].data)
        self.assertEqual(json.loads(sent['input']), {k: self.record[v] for k, v in
                         [('title', 'title'), ('question', 'description'), ('predicateHeader', 'predicateHeader')]})
        self.assertNotIn('PRIVATE_', json.dumps(sent))
        self.assertFalse(sent['store'])
        self.assertEqual(seeds.load_seeds(self.root)[self.key], dict(source='ai', attempts=0, correct=0, rating=1740))
        never = Mock(side_effect=AssertionError)
        self.assertEqual(command.seed_with_ai(self.root, self.record, never), ('ai', 1740))
        never.assert_not_called()
        edited = dict(self.record, description='A substantially different question')
        self.assertNotIn((edited['id'], content_version(edited)), seeds.load_seeds(self.root))

    def test_existing_history_wins_and_never_calls_judge(self):
        row = dict(id=self.key[0], contentVersion=self.key[1], attempts=12, correct=6, rating=1500)
        path = self.root / 'exercises' / seeds.HISTORY_FILE
        command.seed_with_ai(self.root, self.record, lambda _: {'rating': 1800})
        path.write_text(json.dumps({'schemaVersion': 1, 'exercises': [row]}), encoding='utf-8')
        self.assertEqual(command.seed_with_ai(self.root, self.record, Mock(side_effect=AssertionError)),
                         ('alloy4fun', 1500))

    def test_live_evidence_takes_precedence_over_late_ai_estimate(self):
        live = command.DifficultyStore(self.root)
        current = live.record(self.record, 'a' * 32, False)
        judge = Mock(side_effect=AssertionError)
        self.assertEqual(command.seed_with_ai(self.root, self.record, judge), ('live', current['rating']))
        judge.assert_not_called()
        self.assertFalse((self.root / 'exercises' / seeds.AI_DIRECTORY).exists())

    def test_observation_during_judge_call_wins(self):
        def judge(record):
            command.DifficultyStore(self.root).record(record, 'a' * 32, True)
            return {'rating': 1700}
        self.assertEqual(command.seed_with_ai(self.root, self.record, judge), ('live', 1484))
        current = command.DifficultyStore(self.root).get_many([self.record])[self.record['id']]
        self.assertEqual((current['rating'], current['ratedAttempts'], current['source']), (1484, 1, 'default'))

    def test_losing_judge_reads_live_observation_after_competing_publication(self):
        live = command.DifficultyStore(self.root)
        def late_response(record):
            # Model a second judge publishing first, then a learner solving
            # before the slower provider returns its original proposal.
            self.assertEqual(command.seed_with_ai(self.root, record, lambda _: {'rating': 1500}),
                             ('ai', 1500))
            self.assertEqual(live.record(record, 'b' * 32, True)['rating'], 1484)
            return {'rating': 1900}
        self.assertEqual(command.seed_with_ai(self.root, self.record, late_response), ('live', 1484))
        self.assertEqual(seeds.load_seeds(self.root)[self.key]['rating'], 1500)
        self.assertEqual(live.get_many([self.record])[self.record['id']]['ratedAttempts'], 1)

    def test_invalid_missing_or_disabled_judge_leaves_no_prior(self):
        for value in [None, {'rating': True}, {'rating': 2401}, {'rating': 1400.5}, {'rating': 900, 'answer': 'text'}]:
            with self.subTest(value=value), self.assertRaises(ValueError):
                command.seed_with_ai(self.root, self.record, lambda _, v=value: v)
        with patch.dict('os.environ', {'ALLOY_AI_DISABLED': '1'}), \
                patch.object(command, 'urlopen', side_effect=AssertionError), self.assertRaises(ValueError):
            command.seed_with_ai(self.root, self.record)
        self.assertEqual(seeds.load_seeds(self.root), {})
        self.assertFalse((self.root / 'exercises' / seeds.AI_DIRECTORY).exists())

    def test_concurrent_ai_seeds_install_only_one_initial_estimate(self):
        barrier = threading.Barrier(2)
        def call(rating):
            def judge(_):
                barrier.wait(timeout=5)
                return {'rating': rating}
            return command.seed_with_ai(self.root, self.record, judge)
        with ThreadPoolExecutor(2) as workers:
            first, second = workers.map(call, [1600, 1900])
        self.assertEqual(first, second)
        self.assertIn(first, [('ai', 1600), ('ai', 1900)])
        self.assertEqual(len(list((self.root / 'exercises' / seeds.AI_DIRECTORY).iterdir())), 1)
