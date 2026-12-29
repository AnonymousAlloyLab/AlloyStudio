# Run AlloyStudio on Linux or macOS

Install Git, Bash, Python 3.10 or newer, and a JDK 17 or newer with both `java` and `javac`. The checkout includes the eight Java dependency JARs, the exercise database, and the historical difficulty ratings. The local server uses the Python standard library.

```sh
git clone https://github.com/AnonymousAlloyLab/AlloyStudio.git
cd AlloyStudio
./scripts/run.sh
```

Open [the local workbench](http://127.0.0.1:8080). The launcher validates the database and dependencies, compiles the engine, and runs its self-tests before serving requests. Use Ctrl+C to stop the server and its workers. To prepare and test the checkout separately, run `./scripts/setup.sh`.

## Select a Python or Java installation

Set `ALLOY_PYTHON` to the Python executable and `JAVA_HOME` to the JDK directory containing `bin`. The launcher checks an explicit `--java-home` or `--java` first, then `JAVA_HOME`, macOS `java_home`, and the JDK containing `javac` on `PATH`. The compiler and runtime must have the same major version. On macOS, choose the JDK for your processor. [Python on macOS](https://docs.python.org/3/using/mac.html) · [JDK on macOS](https://docs.oracle.com/en/java/javase/17/install/installation-jdk-macos.html) · [JDK on Linux](https://docs.oracle.com/en/java/javase/17/install/installation-jdk-linux-platforms.html)

```sh
export ALLOY_PYTHON="/absolute/path/to/python3"
export JAVA_HOME="/absolute/path/to/jdk"
```

## Configure the local server

| Need | Command |
| --- | --- |
| Use a free port when 8080 is occupied | `./scripts/run.sh --port 8081` |
| Run on a small machine | `./scripts/run.sh` uses the constrained profile by default |
| Use two persistent feedback workers | `./scripts/run.sh --resource-profile standard` |
| Compare with a fresh JVM per request | `./scripts/run.sh --engine-mode oneshot` |
| Give health checks a separate loopback listener | `./scripts/run.sh --control-port 8081`, then `curl http://127.0.0.1:8081/api/health` |

The constrained profile uses one persistent feedback worker and one behavioral worker. Worker startup has its own time allowance. Once ready, a feedback worker has 12 seconds by default and behavioral analysis has at least 30 seconds. For other server flags run `./scripts/run.sh --help`. [Runtime profiles and limits](constrained-runtime-spec.md)

On a small server, each of the two workers can use up to 256 MiB of Java heap. Allow additional memory for Python, native JVM allocations, caches and any simultaneous administrator validation. Measure the whole service under overlapping feedback and behavioral requests before increasing the worker count.

AI guidance is optional. Configure a provider once in the private deployment configuration to enable guidance and tutor chat. [AI provider setup](ai-providers.md)

## Keep or restore exercise data

The active library is `exercises/exercises.sqlite3`. The bundled copy contains 181 exercises and 7,731 references, including the oracles. Administrative changes go into this database. Back up the deployment with the server and writers stopped, including the live difficulty ledger and private AI estimates if present. [Managing exercises](private-exercises.md) · [Difficulty data](exercise-difficulty.md)

- **Restore a customized installation** from its verified backup. An unreadable existing SQLite database causes setup to stop so the operator can recover it.
- **Restore the original bundled library** only if you intend to replace it. After backing up local changes, run `git restore --source=HEAD -- exercises/exercises.sqlite3` and then `./scripts/setup.sh`.
- **Import into an empty exercise-data directory** with `./scripts/setup.sh --source-root "/path/to/ACGN"` or `./scripts/setup.sh --from-bundle "/path/to/deployment.zip"`. The archive importer validates the database or legacy matching JSON pair against its manifest. When `catalogue.json` and `correct-pools.json` are already present and the database is absent, setup migrates that pair first. A partial pair must be restored together from the same backup or revision.

## Build for deployment or development

Use `./scripts/build.sh` to produce a timestamped private IIS package and checksum in `build/iis/`. Node is used for frontend validation in the developer build. Local setup and practice require neither Node nor an IIS installation. [IIS deployment](../deploy/iis/README.md) · [Developer checks and CI](ci-cd.md)
