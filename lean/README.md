# Lean reproduction

The exact dependency closure comprises **148 Lean modules**, all compiled and replayed with the stock LeanChecker: 98 structural modules, four dependency-minimizing adapters, and 46 reused graph modules. There are 728 explicit axiom reports, all standard. Module source bytes match the validated snapshot.

The package uses only Lean 4.36.0 and Mathlib v4.36.0 with the pinned standard companion dependencies. The source paths, hashes, direct imports, dependency DAG, and public-source provenance of reused published modules are in `MANIFEST.json`. The six import-only changes used to minimize dependency closure, with both original and final source hashes, are in `STRUCTURAL-SNAPSHOT-MANIFEST.json`. All six changed files and the four adapters passed the final verification.

## Reproduction

Linux x86-64, Python 3, git, curl, tar/zstd, flock, timeout and standard shell tools; network for fetching pinned public dependencies.

```sh
sha256sum -c SOURCE-SHA256.txt
bash verify.sh full
```

The full mode obtains the pinned Lean and Mathlib releases, fetches the required official library caches and creates a fresh proof-build output. Set `QW_JOBS=2` or higher if sufficient RAM is available (default is 1). No precompiled project proof objects are included, reused or needed in a fresh run. The Mathlib cache is reused, not independently rebuilt or replayed in full.

For an already installed pinned Lean and Mathlib/companion object cache:

```sh
export PATH=/path/to/lean-4.36.0-linux/bin:$PATH
export LEAN_PATH=/path/to/mathlib/.lake/build/lib/lean:/path/to/companions
bash verify.sh local /tmp/new-clean-output
```

List each actual companion build/lib/lean directory in LEAN_PATH, not a directory of directories. The output path must not already exist. No old project proof objects may be on LEAN_PATH. The independent compilation/replay records are kept in the output. For the published evidence of the completed staged clean run, see the acceptance directory shipped alongside the source package.

## Pins and provenance

Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Earlier publicly published graph/character/physical law proof modules are attributed to the source release in the manifest. The four adapters prove or extract unchanged earlier generic mathematical interfaces for narrower dependencies, and are not separately claimed research contributions.

Lean and Mathlib license texts are under `third_party/`. This package contains no compiled proof objects.
