# Quantum algorithms and query complexity

[简体中文](README.zh.md) · [Plan #1](https://github.com/quantum-atlas-ai/QatlibQuantumAlgorithms/issues/1) · [Ledger #3](https://github.com/quantum-atlas-ai/QatlibQuantumAlgorithms/issues/3) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

This library covers amplitude amplification, quantum queries and access models. The [paper index](metadata/papers.json) contains 2 records. Check each record for proved scope and remaining obligations.

We formalize original research papers. Reviews, surveys, tutorials, lecture notes and textbooks help locate primary sources. They remain available for citation and do not count as new formalization targets.

Build this domain library independently. Qatlib provides common definitions, algorithm interfaces and Zoo papers. Domain-specific results and their evidence live here. Consult Metadata for references without installing other domain repositories. [Optional certificates](https://github.com/quantum-atlas-ai/qatlib-certificates) are available separately.

The [version lock](workflow/baseline.json) pairs Qatlib v2026.12.10 with Metadata v2026.12.10 (schema v4).

## Using a result

Install [elan](https://github.com/leanprover/elan) and work in the repository root. Use the pinned [Lean toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json). The only direct package dependency is [Qatlib](https://github.com/quantum-atlas-ai/qatlib).

```sh
python3 -B scripts/check.py plan --target QatlibQuantumAlgorithms.Concepts.StateReflection.RankOne
python3 -B scripts/check.py cache --target QatlibQuantumAlgorithms.Concepts.StateReflection.RankOne
lake build +QatlibQuantumAlgorithms.Concepts.StateReflection.RankOne
```

```lean
import QatlibQuantumAlgorithms.Concepts.StateReflection.RankOne
```

[Consumer example](verification/DomainConsumer.lean) · For a normalized qubit, applying the reflection defined by its rank-one projector twice gives the identity.

## Pinned papers

The [source roster](workflow/batch-roster.json) records the selected editions. From the repository root, use Python 3.11 or later to list and download the same selection. The downloader verifies SHA-256 digests.

```sh
python3 -m venv ../QatlibQuantumAlgorithms-paper-tools
. ../QatlibQuantumAlgorithms-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --check
python -B scripts/fetch_papers.py --list --batch 1
python -B scripts/fetch_papers.py --download ../QatlibQuantumAlgorithms-papers --batch 1
```

## Full verification

The first build also prepares locked upstream dependencies. For library-wide verification, use the commands below. The full set of checks is in [GitHub Actions](.github/workflows/verify.yml).

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
lake --no-build lean verification/DomainConsumer.lean
```

[Upstream pins](workflow/baseline.json) · [Metadata v4](metadata/manifest.json) · [Qatlib](https://github.com/quantum-atlas-ai/qatlib)
