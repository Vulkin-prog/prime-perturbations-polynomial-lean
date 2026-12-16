# Prime perturbations of polynomial observations: instability and incidence criteria

Lean 4 project for Brice Pouly’s [paper on Zenodo](https://doi.org/10.5281/zenodo.23018445). The target is a single Palomar record covering this paper.

**Strengthening of Lemma 2.1.** The exact finite identity and the transfer of ordinary convergence to logarithmic convergence hold for sequences in an arbitrary real normed space. Boundedness of the original sequence can be dropped. The [mathematical notes](docs/findings.md) specify the result and the remaining work. The [Lean file](PrimePerturbations.lean) uses [Lean 4.37.0](lean-toolchain) with [Mathlib at the stable release](lake-manifest.json).

## Checking the library

On a fresh checkout with Elan and Python 3.11 or newer, run

```sh
lake exe cache get
lake build
python3 scripts/axioms.py --check
```

The [axiom inventory](docs/axioms.json) reports the dependencies of 15 named declarations. The [validation record](docs/validation.json) includes the source digests. This is a partial formalization. It has no registry decision.

The [concordance](docs/concordance.md) and [source manifest](docs/source.json) identify the edition. Use `python3 scripts/check_sources.py` to verify the [indexed passages](docs/statements.json) against the original files.

Software is licensed under [Apache-2.0](LICENSE). The paper and its headings retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). OpenAI Codex (GPT-6) prepared the index, Lean code and project files at the author’s request.
