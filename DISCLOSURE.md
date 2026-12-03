# AI-Assistance & Authorship Disclosure

**Principal Researcher & Author:** Nawaf Mujtaba (`Epiqplayz`)  
**Date:** December 2, 2026

## Methodology & Transparency
This repository is the product of an AI-assisted mathematical research program directed, curated, and audited by Nawaf Mujtaba. Multiple AI reasoning models were used to explore proof strategies, draft C++/Python exact-arithmetic engines, construct rational Farkas dual certificates, and draft Lean 4 formalizations.

## Verification Standard
No AI-generated assertion was accepted on trust or majority vote:
- Every theorem labelled **`PROVED`** has a complete, human-auditable proof in `paper/erdos1052_unitary_perfect_nawaf.tex` and `docs/THEOREMS_AND_PROOFS.md`.
- Every result labelled **`COMPUTATIONALLY CERTIFIED`** relies on exact integer/rational arithmetic (zero floating-point decisions in certificates), with standalone verification scripts in `code/` and reproducible artifacts in `certificates/`.
- Every Lean 4 file in `lean4/` was statically audited for `0 sorry`, `0 admit`, and `0 custom axioms`, and exact compilation status is documented honestly in `lean4/LEAN4_STATUS.md`.
- Erroneous external preprint claims (`arXiv:2605.20475v2`) and refuted exploratory AI claims have been stripped from the main results and explicitly documented in `docs/COUNTEREXAMPLES_AND_REFUTATIONS.md`.
