# Partial Results on Total Coloring: Möbius Ladders, Prisms, Dense Bipartite Graphs, and Separating Families

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 11 of 11 main theorems (100%)**, **all 9 of 9 abstract claims (100%)**, and **29 of 30 total preprint claims** (`86` compared theorems: `Challenge.lean` states them with intentional `sorry` placeholders, as the Palomar Comparator interface requires, `Solution.lean` proves them, and Comparator checks `Solution.lean` against `Challenge.lean` when the package is replayed after submission; `VizingTotal/Verify.lean` runs `#print axioms` on `427` explicitly listed declarations, which are public theorems and lemmas separate from the library's definitions and structures: zero `sorry` and zero `native_decide` in `Solution.lean` and the audited library declarations, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/vizing-total-coloring
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

> **Metric transparency note:** Of the `86` entries in `comparator.json`, **29** are substantive compared mathematical theorems and **57** are structure/definition-field proof obligations required by `Challenge.lean` definitions (e.g., symmetry, looplessness, or equivalence inverse fields).

## Highlights

- **Möbius ladders & prisms (`paper_mobius`, `paper_prism`):** Exact total matching size, fractional total chromatic number, and Type 1/2 classification for all $M_{2k}$ ($k \ge 2$) and all prisms $Y_n = C_n \times K_2$ ($n \ge 3$).
- **Dense bipartite graphs (`paper_twofactor`, `paper_c2n`, `paper_c4split_of_iso`):** Type 2 classification for $K_{n,n}$ minus any $C_4$-free 2-factor and exact $\chi_f''(K_{n,n} - C) = n^2/(n+1)$ for Hamiltonian cycles ($n \ge 4$).
- **Least regular rounding gap (`paper_nstar`, `paper_census_full`, `paper_small_regular`):** Every regular graph on at most 7 vertices satisfies $\chi''(G) = \lceil \chi_f''(G) \rceil$, and $M_8$ is the unique connected cubic Type-2 graph on 8 vertices; full 207-graph / 142-connected census on orders $2 \dots 6$.
- **Peel certificates & Kempe distance (`paper_peel`, `paper_fanpeel_full`, `kempe_dist_eq_two_counterexample`, `vizing_fan_lemma`, `paper_forestpeel`):** Exact characterization of independent-seed peel certificates, auxiliary $|M|=1$ rainbow fan peeling, and a concrete Kempe-distance-2 counterexample.
- **Separating families (`paper_gDeltaStar`, `paper_gDeltaStar_equitable`, `paper_hDeltaStar`, `paper_hFourFour`):** Connected triangle-free $\Delta$-regular Type-1 graphs $G_\Delta^*$ with $\chi_e'' = \Delta + 2$ and $\chi_\ell'' \ge \Delta + 2$, and bipartite $\Delta$-regular $H_\Delta^*$ with $\chi_\ell'' = \Delta + 2$ for $\Delta \ge 5$.

## Verification

```sh
lake build Challenge Solution
```

The Total Coloring Conjecture remains open. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Le Chen and Songling Shan**, *"total-coloring-lean: Lean 4 formalization of peel certificates and auxiliary classes for total coloring"* (`https://doi.org/10.5281/zenodo.23452514`) — Prior Lean 4 formulation of independent-seed peel certificates and auxiliary classes built upon in this formalization.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
