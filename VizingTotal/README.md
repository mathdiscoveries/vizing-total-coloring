# `VizingTotal` library

This is a pure-kernel Lean 4 (`v4.35.0` + Mathlib) formalization of partial results on total coloring: Möbius ladders, prisms, dense bipartite graphs, small regular graphs and separating families. The root module is `VizingTotal.lean`, which imports every proved module. The companion write-up and verification archive are at https://mathdiscoveries.org/results/vizing-total-coloring.

AI systems generated the formalization and checked it with the Lean 4 kernel. No human mathematician has yet refereed the proof.

## Checking

From `lean/`:

```sh
lake build VizingTotal Challenge Solution VizingTotal.Verify VizingTotal.Sanity
```

- `VizingTotal/Verify.lean` and `VizingTotal/VerifyDraft2.lean` run `#print axioms` on the same 427 explicitly listed declarations (public theorems and lemmas; the library's definitions and structures are not queried separately).
- The axiom output in `VizingTotal/receipt.json` uses only `propext`, `Classical.choice` and `Quot.sound`. No proof uses `sorry`, `native_decide`, custom axioms, `opaque`, `unsafe`, `implemented_by` or `extern`.
- `VizingTotal/Sanity.lean` gives concrete hypothesis-satisfiability witnesses for the compared theorems that have hypotheses, and small positive and negative tests for each definition in `Challenge.lean`.

## Modules

| Module | Content |
| --- | --- |
| `Basic` | Total graph `TotalGraph G` on `TotalElem G := V ⊕ G.edgeSet`; total independent sets, `alphaTotal`, `omegaTotal`; proper total colorings, `IsType1`/`IsType2`; conformability; rational fractional total colorings and weak LP duality; complete bipartite graphs, crown graphs and complete graphs. |
| `MobiusFrobenius` | Cubic Möbius ladders `MobiusLadder k` (`k ≥ 2`): the rung-state chiral potential, the total independence number `⌊(4k − 1)/3⌋`, the fractional total chromatic number (equal to 4 except at `k ∈ {2, 3, 5, 6, 9}`, each of which has an explicit primal-dual witness), and Type 2 for every `k ≥ 2`. |
| `IndependentSeedBarrier` | Independent-seed peel certificates and their equivalence with strict `f`-degeneracy; obstructions from odd cycles and triangles at maximum degree. |
| `DeltaSeparation` | `K_{Δ−1,Δ}` monochromatic forcing; the connected triangle-free `Δ`-regular family `GDeltaStar Δ` (`Δ ≥ 3`), which is Type 1 but neither equitably nor list total colorable with `Δ + 1` colors. |
| `AuxiliaryKempe` | The auxiliary class, Kempe flips and a 5-vertex Kempe-distance-2 witness; the witnesses `M_8` and `L_10`; zero rounding gap for the six regular graphs on 7 vertices. |
| `Prisms` | Prisms `C_n × K_2`. |
| `FanPeel` | The fan lemma for partial edge colorings, and fan peeling. |
| `EquitableGDelta`, `GalvinHDelta` | Equitable total coloring of `G*_Δ`; list total coloring of `H*_Δ` and `H_4^(4)`. |
| `BipartiteTwoFactor` | `K_{n,n}` minus a 2-factor. |
| `SmallRegularRounding`, `SmallCensus` | Regular graphs on at most 7 vertices, and the census of small graphs. |
| `PaperDraft1`, `PaperDraft2` | Paper-level statements assembled from the modules above. |
