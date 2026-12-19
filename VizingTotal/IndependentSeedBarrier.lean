/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import VizingTotal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic
import VizingTotal.MobiusFrobenius

/-!
# Theorem 2.2: Exact $f$-Degeneracy Equivalence & Core Bipartiteness Obstruction (`VizingTotal.IndependentSeedBarrier`)

Faithfully formalizes Chen & Shan's `IndependentSeedPeelCertificate`
(`chenle02/total-coloring-lean`, `TotalColoring/IndependentSeed.lean`, Zenodo `23452514`, Oct 2026)
and proves the $f$-degeneracy equivalence and max-degree core bipartiteness obstruction:

- **Theorem 2.2(a) (`independentSeedPeel_iff_strictFDegenerate`)**: For fixed independent seed
  $A \subseteq V$, an `IndependentSeedPeelCertificate G A q` exists iff $G - A$ is strictly
  $f$-degenerate for $f(v) = q - d_G(v)$.
- **Theorem 2.2(b) (`independentSeedPeel_core_bipartite`)**: At TCC target $q = \Delta(G) + 1$,
  existence of `IndependentSeedPeelCertificate G A (G.maxDegree + 1)` forces $V_\Delta \setminus A$
  to be independent, hence forces the max-degree induced subgraph $G[V_\Delta]$ to be bipartite
  ($\chi(G[V_\Delta]) \le 2$).
- **Immediate obstructions (`no_independentSeedPeel_of_maxDeg_triangle`,
  `no_independentSeedPeel_of_maxDeg_odd_cycle`)**: No graph with a max-degree triangle or
  max-degree odd cycle admits a certificate at $q = \Delta + 1$.
- **Exact regular characterization (`regular_independentSeedPeel_iff_bipartite`,
  `connected_regular_bipartite_seeds_unique`)**: An $r$-regular graph ($r \ge 1$) admits a
  certificate at $q = r + 1$ iff $G$ is bipartite; when connected, the feasible seeds are
  precisely the two bipartition sides $X$ and $Y$.
- **Infinite obstructed regular families (`oddCycle_no_independentSeedPeel`,
  `completeGraph_no_independentSeedPeel`)**.
-/

@[expose] public section

namespace VizingTotal

open Finset

section Theorem22

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Chen–Shan's `IndependentSeedPeelCertificate G A q`: an independent seed set $A \subseteq V$
together with a linear peel ordering $(u_1, \dots, u_t)$ of $V \setminus A$ satisfying strict
forward-degree bound $|N_G(u_i) \cap \{u_{i+1}, \dots, u_t\}| < q - d_G(u_i)$. -/
structure IndependentSeedPeelCertificate (A : Finset V) (q : ℕ) where
  seed_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v
  order : List V
  nodup : order.Nodup
  covers_compl : ∀ v : V, v ∈ order ↔ v ∉ A
  peel_bound : ∀ i : Fin order.length,
    (Finset.univ.filter (fun j : Fin order.length =>
      i.val < j.val ∧ G.Adj (order.get i) (order.get j))).card <
      q - G.degree (order.get i)

/-- Strict $f$-degeneracy of the induced subgraph $G[U]$: every nonempty subset $F \subseteq U$
contains a vertex $v \in F$ with $d_{G[F]}(v) < f(v)$. -/
def IsStrictFDegenerate (U : Finset V) (f : V → ℕ) : Prop :=
  ∀ F : Finset V, F ⊆ U → F.Nonempty → ∃ v ∈ F, (F.filter (G.Adj v)).card < f v

omit [Fintype V] [DecidableEq V] in
theorem strictFDegenerate_pos {U : Finset V} {f : V → ℕ}
    (hdeg : IsStrictFDegenerate G U f) {v : V} (hv : v ∈ U) : 0 < f v := by
  obtain ⟨w, hw, hlt⟩ := hdeg {v} (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  rw [Finset.mem_singleton.mp hw] at hlt
  omega

-- Helper for Theorem 2.2(a) backward direction: greedy peeling by strong induction on `|U|`.
omit [Fintype V] in
private theorem exists_peel_order_of_strictFDegenerate (f : V → ℕ) :
    ∀ (n : ℕ) (U : Finset V), U.card = n → IsStrictFDegenerate G U f →
      ∃ L : List V, L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ U) ∧
        ∀ i : Fin L.length,
          (Finset.univ.filter (fun j : Fin L.length =>
            i.val < j.val ∧ G.Adj (L.get i) (L.get j))).card < f (L.get i) := by
  intro n
  induction n with
  | zero =>
    intro U hcard _
    have hU : U = ∅ := Finset.card_eq_zero.mp hcard
    subst hU
    refine ⟨[], List.nodup_nil, by simp, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro U hcard hdeg
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huU, hult⟩ := hdeg U (Finset.Subset.refl U) hne
    have hU'card : (U.erase u).card = m := by
      rw [Finset.card_erase_of_mem huU, hcard]; omega
    have hU'deg : IsStrictFDegenerate G (U.erase u) f := by
      intro F hF hFne
      exact hdeg F (Finset.Subset.trans hF (Finset.erase_subset u U)) hFne
    obtain ⟨L, hLnodup, hLmem, hLbound⟩ := ih (U.erase u) hU'card hU'deg
    have huL : u ∉ L := by
      intro h; have := (hLmem u).mp h; exact (Finset.mem_erase.mp this).1 rfl
    refine ⟨u :: L, List.nodup_cons.mpr ⟨huL, hLnodup⟩, ?_, ?_⟩
    · intro v
      rw [List.mem_cons, hLmem, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hvU⟩) <;> assumption
      · intro hvU
        by_cases hvu : v = u
        · exact Or.inl hvu
        · exact Or.inr ⟨hvu, hvU⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        change (Finset.univ.filter (fun j : Fin (u :: L).length =>
          0 < j.val ∧ G.Adj u ((u :: L).get j))).card < f u
        have hbij : (Finset.univ.filter (fun j : Fin (u :: L).length =>
            0 < j.val ∧ G.Adj u ((u :: L).get j))).card = (U.filter (G.Adj u)).card := by
          refine Finset.card_bij (fun j _ => (u :: L).get j) ?_ ?_ ?_
          · intro j hj
            have ⟨hjpos, hadj⟩ := (Finset.mem_filter.mp hj).2
            have hmem : (u :: L).get j ∈ u :: L := List.get_mem _ _
            rw [Finset.mem_filter]
            refine ⟨?_, hadj⟩
            rcases List.mem_cons.mp hmem with h1 | h2
            · exact h1.symm ▸ huU
            · exact (Finset.mem_erase.mp ((hLmem _).mp h2)).2
          · intro j₁ _ j₂ _ heq
            exact (List.Nodup.get_inj_iff (List.nodup_cons.mpr ⟨huL, hLnodup⟩)).mp heq
          · intro w hw
            rw [Finset.mem_filter] at hw
            have hwu : w ≠ u := (G.ne_of_adj hw.2).symm
            have hwL : w ∈ L := (hLmem w).mpr (Finset.mem_erase.mpr ⟨hwu, hw.1⟩)
            obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hwL
            refine ⟨k.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
            · simp
            · exact hw.2
        rw [hbij]
        exact hult
      | succ k =>
        change (Finset.univ.filter (fun j : Fin (u :: L).length =>
          k.succ.val < j.val ∧ G.Adj (L.get k) ((u :: L).get j))).card < f (L.get k)
        have hbij : (Finset.univ.filter (fun j : Fin (u :: L).length =>
            k.succ.val < j.val ∧ G.Adj (L.get k) ((u :: L).get j))).card =
            (Finset.univ.filter (fun j : Fin L.length =>
              k.val < j.val ∧ G.Adj (L.get k) (L.get j))).card := by
          refine Finset.card_bij (fun j hj =>
            ⟨j.val - 1, by
              have hlt := (Finset.mem_filter.mp hj).2.1
              have hjlt := j.isLt
              simp only [List.length_cons] at hjlt
              omega⟩) ?_ ?_ ?_
          · intro j hj
            have ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hj).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · simp only [Fin.val_succ] at hlt; dsimp only; omega
            · cases j using Fin.cases with
              | zero => simp at hlt
              | succ j' => simpa using hadj
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 := (Finset.mem_filter.mp hj₁).2.1
            have h2 := (Finset.mem_filter.mp hj₂).2.1
            have hv := congrArg Fin.val heq
            dsimp only at hv
            apply Fin.ext; omega
          · intro j' hj'
            have ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hj').2
            refine ⟨j'.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · simpa using hlt
            · simpa using hadj
            · apply Fin.ext; simp
        rw [hbij]
        exact hLbound k

/-- **Theorem 2.2(a)**: For fixed independent $A \subseteq V$, `IndependentSeedPeelCertificate G A q`
exists if and only if $G - A$ is strictly $f$-degenerate with $f(v) = q - d_G(v)$. -/
theorem independentSeedPeel_iff_strictFDegenerate {A : Finset V}
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (q : ℕ) :
    Nonempty (IndependentSeedPeelCertificate G A q) ↔
      IsStrictFDegenerate G Aᶜ (fun v => q - G.degree v) := by
  constructor
  · rintro ⟨cert⟩ F hFU hFne
    -- Pick the element of F with minimum index in cert.order
    have hidx : ∀ v ∈ F, ∃ i : Fin cert.order.length, cert.order.get i = v := by
      intro v hv
      have hv_notA : v ∉ A := Finset.mem_compl.mp (hFU hv)
      exact List.mem_iff_get.mp ((cert.covers_compl v).mpr hv_notA)
    let idxs : Finset (Fin cert.order.length) :=
      Finset.univ.filter (fun i => cert.order.get i ∈ F)
    have hidxs_ne : idxs.Nonempty := by
      obtain ⟨v, hv⟩ := hFne
      obtain ⟨i, hi⟩ := hidx v hv
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm ▸ hv⟩⟩
    obtain ⟨iStar, hiStar, hmin⟩ := Finset.exists_min_image idxs Fin.val hidxs_ne
    have hvStar : cert.order.get iStar ∈ F := (Finset.mem_filter.mp hiStar).2
    refine ⟨cert.order.get iStar, hvStar, ?_⟩
    have hle : (F.filter (G.Adj (cert.order.get iStar))).card ≤
        (Finset.univ.filter (fun j : Fin cert.order.length =>
          iStar.val < j.val ∧ G.Adj (cert.order.get iStar) (cert.order.get j))).card := by
      refine Finset.card_le_card_of_injOn
        (fun w => if hw : w ∈ F then (hidx w hw).choose else iStar) ?_ ?_
      · intro w hw
        have ⟨hwF, hadj⟩ := Finset.mem_filter.mp hw
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hwF, ↓reduceDIte]
        set j := (hidx w hwF).choose
        have hj_eq : cert.order.get j = w := (hidx w hwF).choose_spec
        have hj_mem : j ∈ idxs := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_eq.symm ▸ hwF⟩
        have hle_j : iStar.val ≤ j.val := hmin j hj_mem
        have hne_j : iStar ≠ j := by
          rintro rfl
          rw [hj_eq] at hadj
          exact G.loopless.irrefl w hadj
        exact ⟨Nat.lt_of_le_of_ne hle_j (fun h => hne_j (Fin.ext h)), hj_eq.symm ▸ hadj⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hw₁F := (Finset.mem_filter.mp hw₁).1
        have hw₂F := (Finset.mem_filter.mp hw₂).1
        simp only [hw₁F, hw₂F, ↓reduceDIte] at heq
        have h1 := (hidx w₁ hw₁F).choose_spec
        have h2 := (hidx w₂ hw₂F).choose_spec
        rw [← h1, ← h2, heq]
    exact lt_of_le_of_lt hle (cert.peel_bound iStar)
  · intro hdeg
    obtain ⟨L, hLnodup, hLmem, hLbound⟩ :=
      exists_peel_order_of_strictFDegenerate G (fun v => q - G.degree v) Aᶜ.card Aᶜ rfl hdeg
    refine ⟨⟨hA, L, hLnodup, fun v => by simpa [Finset.mem_compl] using hLmem v, hLbound⟩⟩

/-- Maximum-degree vertex set $V_\Delta(G) = \{v \in V : d_G(v) = \Delta(G)\}$. -/
def maxDegVerts : Finset V :=
  Finset.univ.filter (fun v => G.degree v = G.maxDegree)

/-- Bipartiteness of the maximum-degree core $G[V_\Delta(G)]$ ($\chi(G[V_\Delta(G)]) \le 2$). -/
def CoreIsBipartite : Prop :=
  ∃ c : V → Fin 2, ∀ u ∈ maxDegVerts G, ∀ v ∈ maxDegVerts G, G.Adj u v → c u ≠ c v

/-- At $q = \Delta(G) + 1$, every `IndependentSeedPeelCertificate` forces $V_\Delta(G) \setminus A$
to be an independent set of $G$. -/
theorem independentSeedPeel_maxDeg_compl_indep {A : Finset V}
    (cert : IndependentSeedPeelCertificate G A (G.maxDegree + 1)) :
    ∀ u ∈ maxDegVerts G \ A, ∀ v ∈ maxDegVerts G \ A, ¬ G.Adj u v := by
  have hdeg := (independentSeedPeel_iff_strictFDegenerate G cert.seed_indep (G.maxDegree + 1)).mp
    ⟨cert⟩
  intro u hu v hv hadj
  have huM : G.degree u = G.maxDegree := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
  have hvM : G.degree v = G.maxDegree := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
  have huA : u ∉ A := (Finset.mem_sdiff.mp hu).2
  have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
  have hsub : ({u, v} : Finset V) ⊆ Aᶜ := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_compl.mpr ‹_›
  obtain ⟨x, hx, hlt⟩ := hdeg {u, v} hsub (Finset.insert_nonempty u {v})
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hxu | hxv
  · rw [hxu] at hlt
    have hvmem : v ∈ ({u, v} : Finset V).filter (G.Adj u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hadj⟩
    have h1 : 1 ≤ (({u, v} : Finset V).filter (G.Adj u)).card := Finset.card_pos.mpr ⟨v, hvmem⟩
    dsimp only at hlt
    rw [huM] at hlt
    omega
  · rw [hxv] at hlt
    have humem : u ∈ ({u, v} : Finset V).filter (G.Adj v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {v}, (G.adj_comm u v).mp hadj⟩
    have h1 : 1 ≤ (({u, v} : Finset V).filter (G.Adj v)).card := Finset.card_pos.mpr ⟨u, humem⟩
    dsimp only at hlt
    rw [hvM] at hlt
    omega

/-- **Theorem 2.2(b)**: If `G` admits an `IndependentSeedPeelCertificate G A (G.maxDegree + 1)`,
then $G[V_\Delta(G)]$ is bipartite ($\chi(G[V_\Delta(G)]) \le 2$). -/
theorem independentSeedPeel_core_bipartite {A : Finset V}
    (hcert : Nonempty (IndependentSeedPeelCertificate G A (G.maxDegree + 1))) :
    CoreIsBipartite G := by
  obtain ⟨cert⟩ := hcert
  have hcompl := independentSeedPeel_maxDeg_compl_indep G cert
  refine ⟨fun v => if v ∈ A then ⟨0, by omega⟩ else ⟨1, by omega⟩, ?_⟩
  intro u hu v hv hadj heq
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · exact cert.seed_indep u huA v hvA hadj
  · simp [huA, hvA] at heq
  · simp [huA, hvA] at heq
  · exact hcompl u (Finset.mem_sdiff.mpr ⟨hu, huA⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvA⟩) hadj

/-- Corollary 2.2(b.1a): No graph containing a triangle of maximum-degree vertices admits an
`IndependentSeedPeelCertificate` at $q = \Delta(G) + 1$. -/
theorem no_independentSeedPeel_of_maxDeg_triangle
    {u v w : V} (hu : u ∈ maxDegVerts G) (hv : v ∈ maxDegVerts G) (hw : w ∈ maxDegVerts G)
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) (A : Finset V) :
    IsEmpty (IndependentSeedPeelCertificate G A (G.maxDegree + 1)) := by
  refine ⟨fun cert => ?_⟩
  obtain ⟨c, hc⟩ := independentSeedPeel_core_bipartite G ⟨cert⟩
  have h1 := hc u hu v hv huv
  have h2 := hc v hv w hw hvw
  have h3 := hc u hu w hw huw
  have hu2 := (c u).isLt; have hv2 := (c v).isLt; have hw2 := (c w).isLt
  have h1' : (c u).val ≠ (c v).val := fun h => h1 (Fin.ext h)
  have h2' : (c v).val ≠ (c w).val := fun h => h2 (Fin.ext h)
  have h3' : (c u).val ≠ (c w).val := fun h => h3 (Fin.ext h)
  omega

/-- Corollary 2.2(b.1b): No graph whose maximum-degree subgraph contains an odd cycle admits an
`IndependentSeedPeelCertificate` at $q = \Delta(G) + 1$. -/
theorem no_independentSeedPeel_of_maxDeg_odd_cycle {m : ℕ}
    (cyc : Fin (2 * m + 1) → V)
    (hmax : ∀ i, cyc i ∈ maxDegVerts G)
    (hadj : ∀ i : Fin (2 * m + 1), G.Adj (cyc i) (cyc ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩))
    (A : Finset V) :
    IsEmpty (IndependentSeedPeelCertificate G A (G.maxDegree + 1)) := by
  refine ⟨fun cert => ?_⟩
  obtain ⟨c, hc⟩ := independentSeedPeel_core_bipartite G ⟨cert⟩
  have hstep : ∀ k : ℕ, (hk : k < 2 * m + 1) →
      (c (cyc ⟨k, hk⟩)).val = ((c (cyc ⟨0, by omega⟩)).val + k) % 2 := by
    intro k
    induction k with
    | zero =>
      intro hk; rw [add_zero, Nat.mod_eq_of_lt (c (cyc ⟨0, by omega⟩)).isLt]
    | succ j ih =>
      intro hjk
      have hj : j < 2 * m + 1 := by omega
      have hne := hc (cyc ⟨j, hj⟩) (hmax _) (cyc ⟨(j + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩)
        (hmax _) (hadj ⟨j, hj⟩)
      have hmod_eq : (j + 1) % (2 * m + 1) = j + 1 := Nat.mod_eq_of_lt hjk
      have hne' : (c (cyc ⟨j, hj⟩)).val ≠ (c (cyc ⟨j + 1, hjk⟩)).val := by
        intro h
        apply hne
        have : (⟨(j + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) = ⟨j + 1, hjk⟩ :=
          Fin.ext hmod_eq
        rw [this]
        exact Fin.ext h
      have hprev := ih hj
      have h1 := (c (cyc ⟨j + 1, hjk⟩)).isLt
      have h0 := (c (cyc ⟨0, by omega⟩)).isLt
      omega
  have hlast := hstep (2 * m) (by omega)
  have hwrap := hc (cyc ⟨2 * m, by omega⟩) (hmax _)
    (cyc ⟨(2 * m + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩) (hmax _) (hadj ⟨2 * m, by omega⟩)
  have hzero : (⟨(2 * m + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) =
      ⟨0, by omega⟩ := Fin.ext (Nat.mod_self _)
  rw [hzero] at hwrap
  have hwrap' : (c (cyc ⟨2 * m, by omega⟩)).val ≠ (c (cyc ⟨0, by omega⟩)).val :=
    fun h => hwrap (Fin.ext h)
  have h0 := (c (cyc ⟨0, by omega⟩)).isLt
  omega

/-- **Theorem 2.2(b.2)**: An $r$-regular graph ($r \ge 1$) admits an `IndependentSeedPeelCertificate`
at $q = r + 1$ if and only if $G$ is bipartite. -/
theorem regular_independentSeedPeel_iff_bipartite [Nonempty V] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) :
    (∃ A : Finset V, Nonempty (IndependentSeedPeelCertificate G A (r + 1))) ↔
      Nonempty (G.Coloring (Fin 2)) := by
  have hΔ : G.maxDegree = r := hreg.maxDegree_eq
  have hall : ∀ v : V, v ∈ maxDegVerts G := fun v =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hreg v).trans hΔ.symm⟩
  constructor
  · rintro ⟨A, hcert⟩
    rw [← hΔ] at hcert
    obtain ⟨c, hc⟩ := independentSeedPeel_core_bipartite G hcert
    exact ⟨SimpleGraph.Coloring.mk c (fun {u v} hadj => hc u (hall u) v (hall v) hadj)⟩
  · rintro ⟨col⟩
    let A : Finset V := Finset.univ.filter (fun v => col v = ⟨0, by omega⟩)
    have hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := by
      intro u hu v hv hadj
      exact col.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    refine ⟨A, (independentSeedPeel_iff_strictFDegenerate G hA (r + 1)).mpr ?_⟩
    intro F hFU hFne
    obtain ⟨v, hvF⟩ := hFne
    refine ⟨v, hvF, ?_⟩
    have hemp : F.filter (G.Adj v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hwF hadj
      have hv_notA : v ∉ A := Finset.mem_compl.mp (hFU hvF)
      have hw_notA : w ∉ A := Finset.mem_compl.mp (hFU hwF)
      have hv1 : col v = ⟨1, by omega⟩ := by
        have hne0 : (col v).val ≠ 0 := fun h => hv_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Fin.ext h⟩)
        have hlt := (col v).isLt
        apply Fin.ext; dsimp only; omega
      have hw1 : col w = ⟨1, by omega⟩ := by
        have hne0 : (col w).val ≠ 0 := fun h => hw_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ w, Fin.ext h⟩)
        have hlt := (col w).isLt
        apply Fin.ext; dsimp only; omega
      exact col.valid hadj (hv1.trans hw1.symm)
    dsimp only
    rw [hemp, Finset.card_empty, hreg v]
    omega

-- Helper: on a connected graph with a 2-coloring, any proper 2-coloring agrees with or negates it.
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem connected_two_coloring_unique (hconn : G.Connected)
    (c₁ c₂ : G.Coloring (Fin 2)) :
    (∀ v : V, c₂ v = c₁ v) ∨ (∀ v : V, c₂ v ≠ c₁ v) := by
  have hwalk : ∀ {u v : V} (p : G.Walk u v),
      (c₂ u = c₁ u → c₂ v = c₁ v) ∧ (c₂ u ≠ c₁ u → c₂ v ≠ c₁ v) := by
    intro u v p
    induction p with
    | nil => exact ⟨id, id⟩
    | @cons a b c hadj _ ih =>
      have hstep : (c₂ a = c₁ a → c₂ b = c₁ b) ∧ (c₂ a ≠ c₁ a → c₂ b ≠ c₁ b) := by
        have h1 : (c₁ a).val ≠ (c₁ b).val := fun h => c₁.valid hadj (Fin.ext h)
        have h2 : (c₂ a).val ≠ (c₂ b).val := fun h => c₂.valid hadj (Fin.ext h)
        have ha1 := (c₁ a).isLt; have hb1 := (c₁ b).isLt
        have ha2 := (c₂ a).isLt; have hb2 := (c₂ b).isLt
        constructor
        · intro heq; have := congrArg Fin.val heq; apply Fin.ext; omega
        · intro hne heqb
          apply hne; have := congrArg Fin.val heqb; apply Fin.ext; omega
      exact ⟨fun h => ih.1 (hstep.1 h), fun h => ih.2 (hstep.2 h)⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  by_cases h0 : c₂ v₀ = c₁ v₀
  · left
    intro v
    exact (hwalk (hconn v₀ v).some).1 h0
  · right
    intro v
    exact (hwalk (hconn v₀ v).some).2 h0

/-- **Theorem 2.2(b.2) seed uniqueness**: For a connected $r$-regular bipartite graph
with bipartition $X \sqcup Y$, the feasible seeds $A$ for `IndependentSeedPeelCertificate G A (r + 1)`
are precisely $A = X$ and $A = Y$. -/
theorem connected_regular_bipartite_seeds_unique {r : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree r) (col : G.Coloring (Fin 2)) (A : Finset V) :
    Nonempty (IndependentSeedPeelCertificate G A (r + 1)) ↔
      (A = Finset.univ.filter (fun v => col v = ⟨0, by omega⟩) ∨
       A = Finset.univ.filter (fun v => col v = ⟨1, by omega⟩)) := by
  have : Nonempty V := hconn.nonempty
  have hΔ : G.maxDegree = r := hreg.maxDegree_eq
  have hall : ∀ v : V, v ∈ maxDegVerts G := fun v =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hreg v).trans hΔ.symm⟩
  constructor
  · rintro ⟨cert⟩
    have hcert' : IndependentSeedPeelCertificate G A (G.maxDegree + 1) := hΔ.symm ▸ cert
    have hcompl := independentSeedPeel_maxDeg_compl_indep G hcert'
    let cA : G.Coloring (Fin 2) := SimpleGraph.Coloring.mk
      (fun v => if v ∈ A then ⟨0, by omega⟩ else ⟨1, by omega⟩)
      (fun {u v} hadj heq => by
        by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
        · exact cert.seed_indep u hu v hv hadj
        · simp [hu, hv] at heq
        · simp [hu, hv] at heq
        · exact hcompl u (Finset.mem_sdiff.mpr ⟨hall u, hu⟩) v (Finset.mem_sdiff.mpr ⟨hall v, hv⟩) hadj)
    rcases connected_two_coloring_unique G hconn col cA with hsame | hdiff
    · left
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hv : (if v ∈ A then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩) = col v := hsame v
      by_cases hvA : v ∈ A
      · simp [hvA] at hv; exact ⟨fun _ => hv.symm, fun _ => hvA⟩
      · simp [hvA] at hv
        constructor
        · intro h; exact absurd h hvA
        · intro h; exact absurd (hv.trans h) (by decide)
    · right
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hv : (if v ∈ A then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩) ≠ col v := hdiff v
      have hlt := (col v).isLt
      by_cases hvA : v ∈ A
      · simp only [hvA, ↓reduceIte] at hv
        have hne0 : (col v).val ≠ 0 := fun h => hv (Fin.ext h.symm)
        exact ⟨fun _ => Fin.ext (by dsimp only; omega), fun _ => hvA⟩
      · simp only [hvA, ↓reduceIte] at hv
        have hne1 : (col v).val ≠ 1 := fun h => hv (Fin.ext h.symm)
        exact ⟨fun h => absurd h hvA, fun h => absurd (congrArg Fin.val h) hne1⟩
  · rintro (rfl | rfl)
    · have hA : ∀ u ∈ Finset.univ.filter (fun v => col v = ⟨0, by omega⟩),
          ∀ v ∈ Finset.univ.filter (fun v => col v = ⟨0, by omega⟩), ¬ G.Adj u v := by
        intro u hu v hv hadj
        exact col.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      refine (independentSeedPeel_iff_strictFDegenerate G hA (r + 1)).mpr ?_
      intro F hFU ⟨v, hvF⟩
      refine ⟨v, hvF, ?_⟩
      have hemp : F.filter (G.Adj v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hwF hadj
        have hv1 : col v = ⟨1, by omega⟩ := by
          have hv0 : (col v).val ≠ 0 := fun h =>
            Finset.mem_compl.mp (hFU hvF) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Fin.ext h⟩)
          have hlt := (col v).isLt; apply Fin.ext; dsimp only; omega
        have hw1 : col w = ⟨1, by omega⟩ := by
          have hw0 : (col w).val ≠ 0 := fun h =>
            Finset.mem_compl.mp (hFU hwF) (Finset.mem_filter.mpr ⟨Finset.mem_univ w, Fin.ext h⟩)
          have hlt := (col w).isLt; apply Fin.ext; dsimp only; omega
        exact col.valid hadj (hv1.trans hw1.symm)
      dsimp only; rw [hemp, Finset.card_empty, hreg v]; omega
    · have hA : ∀ u ∈ Finset.univ.filter (fun v => col v = ⟨1, by omega⟩),
          ∀ v ∈ Finset.univ.filter (fun v => col v = ⟨1, by omega⟩), ¬ G.Adj u v := by
        intro u hu v hv hadj
        exact col.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      refine (independentSeedPeel_iff_strictFDegenerate G hA (r + 1)).mpr ?_
      intro F hFU ⟨v, hvF⟩
      refine ⟨v, hvF, ?_⟩
      have hemp : F.filter (G.Adj v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hwF hadj
        have hv0 : col v = ⟨0, by omega⟩ := by
          have hv1 : (col v).val ≠ 1 := fun h =>
            Finset.mem_compl.mp (hFU hvF) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Fin.ext h⟩)
          have hlt := (col v).isLt; apply Fin.ext; dsimp only; omega
        have hw0 : col w = ⟨0, by omega⟩ := by
          have hw1 : (col w).val ≠ 1 := fun h =>
            Finset.mem_compl.mp (hFU hwF) (Finset.mem_filter.mpr ⟨Finset.mem_univ w, Fin.ext h⟩)
          have hlt := (col w).isLt; apply Fin.ext; dsimp only; omega
        exact col.valid hadj (hv0.trans hw0.symm)
      dsimp only; rw [hemp, Finset.card_empty, hreg v]; omega

end Theorem22

/-! ## Concrete Infinite Families of Obstructed Regular Graphs -/

section ObstructedFamilies

/-- Odd cycle $C_{2m+1}$ on `Fin (2 * m + 1)` ($m \ge 1$). -/
def OddCycle (m : ℕ) : SimpleGraph (Fin (2 * m + 1)) where
  Adj u v := u ≠ v ∧ ((u.val + 1) % (2 * m + 1) = v.val ∨ (v.val + 1) % (2 * m + 1) = u.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelOddCycle (m : ℕ) : DecidableRel (OddCycle m).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u.val + 1) % (2 * m + 1) = v.val ∨ (v.val + 1) % (2 * m + 1) = u.val)))

theorem oddCycle_isRegularOfDegree {m : ℕ} (hm : 1 ≤ m) :
    (OddCycle m).IsRegularOfDegree 2 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let nxt : Fin (2 * m + 1) := ⟨(v.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  let prv : Fin (2 * m + 1) := ⟨(v.val + 2 * m) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  have hnxt_val : nxt.val = if v.val + 1 < 2 * m + 1 then v.val + 1 else 0 := by
    dsimp [nxt]; have hvl := v.isLt
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : v.val + 1 = 2 * m + 1 := by omega
      rw [this, Nat.mod_self]
  have hprv_val : prv.val = if v.val = 0 then 2 * m else v.val - 1 := by
    dsimp [prv]; have hvl := v.isLt
    split_ifs with h0
    · rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · have heq : v.val + 2 * m = (v.val - 1) + (2 * m + 1) := by omega
      rw [heq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  have hne : nxt ≠ prv := by
    intro h
    have hv := congrArg Fin.val h
    rw [hnxt_val, hprv_val] at hv
    have hvl := v.isLt
    split_ifs at hv <;> omega
  have hset : (OddCycle m).neighborFinset v = {nxt, prv} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    have hvl := v.isLt; have hwl := w.isLt
    have hw_succ : (w.val + 1) % (2 * m + 1) = if w.val + 1 < 2 * m + 1 then w.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : w.val + 1 = 2 * m + 1 := by omega
        rw [this, Nat.mod_self]
    constructor
    · rintro ⟨_, h1 | h2⟩
      · left; exact Fin.ext h1.symm
      · right; apply Fin.ext
        rw [hprv_val]
        rw [hw_succ] at h2
        split_ifs at h2 ⊢ <;> omega
    · rintro (rfl | rfl)
      · refine ⟨fun h => ?_, Or.inl rfl⟩
        have hv := congrArg Fin.val h; rw [hnxt_val] at hv; split_ifs at hv <;> omega
      · refine ⟨fun h => ?_, Or.inr ?_⟩
        · have hv := congrArg Fin.val h; rw [hprv_val] at hv; split_ifs at hv <;> omega
        · rw [hw_succ, hprv_val]; split_ifs <;> omega
  rw [hset, Finset.card_pair hne]

/-- Every odd cycle $C_{2m+1}$ ($m \ge 1$) admits NO `IndependentSeedPeelCertificate` at $q = 3$. -/
theorem oddCycle_no_independentSeedPeel {m : ℕ} (hm : 1 ≤ m) (A : Finset (Fin (2 * m + 1))) :
    IsEmpty (IndependentSeedPeelCertificate (OddCycle m) A ((OddCycle m).maxDegree + 1)) := by
  have hreg := oddCycle_isRegularOfDegree hm
  have hΔ : (OddCycle m).maxDegree = 2 := hreg.maxDegree_eq
  refine no_independentSeedPeel_of_maxDeg_odd_cycle (OddCycle m) id
    (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hreg i).trans hΔ.symm⟩)
    (fun i => ⟨fun h => nat_succ_mod_ne_self (by omega) i.isLt (congrArg Fin.val h).symm, Or.inl rfl⟩)
    A

/-- Every complete graph $K_n$ ($n \ge 3$) admits NO `IndependentSeedPeelCertificate` at $q = n$. -/
theorem completeGraph_no_independentSeedPeel {n : ℕ} (hn : 3 ≤ n) (A : Finset (Fin n)) :
    IsEmpty (IndependentSeedPeelCertificate (⊤ : SimpleGraph (Fin n)) A
      ((⊤ : SimpleGraph (Fin n)).maxDegree + 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hΔ : (⊤ : SimpleGraph (Fin n)).maxDegree = n - 1 := hreg.maxDegree_eq
  have hm : ∀ v : Fin n, v ∈ maxDegVerts (⊤ : SimpleGraph (Fin n)) := fun v =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hreg v).trans hΔ.symm⟩
  exact no_independentSeedPeel_of_maxDeg_triangle (⊤ : SimpleGraph (Fin n))
    (hm ⟨0, by omega⟩) (hm ⟨1, by omega⟩) (hm ⟨2, by omega⟩)
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) A

end ObstructedFamilies

end VizingTotal
