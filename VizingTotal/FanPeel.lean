/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import VizingTotal.Basic
public import VizingTotal.AuxiliaryKempe
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Tactic
import VizingTotal.Prisms

/-!
# Lemma `lem:fan`, Theorem `thm:fanpeel`, Lemma `lem:forestpeel`, and König's Theorem (`VizingTotal.FanPeel`)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Proves unconditionally in pure-kernel Lean 4:
- **Kempe Chain Structural Lemma (`deg_le_two_not_both_reachable`)**: In any finite simple graph
  of maximum degree $\le 2$, no connected component contains three distinct vertices of degree $\le 1$.
- **König's Line Coloring Theorem (`bipartite_edge_coloring`)**: Every finite bipartite graph $G$
  with $\Delta(G) \le D$ admits a proper $D$-edge coloring.
- **Lemma `lem:fan` (`vizing_fan_lemma`)**: Vizing's fan recoloring lemma for partial $k$-edge
  colorings on arbitrary finite simple graphs.
- **Theorem `thm:fanpeel` (`paper_fanpeel`)**: For $D \ge 3$, $\Delta(H) \le D$, $d_H(v_0) \le D - 1$,
  $xy \in E(H)$ with $x, y \notin N_H[v_0]$, and any maximal matching $M'$ of $H - \{v_0, x, y\}$,
  setting $M_c = \{xy\} \cup M'$ makes the degree-$D$ vertices of $H - M_c$ independent, yields
  a proper $D$-edge coloring of $H - M_c$, and coloring $M_c$ with $D$ gives a proper
  $(D + 1)$-edge coloring of $H$ rainbow on $\delta_H(v_0) \cup \{xy\}$. Corollary: every
  $(H, J) \in \mathcal{A}_D$ with $|M| = 1$ has a proper $(D + 1)$-edge coloring rainbow on $J$.
- **Lemma `lem:forestpeel` (`paper_forestpeel`)**: For $(H, J) \in \mathcal{A}_D$ with
  $M = \{x_1 y_1, e_2\}$ and maximal matching $M_1'$ of $H - \{v_0, x_1, y_1\} - e_2$, the only
  edge of $H - (\{x_1 y_1\} \cup M_1')$ that can join two vertices of degree $D$ is $e_2$.
-/

@[expose] public section

namespace VizingTotal

open Finset

/-! ## Section 1: Graphs of Maximum Degree $\le 2$ Have at Most Two Endpoints per Component -/

section DegLeTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem deg_le_one_unique_neighbor {K : SimpleGraph V} [DecidableRel K.Adj]
    {v a b : V} (hdeg : K.degree v ≤ 1) (ha : K.Adj v a) (hb : K.Adj v b) : a = b := by
  have h1 : a ∈ K.neighborFinset v := (K.mem_neighborFinset v a).mpr ha
  have h2 : b ∈ K.neighborFinset v := (K.mem_neighborFinset v b).mpr hb
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  exact Finset.card_le_one.mp hdeg a h1 b h2

private theorem deg_le_two_third_eq {K : SimpleGraph V} [DecidableRel K.Adj]
    {v a b c : V} (hdeg : K.degree v ≤ 2)
    (ha : K.Adj v a) (hb : K.Adj v b) (hc : K.Adj v c)
    (hba : b ≠ a) (hca : c ≠ a) : b = c := by
  by_contra hbc
  have hsub : ({a, b, c} : Finset V) ⊆ K.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact (K.mem_neighborFinset v _).mpr ‹_›
  have h3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]), Finset.card_pair hbc]
  have hle := Finset.card_le_card hsub
  rw [h3, SimpleGraph.card_neighborFinset_eq_degree] at hle
  omega

private theorem deg_le_two_path_unique_end {K : SimpleGraph V} [DecidableRel K.Adj]
    (hΔ : ∀ v, K.degree v ≤ 2) :
    ∀ {u b c : V} (prev : V),
      K.Adj prev u →
      ∀ (p : K.Walk u b), p.IsPath → prev ∉ p.support → K.degree b ≤ 1 →
      ∀ (q : K.Walk u c), q.IsPath → prev ∉ q.support → K.degree c ≤ 1 →
      b = c := by
  intro u b c prev hprev p hp hp_not hb q hq hq_not hc
  induction p generalizing prev c with
  | nil =>
    cases q with
    | nil => rfl
    | cons hqw q' =>
      rename_i w
      have hne : w ≠ prev := fun h => hq_not (h ▸ List.mem_cons_of_mem _ q'.start_mem_support)
      exact absurd (deg_le_one_unique_neighbor hb hprev.symm hqw) hne.symm
  | @cons u w b huw p' ih =>
    have hw_ne_prev : w ≠ prev := fun h =>
      hp_not (h ▸ List.mem_cons_of_mem _ p'.start_mem_support)
    cases q with
    | nil =>
      exact absurd (deg_le_one_unique_neighbor hc hprev.symm huw) hw_ne_prev.symm
    | @cons _ w' _ huw' q' =>
      have hw'_ne_prev : w' ≠ prev := fun h =>
        hq_not (h ▸ List.mem_cons_of_mem _ q'.start_mem_support)
      have hww' : w = w' := deg_le_two_third_eq (hΔ u) hprev.symm huw huw' hw_ne_prev hw'_ne_prev
      subst hww'
      have hp'_path : p'.IsPath := (SimpleGraph.Walk.cons_isPath_iff huw p').mp hp |>.1
      have hp'_notu : u ∉ p'.support := (SimpleGraph.Walk.cons_isPath_iff huw p').mp hp |>.2
      have hq'_path : q'.IsPath := (SimpleGraph.Walk.cons_isPath_iff huw' q').mp hq |>.1
      have hq'_notu : u ∉ q'.support := (SimpleGraph.Walk.cons_isPath_iff huw' q').mp hq |>.2
      exact ih u huw hp'_path hp'_notu hb q' hq'_path hq'_notu hc

/-- In any finite simple graph of maximum degree $\le 2$, three distinct vertices of degree $\le 1$
cannot all lie in the same connected component. -/
theorem deg_le_two_not_both_reachable {K : SimpleGraph V} [DecidableRel K.Adj]
    (hΔ : ∀ v, K.degree v ≤ 2)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : K.degree a ≤ 1) (hb : K.degree b ≤ 1) (hc : K.degree c ≤ 1) :
    ¬ (K.Reachable a b ∧ K.Reachable a c) := by
  rintro ⟨hrab, hrac⟩
  obtain ⟨p, hp⟩ := hrab.exists_isPath
  obtain ⟨q, hq⟩ := hrac.exists_isPath
  cases p with
  | nil => exact hab rfl
  | @cons _ w _ haw p' =>
    cases q with
    | nil => exact hac rfl
    | @cons _ w' _ haw' q' =>
      have hww' : w = w' := deg_le_one_unique_neighbor ha haw haw'
      subst hww'
      have hp'_path : p'.IsPath := (SimpleGraph.Walk.cons_isPath_iff haw p').mp hp |>.1
      have hp'_nota : a ∉ p'.support := (SimpleGraph.Walk.cons_isPath_iff haw p').mp hp |>.2
      have hq'_path : q'.IsPath := (SimpleGraph.Walk.cons_isPath_iff haw' q').mp hq |>.1
      have hq'_nota : a ∉ q'.support := (SimpleGraph.Walk.cons_isPath_iff haw' q').mp hq |>.2
      exact hbc (deg_le_two_path_unique_end hΔ a haw p' hp'_path hp'_nota hb q' hq'_path hq'_nota hc)

end DegLeTwo

/-! ## Section 2: Partial Edge Colorings and Kempe Chain Swaps -/

section PartialColoring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Proper partial `k`-edge coloring `φ : H.edgeSet → Option (Fin k)`: no two distinct incident
colored edges share a color. -/
def IsProperPartialEdgeColoring (H : SimpleGraph V) (k : ℕ) (φ : H.edgeSet → Option (Fin k)) : Prop :=
  ∀ e₁ e₂ : H.edgeSet, e₁ ≠ e₂ → (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) →
    ∀ c : Fin k, φ e₁ = some c → φ e₂ ≠ some c

/-- The finset of currently colored edges under `φ`. -/
def coloredEdges (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ)
    (φ : H.edgeSet → Option (Fin k)) : Finset H.edgeSet :=
  Finset.univ.filter (fun e => (φ e).isSome)

/-- Color `c` is missing at vertex `v` under partial coloring `φ`. -/
def colorMissingAt (H : SimpleGraph V) (k : ℕ) (φ : H.edgeSet → Option (Fin k))
    (v : V) (c : Fin k) : Prop :=
  ∀ e : H.edgeSet, v ∈ e.1 → φ e ≠ some c

/-- If fewer than `k` colored edges are incident to `v`, then some color in `Fin k` is missing at `v`. -/
theorem exists_colorMissingAt_of_card_lt {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} {v : V}
    (hlt : (Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1 ∧ (φ e).isSome)).card < k) :
    ∃ c : Fin k, colorMissingAt H k φ v c := by
  let used : Finset (Fin k) :=
    (Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1 ∧ (φ e).isSome)).biUnion
      (fun e => match φ e with | some c => {c} | none => ∅)
  have hcard : used.card ≤ (Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1 ∧ (φ e).isSome)).card := by
    calc used.card ≤ ∑ e ∈ Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1 ∧ (φ e).isSome),
            (match φ e with | some c => ({c} : Finset (Fin k)) | none => ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1 ∧ (φ e).isSome), 1 := by
            refine Finset.sum_le_sum fun e _ => ?_; cases φ e <;> simp
      _ = (Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1 ∧ (φ e).isSome)).card := by simp
  have hne : (Finset.univ \ used).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, hc⟩ := hne
  have hnot : c ∉ used := (Finset.mem_sdiff.mp hc).2
  refine ⟨c, fun e hve hfe => hnot ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve, by simp [hfe]⟩, by simp [hfe]⟩

/-- A vertex `v` with degree `< k` (or with an uncolored incident edge and degree `≤ k`) always
misses a color in `Fin k`. -/
theorem exists_colorMissingAt_of_degree_lt {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} {v : V} (hdeg : H.degree v < k) :
    ∃ c : Fin k, colorMissingAt H k φ v c := by
  refine exists_colorMissingAt_of_card_lt ?_
  have hle : (Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1 ∧ (φ e).isSome)).card ≤
      (Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1)).card :=
    Finset.card_le_card (fun e he => by simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, he.2.1⟩)
  have hdeg_eq : (Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1)).card = H.degree v := by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he; exact H.mem_incidenceFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro s hs; have ⟨hs1, hs2⟩ := H.mem_incidenceFinset.mp hs
      exact ⟨⟨s, hs1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2⟩, rfl⟩
  omega

theorem exists_colorMissingAt_of_uncolored {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} {v : V} {e₀ : H.edgeSet}
    (hdeg : H.degree v ≤ k) (hv : v ∈ e₀.1) (hun : φ e₀ = none) :
    ∃ c : Fin k, colorMissingAt H k φ v c := by
  refine exists_colorMissingAt_of_card_lt ?_
  have hsub : Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1 ∧ (φ e).isSome) ⊆
      (Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1)).erase e₀ := by
    intro e he; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at he ⊢
    refine ⟨?_, he.1⟩
    rintro rfl; simp [hun] at he
  have hle := Finset.card_le_card hsub
  have hmem : e₀ ∈ Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  rw [Finset.card_erase_of_mem hmem] at hle
  have hdeg_eq : (Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1)).card = H.degree v := by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he; exact H.mem_incidenceFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro s hs; have ⟨hs1, hs2⟩ := H.mem_incidenceFinset.mp hs
      exact ⟨⟨s, hs1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2⟩, rfl⟩
  have hpos : 1 ≤ H.degree v := by
    rw [← hdeg_eq]; exact Finset.card_pos.mpr ⟨e₀, hmem⟩
  omega

/-- The `(α, β)`-Kempe subgraph induced by edges of `H` colored `α` or `β` under `φ`. -/
def kempeGraph (H : SimpleGraph V) (k : ℕ) (φ : H.edgeSet → Option (Fin k))
    (α β : Fin k) : SimpleGraph V where
  Adj u v := ∃ h : H.Adj u v, φ ⟨s(u, v), h⟩ = some α ∨ φ ⟨s(u, v), h⟩ = some β
  symm := ⟨by
    rintro u v ⟨h, hc⟩
    refine ⟨(H.adj_comm u v).mp h, ?_⟩
    have heq : (⟨s(v, u), (H.adj_comm u v).mp h⟩ : H.edgeSet) = ⟨s(u, v), h⟩ :=
      Subtype.ext Sym2.eq_swap
    rwa [heq]⟩
  loopless := ⟨fun u ⟨h, _⟩ => H.loopless.irrefl u h⟩

theorem kempeGraph_degree_le_two {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} (hφ : IsProperPartialEdgeColoring H k φ)
    (α β : Fin k) [DecidableRel (kempeGraph H k φ α β).Adj] (v : V) :
    (kempeGraph H k φ α β).degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let f : V → Fin 2 := fun w =>
    if h : H.Adj v w then (if φ ⟨s(v, w), h⟩ = some α then 0 else 1) else 0
  have hinj : Set.InjOn f ((kempeGraph H k φ α β).neighborFinset v : Set V) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    obtain ⟨h1, hc1⟩ := hw₁; obtain ⟨h2, hc2⟩ := hw₂
    by_contra hne
    have hene : (⟨s(v, w₁), h1⟩ : H.edgeSet) ≠ ⟨s(v, w₂), h2⟩ := by
      intro h; have hv := congrArg Subtype.val h; dsimp only at hv
      rw [Sym2.eq_iff] at hv
      rcases hv with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hne h'
      · exact H.ne_of_adj h2 h'
    dsimp only [f] at heq; simp only [h1, h2, ↓reduceDIte] at heq
    by_cases h1a : φ ⟨s(v, w₁), h1⟩ = some α <;> by_cases h2a : φ ⟨s(v, w₂), h2⟩ = some α
    · exact hφ _ _ hene ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ α h1a h2a
    · simp [h1a, h2a] at heq
    · simp [h1a, h2a] at heq
    · have h1b : φ ⟨s(v, w₁), h1⟩ = some β := hc1.resolve_left h1a
      have h2b : φ ⟨s(v, w₂), h2⟩ = some β := hc2.resolve_left h2a
      exact hφ _ _ hene ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ β h1b h2b
  calc ((kempeGraph H k φ α β).neighborFinset v).card
      = (((kempeGraph H k φ α β).neighborFinset v).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 := Fintype.card_fin 2

theorem kempeGraph_degree_le_one_of_missing {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} (hφ : IsProperPartialEdgeColoring H k φ)
    {α β : Fin k} [DecidableRel (kempeGraph H k φ α β).Adj] {v : V}
    (hmiss : colorMissingAt H k φ v α ∨ colorMissingAt H k φ v β) :
    (kempeGraph H k φ α β).degree v ≤ 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
  intro w₁ hw₁ w₂ hw₂
  rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
  obtain ⟨h1, hc1⟩ := hw₁; obtain ⟨h2, hc2⟩ := hw₂
  by_contra hne
  have hene : (⟨s(v, w₁), h1⟩ : H.edgeSet) ≠ ⟨s(v, w₂), h2⟩ := by
    intro h; have hv := congrArg Subtype.val h; dsimp only at hv
    rw [Sym2.eq_iff] at hv
    rcases hv with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hne h'
    · exact H.ne_of_adj h2 h'
  rcases hmiss with hma | hmb
  · have h1b : φ ⟨s(v, w₁), h1⟩ = some β := hc1.resolve_left (hma _ (Sym2.mem_mk_left _ _))
    have h2b : φ ⟨s(v, w₂), h2⟩ = some β := hc2.resolve_left (hma _ (Sym2.mem_mk_left _ _))
    exact hφ _ _ hene ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ β h1b h2b
  · have h1a : φ ⟨s(v, w₁), h1⟩ = some α := hc1.resolve_right (hmb _ (Sym2.mem_mk_left _ _))
    have h2a : φ ⟨s(v, w₂), h2⟩ = some α := hc2.resolve_right (hmb _ (Sym2.mem_mk_left _ _))
    exact hφ _ _ hene ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ α h1a h2a

/-- Swap colors `α ↔ β` on the `(α, β)`-Kempe component of vertex `u` in `φ`. -/
noncomputable def kempeSwapComp (H : SimpleGraph V) (k : ℕ) (φ : H.edgeSet → Option (Fin k))
    (α β : Fin k) (u : V) (e : H.edgeSet) : Option (Fin k) :=
  letI := Classical.decPred (fun v : V => (kempeGraph H k φ α β).Reachable u v)
  if ∃ v : V, v ∈ e.1 ∧ (kempeGraph H k φ α β).Reachable u v then
    if φ e = some α then some β
    else if φ e = some β then some α
    else φ e
  else φ e

omit [Fintype V] in
theorem kempeSwapComp_endpoints_equiv {H : SimpleGraph V} {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} {α β : Fin k} {u : V}
    {e : H.edgeSet} (hab : φ e = some α ∨ φ e = some β) {x y : V}
    (hx : x ∈ e.1) (hy : y ∈ e.1) :
    (kempeGraph H k φ α β).Reachable u x ↔ (kempeGraph H k φ α β).Reachable u y := by
  by_cases hxy : x = y
  · rw [hxy]
  · have heq : e.1 = s(x, y) := sym2_eq_of_mem_of_ne hxy hx hy
    have hadj : H.Adj x y := by rw [← SimpleGraph.mem_edgeSet, ← heq]; exact e.2
    have hK : (kempeGraph H k φ α β).Adj x y := by
      refine ⟨hadj, ?_⟩
      have hsub : (⟨s(x, y), hadj⟩ : H.edgeSet) = e := Subtype.ext heq.symm
      rwa [hsub]
    exact ⟨fun hr => hr.trans hK.reachable, fun hr => hr.trans hK.symm.reachable⟩

theorem kempeSwapComp_eq_outside {H : SimpleGraph V} {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} {α β : Fin k} {u v : V}
    (hnot : ¬ (kempeGraph H k φ α β).Reachable u v) {e : H.edgeSet} (hv : v ∈ e.1) :
    kempeSwapComp H k φ α β u e = φ e := by
  unfold kempeSwapComp
  split_ifs with hex h1 h2
  · obtain ⟨w, hw, hrw⟩ := hex
    exact absurd ((kempeSwapComp_endpoints_equiv (Or.inl h1) hw hv).mp hrw) hnot
  · obtain ⟨w, hw, hrw⟩ := hex
    exact absurd ((kempeSwapComp_endpoints_equiv (Or.inr h2) hw hv).mp hrw) hnot
  · rfl
  · rfl

theorem kempeSwapComp_eq_inside {H : SimpleGraph V} {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} {α β : Fin k} {u v : V}
    (hr : (kempeGraph H k φ α β).Reachable u v) {e : H.edgeSet} (hv : v ∈ e.1) :
    kempeSwapComp H k φ α β u e =
      if φ e = some α then some β else if φ e = some β then some α else φ e := by
  unfold kempeSwapComp
  have hex : ∃ w : V, w ∈ e.1 ∧ (kempeGraph H k φ α β).Reachable u w := ⟨v, hv, hr⟩
  simp only [hex, ↓reduceIte]

theorem kempeSwapComp_isSome {H : SimpleGraph V} {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} (α β : Fin k) (u : V) (e : H.edgeSet) :
    (kempeSwapComp H k φ α β u e).isSome = (φ e).isSome := by
  unfold kempeSwapComp
  split_ifs with _ h1 h2
  · simp [h1]
  · simp [h2]
  · rfl
  · rfl

theorem kempeSwapComp_coloredEdges {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} (α β : Fin k) (u : V) :
    coloredEdges H k (kempeSwapComp H k φ α β u) = coloredEdges H k φ := by
  ext e; simp [coloredEdges, kempeSwapComp_isSome]

theorem kempeSwapComp_proper {H : SimpleGraph V} {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} (hφ : IsProperPartialEdgeColoring H k φ)
    (α β : Fin k) (u : V) :
    IsProperPartialEdgeColoring H k (kempeSwapComp H k φ α β u) := by
  intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩ c h1 h2
  by_cases hr : (kempeGraph H k φ α β).Reachable u v
  · rw [kempeSwapComp_eq_inside hr hv₁] at h1
    rw [kempeSwapComp_eq_inside hr hv₂] at h2
    let sw : Option (Fin k) → Option (Fin k) := fun o =>
      if o = some α then some β else if o = some β then some α else o
    have hsw_inv : ∀ o, sw (sw o) = o := by
      intro o; dsimp only [sw]
      by_cases hα : o = some α
      · subst hα; simp only [↓reduceIte]
        by_cases hba : (some β : Option (Fin k)) = some α
        · simp [hba]
        · simp [hba]
      · by_cases hβ : o = some β
        · subst hβ; simp [hα]
        · simp [hα, hβ]
    have h12 : φ e₁ = φ e₂ := by
      have : sw (φ e₁) = sw (φ e₂) := h1.trans h2.symm
      rw [← hsw_inv (φ e₁), ← hsw_inv (φ e₂), this]
    cases hfe1 : φ e₁ with
    | none =>
      rw [hfe1] at h1; simp at h1
    | some d =>
      exact hφ e₁ e₂ hne ⟨v, hv₁, hv₂⟩ d hfe1 (h12 ▸ hfe1)
  · rw [kempeSwapComp_eq_outside hr hv₁] at h1
    rw [kempeSwapComp_eq_outside hr hv₂] at h2
    exact hφ e₁ e₂ hne ⟨v, hv₁, hv₂⟩ c h1 h2

theorem kempeSwapComp_missing_inside_left {H : SimpleGraph V} {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} {α β : Fin k} (hab : α ≠ β) {u v : V}
    (hr : (kempeGraph H k φ α β).Reachable u v) (hmiss : colorMissingAt H k φ v β) :
    colorMissingAt H k (kempeSwapComp H k φ α β u) v α := by
  intro e hve hcol
  rw [kempeSwapComp_eq_inside hr hve] at hcol
  split_ifs at hcol with ha hb
  · exact hab (Option.some.inj hcol).symm
  · exact hmiss e hve hb
  · exact ha hcol

theorem kempeSwapComp_missing_inside_right {H : SimpleGraph V} {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} {α β : Fin k} (hab : α ≠ β) {u v : V}
    (hr : (kempeGraph H k φ α β).Reachable u v) (hmiss : colorMissingAt H k φ v α) :
    colorMissingAt H k (kempeSwapComp H k φ α β u) v β := by
  intro e hve hcol
  rw [kempeSwapComp_eq_inside hr hve] at hcol
  split_ifs at hcol with ha hb
  · exact hmiss e hve ha
  · exact hab (Option.some.inj hcol)
  · exact hb hcol

theorem kempeSwapComp_eq_none_iff {H : SimpleGraph V} {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} {α β : Fin k} {u : V} {e : H.edgeSet} :
    kempeSwapComp H k φ α β u e = none ↔ φ e = none := by
  have h := kempeSwapComp_isSome (H := H) (φ := φ) α β u e
  cases h1 : kempeSwapComp H k φ α β u e <;> cases h2 : φ e <;> simp_all

theorem kempeSwapComp_missing_inside_other {H : SimpleGraph V} {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} {α β γ : Fin k} (hγα : γ ≠ α) (hγβ : γ ≠ β) {u v : V}
    (hmiss : colorMissingAt H k φ v γ) :
    colorMissingAt H k (kempeSwapComp H k φ α β u) v γ := by
  intro e hve hcol
  by_cases hr : (kempeGraph H k φ α β).Reachable u v
  · rw [kempeSwapComp_eq_inside hr hve] at hcol
    split_ifs at hcol with ha hb
    · exact hγβ (Option.some.inj hcol).symm
    · exact hγα (Option.some.inj hcol).symm
    · exact hmiss e hve hcol
  · rw [kempeSwapComp_eq_outside hr hve] at hcol
    exact hmiss e hve hcol

theorem kempeSwapComp_missing_outside {H : SimpleGraph V} {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} {α β γ : Fin k} {u v : V}
    (hnot : ¬ (kempeGraph H k φ α β).Reachable u v) (hmiss : colorMissingAt H k φ v γ) :
    colorMissingAt H k (kempeSwapComp H k φ α β u) v γ := by
  intro e hve hcol
  rw [kempeSwapComp_eq_outside hnot hve] at hcol
  exact hmiss e hve hcol

omit [Fintype V] in
theorem partial_edge_update_proper {H : SimpleGraph V} {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} (hφ : IsProperPartialEdgeColoring H k φ)
    {e₀ : H.edgeSet} {c : Fin k}
    (hmiss : ∀ v : V, v ∈ e₀.1 → colorMissingAt H k φ v c) :
    IsProperPartialEdgeColoring H k (Function.update φ e₀ (some c)) := by
  intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩ γ h1 h2
  by_cases h10 : e₁ = e₀
  · subst h10
    rw [Function.update_self] at h1
    rw [Function.update_of_ne hne.symm] at h2
    have hγc : γ = c := (Option.some.inj h1).symm
    subst hγc
    exact hmiss v hv₁ e₂ hv₂ h2
  · by_cases h20 : e₂ = e₀
    · subst h20
      rw [Function.update_of_ne h10] at h1
      rw [Function.update_self] at h2
      have hγc : γ = c := (Option.some.inj h2).symm
      subst hγc
      exact hmiss v hv₂ e₁ hv₁ h1
    · rw [Function.update_of_ne h10] at h1
      rw [Function.update_of_ne h20] at h2
      exact hφ e₁ e₂ hne ⟨v, hv₁, hv₂⟩ γ h1 h2

theorem partial_edge_update_coloredEdges {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} (e₀ : H.edgeSet) (c : Fin k) :
    coloredEdges H k (Function.update φ e₀ (some c)) = insert e₀ (coloredEdges H k φ) := by
  ext e
  simp only [coloredEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases he : e = e₀
  · subst he; simp
  · simp [he]

/-! ## Section 3: König's Line Coloring Theorem for All Finite Bipartite Graphs -/

omit [Fintype V] [DecidableEq V] in
private theorem kempe_path_parity_and_last {G : SimpleGraph V} {k : ℕ}
    {φ : G.edgeSet → Option (Fin k)} (hφ : IsProperPartialEdgeColoring G k φ)
    (side : G.Coloring (Fin 2)) {α β : Fin k} :
    ∀ {u w z : V} (b : Bool)
      (hK : (kempeGraph G k φ α β).Adj u w)
      (p' : (kempeGraph G k φ α β).Walk w z),
      (SimpleGraph.Walk.cons hK p').IsPath →
      φ ⟨s(u, w), hK.1⟩ = some (if b then β else α) →
      (p'.length % 2 = 0 → side z ≠ side u ∧
        ∃ (x : V) (hx : G.Adj x z), φ ⟨s(x, z), hx⟩ = some (if b then β else α)) ∧
      (p'.length % 2 = 1 → side z = side u ∧
        ∃ (x : V) (hx : G.Adj x z), φ ⟨s(x, z), hx⟩ = some (if !b then β else α)) := by
  intro u w z b hK p'
  induction p' generalizing u b with
  | nil =>
    intro _ hfirst
    refine ⟨fun _ => ⟨(side.valid hK.1).symm, u, hK.1, hfirst⟩, fun h => by simp at h⟩
  | @cons w w' z hK' p'' ih =>
    intro hpath hfirst
    have ⟨hp', hu_not⟩ := (SimpleGraph.Walk.cons_isPath_iff hK _).mp hpath
    have hw'_ne_u : w' ≠ u := fun h =>
      hu_not (h ▸ List.mem_cons_of_mem _ p''.start_mem_support)
    have hene : (⟨s(w, w'), hK'.1⟩ : G.edgeSet) ≠ ⟨s(u, w), hK.1⟩ := by
      intro h; have hv := congrArg Subtype.val h; dsimp only at hv
      rw [Sym2.eq_iff] at hv
      rcases hv with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (G.ne_of_adj hK.1).symm h1
      · exact hw'_ne_u h2
    have hneq_col : φ ⟨s(w, w'), hK'.1⟩ ≠ some (if b then β else α) :=
      fun h => hφ _ _ hene ⟨w, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩ _ h hfirst
    have hnext : φ ⟨s(w, w'), hK'.1⟩ = some (if !b then β else α) := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hneq_col ⊢
        exact hK'.2.resolve_left hneq_col
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hneq_col ⊢
        exact hK'.2.resolve_right hneq_col
    have hih := ih (!b) hK' hp' hnext
    have hsuw : side u ≠ side w := side.valid hK.1
    have hfin2_eq : ∀ a₁ a₂ a₃ : Fin 2, a₁ ≠ a₂ → a₃ ≠ a₂ → a₃ = a₁ := by
      intro a₁ a₂ a₃ h1 h2; apply Fin.ext
      have := a₁.isLt; have := a₂.isLt; have := a₃.isLt
      have h1' : a₁.val ≠ a₂.val := fun h => h1 (Fin.ext h)
      have h2' : a₃.val ≠ a₂.val := fun h => h2 (Fin.ext h)
      omega
    rw [Bool.not_not] at hih
    constructor
    · intro heven
      have hodd : p''.length % 2 = 1 := by simp only [SimpleGraph.Walk.length_cons] at heven; omega
      obtain ⟨hsz, hex⟩ := hih.2 hodd
      exact ⟨by rw [hsz]; exact hsuw.symm, hex⟩
    · intro hodd
      have heven : p''.length % 2 = 0 := by simp only [SimpleGraph.Walk.length_cons] at hodd; omega
      obtain ⟨hsz, hex⟩ := hih.1 heven
      exact ⟨hfin2_eq (side u) (side w) (side z) hsuw hsz, hex⟩

omit [Fintype V] [DecidableEq V] in
private theorem bipartite_kempe_not_reachable {G : SimpleGraph V} {k : ℕ}
    {φ : G.edgeSet → Option (Fin k)} (hφ : IsProperPartialEdgeColoring G k φ)
    (side : G.Coloring (Fin 2)) {α β : Fin k} (_hab : α ≠ β) {u v : V}
    (huv : G.Adj u v) (hu : colorMissingAt G k φ u α) (hv : colorMissingAt G k φ v β) :
    ¬ (kempeGraph G k φ α β).Reachable u v := by
  intro hr
  obtain ⟨p, hp⟩ := hr.exists_isPath
  cases p with
  | nil => exact G.ne_of_adj huv rfl
  | @cons _ w _ hK p' =>
    have hfirst : φ ⟨s(u, w), hK.1⟩ = some (if true then β else α) := by
      simp only [↓reduceIte]
      exact hK.2.resolve_left (hu ⟨s(u, w), hK.1⟩ (Sym2.mem_mk_left _ _))
    have hres := kempe_path_parity_and_last hφ side true hK p' hp hfirst
    have hsuv : side v ≠ side u := (side.valid huv).symm
    rcases Nat.mod_two_eq_zero_or_one p'.length with h0 | h1
    · obtain ⟨_, x, hx, hcol⟩ := hres.1 h0
      exact hv ⟨s(x, v), hx⟩ (Sym2.mem_mk_right _ _) hcol
    · exact hsuv (hres.2 h1).1

/-- **König's Line Coloring Theorem**: Every finite bipartite graph `G` with maximum degree
`≤ D` admits a proper `D`-edge coloring. -/
theorem bipartite_edge_coloring {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (side : G.Coloring (Fin 2)) (hΔ : ∀ v : V, G.degree v ≤ D) :
    ∃ c : G.edgeSet → Fin D, IsProperEdgeColoring G D c := by
  have hstep : ∀ (r : ℕ) (φ : G.edgeSet → Option (Fin D)),
      IsProperPartialEdgeColoring G D φ →
      Fintype.card G.edgeSet - (coloredEdges G D φ).card = r →
      ∃ ψ : G.edgeSet → Option (Fin D),
        IsProperPartialEdgeColoring G D ψ ∧ ∀ e : G.edgeSet, (ψ e).isSome := by
    intro r
    induction r with
    | zero =>
      intro φ hφ hr
      have hcard_eq : (coloredEdges G D φ).card = (Finset.univ : Finset G.edgeSet).card := by
        have hle := Finset.card_le_card (Finset.subset_univ (coloredEdges G D φ))
        rw [Finset.card_univ] at hle ⊢; omega
      have hall := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_eq.ge
      refine ⟨φ, hφ, fun e => ?_⟩
      have he : e ∈ coloredEdges G D φ := hall ▸ Finset.mem_univ e
      exact (Finset.mem_filter.mp he).2
    | succ r ih =>
      intro φ hφ hr
      have hlt : (coloredEdges G D φ).card < (Finset.univ : Finset G.edgeSet).card := by
        rw [Finset.card_univ]; omega
      have hne_sdiff : (Finset.univ \ coloredEdges G D φ).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]; omega
      obtain ⟨e₀, he₀⟩ := hne_sdiff
      have hnot_mem : e₀ ∉ coloredEdges G D φ := (Finset.mem_sdiff.mp he₀).2
      have hun : φ e₀ = none := by
        simp only [coloredEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_mem
        cases h : φ e₀ <;> simp [h] at hnot_mem ⊢
      rcases e₀ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ u v =>
        obtain ⟨α, hα⟩ := exists_colorMissingAt_of_uncolored (hΔ u) (Sym2.mem_mk_left u v) hun
        obtain ⟨β, hβ⟩ := exists_colorMissingAt_of_uncolored (hΔ v) (Sym2.mem_mk_right u v) hun
        have hcol_extend : ∃ φ' : G.edgeSet → Option (Fin D),
            IsProperPartialEdgeColoring G D φ' ∧
            coloredEdges G D φ' = insert ⟨s(u, v), hes⟩ (coloredEdges G D φ) := by
          by_cases hab : α = β
          · subst hab
            refine ⟨Function.update φ ⟨s(u, v), hes⟩ (some α),
              partial_edge_update_proper hφ (fun x hx => by
                rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption),
              partial_edge_update_coloredEdges _ _⟩
          · let φ₁ := kempeSwapComp G D φ α β u
            have hφ₁ : IsProperPartialEdgeColoring G D φ₁ := kempeSwapComp_proper hφ α β u
            have hnot_r : ¬ (kempeGraph G D φ α β).Reachable u v :=
              bipartite_kempe_not_reachable hφ side hab hes hα hβ
            have huβ : colorMissingAt G D φ₁ u β :=
              kempeSwapComp_missing_inside_right hab SimpleGraph.Reachable.rfl hα
            have hvβ : colorMissingAt G D φ₁ v β :=
              kempeSwapComp_missing_outside hnot_r hβ
            refine ⟨Function.update φ₁ ⟨s(u, v), hes⟩ (some β),
              partial_edge_update_proper hφ₁ (fun x hx => by
                rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption), ?_⟩
            rw [partial_edge_update_coloredEdges, kempeSwapComp_coloredEdges]
        obtain ⟨φ', hφ', hce⟩ := hcol_extend
        have hcard' : (coloredEdges G D φ').card = (coloredEdges G D φ).card + 1 := by
          rw [hce, Finset.card_insert_of_notMem hnot_mem]
        exact ih φ' hφ' (by omega)
  have h0_proper : IsProperPartialEdgeColoring G D (fun _ => none) := by
    intro _ _ _ _ _ h; cases h
  obtain ⟨ψ, hψ, hall⟩ := hstep (Fintype.card G.edgeSet - (coloredEdges G D (fun _ => none)).card)
    (fun _ => none) h0_proper rfl
  refine ⟨fun e => (ψ e).get (hall e), fun e₁ e₂ hne hinc heq => ?_⟩
  dsimp only at heq
  have h1 : ψ e₁ = some ((ψ e₁).get (hall e₁)) := (Option.some_get (hall e₁)).symm
  have h2 : ψ e₂ = some ((ψ e₁).get (hall e₁)) := by rw [heq]; exact (Option.some_get (hall e₂)).symm
  exact hψ e₁ e₂ hne hinc _ h1 h2

/-! ## Section 4: Vizing's Fan Lemma (`lem:fan`) -/

private structure IsVizingFan (H : SimpleGraph V) (k : ℕ) (φ : H.edgeSet → Option (Fin k))
    (v w : V) (L : List V) : Prop where
  ne_nil : L ≠ []
  head_eq : L.head ne_nil = w
  nodup : L.Nodup
  adj : ∀ y ∈ L, H.Adj v y
  colored_tail : ∀ i : ℕ, (hi : i + 1 < L.length) →
    ∃ c : Fin k, φ ⟨s(v, L[i + 1]), adj _ (List.getElem_mem hi)⟩ = some c ∧
      colorMissingAt H k φ L[i] c

omit [Fintype V] [DecidableEq V] in
private theorem isVizingFan_take {H : SimpleGraph V} {k : ℕ} {φ : H.edgeSet → Option (Fin k)}
    {v w : V} {L : List V} (hf : IsVizingFan H k φ v w L) {m : ℕ} (hm : m < L.length) :
    IsVizingFan H k φ v w (L.take (m + 1)) := by
  have hlen_eq : (L.take (m + 1)).length = m + 1 := List.length_take_of_le (by omega)
  have hne : L.take (m + 1) ≠ [] := by intro h; rw [h] at hlen_eq; simp at hlen_eq
  refine ⟨hne, ?_, hf.nodup.take, fun y hy => hf.adj y (List.mem_of_mem_take hy), fun i hi => ?_⟩
  · rw [List.head_eq_getElem_zero hne, List.getElem_take, ← List.head_eq_getElem_zero hf.ne_nil, hf.head_eq]
  · have hi' : i + 1 < L.length := by rw [hlen_eq] at hi; omega
    obtain ⟨c, hcol, hmiss⟩ := hf.colored_tail i hi'
    refine ⟨c, ?_, ?_⟩
    · simpa [List.getElem_take] using hcol
    · simpa [List.getElem_take] using hmiss

private theorem fan_shift_color {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} :
    ∀ (L : List V) {φ : H.edgeSet → Option (Fin k)} {v w : V} (hvw : H.Adj v w)
      (_hφ : IsProperPartialEdgeColoring H k φ) (_hun : φ ⟨s(v, w), hvw⟩ = none)
      (hf : IsVizingFan H k φ v w L) (γ : Fin k)
      (_hvγ : colorMissingAt H k φ v γ)
      (_hlastγ : colorMissingAt H k φ (L.getLast hf.ne_nil) γ),
      ∃ ψ : H.edgeSet → Option (Fin k),
        IsProperPartialEdgeColoring H k ψ ∧
        coloredEdges H k ψ = insert ⟨s(v, w), hvw⟩ (coloredEdges H k φ) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ _ hf; exact absurd rfl hf.ne_nil
  | cons y₀ rest ih =>
    intro φ v w hvw hφ hun hf γ hvγ hlastγ
    have hy₀w : y₀ = w := hf.head_eq
    subst hy₀w
    cases rest with
    | nil =>
      have hwγ : colorMissingAt H k φ y₀ γ := by simpa using hlastγ
      refine ⟨Function.update φ ⟨s(v, y₀), hvw⟩ (some γ),
        partial_edge_update_proper hφ (fun x hx => by
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption),
        partial_edge_update_coloredEdges _ _⟩
    | cons y₁ rest' =>
      have hy₁_adj : H.Adj v y₁ := hf.adj y₁ (by simp)
      obtain ⟨c₁, hc₁_eq, hc₁_miss⟩ := hf.colored_tail 0 (by simp)
      have hc₁_eq' : φ ⟨s(v, y₁), hy₁_adj⟩ = some c₁ := hc₁_eq
      have hc₁_miss' : colorMissingAt H k φ y₀ c₁ := hc₁_miss
      have hy₀_ne_y₁ : y₀ ≠ y₁ := by
        have hnd := (List.nodup_cons.mp hf.nodup).1
        intro h; subst h; exact hnd (by simp)
      have he01_ne : (⟨s(v, y₀), hvw⟩ : H.edgeSet) ≠ ⟨s(v, y₁), hy₁_adj⟩ := by
        intro h; have hv := congrArg Subtype.val h; dsimp only at hv
        rw [Sym2.eq_iff] at hv
        rcases hv with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hy₀_ne_y₁ h'
        · exact H.ne_of_adj hy₁_adj h'
      let φ₁ : H.edgeSet → Option (Fin k) :=
        Function.update (Function.update φ ⟨s(v, y₁), hy₁_adj⟩ none) ⟨s(v, y₀), hvw⟩ (some c₁)
      have hφ₁_un_proper : IsProperPartialEdgeColoring H k (Function.update φ ⟨s(v, y₁), hy₁_adj⟩ none) := by
        intro e₁ e₂ hne hinc c h1 h2
        by_cases h11 : e₁ = ⟨s(v, y₁), hy₁_adj⟩
        · subst h11; simp at h1
        · by_cases h21 : e₂ = ⟨s(v, y₁), hy₁_adj⟩
          · subst h21; simp at h2
          · rw [Function.update_of_ne h11] at h1; rw [Function.update_of_ne h21] at h2
            exact hφ e₁ e₂ hne hinc c h1 h2
      have hφ₁_proper : IsProperPartialEdgeColoring H k φ₁ := by
        refine partial_edge_update_proper hφ₁_un_proper (fun x hx e hxe hcol => ?_)
        by_cases he1 : e = ⟨s(v, y₁), hy₁_adj⟩
        · subst he1; simp at hcol
        · rw [Function.update_of_ne he1] at hcol
          rcases Sym2.mem_iff.mp hx with h | h
          · rw [h] at hxe
            exact hφ e ⟨s(v, y₁), hy₁_adj⟩ he1 ⟨v, hxe, Sym2.mem_mk_left _ _⟩ c₁ hcol hc₁_eq'
          · rw [h] at hxe; exact hc₁_miss' e hxe hcol
      have hφ₁_un : φ₁ ⟨s(v, y₁), hy₁_adj⟩ = none := by
        dsimp [φ₁]; rw [Function.update_of_ne he01_ne.symm, Function.update_self]
      have hφ₁_miss_other : ∀ {z : V} {c : Fin k}, z ≠ v → z ≠ y₀ →
          colorMissingAt H k φ z c → colorMissingAt H k φ₁ z c := by
        intro z c hzv hzy0 hmz e hze hcol
        dsimp [φ₁] at hcol
        by_cases he0 : e = ⟨s(v, y₀), hvw⟩
        · subst he0; rcases Sym2.mem_iff.mp hze with h | h
          · exact hzv h
          · exact hzy0 h
        · rw [Function.update_of_ne he0] at hcol
          by_cases he1 : e = ⟨s(v, y₁), hy₁_adj⟩
          · subst he1; simp at hcol
          · rw [Function.update_of_ne he1] at hcol
            exact hmz e hze hcol
      have hf₁ : IsVizingFan H k φ₁ v y₁ (y₁ :: rest') := by
        refine ⟨List.cons_ne_nil _ _, rfl, (List.nodup_cons.mp hf.nodup).2,
          fun y hy => hf.adj y (List.mem_cons_of_mem _ hy), fun i hi => ?_⟩
        obtain ⟨c, hcol, hmiss⟩ := hf.colored_tail (i + 1) (by simp at hi ⊢; omega)
        have hmem_tail : (y₁ :: rest')[i + 1] ∈ y₁ :: rest' := List.getElem_mem hi
        have hmem_i : (y₁ :: rest')[i] ∈ y₁ :: rest' := List.getElem_mem (by omega)
        have hnot_y0_tail : (y₁ :: rest')[i + 1] ≠ y₀ := by
          intro h; exact (List.nodup_cons.mp hf.nodup).1 (h ▸ hmem_tail)
        have hnot_y1_tail : (y₁ :: rest')[i + 1] ≠ y₁ := by
          have hnd1 := (List.nodup_cons.mp (List.nodup_cons.mp hf.nodup).2).1
          intro h; exact hnd1 (h ▸ List.getElem_mem (by simp at hi; omega : i < rest'.length))
        have hnot_y0_i : (y₁ :: rest')[i] ≠ y₀ := by
          intro h; exact (List.nodup_cons.mp hf.nodup).1 (h ▸ hmem_i)
        have hne_e0 : (⟨s(v, (y₁ :: rest')[i + 1]), hf.adj _ (List.mem_cons_of_mem _ hmem_tail)⟩ : H.edgeSet) ≠
            ⟨s(v, y₀), hvw⟩ := by
          intro h; have hv := congrArg Subtype.val h; dsimp only at hv; rw [Sym2.eq_iff] at hv
          rcases hv with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hnot_y0_tail h'
          · exact H.ne_of_adj hvw h'
        have hne_e1 : (⟨s(v, (y₁ :: rest')[i + 1]), hf.adj _ (List.mem_cons_of_mem _ hmem_tail)⟩ : H.edgeSet) ≠
            ⟨s(v, y₁), hy₁_adj⟩ := by
          intro h; have hv := congrArg Subtype.val h; dsimp only at hv; rw [Sym2.eq_iff] at hv
          rcases hv with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hnot_y1_tail h'
          · exact H.ne_of_adj hy₁_adj h'
        refine ⟨c, ?_, hφ₁_miss_other (H.ne_of_adj (hf.adj _ (List.mem_cons_of_mem _ hmem_i))).symm
          hnot_y0_i hmiss⟩
        show Function.update (Function.update φ ⟨s(v, y₁), hy₁_adj⟩ none) ⟨s(v, y₀), hvw⟩ (some c₁)
          ⟨s(v, (y₁ :: rest')[i + 1]), hf.adj _ (List.mem_cons_of_mem _ hmem_tail)⟩ = some c
        rw [Function.update_of_ne hne_e0, Function.update_of_ne hne_e1]
        exact hcol
      have hc₁_ne_γ : c₁ ≠ γ := fun h => hvγ ⟨s(v, y₁), hy₁_adj⟩ (Sym2.mem_mk_left _ _) (h ▸ hc₁_eq')
      have hvγ₁ : colorMissingAt H k φ₁ v γ := by
        intro e hve hcol
        dsimp [φ₁] at hcol
        by_cases he0 : e = ⟨s(v, y₀), hvw⟩
        · subst he0; rw [Function.update_self] at hcol; exact hc₁_ne_γ (Option.some.inj hcol)
        · rw [Function.update_of_ne he0] at hcol
          by_cases he1 : e = ⟨s(v, y₁), hy₁_adj⟩
          · subst he1; simp at hcol
          · rw [Function.update_of_ne he1] at hcol; exact hvγ e hve hcol
      have hlast_mem : (y₁ :: rest').getLast (List.cons_ne_nil _ _) ∈ y₁ :: rest' := List.getLast_mem _
      have hlast_ne_v : (y₁ :: rest').getLast (List.cons_ne_nil _ _) ≠ v :=
        (H.ne_of_adj (hf.adj _ (List.mem_cons_of_mem _ hlast_mem))).symm
      have hlast_ne_y0 : (y₁ :: rest').getLast (List.cons_ne_nil _ _) ≠ y₀ := fun h =>
        (List.nodup_cons.mp hf.nodup).1 (h ▸ hlast_mem)
      have hlastγ₁ : colorMissingAt H k φ₁ ((y₁ :: rest').getLast (List.cons_ne_nil _ _)) γ :=
        hφ₁_miss_other hlast_ne_v hlast_ne_y0 (by simpa [List.getLast_cons] using hlastγ)
      obtain ⟨ψ, hψ_prop, hψ_ce⟩ := ih hy₁_adj hφ₁_proper hφ₁_un hf₁ γ hvγ₁ hlastγ₁
      refine ⟨ψ, hψ_prop, ?_⟩
      rw [hψ_ce]
      ext e
      simp only [coloredEdges, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases he1 : e = ⟨s(v, y₁), hy₁_adj⟩
      · subst he1; simp [hc₁_eq']
      · by_cases he0 : e = ⟨s(v, y₀), hvw⟩
        · subst he0; simp [φ₁]
        · simp [φ₁, he0, he1]

/-- **Paper Lemma `lem:fan` (Vizing's Fan Recoloring Lemma)**: Given a proper partial `k`-edge
coloring `φ` and an uncolored edge `vw`, if `v` has a missing color and every vertex in
`{w} ∪ {y : vy is colored}` has a missing color, then `φ` can be recolored so that
`coloredEdges ∪ {vw}` is properly colored with the same `k` colors. -/
theorem vizing_fan_lemma {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} (hφ : IsProperPartialEdgeColoring H k φ)
    {v w : V} (hvw : H.Adj v w) (hun : φ ⟨s(v, w), hvw⟩ = none)
    (hv_miss : ∃ c : Fin k, colorMissingAt H k φ v c)
    (hnb_miss : ∀ y : V, y = w ∨ (∃ h : H.Adj v y, (φ ⟨s(v, y), h⟩).isSome) →
      ∃ c : Fin k, colorMissingAt H k φ y c) :
    ∃ ψ : H.edgeSet → Option (Fin k),
      IsProperPartialEdgeColoring H k ψ ∧
      coloredEdges H k ψ = insert ⟨s(v, w), hvw⟩ (coloredEdges H k φ) := by
  classical
  -- Choose a fan of maximum length
  let validLens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun len => ∃ L : List V, IsVizingFan H k φ v w L ∧ L.length = len)
  have h1_mem : 1 ∈ validLens := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, [w], ?_, rfl⟩
    · have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩; omega
    · exact ⟨List.cons_ne_nil _ _, rfl, List.nodup_singleton w, fun y hy => by simp at hy; exact hy ▸ hvw,
        fun i hi => by simp at hi⟩
  obtain ⟨maxLen, hmax_mem, hmax_ge⟩ := Finset.exists_max_image validLens id ⟨1, h1_mem⟩
  obtain ⟨L, hL, hL_len⟩ := (Finset.mem_filter.mp hmax_mem).2
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL.ne_nil
  -- Case 1: Some vertex in the fan shares a missing color with v
  by_cases hshared : ∃ (i : ℕ) (hi : i < L.length) (γ : Fin k),
      colorMissingAt H k φ v γ ∧ colorMissingAt H k φ L[i] γ
  · obtain ⟨i, hi, γ, hvγ, hiγ⟩ := hshared
    have htake := isVizingFan_take hL hi
    have hlast_eq : (L.take (i + 1)).getLast htake.ne_nil = L[i] := by
      rw [List.getLast_eq_getElem]
      have htl : (L.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
      simp [htl]
    exact fan_shift_color (L.take (i + 1)) hvw hφ hun htake γ hvγ (hlast_eq ▸ hiγ)
  · push Not at hshared
    obtain ⟨α, hα⟩ := hv_miss
    let m := L.length - 1
    have hm_lt : m < L.length := by omega
    have hLm_miss : ∃ β : Fin k, colorMissingAt H k φ L[m] β := by
      refine hnb_miss L[m] ?_
      by_cases hm0 : m = 0
      · left; simp only [hm0, ← List.head_eq_getElem_zero hL.ne_nil, hL.head_eq]
      · right
        obtain ⟨c, hc, _⟩ := hL.colored_tail (m - 1) (by omega)
        have heq : m - 1 + 1 = m := by omega
        exact ⟨hL.adj _ (List.getElem_mem hm_lt), by simp [heq] at hc; simp [hc]⟩
    obtain ⟨β, hβ⟩ := hLm_miss
    have hαβ : α ≠ β := by
      rintro rfl; exact hshared m hm_lt α hα hβ
    have hnot_vβ : ¬ colorMissingAt H k φ v β := fun hvβ => hshared m hm_lt β hvβ hβ
    unfold colorMissingAt at hnot_vβ
    push Not at hnot_vβ
    obtain ⟨eβ, hv_eβ, hcol_eβ⟩ := hnot_vβ
    rcases eβ with ⟨esβ, hesβ⟩
    induction esβ using Sym2.ind with
    | _ a b =>
      -- Extract the neighbor u of v with edge (v, u) colored β
      have hex_u : ∃ (u : V) (hvu : H.Adj v u), φ ⟨s(v, u), hvu⟩ = some β := by
        rcases Sym2.mem_iff.mp hv_eβ with h | h
        · subst h; exact ⟨b, hesβ, hcol_eβ⟩
        · subst h
          have hba : H.Adj v a := hesβ.symm
          have hsub : (⟨s(v, a), hba⟩ : H.edgeSet) = ⟨s(a, v), hesβ⟩ := Subtype.ext Sym2.eq_swap
          rw [← hsub] at hcol_eβ
          exact ⟨a, hba, hcol_eβ⟩
      obtain ⟨u, hvu, hvu_β⟩ := hex_u
      -- u must lie in L by maximality of L.length
      have hu_mem : u ∈ L := by
        by_contra hu_not
        have hL' : IsVizingFan H k φ v w (L ++ [u]) := by
          have hne' : L ++ [u] ≠ [] := by simp
          refine ⟨hne', ?_, List.nodup_append.mpr ⟨hL.nodup, List.nodup_singleton u, fun x hx y hy hxy => by
            simp at hy; subst hy; subst hxy; exact hu_not hx⟩,
            fun y hy => by rcases List.mem_append.mp hy with h | h; exact hL.adj y h; simp at h; exact h ▸ hvu,
            fun i hi => ?_⟩
          · rw [List.head_append_of_ne_nil hL.ne_nil, hL.head_eq]
          · simp only [List.length_append, List.length_singleton] at hi
            by_cases hiL : i + 1 < L.length
            · obtain ⟨c, hc, hmc⟩ := hL.colored_tail i hiL
              refine ⟨c, ?_, ?_⟩
              · simpa [List.getElem_append_left hiL] using hc
              · simpa [List.getElem_append_left (by omega : i < L.length)] using hmc
            · have him : i = m := by omega
              subst him
              have hidx1 : (L ++ [u])[m + 1] = u := by
                have hml : m + 1 = L.length := by omega
                simp [List.getElem_append_right (le_of_eq hml.symm)]
              have hidx0 : (L ++ [u])[m] = L[m] := List.getElem_append_left hm_lt
              refine ⟨β, ?_, by rw [hidx0]; exact hβ⟩
              simpa [hidx1] using hvu_β
        have hnodup_le : (L ++ [u]).length ≤ Fintype.card V := by
          have := List.Nodup.length_le_card hL'.nodup
          exact this
        have hmem' : (L ++ [u]).length ∈ validLens :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), L ++ [u], hL', rfl⟩
        have hle := hmax_ge (L ++ [u]).length hmem'
        simp only [id_eq, List.length_append, List.length_singleton] at hle
        omega
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hu_mem
      have hj_ne0 : j ≠ 0 := by
        intro h0; subst h0
        have hw_eq : u = w := by rw [← hj_eq, ← List.head_eq_getElem_zero hL.ne_nil, hL.head_eq]
        subst hw_eq
        have : φ ⟨s(v, u), hvu⟩ = none := hun
        rw [this] at hvu_β; cases hvu_β
      have hj_nem : j ≠ m := by
        intro hjm; subst hjm
        rw [hj_eq] at hβ
        exact hβ ⟨s(v, u), hvu⟩ (Sym2.mem_mk_right _ _) hvu_β
      have hj_ge1 : 1 ≤ j := by omega
      have hj_ltm : j < m := by omega
      -- L[j - 1] also misses β
      have hLj1_β : colorMissingAt H k φ L[j - 1] β := by
        obtain ⟨c, hc, hmc⟩ := hL.colored_tail (j - 1) (by omega)
        have hsub : (⟨s(v, L[j - 1 + 1]), hL.adj _ (List.getElem_mem (by omega))⟩ : H.edgeSet) =
            ⟨s(v, u), hvu⟩ := by
          apply Subtype.ext; congr 1
          have : j - 1 + 1 = j := by omega
          simp [this, hj_eq]
        rw [hsub, hvu_β] at hc
        have hcb : c = β := (Option.some.inj hc).symm
        exact hcb ▸ hmc
      -- The three distinct vertices v, L[j - 1], L[m] all have degree ≤ 1 in kempeGraph H k φ α β
      let K := kempeGraph H k φ α β
      have hne_v_j1 : v ≠ L[j - 1] := H.ne_of_adj (hL.adj _ (List.getElem_mem (by omega)))
      have hne_v_m : v ≠ L[m] := H.ne_of_adj (hL.adj _ (List.getElem_mem hm_lt))
      have hne_j1_m : L[j - 1] ≠ L[m] := fun h => by
        have := (List.nodup_iff_injective_getElem.mp hL.nodup) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨m, hm_lt⟩) h
        have hv := congrArg Fin.val this; dsimp only at hv; omega
      have hnot_both : ¬ (K.Reachable v L[j - 1] ∧ K.Reachable v L[m]) :=
        deg_le_two_not_both_reachable (kempeGraph_degree_le_two hφ α β)
          hne_v_j1 hne_v_m hne_j1_m
          (kempeGraph_degree_le_one_of_missing hφ (Or.inl hα))
          (kempeGraph_degree_le_one_of_missing hφ (Or.inr hLj1_β))
          (kempeGraph_degree_le_one_of_missing hφ (Or.inr hβ))
      -- Helper: edges at v unchanged when v is not reachable from swap center z
      by_cases hr1 : K.Reachable v L[j - 1]
      · -- Subcase 2b: ¬ K.Reachable v L[m]; swap on component of L[m]
        have hnot_m : ¬ K.Reachable L[m] v := fun h => hnot_both ⟨hr1, h.symm⟩
        have hnot_m_j1 : ¬ K.Reachable L[m] L[j - 1] := fun h => hnot_m (h.trans hr1.symm)
        let φ' := kempeSwapComp H k φ α β L[m]
        have hφ'_prop : IsProperPartialEdgeColoring H k φ' := kempeSwapComp_proper hφ α β L[m]
        have hφ'_un : φ' ⟨s(v, w), hvw⟩ = none := kempeSwapComp_eq_none_iff.mpr hun
        have hφ'_vα : colorMissingAt H k φ' v α := kempeSwapComp_missing_outside hnot_m hα
        have hφ'_mα : colorMissingAt H k φ' L[m] α :=
          kempeSwapComp_missing_inside_left hαβ SimpleGraph.Reachable.rfl hβ
        have hL_still : IsVizingFan H k φ' v w L := by
          refine ⟨hL.ne_nil, hL.head_eq, hL.nodup, hL.adj, fun i hi => ?_⟩
          obtain ⟨c, hc, hmc⟩ := hL.colored_tail i hi
          have hcol' : φ' ⟨s(v, L[i + 1]), hL.adj _ (List.getElem_mem hi)⟩ = some c := by
            dsimp only [φ']; rw [kempeSwapComp_eq_outside hnot_m (Sym2.mem_mk_left _ _), hc]
          have hcα : c ≠ α := fun h => hα _ (Sym2.mem_mk_left _ _) (h ▸ hc)
          refine ⟨c, hcol', ?_⟩
          by_cases hcβ : c = β
          · subst hcβ
            have hi1_eq_j : i + 1 = j := by
              by_contra hne_ij
              have hne_vert : L[i + 1] ≠ u := by
                rw [← hj_eq]; intro h
                have := (List.nodup_iff_injective_getElem.mp hL.nodup) (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨j, hj_lt⟩) h
                exact hne_ij (congrArg Fin.val this)
              have hene : (⟨s(v, L[i + 1]), hL.adj _ (List.getElem_mem hi)⟩ : H.edgeSet) ≠ ⟨s(v, u), hvu⟩ := by
                intro h; have hv := congrArg Subtype.val h; dsimp only at hv; rw [Sym2.eq_iff] at hv
                rcases hv with ⟨_, h'⟩ | ⟨h', _⟩
                · exact hne_vert h'
                · exact H.ne_of_adj hvu h'
              exact hφ _ _ hene ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ c hc hvu_β
            have hi_eq : i = j - 1 := by omega
            subst hi_eq
            exact kempeSwapComp_missing_outside hnot_m_j1 hmc
          · exact kempeSwapComp_missing_inside_other hcα hcβ hmc
        have hlast_eq : L.getLast hL_still.ne_nil = L[m] := by
          rw [List.getLast_eq_getElem]
        obtain ⟨ψ, hψ_prop, hψ_ce⟩ := fan_shift_color L hvw hφ'_prop hφ'_un hL_still α hφ'_vα (hlast_eq ▸ hφ'_mα)
        exact ⟨ψ, hψ_prop, by rwa [kempeSwapComp_coloredEdges] at hψ_ce⟩
      · -- Subcase 2a: ¬ K.Reachable v L[j - 1]; swap on component of L[j - 1]
        have hnot_j1 : ¬ K.Reachable L[j - 1] v := fun h => hr1 h.symm
        let φ' := kempeSwapComp H k φ α β L[j - 1]
        have hφ'_prop : IsProperPartialEdgeColoring H k φ' := kempeSwapComp_proper hφ α β L[j - 1]
        have hφ'_un : φ' ⟨s(v, w), hvw⟩ = none := kempeSwapComp_eq_none_iff.mpr hun
        have hφ'_vα : colorMissingAt H k φ' v α := kempeSwapComp_missing_outside hnot_j1 hα
        have hφ'_j1α : colorMissingAt H k φ' L[j - 1] α :=
          kempeSwapComp_missing_inside_left hαβ SimpleGraph.Reachable.rfl hLj1_β
        have hLtake := isVizingFan_take hL (by omega : j - 1 < L.length)
        have htake_still : IsVizingFan H k φ' v w (L.take (j - 1 + 1)) := by
          refine ⟨hLtake.ne_nil, hLtake.head_eq, hLtake.nodup, hLtake.adj, fun i hi => ?_⟩
          have hi_lt_j : i + 1 < j := by
            have htl : (L.take (j - 1 + 1)).length = j := by rw [List.length_take_of_le (by omega)]; omega
            omega
          obtain ⟨c, hc, hmc⟩ := hLtake.colored_tail i hi
          have hcol' : φ' ⟨s(v, (L.take (j - 1 + 1))[i + 1]), hLtake.adj _ (List.getElem_mem hi)⟩ = some c := by
            dsimp only [φ']; rw [kempeSwapComp_eq_outside hnot_j1 (Sym2.mem_mk_left _ _), hc]
          have hcα : c ≠ α := fun h => hα _ (Sym2.mem_mk_left _ _) (h ▸ hc)
          have hcβ : c ≠ β := by
            intro hcb; subst hcb
            have hne_vert : (L.take (j - 1 + 1))[i + 1] ≠ u := by
              rw [List.getElem_take, ← hj_eq]; intro h
              have := (List.nodup_iff_injective_getElem.mp hL.nodup)
                (a₁ := ⟨i + 1, by omega⟩) (a₂ := ⟨j, hj_lt⟩) h
              have hv := congrArg Fin.val this; dsimp only at hv; omega
            have hene : (⟨s(v, (L.take (j - 1 + 1))[i + 1]), hLtake.adj _ (List.getElem_mem hi)⟩ : H.edgeSet) ≠
                ⟨s(v, u), hvu⟩ := by
              intro h; have hv := congrArg Subtype.val h; dsimp only at hv; rw [Sym2.eq_iff] at hv
              rcases hv with ⟨_, h'⟩ | ⟨h', _⟩
              · exact hne_vert h'
              · exact H.ne_of_adj hvu h'
            exact hφ _ _ hene ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ c hc hvu_β
          exact ⟨c, hcol', kempeSwapComp_missing_inside_other hcα hcβ hmc⟩
        have hlast_eq : (L.take (j - 1 + 1)).getLast htake_still.ne_nil = L[j - 1] := by
          rw [List.getLast_eq_getElem]
          have htl : (L.take (j - 1 + 1)).length = j := by rw [List.length_take_of_le (by omega)]; omega
          simp [htl]
        obtain ⟨ψ, hψ_prop, hψ_ce⟩ := fan_shift_color (L.take (j - 1 + 1)) hvw hφ'_prop hφ'_un
          htake_still α hφ'_vα (hlast_eq ▸ hφ'_j1α)
        exact ⟨ψ, hψ_prop, by rwa [kempeSwapComp_coloredEdges] at hψ_ce⟩

/-! ## Section 5: Class-1 Theorem for Independent Max-Degree Vertices & Theorem `thm:fanpeel` -/

/-- If the vertices of degree `D` in `H` (with `Δ(H) ≤ D`) form an independent set, then `H`
admits a proper `D`-edge coloring (proved unconditionally via `vizing_fan_lemma`). -/
theorem edge_coloring_of_maxDeg_indep {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    (hΔ : ∀ v : V, H.degree v ≤ D)
    (hindep : ∀ u v : V, H.degree u = D → H.degree v = D → ¬ H.Adj u v) :
    ∃ c : H.edgeSet → Fin D, IsProperEdgeColoring H D c := by
  let E₁ : Finset H.edgeSet := Finset.univ.filter (fun e : H.edgeSet => ∀ v : V, v ∈ e.1 → H.degree v < D)
  -- Phase 1: color all edges with no degree-D endpoint
  have hphase1 : ∀ (r : ℕ) (φ : H.edgeSet → Option (Fin D)),
      IsProperPartialEdgeColoring H D φ →
      coloredEdges H D φ ⊆ E₁ →
      E₁.card - (coloredEdges H D φ).card = r →
      ∃ ψ : H.edgeSet → Option (Fin D),
        IsProperPartialEdgeColoring H D ψ ∧ coloredEdges H D ψ = E₁ := by
    intro r
    induction r with
    | zero =>
      intro φ hφ hsub hr
      have hle := Finset.card_le_card hsub
      exact ⟨φ, hφ, Finset.eq_of_subset_of_card_le hsub (by omega)⟩
    | succ r ih =>
      intro φ hφ hsub hr
      have hne_sdiff : (E₁ \ coloredEdges H D φ).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]; omega
      obtain ⟨e₀, he₀⟩ := hne_sdiff
      have he₀_E1 : e₀ ∈ E₁ := (Finset.mem_sdiff.mp he₀).1
      have he₀_not : e₀ ∉ coloredEdges H D φ := (Finset.mem_sdiff.mp he₀).2
      have hun : φ e₀ = none := by
        simp only [coloredEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₀_not
        cases h : φ e₀ <;> simp [h] at he₀_not ⊢
      have he₀_lt : ∀ x : V, x ∈ e₀.1 → H.degree x < D := (Finset.mem_filter.mp he₀_E1).2
      rcases e₀ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ v w =>
        have hv_lt : H.degree v < D := he₀_lt v (Sym2.mem_mk_left v w)
        have hw_lt : H.degree w < D := he₀_lt w (Sym2.mem_mk_right v w)
        obtain ⟨ψ, hψ, hce⟩ := vizing_fan_lemma hφ hes hun
          (exists_colorMissingAt_of_degree_lt hv_lt) (fun y hy => by
            rcases hy with rfl | ⟨hvy, hcol⟩
            · exact exists_colorMissingAt_of_degree_lt hw_lt
            · have hmem : (⟨s(v, y), hvy⟩ : H.edgeSet) ∈ E₁ :=
                hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩)
              exact exists_colorMissingAt_of_degree_lt ((Finset.mem_filter.mp hmem).2 y (Sym2.mem_mk_right _ _)))
        have hsub' : coloredEdges H D ψ ⊆ E₁ := by
          rw [hce]; exact Finset.insert_subset he₀_E1 hsub
        have hcard' : (coloredEdges H D ψ).card = (coloredEdges H D φ).card + 1 := by
          rw [hce, Finset.card_insert_of_notMem he₀_not]
        exact ih ψ hψ hsub' (by omega)
  have h0_proper : IsProperPartialEdgeColoring H D (fun _ => none) := by
    intro _ _ _ _ _ h; cases h
  have h0_empty : coloredEdges H D (fun _ => none) = ∅ := by
    ext e; simp [coloredEdges]
  obtain ⟨φ₁, hφ₁, hce₁⟩ := hphase1 (E₁.card - (coloredEdges H D (fun _ => none)).card)
    (fun _ => none) h0_proper (by rw [h0_empty]; exact Finset.empty_subset _) rfl
  -- Phase 2: color remaining edges (each has a degree-D endpoint whose neighbors all have degree < D)
  have hphase2 : ∀ (r : ℕ) (φ : H.edgeSet → Option (Fin D)),
      IsProperPartialEdgeColoring H D φ →
      E₁ ⊆ coloredEdges H D φ →
      Fintype.card H.edgeSet - (coloredEdges H D φ).card = r →
      ∃ ψ : H.edgeSet → Option (Fin D),
        IsProperPartialEdgeColoring H D ψ ∧ ∀ e : H.edgeSet, (ψ e).isSome := by
    intro r
    induction r with
    | zero =>
      intro φ hφ _ hr
      have hcard_eq : (coloredEdges H D φ).card = (Finset.univ : Finset H.edgeSet).card := by
        have hle := Finset.card_le_card (Finset.subset_univ (coloredEdges H D φ))
        rw [Finset.card_univ] at hle ⊢; omega
      have hall := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_eq.ge
      refine ⟨φ, hφ, fun e => ?_⟩
      have he : e ∈ coloredEdges H D φ := hall ▸ Finset.mem_univ e
      exact (Finset.mem_filter.mp he).2
    | succ r ih =>
      intro φ hφ hsup hr
      have hne_sdiff : (Finset.univ \ coloredEdges H D φ).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
      obtain ⟨e₀, he₀⟩ := hne_sdiff
      have he₀_not : e₀ ∉ coloredEdges H D φ := (Finset.mem_sdiff.mp he₀).2
      have hun : φ e₀ = none := by
        simp only [coloredEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₀_not
        cases h : φ e₀ <;> simp [h] at he₀_not ⊢
      have hnot_E1 : e₀ ∉ E₁ := fun h => he₀_not (hsup h)
      simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hnot_E1
      obtain ⟨v, hv_mem, hv_ge⟩ := hnot_E1
      have hv_eq : H.degree v = D := le_antisymm (hΔ v) hv_ge
      rcases e₀ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        -- Orient the edge so the degree-D vertex is first
        have hex_orient : ∃ (w : V) (hvw : H.Adj v w), (⟨s(v, w), hvw⟩ : H.edgeSet) = ⟨s(a, b), hes⟩ := by
          rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
          · exact ⟨b, hes, rfl⟩
          · exact ⟨a, hes.symm, Subtype.ext Sym2.eq_swap⟩
        obtain ⟨w, hvw, hvw_eq⟩ := hex_orient
        have hun' : φ ⟨s(v, w), hvw⟩ = none := hvw_eq ▸ hun
        have hnb_lt : ∀ y : V, H.Adj v y → H.degree y < D := fun y hvy =>
          lt_of_le_of_ne (hΔ y) (fun hyeq => hindep v y hv_eq hyeq hvy)
        obtain ⟨ψ, hψ, hce⟩ := vizing_fan_lemma hφ hvw hun'
          (exists_colorMissingAt_of_uncolored (hΔ v) (Sym2.mem_mk_left v w) hun')
          (fun y hy => by
            rcases hy with h | ⟨hvy, _⟩
            · rw [h]; exact exists_colorMissingAt_of_degree_lt (hnb_lt w hvw)
            · exact exists_colorMissingAt_of_degree_lt (hnb_lt y hvy))
        have hsup' : E₁ ⊆ coloredEdges H D ψ := by
          rw [hce]; exact hsup.trans (Finset.subset_insert _ _)
        have hcard' : (coloredEdges H D ψ).card = (coloredEdges H D φ).card + 1 := by
          rw [hce, hvw_eq, Finset.card_insert_of_notMem he₀_not]
        exact ih ψ hψ hsup' (by omega)
  obtain ⟨ψ, hψ, hall⟩ := hphase2 (Fintype.card H.edgeSet - (coloredEdges H D φ₁).card)
    φ₁ hφ₁ (by rw [hce₁]) rfl
  refine ⟨fun e => (ψ e).get (hall e), fun e₁ e₂ hne hinc heq => ?_⟩
  dsimp only at heq
  have h1 : ψ e₁ = some ((ψ e₁).get (hall e₁)) := (Option.some_get (hall e₁)).symm
  have h2 : ψ e₂ = some ((ψ e₁).get (hall e₁)) := by rw [heq]; exact (Option.some_get (hall e₂)).symm
  exact hψ e₁ e₂ hne hinc _ h1 h2

/-- A finset of edges `M ⊆ H.edgeSet` is a matching if distinct edges in `M` are vertex-disjoint. -/
def IsEdgeMatching (H : SimpleGraph V) (M : Finset H.edgeSet) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁.1 → v ∉ e₂.1

/-- Deleting a finset of edges `M` from `H`. -/
def deleteEdges (H : SimpleGraph V) (M : Finset H.edgeSet) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ ∀ e ∈ M, e.1 ≠ s(u, v)
  symm := ⟨fun _ _ ⟨h, hm⟩ => ⟨h.symm, fun e he hEq => hm e he (hEq.trans Sym2.eq_swap)⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => H.loopless.irrefl u h⟩

instance instDecidableRelDeleteEdges (H : SimpleGraph V) [DecidableRel H.Adj]
    (M : Finset H.edgeSet) : DecidableRel (deleteEdges H M).Adj :=
  fun u v => inferInstanceAs (Decidable (H.Adj u v ∧ ∀ e ∈ M, e.1 ≠ s(u, v)))

theorem deleteEdges_degree_le (H : SimpleGraph V) [DecidableRel H.Adj] (M : Finset H.edgeSet) (v : V) :
    (deleteEdges H M).degree v ≤ H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw => by
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.1

theorem deleteEdges_degree_lt_of_mem (H : SimpleGraph V) [DecidableRel H.Adj] (M : Finset H.edgeSet)
    {v : V} {e : H.edgeSet} (he : e ∈ M) (hv : v ∈ e.1) :
    (deleteEdges H M).degree v < H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw => ?_, ?_⟩)
  · rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.1
  · rcases e with ⟨es, hes⟩
    induction es using Sym2.ind with
    | _ a b =>
      intro heq
      rcases Sym2.mem_iff.mp hv with h | h
      · rw [h] at heq
        have hb : b ∈ (deleteEdges H M).neighborFinset a := by
          rw [heq, SimpleGraph.mem_neighborFinset]; exact hes
        exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hb).2 ⟨s(a, b), hes⟩ he rfl
      · rw [h] at heq
        have ha : a ∈ (deleteEdges H M).neighborFinset b := by
          rw [heq, SimpleGraph.mem_neighborFinset]; exact hes.symm
        exact ((SimpleGraph.mem_neighborFinset _ _ _).mp ha).2 ⟨s(a, b), hes⟩ he Sym2.eq_swap

/-- A maximal matching of `(H - B) - Forb` (edges of `H` avoiding vertices `B` and edges `Forb`). -/
def IsMaximalMatchingAvoiding (H : SimpleGraph V) (B : Finset V) (Forb : Finset H.edgeSet)
    (M' : Finset H.edgeSet) : Prop :=
  IsEdgeMatching H M' ∧
  (∀ e ∈ M', ∀ v : V, v ∈ e.1 → v ∉ B) ∧
  (∀ e ∈ M', e ∉ Forb) ∧
  (∀ u v : V, (huv : H.Adj u v) → u ∉ B → v ∉ B → (⟨s(u, v), huv⟩ : H.edgeSet) ∉ Forb →
    (∃ e ∈ M', u ∈ e.1) ∨ (∃ e ∈ M', v ∈ e.1))

/-- Every `(H, B, Forb)` admits a maximal matching avoiding `B` and `Forb`. -/
theorem exists_maximal_matching_avoiding (H : SimpleGraph V) [DecidableRel H.Adj]
    (B : Finset V) (Forb : Finset H.edgeSet) :
    ∃ M' : Finset H.edgeSet, IsMaximalMatchingAvoiding H B Forb M' := by
  classical
  let valid : Finset (Finset H.edgeSet) := Finset.univ.filter fun M =>
    IsEdgeMatching H M ∧ (∀ e ∈ M, ∀ v : V, v ∈ e.1 → v ∉ B) ∧ (∀ e ∈ M, e ∉ Forb)
  have hemp : ∅ ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    refine ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨M', hM'_mem, hM'_max⟩ := Finset.exists_max_image valid Finset.card ⟨∅, hemp⟩
  obtain ⟨hm_match, hm_B, hm_F⟩ := (Finset.mem_filter.mp hM'_mem).2
  refine ⟨M', hm_match, hm_B, hm_F, fun u v huv huB hvB hF => ?_⟩
  by_contra huncov
  push Not at huncov
  obtain ⟨hu_un, hv_un⟩ := huncov
  let e0 : H.edgeSet := ⟨s(u, v), huv⟩
  have he0_not : e0 ∉ M' := fun h => hu_un e0 h (Sym2.mem_mk_left u v)
  have hvalid' : insert e0 M' ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro e₁ he₁ e₂ he₂ hne z hz₁ hz₂
      rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
      · exact hne rfl
      · rcases Sym2.mem_iff.mp hz₁ with rfl | rfl
        · exact hu_un e₂ h2 hz₂
        · exact hv_un e₂ h2 hz₂
      · rcases Sym2.mem_iff.mp hz₂ with rfl | rfl
        · exact hu_un e₁ h1 hz₁
        · exact hv_un e₁ h1 hz₁
      · exact hm_match e₁ h1 e₂ h2 hne z hz₁ hz₂
    · intro e he z hz
      rcases Finset.mem_insert.mp he with rfl | h
      · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      · exact hm_B e h z hz
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | h
      · exact hF
      · exact hm_F e h
  have hle := hM'_max (insert e0 M') hvalid'
  rw [Finset.card_insert_of_notMem he0_not] at hle
  omega

/-- **Paper Theorem `thm:fanpeel` (Fan-peeling for `|M| = 1`)**:
Let `D ≥ 3`, `Δ(H) ≤ D`, `d_H(v₀) ≤ D - 1`, `xy ∈ E(H)` with `x, y ∉ N_H[v₀]`, and let `M'` be any
maximal matching of `H - {v₀, x, y}`. Put `M_c = {xy} ∪ M'`. Then:
1. `M_c` is a matching of `H`;
2. The degree-`D` vertices of `H - M_c` form an independent set;
3. `H - M_c` admits a proper `D`-edge coloring;
4. `H` admits a proper `(D + 1)`-edge coloring rainbow on `δ_H(v₀) ∪ {xy}`. -/
theorem paper_fanpeel {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ} (hD : 3 ≤ D)
    (hΔ : ∀ v : V, H.degree v ≤ D)
    {v₀ x y : V} (hv₀ : H.degree v₀ ≤ D - 1) (hxy : H.Adj x y)
    (hx0 : x ≠ v₀) (hy0 : y ≠ v₀) (hx_nadj : ¬ H.Adj v₀ x) (hy_nadj : ¬ H.Adj v₀ y)
    {M' : Finset H.edgeSet} (hM' : IsMaximalMatchingAvoiding H {v₀, x, y} ∅ M') :
    let exy : H.edgeSet := ⟨s(x, y), hxy⟩
    let Mc : Finset H.edgeSet := insert exy M'
    let starPlus : Finset H.edgeSet := insert exy (Finset.univ.filter (fun e : H.edgeSet => v₀ ∈ e.1))
    IsEdgeMatching H Mc ∧
    (∀ u v : V, (deleteEdges H Mc).degree u = D → (deleteEdges H Mc).degree v = D →
      ¬ (deleteEdges H Mc).Adj u v) ∧
    (∃ c' : (deleteEdges H Mc).edgeSet → Fin D, IsProperEdgeColoring (deleteEdges H Mc) D c') ∧
    (∃ c : H.edgeSet → Fin (D + 1), IsProperEdgeColoring H (D + 1) c ∧ IsRainbowOn H (D + 1) starPlus c) := by
  intro exy Mc starPlus
  obtain ⟨hm_match, hm_B, _, hm_max⟩ := hM'
  have hMc_match : IsEdgeMatching H Mc := by
    intro e₁ he₁ e₂ he₂ hne z hz₁ hz₂
    rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
    · exact hne rfl
    · have hzB : z ∈ ({v₀, x, y} : Finset V) := by
        rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> simp
      exact hm_B e₂ h2 z hz₂ hzB
    · have hzB : z ∈ ({v₀, x, y} : Finset V) := by
        rcases Sym2.mem_iff.mp hz₂ with rfl | rfl <;> simp
      exact hm_B e₁ h1 z hz₁ hzB
    · exact hm_match e₁ h1 e₂ h2 hne z hz₁ hz₂
  have hMc_Δ : ∀ v : V, (deleteEdges H Mc).degree v ≤ D :=
    fun v => (deleteEdges_degree_le H Mc v).trans (hΔ v)
  have hMc_indep : ∀ u v : V, (deleteEdges H Mc).degree u = D → (deleteEdges H Mc).degree v = D →
      ¬ (deleteEdges H Mc).Adj u v := by
    intro u v huD hvD hadj
    have hnotB : ∀ z : V, (deleteEdges H Mc).degree z = D → z ∉ ({v₀, x, y} : Finset V) := by
      intro z hzD hzB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
      rcases hzB with h | h | h
      · rw [h] at hzD; have := deleteEdges_degree_le H Mc v₀; omega
      · rw [h] at hzD
        have hlt := deleteEdges_degree_lt_of_mem H Mc (Finset.mem_insert_self exy M') (Sym2.mem_mk_left x y)
        have := hΔ x; omega
      · rw [h] at hzD
        have hlt := deleteEdges_degree_lt_of_mem H Mc (Finset.mem_insert_self exy M') (Sym2.mem_mk_right x y)
        have := hΔ y; omega
    have hnotM' : ∀ z : V, (deleteEdges H Mc).degree z = D → ∀ e ∈ M', z ∉ e.1 := by
      intro z hzD e he hz
      have hlt := deleteEdges_degree_lt_of_mem H Mc (Finset.mem_insert_of_mem he) hz
      have := hΔ z; omega
    rcases hm_max u v hadj.1 (hnotB u huD) (hnotB v hvD) (Finset.notMem_empty _) with
      ⟨e, he, hu⟩ | ⟨e, he, hv⟩
    · exact hnotM' u huD e he hu
    · exact hnotM' v hvD e he hv
  have hcol_del : ∃ c' : (deleteEdges H Mc).edgeSet → Fin D,
      IsProperEdgeColoring (deleteEdges H Mc) D c' :=
    edge_coloring_of_maxDeg_indep hMc_Δ hMc_indep
  obtain ⟨c', hc'⟩ := hcol_del
  -- Extend c' to H using color D on Mc
  have hlift : ∀ e : H.edgeSet, e ∉ Mc → e.1 ∈ (deleteEdges H Mc).edgeSet := by
    rintro ⟨es, hes⟩ hnot
    induction es using Sym2.ind with
    | _ a b =>
      refine ⟨hes, fun e' he' hEq => hnot ?_⟩
      have : (⟨s(a, b), hes⟩ : H.edgeSet) = e' := Subtype.ext hEq.symm
      rwa [this]
  let c : H.edgeSet → Fin (D + 1) := fun e =>
    if h : e ∈ Mc then Fin.last D else (c' ⟨e.1, hlift e h⟩).castSucc
  have hc_prop : IsProperEdgeColoring H (D + 1) c := by
    intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩ hcol
    dsimp [c] at hcol
    split_ifs at hcol with h1 h2 h2
    · exact hMc_match e₁ h1 e₂ h2 hne v hv₁ hv₂
    · have hv := congrArg Fin.val hcol; simp at hv; have := (c' ⟨e₂.1, hlift e₂ h2⟩).isLt; omega
    · have hv := congrArg Fin.val hcol; simp at hv; have := (c' ⟨e₁.1, hlift e₁ h1⟩).isLt; omega
    · have hc_eq : c' ⟨e₁.1, hlift e₁ h1⟩ = c' ⟨e₂.1, hlift e₂ h2⟩ := Fin.castSucc_inj.mp hcol
      have hne' : (⟨e₁.1, hlift e₁ h1⟩ : (deleteEdges H Mc).edgeSet) ≠ ⟨e₂.1, hlift e₂ h2⟩ :=
        fun h => hne (Subtype.ext (congrArg (Subtype.val : (deleteEdges H Mc).edgeSet → Sym2 V) h))
      exact hc' _ _ hne' ⟨v, hv₁, hv₂⟩ hc_eq
  have hv0_not_Mc : ∀ e : H.edgeSet, v₀ ∈ e.1 → e ∉ Mc := by
    intro e hv0 heMc
    rcases Finset.mem_insert.mp heMc with rfl | heM'
    · rcases Sym2.mem_iff.mp hv0 with h | h
      · exact hx0 h.symm
      · exact hy0 h.symm
    · exact hm_B e heM' v₀ hv0 (by simp)
  have hc_rain : IsRainbowOn H (D + 1) starPlus c := by
    intro e₁ he₁ e₂ he₂ hcol
    rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
    · rfl
    · exfalso
      have hnot2 : e₂ ∉ Mc := hv0_not_Mc e₂ (Finset.mem_filter.mp h2).2
      have h1in : exy ∈ Mc := Finset.mem_insert_self exy M'
      dsimp only [c] at hcol
      rw [dite_eq_left_of_eq_true (eq_true h1in), dite_eq_right_of_eq_false (eq_false hnot2)] at hcol
      have hv := congrArg Fin.val hcol; simp at hv
      have := (c' ⟨e₂.1, hlift e₂ hnot2⟩).isLt; omega
    · exfalso
      have hnot1 : e₁ ∉ Mc := hv0_not_Mc e₁ (Finset.mem_filter.mp h1).2
      have h2in : exy ∈ Mc := Finset.mem_insert_self exy M'
      dsimp only [c] at hcol
      rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true h2in)] at hcol
      have hv := congrArg Fin.val hcol; simp at hv
      have := (c' ⟨e₁.1, hlift e₁ hnot1⟩).isLt; omega
    · by_contra hne
      exact hc_prop e₁ e₂ hne ⟨v₀, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩ hcol
  exact ⟨hMc_match, hMc_indep, ⟨c', hc'⟩, ⟨c, hc_prop, hc_rain⟩⟩

/-- **Corollary of Theorem `thm:fanpeel`**: Every member `(H, J) ∈ A_D` with `D ≥ 3` and `|M| = 1`
admits a proper `(D + 1)`-edge coloring rainbow on `J`. -/
theorem paper_fanpeel_aux_corollary {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ} (hD : 3 ≤ D)
    {v₀ : V} {J : Finset H.edgeSet}
    (hmem : IsAuxiliaryClassMember H D v₀ J) (hp1 : (auxMatching H v₀ J).card = 1) :
    ∃ c : H.edgeSet → Fin (D + 1), IsProperEdgeColoring H (D + 1) c ∧ IsRainbowOn H (D + 1) J c := by
  obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hp1
  have he₀_in_M : e₀ ∈ auxMatching H v₀ J := he₀_eq ▸ Finset.mem_singleton_self e₀
  have he₀_J : e₀ ∈ J := (Finset.mem_filter.mp he₀_in_M).1
  have hv₀_not : v₀ ∉ e₀.1 := (Finset.mem_filter.mp he₀_in_M).2
  have hdeg_v₀ : H.degree v₀ ≤ D - 1 := by have := aux_card_matching hmem; omega
  have hΔ : ∀ v : V, H.degree v ≤ D := fun v => (H.degree_le_maxDegree v).trans hmem.maxDegree_bound
  rcases e₀ with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ x y =>
    have hx0 : x ≠ v₀ := fun h => hv₀_not (h ▸ Sym2.mem_mk_left x y)
    have hy0 : y ≠ v₀ := fun h => hv₀_not (h ▸ Sym2.mem_mk_right x y)
    have hnot_adj : ∀ z : V, z ∈ s(x, y) → ¬ H.Adj v₀ z := by
      intro z hz hadj
      have hz0 : z ≠ v₀ := fun h => hv₀_not (h ▸ hz)
      have he_star : (⟨s(v₀, z), hadj⟩ : H.edgeSet) ∈ J := hmem.star_subset _ (Sym2.mem_mk_left v₀ z)
      have huniq := (hmem.exact_coverage z hz0).unique ⟨he_star, Sym2.mem_mk_right v₀ z⟩ ⟨he₀_J, hz⟩
      exact hv₀_not (huniq ▸ Sym2.mem_mk_left v₀ z)
    obtain ⟨M', hM'⟩ := exists_maximal_matching_avoiding H {v₀, x, y} ∅
    have hres := paper_fanpeel hD hΔ hdeg_v₀ hes hx0 hy0
      (hnot_adj x (Sym2.mem_mk_left x y)) (hnot_adj y (Sym2.mem_mk_right x y)) hM'
    obtain ⟨c, hc_prop, hc_rain⟩ := hres.2.2.2
    have hJ_eq : J = insert ⟨s(x, y), hes⟩ (Finset.univ.filter (fun e : H.edgeSet => v₀ ∈ e.1)) := by
      ext e
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro heJ
        by_cases hv : v₀ ∈ e.1
        · exact Or.inr hv
        · left
          have : e ∈ auxMatching H v₀ J := Finset.mem_filter.mpr ⟨heJ, hv⟩
          rw [he₀_eq, Finset.mem_singleton] at this; exact this
      · rintro (rfl | hv)
        · exact he₀_J
        · exact hmem.star_subset e hv
    exact ⟨c, hc_prop, hJ_eq ▸ hc_rain⟩

/-- **Complete statement of Theorem `thm:fanpeel` and its `|M| = 1` corollary:**
Combines (1) `M_c` is a matching, (2) degree-`D` vertices of `H - M_c` form an independent set,
(3) `H - M_c` admits a proper `D`-edge coloring, (4) *every* proper `D`-edge coloring `c'` of
`H - M_c`, extended by color `D` (`Fin.last D`) on `M_c`, gives a proper `(D + 1)`-edge coloring
of `H` that is rainbow on `δ_H(v₀) ∪ {xy}`, and (5) every member `(H, J) ∈ A_D` with `|M| = 1`
admits a proper `(D + 1)`-edge coloring rainbow on `J`. -/
theorem paper_fanpeel_full {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ} (hD : 3 ≤ D) :
    (∀ (_hΔ : ∀ v : V, H.degree v ≤ D)
      {v₀ x y : V} (_hv₀ : H.degree v₀ ≤ D - 1) (hxy : H.Adj x y)
      (_hx0 : x ≠ v₀) (_hy0 : y ≠ v₀) (_hx_nadj : ¬ H.Adj v₀ x) (_hy_nadj : ¬ H.Adj v₀ y)
      {M' : Finset H.edgeSet} (_hM' : IsMaximalMatchingAvoiding H {v₀, x, y} ∅ M'),
      let exy : H.edgeSet := ⟨s(x, y), hxy⟩
      let Mc : Finset H.edgeSet := insert exy M'
      let starPlus : Finset H.edgeSet := insert exy (Finset.univ.filter (fun e : H.edgeSet => v₀ ∈ e.1))
      IsEdgeMatching H Mc ∧
      (∀ u v : V, (deleteEdges H Mc).degree u = D → (deleteEdges H Mc).degree v = D →
        ¬ (deleteEdges H Mc).Adj u v) ∧
      (∃ c' : (deleteEdges H Mc).edgeSet → Fin D, IsProperEdgeColoring (deleteEdges H Mc) D c') ∧
      (∀ c' : (deleteEdges H Mc).edgeSet → Fin D, IsProperEdgeColoring (deleteEdges H Mc) D c' →
        ∃ c : H.edgeSet → Fin (D + 1),
          (∀ e ∈ Mc, c e = Fin.last D) ∧
          (∀ (e : H.edgeSet) (he : e.1 ∈ (deleteEdges H Mc).edgeSet),
            c e = (c' ⟨e.1, he⟩).castSucc) ∧
          IsProperEdgeColoring H (D + 1) c ∧
          IsRainbowOn H (D + 1) starPlus c)) ∧
    (∀ {v₀ : V} {J : Finset H.edgeSet},
      IsAuxiliaryClassMember H D v₀ J → (auxMatching H v₀ J).card = 1 →
      ∃ c : H.edgeSet → Fin (D + 1),
        IsProperEdgeColoring H (D + 1) c ∧ IsRainbowOn H (D + 1) J c) := by
  refine ⟨?_, fun hmem hp1 => paper_fanpeel_aux_corollary hD hmem hp1⟩
  intro hΔ v₀ x y hv₀ hxy hx0 hy0 hx_nadj hy_nadj M' hM' exy Mc starPlus
  have hbase := paper_fanpeel hD hΔ hv₀ hxy hx0 hy0 hx_nadj hy_nadj hM'
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, ?_⟩
  intro c' hc'
  obtain ⟨_, hm_B, _, _⟩ := hM'
  have hMc_match : IsEdgeMatching H Mc := hbase.1
  have hlift : ∀ e : H.edgeSet, e ∉ Mc → e.1 ∈ (deleteEdges H Mc).edgeSet := by
    rintro ⟨es, hes⟩ hnot
    induction es using Sym2.ind with
    | _ a b =>
      refine ⟨hes, fun e' he' hEq => hnot ?_⟩
      have : (⟨s(a, b), hes⟩ : H.edgeSet) = e' := Subtype.ext hEq.symm
      rwa [this]
  have hnotMc_of_del : ∀ (e : H.edgeSet), e.1 ∈ (deleteEdges H Mc).edgeSet → e ∉ Mc := by
    rintro ⟨es, hes⟩ hdel hmem
    induction es using Sym2.ind with
    | _ a b => exact hdel.2 ⟨s(a, b), hes⟩ hmem rfl
  let c : H.edgeSet → Fin (D + 1) := fun e =>
    if h : e ∈ Mc then Fin.last D else (c' ⟨e.1, hlift e h⟩).castSucc
  have hc_Mc : ∀ e ∈ Mc, c e = Fin.last D := fun e he => by
    dsimp only [c]; exact dite_eq_left_of_eq_true (eq_true he)
  have hc_del : ∀ (e : H.edgeSet) (he : e.1 ∈ (deleteEdges H Mc).edgeSet),
      c e = (c' ⟨e.1, he⟩).castSucc := by
    intro e he
    have hnot : e ∉ Mc := hnotMc_of_del e he
    dsimp only [c]
    exact dite_eq_right_of_eq_false (eq_false hnot)
  have hc_prop : IsProperEdgeColoring H (D + 1) c := by
    intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩ hcol
    dsimp only [c] at hcol
    split_ifs at hcol with h1 h2 h2
    · exact hMc_match e₁ h1 e₂ h2 hne v hv₁ hv₂
    · have hv := congrArg Fin.val hcol; simp at hv
      have := (c' ⟨e₂.1, hlift e₂ h2⟩).isLt; omega
    · have hv := congrArg Fin.val hcol; simp at hv
      have := (c' ⟨e₁.1, hlift e₁ h1⟩).isLt; omega
    · have hc_eq : c' ⟨e₁.1, hlift e₁ h1⟩ = c' ⟨e₂.1, hlift e₂ h2⟩ := Fin.castSucc_inj.mp hcol
      have hne' : (⟨e₁.1, hlift e₁ h1⟩ : (deleteEdges H Mc).edgeSet) ≠ ⟨e₂.1, hlift e₂ h2⟩ :=
        fun h => hne (Subtype.ext (congrArg (Subtype.val : (deleteEdges H Mc).edgeSet → Sym2 V) h))
      exact hc' _ _ hne' ⟨v, hv₁, hv₂⟩ hc_eq
  have hv0_not_Mc : ∀ e : H.edgeSet, v₀ ∈ e.1 → e ∉ Mc := by
    intro e hv0 heMc
    rcases Finset.mem_insert.mp heMc with rfl | heM'
    · rcases Sym2.mem_iff.mp hv0 with h | h
      · exact hx0 h.symm
      · exact hy0 h.symm
    · exact hm_B e heM' v₀ hv0 (by simp)
  have hc_rain : IsRainbowOn H (D + 1) starPlus c := by
    intro e₁ he₁ e₂ he₂ hcol
    rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
    · rfl
    · exfalso
      have hnot2 : e₂ ∉ Mc := hv0_not_Mc e₂ (Finset.mem_filter.mp h2).2
      have h1in : exy ∈ Mc := Finset.mem_insert_self exy M'
      dsimp only [c] at hcol
      rw [dite_eq_left_of_eq_true (eq_true h1in), dite_eq_right_of_eq_false (eq_false hnot2)] at hcol
      have hv := congrArg Fin.val hcol; simp at hv
      have := (c' ⟨e₂.1, hlift e₂ hnot2⟩).isLt; omega
    · exfalso
      have hnot1 : e₁ ∉ Mc := hv0_not_Mc e₁ (Finset.mem_filter.mp h1).2
      have h2in : exy ∈ Mc := Finset.mem_insert_self exy M'
      dsimp only [c] at hcol
      rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true h2in)] at hcol
      have hv := congrArg Fin.val hcol; simp at hv
      have := (c' ⟨e₁.1, hlift e₁ hnot1⟩).isLt; omega
    · by_contra hne
      exact hc_prop e₁ e₂ hne ⟨v₀, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩ hcol
  exact ⟨c, hc_Mc, hc_del, hc_prop, hc_rain⟩

/-! ## Section 6: Lemma `lem:forestpeel` (Peeling with `|M| = 2`) -/

/-- **Paper Lemma `lem:forestpeel` (Peeling with `|M| = 2`)**:
Let `(H, J) ∈ A_D` with center `v₀` and `M = {x₁y₁, e₂}` (`x₁y₁ ≠ e₂`). Let `M₁'` be any maximal
matching of `H - {v₀, x₁, y₁} - e₂`, and set `M_D = {x₁y₁} ∪ M₁'`. Then `M_D` is a matching of `H`,
and the only edge of `H - M_D` that can join two vertices of degree `D` in `H - M_D` is `e₂`. -/
theorem paper_forestpeel {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    {v₀ : V} {J : Finset H.edgeSet}
    (hmem : IsAuxiliaryClassMember H D v₀ J)
    {x₁ y₁ : V} (hxy : H.Adj x₁ y₁) (e₂ : H.edgeSet)
    (hne : (⟨s(x₁, y₁), hxy⟩ : H.edgeSet) ≠ e₂)
    (hM_eq : auxMatching H v₀ J = {⟨s(x₁, y₁), hxy⟩, e₂})
    {M₁' : Finset H.edgeSet} (hM₁' : IsMaximalMatchingAvoiding H {v₀, x₁, y₁} {e₂} M₁') :
    let e₁ : H.edgeSet := ⟨s(x₁, y₁), hxy⟩
    let MD : Finset H.edgeSet := insert e₁ M₁'
    IsEdgeMatching H MD ∧
    ∀ u v : V, (deleteEdges H MD).Adj u v →
      (deleteEdges H MD).degree u = D → (deleteEdges H MD).degree v = D →
      s(u, v) = e₂.1 := by
  intro e₁ MD
  obtain ⟨hm_match, hm_B, _, hm_max⟩ := hM₁'
  have hΔ : ∀ v : V, H.degree v ≤ D := fun v => (H.degree_le_maxDegree v).trans hmem.maxDegree_bound
  have hdeg_v₀ : H.degree v₀ < D := by
    have hcard := aux_card_matching hmem
    rw [hM_eq, Finset.card_pair hne] at hcard; omega
  have hMD_match : IsEdgeMatching H MD := by
    intro a ha b hb hab z hza hzb
    rcases Finset.mem_insert.mp ha with rfl | h1 <;> rcases Finset.mem_insert.mp hb with rfl | h2
    · exact hab rfl
    · have hzB : z ∈ ({v₀, x₁, y₁} : Finset V) := by
        rcases Sym2.mem_iff.mp hza with rfl | rfl <;> simp
      exact hm_B b h2 z hzb hzB
    · have hzB : z ∈ ({v₀, x₁, y₁} : Finset V) := by
        rcases Sym2.mem_iff.mp hzb with rfl | rfl <;> simp
      exact hm_B a h1 z hza hzB
    · exact hm_match a h1 b h2 hab z hza hzb
  refine ⟨hMD_match, fun u v hadj huD hvD => ?_⟩
  have hnotB : ∀ z : V, (deleteEdges H MD).degree z = D → z ∉ ({v₀, x₁, y₁} : Finset V) := by
    intro z hzD hzB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
    rcases hzB with h | h | h
    · rw [h] at hzD; have := deleteEdges_degree_le H MD v₀; omega
    · rw [h] at hzD
      have hlt := deleteEdges_degree_lt_of_mem H MD (Finset.mem_insert_self e₁ M₁') (Sym2.mem_mk_left x₁ y₁)
      have := hΔ x₁; omega
    · rw [h] at hzD
      have hlt := deleteEdges_degree_lt_of_mem H MD (Finset.mem_insert_self e₁ M₁') (Sym2.mem_mk_right x₁ y₁)
      have := hΔ y₁; omega
  have hnotM₁' : ∀ z : V, (deleteEdges H MD).degree z = D → ∀ e ∈ M₁', z ∉ e.1 := by
    intro z hzD e he hz
    have hlt := deleteEdges_degree_lt_of_mem H MD (Finset.mem_insert_of_mem he) hz
    have := hΔ z; omega
  by_contra hne_e2
  have hnotF : (⟨s(u, v), hadj.1⟩ : H.edgeSet) ∉ ({e₂} : Finset H.edgeSet) := by
    rw [Finset.mem_singleton]; intro h; exact hne_e2 (congrArg Subtype.val h)
  rcases hm_max u v hadj.1 (hnotB u huD) (hnotB v hvD) hnotF with ⟨e, he, hu⟩ | ⟨e, he, hv⟩
  · exact hnotM₁' u huD e he hu
  · exact hnotM₁' v hvD e he hv

end PartialColoring
end VizingTotal
