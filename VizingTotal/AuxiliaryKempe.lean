/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import VizingTotal.Basic
public import VizingTotal.MobiusFrobenius
public import VizingTotal.IndependentSeedBarrier

import Mathlib.Tactic
import VizingTotal.DeltaSeparation

/-!
# Proposition 2.1 (Auxiliary Class $\mathcal{A}_D$ & Kempe Distance 2) & Theorem 3.1 Witnesses (`VizingTotal.AuxiliaryKempe`)

Formalizes:
1. **Proposition 2.1(1)–(2)** (`IsAuxiliaryClassMember`, `aux_card_matching`, `aux_card_verts_eq`,
   `aux_p_zero_rainbow_of_edgeColoring`, `aux_edge_monotonicity`): Exact Lean 4 formalization of
   Chen & Shan's auxiliary class $\mathcal{A}_D$ (`TotalColoring/AuxiliaryClass.lean`, `s + p = D`,
   `2 ≤ s ≤ D`, `exact_coverage`), unconditional $|M| = 0$ rainbow theorem, and edge-monotonicity.
2. **Proposition 2.1(3)** (`IsProperEdgeColoring`, `IsRainbowOn`, `IsKempeClosed`, `kempeFlip`,
   `kempeFlip_proper`, `auxCexGraph`, `auxCexPsi`, `auxCexPsi_no_one_step_kempe_rainbow`,
   `auxCexPsi_two_step_kempe_rainbow`, `kempe_dist_eq_two_counterexample`): Exact refutation of the
   universal $\le 1$ Kempe-swap bound at $(D=3, s=2, p=1)$ on the 5-vertex, 7-edge maximal witness
   $J = \{(0,1), (0,2), (3,4)\}$, $\psi = (0, 1, 0, 2, 3, 3, 2)$ — proving NO single Kempe swap
   (indeed no flip of any union of Kempe components) makes $J$ rainbow, while an explicit 2-step
   Kempe sequence achieves rainbow $(1, 2, 0, 2, 3, 3, 1)$.
3. **Theorem 3.1 Witnesses** (`m8_stratum_iv_witness`, `PrismL10`, `prismL10_alphaTotal_eq_six`,
   `prismL10_chi_f_eq_25_6`, `prismL10_stratum_iii_witness`, `n7_regular_degree_even`, and all six
   regular $n = 7$ graphs `E_7`, `C_7`, `C_3 ⊔ C_4`, `Comp C_7`, `Comp (C_3 ⊔ C_4)`, `K_7`):
   certifying $M_8$ as a conformable Stratum-IV witness ($\chi_f'' = 4 < 5 = \chi''$), $L_{10}$
   as a conformable cubic Stratum-III witness ($\alpha(T(L_{10})) = 6$, $\chi_f'' = 25/6 > 4$,
   Type 2), and zero regular LP gap at $n = 7$.
-/

@[expose] public section

namespace VizingTotal

open Finset

/-! ## Section 1: Proposition 2.1(1)–(2) — Chen–Shan Auxiliary Class $\mathcal{A}_D$ -/

section AuxiliaryClass

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact Chen–Shan `IsAuxiliaryClassMember` (`TotalColoring/AuxiliaryClass.lean`):
a graph `H`, parameter `D`, center vertex `v₀`, and distinguished edge set `J` of size `D`
containing the star `δ_H(v₀)` (with `2 ≤ d_H(v₀) ≤ D`) such that every vertex `v ≠ v₀`
is incident to a unique edge of `J`. -/
structure IsAuxiliaryClassMember (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (v₀ : V) (J : Finset H.edgeSet) : Prop where
  maxDegree_bound : H.maxDegree ≤ D
  card_distinguished : J.card = D
  center_degree_lower : 2 ≤ H.degree v₀
  center_degree_upper : H.degree v₀ ≤ D
  star_subset : ∀ e : H.edgeSet, v₀ ∈ e.1 → e ∈ J
  exact_coverage : ∀ v : V, v ≠ v₀ → ∃! e : H.edgeSet, e ∈ J ∧ v ∈ e.1

/-- The matching part `M = J \ δ_H(v₀)` of an auxiliary-class member `(H, J)`. -/
def auxMatching (H : SimpleGraph V) [DecidableRel H.Adj] (v₀ : V) (J : Finset H.edgeSet) :
    Finset H.edgeSet :=
  J.filter (fun e => v₀ ∉ e.1)

/-- Exact star-plus-matching decomposition `d_H(v₀) + |M| = D` (`s + p = D`). -/
theorem aux_card_matching {H : SimpleGraph V} [DecidableRel H.Adj]
    {D : ℕ} {v₀ : V} {J : Finset H.edgeSet}
    (hmem : IsAuxiliaryClassMember H D v₀ J) :
    H.degree v₀ + (auxMatching H v₀ J).card = D := by
  have hpart := Finset.card_filter_add_card_filter_not (s := J) (p := fun e : H.edgeSet => v₀ ∈ e.1)
  have hstar_card : (J.filter (fun e : H.edgeSet => v₀ ∈ e.1)).card = H.degree v₀ := by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he
      exact H.mem_incidenceFinset.mpr ⟨e.2, he.2⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro es hes
      have ⟨hesE, hv₀⟩ := H.mem_incidenceFinset.mp hes
      exact ⟨⟨es, hesE⟩, Finset.mem_filter.mpr ⟨hmem.star_subset ⟨es, hesE⟩ hv₀, hv₀⟩, rfl⟩
  rw [hstar_card, hmem.card_distinguished] at hpart
  exact hpart

/-- Exact vertex count $|V(H)| = 1 + s + 2p = 1 + D + p$ forced by `exact_coverage`. -/
theorem aux_card_verts_eq {H : SimpleGraph V} [DecidableRel H.Adj]
    {D : ℕ} {v₀ : V} {J : Finset H.edgeSet}
    (hmem : IsAuxiliaryClassMember H D v₀ J) :
    Fintype.card V = 1 + H.degree v₀ + 2 * (auxMatching H v₀ J).card := by
  have hnoncenter : (Finset.univ.erase v₀).card =
      ∑ e ∈ J, ((Finset.univ.erase v₀).filter (fun v => v ∈ e.1)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ v ∈ Finset.univ.erase v₀,
        (∑ e ∈ J, if v ∈ e.1 then 1 else 0) = 1 := by
      intro v hv
      have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      obtain ⟨e₀, ⟨he₀J, hv₀⟩, huniq⟩ := hmem.exact_coverage v hne
      rw [Finset.sum_eq_single e₀]
      · simp [hv₀]
      · intro e heJ hne_e
        have hnot : v ∉ e.1 := fun h => hne_e (huniq e ⟨heJ, h⟩)
        simp [hnot]
      · intro hnot; exact absurd he₀J hnot
    rw [Finset.sum_congr rfl h1]
    simp
  have hedge_noncenter : ∀ e : H.edgeSet,
      ((Finset.univ.erase v₀).filter (fun v => v ∈ e.1)).card =
      if v₀ ∈ e.1 then 1 else 2 := by
    intro ⟨es, hes⟩
    induction es using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := H.ne_of_adj hes
      by_cases h0 : v₀ ∈ s(a, b)
      · simp only [h0, ↓reduceIte]
        rcases Sym2.mem_iff.mp h0 with h | h
        · have hset : (Finset.univ.erase v₀).filter (fun v => v ∈ s(a, b)) = {b} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              Sym2.mem_iff, Finset.mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl⟩; exact absurd h.symm hne; rfl
            · rintro rfl; exact ⟨h ▸ hab.symm, Or.inr rfl⟩
          rw [hset, Finset.card_singleton]
        · have hset : (Finset.univ.erase v₀).filter (fun v => v ∈ s(a, b)) = {a} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              Sym2.mem_iff, Finset.mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl⟩; rfl; exact absurd h.symm hne
            · rintro rfl; exact ⟨h ▸ hab, Or.inl rfl⟩
          rw [hset, Finset.card_singleton]
      · simp only [h0, ↓reduceIte]
        have ha0 : a ≠ v₀ := fun h => h0 (h ▸ Sym2.mem_mk_left a b)
        have hb0 : b ≠ v₀ := fun h => h0 (h ▸ Sym2.mem_mk_right a b)
        have hset : (Finset.univ.erase v₀).filter (fun v => v ∈ s(a, b)) = {a, b} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (rfl | rfl) <;> [exact ⟨ha0, Or.inl rfl⟩; exact ⟨hb0, Or.inr rfl⟩]
        rw [hset, Finset.card_pair hab]
  rw [Finset.sum_congr rfl (fun e _ => hedge_noncenter e)] at hnoncenter
  have hsum_split : (∑ e ∈ J, if v₀ ∈ e.1 then 1 else 2) =
      (J.filter (fun e : H.edgeSet => v₀ ∈ e.1)).card +
      2 * (auxMatching H v₀ J).card := by
    have hrew : (∑ e ∈ J, if v₀ ∈ e.1 then 1 else 2) =
        (∑ e ∈ J, if v₀ ∈ e.1 then 1 else 0) + 2 * (∑ e ∈ J, if v₀ ∉ e.1 then 1 else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> omega
    rw [hrew, ← Finset.card_filter, ← Finset.card_filter]
    rfl
  rw [hsum_split] at hnoncenter
  have hstar_card : (J.filter (fun e : H.edgeSet => v₀ ∈ e.1)).card = H.degree v₀ := by
    have h1 := aux_card_matching hmem
    have h2 := Finset.card_filter_add_card_filter_not (s := J) (p := fun e : H.edgeSet => v₀ ∈ e.1)
    rw [hmem.card_distinguished] at h2
    exact Nat.add_right_cancel (h2.trans h1.symm)
  rw [hstar_card, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hnoncenter
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  omega

/-- Proper `k`-edge coloring of `H`. -/
def IsProperEdgeColoring (H : SimpleGraph V) (k : ℕ) (c : H.edgeSet → Fin k) : Prop :=
  ∀ e₁ e₂ : H.edgeSet, e₁ ≠ e₂ → (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) → c e₁ ≠ c e₂

/-- `c` is rainbow on `J`: distinct edges of `J` receive distinct colors. -/
def IsRainbowOn (H : SimpleGraph V) (k : ℕ) (J : Finset H.edgeSet) (c : H.edgeSet → Fin k) : Prop :=
  ∀ e₁ ∈ J, ∀ e₂ ∈ J, c e₁ = c e₂ → e₁ = e₂

/-- **Proposition 2.1(1)**: When $p = |M| = 0$ ($d_H(v_0) = D$), EVERY proper $k$-edge coloring
of `H` is automatically rainbow on `J` (since every edge of `J` contains `v₀`). -/
theorem aux_p_zero_rainbow_of_edgeColoring {H : SimpleGraph V} [DecidableRel H.Adj]
    {D k : ℕ} {v₀ : V} {J : Finset H.edgeSet}
    (_hmem : IsAuxiliaryClassMember H D v₀ J)
    (hp0 : (auxMatching H v₀ J).card = 0)
    {c : H.edgeSet → Fin k} (hc : IsProperEdgeColoring H k c) :
    IsRainbowOn H k J c := by
  have hemp : auxMatching H v₀ J = ∅ := Finset.card_eq_zero.mp hp0
  have hall_v0 : ∀ e ∈ J, v₀ ∈ e.1 := by
    intro e he
    by_contra hnot
    have : e ∈ auxMatching H v₀ J := Finset.mem_filter.mpr ⟨he, hnot⟩
    rw [hemp] at this
    exact Finset.notMem_empty e this
  intro e₁ he₁ e₂ he₂ heq
  by_contra hne
  exact hc e₁ e₂ hne ⟨v₀, hall_v0 e₁ he₁, hall_v0 e₂ he₂⟩ heq

/-- **Proposition 2.1(2) Edge-Monotonicity Reduction**: Adding edges outside `δ(v₀)` while keeping
`Δ(H₂) ≤ D` preserves `IsAuxiliaryClassMember`, and any `J₂`-rainbow proper `k`-edge coloring
of `H₂` restricts to a `J₁`-rainbow proper `k`-edge coloring of `H₁`. -/
theorem aux_edge_monotonicity {H₁ H₂ : SimpleGraph V} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {D k : ℕ} {v₀ : V} {J₁ : Finset H₁.edgeSet}
    (hle : H₁ ≤ H₂)
    (hmem₁ : IsAuxiliaryClassMember H₁ D v₀ J₁)
    (hΔ₂ : H₂.maxDegree ≤ D)
    (hstar_eq : ∀ w : V, H₂.Adj v₀ w → H₁.Adj v₀ w) :
    let liftE : H₁.edgeSet → H₂.edgeSet := fun e => ⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩
    let J₂ : Finset H₂.edgeSet := J₁.image liftE
    IsAuxiliaryClassMember H₂ D v₀ J₂ ∧
      ((∃ c₂ : H₂.edgeSet → Fin k, IsProperEdgeColoring H₂ k c₂ ∧ IsRainbowOn H₂ k J₂ c₂) →
       (∃ c₁ : H₁.edgeSet → Fin k, IsProperEdgeColoring H₁ k c₁ ∧ IsRainbowOn H₁ k J₁ c₁)) := by
  intro liftE J₂
  have hlift_inj : Function.Injective liftE :=
    fun e₁ e₂ h => Subtype.ext (congrArg (Subtype.val : H₂.edgeSet → Sym2 V) h)
  have hdeg_eq : H₂.degree v₀ = H₁.degree v₀ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact ⟨hstar_eq w, fun h => hle h⟩
  have hmem₂ : IsAuxiliaryClassMember H₂ D v₀ J₂ := {
    maxDegree_bound := hΔ₂
    card_distinguished := by
      rw [Finset.card_image_of_injective _ hlift_inj, hmem₁.card_distinguished]
    center_degree_lower := hdeg_eq ▸ hmem₁.center_degree_lower
    center_degree_upper := hdeg_eq ▸ hmem₁.center_degree_upper
    star_subset := by
      rintro ⟨es, hes⟩ hv₀
      induction es using Sym2.ind with
      | _ a b =>
        have hes₁ : s(a, b) ∈ H₁.edgeSet := by
          rcases Sym2.mem_iff.mp hv₀ with h | h
          · exact h ▸ hstar_eq b (h ▸ hes)
          · have hes' : H₂.Adj v₀ a := h ▸ (H₂.adj_comm a b).mp hes
            exact (H₁.adj_comm a b).mpr (h ▸ hstar_eq a hes')
        exact Finset.mem_image.mpr ⟨⟨s(a, b), hes₁⟩, hmem₁.star_subset ⟨s(a, b), hes₁⟩ hv₀, rfl⟩
    exact_coverage := by
      intro v hne
      obtain ⟨e₁, ⟨he₁J, hv₁⟩, huniq⟩ := hmem₁.exact_coverage v hne
      refine ⟨liftE e₁, ⟨Finset.mem_image_of_mem liftE he₁J, hv₁⟩, ?_⟩
      rintro e₂ ⟨he₂J₂, hv₂⟩
      obtain ⟨e₁', he₁'J, rfl⟩ := Finset.mem_image.mp he₂J₂
      exact congrArg liftE (huniq e₁' ⟨he₁'J, hv₂⟩)
  }
  refine ⟨hmem₂, ?_⟩
  rintro ⟨c₂, hc₂, hrb₂⟩
  refine ⟨fun e => c₂ (liftE e), ?_, ?_⟩
  · intro e₁ e₂ hne hsh
    exact hc₂ (liftE e₁) (liftE e₂) (fun h => hne (hlift_inj h)) hsh
  · intro e₁ he₁ e₂ he₂ heq
    exact hlift_inj (hrb₂ (liftE e₁) (Finset.mem_image_of_mem liftE he₁)
      (liftE e₂) (Finset.mem_image_of_mem liftE he₂) heq)

end AuxiliaryClass

/-! ## Section 2: Proposition 2.1(3) — Exact Kempe-Distance-2 Counterexample at `(D=3, s=2, p=1)` -/

section KempeCounterexample

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S` is a union of `(a, b)`-Kempe components under proper edge coloring `c`:
every edge of `S` has color `a` or `b`, and no edge of `S` shares a vertex with an
`(a, b)`-colored edge outside `S`. -/
def IsKempeClosed (H : SimpleGraph V) (k : ℕ) (c : H.edgeSet → Fin k)
    (a b : Fin k) (S : Finset H.edgeSet) : Prop :=
  (∀ e ∈ S, c e = a ∨ c e = b) ∧
  ∀ e₁ ∈ S, ∀ e₂ : H.edgeSet, e₁ ≠ e₂ → (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) →
    (c e₂ = a ∨ c e₂ = b) → e₂ ∈ S

/-- Flip colors `a ↔ b` on `S`, leaving all edges outside `S` unchanged. -/
def kempeFlip {H : SimpleGraph V} {k : ℕ} [DecidableEq H.edgeSet]
    (c : H.edgeSet → Fin k) (a b : Fin k) (S : Finset H.edgeSet) (e : H.edgeSet) : Fin k :=
  if e ∈ S then (if c e = a then b else a) else c e

omit [Fintype V] [DecidableEq V] in
/-- Flipping any `IsKempeClosed` union of `(a, b)`-Kempe components preserves properness. -/
theorem kempeFlip_proper {H : SimpleGraph V} {k : ℕ} [DecidableEq H.edgeSet]
    {c : H.edgeSet → Fin k} (hc : IsProperEdgeColoring H k c)
    {a b : Fin k} {S : Finset H.edgeSet} (hS : IsKempeClosed H k c a b S) :
    IsProperEdgeColoring H k (kempeFlip c a b S) := by
  intro e₁ e₂ hne hsh heq
  unfold kempeFlip at heq
  by_cases h1 : e₁ ∈ S <;> by_cases h2 : e₂ ∈ S
  · simp only [h1, h2, ↓reduceIte] at heq
    have hc1 := hS.1 e₁ h1
    have hc2 := hS.1 e₂ h2
    have hdiff := hc e₁ e₂ hne hsh
    rcases hc1 with hc1' | hc1' <;> rcases hc2 with hc2' | hc2'
    · exact hdiff (hc1'.trans hc2'.symm)
    · by_cases hab : b = a
      · exact hdiff (hc1'.trans (hab.symm.trans hc2'.symm))
      · simp only [hc1', hc2', hab, ↓reduceIte] at heq
    · by_cases hab : b = a
      · exact hdiff (hc1'.trans (hab.trans hc2'.symm))
      · simp only [hc1', hc2', hab, ↓reduceIte] at heq; exact hab heq.symm
    · exact hdiff (hc1'.trans hc2'.symm)
  · simp only [h1, h2, ↓reduceIte] at heq
    have h2in : e₂ ∈ S := hS.2 e₁ h1 e₂ hne hsh (by split_ifs at heq <;> [exact Or.inr heq.symm; exact Or.inl heq.symm])
    exact h2 h2in
  · simp only [h1, h2, ↓reduceIte] at heq
    have hsh' : ∃ v : V, v ∈ e₂.1 ∧ v ∈ e₁.1 := let ⟨v, hv1, hv2⟩ := hsh; ⟨v, hv2, hv1⟩
    have h1in : e₁ ∈ S := hS.2 e₂ h2 e₁ hne.symm hsh' (by split_ifs at heq <;> [exact Or.inr heq; exact Or.inl heq])
    exact h1 h1in
  · simp only [h1, h2, ↓reduceIte] at heq
    exact hc e₁ e₂ hne hsh heq

theorem auxCexGraph_symm :
    Symmetric (fun u v : Fin 5 =>
      (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
      (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
      (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
      ((u.val = 1 ∨ u.val = 2) ∧ (v.val = 3 ∨ v.val = 4)) ∨
      ((v.val = 1 ∨ v.val = 2) ∧ (u.val = 3 ∨ u.val = 4))) := by
  intro u v h; tauto

theorem auxCexGraph_loopless :
    Std.Irrefl (fun u v : Fin 5 =>
      (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
      (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
      (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
      ((u.val = 1 ∨ u.val = 2) ∧ (v.val = 3 ∨ v.val = 4)) ∨
      ((v.val = 1 ∨ v.val = 2) ∧ (u.val = 3 ∨ u.val = 4))) :=
  ⟨by intro u h; omega⟩

/-- Explicit 5-vertex, 7-edge maximal graph in `(D=3, s=2, p=1)`:
`J = {(0,1), (0,2), (3,4)}` and `E \ J = {(1,3), (1,4), (2,3), (2,4)}`. -/
def auxCexGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
    (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
    ((u.val = 1 ∨ u.val = 2) ∧ (v.val = 3 ∨ v.val = 4)) ∨
    ((v.val = 1 ∨ v.val = 2) ∧ (u.val = 3 ∨ u.val = 4))
  symm := ⟨auxCexGraph_symm⟩
  loopless := auxCexGraph_loopless

instance instDecidableRelAuxCexGraph : DecidableRel auxCexGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
    (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
    ((u.val = 1 ∨ u.val = 2) ∧ (v.val = 3 ∨ v.val = 4)) ∨
    ((v.val = 1 ∨ v.val = 2) ∧ (u.val = 3 ∨ u.val = 4))))

theorem cexE01_mem : s((0 : Fin 5), (1 : Fin 5)) ∈ auxCexGraph.edgeSet := by decide
theorem cexE02_mem : s((0 : Fin 5), (2 : Fin 5)) ∈ auxCexGraph.edgeSet := by decide
theorem cexE34_mem : s((3 : Fin 5), (4 : Fin 5)) ∈ auxCexGraph.edgeSet := by decide
theorem cexE13_mem : s((1 : Fin 5), (3 : Fin 5)) ∈ auxCexGraph.edgeSet := by decide
theorem cexE14_mem : s((1 : Fin 5), (4 : Fin 5)) ∈ auxCexGraph.edgeSet := by decide
theorem cexE23_mem : s((2 : Fin 5), (3 : Fin 5)) ∈ auxCexGraph.edgeSet := by decide

/-- The 7 canonical edges of `auxCexGraph`. -/
def cexE01 : auxCexGraph.edgeSet := ⟨s(0, 1), cexE01_mem⟩
def cexE02 : auxCexGraph.edgeSet := ⟨s(0, 2), cexE02_mem⟩
def cexE34 : auxCexGraph.edgeSet := ⟨s(3, 4), cexE34_mem⟩
def cexE13 : auxCexGraph.edgeSet := ⟨s(1, 3), cexE13_mem⟩
def cexE14 : auxCexGraph.edgeSet := ⟨s(1, 4), cexE14_mem⟩
def cexE23 : auxCexGraph.edgeSet := ⟨s(2, 3), cexE23_mem⟩
def cexE24 : auxCexGraph.edgeSet := ⟨s(2, 4), by decide⟩

/-- Distinguished edge set `J = {(0,1), (0,2), (3,4)}` of `auxCexGraph`. -/
def auxCexJ : Finset auxCexGraph.edgeSet := {cexE01, cexE02, cexE34}

theorem auxCex_isMember : IsAuxiliaryClassMember auxCexGraph 3 0 auxCexJ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro v hne
  fin_cases v
  · exact absurd rfl hne
  · exact ⟨cexE01, by decide, fun e he => by revert e he; decide⟩
  · exact ⟨cexE02, by decide, fun e he => by revert e he; decide⟩
  · exact ⟨cexE34, by decide, fun e he => by revert e he; decide⟩
  · exact ⟨cexE34, by decide, fun e he => by revert e he; decide⟩

/-- The counterexample proper 4-edge coloring `ψ = (0, 1, 0, 2, 3, 3, 2)` on
`((0,1), (0,2), (3,4), (1,3), (1,4), (2,3), (2,4))` (`m1_receipt.json` `d3_kempe1_counterexample`). -/
def auxCexPsi (e : auxCexGraph.edgeSet) : Fin 4 :=
  if e = cexE01 then 0
  else if e = cexE02 then 1
  else if e = cexE34 then 0
  else if e = cexE13 then 2
  else if e = cexE14 then 3
  else if e = cexE23 then 3
  else 2

theorem auxCexPsi_proper : IsProperEdgeColoring auxCexGraph 4 auxCexPsi := by
  intro e₁ e₂; revert e₁ e₂; decide

theorem auxCexPsi_not_rainbow : ¬ IsRainbowOn auxCexGraph 4 auxCexJ auxCexPsi := by
  intro hrb
  have heq : cexE01 = cexE34 := hrb cexE01 (by decide) cexE34 (by decide) (by decide)
  exact absurd heq (by decide)

/-- Fast exhaustive verifier over all subsets `S ⊆ E(auxCexGraph)` (just `7` edges, `128` subsets). -/
theorem auxCexPsi_no_one_step_kempe_rainbow :
    ∀ (a b : Fin 4) (S : Finset auxCexGraph.edgeSet),
      IsKempeClosed auxCexGraph 4 auxCexPsi a b S →
      ¬ IsRainbowOn auxCexGraph 4 auxCexJ (kempeFlip auxCexPsi a b S) := by
  intro a b S hS hrb
  have hcol_01 : auxCexPsi cexE01 = 0 := by decide
  have hcol_02 : auxCexPsi cexE02 = 1 := by decide
  have hcol_34 : auxCexPsi cexE34 = 0 := by decide
  have hcol_13 : auxCexPsi cexE13 = 2 := by decide
  have hcol_14 : auxCexPsi cexE14 = 3 := by decide
  -- Rainbow on J forces the flipped colors of cexE01, cexE02, cexE34 to be pairwise distinct
  have h01_34 : kempeFlip auxCexPsi a b S cexE01 ≠ kempeFlip auxCexPsi a b S cexE34 :=
    fun h => absurd (hrb cexE01 (by decide) cexE34 (by decide) h) (by decide)
  have h02_34 : kempeFlip auxCexPsi a b S cexE02 ≠ kempeFlip auxCexPsi a b S cexE34 :=
    fun h => absurd (hrb cexE02 (by decide) cexE34 (by decide) h) (by decide)
  -- Since auxCexPsi cexE01 = 0 and auxCexPsi cexE34 = 0, making them distinct requires
  -- EXACTLY ONE of cexE01, cexE34 to be in S, AND a ≠ b, AND (0 = a ∨ 0 = b)!
  have hdiff_01_34 : (cexE01 ∈ S ∧ cexE34 ∉ S) ∨ (cexE01 ∉ S ∧ cexE34 ∈ S) := by
    by_cases h1 : cexE01 ∈ S <;> by_cases h3 : cexE34 ∈ S
    · exfalso; apply h01_34; unfold kempeFlip; simp [h1, h3, hcol_01, hcol_34]
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h1, h3⟩
    · exfalso; apply h01_34; unfold kempeFlip; simp [h1, h3, hcol_01, hcol_34]
  have hab : a ≠ b := by
    intro h; subst h; apply h01_34; unfold kempeFlip
    rcases hdiff_01_34 with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · have h0 := hS.1 cexE01 h1; rw [hcol_01, or_self] at h0
      simp [h1, h3, hcol_01, hcol_34, h0]
    · have h0 := hS.1 cexE34 h3; rw [hcol_34, or_self] at h0
      simp [h1, h3, hcol_01, hcol_34, h0]
  -- Check the 3 non-trivial color choices for the partner of color 0: {0, 1}, {0, 2}, {0, 3}!
  have h0_ab : (0 : Fin 4) = a ∨ (0 : Fin 4) = b := by
    rcases hdiff_01_34 with ⟨h1, _⟩ | ⟨_, h3⟩
    · simpa [hcol_01] using hS.1 cexE01 h1
    · simpa [hcol_34] using hS.1 cexE34 h3
  have hpair_cases :
      ((0 : Fin 4) = a ∧ (1 : Fin 4) = b) ∨ ((1 : Fin 4) = a ∧ (0 : Fin 4) = b) ∨
      ((0 : Fin 4) = a ∧ (2 : Fin 4) = b) ∨ ((2 : Fin 4) = a ∧ (0 : Fin 4) = b) ∨
      ((0 : Fin 4) = a ∧ (3 : Fin 4) = b) ∨ ((3 : Fin 4) = a ∧ (0 : Fin 4) = b) := by
    fin_cases a <;> fin_cases b <;> simp_all
  rcases hpair_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- {0, 1}
    rcases hdiff_01_34 with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · have h2 : cexE02 ∈ S := hS.2 cexE01 h1 cexE02 (by decide) ⟨0, by decide, by decide⟩ (Or.inr hcol_02)
      apply h02_34; unfold kempeFlip; simp [h2, h3, hcol_02, hcol_34]
    · have h2 : cexE02 ∉ S := fun h2 => h1 (hS.2 cexE02 h2 cexE01 (by decide) ⟨0, by decide, by decide⟩ (Or.inl hcol_01))
      apply h02_34; unfold kempeFlip; simp [h2, h3, hcol_02, hcol_34]
  · -- {1, 0}
    rcases hdiff_01_34 with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · have h2 : cexE02 ∈ S := hS.2 cexE01 h1 cexE02 (by decide) ⟨0, by decide, by decide⟩ (Or.inl hcol_02)
      apply h02_34; unfold kempeFlip; simp [h2, h3, hcol_02, hcol_34]
    · have h2 : cexE02 ∉ S := fun h2 => h1 (hS.2 cexE02 h2 cexE01 (by decide) ⟨0, by decide, by decide⟩ (Or.inr hcol_01))
      apply h02_34; unfold kempeFlip; simp [h2, h3, hcol_02, hcol_34]
  · -- {0, 2}: path cexE01 — cexE13 — cexE34
    rcases hdiff_01_34 with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · have h13 : cexE13 ∈ S := hS.2 cexE01 h1 cexE13 (by decide) ⟨1, by decide, by decide⟩ (Or.inr hcol_13)
      exact h3 (hS.2 cexE13 h13 cexE34 (by decide) ⟨3, by decide, by decide⟩ (Or.inl hcol_34))
    · have h13 : cexE13 ∈ S := hS.2 cexE34 h3 cexE13 (by decide) ⟨3, by decide, by decide⟩ (Or.inr hcol_13)
      exact h1 (hS.2 cexE13 h13 cexE01 (by decide) ⟨1, by decide, by decide⟩ (Or.inl hcol_01))
  · -- {2, 0}
    rcases hdiff_01_34 with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · have h13 : cexE13 ∈ S := hS.2 cexE01 h1 cexE13 (by decide) ⟨1, by decide, by decide⟩ (Or.inl hcol_13)
      exact h3 (hS.2 cexE13 h13 cexE34 (by decide) ⟨3, by decide, by decide⟩ (Or.inr hcol_34))
    · have h13 : cexE13 ∈ S := hS.2 cexE34 h3 cexE13 (by decide) ⟨3, by decide, by decide⟩ (Or.inl hcol_13)
      exact h1 (hS.2 cexE13 h13 cexE01 (by decide) ⟨1, by decide, by decide⟩ (Or.inr hcol_01))
  · -- {0, 3}: path cexE01 — cexE14 — cexE34
    rcases hdiff_01_34 with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · have h14 : cexE14 ∈ S := hS.2 cexE01 h1 cexE14 (by decide) ⟨1, by decide, by decide⟩ (Or.inr hcol_14)
      exact h3 (hS.2 cexE14 h14 cexE34 (by decide) ⟨4, by decide, by decide⟩ (Or.inl hcol_34))
    · have h14 : cexE14 ∈ S := hS.2 cexE34 h3 cexE14 (by decide) ⟨4, by decide, by decide⟩ (Or.inr hcol_14)
      exact h1 (hS.2 cexE14 h14 cexE01 (by decide) ⟨1, by decide, by decide⟩ (Or.inl hcol_01))
  · -- {3, 0}
    rcases hdiff_01_34 with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · have h14 : cexE14 ∈ S := hS.2 cexE01 h1 cexE14 (by decide) ⟨1, by decide, by decide⟩ (Or.inl hcol_14)
      exact h3 (hS.2 cexE14 h14 cexE34 (by decide) ⟨4, by decide, by decide⟩ (Or.inr hcol_34))
    · have h14 : cexE14 ∈ S := hS.2 cexE34 h3 cexE14 (by decide) ⟨4, by decide, by decide⟩ (Or.inl hcol_14)
      exact h1 (hS.2 cexE14 h14 cexE01 (by decide) ⟨1, by decide, by decide⟩ (Or.inr hcol_01))

/-- Exact 2-step Kempe sequence resolving `auxCexPsi` to rainbow `(1, 2, 0, 2, 3, 3, 1)`
(`m1_receipt.json` `two_step_moves = [[1, 2, 0], [0, 1, 0]]`):
Step 1 flips `{1, 2}` on component `{(0,2), (2,4)}`; Step 2 flips `{0, 1}` on component `{(0,1)}`. -/
theorem auxCexPsi_two_step_kempe_rainbow :
    ∃ (a₁ b₁ a₂ b₂ : Fin 4) (S₁ S₂ : Finset auxCexGraph.edgeSet),
      IsKempeClosed auxCexGraph 4 auxCexPsi a₁ b₁ S₁ ∧
      let ψ₁ := kempeFlip auxCexPsi a₁ b₁ S₁
      IsKempeClosed auxCexGraph 4 ψ₁ a₂ b₂ S₂ ∧
      let ψ₂ := kempeFlip ψ₁ a₂ b₂ S₂
      IsProperEdgeColoring auxCexGraph 4 ψ₂ ∧
      IsRainbowOn auxCexGraph 4 auxCexJ ψ₂ := by
  let S₁ : Finset auxCexGraph.edgeSet := {cexE02, cexE24}
  let S₂ : Finset auxCexGraph.edgeSet := {cexE01}
  have hS₁ : IsKempeClosed auxCexGraph 4 auxCexPsi 1 2 S₁ := by
    refine ⟨by decide, ?_⟩
    intro e₁ he₁ e₂ hne hsh hcol
    revert e₁ he₁ e₂ hne hsh hcol; decide
  let ψ₁ := kempeFlip auxCexPsi 1 2 S₁
  have hψ₁ : IsProperEdgeColoring auxCexGraph 4 ψ₁ := kempeFlip_proper auxCexPsi_proper hS₁
  have hS₂ : IsKempeClosed auxCexGraph 4 ψ₁ 0 1 S₂ := by
    refine ⟨by decide, ?_⟩
    intro e₁ he₁ e₂ hne hsh hcol
    revert e₁ he₁ e₂ hne hsh hcol; decide
  refine ⟨1, 2, 0, 1, S₁, S₂, hS₁, hS₂, kempeFlip_proper hψ₁ hS₂, ?_⟩
  intro e₁ he₁ e₂ he₂ heq
  revert e₁ he₁ e₂ he₂ heq; decide

/-- **Proposition 2.1(3) Combined Counterexample**: `auxCexGraph` is a 5-vertex, 7-edge member of
$\mathcal{A}_3$ (`s = 2, p = 1`) carrying a proper 4-edge coloring at exact Kempe distance `2`
from being `J`-rainbow. -/
theorem kempe_dist_eq_two_counterexample :
    Fintype.card (Fin 5) = 5 ∧
    auxCexGraph.edgeFinset.card = 7 ∧
    IsAuxiliaryClassMember auxCexGraph 3 0 auxCexJ ∧
    IsProperEdgeColoring auxCexGraph 4 auxCexPsi ∧
    ¬ IsRainbowOn auxCexGraph 4 auxCexJ auxCexPsi ∧
    (∀ (a b : Fin 4) (S : Finset auxCexGraph.edgeSet),
      IsKempeClosed auxCexGraph 4 auxCexPsi a b S →
      ¬ IsRainbowOn auxCexGraph 4 auxCexJ (kempeFlip auxCexPsi a b S)) ∧
    (∃ (a₁ b₁ a₂ b₂ : Fin 4) (S₁ S₂ : Finset auxCexGraph.edgeSet),
      IsKempeClosed auxCexGraph 4 auxCexPsi a₁ b₁ S₁ ∧
      let ψ₁ := kempeFlip auxCexPsi a₁ b₁ S₁
      IsKempeClosed auxCexGraph 4 ψ₁ a₂ b₂ S₂ ∧
      let ψ₂ := kempeFlip ψ₁ a₂ b₂ S₂
      IsProperEdgeColoring auxCexGraph 4 ψ₂ ∧
      IsRainbowOn auxCexGraph 4 auxCexJ ψ₂) :=
  ⟨rfl, by decide, auxCex_isMember, auxCexPsi_proper, auxCexPsi_not_rainbow,
   auxCexPsi_no_one_step_kempe_rainbow, auxCexPsi_two_step_kempe_rainbow⟩

end KempeCounterexample

/-! ## Section 3: Theorem 3.1 Witnesses — $M_8$ (Stratum IV), $L_{10}$ (Stratum III), and All 6 Regular $n = 7$ Graphs -/

section Theorem31Witnesses

/-- **Theorem 3.1(b) Stratum-IV Witness ($M_8$, Wagner Graph)**:
$M_8$ is 3-regular on 8 vertices and 12 edges, Chetwynd–Hilton conformable, satisfies
$\alpha(T(M_8)) = 5$ and exact $\chi_f''(M_8) = 4$, yet is Type 2 ($\chi''(M_8) = 5$). -/
theorem m8_stratum_iv_witness :
    Fintype.card (Fin (2 * 4)) = 8 ∧
    (MobiusLadder 4).edgeFinset.card = 12 ∧
    (MobiusLadder 4).IsRegularOfDegree 3 ∧
    IsConformable (MobiusLadder 4) ∧
    alphaTotal (MobiusLadder 4) = 5 ∧
    ((∃ P : FractionalTotalColoring (MobiusLadder 4), P.totalWeight = 4) ∧
     (∀ P : FractionalTotalColoring (MobiusLadder 4), (4 : ℚ) ≤ P.totalWeight)) ∧
    IsType2 (MobiusLadder 4) := by
  have hreg : (MobiusLadder 4).IsRegularOfDegree 3 := mobiusLadder_isRegularOfDegree (by omega)
  have hΔ : (MobiusLadder 4).maxDegree = 3 := mobiusLadder_maxDegree (by omega)
  have hconf : IsConformable (MobiusLadder 4) := by
    rw [IsConformable, hΔ]
    -- Vertex 4-coloring with classes {0,2}, {1,3}, {4,6}, {5,7} (all size 2, parity 0 = 8 % 2!)
    let vc : Fin 8 → Fin 4 := ![0, 1, 0, 1, 2, 3, 2, 3]
    refine ⟨vc, ?_, ?_⟩
    · intro u v hadj; revert u v hadj; decide
    · change (Finset.univ.filter (fun c : Fin 4 =>
        (Finset.univ.filter (fun v : Fin 8 => vc v = c)).card % 2 ≠ 8 % 2)).card ≤
        ∑ v : Fin 8, (3 - (MobiusLadder 4).degree v)
      have hzero : (Finset.univ.filter (fun c : Fin 4 =>
          (Finset.univ.filter (fun v : Fin 8 => vc v = c)).card % 2 ≠ 8 % 2)).card = 0 := by decide
      rw [hzero]; exact Nat.zero_le _
  have halpha : alphaTotal (MobiusLadder 4) = 5 := by
    have h := mobius_total_indep_eq (k := 4) (by omega)
    norm_num at h; exact h
  have hns : (4 : ℕ) ∉ mobiusSporadicSet := by decide
  exact ⟨rfl, card_edges_mobiusLadder (by omega), hreg, hconf, halpha,
         mobius_chi_f_eq_four (by omega) hns, mobiusLadder_isType2 (by omega)⟩

theorem PrismL10_symm :
    Symmetric (fun x y : Fin 10 => x ≠ y ∧
      ((x.val < 5 ∧ y.val < 5 ∧ ((x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val)) ∨
       (5 ≤ x.val ∧ 5 ≤ y.val ∧ ((x.val - 5 + 1) % 5 = y.val - 5 ∨ (y.val - 5 + 1) % 5 = x.val - 5)) ∨
       (x.val < 5 ∧ y.val = x.val + 5) ∨
       (y.val < 5 ∧ x.val = y.val + 5))) := by
  intro x y ⟨hne, h⟩; refine ⟨hne.symm, ?_⟩; tauto

/-- Untwisted cubic pentagonal prism $L_{10} = C_5 \square K_2$ on `Fin 10`:
top 5-cycle `0-1-2-3-4-0`, bottom 5-cycle `5-6-7-8-9-5`, spokes `(j, j + 5)`. -/
def PrismL10 : SimpleGraph (Fin 10) where
  Adj x y := x ≠ y ∧
    ((x.val < 5 ∧ y.val < 5 ∧ ((x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val)) ∨
     (5 ≤ x.val ∧ 5 ≤ y.val ∧ ((x.val - 5 + 1) % 5 = y.val - 5 ∨ (y.val - 5 + 1) % 5 = x.val - 5)) ∨
     (x.val < 5 ∧ y.val = x.val + 5) ∨
     (y.val < 5 ∧ x.val = y.val + 5))
  symm := ⟨PrismL10_symm⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance instDecidableRelPrismL10 : DecidableRel PrismL10.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧
    ((x.val < 5 ∧ y.val < 5 ∧ ((x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val)) ∨
     (5 ≤ x.val ∧ 5 ≤ y.val ∧ ((x.val - 5 + 1) % 5 = y.val - 5 ∨ (y.val - 5 + 1) % 5 = x.val - 5)) ∨
     (x.val < 5 ∧ y.val = x.val + 5) ∨
     (y.val < 5 ∧ x.val = y.val + 5))))

theorem prismL10_isRegularOfDegree : PrismL10.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

theorem prismL10_maxDegree : PrismL10.maxDegree = 3 :=
  prismL10_isRegularOfDegree.maxDegree_eq

theorem card_edges_prismL10 : PrismL10.edgeFinset.card = 15 := by
  have h2m : 2 * PrismL10.edgeFinset.card = 10 * 3 := by
    rw [← PrismL10.sum_degrees_eq_twice_card_edges]
    simp [prismL10_isRegularOfDegree.degree_eq]
  omega

/-- Canonical top-rim edge `{j, (j + 1) % 5}` of `PrismL10`. -/
def prismTopRim (j : Fin 5) : PrismL10.edgeSet :=
  ⟨s(⟨j.val, by have := j.isLt; omega⟩, ⟨(j.val + 1) % 5, by omega⟩), by fin_cases j <;> decide⟩

/-- Canonical bottom-rim edge `{j + 5, (j + 1) % 5 + 5}` of `PrismL10`. -/
def prismBotRim (j : Fin 5) : PrismL10.edgeSet :=
  ⟨s(⟨j.val + 5, by have := j.isLt; omega⟩, ⟨(j.val + 1) % 5 + 5, by omega⟩), by fin_cases j <;> decide⟩

/-- Canonical spoke edge `{j, j + 5}` of `PrismL10`. -/
def prismSpoke (j : Fin 5) : PrismL10.edgeSet :=
  ⟨s(⟨j.val, by have := j.isLt; omega⟩, ⟨j.val + 5, by have := j.isLt; omega⟩), by fin_cases j <;> decide⟩

/-- **Zero-search Chiral Phase Proof**: $\alpha(T(L_{10})) = 6$!
By `legalTransition_reducedWeight_le_zero`, `3 * |I| ≤ 4 * 5 = 20`, so `|I| ≤ 6` IMMEDIATELY
from `3 * 7 = 21 > 20` — we don't even need the phase-mod-3 obstruction at $k = 5$!
(Indeed $4 \cdot 5 = 20 \equiv 2 \pmod 3$, so `3 * |I| ≤ 20` already forces `|I| ≤ 6`!) -/
theorem prismL10_alphaTotal_eq_six : alphaTotal PrismL10 = 6 := by
  apply le_antisymm
  · refine alphaTotal_le_of_forall PrismL10 fun I hI => ?_
    let uV : Fin 5 → Fin 10 := fun j => ⟨j.val, by have := j.isLt; omega⟩
    let vV : Fin 5 → Fin 10 := fun j => ⟨j.val + 5, by have := j.isLt; omega⟩
    let prevJ : Fin 5 → Fin 5 := fun j => ⟨(j.val + 4) % 5, Nat.mod_lt _ (by omega)⟩
    let nextJ : Fin 5 → Fin 5 := fun j => ⟨(j.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
    let uIn : Fin 5 → Bool := fun j => decide (Sum.inl (uV j) ∈ I)
    let vIn : Fin 5 → Bool := fun j => decide (Sum.inl (vV j) ∈ I)
    let eUIn : Fin 5 → Bool := fun j => decide (Sum.inr (prismTopRim (prevJ j)) ∈ I)
    let eVIn : Fin 5 → Bool := fun j => decide (Sum.inr (prismBotRim (prevJ j)) ∈ I)
    let spIn : Fin 5 → Bool := fun j => decide (Sum.inr (prismSpoke j) ∈ I)
    let σ : Fin 5 → RungState := fun j => rungStateOf (uIn j) (eUIn j) (vIn j) (eVIn j) (spIn j)
    let step : Fin 5 → RungTransition := fun j =>
      ⟨σ j, σ (nextJ j), eUIn (nextJ j), eVIn (nextJ j),
       uIn (nextJ j), vIn (nextJ j), spIn (nextJ j)⟩
    have huv_not_both : ∀ j : Fin 5, !(uIn j && vIn j) := by
      intro j; by_contra h
      have hboth : uIn j = true ∧ vIn j = true := by
        cases hu : uIn j <;> cases hv : vIn j <;> simp [hu, hv] at h ⊢
      have hadj : PrismL10.Adj (uV j) (vV j) := by fin_cases j <;> decide
      exact hI _ (of_decide_eq_true hboth.1) _ (of_decide_eq_true hboth.2) hadj
    have hstep_legal : ∀ j : Fin 5, (step j).isLegal = true := by
      intro j
      let j' := nextJ j
      have hadjU : PrismL10.Adj (uV j) (uV j') := by fin_cases j <;> decide
      have hadjV : PrismL10.Adj (vV j) (vV j') := by fin_cases j <;> decide
      have huP_eP : uV j ∈ (prismTopRim (prevJ j)).1 := by fin_cases j <;> decide
      have huP_sp : uV j ∈ (prismSpoke j).1 := by fin_cases j <;> decide
      have huP_eN : uV j ∈ (prismTopRim (prevJ j')).1 := by fin_cases j <;> decide
      have hneUP : prismTopRim (prevJ j) ≠ prismTopRim (prevJ j') := by fin_cases j <;> decide
      have hneSpU : prismSpoke j ≠ prismTopRim (prevJ j') := by fin_cases j <;> decide
      have hvP_eP : vV j ∈ (prismBotRim (prevJ j)).1 := by fin_cases j <;> decide
      have hvP_sp : vV j ∈ (prismSpoke j).1 := by fin_cases j <;> decide
      have hvP_eN : vV j ∈ (prismBotRim (prevJ j')).1 := by fin_cases j <;> decide
      have hneVP : prismBotRim (prevJ j) ≠ prismBotRim (prevJ j') := by fin_cases j <;> decide
      have hneSpV : prismSpoke j ≠ prismBotRim (prevJ j') := by fin_cases j <;> decide
      have huN_eN : uV j' ∈ (prismTopRim (prevJ j')).1 := by fin_cases j <;> decide
      have huN_sp : uV j' ∈ (prismSpoke j').1 := by fin_cases j <;> decide
      have hneUN : prismTopRim (prevJ j') ≠ prismSpoke j' := by fin_cases j <;> decide
      have hvN_eN : vV j' ∈ (prismBotRim (prevJ j')).1 := by fin_cases j <;> decide
      have hvN_sp : vV j' ∈ (prismSpoke j').1 := by fin_cases j <;> decide
      have hneVN : prismBotRim (prevJ j') ≠ prismSpoke j' := by fin_cases j <;> decide
      unfold step RungTransition.isLegal
      dsimp only
      rw [rungStateOf_top (huv_not_both j), rungStateOf_bot (huv_not_both j),
          rungStateOf_top (huv_not_both j'), rungStateOf_bot (huv_not_both j')]
      simp only [uIn, vIn, eUIn, eVIn, spIn, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne]
      refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, rfl⟩, rfl⟩
      · by_cases h : Sum.inr (prismTopRim (prevJ j')) ∈ I
        · right
          have h1 : Sum.inl (uV j) ∉ I := fun hx => hI _ hx _ h huP_eN
          have h2 : Sum.inr (prismTopRim (prevJ j)) ∉ I := fun he => hI _ he _ h ⟨hneUP, uV j, huP_eP, huP_eN⟩
          have h3 : Sum.inr (prismSpoke j) ∉ I := fun he => hI _ he _ h ⟨hneSpU, uV j, huP_sp, huP_eN⟩
          simp [h1, h2, h3]
        · exact Or.inl h
      · by_cases h : Sum.inr (prismBotRim (prevJ j')) ∈ I
        · right
          have h1 : Sum.inl (vV j) ∉ I := fun hy => hI _ hy _ h hvP_eN
          have h2 : Sum.inr (prismBotRim (prevJ j)) ∉ I := fun he => hI _ he _ h ⟨hneVP, vV j, hvP_eP, hvP_eN⟩
          have h3 : Sum.inr (prismSpoke j) ∉ I := fun he => hI _ he _ h ⟨hneSpV, vV j, hvP_sp, hvP_eN⟩
          simp [h1, h2, h3]
        · exact Or.inl h
      · have huvN := huv_not_both j'
        cases hb : (decide (Sum.inl (uV j') ∈ I) && decide (Sum.inl (vV j') ∈ I)) <;>
          simp [uIn, vIn, hb] at huvN ⊢
      · by_cases h : Sum.inr (prismSpoke j') ∈ I
        · right
          refine ⟨⟨⟨fun h1 => hI _ h1 _ h ⟨hneUN, uV j', huN_eN, huN_sp⟩,
                    fun h2 => hI _ h2 _ h ⟨hneVN, vV j', hvN_eN, hvN_sp⟩⟩,
                  fun h3 => hI _ h3 _ h huN_sp⟩,
                  fun h4 => hI _ h4 _ h hvN_sp⟩
        · exact Or.inl h
      · by_cases h : Sum.inl (uV j') ∈ I
        · right
          refine ⟨fun h1 => hI _ h _ h1 huN_eN, ?_⟩
          have h1 : Sum.inl (uV j) ∉ I := fun hx => hI _ hx _ h hadjU
          simp only [h1, ↓reduceIte]; split_ifs <;> decide
        · exact Or.inl h
      · by_cases h : Sum.inl (vV j') ∈ I
        · right
          refine ⟨fun h1 => hI _ h _ h1 hvN_eN, ?_⟩
          have h1 : Sum.inl (vV j) ∉ I := fun hy => hI _ hy _ h hadjV
          simp only [h1, ↓reduceIte]; split_ifs <;> decide
        · exact Or.inl h
    have hbij_next : Function.Bijective nextJ :=
      (Fintype.bijective_iff_injective_and_card nextJ).mpr ⟨by decide, rfl⟩
    have hsum_delta : ∑ j : Fin 5, (step j).delta = I.card := by
      have hreidx : (∑ j : Fin 5, (step j).delta) =
          ∑ j : Fin 5, ((if eUIn j then 1 else 0) + (if eVIn j then 1 else 0) +
                        (if uIn j then 1 else 0) + (if vIn j then 1 else 0) +
                        (if spIn j then 1 else 0)) :=
        Fintype.sum_bijective nextJ hbij_next _ _ (fun _ => rfl)
      rw [hreidx]
      simp only [Finset.sum_add_distrib]
      rw [card_eq_indepVerts_add_indepEdges]
      have hV_sum : (∑ j : Fin 5, if uIn j then 1 else 0) + (∑ j : Fin 5, if vIn j then 1 else 0) =
          (indepVerts PrismL10 I).card := by
        rw [indepVerts, Finset.card_filter]
        let eV : Fin 5 ⊕ Fin 5 ≃ Fin 10 := {
          toFun := fun s => match s with | Sum.inl j => uV j | Sum.inr j => vV j
          invFun := fun x => if h : x.val < 5 then Sum.inl ⟨x.val, h⟩ else Sum.inr ⟨x.val - 5, by omega⟩
          left_inv := by rintro (j | j) <;> fin_cases j <;> rfl
          right_inv := by intro x; fin_cases x <;> rfl
        }
        rw [← Fintype.sum_equiv eV (fun s => if Sum.inl (eV s) ∈ I then 1 else 0)
              (fun x => if Sum.inl x ∈ I then 1 else 0) (fun _ => rfl),
            Fintype.sum_sum_type]
        simp [uIn, vIn, eV]
      have hE_sum : (∑ j : Fin 5, if eUIn j then 1 else 0) + (∑ j : Fin 5, if eVIn j then 1 else 0) +
          (∑ j : Fin 5, if spIn j then 1 else 0) = (indepEdges PrismL10 I).card := by
        rw [indepEdges, Finset.card_filter]
        let fE : (Fin 5 ⊕ Fin 5) ⊕ Fin 5 → PrismL10.edgeSet := fun s =>
          match s with
          | Sum.inl (Sum.inl j) => prismTopRim (prevJ j)
          | Sum.inl (Sum.inr j) => prismBotRim (prevJ j)
          | Sum.inr j => prismSpoke j
        have hfE_inj : Function.Injective fE := by
          intro a b h
          rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
            fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)
        have hfE_bij : Function.Bijective fE := by
          refine (Fintype.bijective_iff_injective_and_card fE).mpr ⟨hfE_inj, ?_⟩
          rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
              card_edgeSet_eq_card_edgeFinset, card_edges_prismL10]
        let eE := Equiv.ofBijective fE hfE_bij
        rw [← Fintype.sum_equiv eE (fun s => if Sum.inr (eE s) ∈ I then 1 else 0)
              (fun e => if Sum.inr e ∈ I then 1 else 0) (fun _ => rfl),
            Fintype.sum_sum_type, Fintype.sum_sum_type]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            change (if decide (Sum.inr (prismTopRim (prevJ j)) ∈ I) = true then 1 else 0) =
              if Sum.inr (prismTopRim (prevJ j)) ∈ I then 1 else 0
            simp only [decide_eq_true_eq]
          · refine Finset.sum_congr rfl fun j _ => ?_
            change (if decide (Sum.inr (prismBotRim (prevJ j)) ∈ I) = true then 1 else 0) =
              if Sum.inr (prismBotRim (prevJ j)) ∈ I then 1 else 0
            simp only [decide_eq_true_eq]
        · refine Finset.sum_congr rfl fun j _ => ?_
          change (if decide (Sum.inr (prismSpoke j) ∈ I) = true then 1 else 0) =
            if Sum.inr (prismSpoke j) ∈ I then 1 else 0
          simp only [decide_eq_true_eq]
      omega
    have hsum_phi : (∑ j : Fin 5, ((step j).src.phi - (step j).dst.phi)) = 0 := by
      change (∑ j : Fin 5, ((σ j).phi - (σ (nextJ j)).phi)) = 0
      rw [Finset.sum_sub_distrib]
      have hreidx_phi : (∑ j : Fin 5, (σ (nextJ j)).phi) = ∑ j : Fin 5, (σ j).phi :=
        Fintype.sum_bijective nextJ hbij_next (fun j => (σ (nextJ j)).phi) (fun j => (σ j).phi) (fun _ => rfl)
      rw [hreidx_phi, sub_self]
    have hsum_w : (∑ j : Fin 5, (step j).reducedWeight) = 3 * (I.card : ℤ) - 20 := by
      have hrew : ∀ j : Fin 5, (step j).reducedWeight =
          (3 * ((step j).delta : ℤ) - 4) + ((step j).src.phi - (step j).dst.phi) := by
        intro j; unfold RungTransition.reducedWeight; ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, hsum_phi, add_zero, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hcast : (∑ j : Fin 5, ((step j).delta : ℤ)) = (I.card : ℤ) := by exact_mod_cast hsum_delta
      rw [hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]
      ring
    have hle0 : (3 * (I.card : ℤ) - 20) ≤ 0 := by
      rw [← hsum_w]
      exact Finset.sum_nonpos fun j _ => legalTransition_reducedWeight_le_zero (step j) (hstep_legal j)
    omega
  · -- Lower bound: explicit 6-element total matching `{0, 7} ⊔ {(1,2), (5,6), (3,8), (4,9)}`
    let seed : Finset (TotalElem PrismL10) :=
      {Sum.inl 0, Sum.inl 7, Sum.inr (prismTopRim 1), Sum.inr (prismBotRim 0),
       Sum.inr (prismSpoke 3), Sum.inr (prismSpoke 4)}
    have hseed_indep : IsTotalIndep PrismL10 seed := by
      intro x hx y hy
      simp only [seed, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hcard : seed.card = 6 := by decide
    exact hcard ▸ card_le_alphaTotal PrismL10 hseed_indep

/-- Automorphism group $C_5 \times C_2$ (rotations × top/bottom rail swap) on `PrismL10`. -/
def prismAct (g : Fin 2 × Fin 5) (x : Fin 10) : Fin 10 :=
  let r := (x.val % 5 + g.2.val) % 5
  let top := if x.val < 5 then (g.1.val == 0) else (g.1.val != 0)
  if top then ⟨r, by omega⟩ else ⟨r + 5, by omega⟩

theorem prismAct_inj (g : Fin 2 × Fin 5) : Function.Injective (prismAct g) := by
  intro x y h; revert g x y h; decide

theorem prismAct_adj (g : Fin 2 × Fin 5) (x y : Fin 10) :
    PrismL10.Adj (prismAct g x) (prismAct g y) ↔ PrismL10.Adj x y := by
  revert g x y; decide

/-- Action of $C_5 \times C_2$ on edges of `PrismL10`. -/
def prismEdgeAct (g : Fin 2 × Fin 5) (e : PrismL10.edgeSet) : PrismL10.edgeSet :=
  ⟨Sym2.map (prismAct g) e.1, by
    rcases e with ⟨es, hes⟩
    induction es using Sym2.ind with
    | _ x y => exact (prismAct_adj g x y).mpr hes⟩

/-- Action of $C_5 \times C_2$ on total elements of `PrismL10`. -/
def prismTotalAct (g : Fin 2 × Fin 5) : TotalElem PrismL10 → TotalElem PrismL10
  | Sum.inl v => Sum.inl (prismAct g v)
  | Sum.inr e => Sum.inr (prismEdgeAct g e)

theorem prismTotalAct_adj (g : Fin 2 × Fin 5) (x y : TotalElem PrismL10) :
    (TotalGraph PrismL10).Adj (prismTotalAct g x) (prismTotalAct g y) ↔
      (TotalGraph PrismL10).Adj x y := by
  have hinj := prismAct_inj g
  cases x with
  | inl u =>
    cases y with
    | inl v => exact prismAct_adj g u v
    | inr e =>
      change prismAct g u ∈ Sym2.map (prismAct g) e.1 ↔ u ∈ e.1
      rw [Sym2.mem_map]
      exact ⟨fun ⟨w, hw, heq⟩ => hinj heq ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩
  | inr e₁ =>
    cases y with
    | inl u =>
      change prismAct g u ∈ Sym2.map (prismAct g) e₁.1 ↔ u ∈ e₁.1
      rw [Sym2.mem_map]
      exact ⟨fun ⟨w, hw, heq⟩ => hinj heq ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩
    | inr e₂ =>
      change (prismEdgeAct g e₁ ≠ prismEdgeAct g e₂ ∧
          ∃ v, v ∈ Sym2.map (prismAct g) e₁.1 ∧ v ∈ Sym2.map (prismAct g) e₂.1) ↔
        (e₁ ≠ e₂ ∧ ∃ v, v ∈ e₁.1 ∧ v ∈ e₂.1)
      have heinj : prismEdgeAct g e₁ ≠ prismEdgeAct g e₂ ↔ e₁ ≠ e₂ :=
        ⟨fun h heq => h (by rw [heq]),
         fun h heq => h (Subtype.ext (Sym2.map.injective hinj (congrArg Subtype.val heq)))⟩
      rw [heinj]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨v, hv1, hv2⟩
        rw [Sym2.mem_map] at hv1 hv2
        obtain ⟨w₁, hw₁, rfl⟩ := hv1; obtain ⟨w₂, hw₂, heq⟩ := hv2
        exact ⟨w₁, hw₁, hinj heq ▸ hw₂⟩
      · rintro ⟨v, hv1, hv2⟩
        exact ⟨prismAct g v, Sym2.mem_map.mpr ⟨v, hv1, rfl⟩, Sym2.mem_map.mpr ⟨v, hv2, rfl⟩⟩

/-- Exact fractional total chromatic number $\chi_f''(L_{10}) = \frac{25}{6}$. -/
theorem prismL10_chi_f_eq_25_6 :
    (∃ P : FractionalTotalColoring PrismL10, P.totalWeight = 25 / 6) ∧
    (∀ P : FractionalTotalColoring PrismL10, (25 / 6 : ℚ) ≤ P.totalWeight) := by
  refine ⟨?_, fun P => ?_⟩
  · -- Two C_5 × C_2 orbit seeds with weights 5/2 and 5/3 (total 25/6):
    -- s0 = {0, 7} ⊔ {(1,2), (5,6), (3,8), (4,9)} (profile 2, 2, 2)
    -- s1 = {0, 2, 6} ⊔ {(3,4), (7,8), (9,5)}     (profile 3, 3, 0)
    let s0 : Finset (TotalElem PrismL10) :=
      {Sum.inl 0, Sum.inl 7, Sum.inr (prismTopRim 1), Sum.inr (prismBotRim 0),
       Sum.inr (prismSpoke 3), Sum.inr (prismSpoke 4)}
    let s1 : Finset (TotalElem PrismL10) :=
      {Sum.inl 0, Sum.inl 2, Sum.inl 6, Sum.inr (prismTopRim 3),
       Sum.inr (prismBotRim 2), Sum.inr (prismBotRim 4)}
    have hs0 : IsTotalIndep PrismL10 s0 := by
      intro x hx y hy
      simp only [s0, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hs1 : IsTotalIndep PrismL10 s1 := by
      intro x hx y hy
      simp only [s1, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    let sets : Fin 2 × (Fin 2 × Fin 5) → Finset (TotalElem PrismL10) := fun p =>
      (if p.1.val = 0 then s0 else s1).image (prismTotalAct p.2)
    let wt : Fin 2 × (Fin 2 × Fin 5) → ℚ := fun p =>
      if p.1.val = 0 then (1 / 4 : ℚ) else (1 / 6 : ℚ)
    have hwt : ∀ p, 0 ≤ wt p := fun p => by dsimp [wt]; split_ifs <;> norm_num
    have hind : ∀ p, IsTotalIndep PrismL10 (sets p) := by
      intro ⟨i, g⟩ x hx y hy hadj
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
      have hadj₀ := (prismTotalAct_adj g x₀ y₀).mp hadj
      fin_cases i
      · exact hs0 x₀ (by simpa using hx₀) y₀ (by simpa using hy₀) hadj₀
      · exact hs1 x₀ (by simpa using hx₀) y₀ (by simpa using hy₀) hadj₀
    -- Count orbit hits on every element x ∈ V ⊔ E without reducing Finset.image inside decide:
    -- Vertices & rim edges get ≥ 2 hits from s0 and ≥ 3 hits from s1 (3*2 + 2*3 = 12)
    -- Spokes get ≥ 4 hits from s0 (3*4 = 12)!
    have hact_top : ∀ (g : Fin 2 × Fin 5) (j : Fin 5),
        prismEdgeAct g (prismTopRim j) =
          if g.1.val = 0 then prismTopRim ⟨(j.val + g.2.val) % 5, Nat.mod_lt _ (by omega)⟩
          else prismBotRim ⟨(j.val + g.2.val) % 5, Nat.mod_lt _ (by omega)⟩ := by
      intro g j
      apply Subtype.ext
      revert g j; decide
    have hact_bot : ∀ (g : Fin 2 × Fin 5) (j : Fin 5),
        prismEdgeAct g (prismBotRim j) =
          if g.1.val = 0 then prismBotRim ⟨(j.val + g.2.val) % 5, Nat.mod_lt _ (by omega)⟩
          else prismTopRim ⟨(j.val + g.2.val) % 5, Nat.mod_lt _ (by omega)⟩ := by
      intro g j
      apply Subtype.ext
      revert g j; decide
    have hact_sp : ∀ (g : Fin 2 × Fin 5) (j : Fin 5),
        prismEdgeAct g (prismSpoke j) =
          prismSpoke ⟨(j.val + g.2.val) % 5, Nat.mod_lt _ (by omega)⟩ := by
      intro g j
      apply Subtype.ext
      revert g j; decide
    have h15_sym : ∀ a b : Fin 10, PrismL10.Adj a b →
        ∃ j : Fin 5, s(a, b) = (prismTopRim j).1 ∨ s(a, b) = (prismBotRim j).1 ∨ s(a, b) = (prismSpoke j).1 := by
      decide
    have h15 : ∀ e : PrismL10.edgeSet,
        ∃ j : Fin 5, e = prismTopRim j ∨ e = prismBotRim j ∨ e = prismSpoke j := by
      rintro ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        obtain ⟨j, h | h | h⟩ := h15_sym a b hes
        · exact ⟨j, Or.inl (Subtype.ext h)⟩
        · exact ⟨j, Or.inr (Or.inl (Subtype.ext h))⟩
        · exact ⟨j, Or.inr (Or.inr (Subtype.ext h))⟩
    have hcard_ge_of_pair : ∀ (p : Fin 2 × Fin 5 → Prop) [DecidablePred p]
        (g₁ g₂ : Fin 2 × Fin 5), g₁ ≠ g₂ → p g₁ → p g₂ →
        2 ≤ (Finset.univ.filter p).card := by
      intro p _ g₁ g₂ hne h1 h2
      have hsub : ({g₁, g₂} : Finset (Fin 2 × Fin 5)) ⊆ Finset.univ.filter p := by
        intro g hg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hg with rfl | rfl <;> assumption
      calc 2 = ({g₁, g₂} : Finset (Fin 2 × Fin 5)).card := (Finset.card_pair hne).symm
        _ ≤ (Finset.univ.filter p).card := Finset.card_le_card hsub
    have hcard_ge_of_triple : ∀ (p : Fin 2 × Fin 5 → Prop) [DecidablePred p]
        (g₁ g₂ g₃ : Fin 2 × Fin 5), g₁ ≠ g₂ → g₁ ≠ g₃ → g₂ ≠ g₃ → p g₁ → p g₂ → p g₃ →
        3 ≤ (Finset.univ.filter p).card := by
      intro p _ g₁ g₂ g₃ h12 h13 h23 h1 h2 h3
      have hsub : ({g₁, g₂, g₃} : Finset (Fin 2 × Fin 5)) ⊆ Finset.univ.filter p := by
        intro g hg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hg with rfl | rfl | rfl <;> assumption
      have hc : ({g₁, g₂, g₃} : Finset (Fin 2 × Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      exact hc ▸ Finset.card_le_card hsub
    have hcard_ge_of_quad : ∀ (p : Fin 2 × Fin 5 → Prop) [DecidablePred p]
        (g₁ g₂ g₃ g₄ : Fin 2 × Fin 5),
        g₁ ≠ g₂ → g₁ ≠ g₃ → g₁ ≠ g₄ → g₂ ≠ g₃ → g₂ ≠ g₄ → g₃ ≠ g₄ →
        p g₁ → p g₂ → p g₃ → p g₄ →
        4 ≤ (Finset.univ.filter p).card := by
      intro p _ g₁ g₂ g₃ g₄ h12 h13 h14 h23 h24 h34 h1 h2 h3 h4
      have hsub : ({g₁, g₂, g₃, g₄} : Finset (Fin 2 × Fin 5)) ⊆ Finset.univ.filter p := by
        intro g hg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hg with rfl | rfl | rfl | rfl <;> assumption
      have hc : ({g₁, g₂, g₃, g₄} : Finset (Fin 2 × Fin 5)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
            Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
      exact hc ▸ Finset.card_le_card hsub
    have hcov_counts : ∀ x : TotalElem PrismL10,
        3 * (Finset.univ.filter (fun g : Fin 2 × Fin 5 => x ∈ s0.image (prismTotalAct g))).card +
        2 * (Finset.univ.filter (fun g : Fin 2 × Fin 5 => x ∈ s1.image (prismTotalAct g))).card ≥ 12 := by
      rintro (v | e)
      · have h2 : 2 ≤ (Finset.univ.filter (fun g : Fin 2 × Fin 5 => Sum.inl v ∈ s0.image (prismTotalAct g))).card := by
          have hsub : Finset.univ.filter (fun g : Fin 2 × Fin 5 => prismAct g 0 = v ∨ prismAct g 7 = v) ⊆
              Finset.univ.filter (fun g : Fin 2 × Fin 5 => Sum.inl v ∈ s0.image (prismTotalAct g)) := by
            intro g hg
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
            rcases hg with h | h
            · exact Finset.mem_image.mpr ⟨Sum.inl 0, by simp [s0], by simp [prismTotalAct, h]⟩
            · exact Finset.mem_image.mpr ⟨Sum.inl 7, by simp [s0], by simp [prismTotalAct, h]⟩
          have hc : 2 ≤ (Finset.univ.filter (fun g : Fin 2 × Fin 5 => prismAct g 0 = v ∨ prismAct g 7 = v)).card := by
            revert v; decide
          exact le_trans hc (Finset.card_le_card hsub)
        have h3 : 3 ≤ (Finset.univ.filter (fun g : Fin 2 × Fin 5 => Sum.inl v ∈ s1.image (prismTotalAct g))).card := by
          have hsub : Finset.univ.filter (fun g : Fin 2 × Fin 5 =>
                prismAct g 0 = v ∨ prismAct g 2 = v ∨ prismAct g 6 = v) ⊆
              Finset.univ.filter (fun g : Fin 2 × Fin 5 => Sum.inl v ∈ s1.image (prismTotalAct g)) := by
            intro g hg
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
            rcases hg with h | h | h
            · exact Finset.mem_image.mpr ⟨Sum.inl 0, by simp [s1], by simp [prismTotalAct, h]⟩
            · exact Finset.mem_image.mpr ⟨Sum.inl 2, by simp [s1], by simp [prismTotalAct, h]⟩
            · exact Finset.mem_image.mpr ⟨Sum.inl 6, by simp [s1], by simp [prismTotalAct, h]⟩
          have hc : 3 ≤ (Finset.univ.filter (fun g : Fin 2 × Fin 5 =>
                prismAct g 0 = v ∨ prismAct g 2 = v ∨ prismAct g 6 = v)).card := by
            revert v; decide
          exact le_trans hc (Finset.card_le_card hsub)
        omega
      · obtain ⟨j, rfl | rfl | rfl⟩ := h15 e
        · -- Top rim j
          have h2 : 2 ≤ (Finset.univ.filter (fun g : Fin 2 × Fin 5 =>
              Sum.inr (prismTopRim j) ∈ s0.image (prismTotalAct g))).card := by
            refine hcard_ge_of_pair _ (0, ⟨(j.val + 4) % 5, Nat.mod_lt _ (by omega)⟩) (1, j)
              (by intro h; have := congrArg (fun p => p.1.val) h; simp at this) ?_ ?_
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismTopRim 1), by simp [s0], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismTopRim 1)) = _
              rw [hact_top]; simp only [Fin.val_zero, ↓reduceIte]
              congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismBotRim 0), by simp [s0], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismBotRim 0)) = _
              rw [hact_bot]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
              congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
          have h3 : 3 ≤ (Finset.univ.filter (fun g : Fin 2 × Fin 5 =>
              Sum.inr (prismTopRim j) ∈ s1.image (prismTotalAct g))).card := by
            refine hcard_ge_of_triple _
              (0, ⟨(j.val + 2) % 5, Nat.mod_lt _ (by omega)⟩)
              (1, ⟨(j.val + 3) % 5, Nat.mod_lt _ (by omega)⟩)
              (1, ⟨(j.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)
              (by intro h; have := congrArg (fun p => p.1.val) h; simp at this)
              (by intro h; have := congrArg (fun p => p.1.val) h; simp at this)
              (by intro h; have := congrArg (fun p => p.2.val) h; dsimp only at this; have := j.isLt; omega) ?_ ?_ ?_
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismTopRim 3), by simp [s1], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismTopRim 3)) = _
              rw [hact_top]; simp only [Fin.val_zero, ↓reduceIte]
              congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismBotRim 2), by simp [s1], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismBotRim 2)) = _
              rw [hact_bot]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
              congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismBotRim 4), by simp [s1], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismBotRim 4)) = _
              rw [hact_bot]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
              congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
          omega
        · -- Bottom rim j
          have h2 : 2 ≤ (Finset.univ.filter (fun g : Fin 2 × Fin 5 =>
              Sum.inr (prismBotRim j) ∈ s0.image (prismTotalAct g))).card := by
            refine hcard_ge_of_pair _ (1, ⟨(j.val + 4) % 5, Nat.mod_lt _ (by omega)⟩) (0, j)
              (by intro h; have := congrArg (fun p => p.1.val) h; simp at this) ?_ ?_
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismTopRim 1), by simp [s0], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismTopRim 1)) = _
              rw [hact_top]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
              congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismBotRim 0), by simp [s0], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismBotRim 0)) = _
              rw [hact_bot]; simp only [Fin.val_zero, ↓reduceIte]
              congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
          have h3 : 3 ≤ (Finset.univ.filter (fun g : Fin 2 × Fin 5 =>
              Sum.inr (prismBotRim j) ∈ s1.image (prismTotalAct g))).card := by
            refine hcard_ge_of_triple _
              (1, ⟨(j.val + 2) % 5, Nat.mod_lt _ (by omega)⟩)
              (0, ⟨(j.val + 3) % 5, Nat.mod_lt _ (by omega)⟩)
              (0, ⟨(j.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)
              (by intro h; have := congrArg (fun p => p.1.val) h; simp at this)
              (by intro h; have := congrArg (fun p => p.1.val) h; simp at this)
              (by intro h; have := congrArg (fun p => p.2.val) h; dsimp only at this; have := j.isLt; omega) ?_ ?_ ?_
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismTopRim 3), by simp [s1], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismTopRim 3)) = _
              rw [hact_top]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
              congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismBotRim 2), by simp [s1], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismBotRim 2)) = _
              rw [hact_bot]; simp only [Fin.val_zero, ↓reduceIte]
              congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismBotRim 4), by simp [s1], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismBotRim 4)) = _
              rw [hact_bot]; simp only [Fin.val_zero, ↓reduceIte]
              congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
          omega
        · -- Spoke j: 4 hits in s0
          have h4 : 4 ≤ (Finset.univ.filter (fun g : Fin 2 × Fin 5 =>
              Sum.inr (prismSpoke j) ∈ s0.image (prismTotalAct g))).card := by
            refine hcard_ge_of_quad _
              (0, ⟨(j.val + 2) % 5, Nat.mod_lt _ (by omega)⟩)
              (1, ⟨(j.val + 2) % 5, Nat.mod_lt _ (by omega)⟩)
              (0, ⟨(j.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)
              (1, ⟨(j.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)
              (by intro h; have := congrArg (fun p => p.1.val) h; simp at this)
              (by intro h; have := congrArg (fun p => p.2.val) h; dsimp only at this; have := j.isLt; omega)
              (by intro h; have := congrArg (fun p => p.1.val) h; simp at this)
              (by intro h; have := congrArg (fun p => p.1.val) h; simp at this)
              (by intro h; have := congrArg (fun p => p.2.val) h; dsimp only at this; have := j.isLt; omega)
              (by intro h; have := congrArg (fun p => p.1.val) h; simp at this) ?_ ?_ ?_ ?_
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismSpoke 3), by simp [s0], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismSpoke 3)) = _
              rw [hact_sp]; congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismSpoke 3), by simp [s0], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismSpoke 3)) = _
              rw [hact_sp]; congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismSpoke 4), by simp [s0], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismSpoke 4)) = _
              rw [hact_sp]; congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
            · refine Finset.mem_image.mpr ⟨Sum.inr (prismSpoke 4), by simp [s0], ?_⟩
              change Sum.inr (prismEdgeAct _ (prismSpoke 4)) = _
              rw [hact_sp]; congr 2; apply Fin.ext; dsimp only; have := j.isLt; omega
          omega
    have hcov : ∀ x : TotalElem PrismL10,
        1 ≤ ∑ p : Fin 2 × (Fin 2 × Fin 5), if x ∈ sets p then wt p else 0 := by
      intro x
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have h0 : (∑ g : Fin 2 × Fin 5, if x ∈ sets (0, g) then wt (0, g) else 0) =
          ((Finset.univ.filter (fun g : Fin 2 × Fin 5 => x ∈ s0.image (prismTotalAct g))).card : ℚ) * (1 / 4) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [sets, wt, Fin.val_zero, ↓reduceIte]; split_ifs <;> norm_num
      have h1 : (∑ g : Fin 2 × Fin 5, if x ∈ sets (1, g) then wt (1, g) else 0) =
          ((Finset.univ.filter (fun g : Fin 2 × Fin 5 => x ∈ s1.image (prismTotalAct g))).card : ℚ) * (1 / 6) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [sets, wt, Fin.val_one, one_ne_zero, ↓reduceIte]; split_ifs <;> norm_num
      rw [h0, h1]
      have hc : (12 : ℚ) ≤ 3 * ((Finset.univ.filter (fun g : Fin 2 × Fin 5 => x ∈ s0.image (prismTotalAct g))).card : ℚ) +
          2 * ((Finset.univ.filter (fun g : Fin 2 × Fin 5 => x ∈ s1.image (prismTotalAct g))).card : ℚ) := by
        exact_mod_cast hcov_counts x
      linarith
    refine ⟨FractionalTotalColoring.ofIndexed PrismL10 sets wt hwt hind hcov, ?_⟩
    rw [FractionalTotalColoring.totalWeight_ofIndexed, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [wt]
    norm_num
  · have h := fractional_ge_card_div_alpha PrismL10 P
    rw [Fintype.card_fin, card_edges_prismL10, prismL10_alphaTotal_eq_six] at h
    norm_num at h
    exact h

/-- **Theorem 3.1 Stratum-III Witness ($L_{10} = C_5 \square K_2$)**:
$L_{10}$ is 3-regular on 10 vertices and 15 edges, Chetwynd–Hilton conformable, satisfies
$\alpha(T(L_{10})) = 6$ and exact $\chi_f''(L_{10}) = \frac{25}{6} > 4$, and is Type 2 ($\chi''(L_{10}) = 5$). -/
theorem prismL10_stratum_iii_witness :
    Fintype.card (Fin 10) = 10 ∧
    PrismL10.edgeFinset.card = 15 ∧
    PrismL10.IsRegularOfDegree 3 ∧
    IsConformable PrismL10 ∧
    alphaTotal PrismL10 = 6 ∧
    ((∃ P : FractionalTotalColoring PrismL10, P.totalWeight = 25 / 6) ∧
     (∀ P : FractionalTotalColoring PrismL10, (25 / 6 : ℚ) ≤ P.totalWeight)) ∧
    IsType2 PrismL10 := by
  have hconf : IsConformable PrismL10 := by
    rw [IsConformable, prismL10_maxDegree]
    -- Vertex 4-coloring with classes {0,2,6,9} (size 4), {1,7} (size 2), {3,5} (size 2), {4,8} (size 2)
    let vc : Fin 10 → Fin 4 := ![0, 1, 0, 2, 3, 2, 0, 1, 3, 0]
    refine ⟨vc, ?_, ?_⟩
    · intro u v hadj; revert u v hadj; decide
    · change (Finset.univ.filter (fun c : Fin 4 =>
        (Finset.univ.filter (fun v : Fin 10 => vc v = c)).card % 2 ≠ 10 % 2)).card ≤
        ∑ v : Fin 10, (3 - PrismL10.degree v)
      have hzero : (Finset.univ.filter (fun c : Fin 4 =>
          (Finset.univ.filter (fun v : Fin 10 => vc v = c)).card % 2 ≠ 10 % 2)).card = 0 := by decide
      rw [hzero]; exact Nat.zero_le _
  have hnot4 : ¬ HasProperTotalColoring PrismL10 4 := by
    rintro ⟨f, hf⟩
    have hP := prismL10_chi_f_eq_25_6.2 (FractionalTotalColoring.ofProperTotalColoring PrismL10 hf)
    rw [FractionalTotalColoring.totalWeight_ofProperTotalColoring] at hP
    norm_num at hP
  have hcol5 : HasProperTotalColoring PrismL10 5 := by
    let vCol : Fin 10 → Fin 5 := ![0, 1, 2, 0, 3, 1, 2, 3, 1, 0]
    let eColPair : Fin 10 → Fin 10 → Fin 5 := fun u v =>
      let a := min u.val v.val
      let b := max u.val v.val
      if b = a + 5 then 4
      else if a = 0 ∧ b = 1 then 2
      else if a = 1 ∧ b = 2 then 3
      else if a = 2 ∧ b = 3 then 1
      else if a = 3 ∧ b = 4 then 2
      else if a = 0 ∧ b = 4 then 1
      else if a = 5 ∧ b = 6 then 0
      else if a = 6 ∧ b = 7 then 1
      else if a = 7 ∧ b = 8 then 2
      else if a = 8 ∧ b = 9 then 3
      else if a = 5 ∧ b = 9 then 2
      else 0
    have heSym : ∀ u v : Fin 10, eColPair u v = eColPair v u := by decide
    have hvv : ∀ u v : Fin 10, PrismL10.Adj u v → vCol u ≠ vCol v := by decide
    have hve : ∀ u v : Fin 10, PrismL10.Adj u v → vCol u ≠ eColPair u v := by decide
    have hee : ∀ z a b : Fin 10, PrismL10.Adj z a → PrismL10.Adj z b → a ≠ b →
        eColPair z a ≠ eColPair z b := by decide
    let eCol : PrismL10.edgeSet → Fin 5 := fun e => Sym2.lift ⟨eColPair, heSym⟩ e.1
    let f : TotalElem PrismL10 → Fin 5 := fun x => match x with | Sum.inl v => vCol v | Sum.inr e => eCol e
    refine ⟨f, ?_⟩
    intro x y hadj
    cases x with
    | inl u =>
      cases y with
      | inl v => exact hvv u v hadj
      | inr e =>
        rcases e with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hadj with h | h
          · rw [h]; exact hve a b hes
          · change vCol u ≠ eColPair a b
            rw [h, heSym a b]
            exact hve b a ((PrismL10.adj_comm a b).mp hes)
    | inr e₁ =>
      cases y with
      | inl u =>
        rcases e₁ with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hadj with h | h
          · rw [h]; exact (hve a b hes).symm
          · change eColPair a b ≠ vCol u
            rw [h, heSym a b]
            exact (hve b a ((PrismL10.adj_comm a b).mp hes)).symm
      | inr e₂ =>
        rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
        induction es₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction es₂ using Sym2.ind with
          | _ a₂ b₂ =>
            obtain ⟨hne, w, hw1, hw2⟩ := hadj
            have hne_sym : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
            change eColPair a₁ b₁ ≠ eColPair a₂ b₂
            rcases Sym2.mem_iff.mp hw1 with h1 | h1 <;>
            rcases Sym2.mem_iff.mp hw2 with h2 | h2
            · rw [← h1] at hes₁ hne_sym ⊢; rw [← h2] at hes₂ hne_sym ⊢
              exact hee w b₁ b₂ hes₁ hes₂ (fun heq => hne_sym (by rw [heq]))
            · rw [← h1] at hes₁ hne_sym ⊢; rw [← h2] at hes₂ hne_sym ⊢
              rw [heSym a₂ w]
              exact hee w b₁ a₂ hes₁ ((PrismL10.adj_comm a₂ w).mp hes₂)
                (fun heq => hne_sym (by rw [heq, Sym2.eq_swap]))
            · rw [← h1] at hes₁ hne_sym ⊢; rw [← h2] at hes₂ hne_sym ⊢
              rw [heSym a₁ w]
              exact hee w a₁ b₂ ((PrismL10.adj_comm a₁ w).mp hes₁) hes₂
                (fun heq => hne_sym (by rw [heq, Sym2.eq_swap]))
            · rw [← h1] at hes₁ hne_sym ⊢; rw [← h2] at hes₂ hne_sym ⊢
              rw [heSym a₁ w, heSym a₂ w]
              exact hee w a₁ a₂ ((PrismL10.adj_comm a₁ w).mp hes₁) ((PrismL10.adj_comm a₂ w).mp hes₂)
                (fun heq => hne_sym (by rw [heq]))
  exact ⟨rfl, card_edges_prismL10, prismL10_isRegularOfDegree, hconf, prismL10_alphaTotal_eq_six,
         prismL10_chi_f_eq_25_6, by rw [IsType2, prismL10_maxDegree]; exact ⟨hnot4, hcol5⟩⟩

/-- **Theorem 3.1(b) Handshaking Parity at $n = 7$**: Any $r$-regular simple graph on $7$ vertices
has even degree $r \in \{0, 2, 4, 6\}$. -/
theorem n7_regular_degree_even (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 := by
  have h2m : 2 * G.edgeFinset.card = 7 * r := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp [hreg.degree_eq]
  have hle : r ≤ 6 := by
    have h0 := hreg 0
    have hlt := G.degree_lt_card_verts 0
    rw [Fintype.card_fin] at hlt
    omega
  omega

/-- The 4-regular complement $\overline{C_7}$ on `Fin 7` (circulant $C_7(2, 3)$). -/
def CompC7 : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ¬ (OddCycle 3).Adj u v
  symm := ⟨fun u v ⟨hne, h⟩ => ⟨hne.symm, fun h' => h (((OddCycle 3).adj_comm v u).mp h')⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance instDecidableRelCompC7 : DecidableRel CompC7.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ (OddCycle 3).Adj u v))

/-- **Theorem 3.1(b) Analytic Proof for $\overline{C_7}$**: $\alpha(T(\overline{C_7})) \le 4$,
hence $\chi_f''(\overline{C_7}) \ge \frac{21}{4} > 5 = r + 1$ (no LP gap at $n = 7$!). -/
theorem compC7_fractional_gt_five :
    CompC7.IsRegularOfDegree 4 ∧
    alphaTotal CompC7 ≤ 4 ∧
    (∀ P : FractionalTotalColoring CompC7, (21 / 4 : ℚ) ≤ P.totalWeight) ∧
    ¬ HasProperTotalColoring CompC7 5 := by
  have hreg : CompC7.IsRegularOfDegree 4 := by intro v; fin_cases v <;> decide
  have h2m : 2 * CompC7.edgeFinset.card = 28 := by
    rw [← CompC7.sum_degrees_eq_twice_card_edges]; simp [hreg.degree_eq]
  have halpha : alphaTotal CompC7 ≤ 4 := by
    refine alphaTotal_le_of_forall CompC7 fun I hI => ?_
    have hstar := card_verts_add_two_mul_edges_le CompC7 hI
    rw [Fintype.card_fin] at hstar
    -- Prove |indepVerts| ≤ 2 because α(CompC7) = ω(C_7) = 2!
    have hV_le2 : (indepVerts CompC7 I).card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ (indepVerts CompC7 I).card := by omega
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h3
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha, ht_card]; omega : 0 < (t.erase a).card)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, ht_card]; omega : 0 < ((t.erase a).erase b).card)
      have ha_t := ha
      have hb_ne := (Finset.mem_erase.mp hb).1; have hb_t := (Finset.mem_erase.mp hb).2
      have hc_neb := (Finset.mem_erase.mp hc).1
      have hc_nea := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hc_t := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
      have haI : Sum.inl a ∈ I := (Finset.mem_filter.mp (ht_sub ha_t)).2
      have hbI : Sum.inl b ∈ I := (Finset.mem_filter.mp (ht_sub hb_t)).2
      have hcI : Sum.inl c ∈ I := (Finset.mem_filter.mp (ht_sub hc_t)).2
      have hab : ¬ CompC7.Adj a b := fun h => hI _ haI _ hbI h
      have hbc : ¬ CompC7.Adj b c := fun h => hI _ hbI _ hcI h
      have hac : ¬ CompC7.Adj a c := fun h => hI _ haI _ hcI h
      -- No triangle in C_7!
      have hno3 : ∀ x y z : Fin 7, y ≠ x → z ≠ y → z ≠ x →
          ¬ CompC7.Adj x y → ¬ CompC7.Adj y z → ¬ CompC7.Adj x z → False := by decide
      exact hno3 a b c hb_ne hc_neb hc_nea hab hbc hac
    rw [card_eq_indepVerts_add_indepEdges]
    omega
  have hlb : ∀ P : FractionalTotalColoring CompC7, (21 / 4 : ℚ) ≤ P.totalWeight := by
    intro P
    have h := fractional_ge_card_div_alpha CompC7 P
    have hpos : (0 : ℚ) < (alphaTotal CompC7 : ℚ) := by
      have : 1 ≤ alphaTotal CompC7 := alphaTotal_pos CompC7
      exact_mod_cast this
    have hle4 : (alphaTotal CompC7 : ℚ) ≤ 4 := by exact_mod_cast halpha
    have hstep : ((21 : ℚ) / 4) ≤ ((Fintype.card (Fin 7) : ℚ) + (CompC7.edgeFinset.card : ℚ)) / (alphaTotal CompC7 : ℚ) := by
      have hnum : (Fintype.card (Fin 7) : ℚ) + (CompC7.edgeFinset.card : ℚ) = 21 := by
        rw [Fintype.card_fin, show CompC7.edgeFinset.card = 14 by omega]; norm_num
      rw [hnum]
      exact div_le_div_of_nonneg_left (by norm_num) hpos hle4
    exact le_trans hstep h
  have hnot5 : ¬ HasProperTotalColoring CompC7 5 := by
    rintro ⟨f, hf⟩
    have hP := hlb (FractionalTotalColoring.ofProperTotalColoring CompC7 hf)
    rw [FractionalTotalColoring.totalWeight_ofProperTotalColoring] at hP
    norm_num at hP
  exact ⟨hreg, halpha, hlb, hnot5⟩

theorem CompC3uC4_symm :
    Symmetric (fun u v : Fin 7 =>
      (u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val) ∨
      (u.val = 3 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 3) ∨
      (u.val = 4 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 4)) := by
  intro u v h; tauto

theorem CompC3uC4_loopless :
    Std.Irrefl (fun u v : Fin 7 =>
      (u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val) ∨
      (u.val = 3 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 3) ∨
      (u.val = 4 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 4)) :=
  ⟨by intro u h; omega⟩

/-- The 4-regular complement $\overline{C_3 \sqcup C_4} = I_3 + 2K_2$ on `Fin 7`:
`I_3 = {0, 1, 2}` (independent), `Q = {3, 4, 5, 6}` with matching `{3,5}, {4,6}`,
plus all 12 edges between `I_3` and `Q`. -/
def CompC3uC4 : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val) ∨
    (u.val = 3 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 3) ∨
    (u.val = 4 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 4)
  symm := ⟨CompC3uC4_symm⟩
  loopless := CompC3uC4_loopless

instance instDecidableRelCompC3uC4 : DecidableRel CompC3uC4.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val) ∨
    (u.val = 3 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 3) ∨
    (u.val = 4 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 4)))

/-- **Theorem 3.1(b) XOR Latin-Square Witness for $\overline{C_3 \sqcup C_4}$**:
4-regular on 7 vertices and **Type 1** ($\chi_f'' = \chi'' = 5$, zero LP gap!). -/
theorem compC3uC4_isType1 :
    CompC3uC4.IsRegularOfDegree 4 ∧ IsType1 CompC3uC4 := by
  have hreg : CompC3uC4.IsRegularOfDegree 4 := by intro v; fin_cases v <;> decide
  have hΔ : CompC3uC4.maxDegree = 4 := hreg.maxDegree_eq
  refine ⟨hreg, ?_⟩
  rw [IsType1, hΔ]
  -- Exact XOR Latin square coloring from m1-report.md lines 480–483:
  -- Color 0: vertices {0,1,2} and edges {3,5}, {4,6}
  -- Color (a ^^^ b) + 1 ∈ {1,2,3,4}: edge {u_a, q_b} (a ∈ {0,1,2}, b ∈ {0,1,2,3}) and vertex q_b (a = 3)!
  let latin4 : Fin 4 → Fin 4 → Fin 5 :=
    ![![1, 2, 3, 4], ![2, 1, 4, 3], ![3, 4, 1, 2], ![4, 3, 2, 1]]
  let vCol : Fin 7 → Fin 5 := fun v =>
    if h : v.val < 3 then 0 else latin4 3 ⟨v.val - 3, by omega⟩
  let eColPair : Fin 7 → Fin 7 → Fin 5 := fun u v =>
    if hu : u.val < 3 then
      if hv : 3 ≤ v.val then latin4 ⟨u.val, by omega⟩ ⟨v.val - 3, by omega⟩ else 0
    else if hv : v.val < 3 then
      latin4 ⟨v.val, by omega⟩ ⟨u.val - 3, by omega⟩
    else 0
  have heSym : ∀ u v : Fin 7, eColPair u v = eColPair v u := by decide
  have hvv : ∀ u v : Fin 7, CompC3uC4.Adj u v → vCol u ≠ vCol v := by decide
  have hve : ∀ u v : Fin 7, CompC3uC4.Adj u v → vCol u ≠ eColPair u v := by decide
  have hee : ∀ z a b : Fin 7, CompC3uC4.Adj z a → CompC3uC4.Adj z b → a ≠ b →
      eColPair z a ≠ eColPair z b := by decide
  let eCol : CompC3uC4.edgeSet → Fin 5 := fun e => Sym2.lift ⟨eColPair, heSym⟩ e.1
  let f : TotalElem CompC3uC4 → Fin 5 := fun x => match x with | Sum.inl v => vCol v | Sum.inr e => eCol e
  refine ⟨f, ?_⟩
  intro x y hadj
  cases x with
  | inl u =>
    cases y with
    | inl v => exact hvv u v hadj
    | inr e =>
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hadj with h | h
        · rw [h]; exact hve a b hes
        · change vCol u ≠ eColPair a b
          rw [h, heSym a b]
          exact hve b a ((CompC3uC4.adj_comm a b).mp hes)
  | inr e₁ =>
    cases y with
    | inl u =>
      rcases e₁ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hadj with h | h
        · rw [h]; exact (hve a b hes).symm
        · change eColPair a b ≠ vCol u
          rw [h, heSym a b]
          exact (hve b a ((CompC3uC4.adj_comm a b).mp hes)).symm
    | inr e₂ =>
      rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
      induction es₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction es₂ using Sym2.ind with
        | _ a₂ b₂ =>
          obtain ⟨hne, w, hw1, hw2⟩ := hadj
          have hne_sym : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
          change eColPair a₁ b₁ ≠ eColPair a₂ b₂
          rcases Sym2.mem_iff.mp hw1 with h1 | h1 <;>
          rcases Sym2.mem_iff.mp hw2 with h2 | h2
          · rw [← h1] at hes₁ hne_sym ⊢; rw [← h2] at hes₂ hne_sym ⊢
            exact hee w b₁ b₂ hes₁ hes₂ (fun heq => hne_sym (by rw [heq]))
          · rw [← h1] at hes₁ hne_sym ⊢; rw [← h2] at hes₂ hne_sym ⊢
            rw [heSym a₂ w]
            exact hee w b₁ a₂ hes₁ ((CompC3uC4.adj_comm a₂ w).mp hes₂)
              (fun heq => hne_sym (by rw [heq, Sym2.eq_swap]))
          · rw [← h1] at hes₁ hne_sym ⊢; rw [← h2] at hes₂ hne_sym ⊢
            rw [heSym a₁ w]
            exact hee w a₁ b₂ ((CompC3uC4.adj_comm a₁ w).mp hes₁) hes₂
              (fun heq => hne_sym (by rw [heq, Sym2.eq_swap]))
          · rw [← h1] at hes₁ hne_sym ⊢; rw [← h2] at hes₂ hne_sym ⊢
            rw [heSym a₁ w, heSym a₂ w]
            exact hee w a₁ a₂ ((CompC3uC4.adj_comm a₁ w).mp hes₁) ((CompC3uC4.adj_comm a₂ w).mp hes₂)
              (fun heq => hne_sym (by rw [heq]))

theorem C3uC4_symm :
    Symmetric (fun u v : Fin 7 =>
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
      (u.val = 3 ∧ (v.val = 4 ∨ v.val = 6)) ∨
      (u.val = 4 ∧ (v.val = 3 ∨ v.val = 5)) ∨
      (u.val = 5 ∧ (v.val = 4 ∨ v.val = 6)) ∨
      (u.val = 6 ∧ (v.val = 5 ∨ v.val = 3))) := by
  intro u v h; rcases h with ⟨h1, h2, h3⟩ | h; exact Or.inl ⟨h2, h1, h3.symm⟩; tauto

theorem C3uC4_loopless :
    Std.Irrefl (fun u v : Fin 7 =>
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
      (u.val = 3 ∧ (v.val = 4 ∨ v.val = 6)) ∨
      (u.val = 4 ∧ (v.val = 3 ∨ v.val = 5)) ∨
      (u.val = 5 ∧ (v.val = 4 ∨ v.val = 6)) ∨
      (u.val = 6 ∧ (v.val = 5 ∨ v.val = 3))) :=
  ⟨by intro u h; omega⟩

/-- Remaining 4 regular $n = 7$ graphs: `⊥` ($E_7$, Type 1), `OddCycle 3` ($C_7$, $\chi_f'' \ge 7/2 > 3$),
`C_3 ⊔ C_4` ($\chi_f'' \ge 4 > 3$), and `⊤` ($K_7$, Type 1). -/
def C3uC4 : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (u.val = 3 ∧ (v.val = 4 ∨ v.val = 6)) ∨
    (u.val = 4 ∧ (v.val = 3 ∨ v.val = 5)) ∨
    (u.val = 5 ∧ (v.val = 4 ∨ v.val = 6)) ∨
    (u.val = 6 ∧ (v.val = 5 ∨ v.val = 3))
  symm := ⟨C3uC4_symm⟩
  loopless := C3uC4_loopless

instance instDecidableRelC3uC4 : DecidableRel C3uC4.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (u.val = 3 ∧ (v.val = 4 ∨ v.val = 6)) ∨
    (u.val = 4 ∧ (v.val = 3 ∨ v.val = 5)) ∨
    (u.val = 5 ∧ (v.val = 4 ∨ v.val = 6)) ∨
    (u.val = 6 ∧ (v.val = 5 ∨ v.val = 3))))

/-- **Theorem 3.1(b) All 6 Regular $n = 7$ Graphs Have Zero Regular LP Gap**:
- $E_7$ ($r=0$): Type 1 ($\chi_f'' = \chi'' = 1$);
- $C_7$ ($r=2$): $\alpha(T(C_7)) \le 4 \implies \chi_f''(C_7) \ge 7/2 > 3$;
- $C_3 \sqcup C_4$ ($r=2$): contains $C_4$ so $\chi_f'' \ge 4 > 3$;
- $\overline{C_7}$ ($r=4$): $\alpha(T(\overline{C_7})) \le 4 \implies \chi_f'' \ge 21/4 > 5$;
- $\overline{C_3 \sqcup C_4}$ ($r=4$): Type 1 ($\chi_f'' = \chi'' = 5$);
- $K_7$ ($r=6$): Type 1 ($\chi_f'' = \chi'' = 7$). -/
theorem n7_all_six_regular_zero_lp_gap :
    IsType1 (⊥ : SimpleGraph (Fin 7)) ∧
    (∀ P : FractionalTotalColoring (OddCycle 3), (7 / 2 : ℚ) ≤ P.totalWeight) ∧
    (∀ P : FractionalTotalColoring C3uC4, (4 : ℚ) ≤ P.totalWeight) ∧
    (∀ P : FractionalTotalColoring CompC7, (21 / 4 : ℚ) ≤ P.totalWeight) ∧
    IsType1 CompC3uC4 ∧
    IsType1 (⊤ : SimpleGraph (Fin 7)) := by
  refine ⟨?_, ?_, ?_, compC7_fractional_gt_five.2.2.1, compC3uC4_isType1.2, ?_⟩
  · -- E_7 is Type 1 (Δ = 0, 1 total color)
    have hΔ : (⊥ : SimpleGraph (Fin 7)).maxDegree = 0 := by
      have hreg : (⊥ : SimpleGraph (Fin 7)).IsRegularOfDegree 0 := by
        intro v; rw [← SimpleGraph.card_neighborFinset_eq_degree]; simp
      exact hreg.maxDegree_eq
    rw [IsType1, hΔ]
    refine ⟨fun _ => 0, ?_⟩
    rintro (u | ⟨_, h⟩) (v | ⟨_, h⟩) hadj
    · exact False.elim hadj
    · simp at h
    · simp at h
    · simp at h
  · -- C_7: α(T(C_7)) ≤ 4 via |S| + 2|M| ≤ 7 AND 2|S| + |M| ≤ 7 (sum of s_i + e_i + s_{i+1} ≤ 1)!
    intro P
    have halpha : alphaTotal (OddCycle 3) ≤ 4 := by
      refine alphaTotal_le_of_forall (OddCycle 3) fun I hI => ?_
      have hstar := card_verts_add_two_mul_edges_le (OddCycle 3) hI
      rw [Fintype.card_fin] at hstar
      -- Canonical edges e_i = {i, (i+1)%7} of OddCycle 3
      let nxt7 : Fin (2 * 3 + 1) → Fin (2 * 3 + 1) :=
        fun i => ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩
      have hadj7 : ∀ i : Fin (2 * 3 + 1), (OddCycle 3).Adj i (nxt7 i) := by decide
      let edge7 : Fin (2 * 3 + 1) → (OddCycle 3).edgeSet :=
        fun i => ⟨s(i, nxt7 i), hadj7 i⟩
      have hbij7 : Function.Bijective nxt7 :=
        (Fintype.bijective_iff_injective_and_card nxt7).mpr ⟨by decide, rfl⟩
      have hedge7_inj : Function.Injective edge7 := by
        intro a b h
        have hv : s(a, nxt7 a) = s(b, nxt7 b) := congrArg Subtype.val h
        have hdec : ∀ x y : Fin (2 * 3 + 1), s(x, nxt7 x) = s(y, nxt7 y) → x = y := by decide
        exact hdec a b hv
      have h2m_c7 : 2 * (OddCycle 3).edgeFinset.card = 14 := by
        rw [← (OddCycle 3).sum_degrees_eq_twice_card_edges]
        simp [(oddCycle_isRegularOfDegree (by omega : 1 ≤ 3)).degree_eq]
      have hedge7_bij : Function.Bijective edge7 := by
        refine (Fintype.bijective_iff_injective_and_card edge7).mpr ⟨hedge7_inj, ?_⟩
        rw [Fintype.card_fin, card_edgeSet_eq_card_edgeFinset]; omega
      -- On every edge {i, nxt7 i}, at most one of {i, nxt7 i, edge7 i} lies in I:
      -- summing over all 7 edges gives 2|S| + |M| ≤ 7!
      have hsum_le : ∑ i : Fin (2 * 3 + 1),
          ((if Sum.inl i ∈ I then 1 else 0) +
           (if Sum.inl (nxt7 i) ∈ I then 1 else 0) +
           (if Sum.inr (edge7 i) ∈ I then 1 else 0)) ≤ 7 := by
        calc ∑ i : Fin (2 * 3 + 1),
              ((if Sum.inl i ∈ I then 1 else 0) +
               (if Sum.inl (nxt7 i) ∈ I then 1 else 0) +
               (if Sum.inr (edge7 i) ∈ I then 1 else 0))
            ≤ ∑ _i : Fin (2 * 3 + 1), 1 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases h1 : Sum.inl i ∈ I <;>
              by_cases h2 : Sum.inl (nxt7 i) ∈ I <;>
              by_cases h3 : Sum.inr (edge7 i) ∈ I
              · exact False.elim (hI _ h1 _ h2 (hadj7 i))
              · exact False.elim (hI _ h1 _ h2 (hadj7 i))
              · exact False.elim (hI _ h1 _ h3 (Sym2.mem_mk_left _ _))
              · simp [h1, h2, h3]
              · exact False.elim (hI _ h2 _ h3 (Sym2.mem_mk_right _ _))
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
          _ = 7 := by simp
      simp only [Finset.sum_add_distrib] at hsum_le
      have hreidx_v : (∑ i : Fin (2 * 3 + 1), if Sum.inl (nxt7 i) ∈ I then 1 else 0) =
          ∑ i : Fin (2 * 3 + 1), if Sum.inl i ∈ I then 1 else 0 :=
        Fintype.sum_bijective nxt7 hbij7
          (fun i => if Sum.inl (nxt7 i) ∈ I then 1 else 0)
          (fun i => if Sum.inl i ∈ I then 1 else 0) (fun _ => rfl)
      have hreidx_e : (∑ i : Fin (2 * 3 + 1), if Sum.inr (edge7 i) ∈ I then 1 else 0) =
          ∑ e : (OddCycle 3).edgeSet, if Sum.inr e ∈ I then 1 else 0 :=
        Fintype.sum_bijective edge7 hedge7_bij
          (fun i => if Sum.inr (edge7 i) ∈ I then 1 else 0)
          (fun e => if Sum.inr e ∈ I then 1 else 0) (fun _ => rfl)
      rw [hreidx_v, hreidx_e] at hsum_le
      have hV_eq : (indepVerts (OddCycle 3) I).card =
          ∑ i : Fin (2 * 3 + 1), if Sum.inl i ∈ I then 1 else 0 := by
        rw [indepVerts, Finset.card_filter]
      have hE_eq : (indepEdges (OddCycle 3) I).card =
          ∑ e : (OddCycle 3).edgeSet, if Sum.inr e ∈ I then 1 else 0 := by
        rw [indepEdges, Finset.card_filter]
      rw [← hV_eq, ← hE_eq] at hsum_le
      rw [card_eq_indepVerts_add_indepEdges]
      omega
    have h2m : 2 * (OddCycle 3).edgeFinset.card = 14 := by
      rw [← (OddCycle 3).sum_degrees_eq_twice_card_edges]
      simp [(oddCycle_isRegularOfDegree (by omega : 1 ≤ 3)).degree_eq]
    have h := fractional_ge_card_div_alpha (OddCycle 3) P
    have hpos : (0 : ℚ) < (alphaTotal (OddCycle 3) : ℚ) := by
      exact_mod_cast (alphaTotal_pos (OddCycle 3))
    have hle4 : (alphaTotal (OddCycle 3) : ℚ) ≤ 4 := by exact_mod_cast halpha
    have hstep : (7 / 2 : ℚ) ≤ ((Fintype.card (Fin 7) : ℚ) + ((OddCycle 3).edgeFinset.card : ℚ)) /
        (alphaTotal (OddCycle 3) : ℚ) := by
      rw [Fintype.card_fin, show (OddCycle 3).edgeFinset.card = 7 by omega]
      have hnum : ((7 : ℕ) : ℚ) + ((7 : ℕ) : ℚ) = 14 := by norm_num
      rw [hnum]
      calc (7 / 2 : ℚ) = 14 / 4 := by norm_num
        _ ≤ 14 / (alphaTotal (OddCycle 3) : ℚ) := div_le_div_of_nonneg_left (by norm_num) hpos hle4
    exact le_trans hstep h
  · -- C_3 ⊔ C_4: dual weight 1/2 on the 8 total elements of the C_4 component {3,4,5,6}!
    -- Every total matching intersects the 8 elements of C_4 in ≤ 2 elements (since |S∩C_4| + 2|M∩C_4| ≤ 4
    -- and |S∩C_4| = 2 with |M∩C_4| = 1 is impossible on K_{2,2}!).
    intro P
    let e34 : C3uC4.edgeSet := ⟨s(3, 4), by decide⟩
    let e45 : C3uC4.edgeSet := ⟨s(4, 5), by decide⟩
    let e56 : C3uC4.edgeSet := ⟨s(5, 6), by decide⟩
    let e63 : C3uC4.edgeSet := ⟨s(6, 3), by decide⟩
    let c4Elems : Finset (TotalElem C3uC4) :=
      {Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6,
       Sum.inr e34, Sum.inr e45, Sum.inr e56, Sum.inr e63}
    let y : TotalElem C3uC4 → ℚ := fun x => if x ∈ c4Elems then (1 / 2 : ℚ) else 0
    have hy_nn : ∀ x, 0 ≤ y x := fun x => by dsimp [y]; split_ifs <;> norm_num
    have hy_dual : ∀ I, IsTotalIndep C3uC4 I → (∑ x ∈ I, y x) ≤ 1 := by
      intro I hI
      have hrew : (∑ x ∈ I, y x) = ((I ∩ c4Elems).card : ℚ) * (1 / 2) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
        rw [← Finset.sum_filter (s := I) (p := fun x => x ∈ c4Elems)]
        have hflt : I.filter (fun x => x ∈ c4Elems) = I ∩ c4Elems := by ext x; simp
        rw [hflt]
        refine Finset.sum_congr rfl fun _ _ => by simp
      rw [hrew]
      -- Prove (I ∩ c4Elems).card ≤ 2 directly from the 8 elements of C_4!
      have hcard_le2 : (I ∩ c4Elems).card ≤ 2 := by
        let b3 : Bool := decide (Sum.inl 3 ∈ I)
        let b4 : Bool := decide (Sum.inl 4 ∈ I)
        let b5 : Bool := decide (Sum.inl 5 ∈ I)
        let b6 : Bool := decide (Sum.inl 6 ∈ I)
        let b34 : Bool := decide (Sum.inr e34 ∈ I)
        let b45 : Bool := decide (Sum.inr e45 ∈ I)
        let b56 : Bool := decide (Sum.inr e56 ∈ I)
        let b63 : Bool := decide (Sum.inr e63 ∈ I)
        have hsum8 : (I ∩ c4Elems).card =
            (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) +
            (if b34 then 1 else 0) + (if b45 then 1 else 0) + (if b56 then 1 else 0) + (if b63 then 1 else 0) := by
          have h1 : (I ∩ c4Elems).card = ∑ x ∈ c4Elems, if x ∈ I then 1 else 0 := by
            rw [← Finset.card_filter]; congr 1; ext x; simp [and_comm]
          rw [h1]
          dsimp only [c4Elems]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_singleton]
          simp only [b3, b4, b5, b6, b34, b45, b56, b63, decide_eq_true_eq]
          omega
        rw [hsum8]
        have hexcl : ∀ (x y : TotalElem C3uC4), (TotalGraph C3uC4).Adj x y →
            !(decide (x ∈ I) && decide (y ∈ I)) = true := by
          intro x y hadj
          by_contra h
          have hboth : decide (x ∈ I) = true ∧ decide (y ∈ I) = true := by
            cases hx : decide (x ∈ I) <;> cases hy : decide (y ∈ I) <;> simp [hx, hy] at h ⊢
          exact hI x (of_decide_eq_true hboth.1) y (of_decide_eq_true hboth.2) hadj
        have hbool : ∀ (a3 a4 a5 a6 a34 a45 a56 a63 : Bool),
            !(a3 && a4) = true → !(a4 && a5) = true → !(a5 && a6) = true → !(a6 && a3) = true →
            !(a3 && a34) = true → !(a4 && a34) = true → !(a4 && a45) = true → !(a5 && a45) = true →
            !(a5 && a56) = true → !(a6 && a56) = true → !(a6 && a63) = true → !(a3 && a63) = true →
            !(a34 && a45) = true → !(a45 && a56) = true → !(a56 && a63) = true → !(a63 && a34) = true →
            (if a3 then 1 else 0) + (if a4 then 1 else 0) + (if a5 then 1 else 0) + (if a6 then 1 else 0) +
            (if a34 then 1 else 0) + (if a45 then 1 else 0) + (if a56 then 1 else 0) + (if a63 then 1 else 0) ≤ 2 := by
          decide
        exact hbool b3 b4 b5 b6 b34 b45 b56 b63
          (hexcl (Sum.inl 3) (Sum.inl 4) (by decide))
          (hexcl (Sum.inl 4) (Sum.inl 5) (by decide))
          (hexcl (Sum.inl 5) (Sum.inl 6) (by decide))
          (hexcl (Sum.inl 6) (Sum.inl 3) (by decide))
          (hexcl (Sum.inl 3) (Sum.inr e34) (by decide))
          (hexcl (Sum.inl 4) (Sum.inr e34) (by decide))
          (hexcl (Sum.inl 4) (Sum.inr e45) (by decide))
          (hexcl (Sum.inl 5) (Sum.inr e45) (by decide))
          (hexcl (Sum.inl 5) (Sum.inr e56) (by decide))
          (hexcl (Sum.inl 6) (Sum.inr e56) (by decide))
          (hexcl (Sum.inl 6) (Sum.inr e63) (by decide))
          (hexcl (Sum.inl 3) (Sum.inr e63) (by decide))
          (hexcl (Sum.inr e34) (Sum.inr e45) (by decide))
          (hexcl (Sum.inr e45) (Sum.inr e56) (by decide))
          (hexcl (Sum.inr e56) (Sum.inr e63) (by decide))
          (hexcl (Sum.inr e63) (Sum.inr e34) (by decide))
      have hc2 : ((I ∩ c4Elems).card : ℚ) ≤ 2 := by exact_mod_cast hcard_le2
      linarith
    let D : FractionalTotalDual C3uC4 := ⟨y, hy_nn, hy_dual⟩
    have hd := fractional_weak_duality C3uC4 P D
    have hsum_y : D.dualWeight = 4 := by
      change (∑ x : TotalElem C3uC4, y x) = 4
      have hfilt : (∑ x : TotalElem C3uC4, y x) = (c4Elems.card : ℚ) * (1 / 2) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x => x ∈ c4Elems)]
        have h0 : (∑ x ∈ Finset.univ.filter (fun x : TotalElem C3uC4 => ¬ x ∈ c4Elems), y x) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hn := (Finset.mem_filter.mp hx).2; simp [y, hn]
        rw [h0, add_zero]
        have heq : Finset.univ.filter (fun x : TotalElem C3uC4 => x ∈ c4Elems) = c4Elems := by ext x; simp
        rw [heq]
        refine Finset.sum_congr rfl fun x hx => by simp [y, hx]
      rw [hfilt]
      have hc8 : c4Elems.card = 8 := by decide
      rw [hc8]; norm_num
    rw [hsum_y] at hd
    exact hd
  · -- K_7 is Type 1 by Theorem 1.2(c) (`completeGraph_odd_isType1`)
    exact completeGraph_odd_isType1 3

end Theorem31Witnesses

end VizingTotal
