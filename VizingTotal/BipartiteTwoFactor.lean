/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import VizingTotal.Basic
public import VizingTotal.PaperDraft1
public import VizingTotal.Prisms
public import VizingTotal.FanPeel
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Tactic
import VizingTotal.GalvinHDelta

/-!
# Theorems `thm:twofactor`, `thm:c2n`, and Proposition `prop:c4split` (`VizingTotal.BipartiteTwoFactor`)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Proves unconditionally in pure-kernel Lean 4:
- **Graph Isomorphism Transport**: `TotalGraph` isomorphism, `alphaTotal`, `HasProperTotalColoring`,
  `ChiTotalEq`, `IsType1`, `IsType2`, and `FracTotalEq` are invariant under `SimpleGraph.Iso`.
- **Theorem `thm:twofactor` (`paper_twofactor`)**: For every $n \ge 3$ and every $C_4$-free
  $2$-factor $F$ of $K_{n,n}$, the graph $G = K_{n,n} - F$ is $(n - 2)$-regular, bipartite,
  of Type 2 ($\chi''(G) = n$), has $\alpha_T(G) \le n + 1$, and satisfies
  $\chi_f''(G) \ge n^2 / (n + 1)$.
- **Hamiltonian-Cycle Classification (`connected_twoFactor_iso_hamCycleKnn`)**: Every connected
  $2$-regular subgraph $C \le K_{n,n}$ ($n \ge 3$) is isomorphic (preserving parts) to the
  canonical Hamiltonian cycle `HamCycleKnn n`.
- **Theorem `thm:c2n` (`paper_c2n`)**: For every $n \ge 4$ and every connected $2$-factor
  (Hamiltonian cycle) $C$ of $K_{n,n}$, $\chi_f''(K_{n,n} - C) = n^2 / (n + 1)$:
  - $n = 4$: 3-matching orbit witness of weight $16/5$;
  - $5 \le n \le 12$: exact rational weights $z_d \ge 0$ verified in pure kernel;
  - $n \ge 13$: strictly diagonally dominant $\mathbb{Q}$-matrix existence and positivity proof.
- **Proposition `prop:c4split` (`paper_c4split`)**: For $F \cong C_4 \sqcup C_{2n-4}$ in $K_{n,n}$,
  $K_{n,n} - F$ is Type 2 for $n = 4$, and Type 1 for $n = 6$ (explicit $5$-total coloring)
  and every odd $n \ge 5$ (Latin-square prolongation).
-/

@[expose] public section

namespace VizingTotal

open Finset

/-! ## Section 1: Transport of Total-Coloring Invariants Across Graph Isomorphisms -/

section IsoTransport

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem mapEdgeIso_toFun_mem {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ed : G.edgeSet) :
    Sym2.map e ed.1 ∈ H.edgeSet := by
  rcases ed with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ a b => exact (e.map_rel_iff).mpr hes

theorem mapEdgeIso_invFun_mem {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ed : H.edgeSet) :
    Sym2.map e.symm ed.1 ∈ G.edgeSet := by
  rcases ed with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ a b => exact (e.symm.map_rel_iff).mpr hes

theorem mapEdgeIso_left {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ed : G.edgeSet) :
    (⟨Sym2.map e.symm (Sym2.map e ed.1), mapEdgeIso_invFun_mem e ⟨Sym2.map e ed.1, mapEdgeIso_toFun_mem e ed⟩⟩ : G.edgeSet) = ed := by
  apply Subtype.ext; rcases ed with ⟨es, _⟩
  induction es using Sym2.ind with | _ a b => simp

theorem mapEdgeIso_right {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ed : H.edgeSet) :
    (⟨Sym2.map e (Sym2.map e.symm ed.1), mapEdgeIso_toFun_mem e ⟨Sym2.map e.symm ed.1, mapEdgeIso_invFun_mem e ed⟩⟩ : H.edgeSet) = ed := by
  apply Subtype.ext; rcases ed with ⟨es, _⟩
  induction es using Sym2.ind with | _ a b => simp

/-- Map edges along a graph isomorphism `e : G ≃g H`. -/
def mapEdgeIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeSet ≃ H.edgeSet where
  toFun ed := ⟨Sym2.map e ed.1, mapEdgeIso_toFun_mem e ed⟩
  invFun ed := ⟨Sym2.map e.symm ed.1, mapEdgeIso_invFun_mem e ed⟩
  left_inv := mapEdgeIso_left e
  right_inv := mapEdgeIso_right e

/-- Map elements of the total graph along `e : G ≃g H`. -/
def mapTotalElemIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    TotalElem G ≃ TotalElem H :=
  Equiv.sumCongr e.toEquiv (mapEdgeIso e)

theorem mem_mapEdgeIso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (ed : G.edgeSet) :
    e v ∈ (mapEdgeIso e ed).1 ↔ v ∈ ed.1 := by
  rcases ed with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ a b =>
    change e v ∈ s(e a, e b) ↔ v ∈ s(a, b)
    simp only [Sym2.mem_iff, e.injective.eq_iff]

theorem mapTotalElemIso_adj_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x y : TotalElem G) :
    (TotalGraph H).Adj (mapTotalElemIso e x) (mapTotalElemIso e y) ↔ (TotalGraph G).Adj x y := by
  cases x with
  | inl u =>
    cases y with
    | inl v => exact e.map_rel_iff
    | inr ed => exact mem_mapEdgeIso_iff e u ed
  | inr ed₁ =>
    cases y with
    | inl v => exact mem_mapEdgeIso_iff e v ed₁
    | inr ed₂ =>
      simp only [TotalGraph, totalAdj, mapTotalElemIso, Equiv.sumCongr_apply, Sum.map_inr]
      constructor
      · rintro ⟨hne, w, hw1, hw2⟩
        refine ⟨fun h => hne (congrArg (mapEdgeIso e) h), e.symm w, ?_, ?_⟩
        · have h1 := (mem_mapEdgeIso_iff e (e.symm w) ed₁).mp; simp only [e.apply_symm_apply] at h1; exact h1 hw1
        · have h2 := (mem_mapEdgeIso_iff e (e.symm w) ed₂).mp; simp only [e.apply_symm_apply] at h2; exact h2 hw2
      · rintro ⟨hne, v, hv1, hv2⟩
        exact ⟨fun h => hne ((mapEdgeIso e).injective h), e v,
          (mem_mapEdgeIso_iff e v ed₁).mpr hv1, (mem_mapEdgeIso_iff e v ed₂).mpr hv2⟩

theorem isTotalIndep_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Finset (TotalElem G)) :
    IsTotalIndep H (I.map (mapTotalElemIso e).toEmbedding) ↔ IsTotalIndep G I := by
  constructor
  · intro hI x hx y hy hadj
    exact hI _ (Finset.mem_map_of_mem _ hx) _ (Finset.mem_map_of_mem _ hy)
      ((mapTotalElemIso_adj_iff e x y).mpr hadj)
  · intro hI x hx y hy hadj
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    exact hI x' hx' y' hy' ((mapTotalElemIso_adj_iff e x' y').mp hadj)

theorem hasProperTotalColoring_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (h : HasProperTotalColoring G k) : HasProperTotalColoring H k := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun y => f ((mapTotalElemIso e).symm y), fun x y hadj => ?_⟩
  apply hf
  have h1 := (mapTotalElemIso_adj_iff e ((mapTotalElemIso e).symm x) ((mapTotalElemIso e).symm y)).mp
  simp only [Equiv.apply_symm_apply] at h1
  exact h1 hadj

theorem hasProperTotalColoring_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : HasProperTotalColoring G k ↔ HasProperTotalColoring H k :=
  ⟨hasProperTotalColoring_of_iso e, hasProperTotalColoring_of_iso e.symm⟩

theorem chiTotalEq_iff_of_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) {k : ℕ} :
    ChiTotalEq G k ↔ ChiTotalEq H k := by
  unfold ChiTotalEq
  simp only [hasProperTotalColoring_iff_of_iso e]

theorem maxDegree_eq_of_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) :
    G.maxDegree = H.maxDegree := by
  have hdeg : ∀ v : V, G.degree v = H.degree (e v) := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
    · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu ⊢; exact e.map_rel_iff.mpr hu
    · intro _ _ _ _ h; exact e.injective h
    · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
      refine ⟨e.symm w, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, e.apply_symm_apply w⟩
      exact e.map_rel_iff.mp (by simpa using hw)
  by_cases hne : Nonempty V
  · haveI : Nonempty V := hne
    haveI : Nonempty W := ⟨e hne.some⟩
    apply le_antisymm
    · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      rw [hv, hdeg v]; exact H.degree_le_maxDegree (e v)
    · obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
      have h1 := hdeg (e.symm w); rw [e.apply_symm_apply] at h1
      rw [hw, ← h1]; exact G.degree_le_maxDegree (e.symm w)
  · have hV : (Finset.univ : Finset V) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v _ => hne ⟨v⟩
    have hW : (Finset.univ : Finset W) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w _ => hne ⟨e.symm w⟩
    simp [SimpleGraph.maxDegree, hV, hW]

theorem isType1_iff_of_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) :
    IsType1 G ↔ IsType1 H := by
  unfold IsType1; rw [maxDegree_eq_of_iso e, hasProperTotalColoring_iff_of_iso e]

theorem isType2_iff_of_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) :
    IsType2 G ↔ IsType2 H := by
  unfold IsType2; rw [maxDegree_eq_of_iso e, hasProperTotalColoring_iff_of_iso e,
    hasProperTotalColoring_iff_of_iso e]

/-- Transport a fractional total coloring along `e : G ≃g H`, preserving total weight. -/
noncomputable def fractionalTotalColoring_map {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H)
    (P : FractionalTotalColoring G) : FractionalTotalColoring H := by
  classical
  let φ : Finset (TotalElem G) ≃ Finset (TotalElem H) := {
    toFun := fun I => I.map (mapTotalElemIso e).toEmbedding
    invFun := fun J => J.map (mapTotalElemIso e).symm.toEmbedding
    left_inv := fun I => by ext x; simp
    right_inv := fun J => by ext y; simp
  }
  refine ⟨fun J => P.w (φ.symm J), fun J => P.nonneg _, fun J hJ => ?_, fun y => ?_⟩
  · have hI : IsTotalIndep G (φ.symm J) := P.support_indep (φ.symm J) hJ
    have hmap := (isTotalIndep_map_iff e (φ.symm J)).mpr hI
    have heq : (φ.symm J).map (mapTotalElemIso e).toEmbedding = J := φ.apply_symm_apply J
    rwa [heq] at hmap
  · have hsum : (∑ J : Finset (TotalElem H), if y ∈ J then P.w (φ.symm J) else 0) =
        ∑ I : Finset (TotalElem G), if (mapTotalElemIso e).symm y ∈ I then P.w I else 0 := by
      refine Fintype.sum_equiv φ.symm _ _ fun J => ?_
      have hmem : y ∈ J ↔ (mapTotalElemIso e).symm y ∈ φ.symm J := by
        change y ∈ J ↔ (mapTotalElemIso e).symm y ∈ J.map (mapTotalElemIso e).symm.toEmbedding
        rw [Finset.mem_map]
        exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨z, hz, heq⟩ => (mapTotalElemIso e).symm.injective heq ▸ hz⟩
      by_cases hy : y ∈ J
      · have hy' := hmem.mp hy
        have h1 : (if y ∈ J then P.w (φ.symm J) else 0) = P.w (φ.symm J) :=
          ite_eq_left_iff.mpr (fun h => absurd hy h)
        have h2 : (if (mapTotalElemIso e).symm y ∈ φ.symm J then P.w (φ.symm J) else 0) = P.w (φ.symm J) :=
          ite_eq_left_iff.mpr (fun h => absurd hy' h)
        exact h1.trans h2.symm
      · have hy' := mt hmem.mpr hy
        have h1 : (if y ∈ J then P.w (φ.symm J) else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h => absurd h hy)
        have h2 : (if (mapTotalElemIso e).symm y ∈ φ.symm J then P.w (φ.symm J) else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h => absurd h hy')
        exact h1.trans h2.symm
    rw [hsum]; exact P.cover ((mapTotalElemIso e).symm y)

theorem fractionalTotalColoring_map_weight {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H)
    (P : FractionalTotalColoring G) :
    (fractionalTotalColoring_map e P).totalWeight = P.totalWeight := by
  classical
  let φ : Finset (TotalElem G) ≃ Finset (TotalElem H) := {
    toFun := fun I => I.map (mapTotalElemIso e).toEmbedding
    invFun := fun J => J.map (mapTotalElemIso e).symm.toEmbedding
    left_inv := fun I => by ext x; simp
    right_inv := fun J => by ext y; simp
  }
  exact Fintype.sum_equiv φ.symm _ _ fun _ => rfl

theorem fracTotalEq_iff_of_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) {q : ℚ} :
    FracTotalEq G q ↔ FracTotalEq H q := by
  constructor
  · rintro ⟨⟨P, hP⟩, hlb⟩
    refine ⟨⟨fractionalTotalColoring_map e P, by rw [fractionalTotalColoring_map_weight, hP]⟩,
      fun Q => ?_⟩
    have h := hlb (fractionalTotalColoring_map e.symm Q)
    rwa [fractionalTotalColoring_map_weight] at h
  · rintro ⟨⟨Q, hQ⟩, hlb⟩
    refine ⟨⟨fractionalTotalColoring_map e.symm Q, by rw [fractionalTotalColoring_map_weight, hQ]⟩,
      fun P => ?_⟩
    have h := hlb (fractionalTotalColoring_map e P)
    rwa [fractionalTotalColoring_map_weight] at h

end IsoTransport

/-! ## Section 2: Theorem `thm:twofactor` ($K_{n,n}$ Minus a $C_4$-Free $2$-Factor) -/

section TwoFactor

/-- `F` is a `2`-factor of $K_{n,n}$: a `2`-regular subgraph of `CompleteBipartite n`. -/
def IsBipartiteTwoFactor {n : ℕ} (F : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel F.Adj] : Prop :=
  F ≤ CompleteBipartite n ∧ F.IsRegularOfDegree 2

/-- `F` contains no $4$-cycle across the bipartition of $K_{n,n}$. -/
def IsC4FreeBipartite {n : ℕ} (F : SimpleGraph (Fin n ⊕ Fin n)) : Prop :=
  ∀ u₁ u₂ v₁ v₂ : Fin n, u₁ ≠ u₂ → v₁ ≠ v₂ →
    ¬ (F.Adj (Sum.inl u₁) (Sum.inr v₁) ∧ F.Adj (Sum.inl u₁) (Sum.inr v₂) ∧
       F.Adj (Sum.inl u₂) (Sum.inr v₁) ∧ F.Adj (Sum.inl u₂) (Sum.inr v₂))

/-- Subtract a subgraph `F` from `CompleteBipartite n`: $G = K_{n,n} - F$. -/
def knnMinus {n : ℕ} (F : SimpleGraph (Fin n ⊕ Fin n)) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := (CompleteBipartite n).Adj x y ∧ ¬ F.Adj x y
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩
  loopless := ⟨fun x ⟨h1, _⟩ => (CompleteBipartite n).loopless.irrefl x h1⟩

instance instDecidableRelKnnMinus {n : ℕ} (F : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel F.Adj] : DecidableRel (knnMinus F).Adj :=
  fun x y => inferInstanceAs (Decidable ((CompleteBipartite n).Adj x y ∧ ¬ F.Adj x y))

theorem knnMinus_isBipartiteParts {n : ℕ} (F : SimpleGraph (Fin n ⊕ Fin n)) :
    IsBipartiteParts (knnMinus F) := by
  intro u v ⟨h1, _⟩
  cases u <;> cases v <;> simp [CompleteBipartite] at h1 ⊢

def knnMinus_coloring_two {n : ℕ} (F : SimpleGraph (Fin n ⊕ Fin n)) :
    (knnMinus F).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun x => match x with | Sum.inl _ => 0 | Sum.inr _ => 1)
    (fun {x y} h => by
      cases x <;> cases y <;> simp [knnMinus, CompleteBipartite] at h ⊢)

theorem knnMinus_isRegular {n : ℕ} (hn : 2 ≤ n) (F : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel F.Adj] (hF : IsBipartiteTwoFactor F) :
    (knnMinus F).IsRegularOfDegree (n - 2) := by
  intro v
  have hsub : F.neighborFinset v ⊆ (CompleteBipartite n).neighborFinset v := fun w hw => by
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hF.1 hw
  have hdiff : (knnMinus F).neighborFinset v =
      (CompleteBipartite n).neighborFinset v \ F.neighborFinset v := by
    ext w
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
        SimpleGraph.mem_neighborFinset]
    rfl
  have hKdeg : (CompleteBipartite n).degree v = n := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases v with
    | inl a =>
      have hbij : ((CompleteBipartite n).neighborFinset (Sum.inl a)).card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun x _ => match x with | Sum.inl _ => a | Sum.inr b => b) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ eq
          rw [SimpleGraph.mem_neighborFinset] at hx₁ hx₂
          cases x₁ <;> cases x₂ <;> simp [CompleteBipartite] at hx₁ hx₂ eq
          exact congrArg Sum.inr eq
        · intro b _; exact ⟨Sum.inr b, (SimpleGraph.mem_neighborFinset _ _ _).mpr (by simp [CompleteBipartite]), rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    | inr b =>
      have hbij : ((CompleteBipartite n).neighborFinset (Sum.inr b)).card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun x _ => match x with | Sum.inl a => a | Sum.inr _ => b) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ eq
          rw [SimpleGraph.mem_neighborFinset] at hx₁ hx₂
          cases x₁ <;> cases x₂ <;> simp [CompleteBipartite] at hx₁ hx₂ eq
          exact congrArg Sum.inl eq
        · intro a _; exact ⟨Sum.inl a, (SimpleGraph.mem_neighborFinset _ _ _).mpr (by simp [CompleteBipartite]), rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hdiff, Finset.card_sdiff_of_subset hsub,
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
    hKdeg, hF.2 v]

/-- Helper: in any bipartite graph `G` on `Fin n ⊕ Fin n`, every total matching `I` satisfies
`|M| ≤ n - |S ∩ A|` and `|M| ≤ n - |S ∩ B|`. -/
private theorem bipartite_matching_side_bounds {n : ℕ}
    (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (hbip : IsBipartiteParts G) {I : Finset (TotalElem G)} (hI : IsTotalIndep G I) :
    (indepEdges G I).card + (Finset.univ.filter (fun a : Fin n => Sum.inl (Sum.inl a) ∈ I)).card ≤ n ∧
    (indepEdges G I).card + (Finset.univ.filter (fun b : Fin n => Sum.inl (Sum.inr b) ∈ I)).card ≤ n := by
  set SA : Finset (Fin n) := Finset.univ.filter (fun a => Sum.inl (Sum.inl a) ∈ I)
  set SB : Finset (Fin n) := Finset.univ.filter (fun b => Sum.inl (Sum.inr b) ∈ I)
  set M := indepEdges G I
  have hSA_le : SA.card ≤ n := by simpa using Finset.card_le_univ SA
  have hSB_le : SB.card ≤ n := by simpa using Finset.card_le_univ SB
  have hA : M.card ≤ (Finset.univ \ SA).card := by
    have hleft : ∀ e ∈ M, ∃ a : Fin n, Sum.inl a ∈ e.1 ∧ a ∉ SA := by
      intro e he
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ x y =>
        rcases hbip x y hes with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · cases x with
          | inl a =>
            refine ⟨a, Sym2.mem_mk_left _ _, fun haSA =>
              hI _ (Finset.mem_filter.mp haSA).2 _ (Finset.mem_filter.mp he).2 (Sym2.mem_mk_left _ _)⟩
          | inr _ => simp at hx
        · cases y with
          | inl a =>
            refine ⟨a, Sym2.mem_mk_right _ _, fun haSA =>
              hI _ (Finset.mem_filter.mp haSA).2 _ (Finset.mem_filter.mp he).2 (Sym2.mem_mk_right _ _)⟩
          | inr _ => simp at hy
    classical
    choose fA hfA_mem hfA_not using hleft
    by_cases hM0 : M = ∅
    · rw [hM0, Finset.card_empty]; exact Nat.zero_le _
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hM0
      refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ M then fA e h else fA e₀ he₀) ?_ ?_
      · intro e he; rw [Finset.mem_coe] at he ⊢
        simp only [he, ↓reduceDIte, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, hfA_not e he⟩
      · intro e₁ he₁ e₂ he₂ heq
        rw [Finset.mem_coe] at he₁ he₂; simp only [he₁, he₂, ↓reduceDIte] at heq
        by_contra hne
        exact hI _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2
          ⟨hne, Sum.inl (fA e₁ he₁), hfA_mem e₁ he₁, heq ▸ hfA_mem e₂ he₂⟩
  have hB : M.card ≤ (Finset.univ \ SB).card := by
    have hright : ∀ e ∈ M, ∃ b : Fin n, Sum.inr b ∈ e.1 ∧ b ∉ SB := by
      intro e he
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ x y =>
        rcases hbip x y hes with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · cases y with
          | inr b =>
            refine ⟨b, Sym2.mem_mk_right _ _, fun hbSB =>
              hI _ (Finset.mem_filter.mp hbSB).2 _ (Finset.mem_filter.mp he).2 (Sym2.mem_mk_right _ _)⟩
          | inl _ => simp at hy
        · cases x with
          | inr b =>
            refine ⟨b, Sym2.mem_mk_left _ _, fun hbSB =>
              hI _ (Finset.mem_filter.mp hbSB).2 _ (Finset.mem_filter.mp he).2 (Sym2.mem_mk_left _ _)⟩
          | inl _ => simp at hx
    classical
    choose fB hfB_mem hfB_not using hright
    by_cases hM0 : M = ∅
    · rw [hM0, Finset.card_empty]; exact Nat.zero_le _
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hM0
      refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ M then fB e h else fB e₀ he₀) ?_ ?_
      · intro e he; rw [Finset.mem_coe] at he ⊢
        simp only [he, ↓reduceDIte, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, hfB_not e he⟩
      · intro e₁ he₁ e₂ he₂ heq
        rw [Finset.mem_coe] at he₁ he₂; simp only [he₁, he₂, ↓reduceDIte] at heq
        by_contra hne
        exact hI _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2
          ⟨hne, Sum.inr (fB e₁ he₁), hfB_mem e₁ he₁, heq ▸ hfB_mem e₂ he₂⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hA hB
  omega

/-- **Paper Theorem `thm:twofactor`**: Let $n \ge 3$, let $F$ be a $C_4$-free $2$-factor of
$K_{n,n}$, and let $G = K_{n,n} - F$. Then:
1. $G$ is $(n - 2)$-regular and bipartite;
2. $G$ is of Type 2 with exact total chromatic number $\chi''(G) = n$;
3. $\alpha_T(G) \le n + 1$;
4. Every fractional total coloring of $G$ has weight at least $n^2 / (n + 1)$. -/
theorem paper_twofactor {n : ℕ} (hn : 3 ≤ n) (F : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel F.Adj] (hF : IsBipartiteTwoFactor F) (hc4 : IsC4FreeBipartite F) :
    let G := knnMinus F
    G.IsRegularOfDegree (n - 2) ∧
    IsBipartiteParts G ∧
    IsType2 G ∧
    ChiTotalEq G n ∧
    alphaTotal G ≤ n + 1 ∧
    ∀ P : FractionalTotalColoring G, ((n : ℚ) ^ 2) / ((n : ℚ) + 1) ≤ P.totalWeight := by
  intro G
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hbip : IsBipartiteParts G := knnMinus_isBipartiteParts F
  have hreg : G.IsRegularOfDegree (n - 2) := knnMinus_isRegular (by omega) F hF
  have hΔ : G.maxDegree = n - 2 := hreg.maxDegree_eq
  -- Upper bound: n-total coloring via König's theorem + 2 side colors
  have hcol_n : HasProperTotalColoring G n := by
    obtain ⟨ce, hce⟩ := bipartite_edge_coloring (knnMinus_coloring_two F) (fun v => le_of_eq (hreg v))
    refine ⟨fun x => match x with
      | Sum.inl (Sum.inl _) => ⟨n - 2, by omega⟩
      | Sum.inl (Sum.inr _) => ⟨n - 1, by omega⟩
      | Sum.inr e => ⟨(ce e).val, by have := (ce e).isLt; omega⟩, ?_⟩
    intro x y hadj
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        rcases hbip u v hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          (cases u <;> cases v <;> simp at hu hv ⊢ <;> omega)
      | inr e =>
        cases u <;> (intro h; have := congrArg Fin.val h; dsimp only at this; have := (ce e).isLt; omega)
    | inr e₁ =>
      cases y with
      | inl v =>
        cases v <;> (intro h; have := congrArg Fin.val h; dsimp only at this; have := (ce e₁).isLt; omega)
      | inr e₂ =>
        obtain ⟨hne, v, hv1, hv2⟩ := hadj
        intro h; dsimp only at h
        have hv : (ce e₁).val = (ce e₂).val := congrArg (Fin.val : Fin n → ℕ) h
        exact hce e₁ e₂ hne ⟨v, hv1, hv2⟩ (Fin.ext hv)
  -- Total independence bound: at most 1 vertex on one of the two sides, hence |I| ≤ n + 1
  have hside_not_both : ∀ {I : Finset (TotalElem G)}, IsTotalIndep G I →
      (Finset.univ.filter (fun a : Fin n => Sum.inl (Sum.inl a) ∈ I)).card ≤ 1 ∨
      (Finset.univ.filter (fun b : Fin n => Sum.inl (Sum.inr b) ∈ I)).card ≤ 1 := by
    intro I hI
    by_contra hboth; push Not at hboth
    obtain ⟨hA2, hB2⟩ := hboth
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp hA2
    obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp hB2
    have hFadj : ∀ u v : Fin n, Sum.inl (Sum.inl u) ∈ I → Sum.inl (Sum.inr v) ∈ I →
        F.Adj (Sum.inl u) (Sum.inr v) := by
      intro u v hu hv
      have hnotG : ¬ G.Adj (Sum.inl u) (Sum.inr v) := hI _ hu _ hv
      by_contra hnotF
      exact hnotG ⟨by simp [CompleteBipartite], hnotF⟩
    exact hc4 u₁ u₂ v₁ v₂ hu12 hv12
      ⟨hFadj u₁ v₁ (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hv₁).2,
       hFadj u₁ v₂ (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hv₂).2,
       hFadj u₂ v₁ (Finset.mem_filter.mp hu₂).2 (Finset.mem_filter.mp hv₁).2,
       hFadj u₂ v₂ (Finset.mem_filter.mp hu₂).2 (Finset.mem_filter.mp hv₂).2⟩
  have halpha_le : alphaTotal G ≤ n + 1 := by
    refine alphaTotal_le_of_forall G fun I hI => ?_
    have hS_card : (indepVerts G I).card =
        (Finset.univ.filter (fun a : Fin n => Sum.inl (Sum.inl a) ∈ I)).card +
        (Finset.univ.filter (fun b : Fin n => Sum.inl (Sum.inr b) ∈ I)).card := by
      rw [indepVerts, Finset.card_filter, Fintype.sum_sum_type]
      simp only [Finset.card_filter]
    have ⟨hMA, hMB⟩ := bipartite_matching_side_bounds G hbip hI
    have hsb := hside_not_both hI
    rw [card_eq_indepVerts_add_indepEdges, hS_card]
    omega
  -- Edge count and fractional lower bound
  have hV : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; ring
  have h2m : 2 * G.edgeFinset.card = 2 * (n * (n - 2)) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, hV]; ring
  have hE : G.edgeFinset.card = n * (n - 2) := by omega
  have htot : Fintype.card (Fin n ⊕ Fin n) + G.edgeFinset.card = n * n := by
    rw [hV, hE]
    have : 2 + (n - 2) = n := by omega
    calc 2 * n + n * (n - 2) = n * (2 + (n - 2)) := by ring
      _ = n * n := by rw [this]
  have hfrac_lb : ∀ P : FractionalTotalColoring G, ((n : ℚ) ^ 2) / ((n : ℚ) + 1) ≤ P.totalWeight := by
    intro P
    have hlb := fractional_ge_card_div_alpha G P
    have halpha_pos : (0 : ℚ) < (alphaTotal G : ℚ) := Nat.cast_pos.mpr (alphaTotal_pos G)
    have hstep : ((n : ℚ) ^ 2) / ((n : ℚ) + 1) ≤
        ((Fintype.card (Fin n ⊕ Fin n) + G.edgeFinset.card : ℚ) / (alphaTotal G : ℚ)) := by
      have hnum : (Fintype.card (Fin n ⊕ Fin n) + G.edgeFinset.card : ℚ) = (n : ℚ) ^ 2 := by
        have : ((Fintype.card (Fin n ⊕ Fin n) + G.edgeFinset.card : ℕ) : ℚ) = ((n * n : ℕ) : ℚ) :=
          congrArg Nat.cast htot
        push_cast at this; linarith
      rw [hnum]
      exact div_le_div_of_nonneg_left (by positivity) halpha_pos (by exact_mod_cast halpha_le)
    exact hstep.trans hlb
  -- Lower bound: no proper (n - 1)-total coloring
  have hno_nm1 : ¬ HasProperTotalColoring G (n - 1) := by
    rintro ⟨f, hf⟩
    have hsum_sat : ∑ c : Fin (n - 1),
        ((indepVerts G (colorClass G f c)).card + 2 * (indepEdges G (colorClass G f c)).card) =
        (n - 1) * (2 * n) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hVsum : ∑ c : Fin (n - 1), (indepVerts G (colorClass G f c)).card = 2 * n := by
        have heq : ∀ c : Fin (n - 1), (indepVerts G (colorClass G f c)).card =
            ∑ v : Fin n ⊕ Fin n, if f (Sum.inl v) = c then 1 else 0 := fun c => by
          rw [indepVerts, Finset.card_filter]
          refine Finset.sum_congr rfl fun v _ => by simp [colorClass]
        simp_rw [heq]; rw [Finset.sum_comm]
        have h1 : ∀ v : Fin n ⊕ Fin n, (∑ c : Fin (n - 1), if f (Sum.inl v) = c then 1 else 0) = 1 :=
          fun v => by simp
        rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hV]
      have hEsum : ∑ c : Fin (n - 1), (indepEdges G (colorClass G f c)).card = n * (n - 2) := by
        have heq : ∀ c : Fin (n - 1), (indepEdges G (colorClass G f c)).card =
            ∑ e : G.edgeSet, if f (Sum.inr e) = c then 1 else 0 := fun c => by
          rw [indepEdges, Finset.card_filter]
          refine Finset.sum_congr rfl fun e _ => by simp [colorClass]
        simp_rw [heq]; rw [Finset.sum_comm]
        have h1 : ∀ e : G.edgeSet, (∑ c : Fin (n - 1), if f (Sum.inr e) = c then 1 else 0) = 1 :=
          fun e => by simp
        rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
            card_edgeSet_eq_card_edgeFinset, hE]
      rw [hVsum, hEsum]
      zify [show 1 ≤ n by omega, show 2 ≤ n by omega]; ring
    have hsat_each : ∀ c : Fin (n - 1),
        (indepVerts G (colorClass G f c)).card + 2 * (indepEdges G (colorClass G f c)).card = 2 * n := by
      intro c
      have hle_all : ∀ c' ∈ (Finset.univ : Finset (Fin (n - 1))),
          (indepVerts G (colorClass G f c')).card + 2 * (indepEdges G (colorClass G f c')).card ≤ 2 * n :=
        fun c' _ => hV ▸ card_verts_add_two_mul_edges_le G (colorClass_isTotalIndep G hf c')
      have heq_sum : ∑ c' ∈ (Finset.univ : Finset (Fin (n - 1))),
          ((indepVerts G (colorClass G f c')).card + 2 * (indepEdges G (colorClass G f c')).card) =
          ∑ _c' ∈ (Finset.univ : Finset (Fin (n - 1))), (2 * n) := by
        rw [hsum_sat, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (Finset.sum_eq_sum_iff_of_le hle_all).mp heq_sum c (Finset.mem_univ c)
    -- Every color class has |S_c ∩ A| = |S_c ∩ B|
    have hbal : ∀ c : Fin (n - 1),
        (Finset.univ.filter (fun a : Fin n => Sum.inl (Sum.inl a) ∈ colorClass G f c)).card =
        (Finset.univ.filter (fun b : Fin n => Sum.inl (Sum.inr b) ∈ colorClass G f c)).card := by
      intro c
      have hI := colorClass_isTotalIndep G hf c
      have ⟨hMA, hMB⟩ := bipartite_matching_side_bounds G hbip hI
      have hSc : (indepVerts G (colorClass G f c)).card =
          (Finset.univ.filter (fun a : Fin n => Sum.inl (Sum.inl a) ∈ colorClass G f c)).card +
          (Finset.univ.filter (fun b : Fin n => Sum.inl (Sum.inr b) ∈ colorClass G f c)).card := by
        rw [indepVerts, Finset.card_filter, Fintype.sum_sum_type]; simp only [Finset.card_filter]
      have hs := hsat_each c
      rw [hSc] at hs; omega
    -- Pigeonhole on left vertices: ∑_c |S_c ∩ A| = n > n - 1, so some class has ≥ 2 left vertices
    have hsumA : ∑ c : Fin (n - 1),
        (Finset.univ.filter (fun a : Fin n => Sum.inl (Sum.inl a) ∈ colorClass G f c)).card = n := by
      have heq : ∀ c : Fin (n - 1),
          (Finset.univ.filter (fun a : Fin n => Sum.inl (Sum.inl a) ∈ colorClass G f c)).card =
          ∑ a : Fin n, if f (Sum.inl (Sum.inl a)) = c then 1 else 0 := fun c => by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun a _ => by simp [colorClass]
      simp_rw [heq]; rw [Finset.sum_comm]
      have h1 : ∀ a : Fin n, (∑ c : Fin (n - 1), if f (Sum.inl (Sum.inl a)) = c then 1 else 0) = 1 :=
        fun a => by simp
      simp [h1]
    have hex2 : ∃ c : Fin (n - 1),
        2 ≤ (Finset.univ.filter (fun a : Fin n => Sum.inl (Sum.inl a) ∈ colorClass G f c)).card := by
      by_contra hle1; push Not at hle1
      have hle_sum : ∑ c : Fin (n - 1),
          (Finset.univ.filter (fun a : Fin n => Sum.inl (Sum.inl a) ∈ colorClass G f c)).card ≤ n - 1 := by
        calc _ ≤ ∑ _c : Fin (n - 1), 1 := Finset.sum_le_sum fun c _ => by have := hle1 c; omega
          _ = n - 1 := by simp
      omega
    obtain ⟨c, hc2⟩ := hex2
    have hsb := hside_not_both (colorClass_isTotalIndep G hf c)
    have hbc := hbal c
    omega
  have htype2 : IsType2 G := by
    rw [IsType2, hΔ]
    have h1 : n - 2 + 1 = n - 1 := by omega
    have h2 : n - 2 + 2 = n := by omega
    rw [h1, h2]
    exact ⟨hno_nm1, hcol_n⟩
  have hchi : ChiTotalEq G n := by
    have h := chiTotalEq_of_isType2 G htype2
    rw [hΔ, show n - 2 + 2 = n by omega] at h
    exact h
  exact ⟨hreg, hbip, htype2, hchi, halpha_le, hfrac_lb⟩

end TwoFactor

/-! ## Section 3: Canonical Hamiltonian Cycle & Theorem `thm:c2n` -/

section HamCycle

/-- Modular addition on `Fin n`. -/
def fadd {n : ℕ} (hn : 0 < n) (a b : Fin n) : Fin n :=
  ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩

/-- Modular negation on `Fin n`. -/
def fneg {n : ℕ} (hn : 0 < n) (a : Fin n) : Fin n :=
  ⟨(n - a.val) % n, Nat.mod_lt _ hn⟩

/-- Modular subtraction on `Fin n`. -/
def fsub {n : ℕ} (hn : 0 < n) (a b : Fin n) : Fin n :=
  ⟨(a.val + n - b.val) % n, Nat.mod_lt _ hn⟩

theorem fadd_fsub_cancel {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    fadd hn a (fsub hn b a) = b := by
  apply Fin.ext; dsimp [fadd, fsub]
  have ha := a.isLt; have hb := b.isLt
  rw [Nat.add_mod a.val, Nat.mod_mod, ← Nat.add_mod,
      show a.val + (b.val + n - a.val) = b.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]

theorem fsub_fadd_cancel {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    fsub hn (fadd hn a b) a = b := by
  apply Fin.ext; dsimp [fadd, fsub]
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.val + b.val < n
  · rw [Nat.mod_eq_of_lt h, show a.val + b.val + n - a.val = b.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · have hmod : (a.val + b.val) % n = a.val + b.val - n := by
      have h1 : a.val + b.val = (a.val + b.val - n) + n := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show a.val + b.val - n + n - a.val = b.val by omega, Nat.mod_eq_of_lt hb]

theorem fadd_comm {n : ℕ} (hn : 0 < n) (a b : Fin n) : fadd hn a b = fadd hn b a := by
  apply Fin.ext; dsimp [fadd]; rw [add_comm]

theorem fadd_assoc {n : ℕ} (hn : 0 < n) (a b c : Fin n) :
    fadd hn (fadd hn a b) c = fadd hn a (fadd hn b c) := by
  apply Fin.ext; dsimp [fadd]
  rw [Nat.add_mod ((a.val + b.val) % n), Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod a.val, Nat.mod_mod, ← Nat.add_mod, add_assoc]

theorem fadd_zero {n : ℕ} (hn : 0 < n) (a : Fin n) : fadd hn a ⟨0, hn⟩ = a := by
  apply Fin.ext; dsimp [fadd]; rw [Nat.mod_eq_of_lt a.isLt]

theorem fneg_fneg {n : ℕ} (hn : 0 < n) (a : Fin n) : fneg hn (fneg hn a) = a := by
  apply Fin.ext; dsimp [fneg]; have ha := a.isLt
  by_cases h0 : a.val = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (show n - a.val < n by omega),
        show n - (n - a.val) = a.val by omega, Nat.mod_eq_of_lt ha]

theorem fsub_fneg {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    fsub hn (fneg hn a) (fneg hn b) = fsub hn b a := by
  apply Fin.ext; dsimp [fneg, fsub]; have ha := a.isLt; have hb := b.isLt
  by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
  · simp [ha0, hb0]
  · simp only [ha0, Nat.sub_zero, Nat.mod_self, zero_add]
    rw [Nat.mod_eq_of_lt (show n - b.val < n by omega),
        show n - (n - b.val) = b.val by omega, Nat.add_mod_right]
  · simp only [hb0, Nat.sub_zero, Nat.mod_self, zero_add]
    rw [Nat.mod_eq_of_lt (show n - a.val < n by omega), Nat.add_mod_right,
        Nat.mod_eq_of_lt (show n - a.val < n by omega)]
  · rw [Nat.mod_eq_of_lt (show n - a.val < n by omega),
        Nat.mod_eq_of_lt (show n - b.val < n by omega)]
    have : n - a.val + n - (n - b.val) = b.val + n - a.val := by omega
    rw [this]

theorem fadd_left_inj {n : ℕ} (hn : 0 < n) (c : Fin n) : Function.Injective (fadd hn c) := by
  intro a b h
  have := congrArg (fun x => fsub hn x c) h
  simpa [fsub_fadd_cancel] using this

theorem fadd_right_inj {n : ℕ} (hn : 0 < n) (c : Fin n) : Function.Injective (fun a => fadd hn a c) := by
  intro a b h
  exact fadd_left_inj hn c (by rwa [fadd_comm hn c a, fadd_comm hn c b])

/-- Canonical Hamiltonian cycle $C_{2n}$ in $K_{n,n}$: edges $u_i v_i$ and $u_i v_{i+1}$. -/
def HamCycleKnn (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j => j.val = i.val ∨ j.val = (i.val + 1) % n
    | Sum.inr j, Sum.inl i => j.val = i.val ∨ j.val = (i.val + 1) % n
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

instance instDecidableRelHamCycleKnn (n : ℕ) : DecidableRel (HamCycleKnn n).Adj := by
  intro x y; unfold HamCycleKnn; cases x <;> cases y <;> infer_instance

/-- Canonical graph $K_{n,n} - C_{2n}$. -/
abbrev KnnMinusHam (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) := knnMinus (HamCycleKnn n)

theorem hamCycleKnn_isTwoFactor {n : ℕ} (hn : 2 ≤ n) :
    IsBipartiteTwoFactor (HamCycleKnn n) := by
  refine ⟨fun x y h => by cases x <;> cases y <;> simp [HamCycleKnn, CompleteBipartite] at h ⊢, fun v => ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | inl i =>
    let j₁ : Fin n := i
    let j₂ : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hne : (Sum.inr j₁ : Fin n ⊕ Fin n) ≠ Sum.inr j₂ := by
      intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [j₁, j₂] at hv
      exact nat_succ_mod_ne_self hn i.isLt hv.symm
    have hset : (HamCycleKnn n).neighborFinset (Sum.inl i) = {Sum.inr j₁, Sum.inr j₂} := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      cases y with
      | inl _ => simp [HamCycleKnn]
      | inr j =>
        simp only [HamCycleKnn, Sum.inr.injEq, Fin.ext_iff, j₁, j₂]
    rw [hset, Finset.card_pair hne]
  | inr j =>
    let i₁ : Fin n := j
    let i₂ : Fin n := ⟨(j.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hne : (Sum.inl i₁ : Fin n ⊕ Fin n) ≠ Sum.inl i₂ := by
      intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp [i₁, i₂] at hv
      have hj := j.isLt
      by_cases h0 : j.val = 0
      · rw [h0] at hv; simp only [zero_add] at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have hrew : j.val + n - 1 = (j.val - 1) + n := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hset : (HamCycleKnn n).neighborFinset (Sum.inr j) = {Sum.inl i₁, Sum.inl i₂} := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      cases y with
      | inr _ => simp [HamCycleKnn]
      | inl i =>
        simp only [HamCycleKnn, Sum.inl.injEq, Fin.ext_iff, i₁, i₂]
        have hi := i.isLt; have hj := j.isLt
        constructor
        · rintro (h | h)
          · left; exact h.symm
          · right
            by_cases hlast : i.val + 1 = n
            · have hj0 : j.val = 0 := by rw [h, hlast, Nat.mod_self]
              rw [hj0]; simp only [zero_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have hji : j.val = i.val + 1 := by rw [h, Nat.mod_eq_of_lt (by omega)]
              rw [hji, show i.val + 1 + n - 1 = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · rintro (h | h)
          · left; exact h.symm
          · right
            by_cases h0 : j.val = 0
            · rw [h0] at h; simp only [zero_add] at h
              rw [Nat.mod_eq_of_lt (by omega)] at h; rw [h, show n - 1 + 1 = n by omega, Nat.mod_self, h0]
            · have hrew : j.val + n - 1 = (j.val - 1) + n := by omega
              rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
              rw [h, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]
    rw [hset, Finset.card_pair hne]

theorem hamCycleKnn_isC4Free {n : ℕ} (hn : 3 ≤ n) : IsC4FreeBipartite (HamCycleKnn n) := by
  intro u₁ u₂ v₁ v₂ hu hv ⟨h11, h12, h21, h22⟩
  dsimp [HamCycleKnn] at h11 h12 h21 h22
  have hu1 := u₁.isLt; have hu2 := u₂.isLt; have hv1 := v₁.isLt; have hv2 := v₂.isLt
  have hne_u : u₁.val ≠ u₂.val := fun h => hu (Fin.ext h)
  have hne_v : v₁.val ≠ v₂.val := fun h => hv (Fin.ext h)
  have hmod1 : (u₁.val + 1) % n = if u₁.val + 1 < n then u₁.val + 1 else 0 := by
    split_ifs with h; exact Nat.mod_eq_of_lt h
    have : u₁.val + 1 = n := by omega
    rw [this, Nat.mod_self]
  have hmod2 : (u₂.val + 1) % n = if u₂.val + 1 < n then u₂.val + 1 else 0 := by
    split_ifs with h; exact Nat.mod_eq_of_lt h
    have : u₂.val + 1 = n := by omega
    rw [this, Nat.mod_self]
  rw [hmod1] at h11 h12; rw [hmod2] at h21 h22
  rcases h11 with h11 | h11 <;> rcases h12 with h12 | h12 <;>
  rcases h21 with h21 | h21 <;> rcases h22 with h22 | h22 <;>
  (try split_ifs at h11 h12 h21 h22) <;> omega

/-- Every connected `2`-factor `C` of $K_{n,n}$ ($n \ge 2$) is isomorphic to `HamCycleKnn n` via
a part-preserving bijection, hence `knnMinus C ≃g KnnMinusHam n`. -/
theorem connected_twoFactor_iso_hamCycleKnn {n : ℕ} (hn : 2 ≤ n)
    (C : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel C.Adj]
    (hF : IsBipartiteTwoFactor C) (hconn : C.Connected) :
    Nonempty (knnMinus C ≃g KnnMinusHam n) := by
  classical
  -- Step 1: Every vertex of C has two distinct neighbors; given one neighbor, there is a unique other
  have hnext : ∀ (x y : Fin n ⊕ Fin n), C.Adj x y →
      ∃ z : Fin n ⊕ Fin n, C.Adj x z ∧ z ≠ y := by
    intro x y hxy
    have hcard : (C.neighborFinset x).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hF.2 x]
    have hmem : y ∈ C.neighborFinset x := (C.mem_neighborFinset x y).mpr hxy
    have hne : ((C.neighborFinset x).erase y).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hmem]; omega
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, (C.mem_neighborFinset x z).mp (Finset.mem_of_mem_erase hz), Finset.ne_of_mem_erase hz⟩
  have huniq : ∀ (x y₁ y₂ y₃ : Fin n ⊕ Fin n),
      C.Adj x y₁ → C.Adj x y₂ → C.Adj x y₃ → y₁ ≠ y₂ → y₃ = y₁ ∨ y₃ = y₂ := by
    intro x y₁ y₂ y₃ h1 h2 h3 h12
    have hcard : (C.neighborFinset x).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hF.2 x]
    have hpair : ({y₁, y₂} : Finset _) ⊆ C.neighborFinset x := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact (C.mem_neighborFinset x _).mpr ‹_›
    have heq : C.neighborFinset x = {y₁, y₂} :=
      (Finset.eq_of_subset_of_card_le hpair (by rw [hcard, Finset.card_pair h12])).symm
    have hmem3 : y₃ ∈ ({y₁, y₂} : Finset _) := heq ▸ (C.mem_neighborFinset x y₃).mpr h3
    simpa using hmem3
  -- Build a non-backtracking walk starting from w₀ = inl 0, w₁ = any neighbor of w₀
  let w0 : Fin n ⊕ Fin n := Sum.inl ⟨0, by omega⟩
  have hdeg0 : (C.neighborFinset w0).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hF.2 w0]
  obtain ⟨w1, hw1_mem⟩ := Finset.card_pos.mp (by omega : 0 < (C.neighborFinset w0).card)
  have hw01 : C.Adj w0 w1 := (C.mem_neighborFinset w0 w1).mp hw1_mem
  -- Define sequence seq : ℕ → (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) tracking (w_k, w_{k+1})
  let step : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) := fun p =>
    if h : C.Adj p.2 p.1 then (p.2, Classical.choose (hnext p.2 p.1 h)) else p
  let pairSeq : ℕ → (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) := fun k => step^[k] (w0, w1)
  let seq : ℕ → Fin n ⊕ Fin n := fun k => (pairSeq k).1
  have hpair_adj : ∀ k : ℕ, C.Adj (pairSeq k).1 (pairSeq k).2 := by
    intro k; induction k with
    | zero => exact hw01
    | succ k ih =>
      dsimp only [pairSeq]
      rw [Function.iterate_succ_apply']
      dsimp only [step]; rw [dite_eq_left_of_eq_true (eq_true ih.symm)]
      exact (Classical.choose_spec (hnext _ _ ih.symm)).1
  have hpair_snd : ∀ k : ℕ, (pairSeq k).2 = seq (k + 1) := by
    intro k
    dsimp only [seq, pairSeq]
    rw [Function.iterate_succ_apply']
    dsimp only [step]; rw [dite_eq_left_of_eq_true (eq_true (hpair_adj k).symm)]
  have hseq_adj : ∀ k : ℕ, C.Adj (seq k) (seq (k + 1)) := fun k => by
    rw [← hpair_snd k]; exact hpair_adj k
  have hseq_noback : ∀ k : ℕ, seq (k + 2) ≠ seq k := by
    intro k
    have h1 : seq (k + 2) = (pairSeq (k + 1)).2 := (hpair_snd (k + 1)).symm
    rw [h1]
    dsimp only [seq, pairSeq]
    rw [Function.iterate_succ_apply']
    dsimp only [step]; rw [dite_eq_left_of_eq_true (eq_true (hpair_adj k).symm)]
    exact (Classical.choose_spec (hnext _ _ (hpair_adj k).symm)).2
  -- Take minimal jMin ≥ 1 with ∃ i < jMin, seq i = seq jMin; we already proved i = 0!
  have hex_pair : ∃ j : ℕ, ∃ i < j, j ≤ 2 * n ∧ seq i = seq j := by
    have hnot_inj : ¬ Function.Injective (fun k : Fin (2 * n + 1) => seq k.val) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin, Fintype.card_sum] at hcard; omega
    unfold Function.Injective at hnot_inj; push Not at hnot_inj
    obtain ⟨a, b, hab, hne⟩ := hnot_inj
    by_cases hlt : a.val < b.val
    · exact ⟨b.val, a.val, hlt, by omega, hab⟩
    · exact ⟨a.val, b.val, by omega, by omega, hab.symm⟩
  set p := Nat.find hex_pair
  obtain ⟨i₀, hi0_lt, hp_le, hseq_eq⟩ := Nat.find_spec hex_pair
  change seq i₀ = seq p at hseq_eq
  have hi0_zero : i₀ = 0 := by
    by_contra hi0_pos
    have hprev_eq : seq (i₀ - 1) = seq (p - 1) := by
      have hadj_jm1 : C.Adj (seq i₀) (seq (p - 1)) := by
        rw [hseq_eq]; have := hseq_adj (p - 1); rw [show p - 1 + 1 = p by omega] at this; exact this.symm
      have hadj_im1 : C.Adj (seq i₀) (seq (i₀ - 1)) := by
        have := hseq_adj (i₀ - 1); rw [show i₀ - 1 + 1 = i₀ by omega] at this; exact this.symm
      have hadj_ip1 : C.Adj (seq i₀) (seq (i₀ + 1)) := hseq_adj i₀
      have hne_nb : seq (i₀ - 1) ≠ seq (i₀ + 1) := by
        have := hseq_noback (i₀ - 1); rw [show i₀ - 1 + 2 = i₀ + 1 by omega] at this; exact this.symm
      rcases huniq (seq i₀) (seq (i₀ - 1)) (seq (i₀ + 1)) (seq (p - 1)) hadj_im1 hadj_ip1 hadj_jm1 hne_nb with h | h
      · exact h.symm
      · by_cases hlt1 : i₀ + 1 < p - 1
        · exact absurd ⟨i₀ + 1, hlt1, by omega, h.symm⟩ (Nat.find_min hex_pair (by omega : p - 1 < p))
        · by_cases heq1 : i₀ + 1 = p - 1
          · have hi0_eq : p = i₀ + 2 := by omega
            rw [hi0_eq] at hseq_eq; exact absurd hseq_eq.symm (hseq_noback i₀)
          · have hi0_eq : p = i₀ + 1 := by omega
            rw [hi0_eq] at hseq_eq; exact absurd (hseq_eq ▸ hseq_adj i₀) (C.loopless.irrefl _)
    exact absurd ⟨i₀ - 1, by omega, by omega, hprev_eq⟩ (Nat.find_min hex_pair (by omega : p - 1 < p))
  subst hi0_zero
  have hp_eq : seq p = seq 0 := hseq_eq.symm
  have hp_ge3 : 3 ≤ p := by
    by_contra hlt3
    have h12 : p = 1 ∨ p = 2 := by omega
    rcases h12 with hp1 | hp2
    · exact C.loopless.irrefl (seq 0) (by have := hseq_adj 0; rw [zero_add, ← hp1, hp_eq] at this; exact this)
    · exact hseq_noback 0 (by rw [zero_add, ← hp2]; exact hp_eq)
  have hdist : ∀ a b : ℕ, a < p → b < p → seq a = seq b → a = b := by
    intro a b ha hb heq
    by_contra hne
    by_cases hlt : a < b
    · exact Nat.find_min hex_pair hb ⟨a, hlt, by omega, heq⟩
    · exact Nat.find_min hex_pair ha ⟨b, by omega, by omega, heq.symm⟩
  -- Every neighbor of any vertex in S = seq '' range p lies in S
  let S : Finset (Fin n ⊕ Fin n) := (Finset.range p).image seq
  have hS_closed : ∀ x ∈ S, ∀ y : Fin n ⊕ Fin n, C.Adj x y → y ∈ S := by
    intro x hx y hxy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : C.Adj (seq 0) (seq 1) := hseq_adj 0
      have h2 : C.Adj (seq 0) (seq (p - 1)) := by
        rw [← hp_eq]; have := hseq_adj (p - 1); rw [show p - 1 + 1 = p by omega] at this; exact this.symm
      have hne12 : seq 1 ≠ seq (p - 1) := fun h => by
        have := hdist 1 (p - 1) (by omega) (by omega) h; omega
      rcases huniq _ _ _ _ h1 h2 hxy hne12 with rfl | rfl
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have h1 : C.Adj (seq k) (seq (k - 1)) := by
        have := hseq_adj (k - 1); rw [show k - 1 + 1 = k by omega] at this; exact this.symm
      have h2 : C.Adj (seq k) (seq (k + 1)) := hseq_adj k
      have hne12 : seq (k - 1) ≠ seq (k + 1) := by
        have := hseq_noback (k - 1); rw [show k - 1 + 2 = k + 1 by omega] at this; exact this.symm
      rcases huniq _ _ _ _ h1 h2 hxy hne12 with rfl | rfl
      · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · by_cases hkl : k + 1 = p
        · rw [hkl, hp_eq]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hS_univ : ∀ x : Fin n ⊕ Fin n, x ∈ S := by
    intro x
    obtain ⟨w⟩ := hconn (seq 0) x
    have hwalk : ∀ {a b : Fin n ⊕ Fin n} (p' : C.Walk a b), a ∈ S → b ∈ S := by
      intro a b p'; induction p' with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hS_closed _ ha _ hadj)
    exact hwalk w (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
  have hp_eq_2n : p = 2 * n := by
    have hcard_S : S.card = p := by
      rw [Finset.card_image_of_injOn (fun a ha b hb h => hdist a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h),
          Finset.card_range]
    have hS_all : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hS_univ
    rw [hS_all, Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hcard_S
    omega
  -- Parity of seq k: even indices are Sum.inl, odd indices are Sum.inr
  have hseq_parity : ∀ k : ℕ, (seq k).isLeft ↔ k % 2 = 0 := by
    intro k; induction k with
    | zero => simp [seq, pairSeq, w0]
    | succ k ih =>
      have hadj : (CompleteBipartite n).Adj (seq k) (seq (k + 1)) := hF.1 (hseq_adj k)
      cases h1 : seq k <;> cases h2 : seq (k + 1) <;>
        simp [h1, h2, CompleteBipartite] at hadj ih ⊢ <;> omega
  -- Construct e : HamCycleKnn n ≃g C preserving parts
  let toFun : Fin n ⊕ Fin n → Fin n ⊕ Fin n := fun x => match x with
    | Sum.inl i => seq (2 * i.val)
    | Sum.inr j => seq (2 * ((j.val + n - 1) % n) + 1)
  have hto_inj : Function.Injective toFun := by
    intro x y hxy
    have h1 : ∀ a : Fin n, (toFun (Sum.inl a)).isLeft = true := fun a =>
      (hseq_parity (2 * a.val)).mpr (by omega)
    have h2 : ∀ b : Fin n, (toFun (Sum.inr b)).isLeft = false := fun b => by
      by_contra h; simp only [Bool.not_eq_false] at h
      have := (hseq_parity (2 * ((b.val + n - 1) % n) + 1)).mp h; omega
    cases x with
    | inl a =>
      cases y with
      | inl a' =>
        have := hdist (2 * a.val) (2 * a'.val) (by omega) (by omega) hxy
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr b' => have := h1 a; rw [hxy, h2 b'] at this; cases this
    | inr b =>
      cases y with
      | inl a' => have := h2 b; rw [hxy, h1 a'] at this; cases this
      | inr b' =>
        have hlt1 : 2 * ((b.val + n - 1) % n) + 1 < p := by have := Nat.mod_lt (b.val + n - 1) (by omega : 0 < n); omega
        have hlt2 : 2 * ((b'.val + n - 1) % n) + 1 < p := by have := Nat.mod_lt (b'.val + n - 1) (by omega : 0 < n); omega
        have heq := hdist _ _ hlt1 hlt2 hxy
        have hmod : (b.val + n - 1) % n = (b'.val + n - 1) % n := by omega
        have hb := b.isLt; have hb' := b'.isLt
        have hv : b.val = b'.val := by
          by_cases h0 : b.val = 0 <;> by_cases h0' : b'.val = 0
          · omega
          · rw [h0, zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega),
                show b'.val + n - 1 = (b'.val - 1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (show b'.val - 1 < n by omega)] at hmod; omega
          · rw [h0', zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega),
                show b.val + n - 1 = (b.val - 1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (show b.val - 1 < n by omega)] at hmod; omega
          · rw [show b.val + n - 1 = (b.val - 1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (show b.val - 1 < n by omega),
                show b'.val + n - 1 = (b'.val - 1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (show b'.val - 1 < n by omega)] at hmod; omega
        exact congrArg Sum.inr (Fin.ext hv)
  let eqv : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n :=
    Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hto_inj, rfl⟩)
  have hto_part : ∀ x : Fin n ⊕ Fin n, (toFun x).isLeft = x.isLeft := by
    intro x; cases x with
    | inl a => exact (hseq_parity (2 * a.val)).mpr (by omega)
    | inr b =>
      simp only [Sum.isLeft_inr]
      by_contra h; simp only [Bool.not_eq_false] at h
      have := (hseq_parity (2 * ((b.val + n - 1) % n) + 1)).mp h; omega
  have hto_C_adj : ∀ i j : Fin n, C.Adj (toFun (Sum.inl i)) (toFun (Sum.inr j)) ↔
      (HamCycleKnn n).Adj (Sum.inl i) (Sum.inr j) := by
    intro i j
    have hi := i.isLt; have hj := j.isLt
    have hmod_succ : ((i.val + 1) % n + n - 1) % n = i.val := by
      by_cases hlast : i.val + 1 = n
      · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega)]; omega
      · rw [Nat.mod_eq_of_lt (show i.val + 1 < n by omega),
            show i.val + 1 + n - 1 = i.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have h1 : C.Adj (toFun (Sum.inl i)) (toFun (Sum.inr ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) := by
      dsimp only [toFun]; rw [hmod_succ]; exact hseq_adj (2 * i.val)
    have h2 : C.Adj (toFun (Sum.inl i)) (toFun (Sum.inr i)) := by
      dsimp only [toFun]
      by_cases hi0 : i.val = 0
      · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega), mul_zero, ← hp_eq]
        have heq_idx : 2 * (n - 1) + 1 + 1 = p := by omega
        have := hseq_adj (2 * (n - 1) + 1); rw [heq_idx] at this; exact this.symm
      · have hrew : (i.val + n - 1) % n = i.val - 1 := by
          rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hrew]
        have heq_idx : 2 * (i.val - 1) + 1 + 1 = 2 * i.val := by omega
        have := hseq_adj (2 * (i.val - 1) + 1); rw [heq_idx] at this; exact this.symm
    have hne12 : toFun (Sum.inr i) ≠ toFun (Sum.inr ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
      intro h; have := Sum.inr.inj (hto_inj h)
      have hv := congrArg Fin.val this; dsimp only at hv
      exact nat_succ_mod_ne_self hn hi hv.symm
    constructor
    · intro hadj
      rcases huniq _ _ _ _ h2 h1 hadj hne12 with h | h
      · have := Sum.inr.inj (hto_inj h); exact Or.inl (congrArg Fin.val this)
      · have := Sum.inr.inj (hto_inj h); exact Or.inr (congrArg Fin.val this)
    · rintro (h | h)
      · have hj_eq : j = i := Fin.ext h; rw [hj_eq]; exact h2
      · have hj_eq : j = ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext h; rw [hj_eq]; exact h1
  have hiso : KnnMinusHam n ≃g knnMinus C := {
    toEquiv := eqv
    map_rel_iff' := by
      intro x y
      have hKiff : (CompleteBipartite n).Adj (toFun x) (toFun y) ↔ (CompleteBipartite n).Adj x y := by
        have hx := hto_part x; have hy := hto_part y
        cases htx : toFun x <;> cases hty : toFun y <;> cases x <;> cases y <;>
          simp [htx, hty, CompleteBipartite] at hx hy ⊢
      have hCiff : C.Adj (toFun x) (toFun y) ↔ (HamCycleKnn n).Adj x y := by
        cases x with
        | inl i =>
          cases y with
          | inl i' =>
            have hnot1 : ¬ C.Adj (toFun (Sum.inl i)) (toFun (Sum.inl i')) := fun h => by
              have hK := hF.1 h; rw [hKiff] at hK; simp [CompleteBipartite] at hK
            simp [hnot1, HamCycleKnn]
          | inr j => exact hto_C_adj i j
        | inr j =>
          cases y with
          | inl i => rw [C.adj_comm, (HamCycleKnn n).adj_comm]; exact hto_C_adj i j
          | inr j' =>
            have hnot1 : ¬ C.Adj (toFun (Sum.inr j)) (toFun (Sum.inr j')) := fun h => by
              have hK := hF.1 h; rw [hKiff] at hK; simp [CompleteBipartite] at hK
            simp [hnot1, HamCycleKnn]
      show ((CompleteBipartite n).Adj (toFun x) (toFun y) ∧ ¬ C.Adj (toFun x) (toFun y)) ↔
           ((CompleteBipartite n).Adj x y ∧ ¬ (HamCycleKnn n).Adj x y)
      rw [hKiff, hCiff]
  }
  exact ⟨hiso.symm⟩

/-! ### Orbit-Averaging Lemma for $\Gamma = \langle \rho, \phi \rangle$ on `KnnMinusHam n` -/

/-- Canonical shift-$d$ edge `(u_i, v_{i+d})` of `KnnMinusHam n` (`2 ≤ d.val`). -/
def hamShiftEdge {n : ℕ} (hn : 4 ≤ n) (i d : Fin n) (hd : 2 ≤ d.val) :
    (KnnMinusHam n).edgeSet :=
  ⟨s(Sum.inl i, Sum.inr (fadd (by omega) i d)), by
    refine ⟨by simp [CompleteBipartite], ?_⟩
    dsimp [HamCycleKnn, fadd]
    have hi := i.isLt; have hdlt := d.isLt
    rintro (h | h)
    · have h1 : (i.val + d.val) % n = (i.val + 0) % n := by rw [h, add_zero, Nat.mod_eq_of_lt hi]
      have := nat_mod_add_cancel_left hdlt (by omega : 0 < n) h1; omega
    · have := nat_mod_add_cancel_left hdlt (by omega : 1 < n) h; omega⟩

/-- Shift of an edge `e` of `KnnMinusHam n` (unique `d : Fin n` with `2 ≤ d.val` and `e = s(u_i, v_{i+d})`). -/
def edgeShift {n : ℕ} (hn : 4 ≤ n) (e : (KnnMinusHam n).edgeSet) : Fin n :=
  Sym2.lift ⟨fun x y => match x, y with
    | Sum.inl i, Sum.inr j => fsub (by omega) j i
    | Sum.inr j, Sum.inl i => fsub (by omega) j i
    | _, _ => ⟨0, by omega⟩,
    fun x y => by cases x <;> cases y <;> rfl⟩ e.1

theorem edgeShift_hamShiftEdge {n : ℕ} (hn : 4 ≤ n) (i d : Fin n) (hd : 2 ≤ d.val) :
    edgeShift hn (hamShiftEdge hn i d hd) = d := by
  dsimp [edgeShift, hamShiftEdge]
  exact fsub_fadd_cancel (by omega) i d

theorem edgeShift_ge_two {n : ℕ} (hn : 4 ≤ n) (e : (KnnMinusHam n).edgeSet) :
    2 ≤ (edgeShift hn e).val := by
  rcases e with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ x y =>
    cases x with
    | inl i =>
      cases y with
      | inl _ => simp [KnnMinusHam, knnMinus, CompleteBipartite] at hes
      | inr j =>
        dsimp [edgeShift]
        by_contra hlt; push Not at hlt
        have h01 : (fsub (by omega) j i).val = 0 ∨ (fsub (by omega) j i).val = 1 := by omega
        have heq := fadd_fsub_cancel (by omega) i j
        have hv := congrArg Fin.val heq; dsimp [fadd] at hv
        rcases h01 with h0 | h1
        · rw [h0, add_zero, Nat.mod_eq_of_lt i.isLt] at hv
          exact hes.2 (Or.inl hv.symm)
        · rw [h1] at hv
          exact hes.2 (Or.inr hv.symm)
    | inr j =>
      cases y with
      | inr _ => simp [KnnMinusHam, knnMinus, CompleteBipartite] at hes
      | inl i =>
        dsimp [edgeShift]
        by_contra hlt; push Not at hlt
        have h01 : (fsub (by omega) j i).val = 0 ∨ (fsub (by omega) j i).val = 1 := by omega
        have heq := fadd_fsub_cancel (by omega) i j
        have hv := congrArg Fin.val heq; dsimp [fadd] at hv
        rcases h01 with h0 | h1
        · rw [h0, add_zero, Nat.mod_eq_of_lt i.isLt] at hv
          exact hes.2 (Or.inl hv.symm)
        · rw [h1] at hv
          exact hes.2 (Or.inr hv.symm)

/-- Symmetry group action $\Gamma = \mathbb{Z}_n \times \mathbb{Z}_2$ on `KnnMinusHam n`. -/
def hamAut {n : ℕ} (hn : 4 ≤ n) (g : Fin n × Bool) : KnnMinusHam n ≃g KnnMinusHam n :=
  let fwd : Fin n ⊕ Fin n → Fin n ⊕ Fin n := fun x =>
    match g.2, x with
    | false, Sum.inl i => Sum.inl (fadd (by omega) i g.1)
    | false, Sum.inr j => Sum.inr (fadd (by omega) j g.1)
    | true,  Sum.inl i => Sum.inr (fadd (by omega) (fneg (by omega) i) g.1)
    | true,  Sum.inr j => Sum.inl (fadd (by omega) (fneg (by omega) j) g.1)
  let bwd : Fin n ⊕ Fin n → Fin n ⊕ Fin n := fun x =>
    match g.2, x with
    | false, Sum.inl i => Sum.inl (fsub (by omega) i g.1)
    | false, Sum.inr j => Sum.inr (fsub (by omega) j g.1)
    | true,  Sum.inl i => Sum.inr (fneg (by omega) (fsub (by omega) i g.1))
    | true,  Sum.inr j => Sum.inl (fneg (by omega) (fsub (by omega) j g.1))
  have hlr : ∀ x, bwd (fwd x) = x := fun x => by
    cases hg : g.2 <;> cases x <;> simp only [fwd, bwd, hg]
    · congr 1; rw [fadd_comm, fsub_fadd_cancel]
    · congr 1; rw [fadd_comm, fsub_fadd_cancel]
    · congr 1; rw [fadd_comm, fsub_fadd_cancel, fneg_fneg]
    · congr 1; rw [fadd_comm, fsub_fadd_cancel, fneg_fneg]
  have hrl : ∀ x, fwd (bwd x) = x := fun x => by
    cases hg : g.2 <;> cases x <;> simp only [fwd, bwd, hg]
    · congr 1; rw [fadd_comm, fadd_fsub_cancel]
    · congr 1; rw [fadd_comm, fadd_fsub_cancel]
    · congr 1; rw [fneg_fneg, fadd_comm, fadd_fsub_cancel]
    · congr 1; rw [fneg_fneg, fadd_comm, fadd_fsub_cancel]
  { toFun := fwd
    invFun := bwd
    left_inv := hlr
    right_inv := hrl
    map_rel_iff' := by
      have hshift_eq : ∀ i j : Fin n,
          fsub (by omega) (fadd (by omega) j g.1) (fadd (by omega) i g.1) = fsub (by omega) j i := by
        intro i j
        have h1 : fadd (by omega) (fadd (by omega) i g.1) (fsub (by omega) j i) = fadd (by omega) j g.1 := by
          rw [fadd_comm _ i g.1, fadd_assoc, fadd_fsub_cancel, fadd_comm]
        rw [← h1, fsub_fadd_cancel]
      have hHam : ∀ i j : Fin n,
          (HamCycleKnn n).Adj (Sum.inl i) (Sum.inr j) ↔
          (fsub (by omega) j i).val = 0 ∨ (fsub (by omega) j i).val = 1 := by
        intro i j
        constructor
        · rintro (h | h)
          · left; have : j = i := Fin.ext h; subst this
            dsimp [fsub]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
          · right; have : j = fadd (by omega) i ⟨1, by omega⟩ := Fin.ext h
            rw [this, fsub_fadd_cancel]
        · rintro (h | h)
          · left; have heq := fadd_fsub_cancel (by omega) i j
            have hv := congrArg Fin.val heq; dsimp [fadd] at hv
            rw [h, add_zero, Nat.mod_eq_of_lt i.isLt] at hv; exact hv.symm
          · right; have heq := fadd_fsub_cancel (by omega) i j
            have hv := congrArg Fin.val heq; dsimp [fadd] at hv
            rw [h] at hv; exact hv.symm
      have hHam' : ∀ j i : Fin n,
          (HamCycleKnn n).Adj (Sum.inr j) (Sum.inl i) ↔
          (fsub (by omega) j i).val = 0 ∨ (fsub (by omega) j i).val = 1 := fun j i => by
        rw [(HamCycleKnn n).adj_comm]; exact hHam i j
      intro x y
      cases hg : g.2 <;> cases x <;> cases y <;>
        show ((CompleteBipartite n).Adj _ _ ∧ ¬ (HamCycleKnn n).Adj _ _) ↔
             ((CompleteBipartite n).Adj _ _ ∧ ¬ (HamCycleKnn n).Adj _ _)
      all_goals
        simp only [Equiv.coe_fn_mk, fwd, hg, CompleteBipartite, Bool.false_eq_true,
          Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
          and_false, false_and, or_self, true_and, and_true, true_or, or_true]
      · simp only [hHam, hshift_eq]
      · simp only [hHam', hshift_eq]
      · simp only [hHam', hHam, hshift_eq, fsub_fneg]
      · simp only [hHam, hHam', hshift_eq, fsub_fneg] }

theorem edgeShift_mapEdgeIso_hamAut {n : ℕ} (hn : 4 ≤ n) (g : Fin n × Bool)
    (e : (KnnMinusHam n).edgeSet) :
    edgeShift hn (mapEdgeIso (hamAut hn g) e) = edgeShift hn e := by
  have hshift_eq : ∀ i j : Fin n,
      fsub (by omega) (fadd (by omega) j g.1) (fadd (by omega) i g.1) = fsub (by omega) j i := by
    intro i j
    have h1 : fadd (by omega) (fadd (by omega) i g.1) (fsub (by omega) j i) = fadd (by omega) j g.1 := by
      rw [fadd_comm _ i g.1, fadd_assoc, fadd_fsub_cancel, fadd_comm]
    rw [← h1, fsub_fadd_cancel]
  rcases e with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ x y =>
    cases hg : g.2 <;> cases x <;> cases y <;>
      simp [edgeShift, mapEdgeIso, hamAut, hg, hshift_eq, fsub_fneg] at hes ⊢

/-- Count of edges of shift `e` inside a total matching `I` of `KnnMinusHam n`. -/
def shiftCount {n : ℕ} (hn : 4 ≤ n) (I : Finset (TotalElem (KnnMinusHam n))) (d : Fin n) : ℕ :=
  ((indepEdges (KnnMinusHam n) I).filter (fun e => edgeShift hn e = d)).card

/-- **Orbit-Averaging Lemma on `KnnMinusHam n`**: Given a finite family of total matchings
`I : ι → Finset (TotalElem (KnnMinusHam n))` with weights `w : ι → ℚ` (`w t ≥ 0`), if
1. `(∑ t, w t * (indepVerts _ (I t)).card) / (2 * n) ≥ 1`, and
2. for every shift `d : Fin n` with `2 ≤ d.val`, `(∑ t, w t * shiftCount hn (I t) d) / n ≥ 1`,
then `KnnMinusHam n` has a fractional total coloring of total weight `∑ t, w t`. -/
theorem orbit_fractional_of_shifts {n : ℕ} (hn : 4 ≤ n) {ι : Type*} [Fintype ι]
    (I : ι → Finset (TotalElem (KnnMinusHam n)))
    (hI : ∀ t, IsTotalIndep (KnnMinusHam n) (I t))
    (w : ι → ℚ) (hw : ∀ t, 0 ≤ w t)
    (hvert : (2 * n : ℚ) ≤ ∑ t : ι, w t * ((indepVerts (KnnMinusHam n) (I t)).card : ℚ))
    (hedge : ∀ d : Fin n, 2 ≤ d.val →
      (n : ℚ) ≤ ∑ t : ι, w t * ((shiftCount hn (I t) d : ℕ) : ℚ)) :
    ∃ P : FractionalTotalColoring (KnnMinusHam n), P.totalWeight = ∑ t : ι, w t := by
  classical
  let G := KnnMinusHam n
  let act : ι × (Fin n × Bool) → Finset (TotalElem G) := fun p =>
    (I p.1).map (mapTotalElemIso (hamAut hn p.2)).toEmbedding
  let wt : ι × (Fin n × Bool) → ℚ := fun p => w p.1 / (2 * (n : ℚ))
  have h2n_pos : (0 : ℚ) < 2 * (n : ℚ) := by positivity
  have h2n_ne : (2 * (n : ℚ)) ≠ 0 := ne_of_gt h2n_pos
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
  have hwt_nn : ∀ p, 0 ≤ wt p := fun p => div_nonneg (hw p.1) (le_of_lt h2n_pos)
  have hact_indep : ∀ p, IsTotalIndep G (act p) := fun p =>
    (isTotalIndep_map_iff (hamAut hn p.2) (I p.1)).mpr (hI p.1)
  -- Vertex hit count across Γ equals |indepVerts (I t)|
  have hv_hits : ∀ (t : ι) (x : Fin n ⊕ Fin n),
      (Finset.univ.filter (fun g : Fin n × Bool => Sum.inl x ∈ act (t, g))).card =
        (indepVerts G (I t)).card := by
    intro t x
    have hbij : (Finset.univ.filter (fun g : Fin n × Bool => Sum.inl x ∈ act (t, g))).card =
        (indepVerts G (I t)).card := by
      refine Finset.card_bij
        (fun g _ => (hamAut hn g).symm x) ?_ ?_ ?_
      · intro g hg
        have hmem := (Finset.mem_filter.mp hg).2
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hmem
        have hyeq : y = (mapTotalElemIso (hamAut hn g)).symm (Sum.inl x) := by
          rw [← hyx]; exact ((mapTotalElemIso (hamAut hn g)).symm_apply_apply y).symm
        rw [hyeq] at hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
      · intro g₁ _ g₂ _ heq
        have hn0 : 0 < n := by omega
        have hfsub_rinj : ∀ (a c₁ c₂ : Fin n), fsub hn0 a c₁ = fsub hn0 a c₂ → c₁ = c₂ := by
          intro a c₁ c₂ hsub
          have h1 := congrArg (fun z => fadd hn0 c₁ (fadd hn0 c₂ z)) hsub
          rw [← fadd_assoc, fadd_comm _ c₁ c₂, fadd_assoc, fadd_fsub_cancel, fadd_fsub_cancel] at h1
          exact (fadd_right_inj hn0 a h1).symm
        have hfneg_inj : Function.Injective (fneg hn0) := fun x y h => by
          have := congrArg (fneg hn0) h; rwa [fneg_fneg, fneg_fneg] at this
        rcases g₁ with ⟨k₁, b₁⟩; rcases g₂ with ⟨k₂, b₂⟩
        cases b₁ <;> cases b₂ <;> cases x <;> dsimp [hamAut] at heq
        · exact Prod.ext (hfsub_rinj _ _ _ (Sum.inl.inj heq)) rfl
        · exact Prod.ext (hfsub_rinj _ _ _ (Sum.inr.inj heq)) rfl
        · cases heq
        · cases heq
        · cases heq
        · cases heq
        · exact Prod.ext (hfsub_rinj _ _ _ (hfneg_inj (Sum.inr.inj heq))) rfl
        · exact Prod.ext (hfsub_rinj _ _ _ (hfneg_inj (Sum.inl.inj heq))) rfl
      · intro v hv
        have hvI : Sum.inl v ∈ I t := (Finset.mem_filter.mp hv).2
        -- Find g with (hamAut hn g) v = x
        have hex_g : ∃ g : Fin n × Bool, hamAut hn g v = x := by
          cases x with
          | inl a =>
            cases v with
            | inl i => exact ⟨(fsub (by omega) a i, false), by simp [hamAut, fadd_fsub_cancel]⟩
            | inr j => exact ⟨(fsub (by omega) a (fneg (by omega) j), true), by simp [hamAut, fadd_fsub_cancel]⟩
          | inr b =>
            cases v with
            | inl i => exact ⟨(fsub (by omega) b (fneg (by omega) i), true), by simp [hamAut, fadd_fsub_cancel]⟩
            | inr j => exact ⟨(fsub (by omega) b j, false), by simp [hamAut, fadd_fsub_cancel]⟩
        obtain ⟨g, hg⟩ := hex_g
        refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨Sum.inl v, hvI, ?_⟩⟩, ?_⟩
        · exact congrArg Sum.inl hg
        · rw [← hg]; exact (hamAut hn g).symm_apply_apply v
    exact hbij
  -- Edge hit count across Γ equals 2 * shiftCount (I t) (edgeShift e)
  have he_hits : ∀ (t : ι) (e : G.edgeSet),
      (Finset.univ.filter (fun g : Fin n × Bool => Sum.inr e ∈ act (t, g))).card =
        2 * shiftCount hn (I t) (edgeShift hn e) := by
    intro t e
    -- Every edge of shift d is hamShiftEdge i d; for fixed bool b ∈ {false, true},
    -- each edge e' ∈ I t of shift d is hit by a unique k ∈ Fin n!
    have hsplit : (Finset.univ.filter (fun g : Fin n × Bool => Sum.inr e ∈ act (t, g))).card =
        (Finset.univ.filter (fun k : Fin n => Sum.inr e ∈ act (t, (k, false)))).card +
        (Finset.univ.filter (fun k : Fin n => Sum.inr e ∈ act (t, (k, true)))).card := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun g : Fin n × Bool => Sum.inr e ∈ act (t, g)))
        (p := fun g : Fin n × Bool => g.2 = false)
      rw [← hpart]
      congr 1
      · refine Finset.card_bij (fun g _ => g.1) ?_ ?_ ?_
        · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          have : g = (g.1, false) := Prod.ext rfl hg.2; exact this ▸ hg.1
        · intro g₁ hg₁ g₂ hg₂ eq
          have h1 := (Finset.mem_filter.mp hg₁).2; have h2 := (Finset.mem_filter.mp hg₂).2
          exact Prod.ext eq (h1.trans h2.symm)
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨(k, false), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩, rfl⟩
      · refine Finset.card_bij (fun g _ => g.1) ?_ ?_ ?_
        · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          have ht : g.2 = true := by cases h : g.2; exact absurd h hg.2; rfl
          have : g = (g.1, true) := Prod.ext rfl ht; exact this ▸ hg.1
        · intro g₁ hg₁ g₂ hg₂ eq
          have h1 : g₁.2 = true := by cases h : g₁.2; exact absurd h (Finset.mem_filter.mp hg₁).2; rfl
          have h2 : g₂.2 = true := by cases h : g₂.2; exact absurd h (Finset.mem_filter.mp hg₂).2; rfl
          exact Prod.ext eq (h1.trans h2.symm)
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨(k, true), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, by simp⟩, rfl⟩
    have hbool_count : ∀ b : Bool,
        (Finset.univ.filter (fun k : Fin n => Sum.inr e ∈ act (t, (k, b)))).card =
          shiftCount hn (I t) (edgeShift hn e) := by
      intro b
      unfold shiftCount
      -- Extract canonical left endpoint of any edge of G
      have hedge_rep : ∀ e' : G.edgeSet, ∃ i : Fin n,
          e' = hamShiftEdge hn i (edgeShift hn e') (edgeShift_ge_two hn e') := by
        rintro ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ x y =>
          cases x with
          | inl i =>
            cases y with
            | inl _ => simp [G, knnMinus, CompleteBipartite] at hes
            | inr j =>
              refine ⟨i, Subtype.ext ?_⟩
              dsimp [hamShiftEdge, edgeShift]; rw [fadd_fsub_cancel]
          | inr j =>
            cases y with
            | inr _ => simp [G, knnMinus, CompleteBipartite] at hes
            | inl i =>
              refine ⟨i, Subtype.ext ?_⟩
              dsimp [hamShiftEdge, edgeShift]; rw [fadd_fsub_cancel, Sym2.eq_swap]
      obtain ⟨i₀, hi₀⟩ := hedge_rep e
      refine Finset.card_bij (fun k _ => (mapEdgeIso (hamAut hn (k, b))).symm e) ?_ ?_ ?_
      · intro k hk
        have hmem := (Finset.mem_filter.mp hk).2
        obtain ⟨y, hy, hye⟩ := Finset.mem_map.mp hmem
        have hyeq : y = (mapTotalElemIso (hamAut hn (k, b))).symm (Sum.inr e) := by
          rw [← hye]; exact ((mapTotalElemIso (hamAut hn (k, b))).symm_apply_apply y).symm
        rw [hyeq] at hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, ?_⟩
        have hs := edgeShift_mapEdgeIso_hamAut hn (k, b) ((mapEdgeIso (hamAut hn (k, b))).symm e)
        simpa using hs.symm
      · intro k₁ _ k₂ _ heq
        have hmap : ∀ k : Fin n, mapEdgeIso (hamAut hn (k, b)) ((mapEdgeIso (hamAut hn (k, b))).symm e) = e :=
          fun k => (mapEdgeIso (hamAut hn (k, b))).apply_symm_apply e
        let e' := (mapEdgeIso (hamAut hn (k₁, b))).symm e
        have h1 : mapEdgeIso (hamAut hn (k₁, b)) e' = e := hmap k₁
        have h2 : mapEdgeIso (hamAut hn (k₂, b)) e' = e := by dsimp only [e']; rw [heq]; exact hmap k₂
        obtain ⟨i', hi'⟩ := hedge_rep e'
        have h12 := congrArg Subtype.val (h1.trans h2.symm)
        rw [hi'] at h12
        cases b
        · change s(Sum.inl (fadd (by omega) i' k₁), Sum.inr (fadd (by omega) (fadd (by omega) i' (edgeShift hn e')) k₁)) =
                 s(Sum.inl (fadd (by omega) i' k₂), Sum.inr (fadd (by omega) (fadd (by omega) i' (edgeShift hn e')) k₂)) at h12
          rw [Sym2.eq_iff] at h12
          rcases h12 with ⟨hL, _⟩ | ⟨hL, _⟩
          · exact fadd_left_inj (by omega) i' (Sum.inl.inj hL)
          · cases hL
        · change s(Sum.inr (fadd (by omega) (fneg (by omega) i') k₁), Sum.inl (fadd (by omega) (fneg (by omega) (fadd (by omega) i' (edgeShift hn e'))) k₁)) =
                 s(Sum.inr (fadd (by omega) (fneg (by omega) i') k₂), Sum.inl (fadd (by omega) (fneg (by omega) (fadd (by omega) i' (edgeShift hn e'))) k₂)) at h12
          rw [Sym2.eq_iff] at h12
          rcases h12 with ⟨hL, _⟩ | ⟨hL, _⟩
          · exact fadd_left_inj (by omega) (fneg (by omega) i') (Sum.inr.inj hL)
          · cases hL
      · intro e' he'
        have he'I : Sum.inr e' ∈ I t := (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).2
        have hsh : edgeShift hn e' = edgeShift hn e := (Finset.mem_filter.mp he').2
        obtain ⟨i', hi'⟩ := hedge_rep e'
        have hex_k : ∃ k : Fin n, mapEdgeIso (hamAut hn (k, b)) e' = e := by
          cases b
          · refine ⟨fsub (by omega) i₀ i', Subtype.ext ?_⟩
            rw [hi', hi₀]
            change s(Sum.inl (fadd (by omega) i' (fsub (by omega) i₀ i')),
                     Sum.inr (fadd (by omega) (fadd (by omega) i' (edgeShift hn e')) (fsub (by omega) i₀ i'))) =
                   s(Sum.inl i₀, Sum.inr (fadd (by omega) i₀ (edgeShift hn e)))
            rw [hsh, fadd_fsub_cancel]
            have hR : fadd (by omega) (fadd (by omega) i' (edgeShift hn e)) (fsub (by omega) i₀ i') =
                fadd (by omega) i₀ (edgeShift hn e) := by
              rw [fadd_comm _ i' (edgeShift hn e), fadd_assoc, fadd_fsub_cancel, fadd_comm]
            rw [hR]
          · let k := fsub (by omega) (fadd (by omega) i₀ (edgeShift hn e)) (fneg (by omega) i')
            refine ⟨k, Subtype.ext ?_⟩
            rw [hi', hi₀]
            change s(Sum.inr (fadd (by omega) (fneg (by omega) i') k),
                     Sum.inl (fadd (by omega) (fneg (by omega) (fadd (by omega) i' (edgeShift hn e'))) k)) =
                   s(Sum.inl i₀, Sum.inr (fadd (by omega) i₀ (edgeShift hn e)))
            rw [hsh, Sym2.eq_swap]
            have hneg_add : fneg (by omega) (fadd (by omega) i' (edgeShift hn e)) =
                fsub (by omega) (fneg (by omega) i') (edgeShift hn e) := by
              have h1 : fadd (by omega) (fadd (by omega) i' (edgeShift hn e))
                  (fsub (by omega) (fneg (by omega) i') (edgeShift hn e)) = ⟨0, by omega⟩ := by
                rw [fadd_assoc, fadd_fsub_cancel]
                apply Fin.ext; dsimp [fadd, fneg]; have := i'.isLt
                by_cases h0 : i'.val = 0
                · simp [h0]
                · rw [Nat.mod_eq_of_lt (show n - i'.val < n by omega),
                      show i'.val + (n - i'.val) = n by omega, Nat.mod_self]
              have h2 : fadd (by omega) (fadd (by omega) i' (edgeShift hn e))
                  (fneg (by omega) (fadd (by omega) i' (edgeShift hn e))) = ⟨0, by omega⟩ := by
                apply Fin.ext; dsimp [fadd, fneg]
                set x := (i'.val + (edgeShift hn e).val) % n
                have hx : x < n := Nat.mod_lt _ (by omega)
                by_cases h0 : x = 0
                · simp [h0]
                · rw [Nat.mod_eq_of_lt (show n - x < n by omega),
                      show x + (n - x) = n by omega, Nat.mod_self]
              exact fadd_left_inj (by omega) _ (h2.trans h1.symm)
            have hL : fadd (by omega) (fneg (by omega) (fadd (by omega) i' (edgeShift hn e))) k = i₀ := by
              rw [hneg_add]
              dsimp only [k]
              have hsum : fadd (by omega) (edgeShift hn e)
                  (fadd (by omega) (fsub (by omega) (fneg (by omega) i') (edgeShift hn e))
                    (fsub (by omega) (fadd (by omega) i₀ (edgeShift hn e)) (fneg (by omega) i'))) =
                  fadd (by omega) (edgeShift hn e) i₀ := by
                rw [← fadd_assoc, fadd_fsub_cancel, fadd_fsub_cancel, fadd_comm]
              exact fadd_left_inj (by omega) _ hsum
            have hR : fadd (by omega) (fneg (by omega) i') k = fadd (by omega) i₀ (edgeShift hn e) := by
              dsimp only [k]; exact fadd_fsub_cancel (by omega) _ _
            rw [hL, hR]
        obtain ⟨k, hk⟩ := hex_k
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨Sum.inr e', he'I, ?_⟩⟩, ?_⟩
        · exact congrArg Sum.inr hk
        · rw [← hk]; exact (mapEdgeIso (hamAut hn (k, b))).symm_apply_apply e'
    rw [hsplit, hbool_count false, hbool_count true, two_mul]
  -- Assemble FractionalTotalColoring via ofIndexed
  have hcover : ∀ x : TotalElem G, (1 : ℚ) ≤ ∑ p : ι × (Fin n × Bool), if x ∈ act p then wt p else 0 := by
    intro x
    rw [Fintype.sum_prod_type]
    have hinner : ∀ t : ι, (∑ g : Fin n × Bool, if x ∈ act (t, g) then wt (t, g) else 0) =
        (w t * ((Finset.univ.filter (fun g : Fin n × Bool => x ∈ act (t, g))).card : ℚ)) / (2 * (n : ℚ)) := by
      intro t
      dsimp only [wt]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    simp_rw [hinner]
    rw [← Finset.sum_div]
    cases x with
    | inl v =>
      simp_rw [hv_hits _ v]
      rw [one_le_div h2n_pos]; exact hvert
    | inr e =>
      simp_rw [he_hits _ e]
      have heq : (∑ t : ι, w t * ((2 * shiftCount hn (I t) (edgeShift hn e) : ℕ) : ℚ)) / (2 * (n : ℚ)) =
          (∑ t : ι, w t * ((shiftCount hn (I t) (edgeShift hn e) : ℕ) : ℚ)) / (n : ℚ) := by
        push_cast
        have h2 : ∑ t : ι, w t * (2 * (shiftCount hn (I t) (edgeShift hn e) : ℚ)) =
            2 * ∑ t : ι, w t * (shiftCount hn (I t) (edgeShift hn e) : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        rw [h2]; field_simp
      rw [heq, one_le_div hn_pos]
      exact hedge (edgeShift hn e) (edgeShift_ge_two hn e)
  refine ⟨FractionalTotalColoring.ofIndexed G act wt hwt_nn hact_indep hcover, ?_⟩
  rw [FractionalTotalColoring.totalWeight_ofIndexed, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast; field_simp

/-! ### Case `n = 4`: Explicit 3-Matching Orbit Witness of Weight $16/5$ -/

private theorem knnMinusHam_four_frac :
    FracTotalEq (KnnMinusHam 4) ((4 : ℚ) ^ 2 / (4 + 1)) := by
  have htwo := paper_twofactor (by omega : 3 ≤ 4) (HamCycleKnn 4)
    (hamCycleKnn_isTwoFactor (by omega)) (hamCycleKnn_isC4Free (by omega))
  refine ⟨?_, htwo.2.2.2.2.2⟩
  let G := KnnMinusHam 4
  let e13 : G.edgeSet := hamShiftEdge (by omega) 1 2 (by decide)
  let e20 : G.edgeSet := hamShiftEdge (by omega) 2 2 (by decide)
  let e21 : G.edgeSet := hamShiftEdge (by omega) 2 3 (by decide)
  let e32 : G.edgeSet := hamShiftEdge (by omega) 3 3 (by decide)
  let I0 : Finset (TotalElem G) := {Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1), Sum.inr e13, Sum.inr e32}
  let I1 : Finset (TotalElem G) := {Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 0), Sum.inr e13, Sum.inr e21, Sum.inr e32}
  let I2 : Finset (TotalElem G) := {Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 1), Sum.inr e13, Sum.inr e20, Sum.inr e32}
  let fam : Fin 3 → Finset (TotalElem G) := fun t => match t with | 0 => I0 | 1 => I1 | 2 => I2
  let w : Fin 3 → ℚ := fun t => match t with | 0 => 8 / 5 | 1 => 4 / 5 | 2 => 4 / 5
  have hI0 : IsTotalIndep G I0 := by decide
  have hI1 : IsTotalIndep G I1 := by decide
  have hI2 : IsTotalIndep G I2 := by decide
  have hfam : ∀ t, IsTotalIndep G (fam t) := fun t => by fin_cases t <;> assumption
  have hw : ∀ t, 0 ≤ w t := fun t => by fin_cases t <;> norm_num [w]
  have hv0 : (indepVerts G I0).card = 3 := by decide
  have hv1 : (indepVerts G I1).card = 2 := by decide
  have hv2 : (indepVerts G I2).card = 2 := by decide
  have hs02 : shiftCount (by omega : 4 ≤ 4) I0 2 = 1 := by decide
  have hs03 : shiftCount (by omega : 4 ≤ 4) I0 3 = 1 := by decide
  have hs12 : shiftCount (by omega : 4 ≤ 4) I1 2 = 1 := by decide
  have hs13 : shiftCount (by omega : 4 ≤ 4) I1 3 = 2 := by decide
  have hs22 : shiftCount (by omega : 4 ≤ 4) I2 2 = 2 := by decide
  have hs23 : shiftCount (by omega : 4 ≤ 4) I2 3 = 1 := by decide
  obtain ⟨P, hP⟩ := orbit_fractional_of_shifts (by omega : 4 ≤ 4) fam hfam w hw
    (by
      rw [Fin.sum_univ_three]
      change (2 * (4 : ℕ) : ℚ) ≤ w 0 * ((indepVerts G I0).card : ℚ) + w 1 * ((indepVerts G I1).card : ℚ) + w 2 * ((indepVerts G I2).card : ℚ)
      rw [hv0, hv1, hv2]; norm_num [w])
    (fun d hd => by
      fin_cases d
      · simp at hd
      · simp at hd
      · rw [Fin.sum_univ_three]
        change ((4 : ℕ) : ℚ) ≤ w 0 * ((shiftCount (by omega : 4 ≤ 4) I0 2 : ℕ) : ℚ) +
          w 1 * ((shiftCount (by omega : 4 ≤ 4) I1 2 : ℕ) : ℚ) +
          w 2 * ((shiftCount (by omega : 4 ≤ 4) I2 2 : ℕ) : ℚ)
        rw [hs02, hs12, hs22]; norm_num [w]
      · rw [Fin.sum_univ_three]
        change ((4 : ℕ) : ℚ) ≤ w 0 * ((shiftCount (by omega : 4 ≤ 4) I0 3 : ℕ) : ℚ) +
          w 1 * ((shiftCount (by omega : 4 ≤ 4) I1 3 : ℕ) : ℚ) +
          w 2 * ((shiftCount (by omega : 4 ≤ 4) I2 3 : ℕ) : ℚ)
        rw [hs03, hs13, hs23]; norm_num [w])
  refine ⟨P, ?_⟩
  rw [hP]; simp [Fin.sum_univ_three, w]; norm_num

/-! ### Explicit Families $J_d, I_d$ for All $n \ge 5$ -/

/-- Helper to build a total matching of `KnnMinusHam n` from a left vertex `u₀` (always `0`),
right vertices `SB ⊆ {0, 1}`, and a list of shift-edges. -/
private def makeShiftMatching {n : ℕ} (hn : 4 ≤ n)
    (SB : Finset (Fin n)) (edges : Finset (KnnMinusHam n).edgeSet) :
    Finset (TotalElem (KnnMinusHam n)) :=
  insert (Sum.inl (Sum.inl ⟨0, by omega⟩))
    (SB.image (fun j => Sum.inl (Sum.inr j)) ∪ edges.image Sum.inr)

private theorem makeShiftMatching_isTotalIndep {n : ℕ} (hn : 4 ≤ n)
    {SB : Finset (Fin n)} {edges : Finset (KnnMinusHam n).edgeSet}
    (hSB : ∀ j ∈ SB, j.val = 0 ∨ j.val = 1)
    (hdisj_e : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ → ∀ v, v ∈ e₁.1 → v ∉ e₂.1)
    (havoid_u0 : ∀ e ∈ edges, (Sum.inl ⟨0, by omega⟩ : Fin n ⊕ Fin n) ∉ e.1)
    (havoid_SB : ∀ j ∈ SB, ∀ e ∈ edges, (Sum.inr j : Fin n ⊕ Fin n) ∉ e.1) :
    IsTotalIndep (KnnMinusHam n) (makeShiftMatching hn SB edges) := by
  intro x hx y hy hadj
  simp only [makeShiftMatching, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx hy
  rcases hx with rfl | ⟨j₁, hj₁, rfl⟩ | ⟨e₁, he₁, rfl⟩ <;>
  rcases hy with rfl | ⟨j₂, hj₂, rfl⟩ | ⟨e₂, he₂, rfl⟩
  · exact (KnnMinusHam n).loopless.irrefl _ hadj
  · exact hadj.2 (by dsimp [HamCycleKnn]; rcases hSB j₂ hj₂ with h | h <;> [left; right] <;> simp [h, Nat.mod_eq_of_lt (by omega : 1 < n)])
  · exact havoid_u0 e₂ he₂ hadj
  · exact hadj.2 (by dsimp [HamCycleKnn]; rcases hSB j₁ hj₁ with h | h <;> [left; right] <;> simp [h, Nat.mod_eq_of_lt (by omega : 1 < n)])
  · exact absurd hadj.1 (by simp [CompleteBipartite])
  · exact havoid_SB j₁ hj₁ e₂ he₂ hadj
  · exact havoid_u0 e₁ he₁ hadj
  · exact havoid_SB j₂ hj₂ e₁ he₁ hadj
  · obtain ⟨hne, v, hv1, hv2⟩ := hadj
    exact hdisj_e e₁ he₁ e₂ he₂ hne v hv1 hv2

private theorem makeShiftMatching_indepVerts_card {n : ℕ} (hn : 4 ≤ n)
    (SB : Finset (Fin n)) (edges : Finset (KnnMinusHam n).edgeSet) :
    (indepVerts (KnnMinusHam n) (makeShiftMatching hn SB edges)).card = 1 + SB.card := by
  have heq : indepVerts (KnnMinusHam n) (makeShiftMatching hn SB edges) =
      insert (Sum.inl ⟨0, by omega⟩) (SB.image Sum.inr) := by
    ext v; simp [indepVerts, makeShiftMatching]
  rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ Sum.inr_injective]
  omega

private theorem makeShiftMatching_shiftCount {n : ℕ} (hn : 4 ≤ n)
    (SB : Finset (Fin n)) (edges : Finset (KnnMinusHam n).edgeSet) (e : Fin n) :
    shiftCount hn (makeShiftMatching hn SB edges) e =
      (edges.filter (fun ed => edgeShift hn ed = e)).card := by
  unfold shiftCount
  have heq : indepEdges (KnnMinusHam n) (makeShiftMatching hn SB edges) = edges := by
    ext ed; simp [indepEdges, makeShiftMatching]
  rw [heq]

/-- Helper to count shift `e` in a matching consisting of base shift-`d` edges over `Ibase`
plus 1 or 2 extra edges of shifts `e₁` (and optionally `e₂`), disjoint from the base edges. -/
private theorem shiftCount_base_plus_one {n : ℕ} (hn : 4 ≤ n)
    {Ibase : Finset (Fin n)} {d : Fin n} (hd : 2 ≤ d.val)
    {extra : (KnnMinusHam n).edgeSet} (hnot : extra ∉ Ibase.image (fun i => hamShiftEdge hn i d hd))
    (e : Fin n) :
    ((insert extra (Ibase.image (fun i => hamShiftEdge hn i d hd))).filter
      (fun ed => edgeShift hn ed = e)).card =
      (if d = e then Ibase.card else 0) + (if edgeShift hn extra = e then 1 else 0) := by
  have hbase_inj : Function.Injective (fun i : Fin n => hamShiftEdge hn i d hd) := by
    intro i₁ i₂ h
    have hv := congrArg Subtype.val h; dsimp [hamShiftEdge] at hv
    rw [Sym2.eq_iff] at hv
    rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h1
    · cases h1
  rw [Finset.filter_insert]
  have hbase_flt : ((Ibase.image (fun i => hamShiftEdge hn i d hd)).filter
      (fun ed => edgeShift hn ed = e)).card = if d = e then Ibase.card else 0 := by
    by_cases hde : d = e
    · subst hde; simp only [↓reduceIte]
      have hall : (Ibase.image (fun i => hamShiftEdge hn i d hd)).filter (fun ed => edgeShift hn ed = d) =
          Ibase.image (fun i => hamShiftEdge hn i d hd) := by
        rw [Finset.filter_eq_self]
        intro ed hed; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hed; exact edgeShift_hamShiftEdge hn i d hd
      rw [hall, Finset.card_image_of_injective _ hbase_inj]
    · simp only [hde, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ed hed; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hed
      rw [edgeShift_hamShiftEdge hn i d hd]; exact hde
  by_cases he : edgeShift hn extra = e
  · simp only [he, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1), hbase_flt]
  · simp only [he, ↓reduceIte, add_zero]
    rw [hbase_flt]

private theorem shiftCount_base_plus_two {n : ℕ} (hn : 4 ≤ n)
    {Ibase : Finset (Fin n)} {d : Fin n} (hd : 2 ≤ d.val)
    {ex₁ ex₂ : (KnnMinusHam n).edgeSet}
    (hne : ex₁ ≠ ex₂)
    (hnot1 : ex₁ ∉ Ibase.image (fun i => hamShiftEdge hn i d hd))
    (hnot2 : ex₂ ∉ Ibase.image (fun i => hamShiftEdge hn i d hd))
    (e : Fin n) :
    ((insert ex₁ (insert ex₂ (Ibase.image (fun i => hamShiftEdge hn i d hd)))).filter
      (fun ed => edgeShift hn ed = e)).card =
      (if d = e then Ibase.card else 0) +
      (if edgeShift hn ex₁ = e then 1 else 0) +
      (if edgeShift hn ex₂ = e then 1 else 0) := by
  have hnot1' : ex₁ ∉ insert ex₂ (Ibase.image (fun i => hamShiftEdge hn i d hd)) := by
    rw [Finset.mem_insert]; push Not; exact ⟨hne, hnot1⟩
  rw [Finset.filter_insert]
  have h2 := shiftCount_base_plus_one hn hd hnot2 e
  by_cases he1 : edgeShift hn ex₁ = e
  · simp only [he1, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (fun h => hnot1' (Finset.mem_filter.mp h).1), h2]; omega
  · simp only [he1, ↓reduceIte, add_zero]
    rw [h2]

/-- Exact shift count $P^J_{d, e}$ of the matching $J_d$ for $n \ge 5$, indexed by `d e : Fin (n - 2)`
(representing shifts `d.val + 2` and `e.val + 2`). -/
def PJ_entry (n : ℕ) (d e : Fin (n - 2)) : ℕ :=
  let dv := d.val + 2
  let ev := e.val + 2
  if (2 * dv) % n ≥ 2 then
    (if dv = ev then n - 2 else 0) + (if (2 * dv) % n = ev then 1 else 0)
  else if n % 2 = 1 then
    (if dv = ev then n - 3 else 0) + (if 2 = ev then 1 else 0) + (if dv - 1 = ev then 1 else 0)
  else if n ≥ 8 then
    (if dv = ev then n - 3 else 0) + (if 2 = ev then 1 else 0) + (if dv - 2 = ev then 1 else 0)
  else
    (if dv = ev then n - 3 else 0) + (if 4 = ev then 1 else 0) + (if 5 = ev then 1 else 0)

/-- Exact shift count $P^I_{d, e}$ of the matching $I_d$ for $n \ge 5$, indexed by `d e : Fin (n - 2)`. -/
def PI_entry (n : ℕ) (d e : Fin (n - 2)) : ℕ :=
  let dv := d.val + 2
  let ev := e.val + 2
  if (2 * dv) % n ≥ 2 then
    (if dv = ev then n - 3 else 0) + (if (2 * dv) % n = ev then 1 else 0)
  else if n % 2 = 0 then
    (if dv = ev then n - 3 else 0) + (if n - 1 = ev then 1 else 0)
  else
    (if dv = ev then n - 4 else 0) + (if 2 = ev then 1 else 0) + (if dv - 1 = ev then 1 else 0)

private theorem exists_Jd_six :
    ∃ J : Finset (TotalElem (KnnMinusHam 6)),
      IsTotalIndep (KnnMinusHam 6) J ∧
      (indepVerts (KnnMinusHam 6) J).card = 2 ∧
      ∀ e : Fin 4, shiftCount (by omega : 4 ≤ 6) J ⟨e.val + 2, by have := e.isLt; omega⟩ = PJ_entry 6 1 e := by
  let J : Finset (TotalElem (KnnMinusHam 6)) :=
    {Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 0),
     Sum.inr (hamShiftEdge (by omega) 1 3 (by decide)),
     Sum.inr (hamShiftEdge (by omega) 2 3 (by decide)),
     Sum.inr (hamShiftEdge (by omega) 5 3 (by decide)),
     Sum.inr (hamShiftEdge (by omega) 3 4 (by decide)),
     Sum.inr (hamShiftEdge (by omega) 4 5 (by decide))}
  exact ⟨J, by decide, by decide, by decide⟩

/-- Construction of total matchings $J_d$ for every $n \ge 5$ and $d \in \{2, \dots, n - 1\}$:
$|S(J_d)| = 2$ and `shiftCount (J_d) (e + 2) = PJ_entry n d e`. -/
private theorem exists_Jd {n : ℕ} (hn : 5 ≤ n) (d : Fin (n - 2)) :
    ∃ J : Finset (TotalElem (KnnMinusHam n)),
      IsTotalIndep (KnnMinusHam n) J ∧
      (indepVerts (KnnMinusHam n) J).card = 2 ∧
      ∀ e : Fin (n - 2), shiftCount (by omega) J ⟨e.val + 2, by have := e.isLt; omega⟩ = PJ_entry n d e := by
  have hn4 : 4 ≤ n := by omega
  have hn0 : 0 < n := by omega
  let df : Fin n := ⟨d.val + 2, by have := d.isLt; omega⟩
  have hdf : 2 ≤ df.val := by dsimp [df]; omega
  let z0 : Fin n := ⟨0, hn0⟩
  let negD : Fin n := fneg hn0 df
  have hnegD_val : negD.val = n - df.val := by
    dsimp [negD, fneg]; rw [Nat.mod_eq_of_lt (by have := df.isLt; omega)]
  have hnegD_ne0 : negD ≠ z0 := fun h => by
    have := congrArg Fin.val h; rw [hnegD_val] at this; dsimp [z0] at this; have := df.isLt; omega
  have hbase_disj : ∀ (Ibase : Finset (Fin n)),
      ∀ e₁ ∈ Ibase.image (fun i => hamShiftEdge hn4 i df hdf),
      ∀ e₂ ∈ Ibase.image (fun i => hamShiftEdge hn4 i df hdf),
      e₁ ≠ e₂ → ∀ v, v ∈ e₁.1 → v ∉ e₂.1 := by
    intro Ibase e₁ he₁ e₂ he₂ hne v hv1 hv2
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp he₂
    simp only [hamShiftEdge, Sym2.mem_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · exact hne (by rw [Sum.inl.inj h])
    · cases h
    · cases h
    · exact hne (by rw [fadd_right_inj hn0 df (Sum.inr.inj h)])
  have hbase_left : ∀ {Ibase : Finset (Fin n)} {i : Fin n} {e : (KnnMinusHam n).edgeSet},
      e ∈ Ibase.image (fun k => hamShiftEdge hn4 k df hdf) → (Sum.inl i : Fin n ⊕ Fin n) ∈ e.1 → i ∈ Ibase := by
    intro Ibase i e he hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    simp only [hamShiftEdge, Sym2.mem_iff] at hi
    rcases hi with h | h
    · exact (Sum.inl.inj h) ▸ hk
    · cases h
  have hbase_right : ∀ {Ibase : Finset (Fin n)} {j : Fin n} {e : (KnnMinusHam n).edgeSet},
      e ∈ Ibase.image (fun k => hamShiftEdge hn4 k df hdf) → (Sum.inr j : Fin n ⊕ Fin n) ∈ e.1 →
      fsub hn0 j df ∈ Ibase := by
    intro Ibase j e he hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    simp only [hamShiftEdge, Sym2.mem_iff] at hj
    rcases hj with h | h
    · cases h
    · have := Sum.inr.inj h; rw [this, fadd_comm hn0 k df, fsub_fadd_cancel]; exact hk
  -- Split on the 4 cases of PJ_entry
  by_cases h2d : (2 * (d.val + 2)) % n ≥ 2
  · -- Case A: regular J_d
    let Ibase : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i ≠ z0 ∧ i ≠ negD)
    have hIcard : Ibase.card = n - 2 := by
      have hcomp : Ibase = Finset.univ \ {z0, negD} := by ext i; simp [Ibase]
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_pair hnegD_ne0.symm]
    let d2 : Fin n := fadd hn0 df df
    have hd2_val : d2.val = (2 * (d.val + 2)) % n := by
      dsimp [d2, fadd, df]; congr 1; omega
    have hd2 : 2 ≤ d2.val := by rw [hd2_val]; exact h2d
    let ex : (KnnMinusHam n).edgeSet := hamShiftEdge hn4 negD d2 hd2
    have hex_right : fadd hn0 negD d2 = df := by
      rw [show d2 = fadd hn0 df df from rfl, ← fadd_assoc]
      have h0 : fadd hn0 negD df = z0 := by
        apply Fin.ext; dsimp [fadd, z0]; rw [hnegD_val, show n - df.val + df.val = n by have := df.isLt; omega, Nat.mod_self]
      rw [h0, fadd_comm, fadd_zero]
    have hnot : ex ∉ Ibase.image (fun i => hamShiftEdge hn4 i df hdf) := fun h => by
      have := hbase_left h (Sym2.mem_mk_left _ _)
      exact (Finset.mem_filter.mp this).2.2 rfl
    let edges := insert ex (Ibase.image (fun i => hamShiftEdge hn4 i df hdf))
    refine ⟨makeShiftMatching hn4 {z0} edges, ?_, ?_, ?_⟩
    · refine makeShiftMatching_isTotalIndep hn4 (fun j hj => Or.inl (by simp [z0] at hj ⊢; rw [hj]))
        ?_ ?_ ?_
      · intro e₁ he₁ e₂ he₂ hne v hv1 hv2
        rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
        · exact hne rfl
        · rcases Sym2.mem_iff.mp hv1 with rfl | rfl
          · exact (Finset.mem_filter.mp (hbase_left h2 hv2)).2.2 rfl
          · rw [hex_right] at hv2
            have hmem := hbase_right h2 hv2
            have hz : fsub hn0 df df = z0 := by apply Fin.ext; dsimp [fsub, z0]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
            rw [hz] at hmem; exact (Finset.mem_filter.mp hmem).2.1 rfl
        · rcases Sym2.mem_iff.mp hv2 with rfl | rfl
          · exact (Finset.mem_filter.mp (hbase_left h1 hv1)).2.2 rfl
          · rw [hex_right] at hv1
            have hmem := hbase_right h1 hv1
            have hz : fsub hn0 df df = z0 := by apply Fin.ext; dsimp [fsub, z0]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
            rw [hz] at hmem; exact (Finset.mem_filter.mp hmem).2.1 rfl
        · exact hbase_disj Ibase e₁ h1 e₂ h2 hne v hv1 hv2
      · intro e he hu0
        rcases Finset.mem_insert.mp he with rfl | h1
        · rcases Sym2.mem_iff.mp hu0 with h | h
          · exact hnegD_ne0 (Sum.inl.inj h).symm
          · cases h
        · exact (Finset.mem_filter.mp (hbase_left h1 hu0)).2.1 rfl
      · intro j hj e he hjmem
        rw [Finset.mem_singleton] at hj; subst hj
        rcases Finset.mem_insert.mp he with rfl | h1
        · rcases Sym2.mem_iff.mp hjmem with h | h
          · cases h
          · rw [hex_right] at h; have := congrArg Fin.val (Sum.inr.inj h); dsimp [z0, df] at this; omega
        · have hmem := hbase_right h1 hjmem
          have hzn : fsub hn0 z0 df = negD := by apply Fin.ext; dsimp [fsub, z0]; rw [zero_add, hnegD_val, Nat.mod_eq_of_lt (by have := df.isLt; omega)]
          rw [hzn] at hmem; exact (Finset.mem_filter.mp hmem).2.2 rfl
    · rw [makeShiftMatching_indepVerts_card, Finset.card_singleton]
    · intro e
      rw [makeShiftMatching_shiftCount, shiftCount_base_plus_one hn4 hdf hnot, hIcard,
          edgeShift_hamShiftEdge]
      dsimp only [PJ_entry]; simp only [h2d, ↓reduceIte, Fin.ext_iff, df, hd2_val]
  · by_cases hodd : n % 2 = 1
    · -- Case B: odd n, d = (n + 1)/2
      have hdv : df.val = (n + 1) / 2 := by
        have := df.isLt; have := d.isLt
        by_cases hlt : 2 * df.val < n
        · rw [Nat.mod_eq_of_lt hlt] at h2d; dsimp [df] at hlt h2d; omega
        · have hsub : (2 * df.val) % n = 2 * df.val - n := by
            conv_lhs => rw [show 2 * df.val = (2 * df.val - n) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          dsimp [df] at hlt h2d hsub ⊢; rw [hsub] at h2d; omega
      let a1 : Fin n := ⟨1, by omega⟩
      have ha1_ne0 : a1 ≠ z0 := fun h => by have := congrArg Fin.val h; simp [a1, z0] at this
      have ha1_neN : a1 ≠ negD := fun h => by
        have := congrArg Fin.val h; rw [hnegD_val] at this; dsimp [a1] at this; omega
      let Ibase : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i ≠ z0 ∧ i ≠ negD ∧ i ≠ a1)
      have hIcard : Ibase.card = n - 3 := by
        have hcomp : Ibase = Finset.univ \ {z0, negD, a1} := by ext i; simp [Ibase]
        have h3 : ({z0, negD, a1} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hnegD_ne0.symm, ha1_ne0.symm]),
              Finset.card_pair ha1_neN.symm]
        rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h3]
      let ex1 : (KnnMinusHam n).edgeSet := hamShiftEdge hn4 negD ⟨2, by omega⟩ (by dsimp; omega)
      let ex2 : (KnnMinusHam n).edgeSet := hamShiftEdge hn4 a1 ⟨df.val - 1, by omega⟩ (by dsimp; omega)
      have hex1_r : fadd hn0 negD ⟨2, by omega⟩ = fadd hn0 a1 df := by
        apply Fin.ext; dsimp [fadd, a1]; rw [hnegD_val, hdv]; congr 1; omega
      have hex2_r : fadd hn0 a1 ⟨df.val - 1, by omega⟩ = df := by
        apply Fin.ext; dsimp [fadd, a1]; rw [show 1 + (df.val - 1) = df.val by omega, Nat.mod_eq_of_lt df.isLt]
      have hex_ne : ex1 ≠ ex2 := fun h => by
        have hv := congrArg Subtype.val h; dsimp [ex1, ex2, hamShiftEdge] at hv
        rw [Sym2.eq_iff] at hv
        rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ha1_neN (Sum.inl.inj h1).symm
        · cases h1
      have hnot1 : ex1 ∉ Ibase.image (fun i => hamShiftEdge hn4 i df hdf) := fun h =>
        (Finset.mem_filter.mp (hbase_left h (Sym2.mem_mk_left _ _))).2.2.1 rfl
      have hnot2 : ex2 ∉ Ibase.image (fun i => hamShiftEdge hn4 i df hdf) := fun h =>
        (Finset.mem_filter.mp (hbase_left h (Sym2.mem_mk_left _ _))).2.2.2 rfl
      let edges := insert ex1 (insert ex2 (Ibase.image (fun i => hamShiftEdge hn4 i df hdf)))
      refine ⟨makeShiftMatching hn4 {z0} edges, ?_, ?_, ?_⟩
      · refine makeShiftMatching_isTotalIndep hn4 (fun j hj => Or.inl (by simp [z0] at hj ⊢; rw [hj])) ?_ ?_ ?_
        · intro e₁ he₁ e₂ he₂ hne v hv1 hv2
          have h12_disj : ∀ v, v ∈ ex1.1 → v ∉ ex2.1 := fun v h1 h2 => by
            simp only [ex1, ex2, hamShiftEdge, Sym2.mem_iff] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h | h
            · exact ha1_neN (Sum.inl.inj h).symm
            · cases h
            · cases h
            · rw [hex1_r, hex2_r] at h
              have := Sum.inr.inj h
              have := congrArg (fun z => fsub hn0 z df) this
              rw [fadd_comm hn0 a1 df, fsub_fadd_cancel] at this
              have hv := congrArg Fin.val this; dsimp [a1, fsub] at hv
              rw [Nat.add_sub_cancel_left, Nat.mod_self] at hv; omega
          have hex1_base : ∀ e ∈ Ibase.image (fun i => hamShiftEdge hn4 i df hdf), ∀ v, v ∈ ex1.1 → v ∉ e.1 := fun e he v h1 h2 => by
            rcases Sym2.mem_iff.mp h1 with rfl | rfl
            · exact (Finset.mem_filter.mp (hbase_left he h2)).2.2.1 rfl
            · rw [hex1_r] at h2
              have hmem := hbase_right he h2
              rw [fadd_comm hn0 a1 df, fsub_fadd_cancel] at hmem
              exact (Finset.mem_filter.mp hmem).2.2.2 rfl
          have hex2_base : ∀ e ∈ Ibase.image (fun i => hamShiftEdge hn4 i df hdf), ∀ v, v ∈ ex2.1 → v ∉ e.1 := fun e he v h1 h2 => by
            rcases Sym2.mem_iff.mp h1 with rfl | rfl
            · exact (Finset.mem_filter.mp (hbase_left he h2)).2.2.2 rfl
            · rw [hex2_r] at h2
              have hmem := hbase_right he h2
              have hz : fsub hn0 df df = z0 := by apply Fin.ext; dsimp [fsub, z0]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
              rw [hz] at hmem; exact (Finset.mem_filter.mp hmem).2.1 rfl
          rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
          · exact hne rfl
          · rcases Finset.mem_insert.mp h2 with rfl | h2'
            · exact h12_disj v hv1 hv2
            · exact hex1_base e₂ h2' v hv1 hv2
          · rcases Finset.mem_insert.mp h1 with rfl | h1'
            · exact h12_disj v hv2 hv1
            · exact hex1_base e₁ h1' v hv2 hv1
          · rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
            · exact hne rfl
            · exact hex2_base e₂ h2' v hv1 hv2
            · exact hex2_base e₁ h1' v hv2 hv1
            · exact hbase_disj Ibase e₁ h1' e₂ h2' hne v hv1 hv2
        · intro e he hu0
          rcases Finset.mem_insert.mp he with rfl | h1
          · rcases Sym2.mem_iff.mp hu0 with h | h
            · exact hnegD_ne0 (Sum.inl.inj h).symm
            · cases h
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · rcases Sym2.mem_iff.mp hu0 with h | h
              · exact ha1_ne0 (Sum.inl.inj h).symm
              · cases h
            · exact (Finset.mem_filter.mp (hbase_left h2 hu0)).2.1 rfl
        · intro j hj e he hjmem
          rw [Finset.mem_singleton] at hj; subst hj
          rcases Finset.mem_insert.mp he with rfl | h1
          · rcases Sym2.mem_iff.mp hjmem with h | h
            · cases h
            · rw [hex1_r] at h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [z0, fadd, a1] at hv
              rw [hdv, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · rcases Sym2.mem_iff.mp hjmem with h | h
              · cases h
              · rw [hex2_r] at h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [z0] at hv; omega
            · have hmem := hbase_right h2 hjmem
              have hzn : fsub hn0 z0 df = negD := by apply Fin.ext; dsimp [fsub, z0]; rw [zero_add, hnegD_val, Nat.mod_eq_of_lt (by have := df.isLt; omega)]
              rw [hzn] at hmem; exact (Finset.mem_filter.mp hmem).2.2.1 rfl
      · rw [makeShiftMatching_indepVerts_card, Finset.card_singleton]
      · intro e
        rw [makeShiftMatching_shiftCount, shiftCount_base_plus_two hn4 hdf hex_ne hnot1 hnot2, hIcard,
            edgeShift_hamShiftEdge, edgeShift_hamShiftEdge]
        dsimp only [PJ_entry]; simp only [h2d, hodd, ↓reduceIte, Fin.ext_iff, df]
    · by_cases hge8 : n ≥ 8
      · -- Case C: even n ≥ 8, d = n/2
        have hdv : df.val = n / 2 := by
          have := df.isLt; have := d.isLt
          by_cases hlt : 2 * df.val < n
          · rw [Nat.mod_eq_of_lt hlt] at h2d; dsimp [df] at hlt h2d; omega
          · have hsub : (2 * df.val) % n = 2 * df.val - n := by
              conv_lhs => rw [show 2 * df.val = (2 * df.val - n) + n by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            dsimp [df] at hlt h2d hsub ⊢; rw [hsub] at h2d; omega
        have hnegD_eq : negD = df := Fin.ext (by rw [hnegD_val]; omega)
        let a2 : Fin n := ⟨2, by omega⟩
        have ha2_ne0 : a2 ≠ z0 := fun h => by have := congrArg Fin.val h; simp [a2, z0] at this
        have ha2_neD : a2 ≠ df := fun h => by have := congrArg Fin.val h; dsimp [a2] at this; omega
        let Ibase : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i ≠ z0 ∧ i ≠ df ∧ i ≠ a2)
        have hIcard : Ibase.card = n - 3 := by
          have hcomp : Ibase = Finset.univ \ {z0, df, a2} := by ext i; simp [Ibase]
          have h3 : ({z0, df, a2} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hnegD_eq ▸ hnegD_ne0.symm, ha2_ne0.symm]),
                Finset.card_pair ha2_neD.symm]
          rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h3]
        let ex1 : (KnnMinusHam n).edgeSet := hamShiftEdge hn4 df ⟨2, by omega⟩ (by dsimp; omega)
        let ex2 : (KnnMinusHam n).edgeSet := hamShiftEdge hn4 a2 ⟨df.val - 2, by omega⟩ (by dsimp; omega)
        have hex1_r : fadd hn0 df ⟨2, by omega⟩ = fadd hn0 a2 df := by
          apply Fin.ext; dsimp [fadd, a2]; rw [add_comm]
        have hex2_r : fadd hn0 a2 ⟨df.val - 2, by omega⟩ = df := by
          apply Fin.ext; dsimp [fadd, a2]; rw [show 2 + (df.val - 2) = df.val by omega, Nat.mod_eq_of_lt df.isLt]
        have hex_ne : ex1 ≠ ex2 := fun h => by
          have hv := congrArg Subtype.val h; dsimp [ex1, ex2, hamShiftEdge] at hv
          rw [Sym2.eq_iff] at hv
          rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ha2_neD (Sum.inl.inj h1).symm
          · cases h1
        have hnot1 : ex1 ∉ Ibase.image (fun i => hamShiftEdge hn4 i df hdf) := fun h =>
          (Finset.mem_filter.mp (hbase_left h (Sym2.mem_mk_left _ _))).2.2.1 rfl
        have hnot2 : ex2 ∉ Ibase.image (fun i => hamShiftEdge hn4 i df hdf) := fun h =>
          (Finset.mem_filter.mp (hbase_left h (Sym2.mem_mk_left _ _))).2.2.2 rfl
        let edges := insert ex1 (insert ex2 (Ibase.image (fun i => hamShiftEdge hn4 i df hdf)))
        refine ⟨makeShiftMatching hn4 {z0} edges, ?_, ?_, ?_⟩
        · refine makeShiftMatching_isTotalIndep hn4 (fun j hj => Or.inl (by simp [z0] at hj ⊢; rw [hj])) ?_ ?_ ?_
          · intro e₁ he₁ e₂ he₂ hne v hv1 hv2
            have h12_disj : ∀ v, v ∈ ex1.1 → v ∉ ex2.1 := fun v h1 h2 => by
              simp only [ex1, ex2, hamShiftEdge, Sym2.mem_iff] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with h | h
              · exact ha2_neD (Sum.inl.inj h).symm
              · cases h
              · cases h
              · rw [hex1_r, hex2_r] at h
                have := congrArg (fun z => fsub hn0 z df) (Sum.inr.inj h)
                rw [fadd_comm hn0 a2 df, fsub_fadd_cancel] at this
                have hv := congrArg Fin.val this; dsimp [a2, fsub] at hv
                rw [Nat.add_sub_cancel_left, Nat.mod_self] at hv; omega
            have hex1_base : ∀ e ∈ Ibase.image (fun i => hamShiftEdge hn4 i df hdf), ∀ v, v ∈ ex1.1 → v ∉ e.1 := fun e he v h1 h2 => by
              rcases Sym2.mem_iff.mp h1 with rfl | rfl
              · exact (Finset.mem_filter.mp (hbase_left he h2)).2.2.1 rfl
              · rw [hex1_r] at h2
                have hmem := hbase_right he h2
                rw [fadd_comm hn0 a2 df, fsub_fadd_cancel] at hmem
                exact (Finset.mem_filter.mp hmem).2.2.2 rfl
            have hex2_base : ∀ e ∈ Ibase.image (fun i => hamShiftEdge hn4 i df hdf), ∀ v, v ∈ ex2.1 → v ∉ e.1 := fun e he v h1 h2 => by
              rcases Sym2.mem_iff.mp h1 with rfl | rfl
              · exact (Finset.mem_filter.mp (hbase_left he h2)).2.2.2 rfl
              · rw [hex2_r] at h2
                have hmem := hbase_right he h2
                have hz : fsub hn0 df df = z0 := by apply Fin.ext; dsimp [fsub, z0]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
                rw [hz] at hmem; exact (Finset.mem_filter.mp hmem).2.1 rfl
            rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
            · exact hne rfl
            · rcases Finset.mem_insert.mp h2 with rfl | h2'
              · exact h12_disj v hv1 hv2
              · exact hex1_base e₂ h2' v hv1 hv2
            · rcases Finset.mem_insert.mp h1 with rfl | h1'
              · exact h12_disj v hv2 hv1
              · exact hex1_base e₁ h1' v hv2 hv1
            · rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
              · exact hne rfl
              · exact hex2_base e₂ h2' v hv1 hv2
              · exact hex2_base e₁ h1' v hv2 hv1
              · exact hbase_disj Ibase e₁ h1' e₂ h2' hne v hv1 hv2
          · intro e he hu0
            rcases Finset.mem_insert.mp he with rfl | h1
            · rcases Sym2.mem_iff.mp hu0 with h | h
              · exact (hnegD_eq ▸ hnegD_ne0) (Sum.inl.inj h).symm
              · cases h
            · rcases Finset.mem_insert.mp h1 with rfl | h2
              · rcases Sym2.mem_iff.mp hu0 with h | h
                · exact ha2_ne0 (Sum.inl.inj h).symm
                · cases h
              · exact (Finset.mem_filter.mp (hbase_left h2 hu0)).2.1 rfl
          · intro j hj e he hjmem
            rw [Finset.mem_singleton] at hj; subst hj
            rcases Finset.mem_insert.mp he with rfl | h1
            · rcases Sym2.mem_iff.mp hjmem with h | h
              · cases h
              · rw [hex1_r] at h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [z0, fadd, a2] at hv
                rw [hdv, Nat.mod_eq_of_lt (by omega)] at hv; omega
            · rcases Finset.mem_insert.mp h1 with rfl | h2
              · rcases Sym2.mem_iff.mp hjmem with h | h
                · cases h
                · rw [hex2_r] at h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [z0] at hv; omega
              · have hmem := hbase_right h2 hjmem
                have hzn : fsub hn0 z0 df = df := by
                  conv_rhs => rw [← hnegD_eq]
                  apply Fin.ext; dsimp [fsub, z0]
                  rw [zero_add, hnegD_val, Nat.mod_eq_of_lt (show n - df.val < n by have := df.isLt; omega)]
                rw [hzn] at hmem; exact (Finset.mem_filter.mp hmem).2.2.1 rfl
        · rw [makeShiftMatching_indepVerts_card, Finset.card_singleton]
        · intro e
          rw [makeShiftMatching_shiftCount, shiftCount_base_plus_two hn4 hdf hex_ne hnot1 hnot2, hIcard,
              edgeShift_hamShiftEdge, edgeShift_hamShiftEdge]
          dsimp only [PJ_entry]; simp only [h2d, hodd, hge8, ↓reduceIte, Fin.ext_iff, df]
      · -- Case D: n = 6, d = 3
        have hn6 : n = 6 := by omega
        subst hn6
        have hd1 : d = 1 := by fin_cases d <;> simp at h2d ⊢
        subst hd1
        exact exists_Jd_six

/-- Construction of total matchings $I_d$ for every $n \ge 5$ and $d \in \{2, \dots, n - 1\}$:
$|S(I_d)| = 3$ and `shiftCount (I_d) (e + 2) = PI_entry n d e`. -/
private theorem exists_Id {n : ℕ} (hn : 5 ≤ n) (d : Fin (n - 2)) :
    ∃ I : Finset (TotalElem (KnnMinusHam n)),
      IsTotalIndep (KnnMinusHam n) I ∧
      (indepVerts (KnnMinusHam n) I).card = 3 ∧
      ∀ e : Fin (n - 2), shiftCount (by omega) I ⟨e.val + 2, by have := e.isLt; omega⟩ = PI_entry n d e := by
  have hn4 : 4 ≤ n := by omega
  have hn0 : 0 < n := by omega
  let df : Fin n := ⟨d.val + 2, by have := d.isLt; omega⟩
  have hdf : 2 ≤ df.val := by dsimp [df]; omega
  let z0 : Fin n := ⟨0, hn0⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := fun h => by have := congrArg Fin.val h; simp [z0, z1] at this
  let negD : Fin n := fneg hn0 df
  let sub1D : Fin n := fsub hn0 z1 df
  have hnegD_val : negD.val = n - df.val := by
    dsimp [negD, fneg]; rw [Nat.mod_eq_of_lt (by have := df.isLt; omega)]
  have hsub1D_val : sub1D.val = 1 + n - df.val := by
    dsimp [sub1D, fsub, z1]; rw [Nat.mod_eq_of_lt (by have := df.isLt; omega)]
  have hnegD_ne0 : negD ≠ z0 := fun h => by
    have := congrArg Fin.val h; rw [hnegD_val] at this; dsimp [z0] at this; have := df.isLt; omega
  have hsub1D_ne0 : sub1D ≠ z0 := fun h => by
    have := congrArg Fin.val h; rw [hsub1D_val] at this; dsimp [z0] at this; have := df.isLt; omega
  have hnegD_ne_sub1 : negD ≠ sub1D := fun h => by
    have := congrArg Fin.val h; rw [hnegD_val, hsub1D_val] at this; have := df.isLt; omega
  have hbase_disj : ∀ (Ibase : Finset (Fin n)),
      ∀ e₁ ∈ Ibase.image (fun i => hamShiftEdge hn4 i df hdf),
      ∀ e₂ ∈ Ibase.image (fun i => hamShiftEdge hn4 i df hdf),
      e₁ ≠ e₂ → ∀ v, v ∈ e₁.1 → v ∉ e₂.1 := by
    intro Ibase e₁ he₁ e₂ he₂ hne v hv1 hv2
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp he₂
    simp only [hamShiftEdge, Sym2.mem_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · exact hne (by rw [Sum.inl.inj h])
    · cases h
    · cases h
    · exact hne (by rw [fadd_right_inj hn0 df (Sum.inr.inj h)])
  have hbase_left : ∀ {Ibase : Finset (Fin n)} {i : Fin n} {e : (KnnMinusHam n).edgeSet},
      e ∈ Ibase.image (fun k => hamShiftEdge hn4 k df hdf) → (Sum.inl i : Fin n ⊕ Fin n) ∈ e.1 → i ∈ Ibase := by
    intro Ibase i e he hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    simp only [hamShiftEdge, Sym2.mem_iff] at hi
    rcases hi with h | h
    · exact (Sum.inl.inj h) ▸ hk
    · cases h
  have hbase_right : ∀ {Ibase : Finset (Fin n)} {j : Fin n} {e : (KnnMinusHam n).edgeSet},
      e ∈ Ibase.image (fun k => hamShiftEdge hn4 k df hdf) → (Sum.inr j : Fin n ⊕ Fin n) ∈ e.1 →
      fsub hn0 j df ∈ Ibase := by
    intro Ibase j e he hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    simp only [hamShiftEdge, Sym2.mem_iff] at hj
    rcases hj with h | h
    · cases h
    · have := Sum.inr.inj h; rw [this, fadd_comm hn0 k df, fsub_fadd_cancel]; exact hk
  have hSB_valid : ∀ j ∈ ({z0, z1} : Finset (Fin n)), j.val = 0 ∨ j.val = 1 := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> [left; right] <;> rfl
  have hzn : fsub hn0 z0 df = negD := by
    apply Fin.ext; dsimp [fsub, z0]; rw [zero_add, hnegD_val, Nat.mod_eq_of_lt (by have := df.isLt; omega)]
  by_cases h2d : (2 * (d.val + 2)) % n ≥ 2
  · -- Case A: regular I_d with extra edge u_{-d} v_d
    let Ibase : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i ≠ z0 ∧ i ≠ negD ∧ i ≠ sub1D)
    have hIcard : Ibase.card = n - 3 := by
      have hcomp : Ibase = Finset.univ \ {z0, negD, sub1D} := by ext i; simp [Ibase]
      have h3 : ({z0, negD, sub1D} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hnegD_ne0.symm, hsub1D_ne0.symm]),
            Finset.card_pair hnegD_ne_sub1]
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h3]
    let d2 : Fin n := fadd hn0 df df
    have hd2_val : d2.val = (2 * (d.val + 2)) % n := by dsimp [d2, fadd, df]; congr 1; omega
    have hd2 : 2 ≤ d2.val := by rw [hd2_val]; exact h2d
    let ex : (KnnMinusHam n).edgeSet := hamShiftEdge hn4 negD d2 hd2
    have hex_right : fadd hn0 negD d2 = df := by
      rw [show d2 = fadd hn0 df df from rfl, ← fadd_assoc]
      have h0 : fadd hn0 negD df = z0 := by
        apply Fin.ext; dsimp [fadd, z0]; rw [hnegD_val, show n - df.val + df.val = n by have := df.isLt; omega, Nat.mod_self]
      rw [h0, fadd_comm, fadd_zero]
    have hnot : ex ∉ Ibase.image (fun i => hamShiftEdge hn4 i df hdf) := fun h =>
      (Finset.mem_filter.mp (hbase_left h (Sym2.mem_mk_left _ _))).2.2.1 rfl
    let edges := insert ex (Ibase.image (fun i => hamShiftEdge hn4 i df hdf))
    refine ⟨makeShiftMatching hn4 {z0, z1} edges, ?_, ?_, ?_⟩
    · refine makeShiftMatching_isTotalIndep hn4 hSB_valid ?_ ?_ ?_
      · intro e₁ he₁ e₂ he₂ hne v hv1 hv2
        rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
        · exact hne rfl
        · rcases Sym2.mem_iff.mp hv1 with rfl | rfl
          · exact (Finset.mem_filter.mp (hbase_left h2 hv2)).2.2.1 rfl
          · rw [hex_right] at hv2; have hmem := hbase_right h2 hv2
            have hz : fsub hn0 df df = z0 := by apply Fin.ext; dsimp [fsub, z0]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
            rw [hz] at hmem; exact (Finset.mem_filter.mp hmem).2.1 rfl
        · rcases Sym2.mem_iff.mp hv2 with rfl | rfl
          · exact (Finset.mem_filter.mp (hbase_left h1 hv1)).2.2.1 rfl
          · rw [hex_right] at hv1; have hmem := hbase_right h1 hv1
            have hz : fsub hn0 df df = z0 := by apply Fin.ext; dsimp [fsub, z0]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
            rw [hz] at hmem; exact (Finset.mem_filter.mp hmem).2.1 rfl
        · exact hbase_disj Ibase e₁ h1 e₂ h2 hne v hv1 hv2
      · intro e he hu0
        rcases Finset.mem_insert.mp he with rfl | h1
        · rcases Sym2.mem_iff.mp hu0 with h | h
          · exact hnegD_ne0 (Sum.inl.inj h).symm
          · cases h
        · exact (Finset.mem_filter.mp (hbase_left h1 hu0)).2.1 rfl
      · intro j hj e he hjmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases Finset.mem_insert.mp he with rfl | h1
        · rcases Sym2.mem_iff.mp hjmem with h | h
          · cases h
          · rw [hex_right] at h; have hv := congrArg Fin.val (Sum.inr.inj h)
            rcases hj with rfl | rfl <;> (dsimp [z0, z1, df] at hv; omega)
        · have hmem := hbase_right h1 hjmem
          rcases hj with rfl | rfl
          · rw [hzn] at hmem; exact (Finset.mem_filter.mp hmem).2.2.1 rfl
          · exact (Finset.mem_filter.mp hmem).2.2.2 rfl
    · rw [makeShiftMatching_indepVerts_card, Finset.card_pair hz01]
    · intro e
      rw [makeShiftMatching_shiftCount, shiftCount_base_plus_one hn4 hdf hnot, hIcard,
          edgeShift_hamShiftEdge]
      dsimp only [PI_entry]; simp only [h2d, ↓reduceIte, Fin.ext_iff, df, hd2_val]
  · by_cases heven : n % 2 = 0
    · -- Case B: even n, d = n / 2; extra edge u_{1-d} v_d of shift n - 1
      have hdv : df.val = n / 2 := by
        have := df.isLt; have := d.isLt
        by_cases hlt : 2 * df.val < n
        · rw [Nat.mod_eq_of_lt hlt] at h2d; dsimp [df] at hlt h2d; omega
        · have hsub : (2 * df.val) % n = 2 * df.val - n := by
            conv_lhs => rw [show 2 * df.val = (2 * df.val - n) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          dsimp [df] at hlt h2d hsub ⊢; rw [hsub] at h2d; omega
      let Ibase : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i ≠ z0 ∧ i ≠ negD ∧ i ≠ sub1D)
      have hIcard : Ibase.card = n - 3 := by
        have hcomp : Ibase = Finset.univ \ {z0, negD, sub1D} := by ext i; simp [Ibase]
        have h3 : ({z0, negD, sub1D} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hnegD_ne0.symm, hsub1D_ne0.symm]),
              Finset.card_pair hnegD_ne_sub1]
        rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h3]
      let ex : (KnnMinusHam n).edgeSet := hamShiftEdge hn4 sub1D ⟨n - 1, by omega⟩ (by dsimp; omega)
      have hex_right : fadd hn0 sub1D ⟨n - 1, by omega⟩ = df := by
        apply Fin.ext; dsimp [fadd]; rw [hsub1D_val]
        have : 1 + n - df.val + (n - 1) = df.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt df.isLt]
      have hnot : ex ∉ Ibase.image (fun i => hamShiftEdge hn4 i df hdf) := fun h =>
        (Finset.mem_filter.mp (hbase_left h (Sym2.mem_mk_left _ _))).2.2.2 rfl
      let edges := insert ex (Ibase.image (fun i => hamShiftEdge hn4 i df hdf))
      refine ⟨makeShiftMatching hn4 {z0, z1} edges, ?_, ?_, ?_⟩
      · refine makeShiftMatching_isTotalIndep hn4 hSB_valid ?_ ?_ ?_
        · intro e₁ he₁ e₂ he₂ hne v hv1 hv2
          rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
          · exact hne rfl
          · rcases Sym2.mem_iff.mp hv1 with rfl | rfl
            · exact (Finset.mem_filter.mp (hbase_left h2 hv2)).2.2.2 rfl
            · rw [hex_right] at hv2; have hmem := hbase_right h2 hv2
              have hz : fsub hn0 df df = z0 := by apply Fin.ext; dsimp [fsub, z0]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
              rw [hz] at hmem; exact (Finset.mem_filter.mp hmem).2.1 rfl
          · rcases Sym2.mem_iff.mp hv2 with rfl | rfl
            · exact (Finset.mem_filter.mp (hbase_left h1 hv1)).2.2.2 rfl
            · rw [hex_right] at hv1; have hmem := hbase_right h1 hv1
              have hz : fsub hn0 df df = z0 := by apply Fin.ext; dsimp [fsub, z0]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
              rw [hz] at hmem; exact (Finset.mem_filter.mp hmem).2.1 rfl
          · exact hbase_disj Ibase e₁ h1 e₂ h2 hne v hv1 hv2
        · intro e he hu0
          rcases Finset.mem_insert.mp he with rfl | h1
          · rcases Sym2.mem_iff.mp hu0 with h | h
            · exact hsub1D_ne0 (Sum.inl.inj h).symm
            · cases h
          · exact (Finset.mem_filter.mp (hbase_left h1 hu0)).2.1 rfl
        · intro j hj e he hjmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases Finset.mem_insert.mp he with rfl | h1
          · rcases Sym2.mem_iff.mp hjmem with h | h
            · cases h
            · rw [hex_right] at h; have hv := congrArg Fin.val (Sum.inr.inj h)
              rcases hj with rfl | rfl <;> (dsimp [z0, z1, df] at hv; omega)
          · have hmem := hbase_right h1 hjmem
            rcases hj with rfl | rfl
            · rw [hzn] at hmem; exact (Finset.mem_filter.mp hmem).2.2.1 rfl
            · exact (Finset.mem_filter.mp hmem).2.2.2 rfl
      · rw [makeShiftMatching_indepVerts_card, Finset.card_pair hz01]
      · intro e
        rw [makeShiftMatching_shiftCount, shiftCount_base_plus_one hn4 hdf hnot, hIcard,
            edgeShift_hamShiftEdge]
        dsimp only [PI_entry]; simp only [h2d, heven, ↓reduceIte, Fin.ext_iff, df]
    · -- Case C: odd n, d = (n + 1)/2
      have hdv : df.val = (n + 1) / 2 := by
        have := df.isLt; have := d.isLt
        by_cases hlt : 2 * df.val < n
        · rw [Nat.mod_eq_of_lt hlt] at h2d; dsimp [df] at hlt h2d; omega
        · have hsub : (2 * df.val) % n = 2 * df.val - n := by
            conv_lhs => rw [show 2 * df.val = (2 * df.val - n) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          dsimp [df] at hlt h2d hsub ⊢; rw [hsub] at h2d; omega
      have hz1_neN : z1 ≠ negD := fun h => by
        have := congrArg Fin.val h; rw [hnegD_val] at this; dsimp [z1] at this; omega
      have hz1_neS : z1 ≠ sub1D := fun h => by
        have := congrArg Fin.val h; rw [hsub1D_val] at this; dsimp [z1] at this; omega
      let Ibase : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i ≠ z0 ∧ i ≠ negD ∧ i ≠ sub1D ∧ i ≠ z1)
      have hIcard : Ibase.card = n - 4 := by
        have hcomp : Ibase = Finset.univ \ {z0, negD, sub1D, z1} := by ext i; simp [Ibase]
        have h4 : ({z0, negD, sub1D, z1} : Finset (Fin n)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hnegD_ne0.symm, hsub1D_ne0.symm, hz01]),
              Finset.card_insert_of_notMem (by simp [hnegD_ne_sub1, hz1_neN.symm]),
              Finset.card_pair hz1_neS.symm]
        rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h4]
      let ex1 : (KnnMinusHam n).edgeSet := hamShiftEdge hn4 negD ⟨2, by omega⟩ (by dsimp; omega)
      let ex2 : (KnnMinusHam n).edgeSet := hamShiftEdge hn4 z1 ⟨df.val - 1, by omega⟩ (by dsimp; omega)
      have hex1_r : fadd hn0 negD ⟨2, by omega⟩ = fadd hn0 z1 df := by
        apply Fin.ext; dsimp [fadd, z1]; rw [hnegD_val, hdv]; congr 1; omega
      have hex2_r : fadd hn0 z1 ⟨df.val - 1, by omega⟩ = df := by
        apply Fin.ext; dsimp [fadd, z1]; rw [show 1 + (df.val - 1) = df.val by omega, Nat.mod_eq_of_lt df.isLt]
      have hex_ne : ex1 ≠ ex2 := fun h => by
        have hv := congrArg Subtype.val h; dsimp [ex1, ex2, hamShiftEdge] at hv
        rw [Sym2.eq_iff] at hv
        rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hz1_neN (Sum.inl.inj h1).symm
        · cases h1
      have hnot1 : ex1 ∉ Ibase.image (fun i => hamShiftEdge hn4 i df hdf) := fun h =>
        (Finset.mem_filter.mp (hbase_left h (Sym2.mem_mk_left _ _))).2.2.1 rfl
      have hnot2 : ex2 ∉ Ibase.image (fun i => hamShiftEdge hn4 i df hdf) := fun h =>
        (Finset.mem_filter.mp (hbase_left h (Sym2.mem_mk_left _ _))).2.2.2.2 rfl
      let edges := insert ex1 (insert ex2 (Ibase.image (fun i => hamShiftEdge hn4 i df hdf)))
      refine ⟨makeShiftMatching hn4 {z0, z1} edges, ?_, ?_, ?_⟩
      · refine makeShiftMatching_isTotalIndep hn4 hSB_valid ?_ ?_ ?_
        · intro e₁ he₁ e₂ he₂ hne v hv1 hv2
          have h12_disj : ∀ v, v ∈ ex1.1 → v ∉ ex2.1 := fun v h1 h2 => by
            simp only [ex1, ex2, hamShiftEdge, Sym2.mem_iff] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h | h
            · exact hz1_neN (Sum.inl.inj h).symm
            · cases h
            · cases h
            · rw [hex1_r, hex2_r] at h
              have := congrArg (fun z => fsub hn0 z df) (Sum.inr.inj h)
              rw [fadd_comm hn0 z1 df, fsub_fadd_cancel] at this
              have hv := congrArg Fin.val this; dsimp [z1, fsub] at hv
              rw [Nat.add_sub_cancel_left, Nat.mod_self] at hv; omega
          have hex1_base : ∀ e ∈ Ibase.image (fun i => hamShiftEdge hn4 i df hdf), ∀ v, v ∈ ex1.1 → v ∉ e.1 := fun e he v h1 h2 => by
            rcases Sym2.mem_iff.mp h1 with rfl | rfl
            · exact (Finset.mem_filter.mp (hbase_left he h2)).2.2.1 rfl
            · rw [hex1_r] at h2; have hmem := hbase_right he h2
              rw [fadd_comm hn0 z1 df, fsub_fadd_cancel] at hmem
              exact (Finset.mem_filter.mp hmem).2.2.2.2 rfl
          have hex2_base : ∀ e ∈ Ibase.image (fun i => hamShiftEdge hn4 i df hdf), ∀ v, v ∈ ex2.1 → v ∉ e.1 := fun e he v h1 h2 => by
            rcases Sym2.mem_iff.mp h1 with rfl | rfl
            · exact (Finset.mem_filter.mp (hbase_left he h2)).2.2.2.2 rfl
            · rw [hex2_r] at h2; have hmem := hbase_right he h2
              have hz : fsub hn0 df df = z0 := by apply Fin.ext; dsimp [fsub, z0]; rw [Nat.add_sub_cancel_left, Nat.mod_self]
              rw [hz] at hmem; exact (Finset.mem_filter.mp hmem).2.1 rfl
          rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
          · exact hne rfl
          · rcases Finset.mem_insert.mp h2 with rfl | h2'
            · exact h12_disj v hv1 hv2
            · exact hex1_base e₂ h2' v hv1 hv2
          · rcases Finset.mem_insert.mp h1 with rfl | h1'
            · exact h12_disj v hv2 hv1
            · exact hex1_base e₁ h1' v hv2 hv1
          · rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
            · exact hne rfl
            · exact hex2_base e₂ h2' v hv1 hv2
            · exact hex2_base e₁ h1' v hv2 hv1
            · exact hbase_disj Ibase e₁ h1' e₂ h2' hne v hv1 hv2
        · intro e he hu0
          rcases Finset.mem_insert.mp he with rfl | h1
          · rcases Sym2.mem_iff.mp hu0 with h | h
            · exact hnegD_ne0 (Sum.inl.inj h).symm
            · cases h
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · rcases Sym2.mem_iff.mp hu0 with h | h
              · exact hz01.symm (Sum.inl.inj h).symm
              · cases h
            · exact (Finset.mem_filter.mp (hbase_left h2 hu0)).2.1 rfl
        · intro j hj e he hjmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases Finset.mem_insert.mp he with rfl | h1
          · rcases Sym2.mem_iff.mp hjmem with h | h
            · cases h
            · rw [hex1_r] at h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [fadd, z1] at hv
              rw [hdv, Nat.mod_eq_of_lt (by omega)] at hv
              rcases hj with rfl | rfl <;> (dsimp [z0, z1] at hv; omega)
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · rcases Sym2.mem_iff.mp hjmem with h | h
              · cases h
              · rw [hex2_r] at h; have hv := congrArg Fin.val (Sum.inr.inj h)
                rcases hj with rfl | rfl <;> (dsimp [z0, z1] at hv; omega)
            · have hmem := hbase_right h2 hjmem
              rcases hj with rfl | rfl
              · rw [hzn] at hmem; exact (Finset.mem_filter.mp hmem).2.2.1 rfl
              · exact (Finset.mem_filter.mp hmem).2.2.2.1 rfl
      · rw [makeShiftMatching_indepVerts_card, Finset.card_pair hz01]
      · intro e
        rw [makeShiftMatching_shiftCount, shiftCount_base_plus_two hn4 hdf hex_ne hnot1 hnot2, hIcard,
            edgeShift_hamShiftEdge, edgeShift_hamShiftEdge]
        dsimp only [PI_entry]; simp only [h2d, heven, ↓reduceIte, Fin.ext_iff, df]

/-! ### Solving System (eq:c2n) for All $n \ge 5$: Exact Witnesses ($5 \le n \le 12$) + Diagonal Dominance ($n \ge 13$) -/

/-- Row-sum properties of `PJ_entry` and `PI_entry`:
`∑ e, PJ d e = n - 1`, `∑ e, PI d e = n - 2`. -/
private theorem sum_PJ_eq {n : ℕ} (hn : 5 ≤ n) (d : Fin (n - 2)) :
    (∑ e : Fin (n - 2), PJ_entry n d e) = n - 1 := by
  have hsing : ∀ (v : ℕ), 2 ≤ v → v < n →
      (∑ e : Fin (n - 2), if v = e.val + 2 then 1 else 0) = 1 := by
    intro v hv1 hv2
    rw [Finset.sum_eq_single ⟨v - 2, by omega⟩]
    · simp; omega
    · intro e _ hne; simp only [ite_eq_right_iff]; intro h; exact absurd (Fin.ext (by dsimp; omega)) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsing_k : ∀ (v k : ℕ), 2 ≤ v → v < n →
      (∑ e : Fin (n - 2), if v = e.val + 2 then k else 0) = k := by
    intro v k hv1 hv2
    rw [Finset.sum_eq_single ⟨v - 2, by omega⟩]
    · simp; omega
    · intro e _ hne; simp only [ite_eq_right_iff]; intro h; exact absurd (Fin.ext (by dsimp; omega)) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdlt := d.isLt
  unfold PJ_entry; dsimp only
  split_ifs with h2d hodd hge8
  · rw [Finset.sum_add_distrib, hsing_k (d.val + 2) (n - 2) (by omega) (by omega),
        hsing ((2 * (d.val + 2)) % n) h2d (Nat.mod_lt _ (by omega))]; omega
  · have hdv : d.val + 2 = (n + 1) / 2 := by
      by_cases hlt : 2 * (d.val + 2) < n
      · rw [Nat.mod_eq_of_lt hlt] at h2d; omega
      · have hsub : (2 * (d.val + 2)) % n = 2 * (d.val + 2) - n := by
          conv_lhs => rw [show 2 * (d.val + 2) = (2 * (d.val + 2) - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        hsing_k (d.val + 2) (n - 3) (by omega) (by omega),
        hsing 2 (by omega) (by omega), hsing (d.val + 2 - 1) (by omega) (by omega)]; omega
  · have hdv : d.val + 2 = n / 2 := by
      by_cases hlt : 2 * (d.val + 2) < n
      · rw [Nat.mod_eq_of_lt hlt] at h2d; omega
      · have hsub : (2 * (d.val + 2)) % n = 2 * (d.val + 2) - n := by
          conv_lhs => rw [show 2 * (d.val + 2) = (2 * (d.val + 2) - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        hsing_k (d.val + 2) (n - 3) (by omega) (by omega),
        hsing 2 (by omega) (by omega), hsing (d.val + 2 - 2) (by omega) (by omega)]; omega
  · have hn6 : n = 6 := by omega
    subst hn6
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        hsing_k (d.val + 2) 3 (by omega) (by omega),
        hsing 4 (by omega) (by omega), hsing 5 (by omega) (by omega)]

private theorem sum_PI_eq {n : ℕ} (hn : 5 ≤ n) (d : Fin (n - 2)) :
    (∑ e : Fin (n - 2), PI_entry n d e) = n - 2 := by
  have hsing : ∀ (v : ℕ), 2 ≤ v → v < n →
      (∑ e : Fin (n - 2), if v = e.val + 2 then 1 else 0) = 1 := by
    intro v hv1 hv2
    rw [Finset.sum_eq_single ⟨v - 2, by omega⟩]
    · simp; omega
    · intro e _ hne; simp only [ite_eq_right_iff]; intro h; exact absurd (Fin.ext (by dsimp; omega)) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsing_k : ∀ (v k : ℕ), 2 ≤ v → v < n →
      (∑ e : Fin (n - 2), if v = e.val + 2 then k else 0) = k := by
    intro v k hv1 hv2
    rw [Finset.sum_eq_single ⟨v - 2, by omega⟩]
    · simp; omega
    · intro e _ hne; simp only [ite_eq_right_iff]; intro h; exact absurd (Fin.ext (by dsimp; omega)) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdlt := d.isLt
  unfold PI_entry; dsimp only
  split_ifs with h2d heven
  · rw [Finset.sum_add_distrib, hsing_k (d.val + 2) (n - 3) (by omega) (by omega),
        hsing ((2 * (d.val + 2)) % n) h2d (Nat.mod_lt _ (by omega))]; omega
  · rw [Finset.sum_add_distrib, hsing_k (d.val + 2) (n - 3) (by omega) (by omega),
        hsing (n - 1) (by omega) (by omega)]; omega
  · have hdv : d.val + 2 = (n + 1) / 2 := by
      by_cases hlt : 2 * (d.val + 2) < n
      · rw [Nat.mod_eq_of_lt hlt] at h2d; omega
      · have hsub : (2 * (d.val + 2)) % n = 2 * (d.val + 2) - n := by
          conv_lhs => rw [show 2 * (d.val + 2) = (2 * (d.val + 2) - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        hsing_k (d.val + 2) (n - 4) (by omega) (by omega),
        hsing 2 (by omega) (by omega), hsing (d.val + 2 - 1) (by omega) (by omega)]; omega

/-- Reduction: any nonnegative rational solution `z : Fin (n - 2) → ℚ` of the shift-covering
system `(eq:c2n)` yields `FracTotalEq (KnnMinusHam n) ((n : ℚ)^2 / (n + 1))`. -/
private theorem knnMinusHam_frac_of_z_sol {n : ℕ} (hn : 5 ≤ n)
    (z : Fin (n - 2) → ℚ) (hz_nn : ∀ d, 0 ≤ z d)
    (hsol : ∀ e : Fin (n - 2),
      ∑ d : Fin (n - 2), (PJ_entry n d e : ℚ) * z d =
        (n : ℚ) - (2 * (n : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) - 2))) *
          ∑ d : Fin (n - 2), (PI_entry n d e : ℚ)) :
    FracTotalEq (KnnMinusHam n) ((n : ℚ) ^ 2 / ((n : ℚ) + 1)) := by
  have htwo := paper_twofactor (by omega : 3 ≤ n) (HamCycleKnn n)
    (hamCycleKnn_isTwoFactor (by omega)) (hamCycleKnn_isC4Free (by omega))
  refine ⟨?_, htwo.2.2.2.2.2⟩
  let xbar : ℚ := 2 * (n : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) - 2))
  have hxbar_nn : 0 ≤ xbar := by
    dsimp [xbar]
    have h1 : (0 : ℚ) ≤ 2 * (n : ℚ) := by positivity
    have h2 : (0 : ℚ) < ((n : ℚ) + 1) * ((n : ℚ) - 2) := by
      have : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      nlinarith
    exact div_nonneg h1 (le_of_lt h2)
  have hnp1_ne : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hnm2_ne : ((n : ℚ) - 2) ≠ 0 := by
    have : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hnm1_ne : ((n : ℚ) - 1) ≠ 0 := by
    have : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  -- Sum hsol over e to compute Z = ∑ d, z d = n(n - 2)/(n + 1)
  have hZ : (∑ d : Fin (n - 2), z d) = (n : ℚ) * ((n : ℚ) - 2) / ((n : ℚ) + 1) := by
    have hsum := Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) => hsol e
    rw [Finset.sum_comm] at hsum
    have hL : (∑ d : Fin (n - 2), ∑ e : Fin (n - 2), (PJ_entry n d e : ℚ) * z d) =
        ((n : ℚ) - 1) * ∑ d : Fin (n - 2), z d := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_mul]
      have hs : (∑ e : Fin (n - 2), (PJ_entry n d e : ℚ)) = (n : ℚ) - 1 := by
        have h1 : (∑ e : Fin (n - 2), (PJ_entry n d e : ℚ)) = ((n - 1 : ℕ) : ℚ) := by
          exact_mod_cast sum_PJ_eq hn d
        rw [h1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hs]
    have hR : (∑ e : Fin (n - 2), ((n : ℚ) - xbar * ∑ d : Fin (n - 2), (PI_entry n d e : ℚ))) =
        ((n : ℚ) - 2) * (n : ℚ) - xbar * (((n : ℚ) - 2) * ((n : ℚ) - 2)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
      have hPI_s : (∑ d : Fin (n - 2), ∑ e : Fin (n - 2), (PI_entry n d e : ℚ)) =
          ((n : ℚ) - 2) * ((n : ℚ) - 2) := by
        have h1 : ∀ d : Fin (n - 2), (∑ e : Fin (n - 2), (PI_entry n d e : ℚ)) = (n : ℚ) - 2 := fun d => by
          have : (∑ e : Fin (n - 2), (PI_entry n d e : ℚ)) = ((n - 2 : ℕ) : ℚ) := by
            exact_mod_cast sum_PI_eq hn d
          rw [this, Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      rw [hPI_s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
    rw [hL, hR] at hsum
    dsimp [xbar] at hsum
    have heq : ((n : ℚ) - 1) * (∑ d : Fin (n - 2), z d) =
        ((n : ℚ) - 1) * ((n : ℚ) * ((n : ℚ) - 2) / ((n : ℚ) + 1)) := by
      rw [hsum]; field_simp; ring
    exact mul_left_cancel₀ hnm1_ne heq
  -- Choose the matchings J_d and I_d
  choose Jf hJ_ind hJ_v hJ_s using exists_Jd hn
  choose If hI_ind hI_v hI_s using exists_Id hn
  let fam : Fin (n - 2) ⊕ Fin (n - 2) → Finset (TotalElem (KnnMinusHam n)) := fun t =>
    match t with | Sum.inl d => Jf d | Sum.inr d => If d
  let wt : Fin (n - 2) ⊕ Fin (n - 2) → ℚ := fun t =>
    match t with | Sum.inl d => z d | Sum.inr _ => xbar
  have hfam : ∀ t, IsTotalIndep (KnnMinusHam n) (fam t) := fun t => by cases t <;> [exact hJ_ind _; exact hI_ind _]
  have hwt : ∀ t, 0 ≤ wt t := fun t => by cases t <;> [exact hz_nn _; exact hxbar_nn]
  have hvert : (2 * n : ℚ) ≤ ∑ t, wt t * ((indepVerts (KnnMinusHam n) (fam t)).card : ℚ) := by
    rw [Fintype.sum_sum_type]
    simp only [fam, wt, hJ_v, hI_v, Nat.cast_ofNat]
    rw [← Finset.sum_mul, hZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 2 ≤ n)]
    dsimp [xbar]
    have : (n : ℚ) * ((n : ℚ) - 2) / ((n : ℚ) + 1) * 2 +
        ((n : ℚ) - 2) * (2 * (n : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) - 2)) * 3) = 2 * (n : ℚ) := by
      field_simp; ring
    linarith
  have hedge : ∀ d : Fin n, 2 ≤ d.val →
      (n : ℚ) ≤ ∑ t, wt t * ((shiftCount (by omega) (fam t) d : ℕ) : ℚ) := by
    intro d hd
    let e : Fin (n - 2) := ⟨d.val - 2, by have := d.isLt; omega⟩
    have hde : d = ⟨e.val + 2, by have := e.isLt; omega⟩ := Fin.ext (by dsimp [e]; omega)
    rw [hde, Fintype.sum_sum_type]
    simp only [fam, wt, hJ_s _ e, hI_s _ e]
    have h1 : (∑ k : Fin (n - 2), z k * (PJ_entry n k e : ℚ)) =
        ∑ k : Fin (n - 2), (PJ_entry n k e : ℚ) * z k :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1, hsol e, ← Finset.mul_sum]; dsimp [xbar]; linarith
  obtain ⟨P, hP⟩ := orbit_fractional_of_shifts (by omega) fam hfam wt hwt hvert hedge
  refine ⟨P, ?_⟩
  rw [hP, Fintype.sum_sum_type]; simp only [wt, hZ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 2 ≤ n)]
  dsimp [xbar]; field_simp; ring

set_option maxHeartbeats 800000 in
/-- Strictly diagonally dominant existence & positivity theorem for $n \ge 13$. -/
private theorem exists_z_sol_ge_13 {n : ℕ} (hn : 13 ≤ n) :
    ∃ z : Fin (n - 2) → ℚ, (∀ d, 0 ≤ z d) ∧
      ∀ e : Fin (n - 2),
        ∑ d : Fin (n - 2), (PJ_entry n d e : ℚ) * z d =
          (n : ℚ) - (2 * (n : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) - 2))) *
            ∑ d : Fin (n - 2), (PI_entry n d e : ℚ) := by
  let m := n - 2
  have hm_pos : 0 < m := by omega
  let A : Matrix (Fin m) (Fin m) ℚ := fun e d => (PJ_entry n d e : ℚ)
  let xbar : ℚ := 2 * (n : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) - 2))
  let rhs : Fin m → ℚ := fun e => (n : ℚ) - xbar * ∑ d : Fin m, (PI_entry n d e : ℚ)
  -- Helper: count of d ∈ Fin m with (2 * (d + 2)) % n = v is ≤ 2
  have h2d_le_two : ∀ v : ℕ, (Finset.univ.filter (fun d : Fin m => (2 * (d.val + 2)) % n = v)).card ≤ 2 := by
    intro v
    have hsplit : (Finset.univ.filter (fun d : Fin m => (2 * (d.val + 2)) % n = v)).card =
        (Finset.univ.filter (fun d : Fin m => (2 * (d.val + 2)) % n = v ∧ 2 * (d.val + 2) < n)).card +
        (Finset.univ.filter (fun d : Fin m => (2 * (d.val + 2)) % n = v ∧ ¬ (2 * (d.val + 2) < n))).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun d : Fin m => (2 * (d.val + 2)) % n = v))
        (p := fun d : Fin m => 2 * (d.val + 2) < n)
      rw [← h]; congr 1 <;> congr 1 <;> (ext d; simp)
    have hle1 : (Finset.univ.filter (fun d : Fin m => (2 * (d.val + 2)) % n = v ∧ 2 * (d.val + 2) < n)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro d₁ hd₁ d₂ hd₂
      have ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hd₁).2
      have ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hd₂).2
      rw [Nat.mod_eq_of_lt h1b] at h1a; rw [Nat.mod_eq_of_lt h2b] at h2a
      exact Fin.ext (by omega)
    have hle2 : (Finset.univ.filter (fun d : Fin m => (2 * (d.val + 2)) % n = v ∧ ¬ (2 * (d.val + 2) < n))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro d₁ hd₁ d₂ hd₂
      have ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hd₁).2
      have ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hd₂).2
      have hd1 := d₁.isLt; have hd2 := d₂.isLt
      have hm1 : (2 * (d₁.val + 2)) % n = 2 * (d₁.val + 2) - n := by
        conv_lhs => rw [show 2 * (d₁.val + 2) = (2 * (d₁.val + 2) - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (2 * (d₂.val + 2)) % n = 2 * (d₂.val + 2) - n := by
        conv_lhs => rw [show 2 * (d₂.val + 2) = (2 * (d₂.val + 2) - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1] at h1a; rw [hm2] at h2a
      exact Fin.ext (by omega)
    omega
  -- Helper: at most 1 special d has (2 * (d + 2)) % n < 2
  have hspec_le_one : (Finset.univ.filter (fun d : Fin m => ¬ (2 * (d.val + 2)) % n ≥ 2)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro d₁ hd₁ d₂ hd₂
    have h1 := (Finset.mem_filter.mp hd₁).2; have h2 := (Finset.mem_filter.mp hd₂).2
    have hlt1 := d₁.isLt; have hlt2 := d₂.isLt
    have hf : ∀ d : Fin m, ¬ ((2 * (d.val + 2)) % n ≥ 2) → 2 * (d.val + 2) = n + (n % 2) := by
      intro d hd; have hdl := d.isLt
      by_cases hlt : 2 * (d.val + 2) < n
      · rw [Nat.mod_eq_of_lt hlt] at hd; omega
      · have hm : (2 * (d.val + 2)) % n = 2 * (d.val + 2) - n := by
          conv_lhs => rw [show 2 * (d.val + 2) = (2 * (d.val + 2) - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    have e1 := hf d₁ h1; have e2 := hf d₂ h2
    exact Fin.ext (by omega)
  -- Diagonal lower bound: A e e ≥ n - 3
  have hdiag : ∀ e : Fin m, ((n : ℚ) - 3) ≤ A e e := by
    intro e
    have hnat : n - 3 ≤ PJ_entry n e e := by
      unfold PJ_entry; dsimp only; split_ifs <;> omega
    have hq : ((n - 3 : ℕ) : ℚ) ≤ (PJ_entry n e e : ℚ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 3 ≤ n)] at hq; push_cast at hq
    change (n : ℚ) - 3 ≤ (PJ_entry n e e : ℚ)
    linarith
  -- Nonnegativity: 0 ≤ A e d
  have hA_nn : ∀ e d : Fin m, 0 ≤ A e d := fun e d => Nat.cast_nonneg _
  -- Off-diagonal row sum of A: ∑ d ≠ e, A e d ≤ 4
  have hoff_A : ∀ e : Fin m, ∑ d ∈ Finset.univ.erase e, A e d ≤ 4 := by
    intro e
    have hnat : ∑ d ∈ Finset.univ.erase e, PJ_entry n d e ≤ 4 := by
      have hterm : ∀ d ∈ Finset.univ.erase e,
          PJ_entry n d e ≤
            (if (2 * (d.val + 2)) % n = e.val + 2 then 1 else 0) +
            (if ¬ ((2 * (d.val + 2)) % n ≥ 2) then 2 else 0) := by
        intro d hd
        have hne : d.val + 2 ≠ e.val + 2 := fun h => (Finset.ne_of_mem_erase hd) (Fin.ext (by omega))
        unfold PJ_entry; dsimp only; split_ifs <;> omega
      calc ∑ d ∈ Finset.univ.erase e, PJ_entry n d e
          ≤ ∑ d ∈ Finset.univ.erase e,
              ((if (2 * (d.val + 2)) % n = e.val + 2 then 1 else 0) +
               (if ¬ ((2 * (d.val + 2)) % n ≥ 2) then 2 else 0)) := Finset.sum_le_sum hterm
        _ ≤ ∑ d : Fin m,
              ((if (2 * (d.val + 2)) % n = e.val + 2 then 1 else 0) +
               (if ¬ ((2 * (d.val + 2)) % n ≥ 2) then 2 else 0)) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = (Finset.univ.filter (fun d : Fin m => (2 * (d.val + 2)) % n = e.val + 2)).card +
            2 * (Finset.univ.filter (fun d : Fin m => ¬ (2 * (d.val + 2)) % n ≥ 2)).card := by
            rw [Finset.sum_add_distrib, ← Finset.card_filter,
                show (∑ d : Fin m, if ¬ ((2 * (d.val + 2)) % n ≥ 2) then 2 else 0) =
                  2 * (∑ d : Fin m, if ¬ ((2 * (d.val + 2)) % n ≥ 2) then 1 else 0) by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> omega,
                ← Finset.card_filter]
        _ ≤ 2 + 2 * 1 := by linarith [h2d_le_two (e.val + 2), hspec_le_one]
        _ = 4 := by norm_num
    change ∑ d ∈ Finset.univ.erase e, (PJ_entry n d e : ℚ) ≤ 4
    exact_mod_cast hnat
  -- Column sum of PI: ∑ d, PI d e ≤ n + 1 (since diagonal ≤ n - 3 and off-diagonal ≤ 4!)
  have hPI_col_le : ∀ e : Fin m, ∑ d : Fin m, PI_entry n d e ≤ n + 1 := by
    intro e
    have hsplit := Finset.add_sum_erase Finset.univ (fun d => PI_entry n d e) (Finset.mem_univ e)
    have hdiag_I : PI_entry n e e ≤ n - 3 := by
      have helt := e.isLt
      have h2ne : (2 * (e.val + 2)) % n ≠ e.val + 2 := by
        by_cases hlt : 2 * (e.val + 2) < n
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hm : (2 * (e.val + 2)) % n = 2 * (e.val + 2) - n := by
            conv_lhs => rw [show 2 * (e.val + 2) = (2 * (e.val + 2) - n) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      unfold PI_entry; dsimp only
      by_cases h2e : (2 * (e.val + 2)) % n ≥ 2
      · simp only [h2e, h2ne, ↓reduceIte]; omega
      · simp only [h2e, ↓reduceIte]
        by_cases heven : n % 2 = 0
        · have hev : e.val + 2 = n / 2 := by
            by_cases hlt : 2 * (e.val + 2) < n
            · rw [Nat.mod_eq_of_lt hlt] at h2e; omega
            · have hm : (2 * (e.val + 2)) % n = 2 * (e.val + 2) - n := by
                conv_lhs => rw [show 2 * (e.val + 2) = (2 * (e.val + 2) - n) + n by omega]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hm] at h2e; omega
          have hne_nm1 : n - 1 ≠ e.val + 2 := by omega
          simp only [heven, hne_nm1, ↓reduceIte]; omega
        · have hne2 : 2 ≠ e.val + 2 := by
            by_cases hlt : 2 * (e.val + 2) < n
            · rw [Nat.mod_eq_of_lt hlt] at h2e; omega
            · omega
          have hne_prev : e.val + 2 - 1 ≠ e.val + 2 := by omega
          simp only [heven, hne2, hne_prev, ↓reduceIte]; omega
    have hoff_I : ∑ d ∈ Finset.univ.erase e, PI_entry n d e ≤ 4 := by
      have hterm : ∀ d ∈ Finset.univ.erase e,
          PI_entry n d e ≤
            (if (2 * (d.val + 2)) % n = e.val + 2 then 1 else 0) +
            (if ¬ ((2 * (d.val + 2)) % n ≥ 2) then 2 else 0) := by
        intro d hd
        have hne : d.val + 2 ≠ e.val + 2 := fun h => (Finset.ne_of_mem_erase hd) (Fin.ext (by omega))
        unfold PI_entry; dsimp only; split_ifs <;> omega
      calc ∑ d ∈ Finset.univ.erase e, PI_entry n d e
          ≤ ∑ d : Fin m,
              ((if (2 * (d.val + 2)) % n = e.val + 2 then 1 else 0) +
               (if ¬ ((2 * (d.val + 2)) % n ≥ 2) then 2 else 0)) :=
            (Finset.sum_le_sum hterm).trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
        _ = (Finset.univ.filter (fun d : Fin m => (2 * (d.val + 2)) % n = e.val + 2)).card +
            2 * (Finset.univ.filter (fun d : Fin m => ¬ (2 * (d.val + 2)) % n ≥ 2)).card := by
            rw [Finset.sum_add_distrib, ← Finset.card_filter,
                show (∑ d : Fin m, if ¬ ((2 * (d.val + 2)) % n ≥ 2) then 2 else 0) =
                  2 * (∑ d : Fin m, if ¬ ((2 * (d.val + 2)) % n ≥ 2) then 1 else 0) by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> omega,
                ← Finset.card_filter]
        _ ≤ 2 + 2 * 1 := by linarith [h2d_le_two (e.val + 2), hspec_le_one]
        _ = 4 := by norm_num
    calc ∑ d : Fin m, PI_entry n d e
        = PI_entry n e e + ∑ d ∈ Finset.univ.erase e, PI_entry n d e := hsplit.symm
      _ ≤ (n - 3) + 4 := Nat.add_le_add hdiag_I hoff_I
      _ = n + 1 := by omega
  -- Bounds on rhs: n - 3 ≤ rhs e ≤ n
  have hnq : (13 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hrhs_le : ∀ e : Fin m, rhs e ≤ (n : ℚ) := fun e => by
    dsimp [rhs, xbar]
    have hx : 0 ≤ 2 * (n : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) - 2)) :=
      div_nonneg (by linarith) (by nlinarith)
    have hs : 0 ≤ ∑ d : Fin m, (PI_entry n d e : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    nlinarith
  have hrhs_ge : ∀ e : Fin m, (n : ℚ) - 3 ≤ rhs e := fun e => by
    dsimp [rhs, xbar]
    have hden_pos : (0 : ℚ) < ((n : ℚ) + 1) * ((n : ℚ) - 2) := by nlinarith
    have hcol : ∑ d : Fin m, (PI_entry n d e : ℚ) ≤ (n : ℚ) + 1 := by
      exact_mod_cast hPI_col_le e
    have hprod : 2 * (n : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) - 2)) * ((n : ℚ) + 1) ≤ 3 := by
      have h1 : 2 * (n : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) - 2)) * ((n : ℚ) + 1) =
          2 * (n : ℚ) / ((n : ℚ) - 2) := by field_simp
      rw [h1, div_le_iff₀ (by linarith)]; linarith
    have hx : 0 ≤ 2 * (n : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) - 2)) := div_nonneg (by linarith) (le_of_lt hden_pos)
    nlinarith
  -- A.mulVecLin is injective, hence surjective on finite-dimensional (Fin m → ℚ)
  have hinj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    obtain ⟨e₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun e : Fin m => |v e|) hne_fin
    have hv0_pos : 0 < |v e₀| := by
      have hex : ∃ e, v e ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      obtain ⟨e, he⟩ := hex
      exact lt_of_lt_of_le (abs_pos.mpr he) (hmax e (Finset.mem_univ e))
    have hrow : A e₀ e₀ * v e₀ + ∑ d ∈ Finset.univ.erase e₀, A e₀ d * v d = 0 := by
      have h0 := congrFun hv e₀
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)] at h0; exact h0
    have htri : A e₀ e₀ * |v e₀| ≤ ∑ d ∈ Finset.univ.erase e₀, A e₀ d * |v d| := by
      have heq : A e₀ e₀ * v e₀ = -(∑ d ∈ Finset.univ.erase e₀, A e₀ d * v d) := by linarith
      have habs : |A e₀ e₀ * v e₀| = |∑ d ∈ Finset.univ.erase e₀, A e₀ d * v d| := by
        rw [heq, abs_neg]
      rw [abs_mul, abs_of_nonneg (hA_nn e₀ e₀)] at habs
      calc A e₀ e₀ * |v e₀|
          = |∑ d ∈ Finset.univ.erase e₀, A e₀ d * v d| := habs
        _ ≤ ∑ d ∈ Finset.univ.erase e₀, |A e₀ d * v d| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ d ∈ Finset.univ.erase e₀, A e₀ d * |v d| := by
            refine Finset.sum_congr rfl fun d _ => by rw [abs_mul, abs_of_nonneg (hA_nn e₀ d)]
    have hsum_le : ∑ d ∈ Finset.univ.erase e₀, A e₀ d * |v d| ≤ 4 * |v e₀| := by
      calc ∑ d ∈ Finset.univ.erase e₀, A e₀ d * |v d|
          ≤ ∑ d ∈ Finset.univ.erase e₀, A e₀ d * |v e₀| :=
            Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hmax d (Finset.mem_univ d)) (hA_nn e₀ d)
        _ = (∑ d ∈ Finset.univ.erase e₀, A e₀ d) * |v e₀| := (Finset.sum_mul _ _ _).symm
        _ ≤ 4 * |v e₀| := mul_le_mul_of_nonneg_right (hoff_A e₀) (le_of_lt hv0_pos)
    have hdiag0 := hdiag e₀
    nlinarith
  have hsurj : Function.Surjective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨z, hz⟩ := hsurj rhs
  have hsol : ∀ e : Fin m, ∑ d : Fin m, A e d * z d = rhs e := fun e => by
    have := congrFun hz e
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
  -- Bound ‖z‖_∞ ≤ n / (n - 7)
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  obtain ⟨e₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun e : Fin m => |z e|) hne_fin
  have hz_inf : |z e₀| ≤ (n : ℚ) / ((n : ℚ) - 7) := by
    have hrow : A e₀ e₀ * z e₀ = rhs e₀ - ∑ d ∈ Finset.univ.erase e₀, A e₀ d * z d := by
      have h0 := hsol e₀; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)] at h0; linarith
    have habs : A e₀ e₀ * |z e₀| ≤ |rhs e₀| + ∑ d ∈ Finset.univ.erase e₀, A e₀ d * |z d| := by
      have h1 : A e₀ e₀ * |z e₀| = |A e₀ e₀ * z e₀| := by rw [abs_mul, abs_of_nonneg (hA_nn e₀ e₀)]
      have h2 : |rhs e₀ - ∑ d ∈ Finset.univ.erase e₀, A e₀ d * z d| ≤
          |rhs e₀| + |∑ d ∈ Finset.univ.erase e₀, A e₀ d * z d| := abs_sub _ _
      have h3 : |∑ d ∈ Finset.univ.erase e₀, A e₀ d * z d| ≤
          ∑ d ∈ Finset.univ.erase e₀, |A e₀ d * z d| := Finset.abs_sum_le_sum_abs _ _
      have h4 : ∑ d ∈ Finset.univ.erase e₀, |A e₀ d * z d| =
          ∑ d ∈ Finset.univ.erase e₀, A e₀ d * |z d| :=
        Finset.sum_congr rfl fun d _ => by rw [abs_mul, abs_of_nonneg (hA_nn e₀ d)]
      rw [h1, hrow]; linarith
    have hrhs_abs : |rhs e₀| ≤ (n : ℚ) := by
      rw [abs_le]; constructor <;> linarith [hrhs_ge e₀, hrhs_le e₀]
    have hsum_le : ∑ d ∈ Finset.univ.erase e₀, A e₀ d * |z d| ≤ 4 * |z e₀| := by
      have h1 : ∑ d ∈ Finset.univ.erase e₀, A e₀ d * |z d| ≤
          ∑ d ∈ Finset.univ.erase e₀, A e₀ d * |z e₀| :=
        Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hmax d (Finset.mem_univ d)) (hA_nn e₀ d)
      have h2 : ∑ d ∈ Finset.univ.erase e₀, A e₀ d * |z e₀| =
          (∑ d ∈ Finset.univ.erase e₀, A e₀ d) * |z e₀| := (Finset.sum_mul _ _ _).symm
      have h3 : (∑ d ∈ Finset.univ.erase e₀, A e₀ d) * |z e₀| ≤ 4 * |z e₀| :=
        mul_le_mul_of_nonneg_right (hoff_A e₀) (abs_nonneg _)
      linarith
    have hdiag0 := hdiag e₀
    have hmul : ((n : ℚ) - 7) * |z e₀| ≤ (n : ℚ) := by nlinarith [abs_nonneg (z e₀)]
    rw [le_div_iff₀ (by linarith)]; linarith
  -- Nonnegativity: z e ≥ 0 for every e
  have hz_nn : ∀ e : Fin m, 0 ≤ z e := by
    intro e
    have hrow : A e e * z e = rhs e - ∑ d ∈ Finset.univ.erase e, A e d * z d := by
      have h0 := hsol e; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)] at h0; linarith
    have hsum_le : ∑ d ∈ Finset.univ.erase e, A e d * z d ≤ 4 * ((n : ℚ) / ((n : ℚ) - 7)) := by
      calc ∑ d ∈ Finset.univ.erase e, A e d * z d
          ≤ ∑ d ∈ Finset.univ.erase e, A e d * |z d| :=
            Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hA_nn e d)
        _ ≤ ∑ d ∈ Finset.univ.erase e, A e d * |z e₀| :=
            Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hmax d (Finset.mem_univ d)) (hA_nn e d)
        _ = (∑ d ∈ Finset.univ.erase e, A e d) * |z e₀| := (Finset.sum_mul _ _ _).symm
        _ ≤ 4 * |z e₀| := mul_le_mul_of_nonneg_right (hoff_A e) (abs_nonneg _)
        _ ≤ 4 * ((n : ℚ) / ((n : ℚ) - 7)) := by linarith
    have hnum_pos : (0 : ℚ) < ((n : ℚ) - 3) - 4 * ((n : ℚ) / ((n : ℚ) - 7)) := by
      have hrew : ((n : ℚ) - 3) - 4 * ((n : ℚ) / ((n : ℚ) - 7)) =
          ((n : ℚ) * (n : ℚ) - 14 * (n : ℚ) + 21) / ((n : ℚ) - 7) := by
        have : ((n : ℚ) - 7) ≠ 0 := by linarith
        field_simp; ring
      rw [hrew]
      exact div_pos (by nlinarith) (by linarith)
    have hprod_pos : 0 < A e e * z e := by linarith [hrhs_ge e]
    have hA_pos : 0 < A e e := by linarith [hdiag e]
    nlinarith
  exact ⟨z, hz_nn, hsol⟩

set_option maxHeartbeats 1600000 in
/-- Exact rational solution verification for $5 \le n \le 12$. -/
private theorem exists_z_sol_5_to_12 {n : ℕ} (hn5 : 5 ≤ n) (hn12 : n ≤ 12) :
    ∃ z : Fin (n - 2) → ℚ, (∀ d, 0 ≤ z d) ∧
      ∀ e : Fin (n - 2),
        ∑ d : Fin (n - 2), (PJ_entry n d e : ℚ) * z d =
          (n : ℚ) - (2 * (n : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) - 2))) *
            ∑ d : Fin (n - 2), (PI_entry n d e : ℚ) := by
  have hcases : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨![0, 25/18, 10/9], fun d => by fin_cases d <;> norm_num, fun e => by
      fin_cases e <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, PJ_entry, PI_entry] <;> norm_num⟩
  · refine ⟨![29/28, 11/7, 1/7, 19/28], fun d => by fin_cases d <;> norm_num, fun e => by
      fin_cases e <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, PJ_entry, PI_entry] <;> norm_num⟩
  · refine ⟨![77/95, 259/456, 91/76, 1967/2280, 427/456], fun d => by fin_cases d <;> norm_num, fun e => by
      fin_cases e <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, PJ_entry, PI_entry] <;> norm_num⟩
  · refine ⟨![131/243, 88/81, 77/81, 88/81, 154/243, 28/27], fun d => by fin_cases d <;> norm_num, fun e => by
      fin_cases e <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, PJ_entry, PI_entry] <;> norm_num⟩
  · refine ⟨![12213/14000, 9/10, 711/1000, 2187/2000, 9/10, 6273/7000, 927/1000], fun d => by fin_cases d <;> norm_num, fun e => by
      fin_cases e <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, PJ_entry, PI_entry] <;> norm_num⟩
  · refine ⟨![86819/112112, 555/616, 21473/28028, 185/154, 5503/7007, 185/176, 43203/56056, 45/44], fun d => by fin_cases d <;> norm_num, fun e => by
      fin_cases e <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, PJ_entry, PI_entry] <;> norm_num⟩
  · refine ⟨![33852709/37567968, 38741065/42263964, 11500753/12522656, 3647105/4695996,
              39698659/37567968, 4305565/4695996, 309870781/338111712, 4296545/4695996,
              4377725/4695996], fun d => by fin_cases d <;> norm_num, fun e => by
      fin_cases e <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, PJ_entry, PI_entry] <;> norm_num⟩
  · refine ⟨![4018/4875, 336/325, 3619/4875, 336/325, 856/975, 336/325, 4112/4875, 336/325,
              99/125, 66/65], fun d => by fin_cases d <;> norm_num, fun e => by
      fin_cases e <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, PJ_entry, PI_entry] <;> norm_num⟩

/-- **Paper Theorem `thm:c2n`**: For every $n \ge 4$ and every Hamiltonian cycle (connected
$2$-factor) $C$ of $K_{n,n}$, the exact fractional total chromatic number of $K_{n,n} - C$ is
$\chi_f''(K_{n,n} - C) = n^2 / (n + 1)$, and $K_{n,n} - C$ is of Type 2 ($\chi'' = n$,
hence $\lceil \chi_f'' \rceil = n = \chi''$). -/
theorem paper_c2n {n : ℕ} (hn : 4 ≤ n) (C : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel C.Adj]
    (hF : IsBipartiteTwoFactor C) (hconn : C.Connected) :
    FracTotalEq (knnMinus C) ((n : ℚ) ^ 2 / ((n : ℚ) + 1)) ∧
    ChiTotalEq (knnMinus C) n ∧
    IsType2 (knnMinus C) := by
  obtain ⟨e⟩ := connected_twoFactor_iso_hamCycleKnn (by omega) C hF hconn
  have htwo := paper_twofactor (by omega : 3 ≤ n) (HamCycleKnn n)
    (hamCycleKnn_isTwoFactor (by omega)) (hamCycleKnn_isC4Free (by omega))
  have hfrac_canon : FracTotalEq (KnnMinusHam n) ((n : ℚ) ^ 2 / ((n : ℚ) + 1)) := by
    by_cases h4 : n = 4
    · subst h4; exact knnMinusHam_four_frac
    · by_cases h12 : n ≤ 12
      · obtain ⟨z, hz_nn, hsol⟩ := exists_z_sol_5_to_12 (by omega) h12
        exact knnMinusHam_frac_of_z_sol (by omega) z hz_nn hsol
      · obtain ⟨z, hz_nn, hsol⟩ := exists_z_sol_ge_13 (n := n) (by omega)
        exact knnMinusHam_frac_of_z_sol (by omega) z hz_nn hsol
  exact ⟨(fracTotalEq_iff_of_iso e).mpr hfrac_canon,
         (chiTotalEq_iff_of_iso e).mpr htwo.2.2.2.1,
         (isType2_iff_of_iso e).mpr htwo.2.2.1⟩

end HamCycle

/-! ## Section 4: Proposition `prop:c4split` ($K_{n,n} - (C_4 \sqcup C_{2n-4})$) -/

section C4Split

theorem C4SplitFactor_symm (n : ℕ) :
    Std.Symm (fun x y : Fin n ⊕ Fin n =>
      Sum.casesOn x
        (fun i => Sum.casesOn y (fun _ => False) (fun j =>
          (i.val < 2 ∧ j.val < 2) ∨
          (2 ≤ i.val ∧ 2 ≤ j.val ∧ (j.val - 2 = i.val - 2 ∨ j.val - 2 = (i.val - 2 + 1) % (n - 2)))))
        (fun j => Sum.casesOn y (fun i =>
          (i.val < 2 ∧ j.val < 2) ∨
          (2 ≤ i.val ∧ 2 ≤ j.val ∧ (j.val - 2 = i.val - 2 ∨ j.val - 2 = (i.val - 2 + 1) % (n - 2))))
          (fun _ => False))) :=
  ⟨by intro x y h; cases x <;> cases y <;> exact h⟩

theorem C4SplitFactor_loopless (n : ℕ) :
    Std.Irrefl (fun x y : Fin n ⊕ Fin n =>
      Sum.casesOn x
        (fun i => Sum.casesOn y (fun _ => False) (fun j =>
          (i.val < 2 ∧ j.val < 2) ∨
          (2 ≤ i.val ∧ 2 ≤ j.val ∧ (j.val - 2 = i.val - 2 ∨ j.val - 2 = (i.val - 2 + 1) % (n - 2)))))
        (fun j => Sum.casesOn y (fun i =>
          (i.val < 2 ∧ j.val < 2) ∨
          (2 ≤ i.val ∧ 2 ≤ j.val ∧ (j.val - 2 = i.val - 2 ∨ j.val - 2 = (i.val - 2 + 1) % (n - 2))))
          (fun _ => False))) :=
  ⟨fun x h => by cases x <;> exact h⟩

/-- Canonical $2$-factor $C_4 \sqcup C_{2n-4}$ of $K_{n,n}$ ($n \ge 4$):
the $4$-cycle on $\{u_0, u_1, v_0, v_1\}$ together with the $(2n - 4)$-cycle on the remaining
$n - 2$ vertices of each side via $u_{2+a} v_{2+a}$ and $u_{2+a} v_{2+((a+1) \bmod (n-2))}$. -/
def C4SplitFactor (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y :=
    Sum.casesOn x
      (fun i => Sum.casesOn y (fun _ => False) (fun j =>
        (i.val < 2 ∧ j.val < 2) ∨
        (2 ≤ i.val ∧ 2 ≤ j.val ∧ (j.val - 2 = i.val - 2 ∨ j.val - 2 = (i.val - 2 + 1) % (n - 2)))))
      (fun j => Sum.casesOn y (fun i =>
        (i.val < 2 ∧ j.val < 2) ∨
        (2 ≤ i.val ∧ 2 ≤ j.val ∧ (j.val - 2 = i.val - 2 ∨ j.val - 2 = (i.val - 2 + 1) % (n - 2))))
        (fun _ => False))
  symm := C4SplitFactor_symm n
  loopless := C4SplitFactor_loopless n

instance instDecidableRelC4SplitFactor (n : ℕ) : DecidableRel (C4SplitFactor n).Adj :=
  fun x y =>
    Sum.casesOn x
      (fun i => Sum.casesOn y (fun _ => inferInstanceAs (Decidable False)) (fun j => inferInstanceAs (Decidable
        ((i.val < 2 ∧ j.val < 2) ∨
         (2 ≤ i.val ∧ 2 ≤ j.val ∧ (j.val - 2 = i.val - 2 ∨ j.val - 2 = (i.val - 2 + 1) % (n - 2)))))))
      (fun j => Sum.casesOn y (fun i => inferInstanceAs (Decidable
        ((i.val < 2 ∧ j.val < 2) ∨
         (2 ≤ i.val ∧ 2 ≤ j.val ∧ (j.val - 2 = i.val - 2 ∨ j.val - 2 = (i.val - 2 + 1) % (n - 2))))))
        (fun _ => inferInstanceAs (Decidable False)))

abbrev KnnMinusC4Split (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) := knnMinus (C4SplitFactor n)

theorem c4SplitFactor_isTwoFactor {n : ℕ} (hn : 4 ≤ n) :
    IsBipartiteTwoFactor (C4SplitFactor n) := by
  refine ⟨fun x y h => by cases x <;> cases y <;> simp [C4SplitFactor, CompleteBipartite] at h ⊢, fun v => ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | inl i =>
    by_cases hi2 : i.val < 2
    · let j0 : Fin n := ⟨0, by omega⟩
      let j1 : Fin n := ⟨1, by omega⟩
      have hne : (Sum.inr j0 : Fin n ⊕ Fin n) ≠ Sum.inr j1 := by
        intro h; have := congrArg Fin.val (Sum.inr.inj h); simp [j0, j1] at this
      have hset : (C4SplitFactor n).neighborFinset (Sum.inl i) = {Sum.inr j0, Sum.inr j1} := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        cases y with
        | inl _ => simp [C4SplitFactor]
        | inr j =>
          simp only [C4SplitFactor, Sum.inr.injEq, Fin.ext_iff, j0, j1]
          constructor
          · rintro (⟨_, hj⟩ | ⟨hge, _⟩) <;> omega
          · rintro (h | h) <;> left <;> omega
      rw [hset, Finset.card_pair hne]
    · let m := n - 2
      let a := i.val - 2
      have ha : a < m := by have := i.isLt; omega
      let j0 : Fin n := i
      let j1 : Fin n := ⟨2 + (a + 1) % m, by have := Nat.mod_lt (a + 1) (by omega : 0 < m); omega⟩
      have hne : (Sum.inr j0 : Fin n ⊕ Fin n) ≠ Sum.inr j1 := by
        intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [j0, j1] at hv
        exact nat_succ_mod_ne_self (by omega : 2 ≤ m) ha (by omega)
      have hset : (C4SplitFactor n).neighborFinset (Sum.inl i) = {Sum.inr j0, Sum.inr j1} := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        cases y with
        | inl _ => simp [C4SplitFactor]
        | inr j =>
          simp only [C4SplitFactor, Sum.inr.injEq, Fin.ext_iff, j0, j1, a, m]
          constructor
          · rintro (⟨h1, _⟩ | ⟨_, hj2, h | h⟩) <;> [omega; left; right] <;> omega
          · rintro (h | h) <;> right <;> refine ⟨by omega, by omega, ?_⟩
            · left; omega
            · right; omega
      rw [hset, Finset.card_pair hne]
  | inr j =>
    by_cases hj2 : j.val < 2
    · let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hne : (Sum.inl i0 : Fin n ⊕ Fin n) ≠ Sum.inl i1 := by
        intro h; have := congrArg Fin.val (Sum.inl.inj h); simp [i0, i1] at this
      have hset : (C4SplitFactor n).neighborFinset (Sum.inr j) = {Sum.inl i0, Sum.inl i1} := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        cases y with
        | inr _ => simp [C4SplitFactor]
        | inl i =>
          simp only [C4SplitFactor, Sum.inl.injEq, Fin.ext_iff, i0, i1]
          constructor
          · rintro (⟨hi, _⟩ | ⟨_, hge, _⟩) <;> omega
          · rintro (h | h) <;> left <;> omega
      rw [hset, Finset.card_pair hne]
    · let m := n - 2
      let b := j.val - 2
      have hb : b < m := by have := j.isLt; omega
      let i0 : Fin n := j
      let i1 : Fin n := ⟨2 + (b + m - 1) % m, by have := Nat.mod_lt (b + m - 1) (by omega : 0 < m); omega⟩
      have hprev_succ : ∀ x < m, (x + 1) % m = b ↔ x = (b + m - 1) % m := by
        intro x hx
        by_cases hb0 : b = 0
        · rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
          constructor
          · intro h
            by_cases hlast : x + 1 = m
            · omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          · rintro rfl; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
        · have hrew : (b + m - 1) % m = b - 1 := by
            rw [show b + m - 1 = (b - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hrew]
          constructor
          · intro h
            by_cases hlast : x + 1 = m
            · rw [hlast, Nat.mod_self] at h; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          · rintro rfl; rw [show b - 1 + 1 = b by omega, Nat.mod_eq_of_lt hb]
      have hne : (Sum.inl i0 : Fin n ⊕ Fin n) ≠ Sum.inl i1 := by
        intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp [i0, i1] at hv
        have := (hprev_succ b hb).mpr (by omega)
        exact nat_succ_mod_ne_self (by omega : 2 ≤ m) hb this
      have hset : (C4SplitFactor n).neighborFinset (Sum.inr j) = {Sum.inl i0, Sum.inl i1} := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        cases y with
        | inr _ => simp [C4SplitFactor]
        | inl i =>
          simp only [C4SplitFactor, Sum.inl.injEq, Fin.ext_iff, i0, i1]
          constructor
          · rintro (⟨_, h1⟩ | ⟨hi2, _, h | h⟩)
            · omega
            · left; omega
            · right
              have hx : i.val - 2 = (b + m - 1) % m := (hprev_succ (i.val - 2) (by have := i.isLt; omega)).mp h.symm
              omega
          · rintro (h | h)
            · right; refine ⟨by omega, by omega, Or.inl (by omega)⟩
            · right; refine ⟨by omega, by omega, Or.inr ?_⟩
              have hx : i.val - 2 = (b + m - 1) % m := by omega
              exact ((hprev_succ (i.val - 2) (by have := i.isLt; omega)).mpr hx).symm
      rw [hset, Finset.card_pair hne]

/-- At $n = 4$, $K_{4,4} - (C_4 \sqcup C_4)$ is Type 2 (it is $C_4 \sqcup C_4$, $\Delta = 2$,
$\chi'' = 4$). -/
private theorem c4Split_four_isType2 : IsType2 (KnnMinusC4Split 4) := by
  have hreg := knnMinus_isRegular (by omega : 2 ≤ 4) (C4SplitFactor 4) (c4SplitFactor_isTwoFactor (by omega))
  have hΔ : (KnnMinusC4Split 4).maxDegree = 2 := hreg.maxDegree_eq
  rw [IsType2, hΔ]
  constructor
  · rintro ⟨f, hf⟩
    -- Restrict f to the C_4 = K_{2,2} component on {inl 0, inl 1, inr 2, inr 3}
    let e : CompleteBipartite 2 →g KnnMinusC4Split 4 := {
      toFun := fun x => match x with
        | Sum.inl a => Sum.inl ⟨a.val, by omega⟩
        | Sum.inr b => Sum.inr ⟨b.val + 2, by omega⟩
      map_rel' := by
        intro x y h
        cases x <;> cases y <;> simp [CompleteBipartite, KnnMinusC4Split, knnMinus, C4SplitFactor] at h ⊢ <;> omega }
    -- Actually even simpler: 4 vertices + 4 edges = 8 elements in 3 colors, max independent set in C_4 is 2? Wait: α_T(C_4) = 2!
    -- Wait: let's just prove no 3-total coloring of the 8-element C_4 directly by pigeonhole on color classes!
    let e02 : (KnnMinusC4Split 4).edgeSet := ⟨s(Sum.inl 0, Sum.inr 2), by decide⟩
    let e03 : (KnnMinusC4Split 4).edgeSet := ⟨s(Sum.inl 0, Sum.inr 3), by decide⟩
    let e12 : (KnnMinusC4Split 4).edgeSet := ⟨s(Sum.inl 1, Sum.inr 2), by decide⟩
    let e13 : (KnnMinusC4Split 4).edgeSet := ⟨s(Sum.inl 1, Sum.inr 3), by decide⟩
    have h02 : f (Sum.inl (Sum.inl 0)) ≠ f (Sum.inr e02) := hf _ _ (by decide)
    have h03 : f (Sum.inl (Sum.inl 0)) ≠ f (Sum.inr e03) := hf _ _ (by decide)
    have h23_0 : f (Sum.inr e02) ≠ f (Sum.inr e03) := hf _ _ (by decide)
    have h12 : f (Sum.inl (Sum.inl 1)) ≠ f (Sum.inr e12) := hf _ _ (by decide)
    have h13 : f (Sum.inl (Sum.inl 1)) ≠ f (Sum.inr e13) := hf _ _ (by decide)
    have h23_1 : f (Sum.inr e12) ≠ f (Sum.inr e13) := hf _ _ (by decide)
    have h2_0 : f (Sum.inl (Sum.inr 2)) ≠ f (Sum.inr e02) := hf _ _ (by decide)
    have h2_1 : f (Sum.inl (Sum.inr 2)) ≠ f (Sum.inr e12) := hf _ _ (by decide)
    have h01_2 : f (Sum.inr e02) ≠ f (Sum.inr e12) := hf _ _ (by decide)
    have h3_0 : f (Sum.inl (Sum.inr 3)) ≠ f (Sum.inr e03) := hf _ _ (by decide)
    have h3_1 : f (Sum.inl (Sum.inr 3)) ≠ f (Sum.inr e13) := hf _ _ (by decide)
    have h01_3 : f (Sum.inr e03) ≠ f (Sum.inr e13) := hf _ _ (by decide)
    have hu0v2 : f (Sum.inl (Sum.inl 0)) ≠ f (Sum.inl (Sum.inr 2)) := hf _ _ (by decide)
    have hu0v3 : f (Sum.inl (Sum.inl 0)) ≠ f (Sum.inl (Sum.inr 3)) := hf _ _ (by decide)
    have hu1v2 : f (Sum.inl (Sum.inl 1)) ≠ f (Sum.inl (Sum.inr 2)) := hf _ _ (by decide)
    have hu1v3 : f (Sum.inl (Sum.inl 1)) ≠ f (Sum.inl (Sum.inr 3)) := hf _ _ (by decide)
    -- Every variable is in Fin 3: exhaust the 8 Fin 3 values via omega!
    have hfin : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
      intro a b c hab hac hbc x
      have := a.isLt; have := b.isLt; have := c.isLt; have := x.isLt
      have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
      have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
      by_cases hx1 : x.val = a.val; · left; exact Fin.ext hx1
      by_cases hx2 : x.val = b.val; · right; left; exact Fin.ext hx2
      right; right; exact Fin.ext (by omega)
    rcases hfin _ _ _ h02 h03 h23_0 (f (Sum.inl (Sum.inr 2))) with h | h | h
    · exact hu0v2 h.symm
    · exact h2_0 h
    · -- f(v2) = f(e03); now f(e12) ≠ f(e02), f(v2) = f(e03), so f(e12) = f(u0)
      rcases hfin _ _ _ h02 h03 h23_0 (f (Sum.inr e12)) with h' | h' | h'
      · -- f(e12) = f(u0); f(u1) ≠ f(e12)=f(u0), f(u1) ≠ f(v2)=f(e03) => f(u1) = f(e02)
        rcases hfin _ _ _ h02 h03 h23_0 (f (Sum.inl (Sum.inl 1))) with hu1 | hu1 | hu1
        · exact h12 (hu1.trans h'.symm)
        · -- f(u1) = f(e02); f(e13) ≠ f(u1)=f(e02), f(e13) ≠ f(e12)=f(u0), f(e13) ≠ f(e03) -> impossible!
          rcases hfin _ _ _ h02 h03 h23_0 (f (Sum.inr e13)) with he | he | he
          · exact h23_1 (h'.trans he.symm)
          · exact h13 (hu1.trans he.symm)
          · exact h01_3 he.symm
        · exact hu1v2 (hu1.trans h.symm)
      · exact h01_2 h'.symm
      · exact h2_1 (h.trans h'.symm)
  · obtain ⟨ce, hce⟩ := bipartite_edge_coloring (knnMinus_coloring_two (C4SplitFactor 4))
      (fun v => le_of_eq (hreg v))
    refine ⟨fun x => match x with
      | Sum.inl (Sum.inl _) => ⟨2, by omega⟩
      | Sum.inl (Sum.inr _) => ⟨3, by omega⟩
      | Sum.inr e => ⟨(ce e).val, by have := (ce e).isLt; omega⟩, ?_⟩
    intro x y hadj
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        rcases knnMinus_isBipartiteParts (C4SplitFactor 4) u v hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          (cases u <;> cases v <;> simp at hu hv ⊢)
      | inr e => cases u <;> (intro h; dsimp only at h; have hv := congrArg (Fin.val : Fin 4 → ℕ) h; dsimp only at hv; have := (ce e).isLt; omega)
    | inr e₁ =>
      cases y with
      | inl v => cases v <;> (intro h; dsimp only at h; have hv := congrArg (Fin.val : Fin 4 → ℕ) h; dsimp only at hv; have := (ce e₁).isLt; omega)
      | inr e₂ =>
        obtain ⟨hne, v, hv1, hv2⟩ := hadj
        intro h; dsimp only at h
        have hv : (ce e₁).val = (ce e₂).val := congrArg (Fin.val : Fin 4 → ℕ) h
        exact hce e₁ e₂ hne ⟨v, hv1, hv2⟩ (Fin.ext hv)

/-- At $n = 6$, $K_{6,6} - (C_4 \sqcup C_8)$ is Type 1 ($\chi'' = 5$, explicit witness). -/
private theorem c4Split_six_isType1 : IsType1 (KnnMinusC4Split 6) := by
  have hreg := knnMinus_isRegular (by omega : 2 ≤ 6) (C4SplitFactor 6) (c4SplitFactor_isTwoFactor (by omega))
  rw [IsType1, hreg.maxDegree_eq]
  let vcol : Fin 6 ⊕ Fin 6 → Fin 5 := fun x => match x with
    | Sum.inl 0 => 0 | Sum.inl 1 => 0 | Sum.inl 2 => 1 | Sum.inl 3 => 2 | Sum.inl 4 => 3 | Sum.inl 5 => 4
    | Sum.inr 0 => 0 | Sum.inr 1 => 0 | Sum.inr 2 => 1 | Sum.inr 3 => 2 | Sum.inr 4 => 3 | Sum.inr 5 => 4
  let ecolPair : Fin 6 → Fin 6 → Fin 5 := fun a b => match a.val, b.val with
    | 0, 2 => 2 | 0, 3 => 1 | 0, 4 => 4 | 0, 5 => 3
    | 1, 2 => 3 | 1, 3 => 4 | 1, 4 => 1 | 1, 5 => 2
    | 2, 0 => 3 | 2, 1 => 4 | 2, 4 => 2 | 2, 5 => 0
    | 3, 0 => 4 | 3, 1 => 3 | 3, 2 => 0 | 3, 5 => 1
    | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 4 | 4, 3 => 0
    | 5, 0 => 2 | 5, 1 => 1 | 5, 3 => 3 | 5, 4 => 0
    | _, _ => 0
  let ecolSym : Fin 6 ⊕ Fin 6 → Fin 6 ⊕ Fin 6 → Fin 5 := fun x y => match x, y with
    | Sum.inl a, Sum.inr b => ecolPair a b
    | Sum.inr b, Sum.inl a => ecolPair a b
    | _, _ => 0
  have hsym : ∀ x y, ecolSym x y = ecolSym y x := fun x y => by cases x <;> cases y <;> rfl
  let f : TotalElem (KnnMinusC4Split 6) → Fin 5 := fun x => match x with
    | Sum.inl v => vcol v
    | Sum.inr e => Sym2.lift ⟨ecolSym, hsym⟩ e.1
  have hvv : ∀ u v : Fin 6 ⊕ Fin 6, (KnnMinusC4Split 6).Adj u v → vcol u ≠ vcol v := by decide
  have hve : ∀ u v : Fin 6 ⊕ Fin 6, (KnnMinusC4Split 6).Adj u v → vcol u ≠ ecolSym u v := by decide
  have hee : ∀ w u v : Fin 6 ⊕ Fin 6, (KnnMinusC4Split 6).Adj w u → (KnnMinusC4Split 6).Adj w v →
      u ≠ v → ecolSym w u ≠ ecolSym w v := by decide
  refine ⟨f, fun x y hadj => ?_⟩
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
        · change vcol u ≠ ecolSym a b; rw [h, hsym a b]; exact hve b a hes.symm
  | inr e₁ =>
    cases y with
    | inl u =>
      rcases e₁ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hadj with h | h
        · rw [h]; exact (hve a b hes).symm
        · change ecolSym a b ≠ vcol u; rw [h, hsym a b]; exact (hve b a hes.symm).symm
    | inr e₂ =>
      rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
      induction es₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction es₂ using Sym2.ind with
        | _ a₂ b₂ =>
          obtain ⟨hne, w, hw1, hw2⟩ := hadj
          have hne_s : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
          change ecolSym a₁ b₁ ≠ ecolSym a₂ b₂
          rcases Sym2.mem_iff.mp hw1 with h1 | h1 <;> rcases Sym2.mem_iff.mp hw2 with h2 | h2
          · subst h1; subst h2
            exact hee w b₁ b₂ hes₁ hes₂ (fun h => hne_s (by rw [h]))
          · subst h1; subst h2
            rw [hsym a₂ w]; exact hee w b₁ a₂ hes₁ hes₂.symm (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · subst h1; subst h2
            rw [hsym a₁ w]; exact hee w a₁ b₂ hes₁.symm hes₂ (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · subst h1; subst h2
            rw [hsym a₁ w, hsym a₂ w]; exact hee w a₁ a₂ hes₁.symm hes₂.symm (fun h => hne_s (by rw [h]))

/-- For every odd $n \ge 5$, $K_{n,n} - (C_4 \sqcup C_{2n-4})$ is Type 1 ($\chi'' = n - 1$,
explicit Latin-square prolongation). -/
private theorem c4Split_odd_isType1 {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    IsType1 (KnnMinusC4Split n) := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hreg := knnMinus_isRegular (by omega : 2 ≤ n) (C4SplitFactor n) (c4SplitFactor_isTwoFactor (by omega))
  rw [IsType1, hreg.maxDegree_eq, show n - 2 + 1 = n - 1 by omega]
  let m := n - 2
  let q := (m + 1) / 2
  have hm_odd : m % 2 = 1 := by omega
  have h2q : 2 * q = m + 1 := by omega
  have hm_ge3 : 3 ≤ m := by omega
  let L : ℕ → ℕ → ℕ := fun a b => 1 + (q * (a + b)) % m
  have hL_lt : ∀ a b, L a b < n - 1 := fun a b => by
    dsimp [L]; have := Nat.mod_lt (q * (a + b)) (by omega : 0 < m); omega
  have hL_pos : ∀ a b, 1 ≤ L a b := fun a b => by dsimp [L]; omega
  have hL_mod_eq : ∀ a b, (2 * (q * (a + b))) % m = (a + b) % m := fun a b => by
    rw [← mul_assoc, h2q, show (m + 1) * (a + b) = (a + b) + m * (a + b) by ring,
        Nat.add_mul_mod_self_left]
  have hL_diag : ∀ a, a < m → L a a = a + 1 := fun a ha => by
    dsimp [L]
    have h1 : q * (a + a) = (2 * q) * a := by ring
    rw [h1, h2q, show (m + 1) * a = a + m * a by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha]; omega
  have hL_row_inj : ∀ a b₁ b₂, b₁ < m → b₂ < m → L a b₁ = L a b₂ → b₁ = b₂ := by
    intro a b₁ b₂ hb1 hb2 heq
    dsimp [L] at heq
    have hmod : (q * (a + b₁)) % m = (q * (a + b₂)) % m := by omega
    have h2m : (2 * (q * (a + b₁))) % m = (2 * (q * (a + b₂))) % m := by
      rw [Nat.mul_mod 2, hmod, ← Nat.mul_mod 2]
    rw [hL_mod_eq, hL_mod_eq] at h2m
    exact nat_mod_add_cancel_left hb1 hb2 h2m
  have hL_col_inj : ∀ a₁ a₂ b, a₁ < m → a₂ < m → L a₁ b = L a₂ b → a₁ = a₂ := by
    intro a₁ a₂ b ha1 ha2 heq
    have : L b a₁ = L b a₂ := by simpa [L, add_comm] using heq
    exact hL_row_inj b a₁ a₂ ha1 ha2 this
  have hL_adj_inj : ∀ x₁ x₂ c, x₁ < m → x₂ < m → L (x₁ + c) x₁ = L (x₂ + c) x₂ → x₁ = x₂ := by
    intro x₁ x₂ c hx1 hx2 heq
    dsimp [L] at heq
    have hmod : (q * (x₁ + c + x₁)) % m = (q * (x₂ + c + x₂)) % m := by omega
    have h2m : (2 * (q * (x₁ + c + x₁))) % m = (2 * (q * (x₂ + c + x₂))) % m := by
      rw [Nat.mul_mod 2, hmod, ← Nat.mul_mod 2]
    rw [hL_mod_eq, hL_mod_eq] at h2m
    have hrew1 : x₁ + c + x₁ = c + 2 * x₁ := by ring
    have hrew2 : x₂ + c + x₂ = c + 2 * x₂ := by ring
    rw [hrew1, hrew2] at h2m
    have h2eq : (2 * x₁) % m = (2 * x₂) % m := by
      have h1 : (c + (2 * x₁) % m) % m = (c + (2 * x₂) % m) % m := by
        calc (c + (2 * x₁) % m) % m = (c + 2 * x₁) % m := by rw [Nat.add_mod c, Nat.mod_mod, ← Nat.add_mod]
          _ = (c + 2 * x₂) % m := h2m
          _ = (c + (2 * x₂) % m) % m := Eq.symm (by rw [Nat.add_mod c, Nat.mod_mod, ← Nat.add_mod])
      exact nat_mod_add_cancel_left (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
    exact nat_two_mul_mod_odd_inj hm_odd hx1 hx2 h2eq
  -- Color functions
  let vcol : Fin n ⊕ Fin n → Fin (n - 1) := fun x => match x with
    | Sum.inl i => if i.val < 2 then ⟨0, by omega⟩ else ⟨i.val - 1, by have := i.isLt; omega⟩
    | Sum.inr j => if j.val < 2 then ⟨0, by omega⟩ else ⟨j.val - 1, by have := j.isLt; omega⟩
  let ecolPair : Fin n → Fin n → Fin (n - 1) := fun i j =>
    if i.val = 0 then ⟨L (j.val - 2 + m - 1) (j.val - 2), hL_lt _ _⟩
    else if i.val = 1 then ⟨L (j.val - 2 + 1) (j.val - 2), hL_lt _ _⟩
    else if j.val = 0 then ⟨L (i.val - 2) (i.val - 2 + 1), hL_lt _ _⟩
    else if j.val = 1 then ⟨L (i.val - 2) (i.val - 2 + m - 1), hL_lt _ _⟩
    else if (j.val - 2 + 1) % m = i.val - 2 then ⟨0, by omega⟩
    else ⟨L (i.val - 2) (j.val - 2), hL_lt _ _⟩
  let ecolSym : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin (n - 1) := fun x y => match x, y with
    | Sum.inl i, Sum.inr j => ecolPair i j
    | Sum.inr j, Sum.inl i => ecolPair i j
    | _, _ => ⟨0, by omega⟩
  have hsym : ∀ x y, ecolSym x y = ecolSym y x := fun x y => by cases x <;> cases y <;> rfl
  -- Helper: L depends on its arguments only mod m
  have hL_mod : ∀ a₁ a₂ b₁ b₂, a₁ % m = a₂ % m → b₁ % m = b₂ % m → L a₁ b₁ = L a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb; dsimp [L]; congr 1
    rw [Nat.mul_mod q, Nat.add_mod a₁, ha, hb, ← Nat.add_mod a₂, ← Nat.mul_mod q]
  -- Helper: adjacent pair in KnnMinusC4Split
  have hadj_LR : ∀ i j : Fin n, (KnnMinusC4Split n).Adj (Sum.inl i) (Sum.inr j) →
      (i.val < 2 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val < 2) ∨
      (2 ≤ i.val ∧ 2 ≤ j.val ∧ j.val - 2 ≠ i.val - 2 ∧ j.val - 2 ≠ (i.val - 2 + 1) % m) := by
    intro i j ⟨_, hnot⟩; dsimp [C4SplitFactor] at hnot; push Not at hnot
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
    · have := hnot.1 hi; omega
    · left; exact ⟨hi, by omega⟩
    · right; left; exact ⟨by omega, hj⟩
    · right; right; exact ⟨by omega, by omega, (hnot.2 (by omega) (by omega)).1, (hnot.2 (by omega) (by omega)).2⟩
  -- For 2 ≤ i, map neighbor j to its "effective column b_eff < m" for row a = i - 2
  have hrow_map : ∀ i j : Fin n, 2 ≤ i.val → (KnnMinusC4Split n).Adj (Sum.inl i) (Sum.inr j) →
      (ecolPair i j).val = 0 ∧ (j.val - 2 + 1) % m = i.val - 2 ∧ 2 ≤ j.val ∨
      (∃ b < m, b ≠ i.val - 2 ∧ (ecolPair i j).val = L (i.val - 2) b ∧
        ((j.val = 0 ∧ b = (i.val - 2 + 1) % m) ∨
         (j.val = 1 ∧ b = (i.val - 2 + m - 1) % m) ∨
         (2 ≤ j.val ∧ b = j.val - 2 ∧ (j.val - 2 + 1) % m ≠ i.val - 2))) := by
    intro i j hi hadj
    have hiLt := i.isLt; have hjLt := j.isLt
    have hi0 : i.val ≠ 0 := by omega
    have hi1 : i.val ≠ 1 := by omega
    rcases hadj_LR i j hadj with ⟨h, _⟩ | ⟨_, hj2⟩ | ⟨_, hj2, hne0, hne1⟩
    · omega
    · by_cases hj0 : j.val = 0
      · right; refine ⟨(i.val - 2 + 1) % m, Nat.mod_lt _ (by omega),
          nat_succ_mod_ne_self (m := m) (a := i.val - 2) (by omega) (by omega), ?_, Or.inl ⟨hj0, rfl⟩⟩
        dsimp [ecolPair]; simp only [hi0, hi1, hj0, ↓reduceIte]
        exact hL_mod _ _ _ _ rfl (Nat.mod_mod _ _).symm
      · have hj1 : j.val = 1 := by omega
        right; refine ⟨(i.val - 2 + m - 1) % m, Nat.mod_lt _ (by omega), ?_, ?_, Or.inr (Or.inl ⟨hj1, rfl⟩)⟩
        · intro heq
          have h1 : (i.val - 2 + m - 1) % m = (i.val - 2) % m := by rw [heq, Nat.mod_eq_of_lt (by omega)]
          by_cases ha0 : i.val - 2 = 0
          · rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h1; omega
          · rw [show i.val - 2 + m - 1 = (i.val - 2 - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
        · dsimp [ecolPair]; simp only [hi0, hi1, hj1, ↓reduceIte]
          exact hL_mod _ _ _ _ rfl (Nat.mod_mod _ _).symm
    · have hj0 : j.val ≠ 0 := by omega
      have hj1 : j.val ≠ 1 := by omega
      by_cases hprev : (j.val - 2 + 1) % m = i.val - 2
      · left; refine ⟨?_, hprev, hj2⟩
        dsimp [ecolPair]; simp only [hi0, hi1, hj0, hj1, hprev, ↓reduceIte]
      · right; refine ⟨j.val - 2, by omega, hne0, ?_, Or.inr (Or.inr ⟨hj2, rfl, hprev⟩)⟩
        dsimp [ecolPair]; simp only [hi0, hi1, hj0, hj1, hprev, ↓reduceIte]
  -- Symmetric column characterization for 2 ≤ j
  have hcol_map : ∀ i j : Fin n, 2 ≤ j.val → (KnnMinusC4Split n).Adj (Sum.inl i) (Sum.inr j) →
      (ecolPair i j).val = 0 ∧ (j.val - 2 + 1) % m = i.val - 2 ∧ 2 ≤ i.val ∨
      (∃ a < m, a ≠ j.val - 2 ∧ (ecolPair i j).val = L a (j.val - 2) ∧
        ((i.val = 0 ∧ a = (j.val - 2 + m - 1) % m) ∨
         (i.val = 1 ∧ a = (j.val - 2 + 1) % m) ∨
         (2 ≤ i.val ∧ a = i.val - 2 ∧ (j.val - 2 + 1) % m ≠ i.val - 2))) := by
    intro i j hj hadj
    have hiLt := i.isLt; have hjLt := j.isLt
    have hj0 : j.val ≠ 0 := by omega
    have hj1 : j.val ≠ 1 := by omega
    rcases hadj_LR i j hadj with ⟨hi2, _⟩ | ⟨_, h⟩ | ⟨hi2, _, hne0, hne1⟩
    · by_cases hi0 : i.val = 0
      · right; refine ⟨(j.val - 2 + m - 1) % m, Nat.mod_lt _ (by omega), ?_, ?_, Or.inl ⟨hi0, rfl⟩⟩
        · intro heq
          have h1 : (j.val - 2 + m - 1) % m = (j.val - 2) % m := by rw [heq, Nat.mod_eq_of_lt (by omega)]
          by_cases hb0 : j.val - 2 = 0
          · rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h1; omega
          · rw [show j.val - 2 + m - 1 = (j.val - 2 - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
        · dsimp [ecolPair]; simp only [hi0, ↓reduceIte]
          exact hL_mod _ _ _ _ (Nat.mod_mod _ _).symm rfl
      · have hi1 : i.val = 1 := by omega
        right; refine ⟨(j.val - 2 + 1) % m, Nat.mod_lt _ (by omega),
          nat_succ_mod_ne_self (m := m) (a := j.val - 2) (by omega) (by omega), ?_, Or.inr (Or.inl ⟨hi1, rfl⟩)⟩
        dsimp [ecolPair]; simp only [hi0, ↓reduceIte]; simp only [hi1, ↓reduceIte]
        exact hL_mod _ _ _ _ (Nat.mod_mod _ _).symm rfl
    · omega
    · have hi0 : i.val ≠ 0 := by omega
      have hi1 : i.val ≠ 1 := by omega
      by_cases hprev : (j.val - 2 + 1) % m = i.val - 2
      · left; refine ⟨?_, hprev, hi2⟩
        dsimp [ecolPair]; simp only [hi0, hi1, hj0, hj1, hprev, ↓reduceIte]
      · right; refine ⟨i.val - 2, by omega, hne0.symm, ?_, Or.inr (Or.inr ⟨hi2, rfl, hprev⟩)⟩
        dsimp [ecolPair]; simp only [hi0, hi1, hj0, hj1, hprev, ↓reduceIte]
  -- Check vertex-vertex, vertex-edge, edge-edge properness
  have hvv : ∀ u v : Fin n ⊕ Fin n, (KnnMinusC4Split n).Adj u v → vcol u ≠ vcol v := by
    intro u v hadj
    cases u with
    | inl i =>
      cases v with
      | inl _ => simp [KnnMinusC4Split, knnMinus, CompleteBipartite] at hadj
      | inr j =>
        rcases hadj_LR i j hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj, hne, _⟩
        · intro h; have hv := congrArg Fin.val h; dsimp [vcol] at hv
          simp only [hi, show ¬ (j.val < 2) by omega, ↓reduceIte] at hv; omega
        · intro h; have hv := congrArg Fin.val h; dsimp [vcol] at hv
          simp only [show ¬ (i.val < 2) by omega, hj, ↓reduceIte] at hv; omega
        · intro h; have hv := congrArg Fin.val h; dsimp [vcol] at hv
          simp only [show ¬ (i.val < 2) by omega, show ¬ (j.val < 2) by omega, ↓reduceIte] at hv; omega
    | inr j =>
      cases v with
      | inr _ => simp [KnnMinusC4Split, knnMinus, CompleteBipartite] at hadj
      | inl i =>
        have hadj' := hadj.symm
        rcases hadj_LR i j hadj' with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj, hne, _⟩
        · intro h; have hv := congrArg Fin.val h; dsimp [vcol] at hv
          simp only [hi, show ¬ (j.val < 2) by omega, ↓reduceIte] at hv; omega
        · intro h; have hv := congrArg Fin.val h; dsimp [vcol] at hv
          simp only [show ¬ (i.val < 2) by omega, hj, ↓reduceIte] at hv; omega
        · intro h; have hv := congrArg Fin.val h; dsimp [vcol] at hv
          simp only [show ¬ (i.val < 2) by omega, show ¬ (j.val < 2) by omega, ↓reduceIte] at hv; omega
  have hve : ∀ u v : Fin n ⊕ Fin n, (KnnMinusC4Split n).Adj u v → vcol u ≠ ecolSym u v := by
    intro u v hadj
    cases u with
    | inl i =>
      cases v with
      | inl _ => simp [KnnMinusC4Split, knnMinus, CompleteBipartite] at hadj
      | inr j =>
        intro h; have hv := congrArg Fin.val h; dsimp [vcol, ecolSym] at hv
        by_cases hi : i.val < 2
        · simp only [hi, ↓reduceIte] at hv
          by_cases hi0 : i.val = 0
          · dsimp [ecolPair] at hv; simp only [hi0, ↓reduceIte] at hv; have := hL_pos (j.val - 2 + m - 1) (j.val - 2); omega
          · have hi1 : i.val = 1 := by omega
            simp only [ecolPair, L, hi0, ↓reduceIte] at hv; simp only [hi1, ↓reduceIte] at hv; omega
        · simp only [hi, ↓reduceIte] at hv
          rcases hrow_map i j (by omega) hadj with ⟨hc0, _, _⟩ | ⟨b, hb, hne, hcb, _⟩
          · omega
          · have hdiag := hL_diag (i.val - 2) (by have := i.isLt; omega)
            have heq := hL_row_inj (i.val - 2) (i.val - 2) b (by have := i.isLt; omega) hb (by omega)
            exact hne heq.symm
    | inr j =>
      cases v with
      | inr _ => simp [KnnMinusC4Split, knnMinus, CompleteBipartite] at hadj
      | inl i =>
        have hadj' := hadj.symm
        intro h; have hv := congrArg Fin.val h; dsimp [vcol, ecolSym] at hv
        by_cases hj : j.val < 2
        · simp only [hj, ↓reduceIte] at hv
          have hi2 : 2 ≤ i.val := by rcases hadj_LR i j hadj' with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          have hi0 : i.val ≠ 0 := by omega
          have hi1 : i.val ≠ 1 := by omega
          by_cases hj0 : j.val = 0
          · simp only [ecolPair, L, hi0, hi1, hj0, ↓reduceIte] at hv; omega
          · have hj1 : j.val = 1 := by omega
            simp only [ecolPair, L, hi0, hi1, hj0, ↓reduceIte] at hv; simp only [hj1, ↓reduceIte] at hv; omega
        · simp only [hj, ↓reduceIte] at hv
          rcases hcol_map i j (by omega) hadj' with ⟨hc0, _, _⟩ | ⟨a, ha, hne, hca, _⟩
          · omega
          · have hdiag := hL_diag (j.val - 2) (by have := j.isLt; omega)
            have heq := hL_col_inj a (j.val - 2) (j.val - 2) ha (by have := j.isLt; omega) (by omega)
            exact hne heq
  have hee : ∀ w u v : Fin n ⊕ Fin n, (KnnMinusC4Split n).Adj w u → (KnnMinusC4Split n).Adj w v →
      u ≠ v → ecolSym w u ≠ ecolSym w v := by
    intro w u v hwu hwv huv heq
    have hv := congrArg Fin.val heq
    cases w with
    | inl i =>
      cases u with
      | inl _ => simp [KnnMinusC4Split, knnMinus, CompleteBipartite] at hwu
      | inr j₁ =>
        cases v with
        | inl _ => simp [KnnMinusC4Split, knnMinus, CompleteBipartite] at hwv
        | inr j₂ =>
          have hjne : j₁ ≠ j₂ := fun h => huv (congrArg Sum.inr h)
          dsimp [ecolSym] at hv
          by_cases hi : i.val < 2
          · have hj1_ge : 2 ≤ j₁.val := by rcases hadj_LR i j₁ hwu with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            have hj2_ge : 2 ≤ j₂.val := by rcases hadj_LR i j₂ hwv with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            by_cases hi0 : i.val = 0
            · dsimp [ecolPair] at hv; simp only [hi0, ↓reduceIte] at hv
              have heq_j := hL_adj_inj (j₁.val - 2) (j₂.val - 2) (m - 1) (by have := j₁.isLt; omega) (by have := j₂.isLt; omega)
                (by simpa [show j₁.val - 2 + m - 1 = j₁.val - 2 + (m - 1) by omega,
                           show j₂.val - 2 + m - 1 = j₂.val - 2 + (m - 1) by omega] using hv)
              exact hjne (Fin.ext (by omega))
            · have hi1 : i.val = 1 := by omega
              dsimp [ecolPair] at hv; simp only [hi1, ↓reduceIte] at hv
              have heq_j := hL_adj_inj (j₁.val - 2) (j₂.val - 2) 1 (by have := j₁.isLt; omega) (by have := j₂.isLt; omega) hv
              exact hjne (Fin.ext (by omega))
          · rcases hrow_map i j₁ (by omega) hwu with ⟨hc1, hp1, hge1⟩ | ⟨b₁, hb1, _, hc1, hcase1⟩ <;>
            rcases hrow_map i j₂ (by omega) hwv with ⟨hc2, hp2, hge2⟩ | ⟨b₂, hb2, _, hc2, hcase2⟩
            · have hm12 : (1 + (j₁.val - 2)) % m = (1 + (j₂.val - 2)) % m := by
                rw [Nat.add_comm 1, Nat.add_comm 1]; exact hp1.trans hp2.symm
              have h1 := nat_mod_add_cancel_left (n := m) (by have := j₁.isLt; omega) (by have := j₂.isLt; omega) hm12
              exact hjne (Fin.ext (by omega))
            · rw [hc1, hc2] at hv; have := hL_pos (i.val - 2) b₂; omega
            · rw [hc1, hc2] at hv; have := hL_pos (i.val - 2) b₁; omega
            · rw [hc1, hc2] at hv
              have hb12 := hL_row_inj (i.val - 2) b₁ b₂ hb1 hb2 hv
              subst hb12
              have hiLt := i.isLt
              rcases hcase1 with ⟨h10, hb_eq⟩ | ⟨h11, hb_eq⟩ | ⟨h1ge, hb_eq, h1np⟩ <;>
              rcases hcase2 with ⟨h20, hb_eq2⟩ | ⟨h21, hb_eq2⟩ | ⟨h2ge, hb_eq2, h2np⟩
              · exact hjne (Fin.ext (by omega))
              · -- (a + 1) % m = (a + m - 1) % m impossible for m ≥ 3
                have heq2 : (i.val - 2 + 1) % m = (i.val - 2 + m - 1) % m := hb_eq.symm.trans hb_eq2
                have hadd : ((i.val - 2) + 1) % m = ((i.val - 2) + (m - 1)) % m := by
                  simpa [show i.val - 2 + m - 1 = i.val - 2 + (m - 1) by omega] using heq2
                have := nat_mod_add_cancel_left (by omega : 1 < m) (by omega : m - 1 < m) hadd; omega
              · have hne_2 := (hadj_LR i j₂ hwv).resolve_left (by omega) |>.resolve_left (by omega)
                exact hne_2.2.2.2 (hb_eq2.symm.trans hb_eq)
              · have heq2 : (i.val - 2 + m - 1) % m = (i.val - 2 + 1) % m := hb_eq.symm.trans hb_eq2
                have hadd : ((i.val - 2) + (m - 1)) % m = ((i.val - 2) + 1) % m := by
                  simpa [show i.val - 2 + m - 1 = i.val - 2 + (m - 1) by omega] using heq2
                have := nat_mod_add_cancel_left (by omega : m - 1 < m) (by omega : 1 < m) hadd; omega
              · exact hjne (Fin.ext (by omega))
              · have : (j₂.val - 2 + 1) % m = i.val - 2 := by
                  rw [← hb_eq2, hb_eq, Nat.add_mod ((i.val - 2 + m - 1) % m), Nat.mod_mod, ← Nat.add_mod,
                      show i.val - 2 + m - 1 + 1 = (i.val - 2) + m by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]
                exact h2np this
              · have hne_1 := (hadj_LR i j₁ hwu).resolve_left (by omega) |>.resolve_left (by omega)
                exact hne_1.2.2.2 (hb_eq.symm.trans hb_eq2)
              · have : (j₁.val - 2 + 1) % m = i.val - 2 := by
                  rw [← hb_eq, hb_eq2, Nat.add_mod ((i.val - 2 + m - 1) % m), Nat.mod_mod, ← Nat.add_mod,
                      show i.val - 2 + m - 1 + 1 = (i.val - 2) + m by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]
                exact h1np this
              · exact hjne (Fin.ext (by omega))
    | inr j =>
      cases u with
      | inr _ => simp [KnnMinusC4Split, knnMinus, CompleteBipartite] at hwu
      | inl i₁ =>
        cases v with
        | inr _ => simp [KnnMinusC4Split, knnMinus, CompleteBipartite] at hwv
        | inl i₂ =>
          have hine : i₁ ≠ i₂ := fun h => huv (congrArg Sum.inl h)
          have h1' := hwu.symm; have h2' := hwv.symm
          dsimp [ecolSym] at hv
          by_cases hj : j.val < 2
          · have hi1_ge : 2 ≤ i₁.val := by rcases hadj_LR i₁ j h1' with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            have hi2_ge : 2 ≤ i₂.val := by rcases hadj_LR i₂ j h2' with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            have hi10 : i₁.val ≠ 0 := by omega
            have hi11 : i₁.val ≠ 1 := by omega
            have hi20 : i₂.val ≠ 0 := by omega
            have hi21 : i₂.val ≠ 1 := by omega
            by_cases hj0 : j.val = 0
            · dsimp [ecolPair] at hv; simp only [hi10, hi11, hi20, hi21, hj0, ↓reduceIte] at hv
              have heq_i := hL_adj_inj (i₁.val - 2) (i₂.val - 2) 1 (by have := i₁.isLt; omega) (by have := i₂.isLt; omega)
                (by simpa [L, add_comm, add_left_comm, add_assoc] using hv)
              exact hine (Fin.ext (by omega))
            · have hj1 : j.val = 1 := by omega
              dsimp [ecolPair] at hv; simp only [hi10, hi11, hi20, hi21, hj1, ↓reduceIte] at hv
              have heq_i := hL_adj_inj (i₁.val - 2) (i₂.val - 2) (m - 1) (by have := i₁.isLt; omega) (by have := i₂.isLt; omega)
                (by simpa [L, show i₁.val - 2 + (i₁.val - 2 + m - 1) = i₁.val - 2 + (m - 1) + (i₁.val - 2) by omega,
                           show i₂.val - 2 + (i₂.val - 2 + m - 1) = i₂.val - 2 + (m - 1) + (i₂.val - 2) by omega] using hv)
              exact hine (Fin.ext (by omega))
          · rcases hcol_map i₁ j (by omega) h1' with ⟨hc1, hp1, hge1⟩ | ⟨a₁, ha1, _, hc1, hcase1⟩ <;>
            rcases hcol_map i₂ j (by omega) h2' with ⟨hc2, hp2, hge2⟩ | ⟨a₂, ha2, _, hc2, hcase2⟩
            · exact hine (Fin.ext (by omega))
            · rw [hc1, hc2] at hv; have := hL_pos a₂ (j.val - 2); omega
            · rw [hc1, hc2] at hv; have := hL_pos a₁ (j.val - 2); omega
            · rw [hc1, hc2] at hv
              have ha12 := hL_col_inj a₁ a₂ (j.val - 2) ha1 ha2 hv
              subst ha12
              have hjLt := j.isLt
              rcases hcase1 with ⟨h10, ha_eq⟩ | ⟨h11, ha_eq⟩ | ⟨h1ge, ha_eq, h1np⟩ <;>
              rcases hcase2 with ⟨h20, ha_eq2⟩ | ⟨h21, ha_eq2⟩ | ⟨h2ge, ha_eq2, h2np⟩
              · exact hine (Fin.ext (by omega))
              · have heq2 : (j.val - 2 + m - 1) % m = (j.val - 2 + 1) % m := ha_eq.symm.trans ha_eq2
                have hadd : ((j.val - 2) + (m - 1)) % m = ((j.val - 2) + 1) % m := by
                  simpa [show j.val - 2 + m - 1 = j.val - 2 + (m - 1) by omega] using heq2
                have := nat_mod_add_cancel_left (by omega : m - 1 < m) (by omega : 1 < m) hadd; omega
              · have hne_2 := (hadj_LR i₂ j h2').resolve_left (by omega) |>.resolve_left (by omega)
                have : j.val - 2 = (i₂.val - 2 + 1) % m := by
                  rw [← ha_eq2, ha_eq, Nat.add_mod ((j.val - 2 + m - 1) % m), Nat.mod_mod, ← Nat.add_mod,
                      show j.val - 2 + m - 1 + 1 = (j.val - 2) + m by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]
                exact hne_2.2.2.2 this
              · have heq2 : (j.val - 2 + 1) % m = (j.val - 2 + m - 1) % m := ha_eq.symm.trans ha_eq2
                have hadd : ((j.val - 2) + 1) % m = ((j.val - 2) + (m - 1)) % m := by
                  simpa [show j.val - 2 + m - 1 = j.val - 2 + (m - 1) by omega] using heq2
                have := nat_mod_add_cancel_left (by omega : 1 < m) (by omega : m - 1 < m) hadd; omega
              · exact hine (Fin.ext (by omega))
              · exact h2np (ha_eq.symm.trans ha_eq2)
              · have hne_1 := (hadj_LR i₁ j h1').resolve_left (by omega) |>.resolve_left (by omega)
                have : j.val - 2 = (i₁.val - 2 + 1) % m := by
                  rw [← ha_eq, ha_eq2, Nat.add_mod ((j.val - 2 + m - 1) % m), Nat.mod_mod, ← Nat.add_mod,
                      show j.val - 2 + m - 1 + 1 = (j.val - 2) + m by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]
                exact hne_1.2.2.2 this
              · exact h1np (ha_eq2.symm.trans ha_eq)
              · exact hine (Fin.ext (by omega))
  -- Assemble proper (n - 1)-total coloring
  refine ⟨fun x => match x with | Sum.inl v => vcol v | Sum.inr e => Sym2.lift ⟨ecolSym, hsym⟩ e.1, ?_⟩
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
        · change vcol u ≠ ecolSym a b; rw [h, hsym a b]; exact hve b a hes.symm
  | inr e₁ =>
    cases y with
    | inl u =>
      rcases e₁ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hadj with h | h
        · rw [h]; exact (hve a b hes).symm
        · change ecolSym a b ≠ vcol u; rw [h, hsym a b]; exact (hve b a hes.symm).symm
    | inr e₂ =>
      rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
      induction es₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction es₂ using Sym2.ind with
        | _ a₂ b₂ =>
          obtain ⟨hne, w, hw1, hw2⟩ := hadj
          have hne_s : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
          change ecolSym a₁ b₁ ≠ ecolSym a₂ b₂
          rcases Sym2.mem_iff.mp hw1 with h1 | h1 <;> rcases Sym2.mem_iff.mp hw2 with h2 | h2
          · subst h1; subst h2
            exact hee w b₁ b₂ hes₁ hes₂ (fun h => hne_s (by rw [h]))
          · subst h1; subst h2
            rw [hsym a₂ w]; exact hee w b₁ a₂ hes₁ hes₂.symm (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · subst h1; subst h2
            rw [hsym a₁ w]; exact hee w a₁ b₂ hes₁.symm hes₂ (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · subst h1; subst h2
            rw [hsym a₁ w, hsym a₂ w]; exact hee w a₁ a₂ hes₁.symm hes₂.symm (fun h => hne_s (by rw [h]))

/-- **Paper Proposition `prop:c4split` ($K_{n,n} - (C_4 \sqcup C_{2n-4})$)**:
1. For $n = 4$, $K_{4,4} - (C_4 \sqcup C_4)$ is Type 2;
2. For $n = 6$, $K_{6,6} - (C_4 \sqcup C_8)$ is Type 1;
3. For every odd $n \ge 5$, $K_{n,n} - (C_4 \sqcup C_{2n-4})$ is Type 1. -/
theorem paper_c4split :
    IsType2 (KnnMinusC4Split 4) ∧
    IsType1 (KnnMinusC4Split 6) ∧
    ∀ {n : ℕ}, 5 ≤ n → n % 2 = 1 → IsType1 (KnnMinusC4Split n) :=
  ⟨c4Split_four_isType2, c4Split_six_isType1, fun hn hodd => c4Split_odd_isType1 hn hodd⟩

/-- Underlying vertex map for `swapC4Comp`. -/
private def swapC4Fun {n : ℕ} : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | Sum.inl i => if i.val < 2 then Sum.inr i else Sum.inl i
  | Sum.inr j => if j.val < 2 then Sum.inl j else Sum.inr j

/-- Side-swapping involution on the $C_4$ component of `C4SplitFactor n`. -/
private def swapC4Comp (n : ℕ) : C4SplitFactor n ≃g C4SplitFactor n where
  toFun := swapC4Fun
  invFun := swapC4Fun
  left_inv := fun x => by
    cases x with
    | inl i => dsimp only [swapC4Fun]; by_cases h : i.val < 2 <;> simp [h]
    | inr j => dsimp only [swapC4Fun]; by_cases h : j.val < 2 <;> simp [h]
  right_inv := fun x => by
    cases x with
    | inl i => dsimp only [swapC4Fun]; by_cases h : i.val < 2 <;> simp [h]
    | inr j => dsimp only [swapC4Fun]; by_cases h : j.val < 2 <;> simp [h]
  map_rel_iff' := by
    intro x y
    change (C4SplitFactor n).Adj (swapC4Fun x) (swapC4Fun y) ↔ (C4SplitFactor n).Adj x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
          simp only [swapC4Fun, hi, hj, ↓reduceIte, C4SplitFactor]
        · exact ⟨fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega, False.elim⟩
        · exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega, False.elim⟩
      | inr j =>
        by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
          simp only [swapC4Fun, hi, hj, ↓reduceIte, C4SplitFactor]
        · simp
        · exact ⟨False.elim, fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega⟩
        · exact ⟨False.elim, fun h => by rcases h with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega⟩
    | inr i =>
      cases y with
      | inl j =>
        by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
          simp only [swapC4Fun, hi, hj, ↓reduceIte, C4SplitFactor]
        · simp
        · exact ⟨False.elim, fun h => by rcases h with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega⟩
        · exact ⟨False.elim, fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega⟩
      | inr j =>
        by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
          simp only [swapC4Fun, hi, hj, ↓reduceIte, C4SplitFactor]
        · exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega, False.elim⟩
        · exact ⟨fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega, False.elim⟩

/-- Index involution on `{2, ..., n-1}` reversing the $C_{2n-4}$ component. -/
private def flipTail {n : ℕ} (hn : 4 ≤ n) (k : Fin n) : Fin n :=
  if h : k.val < 2 then k
  else ⟨2 + ((n - 2) - (k.val - 2)) % (n - 2), by
    have := Nat.mod_lt ((n - 2) - (k.val - 2)) (by omega : 0 < n - 2); omega⟩

/-- Underlying vertex map for `swapTailComp`. -/
private def swapTailFun {n : ℕ} (hn : 4 ≤ n) : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | Sum.inl i => if i.val < 2 then Sum.inl i else Sum.inr (flipTail hn i)
  | Sum.inr j => if j.val < 2 then Sum.inr j else Sum.inl (flipTail hn j)

/-- Side-swapping involution on the $C_{2n-4}$ component of `C4SplitFactor n` ($n \ge 4$). -/
private def swapTailComp {n : ℕ} (hn : 4 ≤ n) : C4SplitFactor n ≃g C4SplitFactor n :=
  let m := n - 2
  have hflip_val : ∀ k : Fin n, (flipTail hn k).val =
      if k.val < 2 then k.val else 2 + (m - (k.val - 2)) % m := fun k => by
    unfold flipTail; split_ifs <;> rfl
  have hflip_inv : ∀ k : Fin n, flipTail hn (flipTail hn k) = k := fun k => by
    apply Fin.ext
    rw [hflip_val, hflip_val]
    by_cases hk : k.val < 2
    · simp only [hk, ↓reduceIte]
    · simp only [hk, ↓reduceIte]
      have hge : ¬ (2 + (m - (k.val - 2)) % m < 2) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : 2 + (m - (k.val - 2)) % m - 2 = (m - (k.val - 2)) % m := by omega
      rw [hsub]
      have hklt : k.val - 2 < m := by have := k.isLt; omega
      by_cases h0 : k.val - 2 = 0
      · simp only [h0, Nat.sub_zero, Nat.mod_self, add_zero]; omega
      · have hlt : m - (k.val - 2) < m := by omega
        rw [Nat.mod_eq_of_lt hlt, show m - (m - (k.val - 2)) = k.val - 2 by omega, Nat.mod_eq_of_lt hklt]
        omega
  have hflip_lt : ∀ k : Fin n, (flipTail hn k).val < 2 ↔ k.val < 2 := fun k => by
    rw [hflip_val]; split_ifs <;> omega
  have hflip_rel : ∀ a b : Fin n, 2 ≤ a.val → 2 ≤ b.val →
      (((flipTail hn a).val - 2 = (flipTail hn b).val - 2 ∨
          (flipTail hn a).val - 2 = ((flipTail hn b).val - 2 + 1) % m) ↔
       (b.val - 2 = a.val - 2 ∨ b.val - 2 = (a.val - 2 + 1) % m)) := by
    intro a b ha hb
    have ha_lt : a.val - 2 < m := by have := a.isLt; omega
    have hb_lt : b.val - 2 < m := by have := b.isLt; omega
    have hfa : (flipTail hn a).val - 2 = (m - (a.val - 2)) % m := by
      rw [hflip_val, if_neg (by omega)]; omega
    have hfb : (flipTail hn b).val - 2 = (m - (b.val - 2)) % m := by
      rw [hflip_val, if_neg (by omega)]; omega
    rw [hfa, hfb]
    have hneg_eq : ∀ x y, x < m → y < m → ((m - x) % m = (m - y) % m ↔ y = x) := by
      intro x y hx hy
      by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
      · simp [hx0, hy0]
      · simp only [hx0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (show m - y < m by omega)]; omega
      · simp only [hy0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (show m - x < m by omega)]; omega
      · rw [Nat.mod_eq_of_lt (show m - x < m by omega), Nat.mod_eq_of_lt (show m - y < m by omega)]; omega
    have hstep : ∀ x y, x < m → y < m →
        ((m - x) % m = ((m - y) % m + 1) % m ↔ y = (x + 1) % m) := by
      intro x y hx hy
      have h1 : ((m - y) % m + 1) % m = (m - y + 1) % m := by
        rw [Nat.add_mod ((m - y) % m), Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
      · simp only [hx0, hy0, Nat.sub_zero, Nat.mod_self, zero_add]
        rw [show m + 1 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < m)]
      · simp only [hx0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
        by_cases hy1 : y = 1
        · rw [hy1, show m - 1 + 1 = m by omega, Nat.mod_self]; simp
        · rw [Nat.mod_eq_of_lt (show m - y + 1 < m by omega)]; omega
      · simp only [hy0, Nat.sub_zero, show m + 1 = 1 + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (show m - x < m by omega)]
        by_cases hxm : x + 1 = m
        · rw [hxm, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : x + 1 < m)]; omega
      · rw [Nat.mod_eq_of_lt (show m - x < m by omega)]
        by_cases hy1 : y = 1
        · rw [hy1, show m - 1 + 1 = m by omega, Nat.mod_self]
          by_cases hxm : x + 1 = m
          · rw [hxm, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega : x + 1 < m)]; omega
        · rw [Nat.mod_eq_of_lt (show m - y + 1 < m by omega)]
          by_cases hxm : x + 1 = m
          · rw [hxm, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega : x + 1 < m)]; omega
    rw [hneg_eq (a.val - 2) (b.val - 2) ha_lt hb_lt, hstep (a.val - 2) (b.val - 2) ha_lt hb_lt]
  { toFun := swapTailFun hn
    invFun := swapTailFun hn
    left_inv := fun x => by
      cases x with
      | inl i =>
        dsimp only [swapTailFun]
        by_cases h : i.val < 2
        · simp only [h, ↓reduceIte]
        · have hf : ¬ (flipTail hn i).val < 2 := (hflip_lt i).not.mpr h
          simp only [h, hf, ↓reduceIte, hflip_inv]
      | inr j =>
        dsimp only [swapTailFun]
        by_cases h : j.val < 2
        · simp only [h, ↓reduceIte]
        · have hf : ¬ (flipTail hn j).val < 2 := (hflip_lt j).not.mpr h
          simp only [h, hf, ↓reduceIte, hflip_inv]
    right_inv := fun x => by
      cases x with
      | inl i =>
        dsimp only [swapTailFun]
        by_cases h : i.val < 2
        · simp only [h, ↓reduceIte]
        · have hf : ¬ (flipTail hn i).val < 2 := (hflip_lt i).not.mpr h
          simp only [h, hf, ↓reduceIte, hflip_inv]
      | inr j =>
        dsimp only [swapTailFun]
        by_cases h : j.val < 2
        · simp only [h, ↓reduceIte]
        · have hf : ¬ (flipTail hn j).val < 2 := (hflip_lt j).not.mpr h
          simp only [h, hf, ↓reduceIte, hflip_inv]
    map_rel_iff' := by
      intro x y
      change (C4SplitFactor n).Adj (swapTailFun hn x) (swapTailFun hn y) ↔ (C4SplitFactor n).Adj x y
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          by_cases hi : i.val < 2
          · by_cases hj : j.val < 2
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor]
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor]
              have hf : ¬ (flipTail hn j).val < 2 := (hflip_lt j).not.mpr hj
              exact ⟨fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega, False.elim⟩
          · by_cases hj : j.val < 2
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor]
              have hf : ¬ (flipTail hn i).val < 2 := (hflip_lt i).not.mpr hi
              exact ⟨fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega, False.elim⟩
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor]
        | inr j =>
          by_cases hi : i.val < 2
          · by_cases hj : j.val < 2
            · simp only [swapTailFun, hi, hj, ↓reduceIte]
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor]
              exact ⟨False.elim, fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega⟩
          · by_cases hj : j.val < 2
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor]
              exact ⟨False.elim, fun h => by rcases h with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega⟩
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor]
              have hfi : ¬ (flipTail hn i).val < 2 := (hflip_lt i).not.mpr hi
              have hfj : ¬ (flipTail hn j).val < 2 := (hflip_lt j).not.mpr hj
              have hi' : 2 ≤ (flipTail hn i).val := by omega
              have hj' : 2 ≤ (flipTail hn j).val := by omega
              have hige : 2 ≤ i.val := by omega
              have hjge : 2 ≤ j.val := by omega
              simp only [hfi, hfj, hi', hj', hige, hjge, false_and, false_or, true_and]
              exact hflip_rel i j hige hjge
      | inr i =>
        cases y with
        | inl j =>
          by_cases hi : i.val < 2
          · by_cases hj : j.val < 2
            · simp only [swapTailFun, hi, hj, ↓reduceIte]
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor]
              exact ⟨False.elim, fun h => by rcases h with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega⟩
          · by_cases hj : j.val < 2
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor]
              exact ⟨False.elim, fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega⟩
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor]
              have hfi : ¬ (flipTail hn i).val < 2 := (hflip_lt i).not.mpr hi
              have hfj : ¬ (flipTail hn j).val < 2 := (hflip_lt j).not.mpr hj
              have hi' : 2 ≤ (flipTail hn i).val := by omega
              have hj' : 2 ≤ (flipTail hn j).val := by omega
              have hige : 2 ≤ i.val := by omega
              have hjge : 2 ≤ j.val := by omega
              simp only [hfi, hfj, hi', hj', hige, hjge, false_and, false_or, true_and]
              exact hflip_rel j i hjge hige
        | inr j =>
          by_cases hi : i.val < 2
          · by_cases hj : j.val < 2
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor]
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor]
              have hf : ¬ (flipTail hn j).val < 2 := (hflip_lt j).not.mpr hj
              exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega, False.elim⟩
          · by_cases hj : j.val < 2
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor]
              have hf : ¬ (flipTail hn i).val < 2 := (hflip_lt i).not.mpr hi
              exact ⟨fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega, False.elim⟩
            · simp only [swapTailFun, hi, hj, ↓reduceIte, C4SplitFactor] }

/-- Any $2$-factor $F$ of $K_{n,n}$ isomorphic to `C4SplitFactor n` ($n \ge 4$) satisfies
`knnMinus F ≃g KnnMinusC4Split n`. -/
theorem knnMinus_iso_c4Split {n : ℕ} (hn : 4 ≤ n) (F : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel F.Adj] (hF : IsBipartiteTwoFactor F) (hiso : Nonempty (F ≃g C4SplitFactor n)) :
    Nonempty (knnMinus F ≃g KnnMinusC4Split n) := by
  obtain ⟨e0⟩ := hiso
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  let e1 : F ≃g C4SplitFactor n :=
    if (e0.symm (Sum.inl f0)).isLeft then e0 else e0.trans (swapC4Comp n)
  let e : F ≃g C4SplitFactor n :=
    if (e1.symm (Sum.inl f2)).isLeft then e1 else e1.trans (swapTailComp hn)
  -- Helper: adjacent vertices in C4SplitFactor n preserve equality of `((e.symm x).isLeft == x.isLeft)`
  have hstep : ∀ x y : Fin n ⊕ Fin n, (C4SplitFactor n).Adj x y →
      ((e.symm x).isLeft = x.isLeft ↔ (e.symm y).isLeft = y.isLeft) := by
    intro x y hadj
    have hFadj : F.Adj (e.symm x) (e.symm y) := (e.symm.map_rel_iff).mpr hadj
    have hKb := hF.1 hFadj
    have hC := (c4SplitFactor_isTwoFactor hn).1 hadj
    cases hx : x <;> cases hy : y <;> simp [CompleteBipartite, hx, hy] at hC
    · cases hex : e.symm (Sum.inl _) <;> cases hey : e.symm (Sum.inr _) <;>
        simp [CompleteBipartite, hx, hy, hex, hey] at hKb ⊢
    · cases hex : e.symm (Sum.inr _) <;> cases hey : e.symm (Sum.inl _) <;>
        simp [CompleteBipartite, hx, hy, hex, hey] at hKb ⊢
  have hc4_0 : (e.symm (Sum.inl f0)).isLeft = true := by
    have h1 : (e1.symm (Sum.inl f0)).isLeft = true := by
      dsimp only [e1]
      split_ifs with h
      · exact h
      · change (e0.symm ((swapC4Comp n).symm (Sum.inl f0))).isLeft = true
        have hsw : (swapC4Comp n).symm (Sum.inl f0) = Sum.inr f0 := by
          change swapC4Fun (Sum.inl f0) = Sum.inr f0
          simp only [swapC4Fun, show f0.val < 2 by simp [f0], ↓reduceIte]
        rw [hsw]
        have hadj : (C4SplitFactor n).Adj (Sum.inl f0) (Sum.inr f0) := Or.inl ⟨by simp [f0], by simp [f0]⟩
        have hKb := hF.1 ((e0.symm.map_rel_iff).mpr hadj)
        cases ha : e0.symm (Sum.inl f0) <;> cases hb : e0.symm (Sum.inr f0) <;>
          simp [CompleteBipartite, ha, hb] at h hKb ⊢
    dsimp only [e]
    split_ifs with h
    · exact h1
    · change (e1.symm ((swapTailComp hn).symm (Sum.inl f0))).isLeft = true
      have hsw : (swapTailComp hn).symm (Sum.inl f0) = Sum.inl f0 := by
        change swapTailFun hn (Sum.inl f0) = Sum.inl f0
        simp only [swapTailFun, show f0.val < 2 by simp [f0], ↓reduceIte]
      rw [hsw]; exact h1
  have htail_0 : (e.symm (Sum.inl f2)).isLeft = true := by
    dsimp only [e]
    split_ifs with h
    · exact h
    · change (e1.symm ((swapTailComp hn).symm (Sum.inl f2))).isLeft = true
      have hsw : (swapTailComp hn).symm (Sum.inl f2) = Sum.inr f2 := by
        change swapTailFun hn (Sum.inl f2) = Sum.inr f2
        simp only [swapTailFun, show ¬ f2.val < 2 by simp [f2], ↓reduceIte]
        congr 1; apply Fin.ext
        dsimp only [flipTail]
        simp only [show ¬ f2.val < 2 by simp [f2], ↓reduceDIte]
        dsimp [f2]; simp [Nat.mod_self]
      rw [hsw]
      have hadj : (C4SplitFactor n).Adj (Sum.inl f2) (Sum.inr f2) :=
        Or.inr ⟨by simp [f2], by simp [f2], Or.inl rfl⟩
      have hKb := hF.1 ((e1.symm.map_rel_iff).mpr hadj)
      cases ha : e1.symm (Sum.inl f2) <;> cases hb : e1.symm (Sum.inr f2) <;>
        simp [CompleteBipartite, ha, hb] at h hKb ⊢
  have hpres : ∀ x : Fin n ⊕ Fin n, (e.symm x).isLeft = x.isLeft := by
    have hc4_ok : ∀ k : Fin n, k.val < 2 →
        (e.symm (Sum.inl k)).isLeft = true ∧ (e.symm (Sum.inr k)).isLeft = false := by
      have h00 := hstep (Sum.inl f0) (Sum.inr f0) (Or.inl ⟨by simp [f0], by simp [f0]⟩)
      have hr0 : (e.symm (Sum.inr f0)).isLeft = false := by simpa [hc4_0] using h00.mp hc4_0
      have h10 := hstep (Sum.inr f0) (Sum.inl f1) (Or.inl ⟨by simp [f1], by simp [f0]⟩)
      have hl1 : (e.symm (Sum.inl f1)).isLeft = true := by simpa [hr0] using h10.mp hr0
      have h11 := hstep (Sum.inl f1) (Sum.inr f1) (Or.inl ⟨by simp [f1], by simp [f1]⟩)
      have hr1 : (e.symm (Sum.inr f1)).isLeft = false := by simpa [hl1] using h11.mp hl1
      intro k hk
      by_cases hk0 : k.val = 0
      · have hk_eq : k = f0 := Fin.ext hk0
        rw [hk_eq]; exact ⟨hc4_0, hr0⟩
      · have hk_eq : k = f1 := Fin.ext (by simp [f1]; omega)
        rw [hk_eq]; exact ⟨hl1, hr1⟩
    have htail_ok : ∀ a : ℕ, (ha : 2 + a < n) →
        (e.symm (Sum.inl ⟨2 + a, ha⟩)).isLeft = true ∧ (e.symm (Sum.inr ⟨2 + a, ha⟩)).isLeft = false := by
      intro a
      induction a with
      | zero =>
        intro ha
        have h22 := hstep (Sum.inl f2) (Sum.inr f2) (Or.inr ⟨by simp [f2], by simp [f2], Or.inl rfl⟩)
        exact ⟨htail_0, by simpa [htail_0] using h22.mp htail_0⟩
      | succ a ih =>
        intro ha
        have ha' : 2 + a < n := by omega
        obtain ⟨hl, _⟩ := ih ha'
        have hadj1 : (C4SplitFactor n).Adj (Sum.inl ⟨2 + a, ha'⟩) (Sum.inr ⟨2 + (a + 1), ha⟩) := by
          right; refine ⟨by dsimp; omega, by dsimp; omega, Or.inr ?_⟩
          dsimp only
          rw [show 2 + (a + 1) - 2 = a + 1 by omega, show 2 + a - 2 = a by omega,
            Nat.mod_eq_of_lt (by omega : a + 1 < n - 2)]
        have hr : (e.symm (Sum.inr ⟨2 + (a + 1), ha⟩)).isLeft = false := by
          simpa [hl] using (hstep _ _ hadj1).mp hl
        have hadj2 : (C4SplitFactor n).Adj (Sum.inr ⟨2 + (a + 1), ha⟩) (Sum.inl ⟨2 + (a + 1), ha⟩) :=
          Or.inr ⟨by dsimp; omega, by dsimp; omega, Or.inl rfl⟩
        exact ⟨by simpa [hr] using (hstep _ _ hadj2).mp hr, hr⟩
    intro x
    cases x with
    | inl i =>
      by_cases hi : i.val < 2
      · exact (hc4_ok i hi).1
      · have hi_lt : 2 + (i.val - 2) < n := by have := i.isLt; omega
        have heq : i = ⟨2 + (i.val - 2), hi_lt⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact (htail_ok (i.val - 2) hi_lt).1
    | inr j =>
      by_cases hj : j.val < 2
      · exact (hc4_ok j hj).2
      · have hj_lt : 2 + (j.val - 2) < n := by have := j.isLt; omega
        have heq : j = ⟨2 + (j.val - 2), hj_lt⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact (htail_ok (j.val - 2) hj_lt).2
  have hpres_fwd : ∀ x : Fin n ⊕ Fin n, (e x).isLeft = x.isLeft := fun x => by
    have := hpres (e x); simpa using this.symm
  refine ⟨{ toEquiv := e.toEquiv, map_rel_iff' := fun {x y} => ?_ }⟩
  have hK : (CompleteBipartite n).Adj (e x) (e y) ↔ (CompleteBipartite n).Adj x y := by
    have hx := hpres_fwd x; have hy := hpres_fwd y
    cases hx' : e x <;> cases hy' : e y <;> cases x <;> cases y <;> simp [CompleteBipartite, hx', hy'] at hx hy ⊢
  change (CompleteBipartite n).Adj (e x) (e y) ∧ ¬ (C4SplitFactor n).Adj (e x) (e y) ↔
      (CompleteBipartite n).Adj x y ∧ ¬ F.Adj x y
  rw [hK, e.map_rel_iff]

/-- **Full isomorphism-invariant Proposition `prop:c4split`**: For ANY $2$-factor $F$ of $K_{n,n}$
isomorphic to $C_4 \sqcup C_{2n-4}$:
1. For $n = 4$, $K_{4,4} - F$ is Type 2;
2. For $n = 6$, $K_{6,6} - F$ is Type 1;
3. For every odd $n \ge 5$, $K_{n,n} - F$ is Type 1. -/
theorem paper_c4split_of_iso :
    (∀ (F : SimpleGraph (Fin 4 ⊕ Fin 4)) [DecidableRel F.Adj],
      IsBipartiteTwoFactor F → Nonempty (F ≃g C4SplitFactor 4) → IsType2 (knnMinus F)) ∧
    (∀ (F : SimpleGraph (Fin 6 ⊕ Fin 6)) [DecidableRel F.Adj],
      IsBipartiteTwoFactor F → Nonempty (F ≃g C4SplitFactor 6) → IsType1 (knnMinus F)) ∧
    (∀ {n : ℕ}, 5 ≤ n → n % 2 = 1 → ∀ (F : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel F.Adj],
      IsBipartiteTwoFactor F → Nonempty (F ≃g C4SplitFactor n) → IsType1 (knnMinus F)) := by
  refine ⟨fun F _ hF hiso => ?_, fun F _ hF hiso => ?_, fun hn hodd F _ hF hiso => ?_⟩
  · obtain ⟨e⟩ := knnMinus_iso_c4Split (by omega) F hF hiso
    exact (isType2_iff_of_iso e).mpr c4Split_four_isType2
  · obtain ⟨e⟩ := knnMinus_iso_c4Split (by omega) F hF hiso
    exact (isType1_iff_of_iso e).mpr c4Split_six_isType1
  · obtain ⟨e⟩ := knnMinus_iso_c4Split (by omega) F hF hiso
    exact (isType1_iff_of_iso e).mpr (c4Split_odd_isType1 hn hodd)

end C4Split

end VizingTotal
