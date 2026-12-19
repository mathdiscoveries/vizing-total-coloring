/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import VizingTotal.Basic
public import VizingTotal.MobiusFrobenius
public import VizingTotal.IndependentSeedBarrier
public import VizingTotal.DeltaSeparation
public import VizingTotal.AuxiliaryKempe

import Mathlib.Tactic

/-!
# Statements behind the governed Draft 1 paper (`VizingTotal.PaperDraft1`)

This file is additive: it changes no declaration of the five base modules imported
above. Each `paper_*` theorem is a conjunction of statements proved there,
gathered in the exact form printed as one numbered statement of the paper
`papers/vizing-total-coloring/draft1`, together with three short extensions
(`fractional_ge_omegaTotal`, `crownGraph_two_fracTotalEq`,
`gDeltaStar_contains_four_cycle`).
-/

@[expose] public section

namespace VizingTotal

open Finset

section General

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `FracTotalEq G q` says that the fractional total chromatic number of `G` is `q`:
some fractional total coloring has total weight `q`, and none has smaller weight. -/
def FracTotalEq (q : ℚ) : Prop :=
  (∃ P : FractionalTotalColoring G, P.totalWeight = q) ∧
  ∀ P : FractionalTotalColoring G, q ≤ P.totalWeight

theorem exists_isTotalClique_card_eq_omegaTotal :
    ∃ Q : Finset (TotalElem G), IsTotalClique G Q ∧ Q.card = omegaTotal G := by
  unfold omegaTotal
  obtain ⟨Q, hQ, hsup⟩ := Finset.exists_mem_eq_sup
    (Finset.univ.filter (IsTotalClique G)) ⟨∅, by simp [IsTotalClique]⟩ Finset.card
  exact ⟨Q, (Finset.mem_filter.mp hQ).2, hsup.symm⟩

/-- Clique lower bound: every fractional total coloring has weight at least `ω(T(G))`. -/
theorem fractional_ge_omegaTotal (P : FractionalTotalColoring G) :
    (omegaTotal G : ℚ) ≤ P.totalWeight := by
  classical
  obtain ⟨Q, hQ, hcard⟩ := exists_isTotalClique_card_eq_omegaTotal G
  let D : FractionalTotalDual G :=
    { y := fun x => if x ∈ Q then 1 else 0
      nonneg := fun x => by split_ifs <;> norm_num
      feasible := fun I hI => by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hle : (I.filter (fun x => x ∈ Q)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          obtain ⟨haI, haQ⟩ := Finset.mem_filter.mp ha
          obtain ⟨hbI, hbQ⟩ := Finset.mem_filter.mp hb
          by_contra hne
          exact hI a haI b hbI (hQ a haQ b hbQ hne)
        exact_mod_cast hle }
  have hdw : D.dualWeight = (Q.card : ℚ) := by
    unfold FractionalTotalDual.dualWeight
    simp [D]
  have hweak := fractional_weak_duality G P D
  rw [hdw, hcard] at hweak
  exact hweak

theorem exists_frac_of_hasProperTotalColoring {k : ℕ} (h : HasProperTotalColoring G k) :
    ∃ P : FractionalTotalColoring G, P.totalWeight = (k : ℚ) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨FractionalTotalColoring.ofProperTotalColoring G hf,
    FractionalTotalColoring.totalWeight_ofProperTotalColoring G hf⟩

/-- Paper, Theorem on cliques of the total graph. -/
theorem paper_clique [Nonempty V] :
    (G.maxDegree = 1 → omegaTotal G = 3) ∧
    (G.maxDegree ≠ 1 → omegaTotal G = G.maxDegree + 1) ∧
    ∀ P : FractionalTotalColoring G, (omegaTotal G : ℚ) ≤ P.totalWeight :=
  ⟨omegaTotal_eq_three_of_maxDegree_eq_one G, omegaTotal_eq_maxDegree_add_one G,
    fractional_ge_omegaTotal G⟩

/-- Paper, Theorem on the deficiency dual and the regular case. -/
theorem paper_deficiency_dual [Nonempty V] :
    (∀ P : FractionalTotalColoring G,
      1 + (2 * (G.edgeFinset.card : ℚ)) / (Fintype.card V : ℚ) ≤ P.totalWeight ∧
      (G.maxDegree : ℚ) + 1 - (deficiency G : ℚ) / (Fintype.card V : ℚ) ≤ P.totalWeight) ∧
    ∀ r : ℕ, G.IsRegularOfDegree r → ∀ P : FractionalTotalColoring G,
      ((r : ℚ) + 1 ≤ P.totalWeight) ∧
      (P.totalWeight = (r : ℚ) + 1 ↔
        (∀ x : TotalElem G,
          (∑ I : Finset (TotalElem G), if x ∈ I then P.w I else 0) = 1) ∧
        (∀ I : Finset (TotalElem G), P.w I ≠ 0 → IsStarSaturated G I)) :=
  ⟨deficiency_dual_bound G, fun _ hreg P =>
    ⟨regular_fractional_ge G hreg P, regular_star_saturated_complementary_slackness G hreg P⟩⟩

/-- Paper, Proposition: Type 1 implies conformable (Chetwynd–Hilton). -/
theorem paper_conformable (ht1 : IsType1 G) : IsConformable G :=
  conformable_of_type1 G ht1

end General

theorem completeBipartite_fracTotalEq {n : ℕ} (hn : 1 ≤ n) :
    FracTotalEq (CompleteBipartite n) ((n : ℚ) + 2) := by
  refine ⟨?_, completeBipartite_fractional_ge hn⟩
  have h2 := (completeBipartite_isType2 hn).2
  rw [completeBipartite_maxDegree hn] at h2
  obtain ⟨P, hP⟩ := exists_frac_of_hasProperTotalColoring _ h2
  exact ⟨P, by rw [hP]; push_cast; ring⟩

theorem crownGraph_two_fracTotalEq : FracTotalEq (CrownGraph 2) 3 := by
  have hΔ : (CrownGraph 2).maxDegree = 1 := crownGraph_maxDegree (by norm_num)
  refine ⟨?_, fun P => ?_⟩
  · have h2 := crownGraph_two_isType2.2
    rw [hΔ] at h2
    obtain ⟨P, hP⟩ := exists_frac_of_hasProperTotalColoring _ h2
    exact ⟨P, by rw [hP]; norm_num⟩
  · have h := fractional_ge_omegaTotal (CrownGraph 2) P
    rw [omegaTotal_eq_three_of_maxDegree_eq_one (CrownGraph 2) hΔ] at h
    exact_mod_cast h

theorem crownGraph_fracTotalEq {n : ℕ} (hn : 3 ≤ n) :
    FracTotalEq (CrownGraph n) (n : ℚ) := by
  have hreg := crownGraph_isRegularOfDegree (n := n) (by omega)
  refine ⟨?_, fun P => ?_⟩
  · have h1 := crownGraph_isType1 hn
    rw [IsType1, crownGraph_maxDegree (by omega), Nat.sub_add_cancel (by omega)] at h1
    exact exists_frac_of_hasProperTotalColoring _ h1
  · have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
    have h := regular_fractional_ge (CrownGraph n) hreg P
    have hc : ((n - 1 : ℕ) : ℚ) + 1 = n := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc] at h
    exact h

/-- Paper, Theorem on dense regular bipartite graphs. -/
theorem paper_bipartite :
    (∀ (n k : ℕ) (_ : k ≤ n) (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj],
      IsBipartiteParts G → G.IsRegularOfDegree (n - k) →
      (∀ I : Finset (TotalElem G), IsTotalIndep G I → I.card ≤ n + k) ∧
      (1 ≤ n → ∀ P : FractionalTotalColoring G,
        ((n * (n - k + 2) : ℕ) : ℚ) / ((n + k : ℕ) : ℚ) ≤ P.totalWeight)) ∧
    (∀ n : ℕ, 1 ≤ n →
      IsType2 (CompleteBipartite n) ∧ FracTotalEq (CompleteBipartite n) ((n : ℚ) + 2)) ∧
    (IsType2 (CrownGraph 2) ∧ FracTotalEq (CrownGraph 2) 3) ∧
    (∀ n : ℕ, 3 ≤ n → IsType1 (CrownGraph n) ∧ FracTotalEq (CrownGraph n) (n : ℚ)) :=
  ⟨fun _ _ hk G _ hbip hreg =>
      ⟨fun _ hI => regular_bipartite_totalIndep_bound hk G hbip hreg hI,
        fun hn P => regular_bipartite_fractional_bound hn hk G hbip hreg P⟩,
    fun _ hn => ⟨completeBipartite_isType2 hn, completeBipartite_fracTotalEq hn⟩,
    ⟨crownGraph_two_isType2, crownGraph_two_fracTotalEq⟩,
    fun _ hn => ⟨crownGraph_isType1 hn, crownGraph_fracTotalEq hn⟩⟩

/-- Paper, Proposition on complete graphs. -/
theorem paper_complete :
    (∀ r : ℕ, IsType1 (⊤ : SimpleGraph (Fin (2 * r + 1)))) ∧
    (∀ r : ℕ, 1 ≤ r → IsType2 (⊤ : SimpleGraph (Fin (2 * r)))) :=
  ⟨completeGraph_odd_isType1, fun _ hr => completeGraph_even_isType2 hr⟩

/-- Paper, Lemma on the finite transition table used for Möbius ladders. -/
theorem paper_chiral_table :
    allLegalTransitions.length = 39 ∧
    (allLegalTransitions.map (fun t => (t.src, t.dst))).dedup.length = 38 ∧
    ((allLegalTransitions.filter (fun t => t.reducedWeight == 0)).map
      (fun t => (t.src, t.dst))).dedup.length = 11 ∧
    ∀ t : RungTransition, t.isLegal = true → t.reducedWeight ≤ 0 :=
  ⟨chiral_potential_counts.1, chiral_potential_counts.2.1, chiral_potential_counts.2.2,
    legalTransition_reducedWeight_le_zero⟩

/-- Paper, Theorem on Möbius ladders `M_{2k}`. -/
theorem paper_mobius {k : ℕ} (hk : 2 ≤ k) :
    alphaTotal (MobiusLadder k) = (4 * k - 1) / 3 ∧
    ((∃ P : FractionalTotalColoring (MobiusLadder k), P.totalWeight = mobiusChiF k) ∧
      (∀ P : FractionalTotalColoring (MobiusLadder k), mobiusChiF k ≤ P.totalWeight)) ∧
    (4 < mobiusChiF k ↔ k ∈ ({2, 3, 5, 6, 9} : Finset ℕ)) ∧
    ((∃ a b : ℕ, 1 ≤ a ∧ k = 4 * a + 3 * b) ↔ k ∉ ({2, 3, 5, 6, 9} : Finset ℕ)) ∧
    IsType2 (MobiusLadder k) :=
  ⟨mobius_total_indep_eq hk, (mobius_frobenius_five_exceptions hk).1,
    (mobius_frobenius_five_exceptions hk).2, frobenius_3_4_dichotomy hk,
    mobiusLadder_isType2 hk⟩

/-- Paper, Proposition on small regular witnesses. -/
theorem paper_small_regular :
    ((MobiusLadder 4).edgeFinset.card = 12 ∧
      (MobiusLadder 4).IsRegularOfDegree 3 ∧ IsConformable (MobiusLadder 4) ∧
      alphaTotal (MobiusLadder 4) = 5 ∧ FracTotalEq (MobiusLadder 4) 4 ∧
      IsType2 (MobiusLadder 4)) ∧
    (PrismL10.edgeFinset.card = 15 ∧ PrismL10.IsRegularOfDegree 3 ∧
      IsConformable PrismL10 ∧ alphaTotal PrismL10 = 6 ∧ FracTotalEq PrismL10 (25 / 6) ∧
      IsType2 PrismL10) ∧
    (∀ (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] {r : ℕ},
      G.IsRegularOfDegree r → r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6) ∧
    (IsType1 (⊥ : SimpleGraph (Fin 7)) ∧
      (∀ P : FractionalTotalColoring (OddCycle 3), (7 / 2 : ℚ) ≤ P.totalWeight) ∧
      (∀ P : FractionalTotalColoring C3uC4, (4 : ℚ) ≤ P.totalWeight) ∧
      (∀ P : FractionalTotalColoring CompC7, (21 / 4 : ℚ) ≤ P.totalWeight) ∧
      ¬ HasProperTotalColoring CompC7 5 ∧
      IsType1 CompC3uC4 ∧ IsType1 (⊤ : SimpleGraph (Fin 7))) := by
  refine ⟨?_, ?_, fun G _ => n7_regular_degree_even G, ?_⟩
  · obtain ⟨-, he, hr, hc, ha, hf, ht⟩ := m8_stratum_iv_witness
    exact ⟨he, hr, hc, ha, hf, ht⟩
  · obtain ⟨-, he, hr, hc, ha, hf, ht⟩ := prismL10_stratum_iii_witness
    exact ⟨he, hr, hc, ha, hf, ht⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := n7_all_six_regular_zero_lp_gap
    exact ⟨h0, h1, h2, h3, compC7_fractional_gt_five.2.2.2, h4, h5⟩

section Peel

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Paper, Theorem on independent-seed peel certificates. -/
theorem paper_peel :
    (∀ A : Finset V, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → ∀ q : ℕ,
      (Nonempty (IndependentSeedPeelCertificate G A q) ↔
        IsStrictFDegenerate G Aᶜ (fun v => q - G.degree v))) ∧
    (∀ A : Finset V, Nonempty (IndependentSeedPeelCertificate G A (G.maxDegree + 1)) →
      CoreIsBipartite G) ∧
    (∀ (m : ℕ) (cyc : Fin (2 * m + 1) → V),
      (∀ i, cyc i ∈ maxDegVerts G) →
      (∀ i : Fin (2 * m + 1), G.Adj (cyc i)
        (cyc ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos (2 * m))⟩)) →
      ∀ A : Finset V, IsEmpty (IndependentSeedPeelCertificate G A (G.maxDegree + 1))) :=
  ⟨fun _ hA q => independentSeedPeel_iff_strictFDegenerate G hA q,
    fun _ hcert => independentSeedPeel_core_bipartite G hcert,
    fun _ cyc hmax hadj A => no_independentSeedPeel_of_maxDeg_odd_cycle G cyc hmax hadj A⟩

/-- Paper, Proposition on peel certificates of regular graphs. -/
theorem paper_peel_regular [Nonempty V] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    ((∃ A : Finset V, Nonempty (IndependentSeedPeelCertificate G A (r + 1))) ↔
      Nonempty (G.Coloring (Fin 2))) ∧
    (G.Connected → ∀ (col : G.Coloring (Fin 2)) (A : Finset V),
      (Nonempty (IndependentSeedPeelCertificate G A (r + 1)) ↔
        (A = Finset.univ.filter (fun v => col v = ⟨0, Nat.zero_lt_two⟩) ∨
         A = Finset.univ.filter (fun v => col v = ⟨1, Nat.one_lt_two⟩)))) :=
  ⟨regular_independentSeedPeel_iff_bipartite G hreg,
    fun hconn col A => connected_regular_bipartite_seeds_unique G hconn hreg col A⟩

end Peel

/-- Paper, Corollary on odd cycles and complete graphs. -/
theorem paper_peel_odd_cycle_complete :
    (∀ m : ℕ, 1 ≤ m → ∀ A : Finset (Fin (2 * m + 1)),
      IsEmpty (IndependentSeedPeelCertificate (OddCycle m) A ((OddCycle m).maxDegree + 1))) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ A : Finset (Fin n),
      IsEmpty (IndependentSeedPeelCertificate (⊤ : SimpleGraph (Fin n)) A
        ((⊤ : SimpleGraph (Fin n)).maxDegree + 1))) :=
  ⟨fun _ hm A => oddCycle_no_independentSeedPeel hm A,
    fun _ hn A => completeGraph_no_independentSeedPeel hn A⟩

section Aux

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Paper, Proposition on counts in the auxiliary class and the star case. -/
theorem paper_aux_counts {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ} {v₀ : V}
    {J : Finset H.edgeSet} (hmem : IsAuxiliaryClassMember H D v₀ J) :
    H.degree v₀ + (auxMatching H v₀ J).card = D ∧
    Fintype.card V = 1 + H.degree v₀ + 2 * (auxMatching H v₀ J).card ∧
    ((auxMatching H v₀ J).card = 0 → ∀ (k : ℕ) (c : H.edgeSet → Fin k),
      IsProperEdgeColoring H k c → IsRainbowOn H k J c) :=
  ⟨aux_card_matching hmem, aux_card_verts_eq hmem,
    fun hp0 _ _ hc => aux_p_zero_rainbow_of_edgeColoring hmem hp0 hc⟩

/-- Paper, Proposition on edge-monotonicity of rainbow colorings in the auxiliary class. -/
theorem paper_aux_monotone {H₁ H₂ : SimpleGraph V} [DecidableRel H₁.Adj]
    [DecidableRel H₂.Adj] {D k : ℕ} {v₀ : V} {J₁ : Finset H₁.edgeSet}
    (hle : H₁ ≤ H₂) (hmem₁ : IsAuxiliaryClassMember H₁ D v₀ J₁)
    (hΔ₂ : H₂.maxDegree ≤ D) (hstar_eq : ∀ w : V, H₂.Adj v₀ w → H₁.Adj v₀ w) :
    let liftE : H₁.edgeSet → H₂.edgeSet := fun e => ⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩
    let J₂ : Finset H₂.edgeSet := J₁.image liftE
    IsAuxiliaryClassMember H₂ D v₀ J₂ ∧
      ((∃ c₂ : H₂.edgeSet → Fin k, IsProperEdgeColoring H₂ k c₂ ∧ IsRainbowOn H₂ k J₂ c₂) →
       (∃ c₁ : H₁.edgeSet → Fin k, IsProperEdgeColoring H₁ k c₁ ∧ IsRainbowOn H₁ k J₁ c₁)) :=
  aux_edge_monotonicity hle hmem₁ hΔ₂ hstar_eq

end Aux

/-- A 4-cycle in `G_Δ^*`. -/
theorem gDeltaStar_contains_four_cycle {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ a b c d : GDeltaVert Δ, a ≠ c ∧ b ≠ d ∧
      (GDeltaStar Δ).Adj a b ∧ (GDeltaStar Δ).Adj b c ∧
      (GDeltaStar Δ).Adj c d ∧ (GDeltaStar Δ).Adj d a := by
  refine ⟨.priv ⟨0, by omega⟩ ⟨0, by omega⟩,
    .term ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp),
    .priv ⟨0, by omega⟩ ⟨1, by omega⟩,
    .term ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl

/-- Paper, Theorem on the family `G_Δ^*`. -/
theorem paper_gDeltaStar {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    Fintype.card (GDeltaVert Δ) = (Δ + 1) * (2 * Δ - 1) ∧
    (GDeltaStar Δ).IsRegularOfDegree Δ ∧
    (GDeltaStar Δ).Connected ∧
    (∀ u v w : GDeltaVert Δ, ¬ ((GDeltaStar Δ).Adj u v ∧ (GDeltaStar Δ).Adj v w ∧
      (GDeltaStar Δ).Adj u w)) ∧
    (∃ a b c d : GDeltaVert Δ, a ≠ c ∧ b ≠ d ∧
      (GDeltaStar Δ).Adj a b ∧ (GDeltaStar Δ).Adj b c ∧
      (GDeltaStar Δ).Adj c d ∧ (GDeltaStar Δ).Adj d a) ∧
    IsType1 (GDeltaStar Δ) ∧
    FracTotalEq (GDeltaStar Δ) ((Δ : ℚ) + 1) ∧
    (∀ φ : TotalElem (GDeltaStar Δ) → Fin (Δ + 1),
      IsProperTotalColoring (GDeltaStar Δ) (Δ + 1) φ →
      ∃ cStar : Fin (Δ + 1),
        (∀ i r, φ (Sum.inl (.priv i r)) = cStar) ∧
        (∀ i j hne, φ (Sum.inr (crossEdge i j hne)) = cStar) ∧
        2 * (colorClass (GDeltaStar Δ) φ cStar).card = (Δ + 1) * (3 * Δ - 2) ∧
        (∀ γ : Fin (Δ + 1), γ ≠ cStar →
          (colorClass (GDeltaStar Δ) φ γ).card = Δ * (Δ + 1)) ∧
        (∀ γ : Fin (Δ + 1), γ ≠ cStar →
          (colorClass (GDeltaStar Δ) φ γ).card + 2 ≤
            (colorClass (GDeltaStar Δ) φ cStar).card)) ∧
    (¬ ∃ φ : TotalElem (GDeltaStar Δ) → Fin (Δ + 1),
      IsEquitableTotalColoring (GDeltaStar Δ) (Δ + 1) φ) ∧
    ¬ HasListTotalColoring (GDeltaStar Δ) (Δ + 1) :=
  ⟨card_gDeltaVert (by omega), gDeltaStar_isRegularOfDegree hΔ, gDeltaStar_connected hΔ,
    gDeltaStar_triangle_free, gDeltaStar_contains_four_cycle hΔ, gDeltaStar_type1 hΔ,
    gDeltaStar_chi_f_eq hΔ, fun _ hφ => gDeltaStar_forced_profile hΔ hφ,
    gDeltaStar_no_equitable_coloring hΔ, gDeltaStar_not_list_total_colorable hΔ⟩

/-! ## Sanity checks of the definitions printed in the paper -/

theorem sanity_mobiusChiF_five : mobiusChiF 5 = 25 / 6 := by norm_num [mobiusChiF]

theorem sanity_mobiusChiF_ten : mobiusChiF 10 = 4 := by norm_num [mobiusChiF]

theorem sanity_card_gDeltaVert_three : Fintype.card (GDeltaVert 3) = 20 :=
  gDeltaStar_three_profile.1

theorem sanity_alphaTotal_mobius_four : alphaTotal (MobiusLadder 4) = 5 :=
  m8_stratum_iv_witness.2.2.2.2.1

end VizingTotal
