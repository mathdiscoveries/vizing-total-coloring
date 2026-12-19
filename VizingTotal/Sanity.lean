/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import VizingTotal
import Mathlib.Tactic
@[expose] public section
namespace VizingTotal

set_option linter.unusedVariables false

/-! # Sanity checks for `VizingTotal`

`NonVacuityWitnesses`: concrete instances satisfying the hypotheses of each Challenge theorem.
`DefinitionTests`: one affirmative and one negative small fact per library definition. -/

section NonVacuityWitnesses

theorem C4SplitFactor_loopless_nonvacuous : ∃ (n : ℕ), True := ⟨4, trivial⟩
theorem C4SplitFactor_symm_nonvacuous : ∃ (n : ℕ), True := ⟨4, trivial⟩
theorem CompleteBipartite_loopless_nonvacuous : ∃ (n : ℕ), True := ⟨3, trivial⟩
theorem CompleteBipartite_symm_nonvacuous : ∃ (n : ℕ), True := ⟨3, trivial⟩
theorem CrownGraph_loopless_nonvacuous : ∃ (n : ℕ), True := ⟨3, trivial⟩
theorem CrownGraph_symm_nonvacuous : ∃ (n : ℕ), True := ⟨3, trivial⟩
theorem GDeltaStar_loopless_nonvacuous : ∃ (Δ : ℕ), True := ⟨3, trivial⟩
theorem GDeltaStar_symm_nonvacuous : ∃ (Δ : ℕ), True := ⟨3, trivial⟩
theorem HDeltaStar_loopless_nonvacuous : ∃ (Δ : ℕ), True := ⟨3, trivial⟩
theorem HDeltaStar_symm_nonvacuous : ∃ (Δ : ℕ), True := ⟨3, trivial⟩
theorem KBi_loopless_nonvacuous : ∃ (a : ℕ) (b : ℕ), True := ⟨1, 2, trivial⟩
theorem KBi_symm_nonvacuous : ∃ (a : ℕ) (b : ℕ), True := ⟨1, 2, trivial⟩
theorem MobiusLadder_symm_nonvacuous : ∃ (k : ℕ), True := ⟨4, trivial⟩
theorem PrismGraph_symm_nonvacuous : ∃ (n : ℕ), True := ⟨3, trivial⟩
theorem bitGraph_loopless_nonvacuous : ∃ (n : ℕ) (mask : ℕ), True := ⟨4, 30, trivial⟩
theorem bitGraph_symm_nonvacuous : ∃ (n : ℕ) (mask : ℕ), True := ⟨4, 30, trivial⟩

theorem connected_iff_of_iso_nonvacuous : ∃ (V : Type) (W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H), True :=
  ⟨Fin 8, Fin 8, MobiusLadder 4, MobiusLadder 4, SimpleGraph.Iso.refl, trivial⟩

theorem gDeltaVertEquiv_left_nonvacuous : ∃ (Δ : ℕ), True := ⟨3, trivial⟩
theorem gDeltaVertEquiv_right_nonvacuous : ∃ (Δ : ℕ), True := ⟨3, trivial⟩
theorem hDeltaVert_left_nonvacuous : ∃ (Δ : ℕ), True := ⟨3, trivial⟩
theorem hDeltaVert_right_nonvacuous : ∃ (Δ : ℕ), True := ⟨3, trivial⟩

theorem mapEdgeIso_invFun_mem_nonvacuous : ∃ (V : Type) (W : Type) (inst : Fintype V) (inst : DecidableEq V) (inst : Fintype W) (inst : DecidableEq W) (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) (ed : ↑H.edgeSet), True :=
  ⟨Fin 5, Fin 5, inferInstance, inferInstance, inferInstance, inferInstance, auxCexGraph,
    auxCexGraph, SimpleGraph.Iso.refl, cexE01, trivial⟩

theorem mapEdgeIso_left_nonvacuous : ∃ (V : Type) (W : Type) (inst : Fintype V) (inst : DecidableEq V) (inst : Fintype W) (inst : DecidableEq W) (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) (ed : ↑G.edgeSet), True :=
  ⟨Fin 5, Fin 5, inferInstance, inferInstance, inferInstance, inferInstance, auxCexGraph,
    auxCexGraph, SimpleGraph.Iso.refl, cexE01, trivial⟩

theorem mapEdgeIso_right_nonvacuous : ∃ (V : Type) (W : Type) (inst : Fintype V) (inst : DecidableEq V) (inst : Fintype W) (inst : DecidableEq W) (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) (ed : ↑H.edgeSet), True :=
  ⟨Fin 5, Fin 5, inferInstance, inferInstance, inferInstance, inferInstance, auxCexGraph,
    auxCexGraph, SimpleGraph.Iso.refl, cexE13, trivial⟩

theorem mapEdgeIso_toFun_mem_nonvacuous : ∃ (V : Type) (W : Type) (inst : Fintype V) (inst : DecidableEq V) (inst : Fintype W) (inst : DecidableEq W) (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) (ed : ↑G.edgeSet), True :=
  ⟨Fin 5, Fin 5, inferInstance, inferInstance, inferInstance, inferInstance, auxCexGraph,
    auxCexGraph, SimpleGraph.Iso.refl, cexE13, trivial⟩

theorem paper_aux_counts_nonvacuous : ∃ (V : Type) (inst : Fintype V) (inst_1 : DecidableEq V) (H : SimpleGraph V) (inst_2 : DecidableRel H.Adj) (D : ℕ) (v₀ : V) (J : Finset ↑H.edgeSet) (_ : VizingTotal.IsAuxiliaryClassMember H D v₀ J), True :=
  ⟨Fin 5, inferInstance, inferInstance, auxCexGraph, inferInstance, 3, 0, auxCexJ,
    auxCex_isMember, trivial⟩

theorem paper_aux_monotone_nonvacuous : ∃ (V : Type) (inst : Fintype V) (inst_1 : DecidableEq V) (H₁ : SimpleGraph V) (H₂ : SimpleGraph V) (inst_2 : DecidableRel H₁.Adj) (inst_3 : DecidableRel H₂.Adj) (D : ℕ) (k : ℕ) (v₀ : V) (J₁ : Finset ↑H₁.edgeSet) (_ : H₁ ≤ H₂) (_ : VizingTotal.IsAuxiliaryClassMember H₁ D v₀ J₁) (_ : H₂.maxDegree ≤ D) (_ : ∀ (w : V), H₂.Adj v₀ w → H₁.Adj v₀ w), True :=
  ⟨Fin 5, inferInstance, inferInstance, auxCexGraph, auxCexGraph, inferInstance, inferInstance,
    3, 4, 0, auxCexJ, le_rfl, auxCex_isMember, auxCex_isMember.maxDegree_bound,
    fun _ h => h, trivial⟩

theorem paper_clique_nonvacuous : ∃ (V : Type) (inst : Fintype V) (inst : DecidableEq V) (G : SimpleGraph V) (inst : DecidableRel G.Adj) (_ : Nonempty V), True :=
  ⟨Fin 10, inferInstance, inferInstance, PetersenGraph, inferInstance, ⟨0⟩, trivial⟩

theorem paper_conformable_nonvacuous : ∃ (V : Type) (inst : Fintype V) (inst_1 : DecidableEq V) (G : SimpleGraph V) (inst_2 : DecidableRel G.Adj) (_ : VizingTotal.IsType1 G), True :=
  ⟨Fin 7, inferInstance, inferInstance, CompC3uC4, inferInstance, compC3uC4_isType1.2, trivial⟩

theorem paper_deficiency_dual_nonvacuous : ∃ (V : Type) (inst : Fintype V) (inst : DecidableEq V) (G : SimpleGraph V) (inst : DecidableRel G.Adj) (_ : Nonempty V), True :=
  ⟨Fin 5, inferInstance, inferInstance, auxCexGraph, inferInstance, ⟨0⟩, trivial⟩

theorem paper_fanpeel_full_nonvacuous : ∃ (V : Type) (inst : Fintype V) (inst : DecidableEq V) (H : SimpleGraph V) (inst : DecidableRel H.Adj) (D : ℕ) (_ : 3 ≤ D), True :=
  ⟨Fin 5, inferInstance, inferInstance, auxCexGraph, inferInstance, 3, le_rfl, trivial⟩

theorem paper_gDeltaStar_nonvacuous : ∃ (Δ : ℕ) (_ : 3 ≤ Δ), True := ⟨3, le_rfl, trivial⟩
theorem paper_gDeltaStar_equitable_nonvacuous : ∃ (Δ : ℕ) (_ : 3 ≤ Δ), True := ⟨3, le_rfl, trivial⟩
theorem paper_hDeltaStar_nonvacuous : ∃ (Δ : ℕ) (_ : 3 ≤ Δ), True := ⟨3, le_rfl, trivial⟩
theorem paper_mobius_nonvacuous : ∃ (k : ℕ) (_ : 2 ≤ k), True := ⟨2, le_rfl, trivial⟩

theorem paper_peel_nonvacuous : ∃ (V : Type) (inst : Fintype V) (inst : DecidableEq V) (G : SimpleGraph V) (inst : DecidableRel G.Adj), True :=
  ⟨Fin 10, inferInstance, inferInstance, PetersenGraph, inferInstance, trivial⟩

theorem paper_peel_regular_nonvacuous : ∃ (V : Type) (inst : Fintype V) (inst_1 : DecidableEq V) (G : SimpleGraph V) (inst_2 : DecidableRel G.Adj) (_ : Nonempty V) (r : ℕ) (_ : G.IsRegularOfDegree r), True :=
  ⟨Fin 10, inferInstance, inferInstance, PetersenGraph, inferInstance, ⟨0⟩, 3,
    petersen_chiEdge_chiTotal.1, trivial⟩

theorem paper_prism_nonvacuous : ∃ (n : ℕ) (_ : 3 ≤ n), True := ⟨3, le_rfl, trivial⟩

theorem paper_twofactor_nonvacuous : ∃ (n : ℕ) (_ : 3 ≤ n) (F : SimpleGraph (Fin n ⊕ Fin n)) (inst : DecidableRel F.Adj) (_ : VizingTotal.IsBipartiteTwoFactor F) (_ : VizingTotal.IsC4FreeBipartite F), True :=
  ⟨3, le_rfl, HamCycleKnn 3, inferInstance, hamCycleKnn_isTwoFactor (by norm_num),
    hamCycleKnn_isC4Free le_rfl, trivial⟩

theorem simpleGraphEquivPairs_left_nonvacuous : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), True :=
  ⟨8, MobiusLadder 4, trivial⟩
theorem simpleGraphEquivPairs_loopless_nonvacuous : ∃ (n : ℕ) (f : { p : Fin n × Fin n // ↑p.1 < ↑p.2 } → Bool), True :=
  ⟨3, fun p => decide (p.1.2.val = 2), trivial⟩
theorem simpleGraphEquivPairs_right_nonvacuous : ∃ (n : ℕ) (f : { p : Fin n × Fin n // ↑p.1 < ↑p.2 } → Bool), True :=
  ⟨3, fun p => decide (p.1.2.val = 2), trivial⟩
theorem simpleGraphEquivPairs_symm_nonvacuous : ∃ (n : ℕ) (f : { p : Fin n × Fin n // ↑p.1 < ↑p.2 } → Bool), True :=
  ⟨3, fun p => decide (p.1.2.val = 2), trivial⟩

theorem totalAdj_loopless_nonvacuous : ∃ (V : Type) (G : SimpleGraph V), True := ⟨Fin 8, MobiusLadder 4, trivial⟩
theorem totalAdj_symm_nonvacuous : ∃ (V : Type) (G : SimpleGraph V), True := ⟨Fin 8, MobiusLadder 4, trivial⟩

theorem unlabeledConnCubic8_sound_nonvacuous : ∃ (G : VizingTotal.LabeledGraph 8) (H : VizingTotal.LabeledGraph 8) (_ : (VizingTotal.graphIsoSetoid 8) G H), True :=
  ⟨⟨MobiusLadder 4⟩, ⟨MobiusLadder 4⟩, ⟨SimpleGraph.Iso.refl⟩, trivial⟩
theorem unlabeledIsType1_sound_nonvacuous : ∃ (n : ℕ) (G : VizingTotal.LabeledGraph n) (H : VizingTotal.LabeledGraph n) (_ : (VizingTotal.graphIsoSetoid n) G H), True :=
  ⟨8, ⟨MobiusLadder 4⟩, ⟨MobiusLadder 4⟩, ⟨SimpleGraph.Iso.refl⟩, trivial⟩
theorem unlabeledIsType2_sound_nonvacuous : ∃ (n : ℕ) (G : VizingTotal.LabeledGraph n) (H : VizingTotal.LabeledGraph n) (_ : (VizingTotal.graphIsoSetoid n) G H), True :=
  ⟨8, ⟨MobiusLadder 4⟩, ⟨MobiusLadder 4⟩, ⟨SimpleGraph.Iso.refl⟩, trivial⟩

theorem paper_c2n_nonvacuous : ∃ (n : ℕ) (_ : 4 ≤ n) (C : SimpleGraph (Fin n ⊕ Fin n)) (inst : DecidableRel C.Adj) (_ : VizingTotal.IsBipartiteTwoFactor C) (_ : C.Connected), True := by
  refine ⟨4, le_rfl, HamCycleKnn 4, inferInstance, hamCycleKnn_isTwoFactor (by norm_num), ?_, trivial⟩
  have a : ∀ x y, (HamCycleKnn 4).Adj x y → (HamCycleKnn 4).Reachable x y := fun x y h => h.reachable
  have r0 := a (Sum.inl 0) (Sum.inr 0) (by decide)
  have r1 := a (Sum.inl 0) (Sum.inr 1) (by decide)
  have l1 := r1.trans (a (Sum.inr 1) (Sum.inl 1) (by decide))
  have r2 := l1.trans (a (Sum.inl 1) (Sum.inr 2) (by decide))
  have l2 := r2.trans (a (Sum.inr 2) (Sum.inl 2) (by decide))
  have r3 := l2.trans (a (Sum.inl 2) (Sum.inr 3) (by decide))
  have l3 := r3.trans (a (Sum.inr 3) (Sum.inl 3) (by decide))
  have hr : ∀ v, (HamCycleKnn 4).Reachable (Sum.inl 0) v := by
    rintro (v | v) <;> fin_cases v
    all_goals first | exact SimpleGraph.Reachable.refl _ | assumption
  exact ⟨fun u v => (hr u).symm.trans (hr v)⟩

def kpsW : TotalElem (KBi 1 2) → Fin 3
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr t) => if t = 0 then 2 else 1
  | Sum.inr e => if (Sum.inr 0 : Fin 1 ⊕ Fin 2) ∈ e.1 then 1 else 2

theorem k_pred_succ_monochromatic_forcing_nonvacuous : ∃ (Δ : ℕ) (_ : 2 ≤ Δ) (C : Type) (inst : Fintype C) (inst_1 : DecidableEq C) (_ : Fintype.card C = Δ + 1) (ψ : VizingTotal.TotalElem (VizingTotal.KBi (Δ - 1) Δ) → C) (_ : VizingTotal.IsProperTotalColoringIn (VizingTotal.KBi (Δ - 1) Δ) ψ), True := by
  refine ⟨2, le_rfl, Fin 3, inferInstance, inferInstance, by simp, kpsW, ?_, trivial⟩
  show IsProperTotalColoringIn (KBi 1 2) kpsW
  unfold IsProperTotalColoringIn
  decide

theorem vizing_fan_lemma_nonvacuous : ∃ (V : Type) (inst : Fintype V) (inst : DecidableEq V) (H : SimpleGraph V) (inst : DecidableRel H.Adj) (k : ℕ) (φ : ↑H.edgeSet → Option (Fin k)) (_ : VizingTotal.IsProperPartialEdgeColoring H k φ) (v : V) (w : V) (hvw : H.Adj v w) (_ : φ ⟨s(v, w), hvw⟩ = none) (_ : ∃ (c : Fin k), VizingTotal.colorMissingAt H k φ v c) (_ : ∀ (y : V), (y = w ∨ ∃ (h : H.Adj v y), (φ ⟨s(v, y), h⟩).isSome = true) → ∃ (c : Fin k), VizingTotal.colorMissingAt H k φ y c), True :=
  ⟨Fin 2, inferInstance, inferInstance, ⊤, inferInstance, 2, fun _ => none,
    fun _ _ _ _ c h => by simp at h, 0, 1, by decide, rfl,
    ⟨0, fun _ _ h => by simp at h⟩, fun _ _ => ⟨0, fun _ _ h => by simp at h⟩, trivial⟩

theorem paper_forestpeel_nonvacuous : ∃ (V : Type) (inst : Fintype V) (inst_1 : DecidableEq V) (H : SimpleGraph V) (inst_2 : DecidableRel H.Adj) (D : ℕ) (v₀ : V) (J : Finset ↑H.edgeSet) (_ : VizingTotal.IsAuxiliaryClassMember H D v₀ J) (x₁ : V) (y₁ : V) (hxy : H.Adj x₁ y₁) (e₂ : ↑H.edgeSet) (_ : ⟨s(x₁, y₁), hxy⟩ ≠ e₂) (_ : VizingTotal.auxMatching H v₀ J = {⟨s(x₁, y₁), hxy⟩, e₂}) (M₁' : Finset ↑H.edgeSet) (_ : VizingTotal.IsMaximalMatchingAvoiding H {v₀, x₁, y₁} {e₂} M₁'), True := by
  -- `bitGraph 7 1182211`: edges 01, 02, 34, 56, 15, 26 (pairBit 0, 1, 9, 20, 11, 17).
  refine ⟨Fin 7, inferInstance, inferInstance, bitGraph 7 1182211, inferInstance, 4, 0,
    {⟨s(0, 1), of_decide_eq_true rfl⟩, ⟨s(0, 2), of_decide_eq_true rfl⟩, ⟨s(3, 4), of_decide_eq_true rfl⟩, ⟨s(5, 6), of_decide_eq_true rfl⟩},
    ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩, 3, 4, by decide,
    ⟨s(5, 6), of_decide_eq_true rfl⟩, by decide, by decide,
    {⟨s(1, 5), of_decide_eq_true rfl⟩, ⟨s(2, 6), of_decide_eq_true rfl⟩}, ?_, trivial⟩
  rotate_left
  · refine ⟨by unfold IsEdgeMatching; decide, by decide, by decide, ?_⟩
    intro u v _ hu _ _
    left
    fin_cases u
    all_goals first
      | exact (hu (by decide)).elim
      | exact ⟨⟨s(1, 5), of_decide_eq_true rfl⟩, by decide, by decide⟩
      | exact ⟨⟨s(2, 6), of_decide_eq_true rfl⟩, by decide, by decide⟩
  intro v hne
  fin_cases v
  · exact absurd rfl hne
  · exact ⟨⟨s(0, 1), of_decide_eq_true rfl⟩, by decide, fun e he => by revert e he; decide⟩
  · exact ⟨⟨s(0, 2), of_decide_eq_true rfl⟩, by decide, fun e he => by revert e he; decide⟩
  · exact ⟨⟨s(3, 4), of_decide_eq_true rfl⟩, by decide, fun e he => by revert e he; decide⟩
  · exact ⟨⟨s(3, 4), of_decide_eq_true rfl⟩, by decide, fun e he => by revert e he; decide⟩
  · exact ⟨⟨s(5, 6), of_decide_eq_true rfl⟩, by decide, fun e he => by revert e he; decide⟩
  · exact ⟨⟨s(5, 6), of_decide_eq_true rfl⟩, by decide, fun e he => by revert e he; decide⟩

end NonVacuityWitnesses

section DefinitionTests

theorem mobiusLadder_two_adj_zero_one : (MobiusLadder 2).Adj 0 1 := by decide
theorem mobiusLadder_two_not_adj_zero_zero : ¬ (MobiusLadder 2).Adj 0 0 := by decide

theorem sanity_TotalElem_pos : Fintype.card (TotalElem (⊤ : SimpleGraph (Fin 3))) = 6 := by decide
theorem sanity_TotalElem_neg : Fintype.card (TotalElem (⊤ : SimpleGraph (Fin 3))) ≠ 3 := by decide

theorem sanity_totalAdj_pos : totalAdj (⊤ : SimpleGraph (Fin 3)) (Sum.inl 0)
    (Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩) := by
  show (0 : Fin 3) ∈ s((0 : Fin 3), 1); decide
theorem sanity_totalAdj_neg : ¬ totalAdj (⊤ : SimpleGraph (Fin 3)) (Sum.inl 2)
    (Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩) := by
  show (2 : Fin 3) ∉ s((0 : Fin 3), 1); decide

theorem sanity_TotalGraph_pos : (TotalGraph (⊤ : SimpleGraph (Fin 3))).Adj
    (Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩) (Sum.inr ⟨s(1, 2), of_decide_eq_true rfl⟩) := by
  decide
theorem sanity_TotalGraph_neg : ¬ (TotalGraph (⊤ : SimpleGraph (Fin 3))).Adj
    (Sum.inl 2) (Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩) := by
  decide

theorem sanity_IsTotalIndep_pos : IsTotalIndep (⊤ : SimpleGraph (Fin 3))
    {Sum.inl 2, Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩} := by decide
theorem sanity_IsTotalIndep_neg : ¬ IsTotalIndep (⊤ : SimpleGraph (Fin 3))
    {Sum.inl 0, Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩} := by decide

theorem sanity_indepVerts_pos : indepVerts (⊤ : SimpleGraph (Fin 3))
    {Sum.inl 2, Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩} = {2} := by decide
theorem sanity_indepVerts_neg : indepVerts (⊤ : SimpleGraph (Fin 3))
    {Sum.inl 2, Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩} ≠ {0} := by decide

theorem sanity_indepEdges_pos : indepEdges (⊤ : SimpleGraph (Fin 3))
    {Sum.inl 2, Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩} = {⟨s(0, 1), of_decide_eq_true rfl⟩} := by
  decide
theorem sanity_indepEdges_neg : indepEdges (⊤ : SimpleGraph (Fin 3))
    {Sum.inl 2, Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩} ≠ ∅ := by decide

theorem sanity_alphaTotal_pos : alphaTotal (⊤ : SimpleGraph (Fin 3)) = 2 := by decide
theorem sanity_alphaTotal_neg : alphaTotal (⊤ : SimpleGraph (Fin 3)) ≠ 3 := by decide

theorem sanity_IsTotalClique_pos : IsTotalClique (⊤ : SimpleGraph (Fin 3))
    {Sum.inl 0, Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩, Sum.inr ⟨s(0, 2), of_decide_eq_true rfl⟩} := by
  decide
theorem sanity_IsTotalClique_neg : ¬ IsTotalClique (⊤ : SimpleGraph (Fin 3))
    {Sum.inl 2, Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩} := by decide

theorem sanity_omegaTotal_pos : omegaTotal (⊤ : SimpleGraph (Fin 3)) = 3 := by decide
theorem sanity_omegaTotal_neg : omegaTotal (⊤ : SimpleGraph (Fin 3)) ≠ 4 := by decide

theorem sanity_IsProperTotalColoring_pos : IsProperTotalColoring (⊤ : SimpleGraph (Fin 2)) 3
    (Sum.elim Fin.castSucc fun _ => 2) := by
  unfold IsProperTotalColoring; decide
theorem sanity_IsProperTotalColoring_neg : ¬ IsProperTotalColoring (⊤ : SimpleGraph (Fin 2)) 3
    (fun _ => 0) := by
  unfold IsProperTotalColoring; decide

theorem sanity_HasProperTotalColoring_pos : HasProperTotalColoring T2_K2 3 :=
  t2_K2_props.2.2.2.1.1
theorem sanity_HasProperTotalColoring_neg : ¬ HasProperTotalColoring T2_K2 2 :=
  t2_K2_props.2.2.2.1.2 2 (by norm_num)

theorem sanity_colorClass_pos : colorClass (⊤ : SimpleGraph (Fin 2))
    (Sum.elim Fin.castSucc fun _ => 2 : TotalElem (⊤ : SimpleGraph (Fin 2)) → Fin 3) 2 =
      {Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩} := by decide
theorem sanity_colorClass_neg : colorClass (⊤ : SimpleGraph (Fin 2))
    (Sum.elim Fin.castSucc fun _ => 2 : TotalElem (⊤ : SimpleGraph (Fin 2)) → Fin 3) 0 ≠
      {Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩} := by decide

theorem sanity_IsType1_pos : IsType1 (⊤ : SimpleGraph (Fin 3)) := completeGraph_odd_isType1 1
theorem sanity_IsType1_neg : ¬ IsType1 T2_K2 := t2_K2_props.2.2.1.1

theorem sanity_IsType2_pos : IsType2 T2_K2 := t2_K2_props.2.2.1
theorem sanity_IsType2_neg : ¬ IsType2 (⊤ : SimpleGraph (Fin 3)) :=
  fun h => h.1 (completeGraph_odd_isType1 1)

theorem sanity_deficiency_pos : deficiency auxCexGraph = 1 := by decide
theorem sanity_deficiency_neg : deficiency (⊤ : SimpleGraph (Fin 3)) ≠ 1 := by decide

theorem sanity_IsStarSaturated_pos : IsStarSaturated (⊤ : SimpleGraph (Fin 2))
    {Sum.inr ⟨s(0, 1), of_decide_eq_true rfl⟩} := by
  unfold IsStarSaturated; decide
theorem sanity_IsStarSaturated_neg : ¬ IsStarSaturated (⊤ : SimpleGraph (Fin 2)) {Sum.inl 0} := by
  unfold IsStarSaturated; decide

theorem sanity_IsConformable_pos : IsConformable T2_C4 := t2_C4_props.2.2.2.2.2
theorem sanity_IsConformable_neg : ¬ IsConformable T2_K2 := t2_K2_props.2.2.2.2.2

theorem sanity_FractionalTotalColoring_pos :
    ∃ P : FractionalTotalColoring T2_K2, P.totalWeight = 3 := t2_K2_props.2.1.1
theorem sanity_FractionalTotalColoring_neg :
    ¬ ∃ P : FractionalTotalColoring T2_K2, P.totalWeight < 3 :=
  fun ⟨P, h⟩ => absurd (t2_K2_props.2.1.2 P) (not_le.mpr h)

theorem sanity_FractionalTotalColoring_totalWeight_pos :
    (FractionalTotalColoring.ofProperTotalColoring _ sanity_IsProperTotalColoring_pos).totalWeight = 3 := by
  rw [FractionalTotalColoring.totalWeight_ofProperTotalColoring]; norm_num
theorem sanity_FractionalTotalColoring_totalWeight_neg :
    (FractionalTotalColoring.ofProperTotalColoring _ sanity_IsProperTotalColoring_pos).totalWeight ≠ 2 := by
  rw [FractionalTotalColoring.totalWeight_ofProperTotalColoring]; norm_num

theorem sanity_FracTotalEq_pos : FracTotalEq T2_K2 3 := t2_K2_props.2.1
theorem sanity_FracTotalEq_neg : ¬ FracTotalEq T2_K2 2 := by
  intro h
  obtain ⟨P, hP⟩ := h.1
  have := t2_K2_props.2.1.2 P
  rw [hP] at this; norm_num at this

theorem sanity_ChiTotalEq_pos : ChiTotalEq T2_K2 3 := t2_K2_props.2.2.2.1
theorem sanity_ChiTotalEq_neg : ¬ ChiTotalEq T2_K2 4 :=
  fun h => h.2 3 (by norm_num) t2_K2_props.2.2.2.1.1

theorem sanity_ZeroRoundingGap_pos : ZeroRoundingGap T2_K2 := t2_K2_props.2.2.2.2.1
theorem sanity_ZeroRoundingGap_neg : ¬ ZeroRoundingGap (MobiusLadder 4) := by
  rintro ⟨q, k, hq, hk, hceil⟩
  have hf4 : FracTotalEq (MobiusLadder 4) 4 := cubic_eight_five_classes.2.2.2
  have hq4 : q = 4 := by
    obtain ⟨P, hP⟩ := hq.1
    obtain ⟨P', hP'⟩ := hf4.1
    have h1 := hq.2 P'
    have h2 := hf4.2 P
    rw [hP'] at h1; rw [hP] at h2
    linarith
  have hk5 : k = 5 := by
    have : Nonempty (Fin (2 * 4)) := ⟨⟨0, by norm_num⟩⟩
    have h5 := chiTotalEq_of_isType2 (MobiusLadder 4) (mobiusLadder_isType2 (by norm_num))
    rw [mobiusLadder_maxDegree (by norm_num)] at h5
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h5.2 k hlt hk.1
    · exact hk.2 5 hlt h5.1
  subst hq4; subst hk5
  norm_num at hceil

theorem sanity_CompleteBipartite_pos : (CompleteBipartite 3).Adj (Sum.inl 0) (Sum.inr 2) := by decide
theorem sanity_CompleteBipartite_neg : ¬ (CompleteBipartite 3).Adj (Sum.inl 0) (Sum.inl 2) := by decide

theorem sanity_CrownGraph_pos : (CrownGraph 3).Adj (Sum.inl 0) (Sum.inr 1) := by decide
theorem sanity_CrownGraph_neg : ¬ (CrownGraph 3).Adj (Sum.inl 0) (Sum.inr 0) := by decide

theorem sanity_IsBipartiteParts_pos : IsBipartiteParts (CompleteBipartite 2) := by
  unfold IsBipartiteParts; decide
theorem sanity_IsBipartiteParts_neg : ¬ IsBipartiteParts (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)) := by
  unfold IsBipartiteParts; decide

theorem sanity_OddCycle_pos : (OddCycle 2).Adj 0 4 := by decide
theorem sanity_OddCycle_neg : ¬ (OddCycle 2).Adj 0 2 := by decide

theorem sanity_mobiusChiF_pos : mobiusChiF 5 = 25 / 6 := by norm_num [mobiusChiF]
theorem sanity_mobiusChiF_neg : mobiusChiF 4 ≠ 5 := by norm_num [mobiusChiF]

theorem sanity_T2_K2_pos : IsType2 T2_K2 := t2_K2_props.2.2.1
theorem sanity_T2_K2_neg : ¬ IsConformable T2_K2 := t2_K2_props.2.2.2.2.2
theorem sanity_T2_C4_pos : ChiTotalEq T2_C4 4 := t2_C4_props.2.2.2.1
theorem sanity_T2_C4_neg : ¬ IsType1 T2_C4 := t2_C4_props.2.2.1.1
theorem sanity_T2_K4_pos : ChiTotalEq T2_K4 5 := t2_K4_props.2.2.2.1
theorem sanity_T2_K4_neg : ¬ IsConformable T2_K4 := t2_K4_props.2.2.2.2.2
theorem sanity_T2_C5_pos : FracTotalEq T2_C5 (10 / 3) := t2_C5_props.2.1
theorem sanity_T2_C5_neg : ¬ IsType1 T2_C5 := t2_C5_props.2.2.1.1
theorem sanity_T2_K33MinusE_pos : IsConformable T2_K33MinusE := t2_K33MinusE_props.2.2.2.2
theorem sanity_T2_K33MinusE_neg : ¬ IsType1 T2_K33MinusE := t2_K33MinusE_props.2.1.1
theorem sanity_T2_K33_pos : ChiTotalEq T2_K33 5 := t2_K33_props.2.2.2.1
theorem sanity_T2_K33_neg : ¬ IsConformable T2_K33 := t2_K33_props.2.2.2.2.2
theorem sanity_T2_K6MinusK13K2_pos : IsConformable T2_K6MinusK13K2 := t2_K6MinusK13K2_props.2.2.2.2
theorem sanity_T2_K6MinusK13K2_neg : ¬ IsType1 T2_K6MinusK13K2 := t2_K6MinusK13K2_props.2.1.1
theorem sanity_T2_K6MinusE_pos : ChiTotalEq T2_K6MinusE 7 := t2_K6MinusE_props.2.2.1
theorem sanity_T2_K6MinusE_neg : ¬ IsConformable T2_K6MinusE := t2_K6MinusE_props.2.2.2.2
theorem sanity_T2_K6_pos : IsType2 T2_K6 := t2_K6_props.2.2.1
theorem sanity_T2_K6_neg : ¬ IsType1 T2_K6 := t2_K6_props.2.2.1.1

theorem sanity_pairBit_pos : pairBit 1 3 = 4 := by decide
theorem sanity_pairBit_neg : pairBit 3 1 ≠ 3 := by decide

theorem sanity_bitAdj_pos : bitAdj 1 0 1 = true := by decide
theorem sanity_bitAdj_neg : bitAdj 1 0 2 ≠ true := by decide

theorem sanity_bitGraph_pos : (bitGraph 4 30).Adj 0 2 := by decide
theorem sanity_bitGraph_neg : ¬ (bitGraph 4 30).Adj 0 1 := by decide

theorem sanity_LabeledGraph_pos : Fintype.card (LabeledGraph 2) = 2 := by
  rw [Fintype.card_congr (labeledGraphEquivPairs 2)]; decide
theorem sanity_LabeledGraph_neg : Fintype.card (LabeledGraph 3) ≠ 4 := by
  rw [Fintype.card_congr (labeledGraphEquivPairs 3)]; decide

theorem sanity_graphIsoSetoid_pos : Quotient.mk (graphIsoSetoid 2) ⟨T2_K2⟩ =
    Quotient.mk (graphIsoSetoid 2) ⟨⊤⟩ :=
  Quotient.sound ⟨by rw [t2_K2_props.1]⟩
theorem sanity_graphIsoSetoid_neg : Quotient.mk (graphIsoSetoid 2) ⟨⊤⟩ ≠
    Quotient.mk (graphIsoSetoid 2) ⟨⊥⟩ := by
  intro h
  obtain ⟨e⟩ := Quotient.exact h
  have := e.map_adj_iff (v := 0) (w := 1)
  simp at this

theorem sanity_UnlabeledGraph_pos : Fintype.card (UnlabeledGraph 2) = 2 := census_n2.1
theorem sanity_UnlabeledGraph_neg : Fintype.card (UnlabeledGraph 2) ≠ 1 := by
  rw [census_n2.1]; decide

theorem sanity_UnlabeledConnected_pos :
    UnlabeledConnected (Quotient.mk (graphIsoSetoid 2) ⟨bitGraph 2 1⟩) :=
  show (bitGraph 2 1).Connected from (checkConnected_iff (by norm_num)).mp (by decide)
theorem sanity_UnlabeledConnected_neg :
    ¬ UnlabeledConnected (Quotient.mk (graphIsoSetoid 2) ⟨bitGraph 2 0⟩) := fun h =>
  absurd ((checkConnected_iff (n := 2) (mask := 0) (by norm_num)).mpr h) (by decide)

theorem sanity_UnlabeledIsType1_pos :
    UnlabeledIsType1 (Quotient.mk (graphIsoSetoid 3) ⟨⊤⟩) :=
  (@isType1_iff_of_iso _ _ _ _ _ _ (⊤ : SimpleGraph (Fin 3)) inferInstance ⊤ (Classical.decRel _)
    SimpleGraph.Iso.refl).mp (completeGraph_odd_isType1 1)
theorem sanity_UnlabeledIsType1_neg :
    ¬ UnlabeledIsType1 (Quotient.mk (graphIsoSetoid 2) ⟨T2_K2⟩) := fun h =>
  t2_K2_props.2.2.1.1 ((@isType1_iff_of_iso _ _ _ _ _ _ T2_K2 inferInstance T2_K2
    (Classical.decRel _) SimpleGraph.Iso.refl).mpr h)

theorem sanity_UnlabeledIsType2_pos :
    UnlabeledIsType2 (Quotient.mk (graphIsoSetoid 2) ⟨T2_K2⟩) :=
  (@isType2_iff_of_iso _ _ _ _ _ _ T2_K2 inferInstance T2_K2 (Classical.decRel _)
    SimpleGraph.Iso.refl).mp t2_K2_props.2.2.1
theorem sanity_UnlabeledIsType2_neg :
    ¬ UnlabeledIsType2 (Quotient.mk (graphIsoSetoid 3) ⟨⊤⟩) := fun h =>
  ((@isType2_iff_of_iso _ _ _ _ _ _ (⊤ : SimpleGraph (Fin 3)) inferInstance ⊤
    (Classical.decRel _) SimpleGraph.Iso.refl).mpr h).1 (completeGraph_odd_isType1 1)

theorem sanity_UnlabeledConnCubic8_pos :
    UnlabeledConnCubic8 (Quotient.mk (graphIsoSetoid 8) ⟨MobiusLadder 4⟩) := by
  refine ⟨?_, fun v => ?_⟩
  · have r1 : (MobiusLadder 4).Reachable 0 1 := (by decide : (MobiusLadder 4).Adj 0 1).reachable
    have r2 := r1.trans (by decide : (MobiusLadder 4).Adj 1 2).reachable
    have r3 := r2.trans (by decide : (MobiusLadder 4).Adj 2 3).reachable
    have r4 := r3.trans (by decide : (MobiusLadder 4).Adj 3 4).reachable
    have r5 := r4.trans (by decide : (MobiusLadder 4).Adj 4 5).reachable
    have r6 := r5.trans (by decide : (MobiusLadder 4).Adj 5 6).reachable
    have r7 := r6.trans (by decide : (MobiusLadder 4).Adj 6 7).reachable
    have hr : ∀ i : Fin (2 * 4), (MobiusLadder 4).Reachable 0 i := by
      intro i; fin_cases i
      exacts [SimpleGraph.Reachable.refl _, r1, r2, r3, r4, r5, r6, r7]
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  · convert mobiusLadder_isRegularOfDegree (k := 4) (by norm_num) v
theorem sanity_UnlabeledConnCubic8_neg :
    ¬ UnlabeledConnCubic8 (Quotient.mk (graphIsoSetoid 8) ⟨⊥⟩) := fun h => by
  have := h.1.preconnected 0 1
  rw [SimpleGraph.reachable_bot] at this
  exact absurd (congrArg Fin.val this) (by norm_num)

theorem sanity_simpleGraphOfPairs_pos : (simpleGraphOfPairs 3 fun _ => true).Adj 0 2 := by
  simp [simpleGraphOfPairs]
theorem sanity_simpleGraphOfPairs_neg :
    ¬ (simpleGraphOfPairs 3 fun p => decide (p.1.2.val = 2)).Adj 0 1 := by
  simp [simpleGraphOfPairs]

theorem sanity_simpleGraphEquivPairs_pos :
    simpleGraphEquivPairs 3 ⊤ ⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩ = true := by
  simp [simpleGraphEquivPairs]
theorem sanity_simpleGraphEquivPairs_neg :
    simpleGraphEquivPairs 3 ⊥ ⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩ ≠ true := by
  simp [simpleGraphEquivPairs]

theorem sanity_labeledGraphEquivPairs_pos :
    labeledGraphEquivPairs 3 ⟨⊤⟩ ⟨((0 : Fin 3), (2 : Fin 3)), by decide⟩ = true := by
  simp [labeledGraphEquivPairs, simpleGraphEquivPairs]
theorem sanity_labeledGraphEquivPairs_neg :
    labeledGraphEquivPairs 3 ⟨⊥⟩ ⟨((0 : Fin 3), (2 : Fin 3)), by decide⟩ ≠ true := by
  simp [labeledGraphEquivPairs, simpleGraphEquivPairs]

theorem sanity_ChiEdgeEq_pos : ChiEdgeEq PetersenGraph 4 := petersen_chiEdge_chiTotal.2.1
theorem sanity_ChiEdgeEq_neg : ¬ ChiEdgeEq PetersenGraph 3 := fun h =>
  petersen_no_three_edge_coloring h.1

theorem sanity_petersenAdj_pos : petersenAdj 0 5 := by unfold petersenAdj; decide
theorem sanity_petersenAdj_neg : ¬ petersenAdj 0 2 := by unfold petersenAdj; decide
theorem sanity_PetersenGraph_pos : PetersenGraph.Adj 5 7 := by decide
theorem sanity_PetersenGraph_neg : ¬ PetersenGraph.Adj 5 6 := by decide

theorem sanity_bridgedCubic10Adj_pos : bridgedCubic10Adj 4 9 := by unfold bridgedCubic10Adj; decide
theorem sanity_bridgedCubic10Adj_neg : ¬ bridgedCubic10Adj 4 5 := by unfold bridgedCubic10Adj; decide
theorem sanity_BridgedCubic10_pos : BridgedCubic10.Adj 8 9 := by decide
theorem sanity_BridgedCubic10_neg : ¬ BridgedCubic10.Adj 0 4 := by decide

theorem sanity_tietzeAdj_pos : tietzeAdj 0 10 := by unfold tietzeAdj; decide
theorem sanity_tietzeAdj_neg : ¬ tietzeAdj 0 5 := by unfold tietzeAdj; decide
theorem sanity_TietzeGraph_pos : TietzeGraph.Adj 10 11 := by decide
theorem sanity_TietzeGraph_neg : ¬ TietzeGraph.Adj 1 10 := by decide

/-! AuxiliaryKempe -/

theorem sanity_auxCexGraph_pos : auxCexGraph.Adj 1 3 := by decide
theorem sanity_auxCexGraph_neg : ¬ auxCexGraph.Adj 0 3 := by decide

theorem sanity_cexE01_pos : (1 : Fin 5) ∈ (cexE01 : Sym2 (Fin 5)) := by decide
theorem sanity_cexE01_neg : (3 : Fin 5) ∉ (cexE01 : Sym2 (Fin 5)) := by decide
theorem sanity_cexE02_pos : (2 : Fin 5) ∈ (cexE02 : Sym2 (Fin 5)) := by decide
theorem sanity_cexE02_neg : (1 : Fin 5) ∉ (cexE02 : Sym2 (Fin 5)) := by decide
theorem sanity_cexE13_pos : (3 : Fin 5) ∈ (cexE13 : Sym2 (Fin 5)) := by decide
theorem sanity_cexE13_neg : (2 : Fin 5) ∉ (cexE13 : Sym2 (Fin 5)) := by decide
theorem sanity_cexE14_pos : (4 : Fin 5) ∈ (cexE14 : Sym2 (Fin 5)) := by decide
theorem sanity_cexE14_neg : (3 : Fin 5) ∉ (cexE14 : Sym2 (Fin 5)) := by decide
theorem sanity_cexE23_pos : (2 : Fin 5) ∈ (cexE23 : Sym2 (Fin 5)) := by decide
theorem sanity_cexE23_neg : (4 : Fin 5) ∉ (cexE23 : Sym2 (Fin 5)) := by decide
theorem sanity_cexE34_pos : (3 : Fin 5) ∈ (cexE34 : Sym2 (Fin 5)) := by decide
theorem sanity_cexE34_neg : (0 : Fin 5) ∉ (cexE34 : Sym2 (Fin 5)) := by decide

theorem sanity_auxCexJ_pos : cexE34 ∈ auxCexJ := by decide
theorem sanity_auxCexJ_neg : cexE13 ∉ auxCexJ := by decide

theorem sanity_auxCexPsi_pos : auxCexPsi cexE14 = 3 := by decide
theorem sanity_auxCexPsi_neg : auxCexPsi cexE14 ≠ 2 := by decide

theorem sanity_auxMatching_pos : auxMatching auxCexGraph 0 auxCexJ = {cexE34} := by decide
theorem sanity_auxMatching_neg : auxMatching auxCexGraph 0 auxCexJ ≠ auxCexJ := by decide

theorem sanity_IsAuxiliaryClassMember_pos : IsAuxiliaryClassMember auxCexGraph 3 0 auxCexJ :=
  auxCex_isMember
theorem sanity_IsAuxiliaryClassMember_neg : ¬ IsAuxiliaryClassMember auxCexGraph 2 0 auxCexJ :=
  fun h => absurd h.card_distinguished (by decide)

theorem sanity_IsProperEdgeColoring_pos : IsProperEdgeColoring auxCexGraph 4 auxCexPsi :=
  auxCexPsi_proper
theorem sanity_IsProperEdgeColoring_neg :
    ¬ IsProperEdgeColoring auxCexGraph 4 (fun _ => 0) :=
  fun h => h cexE01 cexE02 (by decide) ⟨0, by decide, by decide⟩ rfl

theorem sanity_IsRainbowOn_pos : IsRainbowOn auxCexGraph 4 auxCexJ
    (fun e => if e = cexE01 then 0 else if e = cexE02 then 1 else 2) := by
  unfold IsRainbowOn; decide
theorem sanity_IsRainbowOn_neg : ¬ IsRainbowOn auxCexGraph 4 auxCexJ auxCexPsi :=
  auxCexPsi_not_rainbow

theorem sanity_IsKempeClosed_pos : IsKempeClosed auxCexGraph 4 auxCexPsi 0 1 {cexE34} := by
  refine ⟨by decide, ?_⟩
  intro e₁ he₁ e₂ hne hsh hcol
  revert e₁ he₁ e₂ hne hsh hcol; decide
theorem sanity_IsKempeClosed_neg : ¬ IsKempeClosed auxCexGraph 4 auxCexPsi 0 1 {cexE01} :=
  fun h => absurd (h.2 cexE01 (by decide) cexE02 (by decide) ⟨0, by decide, by decide⟩ (by decide))
    (by decide)

theorem sanity_kempeFlip_pos : kempeFlip auxCexPsi 0 1 {cexE34} cexE34 = 1 := by decide
theorem sanity_kempeFlip_neg : kempeFlip auxCexPsi 0 1 {cexE34} cexE01 ≠ 1 := by decide

theorem sanity_CompC7_pos : CompC7.Adj 0 2 := by decide
theorem sanity_CompC7_neg : ¬ CompC7.Adj 0 1 := by decide

theorem sanity_CompC3uC4_pos : CompC3uC4.Adj 0 3 := by decide
theorem sanity_CompC3uC4_neg : ¬ CompC3uC4.Adj 0 1 := by decide

theorem sanity_C3uC4_pos : C3uC4.Adj 0 1 := by decide
theorem sanity_C3uC4_neg : ¬ C3uC4.Adj 3 5 := by decide

theorem sanity_PrismL10_pos : PrismL10.Adj 0 5 := by decide
theorem sanity_PrismL10_neg : ¬ PrismL10.Adj 0 2 := by decide

theorem sanity_PrismGraph_pos : (PrismGraph 3).Adj 0 3 := by decide
theorem sanity_PrismGraph_neg : ¬ (PrismGraph 3).Adj 0 4 := by decide

/-! FanPeel -/

theorem sanity_IsProperPartialEdgeColoring_pos :
    IsProperPartialEdgeColoring auxCexGraph 4 (fun e => some (auxCexPsi e)) :=
  fun e₁ e₂ hne hv _ h1 h2 => auxCexPsi_proper e₁ e₂ hne hv (Option.some.inj (h1.trans h2.symm))
theorem sanity_IsProperPartialEdgeColoring_neg :
    ¬ IsProperPartialEdgeColoring auxCexGraph 4 (fun _ => some 0) :=
  fun h => h cexE01 cexE02 (by decide) ⟨0, by decide, by decide⟩ 0 rfl rfl

theorem sanity_coloredEdges_pos :
    coloredEdges auxCexGraph 4 (fun e => if e = cexE01 then some 0 else none) = {cexE01} := by
  decide
theorem sanity_coloredEdges_neg :
    coloredEdges auxCexGraph 4 (fun e => if e = cexE01 then some 0 else none) ≠ ∅ := by
  decide

theorem sanity_colorMissingAt_pos :
    colorMissingAt auxCexGraph 4 (fun e => if e = cexE01 then some 0 else none) 2 0 := by
  unfold colorMissingAt; decide
theorem sanity_colorMissingAt_neg :
    ¬ colorMissingAt auxCexGraph 4 (fun e => if e = cexE01 then some 0 else none) 0 0 := by
  unfold colorMissingAt; decide

theorem sanity_IsEdgeMatching_pos : IsEdgeMatching auxCexGraph {cexE13, cexE24} := by
  unfold IsEdgeMatching; decide
theorem sanity_IsEdgeMatching_neg : ¬ IsEdgeMatching auxCexGraph {cexE13, cexE14} := by
  unfold IsEdgeMatching; decide

theorem sanity_deleteEdges_pos : (deleteEdges auxCexGraph {cexE01}).Adj 0 2 := by decide
theorem sanity_deleteEdges_neg : ¬ (deleteEdges auxCexGraph {cexE01}).Adj 0 1 := by decide

theorem sanity_IsMaximalMatchingAvoiding_pos :
    IsMaximalMatchingAvoiding auxCexGraph {0} ∅ {cexE13, cexE24} := by
  refine ⟨by unfold IsEdgeMatching; decide, by decide, by decide, ?_⟩
  rintro u v huv hu hv -
  revert u v; decide
theorem sanity_IsMaximalMatchingAvoiding_neg :
    ¬ IsMaximalMatchingAvoiding auxCexGraph {0} ∅ {cexE13} := by
  rintro ⟨-, -, -, h4⟩
  have := h4 2 4 (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-! BipartiteTwoFactor -/

theorem sanity_IsBipartiteTwoFactor_pos : IsBipartiteTwoFactor (HamCycleKnn 3) :=
  hamCycleKnn_isTwoFactor (by norm_num)
theorem sanity_IsBipartiteTwoFactor_neg : ¬ IsBipartiteTwoFactor (CompleteBipartite 3) :=
  fun h => absurd (h.2 (Sum.inl 0)) (by decide)

theorem sanity_IsC4FreeBipartite_pos : IsC4FreeBipartite (HamCycleKnn 3) :=
  hamCycleKnn_isC4Free (by norm_num)
theorem sanity_IsC4FreeBipartite_neg : ¬ IsC4FreeBipartite (CompleteBipartite 2) :=
  fun h => h 0 1 0 1 (by decide) (by decide) (by decide)

theorem sanity_knnMinus_pos : (knnMinus (HamCycleKnn 3)).Adj (Sum.inl 0) (Sum.inr 2) := by decide
theorem sanity_knnMinus_neg : ¬ (knnMinus (HamCycleKnn 3)).Adj (Sum.inl 0) (Sum.inr 1) := by decide

theorem sanity_C4SplitFactor_pos : (C4SplitFactor 4).Adj (Sum.inl 0) (Sum.inr 1) := by decide
theorem sanity_C4SplitFactor_neg : ¬ (C4SplitFactor 4).Adj (Sum.inl 0) (Sum.inr 2) := by decide

/-! IndependentSeedBarrier -/

theorem sanity_IndependentSeedPeelCertificate_pos :
    Nonempty (IndependentSeedPeelCertificate (⊤ : SimpleGraph (Fin 2)) {0} 2) :=
  ⟨⟨by decide, [1], by decide, by decide, by decide⟩⟩
theorem sanity_IndependentSeedPeelCertificate_neg :
    ¬ Nonempty (IndependentSeedPeelCertificate (OddCycle 1) ∅ ((OddCycle 1).maxDegree + 1)) :=
  not_nonempty_iff.mpr (oddCycle_no_independentSeedPeel (by norm_num) ∅)

theorem sanity_IsStrictFDegenerate_pos :
    IsStrictFDegenerate (⊤ : SimpleGraph (Fin 2)) Finset.univ (fun _ => 2) := by
  unfold IsStrictFDegenerate; decide
theorem sanity_IsStrictFDegenerate_neg :
    ¬ IsStrictFDegenerate (⊤ : SimpleGraph (Fin 2)) Finset.univ (fun _ => 1) := by
  unfold IsStrictFDegenerate; decide

theorem sanity_maxDegVerts_pos : maxDegVerts auxCexGraph = {1, 2, 3, 4} := by decide
theorem sanity_maxDegVerts_neg : maxDegVerts auxCexGraph ≠ Finset.univ := by decide

theorem sanity_CoreIsBipartite_pos : CoreIsBipartite (⊤ : SimpleGraph (Fin 2)) :=
  ⟨fun v => v, by decide⟩
theorem sanity_CoreIsBipartite_neg : ¬ CoreIsBipartite auxCexGraph := by
  rintro ⟨c, hc⟩
  have h13 := hc 1 (by decide) 3 (by decide) (by decide)
  have h14 := hc 1 (by decide) 4 (by decide) (by decide)
  have h34 := hc 3 (by decide) 4 (by decide) (by decide)
  revert h13 h14 h34
  generalize c 1 = a; generalize c 3 = b; generalize c 4 = d
  revert a b d; decide

/-! MobiusFrobenius rung transfer -/

theorem sanity_allRungStates_pos : allRungStates.length = 8 := by decide
theorem sanity_allRungStates_neg : allRungStates.head? ≠ some RungState.s22 := by decide

theorem sanity_allLegalTransitions_pos : allLegalTransitions.length = 39 :=
  chiral_potential_counts.1
theorem sanity_allLegalTransitions_neg :
    (⟨.s00, .s22, false, false, false, false, false⟩ : RungTransition) ∉ allLegalTransitions := by
  decide

theorem sanity_RungState_top_pos : RungState.s12.top = 1 := by decide
theorem sanity_RungState_top_neg : RungState.s12.top ≠ 2 := by decide
theorem sanity_RungState_bot_pos : RungState.s12.bot = 2 := by decide
theorem sanity_RungState_bot_neg : RungState.s12.bot ≠ 1 := by decide
theorem sanity_RungState_phi_pos : RungState.s12.phi = 2 := by decide
theorem sanity_RungState_phi_neg : RungState.s12.phi ≠ 0 := by decide

theorem sanity_RungTransition_isLegal_pos :
    (⟨.s00, .s00, false, false, false, false, false⟩ : RungTransition).isLegal = true := by decide
theorem sanity_RungTransition_isLegal_neg :
    (⟨.s00, .s22, false, false, false, false, false⟩ : RungTransition).isLegal ≠ true := by decide

theorem sanity_RungTransition_delta_pos :
    (⟨.s00, .s22, false, false, false, false, true⟩ : RungTransition).delta = 1 := by decide
theorem sanity_RungTransition_delta_neg :
    (⟨.s00, .s22, false, false, false, false, true⟩ : RungTransition).delta ≠ 0 := by decide

theorem sanity_RungTransition_reducedWeight_pos :
    (⟨.s00, .s00, false, false, false, false, false⟩ : RungTransition).reducedWeight = -4 := by
  decide
theorem sanity_RungTransition_reducedWeight_neg :
    (⟨.s00, .s00, false, false, false, false, false⟩ : RungTransition).reducedWeight ≠ 0 := by
  decide

/-! DeltaSeparation -/

theorem sanity_KBi_pos : (KBi 1 2).Adj (Sum.inl 0) (Sum.inr 1) := by decide
theorem sanity_KBi_neg : ¬ (KBi 1 2).Adj (Sum.inr 0) (Sum.inr 1) := by decide

theorem sanity_kbiEdge_pos :
    (Sum.inr 1 : Fin 1 ⊕ Fin 2) ∈ ((kbiEdge 0 1 : (KBi 1 2).edgeSet) : Sym2 (Fin 1 ⊕ Fin 2)) := by
  decide
theorem sanity_kbiEdge_neg : (kbiEdge 0 0 : (KBi 1 2).edgeSet) ≠ kbiEdge 0 1 := by decide

theorem sanity_IsProperTotalColoringIn_pos : IsProperTotalColoringIn (⊤ : SimpleGraph (Fin 2))
    (Sum.elim Fin.castSucc fun _ => (2 : Fin 3)) := by
  unfold IsProperTotalColoringIn; decide
theorem sanity_IsProperTotalColoringIn_neg : ¬ IsProperTotalColoringIn (⊤ : SimpleGraph (Fin 2))
    (fun _ => (0 : Fin 3)) := by
  unfold IsProperTotalColoringIn; decide

theorem sanity_GDeltaVert_pos : Fintype.card (GDeltaVert 3) = 20 := card_gDeltaVert (by norm_num)
theorem sanity_GDeltaVert_neg : Fintype.card (GDeltaVert 3) ≠ 21 := by
  rw [card_gDeltaVert (by norm_num)]; norm_num

theorem sanity_gDeltaVertEquiv_pos :
    gDeltaVertEquiv 3 (.priv 1 0) = Sum.inl (1, 0) := by decide
theorem sanity_gDeltaVertEquiv_neg :
    gDeltaVertEquiv 3 (.priv 1 0) ≠ Sum.inl (0, 0) := by decide

theorem sanity_gDeltaAdj_pos :
    gDeltaAdj (Δ := 3) (.priv 0 0) (.term 0 1 (by decide)) := (rfl : (0 : Fin 4) = 0)
theorem sanity_gDeltaAdj_neg : ¬ gDeltaAdj (Δ := 3) (.priv 0 0) (.priv 0 1) := fun h => h

theorem sanity_GDeltaStar_pos :
    (GDeltaStar 3).Adj (.term 0 1 (by decide)) (.term 1 0 (by decide)) := by decide
theorem sanity_GDeltaStar_neg :
    ¬ (GDeltaStar 3).Adj (.priv 0 0) (.term 1 0 (by decide)) := by decide

theorem sanity_crossEdge_pos :
    (GDeltaVert.term 1 0 (by decide) : GDeltaVert 3) ∈
      ((crossEdge 0 1 (by decide) : (GDeltaStar 3).edgeSet) : Sym2 (GDeltaVert 3)) := by
  decide
theorem sanity_crossEdge_neg :
    (GDeltaVert.priv 0 0 : GDeltaVert 3) ∉
      ((crossEdge 0 1 (by decide) : (GDeltaStar 3).edgeSet) : Sym2 (GDeltaVert 3)) := by
  decide

theorem sanity_IsEquitableTotalColoring_pos : IsEquitableTotalColoring (⊤ : SimpleGraph (Fin 2)) 3
    (Sum.elim Fin.castSucc fun _ => 2) := by
  unfold IsEquitableTotalColoring IsProperTotalColoring; decide
theorem sanity_IsEquitableTotalColoring_neg :
    ¬ ∃ φ : TotalElem (GDeltaStar 3) → Fin 4, IsEquitableTotalColoring (GDeltaStar 3) 4 φ :=
  gDeltaStar_no_equitable_coloring (by norm_num)

theorem sanity_ChiEquitableEq_pos : ChiEquitableEq (GDeltaStar 3) 5 :=
  (paper_gDeltaStar_equitable (by norm_num)).1
theorem sanity_ChiEquitableEq_neg : ¬ ChiEquitableEq (GDeltaStar 3) 4 :=
  fun h => gDeltaStar_no_equitable_coloring (Δ := 3) (by norm_num) h.1

theorem sanity_IsProperListTotalColoring_pos :
    IsProperListTotalColoring (⊤ : SimpleGraph (Fin 2)) (fun _ => (Finset.univ : Finset (Fin 3)))
      (Sum.elim Fin.castSucc fun _ => 2) :=
  ⟨fun _ => Finset.mem_univ _, by decide⟩
theorem sanity_IsProperListTotalColoring_neg :
    ¬ IsProperListTotalColoring (⊤ : SimpleGraph (Fin 2)) (fun _ => ({0} : Finset (Fin 3)))
      (fun _ => 0) := by
  unfold IsProperListTotalColoring; decide

theorem sanity_HasListTotalColoring_pos : HasListTotalColoring HFourGraph 6 :=
  paper_hFourFour.2.2.2.2.2.1
theorem sanity_HasListTotalColoring_neg : ¬ HasListTotalColoring (GDeltaStar 3) 4 :=
  gDeltaStar_not_list_total_colorable (by norm_num)

theorem sanity_ChiListTotalEq_pos : ChiListTotalEq HFourGraph 6 := paper_hFourFour.2.2.2.2.2
theorem sanity_ChiListTotalEq_neg : ¬ ChiListTotalEq HFourGraph 7 :=
  fun h => h.2 6 (by norm_num) paper_hFourFour.2.2.2.2.2.1

theorem sanity_instDecidableEqGDeltaVert_decEq_pos :
    @decide _ (instDecidableEqGDeltaVert.decEq (.priv 2 1 : GDeltaVert 3) (.priv 2 1)) = true := by
  decide
theorem sanity_instDecidableEqGDeltaVert_decEq_neg :
    @decide _ (instDecidableEqGDeltaVert.decEq (.priv 2 1 : GDeltaVert 3) (.priv 2 0)) ≠ true := by
  decide

/-! GalvinHDelta -/

theorem sanity_HDeltaVert_pos : Fintype.card (HDeltaVert 3) = 10 := by decide
theorem sanity_HDeltaVert_neg : Fintype.card (HDeltaVert 3) ≠ 12 := by decide

theorem sanity_hDeltaVertFromSum_pos :
    hDeltaVertFromSum 3 (Sum.inl (1, 0)) = HDeltaVert.priv 1 0 := by decide
theorem sanity_hDeltaVertFromSum_neg :
    hDeltaVertFromSum 3 (Sum.inl (1, 0)) ≠ HDeltaVert.term 1 0 := by decide

theorem sanity_hDeltaVertToSum_pos :
    hDeltaVertToSum 3 (HDeltaVert.term 1 2) = Sum.inr (1, 2) := by decide
theorem sanity_hDeltaVertToSum_neg :
    hDeltaVertToSum 3 (HDeltaVert.term 1 2) ≠ Sum.inr (0, 2) := by decide

theorem sanity_HDeltaStar_pos : (HDeltaStar 3).Adj (.term 0 1) (.term 1 1) := by decide
theorem sanity_HDeltaStar_neg : ¬ (HDeltaStar 3).Adj (.term 0 1) (.term 1 2) := by decide

theorem sanity_hDeltaIntEdge_pos :
    (HDeltaVert.term 1 2 : HDeltaVert 3) ∈
      ((hDeltaIntEdge 1 0 2 : (HDeltaStar 3).edgeSet) : Sym2 (HDeltaVert 3)) := by decide
theorem sanity_hDeltaIntEdge_neg :
    (HDeltaVert.term 0 2 : HDeltaVert 3) ∉
      ((hDeltaIntEdge 1 0 2 : (HDeltaStar 3).edgeSet) : Sym2 (HDeltaVert 3)) := by decide

theorem sanity_instDecidableEqHDeltaVert_decEq_pos :
    @decide _ (instDecidableEqHDeltaVert.decEq (.term 1 2 : HDeltaVert 3) (.term 1 2)) = true := by
  decide
theorem sanity_instDecidableEqHDeltaVert_decEq_neg :
    @decide _ (instDecidableEqHDeltaVert.decEq (.term 1 2 : HDeltaVert 3) (.term 0 2)) ≠ true := by
  decide

theorem sanity_HFourGraph_pos : HFourGraph.Adj (.term 0 2) (.term 1 0) := by decide
theorem sanity_HFourGraph_neg : ¬ HFourGraph.Adj (.term 0 2) (.term 1 1) := by decide

theorem sanity_hFourVertFromSum_pos : hFourVertFromSum (Sum.inr (3, 1)) = HFourVert.term 3 1 := by
  decide
theorem sanity_hFourVertFromSum_neg : hFourVertFromSum (Sum.inr (3, 1)) ≠ HFourVert.priv 3 1 := by
  decide

theorem sanity_hFourVertToSum_pos : hFourVertToSum (HFourVert.priv 2 1) = Sum.inl (2, 1) := by
  decide
theorem sanity_hFourVertToSum_neg : hFourVertToSum (HFourVert.priv 2 1) ≠ Sum.inl (1, 2) := by
  decide

theorem sanity_instDecidableEqHFourVert_decEq_pos :
    @decide _ (instDecidableEqHFourVert.decEq (.term 3 1 : HFourVert) (.term 3 1)) = true := by decide
theorem sanity_instDecidableEqHFourVert_decEq_neg :
    @decide _ (instDecidableEqHFourVert.decEq (.term 3 1 : HFourVert) (.priv 3 1)) ≠ true := by decide

end DefinitionTests

end VizingTotal
