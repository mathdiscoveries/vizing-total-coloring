/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import VizingTotal.Basic
public import VizingTotal.DeltaSeparation
public import VizingTotal.PaperDraft1

import Mathlib.Tactic
import VizingTotal.FanPeel

/-!
# Theorem `thm:gdeltaequitable`: Exact Equitable Total Chromatic Number of $G_\Delta^*$ (`VizingTotal.EquitableGDelta`)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Proves **Theorem `thm:gdeltaequitable`** unconditionally in pure-kernel Lean 4 for every
$\Delta \ge 3$:
- `recolorIndep_proper`: Recoloring any total matching `I` of a proper `k`-total coloring with
  a fresh color `Fin.last k` yields a proper `(k + 1)`-total coloring with exact class sizes.
- `gDeltaStar_equitable_odd`: For every odd $\Delta \ge 3$, an explicit equitable
  $(\Delta + 2)$-total coloring of $G_\Delta^*$ where every class has size
  $(\Delta + 1)(2\Delta - 1)/2$.
- `gDeltaStar_equitable_even`: For every even $\Delta = 2q \ge 4$, an explicit equitable
  $(\Delta + 2)$-total coloring of $G_\Delta^*$ with $q + 1$ classes of size $4q^2 + q$ and
  $q + 1$ classes of size $4q^2 + q - 1$.
- `paper_gDeltaStar_equitable`: Combined theorem showing $\chi_e''(G_\Delta^*) = \Delta + 2$
  (no equitable coloring with $\le \Delta + 1$ colors, and explicit equitable $(\Delta + 2)$-total
  colorings with exact class-size profiles for both parities).
-/

@[expose] public section

namespace VizingTotal

open Finset

/-! ## Section 1: Recoloring a Total Matching with a Fresh Color -/

section Recolor

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Recolor all elements of a subset `I` with the fresh color `Fin.last k`, preserving all other
colors under `Fin.castSucc`. -/
def recolorIndep {k : ℕ} (ψ : TotalElem G → Fin k) (I : Finset (TotalElem G))
    (x : TotalElem G) : Fin (k + 1) :=
  if x ∈ I then Fin.last k else (ψ x).castSucc

omit [Fintype V] [DecidableRel G.Adj] in
theorem recolorIndep_proper {k : ℕ} {ψ : TotalElem G → Fin k}
    (hψ : IsProperTotalColoring G k ψ) {I : Finset (TotalElem G)} (hI : IsTotalIndep G I) :
    IsProperTotalColoring G (k + 1) (recolorIndep G ψ I) := by
  intro x y hadj
  unfold recolorIndep
  by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
  · exact False.elim (hI x hx y hy hadj)
  · simp only [hx, hy, ↓reduceIte]; exact (Fin.castSucc_lt_last _).ne'
  · simp only [hx, hy, ↓reduceIte]; exact (Fin.castSucc_lt_last _).ne
  · simp only [hx, hy, ↓reduceIte]
    intro h; exact hψ x y hadj (Fin.castSucc_injective k h)

theorem card_colorClass_recolorIndep_last {k : ℕ} (ψ : TotalElem G → Fin k)
    (I : Finset (TotalElem G)) :
    (colorClass G (recolorIndep G ψ I) (Fin.last k)).card = I.card := by
  congr 1; ext x
  unfold colorClass recolorIndep
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hx : x ∈ I
  · simp [hx]
  · simp [hx, (Fin.castSucc_lt_last _).ne]

theorem card_colorClass_recolorIndep_castSucc {k : ℕ} (ψ : TotalElem G → Fin k)
    (I : Finset (TotalElem G)) (c : Fin k) :
    (colorClass G (recolorIndep G ψ I) c.castSucc).card =
      (colorClass G ψ c).card - (I.filter (fun x => ψ x = c)).card ∧
    (I.filter (fun x => ψ x = c)).card ≤ (colorClass G ψ c).card := by
  have hsub : I.filter (fun x => ψ x = c) ⊆ colorClass G ψ c := by
    intro x hx; unfold colorClass
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  have hle := Finset.card_le_card hsub
  refine ⟨?_, hle⟩
  have heq : colorClass G (recolorIndep G ψ I) c.castSucc =
      colorClass G ψ c \ I.filter (fun x => ψ x = c) := by
    ext x
    unfold colorClass recolorIndep
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x ∈ I
    · simp [hx, (Fin.castSucc_lt_last c).ne']
    · simp [hx, Fin.castSucc_inj]
  rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]

end Recolor

/-! ## Section 2: Row Inversion of `matA` and Base Class Sizes of `gDeltaStarColoring` -/

/-- Exact row bijection `j ↦ matA Δ hΔ i j hne` from `{j : Fin (Δ+1) // i ≠ j}` to `Fin Δ`. -/
noncomputable def matARowEquiv (Δ : ℕ) (hΔ : 3 ≤ Δ) (i : Fin (Δ + 1)) :
    {j : Fin (Δ + 1) // i ≠ j} ≃ Fin Δ := by
  refine Equiv.ofBijective (fun p => matA Δ hΔ i p.1 p.2) ?_
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro p₁ p₂ h
    exact Subtype.ext (matA_row_inj hΔ i p₁.1 p₂.1 p₁.2 p₂.2 h)
  · rw [Fintype.card_subtype, Fintype.card_fin]
    have hflt : Finset.univ.filter (fun j : Fin (Δ + 1) => i ≠ j) = Finset.univ.erase i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ne_comm
    rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega

/-- Given block `i` and color `c : Fin Δ`, the unique terminal partner `j ≠ i` with `matA i j = c`. -/
noncomputable def matAInv (Δ : ℕ) (hΔ : 3 ≤ Δ) (i : Fin (Δ + 1)) (c : Fin Δ) :
    {j : Fin (Δ + 1) // i ≠ j} :=
  (matARowEquiv Δ hΔ i).symm c

theorem matA_matAInv {Δ : ℕ} (hΔ : 3 ≤ Δ) (i : Fin (Δ + 1)) (c : Fin Δ) :
    matA Δ hΔ i (matAInv Δ hΔ i c).1 (matAInv Δ hΔ i c).2 = c :=
  (matARowEquiv Δ hΔ i).apply_symm_apply c

theorem matAInv_inj {Δ : ℕ} (hΔ : 3 ≤ Δ) (i : Fin (Δ + 1)) :
    Function.Injective (matAInv Δ hΔ i) :=
  (matARowEquiv Δ hΔ i).symm.injective

/-- Canonical internal edge `{priv i r, term i j hne}` in block `B_i` of `GDeltaStar Δ`. -/
def gDeltaIntEdge {Δ : ℕ} (i : Fin (Δ + 1)) (r : Fin (Δ - 1)) (j : Fin (Δ + 1)) (hne : i ≠ j) :
    (GDeltaStar Δ).edgeSet :=
  ⟨s(.priv i r, .term i j hne), rfl⟩

theorem gDeltaStarColoring_priv {Δ : ℕ} (hΔ : 3 ≤ Δ) (i : Fin (Δ + 1)) (r : Fin (Δ - 1)) :
    gDeltaStarColoring Δ hΔ (Sum.inl (.priv i r)) = ⟨Δ, by omega⟩ := rfl

theorem gDeltaStarColoring_term {Δ : ℕ} (hΔ : 3 ≤ Δ) (i j : Fin (Δ + 1)) (hne : i ≠ j) :
    gDeltaStarColoring Δ hΔ (Sum.inl (.term i j hne)) =
      ⟨(matA Δ hΔ i j hne).val, by have := (matA Δ hΔ i j hne).isLt; omega⟩ := rfl

theorem gDeltaStarColoring_cross {Δ : ℕ} (hΔ : 3 ≤ Δ) (i j : Fin (Δ + 1)) (hne : i ≠ j) :
    gDeltaStarColoring Δ hΔ (Sum.inr (crossEdge i j hne)) = ⟨Δ, by omega⟩ := rfl

theorem gDeltaStarColoring_intEdge {Δ : ℕ} (hΔ : 3 ≤ Δ) (i : Fin (Δ + 1)) (r : Fin (Δ - 1))
    (j : Fin (Δ + 1)) (hne : i ≠ j) :
    gDeltaStarColoring Δ hΔ (Sum.inr (gDeltaIntEdge i r j hne)) =
      ⟨((matA Δ hΔ i j hne).val + r.val + 1) % Δ,
        by have := Nat.mod_lt ((matA Δ hΔ i j hne).val + r.val + 1) (by omega : 0 < Δ); omega⟩ := by
  simp [gDeltaStarColoring, gDeltaIntEdge]

/-- Base color-class sizes of `gDeltaStarColoring Δ hΔ`: class `Δ` has `(Δ+1)(3Δ-2)/2` elements,
and every class `c < Δ` has `Δ(Δ+1)` elements. -/
theorem gDeltaStarColoring_class_sizes {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    2 * (colorClass (GDeltaStar Δ) (gDeltaStarColoring Δ hΔ) ⟨Δ, by omega⟩).card =
      (Δ + 1) * (3 * Δ - 2) ∧
    ∀ c : Fin (Δ + 1), c.val < Δ →
      (colorClass (GDeltaStar Δ) (gDeltaStarColoring Δ hΔ) c).card = Δ * (Δ + 1) := by
  obtain ⟨cStar, hP, _, h2c, hγ, _⟩ := gDeltaStar_forced_profile hΔ (gDeltaStarColoring_proper hΔ)
  have hcStar : cStar = ⟨Δ, by omega⟩ := (hP ⟨0, by omega⟩ ⟨0, by omega⟩).symm
  rw [hcStar] at h2c hγ
  refine ⟨h2c, fun c hc => hγ c (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)⟩

/-- Helper: in block `B_i`, the matching edge from `priv i r` to the terminal of color
`(x + 1 + r) % Δ`. -/
noncomputable def blockMatchEdge (Δ : ℕ) (hΔ : 3 ≤ Δ) (i : Fin (Δ + 1)) (x : Fin Δ)
    (r : Fin (Δ - 1)) : (GDeltaStar Δ).edgeSet :=
  let c : Fin Δ := ⟨(x.val + 1 + r.val) % Δ, Nat.mod_lt _ (by omega)⟩
  let p := matAInv Δ hΔ i c
  gDeltaIntEdge i r p.1 p.2

theorem blockMatchEdge_color {Δ : ℕ} (hΔ : 3 ≤ Δ) (i : Fin (Δ + 1)) (x : Fin Δ)
    (r : Fin (Δ - 1)) :
    gDeltaStarColoring Δ hΔ (Sum.inr (blockMatchEdge Δ hΔ i x r)) =
      ⟨(x.val + 2 + 2 * r.val) % Δ, by have := Nat.mod_lt (x.val + 2 + 2 * r.val) (by omega : 0 < Δ); omega⟩ := by
  unfold blockMatchEdge
  rw [gDeltaStarColoring_intEdge]
  apply Fin.ext; dsimp only
  rw [matA_matAInv]; dsimp only
  rw [add_assoc ((x.val + 1 + r.val) % Δ), Nat.add_mod ((x.val + 1 + r.val) % Δ),
      Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

theorem blockMatchEdge_disjoint {Δ : ℕ} (hΔ : 3 ≤ Δ) (i : Fin (Δ + 1)) (x : Fin Δ)
    {r₁ r₂ : Fin (Δ - 1)} (hne : r₁ ≠ r₂) :
    ∀ v : GDeltaVert Δ, ¬ (v ∈ (blockMatchEdge Δ hΔ i x r₁).1 ∧ v ∈ (blockMatchEdge Δ hΔ i x r₂).1) := by
  intro v ⟨h1, h2⟩
  unfold blockMatchEdge gDeltaIntEdge at h1 h2; dsimp only at h1 h2
  rcases Sym2.mem_iff.mp h1 with rfl | rfl <;> rcases Sym2.mem_iff.mp h2 with h | h
  · exact hne (GDeltaVert.priv.inj h).2
  · cases h
  · cases h
  · have hj : (matAInv Δ hΔ i ⟨(x.val + 1 + r₁.val) % Δ, Nat.mod_lt _ (by omega)⟩).1 =
        (matAInv Δ hΔ i ⟨(x.val + 1 + r₂.val) % Δ, Nat.mod_lt _ (by omega)⟩).1 :=
      (GDeltaVert.term.inj h).2
    have hp := Subtype.ext hj
    have hc := congrArg Fin.val (matAInv_inj hΔ i hp)
    dsimp only at hc
    have hmod : ((x.val + 1) + r₁.val) % Δ = ((x.val + 1) + r₂.val) % Δ := by simpa [add_assoc] using hc
    have hr := nat_mod_add_cancel_left (by have := r₁.isLt; omega) (by have := r₂.isLt; omega) hmod
    exact hne (Fin.ext hr)

theorem blockMatchEdge_avoids_term {Δ : ℕ} (hΔ : 3 ≤ Δ) (i j : Fin (Δ + 1)) (hne : i ≠ j)
    (r : Fin (Δ - 1)) :
    GDeltaVert.term i j hne ∉ (blockMatchEdge Δ hΔ i (matA Δ hΔ i j hne) r).1 := by
  intro hmem
  unfold blockMatchEdge gDeltaIntEdge at hmem; dsimp only at hmem
  rcases Sym2.mem_iff.mp hmem with h | h
  · cases h
  · have hj := (GDeltaVert.term.inj h).2
    have hA : matA Δ hΔ i j hne =
        ⟨((matA Δ hΔ i j hne).val + 1 + r.val) % Δ, Nat.mod_lt _ (by omega)⟩ := by
      have hp : (⟨j, hne⟩ : {j' : Fin (Δ + 1) // i ≠ j'}) =
          matAInv Δ hΔ i ⟨((matA Δ hΔ i j hne).val + 1 + r.val) % Δ, Nat.mod_lt _ (by omega)⟩ :=
        Subtype.ext hj
      have := congrArg (fun p => matA Δ hΔ i p.1 p.2) hp
      rwa [matA_matAInv] at this
    have hv := congrArg Fin.val hA; dsimp only at hv
    have hmod : ((matA Δ hΔ i j hne).val + 0) % Δ = ((matA Δ hΔ i j hne).val + (r.val + 1)) % Δ := by
      rw [add_zero, Nat.mod_eq_of_lt (matA Δ hΔ i j hne).isLt, hv]; congr 1; omega
    have h0 := nat_mod_add_cancel_left (by omega : 0 < Δ) (by have := r.isLt; omega) hmod
    omega

/-! ## Section 3: Odd $\Delta$ Equitable $(\Delta + 2)$-Total Coloring of $G_\Delta^*$ -/

/-- For odd $\Delta \ge 3$, every class gets size $(\Delta + 1)(2\Delta - 1)/2$. -/
theorem gDeltaStar_equitable_odd {Δ : ℕ} (hΔ : 3 ≤ Δ) (hodd : Δ % 2 = 1) :
    ∃ φ : TotalElem (GDeltaStar Δ) → Fin (Δ + 2),
      IsEquitableTotalColoring (GDeltaStar Δ) (Δ + 2) φ ∧
      ∀ c : Fin (Δ + 2), (colorClass (GDeltaStar Δ) φ c).card = ((Δ + 1) * (2 * Δ - 1)) / 2 := by
  classical
  let h := (Δ + 1) / 2
  have hh2 : 2 * h = Δ + 1 := by dsimp [h]; omega
  let partPriv : Finset (TotalElem (GDeltaStar Δ)) :=
    ((Finset.univ.filter (fun i : Fin (Δ + 1) => i.val < h)) ×ˢ (Finset.univ : Finset (Fin (Δ - 1)))).image
      (fun p => Sum.inl (.priv p.1 p.2))
  let hiBlocks : Finset (Fin (Δ + 1)) := Finset.univ.filter (fun i : Fin (Δ + 1) => h ≤ i.val)
  have hi_ne0 : ∀ i ∈ hiBlocks, i ≠ ⟨0, by omega⟩ := by
    intro i hi h0; have := (Finset.mem_filter.mp hi).2; subst h0; dsimp only at this; omega
  let partTerm : Finset (TotalElem (GDeltaStar Δ)) :=
    hiBlocks.attach.image (fun p => Sum.inl (.term p.1 ⟨0, by omega⟩ (hi_ne0 p.1 p.2)))
  let partEdge : Finset (TotalElem (GDeltaStar Δ)) :=
    (hiBlocks.attach ×ˢ (Finset.univ : Finset (Fin (Δ - 1)))).image
      (fun p => Sum.inr (blockMatchEdge Δ hΔ p.1.1 (matA Δ hΔ p.1.1 ⟨0, by omega⟩ (hi_ne0 p.1.1 p.1.2)) p.2))
  let Istar : Finset (TotalElem (GDeltaStar Δ)) := partPriv ∪ partTerm ∪ partEdge
  have hI_indep : IsTotalIndep (GDeltaStar Δ) Istar := by
    intro x hx y hy hadj
    simp only [Istar, partPriv, partTerm, partEdge, Finset.mem_union, Finset.mem_image,
      Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach] at hx hy
    rcases hx with (⟨⟨i₁, r₁⟩, hi₁, rfl⟩ | ⟨⟨i₁, hi₁⟩, rfl⟩) | ⟨⟨⟨i₁, hi₁⟩, r₁⟩, rfl⟩ <;>
    rcases hy with (⟨⟨i₂, r₂⟩, hi₂, rfl⟩ | ⟨⟨i₂, hi₂⟩, rfl⟩) | ⟨⟨⟨i₂, hi₂⟩, r₂⟩, rfl⟩
    · exact hadj
    · have hi12 : i₁ = i₂ := hadj
      have h2 := (Finset.mem_filter.mp hi₂).2; dsimp only at hi₁; subst hi12; omega
    · simp only [TotalGraph, totalAdj, blockMatchEdge, gDeltaIntEdge, Sym2.mem_iff] at hadj
      rcases hadj with eq | eq
      · have hi12 := (GDeltaVert.priv.inj eq).1; have h2 := (Finset.mem_filter.mp hi₂).2
        dsimp only at hi₁ hi12; subst hi12; omega
      · cases eq
    · have hi12 : i₂ = i₁ := hadj
      have h1 := (Finset.mem_filter.mp hi₁).2; dsimp only at hi₂; subst hi12; omega
    · rcases hadj with ⟨h1, _⟩
      have h1v := (Finset.mem_filter.mp hi₁).2; have hv := congrArg Fin.val h1; dsimp only at hv; omega
    · simp only [TotalGraph, totalAdj] at hadj
      by_cases hi12 : i₁ = i₂
      · subst hi12; exact blockMatchEdge_avoids_term hΔ i₁ ⟨0, by omega⟩ (hi_ne0 i₁ hi₁) r₂ hadj
      · unfold blockMatchEdge gDeltaIntEdge at hadj; dsimp only at hadj
        rcases Sym2.mem_iff.mp hadj with eq | eq
        · cases eq
        · exact hi12 (GDeltaVert.term.inj eq).1
    · simp only [TotalGraph, totalAdj, blockMatchEdge, gDeltaIntEdge, Sym2.mem_iff] at hadj
      rcases hadj with eq | eq
      · have hi12 := (GDeltaVert.priv.inj eq).1; have h1 := (Finset.mem_filter.mp hi₁).2
        dsimp only at hi₂ hi12; subst hi12; omega
      · cases eq
    · simp only [TotalGraph, totalAdj] at hadj
      by_cases hi12 : i₁ = i₂
      · subst hi12; exact blockMatchEdge_avoids_term hΔ i₁ ⟨0, by omega⟩ (hi_ne0 i₁ hi₁) r₁ hadj
      · unfold blockMatchEdge gDeltaIntEdge at hadj; dsimp only at hadj
        rcases Sym2.mem_iff.mp hadj with eq | eq
        · cases eq
        · exact hi12 (GDeltaVert.term.inj eq).1.symm
    · obtain ⟨hne, v, hv1, hv2⟩ := hadj
      by_cases hi12 : i₁ = i₂
      · subst hi12
        have hrne : r₁ ≠ r₂ := fun eq => hne (by subst eq; rfl)
        exact blockMatchEdge_disjoint hΔ i₁ _ hrne v ⟨hv1, hv2⟩
      · unfold blockMatchEdge gDeltaIntEdge at hv1 hv2; dsimp only at hv1 hv2
        rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with eq | eq
        · exact hi12 (GDeltaVert.priv.inj eq).1
        · cases eq
        · cases eq
        · exact hi12 (GDeltaVert.term.inj eq).1
  have hd12 : Disjoint partPriv partTerm := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [partPriv, partTerm, Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, eq⟩; cases Sum.inl.inj eq
  have hd12_3 : Disjoint (partPriv ∪ partTerm) partEdge := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [partPriv, partTerm, partEdge, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hy with ⟨_, _, eq⟩ <;> cases eq
  have hcard_lo : (Finset.univ.filter (fun i : Fin (Δ + 1) => i.val < h)).card = h := by
    have hbij : (Finset.univ.filter (fun i : Fin (Δ + 1) => i.val < h)).card = (Finset.univ : Finset (Fin h)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ eq; exact Fin.ext (by have := congrArg Fin.val eq; dsimp only at this; exact this)
      · intro k _; exact ⟨⟨k.val, by have := k.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcard_hi : hiBlocks.card = h := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (Δ + 1))))
      (p := fun i : Fin (Δ + 1) => i.val < h)
    have hnot : Finset.univ.filter (fun i : Fin (Δ + 1) => ¬ i.val < h) = hiBlocks := by
      ext i; simp [hiBlocks]
    rw [hnot, hcard_lo, Finset.card_univ, Fintype.card_fin] at htot; omega
  have hcard_priv : partPriv.card = h * (Δ - 1) := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ eq; rcases GDeltaVert.priv.inj (Sum.inl.inj eq) with ⟨rfl, rfl⟩; rfl)]
    rw [Finset.card_product, hcard_lo, Finset.card_univ, Fintype.card_fin]
  have hcard_term : partTerm.card = h := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨i₁, _⟩ ⟨i₂, _⟩ eq; exact Subtype.ext (GDeltaVert.term.inj (Sum.inl.inj eq)).1)]
    rw [Finset.card_attach, hcard_hi]
  have hcard_edge : partEdge.card = h * (Δ - 1) := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨⟨i₁, hi₁⟩, r₁⟩ ⟨⟨i₂, hi₂⟩, r₂⟩ eq
      have hv := congrArg Subtype.val (Sum.inr.inj eq); unfold blockMatchEdge gDeltaIntEdge at hv; dsimp only at hv
      rw [Sym2.eq_iff] at hv
      rcases hv with ⟨hp, _⟩ | ⟨hp, _⟩
      · rcases GDeltaVert.priv.inj hp with ⟨rfl, rfl⟩; rfl
      · cases hp)]
    rw [Finset.card_product, Finset.card_attach, hcard_hi, Finset.card_univ, Fintype.card_fin]
  have hcard_I : Istar.card = h * (2 * Δ - 1) := by
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
        hcard_priv, hcard_term, hcard_edge]
    have : (Δ - 1) + 1 + (Δ - 1) = 2 * Δ - 1 := by omega
    calc h * (Δ - 1) + h + h * (Δ - 1) = h * ((Δ - 1) + 1 + (Δ - 1)) := by ring
      _ = h * (2 * Δ - 1) := by rw [this]
  have hfilter_Δ : (Istar.filter (fun x => gDeltaStarColoring Δ hΔ x = ⟨Δ, by omega⟩)).card = h * (Δ - 1) := by
    have heq : Istar.filter (fun x => gDeltaStarColoring Δ hΔ x = ⟨Δ, by omega⟩) = partPriv := by
      ext x; simp only [Istar, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨(hx | hx) | hx, hcol⟩
        · exact hx
        · simp only [partTerm, Finset.mem_image] at hx
          obtain ⟨⟨i, hi⟩, _, rfl⟩ := hx
          have hv := congrArg Fin.val hcol; rw [gDeltaStarColoring_term] at hv; dsimp only at hv
          have := (matA Δ hΔ i ⟨0, by omega⟩ (hi_ne0 i hi)).isLt; omega
        · simp only [partEdge, Finset.mem_image] at hx
          obtain ⟨⟨⟨i, hi⟩, r⟩, _, rfl⟩ := hx
          have hv := congrArg Fin.val hcol; rw [blockMatchEdge_color] at hv; dsimp only at hv
          have := Nat.mod_lt ((matA Δ hΔ i ⟨0, by omega⟩ (hi_ne0 i hi)).val + 2 + 2 * r.val) (by omega : 0 < Δ)
          omega
      · intro hx; refine ⟨Or.inl (Or.inl hx), ?_⟩
        simp only [partPriv, Finset.mem_image] at hx
        obtain ⟨⟨i, r⟩, _, rfl⟩ := hx; rfl
    rw [heq, hcard_priv]
  have hfilter_lt : ∀ c : Fin (Δ + 1), c.val < Δ →
      (Istar.filter (fun x => gDeltaStarColoring Δ hΔ x = c)).card = h := by
    intro c hc
    have hsplit : Istar.filter (fun x => gDeltaStarColoring Δ hΔ x = c) =
        partTerm.filter (fun x => gDeltaStarColoring Δ hΔ x = c) ∪
        partEdge.filter (fun x => gDeltaStarColoring Δ hΔ x = c) := by
      ext x; simp only [Istar, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨(hx | hx) | hx, hcol⟩
        · simp only [partPriv, Finset.mem_image] at hx
          obtain ⟨⟨i, r⟩, _, rfl⟩ := hx
          have hv := congrArg Fin.val hcol; rw [gDeltaStarColoring_priv] at hv; dsimp only at hv; omega
        · exact Or.inl ⟨hx, hcol⟩
        · exact Or.inr ⟨hx, hcol⟩
      · rintro (⟨hx, hcol⟩ | ⟨hx, hcol⟩)
        · exact ⟨Or.inl (Or.inr hx), hcol⟩
        · exact ⟨Or.inr hx, hcol⟩
    rw [hsplit]
    have hbij : (partTerm.filter (fun x => gDeltaStarColoring Δ hΔ x = c) ∪
        partEdge.filter (fun x => gDeltaStarColoring Δ hΔ x = c)).card = hiBlocks.attach.card := by
      refine (Finset.card_bij
        (fun (p : {i : Fin (Δ + 1) // i ∈ hiBlocks}) _ =>
          let x0 := matA Δ hΔ p.1 ⟨0, by omega⟩ (hi_ne0 p.1 p.2)
          if hcx : c.val = x0.val then
            Sum.inl (.term p.1 ⟨0, by omega⟩ (hi_ne0 p.1 p.2))
          else
            let d := (c.val + Δ - x0.val) % Δ
            let r : Fin (Δ - 1) :=
              ⟨(((Δ + 1) / 2) * d) % Δ - 1, by
                have hd0 : d ≠ 0 := by
                  dsimp [d]; have := x0.isLt
                  by_cases hle : x0.val ≤ c.val
                  · have hrew : c.val + Δ - x0.val = (c.val - x0.val) + Δ := by omega
                    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
                  · rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hnz : (((Δ + 1) / 2) * d) % Δ ≠ 0 := by
                  intro hz
                  have h2m : (2 * ((((Δ + 1) / 2) * d) % Δ)) % Δ = 0 := by rw [hz]; simp
                  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc] at h2m
                  have h2h : 2 * ((Δ + 1) / 2) = Δ + 1 := by omega
                  rw [h2h, show (Δ + 1) * d = d + Δ * d by ring, Nat.add_mul_mod_self_left,
                      Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at h2m
                  exact hd0 h2m
                have hlt := Nat.mod_lt (((Δ + 1) / 2) * d) (by omega : 0 < Δ)
                omega⟩
            Sum.inr (blockMatchEdge Δ hΔ p.1 x0 r))
        ?_ ?_ ?_).symm
      · intro ⟨i, hi⟩ _
        dsimp only
        by_cases hcx : c.val = (matA Δ hΔ i ⟨0, by omega⟩ (hi_ne0 i hi)).val
        · simp only [hcx, ↓reduceDIte, Finset.mem_union, Finset.mem_filter]
          left
          refine ⟨Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
          rw [gDeltaStarColoring_term]; exact Fin.ext hcx.symm
        · simp only [hcx, ↓reduceDIte, Finset.mem_union, Finset.mem_filter]
          right
          refine ⟨Finset.mem_image.mpr ⟨(⟨i, hi⟩, _), Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, rfl⟩, ?_⟩
          rw [blockMatchEdge_color]
          apply Fin.ext; dsimp only
          set x0 := matA Δ hΔ i ⟨0, by omega⟩ (hi_ne0 i hi)
          set d := (c.val + Δ - x0.val) % Δ
          have hd_lt : d < Δ := Nat.mod_lt _ (by omega)
          have hnz : (((Δ + 1) / 2) * d) % Δ ≠ 0 := by
            intro hz
            have h2m : (2 * ((((Δ + 1) / 2) * d) % Δ)) % Δ = 0 := by rw [hz]; simp
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc] at h2m
            have h2h : 2 * ((Δ + 1) / 2) = Δ + 1 := by omega
            rw [h2h, show (Δ + 1) * d = d + Δ * d by ring, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt hd_lt] at h2m
            have := x0.isLt
            dsimp [d] at h2m
            by_cases hle : x0.val ≤ c.val
            · have hrew : c.val + Δ - x0.val = (c.val - x0.val) + Δ := by omega
              rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2m; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h2m; omega
          have hpos : 1 ≤ (((Δ + 1) / 2) * d) % Δ := by omega
          have h2r : 2 + 2 * ((((Δ + 1) / 2) * d) % Δ - 1) = 2 * ((((Δ + 1) / 2) * d) % Δ) := by omega
          rw [add_assoc, h2r, Nat.add_mod, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod 2, ← mul_assoc]
          have h2h : 2 * ((Δ + 1) / 2) = Δ + 1 := by omega
          rw [h2h, show (Δ + 1) * d = d + Δ * d by ring, Nat.add_mul_mod_self_left,
              ← Nat.add_mod]
          dsimp [d]
          rw [Nat.add_mod x0.val, Nat.mod_mod, ← Nat.add_mod]
          have : x0.val + (c.val + Δ - x0.val) = c.val + Δ := by have := x0.isLt; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
      · intro ⟨i₁, hi₁⟩ _ ⟨i₂, hi₂⟩ _ heq
        dsimp only at heq
        split at heq <;> split at heq
        · exact Subtype.ext (GDeltaVert.term.inj (Sum.inl.inj heq)).1
        · cases heq
        · cases heq
        · have hv := congrArg Subtype.val (Sum.inr.inj heq)
          unfold blockMatchEdge gDeltaIntEdge at hv; dsimp only at hv
          rw [Sym2.eq_iff] at hv
          rcases hv with ⟨hp, _⟩ | ⟨hp, _⟩
          · exact Subtype.ext (GDeltaVert.priv.inj hp).1
          · cases hp
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_filter, partTerm, partEdge, Finset.mem_image,
          Finset.mem_product, Finset.mem_attach, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨⟨⟨i, hi⟩, rfl⟩, hcol⟩ | ⟨⟨⟨⟨i, hi⟩, r⟩, rfl⟩, hcol⟩
        · refine ⟨⟨i, hi⟩, Finset.mem_attach _ _, ?_⟩
          have hv := congrArg Fin.val hcol; rw [gDeltaStarColoring_term] at hv; dsimp only at hv
          dsimp only; simp only [hv.symm, ↓reduceDIte]
        · refine ⟨⟨i, hi⟩, Finset.mem_attach _ _, ?_⟩
          have hv := congrArg Fin.val hcol; rw [blockMatchEdge_color] at hv; dsimp only at hv
          have hne_cx : c.val ≠ (matA Δ hΔ i ⟨0, by omega⟩ (hi_ne0 i hi)).val := by
            set x0 := matA Δ hΔ i ⟨0, by omega⟩ (hi_ne0 i hi)
            intro heq; rw [heq] at hv
            have hmod : (x0.val + (2 * (r.val + 1)) % Δ) % Δ = (x0.val + 0) % Δ := by
              rw [add_zero, Nat.mod_eq_of_lt x0.isLt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show x0.val + 2 * (r.val + 1) = x0.val + 2 + 2 * r.val by ring, hv]
            have h0 := nat_mod_add_cancel_left (Nat.mod_lt _ (by omega)) (by omega : 0 < Δ) hmod
            have hr1 := nat_two_mul_mod_odd_inj hodd (by have := r.isLt; omega : r.val + 1 < Δ)
              (by omega : 0 < Δ) (by simpa using h0)
            omega
          dsimp only; simp only [hne_cx, ↓reduceDIte]
          congr 1; congr 1
          apply Fin.ext; dsimp only
          set x0 := matA Δ hΔ i ⟨0, by omega⟩ (hi_ne0 i hi)
          have hd_eq : (c.val + Δ - x0.val) % Δ = (2 * (r.val + 1)) % Δ := by
            have h1 : (x0.val + (c.val + Δ - x0.val) % Δ) % Δ = (x0.val + (2 * (r.val + 1)) % Δ) % Δ := by
              rw [Nat.add_mod x0.val, Nat.mod_mod, ← Nat.add_mod,
                  show x0.val + (c.val + Δ - x0.val) = c.val + Δ by have := x0.isLt; omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hc,
                  Nat.add_mod x0.val, Nat.mod_mod, ← Nat.add_mod,
                  show x0.val + 2 * (r.val + 1) = x0.val + 2 + 2 * r.val by ring, hv]
            exact nat_mod_add_cancel_left (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
          rw [hd_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc]
          have h2h : ((Δ + 1) / 2) * 2 = Δ + 1 := by omega
          rw [h2h, show (Δ + 1) * (r.val + 1) = (r.val + 1) + Δ * (r.val + 1) by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := r.isLt; omega)]
          omega
    rw [hbij, Finset.card_attach, hcard_hi]
  let φ := recolorIndep (GDeltaStar Δ) (gDeltaStarColoring Δ hΔ) Istar
  have hbase := gDeltaStarColoring_class_sizes hΔ
  have htarget : ((Δ + 1) * (2 * Δ - 1)) / 2 = h * (2 * Δ - 1) := by
    have hmul : (Δ + 1) * (2 * Δ - 1) = 2 * (h * (2 * Δ - 1)) := by
      calc (Δ + 1) * (2 * Δ - 1) = (2 * h) * (2 * Δ - 1) := by rw [hh2]
        _ = 2 * (h * (2 * Δ - 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by omega)]
  have hall_sz : ∀ c : Fin (Δ + 2), (colorClass (GDeltaStar Δ) φ c).card = ((Δ + 1) * (2 * Δ - 1)) / 2 := by
    intro c; rw [htarget]
    refine Fin.lastCases ?_ (fun c0 => ?_) c
    · rw [card_colorClass_recolorIndep_last, hcard_I]
    · rw [(card_colorClass_recolorIndep_castSucc (GDeltaStar Δ) (gDeltaStarColoring Δ hΔ) Istar c0).1]
      by_cases hc : c0.val < Δ
      · rw [hbase.2 c0 hc, hfilter_lt c0 hc]
        have hmul : Δ * (Δ + 1) = h * (2 * Δ - 1) + h := by
          have h1 : 2 * Δ - 1 + 1 = 2 * Δ := by omega
          calc Δ * (Δ + 1) = Δ * (2 * h) := by rw [hh2]
            _ = h * (2 * Δ) := by ring
            _ = h * ((2 * Δ - 1) + 1) := by rw [h1]
            _ = h * (2 * Δ - 1) + h := by ring
        rw [hmul]; omega
      · have hc_eq : c0 = ⟨Δ, by omega⟩ := Fin.ext (by have := c0.isLt; dsimp only; omega)
        rw [hc_eq, hfilter_Δ]
        have h2 := hbase.1
        have hmul2 : (Δ + 1) * (3 * Δ - 2) = 2 * (h * (3 * Δ - 2)) := by
          calc (Δ + 1) * (3 * Δ - 2) = (2 * h) * (3 * Δ - 2) := by rw [hh2]
            _ = 2 * (h * (3 * Δ - 2)) := by ring
        rw [hmul2] at h2
        have hsz : (colorClass (GDeltaStar Δ) (gDeltaStarColoring Δ hΔ) ⟨Δ, by omega⟩).card = h * (3 * Δ - 2) := by omega
        rw [hsz]
        have hmul3 : h * (3 * Δ - 2) = h * (2 * Δ - 1) + h * (Δ - 1) := by
          have : (2 * Δ - 1) + (Δ - 1) = 3 * Δ - 2 := by omega
          calc h * (3 * Δ - 2) = h * ((2 * Δ - 1) + (Δ - 1)) := by rw [this]
            _ = h * (2 * Δ - 1) + h * (Δ - 1) := by ring
        omega
  refine ⟨φ, ⟨recolorIndep_proper (GDeltaStar Δ) (gDeltaStarColoring_proper hΔ) hI_indep, ?_⟩, hall_sz⟩
  intro c₁ c₂; rw [hall_sz c₁, hall_sz c₂]; omega

/-! ## Section 4: Even $\Delta = 2q$ Equitable $(\Delta + 2)$-Total Coloring of $G_\Delta^*$ -/

/-- Helper lemma for even $\Delta = 2q$: inside a parity block $B_i$, the chosen terminal of color
`x` together with its `2q - 1` `blockMatchEdge` edges hit color `c < 2q` exactly `2` times if
`c % 2 = x % 2`, and `0` times otherwise. -/
private theorem even_parity_block_color_count {q : ℕ} (hq : 2 ≤ q)
    (i j : Fin (2 * q + 1)) (hne : i ≠ j) (c : Fin (2 * q + 1)) (hc : c.val < 2 * q) :
    let hΔ : 3 ≤ 2 * q := by omega
    let x := matA (2 * q) hΔ i j hne
    (if gDeltaStarColoring (2 * q) hΔ (Sum.inl (.term i j hne)) = c then 1 else 0) +
    (Finset.univ.filter (fun r : Fin (2 * q - 1) =>
      gDeltaStarColoring (2 * q) hΔ (Sum.inr (blockMatchEdge (2 * q) hΔ i x r)) = c)).card =
    if c.val % 2 = x.val % 2 then 2 else 0 := by
  intro hΔ x
  have hx := x.isLt
  by_cases hpar : c.val % 2 = x.val % 2
  · simp only [hpar, ↓reduceIte]
    by_cases hcx : x.val = c.val
    · have hterm1 : gDeltaStarColoring (2 * q) hΔ (Sum.inl (.term i j hne)) = c := by
        rw [gDeltaStarColoring_term]; exact Fin.ext hcx
      simp only [hterm1, ↓reduceIte]
      have hsing : Finset.univ.filter (fun r : Fin (2 * q - 1) =>
          gDeltaStarColoring (2 * q) hΔ (Sum.inr (blockMatchEdge (2 * q) hΔ i x r)) = c) =
          {⟨q - 1, by omega⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hcol
          have hv := congrArg Fin.val hcol; rw [blockMatchEdge_color] at hv; dsimp only at hv
          have hr := r.isLt
          have hmod : (x.val + (2 * (r.val + 1)) % (2 * q)) % (2 * q) = (x.val + 0) % (2 * q) := by
            rw [add_zero, Nat.mod_eq_of_lt hx, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show x.val + 2 * (r.val + 1) = x.val + 2 + 2 * r.val by ring, hv, hcx]
          have h0 := nat_mod_add_cancel_left (Nat.mod_lt _ (by omega)) (by omega : 0 < 2 * q) hmod
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
          have hr_lt : r.val + 1 < 2 * q := by omega
          have hk1 : k = 1 := by nlinarith
          rw [hk1, mul_one] at hk
          apply Fin.ext; dsimp only; omega
        · rintro rfl; rw [blockMatchEdge_color]; apply Fin.ext; dsimp only
          have : x.val + 2 + 2 * (q - 1) = x.val + 2 * q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx, hcx]
      rw [hsing, Finset.card_singleton]
    · have hterm0 : gDeltaStarColoring (2 * q) hΔ (Sum.inl (.term i j hne)) ≠ c := by
        intro h; have hv := congrArg Fin.val h; rw [gDeltaStarColoring_term] at hv; dsimp only at hv; exact hcx hv
      simp only [hterm0, ↓reduceIte, zero_add]
      let d := (c.val + 2 * q - x.val) % (2 * q)
      have hd_val : d = if x.val ≤ c.val then c.val - x.val else c.val + 2 * q - x.val := by
        dsimp [d]
        by_cases hle : x.val ≤ c.val
        · simp only [hle, ↓reduceIte]
          have hrew : c.val + 2 * q - x.val = (c.val - x.val) + 2 * q := by omega
          rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · simp only [hle, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]
      have hd_prop : d % 2 = 0 ∧ 2 ≤ d ∧ d ≤ 2 * q - 2 := by
        rw [hd_val]; split_ifs <;> omega
      let r1 : Fin (2 * q - 1) := ⟨d / 2 - 1, by omega⟩
      let r2 : Fin (2 * q - 1) := ⟨d / 2 - 1 + q, by omega⟩
      have hrne : r1 ≠ r2 := by intro h; have := congrArg Fin.val h; dsimp [r1, r2] at this; omega
      have hpair : Finset.univ.filter (fun r : Fin (2 * q - 1) =>
          gDeltaStarColoring (2 * q) hΔ (Sum.inr (blockMatchEdge (2 * q) hΔ i x r)) = c) = {r1, r2} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hcol
          have hv := congrArg Fin.val hcol; rw [blockMatchEdge_color] at hv; dsimp only at hv
          have h1 : (x.val + (2 * (r.val + 1)) % (2 * q)) % (2 * q) = (x.val + d) % (2 * q) := by
            rw [Nat.add_mod x.val, Nat.mod_mod, ← Nat.add_mod,
                show x.val + 2 * (r.val + 1) = x.val + 2 + 2 * r.val by ring, hv]
            dsimp [d]; rw [Nat.add_mod x.val, Nat.mod_mod, ← Nat.add_mod]
            have : x.val + (c.val + 2 * q - x.val) = c.val + 2 * q := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
          have h2 := nat_mod_add_cancel_left (Nat.mod_lt _ (by omega)) (by omega : d < 2 * q) h1
          have hr := r.isLt
          by_cases hrq : r.val + 1 < q
          · left; apply Fin.ext; dsimp [r1]; rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
          · right; apply Fin.ext; dsimp [r2]
            have hsub : 2 * (r.val + 1) = (2 * (r.val + 1) - 2 * q) + 2 * q := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
        · rintro (rfl | rfl)
          · rw [blockMatchEdge_color]; apply Fin.ext; dsimp only [r1]
            have hsum : x.val + 2 + 2 * (d / 2 - 1) = x.val + d := by omega
            rw [hsum]; dsimp [d]; rw [Nat.add_mod x.val, Nat.mod_mod, ← Nat.add_mod]
            have : x.val + (c.val + 2 * q - x.val) = c.val + 2 * q := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
          · rw [blockMatchEdge_color]; apply Fin.ext; dsimp only [r2]
            have hsum : x.val + 2 + 2 * (d / 2 - 1 + q) = (x.val + d) + 2 * q := by omega
            rw [hsum, Nat.add_mod_right]; dsimp [d]; rw [Nat.add_mod x.val, Nat.mod_mod, ← Nat.add_mod]
            have : x.val + (c.val + 2 * q - x.val) = c.val + 2 * q := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
      rw [hpair, Finset.card_pair hrne]
  · simp only [hpar, ↓reduceIte]
    have hterm0 : gDeltaStarColoring (2 * q) hΔ (Sum.inl (.term i j hne)) ≠ c := by
      intro h; have hv := congrArg Fin.val h; rw [gDeltaStarColoring_term] at hv; dsimp only at hv; omega
    simp only [hterm0, ↓reduceIte, zero_add]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hcol
    have hv := congrArg Fin.val hcol; rw [blockMatchEdge_color] at hv; dsimp only at hv
    have : ((x.val + 2 + 2 * r.val) % (2 * q)) % 2 = x.val % 2 := by
      rw [Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]; omega
    omega

private theorem even_card_arith {q : ℕ} (hq : 2 ≤ q) :
    (2 * q + 1) * (3 * (2 * q) - 2) = 2 * (6 * q * q + q - 1) ∧
    q * (2 * q - 1) + (q - 1) = 2 * q * q - 1 ∧
    (6 * q * q + q - 1) - (2 * q * q - 1) = 4 * q * q + q ∧
    4 * q * q + q - 1 ≠ 4 * q * q + q := by
  have h1 : 1 ≤ 2 * q := by omega
  have h2 : 2 ≤ 3 * (2 * q) := by omega
  have h3 : 1 ≤ 6 * q * q + q := by nlinarith
  have h4 : 1 ≤ 2 * q * q := by nlinarith
  have h5_raw : 2 * q * q ≤ 6 * q * q + q := by nlinarith
  have h5 : 2 * q * q - 1 ≤ 6 * q * q + q - 1 := by omega
  have h6 : 1 ≤ 4 * q * q + q := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · zify [h2, h3]; ring
  · zify [h1, show 1 ≤ q by omega, h4]; ring
  · zify [h3, h4, h5]; ring
  · omega

set_option maxHeartbeats 800000 in
/-- For even $\Delta = 2q \ge 4$, explicit equitable $(2q + 2)$-total coloring with $q + 1$ classes
of size $4q^2 + q$ and $q + 1$ classes of size $4q^2 + q - 1$. -/
theorem gDeltaStar_equitable_even {q : ℕ} (hq : 2 ≤ q) :
    ∃ φ : TotalElem (GDeltaStar (2 * q)) → Fin (2 * q + 2),
      IsEquitableTotalColoring (GDeltaStar (2 * q)) (2 * q + 2) φ ∧
      (Finset.univ.filter (fun c : Fin (2 * q + 2) =>
        (colorClass (GDeltaStar (2 * q)) φ c).card = 4 * q * q + q)).card = q + 1 ∧
      (Finset.univ.filter (fun c : Fin (2 * q + 2) =>
        (colorClass (GDeltaStar (2 * q)) φ c).card = 4 * q * q + q - 1)).card = q + 1 := by
  classical
  have hΔ : 3 ≤ 2 * q := by omega
  have heven : (2 * q) % 2 = 0 := by omega
  let qIdx : Fin (2 * q + 1) := ⟨q, by omega⟩
  let loBlocks : Finset (Fin (2 * q + 1)) := Finset.univ.filter (fun i : Fin (2 * q + 1) => i.val < q)
  let partPriv : Finset (TotalElem (GDeltaStar (2 * q))) :=
    (loBlocks ×ˢ (Finset.univ : Finset (Fin (2 * q - 1)))).image (fun p => Sum.inl (.priv p.1 p.2))
  let crBlocks : Finset (Fin (2 * q + 1)) := Finset.univ.filter (fun i : Fin (2 * q + 1) => i.val < q - 1)
  have hcr_ne : ∀ i ∈ crBlocks, i ≠ qIdx := by
    intro i hi h; have := (Finset.mem_filter.mp hi).2; subst h; dsimp [qIdx] at this; omega
  let partCross : Finset (TotalElem (GDeltaStar (2 * q))) :=
    crBlocks.attach.image (fun p => Sum.inr (crossEdge p.1 qIdx (hcr_ne p.1 p.2)))
  let σ : ℕ := if q % 2 = 0 then 0 else 1
  let qEdge : Fin q → (GDeltaStar (2 * q)).edgeSet := fun a =>
    gDeltaIntEdge qIdx ⟨a.val + σ, by have := a.isLt; dsimp [σ]; split_ifs <;> omega⟩
      ⟨q + a.val + 1, by have := a.isLt; omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp [qIdx] at this; omega)
  let partBq : Finset (TotalElem (GDeltaStar (2 * q))) :=
    (Finset.univ : Finset (Fin q)).image (fun a => Sum.inr (qEdge a))
  let hiBlocks : Finset (Fin (2 * q + 1)) := Finset.univ.filter (fun i : Fin (2 * q + 1) => q + 1 ≤ i.val)
  let nOdd : ℕ := if q % 2 = 0 then q / 2 else (q + 1) / 2
  let wantOdd : Fin (2 * q + 1) → Bool := fun i => decide (i.val - (q + 1) < nOdd)
  let pickJ : Fin (2 * q + 1) → Fin (2 * q + 1) := fun i =>
    if decide ((2 * q - i.val) % 2 = 1) == wantOdd i then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hpick_lt : ∀ i, (pickJ i).val < q := fun i => by
    dsimp [pickJ]; split_ifs <;> simp <;> omega
  have hpick_ne : ∀ i ∈ hiBlocks, i ≠ pickJ i := by
    intro i hi h; have h1 := (Finset.mem_filter.mp hi).2; have h2 := hpick_lt i
    have hv := congrArg Fin.val h; omega
  have hpick_matA_val : ∀ (i : Fin (2 * q + 1)) (hi : i ∈ hiBlocks),
      (matA (2 * q) hΔ i (pickJ i) (hpick_ne i hi)).val = 2 * q + (pickJ i).val - i.val := by
    intro i hi; have h1 := (Finset.mem_filter.mp hi).2; have h2 := hpick_lt i
    rw [matA_val]; simp only [heven, ↓reduceIte, cycShift]
    have hnot : ¬ (i.val < (pickJ i).val) := by omega
    simp only [hnot, ↓reduceIte]; omega
  have hpick_parity : ∀ (i : Fin (2 * q + 1)) (hi : i ∈ hiBlocks),
      ((matA (2 * q) hΔ i (pickJ i) (hpick_ne i hi)).val % 2 = 1) ↔ (wantOdd i = true) := by
    intro i hi; rw [hpick_matA_val i hi]; have h1 := (Finset.mem_filter.mp hi).2; have hiLt := i.isLt
    dsimp only [pickJ]
    by_cases hpar : (2 * q - i.val) % 2 = 1 <;> cases hw : wantOdd i <;>
      simp [hpar] <;> omega
  let partTerm : Finset (TotalElem (GDeltaStar (2 * q))) :=
    hiBlocks.attach.image (fun p => Sum.inl (.term p.1 (pickJ p.1) (hpick_ne p.1 p.2)))
  let partHiEdge : Finset (TotalElem (GDeltaStar (2 * q))) :=
    (hiBlocks.attach ×ˢ (Finset.univ : Finset (Fin (2 * q - 1)))).image
      (fun p => Sum.inr (blockMatchEdge (2 * q) hΔ p.1.1 (matA (2 * q) hΔ p.1.1 (pickJ p.1.1) (hpick_ne p.1.1 p.1.2)) p.2))
  let Istar : Finset (TotalElem (GDeltaStar (2 * q))) :=
    partPriv ∪ partCross ∪ partBq ∪ partTerm ∪ partHiEdge
  -- Step 1: Total independence of Istar
  have hI_indep : IsTotalIndep (GDeltaStar (2 * q)) Istar := by
    intro x hx y hy hadj
    simp only [Istar, partPriv, partCross, partBq, partTerm, partHiEdge,
      Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.mem_attach] at hx hy
    rcases hx with (((⟨⟨i₁, r₁⟩, hi₁, rfl⟩ | ⟨⟨i₁, hi₁⟩, rfl⟩) | ⟨a₁, rfl⟩) | ⟨⟨i₁, hi₁⟩, rfl⟩) | ⟨⟨⟨i₁, hi₁⟩, r₁⟩, rfl⟩ <;>
    rcases hy with (((⟨⟨i₂, r₂⟩, hi₂, rfl⟩ | ⟨⟨i₂, hi₂⟩, rfl⟩) | ⟨a₂, rfl⟩) | ⟨⟨i₂, hi₂⟩, rfl⟩) | ⟨⟨⟨i₂, hi₂⟩, r₂⟩, rfl⟩
    · exact hadj
    · simp only [TotalGraph, totalAdj, crossEdge, Sym2.mem_iff] at hadj; rcases hadj with h | h <;> cases h
    · simp only [TotalGraph, totalAdj, qEdge, gDeltaIntEdge, Sym2.mem_iff] at hadj
      have h1 : i₁.val < q := (Finset.mem_filter.mp hi₁.1).2
      rcases hadj with h | h
      · have := congrArg Fin.val (GDeltaVert.priv.inj h).1; dsimp [qIdx] at this; omega
      · cases h
    · have hi12 : i₁ = i₂ := hadj
      have h1 : i₁.val < q := (Finset.mem_filter.mp hi₁.1).2
      have h2 : q + 1 ≤ i₂.val := (Finset.mem_filter.mp hi₂).2
      subst hi12; omega
    · simp only [TotalGraph, totalAdj, blockMatchEdge, gDeltaIntEdge, Sym2.mem_iff] at hadj
      have h1 : i₁.val < q := (Finset.mem_filter.mp hi₁.1).2
      have h2 : q + 1 ≤ i₂.val := (Finset.mem_filter.mp hi₂).2
      rcases hadj with h | h
      · have hi12 := (GDeltaVert.priv.inj h).1; subst hi12; omega
      · cases h
    · simp only [TotalGraph, totalAdj, crossEdge, Sym2.mem_iff] at hadj; rcases hadj with h | h <;> cases h
    · obtain ⟨hne, v, hv1, hv2⟩ := hadj
      simp only [crossEdge, Sym2.mem_iff] at hv1 hv2
      have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · have := (GDeltaVert.term.inj h).1; subst this; exact hne rfl
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; dsimp [qIdx] at this; omega
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; dsimp [qIdx] at this; omega
      · have := (GDeltaVert.term.inj h).2; subst this; exact hne rfl
    · obtain ⟨_, v, hv1, hv2⟩ := hadj
      simp only [crossEdge, qEdge, gDeltaIntEdge, Sym2.mem_iff] at hv1 hv2
      have h1 := (Finset.mem_filter.mp hi₁).2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · cases h
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; dsimp [qIdx] at this; omega
      · cases h
      · have := congrArg Fin.val (GDeltaVert.term.inj h).2; dsimp only at this; omega
    · simp only [TotalGraph, totalAdj, crossEdge, Sym2.mem_iff] at hadj
      have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
      rcases hadj with h | h
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; omega
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; dsimp [qIdx] at this; omega
    · obtain ⟨_, v, hv1, hv2⟩ := hadj
      simp only [crossEdge, blockMatchEdge, gDeltaIntEdge, Sym2.mem_iff] at hv1 hv2
      have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · cases h
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; omega
      · cases h
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; dsimp [qIdx] at this; omega
    · simp only [TotalGraph, totalAdj, qEdge, gDeltaIntEdge, Sym2.mem_iff] at hadj
      have h2 : i₂.val < q := (Finset.mem_filter.mp hi₂.1).2
      rcases hadj with h | h
      · have := congrArg Fin.val (GDeltaVert.priv.inj h).1; dsimp [qIdx] at this; omega
      · cases h
    · obtain ⟨_, v, hv1, hv2⟩ := hadj
      simp only [crossEdge, qEdge, gDeltaIntEdge, Sym2.mem_iff] at hv1 hv2
      have h2 := (Finset.mem_filter.mp hi₂).2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · cases h
      · cases h
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; dsimp [qIdx] at this; omega
      · have := congrArg Fin.val (GDeltaVert.term.inj h).2; dsimp only at this; omega
    · obtain ⟨hne, v, hv1, hv2⟩ := hadj
      simp only [qEdge, gDeltaIntEdge, Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · have ha := congrArg Fin.val (GDeltaVert.priv.inj h).2; dsimp only at ha
        exact hne (by congr 1; exact Fin.ext (by omega))
      · cases h
      · cases h
      · have ha := congrArg Fin.val (GDeltaVert.term.inj h).2; dsimp only at ha
        exact hne (by congr 1; exact Fin.ext (by omega))
    · simp only [TotalGraph, totalAdj, qEdge, gDeltaIntEdge, Sym2.mem_iff] at hadj
      have h2 := (Finset.mem_filter.mp hi₂).2
      rcases hadj with h | h
      · cases h
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; dsimp [qIdx] at this; omega
    · obtain ⟨_, v, hv1, hv2⟩ := hadj
      simp only [qEdge, blockMatchEdge, gDeltaIntEdge, Sym2.mem_iff] at hv1 hv2
      have h2 := (Finset.mem_filter.mp hi₂).2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · have := congrArg Fin.val (GDeltaVert.priv.inj h).1; dsimp [qIdx] at this; omega
      · cases h
      · cases h
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; dsimp [qIdx] at this; omega
    · have hi12 : i₂ = i₁ := hadj
      have h1 : q + 1 ≤ i₁.val := (Finset.mem_filter.mp hi₁).2
      have h2 : i₂.val < q := (Finset.mem_filter.mp hi₂.1).2
      subst hi12; omega
    · simp only [TotalGraph, totalAdj, crossEdge, Sym2.mem_iff] at hadj
      have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
      rcases hadj with h | h
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; omega
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; dsimp [qIdx] at this; omega
    · simp only [TotalGraph, totalAdj, qEdge, gDeltaIntEdge, Sym2.mem_iff] at hadj
      have h1 := (Finset.mem_filter.mp hi₁).2
      rcases hadj with h | h
      · cases h
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; dsimp [qIdx] at this; omega
    · rcases hadj with ⟨h1, _⟩
      have hi1 := (Finset.mem_filter.mp hi₁).2; have hp2 := hpick_lt i₂
      have hv := congrArg Fin.val h1; dsimp only at hv; omega
    · simp only [TotalGraph, totalAdj] at hadj
      by_cases hi12 : i₁ = i₂
      · subst hi12; exact blockMatchEdge_avoids_term hΔ i₁ (pickJ i₁) (hpick_ne i₁ hi₁) r₂ hadj
      · unfold blockMatchEdge gDeltaIntEdge at hadj; dsimp only at hadj
        rcases Sym2.mem_iff.mp hadj with h | h
        · cases h
        · exact hi12 (GDeltaVert.term.inj h).1
    · simp only [TotalGraph, totalAdj, blockMatchEdge, gDeltaIntEdge, Sym2.mem_iff] at hadj
      have h1 : q + 1 ≤ i₁.val := (Finset.mem_filter.mp hi₁).2
      have h2 : i₂.val < q := (Finset.mem_filter.mp hi₂.1).2
      rcases hadj with h | h
      · have hi12 := (GDeltaVert.priv.inj h).1; subst hi12; omega
      · cases h
    · obtain ⟨_, v, hv1, hv2⟩ := hadj
      simp only [crossEdge, blockMatchEdge, gDeltaIntEdge, Sym2.mem_iff] at hv1 hv2
      have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · cases h
      · cases h
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; omega
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; dsimp [qIdx] at this; omega
    · obtain ⟨_, v, hv1, hv2⟩ := hadj
      simp only [qEdge, blockMatchEdge, gDeltaIntEdge, Sym2.mem_iff] at hv1 hv2
      have h1 := (Finset.mem_filter.mp hi₁).2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · have := congrArg Fin.val (GDeltaVert.priv.inj h).1; dsimp [qIdx] at this; omega
      · cases h
      · cases h
      · have := congrArg Fin.val (GDeltaVert.term.inj h).1; dsimp [qIdx] at this; omega
    · simp only [TotalGraph, totalAdj] at hadj
      by_cases hi12 : i₁ = i₂
      · subst hi12; exact blockMatchEdge_avoids_term hΔ i₁ (pickJ i₁) (hpick_ne i₁ hi₁) r₁ hadj
      · unfold blockMatchEdge gDeltaIntEdge at hadj; dsimp only at hadj
        rcases Sym2.mem_iff.mp hadj with h | h
        · cases h
        · exact hi12 (GDeltaVert.term.inj h).1.symm
    · obtain ⟨hne, v, hv1, hv2⟩ := hadj
      by_cases hi12 : i₁ = i₂
      · subst hi12
        have hrne : r₁ ≠ r₂ := fun h => hne (by subst h; rfl)
        exact blockMatchEdge_disjoint hΔ i₁ _ hrne v ⟨hv1, hv2⟩
      · unfold blockMatchEdge gDeltaIntEdge at hv1 hv2; dsimp only at hv1 hv2
        rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h | h
        · exact hi12 (GDeltaVert.priv.inj h).1
        · cases h
        · cases h
        · exact hi12 (GDeltaVert.term.inj h).1
  -- Step 2: Cardinalities and disjointness
  have hcard_lo : loBlocks.card = q := by
    have hbij : loBlocks.card = (Finset.univ : Finset (Fin q)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ eq; exact Fin.ext (by have := congrArg Fin.val eq; dsimp only at this; exact this)
      · intro k _; exact ⟨⟨k.val, by have := k.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcard_cr : crBlocks.card = q - 1 := by
    have hbij : crBlocks.card = (Finset.univ : Finset (Fin (q - 1))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ eq; exact Fin.ext (by have := congrArg Fin.val eq; dsimp only at this; exact this)
      · intro k _; exact ⟨⟨k.val, by have := k.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcard_hi : hiBlocks.card = q := by
    have hbij : hiBlocks.card = (Finset.univ : Finset (Fin q)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val - (q + 1), by have := i.isLt; have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb eq
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val eq; dsimp only at hv; exact Fin.ext (by omega)
      · intro k _
        exact ⟨⟨k.val + (q + 1), by have := k.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcard_priv : partPriv.card = q * (2 * q - 1) := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ eq; rcases GDeltaVert.priv.inj (Sum.inl.inj eq) with ⟨rfl, rfl⟩; rfl)]
    rw [Finset.card_product, hcard_lo, Finset.card_univ, Fintype.card_fin]
  have hcard_cross : partCross.card = q - 1 := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ eq
      have hv := congrArg Subtype.val (Sum.inr.inj eq); unfold crossEdge at hv; dsimp only at hv
      rw [Sym2.eq_iff] at hv
      have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
      rcases hv with ⟨hp, _⟩ | ⟨hp, _⟩
      · exact Subtype.ext (GDeltaVert.term.inj hp).1
      · have := congrArg Fin.val (GDeltaVert.term.inj hp).1; dsimp [qIdx] at this; omega)]
    rw [Finset.card_attach, hcard_cr]
  have hcard_bq : partBq.card = q := by
    rw [Finset.card_image_of_injective _ (by
      intro a₁ a₂ eq
      have hv := congrArg Subtype.val (Sum.inr.inj eq); unfold qEdge gDeltaIntEdge at hv; dsimp only at hv
      rw [Sym2.eq_iff] at hv
      rcases hv with ⟨hp, _⟩ | ⟨hp, _⟩
      · have := congrArg Fin.val (GDeltaVert.priv.inj hp).2; dsimp only at this; exact Fin.ext (by omega)
      · cases hp)]
    rw [Finset.card_univ, Fintype.card_fin]
  have hcard_term : partTerm.card = q := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨i₁, _⟩ ⟨i₂, _⟩ eq; exact Subtype.ext (GDeltaVert.term.inj (Sum.inl.inj eq)).1)]
    rw [Finset.card_attach, hcard_hi]
  have hcard_hiedge : partHiEdge.card = q * (2 * q - 1) := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨⟨i₁, hi₁⟩, r₁⟩ ⟨⟨i₂, hi₂⟩, r₂⟩ eq
      have hv := congrArg Subtype.val (Sum.inr.inj eq); unfold blockMatchEdge gDeltaIntEdge at hv; dsimp only at hv
      rw [Sym2.eq_iff] at hv
      rcases hv with ⟨hp, _⟩ | ⟨hp, _⟩
      · rcases GDeltaVert.priv.inj hp with ⟨rfl, rfl⟩; rfl
      · cases hp)]
    rw [Finset.card_product, Finset.card_attach, hcard_hi, Finset.card_univ, Fintype.card_fin]
  have hdisj_pc : Disjoint partPriv partCross := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [partPriv, partCross, Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; cases h
  have hdisj_pc_bq : Disjoint (partPriv ∪ partCross) partBq := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [partPriv, partCross, partBq, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩ | ⟨⟨i, hi⟩, _, rfl⟩ <;> rcases hy with ⟨a, _, h⟩
    · cases h
    · have hv := congrArg Subtype.val (Sum.inr.inj h); unfold qEdge gDeltaIntEdge crossEdge at hv; dsimp only at hv
      rw [Sym2.eq_iff] at hv; rcases hv with ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
  have hdisj_pcbq_t : Disjoint (partPriv ∪ partCross ∪ partBq) partTerm := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [partPriv, partCross, partBq, partTerm, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rcases hy with ⟨_, _, h⟩
    · cases Sum.inl.inj h
    · cases h
    · cases h
  have hdisj_all_he : Disjoint (partPriv ∪ partCross ∪ partBq ∪ partTerm) partHiEdge := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [partPriv, partCross, partBq, partTerm, partHiEdge, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with ((⟨_, _, rfl⟩ | ⟨⟨i, hi⟩, _, rfl⟩) | ⟨a, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
    rcases hy with ⟨⟨⟨j, hj⟩, r⟩, _, h⟩
    · cases h
    · have hv := congrArg Subtype.val (Sum.inr.inj h); unfold blockMatchEdge gDeltaIntEdge crossEdge at hv; dsimp only at hv
      rw [Sym2.eq_iff] at hv; rcases hv with ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
    · have hv := congrArg Subtype.val (Sum.inr.inj h); unfold blockMatchEdge qEdge gDeltaIntEdge at hv; dsimp only at hv
      rw [Sym2.eq_iff] at hv
      rcases hv with ⟨h', _⟩ | ⟨h', _⟩
      · have hj' := (Finset.mem_filter.mp hj).2
        have := congrArg Fin.val (GDeltaVert.priv.inj h').1; dsimp [qIdx] at this; omega
      · cases h'
    · cases h
  have hcard_I : Istar.card = 4 * q * q + q - 1 := by
    rw [Finset.card_union_of_disjoint hdisj_all_he, Finset.card_union_of_disjoint hdisj_pcbq_t,
        Finset.card_union_of_disjoint hdisj_pc_bq, Finset.card_union_of_disjoint hdisj_pc,
        hcard_priv, hcard_cross, hcard_bq, hcard_term, hcard_hiedge]
    zify [show 1 ≤ 2 * q by omega, show 1 ≤ q by omega, show 1 ≤ 4 * q * q + q by nlinarith]
    ring
  -- Step 3: Exact color counts inside Istar
  have hqEdge_col : ∀ a : Fin q,
      gDeltaStarColoring (2 * q) hΔ (Sum.inr (qEdge a)) =
        ⟨(2 * a.val + 1 + σ) % (2 * q), by have := Nat.mod_lt (2 * a.val + 1 + σ) (by omega : 0 < 2 * q); omega⟩ := by
    intro a; dsimp [qEdge]
    rw [gDeltaStarColoring_intEdge]
    have hA : (matA (2 * q) hΔ qIdx ⟨q + a.val + 1, by have := a.isLt; omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp [qIdx] at this; omega)).val = a.val := by
      rw [matA_val]; simp only [heven, ↓reduceIte, cycShift, qIdx]
      have hlt : q < q + a.val + 1 := by omega
      simp only [hlt, ↓reduceIte]; omega
    apply Fin.ext; dsimp only; rw [hA]; congr 1; omega
  have hfilter_Δ : (Istar.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = ⟨2 * q, by omega⟩)).card =
      q * (2 * q - 1) + (q - 1) := by
    have heq : Istar.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = ⟨2 * q, by omega⟩) = partPriv ∪ partCross := by
      ext x; simp only [Istar, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨(((hx | hx) | hx) | hx) | hx, hcol⟩
        · exact Or.inl hx
        · exact Or.inr hx
        · simp only [partBq, Finset.mem_image] at hx; obtain ⟨a, _, rfl⟩ := hx
          have hv := congrArg Fin.val hcol; rw [hqEdge_col] at hv; dsimp only at hv
          have := Nat.mod_lt (2 * a.val + 1 + σ) (by omega : 0 < 2 * q); omega
        · simp only [partTerm, Finset.mem_image] at hx; obtain ⟨⟨i, hi⟩, _, rfl⟩ := hx
          have hv := congrArg Fin.val hcol; rw [gDeltaStarColoring_term] at hv; dsimp only at hv
          have := (matA (2 * q) hΔ i (pickJ i) (hpick_ne i hi)).isLt; omega
        · simp only [partHiEdge, Finset.mem_image] at hx; obtain ⟨⟨⟨i, hi⟩, r⟩, _, rfl⟩ := hx
          have hv := congrArg Fin.val hcol; rw [blockMatchEdge_color] at hv; dsimp only at hv
          have := Nat.mod_lt ((matA (2 * q) hΔ i (pickJ i) (hpick_ne i hi)).val + 2 + 2 * r.val) (by omega : 0 < 2 * q); omega
      · rintro (hx | hx)
        · refine ⟨Or.inl (Or.inl (Or.inl (Or.inl hx))), ?_⟩
          simp only [partPriv, Finset.mem_image] at hx; obtain ⟨⟨i, r⟩, _, rfl⟩ := hx; rfl
        · refine ⟨Or.inl (Or.inl (Or.inl (Or.inr hx))), ?_⟩
          simp only [partCross, Finset.mem_image] at hx; obtain ⟨⟨i, hi⟩, _, rfl⟩ := hx; rfl
    rw [heq, Finset.card_union_of_disjoint hdisj_pc, hcard_priv, hcard_cross]
  have hfilter_bq : ∀ c : Fin (2 * q + 1), c.val < 2 * q →
      (partBq.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c)).card =
        if c.val % 2 = (1 + σ) % 2 then 1 else 0 := by
    intro c hc
    have hmod_bq : ∀ a : Fin q, (2 * a.val + 1 + σ) % (2 * q) =
        if 2 * a.val + 1 + σ < 2 * q then 2 * a.val + 1 + σ else 0 := by
      intro a; have ha := a.isLt
      by_cases hlt : 2 * a.val + 1 + σ < 2 * q
      · rw [Nat.mod_eq_of_lt hlt]; simp [hlt]
      · have heq2q : 2 * a.val + 1 + σ = 2 * q := by dsimp [σ] at hlt ⊢; split_ifs at hlt ⊢ <;> omega
        rw [heq2q, Nat.mod_self]; simp
    by_cases hpar : c.val % 2 = (1 + σ) % 2
    · simp only [hpar, ↓reduceIte]
      let a0 : Fin q :=
        if h0 : σ = 1 ∧ c.val = 0 then ⟨q - 1, by omega⟩
        else ⟨(c.val - 1 - σ) / 2, by dsimp [σ] at hpar ⊢; split_ifs at hpar ⊢ <;> omega⟩
      have ha0_col : gDeltaStarColoring (2 * q) hΔ (Sum.inr (qEdge a0)) = c := by
        rw [hqEdge_col]; apply Fin.ext; dsimp only; rw [hmod_bq a0]
        by_cases h0 : σ = 1 ∧ c.val = 0
        · have ha0v : a0.val = q - 1 := by dsimp only [a0]; rw [dite_eq_left_of_eq_true (eq_true h0)]
          rw [ha0v, h0.1, h0.2]; split_ifs <;> omega
        · have ha0v : a0.val = (c.val - 1 - σ) / 2 := by dsimp only [a0]; rw [dite_eq_right_of_eq_false (eq_false h0)]
          rw [ha0v]; dsimp [σ] at h0 hpar ⊢; split_ifs at h0 hpar ⊢ <;> omega
      have hsing : partBq.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c) = {Sum.inr (qEdge a0)} := by
        ext x; simp only [partBq, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨a, rfl⟩, hcol⟩
          have hv := congrArg Fin.val (hcol.trans ha0_col.symm)
          rw [hqEdge_col, hqEdge_col] at hv; dsimp only at hv
          rw [hmod_bq a, hmod_bq a0] at hv
          have ha := a.isLt; have ha0 := a0.isLt
          have hEq : a = a0 := Fin.ext (by dsimp [σ] at hv; split_ifs at hv <;> omega)
          rw [hEq]
        · rintro rfl; exact ⟨⟨a0, rfl⟩, ha0_col⟩
      rw [hsing, Finset.card_singleton]
    · simp only [hpar, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hcol
      simp only [partBq, Finset.mem_image] at hx; obtain ⟨a, _, rfl⟩ := hx
      have hv := congrArg Fin.val hcol; rw [hqEdge_col] at hv; dsimp only at hv
      have : ((2 * a.val + 1 + σ) % (2 * q)) % 2 = (1 + σ) % 2 := by
        rw [Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]; omega
      omega
  have hodd_blocks : (hiBlocks.attach.filter (fun p => wantOdd p.1 = true)).card = nOdd := by
    have hnle : nOdd ≤ q := by dsimp [nOdd]; split_ifs <;> omega
    have hbij : (hiBlocks.attach.filter (fun p => wantOdd p.1 = true)).card =
        (Finset.univ : Finset (Fin nOdd)).card := by
      refine Finset.card_bij (fun p hp =>
        ⟨p.1.val - (q + 1), by
          have hw := (Finset.mem_filter.mp hp).2
          dsimp [wantOdd] at hw; exact of_decide_eq_true hw⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ eq
        have ha := (Finset.mem_filter.mp a.2).2; have hb := (Finset.mem_filter.mp b.2).2
        have hv := congrArg Fin.val eq; dsimp only at hv
        exact Subtype.ext (Fin.ext (by omega))
      · intro k _
        let i : Fin (2 * q + 1) := ⟨k.val + (q + 1), by have := k.isLt; omega⟩
        have hi : i ∈ hiBlocks := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i]; omega⟩
        refine ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, Fin.ext (by dsimp [i]; omega)⟩
        dsimp [wantOdd, i]; rw [decide_eq_true_eq]; have := k.isLt; omega
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have heven_blocks : (hiBlocks.attach.filter (fun p => wantOdd p.1 = false)).card = q - nOdd := by
    have htot := Finset.card_filter_add_card_filter_not (s := hiBlocks.attach) (p := fun p => wantOdd p.1 = true)
    have hnot : hiBlocks.attach.filter (fun p => ¬ wantOdd p.1 = true) =
        hiBlocks.attach.filter (fun p => wantOdd p.1 = false) := by
      ext p; simp
    rw [hnot, hodd_blocks, Finset.card_attach, hcard_hi] at htot; omega
  have hfilter_lt : ∀ c : Fin (2 * q + 1), c.val < 2 * q →
      (Istar.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c)).card =
        if c.val % 2 = 1 then q + 1 else q := by
    intro c hc
    have hsplit : Istar.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c) =
        partBq.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c) ∪
        partTerm.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c) ∪
        partHiEdge.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c) := by
      ext x; simp only [Istar, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨(((hx | hx) | hx) | hx) | hx, hcol⟩
        · simp only [partPriv, Finset.mem_image] at hx; obtain ⟨⟨i, r⟩, _, rfl⟩ := hx
          have hv := congrArg Fin.val hcol; rw [gDeltaStarColoring_priv] at hv; dsimp only at hv; omega
        · simp only [partCross, Finset.mem_image] at hx; obtain ⟨⟨i, hi⟩, _, rfl⟩ := hx
          have hv := congrArg Fin.val hcol; rw [gDeltaStarColoring_cross] at hv; dsimp only at hv; omega
        · exact Or.inl (Or.inl ⟨hx, hcol⟩)
        · exact Or.inl (Or.inr ⟨hx, hcol⟩)
        · exact Or.inr ⟨hx, hcol⟩
      · rintro ((⟨hx, hcol⟩ | ⟨hx, hcol⟩) | ⟨hx, hcol⟩)
        · exact ⟨Or.inl (Or.inl (Or.inr hx)), hcol⟩
        · exact ⟨Or.inl (Or.inr hx), hcol⟩
        · exact ⟨Or.inr hx, hcol⟩
    rw [hsplit]
    have hd_bt : Disjoint (partBq.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c))
        (partTerm.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (Disjoint.mono_left Finset.subset_union_right hdisj_pcbq_t)
    have hd_bthe : Disjoint (partBq.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c) ∪
        partTerm.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c))
        (partHiEdge.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c)) := by
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (Disjoint.mono_left (le_trans Finset.subset_union_right Finset.subset_union_left) hdisj_all_he)
      · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (Disjoint.mono_left Finset.subset_union_right hdisj_all_he)
    rw [Finset.card_union_of_disjoint hd_bthe, Finset.card_union_of_disjoint hd_bt]
    have hterm_sum : (partTerm.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c)).card =
        ∑ p ∈ hiBlocks.attach,
          if gDeltaStarColoring (2 * q) hΔ (Sum.inl (.term p.1 (pickJ p.1) (hpick_ne p.1 p.2))) = c then 1 else 0 := by
      rw [← Finset.card_filter]
      refine (Finset.card_bij (fun p _ => Sum.inl (.term p.1 (pickJ p.1) (hpick_ne p.1 p.2))) ?_ ?_ ?_).symm
      · intro p hp; rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_image.mpr ⟨p, hp.1, rfl⟩, hp.2⟩
      · intro a _ b _ eq; exact Subtype.ext (GDeltaVert.term.inj (Sum.inl.inj eq)).1
      · intro x hx; rw [Finset.mem_filter] at hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx.1
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, hx.2⟩, rfl⟩
    have hhe_sum : (partHiEdge.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c)).card =
        ∑ p ∈ hiBlocks.attach,
          (Finset.univ.filter (fun r : Fin (2 * q - 1) =>
            gDeltaStarColoring (2 * q) hΔ (Sum.inr (blockMatchEdge (2 * q) hΔ p.1
              (matA (2 * q) hΔ p.1 (pickJ p.1) (hpick_ne p.1 p.2)) r)) = c)).card := by
      have hbij : (partHiEdge.filter (fun x => gDeltaStarColoring (2 * q) hΔ x = c)).card =
          ((hiBlocks.attach ×ˢ (Finset.univ : Finset (Fin (2 * q - 1)))).filter (fun pr =>
            gDeltaStarColoring (2 * q) hΔ (Sum.inr (blockMatchEdge (2 * q) hΔ pr.1.1
              (matA (2 * q) hΔ pr.1.1 (pickJ pr.1.1) (hpick_ne pr.1.1 pr.1.2)) pr.2)) = c)).card := by
        refine (Finset.card_bij
          (fun pr _ => Sum.inr (blockMatchEdge (2 * q) hΔ pr.1.1
            (matA (2 * q) hΔ pr.1.1 (pickJ pr.1.1) (hpick_ne pr.1.1 pr.1.2)) pr.2))
          ?_ ?_ ?_).symm
        · intro pr hpr; rw [Finset.mem_filter] at hpr ⊢
          exact ⟨Finset.mem_image.mpr ⟨pr, hpr.1, rfl⟩, hpr.2⟩
        · intro ⟨⟨i₁, hi₁⟩, r₁⟩ _ ⟨⟨i₂, hi₂⟩, r₂⟩ _ eq
          have hv := congrArg Subtype.val (Sum.inr.inj eq); unfold blockMatchEdge gDeltaIntEdge at hv; dsimp only at hv
          rw [Sym2.eq_iff] at hv
          rcases hv with ⟨hp, _⟩ | ⟨hp, _⟩
          · rcases GDeltaVert.priv.inj hp with ⟨rfl, rfl⟩; rfl
          · cases hp
        · intro x hx; rw [Finset.mem_filter] at hx
          obtain ⟨pr, hpr, rfl⟩ := Finset.mem_image.mp hx.1
          exact ⟨pr, Finset.mem_filter.mpr ⟨hpr, hx.2⟩, rfl⟩
      rw [hbij, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
    rw [hfilter_bq c hc, hterm_sum, hhe_sum, add_assoc, ← Finset.sum_add_distrib]
    have hcongr : ∑ p ∈ hiBlocks.attach,
        ((if gDeltaStarColoring (2 * q) hΔ (Sum.inl (.term p.1 (pickJ p.1) (hpick_ne p.1 p.2))) = c then 1 else 0) +
         (Finset.univ.filter (fun r : Fin (2 * q - 1) =>
           gDeltaStarColoring (2 * q) hΔ (Sum.inr (blockMatchEdge (2 * q) hΔ p.1
             (matA (2 * q) hΔ p.1 (pickJ p.1) (hpick_ne p.1 p.2)) r)) = c)).card) =
        ∑ p ∈ hiBlocks.attach, if (c.val % 2 = 1 ↔ wantOdd p.1 = true) then 2 else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [even_parity_block_color_count hq p.1 (pickJ p.1) (hpick_ne p.1 p.2) c hc]
      have hp := hpick_parity p.1 p.2
      by_cases h1 : c.val % 2 = 1 <;> by_cases h2 : wantOdd p.1 = true <;>
        simp [h1, h2] at hp ⊢ <;> omega
    rw [hcongr]
    by_cases hc_odd : c.val % 2 = 1
    · have hsum2 : (∑ p ∈ hiBlocks.attach, if (c.val % 2 = 1 ↔ wantOdd p.1 = true) then 2 else 0) =
          2 * nOdd := by
        simp only [hc_odd, true_iff]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hodd_blocks, mul_comm]
      rw [hsum2]
      by_cases hqe : q % 2 = 0
      · have hσ : σ = 0 := by dsimp [σ]; simp [hqe]
        have hn : nOdd = q / 2 := by dsimp [nOdd]; simp [hqe]
        rw [hσ, hn]; simp [hc_odd]; omega
      · have hσ : σ = 1 := by dsimp [σ]; simp [hqe]
        have hn : nOdd = (q + 1) / 2 := by dsimp [nOdd]; simp [hqe]
        rw [hσ, hn]; simp [hc_odd]; omega
    · have hsum2 : (∑ p ∈ hiBlocks.attach, if (c.val % 2 = 1 ↔ wantOdd p.1 = true) then 2 else 0) =
          2 * (q - nOdd) := by
        simp only [hc_odd, false_iff, Bool.not_eq_true]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, heven_blocks, mul_comm]
      have hc_ev : c.val % 2 = 0 := by omega
      rw [hsum2]
      by_cases hqe : q % 2 = 0
      · have hσ : σ = 0 := by dsimp [σ]; simp [hqe]
        have hn : nOdd = q / 2 := by dsimp [nOdd]; simp [hqe]
        rw [hσ, hn]; simp [hc_ev]; omega
      · have hσ : σ = 1 := by dsimp [σ]; simp [hqe]
        have hn : nOdd = (q + 1) / 2 := by dsimp [nOdd]; simp [hqe]
        rw [hσ, hn]; simp [hc_ev]; omega
  -- Step 4: Final class sizes
  let φ := recolorIndep (GDeltaStar (2 * q)) (gDeltaStarColoring (2 * q) hΔ) Istar
  have hbase := gDeltaStarColoring_class_sizes hΔ
  have harith := even_card_arith hq
  have hsz_last : (colorClass (GDeltaStar (2 * q)) φ (Fin.last (2 * q + 1))).card = 4 * q * q + q - 1 := by
    rw [card_colorClass_recolorIndep_last, hcard_I]
  have hsz_Δ : (colorClass (GDeltaStar (2 * q)) φ (⟨2 * q, by omega⟩ : Fin (2 * q + 1)).castSucc).card =
      4 * q * q + q := by
    rw [(card_colorClass_recolorIndep_castSucc (GDeltaStar (2 * q)) (gDeltaStarColoring (2 * q) hΔ) Istar ⟨2 * q, by omega⟩).1,
        hfilter_Δ]
    have h2 := hbase.1
    rw [harith.1] at h2
    have hbase_eq : (colorClass (GDeltaStar (2 * q)) (gDeltaStarColoring (2 * q) hΔ) ⟨2 * q, by omega⟩).card =
        6 * q * q + q - 1 := by omega
    rw [hbase_eq, harith.2.1, harith.2.2.1]
  have hsz_lt : ∀ c0 : Fin (2 * q + 1), c0.val < 2 * q →
      (colorClass (GDeltaStar (2 * q)) φ c0.castSucc).card =
        if c0.val % 2 = 1 then 4 * q * q + q - 1 else 4 * q * q + q := by
    intro c0 hc0
    rw [(card_colorClass_recolorIndep_castSucc (GDeltaStar (2 * q)) (gDeltaStarColoring (2 * q) hΔ) Istar c0).1,
        hbase.2 c0 hc0, hfilter_lt c0 hc0]
    have hmul : 2 * q * (2 * q + 1) = 4 * q * q + 2 * q := by ring
    rw [hmul]; split_ifs <;> omega
  have hsz_all : ∀ c : Fin (2 * q + 2),
      (colorClass (GDeltaStar (2 * q)) φ c).card =
        if c.val % 2 = 1 then 4 * q * q + q - 1 else 4 * q * q + q := by
    intro c
    refine Fin.lastCases ?_ (fun c0 => ?_) c
    · rw [hsz_last]; simp [Fin.val_last]
    · by_cases hc0 : c0.val < 2 * q
      · rw [hsz_lt c0 hc0]; simp [Fin.val_castSucc]
      · have heq : c0 = ⟨2 * q, by omega⟩ := Fin.ext (by have := c0.isLt; dsimp only; omega)
        rw [heq, hsz_Δ]; simp
  refine ⟨φ, ⟨recolorIndep_proper (GDeltaStar (2 * q)) (gDeltaStarColoring_proper hΔ) hI_indep, ?_⟩, ?_, ?_⟩
  · intro c₁ c₂; rw [hsz_all c₁, hsz_all c₂]; split_ifs <;> omega
  · have hpos : 4 * q * q + q - 1 ≠ 4 * q * q + q := harith.2.2.2
    have hflt : Finset.univ.filter (fun c : Fin (2 * q + 2) =>
        (colorClass (GDeltaStar (2 * q)) φ c).card = 4 * q * q + q) =
        Finset.univ.filter (fun c : Fin (2 * q + 2) => c.val % 2 = 0) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsz_all c]
      split_ifs with h <;> constructor <;> intro h' <;> omega
    rw [hflt]
    have hbij : (Finset.univ.filter (fun c : Fin (2 * q + 2) => c.val % 2 = 0)).card =
        (Finset.univ : Finset (Fin (q + 1))).card := by
      refine Finset.card_bij (fun c _ => ⟨c.val / 2, by have := c.isLt; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb eq
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val eq; dsimp only at hv; exact Fin.ext (by omega)
      · intro k _
        exact ⟨⟨2 * k.val, by have := k.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  · have hpos : 4 * q * q + q - 1 ≠ 4 * q * q + q := harith.2.2.2
    have hflt : Finset.univ.filter (fun c : Fin (2 * q + 2) =>
        (colorClass (GDeltaStar (2 * q)) φ c).card = 4 * q * q + q - 1) =
        Finset.univ.filter (fun c : Fin (2 * q + 2) => c.val % 2 = 1) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsz_all c]
      split_ifs with h <;> constructor <;> intro h' <;> omega
    rw [hflt]
    have hbij : (Finset.univ.filter (fun c : Fin (2 * q + 2) => c.val % 2 = 1)).card =
        (Finset.univ : Finset (Fin (q + 1))).card := by
      refine Finset.card_bij (fun c _ => ⟨c.val / 2, by have := c.isLt; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb eq
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val eq; dsimp only at hv; exact Fin.ext (by omega)
      · intro k _
        exact ⟨⟨2 * k.val + 1, by have := k.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Exact equitable total chromatic number predicate: an equitable `k`-total coloring exists and
no equitable `m`-total coloring exists for any `m < k`. -/
def ChiEquitableEq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Prop :=
  (∃ φ : TotalElem G → Fin k, IsEquitableTotalColoring G k φ) ∧
  ∀ m : ℕ, m < k → ¬ ∃ φ : TotalElem G → Fin m, IsEquitableTotalColoring G m φ

/-- **Paper Theorem `thm:gdeltaequitable` (Equitable total colorings of $G_\Delta^*$)**:
For every $\Delta \ge 3$:
1. $\chi_e''(G_\Delta^*) = \Delta + 2$;
2. For odd $\Delta$, there is an equitable $(\Delta + 2)$-total coloring with every class of size
   $(\Delta + 1)(2\Delta - 1)/2$;
3. For even $\Delta = 2q$, there is an equitable $(2q + 2)$-total coloring with $q + 1$ classes of
   size $4q^2 + q$ and $q + 1$ classes of size $4q^2 + q - 1$. -/
theorem paper_gDeltaStar_equitable {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ChiEquitableEq (GDeltaStar Δ) (Δ + 2) ∧
    (Δ % 2 = 1 → ∃ φ : TotalElem (GDeltaStar Δ) → Fin (Δ + 2),
      IsEquitableTotalColoring (GDeltaStar Δ) (Δ + 2) φ ∧
      ∀ c : Fin (Δ + 2), (colorClass (GDeltaStar Δ) φ c).card = ((Δ + 1) * (2 * Δ - 1)) / 2) ∧
    (∀ q : ℕ, Δ = 2 * q → ∃ φ : TotalElem (GDeltaStar (2 * q)) → Fin (2 * q + 2),
      IsEquitableTotalColoring (GDeltaStar (2 * q)) (2 * q + 2) φ ∧
      (Finset.univ.filter (fun c : Fin (2 * q + 2) =>
        (colorClass (GDeltaStar (2 * q)) φ c).card = 4 * q * q + q)).card = q + 1 ∧
      (Finset.univ.filter (fun c : Fin (2 * q + 2) =>
        (colorClass (GDeltaStar (2 * q)) φ c).card = 4 * q * q + q - 1)).card = q + 1) := by
  have hno_lt : ∀ m : ℕ, m < Δ + 2 → ¬ ∃ φ : TotalElem (GDeltaStar Δ) → Fin m,
      IsEquitableTotalColoring (GDeltaStar Δ) m φ := by
    intro m hm ⟨φ, hprop, heq⟩
    have : Nonempty (GDeltaVert Δ) := ⟨.priv ⟨0, by omega⟩ ⟨0, by omega⟩⟩
    have hge := maxDegree_add_one_le_of_totalColoring (GDeltaStar Δ) ⟨φ, hprop⟩
    rw [gDeltaStar_maxDegree hΔ] at hge
    have hm_eq : m = Δ + 1 := by omega
    subst hm_eq
    exact gDeltaStar_no_equitable_coloring hΔ ⟨φ, hprop, heq⟩
  have hex : ∃ φ : TotalElem (GDeltaStar Δ) → Fin (Δ + 2),
      IsEquitableTotalColoring (GDeltaStar Δ) (Δ + 2) φ := by
    by_cases hodd : Δ % 2 = 1
    · obtain ⟨φ, hφ, _⟩ := gDeltaStar_equitable_odd hΔ hodd
      exact ⟨φ, hφ⟩
    · have h2q : Δ = 2 * (Δ / 2) := by omega
      have hq : 2 ≤ Δ / 2 := by omega
      generalize Δ / 2 = q at h2q hq
      subst h2q
      obtain ⟨φ, hφ, _, _⟩ := gDeltaStar_equitable_even hq
      exact ⟨φ, hφ⟩
  refine ⟨⟨hex, hno_lt⟩, fun hodd => gDeltaStar_equitable_odd hΔ hodd, fun q hq => ?_⟩
  exact gDeltaStar_equitable_even (by omega : 2 ≤ q)

end VizingTotal
