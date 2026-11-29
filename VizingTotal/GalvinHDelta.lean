/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import VizingTotal.Basic
public import VizingTotal.DeltaSeparation
public import VizingTotal.EquitableGDelta
public import VizingTotal.FanPeel

import Mathlib.Tactic

/-!
# Galvin's Theorem, Theorem `thm:hdelta`, and Proposition `prop:hfour` (`VizingTotal.GalvinHDelta`)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Proves unconditionally in pure-kernel Lean 4:
- **Bondy–Boppana–Siegel Kernel Lemma (`kernel_list_coloring`)**: Every kernel-perfect
  orientation `D` on a finite set is list-colorable whenever `|L(x)| ≥ d^+(x) + 1`.
- **Galvin's List Edge-Coloring Theorem (`galvin_bipartite_list_edge_coloring`)**: Every
  finite bipartite graph `G` with `Δ(G) ≤ D` is `D`-list edge-colorable (via König's theorem
  + one-step Gale–Shapley deferred acceptance kernel existence + kernel list coloring).
- **Bipartite List Total Coloring Bound (`bipartite_list_total_colorable`)**: Every finite
  bipartite graph `G` satisfies `χ_ℓ''(G) ≤ Δ(G) + 2`.
- **Theorem `thm:hdelta` (`paper_hDeltaStar`)**: For every `Δ ≥ 3`, the bipartite `Δ`-regular
  graph `H_Δ^*` has `4Δ - 2` vertices, `Δ(2Δ - 1)` edges, a `4`-cycle, is Type 1, has forced
  `(Δ + 1)`-class sizes `(3Δ - 2, 2Δ, …, 2Δ)`, has `χ_e''(H_3^*) = 4` and `χ_e''(H_Δ^*) = Δ + 2`
  for `Δ ≥ 4`, has `χ_ℓ''(H_Δ^*) = Δ + 2` for `Δ ≥ 5`, and for `Δ = 4` admits a proper list
  total coloring for EVERY `5`-list assignment that gives one list to each block.
- **Proposition `prop:hfour` (`paper_hFourFour`)**: The `4`-regular bipartite graph `H_4^{(4)}`
  has `28` vertices, `56` edges, is Type 1, and satisfies `χ_ℓ''(H_4^{(4)}) = 6`.
-/

@[expose] public section

namespace VizingTotal

open Finset

/-! ## Section 1: Kernel List-Coloring Lemma & Galvin's Theorem -/

section Galvin

variable {U α : Type*} [Fintype U] [DecidableEq U] [DecidableEq α]

/-- A kernel of a directed relation `D` on a subset `S : Finset U`: an independent, absorbing
subset `K ⊆ S`. -/
def IsKernelOn (D : U → U → Prop) (S K : Finset U) : Prop :=
  K ⊆ S ∧
  (∀ x ∈ K, ∀ y ∈ K, ¬ D x y) ∧
  (∀ x ∈ S, x ∉ K → ∃ y ∈ K, D x y)

/-- **Bondy–Boppana–Siegel Kernel Lemma**: If every subset `S : Finset U` admits a kernel under
`D`, then for every list assignment `L : U → Finset α` with `d^+(x) < |L(x)|` for all `x`,
there is a proper `L`-list coloring of `D`. -/
theorem kernel_list_coloring (D : U → U → Prop) [DecidableRel D]
    (hkp : ∀ S : Finset U, ∃ K : Finset U, IsKernelOn D S K)
    (L : U → Finset α)
    (hdeg : ∀ x : U, (Finset.univ.filter (fun y => D x y)).card < (L x).card) :
    ∃ f : U → α, (∀ x : U, f x ∈ L x) ∧ (∀ x y : U, D x y → f x ≠ f y) := by
  classical
  -- Induct on A.card for a subset A : Finset U
  have hsub : ∀ (n : ℕ) (A : Finset U) (LA : U → Finset α),
      A.card ≤ n →
      (∀ x ∈ A, (A.filter (fun y => D x y)).card < (LA x).card) →
      ∃ f : U → α, (∀ x ∈ A, f x ∈ LA x) ∧ (∀ x ∈ A, ∀ y ∈ A, D x y → f x ≠ f y) := by
    intro n
    induction n with
    | zero =>
      intro A LA hA _
      have hemp : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hA)
      subst hemp
      -- Need an inhabitant of α? No: if A = ∅ we only need `U → α` when U is nonempty;
      -- actually if `U` is empty `IsEmpty.elim` works, else pick any `x₀ : U`, `L x₀` is nonempty!
      by_cases hU : IsEmpty U
      · exact ⟨fun x => hU.elim x, fun _ h => absurd h (Finset.notMem_empty _),
          fun _ h => absurd h (Finset.notMem_empty _)⟩
      · rw [not_isEmpty_iff] at hU
        obtain ⟨u₀⟩ := hU
        have hne : (L u₀).Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) (hdeg u₀))
        obtain ⟨a₀, _⟩ := hne
        exact ⟨fun _ => a₀, fun _ h => absurd h (Finset.notMem_empty _),
          fun _ h => absurd h (Finset.notMem_empty _)⟩
    | succ n ih =>
      intro A LA hA hdegA
      by_cases hA0 : A = ∅
      · subst hA0; exact ih ∅ LA (Nat.zero_le _) hdegA
      · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
        have hLx0 : (LA x₀).Nonempty :=
          Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) (hdegA x₀ hx₀))
        obtain ⟨c, hc⟩ := hLx0
        let S : Finset U := A.filter (fun x => c ∈ LA x)
        have hx₀S : x₀ ∈ S := Finset.mem_filter.mpr ⟨hx₀, hc⟩
        obtain ⟨K, hKsub, hKind, hKabs⟩ := hkp S
        have hK_ne : K.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          obtain ⟨y, hy, _⟩ := hKabs x₀ hx₀S (by simp [hemp])
          rw [hemp] at hy; exact Finset.notMem_empty y hy
        have hK_sub_A : K ⊆ A := hKsub.trans (Finset.filter_subset _ _)
        let A' : Finset U := A \ K
        have hA'_card : A'.card ≤ n := by
          rw [Finset.card_sdiff_of_subset hK_sub_A]
          have := Finset.card_pos.mpr hK_ne; omega
        let LA' : U → Finset α := fun x => (LA x).erase c
        have hdegA' : ∀ x ∈ A', (A'.filter (fun y => D x y)).card < (LA' x).card := by
          intro x hx
          have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
          have hxnotK : x ∉ K := (Finset.mem_sdiff.mp hx).2
          have hsub_flt : A'.filter (fun y => D x y) ⊆ A.filter (fun y => D x y) :=
            Finset.filter_subset_filter _ Finset.sdiff_subset
          by_cases hcx : c ∈ LA x
          · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxA, hcx⟩
            obtain ⟨y, hyK, hDxy⟩ := hKabs x hxS hxnotK
            have hy_in : y ∈ A.filter (fun z => D x z) := Finset.mem_filter.mpr ⟨hK_sub_A hyK, hDxy⟩
            have hsub_erase : A'.filter (fun z => D x z) ⊆ (A.filter (fun z => D x z)).erase y := by
              intro z hz
              have hz' := Finset.mem_filter.mp hz
              refine Finset.mem_erase.mpr ⟨fun hzy => (Finset.mem_sdiff.mp hz'.1).2 (hzy ▸ hyK),
                Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz'.1).1, hz'.2⟩⟩
            have hle := Finset.card_le_card hsub_erase
            rw [Finset.card_erase_of_mem hy_in] at hle
            have hLA' : (LA' x).card = (LA x).card - 1 := Finset.card_erase_of_mem hcx
            have h1 := hdegA x hxA
            have hpos : 1 ≤ (A.filter (fun z => D x z)).card := Finset.card_pos.mpr ⟨y, hy_in⟩
            omega
          · have hLA' : LA' x = LA x := Finset.erase_eq_of_notMem hcx
            rw [hLA']
            exact lt_of_le_of_lt (Finset.card_le_card hsub_flt) (hdegA x hxA)
        obtain ⟨f', hf'_mem, hf'_prop⟩ := ih A' LA' hA'_card hdegA'
        refine ⟨fun x => if x ∈ K then c else f' x, fun x hx => ?_, fun x hx y hy hDxy => ?_⟩
        · by_cases hxK : x ∈ K
          · simp only [hxK, ↓reduceIte]; exact (Finset.mem_filter.mp (hKsub hxK)).2
          · simp only [hxK, ↓reduceIte]
            exact Finset.mem_of_mem_erase (hf'_mem x (Finset.mem_sdiff.mpr ⟨hx, hxK⟩))
        · by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
          · exact absurd hDxy (hKind x hxK y hyK)
          · simp only [hxK, hyK, ↓reduceIte]
            have hf'y := hf'_mem y (Finset.mem_sdiff.mpr ⟨hy, hyK⟩)
            exact (Finset.ne_of_mem_erase hf'y).symm
          · simp only [hxK, hyK, ↓reduceIte]
            have hf'x := hf'_mem x (Finset.mem_sdiff.mpr ⟨hx, hxK⟩)
            exact Finset.ne_of_mem_erase hf'x
          · simp only [hxK, hyK, ↓reduceIte]
            exact hf'_prop x (Finset.mem_sdiff.mpr ⟨hx, hxK⟩) y (Finset.mem_sdiff.mpr ⟨hy, hyK⟩) hDxy
  obtain ⟨f, hmem, hprop⟩ := hsub (Fintype.card U) Finset.univ L (le_of_eq Finset.card_univ)
    (fun x _ => hdeg x)
  exact ⟨f, fun x => hmem x (Finset.mem_univ x), fun x y h => hprop x (Finset.mem_univ x) y (Finset.mem_univ y) h⟩

/-- Helper: every edge of a bipartite graph has a unique endpoint on side `0` and a unique
endpoint on side `1`. -/
private theorem bipartite_edge_endpoints {V : Type*} {G : SimpleGraph V} (side : G.Coloring (Fin 2))
    (e : G.edgeSet) :
    (∃! u : V, u ∈ e.1 ∧ side u = 0) ∧ (∃! w : V, w ∈ e.1 ∧ side w = 1) := by
  rcases e with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ a b =>
    have hne : side a ≠ side b := side.valid hes
    have ha := (side a).isLt; have hb := (side b).isLt
    have hne_v : (side a).val ≠ (side b).val := fun h => hne (Fin.ext h)
    by_cases ha0 : side a = 0
    · have hb1 : side b = 1 := Fin.ext (by have : (side a).val = 0 := congrArg Fin.val ha0; omega)
      refine ⟨⟨a, ⟨Sym2.mem_mk_left _ _, ha0⟩, fun x ⟨hx, hxs⟩ => ?_⟩,
              ⟨b, ⟨Sym2.mem_mk_right _ _, hb1⟩, fun x ⟨hx, hxs⟩ => ?_⟩⟩
      · rcases Sym2.mem_iff.mp hx with rfl | rfl; rfl; rw [hb1] at hxs; cases hxs
      · rcases Sym2.mem_iff.mp hx with rfl | rfl; rw [ha0] at hxs; cases hxs; rfl
    · have ha1 : side a = 1 := Fin.ext (by have : (side a).val ≠ 0 := fun h => ha0 (Fin.ext h); omega)
      have hb0 : side b = 0 := Fin.ext (by have : (side a).val = 1 := congrArg Fin.val ha1; omega)
      refine ⟨⟨b, ⟨Sym2.mem_mk_right _ _, hb0⟩, fun x ⟨hx, hxs⟩ => ?_⟩,
              ⟨a, ⟨Sym2.mem_mk_left _ _, ha1⟩, fun x ⟨hx, hxs⟩ => ?_⟩⟩
      · rcases Sym2.mem_iff.mp hx with rfl | rfl; rw [ha1] at hxs; cases hxs; rfl
      · rcases Sym2.mem_iff.mp hx with rfl | rfl; rfl; rw [hb0] at hxs; cases hxs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Galvin's orientation of the line graph of a bipartite graph `G` induced by a proper `D`-edge
coloring `c`: side `0` prefers smaller colors, side `1` prefers larger colors. -/
def galvinArc {G : SimpleGraph V} {D : ℕ} (side : G.Coloring (Fin 2)) (c : G.edgeSet → Fin D)
    (e₁ e₂ : G.edgeSet) : Prop :=
  e₁ ≠ e₂ ∧
  ((∃ u : V, side u = 0 ∧ u ∈ e₁.1 ∧ u ∈ e₂.1 ∧ (c e₂).val < (c e₁).val) ∨
   (∃ w : V, side w = 1 ∧ w ∈ e₁.1 ∧ w ∈ e₂.1 ∧ (c e₁).val < (c e₂).val))

/-- **Gale–Shapley Deferred Acceptance**: `galvinArc` is kernel-perfect on every subset `S`. -/
theorem galvinArc_kernel_perfect {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (side : G.Coloring (Fin 2)) {c : G.edgeSet → Fin D} (hc : IsProperEdgeColoring G D c)
    (S : Finset G.edgeSet) :
    ∃ K : Finset G.edgeSet, IsKernelOn (galvinArc side c) S K := by
  classical
  -- Top proposal of each side-0 vertex among remaining edges R
  let topProp : Finset G.edgeSet → Finset G.edgeSet := fun R =>
    R.filter fun e => ∀ e' ∈ R, (∃ u : V, side u = 0 ∧ u ∈ e.1 ∧ u ∈ e'.1) → (c e).val ≤ (c e').val
  have htop_sub : ∀ R, topProp R ⊆ R := fun R => Finset.filter_subset _ _
  have htop_left_uniq : ∀ R, ∀ e₁ ∈ topProp R, ∀ e₂ ∈ topProp R,
      (∃ u : V, side u = 0 ∧ u ∈ e₁.1 ∧ u ∈ e₂.1) → e₁ = e₂ := by
    intro R e₁ h1 e₂ h2 ⟨u, hu0, hu1, hu2⟩
    by_contra hne
    have hle1 := (Finset.mem_filter.mp h1).2 e₂ (htop_sub R h2) ⟨u, hu0, hu1, hu2⟩
    have hle2 := (Finset.mem_filter.mp h2).2 e₁ (htop_sub R h1) ⟨u, hu0, hu2, hu1⟩
    exact hc e₁ e₂ hne ⟨u, hu1, hu2⟩ (Fin.ext (le_antisymm hle1 hle2))
  -- Main Gale-Shapley induction on R.card
  have hGS : ∀ (n : ℕ) (R : Finset G.edgeSet), R.card ≤ n → R ⊆ S →
      (∀ e ∈ S, e ∉ R → ∃ e' ∈ topProp R, ∃ w : V, side w = 1 ∧ w ∈ e.1 ∧ w ∈ e'.1 ∧ (c e).val < (c e').val) →
      ∃ K : Finset G.edgeSet, IsKernelOn (galvinArc side c) S K := by
    intro n
    induction n with
    | zero =>
      intro R hR hRS hInv
      have hR0 : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hR)
      subst hR0
      refine ⟨∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _), fun e he _ => ?_⟩
      obtain ⟨e', he', _⟩ := hInv e he (Finset.notMem_empty e)
      exact absurd (htop_sub ∅ he') (Finset.notMem_empty e')
    | succ n ih =>
      intro R hR hRS hInv
      by_cases hconf : ∃ e₁ ∈ topProp R, ∃ e₂ ∈ topProp R,
          ∃ w : V, side w = 1 ∧ w ∈ e₁.1 ∧ w ∈ e₂.1 ∧ (c e₁).val < (c e₂).val
      · obtain ⟨e_rej, he_rej_top, e_win, he_win_top, w₀, hw₀1, hw₀_rej, hw₀_win, hlt⟩ := hconf
        have hne_rw : e_rej ≠ e_win := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        let R' := R.erase e_rej
        have hR'_card : R'.card ≤ n := by
          rw [Finset.card_erase_of_mem (htop_sub R he_rej_top)]
          have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨e_rej, htop_sub R he_rej_top⟩
          omega
        have htop_mono : ∀ e ∈ topProp R, e ≠ e_rej → e ∈ topProp R' := by
          intro e he hne
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, htop_sub R he⟩, fun e' he' hsh => ?_⟩
          exact (Finset.mem_filter.mp he).2 e' (Finset.mem_of_mem_erase he') hsh
        have he_win_top' : e_win ∈ topProp R' := htop_mono e_win he_win_top hne_rw.symm
        refine ih R' hR'_card ((Finset.erase_subset _ _).trans hRS) fun e heS henotR' => ?_
        by_cases he_eq : e = e_rej
        · subst he_eq; exact ⟨e_win, he_win_top', w₀, hw₀1, hw₀_rej, hw₀_win, hlt⟩
        · have henotR : e ∉ R := fun h => henotR' (Finset.mem_erase.mpr ⟨he_eq, h⟩)
          obtain ⟨e₁, he₁_top, w, hw1, hwe, hwe1, hlt1⟩ := hInv e heS henotR
          by_cases h1eq : e₁ = e_rej
          · subst h1eq
            have hww0 : w = w₀ := (bipartite_edge_endpoints side e₁).2.unique ⟨hwe1, hw1⟩ ⟨hw₀_rej, hw₀1⟩
            subst hww0
            exact ⟨e_win, he_win_top', w, hw1, hwe, hw₀_win, lt_trans hlt1 hlt⟩
          · exact ⟨e₁, htop_mono e₁ he₁_top h1eq, w, hw1, hwe, hwe1, hlt1⟩
      · -- Termination: K := topProp R is a kernel!
        push Not at hconf
        let K := topProp R
        refine ⟨K, (htop_sub R).trans hRS, ?_, ?_⟩
        · intro e₁ h1 e₂ h2 ⟨hne, hdir⟩
          rcases hdir with ⟨u, hu0, hu1, hu2, _⟩ | ⟨w, hw1, hw1m, hw2m, hlt⟩
          · exact hne (htop_left_uniq R e₁ h1 e₂ h2 ⟨u, hu0, hu1, hu2⟩)
          · exact absurd hlt (not_lt.mpr (hconf e₁ h1 e₂ h2 w hw1 hw1m hw2m))
        · intro e heS henotK
          by_cases heR : e ∈ R
          · -- e ∈ R \ topProp R: take minimum-c edge in R sharing e's side-0 endpoint u
            obtain ⟨u, ⟨hue, hu0⟩, _⟩ := (bipartite_edge_endpoints side e).1
            let incR : Finset G.edgeSet := R.filter (fun e' => u ∈ e'.1)
            have hne_inc : incR.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨heR, hue⟩⟩
            obtain ⟨e', he'_inc, he'_min⟩ := Finset.exists_min_image incR (fun x => (c x).val) hne_inc
            have he'R : e' ∈ R := (Finset.mem_filter.mp he'_inc).1
            have hue' : u ∈ e'.1 := (Finset.mem_filter.mp he'_inc).2
            have he'_top : e' ∈ K := by
              refine Finset.mem_filter.mpr ⟨he'R, fun e'' he'' ⟨u', hu'0, hu'e', hu'e''⟩ => ?_⟩
              have huu' : u' = u := (bipartite_edge_endpoints side e').1.unique ⟨hu'e', hu'0⟩ ⟨hue', hu0⟩
              subst huu'
              exact he'_min e'' (Finset.mem_filter.mpr ⟨he'', hu'e''⟩)
            have hne_ee' : e ≠ e' := fun h => henotK (h ▸ he'_top)
            have hle : (c e').val ≤ (c e).val := he'_min e (Finset.mem_filter.mpr ⟨heR, hue⟩)
            have hne_c : (c e').val ≠ (c e).val := fun h =>
              hc e' e hne_ee'.symm ⟨u, hue', hue⟩ (Fin.ext h)
            exact ⟨e', he'_top, hne_ee', Or.inl ⟨u, hu0, hue, hue', by omega⟩⟩
          · obtain ⟨e', he'K, w, hw1, hwe, hwe', hlt⟩ := hInv e heS heR
            have hne : e ≠ e' := fun h => henotK (h ▸ he'K)
            exact ⟨e', he'K, hne, Or.inr ⟨w, hw1, hwe, hwe', hlt⟩⟩
  exact hGS S.card S (le_refl _) (Finset.Subset.refl S) (fun _ h hnot => absurd h hnot)

/-- **Galvin's List Edge-Coloring Theorem (1995)**, proved unconditionally in pure-kernel Lean 4:
Every finite bipartite graph `G` with `Δ(G) ≤ D` is list edge-colorable from ANY edge-list
assignment `L` with `|L(e)| ≥ D` for every edge `e`. -/
theorem galvin_bipartite_list_edge_coloring {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (side : G.Coloring (Fin 2)) (hΔ : ∀ v : V, G.degree v ≤ D)
    (L : G.edgeSet → Finset α) (hL : ∀ e : G.edgeSet, D ≤ (L e).card) :
    ∃ f : G.edgeSet → α,
      (∀ e : G.edgeSet, f e ∈ L e) ∧
      (∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ → (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) → f e₁ ≠ f e₂) := by
  classical
  obtain ⟨c, hc⟩ := bipartite_edge_coloring side hΔ
  have hout : ∀ e : G.edgeSet,
      (Finset.univ.filter (fun e' => galvinArc side c e e')).card < (L e).card := by
    intro e
    -- Every out-neighbor e' has c e' ≠ c e, and either shares side-0 vertex u with c e' < c e
    -- or shares side-1 vertex w with c e < c e'. Hence c is injective on out-neighbors into univ \ {c e}!
    obtain ⟨u, ⟨hue, hu0⟩, hu_uniq⟩ := (bipartite_edge_endpoints side e).1
    obtain ⟨w, ⟨hwe, hw1⟩, hw_uniq⟩ := (bipartite_edge_endpoints side e).2
    have hinj : Set.InjOn c ((Finset.univ.filter (fun e' => galvinArc side c e e') : Finset G.edgeSet) : Set G.edgeSet) := by
      intro e₁ h1 e₂ h2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      obtain ⟨_, hdir1⟩ := h1.2
      obtain ⟨_, hdir2⟩ := h2.2
      rcases hdir1 with ⟨u₁, hu₁0, hu₁e, hu₁1, hlt1⟩ | ⟨w₁, hw₁1, hw₁e, hw₁1', hlt1⟩ <;>
      rcases hdir2 with ⟨u₂, hu₂0, hu₂e, hu₂2, hlt2⟩ | ⟨w₂, hw₂1, hw₂e, hw₂2', hlt2⟩
      · have h1u : u₁ = u := hu_uniq u₁ ⟨hu₁e, hu₁0⟩
        have h2u : u₂ = u := hu_uniq u₂ ⟨hu₂e, hu₂0⟩
        rw [h1u] at hu₁1; rw [h2u] at hu₂2
        by_contra hne; exact hc e₁ e₂ hne ⟨u, hu₁1, hu₂2⟩ heq
      · have := congrArg Fin.val heq; omega
      · have := congrArg Fin.val heq; omega
      · have h1w : w₁ = w := hw_uniq w₁ ⟨hw₁e, hw₁1⟩
        have h2w : w₂ = w := hw_uniq w₂ ⟨hw₂e, hw₂1⟩
        rw [h1w] at hw₁1'; rw [h2w] at hw₂2'
        by_contra hne; exact hc e₁ e₂ hne ⟨w, hw₁1', hw₂2'⟩ heq
    have hnot_ce : c e ∉ (Finset.univ.filter (fun e' => galvinArc side c e e')).image c := by
      rw [Finset.mem_image]; rintro ⟨e', he', heq⟩
      obtain ⟨_, hdir⟩ := (Finset.mem_filter.mp he').2
      have hv := congrArg Fin.val heq
      rcases hdir with ⟨_, _, _, _, hlt⟩ | ⟨_, _, _, _, hlt⟩ <;> omega
    have hsub : (Finset.univ.filter (fun e' => galvinArc side c e e')).image c ⊆
        (Finset.univ : Finset (Fin D)).erase (c e) := by
      intro γ hγ
      refine Finset.mem_erase.mpr ⟨fun h => hnot_ce (h ▸ hγ), Finset.mem_univ γ⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at hcard
    have hDpos : 1 ≤ D := Nat.lt_of_le_of_lt (Nat.zero_le _) (c e).isLt
    have hLe := hL e
    omega
  obtain ⟨f, hf_mem, hf_arc⟩ := kernel_list_coloring (galvinArc side c)
    (galvinArc_kernel_perfect side hc) L hout
  refine ⟨f, hf_mem, fun e₁ e₂ hne ⟨v, hv1, hv2⟩ => ?_⟩
  have hcne : (c e₁).val ≠ (c e₂).val := fun h => hc e₁ e₂ hne ⟨v, hv1, hv2⟩ (Fin.ext h)
  have hvlt := (side v).isLt
  by_cases hv0 : side v = 0
  · by_cases hlt : (c e₂).val < (c e₁).val
    · exact hf_arc e₁ e₂ ⟨hne, Or.inl ⟨v, hv0, hv1, hv2, hlt⟩⟩
    · exact (hf_arc e₂ e₁ ⟨hne.symm, Or.inl ⟨v, hv0, hv2, hv1, by omega⟩⟩).symm
  · have hv1s : side v = 1 := Fin.ext (by have : (side v).val ≠ 0 := fun h => hv0 (Fin.ext h); omega)
    by_cases hlt : (c e₁).val < (c e₂).val
    · exact hf_arc e₁ e₂ ⟨hne, Or.inr ⟨v, hv1s, hv1, hv2, hlt⟩⟩
    · exact (hf_arc e₂ e₁ ⟨hne.symm, Or.inr ⟨v, hv1s, hv2, hv1, by omega⟩⟩).symm

/-- **Bipartite List Total Coloring Theorem**: Every finite bipartite graph `G` with `Δ(G) ≤ D`
is `(D + 2)`-list total colorable (`χ_ℓ''(G) ≤ Δ(G) + 2`). -/
theorem bipartite_list_total_colorable {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (side : G.Coloring (Fin 2)) (hΔ : ∀ v : V, G.degree v ≤ D)
    (L : TotalElem G → Finset α) (hL : ∀ x : TotalElem G, D + 2 ≤ (L x).card) :
    ∃ f : TotalElem G → α, IsProperListTotalColoring G L f := by
  classical
  -- Step 1: Greedily color all vertices from their lists of size ≥ D + 2 > D
  have hvert : ∀ (n : ℕ) (S : Finset V), S.card ≤ n →
      ∃ fv : V → α, (∀ v ∈ S, fv v ∈ L (Sum.inl v)) ∧
        (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → fv u ≠ fv v) := by
    intro n; induction n with
    | zero =>
      intro S hS
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
      subst hS0
      by_cases hV : IsEmpty V
      · exact ⟨fun v => hV.elim v, fun _ h => absurd h (Finset.notMem_empty _),
          fun _ h => absurd h (Finset.notMem_empty _)⟩
      · rw [not_isEmpty_iff] at hV
        obtain ⟨v₀⟩ := hV
        have hpos : 0 < (L (Sum.inl v₀)).card := by have := hL (Sum.inl v₀); omega
        obtain ⟨a₀, _⟩ := Finset.card_pos.mp hpos
        exact ⟨fun _ => a₀, fun _ h => absurd h (Finset.notMem_empty _),
          fun _ h => absurd h (Finset.notMem_empty _)⟩
    | succ n ih =>
      intro S hS
      by_cases hS0 : S = ∅
      · subst hS0; exact ih ∅ (Nat.zero_le _)
      · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
        let S' := S.erase v₀
        have hS' : S'.card ≤ n := by rw [Finset.card_erase_of_mem hv₀]; have := Finset.card_pos.mpr ⟨v₀, hv₀⟩; omega
        obtain ⟨fv', hfv'_mem, hfv'_prop⟩ := ih S' hS'
        let used : Finset α := (S' ∩ G.neighborFinset v₀).image fv'
        have hused : used.card ≤ D := by
          calc used.card ≤ (S' ∩ G.neighborFinset v₀).card := Finset.card_image_le
            _ ≤ (G.neighborFinset v₀).card := Finset.card_le_card Finset.inter_subset_right
            _ = G.degree v₀ := SimpleGraph.card_neighborFinset_eq_degree G v₀
            _ ≤ D := hΔ v₀
        have hne : (L (Sum.inl v₀) \ used).Nonempty := by
          rw [← Finset.card_pos]
          have h1 := Finset.card_sdiff_add_card_inter (L (Sum.inl v₀)) used
          have h2 : (L (Sum.inl v₀) ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
          have h3 := hL (Sum.inl v₀); omega
        obtain ⟨c₀, hc₀⟩ := hne
        have hc₀_L : c₀ ∈ L (Sum.inl v₀) := (Finset.mem_sdiff.mp hc₀).1
        have hc₀_not : c₀ ∉ used := (Finset.mem_sdiff.mp hc₀).2
        refine ⟨Function.update fv' v₀ c₀, fun v hv => ?_, fun u hu v hv huv => ?_⟩
        · by_cases hvv0 : v = v₀
          · subst hvv0; simp [hc₀_L]
          · rw [Function.update_of_ne hvv0]; exact hfv'_mem v (Finset.mem_erase.mpr ⟨hvv0, hv⟩)
        · by_cases hu0 : u = v₀ <;> by_cases hv0' : v = v₀
          · subst hu0; subst hv0'; exact absurd huv (G.loopless.irrefl _)
          · subst hu0; rw [Function.update_self, Function.update_of_ne hv0']
            intro heq; apply hc₀_not; rw [Finset.mem_image]
            exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hv0', hv⟩, (G.mem_neighborFinset _ _).mpr huv⟩, heq.symm⟩
          · subst hv0'; rw [Function.update_of_ne hu0, Function.update_self]
            intro heq; apply hc₀_not; rw [Finset.mem_image]
            exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hu0, hu⟩, (G.mem_neighborFinset _ _).mpr huv.symm⟩, heq⟩
          · rw [Function.update_of_ne hu0, Function.update_of_ne hv0']
            exact hfv'_prop u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0', hv⟩) huv
  obtain ⟨fv, hfv_mem, hfv_prop⟩ := hvert (Fintype.card V) Finset.univ (le_of_eq Finset.card_univ)
  -- Step 2: Remove the 2 endpoint colors from each edge's list (leaving ≥ D colors), apply Galvin
  let Le : G.edgeSet → Finset α := fun e =>
    (L (Sum.inr e)) \ ((Finset.univ.filter (fun v : V => v ∈ e.1)).image fv)
  have hLe_card : ∀ e : G.edgeSet, D ≤ (Le e).card := by
    intro e
    have h2 : ((Finset.univ.filter (fun v : V => v ∈ e.1)).image fv).card ≤ 2 := by
      calc ((Finset.univ.filter (fun v : V => v ∈ e.1)).image fv).card
          ≤ (Finset.univ.filter (fun v : V => v ∈ e.1)).card := Finset.card_image_le
        _ = 2 := card_endpoints_edge G e
    have h1 := Finset.card_sdiff_add_card_inter (L (Sum.inr e))
      ((Finset.univ.filter (fun v : V => v ∈ e.1)).image fv)
    have h3 : (L (Sum.inr e) ∩ (Finset.univ.filter (fun v : V => v ∈ e.1)).image fv).card ≤
        ((Finset.univ.filter (fun v : V => v ∈ e.1)).image fv).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h4 := hL (Sum.inr e)
    dsimp only [Le]; omega
  obtain ⟨fe, hfe_mem, hfe_prop⟩ := galvin_bipartite_list_edge_coloring side hΔ Le hLe_card
  refine ⟨fun x => match x with | Sum.inl v => fv v | Sum.inr e => fe e, ?_, ?_⟩
  · intro x; cases x with
    | inl v => exact hfv_mem v (Finset.mem_univ v)
    | inr e => exact (Finset.mem_sdiff.mp (hfe_mem e)).1
  · intro x y hadj
    cases x with
    | inl u =>
      cases y with
      | inl v => exact hfv_prop u (Finset.mem_univ u) v (Finset.mem_univ v) hadj
      | inr e =>
        intro heq
        have hnot := (Finset.mem_sdiff.mp (hfe_mem e)).2
        exact hnot (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩, heq⟩)
    | inr e₁ =>
      cases y with
      | inl v =>
        intro heq
        have hnot := (Finset.mem_sdiff.mp (hfe_mem e₁)).2
        exact hnot (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩, heq.symm⟩)
      | inr e₂ =>
        obtain ⟨hne, v, hv1, hv2⟩ := hadj
        exact hfe_prop e₁ e₂ hne ⟨v, hv1, hv2⟩

/-- Specialization to `HasListTotalColoring G (G.maxDegree + 2)` for any finite bipartite graph. -/
theorem bipartite_hasListTotalColoring_add_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (side : G.Coloring (Fin 2)) :
    HasListTotalColoring G (G.maxDegree + 2) := by
  intro C _ _ L hL
  exact bipartite_list_total_colorable side (fun v => G.degree_le_maxDegree v) L (fun x => le_of_eq (hL x).symm)

end Galvin

/-! ## Section 2: The Bipartite Separating Family $H_\Delta^*$ (`thm:hdelta`) -/

section HDeltaStar

/-- Vertices of $H_\Delta^*$: two copies $B_0, B_1$ of $K_{\Delta - 1, \Delta}$ with private
vertices `priv b r` ($b \in \mathrm{Fin}\,2$, $r \in \mathrm{Fin}\,(\Delta - 1)$) and terminal
vertices `term b j` ($b \in \mathrm{Fin}\,2$, $j \in \mathrm{Fin}\,\Delta$). -/
inductive HDeltaVert (Δ : ℕ) where
  | priv (b : Fin 2) (r : Fin (Δ - 1)) : HDeltaVert Δ
  | term (b : Fin 2) (j : Fin Δ) : HDeltaVert Δ
  deriving DecidableEq

abbrev hDeltaVertFromSum (Δ : ℕ) (x : (Fin 2 × Fin (Δ - 1)) ⊕ (Fin 2 × Fin Δ)) : HDeltaVert Δ :=
  Sum.casesOn x (fun p => .priv p.1 p.2) (fun p => .term p.1 p.2)

abbrev hDeltaVertToSum (Δ : ℕ) (v : HDeltaVert Δ) : (Fin 2 × Fin (Δ - 1)) ⊕ (Fin 2 × Fin Δ) :=
  HDeltaVert.casesOn v (fun b r => Sum.inl (b, r)) (fun b j => Sum.inr (b, j))

theorem hDeltaVert_left (Δ : ℕ) : Function.LeftInverse (hDeltaVertToSum Δ) (hDeltaVertFromSum Δ) := by
  rintro (⟨b, r⟩ | ⟨b, j⟩) <;> rfl

theorem hDeltaVert_right (Δ : ℕ) : Function.RightInverse (hDeltaVertToSum Δ) (hDeltaVertFromSum Δ) := by
  intro v; cases v <;> rfl

instance instFintypeHDeltaVert (Δ : ℕ) : Fintype (HDeltaVert Δ) :=
  Fintype.ofEquiv ((Fin 2 × Fin (Δ - 1)) ⊕ (Fin 2 × Fin Δ))
    { toFun := hDeltaVertFromSum Δ
      invFun := hDeltaVertToSum Δ
      left_inv := hDeltaVert_left Δ
      right_inv := hDeltaVert_right Δ }

theorem HDeltaStar_symm (Δ : ℕ) :
    Std.Symm (fun u v : HDeltaVert Δ =>
      HDeltaVert.casesOn u
        (fun b₁ _ => HDeltaVert.casesOn v (fun _ _ => False) (fun b₂ _ => b₁ = b₂))
        (fun b₁ j₁ => HDeltaVert.casesOn v (fun b₂ _ => b₁ = b₂) (fun b₂ j₂ => b₁ ≠ b₂ ∧ j₁ = j₂))) :=
  ⟨by intro u v h; cases u <;> cases v <;> simp at h ⊢ <;> tauto⟩

theorem HDeltaStar_loopless (Δ : ℕ) :
    Std.Irrefl (fun u v : HDeltaVert Δ =>
      HDeltaVert.casesOn u
        (fun b₁ _ => HDeltaVert.casesOn v (fun _ _ => False) (fun b₂ _ => b₁ = b₂))
        (fun b₁ j₁ => HDeltaVert.casesOn v (fun b₂ _ => b₁ = b₂) (fun b₂ j₂ => b₁ ≠ b₂ ∧ j₁ = j₂))) :=
  ⟨fun u h => by cases u <;> simp at h⟩

/-- The bipartite $\Delta$-regular separating graph $H_\Delta^*$ ($\Delta \ge 3$). -/
def HDeltaStar (Δ : ℕ) : SimpleGraph (HDeltaVert Δ) where
  Adj u v :=
    HDeltaVert.casesOn u
      (fun b₁ _ => HDeltaVert.casesOn v (fun _ _ => False) (fun b₂ _ => b₁ = b₂))
      (fun b₁ j₁ => HDeltaVert.casesOn v (fun b₂ _ => b₁ = b₂) (fun b₂ j₂ => b₁ ≠ b₂ ∧ j₁ = j₂))
  symm := HDeltaStar_symm Δ
  loopless := HDeltaStar_loopless Δ

instance instDecidableRelHDeltaStar (Δ : ℕ) : DecidableRel (HDeltaStar Δ).Adj :=
  fun u v =>
    HDeltaVert.casesOn u
      (fun b₁ _ => HDeltaVert.casesOn v
        (fun _ _ => inferInstanceAs (Decidable False))
        (fun b₂ _ => inferInstanceAs (Decidable (b₁ = b₂))))
      (fun b₁ j₁ => HDeltaVert.casesOn v
        (fun b₂ _ => inferInstanceAs (Decidable (b₁ = b₂)))
        (fun b₂ j₂ => inferInstanceAs (Decidable (b₁ ≠ b₂ ∧ j₁ = j₂))))

/-- Canonical block edge `priv b r ~ term b j` in `HDeltaStar Δ`. -/
def hDeltaIntEdge {Δ : ℕ} (b : Fin 2) (r : Fin (Δ - 1)) (j : Fin Δ) : (HDeltaStar Δ).edgeSet :=
  ⟨s(.priv b r, .term b j), rfl⟩

/-- Canonical cross edge `term 0 j ~ term 1 j` in `HDeltaStar Δ`. -/
def hDeltaCrossEdge {Δ : ℕ} (j : Fin Δ) : (HDeltaStar Δ).edgeSet :=
  ⟨s(.term 0 j, .term 1 j), ⟨by decide, rfl⟩⟩

theorem hDeltaStar_card_verts {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    Fintype.card (HDeltaVert Δ) = 4 * Δ - 2 := by
  have h1 : Fintype.card (HDeltaVert Δ) = Fintype.card ((Fin 2 × Fin (Δ - 1)) ⊕ (Fin 2 × Fin Δ)) :=
    Fintype.card_congr
      { toFun := fun v => match v with | .priv b r => Sum.inl (b, r) | .term b j => Sum.inr (b, j)
        invFun := fun x => match x with | Sum.inl (b, r) => .priv b r | Sum.inr (b, j) => .term b j
        left_inv := fun v => by cases v <;> rfl
        right_inv := fun x => by rcases x with ⟨b, r⟩ | ⟨b, j⟩ <;> rfl }
  rw [h1, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
  omega

theorem hDeltaStar_isRegular {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (HDeltaStar Δ).IsRegularOfDegree Δ := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | priv b r =>
    have hbij : ((HDeltaStar Δ).neighborFinset (.priv b r)).card = (Finset.univ : Finset (Fin Δ)).card := by
      refine Finset.card_bij (fun w _ => match w with | .term _ j => j | .priv _ _ => ⟨0, by omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ h1 w₂ h2 eq
        rw [SimpleGraph.mem_neighborFinset] at h1 h2
        cases w₁ <;> cases w₂ <;> simp [HDeltaStar] at h1 h2 eq
        exact congrArg₂ HDeltaVert.term (h1.symm.trans h2) eq
      · intro j _; exact ⟨.term b j, (SimpleGraph.mem_neighborFinset _ _ _).mpr rfl, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  | term b j =>
    let other : Fin 2 := if b = 0 then 1 else 0
    have hne_bo : b ≠ other := by fin_cases b <;> decide
    have hset : (HDeltaStar Δ).neighborFinset (.term b j) =
        insert (.term other j) ((Finset.univ : Finset (Fin (Δ - 1))).image (fun r => .priv b r)) := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and]
      cases w with
      | priv b' r' =>
        simp only [HDeltaStar, reduceCtorEq, false_or, HDeltaVert.priv.injEq]
        exact ⟨fun h => ⟨r', h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
      | term b' j' =>
        simp only [HDeltaStar, HDeltaVert.term.injEq, reduceCtorEq, exists_false, or_false]
        constructor
        · rintro ⟨hne, rfl⟩; refine ⟨?_, rfl⟩; fin_cases b <;> fin_cases b' <;> simp_all [other]
        · rintro ⟨rfl, rfl⟩; exact ⟨hne_bo, rfl⟩
    rw [hset, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h => (HDeltaVert.priv.inj h).2),
        Finset.card_univ, Fintype.card_fin]
    omega

theorem hDeltaStar_card_edges {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (HDeltaStar Δ).edgeFinset.card = Δ * (2 * Δ - 1) := by
  have h2m := (HDeltaStar Δ).sum_degrees_eq_twice_card_edges
  have hreg := hDeltaStar_isRegular hΔ
  simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    hDeltaStar_card_verts hΔ] at h2m
  have hmul : (4 * Δ - 2) * Δ = 2 * (Δ * (2 * Δ - 1)) := by
    zify [show 2 ≤ 4 * Δ by omega, show 1 ≤ 2 * Δ by omega]; ring
  omega

/-- Bipartite `2`-coloring of `HDeltaStar Δ`: `P_0 ∪ T_1` gets `0`, `T_0 ∪ P_1` gets `1`. -/
def hDeltaStar_bipartite (Δ : ℕ) : (HDeltaStar Δ).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk
    (fun v => match v with
      | .priv b _ => b
      | .term b _ => if b = 0 then 1 else 0)
    (fun {u v} hadj => by
      cases u with
      | priv b₁ _ =>
        cases v with
        | priv _ _ => exact absurd hadj id
        | term b₂ _ => dsimp [HDeltaStar] at hadj; subst hadj; fin_cases b₁ <;> simp
      | term b₁ _ =>
        cases v with
        | priv b₂ _ => dsimp [HDeltaStar] at hadj; subst hadj; fin_cases b₁ <;> simp
        | term b₂ _ => dsimp [HDeltaStar] at hadj; rcases hadj with ⟨hne, _⟩; fin_cases b₁ <;> fin_cases b₂ <;> simp_all)

/-- `HDeltaStar Δ` contains a `4`-cycle (inside block `B_0`). -/
theorem hDeltaStar_has_four_cycle {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ a b c d : HDeltaVert Δ,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (HDeltaStar Δ).Adj a b ∧ (HDeltaStar Δ).Adj b c ∧
      (HDeltaStar Δ).Adj c d ∧ (HDeltaStar Δ).Adj d a := by
  let p0 : HDeltaVert Δ := .priv 0 ⟨0, by omega⟩
  let t0 : HDeltaVert Δ := .term 0 ⟨0, by omega⟩
  let p1 : HDeltaVert Δ := .priv 0 ⟨1, by omega⟩
  let t1 : HDeltaVert Δ := .term 0 ⟨1, by omega⟩
  refine ⟨p0, t0, p1, t1, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp [p0, t0]
  · intro h; have := congrArg Fin.val (HDeltaVert.priv.inj h).2; simp at this
  · simp [p0, t1]
  · simp [t0, p1]
  · intro h; have := congrArg Fin.val (HDeltaVert.term.inj h).2; simp at this
  · simp [p1, t1]

/-- Explicit proper `(Δ + 1)`-total coloring of `HDeltaStar Δ`. -/
def hDeltaStarColoring (Δ : ℕ) (hΔ : 3 ≤ Δ) : TotalElem (HDeltaStar Δ) → Fin (Δ + 1) := fun x =>
  match x with
  | Sum.inl (.priv _ _) => ⟨Δ, by omega⟩
  | Sum.inl (.term b j) =>
    if b = 0 then ⟨j.val, by have := j.isLt; omega⟩
    else ⟨(j.val + 1) % Δ, by have := Nat.mod_lt (j.val + 1) (by omega : 0 < Δ); omega⟩
  | Sum.inr e =>
    Sym2.lift ⟨fun u v => match u, v with
      | .priv b r, .term _ j =>
        if b = 0 then ⟨(j.val + r.val + 1) % Δ, by have := Nat.mod_lt (j.val + r.val + 1) (by omega : 0 < Δ); omega⟩
        else ⟨(j.val + r.val + 2) % Δ, by have := Nat.mod_lt (j.val + r.val + 2) (by omega : 0 < Δ); omega⟩
      | .term _ j, .priv b r =>
        if b = 0 then ⟨(j.val + r.val + 1) % Δ, by have := Nat.mod_lt (j.val + r.val + 1) (by omega : 0 < Δ); omega⟩
        else ⟨(j.val + r.val + 2) % Δ, by have := Nat.mod_lt (j.val + r.val + 2) (by omega : 0 < Δ); omega⟩
      | _, _ => ⟨Δ, by omega⟩,
      fun u v => by cases u <;> cases v <;> rfl⟩ e.1

theorem hDeltaStarColoring_proper {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    IsProperTotalColoring (HDeltaStar Δ) (Δ + 1) (hDeltaStarColoring Δ hΔ) := by
  let vcol : HDeltaVert Δ → Fin (Δ + 1) := fun v => hDeltaStarColoring Δ hΔ (Sum.inl v)
  let ecol : HDeltaVert Δ → HDeltaVert Δ → Fin (Δ + 1) := fun u v => match u, v with
    | .priv b r, .term _ j =>
      if b = 0 then ⟨(j.val + r.val + 1) % Δ, by have := Nat.mod_lt (j.val + r.val + 1) (by omega : 0 < Δ); omega⟩
      else ⟨(j.val + r.val + 2) % Δ, by have := Nat.mod_lt (j.val + r.val + 2) (by omega : 0 < Δ); omega⟩
    | .term _ j, .priv b r =>
      if b = 0 then ⟨(j.val + r.val + 1) % Δ, by have := Nat.mod_lt (j.val + r.val + 1) (by omega : 0 < Δ); omega⟩
      else ⟨(j.val + r.val + 2) % Δ, by have := Nat.mod_lt (j.val + r.val + 2) (by omega : 0 < Δ); omega⟩
    | _, _ => ⟨Δ, by omega⟩
  have hsym : ∀ u v, ecol u v = ecol v u := fun u v => by cases u <;> cases v <;> rfl
  have hvv : ∀ u v, (HDeltaStar Δ).Adj u v → vcol u ≠ vcol v := by
    intro u v hadj h; have hv := congrArg Fin.val h
    cases u with
    | priv b₁ r₁ =>
      cases v with
      | priv _ _ => exact absurd hadj id
      | term b₂ j₂ =>
        dsimp only [vcol, hDeltaStarColoring] at hv
        split_ifs at hv <;> simp only at hv <;> [have := j₂.isLt; have := Nat.mod_lt (j₂.val + 1) (by omega : 0 < Δ)] <;> omega
    | term b₁ j₁ =>
      cases v with
      | priv b₂ r₂ =>
        dsimp only [vcol, hDeltaStarColoring] at hv
        split_ifs at hv <;> simp only at hv <;> [have := j₁.isLt; have := Nat.mod_lt (j₁.val + 1) (by omega : 0 < Δ)] <;> omega
      | term b₂ j₂ =>
        rcases hadj with ⟨hne, rfl⟩
        dsimp [vcol, hDeltaStarColoring] at hv
        fin_cases b₁ <;> fin_cases b₂ <;> simp at hne hv
        · exact nat_succ_mod_ne_self (by omega) j₁.isLt hv.symm
        · exact nat_succ_mod_ne_self (by omega) j₁.isLt hv
  have hve : ∀ u v, (HDeltaStar Δ).Adj u v → vcol u ≠ ecol u v := by
    intro u v hadj h; have hv := congrArg Fin.val h
    cases u with
    | priv b₁ r₁ =>
      cases v with
      | priv _ _ => exact absurd hadj id
      | term b₂ j₂ =>
        dsimp only [vcol, ecol, hDeltaStarColoring] at hv
        split_ifs at hv <;> simp only at hv <;> [have := Nat.mod_lt (j₂.val + r₁.val + 1) (by omega : 0 < Δ);
          have := Nat.mod_lt (j₂.val + r₁.val + 2) (by omega : 0 < Δ)] <;> omega
    | term b₁ j₁ =>
      cases v with
      | priv b₂ r₂ =>
        dsimp [HDeltaStar] at hadj; subst hadj
        dsimp [vcol, ecol, hDeltaStarColoring] at hv
        by_cases hb : b₁ = 0
        · simp only [hb, ↓reduceIte] at hv
          have h1 : (j₁.val + 0) % Δ = (j₁.val + (r₂.val + 1)) % Δ := by
            rw [add_zero, Nat.mod_eq_of_lt j₁.isLt]; simpa [add_assoc] using hv
          have := nat_mod_add_cancel_left (by omega : 0 < Δ) (by have := r₂.isLt; omega : r₂.val + 1 < Δ) h1
          omega
        · simp only [hb, ↓reduceIte] at hv
          have h1 : ((j₁.val + 1) + 0) % Δ = ((j₁.val + 1) + (r₂.val + 1)) % Δ := by
            rw [add_zero]; simpa [show j₁.val + 1 + (r₂.val + 1) = j₁.val + r₂.val + 2 by ring] using hv
          have := nat_mod_add_cancel_left (by omega : 0 < Δ) (by have := r₂.isLt; omega : r₂.val + 1 < Δ) h1
          omega
      | term b₂ j₂ =>
        dsimp only [vcol, ecol, hDeltaStarColoring] at hv
        split_ifs at hv <;> simp only at hv <;> [have := j₁.isLt; have := Nat.mod_lt (j₁.val + 1) (by omega : 0 < Δ)] <;> omega
  have hee : ∀ w u v, (HDeltaStar Δ).Adj w u → (HDeltaStar Δ).Adj w v → u ≠ v → ecol w u ≠ ecol w v := by
    intro w u v hwu hwv huv h; have hv := congrArg Fin.val h
    cases w with
    | priv b r =>
      cases u with
      | priv _ _ => exact absurd hwu id
      | term b₁ j₁ =>
        cases v with
        | priv _ _ => exact absurd hwv id
        | term b₂ j₂ =>
          dsimp [HDeltaStar] at hwu hwv; subst hwu; subst hwv
          dsimp [ecol] at hv
          by_cases hb : b = 0
          · simp only [hb, ↓reduceIte] at hv
            have h1 : ((r.val + 1) + j₁.val) % Δ = ((r.val + 1) + j₂.val) % Δ := by
              simpa [show r.val + 1 + j₁.val = j₁.val + r.val + 1 by ring,
                     show r.val + 1 + j₂.val = j₂.val + r.val + 1 by ring] using hv
            exact huv (congrArg (HDeltaVert.term b) (Fin.ext (nat_mod_add_cancel_left j₁.isLt j₂.isLt h1)))
          · simp only [hb, ↓reduceIte] at hv
            have h1 : ((r.val + 2) + j₁.val) % Δ = ((r.val + 2) + j₂.val) % Δ := by
              simpa [show r.val + 2 + j₁.val = j₁.val + r.val + 2 by ring,
                     show r.val + 2 + j₂.val = j₂.val + r.val + 2 by ring] using hv
            exact huv (congrArg (HDeltaVert.term b) (Fin.ext (nat_mod_add_cancel_left j₁.isLt j₂.isLt h1)))
    | term b j =>
      cases u with
      | priv b₁ r₁ =>
        cases v with
        | priv b₂ r₂ =>
          dsimp [HDeltaStar] at hwu hwv; subst hwu; subst hwv
          dsimp [ecol] at hv
          by_cases hb : b = 0
          · simp only [hb, ↓reduceIte] at hv
            have h1 : ((j.val + 1) + r₁.val) % Δ = ((j.val + 1) + r₂.val) % Δ := by
              simpa [show j.val + 1 + r₁.val = j.val + r₁.val + 1 by ring,
                     show j.val + 1 + r₂.val = j.val + r₂.val + 1 by ring] using hv
            exact huv (congrArg (HDeltaVert.priv b) (Fin.ext (nat_mod_add_cancel_left
              (by have := r₁.isLt; omega) (by have := r₂.isLt; omega) h1)))
          · simp only [hb, ↓reduceIte] at hv
            have h1 : ((j.val + 2) + r₁.val) % Δ = ((j.val + 2) + r₂.val) % Δ := by
              simpa [show j.val + 2 + r₁.val = j.val + r₁.val + 2 by ring,
                     show j.val + 2 + r₂.val = j.val + r₂.val + 2 by ring] using hv
            exact huv (congrArg (HDeltaVert.priv b) (Fin.ext (nat_mod_add_cancel_left
              (by have := r₁.isLt; omega) (by have := r₂.isLt; omega) h1)))
        | term b₂ j₂ =>
          dsimp only [ecol] at hv
          split_ifs at hv <;> simp only at hv <;> [have := Nat.mod_lt (j.val + r₁.val + 1) (by omega : 0 < Δ);
            have := Nat.mod_lt (j.val + r₁.val + 2) (by omega : 0 < Δ)] <;> omega
      | term b₁ j₁ =>
        cases v with
        | priv b₂ r₂ =>
          dsimp only [ecol] at hv
          split_ifs at hv <;> simp only at hv <;> [have := Nat.mod_lt (j.val + r₂.val + 1) (by omega : 0 < Δ);
            have := Nat.mod_lt (j.val + r₂.val + 2) (by omega : 0 < Δ)] <;> omega
        | term b₂ j₂ =>
          rcases hwu with ⟨hne1, rfl⟩; rcases hwv with ⟨hne2, rfl⟩
          have hb12 : b₁ = b₂ := by fin_cases b <;> fin_cases b₁ <;> fin_cases b₂ <;> simp_all
          exact huv (congrArg (fun x => HDeltaVert.term x j) hb12)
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
        · change vcol u ≠ ecol a b; rw [h, hsym a b]; exact hve b a hes.symm
  | inr e₁ =>
    cases y with
    | inl u =>
      rcases e₁ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hadj with h | h
        · rw [h]; exact (hve a b hes).symm
        · change ecol a b ≠ vcol u; rw [h, hsym a b]; exact (hve b a hes.symm).symm
    | inr e₂ =>
      rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
      induction es₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction es₂ using Sym2.ind with
        | _ a₂ b₂ =>
          obtain ⟨hne, w, hw1, hw2⟩ := hadj
          have hne_s : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
          change ecol a₁ b₁ ≠ ecol a₂ b₂
          rcases Sym2.mem_iff.mp hw1 with h1 | h1 <;> rcases Sym2.mem_iff.mp hw2 with h2 | h2
          · rw [← h1] at hes₁ hne_s ⊢; rw [← h2] at hes₂ hne_s ⊢
            exact hee w b₁ b₂ hes₁ hes₂ (fun h => hne_s (by rw [h]))
          · rw [← h1] at hes₁ hne_s ⊢; rw [← h2] at hes₂ hne_s ⊢
            rw [hsym a₂ w]; exact hee w b₁ a₂ hes₁ hes₂.symm (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · rw [← h1] at hes₁ hne_s ⊢; rw [← h2] at hes₂ hne_s ⊢
            rw [hsym a₁ w]; exact hee w a₁ b₂ hes₁.symm hes₂ (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · rw [← h1] at hes₁ hne_s ⊢; rw [← h2] at hes₂ hne_s ⊢
            rw [hsym a₁ w, hsym a₂ w]; exact hee w a₁ a₂ hes₁.symm hes₂.symm (fun h => hne_s (by rw [h]))

theorem hDeltaStar_isType1 {Δ : ℕ} (hΔ : 3 ≤ Δ) : IsType1 (HDeltaStar Δ) := by
  have : Nonempty (HDeltaVert Δ) := ⟨.term 0 ⟨0, by omega⟩⟩
  rw [IsType1, (hDeltaStar_isRegular hΔ).maxDegree_eq]
  exact ⟨hDeltaStarColoring Δ hΔ, hDeltaStarColoring_proper hΔ⟩

/-- Helper: restrict any total coloring `f : TotalElem (HDeltaStar Δ) → α` on block `b : Fin 2`
to `TotalElem (KBi (Δ - 1) Δ)`. -/
private theorem sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private def hDeltaBlockEmb {Δ : ℕ} (b : Fin 2) : TotalElem (KBi (Δ - 1) Δ) → TotalElem (HDeltaStar Δ) := fun x =>
  match x with
  | Sum.inl (Sum.inl r) => Sum.inl (.priv b r)
  | Sum.inl (Sum.inr j) => Sum.inl (.term b j)
  | Sum.inr e => Sum.inr ⟨Sym2.map (fun v => match v with
      | Sum.inl r => .priv b r | Sum.inr j => .term b j) e.1, by
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ u v => cases u <;> cases v <;> simp [KBi, HDeltaStar] at hes ⊢⟩

private def hDeltaRestrictBlock {Δ : ℕ} {α : Type*}
    (f : TotalElem (HDeltaStar Δ) → α) (b : Fin 2) : TotalElem (KBi (Δ - 1) Δ) → α :=
  fun x => f (hDeltaBlockEmb b x)

private theorem hDeltaRestrictBlock_proper {Δ : ℕ} {α : Type*}
    {f : TotalElem (HDeltaStar Δ) → α} (b : Fin 2)
    (hprop : ∀ x y : TotalElem (HDeltaStar Δ), (TotalGraph (HDeltaStar Δ)).Adj x y → f x ≠ f y) :
    IsProperTotalColoringIn (KBi (Δ - 1) Δ) (hDeltaRestrictBlock f b) := by
  let emb : Fin (Δ - 1) ⊕ Fin Δ → HDeltaVert Δ := fun v => match v with
    | Sum.inl r => .priv b r | Sum.inr j => .term b j
  have hemb_inj : Function.Injective emb := by
    intro u v h; cases u <;> cases v <;> simp [emb] at h ⊢; exact h; exact h
  intro x y hadj
  apply hprop (hDeltaBlockEmb b x) (hDeltaBlockEmb b y)
  cases x with
  | inl u =>
    cases y with
    | inl v => cases u <;> cases v <;> simp [TotalGraph, totalAdj, KBi, HDeltaStar, hDeltaBlockEmb] at hadj ⊢
    | inr e =>
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ u₁ u₂ =>
        cases u <;> simp only [TotalGraph, totalAdj, hDeltaBlockEmb, sym2_map_mk, Sym2.mem_iff] at hadj ⊢ <;>
        (rcases hadj with rfl | rfl <;> [left; right] <;> rfl)
  | inr e₁ =>
    cases y with
    | inl v =>
      rcases e₁ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ u₁ u₂ =>
        cases v <;> simp only [TotalGraph, totalAdj, hDeltaBlockEmb, sym2_map_mk, Sym2.mem_iff] at hadj ⊢ <;>
        (rcases hadj with rfl | rfl <;> [left; right] <;> rfl)
    | inr e₂ =>
      obtain ⟨hne, v, hv1, hv2⟩ := hadj
      rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
      induction es₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction es₂ using Sym2.ind with
        | _ a₂ b₂ =>
          refine ⟨fun heq => hne (Subtype.ext ?_), emb v, ?_, ?_⟩
          · have hv := congrArg Subtype.val heq; dsimp only at hv
            simp only [sym2_map_mk, Sym2.eq_iff] at hv ⊢
            rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨hemb_inj h1, hemb_inj h2⟩
            · exact Or.inr ⟨hemb_inj h1, hemb_inj h2⟩
          · simp only [sym2_map_mk, Sym2.mem_iff]
            rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> [left; right] <;> rfl
          · simp only [sym2_map_mk, Sym2.mem_iff]
            rcases Sym2.mem_iff.mp hv2 with rfl | rfl <;> [left; right] <;> rfl

private theorem hDeltaRestrictBlock_forcing_finset {Δ : ℕ} (hΔ : 2 ≤ Δ) {α : Type*} [DecidableEq α]
    {f : TotalElem (HDeltaStar Δ) → α} {C : Finset α} (hC : C.card = Δ + 1) (b : Fin 2)
    (hprop : ∀ x y : TotalElem (HDeltaStar Δ), (TotalGraph (HDeltaStar Δ)).Adj x y → f x ≠ f y)
    (hmem_priv : ∀ r : Fin (Δ - 1), f (Sum.inl (.priv b r)) ∈ C)
    (hmem_term : ∀ j : Fin Δ, f (Sum.inl (.term b j)) ∈ C)
    (hmem_edge : ∀ (r : Fin (Δ - 1)) (j : Fin Δ), f (Sum.inr (hDeltaIntEdge b r j)) ∈ C) :
    ∃ cStar ∈ C,
      (∀ r : Fin (Δ - 1), f (Sum.inl (.priv b r)) = cStar) ∧
      (∀ (r : Fin (Δ - 1)) (j : Fin Δ), f (Sum.inr (hDeltaIntEdge b r j)) ≠ cStar) ∧
      (∀ j : Fin Δ, f (Sum.inl (.term b j)) ≠ cStar) ∧
      Function.Injective (fun j : Fin Δ => f (Sum.inl (.term b j))) ∧
      (∀ γ ∈ C, γ ≠ cStar → ∃ j : Fin Δ, f (Sum.inl (.term b j)) = γ) ∧
      (∀ (j : Fin Δ) (γ : α), γ ∈ C → γ ≠ cStar → γ ≠ f (Sum.inl (.term b j)) →
        ∃ r : Fin (Δ - 1), f (Sum.inr (hDeltaIntEdge b r j)) = γ) ∧
      (∀ γ ∈ C, γ ≠ cStar →
        (Finset.univ.filter (fun e : (KBi (Δ - 1) Δ).edgeSet =>
          hDeltaRestrictBlock f b (Sum.inr e) = γ)).card = Δ - 1) := by
  have hmem : ∀ x : TotalElem (KBi (Δ - 1) Δ), hDeltaRestrictBlock f b x ∈ C := by
    intro x; cases x with
    | inl v => cases v with | inl r => exact hmem_priv r | inr j => exact hmem_term j
    | inr e =>
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ u v =>
        cases u with
        | inl r =>
          cases v with
          | inl _ => simp [KBi] at hes
          | inr j => exact hmem_edge r j
        | inr j =>
          cases v with
          | inr _ => simp [KBi] at hes
          | inl r =>
            have hsub : (⟨s(.term b j, .priv b r), rfl⟩ : (HDeltaStar Δ).edgeSet) =
                hDeltaIntEdge b r j := Subtype.ext Sym2.eq_swap
            simp only [hDeltaRestrictBlock, hDeltaBlockEmb, sym2_map_mk]
            rw [hsub]; exact hmem_edge r j
  let ψ : TotalElem (KBi (Δ - 1) Δ) → {a : α // a ∈ C} := fun x => ⟨hDeltaRestrictBlock f b x, hmem x⟩
  have hψ : IsProperTotalColoringIn (KBi (Δ - 1) Δ) ψ :=
    fun x y hadj h => hDeltaRestrictBlock_proper b hprop x y hadj (congrArg Subtype.val h)
  have hCcard : Fintype.card {a : α // a ∈ C} = Δ + 1 := by rw [Fintype.card_coe, hC]
  obtain ⟨⟨cStar, hcStar⟩, h1, h2, h3, h4, h5, h6, h7⟩ :=
    k_pred_succ_monochromatic_forcing hΔ hCcard hψ
  refine ⟨cStar, hcStar,
    fun r => congrArg Subtype.val (h1 r),
    fun r j h => h5 (kbiEdge r j) (Subtype.ext h),
    fun j h => h2 j (Subtype.ext h),
    fun j₁ j₂ h => h3 (Subtype.ext h),
    fun γ hγ hne => by
      obtain ⟨j, hj⟩ := h4 ⟨γ, hγ⟩ (fun h => hne (congrArg Subtype.val h))
      exact ⟨j, congrArg Subtype.val hj⟩,
    fun j γ hγ hne1 hne2 => by
      obtain ⟨r, hr⟩ := h6 j ⟨γ, hγ⟩ (fun h => hne1 (congrArg Subtype.val h))
        (fun h => hne2 (congrArg Subtype.val h))
      exact ⟨r, congrArg Subtype.val hr⟩,
    fun γ hγ hne => by
      have heq := h7 ⟨γ, hγ⟩ (fun h => hne (congrArg Subtype.val h))
      convert heq using 2
      ext e; simp [ψ, Subtype.ext_iff]⟩

/-- **Forced profile of every proper `(Δ + 1)`-total coloring of `HDeltaStar Δ`**:
there is a unique color `c*` given to all privates and all cross edges, with class size `3Δ - 2`,
while every other color `γ ≠ c*` has class size `2Δ`. -/
theorem hDeltaStar_forced_profile {Δ : ℕ} (hΔ : 3 ≤ Δ)
    {ψ : TotalElem (HDeltaStar Δ) → Fin (Δ + 1)}
    (hψ : IsProperTotalColoring (HDeltaStar Δ) (Δ + 1) ψ) :
    ∃ cStar : Fin (Δ + 1),
      (∀ b r, ψ (Sum.inl (.priv b r)) = cStar) ∧
      (∀ j, ψ (Sum.inr (hDeltaCrossEdge j)) = cStar) ∧
      (colorClass (HDeltaStar Δ) ψ cStar).card = 3 * Δ - 2 ∧
      (∀ γ : Fin (Δ + 1), γ ≠ cStar → (colorClass (HDeltaStar Δ) ψ γ).card = 2 * Δ) := by
  have hCcard : (Finset.univ : Finset (Fin (Δ + 1))).card = Δ + 1 := by simp
  have hforce : ∀ b : Fin 2, ∃ cB : Fin (Δ + 1),
      (∀ r, ψ (Sum.inl (.priv b r)) = cB) ∧
      (∀ r j, ψ (Sum.inr (hDeltaIntEdge b r j)) ≠ cB) ∧
      (∀ j, ψ (Sum.inl (.term b j)) ≠ cB) ∧
      (∀ j, ∀ γ : Fin (Δ + 1), γ ≠ cB → γ ≠ ψ (Sum.inl (.term b j)) →
        ∃ r : Fin (Δ - 1), ψ (Sum.inr (hDeltaIntEdge b r j)) = γ) ∧
      (∀ γ : Fin (Δ + 1), γ ≠ cB →
        (Finset.univ.filter (fun j : Fin Δ => ψ (Sum.inl (.term b j)) = γ)).card = 1 ∧
        (Finset.univ.filter (fun p : Fin (Δ - 1) × Fin Δ => ψ (Sum.inr (hDeltaIntEdge b p.1 p.2)) = γ)).card = Δ - 1) := by
    intro b
    obtain ⟨cB, _, hpriv, hnoE, hTne, hTinj, hTcov, hEcov, hEcnt⟩ :=
      hDeltaRestrictBlock_forcing_finset (by omega : 2 ≤ Δ) hCcard b hψ
        (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    refine ⟨cB, hpriv, fun r j => ?_, hTne, fun j γ hγB hγT => ?_, fun γ hγB => ⟨?_, ?_⟩⟩
    · exact hnoE r j
    · obtain ⟨r, hr⟩ := hEcov j γ (Finset.mem_univ γ) hγB hγT
      exact ⟨r, hr⟩
    · obtain ⟨j₀, hj₀⟩ := hTcov γ (Finset.mem_univ γ) hγB
      have hsing : Finset.univ.filter (fun j : Fin Δ => ψ (Sum.inl (.term b j)) = γ) = {j₀} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hTinj (h.trans hj₀.symm), fun h => h ▸ hj₀⟩
      rw [hsing, Finset.card_singleton]
    · have hbij : (Finset.univ.filter (fun p : Fin (Δ - 1) × Fin Δ =>
          ψ (Sum.inr (hDeltaIntEdge b p.1 p.2)) = γ)).card =
          (Finset.univ.filter (fun e : (KBi (Δ - 1) Δ).edgeSet =>
            hDeltaRestrictBlock ψ b (Sum.inr e) = γ)).card := by
        refine Finset.card_bij (fun p _ => kbiEdge p.1 p.2) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p₁ _ p₂ _ eq
          have hv := congrArg Subtype.val eq; dsimp [kbiEdge] at hv
          rw [Sym2.eq_iff] at hv
          rcases hv with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
          · cases h1
        · intro e he
          rcases e with ⟨es, hes⟩
          induction es using Sym2.ind with
          | _ u v =>
            cases u with
            | inl r =>
              cases v with
              | inl _ => simp [KBi] at hes
              | inr j => exact ⟨(r, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩
            | inr j =>
              cases v with
              | inr _ => simp [KBi] at hes
              | inl r =>
                have heq : (⟨s(Sum.inr j, Sum.inl r), hes⟩ : (KBi (Δ - 1) Δ).edgeSet) = kbiEdge r j :=
                  Subtype.ext Sym2.eq_swap
                have hcol := (Finset.mem_filter.mp he).2
                rw [heq] at hcol
                exact ⟨(r, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩, heq.symm⟩
      rw [hbij]; exact hEcnt γ (Finset.mem_univ γ) hγB
  obtain ⟨c0, hp0, he0, ht0, hcov0, hcnt0⟩ := hforce 0
  obtain ⟨c1, hp1, he1, ht1, hcov1, hcnt1⟩ := hforce 1
  -- Every cross edge j must receive c0 (from block 0) AND c1 (from block 1)
  have hcr0 : ∀ j : Fin Δ, ψ (Sum.inr (hDeltaCrossEdge j)) = c0 := by
    intro j; by_contra hne
    have hnet : ψ (Sum.inr (hDeltaCrossEdge j)) ≠ ψ (Sum.inl (.term 0 j)) :=
      (hψ _ _ (Sym2.mem_mk_left _ _)).symm
    obtain ⟨r, hr⟩ := hcov0 j _ hne hnet
    have hadj : (TotalGraph (HDeltaStar Δ)).Adj (Sum.inr (hDeltaIntEdge 0 r j)) (Sum.inr (hDeltaCrossEdge j)) :=
      ⟨fun h => (by
        have hv := congrArg Subtype.val h; dsimp [hDeltaIntEdge, hDeltaCrossEdge] at hv
        rw [Sym2.eq_iff] at hv; rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1),
       ⟨HDeltaVert.term 0 j, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩⟩
    exact hψ _ _ hadj hr
  have hcr1 : ∀ j : Fin Δ, ψ (Sum.inr (hDeltaCrossEdge j)) = c1 := by
    intro j; by_contra hne
    have hnet : ψ (Sum.inr (hDeltaCrossEdge j)) ≠ ψ (Sum.inl (.term 1 j)) :=
      (hψ _ _ (Sym2.mem_mk_right _ _)).symm
    obtain ⟨r, hr⟩ := hcov1 j _ hne hnet
    have hadj : (TotalGraph (HDeltaStar Δ)).Adj (Sum.inr (hDeltaIntEdge 1 r j)) (Sum.inr (hDeltaCrossEdge j)) :=
      ⟨fun h => (by
        have hv := congrArg Subtype.val h; dsimp [hDeltaIntEdge, hDeltaCrossEdge] at hv
        rw [Sym2.eq_iff] at hv; rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1),
       ⟨HDeltaVert.term 1 j, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩⟩
    exact hψ _ _ hadj hr
  have hc01 : c0 = c1 := (hcr0 ⟨0, by omega⟩).symm.trans (hcr1 ⟨0, by omega⟩)
  subst hc01
  -- Partition TotalElem (HDeltaStar Δ) to compute class sizes
  have hpriv_all : ∀ b r, ψ (Sum.inl (.priv b r)) = c0 := fun b => by fin_cases b; exact hp0; exact hp1
  have hcard_c0 : (colorClass (HDeltaStar Δ) ψ c0).card = 3 * Δ - 2 := by
    let Pset : Finset (TotalElem (HDeltaStar Δ)) :=
      (Finset.univ : Finset (Fin 2 × Fin (Δ - 1))).image (fun p => Sum.inl (.priv p.1 p.2))
    let Cset : Finset (TotalElem (HDeltaStar Δ)) :=
      (Finset.univ : Finset (Fin Δ)).image (fun j => Sum.inr (hDeltaCrossEdge j))
    have heq : colorClass (HDeltaStar Δ) ψ c0 = Pset ∪ Cset := by
      ext x; simp only [colorClass, Pset, Cset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        cases x with
        | inl v =>
          cases v with
          | priv b r => exact Or.inl ⟨(b, r), rfl⟩
          | term b j => fin_cases b; exact absurd hx (ht0 j); exact absurd hx (ht1 j)
        | inr e =>
          rcases e with ⟨es, hes⟩
          induction es using Sym2.ind with
          | _ u v =>
            cases u with
            | priv b₁ r₁ =>
              cases v with
              | priv _ _ => exact absurd hes id
              | term b₂ j₂ =>
                dsimp [HDeltaStar] at hes; subst hes
                fin_cases b₁
                · exact absurd hx (he0 r₁ j₂)
                · exact absurd hx (he1 r₁ j₂)
            | term b₁ j₁ =>
              cases v with
              | priv b₂ r₂ =>
                dsimp [HDeltaStar] at hes; subst hes
                have hsub : (⟨s(.term b₁ j₁, .priv b₁ r₂), rfl⟩ : (HDeltaStar Δ).edgeSet) = hDeltaIntEdge b₁ r₂ j₁ :=
                  Subtype.ext Sym2.eq_swap
                rw [hsub] at hx
                fin_cases b₁
                · exact absurd hx (he0 r₂ j₁)
                · exact absurd hx (he1 r₂ j₁)
              | term b₂ j₂ =>
                rcases hes with ⟨hne, rfl⟩
                right; refine ⟨j₁, congrArg Sum.inr (Subtype.ext ?_)⟩
                fin_cases b₁ <;> fin_cases b₂
                · exact absurd rfl hne
                · rfl
                · exact Sym2.eq_swap
                · exact absurd rfl hne
      · rintro (⟨⟨b, r⟩, rfl⟩ | ⟨j, rfl⟩)
        · exact hpriv_all b r
        · exact hcr0 j
    have hdisj : Disjoint Pset Cset := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
    have hP : Pset.card = 2 * (Δ - 1) := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have := HDeltaVert.priv.inj (Sum.inl.inj h); exact Prod.ext this.1 this.2),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hC : Cset.card = Δ := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have hv := congrArg Subtype.val (Sum.inr.inj h); dsimp [hDeltaCrossEdge] at hv
        rw [Sym2.eq_iff] at hv; rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (HDeltaVert.term.inj h1).2
        · have := (HDeltaVert.term.inj h1).1; cases this),
        Finset.card_univ, Fintype.card_fin]
    rw [heq, Finset.card_union_of_disjoint hdisj, hP, hC]; omega
  refine ⟨c0, hpriv_all, hcr0, hcard_c0, fun γ hγ => ?_⟩
  -- For γ ≠ c0: elements of color γ are terms in B_0 (1), terms in B_1 (1), int edges in B_0 (Δ-1), int edges in B_1 (Δ-1)
  let T0 : Finset (TotalElem (HDeltaStar Δ)) :=
    (Finset.univ.filter (fun j : Fin Δ => ψ (Sum.inl (.term 0 j)) = γ)).image (fun j => Sum.inl (HDeltaVert.term 0 j))
  let T1 : Finset (TotalElem (HDeltaStar Δ)) :=
    (Finset.univ.filter (fun j : Fin Δ => ψ (Sum.inl (.term 1 j)) = γ)).image (fun j => Sum.inl (HDeltaVert.term 1 j))
  let E0 : Finset (TotalElem (HDeltaStar Δ)) :=
    (Finset.univ.filter (fun p : Fin (Δ - 1) × Fin Δ => ψ (Sum.inr (hDeltaIntEdge 0 p.1 p.2)) = γ)).image
      (fun p => Sum.inr (hDeltaIntEdge 0 p.1 p.2))
  let E1 : Finset (TotalElem (HDeltaStar Δ)) :=
    (Finset.univ.filter (fun p : Fin (Δ - 1) × Fin Δ => ψ (Sum.inr (hDeltaIntEdge 1 p.1 p.2)) = γ)).image
      (fun p => Sum.inr (hDeltaIntEdge 1 p.1 p.2))
  have heq : colorClass (HDeltaStar Δ) ψ γ = (T0 ∪ T1) ∪ (E0 ∪ E1) := by
    ext x; simp only [colorClass, T0, T1, E0, E1, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      cases x with
      | inl v =>
        cases v with
        | priv b r => exact absurd (hx.symm.trans (hpriv_all b r)) hγ
        | term b j => fin_cases b; exact Or.inl (Or.inl ⟨j, hx, rfl⟩); exact Or.inl (Or.inr ⟨j, hx, rfl⟩)
      | inr e =>
        rcases e with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ u v =>
          cases u with
          | priv b₁ r₁ =>
            cases v with
            | priv _ _ => exact absurd hes id
            | term b₂ j₂ =>
              dsimp [HDeltaStar] at hes; subst hes
              fin_cases b₁
              · exact Or.inr (Or.inl ⟨(r₁, j₂), hx, rfl⟩)
              · exact Or.inr (Or.inr ⟨(r₁, j₂), hx, rfl⟩)
          | term b₁ j₁ =>
            cases v with
            | priv b₂ r₂ =>
              dsimp [HDeltaStar] at hes; subst hes
              have hsub : (⟨s(.term b₁ j₁, .priv b₁ r₂), rfl⟩ : (HDeltaStar Δ).edgeSet) = hDeltaIntEdge b₁ r₂ j₁ :=
                Subtype.ext Sym2.eq_swap
              rw [hsub] at hx ⊢
              fin_cases b₁
              · exact Or.inr (Or.inl ⟨(r₂, j₁), hx, rfl⟩)
              · exact Or.inr (Or.inr ⟨(r₂, j₁), hx, rfl⟩)
            | term b₂ j₂ =>
              rcases hes with ⟨hne, rfl⟩
              have hsub : (⟨s(.term b₁ j₁, .term b₂ j₁), ⟨hne, rfl⟩⟩ : (HDeltaStar Δ).edgeSet) = hDeltaCrossEdge j₁ := by
                apply Subtype.ext
                fin_cases b₁ <;> fin_cases b₂
                · exact absurd rfl hne
                · rfl
                · exact Sym2.eq_swap
                · exact absurd rfl hne
              rw [hsub, hcr0 j₁] at hx; exact absurd hx.symm hγ
    · rintro ((⟨j, hx, rfl⟩ | ⟨j, hx, rfl⟩) | (⟨p, hx, rfl⟩ | ⟨p, hx, rfl⟩)) <;> exact hx
  have hdT : Disjoint T0 T1 := Finset.disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    have := (HDeltaVert.term.inj (Sum.inl.inj h)).1; cases this
  have hdE : Disjoint E0 E1 := Finset.disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    have hv := congrArg Subtype.val (Sum.inr.inj h); dsimp [hDeltaIntEdge] at hv
    rw [Sym2.eq_iff] at hv; rcases hv with ⟨h', _⟩ | ⟨h', _⟩
    · have := (HDeltaVert.priv.inj h').1; cases this
    · cases h'
  have hdTE : Disjoint (T0 ∪ T1) (E0 ∪ E1) := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [T0, T1, E0, E1, Finset.mem_union, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hT0 : T0.card = 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (HDeltaVert.term.inj (Sum.inl.inj h)).2), (hcnt0 γ hγ).1]
  have hT1 : T1.card = 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (HDeltaVert.term.inj (Sum.inl.inj h)).2), (hcnt1 γ hγ).1]
  have hE0 : E0.card = Δ - 1 := by
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by
      have hv := congrArg Subtype.val (Sum.inr.inj h); dsimp [hDeltaIntEdge] at hv
      rw [Sym2.eq_iff] at hv; rcases hv with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (HDeltaVert.priv.inj h1).2 (HDeltaVert.term.inj h2).2
      · cases h1), (hcnt0 γ hγ).2]
  have hE1 : E1.card = Δ - 1 := by
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by
      have hv := congrArg Subtype.val (Sum.inr.inj h); dsimp [hDeltaIntEdge] at hv
      rw [Sym2.eq_iff] at hv; rcases hv with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (HDeltaVert.priv.inj h1).2 (HDeltaVert.term.inj h2).2
      · cases h1), (hcnt1 γ hγ).2]
  rw [heq, Finset.card_union_of_disjoint hdTE, Finset.card_union_of_disjoint hdT,
      Finset.card_union_of_disjoint hdE, hT0, hT1, hE0, hE1]
  omega

/-- Equitable total chromatic number of `HDeltaStar Δ`: `4` for `Δ = 3`, and `Δ + 2` for `Δ ≥ 4`. -/
theorem hDeltaStar_equitable {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (Δ = 3 → ChiEquitableEq (HDeltaStar Δ) 4) ∧
    (4 ≤ Δ → ChiEquitableEq (HDeltaStar Δ) (Δ + 2)) := by
  have : Nonempty (HDeltaVert Δ) := ⟨.term 0 ⟨0, by omega⟩⟩
  have hΔ_max : (HDeltaStar Δ).maxDegree = Δ := (hDeltaStar_isRegular hΔ).maxDegree_eq
  constructor
  · rintro rfl
    refine ⟨⟨hDeltaStarColoring 3 (by omega), hDeltaStarColoring_proper (by omega), ?_⟩, fun m hm ⟨f, hf, _⟩ => ?_⟩
    · obtain ⟨c0, _, _, hc0, hoth⟩ := hDeltaStar_forced_profile (by omega) (hDeltaStarColoring_proper (by omega : 3 ≤ 3))
      intro c₁ c₂
      by_cases h1 : c₁ = c0 <;> by_cases h2 : c₂ = c0
      · subst h1; subst h2; omega
      · subst h1; simp only [hc0, hoth c₂ h2]; omega
      · subst h2; simp only [hoth c₁ h1, hc0]; omega
      · simp only [hoth c₁ h1, hoth c₂ h2]; omega
    · have := maxDegree_add_one_le_of_totalColoring (HDeltaStar 3) ⟨f, hf⟩
      rw [hΔ_max] at this; omega
  · intro hΔ4
    classical
    -- First show no equitable (Δ + 1)-coloring exists (spread = Δ - 2 ≥ 2)
    have hno_eq : ∀ m < Δ + 2, ¬ ∃ f : TotalElem (HDeltaStar Δ) → Fin m,
        IsEquitableTotalColoring (HDeltaStar Δ) m f := by
      intro m hm ⟨f, hf, heq⟩
      have hge := maxDegree_add_one_le_of_totalColoring (HDeltaStar Δ) ⟨f, hf⟩
      rw [hΔ_max] at hge
      have hm_eq : m = Δ + 1 := by omega
      subst hm_eq
      obtain ⟨cStar, _, _, hcStar, hoth⟩ := hDeltaStar_forced_profile hΔ hf
      have hex_ne : ∃ γ : Fin (Δ + 1), γ ≠ cStar := by
        by_cases h0 : (⟨0, by omega⟩ : Fin (Δ + 1)) = cStar
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
        · exact ⟨⟨0, by omega⟩, h0⟩
      obtain ⟨γ, hγ⟩ := hex_ne
      have hdiff := heq cStar γ
      rw [hcStar, hoth γ hγ] at hdiff; omega
    -- Recolor the independent bipartition side P_0 ∪ T_1 with new color Δ + 1!
    let Iside : Finset (TotalElem (HDeltaStar Δ)) :=
      Finset.univ.filter fun x => match x with
        | Sum.inl (.priv b _) => b = 0
        | Sum.inl (.term b _) => b = 1
        | Sum.inr _ => False
    have hI_indep : IsTotalIndep (HDeltaStar Δ) Iside := by
      intro x hx y hy hadj
      simp only [Iside, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      cases x with
      | inr _ => exact hx
      | inl u =>
        cases y with
        | inr _ => exact hy
        | inl v =>
          cases u with
          | priv b₁ _ =>
            cases v with
            | priv _ _ => exact hadj
            | term b₂ _ =>
              dsimp only [TotalGraph, totalAdj, HDeltaStar] at hx hy hadj
              rw [hx, hy] at hadj; exact absurd hadj (by decide)
          | term b₁ _ =>
            cases v with
            | priv b₂ _ =>
              dsimp only [TotalGraph, totalAdj, HDeltaStar] at hx hy hadj
              rw [hx, hy] at hadj; exact absurd hadj (by decide)
            | term b₂ _ =>
              dsimp only [TotalGraph, totalAdj, HDeltaStar] at hx hy hadj
              rw [hx, hy] at hadj; exact hadj.1 rfl
    let ψ := hDeltaStarColoring Δ hΔ
    let φ := recolorIndep (HDeltaStar Δ) ψ Iside
    obtain ⟨cStar, hpriv, hcr, hcStar_sz, hoth_sz⟩ := hDeltaStar_forced_profile hΔ (hDeltaStarColoring_proper hΔ)
    have hcStar_eq : cStar = ⟨Δ, by omega⟩ := (hpriv 0 ⟨0, by omega⟩).symm
    have hI_card : Iside.card = 2 * Δ - 1 := by
      let P0 := (Finset.univ : Finset (Fin (Δ - 1))).image (fun r => (Sum.inl (.priv 0 r) : TotalElem (HDeltaStar Δ)))
      let T1 := (Finset.univ : Finset (Fin Δ)).image (fun j => (Sum.inl (.term 1 j) : TotalElem (HDeltaStar Δ)))
      have heq : Iside = P0 ∪ T1 := by
        ext x; simp only [Iside, P0, T1, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_image]
        cases x with
        | inr _ => simp
        | inl v =>
          cases v with
          | priv b r =>
            constructor
            · rintro rfl; exact Or.inl ⟨r, rfl⟩
            · rintro (⟨_, h⟩ | ⟨_, h⟩); exact (HDeltaVert.priv.inj (Sum.inl.inj h)).1.symm; cases h
          | term b j =>
            constructor
            · rintro rfl; exact Or.inr ⟨j, rfl⟩
            · rintro (⟨_, h⟩ | ⟨_, h⟩); cases h; exact (HDeltaVert.term.inj (Sum.inl.inj h)).1.symm
      have hdisj : Disjoint P0 T1 := Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
      have hP0 : P0.card = Δ - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (HDeltaVert.priv.inj (Sum.inl.inj h)).2),
            Finset.card_univ, Fintype.card_fin]
      have hT1 : T1.card = Δ := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (HDeltaVert.term.inj (Sum.inl.inj h)).2),
            Finset.card_univ, Fintype.card_fin]
      rw [heq, Finset.card_union_of_disjoint hdisj, hP0, hT1]; omega
    have hflt_cStar : (Iside.filter (fun x => ψ x = cStar)).card = Δ - 1 := by
      have heq : Iside.filter (fun x => ψ x = cStar) =
          (Finset.univ : Finset (Fin (Δ - 1))).image (fun r => Sum.inl (.priv 0 r)) := by
        ext x; simp only [Iside, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        cases x with
        | inr _ => simp
        | inl v =>
          cases v with
          | priv b r =>
            constructor
            · rintro ⟨rfl, _⟩; exact ⟨r, rfl⟩
            · rintro ⟨r', h⟩; rcases HDeltaVert.priv.inj (Sum.inl.inj h) with ⟨rfl, rfl⟩
              exact ⟨rfl, hpriv 0 r'⟩
          | term b j =>
            constructor
            · rintro ⟨rfl, hcol⟩; rw [hcStar_eq] at hcol
              have hv := congrArg Fin.val hcol; dsimp [ψ, hDeltaStarColoring] at hv
              have := Nat.mod_lt (j.val + 1) (by omega : 0 < Δ); omega
            · rintro ⟨_, h⟩; cases h
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (HDeltaVert.priv.inj (Sum.inl.inj h)).2),
          Finset.card_univ, Fintype.card_fin]
    have hflt_other : ∀ γ : Fin (Δ + 1), γ ≠ cStar → (Iside.filter (fun x => ψ x = γ)).card = 1 := by
      intro γ hγ
      have hγlt : γ.val < Δ := by
        have := γ.isLt; have hne : γ.val ≠ Δ := fun h => hγ (Fin.ext (by rw [hcStar_eq]; exact h)); omega
      let j0 : Fin Δ := ⟨(γ.val + Δ - 1) % Δ, Nat.mod_lt _ (by omega)⟩
      have hj0_col : ψ (Sum.inl (.term 1 j0)) = γ := by
        apply Fin.ext; dsimp [ψ, hDeltaStarColoring, j0]
        rw [Nat.add_mod ((γ.val + Δ - 1) % Δ), Nat.mod_mod, ← Nat.add_mod,
            show γ.val + Δ - 1 + 1 = γ.val + Δ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hγlt]
      have hsing : Iside.filter (fun x => ψ x = γ) = {Sum.inl (.term 1 j0)} := by
        ext x; simp only [Iside, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ⟨hx, hcol⟩
          cases x with
          | inr _ => exact absurd hx id
          | inl v =>
            cases v with
            | priv b r => exact absurd (hcol.symm.trans (hpriv b r)) hγ
            | term b j =>
              have hb1 : b = 1 := hx
              subst hb1; congr 1; congr 1
              have hv := congrArg Fin.val (hcol.trans hj0_col.symm)
              dsimp [ψ, hDeltaStarColoring] at hv
              rw [Nat.add_comm j.val 1, Nat.add_comm j0.val 1] at hv
              exact Fin.ext (nat_mod_add_cancel_left j.isLt j0.isLt hv)
        · rintro rfl; exact ⟨rfl, hj0_col⟩
      rw [hsing, Finset.card_singleton]
    have hall_sz : ∀ c : Fin (Δ + 2), (colorClass (HDeltaStar Δ) φ c).card = 2 * Δ - 1 := by
      intro c
      refine Fin.lastCases ?_ (fun c0 => ?_) c
      · rw [card_colorClass_recolorIndep_last, hI_card]
      · rw [(card_colorClass_recolorIndep_castSucc (HDeltaStar Δ) ψ Iside c0).1]
        by_cases hc : c0 = cStar
        · subst hc; rw [hcStar_sz, hflt_cStar]; omega
        · rw [hoth_sz c0 hc, hflt_other c0 hc]
    exact ⟨⟨φ, recolorIndep_proper (HDeltaStar Δ) (hDeltaStarColoring_proper hΔ) hI_indep,
      fun c₁ c₂ => by rw [hall_sz c₁, hall_sz c₂]; omega⟩, hno_eq⟩

/-- **List total chromatic number lower bound for `HDeltaStar Δ` (`Δ ≥ 5`)**:
`¬ HasListTotalColoring (HDeltaStar Δ) (Δ + 1)`. -/
theorem hDeltaStar_not_list_colorable {Δ : ℕ} (hΔ : 5 ≤ Δ) :
    ¬ HasListTotalColoring (HDeltaStar Δ) (Δ + 1) := by
  classical
  -- Palette ℕ: B = range (Δ + 1), A = (range (Δ + 1)).image (· + (Δ + 1))
  let B : Finset ℕ := Finset.range (Δ + 1)
  let A : Finset ℕ := (Finset.range (Δ + 1)).image (fun x => x + (Δ + 1))
  let U : Finset ℕ := B ∪ A
  have hdisjBA : Disjoint B A := Finset.disjoint_left.mpr fun x hxB hxA => by
    rw [Finset.mem_range] at hxB; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxA; omega
  have hBcard : B.card = Δ + 1 := Finset.card_range _
  have hAcard : A.card = Δ + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  have hUcard : U.card = 2 * (Δ + 1) := by
    rw [Finset.card_union_of_disjoint hdisjBA, hBcard, hAcard]; omega
  -- Construct Δ omission sets O : Fin Δ → Finset ℕ with O j ⊆ U, (O j).card ≤ Δ + 1,
  -- covering every pair (b, a) ∈ B × A
  have hex_omits : ∃ O : Fin Δ → Finset ℕ,
      (∀ j, O j ⊆ U ∧ (O j).card ≤ Δ + 1) ∧
      (∀ b ∈ B, ∀ a ∈ A, ∃ j : Fin Δ, b ∈ O j ∧ a ∈ O j) := by
    by_cases hodd : Δ % 2 = 1
    · -- Odd Δ = 2h + 1: 4 halves A_i ∪ B_k
      let h := Δ / 2
      let B0 := B.filter (fun x => x ≤ h)
      let B1 := B.filter (fun x => h < x)
      let A0 := A.filter (fun x => x ≤ Δ + 1 + h)
      let A1 := A.filter (fun x => Δ + 1 + h < x)
      have hB0 : B0.card = h + 1 := by
        have : B0 = Finset.range (h + 1) := by ext x; simp [B0, B]; omega
        rw [this, Finset.card_range]
      have hB1 : B1.card = h + 1 := by
        have hsum := Finset.card_filter_add_card_filter_not (s := B) (p := fun x => x ≤ h)
        have hnot : B.filter (fun x => ¬ x ≤ h) = B1 := by ext x; simp [B1]
        rw [hnot, hB0, hBcard] at hsum; omega
      have hA0 : A0.card = h + 1 := by
        have : A0 = (Finset.range (h + 1)).image (fun y => y + (Δ + 1)) := by
          ext x; simp only [A0, A, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨⟨y, hy, rfl⟩, hle⟩; exact ⟨y, by omega, rfl⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, by omega, rfl⟩, by omega⟩
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
      have hA1 : A1.card = h + 1 := by
        have hsum := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => x ≤ Δ + 1 + h)
        have hnot : A.filter (fun x => ¬ x ≤ Δ + 1 + h) = A1 := by ext x; simp [A1]
        rw [hnot, hA0, hAcard] at hsum; omega
      let O : Fin Δ → Finset ℕ := fun j =>
        if j.val = 0 then B0 ∪ A0
        else if j.val = 1 then B0 ∪ A1
        else if j.val = 2 then B1 ∪ A0
        else B1 ∪ A1
      refine ⟨O, fun j => ?_, fun b hb a ha => ?_⟩
      · have hsub_le : ∀ (X Y : Finset ℕ), X ⊆ B → Y ⊆ A → X.card ≤ h + 1 → Y.card ≤ h + 1 →
            X ∪ Y ⊆ U ∧ (X ∪ Y).card ≤ Δ + 1 := fun X Y hX hY hcX hcY =>
          ⟨Finset.union_subset (hX.trans Finset.subset_union_left) (hY.trans Finset.subset_union_right),
           (Finset.card_union_le X Y).trans (by omega)⟩
        dsimp only [O]; split_ifs <;> exact hsub_le _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _) (by omega) (by omega)
      · by_cases hb0 : b ≤ h <;> by_cases ha0 : a ≤ Δ + 1 + h
        · exact ⟨⟨0, by omega⟩, by simp [O, B0, A0, hb, ha, hb0, ha0]⟩
        · exact ⟨⟨1, by omega⟩, by simp [O, B0, A1, hb, ha, hb0, show Δ + 1 + h < a by omega]⟩
        · exact ⟨⟨2, by omega⟩, by simp [O, B1, A0, hb, ha, show h < b by omega, ha0]⟩
        · exact ⟨⟨3, by omega⟩, by simp [O, B1, A1, hb, ha, show h < b by omega, show Δ + 1 + h < a by omega]⟩
    · -- Even Δ = 2h ≥ 6 (h ≥ 3): 5 omission sets
      let h := Δ / 2
      have hh3 : 3 ≤ h := by omega
      have h2h : 2 * h = Δ := by omega
      let B1 := B.filter (fun x => x ≤ h)
      let B2 := B.filter (fun x => h < x)
      let t := (h + 1) / 2
      let A1 := A.filter (fun x => x < Δ + 1 + h)
      let A2 := A.filter (fun x => Δ + 1 + h ≤ x ∧ x < Δ + 1 + h + t)
      let A3 := A.filter (fun x => Δ + 1 + h + t ≤ x)
      have hB1 : B1.card = h + 1 := by
        have : B1 = Finset.range (h + 1) := by ext x; simp [B1, B]; omega
        rw [this, Finset.card_range]
      have hB2 : B2.card = h := by
        have hsum := Finset.card_filter_add_card_filter_not (s := B) (p := fun x => x ≤ h)
        have hnot : B.filter (fun x => ¬ x ≤ h) = B2 := by ext x; simp [B2]
        rw [hnot, hB1, hBcard] at hsum; omega
      have hA1 : A1.card = h := by
        have : A1 = (Finset.range h).image (fun y => y + (Δ + 1)) := by
          ext x; simp only [A1, A, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨⟨y, hy, rfl⟩, hlt⟩; exact ⟨y, by omega, rfl⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, by omega, rfl⟩, by omega⟩
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
      have hA2 : A2.card = t := by
        have : A2 = (Finset.range t).image (fun y => y + (Δ + 1 + h)) := by
          ext x; simp only [A2, A, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨⟨y, hy, rfl⟩, h1, h2⟩; exact ⟨y - h, by omega, by omega⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y + h, by omega, by omega⟩, by omega, by omega⟩
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
      have hA3 : A3.card = h + 1 - t := by
        have : A3 = (Finset.range (h + 1 - t)).image (fun y => y + (Δ + 1 + h + t)) := by
          ext x; simp only [A3, A, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨⟨y, hy, rfl⟩, h1⟩; exact ⟨y - (h + t), by omega, by omega⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y + (h + t), by omega, by omega⟩, by omega⟩
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
      let O : Fin Δ → Finset ℕ := fun j =>
        if j.val = 0 then A1 ∪ B1
        else if j.val = 1 then A1 ∪ B2
        else if j.val = 2 then A2 ∪ A3 ∪ B2
        else if j.val = 3 then A2 ∪ B1
        else A3 ∪ B1
      refine ⟨O, fun j => ?_, fun b hb a ha => ?_⟩
      · dsimp only [O]; split_ifs
        · exact ⟨Finset.union_subset ((Finset.filter_subset _ _).trans Finset.subset_union_right)
            ((Finset.filter_subset _ _).trans Finset.subset_union_left),
            (Finset.card_union_le _ _).trans (by omega)⟩
        · exact ⟨Finset.union_subset ((Finset.filter_subset _ _).trans Finset.subset_union_right)
            ((Finset.filter_subset _ _).trans Finset.subset_union_left),
            (Finset.card_union_le _ _).trans (by omega)⟩
        · exact ⟨Finset.union_subset (Finset.union_subset ((Finset.filter_subset _ _).trans Finset.subset_union_right)
            ((Finset.filter_subset _ _).trans Finset.subset_union_right))
            ((Finset.filter_subset _ _).trans Finset.subset_union_left),
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)).trans (by omega)⟩
        · exact ⟨Finset.union_subset ((Finset.filter_subset _ _).trans Finset.subset_union_right)
            ((Finset.filter_subset _ _).trans Finset.subset_union_left),
            (Finset.card_union_le _ _).trans (by omega)⟩
        · exact ⟨Finset.union_subset ((Finset.filter_subset _ _).trans Finset.subset_union_right)
            ((Finset.filter_subset _ _).trans Finset.subset_union_left),
            (Finset.card_union_le _ _).trans (by omega)⟩
      · by_cases ha1 : a < Δ + 1 + h
        · by_cases hb1 : b ≤ h
          · exact ⟨⟨0, by omega⟩, by simp [O, A1, B1, hb, ha, ha1, hb1]⟩
          · exact ⟨⟨1, by omega⟩, by simp [O, A1, B2, hb, ha, ha1, show h < b by omega]⟩
        · by_cases hb1 : b ≤ h
          · by_cases ha2 : a < Δ + 1 + h + t
            · exact ⟨⟨3, by omega⟩, by simp [O, A2, B1, hb, ha, show Δ + 1 + h ≤ a by omega, ha2, hb1]⟩
            · exact ⟨⟨4, by omega⟩, by simp [O, A3, B1, hb, ha, show Δ + 1 + h + t ≤ a by omega, hb1]⟩
          · by_cases ha2 : a < Δ + 1 + h + t
            · exact ⟨⟨2, by omega⟩, by simp [O, A2, B2, hb, ha, show Δ + 1 + h ≤ a by omega, ha2, show h < b by omega]⟩
            · exact ⟨⟨2, by omega⟩, by simp [O, A3, B2, hb, ha, show Δ + 1 + h + t ≤ a by omega, show h < b by omega]⟩
  obtain ⟨O, hO_prop, hO_cov⟩ := hex_omits
  -- For each j : Fin Δ, pick a (Δ + 1)-element subset Lcross j ⊆ U \ O j
  have hex_Lcr : ∀ j : Fin Δ, ∃ S : Finset ℕ, S ⊆ U \ O j ∧ S.card = Δ + 1 := fun j =>
    Finset.exists_subset_card_eq (by
      rw [Finset.card_sdiff_of_subset (hO_prop j).1, hUcard]; have := (hO_prop j).2; omega)
  choose Lcr hLcr_sub hLcr_card using hex_Lcr
  -- Define list assignment L' on TotalElem (HDeltaStar Δ) using symmetric `min j₁ j₂` on cross edges
  let L' : TotalElem (HDeltaStar Δ) → Finset ℕ := fun x =>
    match x with
    | Sum.inl (.priv b _) => if b = 0 then B else A
    | Sum.inl (.term b _) => if b = 0 then B else A
    | Sum.inr e =>
      Sym2.lift ⟨fun u v => match u, v with
        | .priv b _, .term _ _ => if b = 0 then B else A
        | .term _ _, .priv b _ => if b = 0 then B else A
        | .term _ j₁, .term _ j₂ => Lcr (min j₁ j₂)
        | _, _ => B,
        fun u v => by
          cases u <;> cases v <;> try rfl
          dsimp only; rw [min_comm]⟩ e.1
  have hL'_card : ∀ x, (L' x).card = Δ + 1 := by
    intro x; cases x with
    | inl v => cases v <;> (dsimp [L']; split_ifs <;> assumption)
    | inr e =>
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ u v =>
        cases u <;> cases v <;> dsimp [L']
        · exact hBcard
        · split_ifs <;> assumption
        · split_ifs <;> assumption
        · exact hLcr_card _
  intro hlist
  have hU_lt : ∀ y ∈ U, y < 2 * (Δ + 1) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hyB | hyA
    · rw [Finset.mem_range] at hyB; omega
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyA; rw [Finset.mem_range] at hz; omega
  have hL'_subU : ∀ x, L' x ⊆ U := by
    intro x; cases x with
    | inl v => cases v <;> (dsimp [L']; split_ifs; exact Finset.subset_union_left; exact Finset.subset_union_right)
    | inr e =>
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ u v =>
        cases u <;> cases v <;> dsimp [L']
        · exact Finset.subset_union_left
        · split_ifs; exact Finset.subset_union_left; exact Finset.subset_union_right
        · split_ifs; exact Finset.subset_union_left; exact Finset.subset_union_right
        · exact (hLcr_sub _).trans Finset.sdiff_subset
  let Lfin : TotalElem (HDeltaStar Δ) → Finset (Fin (2 * (Δ + 1))) := fun x =>
    Finset.univ.filter (fun c => c.val ∈ L' x)
  have hLfin_card : ∀ x, (Lfin x).card = Δ + 1 := by
    intro x
    have hbij : (Lfin x).card = (L' x).card := by
      refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
      · intro c hc; exact (Finset.mem_filter.mp hc).2
      · intro c₁ _ c₂ _ h; exact Fin.ext h
      · intro y hy; exact ⟨⟨y, hU_lt y (hL'_subU x hy)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    rw [hbij, hL'_card x]
  obtain ⟨ffin, hffin_mem, hffin_prop⟩ := hlist (Fin (2 * (Δ + 1))) Lfin hLfin_card
  let f : TotalElem (HDeltaStar Δ) → ℕ := fun x => (ffin x).val
  have hf_mem : ∀ x, f x ∈ L' x := fun x => (Finset.mem_filter.mp (hffin_mem x)).2
  have hf_prop : ∀ x y : TotalElem (HDeltaStar Δ), (TotalGraph (HDeltaStar Δ)).Adj x y → f x ≠ f y :=
    fun x y hadj h => hffin_prop x y hadj (Fin.ext h)
  -- Apply monochromatic forcing on B_0 (list B) and B_1 (list A)
  obtain ⟨c0, hc0B, _, _, _, _, _, hcov0, _⟩ :=
    hDeltaRestrictBlock_forcing_finset (by omega : 2 ≤ Δ) hBcard 0 hf_prop
      (fun r => by simpa [L'] using hf_mem (Sum.inl (.priv 0 r)))
      (fun j => by simpa [L'] using hf_mem (Sum.inl (.term 0 j)))
      (fun r j => by simpa [L', hDeltaIntEdge] using hf_mem (Sum.inr (hDeltaIntEdge 0 r j)))
  obtain ⟨c1, hc1A, _, _, _, _, _, hcov1, _⟩ :=
    hDeltaRestrictBlock_forcing_finset (by omega : 2 ≤ Δ) hAcard 1 hf_prop
      (fun r => by simpa [L'] using hf_mem (Sum.inl (.priv 1 r)))
      (fun j => by simpa [L'] using hf_mem (Sum.inl (.term 1 j)))
      (fun r j => by simpa [L', hDeltaIntEdge] using hf_mem (Sum.inr (hDeltaIntEdge 1 r j)))
  obtain ⟨j, hj0, hj1⟩ := hO_cov c0 hc0B c1 hc1A
  -- Cross edge j receives a color γ ∈ Lcr j ⊆ U \ O j
  let γ := f (Sum.inr (hDeltaCrossEdge j))
  have hγ_Lcr : γ ∈ Lcr j := by
    have := hf_mem (Sum.inr (hDeltaCrossEdge j))
    simpa [γ, L', hDeltaCrossEdge, min_self] using this
  have hγ_U : γ ∈ U := (Finset.mem_sdiff.mp (hLcr_sub j hγ_Lcr)).1
  have hγ_notO : γ ∉ O j := (Finset.mem_sdiff.mp (hLcr_sub j hγ_Lcr)).2
  have hγ_ne0 : γ ≠ c0 := fun h => hγ_notO (h ▸ hj0)
  have hγ_ne1 : γ ≠ c1 := fun h => hγ_notO (h ▸ hj1)
  rcases Finset.mem_union.mp hγ_U with hγB | hγA
  · have hnet : γ ≠ f (Sum.inl (.term 0 j)) := (hf_prop _ _ (Sym2.mem_mk_left _ _)).symm
    obtain ⟨r, hr⟩ := hcov0 j γ hγB hγ_ne0 hnet
    have hadj : (TotalGraph (HDeltaStar Δ)).Adj (Sum.inr (hDeltaIntEdge 0 r j)) (Sum.inr (hDeltaCrossEdge j)) :=
      ⟨fun h => (by
        have hv := congrArg Subtype.val h; dsimp [hDeltaIntEdge, hDeltaCrossEdge] at hv
        rw [Sym2.eq_iff] at hv; rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1),
       ⟨HDeltaVert.term 0 j, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩⟩
    exact hf_prop _ _ hadj hr
  · have hnet : γ ≠ f (Sum.inl (.term 1 j)) := (hf_prop _ _ (Sym2.mem_mk_right _ _)).symm
    obtain ⟨r, hr⟩ := hcov1 j γ hγA hγ_ne1 hnet
    have hadj : (TotalGraph (HDeltaStar Δ)).Adj (Sum.inr (hDeltaIntEdge 1 r j)) (Sum.inr (hDeltaCrossEdge j)) :=
      ⟨fun h => (by
        have hv := congrArg Subtype.val h; dsimp [hDeltaIntEdge, hDeltaCrossEdge] at hv
        rw [Sym2.eq_iff] at hv; rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1),
       ⟨HDeltaVert.term 1 j, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩⟩
    exact hf_prop _ _ hadj hr

/-- **Last clause of `thm:hdelta`**: For `Δ = 4`, EVERY `5`-list assignment `L` to `HDeltaStar 4`
that assigns one common list `C₀` to all elements of block `B_0` and one common list `C₁` to all
elements of block `B_1` admits a proper `L`-list total coloring. -/
theorem hDeltaStar_four_one_list_per_block {α : Type*} [DecidableEq α]
    (L : TotalElem (HDeltaStar 4) → Finset α) (hL : ∀ x, (L x).card = 5)
    (C₀ C₁ : Finset α)
    (hB0_priv : ∀ r, L (Sum.inl (.priv 0 r)) = C₀)
    (hB0_term : ∀ j, L (Sum.inl (.term 0 j)) = C₀)
    (hB0_edge : ∀ r j, L (Sum.inr (hDeltaIntEdge 0 r j)) = C₀)
    (hB1_priv : ∀ r, L (Sum.inl (.priv 1 r)) = C₁)
    (hB1_term : ∀ j, L (Sum.inl (.term 1 j)) = C₁)
    (hB1_edge : ∀ r j, L (Sum.inr (hDeltaIntEdge 1 r j)) = C₁) :
    ∃ f : TotalElem (HDeltaStar 4) → α, IsProperListTotalColoring (HDeltaStar 4) L f := by
  classical
  have hC0_card : C₀.card = 5 := by rw [← hB0_priv 0]; exact hL _
  have hC1_card : C₁.card = 5 := by rw [← hB1_priv 0]; exact hL _
  let U := C₀ ∪ C₁
  let M := C₀ ∩ C₁
  let D₀ := C₀ \ C₁
  let D₁ := C₁ \ C₀
  let k := D₀.card
  have hD0M : D₀.card + M.card = 5 := by rw [Finset.card_sdiff_add_card_inter, hC0_card]
  have hD1M : D₁.card + M.card = 5 := by
    dsimp only [D₁, M]
    rw [Finset.inter_comm C₀ C₁, Finset.card_sdiff_add_card_inter, hC1_card]
  have hD1_card : D₁.card = k := by omega
  have hM_card : M.card = 5 - k := by omega
  have hU_card : U.card = 5 + k := by
    have h1 : U.card + M.card = C₀.card + C₁.card := Finset.card_union_add_card_inter C₀ C₁
    omega
  -- Omission sets O_j ⊆ U of size ≤ k
  let O : Fin 4 → Finset α := fun j =>
    if L (Sum.inr (hDeltaCrossEdge j)) ⊆ U then U \ L (Sum.inr (hDeltaCrossEdge j)) else ∅
  have hO_card : ∀ j : Fin 4, (O j).card ≤ k := fun j => by
    dsimp only [O]; split_ifs with hsub
    · rw [Finset.card_sdiff_of_subset hsub, hU_card, hL]; omega
    · simp
  -- Step 1: Existence of (c0, c1) ∈ C₀ × C₁ leaving every cross edge an available color
  have hex_pair : ∃ c0 ∈ C₀, ∃ c1 ∈ C₁, ∀ j : Fin 4,
      ∃ γ ∈ L (Sum.inr (hDeltaCrossEdge j)), γ ∉ C₀.erase c0 ∧ γ ∉ C₁.erase c1 := by
    -- Helper: if c0 ∈ C₀, c1 ∈ C₁, and some valid color escapes O j, then cross edge j has a valid color
    have hfrom_M : ∀ m ∈ M, (∀ j : Fin 4, m ∉ O j) →
        ∀ j : Fin 4, ∃ γ ∈ L (Sum.inr (hDeltaCrossEdge j)), γ ∉ C₀.erase m ∧ γ ∉ C₁.erase m := by
      intro m hm hnotO j
      by_cases hsub : L (Sum.inr (hDeltaCrossEdge j)) ⊆ U
      · have hm_in : m ∈ L (Sum.inr (hDeltaCrossEdge j)) := by
          by_contra hnot
          have hmU : m ∈ U := Finset.mem_union_left C₁ (Finset.mem_inter.mp hm).1
          exact hnotO j (by dsimp [O]; rw [ite_eq_left_iff.mpr (fun h => absurd hsub h)]; exact Finset.mem_sdiff.mpr ⟨hmU, hnot⟩)
        exact ⟨m, hm_in, Finset.notMem_erase _ _, Finset.notMem_erase _ _⟩
      · rw [Finset.not_subset] at hsub
        obtain ⟨γ, hγL, hγnotU⟩ := hsub
        exact ⟨γ, hγL, fun h => hγnotU (Finset.mem_union_left C₁ (Finset.mem_of_mem_erase h)),
          fun h => hγnotU (Finset.mem_union_right C₀ (Finset.mem_of_mem_erase h))⟩
    have hfrom_D : ∀ b ∈ D₀, ∀ a ∈ D₁, (∀ j : Fin 4, ¬ (b ∈ O j ∧ a ∈ O j)) →
        ∀ j : Fin 4, ∃ γ ∈ L (Sum.inr (hDeltaCrossEdge j)), γ ∉ C₀.erase b ∧ γ ∉ C₁.erase a := by
      intro b hb a ha hnotO j
      by_cases hsub : L (Sum.inr (hDeltaCrossEdge j)) ⊆ U
      · by_cases hbO : b ∈ O j
        · have haO : a ∉ O j := fun h => hnotO j ⟨hbO, h⟩
          have ha_in : a ∈ L (Sum.inr (hDeltaCrossEdge j)) := by
            by_contra hnot
            have haU : a ∈ U := Finset.mem_union_right C₀ (Finset.mem_sdiff.mp ha).1
            exact haO (by dsimp [O]; rw [ite_eq_left_iff.mpr (fun h => absurd hsub h)]; exact Finset.mem_sdiff.mpr ⟨haU, hnot⟩)
          exact ⟨a, ha_in, fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_of_mem_erase h), Finset.notMem_erase _ _⟩
        · have hb_in : b ∈ L (Sum.inr (hDeltaCrossEdge j)) := by
            by_contra hnot
            have hbU : b ∈ U := Finset.mem_union_left C₁ (Finset.mem_sdiff.mp hb).1
            exact hbO (by dsimp [O]; rw [ite_eq_left_iff.mpr (fun h => absurd hsub h)]; exact Finset.mem_sdiff.mpr ⟨hbU, hnot⟩)
          exact ⟨b, hb_in, Finset.notMem_erase _ _, fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_of_mem_erase h)⟩
      · rw [Finset.not_subset] at hsub
        obtain ⟨γ, hγL, hγnotU⟩ := hsub
        exact ⟨γ, hγL, fun h => hγnotU (Finset.mem_union_left C₁ (Finset.mem_of_mem_erase h)),
          fun h => hγnotU (Finset.mem_union_right C₀ (Finset.mem_of_mem_erase h))⟩
    by_cases hM_free : ∃ m ∈ M, ∀ j : Fin 4, m ∉ O j
    · obtain ⟨m, hm, hnotO⟩ := hM_free
      exact ⟨m, (Finset.mem_inter.mp hm).1, m, (Finset.mem_inter.mp hm).2, hfrom_M m hm hnotO⟩
    · by_cases hD_free : ∃ b ∈ D₀, ∃ a ∈ D₁, ∀ j : Fin 4, ¬ (b ∈ O j ∧ a ∈ O j)
      · obtain ⟨b, hb, a, ha, hnotO⟩ := hD_free
        exact ⟨b, (Finset.mem_sdiff.mp hb).1, a, (Finset.mem_sdiff.mp ha).1, hfrom_D b hb a ha hnotO⟩
      · exfalso
        push Not at hM_free hD_free
        -- Every (b, a) ∈ D₀ × D₁ lies in (O j ∩ D₀) × (O j ∩ D₁) for some j : Fin 4
        have hcov_prod : D₀ ×ˢ D₁ ⊆ Finset.univ.biUnion (fun j : Fin 4 => (O j ∩ D₀) ×ˢ (O j ∩ D₁)) := by
          intro p hp
          obtain ⟨hb, ha⟩ := Finset.mem_product.mp hp
          obtain ⟨j, hbj, haj⟩ := hD_free p.1 hb p.2 ha
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hbj, hb⟩, Finset.mem_inter.mpr ⟨haj, ha⟩⟩⟩
        have hcard_le : k * k ≤ ∑ j : Fin 4, (O j ∩ D₀).card * (O j ∩ D₁).card := by
          calc k * k = (D₀ ×ˢ D₁).card := by rw [Finset.card_product, hD1_card]
            _ ≤ (Finset.univ.biUnion (fun j : Fin 4 => (O j ∩ D₀) ×ˢ (O j ∩ D₁))).card :=
                Finset.card_le_card hcov_prod
            _ ≤ ∑ j : Fin 4, ((O j ∩ D₀) ×ˢ (O j ∩ D₁)).card := Finset.card_biUnion_le
            _ = ∑ j : Fin 4, (O j ∩ D₀).card * (O j ∩ D₁).card := by simp [Finset.card_product]
        have hpqr : ∀ j : Fin 4, (O j ∩ D₀).card + (O j ∩ D₁).card + (O j ∩ M).card ≤ k := by
          intro j
          have hd01 : Disjoint (O j ∩ D₀) (O j ∩ D₁) :=
            Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1
          have hd01M : Disjoint ((O j ∩ D₀) ∪ (O j ∩ D₁)) (O j ∩ M) :=
            Finset.disjoint_left.mpr fun x h1 h2 => by
              have hm := Finset.mem_inter.mp (Finset.mem_inter.mp h2).2
              rcases Finset.mem_union.mp h1 with h | h
              · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 hm.2
              · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 hm.1
          have hsub : (O j ∩ D₀) ∪ (O j ∩ D₁) ∪ (O j ∩ M) ⊆ O j :=
            Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd01M, Finset.card_union_of_disjoint hd01] at hle
          exact hle.trans (hO_card j)
        have h4pq : ∀ p q r : ℕ, p + q + r ≤ k → 4 * (p * q) ≤ k * k ∧ (k % 2 = 1 ∨ 1 ≤ r → 4 * (p * q) < k * k) := by
          intro p q r hle
          have hsq : 4 * (p * q) ≤ (p + q) * (p + q) := by
            zify; nlinarith [sq_nonneg ((p : ℤ) - (q : ℤ))]
          constructor
          · exact hsq.trans (Nat.mul_le_mul (by omega) (by omega))
          · rintro (hodd | hr)
            · have hne : p ≠ q ∨ p + q < k := by omega
              rcases hne with hne | hlt
              · have hstr : 4 * (p * q) < (p + q) * (p + q) := by
                  have hne_z : (p : ℤ) - (q : ℤ) ≠ 0 := by omega
                  have : 0 < ((p : ℤ) - (q : ℤ)) ^ 2 := sq_pos_of_ne_zero hne_z
                  zify; nlinarith
                exact lt_of_lt_of_le hstr (Nat.mul_le_mul (by omega) (by omega))
              · exact lt_of_le_of_lt hsq (Nat.mul_lt_mul_of_lt_of_le hlt (by omega) (by omega))
            · exact lt_of_le_of_lt hsq (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega))
        have h4sum : 4 * (k * k) ≤ ∑ j : Fin 4, 4 * ((O j ∩ D₀).card * (O j ∩ D₁).card) := by
          rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 4 hcard_le
        by_cases hk_odd : k % 2 = 1
        · have hlt : ∑ j : Fin 4, 4 * ((O j ∩ D₀).card * (O j ∩ D₁).card) < ∑ _j : Fin 4, (k * k) :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ fun j _ =>
              (h4pq _ _ _ (hpqr j)).2 (Or.inl hk_odd)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
          omega
        · have hk_le4 : k ≤ 4 := by omega
          have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨m₀, hm₀⟩ := hM_ne
          obtain ⟨j₀, hj₀⟩ := hM_free m₀ hm₀
          have hr_pos : 1 ≤ (O j₀ ∩ M).card := Finset.card_pos.mpr ⟨m₀, Finset.mem_inter.mpr ⟨hj₀, hm₀⟩⟩
          have hlt : ∑ j : Fin 4, 4 * ((O j ∩ D₀).card * (O j ∩ D₁).card) < ∑ _j : Fin 4, (k * k) :=
            Finset.sum_lt_sum (fun j _ => (h4pq _ _ _ (hpqr j)).1)
              ⟨j₀, Finset.mem_univ j₀, (h4pq _ _ _ (hpqr j₀)).2 (Or.inr hr_pos)⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
          omega
  -- Step 2: Build bijections f0 : Fin 4 ≃ C₀.erase c0 and f1 : Fin 4 ≃ C₁.erase c1 with f0 j ≠ f1 j
  obtain ⟨c0, hc0, c1, hc1, hcross_avail⟩ := hex_pair
  choose colCr hcolCr_mem hcolCr_not0 hcolCr_not1 using hcross_avail
  let T0 := C₀.erase c0
  let T1 := C₁.erase c1
  have hT0_card : T0.card = 4 := by rw [Finset.card_erase_of_mem hc0, hC0_card]
  have hT1_card : T1.card = 4 := by rw [Finset.card_erase_of_mem hc1, hC1_card]
  let S := T0 ∩ T1
  let R0 := T0 \ S
  let R1 := T1 \ S
  have hS_le : S.card ≤ 4 := by rw [← hT0_card]; exact Finset.card_le_card Finset.inter_subset_left
  have hR0_card : R0.card = 4 - S.card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hT0_card]
  have hR1_card : R1.card = 4 - S.card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hT1_card]
  -- Enumerate S, R0, R1 via equivFin
  let eS : S ≃ Fin S.card := S.equivFin
  let eR0 : R0 ≃ Fin (4 - S.card) := R0.equivFin.trans (finCongr hR0_card)
  let eR1 : R1 ≃ Fin (4 - S.card) := R1.equivFin.trans (finCongr hR1_card)
  let g0 : Fin 4 → α := fun j =>
    if h : j.val < S.card then (eS.symm ⟨j.val, h⟩).1
    else (eR0.symm ⟨j.val - S.card, by omega⟩).1
  let g1 : Fin 4 → α := fun j =>
    if h : j.val < S.card then (eS.symm ⟨j.val, h⟩).1
    else (eR1.symm ⟨j.val - S.card, by omega⟩).1
  have hg0_mem : ∀ j : Fin 4, g0 j ∈ T0 := fun j => by
    dsimp [g0]; split_ifs with h
    · exact (Finset.mem_inter.mp (eS.symm ⟨j.val, h⟩).2).1
    · exact (Finset.mem_sdiff.mp (eR0.symm ⟨j.val - S.card, by omega⟩).2).1
  have hg1_mem : ∀ j : Fin 4, g1 j ∈ T1 := fun j => by
    dsimp [g1]; split_ifs with h
    · exact (Finset.mem_inter.mp (eS.symm ⟨j.val, h⟩).2).2
    · exact (Finset.mem_sdiff.mp (eR1.symm ⟨j.val - S.card, by omega⟩).2).1
  have hg0_inj : Function.Injective g0 := by
    intro j₁ j₂ heq
    dsimp [g0] at heq
    split_ifs at heq with h1 h2 h2
    · have hv := congrArg (Fin.val : Fin S.card → ℕ) (eS.symm.injective (Subtype.ext heq))
      exact Fin.ext hv
    · exfalso; exact (Finset.mem_sdiff.mp (eR0.symm _).2).2 (heq ▸ (eS.symm _).2)
    · exfalso; exact (Finset.mem_sdiff.mp (eR0.symm _).2).2 (heq.symm ▸ (eS.symm _).2)
    · have hv := congrArg (Fin.val : Fin (4 - S.card) → ℕ) (eR0.symm.injective (Subtype.ext heq))
      dsimp only at hv; exact Fin.ext (by omega)
  have hg1_inj : Function.Injective g1 := by
    intro j₁ j₂ heq
    dsimp [g1] at heq
    split_ifs at heq with h1 h2 h2
    · have hv := congrArg (Fin.val : Fin S.card → ℕ) (eS.symm.injective (Subtype.ext heq))
      exact Fin.ext hv
    · exfalso; exact (Finset.mem_sdiff.mp (eR1.symm _).2).2 (heq ▸ (eS.symm _).2)
    · exfalso; exact (Finset.mem_sdiff.mp (eR1.symm _).2).2 (heq.symm ▸ (eS.symm _).2)
    · have hv := congrArg (Fin.val : Fin (4 - S.card) → ℕ) (eR1.symm.injective (Subtype.ext heq))
      dsimp only at hv; exact Fin.ext (by omega)
  -- Shift g1 cyclically by 1 so g0 j ≠ f1 j for all j : Fin 4!
  let shift1 : Fin 4 → Fin 4 := fun j => ⟨(j.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
  let f1 : Fin 4 → α := fun j => g1 (shift1 j)
  have hf1_mem : ∀ j : Fin 4, f1 j ∈ T1 := fun j => hg1_mem (shift1 j)
  have hf1_inj : Function.Injective f1 := by
    intro j₁ j₂ h
    have hs := hg1_inj h
    have hv := congrArg Fin.val hs; dsimp [shift1] at hv
    rw [Nat.add_comm j₁.val 1, Nat.add_comm j₂.val 1] at hv
    exact Fin.ext (nat_mod_add_cancel_left j₁.isLt j₂.isLt hv)
  have hcross_ne : ∀ j : Fin 4, g0 j ≠ f1 j := by
    intro j heq
    have hmemS : g0 j ∈ S := Finset.mem_inter.mpr ⟨hg0_mem j, heq ▸ hf1_mem j⟩
    have hj_lt : j.val < S.card := by
      by_contra hge
      have hmemR0 : g0 j ∈ R0 := by dsimp [g0]; simp only [hge, ↓reduceDIte]; exact (eR0.symm _).2
      exact (Finset.mem_sdiff.mp hmemR0).2 hmemS
    have hs_lt : (shift1 j).val < S.card := by
      by_contra hge
      have hmemR1 : f1 j ∈ R1 := by dsimp [f1, g1]; simp only [hge, ↓reduceDIte]; exact (eR1.symm _).2
      exact (Finset.mem_sdiff.mp hmemR1).2 (heq ▸ hmemS)
    dsimp [f1, g0, g1] at heq
    simp only [hj_lt, hs_lt, ↓reduceDIte] at heq
    have hidx := congrArg (Fin.val : Fin S.card → ℕ) (eS.symm.injective (Subtype.ext heq))
    dsimp [shift1] at hidx
    exact nat_succ_mod_ne_self (by omega) j.isLt hidx.symm
  -- Step 3: Build explicit proper L-list total coloring f
  have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by
    have := b.isLt; by_cases h : b.val = 0; · left; exact Fin.ext h
    · right; exact Fin.ext (by omega)
  let vcol : HDeltaVert 4 → α := fun v => match v with
    | .priv b _ => if b = 0 then c0 else c1
    | .term b j => if b = 0 then g0 j else f1 j
  let ecol : HDeltaVert 4 → HDeltaVert 4 → α := fun u v => match u, v with
    | .priv b r, .term _ j =>
      let idx : Fin 4 := ⟨(j.val + r.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
      if b = 0 then g0 idx else f1 idx
    | .term _ j, .priv b r =>
      let idx : Fin 4 := ⟨(j.val + r.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
      if b = 0 then g0 idx else f1 idx
    | .term _ j₁, .term _ j₂ => colCr (min j₁ j₂)
    | _, _ => c0
  have hsym : ∀ u v, ecol u v = ecol v u := fun u v => by
    cases u <;> cases v <;> try rfl
    dsimp [ecol]; rw [min_comm]
  let f : TotalElem (HDeltaStar 4) → α := fun x => match x with
    | Sum.inl v => vcol v
    | Sum.inr e => Sym2.lift ⟨ecol, hsym⟩ e.1
  have hmem_L : ∀ x, f x ∈ L x := by
    intro x; cases x with
    | inl v =>
      cases v with
      | priv b r =>
        rcases hfin2 b with rfl | rfl
        · rw [hB0_priv]; exact hc0
        · rw [hB1_priv]; exact hc1
      | term b j =>
        rcases hfin2 b with rfl | rfl
        · rw [hB0_term]; exact Finset.mem_of_mem_erase (hg0_mem j)
        · rw [hB1_term]; exact Finset.mem_of_mem_erase (hf1_mem j)
    | inr e =>
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ u v =>
        cases u with
        | priv b₁ r₁ =>
          cases v with
          | priv _ _ => exact absurd hes id
          | term b₂ j₂ =>
            dsimp [HDeltaStar] at hes; subst hes
            have heq : (⟨s(.priv b₁ r₁, .term b₁ j₂), rfl⟩ : (HDeltaStar 4).edgeSet) = hDeltaIntEdge b₁ r₁ j₂ := rfl
            rw [heq]
            rcases hfin2 b₁ with rfl | rfl
            · rw [hB0_edge]; exact Finset.mem_of_mem_erase (hg0_mem _)
            · rw [hB1_edge]; exact Finset.mem_of_mem_erase (hf1_mem _)
        | term b₁ j₁ =>
          cases v with
          | priv b₂ r₂ =>
            dsimp [HDeltaStar] at hes; subst hes
            have heq : (⟨s(.term b₁ j₁, .priv b₁ r₂), rfl⟩ : (HDeltaStar 4).edgeSet) = hDeltaIntEdge b₁ r₂ j₁ :=
              Subtype.ext Sym2.eq_swap
            rw [heq]
            rcases hfin2 b₁ with rfl | rfl
            · rw [hB0_edge]; exact Finset.mem_of_mem_erase (hg0_mem _)
            · rw [hB1_edge]; exact Finset.mem_of_mem_erase (hf1_mem _)
          | term b₂ j₂ =>
            rcases hes with ⟨hne, rfl⟩
            have heq : (⟨s(.term b₁ j₁, .term b₂ j₁), ⟨hne, rfl⟩⟩ : (HDeltaStar 4).edgeSet) = hDeltaCrossEdge j₁ := by
              apply Subtype.ext
              rcases hfin2 b₁ with rfl | rfl <;> rcases hfin2 b₂ with rfl | rfl
              · exact absurd rfl hne
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl hne
            rw [heq]; simpa [f, ecol, hDeltaCrossEdge, min_self] using hcolCr_mem j₁
  have hvv : ∀ u v, (HDeltaStar 4).Adj u v → vcol u ≠ vcol v := by
    intro u v hadj
    cases u with
    | priv b₁ _ =>
      cases v with
      | priv _ _ => exact absurd hadj id
      | term b₂ j₂ =>
        dsimp [HDeltaStar] at hadj; subst hadj
        rcases hfin2 b₁ with rfl | rfl
        · intro h; dsimp [vcol] at h; have hm := hg0_mem j₂; rw [← h] at hm; exact Finset.notMem_erase c0 C₀ hm
        · intro h; dsimp [vcol] at h; have hm := hf1_mem j₂; rw [← h] at hm; exact Finset.notMem_erase c1 C₁ hm
    | term b₁ j₁ =>
      cases v with
      | priv b₂ _ =>
        dsimp [HDeltaStar] at hadj; subst hadj
        rcases hfin2 b₁ with rfl | rfl
        · intro h; dsimp [vcol] at h; have hm := hg0_mem j₁; rw [h] at hm; exact Finset.notMem_erase c0 C₀ hm
        · intro h; dsimp [vcol] at h; have hm := hf1_mem j₁; rw [h] at hm; exact Finset.notMem_erase c1 C₁ hm
      | term b₂ j₂ =>
        rcases hadj with ⟨hne, rfl⟩
        rcases hfin2 b₁ with rfl | rfl <;> rcases hfin2 b₂ with rfl | rfl
        · exact absurd rfl hne
        · dsimp [vcol]; exact hcross_ne j₁
        · dsimp [vcol]; exact (hcross_ne j₁).symm
        · exact absurd rfl hne
  have hve : ∀ u v, (HDeltaStar 4).Adj u v → vcol u ≠ ecol u v := by
    intro u v hadj
    cases u with
    | priv b₁ r₁ =>
      cases v with
      | priv _ _ => exact absurd hadj id
      | term b₂ j₂ =>
        dsimp [HDeltaStar] at hadj; subst hadj
        rcases hfin2 b₁ with rfl | rfl
        · intro h; dsimp [vcol, ecol] at h; have hm := hg0_mem ⟨(j₂.val + r₁.val + 1) % 4, Nat.mod_lt _ (by omega)⟩; rw [← h] at hm; exact Finset.notMem_erase c0 C₀ hm
        · intro h; dsimp [vcol, ecol] at h; have hm := hf1_mem ⟨(j₂.val + r₁.val + 1) % 4, Nat.mod_lt _ (by omega)⟩; rw [← h] at hm; exact Finset.notMem_erase c1 C₁ hm
    | term b₁ j₁ =>
      cases v with
      | priv b₂ r₂ =>
        dsimp [HDeltaStar] at hadj; subst hadj
        rcases hfin2 b₁ with rfl | rfl
        · intro h; dsimp [vcol, ecol] at h; have hi := congrArg Fin.val (hg0_inj h); dsimp only at hi
          have h1 : (j₁.val + 0) % 4 = (j₁.val + (r₂.val + 1)) % 4 := by
            rw [add_zero, Nat.mod_eq_of_lt j₁.isLt]; simpa [add_assoc] using hi
          have := nat_mod_add_cancel_left (by omega : 0 < 4) (by have := r₂.isLt; omega : r₂.val + 1 < 4) h1; omega
        · intro h; dsimp [vcol, ecol] at h; have hi := congrArg Fin.val (hf1_inj h); dsimp only at hi
          have h1 : (j₁.val + 0) % 4 = (j₁.val + (r₂.val + 1)) % 4 := by
            rw [add_zero, Nat.mod_eq_of_lt j₁.isLt]; simpa [add_assoc] using hi
          have := nat_mod_add_cancel_left (by omega : 0 < 4) (by have := r₂.isLt; omega : r₂.val + 1 < 4) h1; omega
      | term b₂ j₂ =>
        rcases hadj with ⟨_, rfl⟩
        dsimp [vcol, ecol]; rw [min_self]
        rcases hfin2 b₁ with rfl | rfl
        · exact fun h => hcolCr_not0 j₁ (h ▸ hg0_mem j₁)
        · exact fun h => hcolCr_not1 j₁ (h ▸ hf1_mem j₁)
  have hee : ∀ w u v, (HDeltaStar 4).Adj w u → (HDeltaStar 4).Adj w v → u ≠ v → ecol w u ≠ ecol w v := by
    intro w u v hwu hwv huv h
    cases w with
    | priv b r =>
      cases u with
      | priv _ _ => exact absurd hwu id
      | term b₁ j₁ =>
        cases v with
        | priv _ _ => exact absurd hwv id
        | term b₂ j₂ =>
          dsimp [HDeltaStar] at hwu hwv; subst hwu; subst hwv
          rcases hfin2 b with rfl | rfl
          · dsimp [ecol] at h; have hi := congrArg Fin.val (hg0_inj h); dsimp only at hi
            have h1 : ((r.val + 1) + j₁.val) % 4 = ((r.val + 1) + j₂.val) % 4 := by
              simpa [show r.val + 1 + j₁.val = j₁.val + r.val + 1 by ring,
                     show r.val + 1 + j₂.val = j₂.val + r.val + 1 by ring] using hi
            exact huv (congrArg (HDeltaVert.term 0) (Fin.ext (nat_mod_add_cancel_left j₁.isLt j₂.isLt h1)))
          · dsimp [ecol] at h; have hi := congrArg Fin.val (hf1_inj h); dsimp only at hi
            have h1 : ((r.val + 1) + j₁.val) % 4 = ((r.val + 1) + j₂.val) % 4 := by
              simpa [show r.val + 1 + j₁.val = j₁.val + r.val + 1 by ring,
                     show r.val + 1 + j₂.val = j₂.val + r.val + 1 by ring] using hi
            exact huv (congrArg (HDeltaVert.term 1) (Fin.ext (nat_mod_add_cancel_left j₁.isLt j₂.isLt h1)))
    | term b j =>
      cases u with
      | priv b₁ r₁ =>
        cases v with
        | priv b₂ r₂ =>
          dsimp [HDeltaStar] at hwu hwv; subst hwu; subst hwv
          rcases hfin2 b with rfl | rfl
          · dsimp [ecol] at h; have hi := congrArg Fin.val (hg0_inj h); dsimp only at hi
            have h1 : ((j.val + 1) + r₁.val) % 4 = ((j.val + 1) + r₂.val) % 4 := by
              simpa [show j.val + 1 + r₁.val = j.val + r₁.val + 1 by ring,
                     show j.val + 1 + r₂.val = j.val + r₂.val + 1 by ring] using hi
            exact huv (congrArg (HDeltaVert.priv 0) (Fin.ext (nat_mod_add_cancel_left
              (by have := r₁.isLt; omega) (by have := r₂.isLt; omega) h1)))
          · dsimp [ecol] at h; have hi := congrArg Fin.val (hf1_inj h); dsimp only at hi
            have h1 : ((j.val + 1) + r₁.val) % 4 = ((j.val + 1) + r₂.val) % 4 := by
              simpa [show j.val + 1 + r₁.val = j.val + r₁.val + 1 by ring,
                     show j.val + 1 + r₂.val = j.val + r₂.val + 1 by ring] using hi
            exact huv (congrArg (HDeltaVert.priv 1) (Fin.ext (nat_mod_add_cancel_left
              (by have := r₁.isLt; omega) (by have := r₂.isLt; omega) h1)))
        | term b₂ j₂ =>
          rcases hwv with ⟨_, rfl⟩
          dsimp [HDeltaStar] at hwu; subst hwu
          dsimp [ecol] at h; rw [min_self] at h
          rcases hfin2 b with rfl | rfl
          · exact hcolCr_not0 j (h ▸ hg0_mem _)
          · exact hcolCr_not1 j (h ▸ hf1_mem _)
      | term b₁ j₁ =>
        rcases hwu with ⟨hne1, rfl⟩
        cases v with
        | priv b₂ r₂ =>
          dsimp [HDeltaStar] at hwv; subst hwv
          dsimp [ecol] at h; rw [min_self] at h
          rcases hfin2 b with rfl | rfl
          · exact hcolCr_not0 j (h.symm ▸ hg0_mem _)
          · exact hcolCr_not1 j (h.symm ▸ hf1_mem _)
        | term b₂ j₂ =>
          rcases hwv with ⟨hne2, rfl⟩
          have hb12 : b₁ = b₂ := by
            rcases hfin2 b with rfl | rfl <;> rcases hfin2 b₁ with rfl | rfl <;>
              rcases hfin2 b₂ with rfl | rfl <;> first | rfl | exact absurd rfl hne1 | exact absurd rfl hne2
          exact huv (congrArg (fun x => HDeltaVert.term x j) hb12)
  refine ⟨f, hmem_L, fun x y hadj => ?_⟩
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
        · change vcol u ≠ ecol a b; rw [h, hsym a b]; exact hve b a hes.symm
  | inr e₁ =>
    cases y with
    | inl u =>
      rcases e₁ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hadj with h | h
        · rw [h]; exact (hve a b hes).symm
        · change ecol a b ≠ vcol u; rw [h, hsym a b]; exact (hve b a hes.symm).symm
    | inr e₂ =>
      rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
      induction es₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction es₂ using Sym2.ind with
        | _ a₂ b₂ =>
          obtain ⟨hne, w, hw1, hw2⟩ := hadj
          have hne_s : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
          change ecol a₁ b₁ ≠ ecol a₂ b₂
          rcases Sym2.mem_iff.mp hw1 with h1 | h1 <;> rcases Sym2.mem_iff.mp hw2 with h2 | h2
          · rw [← h1] at hes₁ hne_s ⊢; rw [← h2] at hes₂ hne_s ⊢
            exact hee w b₁ b₂ hes₁ hes₂ (fun h => hne_s (by rw [h]))
          · rw [← h1] at hes₁ hne_s ⊢; rw [← h2] at hes₂ hne_s ⊢
            rw [hsym a₂ w]; exact hee w b₁ a₂ hes₁ hes₂.symm (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · rw [← h1] at hes₁ hne_s ⊢; rw [← h2] at hes₂ hne_s ⊢
            rw [hsym a₁ w]; exact hee w a₁ b₂ hes₁.symm hes₂ (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · rw [← h1] at hes₁ hne_s ⊢; rw [← h2] at hes₂ hne_s ⊢
            rw [hsym a₁ w, hsym a₂ w]; exact hee w a₁ a₂ hes₁.symm hes₂.symm (fun h => hne_s (by rw [h]))

/-- Exact list total chromatic number predicate: `k`-list colorable and not `(k - 1)`-list colorable. -/
def ChiListTotalEq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Prop :=
  HasListTotalColoring G k ∧ ∀ m : ℕ, m < k → ¬ HasListTotalColoring G m

/-- **Paper Theorem `thm:hdelta` (Bipartite Separating Family $H_\Delta^*$)**, 100% pure-kernel:
For every $\Delta \ge 3$:
1. $H_\Delta^*$ has $4\Delta - 2$ vertices, $\Delta(2\Delta - 1)$ edges, is $\Delta$-regular,
   bipartite, has a $4$-cycle, and is Type 1 ($\chi'' = \Delta + 1$);
2. Every proper $(\Delta + 1)$-total coloring has class sizes $(3\Delta - 2, 2\Delta, \dots, 2\Delta)$;
3. $\chi_e''(H_3^*) = 4$, and $\chi_e''(H_\Delta^*) = \Delta + 2$ for every $\Delta \ge 4$;
4. For every $\Delta \ge 5$, $\chi_\ell''(H_\Delta^*) = \Delta + 2$ (via Galvin's theorem + omission sets);
5. For $\Delta = 4$, every $5$-list assignment with one list per block admits a proper list total coloring. -/
theorem paper_hDeltaStar {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    Fintype.card (HDeltaVert Δ) = 4 * Δ - 2 ∧
    (HDeltaStar Δ).edgeFinset.card = Δ * (2 * Δ - 1) ∧
    (HDeltaStar Δ).IsRegularOfDegree Δ ∧
    Nonempty ((HDeltaStar Δ).Coloring (Fin 2)) ∧
    (∃ a b c d : HDeltaVert Δ,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (HDeltaStar Δ).Adj a b ∧ (HDeltaStar Δ).Adj b c ∧
      (HDeltaStar Δ).Adj c d ∧ (HDeltaStar Δ).Adj d a) ∧
    IsType1 (HDeltaStar Δ) ∧
    (∀ ψ : TotalElem (HDeltaStar Δ) → Fin (Δ + 1),
      IsProperTotalColoring (HDeltaStar Δ) (Δ + 1) ψ →
      ∃ cStar : Fin (Δ + 1),
        (colorClass (HDeltaStar Δ) ψ cStar).card = 3 * Δ - 2 ∧
        ∀ γ ≠ cStar, (colorClass (HDeltaStar Δ) ψ γ).card = 2 * Δ) ∧
    (Δ = 3 → ChiEquitableEq (HDeltaStar Δ) 4) ∧
    (4 ≤ Δ → ChiEquitableEq (HDeltaStar Δ) (Δ + 2)) ∧
    (5 ≤ Δ → ChiListTotalEq (HDeltaStar Δ) (Δ + 2)) ∧
    (Δ = 4 → ∀ (α : Type) [DecidableEq α] (L : TotalElem (HDeltaStar 4) → Finset α),
      (∀ x, (L x).card = 5) → ∀ (C₀ C₁ : Finset α),
      (∀ r, L (Sum.inl (.priv 0 r)) = C₀) → (∀ j, L (Sum.inl (.term 0 j)) = C₀) →
      (∀ r j, L (Sum.inr (hDeltaIntEdge 0 r j)) = C₀) →
      (∀ r, L (Sum.inl (.priv 1 r)) = C₁) → (∀ j, L (Sum.inl (.term 1 j)) = C₁) →
      (∀ r j, L (Sum.inr (hDeltaIntEdge 1 r j)) = C₁) →
      ∃ f : TotalElem (HDeltaStar 4) → α, IsProperListTotalColoring (HDeltaStar 4) L f) := by
  have : Nonempty (HDeltaVert Δ) := ⟨.term 0 ⟨0, by omega⟩⟩
  have hreg := hDeltaStar_isRegular hΔ
  have hΔ_max : (HDeltaStar Δ).maxDegree = Δ := hreg.maxDegree_eq
  have heq := hDeltaStar_equitable hΔ
  refine ⟨hDeltaStar_card_verts hΔ, hDeltaStar_card_edges hΔ, hreg,
    ⟨hDeltaStar_bipartite Δ⟩, hDeltaStar_has_four_cycle hΔ, hDeltaStar_isType1 hΔ,
    fun ψ hψ => by
      obtain ⟨c, _, _, h1, h2⟩ := hDeltaStar_forced_profile hΔ hψ; exact ⟨c, h1, h2⟩,
    heq.1, heq.2, fun hΔ5 => ?_,
    fun _ _ _ L hL C₀ C₁ h0p h0t h0e h1p h1t h1e =>
      hDeltaStar_four_one_list_per_block L hL C₀ C₁ h0p h0t h0e h1p h1t h1e⟩
  refine ⟨by have h := bipartite_hasListTotalColoring_add_two (hDeltaStar_bipartite Δ)
             rwa [hΔ_max] at h,
    fun m hm hlist => ?_⟩
  by_cases hmeq : m = Δ + 1
  · subst hmeq; exact hDeltaStar_not_list_colorable hΔ5 hlist
  · -- m ≤ Δ: constant list Finset.univ on Fin m gives a proper m-total coloring, impossible since Δ + 1 ≤ m
    obtain ⟨f, _, hf_prop⟩ := hlist (Fin m) (fun _ => Finset.univ) (fun _ => by simp)
    have hge := maxDegree_add_one_le_of_totalColoring (HDeltaStar Δ) ⟨f, hf_prop⟩
    rw [hΔ_max] at hge; omega

end HDeltaStar

/-! ## Section 3: Proposition `prop:hfour` ($H_4^{(4)}$) -/

section HFour

/-- Vertices of $H_4^{(4)}$: four blocks $B_0, \dots, B_3$ of $K_{3, 4}$. -/
inductive HFourVert where
  | priv (i : Fin 4) (r : Fin 3) : HFourVert
  | term (i : Fin 4) (j : Fin 4) : HFourVert
  deriving DecidableEq

abbrev hFourVertFromSum (x : (Fin 4 × Fin 3) ⊕ (Fin 4 × Fin 4)) : HFourVert :=
  Sum.casesOn x (fun p => .priv p.1 p.2) (fun p => .term p.1 p.2)

abbrev hFourVertToSum (v : HFourVert) : (Fin 4 × Fin 3) ⊕ (Fin 4 × Fin 4) :=
  HFourVert.casesOn v (fun i r => Sum.inl (i, r)) (fun i j => Sum.inr (i, j))

theorem hFourVert_left : Function.LeftInverse hFourVertToSum hFourVertFromSum := by
  rintro (⟨i, r⟩ | ⟨i, j⟩) <;> rfl

theorem hFourVert_right : Function.RightInverse hFourVertToSum hFourVertFromSum := by
  intro v; cases v <;> rfl

instance instFintypeHFourVert : Fintype HFourVert :=
  Fintype.ofEquiv ((Fin 4 × Fin 3) ⊕ (Fin 4 × Fin 4))
    { toFun := hFourVertFromSum
      invFun := hFourVertToSum
      left_inv := hFourVert_left
      right_inv := hFourVert_right }

theorem HFourGraph_symm :
    Std.Symm (fun u v : HFourVert =>
      HFourVert.casesOn u
        (fun i₁ _ => HFourVert.casesOn v (fun _ _ => False) (fun i₂ _ => i₁ = i₂))
        (fun i₁ j₁ => HFourVert.casesOn v
          (fun i₂ _ => i₁ = i₂)
          (fun i₂ j₂ =>
            ((i₂.val = (i₁.val + 1) % 4) ∧ ((j₁.val = 2 ∧ j₂.val = 0) ∨ (j₁.val = 3 ∧ j₂.val = 1))) ∨
            ((i₁.val = (i₂.val + 1) % 4) ∧ ((j₂.val = 2 ∧ j₁.val = 0) ∨ (j₂.val = 3 ∧ j₁.val = 1)))))) :=
  ⟨by intro u v h; cases u <;> cases v <;> simp at h ⊢ <;> tauto⟩

theorem HFourGraph_loopless :
    Std.Irrefl (fun u v : HFourVert =>
      HFourVert.casesOn u
        (fun i₁ _ => HFourVert.casesOn v (fun _ _ => False) (fun i₂ _ => i₁ = i₂))
        (fun i₁ j₁ => HFourVert.casesOn v
          (fun i₂ _ => i₁ = i₂)
          (fun i₂ j₂ =>
            ((i₂.val = (i₁.val + 1) % 4) ∧ ((j₁.val = 2 ∧ j₂.val = 0) ∨ (j₁.val = 3 ∧ j₂.val = 1))) ∨
            ((i₁.val = (i₂.val + 1) % 4) ∧ ((j₂.val = 2 ∧ j₁.val = 0) ∨ (j₂.val = 3 ∧ j₁.val = 1)))))) :=
  ⟨fun u h => by
    cases u with
    | priv _ _ => exact h
    | term i j =>
      rcases h with ⟨hmod, _⟩ | ⟨hmod, _⟩ <;> exact nat_succ_mod_ne_self (by omega) i.isLt hmod.symm⟩

/-- The $4$-regular bipartite graph $H_4^{(4)}$ ($28$ vertices, $56$ edges): four copies of $K_{3,4}$
with cross edges $t_{i,2} t_{i+1,0}$ and $t_{i,3} t_{i+1,1}$ ($i \in \mathbb{Z}_4$). -/
def HFourGraph : SimpleGraph HFourVert where
  Adj u v :=
    HFourVert.casesOn u
      (fun i₁ _ => HFourVert.casesOn v (fun _ _ => False) (fun i₂ _ => i₁ = i₂))
      (fun i₁ j₁ => HFourVert.casesOn v
        (fun i₂ _ => i₁ = i₂)
        (fun i₂ j₂ =>
          ((i₂.val = (i₁.val + 1) % 4) ∧ ((j₁.val = 2 ∧ j₂.val = 0) ∨ (j₁.val = 3 ∧ j₂.val = 1))) ∨
          ((i₁.val = (i₂.val + 1) % 4) ∧ ((j₂.val = 2 ∧ j₁.val = 0) ∨ (j₂.val = 3 ∧ j₁.val = 1)))))
  symm := HFourGraph_symm
  loopless := HFourGraph_loopless

instance instDecidableRelHFourGraph : DecidableRel HFourGraph.Adj :=
  fun u v =>
    HFourVert.casesOn u
      (fun i₁ _ => HFourVert.casesOn v
        (fun _ _ => inferInstanceAs (Decidable False))
        (fun i₂ _ => inferInstanceAs (Decidable (i₁ = i₂))))
      (fun i₁ j₁ => HFourVert.casesOn v
        (fun i₂ _ => inferInstanceAs (Decidable (i₁ = i₂)))
        (fun i₂ j₂ => inferInstanceAs (Decidable
          (((i₂.val = (i₁.val + 1) % 4) ∧ ((j₁.val = 2 ∧ j₂.val = 0) ∨ (j₁.val = 3 ∧ j₂.val = 1))) ∨
           ((i₁.val = (i₂.val + 1) % 4) ∧ ((j₂.val = 2 ∧ j₁.val = 0) ∨ (j₂.val = 3 ∧ j₁.val = 1)))))))

def hFourIntEdge (i : Fin 4) (r : Fin 3) (j : Fin 4) : HFourGraph.edgeSet :=
  ⟨s(.priv i r, .term i j), rfl⟩

def hFourCrossEdge0 (i : Fin 4) : HFourGraph.edgeSet :=
  ⟨s(.term i 2, .term ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ 0), Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

def hFourCrossEdge1 (i : Fin 4) : HFourGraph.edgeSet :=
  ⟨s(.term i 3, .term ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ 1), Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩

theorem hFour_bipartite : Nonempty (HFourGraph.Coloring (Fin 2)) := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => match v with
      | .priv i _ => ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩
      | .term i _ => ⟨(i.val + 1) % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
  intro u v hadj
  cases u with
  | priv i₁ _ =>
    cases v with
    | priv _ _ => exact absurd hadj id
    | term i₂ _ => dsimp [HFourGraph] at hadj; subst hadj; intro h; have := congrArg Fin.val h; dsimp only at this; omega
  | term i₁ _ =>
    cases v with
    | priv i₂ _ => dsimp [HFourGraph] at hadj; subst hadj; intro h; have := congrArg Fin.val h; dsimp only at this; omega
    | term i₂ _ =>
      rcases hadj with ⟨hmod, _⟩ | ⟨hmod, _⟩ <;>
        (intro h; have hv := congrArg Fin.val h; dsimp only at hv; fin_cases i₁ <;> fin_cases i₂ <;> simp at hmod hv)

theorem hFour_isType1 : IsType1 HFourGraph := by
  have : Nonempty HFourVert := ⟨.term 0 0⟩
  have hreg : HFourGraph.IsRegularOfDegree 4 := fun v => by revert v; decide
  rw [IsType1, hreg.maxDegree_eq]
  -- Closed-form 5-total coloring: priv & cross edges -> 0, term i j -> j+1, priv i r ~ term i j -> 1 + (j+r+1)%4
  let vcol : HFourVert → Fin 5 := fun v => match v with
    | .priv _ _ => 0
    | .term _ j => ⟨j.val + 1, by have := j.isLt; omega⟩
  let ecol : HFourVert → HFourVert → Fin 5 := fun u v => match u, v with
    | .priv _ r, .term _ j => ⟨1 + (j.val + r.val + 1) % 4, by have := Nat.mod_lt (j.val + r.val + 1) (by omega : 0 < 4); omega⟩
    | .term _ j, .priv _ r => ⟨1 + (j.val + r.val + 1) % 4, by have := Nat.mod_lt (j.val + r.val + 1) (by omega : 0 < 4); omega⟩
    | _, _ => 0
  have hsym : ∀ u v, ecol u v = ecol v u := fun u v => by cases u <;> cases v <;> rfl
  have hvv : ∀ u v : HFourVert, HFourGraph.Adj u v → vcol u ≠ vcol v := by decide
  have hve : ∀ u v : HFourVert, HFourGraph.Adj u v → vcol u ≠ ecol u v := by decide
  have hee : ∀ w u v : HFourVert, HFourGraph.Adj w u → HFourGraph.Adj w v → u ≠ v → ecol w u ≠ ecol w v := by decide
  refine ⟨fun x => match x with | Sum.inl v => vcol v | Sum.inr e => Sym2.lift ⟨ecol, hsym⟩ e.1, ?_⟩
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
        · change vcol u ≠ ecol a b; rw [h, hsym a b]; exact hve b a hes.symm
  | inr e₁ =>
    cases y with
    | inl u =>
      rcases e₁ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hadj with h | h
        · rw [h]; exact (hve a b hes).symm
        · change ecol a b ≠ vcol u; rw [h, hsym a b]; exact (hve b a hes.symm).symm
    | inr e₂ =>
      rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
      induction es₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction es₂ using Sym2.ind with
        | _ a₂ b₂ =>
          obtain ⟨hne, w, hw1, hw2⟩ := hadj
          have hne_s : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
          change ecol a₁ b₁ ≠ ecol a₂ b₂
          rcases Sym2.mem_iff.mp hw1 with h1 | h1 <;> rcases Sym2.mem_iff.mp hw2 with h2 | h2
          · rw [← h1] at hes₁ hne_s ⊢; rw [← h2] at hes₂ hne_s ⊢
            exact hee w b₁ b₂ hes₁ hes₂ (fun h => hne_s (by rw [h]))
          · rw [← h1] at hes₁ hne_s ⊢; rw [← h2] at hes₂ hne_s ⊢
            rw [hsym a₂ w]; exact hee w b₁ a₂ hes₁ hes₂.symm (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · rw [← h1] at hes₁ hne_s ⊢; rw [← h2] at hes₂ hne_s ⊢
            rw [hsym a₁ w]; exact hee w a₁ b₂ hes₁.symm hes₂ (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · rw [← h1] at hes₁ hne_s ⊢; rw [← h2] at hes₂ hne_s ⊢
            rw [hsym a₁ w, hsym a₂ w]; exact hee w a₁ a₂ hes₁.symm hes₂.symm (fun h => hne_s (by rw [h]))

private def hFourBlockEmb (i : Fin 4) : TotalElem (KBi 3 4) → TotalElem HFourGraph := fun x =>
  match x with
  | Sum.inl (Sum.inl r) => Sum.inl (.priv i r)
  | Sum.inl (Sum.inr j) => Sum.inl (.term i j)
  | Sum.inr e => Sum.inr ⟨Sym2.map (fun v => match v with
      | Sum.inl r => .priv i r | Sum.inr j => .term i j) e.1, by
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ u v => cases u <;> cases v <;> simp [KBi, HFourGraph] at hes ⊢⟩

private def hFourRestrictBlock {α : Type*} (f : TotalElem HFourGraph → α) (i : Fin 4) :
    TotalElem (KBi 3 4) → α := fun x => f (hFourBlockEmb i x)

private def checkHFourPair (a cA b cB forbid : Fin 6) : Bool :=
  (List.finRange 6).any fun x => (x == a || x == cA) && (x == b || x == cB) && (x != forbid)

private def hFourNoValid625 : Bool :=
  (List.finRange 6).all fun c0 =>
  (List.finRange 6).all fun c1 =>
  (List.finRange 6).all fun c2 =>
  (List.finRange 6).all fun c3 =>
    !(c0 != 0 && c1 != 1 && c2 != 2 && c3 != 3 &&
      checkHFourPair 0 c0 1 c1 0 && checkHFourPair 0 c0 1 c1 1 &&
      checkHFourPair 1 c1 2 c2 1 && checkHFourPair 1 c1 2 c2 3 &&
      checkHFourPair 2 c2 3 c3 4 && checkHFourPair 2 c2 3 c3 5 &&
      checkHFourPair 3 c3 0 c0 0 && checkHFourPair 3 c3 0 c0 2)

private theorem hFourNoValid625_true : hFourNoValid625 = true := by decide

/-- **Paper Proposition `prop:hfour`**: $H_4^{(4)}$ has 28 vertices, 56 edges, is 4-regular
and bipartite, is Type 1, and satisfies $\chi_\ell''(H_4^{(4)}) = 6$. -/
theorem paper_hFourFour :
    Fintype.card HFourVert = 28 ∧
    HFourGraph.edgeFinset.card = 56 ∧
    HFourGraph.IsRegularOfDegree 4 ∧
    Nonempty (HFourGraph.Coloring (Fin 2)) ∧
    IsType1 HFourGraph ∧
    ChiListTotalEq HFourGraph 6 := by
  have : Nonempty HFourVert := ⟨.term 0 0⟩
  have hV : Fintype.card HFourVert = 28 := by decide
  have hreg : HFourGraph.IsRegularOfDegree 4 := fun v => by revert v; decide
  have hE : HFourGraph.edgeFinset.card = 56 := by
    have h2m := HFourGraph.sum_degrees_eq_twice_card_edges
    simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, hV] at h2m
    omega
  have hΔ : HFourGraph.maxDegree = 4 := hreg.maxDegree_eq
  refine ⟨hV, hE, hreg, hFour_bipartite, hFour_isType1, ?_, fun m hm hlist => ?_⟩
  · obtain ⟨side⟩ := hFour_bipartite
    have h := bipartite_hasListTotalColoring_add_two side
    rwa [hΔ] at h
  · by_cases hm5 : m = 5
    · subst hm5
      let Ω : Finset (Fin 6) := Finset.univ
      let iCast : Fin 4 → Fin 6 := fun i => ⟨i.val, by omega⟩
      let f0 : Fin 4 → Fin 6 := fun i => match i with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 0
      let f1 : Fin 4 → Fin 6 := fun i => match i with | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 2
      let Lpair : HFourVert → HFourVert → Finset (Fin 6) := fun u v => match u, v with
        | .priv i _, .term _ _ => Ω.erase (iCast i)
        | .term _ _, .priv i _ => Ω.erase (iCast i)
        | .term i₁ j₁, .term i₂ j₂ =>
            if i₂.val = (i₁.val + 1) % 4 then Ω.erase (if j₁.val = 2 then f0 i₁ else f1 i₁)
            else if i₁.val = (i₂.val + 1) % 4 then Ω.erase (if j₂.val = 2 then f0 i₂ else f1 i₂)
            else Ω.erase 0
        | _, _ => Ω.erase 0
      have hLsym : ∀ u v, Lpair u v = Lpair v u := by
        intro u v; cases u with
        | priv _ _ => cases v <;> rfl
        | term i₁ j₁ =>
          cases v with
          | priv _ _ => rfl
          | term i₂ j₂ =>
            dsimp [Lpair]
            fin_cases i₁ <;> fin_cases i₂ <;> simp
      let L : TotalElem HFourGraph → Finset (Fin 6) := fun x => match x with
        | Sum.inl (.priv i _) => Ω.erase (iCast i)
        | Sum.inl (.term i _) => Ω.erase (iCast i)
        | Sum.inr e => Sym2.lift ⟨Lpair, hLsym⟩ e.1
      have hLcard : ∀ x, (L x).card = 5 := by
        intro x
        have hOm : ∀ k : Fin 6, (Ω.erase k).card = 5 := fun k => by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
        cases x with
        | inl v => cases v with
          | priv i _ => exact hOm (iCast i)
          | term i _ => exact hOm (iCast i)
        | inr e =>
          rcases e with ⟨es, hes⟩
          induction es using Sym2.ind with
          | _ u v =>
            cases u with
            | priv i _ => cases v with
              | priv _ _ => exact hOm 0
              | term _ _ => exact hOm (iCast i)
            | term i₁ j₁ => cases v with
              | priv i _ => exact hOm (iCast i)
              | term i₂ j₂ =>
                dsimp [L, Lpair]
                split_ifs <;> apply hOm
      obtain ⟨f, hf_mem, hf_prop⟩ := hlist (Fin 6) L hLcard
      -- For each block i : Fin 4, forcing gives c_i ∈ Ω \ {iCast i} such that every cross edge at B_i has color ∈ {iCast i, c_i}
      have hblock_force : ∀ i : Fin 4, ∃ c : Fin 6, c.val ≠ i.val ∧
          ∀ (j : Fin 4) (e : HFourGraph.edgeSet), HFourVert.term i j ∈ e.1 →
            (∀ r : Fin 3, e ≠ hFourIntEdge i r j) →
            f (Sum.inr e) = iCast i ∨ f (Sum.inr e) = c := by
        intro i
        let Ci := Ω.erase (iCast i)
        have hCi_card : Ci.card = 5 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        let emb : Fin 3 ⊕ Fin 4 → HFourVert := fun v => match v with | Sum.inl r => .priv i r | Sum.inr j => .term i j
        have hemb_inj : Function.Injective emb := fun u v h => by cases u <;> cases v <;> simp [emb] at h ⊢; exact h; exact h
        have hmem_Ci_all : ∀ x : TotalElem (KBi 3 4), hFourRestrictBlock f i x ∈ Ci := by
          intro x; cases x with
          | inl v => cases v with
            | inl r => exact hf_mem (Sum.inl (.priv i r))
            | inr j => exact hf_mem (Sum.inl (.term i j))
          | inr e =>
            rcases e with ⟨es, hes⟩
            induction es using Sym2.ind with
            | _ u v =>
              cases u with
              | inl r => cases v with
                | inl _ => simp [KBi] at hes
                | inr j => exact hf_mem (Sum.inr (hFourIntEdge i r j))
              | inr j => cases v with
                | inr _ => simp [KBi] at hes
                | inl r =>
                  have hsub : (⟨s(.term i j, .priv i r), rfl⟩ : HFourGraph.edgeSet) =
                      hFourIntEdge i r j := Subtype.ext Sym2.eq_swap
                  simp only [hFourRestrictBlock, hFourBlockEmb, sym2_map_mk]
                  rw [hsub]; exact hf_mem (Sum.inr (hFourIntEdge i r j))
        let ψ : TotalElem (KBi 3 4) → {a : Fin 6 // a ∈ Ci} := fun x => ⟨hFourRestrictBlock f i x, hmem_Ci_all x⟩
        have hpb : IsProperTotalColoringIn (KBi 3 4) ψ := by
          intro x y hadj hcol
          apply hf_prop (hFourBlockEmb i x) (hFourBlockEmb i y) _ (congrArg Subtype.val hcol)
          cases x with
          | inl u => cases y with
            | inl v => cases u <;> cases v <;> simp [TotalGraph, totalAdj, KBi, HFourGraph, hFourBlockEmb] at hadj ⊢
            | inr e =>
              rcases e with ⟨es, hes⟩
              induction es using Sym2.ind with
              | _ u₁ u₂ =>
                cases u <;> simp only [TotalGraph, totalAdj, hFourBlockEmb, sym2_map_mk, Sym2.mem_iff] at hadj ⊢ <;>
                (rcases hadj with rfl | rfl <;> [left; right] <;> rfl)
          | inr e₁ => cases y with
            | inl v =>
              rcases e₁ with ⟨es, hes⟩
              induction es using Sym2.ind with
              | _ u₁ u₂ =>
                cases v <;> simp only [TotalGraph, totalAdj, hFourBlockEmb, sym2_map_mk, Sym2.mem_iff] at hadj ⊢ <;>
                (rcases hadj with rfl | rfl <;> [left; right] <;> rfl)
            | inr e₂ =>
              obtain ⟨hne, v, hv1, hv2⟩ := hadj
              rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
              induction es₁ using Sym2.ind with
              | _ a₁ b₁ =>
                induction es₂ using Sym2.ind with
                | _ a₂ b₂ =>
                  refine ⟨fun heq => hne (Subtype.ext ?_), emb v, ?_, ?_⟩
                  · have hv := congrArg Subtype.val heq; dsimp only at hv
                    simp only [sym2_map_mk, Sym2.eq_iff] at hv ⊢
                    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · exact Or.inl ⟨hemb_inj h1, hemb_inj h2⟩
                    · exact Or.inr ⟨hemb_inj h1, hemb_inj h2⟩
                  · simp only [sym2_map_mk, Sym2.mem_iff]
                    rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> [left; right] <;> rfl
                  · simp only [sym2_map_mk, Sym2.mem_iff]
                    rcases Sym2.mem_iff.mp hv2 with rfl | rfl <;> [left; right] <;> rfl
        have hCcard : Fintype.card {a : Fin 6 // a ∈ Ci} = 5 := by rw [Fintype.card_coe, hCi_card]
        obtain ⟨⟨cStar, hcStar_mem⟩, _, _, _, _, _, hcov, _⟩ :=
          k_pred_succ_monochromatic_forcing (by omega : 2 ≤ 4) hCcard hpb
        have hc_ne : cStar.val ≠ i.val := fun h => Finset.ne_of_mem_erase hcStar_mem (Fin.ext h)
        refine ⟨cStar, hc_ne, fun j e hinc hnotint => ?_⟩
        by_contra hneither; push Not at hneither
        obtain ⟨hnei, hnec⟩ := hneither
        have hmem_Ci : f (Sum.inr e) ∈ Ci := Finset.mem_erase.mpr ⟨hnei, Finset.mem_univ _⟩
        have hnet : f (Sum.inr e) ≠ f (Sum.inl (.term i j)) :=
          (hf_prop (Sum.inl (.term i j)) (Sum.inr e) hinc).symm
        obtain ⟨r, hr⟩ := hcov j ⟨f (Sum.inr e), hmem_Ci⟩
          (fun h => hnec (congrArg Subtype.val h)) (fun h => hnet (congrArg Subtype.val h))
        exact hf_prop (Sum.inr (hFourIntEdge i r j)) (Sum.inr e)
          ⟨(hnotint r).symm, ⟨HFourVert.term i j, Sym2.mem_mk_right _ _, hinc⟩⟩ (congrArg Subtype.val hr)
      choose cs hcs_ne hcs_cr using hblock_force
      -- Check the 8 cross-edge conditions via Bool reflection (hFourNoValid625_true)
      have hpair_bool : ∀ (a cA b cB forbid : Fin 6),
          (∃ x : Fin 6, (x = a ∨ x = cA) ∧ (x = b ∨ x = cB) ∧ x ≠ forbid) →
          checkHFourPair a cA b cB forbid = true := by
        intro a cA b cB forbid ⟨x, h1, h2, h3⟩
        unfold checkHFourPair
        rw [List.any_eq_true]
        refine ⟨x, List.mem_finRange x, ?_⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
        exact ⟨⟨h1, h2⟩, h3⟩
      have h8 : ∀ i : Fin 4,
          let ip : Fin 4 := ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
          checkHFourPair (iCast i) (cs i) (iCast ip) (cs ip) (f0 i) = true ∧
          checkHFourPair (iCast i) (cs i) (iCast ip) (cs ip) (f1 i) = true := by
        intro i ip
        have hnotint0 : ∀ (b : Fin 4) (j : Fin 4) (r : Fin 3), hFourCrossEdge0 i ≠ hFourIntEdge b r j := fun b j r h => by
          have hv := congrArg Subtype.val h; dsimp [hFourCrossEdge0, hFourIntEdge] at hv
          rw [Sym2.eq_iff] at hv; rcases hv with ⟨h1, _⟩ | ⟨_, h2⟩; cases h1; cases h2
        have hnotint1 : ∀ (b : Fin 4) (j : Fin 4) (r : Fin 3), hFourCrossEdge1 i ≠ hFourIntEdge b r j := fun b j r h => by
          have hv := congrArg Subtype.val h; dsimp [hFourCrossEdge1, hFourIntEdge] at hv
          rw [Sym2.eq_iff] at hv; rcases hv with ⟨h1, _⟩ | ⟨_, h2⟩; cases h1; cases h2
        have hm0 := hf_mem (Sum.inr (hFourCrossEdge0 i))
        have hm1 := hf_mem (Sum.inr (hFourCrossEdge1 i))
        have hL0 : L (Sum.inr (hFourCrossEdge0 i)) = Ω.erase (f0 i) := by
          dsimp [L, Lpair, hFourCrossEdge0]; simp
        have hL1 : L (Sum.inr (hFourCrossEdge1 i)) = Ω.erase (f1 i) := by
          dsimp [L, Lpair, hFourCrossEdge1]; simp
        rw [hL0] at hm0; rw [hL1] at hm1
        have hc0a := hcs_cr i 2 (hFourCrossEdge0 i) (Sym2.mem_mk_left _ _) (hnotint0 i 2)
        have hc0b := hcs_cr ip 0 (hFourCrossEdge0 i) (Sym2.mem_mk_right _ _) (hnotint0 ip 0)
        have hc1a := hcs_cr i 3 (hFourCrossEdge1 i) (Sym2.mem_mk_left _ _) (hnotint1 i 3)
        have hc1b := hcs_cr ip 1 (hFourCrossEdge1 i) (Sym2.mem_mk_right _ _) (hnotint1 ip 1)
        exact ⟨hpair_bool _ _ _ _ _ ⟨f (Sum.inr (hFourCrossEdge0 i)), hc0a, hc0b, Finset.ne_of_mem_erase hm0⟩,
               hpair_bool _ _ _ _ _ ⟨f (Sum.inr (hFourCrossEdge1 i)), hc1a, hc1b, Finset.ne_of_mem_erase hm1⟩⟩
      have hbad := hFourNoValid625_true
      unfold hFourNoValid625 at hbad
      simp only [List.all_eq_true] at hbad
      have hinst := hbad (cs 0) (List.mem_finRange _) (cs 1) (List.mem_finRange _)
        (cs 2) (List.mem_finRange _) (cs 3) (List.mem_finRange _)
      have hne0 : (cs 0 != (0 : Fin 6)) = true := bne_iff_ne.mpr (fun h => hcs_ne 0 (congrArg Fin.val h))
      have hne1 : (cs 1 != (1 : Fin 6)) = true := bne_iff_ne.mpr (fun h => hcs_ne 1 (congrArg Fin.val h))
      have hne2 : (cs 2 != (2 : Fin 6)) = true := bne_iff_ne.mpr (fun h => hcs_ne 2 (congrArg Fin.val h))
      have hne3 : (cs 3 != (3 : Fin 6)) = true := bne_iff_ne.mpr (fun h => hcs_ne 3 (congrArg Fin.val h))
      have h00 := (h8 0).1; have h01 := (h8 0).2
      have h10 := (h8 1).1; have h11 := (h8 1).2
      have h20 := (h8 2).1; have h21 := (h8 2).2
      have h30 := (h8 3).1; have h31 := (h8 3).2
      change checkHFourPair 0 (cs 0) 1 (cs 1) 0 = true at h00
      change checkHFourPair 0 (cs 0) 1 (cs 1) 1 = true at h01
      change checkHFourPair 1 (cs 1) 2 (cs 2) 1 = true at h10
      change checkHFourPair 1 (cs 1) 2 (cs 2) 3 = true at h11
      change checkHFourPair 2 (cs 2) 3 (cs 3) 4 = true at h20
      change checkHFourPair 2 (cs 2) 3 (cs 3) 5 = true at h21
      change checkHFourPair 3 (cs 3) 0 (cs 0) 0 = true at h30
      change checkHFourPair 3 (cs 3) 0 (cs 0) 2 = true at h31
      simp only [hne0, hne1, hne2, hne3, h00, h01, h10, h11, h20, h21, h30, h31,
        Bool.and_true, Bool.not_true] at hinst
      cases hinst
    · -- m ≤ 4: impossible since maxDegree + 1 = 5
      obtain ⟨f, _, hf_prop⟩ := hlist (Fin m) (fun _ => Finset.univ) (fun _ => by simp)
      have hge := maxDegree_add_one_le_of_totalColoring HFourGraph ⟨f, hf_prop⟩
      rw [hΔ] at hge; omega

end HFour

end VizingTotal
