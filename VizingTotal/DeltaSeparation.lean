/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import VizingTotal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic
import VizingTotal.IndependentSeedBarrier

/-!
# Theorem 2.3: $K_{\Delta-1,\Delta}$ Forcing & All-Degree Regular Family $G_\Delta^*$ (`VizingTotal.DeltaSeparation`)

Formalizes the $K_{\Delta-1,\Delta}$ forcing and regular separating family theorem unconditionally for every
degree $\Delta \ge 3$ (and Lemma (a) for every $\Delta \ge 2$):

- **Theorem 2.3(a) (`k_pred_succ_monochromatic_forcing`)**: In every proper $(\Delta+1)$-total
  coloring $\psi$ of $K_{\Delta-1,\Delta} = (P \sqcup T, E)$ ($\Delta \ge 2$) over an arbitrary
  $(\Delta+1)$-element palette $C$:
  1. $P$ is monochromatic of some color $c^* \in C$,
  2. $\psi|_T : T \to C \setminus \{c^*\}$ is a bijection,
  3. $c^*$ appears on zero edges of $K_{\Delta-1,\Delta}$,
  4. every $t \in T$ is incident to all $\Delta - 1$ colors of $C \setminus \{c^*, \psi(t)\}$ on
     $E(K_{\Delta-1,\Delta})$, and
  5. exact class sizes inside $K_{\Delta-1,\Delta}$ are $|P| = \Delta - 1$ for $c^*$ and
     $1 + (\Delta - 1) = \Delta$ for every $\gamma \ne c^*$.
- **Theorem 2.3(b)–(c) (`GDeltaStar`)**: Constructs the connected $\Delta$-regular triangle-free
  girth-$4$ graph $G_\Delta^*$ on $(\Delta + 1)(2\Delta - 1)$ vertices for every $\Delta \ge 3$
  (recovering Noel's $N_{20} \cong R$ at $\Delta = 3$), proving simultaneously:
  1. **Type 1 & Star-Saturated Fractional (`gDeltaStar_type1`, `gDeltaStar_chi_f_eq`)**:
     $\chi_f''(G_\Delta^*) = \chi''(G_\Delta^*) = \Delta + 1$ via closed-form transpose-deranged
     matrix `matA`.
  2. **Rigid Non-Equitability (`gDeltaStar_forced_profile`, `gDeltaStar_no_equitable_coloring`)**:
     Every proper $(\Delta+1)$-total coloring of $G_\Delta^*$ forces a unique globally constant
     private/cross color $c^*$ of class size $\frac{(\Delta+1)(3\Delta-2)}{2}$ and $\Delta$
     remaining classes of size $\Delta(\Delta+1)$, spread $\frac{(\Delta+1)(\Delta-2)}{2} \ge 2$,
     proving $\chi_e''(G_\Delta^*) \ge \Delta + 2$ (and exact profile $(14, 12, 12, 12)$ on
     $G_3^* = N_{20} \cong R$).
  3. **List-Total Uncolorability (`intersecting_pairs_common_element`,
     `gDeltaStar_not_list_total_colorable`)**: Uses the uniform triangle exclusion
     $|\bigcup_{i=0}^\Delta S_i| \ge \Delta + 1 \ge 4 > 3$ (closing $\Delta \in \{3, 4, 5\}$
     uniformly alongside all $\Delta \ge 6$) to prove $\chi_\ell''(G_\Delta^*) \ge \Delta + 2$
     for every $\Delta \ge 3$.
-/

@[expose] public section

namespace VizingTotal

open Finset

/-! ## Section 1: Theorem 2.3(a) — Monochromatic $(\Delta-1)$-Side Forcing on $K_{\Delta-1,\Delta}$ -/

theorem KBi_symm (a b : ℕ) :
    Symmetric (fun u v : Fin a ⊕ Fin b => (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) := by
  intro u v h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]

theorem KBi_loopless (a b : ℕ) :
    Std.Irrefl (fun u v : Fin a ⊕ Fin b => (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) :=
  ⟨by rintro (p | t) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp at h1 h2⟩

/-- Complete bipartite graph $K_{a, b}$ on `Fin a ⊕ Fin b`. -/
def KBi (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨KBi_symm a b⟩
  loopless := KBi_loopless a b

instance instDecidableRelKBi (a b : ℕ) : DecidableRel (KBi a b).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))

/-- Canonical edge between `Sum.inl p` and `Sum.inr t` in `KBi a b`. -/
def kbiEdge {a b : ℕ} (p : Fin a) (t : Fin b) : (KBi a b).edgeSet :=
  ⟨s(Sum.inl p, Sum.inr t), Or.inl ⟨rfl, rfl⟩⟩

theorem kbiEdge_injective {a b : ℕ} : Function.Injective (fun pt : Fin a × Fin b => kbiEdge pt.1 pt.2) := by
  rintro ⟨p₁, t₁⟩ ⟨p₂, t₂⟩ h
  have hv := congrArg Subtype.val h
  unfold kbiEdge at hv; dsimp only at hv
  rw [Sym2.eq_iff] at hv
  rcases hv with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
  · cases h1

theorem kbiEdge_surjective {a b : ℕ} (e : (KBi a b).edgeSet) :
    ∃ p : Fin a, ∃ t : Fin b, e = kbiEdge p t := by
  rcases e with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ u v =>
    cases u with
    | inl p =>
      cases v with
      | inl _ => simp [KBi] at hes
      | inr t => exact ⟨p, t, rfl⟩
    | inr t =>
      cases v with
      | inr _ => simp [KBi] at hes
      | inl p => exact ⟨p, t, Subtype.ext Sym2.eq_swap⟩

/-- Proper total coloring into an arbitrary color type `C`. -/
def IsProperTotalColoringIn {V C : Type*} (G : SimpleGraph V) (ψ : TotalElem G → C) : Prop :=
  ∀ x y : TotalElem G, (TotalGraph G).Adj x y → ψ x ≠ ψ y

/-- **Theorem 2.3(a)**: Monochromatic $(\Delta-1)$-Side Forcing Lemma on $K_{\Delta-1,\Delta}$
($\Delta \ge 2$) over an arbitrary $(\Delta+1)$-element palette `C`. -/
theorem k_pred_succ_monochromatic_forcing {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {C : Type*} [Fintype C] [DecidableEq C] (hC : Fintype.card C = Δ + 1)
    {ψ : TotalElem (KBi (Δ - 1) Δ) → C} (hψ : IsProperTotalColoringIn (KBi (Δ - 1) Δ) ψ) :
    ∃ cStar : C,
      (∀ p : Fin (Δ - 1), ψ (Sum.inl (Sum.inl p)) = cStar) ∧
      (∀ t : Fin Δ, ψ (Sum.inl (Sum.inr t)) ≠ cStar) ∧
      Function.Injective (fun t : Fin Δ => ψ (Sum.inl (Sum.inr t))) ∧
      (∀ γ : C, γ ≠ cStar → ∃ t : Fin Δ, ψ (Sum.inl (Sum.inr t)) = γ) ∧
      (∀ e : (KBi (Δ - 1) Δ).edgeSet, ψ (Sum.inr e) ≠ cStar) ∧
      (∀ (t : Fin Δ) (γ : C), γ ≠ cStar → γ ≠ ψ (Sum.inl (Sum.inr t)) →
        ∃ p : Fin (Δ - 1), ψ (Sum.inr (kbiEdge p t)) = γ) ∧
      (∀ γ : C, γ ≠ cStar →
        (Finset.univ.filter (fun e : (KBi (Δ - 1) Δ).edgeSet => ψ (Sum.inr e) = γ)).card = Δ - 1) := by
  let CP : Finset C := Finset.univ.image (fun p : Fin (Δ - 1) => ψ (Sum.inl (Sum.inl p)))
  have hCP_pos : 1 ≤ CP.card := by
    refine Finset.one_le_card.mpr ?_
    exact ⟨ψ (Sum.inl (Sum.inl ⟨0, by omega⟩)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  -- No vertex of T receives a color in CP
  have hT_disj : ∀ t : Fin Δ, ψ (Sum.inl (Sum.inr t)) ∉ CP := by
    intro t ht
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp ht
    exact hψ (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inr t)) (Or.inl ⟨rfl, rfl⟩) hp
  -- At every p ∈ P, the star {p} ∪ δ(p) bijects onto C
  have hstar_surj : ∀ (p : Fin (Δ - 1)) (γ : C),
      γ = ψ (Sum.inl (Sum.inl p)) ∨ ∃ t : Fin Δ, ψ (Sum.inr (kbiEdge p t)) = γ := by
    intro p γ
    let fStar : Option (Fin Δ) → C := fun o =>
      match o with
      | none => ψ (Sum.inl (Sum.inl p))
      | some t => ψ (Sum.inr (kbiEdge p t))
    have hinj : Function.Injective fStar := by
      rintro (⟨⟩ | t₁) (⟨⟩ | t₂) h
      · rfl
      · exact absurd h (hψ (Sum.inl (Sum.inl p)) (Sum.inr (kbiEdge p t₂)) (Sym2.mem_mk_left _ _))
      · exact absurd h (hψ (Sum.inr (kbiEdge p t₁)) (Sum.inl (Sum.inl p)) (Sym2.mem_mk_left _ _))
      · by_contra hne
        have hene : kbiEdge p t₁ ≠ kbiEdge p t₂ := fun h' =>
          hne (congrArg some (Prod.mk.inj (kbiEdge_injective h')).2)
        exact hψ (Sum.inr (kbiEdge p t₁)) (Sum.inr (kbiEdge p t₂))
          ⟨hene, Sum.inl p, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ h
    have hcard : Fintype.card (Option (Fin Δ)) = Fintype.card C := by
      rw [Fintype.card_option, Fintype.card_fin, hC]
    have hbij : Function.Bijective fStar :=
      (Fintype.bijective_iff_injective_and_card fStar).mpr ⟨hinj, hcard⟩
    obtain ⟨o, ho⟩ := hbij.2 γ
    cases o with
    | none => left; exact ho.symm
    | some t => right; exact ⟨t, ho⟩
  -- For every γ ∉ CP, edges of color γ form a (Δ-1)-matching saturating P, leaving ≤ 1 vertex in T
  have hT_le_one : ∀ γ : C, γ ∉ CP →
      (Finset.univ.filter (fun t : Fin Δ => ψ (Sum.inl (Sum.inr t)) = γ)).card ≤ 1 := by
    intro γ hγ
    have hex : ∀ p : Fin (Δ - 1), ∃ t : Fin Δ, ψ (Sum.inr (kbiEdge p t)) = γ := by
      intro p
      rcases hstar_surj p γ with hEq | hEx
      · exact absurd (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p)) hγ
      · exact hEx
    classical
    choose mT hmT using hex
    have hmT_inj : Function.Injective mT := by
      intro p₁ p₂ h
      by_contra hne
      have hene : kbiEdge p₁ (mT p₁) ≠ kbiEdge p₂ (mT p₂) := fun h' =>
        hne (Prod.mk.inj (kbiEdge_injective h')).1
      exact hψ (Sum.inr (kbiEdge p₁ (mT p₁))) (Sum.inr (kbiEdge p₂ (mT p₂)))
        ⟨hene, Sum.inr (mT p₁), Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
        ((hmT p₁).trans (hmT p₂).symm)
    have hsub : Finset.univ.filter (fun t : Fin Δ => ψ (Sum.inl (Sum.inr t)) = γ) ⊆
        Finset.univ \ (Finset.univ.image mT) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_sdiff, Finset.mem_image]
      refine ⟨Finset.mem_univ t, ?_⟩
      rintro ⟨p, _, rfl⟩
      exact hψ (Sum.inl (Sum.inr (mT p))) (Sum.inr (kbiEdge p (mT p)))
        (Sym2.mem_mk_right _ _) (ht.2.trans (hmT p).symm)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective _ hmT_inj,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hle
    omega
  -- Sum over γ ∈ C \ CP: Δ = |T| = ∑_{γ ∈ C \ CP} |ψ⁻¹(γ) ∩ T| ≤ |C \ CP| = Δ + 1 - |CP|
  have hsum_T : ∑ γ ∈ (Finset.univ \ CP),
      (Finset.univ.filter (fun t : Fin Δ => ψ (Sum.inl (Sum.inr t)) = γ)).card = Δ := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ t : Fin Δ,
        (∑ γ ∈ Finset.univ \ CP, if ψ (Sum.inl (Sum.inr t)) = γ then 1 else 0) = 1 := by
      intro t
      rw [Finset.sum_eq_single (ψ (Sum.inl (Sum.inr t)))]
      · simp
      · intro γ _ hne; simp [Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hT_disj t⟩) hnot
    rw [Finset.sum_congr rfl (fun t _ => h1 t)]
    simp
  have hsum_le : Δ ≤ (Finset.univ \ CP).card := by
    calc Δ = ∑ γ ∈ Finset.univ \ CP,
          (Finset.univ.filter (fun t : Fin Δ => ψ (Sum.inl (Sum.inr t)) = γ)).card := hsum_T.symm
      _ ≤ ∑ _γ ∈ Finset.univ \ CP, 1 := Finset.sum_le_sum fun γ hγ =>
          hT_le_one γ (Finset.mem_sdiff.mp hγ).2
      _ = (Finset.univ \ CP).card := by simp
  have hsdiff_card : (Finset.univ \ CP).card = Δ + 1 - CP.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hC]
  have hCP_le : CP.card ≤ Δ + 1 := by
    simpa [hC] using Finset.card_le_univ CP
  have hCP_eq_one : CP.card = 1 := by omega
  obtain ⟨cStar, hcStar_eq⟩ := Finset.card_eq_one.mp hCP_eq_one
  have hP_mono : ∀ p : Fin (Δ - 1), ψ (Sum.inl (Sum.inl p)) = cStar := by
    intro p
    have : ψ (Sum.inl (Sum.inl p)) ∈ CP := Finset.mem_image_of_mem _ (Finset.mem_univ p)
    rw [hcStar_eq, Finset.mem_singleton] at this
    exact this
  have hT_ne : ∀ t : Fin Δ, ψ (Sum.inl (Sum.inr t)) ≠ cStar := by
    intro t heq
    have := hT_disj t
    rw [hcStar_eq, Finset.mem_singleton] at this
    exact this heq
  -- Equality forces |ψ⁻¹(γ) ∩ T| = 1 for every γ ≠ cStar!
  have hT_eq_one : ∀ γ : C, γ ≠ cStar →
      (Finset.univ.filter (fun t : Fin Δ => ψ (Sum.inl (Sum.inr t)) = γ)).card = 1 := by
    intro γ hγ
    have hmem : γ ∈ Finset.univ \ CP := by
      rw [Finset.mem_sdiff, hcStar_eq, Finset.mem_singleton]; exact ⟨Finset.mem_univ γ, hγ⟩
    have heq_sum : ∑ x ∈ Finset.univ \ CP,
        (Finset.univ.filter (fun t : Fin Δ => ψ (Sum.inl (Sum.inr t)) = x)).card =
        ∑ _x ∈ Finset.univ \ CP, 1 := by
      rw [hsum_T, Finset.sum_const, smul_eq_mul, mul_one, hsdiff_card, hCP_eq_one]; omega
    have hall := (Finset.sum_eq_sum_iff_of_le (fun x hx =>
      hT_le_one x (Finset.mem_sdiff.mp hx).2)).mp heq_sum
    exact hall γ hmem
  have hT_inj : Function.Injective (fun t : Fin Δ => ψ (Sum.inl (Sum.inr t))) := by
    intro t₁ t₂ h
    have h1 := hT_eq_one (ψ (Sum.inl (Sum.inr t₁))) (hT_ne t₁)
    exact Finset.card_le_one.mp (le_of_eq h1) t₁
      (Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, rfl⟩) t₂
      (Finset.mem_filter.mpr ⟨Finset.mem_univ t₂, h.symm⟩)
  have hT_surj : ∀ γ : C, γ ≠ cStar → ∃ t : Fin Δ, ψ (Sum.inl (Sum.inr t)) = γ := by
    intro γ hγ
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by rw [hT_eq_one γ hγ]; omega)
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩
  have hE_ne : ∀ e : (KBi (Δ - 1) Δ).edgeSet, ψ (Sum.inr e) ≠ cStar := by
    intro e
    obtain ⟨p, t, rfl⟩ := kbiEdge_surjective e
    intro h
    exact hψ (Sum.inl (Sum.inl p)) (Sum.inr (kbiEdge p t)) (Sym2.mem_mk_left _ _)
      ((hP_mono p).trans h.symm)
  have hE_inc : ∀ (t : Fin Δ) (γ : C), γ ≠ cStar → γ ≠ ψ (Sum.inl (Sum.inr t)) →
      ∃ p : Fin (Δ - 1), ψ (Sum.inr (kbiEdge p t)) = γ := by
    intro t γ hγc hγt
    have hγCP : γ ∉ CP := by rw [hcStar_eq, Finset.mem_singleton]; exact hγc
    have hex : ∀ p : Fin (Δ - 1), ∃ t' : Fin Δ, ψ (Sum.inr (kbiEdge p t')) = γ := by
      intro p
      rcases hstar_surj p γ with hEq | hEx
      · exact absurd (hEq.trans (hP_mono p)) hγc
      · exact hEx
    classical
    choose mT hmT using hex
    have hmT_inj : Function.Injective mT := by
      intro p₁ p₂ h
      by_contra hne
      have hene : kbiEdge p₁ (mT p₁) ≠ kbiEdge p₂ (mT p₂) := fun h' =>
        hne (Prod.mk.inj (kbiEdge_injective h')).1
      exact hψ (Sum.inr (kbiEdge p₁ (mT p₁))) (Sum.inr (kbiEdge p₂ (mT p₂)))
        ⟨hene, Sum.inr (mT p₁), Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
        ((hmT p₁).trans (hmT p₂).symm)
    obtain ⟨tγ, htγ⟩ := hT_surj γ hγc
    have htγ_not : tγ ∉ Finset.univ.image mT := by
      intro h
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
      exact hψ (Sum.inl (Sum.inr (mT p))) (Sum.inr (kbiEdge p (mT p)))
        (Sym2.mem_mk_right _ _) ((hp ▸ htγ).trans (hmT p).symm)
    have hsub_eq : Finset.univ.image mT = Finset.univ.erase tγ := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        refine Finset.mem_erase.mpr ⟨fun h => htγ_not (h ▸ hx), Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ tγ), Finset.card_image_of_injective _ hmT_inj,
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have ht_ne_tγ : t ≠ tγ := fun h => hγt (htγ.symm.trans (by rw [h]))
    have ht_mem : t ∈ Finset.univ.image mT := by
      rw [hsub_eq]; exact Finset.mem_erase.mpr ⟨ht_ne_tγ, Finset.mem_univ t⟩
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp ht_mem
    exact ⟨p, hp ▸ hmT p⟩
  have hE_card : ∀ γ : C, γ ≠ cStar →
      (Finset.univ.filter (fun e : (KBi (Δ - 1) Δ).edgeSet => ψ (Sum.inr e) = γ)).card = Δ - 1 := by
    intro γ hγ
    have hex : ∀ p : Fin (Δ - 1), ∃ t : Fin Δ, ψ (Sum.inr (kbiEdge p t)) = γ := by
      intro p
      rcases hstar_surj p γ with hEq | hEx
      · exact absurd (hEq.trans (hP_mono p)) hγ
      · exact hEx
    classical
    choose mT hmT using hex
    have hbij : (Finset.univ.filter (fun e : (KBi (Δ - 1) Δ).edgeSet => ψ (Sum.inr e) = γ)).card =
        (Finset.univ : Finset (Fin (Δ - 1))).card := by
      refine Finset.card_bij (fun e he => (kbiEdge_surjective e).choose) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e₁ he₁ e₂ he₂ hp
        have h1 := (kbiEdge_surjective e₁).choose_spec
        have h2 := (kbiEdge_surjective e₂).choose_spec
        set p₁ := (kbiEdge_surjective e₁).choose
        set p₂ := (kbiEdge_surjective e₂).choose
        obtain ⟨t₁, ht₁⟩ := h1; obtain ⟨t₂, ht₂⟩ := h2
        by_contra hne
        have heq1 : ψ (Sum.inr e₁) = γ := (Finset.mem_filter.mp he₁).2
        have heq2 : ψ (Sum.inr e₂) = γ := (Finset.mem_filter.mp he₂).2
        have hmem1 : Sum.inl p₁ ∈ e₁.1 := by rw [ht₁]; exact Sym2.mem_mk_left _ _
        have hmem2 : Sum.inl p₁ ∈ e₂.1 := by rw [ht₂, hp]; exact Sym2.mem_mk_left _ _
        exact hψ (Sum.inr e₁) (Sum.inr e₂) ⟨hne, Sum.inl p₁, hmem1, hmem2⟩ (heq1.trans heq2.symm)
      · intro p _
        refine ⟨kbiEdge p (mT p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmT p⟩, ?_⟩
        have hsp := (kbiEdge_surjective (kbiEdge p (mT p))).choose_spec
        obtain ⟨t', ht'⟩ := hsp
        exact (Prod.mk.inj (kbiEdge_injective ht')).1.symm
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  exact ⟨cStar, hP_mono, hT_ne, hT_inj, hT_surj, hE_ne, hE_inc, hE_card⟩

/-! ## Section 2: Construction and Structural Properties of $G_\Delta^*$ ($\Delta \ge 3$) -/

/-- Vertex type of $G_\Delta^*$: $\Delta + 1$ copies of $K_{\Delta-1,\Delta}$, each having
`priv i r` ($r \in \mathrm{Fin}(\Delta - 1)$) and `term i j hne` ($j \ne i$). -/
inductive GDeltaVert (Δ : ℕ) : Type
  | priv (i : Fin (Δ + 1)) (r : Fin (Δ - 1))
  | term (i j : Fin (Δ + 1)) (hne : i ≠ j)
  deriving DecidableEq

theorem gDeltaVertEquiv_left (Δ : ℕ) :
    Function.LeftInverse
      (fun x : (Fin (Δ + 1) × Fin (Δ - 1)) ⊕ {p : Fin (Δ + 1) × Fin (Δ + 1) // p.1 ≠ p.2} =>
        Sum.casesOn x (fun p => GDeltaVert.priv p.1 p.2) (fun s => GDeltaVert.term s.1.1 s.1.2 s.2))
      (fun v : GDeltaVert Δ => GDeltaVert.casesOn v (fun i r => Sum.inl (i, r)) (fun i j hne => Sum.inr ⟨(i, j), hne⟩)) := by
  rintro (⟨i, r⟩ | ⟨i, j, hne⟩) <;> rfl

theorem gDeltaVertEquiv_right (Δ : ℕ) :
    Function.RightInverse
      (fun x : (Fin (Δ + 1) × Fin (Δ - 1)) ⊕ {p : Fin (Δ + 1) × Fin (Δ + 1) // p.1 ≠ p.2} =>
        Sum.casesOn x (fun p => GDeltaVert.priv p.1 p.2) (fun s => GDeltaVert.term s.1.1 s.1.2 s.2))
      (fun v : GDeltaVert Δ => GDeltaVert.casesOn v (fun i r => Sum.inl (i, r)) (fun i j hne => Sum.inr ⟨(i, j), hne⟩)) := by
  rintro (⟨i, r⟩ | ⟨⟨i, j⟩, hne⟩) <;> rfl

/-- Explicit equivalence exhibiting `GDeltaVert Δ ≃ (Fin (Δ+1) × Fin (Δ-1)) ⊕ {p : Fin (Δ+1) × Fin (Δ+1) // p.1 ≠ p.2}`. -/
def gDeltaVertEquiv (Δ : ℕ) :
    GDeltaVert Δ ≃ (Fin (Δ + 1) × Fin (Δ - 1)) ⊕ {p : Fin (Δ + 1) × Fin (Δ + 1) // p.1 ≠ p.2} where
  toFun v := GDeltaVert.casesOn v (fun i r => Sum.inl (i, r)) (fun i j hne => Sum.inr ⟨(i, j), hne⟩)
  invFun x := Sum.casesOn x (fun p => .priv p.1 p.2) (fun s => .term s.1.1 s.1.2 s.2)
  left_inv := gDeltaVertEquiv_left Δ
  right_inv := gDeltaVertEquiv_right Δ

instance instFintypeGDeltaVert (Δ : ℕ) : Fintype (GDeltaVert Δ) :=
  Fintype.ofEquiv _ (gDeltaVertEquiv Δ).symm

theorem card_gDeltaVert {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    Fintype.card (GDeltaVert Δ) = (Δ + 1) * (2 * Δ - 1) := by
  rw [Fintype.card_congr (gDeltaVertEquiv Δ), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  have hoff : Fintype.card {p : Fin (Δ + 1) × Fin (Δ + 1) // p.1 ≠ p.2} = (Δ + 1) * Δ := by
    rw [Fintype.card_subtype]
    have hcard : (Finset.univ.filter (fun p : Fin (Δ + 1) × Fin (Δ + 1) => p.1 ≠ p.2)).card =
        (Finset.univ : Finset (Fin (Δ + 1) × Fin (Δ + 1))).card -
        (Finset.univ.filter (fun p : Fin (Δ + 1) × Fin (Δ + 1) => p.1 = p.2)).card := by
      have := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (Δ + 1) × Fin (Δ + 1))))
        (p := fun p => p.1 = p.2)
      have hne_eq : Finset.univ.filter (fun p : Fin (Δ + 1) × Fin (Δ + 1) => ¬ p.1 = p.2) =
          Finset.univ.filter (fun p : Fin (Δ + 1) × Fin (Δ + 1) => p.1 ≠ p.2) := rfl
      rw [hne_eq] at this
      omega
    rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hdiag : (Finset.univ.filter (fun p : Fin (Δ + 1) × Fin (Δ + 1) => p.1 = p.2)).card = Δ + 1 := by
      have hset : Finset.univ.filter (fun p : Fin (Δ + 1) × Fin (Δ + 1) => p.1 = p.2) =
          Finset.univ.image (fun i : Fin (Δ + 1) => (i, i)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [hset, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    rw [hdiag]
    have : (Δ + 1) * (Δ + 1) = (Δ + 1) * Δ + (Δ + 1) := by ring
    omega
  rw [hoff]
  have : Δ - 1 + Δ = 2 * Δ - 1 := by omega
  calc (Δ + 1) * (Δ - 1) + (Δ + 1) * Δ = (Δ + 1) * (Δ - 1 + Δ) := by ring
    _ = (Δ + 1) * (2 * Δ - 1) := by rw [this]

/-- Adjacency of $G_\Delta^*$: internal $K_{\Delta-1,\Delta}$ edges inside each block $B_i$ plus
cross-matching edges $\{v_{i,j}, v_{j,i}\}$ for all $i \ne j$. -/
def gDeltaAdj {Δ : ℕ} (u v : GDeltaVert Δ) : Prop :=
  GDeltaVert.casesOn u
    (fun i _ => GDeltaVert.casesOn v (fun _ _ => False) (fun i' _ _ => i = i'))
    (fun i j _ => GDeltaVert.casesOn v (fun i' _ => i' = i) (fun i' j' _ => i = j' ∧ j = i'))

theorem GDeltaStar_symm (Δ : ℕ) : Symmetric (@gDeltaAdj Δ) := by
  rintro (⟨i, r⟩ | ⟨i, j, h⟩) (⟨i', r'⟩ | ⟨i', j', h'⟩) hadj
  · exact hadj
  · exact hadj
  · exact hadj
  · exact ⟨hadj.2.symm, hadj.1.symm⟩

theorem GDeltaStar_loopless (Δ : ℕ) : Std.Irrefl (@gDeltaAdj Δ) :=
  ⟨by
    rintro (⟨i, r⟩ | ⟨i, j, h⟩) hadj
    · exact hadj
    · exact h hadj.1⟩

/-- The all-degree regular separating family $G_\Delta^*$ ($\Delta \ge 3$). -/
def GDeltaStar (Δ : ℕ) : SimpleGraph (GDeltaVert Δ) where
  Adj := gDeltaAdj
  symm := ⟨GDeltaStar_symm Δ⟩
  loopless := GDeltaStar_loopless Δ

instance instDecidableRelGDeltaStar (Δ : ℕ) : DecidableRel (GDeltaStar Δ).Adj :=
  fun u v =>
    GDeltaVert.casesOn u
      (fun i _ => GDeltaVert.casesOn v
        (fun _ _ => inferInstanceAs (Decidable False))
        (fun i' _ _ => inferInstanceAs (Decidable (i = i'))))
      (fun i j _ => GDeltaVert.casesOn v
        (fun i' _ => inferInstanceAs (Decidable (i' = i)))
        (fun i' j' _ => inferInstanceAs (Decidable (i = j' ∧ j = i'))))

theorem gDeltaStar_isRegularOfDegree {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (GDeltaStar Δ).IsRegularOfDegree Δ := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | priv i r =>
    have hbij : ((GDeltaStar Δ).neighborFinset (.priv i r)).card =
        (Finset.univ.erase i).card := by
      refine Finset.card_bij (fun w hw => match w with
        | .priv _ _ => i
        | .term _ j _ => j) ?_ ?_ ?_
      · intro w hw
        have hadj := ((GDeltaStar Δ).mem_neighborFinset (.priv i r) w).mp hw
        cases w with
        | priv _ _ => exact False.elim hadj
        | term i' j hne =>
          dsimp only [GDeltaStar, gDeltaAdj] at hadj
          exact Finset.mem_erase.mpr ⟨(hadj ▸ hne).symm, Finset.mem_univ j⟩
      · intro w₁ hw₁ w₂ hw₂ h
        have h1 := ((GDeltaStar Δ).mem_neighborFinset (.priv i r) w₁).mp hw₁
        have h2 := ((GDeltaStar Δ).mem_neighborFinset (.priv i r) w₂).mp hw₂
        cases w₁ with
        | priv _ _ => exact False.elim h1
        | term i₁ j₁ _ =>
          cases w₂ with
          | priv _ _ => exact False.elim h2
          | term i₂ j₂ _ =>
            dsimp only [GDeltaStar, gDeltaAdj] at h1 h2
            dsimp only at h
            subst h1; subst h2; subst h; rfl
      · intro j hj
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        exact ⟨.term i j hji, ((GDeltaStar Δ).mem_neighborFinset _ _).mpr rfl, rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  | term i j hne =>
    have hset : (GDeltaStar Δ).neighborFinset (.term i j hne) =
        insert (.term j i hne.symm)
          (Finset.univ.image (fun r : Fin (Δ - 1) => GDeltaVert.priv i r)) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and]
      cases w with
      | priv i' r =>
        simp only [GDeltaStar, gDeltaAdj, reduceCtorEq, false_or, GDeltaVert.priv.injEq]
        exact ⟨fun h => ⟨r, h.symm, rfl⟩, fun ⟨_, h1, _⟩ => h1.symm⟩
      | term i' j' hne' =>
        simp only [GDeltaStar, gDeltaAdj, reduceCtorEq, exists_false, or_false, GDeltaVert.term.injEq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩⟩
    rw [hset, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun r₁ r₂ h => (GDeltaVert.priv.inj h).2),
      Finset.card_univ, Fintype.card_fin]
    omega

theorem gDeltaStar_maxDegree {Δ : ℕ} (hΔ : 3 ≤ Δ) : (GDeltaStar Δ).maxDegree = Δ := by
  have : Nonempty (GDeltaVert Δ) := ⟨.priv ⟨0, by omega⟩ ⟨0, by omega⟩⟩
  exact (gDeltaStar_isRegularOfDegree hΔ).maxDegree_eq

theorem gDeltaStar_triangle_free {Δ : ℕ} :
    ∀ u v w : GDeltaVert Δ, ¬ ((GDeltaStar Δ).Adj u v ∧ (GDeltaStar Δ).Adj v w ∧ (GDeltaStar Δ).Adj u w) := by
  intro u v w ⟨huv, hvw, huw⟩
  cases u with
  | priv i₁ r₁ =>
    cases v with
    | priv _ _ => exact huv
    | term i₂ j₂ h₂ =>
      cases w with
      | priv _ _ => exact huw
      | term i₃ j₃ h₃ =>
        dsimp only [GDeltaStar, gDeltaAdj] at huv hvw huw
        exact h₂ (huv.symm.trans (huw.trans hvw.2.symm))
  | term i₁ j₁ h₁ =>
    cases v with
    | priv i₂ r₂ =>
      cases w with
      | priv _ _ => exact hvw
      | term i₃ j₃ h₃ =>
        dsimp only [GDeltaStar, gDeltaAdj] at huv hvw huw
        exact h₁ (huw.2.trans (hvw.symm.trans huv)).symm
    | term i₂ j₂ h₂ =>
      cases w with
      | priv i₃ r₃ =>
        dsimp only [GDeltaStar, gDeltaAdj] at huv hvw huw
        exact h₁ (huw.symm.trans (hvw.trans huv.2.symm))
      | term i₃ j₃ h₃ =>
        dsimp only [GDeltaStar, gDeltaAdj] at huv hvw huw
        exact h₁ (huw.1.trans (hvw.1.symm.trans huv.2.symm))

theorem gDeltaStar_connected {Δ : ℕ} (hΔ : 3 ≤ Δ) : (GDeltaStar Δ).Connected := by
  have : Nonempty (GDeltaVert Δ) := ⟨.priv ⟨0, by omega⟩ ⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  -- Every vertex reaches `priv 0 0`
  have hreach0 : ∀ x : GDeltaVert Δ, (GDeltaStar Δ).Reachable x (.priv ⟨0, by omega⟩ ⟨0, by omega⟩) := by
    intro x
    have hblock : ∀ (i : Fin (Δ + 1)) (y : GDeltaVert Δ),
        (match y with | .priv i' _ => i' = i | .term i' _ _ => i' = i) →
        (GDeltaStar Δ).Reachable y (.priv i ⟨0, by omega⟩) := by
      intro i y hy
      cases y with
      | term i' j hne =>
        dsimp only at hy; subst i'
        exact SimpleGraph.Adj.reachable (show (GDeltaStar Δ).Adj (.term i j hne) (.priv i ⟨0, by omega⟩) from rfl)
      | priv i' r =>
        dsimp only at hy; subst i'
        let j : Fin (Δ + 1) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hij : i ≠ j := by
          intro h; have hv := congrArg Fin.val h
          by_cases h0 : i.val = 0 <;> simp [j, h0] at hv
        exact (SimpleGraph.Adj.reachable (show (GDeltaStar Δ).Adj (.priv i r) (.term i j hij) from rfl)).trans
          (SimpleGraph.Adj.reachable (show (GDeltaStar Δ).Adj (.term i j hij) (.priv i ⟨0, by omega⟩) from rfl))
    cases x with
    | priv i r =>
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; exact hblock _ _ rfl
      · exact (hblock i (.priv i r) rfl).trans
          ((SimpleGraph.Adj.reachable (show (GDeltaStar Δ).Adj (.priv i ⟨0, by omega⟩) (.term i ⟨0, by omega⟩ hi) from rfl)).trans
          ((SimpleGraph.Adj.reachable (show (GDeltaStar Δ).Adj (.term i ⟨0, by omega⟩ hi) (.term ⟨0, by omega⟩ i (Ne.symm hi)) from ⟨rfl, rfl⟩)).trans
          (SimpleGraph.Adj.reachable (show (GDeltaStar Δ).Adj (.term ⟨0, by omega⟩ i (Ne.symm hi)) (.priv ⟨0, by omega⟩ ⟨0, by omega⟩) from rfl))))
    | term i j hne =>
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; exact hblock _ _ rfl
      · exact (hblock i (.term i j hne) rfl).trans
          ((SimpleGraph.Adj.reachable (show (GDeltaStar Δ).Adj (.priv i ⟨0, by omega⟩) (.term i ⟨0, by omega⟩ hi) from rfl)).trans
          ((SimpleGraph.Adj.reachable (show (GDeltaStar Δ).Adj (.term i ⟨0, by omega⟩ hi) (.term ⟨0, by omega⟩ i (Ne.symm hi)) from ⟨rfl, rfl⟩)).trans
          (SimpleGraph.Adj.reachable (show (GDeltaStar Δ).Adj (.term ⟨0, by omega⟩ i (Ne.symm hi)) (.priv ⟨0, by omega⟩ ⟨0, by omega⟩) from rfl))))
  exact (hreach0 u).trans (hreach0 v).symm

/-! ## Section 3: Theorem 2.3(c.1) — Explicit Closed-Form Type-1 Coloring of $G_\Delta^*$ -/

/-- Cyclic forward shift `t ∈ {1, ..., Δ}` from `i` to `j` in `Fin (Δ + 1)` without modulo. -/
def cycShift (Δ : ℕ) (i j : Fin (Δ + 1)) : ℕ :=
  if i.val < j.val then j.val - i.val else j.val + (Δ + 1) - i.val

/-- Closed-form off-diagonal matrix $A_{i,j} \in \mathrm{Fin}\,\Delta$ ($i \ne j$ in $\mathrm{Fin}(\Delta+1)$)
which is row-bijective and transpose-deranged ($A_{i,j} \ne A_{j,i}$) for every $\Delta \ge 3$. -/
def matA (Δ : ℕ) (hΔ : 3 ≤ Δ) (i j : Fin (Δ + 1)) (hne : i ≠ j) : Fin Δ :=
  let t := cycShift Δ i j
  have ht1 : 1 ≤ t := by
    dsimp [t, cycShift]; have := i.isLt; have := j.isLt
    have hnv : i.val ≠ j.val := fun h => hne (Fin.ext h)
    split_ifs <;> omega
  have htΔ : t ≤ Δ := by
    dsimp [t, cycShift]; have := i.isLt; have := j.isLt
    have hnv : i.val ≠ j.val := fun h => hne (Fin.ext h)
    split_ifs <;> omega
  if Δ % 2 = 0 then
    ⟨t - 1, by omega⟩
  else
    let h := (Δ + 1) / 2
    if t = h then
      if i.val < h then ⟨h - 1, by omega⟩ else ⟨h, by omega⟩
    else if t = h + 1 then
      if i.val < h then ⟨h, by omega⟩ else ⟨h - 1, by omega⟩
    else
      ⟨t - 1, by omega⟩

theorem matA_val {Δ : ℕ} (hΔ : 3 ≤ Δ) (i j : Fin (Δ + 1)) (hne : i ≠ j) :
    (matA Δ hΔ i j hne).val =
      if Δ % 2 = 0 then cycShift Δ i j - 1
      else if cycShift Δ i j = (Δ + 1) / 2 then
        if i.val < (Δ + 1) / 2 then (Δ + 1) / 2 - 1 else (Δ + 1) / 2
      else if cycShift Δ i j = (Δ + 1) / 2 + 1 then
        if i.val < (Δ + 1) / 2 then (Δ + 1) / 2 else (Δ + 1) / 2 - 1
      else cycShift Δ i j - 1 := by
  unfold matA; dsimp only; split_ifs <;> rfl

theorem matA_row_inj {Δ : ℕ} (hΔ : 3 ≤ Δ) (i j₁ j₂ : Fin (Δ + 1))
    (h₁ : i ≠ j₁) (h₂ : i ≠ j₂)
    (heq : matA Δ hΔ i j₁ h₁ = matA Δ hΔ i j₂ h₂) : j₁ = j₂ := by
  have hval := congrArg Fin.val heq
  rw [matA_val, matA_val] at hval
  dsimp only [cycShift] at hval
  have hi := i.isLt; have hj1 := j₁.isLt; have hj2 := j₂.isLt
  have hn1 : i.val ≠ j₁.val := fun h => h₁ (Fin.ext h)
  have hn2 : i.val ≠ j₂.val := fun h => h₂ (Fin.ext h)
  apply Fin.ext
  by_cases heven : Δ % 2 = 0
  · simp only [heven, ↓reduceIte] at hval
    split_ifs at hval <;> omega
  · simp only [heven, ↓reduceIte] at hval
    split_ifs at hval <;> omega

theorem matA_transpose_ne {Δ : ℕ} (hΔ : 3 ≤ Δ) (i j : Fin (Δ + 1)) (hne : i ≠ j) :
    matA Δ hΔ i j hne ≠ matA Δ hΔ j i hne.symm := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [matA_val, matA_val] at hval
  dsimp only [cycShift] at hval
  have hi := i.isLt; have hj := j.isLt
  have hnv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  by_cases heven : Δ % 2 = 0
  · simp only [heven, ↓reduceIte] at hval
    split_ifs at hval <;> omega
  · simp only [heven, ↓reduceIte] at hval
    split_ifs at hval <;> omega

/-- Explicit closed-form $(\Delta+1)$-total coloring of $G_\Delta^*$ for every $\Delta \ge 3$. -/
def gDeltaStarColoring (Δ : ℕ) (hΔ : 3 ≤ Δ) : TotalElem (GDeltaStar Δ) → Fin (Δ + 1)
  | Sum.inl (.priv _ _) => ⟨Δ, by omega⟩
  | Sum.inl (.term i j hne) => ⟨(matA Δ hΔ i j hne).val, by have := (matA Δ hΔ i j hne).isLt; omega⟩
  | Sum.inr e =>
    Sym2.lift ⟨fun u v : GDeltaVert Δ =>
      match u, v with
      | .priv i r, .term i' j hne =>
        if i = i' then ⟨((matA Δ hΔ i' j hne).val + r.val + 1) % Δ, by
          have := Nat.mod_lt ((matA Δ hΔ i' j hne).val + r.val + 1) (by omega : 0 < Δ); omega⟩
        else ⟨Δ, by omega⟩
      | .term i' j hne, .priv i r =>
        if i = i' then ⟨((matA Δ hΔ i' j hne).val + r.val + 1) % Δ, by
          have := Nat.mod_lt ((matA Δ hΔ i' j hne).val + r.val + 1) (by omega : 0 < Δ); omega⟩
        else ⟨Δ, by omega⟩
      | _, _ => ⟨Δ, by omega⟩,
      by rintro (⟨i₁, r₁⟩ | ⟨i₁, j₁, h₁⟩) (⟨i₂, r₂⟩ | ⟨i₂, j₂, h₂⟩) <;> rfl⟩ e.1

theorem gDeltaStarColoring_proper {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    IsProperTotalColoring (GDeltaStar Δ) (Δ + 1) (gDeltaStarColoring Δ hΔ) := by
  intro x y hadj
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      cases u with
      | priv i r =>
        cases v with
        | priv _ _ => exact False.elim hadj
        | term i' j hne =>
          intro h; have hv := congrArg Fin.val h; dsimp [gDeltaStarColoring] at hv
          have := (matA Δ hΔ i' j hne).isLt; omega
      | term i j hne =>
        cases v with
        | priv _ _ =>
          intro h; have hv := congrArg Fin.val h; dsimp [gDeltaStarColoring] at hv
          have := (matA Δ hΔ i j hne).isLt; omega
        | term i' j' hne' =>
          rcases hadj with ⟨rfl, rfl⟩
          intro h; have hv := congrArg Fin.val h; dsimp [gDeltaStarColoring] at hv
          exact matA_transpose_ne hΔ i j hne (Fin.ext hv)
    | inr e =>
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        cases a with
        | priv i₁ r₁ =>
          cases b with
          | priv _ _ => exact False.elim hes
          | term i₂ j₂ h₂ =>
            have hi : i₁ = i₂ := hes; subst hi
            rcases Sym2.mem_iff.mp hadj with rfl | rfl
            · intro h; have hv := congrArg Fin.val h
              simp only [gDeltaStarColoring, Sym2.lift_mk, ↓reduceIte] at hv
              have := Nat.mod_lt ((matA Δ hΔ i₁ j₂ h₂).val + r₁.val + 1) (by omega : 0 < Δ); omega
            · intro h; have hv := congrArg Fin.val h
              simp only [gDeltaStarColoring, Sym2.lift_mk, ↓reduceIte] at hv
              have hmod : ((matA Δ hΔ i₁ j₂ h₂).val + 0) % Δ =
                  ((matA Δ hΔ i₁ j₂ h₂).val + (r₁.val + 1)) % Δ := by
                rw [add_zero, Nat.mod_eq_of_lt (matA Δ hΔ i₁ j₂ h₂).isLt, ← add_assoc]; exact hv
              have hr1 : r₁.val + 1 < Δ := by have := r₁.isLt; omega
              have h0 := nat_mod_add_cancel_left (by omega : 0 < Δ) hr1 hmod
              omega
        | term i₁ j₁ h₁ =>
          cases b with
          | priv i₂ r₂ =>
            have hi : i₂ = i₁ := hes; subst hi
            rcases Sym2.mem_iff.mp hadj with rfl | rfl
            · intro h; have hv := congrArg Fin.val h
              simp only [gDeltaStarColoring, Sym2.lift_mk, ↓reduceIte] at hv
              have hmod : ((matA Δ hΔ i₂ j₁ h₁).val + 0) % Δ =
                  ((matA Δ hΔ i₂ j₁ h₁).val + (r₂.val + 1)) % Δ := by
                rw [add_zero, Nat.mod_eq_of_lt (matA Δ hΔ i₂ j₁ h₁).isLt, ← add_assoc]; exact hv
              have hr2 : r₂.val + 1 < Δ := by have := r₂.isLt; omega
              have h0 := nat_mod_add_cancel_left (by omega : 0 < Δ) hr2 hmod
              omega
            · intro h; have hv := congrArg Fin.val h
              simp only [gDeltaStarColoring, Sym2.lift_mk, ↓reduceIte] at hv
              have := Nat.mod_lt ((matA Δ hΔ i₂ j₁ h₁).val + r₂.val + 1) (by omega : 0 < Δ); omega
          | term i₂ j₂ h₂ =>
            rcases Sym2.mem_iff.mp hadj with rfl | rfl
            · intro h; have hv := congrArg Fin.val h
              simp only [gDeltaStarColoring, Sym2.lift_mk] at hv
              have := (matA Δ hΔ i₁ j₁ h₁).isLt; omega
            · intro h; have hv := congrArg Fin.val h
              simp only [gDeltaStarColoring, Sym2.lift_mk] at hv
              have := (matA Δ hΔ i₂ j₂ h₂).isLt; omega
  | inr e₁ =>
    cases y with
    | inl u =>
      rcases e₁ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        cases a with
        | priv i₁ r₁ =>
          cases b with
          | priv _ _ => exact False.elim hes
          | term i₂ j₂ h₂ =>
            have hi : i₁ = i₂ := hes; subst hi
            rcases Sym2.mem_iff.mp hadj with rfl | rfl
            · intro h; have hv := congrArg Fin.val h
              simp only [gDeltaStarColoring, Sym2.lift_mk, ↓reduceIte] at hv
              have := Nat.mod_lt ((matA Δ hΔ i₁ j₂ h₂).val + r₁.val + 1) (by omega : 0 < Δ); omega
            · intro h; have hv := congrArg Fin.val h
              simp only [gDeltaStarColoring, Sym2.lift_mk, ↓reduceIte] at hv
              have hmod : ((matA Δ hΔ i₁ j₂ h₂).val + 0) % Δ =
                  ((matA Δ hΔ i₁ j₂ h₂).val + (r₁.val + 1)) % Δ := by
                rw [add_zero, Nat.mod_eq_of_lt (matA Δ hΔ i₁ j₂ h₂).isLt, ← add_assoc]; exact hv.symm
              have hr1 : r₁.val + 1 < Δ := by have := r₁.isLt; omega
              have h0 := nat_mod_add_cancel_left (by omega : 0 < Δ) hr1 hmod
              omega
        | term i₁ j₁ h₁ =>
          cases b with
          | priv i₂ r₂ =>
            have hi : i₂ = i₁ := hes; subst hi
            rcases Sym2.mem_iff.mp hadj with rfl | rfl
            · intro h; have hv := congrArg Fin.val h
              simp only [gDeltaStarColoring, Sym2.lift_mk, ↓reduceIte] at hv
              have hmod : ((matA Δ hΔ i₂ j₁ h₁).val + 0) % Δ =
                  ((matA Δ hΔ i₂ j₁ h₁).val + (r₂.val + 1)) % Δ := by
                rw [add_zero, Nat.mod_eq_of_lt (matA Δ hΔ i₂ j₁ h₁).isLt, ← add_assoc]; exact hv.symm
              have hr2 : r₂.val + 1 < Δ := by have := r₂.isLt; omega
              have h0 := nat_mod_add_cancel_left (by omega : 0 < Δ) hr2 hmod
              omega
            · intro h; have hv := congrArg Fin.val h
              simp only [gDeltaStarColoring, Sym2.lift_mk, ↓reduceIte] at hv
              have := Nat.mod_lt ((matA Δ hΔ i₂ j₁ h₁).val + r₂.val + 1) (by omega : 0 < Δ); omega
          | term i₂ j₂ h₂ =>
            rcases Sym2.mem_iff.mp hadj with rfl | rfl
            · intro h; have hv := congrArg Fin.val h
              simp only [gDeltaStarColoring, Sym2.lift_mk] at hv
              have := (matA Δ hΔ i₁ j₁ h₁).isLt; omega
            · intro h; have hv := congrArg Fin.val h
              simp only [gDeltaStarColoring, Sym2.lift_mk] at hv
              have := (matA Δ hΔ i₂ j₂ h₂).isLt; omega
    | inr e₂ =>
      obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
      rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
      induction es₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction es₂ using Sym2.ind with
        | _ a₂ b₂ =>
          -- Helper: normalize any edge to canonical orientation or cross-edge
          intro hcol
          have hv := congrArg Fin.val hcol
          simp only [gDeltaStarColoring, Sym2.lift_mk] at hv
          -- Helper for two internal edges sharing an endpoint
          have hint_eq : ∀ (i : Fin (Δ + 1)) (r₁ r₂ : Fin (Δ - 1)) (j₁ j₂ : Fin (Δ + 1))
              (h₁ : i ≠ j₁) (h₂ : i ≠ j₂),
              (GDeltaVert.priv i r₁ = GDeltaVert.priv i r₂ ∨ GDeltaVert.term i j₁ h₁ = GDeltaVert.term i j₂ h₂) →
              ((matA Δ hΔ i j₁ h₁).val + r₁.val + 1) % Δ = ((matA Δ hΔ i j₂ h₂).val + r₂.val + 1) % Δ →
              r₁ = r₂ ∧ j₁ = j₂ := by
            intro i r₁ r₂ j₁ j₂ h₁ h₂ hsh heq
            rcases hsh with hr | hj
            · have hr' : r₁ = r₂ := (GDeltaVert.priv.inj hr).2
              subst hr'
              have hm : ((r₁.val + 1) + (matA Δ hΔ i j₁ h₁).val) % Δ =
                  ((r₁.val + 1) + (matA Δ hΔ i j₂ h₂).val) % Δ := by
                simpa [add_comm, add_assoc, add_left_comm] using heq
              have hA := Fin.ext (nat_mod_add_cancel_left (matA Δ hΔ i j₁ h₁).isLt (matA Δ hΔ i j₂ h₂).isLt hm)
              exact ⟨rfl, matA_row_inj hΔ i j₁ j₂ h₁ h₂ hA⟩
            · have hj' : j₁ = j₂ := (GDeltaVert.term.inj hj).2
              subst hj'
              have hm : ((matA Δ hΔ i j₁ h₁).val + (r₁.val + 1)) % Δ =
                  ((matA Δ hΔ i j₁ h₁).val + (r₂.val + 1)) % Δ := by
                simpa [add_assoc] using heq
              have hr1 : r₁.val + 1 < Δ := by have := r₁.isLt; omega
              have hr2 : r₂.val + 1 < Δ := by have := r₂.isLt; omega
              have hr' := nat_mod_add_cancel_left hr1 hr2 hm
              exact ⟨Fin.ext (by omega), rfl⟩
          cases a₁ with
          | priv i₁ r₁ =>
            cases b₁ with
            | priv _ _ => exact False.elim hes₁
            | term i₁' j₁ h₁ =>
              have : i₁ = i₁' := hes₁; subst this
              cases a₂ with
              | priv i₂ r₂ =>
                cases b₂ with
                | priv _ _ => exact False.elim hes₂
                | term i₂' j₂ h₂ =>
                  have : i₂ = i₂' := hes₂; subst this
                  simp only [↓reduceIte] at hv
                  rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h
                  · rcases GDeltaVert.priv.inj h with ⟨rfl, rfl⟩
                    have ⟨_, hj⟩ := hint_eq i₁ r₁ r₁ j₁ j₂ h₁ h₂ (Or.inl rfl) hv
                    subst hj; exact hne rfl
                  · cases h
                  · cases h
                  · rcases GDeltaVert.term.inj h with ⟨rfl, rfl⟩
                    have ⟨hr, _⟩ := hint_eq i₁ r₁ r₂ j₁ j₁ h₁ h₂ (Or.inr rfl) hv
                    subst hr; exact hne rfl
              | term i₂' j₂ h₂ =>
                cases b₂ with
                | priv i₂ r₂ =>
                  have : i₂ = i₂' := hes₂; subst this
                  simp only [↓reduceIte] at hv
                  rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h
                  · cases h
                  · rcases GDeltaVert.priv.inj h with ⟨rfl, rfl⟩
                    have ⟨_, hj⟩ := hint_eq i₁ r₁ r₁ j₁ j₂ h₁ h₂ (Or.inl rfl) hv
                    subst hj; exact hne (Subtype.ext Sym2.eq_swap)
                  · rcases GDeltaVert.term.inj h with ⟨rfl, rfl⟩
                    have ⟨hr, _⟩ := hint_eq i₁ r₁ r₂ j₁ j₁ h₁ h₂ (Or.inr rfl) hv
                    subst hr; exact hne (Subtype.ext Sym2.eq_swap)
                  · cases h
                | term _ _ _ =>
                  simp only [↓reduceIte] at hv
                  have := Nat.mod_lt ((matA Δ hΔ i₁ j₁ h₁).val + r₁.val + 1) (by omega : 0 < Δ); omega
          | term i₁' j₁ h₁ =>
            cases b₁ with
            | priv i₁ r₁ =>
              have : i₁ = i₁' := hes₁; subst this
              cases a₂ with
              | priv i₂ r₂ =>
                cases b₂ with
                | priv _ _ => exact False.elim hes₂
                | term i₂' j₂ h₂ =>
                  have : i₂ = i₂' := hes₂; subst this
                  simp only [↓reduceIte] at hv
                  rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h
                  · cases h
                  · rcases GDeltaVert.term.inj h with ⟨rfl, rfl⟩
                    have ⟨hr, _⟩ := hint_eq i₁ r₁ r₂ j₁ j₁ h₁ h₂ (Or.inr rfl) hv
                    subst hr; exact hne (Subtype.ext Sym2.eq_swap)
                  · rcases GDeltaVert.priv.inj h with ⟨rfl, rfl⟩
                    have ⟨_, hj⟩ := hint_eq i₁ r₁ r₁ j₁ j₂ h₁ h₂ (Or.inl rfl) hv
                    subst hj; exact hne (Subtype.ext Sym2.eq_swap)
                  · cases h
              | term i₂' j₂ h₂ =>
                cases b₂ with
                | priv i₂ r₂ =>
                  have : i₂ = i₂' := hes₂; subst this
                  simp only [↓reduceIte] at hv
                  rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h
                  · rcases GDeltaVert.term.inj h with ⟨rfl, rfl⟩
                    have ⟨hr, _⟩ := hint_eq i₁ r₁ r₂ j₁ j₁ h₁ h₂ (Or.inr rfl) hv
                    subst hr; exact hne rfl
                  · cases h
                  · cases h
                  · rcases GDeltaVert.priv.inj h with ⟨rfl, rfl⟩
                    have ⟨_, hj⟩ := hint_eq i₁ r₁ r₁ j₁ j₂ h₁ h₂ (Or.inl rfl) hv
                    subst hj; exact hne rfl
                | term _ _ _ =>
                  simp only [↓reduceIte] at hv
                  have := Nat.mod_lt ((matA Δ hΔ i₁ j₁ h₁).val + r₁.val + 1) (by omega : 0 < Δ); omega
            | term i₁ j₁' h₁' =>
              rcases hes₁ with ⟨rfl, rfl⟩
              cases a₂ with
              | priv i₂ r₂ =>
                cases b₂ with
                | priv _ _ => exact False.elim hes₂
                | term i₂' j₂ h₂ =>
                  have : i₂ = i₂' := hes₂; subst this
                  simp only [↓reduceIte] at hv
                  have := Nat.mod_lt ((matA Δ hΔ i₂ j₂ h₂).val + r₂.val + 1) (by omega : 0 < Δ); omega
              | term i₂' j₂ h₂ =>
                cases b₂ with
                | priv i₂ r₂ =>
                  have : i₂ = i₂' := hes₂; subst this
                  simp only [↓reduceIte] at hv
                  have := Nat.mod_lt ((matA Δ hΔ i₂ j₂ h₂).val + r₂.val + 1) (by omega : 0 < Δ); omega
                | term i₂ j₂' h₂' =>
                  rcases hes₂ with ⟨rfl, rfl⟩
                  rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h
                  · rcases GDeltaVert.term.inj h with ⟨rfl, rfl⟩; exact hne rfl
                  · rcases GDeltaVert.term.inj h with ⟨rfl, rfl⟩; exact hne (Subtype.ext Sym2.eq_swap)
                  · rcases GDeltaVert.term.inj h with ⟨rfl, rfl⟩; exact hne (Subtype.ext Sym2.eq_swap)
                  · rcases GDeltaVert.term.inj h with ⟨rfl, rfl⟩; exact hne rfl

/-- **Theorem 2.3(c.1)**: For every $\Delta \ge 3$, $G_\Delta^*$ is Type 1 with
$\chi_f''(G_\Delta^*) = \chi''(G_\Delta^*) = \Delta + 1$. -/
theorem gDeltaStar_type1 {Δ : ℕ} (hΔ : 3 ≤ Δ) : IsType1 (GDeltaStar Δ) := by
  rw [IsType1, gDeltaStar_maxDegree hΔ]
  exact ⟨gDeltaStarColoring Δ hΔ, gDeltaStarColoring_proper hΔ⟩

theorem gDeltaStar_chi_f_eq {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (∃ P : FractionalTotalColoring (GDeltaStar Δ), P.totalWeight = (Δ : ℚ) + 1) ∧
    (∀ P : FractionalTotalColoring (GDeltaStar Δ), (Δ : ℚ) + 1 ≤ P.totalWeight) := by
  have : Nonempty (GDeltaVert Δ) := ⟨.priv ⟨0, by omega⟩ ⟨0, by omega⟩⟩
  refine ⟨⟨FractionalTotalColoring.ofProperTotalColoring _ (gDeltaStarColoring_proper hΔ), ?_⟩,
          fun P => regular_fractional_ge (GDeltaStar Δ) (gDeltaStar_isRegularOfDegree hΔ) P⟩
  rw [FractionalTotalColoring.totalWeight_ofProperTotalColoring]
  push_cast; rfl

/-! ## Section 4: Theorem 2.3(c.2) — Rigid Non-Equitability of Every $(\Delta+1)$-Total Coloring -/

/-- Embedding of block $B_i \cong K_{\Delta-1,\Delta}$ into $G_\Delta^*$. -/
def blockVertEmb {Δ : ℕ} (i : Fin (Δ + 1)) : Fin (Δ - 1) ⊕ Fin Δ → GDeltaVert Δ
  | Sum.inl r => .priv i r
  | Sum.inr t =>
    let j : Fin (Δ + 1) := if t.val < i.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
    .term i j (by intro h; have hv := congrArg Fin.val h; dsimp [j] at hv; split_ifs at hv <;> dsimp only at hv <;> omega)

theorem blockVertEmb_inj {Δ : ℕ} (i : Fin (Δ + 1)) : Function.Injective (blockVertEmb i) := by
  rintro (r₁ | t₁) (r₂ | t₂) h
  · exact congrArg Sum.inl (GDeltaVert.priv.inj h).2
  · cases h
  · cases h
  · have hj := congrArg Fin.val (GDeltaVert.term.inj h).2
    split_ifs at hj <;> dsimp only at hj <;> exact congrArg Sum.inr (Fin.ext (by omega))

theorem blockVertEmb_adj {Δ : ℕ} (i : Fin (Δ + 1)) (u v : Fin (Δ - 1) ⊕ Fin Δ) :
    (KBi (Δ - 1) Δ).Adj u v → (GDeltaStar Δ).Adj (blockVertEmb i u) (blockVertEmb i v) := by
  cases u <;> cases v <;> intro h <;> simp [KBi] at h
  · rfl
  · rfl

/-- Total-element embedding of block $B_i$ into $T(G_\Delta^*)$. -/
def blockTotalEmb {Δ : ℕ} (i : Fin (Δ + 1)) : TotalElem (KBi (Δ - 1) Δ) → TotalElem (GDeltaStar Δ)
  | Sum.inl u => Sum.inl (blockVertEmb i u)
  | Sum.inr e => Sum.inr ⟨Sym2.map (blockVertEmb i) e.1, by
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ u v => exact blockVertEmb_adj i u v hes⟩

theorem blockTotalEmb_adj {Δ : ℕ} (i : Fin (Δ + 1)) (x y : TotalElem (KBi (Δ - 1) Δ)) :
    (TotalGraph (KBi (Δ - 1) Δ)).Adj x y →
      (TotalGraph (GDeltaStar Δ)).Adj (blockTotalEmb i x) (blockTotalEmb i y) := by
  cases x with
  | inl u =>
    cases y with
    | inl v => exact blockVertEmb_adj i u v
    | inr e => intro h; exact Sym2.mem_map.mpr ⟨u, h, rfl⟩
  | inr e₁ =>
    cases y with
    | inl u => intro h; exact Sym2.mem_map.mpr ⟨u, h, rfl⟩
    | inr e₂ =>
      rintro ⟨hne, v, hv1, hv2⟩
      refine ⟨fun h => hne (Subtype.ext (Sym2.map.injective (blockVertEmb_inj i) (congrArg Subtype.val h))),
              blockVertEmb i v, Sym2.mem_map.mpr ⟨v, hv1, rfl⟩, Sym2.mem_map.mpr ⟨v, hv2, rfl⟩⟩

/-- Every terminal `term i j hne` is in the image of `blockVertEmb i`. -/
theorem exists_term_preimage {Δ : ℕ} (i j : Fin (Δ + 1)) (hne : i ≠ j) :
    ∃ t : Fin Δ, blockVertEmb i (Sum.inr t) = GDeltaVert.term i j hne := by
  have hj := j.isLt; have hnv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  by_cases hlt : j.val < i.val
  · refine ⟨⟨j.val, by omega⟩, ?_⟩
    unfold blockVertEmb; simp [hlt]
  · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    unfold blockVertEmb
    have hnot : ¬ (j.val - 1 < i.val) := by omega
    simp only [hnot, ↓reduceIte, GDeltaVert.term.injEq, true_and]
    apply Fin.ext; dsimp only; omega

/-- Cross-edge $\{v_{i,j}, v_{j,i}\}$ in $G_\Delta^*$. -/
def crossEdge {Δ : ℕ} (i j : Fin (Δ + 1)) (hne : i ≠ j) : (GDeltaStar Δ).edgeSet :=
  ⟨s(.term i j hne, .term j i hne.symm), ⟨rfl, rfl⟩⟩

/-- Equitable $k$-total coloring: proper and all color classes differ in size by at most $1$. -/
def IsEquitableTotalColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (f : TotalElem G → Fin k) : Prop :=
  IsProperTotalColoring G k f ∧
    ∀ c₁ c₂ : Fin k, (colorClass G f c₁).card ≤ (colorClass G f c₂).card + 1

/-- **Theorem 2.3(c.2)**: Every proper $(\Delta+1)$-total coloring of $G_\Delta^*$ ($\Delta \ge 3$)
forces a single global color $c^*$ on all private vertices and all cross-edges, with exact class
sizes $2|\phi^{-1}(c^*)| = (\Delta+1)(3\Delta-2)$ and $|\phi^{-1}(\gamma)| = \Delta(\Delta+1)$
($\forall \gamma \ne c^*$), giving spread $\ge 2$. -/
theorem gDeltaStar_forced_profile {Δ : ℕ} (hΔ : 3 ≤ Δ)
    {φ : TotalElem (GDeltaStar Δ) → Fin (Δ + 1)}
    (hφ : IsProperTotalColoring (GDeltaStar Δ) (Δ + 1) φ) :
    ∃ cStar : Fin (Δ + 1),
      (∀ i r, φ (Sum.inl (.priv i r)) = cStar) ∧
      (∀ i j hne, φ (Sum.inr (crossEdge i j hne)) = cStar) ∧
      2 * (colorClass (GDeltaStar Δ) φ cStar).card = (Δ + 1) * (3 * Δ - 2) ∧
      (∀ γ : Fin (Δ + 1), γ ≠ cStar →
        (colorClass (GDeltaStar Δ) φ γ).card = Δ * (Δ + 1)) ∧
      (∀ γ : Fin (Δ + 1), γ ≠ cStar →
        (colorClass (GDeltaStar Δ) φ γ).card + 2 ≤ (colorClass (GDeltaStar Δ) φ cStar).card) := by
  -- Apply Lemma (a) to each block B_i
  have hblk : ∀ i : Fin (Δ + 1),
      ∃ c_i : Fin (Δ + 1),
        (∀ r : Fin (Δ - 1), φ (Sum.inl (.priv i r)) = c_i) ∧
        (∀ j (hne : i ≠ j), φ (Sum.inl (.term i j hne)) ≠ c_i) ∧
        (∀ (j : Fin (Δ + 1)) (hne : i ≠ j), φ (Sum.inr (crossEdge i j hne)) = c_i) ∧
        (∀ (r : Fin (Δ - 1)) (j : Fin (Δ + 1)) (hne : i ≠ j),
          φ (Sum.inr ⟨s(.priv i r, .term i j hne), rfl⟩) ≠ c_i) ∧
        (∀ γ : Fin (Δ + 1), γ ≠ c_i →
          (Finset.univ.filter (fun p : {j : Fin (Δ + 1) // i ≠ j} =>
            φ (Sum.inl (.term i p.1 p.2)) = γ)).card = 1 ∧
          (Finset.univ.filter (fun p : Fin (Δ - 1) × {j : Fin (Δ + 1) // i ≠ j} =>
            φ (Sum.inr ⟨s(.priv i p.1, .term i p.2.1 p.2.2), rfl⟩) = γ)).card = Δ - 1) := by
    intro i
    have hψ : IsProperTotalColoringIn (KBi (Δ - 1) Δ) (fun x => φ (blockTotalEmb i x)) :=
      fun x y hadj => hφ _ _ (blockTotalEmb_adj i x y hadj)
    obtain ⟨c_i, hP, hTne, hTinj, hTsurj, hEne, hEinc, hEcard⟩ :=
      k_pred_succ_monochromatic_forcing (by omega : 2 ≤ Δ) (Fintype.card_fin (Δ + 1)) hψ
    refine ⟨c_i, hP, ?_, ?_, ?_, ?_⟩
    · intro j hne
      obtain ⟨t, ht⟩ := exists_term_preimage i j hne
      have := hTne t; dsimp [blockTotalEmb] at this; rwa [ht] at this
    · -- Cross-edge at term i j must receive c_i because all other colors appear on term i j or its internal edges!
      intro j hne
      obtain ⟨t, ht⟩ := exists_term_preimage i j hne
      by_contra hne_c
      have hne_v : φ (Sum.inr (crossEdge i j hne)) ≠ φ (Sum.inl (.term i j hne)) :=
        hφ (Sum.inr (crossEdge i j hne)) (Sum.inl (.term i j hne)) (Sym2.mem_mk_left _ _)
      have hne_vt : φ (Sum.inr (crossEdge i j hne)) ≠ φ (blockTotalEmb i (Sum.inl (Sum.inr t))) := by
        dsimp [blockTotalEmb]; rwa [ht]
      obtain ⟨p, hp⟩ := hEinc t (φ (Sum.inr (crossEdge i j hne))) hne_c hne_vt
      have heq_e : blockTotalEmb i (Sum.inr (kbiEdge p t)) =
          Sum.inr ⟨s(.priv i p, .term i j hne), rfl⟩ := by
        unfold blockTotalEmb; dsimp only; congr 1; apply Subtype.ext
        change s(blockVertEmb i (Sum.inl p), blockVertEmb i (Sum.inr t)) = s(.priv i p, .term i j hne)
        rw [ht]; rfl
      rw [heq_e] at hp
      have hne_edges : (⟨s(.priv i p, .term i j hne), rfl⟩ : (GDeltaStar Δ).edgeSet) ≠ crossEdge i j hne := by
        intro h; have hv := congrArg Subtype.val h; unfold crossEdge at hv; dsimp only at hv
        rw [Sym2.eq_iff] at hv; rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      exact hφ (Sum.inr ⟨s(.priv i p, .term i j hne), rfl⟩) (Sum.inr (crossEdge i j hne))
        ⟨hne_edges, .term i j hne, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩ hp
    · intro r j hne
      obtain ⟨t, ht⟩ := exists_term_preimage i j hne
      have h := hEne (kbiEdge r t)
      have heq_e : blockTotalEmb i (Sum.inr (kbiEdge r t)) =
          Sum.inr ⟨s(.priv i r, .term i j hne), rfl⟩ := by
        unfold blockTotalEmb; dsimp only; congr 1; apply Subtype.ext
        change s(blockVertEmb i (Sum.inl r), blockVertEmb i (Sum.inr t)) = s(.priv i r, .term i j hne)
        rw [ht]; rfl
      rwa [heq_e] at h
    · intro γ hγ
      constructor
      · -- Exactly 1 terminal in T_i gets color γ
        obtain ⟨t₀, ht₀⟩ := hTsurj γ hγ
        have hbij : (Finset.univ.filter (fun p : {j : Fin (Δ + 1) // i ≠ j} =>
            φ (Sum.inl (.term i p.1 p.2)) = γ)).card =
            (Finset.univ.filter (fun t : Fin Δ => φ (blockTotalEmb i (Sum.inl (Sum.inr t))) = γ)).card := by
          refine Finset.card_bij (fun p _ => (exists_term_preimage i p.1 p.2).choose) ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp [blockTotalEmb]
            rw [(exists_term_preimage i p.1 p.2).choose_spec]
            exact hp.2
          · intro p₁ _ p₂ _ h
            have h1 := (exists_term_preimage i p₁.1 p₁.2).choose_spec
            have h2 := (exists_term_preimage i p₂.1 p₂.2).choose_spec
            rw [h] at h1
            have := GDeltaVert.term.inj (h1.symm.trans h2)
            exact Subtype.ext this.2
          · intro t ht
            cases hbv : blockVertEmb i (Sum.inr t) with
            | priv _ _ => simp [blockVertEmb] at hbv
            | term i' j hne =>
              have hi' : i' = i := by
                unfold blockVertEmb at hbv; cases hbv; rfl
              subst i'
              refine ⟨⟨j, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · have := (Finset.mem_filter.mp ht).2; dsimp [blockTotalEmb] at this; rwa [hbv] at this
              · exact Sum.inr.inj (blockVertEmb_inj i
                  ((exists_term_preimage i j hne).choose_spec.trans hbv.symm))
        rw [hbij]
        have hsing : Finset.univ.filter (fun t : Fin Δ => φ (blockTotalEmb i (Sum.inl (Sum.inr t))) = γ) = {t₀} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => hTinj (h.trans ht₀.symm), fun h => h ▸ ht₀⟩
        rw [hsing, Finset.card_singleton]
      · -- Exactly Δ - 1 internal edges in B_i get color γ
        refine Eq.trans ?_ (hEcard γ hγ)
        refine Finset.card_bij (fun p _ => kbiEdge p.1 (exists_term_preimage i p.2.1 p.2.2).choose) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter] at hp ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have heq_e : blockTotalEmb i (Sum.inr (kbiEdge p.1 (exists_term_preimage i p.2.1 p.2.2).choose)) =
              Sum.inr ⟨s(.priv i p.1, .term i p.2.1 p.2.2), rfl⟩ := by
            unfold blockTotalEmb; dsimp only; congr 1; apply Subtype.ext
            change s(blockVertEmb i (Sum.inl p.1), blockVertEmb i (Sum.inr _)) = s(.priv i p.1, .term i p.2.1 p.2.2)
            rw [(exists_term_preimage i p.2.1 p.2.2).choose_spec]; rfl
          rw [heq_e]; exact hp.2
        · intro p₁ _ p₂ _ h
          have ⟨h1, h2⟩ := Prod.mk.inj (kbiEdge_injective h)
          have hs1 := (exists_term_preimage i p₁.2.1 p₁.2.2).choose_spec
          have hs2 := (exists_term_preimage i p₂.2.1 p₂.2.2).choose_spec
          have h2' : (exists_term_preimage i p₁.2.1 p₁.2.2).choose =
              (exists_term_preimage i p₂.2.1 p₂.2.2).choose := h2
          rw [h2'] at hs1
          have hj := (GDeltaVert.term.inj (hs1.symm.trans hs2)).2
          exact Prod.ext h1 (Subtype.ext hj)
        · intro e he
          obtain ⟨r, t, rfl⟩ := kbiEdge_surjective e
          cases hbv : blockVertEmb i (Sum.inr t) with
          | priv _ _ => simp [blockVertEmb] at hbv
          | term i' j hne =>
            have hi' : i' = i := by unfold blockVertEmb at hbv; cases hbv; rfl
            subst i'
            have ht_eq : (exists_term_preimage i j hne).choose = t :=
              Sum.inr.inj (blockVertEmb_inj i ((exists_term_preimage i j hne).choose_spec.trans hbv.symm))
            refine ⟨(r, ⟨j, hne⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by rw [ht_eq]⟩
            have := (Finset.mem_filter.mp he).2
            have heq_e : blockTotalEmb i (Sum.inr (kbiEdge r t)) =
                Sum.inr ⟨s(.priv i r, .term i j hne), rfl⟩ := by
              unfold blockTotalEmb; dsimp only; congr 1; apply Subtype.ext
              change s(blockVertEmb i (Sum.inl r), blockVertEmb i (Sum.inr t)) = s(.priv i r, .term i j hne)
              rw [hbv]; rfl
            rwa [heq_e] at this
  classical
  choose cOf hP_of hTne_of hCross_of hIntNe_of hCounts_of using hblk
  -- All c_i are equal because crossEdge i j = crossEdge j i!
  have hc_const : ∀ i j : Fin (Δ + 1), cOf i = cOf j := by
    intro i j
    by_cases h : i = j
    · rw [h]
    · have h1 := hCross_of i j h
      have h2 := hCross_of j i (Ne.symm h)
      have hedge : crossEdge i j h = crossEdge j i (Ne.symm h) := Subtype.ext Sym2.eq_swap
      rw [hedge] at h1
      exact h1.symm.trans h2
  let cStar := cOf ⟨0, by omega⟩
  have hc_eq : ∀ i, cOf i = cStar := fun i => hc_const i ⟨0, by omega⟩
  have hP_all : ∀ i r, φ (Sum.inl (.priv i r)) = cStar := fun i r => (hP_of i r).trans (hc_eq i)
  have hCross_all : ∀ i j hne, φ (Sum.inr (crossEdge i j hne)) = cStar :=
    fun i j hne => (hCross_of i j hne).trans (hc_eq i)
  -- For every γ ≠ cStar, count |colorClass φ γ| = Δ * (Δ + 1)
  have hγ_card : ∀ γ : Fin (Δ + 1), γ ≠ cStar →
      (colorClass (GDeltaStar Δ) φ γ).card = Δ * (Δ + 1) := by
    intro γ hγ
    -- Split colorClass φ γ into vertices (only terminals!) and edges (only internal edges!)
    rw [colorClass, card_eq_indepVerts_add_indepEdges]
    have hV_eq : (indepVerts (GDeltaStar Δ) (Finset.univ.filter (fun x => φ x = γ))).card = Δ + 1 := by
      -- Sum over blocks i : Fin (Δ + 1) of terminals of color γ in block i (= 1 each!)
      have hsum : (indepVerts (GDeltaStar Δ) (Finset.univ.filter (fun x => φ x = γ))).card =
          ∑ i : Fin (Δ + 1), (Finset.univ.filter (fun p : {j : Fin (Δ + 1) // i ≠ j} =>
            φ (Sum.inl (.term i p.1 p.2)) = γ)).card := by
        rw [indepVerts, Finset.card_filter]
        have hrew : (∑ v : GDeltaVert Δ, if Sum.inl v ∈ Finset.univ.filter (fun x => φ x = γ) then 1 else 0) =
            ∑ v : GDeltaVert Δ, if φ (Sum.inl v) = γ then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => by simp
        rw [hrew, ← Fintype.sum_equiv (gDeltaVertEquiv Δ).symm _ _ (fun _ => rfl), Fintype.sum_sum_type]
        have hpriv0 : (∑ p : Fin (Δ + 1) × Fin (Δ - 1),
            if φ (Sum.inl ((gDeltaVertEquiv Δ).symm (Sum.inl p))) = γ then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun p _ => by
            change (if φ (Sum.inl (.priv p.1 p.2)) = γ then 1 else 0) = 0
            rw [hP_all]; simp [Ne.symm hγ]
        rw [hpriv0, zero_add]
        -- Group {p : Fin (Δ+1) × Fin (Δ+1) // p.1 ≠ p.2} by p.1 = i
        let eSig : (Σ i : Fin (Δ + 1), {j : Fin (Δ + 1) // i ≠ j}) ≃
            {p : Fin (Δ + 1) × Fin (Δ + 1) // p.1 ≠ p.2} := {
          toFun := fun ⟨i, ⟨j, hne⟩⟩ => ⟨(i, j), hne⟩
          invFun := fun ⟨(i, j), hne⟩ => ⟨i, ⟨j, hne⟩⟩
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨(_, _), _⟩ => rfl
        }
        rw [← Fintype.sum_equiv eSig _ _ (fun _ => rfl), Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_filter]; rfl
      rw [hsum]
      have h1 : ∀ i : Fin (Δ + 1), (Finset.univ.filter (fun p : {j : Fin (Δ + 1) // i ≠ j} =>
          φ (Sum.inl (.term i p.1 p.2)) = γ)).card = 1 :=
        fun i => (hCounts_of i γ (hc_eq i ▸ hγ)).1
      simp [h1]
    have hE_eq : (indepEdges (GDeltaStar Δ) (Finset.univ.filter (fun x => φ x = γ))).card =
        (Δ + 1) * (Δ - 1) := by
      -- Bijection between internal edges of color γ and Σ i, {(r, j) | φ(priv i r, term i j) = γ}
      have hbij : (indepEdges (GDeltaStar Δ) (Finset.univ.filter (fun x => φ x = γ))).card =
          (Finset.univ.filter (fun q : Σ i : Fin (Δ + 1), Fin (Δ - 1) × {j : Fin (Δ + 1) // i ≠ j} =>
            φ (Sum.inr ⟨s(.priv q.1 q.2.1, .term q.1 q.2.2.1 q.2.2.2), rfl⟩) = γ)).card := by
        refine (Finset.card_bij
          (fun (q : Σ i : Fin (Δ + 1), Fin (Δ - 1) × {j : Fin (Δ + 1) // i ≠ j}) _ =>
            (⟨s(.priv q.1 q.2.1, .term q.1 q.2.2.1 q.2.2.2), rfl⟩ : (GDeltaStar Δ).edgeSet))
          ?_ ?_ ?_).symm
        · intro q hq
          simp only [indepEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact hq
        · intro q₁ _ q₂ _ h
          have hv := congrArg Subtype.val h; dsimp only at hv
          rw [Sym2.eq_iff] at hv
          rcases hv with ⟨h1, h2⟩ | ⟨h1, _⟩
          · rcases GDeltaVert.priv.inj h1 with ⟨hi, hr⟩
            rcases q₁ with ⟨i₁, r₁, ⟨j₁, hne₁⟩⟩; rcases q₂ with ⟨i₂, r₂, ⟨j₂, hne₂⟩⟩
            dsimp only at hi hr h2; subst hi; subst hr
            have hj := (GDeltaVert.term.inj h2).2; subst hj; rfl
          · cases h1
        · intro e he
          simp only [indepEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
          rcases e with ⟨es, hes⟩
          induction es using Sym2.ind with
          | _ u v =>
            cases u with
            | priv i r =>
              cases v with
              | priv _ _ => exact False.elim hes
              | term i' j hne =>
                have : i = i' := hes; subst this
                exact ⟨⟨i, r, ⟨j, hne⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
            | term i' j hne =>
              cases v with
              | priv i r =>
                have : i = i' := hes; subst this
                refine ⟨⟨i, r, ⟨j, hne⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext Sym2.eq_swap⟩
                have heq_e : (⟨s(.priv i r, .term i j hne), rfl⟩ : (GDeltaStar Δ).edgeSet) =
                    ⟨s(.term i j hne, .priv i r), rfl⟩ := Subtype.ext Sym2.eq_swap
                rwa [heq_e]
              | term i₂ j₂ hne₂ =>
                rcases hes with ⟨rfl, rfl⟩
                have hcr := hCross_all i' j hne
                exact absurd (hcr.symm.trans he) (Ne.symm hγ)
      rw [hbij, Finset.card_filter, Fintype.sum_sigma]
      have h1 : ∀ i : Fin (Δ + 1),
          (∑ p : Fin (Δ - 1) × {j : Fin (Δ + 1) // i ≠ j},
            if φ (Sum.inr ⟨s(.priv i p.1, .term i p.2.1 p.2.2), rfl⟩) = γ then 1 else 0) = Δ - 1 := by
        intro i
        rw [← Finset.card_filter]
        exact (hCounts_of i γ (hc_eq i ▸ hγ)).2
      simp [h1]
    rw [hV_eq, hE_eq]
    have : Δ + 1 + (Δ + 1) * (Δ - 1) = (Δ + 1) * (1 + (Δ - 1)) := by ring
    rw [this, show 1 + (Δ - 1) = Δ by omega, mul_comm]
  -- Now deduce 2 * |colorClass φ cStar| = (Δ + 1) * (3 * Δ - 2) from total element sum!
  have hsum_all : ∑ c : Fin (Δ + 1), (colorClass (GDeltaStar Δ) φ c).card =
      Fintype.card (TotalElem (GDeltaStar Δ)) := by
    simp_rw [colorClass, Finset.card_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ x : TotalElem (GDeltaStar Δ), (∑ c : Fin (Δ + 1), if φ x = c then 1 else 0) = 1 := by
      intro x
      rw [Finset.sum_eq_single (φ x)] <;> simp [eq_comm]
    simp [h1]
  have hcard_tot : 2 * Fintype.card (TotalElem (GDeltaStar Δ)) =
      (Δ + 1) * (2 * Δ - 1) * (Δ + 2) := by
    rw [card_totalElem, card_gDeltaVert (by omega)]
    have h2m : 2 * (GDeltaStar Δ).edgeFinset.card = (Δ + 1) * (2 * Δ - 1) * Δ := by
      have hV := card_gDeltaVert (by omega : 1 ≤ Δ)
      rw [← (GDeltaStar Δ).sum_degrees_eq_twice_card_edges]
      simp only [(gDeltaStar_isRegularOfDegree hΔ).degree_eq, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, hV]
    have hmul : (Δ + 1) * (2 * Δ - 1) * (Δ + 2) =
        2 * ((Δ + 1) * (2 * Δ - 1)) + (Δ + 1) * (2 * Δ - 1) * Δ := by ring
    omega
  have hrest_sum : ∑ c ∈ Finset.univ.erase cStar, (colorClass (GDeltaStar Δ) φ c).card =
      Δ * (Δ * (Δ + 1)) := by
    have hcongr : ∑ c ∈ Finset.univ.erase cStar, (colorClass (GDeltaStar Δ) φ c).card =
        ∑ _c ∈ Finset.univ.erase cStar, Δ * (Δ + 1) :=
      Finset.sum_congr rfl fun c hc => hγ_card c (Finset.mem_erase.mp hc).1
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ cStar),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp
  have hadd_cStar := Finset.add_sum_erase Finset.univ
    (fun c => (colorClass (GDeltaStar Δ) φ c).card) (Finset.mem_univ cStar)
  rw [hsum_all, hrest_sum] at hadd_cStar
  have hcStar_2 : 2 * (colorClass (GDeltaStar Δ) φ cStar).card = (Δ + 1) * (3 * Δ - 2) := by
    have hsub1 : (Δ + 1) * (2 * Δ - 1) * (Δ + 2) =
        (Δ + 1) * (3 * Δ - 2) + 2 * (Δ * (Δ * (Δ + 1))) := by
      zify [show 1 ≤ 2 * Δ by omega, show 2 ≤ 3 * Δ by omega]
      ring
    omega
  refine ⟨cStar, hP_all, hCross_all, hcStar_2, hγ_card, ?_⟩
  intro γ hγ
  rw [hγ_card γ hγ]
  have hspread : (Δ + 1) * (3 * Δ - 2) = 2 * (Δ * (Δ + 1)) + (Δ + 1) * (Δ - 2) := by
    zify [show 2 ≤ 3 * Δ by omega, show 2 ≤ Δ by omega]
    ring
  have hge4 : 4 ≤ (Δ + 1) * (Δ - 2) := by
    have h1 : 1 ≤ Δ - 2 := by omega
    have h2 : 4 ≤ Δ + 1 := by omega
    nlinarith
  omega

/-- **Theorem 2.3(c.2) Non-Equitability**: For every $\Delta \ge 3$, $G_\Delta^*$ admits NO
equitable $(\Delta+1)$-total coloring ($\chi_e''(G_\Delta^*) \ge \Delta + 2$). -/
theorem gDeltaStar_no_equitable_coloring {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ¬ ∃ φ : TotalElem (GDeltaStar Δ) → Fin (Δ + 1),
      IsEquitableTotalColoring (GDeltaStar Δ) (Δ + 1) φ := by
  rintro ⟨φ, hφ, heq⟩
  obtain ⟨cStar, _, _, _, _, hspread⟩ := gDeltaStar_forced_profile hΔ hφ
  let γ : Fin (Δ + 1) := if cStar.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : γ ≠ cStar := by
    intro h; have hv := congrArg Fin.val h
    by_cases h0 : cStar.val = 0
    · simp [γ, h0] at hv
    · simp [γ, h0] at hv; exact h0 hv.symm
  have h1 := hspread γ hne
  have h2 := heq cStar γ
  omega

/-- Concrete $\Delta = 3$ corollary (`Theorem 2.3(b)`): $G_3^* = N_{20} \cong R$ has 20 vertices,
30 edges, and every 4-total coloring has forced class sizes `14` and `12, 12, 12`. -/
theorem gDeltaStar_three_profile :
    Fintype.card (GDeltaVert 3) = 20 ∧
    (GDeltaStar 3).edgeFinset.card = 30 ∧
    ∀ {φ : TotalElem (GDeltaStar 3) → Fin 4}, IsProperTotalColoring (GDeltaStar 3) 4 φ →
      ∃ cStar : Fin 4, (colorClass (GDeltaStar 3) φ cStar).card = 14 ∧
        ∀ γ ≠ cStar, (colorClass (GDeltaStar 3) φ γ).card = 12 := by
  have hV : Fintype.card (GDeltaVert 3) = 20 := card_gDeltaVert (by omega)
  have h2m : 2 * (GDeltaStar 3).edgeFinset.card = 20 * 3 := by
    rw [← (GDeltaStar 3).sum_degrees_eq_twice_card_edges]
    simp [(gDeltaStar_isRegularOfDegree (by omega : 3 ≤ 3)).degree_eq, hV]
  refine ⟨hV, by omega, fun {φ} hφ => ?_⟩
  obtain ⟨cStar, _, _, h14, h12, _⟩ := gDeltaStar_forced_profile (by omega : 3 ≤ 3) hφ
  exact ⟨cStar, by omega, fun γ hγ => h12 γ hγ⟩

/-! ## Section 5: Theorem 2.3(c.3) — Uniform $(\Delta+1)$-List-Total Uncolorability of $G_\Delta^*$ -/

/-- Proper list-total coloring of `G` with color lists `L : TotalElem G → Finset C`. -/
def IsProperListTotalColoring {V C : Type*} (G : SimpleGraph V)
    (L : TotalElem G → Finset C) (f : TotalElem G → C) : Prop :=
  (∀ x, f x ∈ L x) ∧ ∀ x y : TotalElem G, (TotalGraph G).Adj x y → f x ≠ f y

/-- `G` is $k$-list-total colorable iff every $k$-uniform list assignment admits a proper list-total coloring. -/
def HasListTotalColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (C : Type) [Fintype C] [DecidableEq C] (L : TotalElem G → Finset C),
    (∀ x, (L x).card = k) → ∃ f : TotalElem G → C, IsProperListTotalColoring G L f

/-- Uniform Erdős–Ko–Rado / Triangle Exclusion Lemma (`m1-report.md` Theorem 2.3(c.3)):
If $S_0, \dots, S_\Delta$ ($\Delta \ge 3$) are pairwise intersecting $2$-element subsets of
$\mathrm{Fin}(\Delta + 2)$ with $i \in S_i$ for every $i \in \mathrm{Fin}(\Delta + 1)$, then
there MUST exist a common element $\omega^* \in \bigcap_{i=0}^\Delta S_i$ (because any
triangle-type pairwise intersecting family has $|\bigcup_i S_i| \le 3 < 4 \le \Delta + 1$). -/
theorem intersecting_pairs_common_element {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (S : Fin (Δ + 1) → Finset (Fin (Δ + 2)))
    (hcard : ∀ i, (S i).card = 2)
    (hmem : ∀ i : Fin (Δ + 1), i.castSucc ∈ S i)
    (hinter : ∀ i j, (S i ∩ S j).Nonempty) :
    ∃ ω : Fin (Δ + 2), ∀ i : Fin (Δ + 1), ω ∈ S i := by
  by_contra hnone
  push Not at hnone
  obtain ⟨x, y, hxy, hS0⟩ := Finset.card_eq_two.mp (hcard ⟨0, by omega⟩)
  obtain ⟨a, ha_notx⟩ := hnone x
  have hy_a : y ∈ S a := by
    obtain ⟨u, hu⟩ := hinter ⟨0, by omega⟩ a
    rw [Finset.mem_inter, hS0, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu.1 with rfl | rfl
    · exact absurd hu.2 ha_notx
    · exact hu.2
  obtain ⟨z, hzy, hSa⟩ : ∃ z : Fin (Δ + 2), z ≠ y ∧ S a = {y, z} := by
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp (hcard a)
    have : y ∈ ({u, v} : Finset (Fin (Δ + 2))) := huv_eq ▸ hy_a
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with hyu | hyv
    · exact ⟨v, fun h => huv (hyu.symm.trans h.symm), hyu ▸ huv_eq⟩
    · exact ⟨u, fun h => huv (h.trans hyv), hyv ▸ huv_eq.trans (Finset.pair_comm u v)⟩
  have hzx : z ≠ x := fun h => ha_notx (hSa ▸ h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
  obtain ⟨b, hb_noty⟩ := hnone y
  have hx_b : x ∈ S b := by
    obtain ⟨u, hu⟩ := hinter ⟨0, by omega⟩ b
    rw [Finset.mem_inter, hS0, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu.1 with rfl | rfl
    · exact hu.2
    · exact absurd hu.2 hb_noty
  have hz_b : z ∈ S b := by
    obtain ⟨u, hu⟩ := hinter a b
    rw [Finset.mem_inter, hSa, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu.1 with rfl | rfl
    · exact absurd hu.2 hb_noty
    · exact hu.2
  have hSb : S b = {x, z} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    · rw [hcard b, Finset.card_pair hzx.symm]
  -- Every S i must be a subset of {x, y, z}!
  have hall_sub : ∀ i : Fin (Δ + 1), S i ⊆ ({x, y, z} : Finset (Fin (Δ + 2))) := by
    intro i
    by_contra hnot
    obtain ⟨w, hw_Si, hw_not⟩ := Finset.not_subset.mp hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
    obtain ⟨hwx, hwy, hwz⟩ := hw_not
    obtain ⟨u, huw, hSi⟩ : ∃ u : Fin (Δ + 2), u ≠ w ∧ S i = {w, u} := by
      obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp (hcard i)
      have : w ∈ ({p, q} : Finset (Fin (Δ + 2))) := hpq_eq ▸ hw_Si
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hwp | hwq
      · exact ⟨q, fun h => hpq (hwp.symm.trans h.symm), hwp ▸ hpq_eq⟩
      · exact ⟨p, fun h => hpq (h.trans hwq), hwq ▸ hpq_eq.trans (Finset.pair_comm p q)⟩
    obtain ⟨v0, hv0⟩ := hinter i ⟨0, by omega⟩
    obtain ⟨va, hva⟩ := hinter i a
    obtain ⟨vb, hvb⟩ := hinter i b
    rw [Finset.mem_inter, hSi, hS0] at hv0
    rw [Finset.mem_inter, hSi, hSa] at hva
    rw [Finset.mem_inter, hSi, hSb] at hvb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv0 hva hvb
    rcases hv0.1 with rfl | rfl
    · rcases hv0.2 with rfl | rfl <;> contradiction
    · rcases hva.1 with rfl | rfl
      · rcases hva.2 with rfl | rfl <;> contradiction
      · rcases hvb.1 with rfl | rfl
        · rcases hvb.2 with rfl | rfl <;> contradiction
        · rcases hv0.2 with rfl | rfl <;> rcases hva.2 with h1 | h1 <;> rcases hvb.2 with h2 | h2 <;>
            simp_all
  -- Hence {0, ..., Δ} ⊆ {x, y, z}, giving Δ + 1 ≤ 3, contradicting Δ ≥ 3!
  have hcast_sub : (Finset.univ.image (Fin.castSucc : Fin (Δ + 1) → Fin (Δ + 2))) ⊆ {x, y, z} := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hall_sub i (hmem i)
  have hle := Finset.card_le_card hcast_sub
  rw [Finset.card_image_of_injective _ (Fin.castSucc_injective (Δ + 1)), Finset.card_univ, Fintype.card_fin] at hle
  have h3 : ({x, y, z} : Finset (Fin (Δ + 2))).card ≤ 3 := by
    calc ({x, y, z} : Finset (Fin (Δ + 2))).card
        ≤ ({y, z} : Finset (Fin (Δ + 2))).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({z} : Finset (Fin (Δ + 2))).card + 1 + 1 := by linarith [Finset.card_insert_le y {z}]
      _ = 3 := by simp
  omega

/-- Next index `(i + 1) mod (Δ + 1)` in `Fin (Δ + 1)` without modulo. -/
def nextIdx {Δ : ℕ} (i : Fin (Δ + 1)) : Fin (Δ + 1) :=
  if h : i.val = Δ then ⟨0, by omega⟩ else ⟨i.val + 1, by omega⟩

/-- Previous index `(i - 1) mod (Δ + 1)` in `Fin (Δ + 1)` without modulo. -/
def prevIdx {Δ : ℕ} (i : Fin (Δ + 1)) : Fin (Δ + 1) :=
  if h : i.val = 0 then ⟨Δ, by omega⟩ else ⟨i.val - 1, by omega⟩

theorem nextIdx_val {Δ : ℕ} (i : Fin (Δ + 1)) :
    (nextIdx i).val = if i.val = Δ then 0 else i.val + 1 := by
  unfold nextIdx; split_ifs <;> rfl

theorem prevIdx_val {Δ : ℕ} (i : Fin (Δ + 1)) :
    (prevIdx i).val = if i.val = 0 then Δ else i.val - 1 := by
  unfold prevIdx; split_ifs <;> rfl

/-- Symmetric omitted-color map on pairs of block indices `(a, b)` for cross-edges of $G_\Delta^*$:
- cycle edge `(t+1, t+2)` omits `t`,
- diagonal `(0, 2)` omits `Δ + 1`,
- all other pairs omit `0`. -/
def crossOmit (Δ : ℕ) (hΔ : 3 ≤ Δ) (a b : Fin (Δ + 1)) : Fin (Δ + 2) :=
  if b = nextIdx a then (prevIdx a).castSucc
  else if a = nextIdx b then (prevIdx b).castSucc
  else if (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) then ⟨Δ + 1, by omega⟩
  else ⟨0, by omega⟩

theorem nextIdx_nextIdx_ne {Δ : ℕ} (hΔ : 3 ≤ Δ) (a : Fin (Δ + 1)) :
    nextIdx (nextIdx a) ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  rw [nextIdx_val, nextIdx_val] at hv
  have ha := a.isLt
  split_ifs at hv <;> omega

theorem prevIdx_nextIdx {Δ : ℕ} (a : Fin (Δ + 1)) : prevIdx (nextIdx a) = a := by
  apply Fin.ext
  have ha := a.isLt
  by_cases haΔ : a.val = Δ
  · simp [prevIdx_val, nextIdx_val, haΔ]
  · rw [prevIdx_val, nextIdx_val]
    have h1 : (if a.val = Δ then 0 else a.val + 1) = a.val + 1 := by simp only [haΔ, ↓reduceIte]
    rw [h1]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

theorem crossOmit_symm {Δ : ℕ} (hΔ : 3 ≤ Δ) (a b : Fin (Δ + 1)) :
    crossOmit Δ hΔ a b = crossOmit Δ hΔ b a := by
  unfold crossOmit
  by_cases h1 : b = nextIdx a
  · have h2 : a ≠ nextIdx b := by
      intro h; exact nextIdx_nextIdx_ne hΔ a (h1 ▸ h.symm)
    simp only [h2, ↓reduceIte]
    simp only [h1, ↓reduceIte]
  · by_cases h2 : a = nextIdx b
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]
      have hiff : ((a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0)) ↔
          ((b.val = 0 ∧ a.val = 2) ∨ (b.val = 2 ∧ a.val = 0)) := by tauto
      simp only [hiff]

/-- Omitted color $\omega \in \mathrm{Fin}(\Delta+2)$ defining the $(\Delta+1)$-list
$L(x) = \Omega \setminus \{\omega\}$ on $G_\Delta^*$ ($\Delta \ge 3$). -/
def gDeltaOmit (Δ : ℕ) (hΔ : 3 ≤ Δ) : TotalElem (GDeltaStar Δ) → Fin (Δ + 2)
  | Sum.inl (.priv i _) => i.castSucc
  | Sum.inl (.term i _ _) => i.castSucc
  | Sum.inr e =>
    Sym2.lift ⟨fun u v : GDeltaVert Δ =>
      match u, v with
      | .priv i _, .term _ _ _ => i.castSucc
      | .term _ _ _, .priv i _ => i.castSucc
      | .term i₁ _ _, .term i₂ _ _ => crossOmit Δ hΔ i₁ i₂
      | .priv _ _, .priv _ _ => ⟨0, by omega⟩,
      by
        rintro (⟨i₁, r₁⟩ | ⟨i₁, j₁, h₁⟩) (⟨i₂, r₂⟩ | ⟨i₂, j₂, h₂⟩)
        · rfl
        · rfl
        · rfl
        · exact crossOmit_symm hΔ i₁ i₂⟩ e.1

/-- Explicit $(\Delta+1)$-uniform list assignment $L(x) = \mathrm{Fin}(\Delta+2) \setminus \{\mathrm{gDeltaOmit}(x)\}$
witnessing $\chi_\ell''(G_\Delta^*) \ge \Delta + 2$ for every $\Delta \ge 3$. -/
def gDeltaList (Δ : ℕ) (hΔ : 3 ≤ Δ) (x : TotalElem (GDeltaStar Δ)) : Finset (Fin (Δ + 2)) :=
  Finset.univ.erase (gDeltaOmit Δ hΔ x)

theorem card_gDeltaList {Δ : ℕ} (hΔ : 3 ≤ Δ) (x : TotalElem (GDeltaStar Δ)) :
    (gDeltaList Δ hΔ x).card = Δ + 1 := by
  unfold gDeltaList
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- **Theorem 2.3(c.3)**: For every $\Delta \ge 3$, $G_\Delta^*$ is NOT $(\Delta+1)$-list-total
colorable ($\chi_\ell''(G_\Delta^*) \ge \Delta + 2 > \Delta + 1 = \chi''(G_\Delta^*)$). -/
theorem gDeltaStar_not_list_total_colorable {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ¬ HasListTotalColoring (GDeltaStar Δ) (Δ + 1) := by
  intro hlist
  obtain ⟨φ, hφ_mem, hφ_adj⟩ := hlist (Fin (Δ + 2)) (gDeltaList Δ hΔ) (card_gDeltaList hΔ)
  -- On each block B_i, φ lands in C_i = {c : Fin (Δ+2) // c ≠ i.castSucc} of cardinality Δ + 1
  have hblk : ∀ i : Fin (Δ + 1),
      ∃ s_i : Fin (Δ + 2), s_i ≠ i.castSucc ∧
        ∀ (j : Fin (Δ + 1)) (hne : i ≠ j),
          φ (Sum.inr (crossEdge i j hne)) = i.castSucc ∨
          φ (Sum.inr (crossEdge i j hne)) = s_i := by
    intro i
    let Ci := {c : Fin (Δ + 2) // c ≠ i.castSucc}
    have hCi_card : Fintype.card Ci = Δ + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      omega
    have hmem_Ci : ∀ x : TotalElem (KBi (Δ - 1) Δ), φ (blockTotalEmb i x) ≠ i.castSucc := by
      intro x
      have hx := hφ_mem (blockTotalEmb i x)
      unfold gDeltaList at hx
      have hne := (Finset.mem_erase.mp hx).1
      have homit : gDeltaOmit Δ hΔ (blockTotalEmb i x) = i.castSucc := by
        cases x with
        | inl u => cases u <;> rfl
        | inr e =>
          obtain ⟨p, t, rfl⟩ := kbiEdge_surjective e
          rfl
      rwa [homit] at hne
    let ψ : TotalElem (KBi (Δ - 1) Δ) → Ci := fun x => ⟨φ (blockTotalEmb i x), hmem_Ci x⟩
    have hψ : IsProperTotalColoringIn (KBi (Δ - 1) Δ) ψ := by
      intro x y hadj heq
      exact hφ_adj _ _ (blockTotalEmb_adj i x y hadj) (congrArg Subtype.val heq)
    obtain ⟨cStar, _, _, _, _, _, hEinc, _⟩ :=
      k_pred_succ_monochromatic_forcing (by omega : 2 ≤ Δ) hCi_card hψ
    refine ⟨cStar.1, cStar.2, ?_⟩
    intro j hne
    by_cases h1 : φ (Sum.inr (crossEdge i j hne)) = i.castSucc
    · exact Or.inl h1
    · right
      by_contra h2
      obtain ⟨t, ht⟩ := exists_term_preimage i j hne
      let γ : Ci := ⟨φ (Sum.inr (crossEdge i j hne)), h1⟩
      have hγc : γ ≠ cStar := fun h => h2 (congrArg Subtype.val h)
      have hγt : γ ≠ ψ (Sum.inl (Sum.inr t)) := by
        intro h
        have hv : φ (Sum.inr (crossEdge i j hne)) = φ (Sum.inl (.term i j hne)) := by
          have := congrArg Subtype.val h
          dsimp [γ, ψ, blockTotalEmb] at this
          rwa [ht] at this
        exact hφ_adj (Sum.inr (crossEdge i j hne)) (Sum.inl (.term i j hne)) (Sym2.mem_mk_left _ _) hv
      obtain ⟨p, hp⟩ := hEinc t γ hγc hγt
      have hpv : φ (blockTotalEmb i (Sum.inr (kbiEdge p t))) = φ (Sum.inr (crossEdge i j hne)) :=
        congrArg Subtype.val hp
      have heq_e : blockTotalEmb i (Sum.inr (kbiEdge p t)) =
          Sum.inr ⟨s(.priv i p, .term i j hne), rfl⟩ := by
        unfold blockTotalEmb; dsimp only; congr 1; apply Subtype.ext
        change s(blockVertEmb i (Sum.inl p), blockVertEmb i (Sum.inr t)) = s(.priv i p, .term i j hne)
        rw [ht]; rfl
      rw [heq_e] at hpv
      have hne_edges : (⟨s(.priv i p, .term i j hne), rfl⟩ : (GDeltaStar Δ).edgeSet) ≠ crossEdge i j hne := by
        intro h; have hv := congrArg Subtype.val h; unfold crossEdge at hv; dsimp only at hv
        rw [Sym2.eq_iff] at hv; rcases hv with ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
      exact hφ_adj (Sum.inr ⟨s(.priv i p, .term i j hne), rfl⟩) (Sum.inr (crossEdge i j hne))
        ⟨hne_edges, .term i j hne, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩ hpv
  classical
  choose sOf hsNe hCrossIn using hblk
  let S : Fin (Δ + 1) → Finset (Fin (Δ + 2)) := fun i => {i.castSucc, sOf i}
  have hS_card : ∀ i, (S i).card = 2 := fun i => Finset.card_pair (hsNe i).symm
  have hS_mem : ∀ i : Fin (Δ + 1), i.castSucc ∈ S i := fun i => Finset.mem_insert_self _ _
  have hS_inter : ∀ i j : Fin (Δ + 1), (S i ∩ S j).Nonempty := by
    intro i j
    by_cases h : i = j
    · subst h; exact ⟨i.castSucc, Finset.mem_inter.mpr ⟨hS_mem i, hS_mem i⟩⟩
    · refine ⟨φ (Sum.inr (crossEdge i j h)), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · simp only [S, Finset.mem_insert, Finset.mem_singleton]
        exact hCrossIn i j h
      · have hedge : crossEdge i j h = crossEdge j i (Ne.symm h) := Subtype.ext Sym2.eq_swap
        rw [hedge]
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        exact hCrossIn j i (Ne.symm h)
  -- Uniform triangle exclusion forces a common element ωStar ∈ ⋂_i S_i!
  obtain ⟨ωStar, hωStar⟩ := intersecting_pairs_common_element hΔ S hS_card hS_mem hS_inter
  by_cases hlt : ωStar.val < Δ + 1
  · -- Case 1: ωStar = t.castSucc for some t ∈ Fin (Δ + 1)
    let t : Fin (Δ + 1) := ⟨ωStar.val, hlt⟩
    have hω_eq : ωStar = t.castSucc := Fin.ext rfl
    let a : Fin (Δ + 1) := nextIdx t
    let b : Fin (Δ + 1) := nextIdx a
    have hab : a ≠ b := by
      have hne_val : (nextIdx a).val ≠ a.val := by
        rw [nextIdx_val]; have := a.isLt; split_ifs <;> omega
      exact fun h => hne_val (congrArg Fin.val h).symm
    have hat : a ≠ t := by
      have hne_val : (nextIdx t).val ≠ t.val := by
        rw [nextIdx_val]; have := t.isLt; split_ifs <;> omega
      exact fun h => hne_val (congrArg Fin.val h)
    have hbt : b ≠ t := nextIdx_nextIdx_ne hΔ t
    have hsa : sOf a = t.castSucc := by
      have ha_mem := hωStar a
      rw [hω_eq] at ha_mem
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with h | h
      · exact absurd (Fin.castSucc_injective _ h.symm) hat
      · exact h.symm
    have hsb : sOf b = t.castSucc := by
      have hb_mem := hωStar b
      rw [hω_eq] at hb_mem
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb_mem
      rcases hb_mem with h | h
      · exact absurd (Fin.castSucc_injective _ h.symm) hbt
      · exact h.symm
    have hca := hCrossIn a b hab
    have hcb : φ (Sum.inr (crossEdge a b hab)) = b.castSucc ∨ φ (Sum.inr (crossEdge a b hab)) = sOf b := by
      have hedge : crossEdge a b hab = crossEdge b a hab.symm := Subtype.ext Sym2.eq_swap
      rw [hedge]; exact hCrossIn b a hab.symm
    rw [hsa] at hca; rw [hsb] at hcb
    have hcol_t : φ (Sum.inr (crossEdge a b hab)) = t.castSucc := by
      rcases hca with h1 | h1 <;> rcases hcb with h2 | h2
      · exact absurd (Fin.castSucc_injective _ (h1.symm.trans h2)) hab
      · exact h2
      · exact h1
      · exact h1
    have hmem_L := hφ_mem (Sum.inr (crossEdge a b hab))
    unfold gDeltaList at hmem_L
    have hne_omit := (Finset.mem_erase.mp hmem_L).1
    have homit_ab : gDeltaOmit Δ hΔ (Sum.inr (crossEdge a b hab)) = t.castSucc := by
      unfold gDeltaOmit crossEdge crossOmit
      simp only [Sym2.lift_mk, b, ↓reduceIte, a, prevIdx_nextIdx]
    exact hne_omit (hcol_t.trans homit_ab.symm)
  · -- Case 2: ωStar = Δ + 1
    have hω_eq : ωStar = ⟨Δ + 1, by omega⟩ := by apply Fin.ext; dsimp only; have := ωStar.isLt; omega
    let i0 : Fin (Δ + 1) := ⟨0, by omega⟩
    let i2 : Fin (Δ + 1) := ⟨2, by omega⟩
    have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
    have hs0 : sOf i0 = ⟨Δ + 1, by omega⟩ := by
      have h0_mem := hωStar i0; rw [hω_eq] at h0_mem
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at h0_mem
      rcases h0_mem with h | h
      · have := congrArg Fin.val h; simp [i0] at this
      · exact h.symm
    have hs2 : sOf i2 = ⟨Δ + 1, by omega⟩ := by
      have h2_mem := hωStar i2; rw [hω_eq] at h2_mem
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at h2_mem
      rcases h2_mem with h | h
      · have := congrArg Fin.val h; simp [i2] at this; omega
      · exact h.symm
    have hc0 := hCrossIn i0 i2 h02
    have hc2 : φ (Sum.inr (crossEdge i0 i2 h02)) = i2.castSucc ∨
        φ (Sum.inr (crossEdge i0 i2 h02)) = sOf i2 := by
      have hedge : crossEdge i0 i2 h02 = crossEdge i2 i0 h02.symm := Subtype.ext Sym2.eq_swap
      rw [hedge]; exact hCrossIn i2 i0 h02.symm
    rw [hs0] at hc0; rw [hs2] at hc2
    have hcol_top : φ (Sum.inr (crossEdge i0 i2 h02)) = ⟨Δ + 1, by omega⟩ := by
      rcases hc0 with h1 | h1 <;> rcases hc2 with h2 | h2
      · exact absurd (Fin.castSucc_injective _ (h1.symm.trans h2)) h02
      · exact h2
      · exact h1
      · exact h1
    have hmem_L := hφ_mem (Sum.inr (crossEdge i0 i2 h02))
    unfold gDeltaList at hmem_L
    have hne_omit := (Finset.mem_erase.mp hmem_L).1
    have hn1 : i2 ≠ nextIdx i0 := by
      intro h; have := congrArg Fin.val h; rw [nextIdx_val] at this; dsimp [i0, i2] at this
      split_ifs at this; omega
    have hn2 : i0 ≠ nextIdx i2 := by
      intro h; have := congrArg Fin.val h; rw [nextIdx_val] at this; dsimp [i0, i2] at this
      split_ifs at this; omega
    have homit_02 : gDeltaOmit Δ hΔ (Sum.inr (crossEdge i0 i2 h02)) = ⟨Δ + 1, by omega⟩ := by
      unfold gDeltaOmit crossEdge crossOmit
      simp only [Sym2.lift_mk, hn1, hn2, ↓reduceIte, i0, i2, and_self, true_or]
    exact hne_omit (hcol_top.trans homit_02.symm)

end VizingTotal
