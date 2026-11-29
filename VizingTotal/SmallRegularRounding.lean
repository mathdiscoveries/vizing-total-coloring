/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import VizingTotal.Basic
public import VizingTotal.PaperDraft1
public import VizingTotal.AuxiliaryKempe
public import VizingTotal.Prisms
public import VizingTotal.BipartiteTwoFactor
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic

/-!
# Theorem `thm:nstar`: Least Order $n^*_{\mathrm{reg}} = 8$ of a Regular Rounding Gap (`VizingTotal.SmallRegularRounding`)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Proves unconditionally in pure-kernel Lean 4 (zero external certificates, zero brute-force graph
enumeration):
- **`regular_le_seven_zero_rounding_gap`**: Every regular graph $G$ on $n \le 7$ vertices
  satisfies $\chi''(G) = \lceil \chi_f''(G) \rceil$ (`ZeroRoundingGap G`).
- **`cubic_eight_type2_iso_m8`**: Every connected cubic graph on $8$ vertices is either Type 1
  or isomorphic to the Möbius ladder $M_8$ (via a complete 5-case structural classification into
  `Cubic8A`, `Cubic8B`, `Cubic8C`, `PrismGraph 4` ($Q_3$), and `MobiusLadder 4` ($M_8$)).
- **Paper Theorem `thm:nstar` (`paper_nstar`)**: $n^*_{\mathrm{reg}} = 8$ is the exact least
  order of a regular graph with $\chi''(G) > \lceil \chi_f''(G) \rceil$, attained uniquely among
  connected cubic $8$-vertex graphs by $M_8$ ($\chi_f''(M_8) = 4 < 5 = \chi''(M_8)$).
-/

@[expose] public section

namespace VizingTotal

open Finset

/-! ## Section 1: Zero Rounding Gap & General Structural Reductions -/

/-- Exact zero rounding-gap predicate: $\chi_f''(G) = q$, $\chi''(G) = k$, and $\lceil q \rceil = k$. -/
def ZeroRoundingGap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (q : ℚ) (k : ℕ), FracTotalEq G q ∧ ChiTotalEq G k ∧ ⌈q⌉ = (k : ℤ)

theorem zeroRoundingGap_iff_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) :
    ZeroRoundingGap G ↔ ZeroRoundingGap H := by
  unfold ZeroRoundingGap
  constructor <;> rintro ⟨q, k, hf, hc, hceil⟩
  · exact ⟨q, k, (fracTotalEq_iff_of_iso e).mp hf, (chiTotalEq_iff_of_iso e).mp hc, hceil⟩
  · exact ⟨q, k, (fracTotalEq_iff_of_iso e).mpr hf, (chiTotalEq_iff_of_iso e).mpr hc, hceil⟩

/-- Every nonempty Type-1 regular graph satisfies `ZeroRoundingGap`. -/
theorem zeroRoundingGap_of_regular_type1 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (ht1 : IsType1 G) : ZeroRoundingGap G := by
  have hΔ : G.maxDegree = r := hreg.maxDegree_eq
  have hchi : ChiTotalEq G (r + 1) := by have := chiTotalEq_of_isType1 G ht1; rwa [hΔ] at this
  have hfrac : FracTotalEq G ((r : ℚ) + 1) := by
    refine ⟨?_, fun P => regular_fractional_ge G hreg P⟩
    have hc : HasProperTotalColoring G (r + 1) := hchi.1
    obtain ⟨P, hP⟩ := exists_frac_of_hasProperTotalColoring G hc
    exact ⟨P, by rw [hP]; push_cast; rfl⟩
  refine ⟨(r : ℚ) + 1, r + 1, hfrac, hchi, ?_⟩
  have heq : ((r : ℚ) + 1) = ((r + 1 : ℕ) : ℚ) := by push_cast; rfl
  rw [heq]; exact Int.ceil_natCast (r + 1)

/-- Empty graph (`|V| = 0`) has `ZeroRoundingGap` (`q = 0, k = 0`). -/
theorem zeroRoundingGap_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V]
    (hE : IsEmpty V) (G : SimpleGraph V) [DecidableRel G.Adj] : ZeroRoundingGap G := by
  have hnoV : ∀ x : TotalElem G, False := fun x => by
    cases x with
    | inl v => exact hE.false v
    | inr e =>
      rcases e with ⟨es, _⟩
      induction es using Sym2.ind with
      | _ a _ => exact hE.false a
  have hcol0 : HasProperTotalColoring G 0 :=
    ⟨fun x => False.elim (hnoV x), fun x => False.elim (hnoV x)⟩
  have hchi : ChiTotalEq G 0 := ⟨hcol0, fun _ hm => by omega⟩
  have hfrac : FracTotalEq G 0 := by
    refine ⟨?_, fun P => Finset.sum_nonneg fun I _ => P.nonneg I⟩
    obtain ⟨P, hP⟩ := exists_frac_of_hasProperTotalColoring G hcol0
    exact ⟨P, by simpa using hP⟩
  exact ⟨0, 0, hfrac, hchi, by norm_num⟩

/-- Every `0`-regular graph on a nonempty set is Type 1, hence `ZeroRoundingGap`. -/
theorem zeroRoundingGap_of_deg0 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 0) :
    ZeroRoundingGap G := by
  refine zeroRoundingGap_of_regular_type1 hreg ?_
  rw [IsType1, hreg.maxDegree_eq]
  refine ⟨fun _ => 0, fun x y hadj => ?_⟩
  have hno_adj : ∀ u v : V, ¬ G.Adj u v := fun u v huv => by
    have h0 := hreg u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at h0
    have : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    rw [h0] at this; exact Finset.notMem_empty v this
  cases x with
  | inl u =>
    cases y with
    | inl v => exact absurd hadj (hno_adj u v)
    | inr e =>
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with | _ a b => exact absurd hes (hno_adj a b)
  | inr e =>
    rcases e with ⟨es, hes⟩
    induction es using Sym2.ind with | _ a b => exact absurd hes (hno_adj a b)

/-- Every `1`-regular graph on a nonempty set has `χ_f'' = χ'' = 3`, hence `ZeroRoundingGap`. -/
theorem zeroRoundingGap_of_deg1 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 1) :
    ZeroRoundingGap G := by
  have hΔ : G.maxDegree = 1 := hreg.maxDegree_eq
  -- Every vertex v has a unique neighbor nb v, with nb (nb v) = v and nb v ≠ v
  have hnb_ex : ∀ v : V, ∃ w : V, G.Adj v w := fun v => by
    have h1 := hreg v; rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
    exact ⟨w, (G.mem_neighborFinset v w).mp hw⟩
  have hnb_uniq : ∀ {v w₁ w₂ : V}, G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂ := by
    intro v w₁ w₂ h1 h2
    have hd := hreg v; rw [← SimpleGraph.card_neighborFinset_eq_degree] at hd
    exact Finset.card_le_one.mp (le_of_eq hd) w₁ ((G.mem_neighborFinset v w₁).mpr h1)
      w₂ ((G.mem_neighborFinset v w₂).mpr h2)
  -- Lower bound: ω(T(G)) ≥ 3 from {v₀, nb v₀, s(v₀, nb v₀)}
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀, hvw₀⟩ := hnb_ex v₀
  let e₀ : G.edgeSet := ⟨s(v₀, w₀), hvw₀⟩
  let Q : Finset (TotalElem G) := {Sum.inl v₀, Sum.inl w₀, Sum.inr e₀}
  have hQ_clique : IsTotalClique G Q := by
    intro x hx y hy hne
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hvw₀
    · exact Sym2.mem_mk_left _ _
    · exact hvw₀.symm
    · exact absurd rfl hne
    · exact Sym2.mem_mk_right _ _
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
    · exact absurd rfl hne
  have hQ_card : Q.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hvw₀]),
        Finset.card_pair (by simp)]
  have hω3 : 3 ≤ omegaTotal G := hQ_card ▸ card_le_omegaTotal G hQ_clique
  -- Upper bound: 3-total coloring (edges get 2; on each edge {u, v}, smaller index gets 0, larger gets 1)
  let eqV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  choose nb hnb using hnb_ex
  have hcol3 : HasProperTotalColoring G 3 := by
    refine ⟨fun x => match x with
      | Sum.inl v => if (eqV v).val < (eqV (nb v)).val then 0 else 1
      | Sum.inr _ => 2, fun x y hadj => ?_⟩
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        have hv : v = nb u := hnb_uniq hadj (hnb u)
        have hu : u = nb v := hnb_uniq hadj.symm (hnb v)
        have hne : (eqV u).val ≠ (eqV v).val := fun h => G.ne_of_adj hadj (eqV.injective (Fin.ext h))
        subst hv
        dsimp only
        rw [← hu]
        split_ifs <;> intro h <;> first | omega | cases h
      | inr _ => dsimp only; split_ifs <;> decide
    | inr e₁ =>
      cases y with
      | inl _ => dsimp only; split_ifs <;> decide
      | inr e₂ =>
        -- Impossible: no two distinct edges share a vertex in a 1-regular graph!
        exfalso
        obtain ⟨hne, z, hz1, hz2⟩ := hadj
        rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
        induction es₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction es₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have h1 : ∃ w₁, G.Adj z w₁ ∧ s(a₁, b₁) = s(z, w₁) := by
              rcases Sym2.mem_iff.mp hz1 with rfl | rfl
              · exact ⟨b₁, hes₁, rfl⟩
              · exact ⟨a₁, hes₁.symm, Sym2.eq_swap⟩
            have h2 : ∃ w₂, G.Adj z w₂ ∧ s(a₂, b₂) = s(z, w₂) := by
              rcases Sym2.mem_iff.mp hz2 with rfl | rfl
              · exact ⟨b₂, hes₂, rfl⟩
              · exact ⟨a₂, hes₂.symm, Sym2.eq_swap⟩
            obtain ⟨w₁, hw1, hs1⟩ := h1; obtain ⟨w₂, hw2, hs2⟩ := h2
            have hw12 : w₁ = w₂ := hnb_uniq hw1 hw2
            exact hne (Subtype.ext (hs1.trans (hw12 ▸ hs2.symm)))
  have hchi : ChiTotalEq G 3 := ⟨hcol3, fun m hm hc => by
    have := omegaTotal_le_of_totalColoring G hc; omega⟩
  have hfrac : FracTotalEq G 3 := by
    refine ⟨?_, fun P => le_trans (by exact_mod_cast hω3) (fractional_ge_omegaTotal G P)⟩
    obtain ⟨P, hP⟩ := exists_frac_of_hasProperTotalColoring G hcol3
    exact ⟨P, by simpa using hP⟩
  exact ⟨3, 3, hfrac, hchi, by norm_num⟩

/-- Every complete graph $K_n$ ($n \ge 1$) satisfies `ZeroRoundingGap`:
odd $n$ is Type 1 ($\chi_f'' = \chi'' = n$), even $n = 2m$ has $\chi_f'' = \chi'' = 2m + 1$. -/
theorem zeroRoundingGap_of_complete {n : ℕ} (hn : 1 ≤ n) :
    ZeroRoundingGap (⊤ : SimpleGraph (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    intro v; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  by_cases hodd : n % 2 = 1
  · have hn_eq : n = 2 * (n / 2) + 1 := by omega
    rw [hn_eq]
    exact zeroRoundingGap_of_regular_type1 (hn_eq ▸ hreg) (completeGraph_odd_isType1 (n / 2))
  · have hm_pos : 1 ≤ n / 2 := by omega
    have hn_eq : n = 2 * (n / 2) := by omega
    generalize n / 2 = m at hm_pos hn_eq
    subst hn_eq
    have ht2 := completeGraph_even_isType2 hm_pos
    have hchi : ChiTotalEq (⊤ : SimpleGraph (Fin (2 * m))) (2 * m + 1) := by
      have h := chiTotalEq_of_isType2 (⊤ : SimpleGraph (Fin (2 * m))) ht2
      rwa [hreg.maxDegree_eq, show 2 * m - 1 + 2 = 2 * m + 1 by omega] at h
    -- α_T(K_{2m}) ≤ m since |S| ≤ 1 and |S| + 2|M| ≤ 2m
    have halpha : alphaTotal (⊤ : SimpleGraph (Fin (2 * m))) ≤ m := by
      refine alphaTotal_le_of_forall _ fun I hI => ?_
      have hsat := card_verts_add_two_mul_edges_le (⊤ : SimpleGraph (Fin (2 * m))) hI
      rw [Fintype.card_fin] at hsat
      have hS1 : (indepVerts (⊤ : SimpleGraph (Fin (2 * m))) I).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        by_contra hne
        exact hI _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 hne
      rw [card_eq_indepVerts_add_indepEdges]; omega
    have h2e : 2 * (⊤ : SimpleGraph (Fin (2 * m))).edgeFinset.card = 2 * (m * (2 * m - 1)) := by
      rw [← (⊤ : SimpleGraph (Fin (2 * m))).sum_degrees_eq_twice_card_edges]
      simp [hreg.degree_eq]; ring
    have he : (⊤ : SimpleGraph (Fin (2 * m))).edgeFinset.card = m * (2 * m - 1) := by omega
    have hfrac : FracTotalEq (⊤ : SimpleGraph (Fin (2 * m))) ((2 * m + 1 : ℕ) : ℚ) := by
      refine ⟨?_, fun P => ?_⟩
      · obtain ⟨P, hP⟩ := exists_frac_of_hasProperTotalColoring _ hchi.1
        exact ⟨P, hP⟩
      · have hlb := fractional_ge_card_div_alpha (⊤ : SimpleGraph (Fin (2 * m))) P
        have hpos : (0 : ℚ) < (alphaTotal (⊤ : SimpleGraph (Fin (2 * m))) : ℚ) :=
          Nat.cast_pos.mpr (alphaTotal_pos _)
        have htot : (Fintype.card (Fin (2 * m)) : ℚ) + ((⊤ : SimpleGraph (Fin (2 * m))).edgeFinset.card : ℚ) =
            (m : ℚ) * ((2 * m + 1 : ℕ) : ℚ) := by
          rw [Fintype.card_fin, he]
          have hnat : 2 * m + m * (2 * m - 1) = m * (2 * m + 1) := by
            zify [show 1 ≤ 2 * m by omega]; ring
          exact_mod_cast hnat
        rw [htot] at hlb
        have hstep : ((2 * m + 1 : ℕ) : ℚ) ≤ (m : ℚ) * ((2 * m + 1 : ℕ) : ℚ) /
            (alphaTotal (⊤ : SimpleGraph (Fin (2 * m))) : ℚ) := by
          rw [le_div_iff₀ hpos]
          have hle : (alphaTotal (⊤ : SimpleGraph (Fin (2 * m))) : ℚ) ≤ (m : ℚ) := by exact_mod_cast halpha
          nlinarith
        exact hstep.trans hlb
    exact ⟨((2 * m + 1 : ℕ) : ℚ), 2 * m + 1, hfrac, hchi, Int.ceil_natCast _⟩

/-- If `G` and `H` are BOTH `r`-regular on `Fin n` and `p : Fin n → Fin n` is injective with
`∀ i j, H.Adj i j → G.Adj (p i) (p j)`, then `p` induces a graph isomorphism `H ≃g G` (hence `G ≃g H`). -/
theorem regular_iso_of_le {n r : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsRegularOfDegree r) (hH : H.IsRegularOfDegree r)
    (p : Fin n → Fin n) (hp_inj : Function.Injective p)
    (hmap : ∀ i j : Fin n, H.Adj i j → G.Adj (p i) (p j)) :
    Nonempty (G ≃g H) := by
  let eqv : Fin n ≃ Fin n :=
    Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hp_inj, rfl⟩)
  have hiff : ∀ i j : Fin n, G.Adj (p i) (p j) ↔ H.Adj i j := by
    intro i j
    refine ⟨fun hadj => ?_, hmap i j⟩
    have hsub : (H.neighborFinset i).image p ⊆ G.neighborFinset (p i) := by
      intro w hw; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
      exact (G.mem_neighborFinset _ _).mpr (hmap i k ((H.mem_neighborFinset _ _).mp hk))
    have hcard_eq : ((H.neighborFinset i).image p).card = (G.neighborFinset (p i)).card := by
      rw [Finset.card_image_of_injective _ hp_inj, SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.card_neighborFinset_eq_degree, hH i, hG (p i)]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hmem : p j ∈ (H.neighborFinset i).image p := heq ▸ (G.mem_neighborFinset _ _).mpr hadj
    obtain ⟨k, hk, hpk⟩ := Finset.mem_image.mp hmem
    rw [← hp_inj hpk]; exact (H.mem_neighborFinset _ _).mp hk
  exact ⟨({ toEquiv := eqv, map_rel_iff' := fun {i j} => hiff i j } : H ≃g G).symm⟩

/-- Graph isomorphism commutes with graph complement `ᶜ`. -/
def iso_of_compl_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : Gᶜ ≃g Hᶜ) : G ≃g H where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    have hne : e a ≠ e b ↔ a ≠ b := ⟨fun h hab => h (congrArg e hab), fun h heq => h (e.injective heq)⟩
    have hc := e.map_rel_iff (a := a) (b := b)
    simp only [SimpleGraph.compl_adj] at hc
    constructor
    · intro hH; by_contra hG
      have hne_ab : a ≠ b := hne.mp (H.ne_of_adj hH)
      exact (hc.mpr ⟨hne_ab, hG⟩).2 hH
    · intro hG; by_contra hH
      have hne_ab : a ≠ b := G.ne_of_adj hG
      exact (hc.mp ⟨hne.mpr hne_ab, hH⟩).2 hG

theorem compl_isRegular {n r : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree r) (_hr : r ≤ n - 1) :
    Gᶜ.IsRegularOfDegree (n - 1 - r) := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩
  have hdiff : Gᶜ.neighborFinset v = Finset.univ.erase v \ G.neighborFinset v := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj, Finset.mem_sdiff,
      Finset.mem_erase, Finset.mem_univ, and_true, ne_comm]
  rw [hdiff, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree, hG v]

/-- Helper to build a proper total coloring from vertex colors `vcol` and symmetric edge colors `ecol`. -/
private theorem hasProperTotalColoring_of_sym {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ}
    (vcol : V → Fin k) (ecol : V → V → Fin k) (hsym : ∀ u v, ecol u v = ecol v u)
    (hvv : ∀ u v, G.Adj u v → vcol u ≠ vcol v)
    (hve : ∀ u v, G.Adj u v → vcol u ≠ ecol u v)
    (hee : ∀ w u v, G.Adj w u → G.Adj w v → u ≠ v → ecol w u ≠ ecol w v) :
    HasProperTotalColoring G k := by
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

/-! ## Section 2: Canonical Regular Graphs on $n \le 7$ Vertices & Their Zero Rounding Gaps -/

/-- Cycle $C_6$ on `Fin 6`. -/
def C6Graph : SimpleGraph (Fin 6) where
  Adj u v := (v.val = (u.val + 1) % 6) ∨ (u.val = (v.val + 1) % 6)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel C6Graph.Adj := fun u v => by unfold C6Graph; infer_instance

/-- Disjoint union $C_3 \sqcup C_3$ on `Fin 6`. -/
def C3uC3Graph : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨ (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v)
  symm := ⟨fun _ _ h => by rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩; exact Or.inl ⟨h2, h1, h3.symm⟩; exact Or.inr ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨fun u h => by rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h rfl⟩

instance : DecidableRel C3uC3Graph.Adj := fun u v => by unfold C3uC3Graph; infer_instance

/-- Octahedron $K_{2,2,2} = \overline{3K_2}$ on `Fin 6`. -/
def K222Graph : SimpleGraph (Fin 6) where
  Adj u v := u.val / 2 ≠ v.val / 2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel K222Graph.Adj := fun u v => by unfold K222Graph; infer_instance

/-- `C_4 = CompleteBipartite 2` has `ZeroRoundingGap` (`q = 4, k = 4`). -/
private theorem c4_zeroRoundingGap : ZeroRoundingGap (CompleteBipartite 2) := by
  have hb := paper_bipartite.2.1 2 (by omega : 1 ≤ 2)
  have hchi := chiTotalEq_of_isType2 (CompleteBipartite 2) hb.1
  have hreg : (CompleteBipartite 2).IsRegularOfDegree 2 := fun v => by revert v; decide
  rw [hreg.maxDegree_eq] at hchi
  exact ⟨4, 4, by convert hb.2; norm_num, hchi, by norm_num⟩

/-- `K_{3,3} = CompleteBipartite 3` has `ZeroRoundingGap` (`q = 5, k = 5`). -/
private theorem k33_zeroRoundingGap : ZeroRoundingGap (CompleteBipartite 3) := by
  have hb := paper_bipartite.2.1 3 (by omega : 1 ≤ 3)
  have hchi := chiTotalEq_of_isType2 (CompleteBipartite 3) hb.1
  have hreg : (CompleteBipartite 3).IsRegularOfDegree 3 := fun v => by revert v; decide
  rw [hreg.maxDegree_eq] at hchi
  exact ⟨5, 5, by convert hb.2; norm_num, hchi, by norm_num⟩

/-- `C_5 = OddCycle 2` has `χ_f'' = 10/3`, `χ'' = 4`, `ZeroRoundingGap`. -/
private theorem c5_zeroRoundingGap : ZeroRoundingGap (OddCycle 2) := by
  have hreg : (OddCycle 2).IsRegularOfDegree 2 := fun v => by revert v; decide
  -- Lower bound: α_T(C_5) ≤ 3 -> χ_f'' ≥ 10/3
  have hlb : ∀ P : FractionalTotalColoring (OddCycle 2), (10 / 3 : ℚ) ≤ P.totalWeight := by
    intro P
    have halpha : alphaTotal (OddCycle 2) ≤ 3 := by
      refine alphaTotal_le_of_forall _ fun I hI => ?_
      have hsat := card_verts_add_two_mul_edges_le (OddCycle 2) hI
      rw [Fintype.card_fin] at hsat
      -- In C_5, independent vertex set has size ≤ 2
      have hS2 : (indepVerts (OddCycle 2) I).card ≤ 2 := by
        let b : Fin 5 → Bool := fun i => decide (Sum.inl i ∈ I)
        have hsum : (indepVerts (OddCycle 2) I).card = ∑ i : Fin 5, if b i then 1 else 0 := by
          rw [indepVerts, Finset.card_filter]; simp [b]
        rw [hsum, Fin.sum_univ_five]
        have hex : ∀ i j : Fin 5, (OddCycle 2).Adj i j → !(b i && b j) = true := by
          intro i j hadj; by_contra h
          have hb : b i = true ∧ b j = true := by cases h1 : b i <;> cases h2 : b j <;> simp [h1, h2] at h ⊢
          exact hI _ (of_decide_eq_true hb.1) _ (of_decide_eq_true hb.2) hadj
        have hbool : ∀ a0 a1 a2 a3 a4 : Bool,
            !(a0 && a1) = true → !(a1 && a2) = true → !(a2 && a3) = true →
            !(a3 && a4) = true → !(a4 && a0) = true →
            (if a0 then 1 else 0) + (if a1 then 1 else 0) + (if a2 then 1 else 0) +
            (if a3 then 1 else 0) + (if a4 then 1 else 0) ≤ 2 := by decide
        exact hbool (b 0) (b 1) (b 2) (b 3) (b 4)
          (hex 0 1 (by decide)) (hex 1 2 (by decide)) (hex 2 3 (by decide))
          (hex 3 4 (by decide)) (hex 4 0 (by decide))
      rw [card_eq_indepVerts_add_indepEdges]; omega
    have hcard := fractional_ge_card_div_alpha (OddCycle 2) P
    have hE : (OddCycle 2).edgeFinset.card = 5 := by decide
    have hpos : (0 : ℚ) < (alphaTotal (OddCycle 2) : ℚ) := Nat.cast_pos.mpr (alphaTotal_pos _)
    have hle3 : (alphaTotal (OddCycle 2) : ℚ) ≤ 3 := by exact_mod_cast halpha
    rw [Fintype.card_fin, hE] at hcard
    have hstep : (10 / 3 : ℚ) ≤ ((5 : ℚ) + (5 : ℚ)) / (alphaTotal (OddCycle 2) : ℚ) := by
      have : ((5 : ℚ) + (5 : ℚ)) = 10 := by norm_num
      rw [this]; exact div_le_div_of_nonneg_left (by norm_num) hpos hle3
    exact hstep.trans hcard
  -- Upper bound: 10 total matchings of weight 1/3 each (5 rotations of {0, 2, e34} and 5 of {0, e12, e34})
  let rot5 : Fin 5 → Fin 5 → Fin 5 := fun k i => ⟨(i.val + k.val) % 5, Nat.mod_lt _ (by omega)⟩
  let e5 : Fin 5 → (OddCycle 2).edgeSet := fun i =>
    ⟨s(i, ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩), by fin_cases i <;> decide⟩
  let fam : Fin 5 × Bool → Finset (TotalElem (OddCycle 2)) := fun p =>
    match p.2 with
    | false => {Sum.inl (rot5 p.1 0), Sum.inl (rot5 p.1 2), Sum.inr (e5 (rot5 p.1 3))}
    | true  => {Sum.inl (rot5 p.1 0), Sum.inr (e5 (rot5 p.1 1)), Sum.inr (e5 (rot5 p.1 3))}
  have hfam_ind : ∀ p, IsTotalIndep (OddCycle 2) (fam p) := by
    rintro ⟨k, b⟩ x hx y hy
    cases b <;> simp only [fam, Finset.mem_insert, Finset.mem_singleton] at hx hy <;>
    (rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl)
    all_goals
      try (dsimp only [TotalGraph, totalAdj, OddCycle, rot5, e5]; revert k; decide)
      try (dsimp only [TotalGraph, totalAdj, rot5, e5]; rw [Sym2.mem_iff]; revert k; decide)
      try (rintro ⟨hne, v, hv1, hv2⟩; first | exact hne rfl | (dsimp only [rot5, e5] at hv1 hv2; rw [Sym2.mem_iff] at hv1 hv2; revert k v; decide))
  have hcov : ∀ x : TotalElem (OddCycle 2),
      (1 : ℚ) ≤ ∑ p : Fin 5 × Bool, if x ∈ fam p then (1 / 3 : ℚ) else 0 := by
    have hcnt : ∀ x : TotalElem (OddCycle 2),
        3 ≤ (Finset.univ.filter (fun p : Fin 5 × Bool => x ∈ fam p)).card := by
      intro x
      cases x with
      | inl v =>
        let k1 : Fin 5 := ⟨(v.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
        let S : Finset (Fin 5 × Bool) := {(v, false), (k1, false), (v, true)}
        have hScard : S.card = 3 := by
          have h1 : (v, false) ≠ (k1, false) := fun h => by
            have hv := congrArg (fun p => p.1.val) h; dsimp [k1] at hv; fin_cases v <;> simp at hv
          rw [Finset.card_insert_of_notMem (by simp [h1]), Finset.card_pair (by simp)]
        have hsub : S ⊆ Finset.univ.filter (fun p : Fin 5 × Bool => Sum.inl v ∈ fam p) := by
          intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hp with rfl | rfl | rfl
          · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; left; congr 1; fin_cases v <;> decide
          · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; left; congr 1; fin_cases v <;> decide
          · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; left; congr 1; fin_cases v <;> decide
        exact hScard ▸ Finset.card_le_card hsub
      | inr e =>
        have hEdge : ∀ i : Fin 5, 3 ≤ (Finset.univ.filter (fun p : Fin 5 × Bool => Sum.inr (e5 i) ∈ fam p)).card := by
          intro i
          let k1 : Fin 5 := ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩
          let k2 : Fin 5 := ⟨(i.val + 4) % 5, Nat.mod_lt _ (by omega)⟩
          let S : Finset (Fin 5 × Bool) := {(k1, false), (k2, true), (k1, true)}
          have hScard : S.card = 3 := by
            have h1 : (k2, true) ≠ (k1, true) := fun h => by
              have hv := congrArg (fun p => p.1.val) h; dsimp [k1, k2] at hv; fin_cases i <;> simp at hv
            rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair h1]
          have hsub : S ⊆ Finset.univ.filter (fun p : Fin 5 × Bool => Sum.inr (e5 i) ∈ fam p) := by
            intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hp with rfl | rfl | rfl
            · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; right
              have : rot5 k1 3 = i := by fin_cases i <;> decide
              rw [this]
            · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; left
              have : rot5 k2 1 = i := by fin_cases i <;> decide
              rw [this]
            · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; right
              have : rot5 k1 3 = i := by fin_cases i <;> decide
              rw [this]
          exact hScard ▸ Finset.card_le_card hsub
        rcases e with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ a b =>
          have hcls : ∀ u v : Fin 5, (OddCycle 2).Adj u v →
              v = ⟨(u.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ ∨ u = ⟨(v.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := by decide
          rcases hcls a b hes with rfl | rfl
          · exact hEdge a
          · have heq : (⟨s(⟨(b.val + 1) % 5, Nat.mod_lt _ (by omega)⟩, b), hes⟩ : (OddCycle 2).edgeSet) = e5 b :=
              Subtype.ext Sym2.eq_swap
            rw [heq]; exact hEdge b
    intro x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h3 : (3 : ℚ) ≤ ((Finset.univ.filter (fun p : Fin 5 × Bool => x ∈ fam p)).card : ℚ) := by
      exact_mod_cast hcnt x
    linarith
  let P5 := FractionalTotalColoring.ofIndexed (OddCycle 2) fam (fun _ => 1 / 3)
    (fun _ => by norm_num) hfam_ind hcov
  have hP5_wt : P5.totalWeight = 10 / 3 := by
    rw [FractionalTotalColoring.totalWeight_ofIndexed]
    simp [Finset.sum_const]; norm_num
  have hfrac : FracTotalEq (OddCycle 2) (10 / 3) := ⟨⟨P5, hP5_wt⟩, hlb⟩
  -- Explicit 4-total coloring of C_5
  let vc : Fin 5 → Fin 4 := ![0, 1, 0, 1, 2]
  let ec : Fin 5 → Fin 5 → Fin 4 := fun a b =>
    match min a.val b.val, max a.val b.val with
    | 0, 1 => 2 | 1, 2 => 3 | 2, 3 => 2 | 3, 4 => 0 | 0, 4 => 1 | _, _ => 0
  have hcol4 : HasProperTotalColoring (OddCycle 2) 4 :=
    hasProperTotalColoring_of_sym vc ec (fun a b => by simp [ec, min_comm, max_comm])
      (by decide) (by decide) (by decide)
  have hchi : ChiTotalEq (OddCycle 2) 4 := ⟨hcol4, fun m hm hc => by
    obtain ⟨P, hP⟩ := exists_frac_of_hasProperTotalColoring (OddCycle 2) hc
    have h1 := hlb P; rw [hP] at h1
    have h2 : (m : ℚ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
    linarith⟩
  exact ⟨10 / 3, 4, hfrac, hchi, by norm_num⟩

/-- `C_6`, `C_3 ⊔ C_3`, `K_{2,2,2}` are all Type 1, hence `ZeroRoundingGap`. -/
private theorem c6_zeroRoundingGap : ZeroRoundingGap C6Graph := by
  have hreg : C6Graph.IsRegularOfDegree 2 := fun v => by revert v; decide
  refine zeroRoundingGap_of_regular_type1 hreg ?_
  rw [IsType1, hreg.maxDegree_eq]
  let vc : Fin 6 → Fin 3 := fun i => ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩
  let ec : Fin 6 → Fin 6 → Fin 3 := fun a b =>
    if (a.val + 1) % 6 = b.val then ⟨(a.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
    else if (b.val + 1) % 6 = a.val then ⟨(b.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
    else 0
  exact hasProperTotalColoring_of_sym vc ec (by decide) (by decide) (by decide) (by decide)

private theorem c3uc3_zeroRoundingGap : ZeroRoundingGap C3uC3Graph := by
  have hreg : C3uC3Graph.IsRegularOfDegree 2 := fun v => by revert v; decide
  refine zeroRoundingGap_of_regular_type1 hreg ?_
  rw [IsType1, hreg.maxDegree_eq]
  let vc : Fin 6 → Fin 3 := fun i => ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩
  let ec : Fin 6 → Fin 6 → Fin 3 := fun a b => ⟨(3 - a.val % 3 - b.val % 3) % 3, Nat.mod_lt _ (by omega)⟩
  exact hasProperTotalColoring_of_sym vc ec (by decide) (by decide) (by decide) (by decide)

private theorem k222_zeroRoundingGap : ZeroRoundingGap K222Graph := by
  have hreg : K222Graph.IsRegularOfDegree 4 := fun v => by revert v; decide
  refine zeroRoundingGap_of_regular_type1 hreg ?_
  rw [IsType1, hreg.maxDegree_eq]
  let vc : Fin 6 → Fin 5 := ![0, 0, 1, 1, 2, 2]
  let ec : Fin 6 → Fin 6 → Fin 5 := fun a b =>
    match min a.val b.val, max a.val b.val with
    | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 1 | 0, 5 => 4
    | 1, 2 => 4 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 1
    | 2, 4 => 0 | 2, 5 => 3 | 3, 4 => 4 | 3, 5 => 0 | _, _ => 0
  exact hasProperTotalColoring_of_sym vc ec (fun a b => by simp [ec, min_comm, max_comm])
    (by decide) (by decide) (by decide)

/-- `C_7 = OddCycle 3` has `χ_f'' = 7/2`, `χ'' = 4`, `ZeroRoundingGap`. -/
private theorem c7_zeroRoundingGap : ZeroRoundingGap (OddCycle 3) := by
  have hlb := n7_all_six_regular_zero_lp_gap.2.1
  let rot7 : Fin 7 → Fin 7 → Fin 7 := fun k i => ⟨(i.val + k.val) % 7, Nat.mod_lt _ (by omega)⟩
  let e7 : Fin 7 → (OddCycle 3).edgeSet := fun i =>
    ⟨s(i, ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩), by fin_cases i <;> decide⟩
  let fam : Fin 7 → Finset (TotalElem (OddCycle 3)) := fun k =>
    {Sum.inl (rot7 k 0), Sum.inl (rot7 k 2), Sum.inr (e7 (rot7 k 3)), Sum.inr (e7 (rot7 k 5))}
  have hfam_ind : ∀ k, IsTotalIndep (OddCycle 3) (fam k) := by
    intro k x hx y hy
    simp only [fam, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals
      try (dsimp only [TotalGraph, totalAdj, OddCycle, rot7, e7]; revert k; decide)
      try (dsimp only [TotalGraph, totalAdj, rot7, e7]; rw [Sym2.mem_iff]; revert k; decide)
      try (rintro ⟨hne, v, hv1, hv2⟩; first | exact hne rfl | (dsimp only [rot7, e7] at hv1 hv2; rw [Sym2.mem_iff] at hv1 hv2; revert k v; decide))
  have hcov : ∀ x : TotalElem (OddCycle 3), (1 : ℚ) ≤ ∑ k : Fin 7, if x ∈ fam k then (1 / 2 : ℚ) else 0 := by
    have hcnt : ∀ x : TotalElem (OddCycle 3), 2 ≤ (Finset.univ.filter (fun k : Fin 7 => x ∈ fam k)).card := by
      intro x
      cases x with
      | inl v =>
        let k1 : Fin 7 := ⟨(v.val + 5) % 7, Nat.mod_lt _ (by omega)⟩
        have hne : v ≠ k1 := by fin_cases v <;> decide
        have hsub : ({v, k1} : Finset (Fin 7)) ⊆ Finset.univ.filter (fun k : Fin 7 => Sum.inl v ∈ fam k) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hk with hk | hk
          · rw [hk]; simp only [fam, Finset.mem_insert, Finset.mem_singleton]; left; congr 1; fin_cases v <;> decide
          · rw [hk]; simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; left; congr 1; fin_cases v <;> decide
        exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
      | inr e =>
        have hEdge : ∀ i : Fin 7, 2 ≤ (Finset.univ.filter (fun k : Fin 7 => Sum.inr (e7 i) ∈ fam k)).card := by
          intro i
          let k1 : Fin 7 := ⟨(i.val + 4) % 7, Nat.mod_lt _ (by omega)⟩
          let k2 : Fin 7 := ⟨(i.val + 2) % 7, Nat.mod_lt _ (by omega)⟩
          have hne : k1 ≠ k2 := by fin_cases i <;> decide
          have hsub : ({k1, k2} : Finset (Fin 7)) ⊆ Finset.univ.filter (fun k : Fin 7 => Sum.inr (e7 i) ∈ fam k) := by
            intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hk with hk | hk
            · rw [hk]; simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; right; left
              have : rot7 k1 3 = i := by fin_cases i <;> decide
              rw [this]
            · rw [hk]; simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; right; right
              have : rot7 k2 5 = i := by fin_cases i <;> decide
              rw [this]
          exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
        rcases e with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ a b =>
          have hcls : ∀ u v : Fin 7, (OddCycle 3).Adj u v →
              v = ⟨(u.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ ∨ u = ⟨(v.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ := by decide
          rcases hcls a b hes with rfl | rfl
          · exact hEdge a
          · have heq : (⟨s(⟨(b.val + 1) % 7, Nat.mod_lt _ (by omega)⟩, b), hes⟩ : (OddCycle 3).edgeSet) = e7 b :=
              Subtype.ext Sym2.eq_swap
            rw [heq]; exact hEdge b
    intro x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : (2 : ℚ) ≤ ((Finset.univ.filter (fun k : Fin 7 => x ∈ fam k)).card : ℚ) := by exact_mod_cast hcnt x
    linarith
  let P7 := FractionalTotalColoring.ofIndexed (OddCycle 3) fam (fun _ => 1 / 2)
    (fun _ => by norm_num) hfam_ind hcov
  have hP7_wt : P7.totalWeight = 7 / 2 := by
    rw [FractionalTotalColoring.totalWeight_ofIndexed]; simp [Finset.sum_const]; norm_num
  have hfrac : FracTotalEq (OddCycle 3) (7 / 2) := ⟨⟨P7, hP7_wt⟩, hlb⟩
  let vc : Fin 7 → Fin 4 := ![0, 1, 0, 1, 0, 1, 2]
  let ec : Fin 7 → Fin 7 → Fin 4 := fun a b =>
    match min a.val b.val, max a.val b.val with
    | 0, 1 => 2 | 1, 2 => 3 | 2, 3 => 2 | 3, 4 => 3 | 4, 5 => 2 | 5, 6 => 0 | 0, 6 => 1 | _, _ => 0
  have hcol4 : HasProperTotalColoring (OddCycle 3) 4 :=
    hasProperTotalColoring_of_sym vc ec (fun a b => by simp [ec, min_comm, max_comm])
      (by decide) (by decide) (by decide)
  have hchi : ChiTotalEq (OddCycle 3) 4 := ⟨hcol4, fun m hm hc => by
    obtain ⟨P, hP⟩ := exists_frac_of_hasProperTotalColoring (OddCycle 3) hc
    have h1 := hlb P; rw [hP] at h1
    have h2 : (m : ℚ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
    linarith⟩
  exact ⟨7 / 2, 4, hfrac, hchi, by norm_num⟩

/-- `C3uC4` has `χ_f'' = 4`, `χ'' = 4`, `ZeroRoundingGap`. -/
private theorem c3uc4_zeroRoundingGap : ZeroRoundingGap C3uC4 := by
  have hlb := n7_all_six_regular_zero_lp_gap.2.2.1
  let vc : Fin 7 → Fin 4 := ![0, 1, 2, 0, 1, 0, 1]
  let ec : Fin 7 → Fin 7 → Fin 4 := fun a b =>
    match min a.val b.val, max a.val b.val with
    | 0, 1 => 2 | 1, 2 => 0 | 0, 2 => 1
    | 3, 4 => 2 | 4, 5 => 3 | 5, 6 => 2 | 3, 6 => 3 | _, _ => 0
  have hcol4 : HasProperTotalColoring C3uC4 4 :=
    hasProperTotalColoring_of_sym vc ec (fun a b => by simp [ec, min_comm, max_comm])
      (by decide) (by decide) (by decide)
  have hfrac : FracTotalEq C3uC4 4 := by
    refine ⟨?_, hlb⟩
    obtain ⟨P, hP⟩ := exists_frac_of_hasProperTotalColoring C3uC4 hcol4
    exact ⟨P, by simpa using hP⟩
  have hchi : ChiTotalEq C3uC4 4 := ⟨hcol4, fun m hm hc => by
    obtain ⟨P, hP⟩ := exists_frac_of_hasProperTotalColoring C3uC4 hc
    have h1 := hlb P; rw [hP] at h1
    have h2 : (m : ℚ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
    linarith⟩
  exact ⟨4, 4, hfrac, hchi, by norm_num⟩

/-- `CompC7` has `χ_f'' = 21/4`, `χ'' = 6`, `ZeroRoundingGap`. -/
private theorem compC7_zeroRoundingGap : ZeroRoundingGap CompC7 := by
  have hlb := n7_all_six_regular_zero_lp_gap.2.2.2.1
  let rot7 : Fin 7 → Fin 7 → Fin 7 := fun k i => ⟨(i.val + k.val) % 7, Nat.mod_lt _ (by omega)⟩
  let ed2 : Fin 7 → CompC7.edgeSet := fun i =>
    ⟨s(i, ⟨(i.val + 2) % 7, Nat.mod_lt _ (by omega)⟩), by fin_cases i <;> decide⟩
  let ed3 : Fin 7 → CompC7.edgeSet := fun i =>
    ⟨s(i, ⟨(i.val + 3) % 7, Nat.mod_lt _ (by omega)⟩), by fin_cases i <;> decide⟩
  let fam : Fin 7 × Fin 3 → Finset (TotalElem CompC7) := fun p =>
    match p.2 with
    | 0 => {Sum.inl (rot7 p.1 0), Sum.inl (rot7 p.1 1), Sum.inr (ed2 (rot7 p.1 2)), Sum.inr (ed2 (rot7 p.1 3))}
    | 1 => {Sum.inl (rot7 p.1 0), Sum.inr (ed3 (rot7 p.1 1)), Sum.inr (ed3 (rot7 p.1 2)), Sum.inr (ed3 (rot7 p.1 3))}
    | 2 => {Sum.inl (rot7 p.1 0), Sum.inr (ed2 (rot7 p.1 1)), Sum.inr (ed2 (rot7 p.1 4)), Sum.inr (ed3 (rot7 p.1 2))}
  have hfam_ind : ∀ p, IsTotalIndep CompC7 (fam p) := by
    rintro ⟨k, m⟩ x hx y hy
    fin_cases m <;> simp only [fam, Finset.mem_insert, Finset.mem_singleton] at hx hy <;>
    (rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl)
    all_goals
      try (dsimp only [TotalGraph, totalAdj, CompC7, rot7, ed2, ed3]; revert k; decide)
      try (dsimp only [TotalGraph, totalAdj, rot7, ed2, ed3]; rw [Sym2.mem_iff]; revert k; decide)
      try (rintro ⟨hne, v, hv1, hv2⟩; first | exact hne rfl | (dsimp only [rot7, ed2, ed3] at hv1 hv2; rw [Sym2.mem_iff] at hv1 hv2; revert k v; decide))
  have hcov : ∀ x : TotalElem CompC7, (1 : ℚ) ≤ ∑ p : Fin 7 × Fin 3, if x ∈ fam p then (1 / 4 : ℚ) else 0 := by
    have hcnt : ∀ x : TotalElem CompC7, 4 ≤ (Finset.univ.filter (fun p : Fin 7 × Fin 3 => x ∈ fam p)).card := by
      intro x
      cases x with
      | inl v =>
        let k1 : Fin 7 := ⟨(v.val + 6) % 7, Nat.mod_lt _ (by omega)⟩
        let S : Finset (Fin 7 × Fin 3) := {(v, 0), (k1, 0), (v, 1), (v, 2)}
        have hScard : S.card = 4 := by
          have h1 : (v, (0 : Fin 3)) ≠ (k1, 0) := fun h => by
            have hv := congrArg (fun p => p.1.val) h; dsimp [k1] at hv; fin_cases v <;> simp at hv
          rw [Finset.card_insert_of_notMem (by simp [h1]), Finset.card_insert_of_notMem (by simp),
              Finset.card_pair (by simp)]
        have hsub : S ⊆ Finset.univ.filter (fun p : Fin 7 × Fin 3 => Sum.inl v ∈ fam p) := by
          intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hp with rfl | rfl | rfl | rfl
          · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; left; congr 1; fin_cases v <;> decide
          · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; left; congr 1; fin_cases v <;> decide
          · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; left; congr 1; fin_cases v <;> decide
          · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; left; congr 1; fin_cases v <;> decide
        exact hScard ▸ Finset.card_le_card hsub
      | inr e =>
        have hEd2 : ∀ i : Fin 7, 4 ≤ (Finset.univ.filter (fun p : Fin 7 × Fin 3 => Sum.inr (ed2 i) ∈ fam p)).card := by
          intro i
          let k1 : Fin 7 := ⟨(i.val + 5) % 7, Nat.mod_lt _ (by omega)⟩
          let k2 : Fin 7 := ⟨(i.val + 4) % 7, Nat.mod_lt _ (by omega)⟩
          let k3 : Fin 7 := ⟨(i.val + 6) % 7, Nat.mod_lt _ (by omega)⟩
          let k4 : Fin 7 := ⟨(i.val + 3) % 7, Nat.mod_lt _ (by omega)⟩
          let S : Finset (Fin 7 × Fin 3) := {(k1, 0), (k2, 0), (k3, 2), (k4, 2)}
          have hScard : S.card = 4 := by
            have h12 : (k1, (0 : Fin 3)) ≠ (k2, 0) := fun h => by
              have hv := congrArg (fun p => p.1.val) h; dsimp [k1, k2] at hv; fin_cases i <;> simp at hv
            have h34 : (k3, (2 : Fin 3)) ≠ (k4, 2) := fun h => by
              have hv := congrArg (fun p => p.1.val) h; dsimp [k3, k4] at hv; fin_cases i <;> simp at hv
            rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_insert_of_notMem (by simp),
                Finset.card_pair h34]
          have hsub : S ⊆ Finset.univ.filter (fun p : Fin 7 × Fin 3 => Sum.inr (ed2 i) ∈ fam p) := by
            intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hp with rfl | rfl | rfl | rfl
            · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; right; left
              have : rot7 k1 2 = i := by fin_cases i <;> decide
              rw [this]
            · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; right; right
              have : rot7 k2 3 = i := by fin_cases i <;> decide
              rw [this]
            · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; left
              have : rot7 k3 1 = i := by fin_cases i <;> decide
              rw [this]
            · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; right; left
              have : rot7 k4 4 = i := by fin_cases i <;> decide
              rw [this]
          exact hScard ▸ Finset.card_le_card hsub
        have hEd3 : ∀ i : Fin 7, 4 ≤ (Finset.univ.filter (fun p : Fin 7 × Fin 3 => Sum.inr (ed3 i) ∈ fam p)).card := by
          intro i
          let k1 : Fin 7 := ⟨(i.val + 6) % 7, Nat.mod_lt _ (by omega)⟩
          let k2 : Fin 7 := ⟨(i.val + 5) % 7, Nat.mod_lt _ (by omega)⟩
          let k3 : Fin 7 := ⟨(i.val + 4) % 7, Nat.mod_lt _ (by omega)⟩
          let S : Finset (Fin 7 × Fin 3) := {(k1, 1), (k2, 1), (k3, 1), (k2, 2)}
          have hScard : S.card = 4 := by
            have h12 : (k1, (1 : Fin 3)) ≠ (k2, 1) := fun h => by
              have hv := congrArg (fun p => p.1.val) h; dsimp [k1, k2] at hv; fin_cases i <;> simp at hv
            have h13 : (k1, (1 : Fin 3)) ≠ (k3, 1) := fun h => by
              have hv := congrArg (fun p => p.1.val) h; dsimp [k1, k3] at hv; fin_cases i <;> simp at hv
            have h23 : (k2, (1 : Fin 3)) ≠ (k3, 1) := fun h => by
              have hv := congrArg (fun p => p.1.val) h; dsimp [k2, k3] at hv; fin_cases i <;> simp at hv
            rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_insert_of_notMem (by simp [h23]),
                Finset.card_pair (by simp)]
          have hsub : S ⊆ Finset.univ.filter (fun p : Fin 7 × Fin 3 => Sum.inr (ed3 i) ∈ fam p) := by
            intro p hp; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hp with rfl | rfl | rfl | rfl
            · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; left
              have : rot7 k1 1 = i := by fin_cases i <;> decide
              rw [this]
            · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; right; left
              have : rot7 k2 2 = i := by fin_cases i <;> decide
              rw [this]
            · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; right; right
              have : rot7 k3 3 = i := by fin_cases i <;> decide
              rw [this]
            · simp only [fam, Finset.mem_insert, Finset.mem_singleton]; right; right; right
              have : rot7 k2 2 = i := by fin_cases i <;> decide
              rw [this]
          exact hScard ▸ Finset.card_le_card hsub
        rcases e with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ a b =>
          have hcls : ∀ u v : Fin 7, CompC7.Adj u v →
              v = ⟨(u.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ ∨
              u = ⟨(v.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ ∨
              v = ⟨(u.val + 3) % 7, Nat.mod_lt _ (by omega)⟩ ∨
              u = ⟨(v.val + 3) % 7, Nat.mod_lt _ (by omega)⟩ := by decide
          rcases hcls a b hes with rfl | rfl | rfl | rfl
          · exact hEd2 a
          · have heq : (⟨s(⟨(b.val + 2) % 7, Nat.mod_lt _ (by omega)⟩, b), hes⟩ : CompC7.edgeSet) = ed2 b :=
              Subtype.ext Sym2.eq_swap
            rw [heq]; exact hEd2 b
          · exact hEd3 a
          · have heq : (⟨s(⟨(b.val + 3) % 7, Nat.mod_lt _ (by omega)⟩, b), hes⟩ : CompC7.edgeSet) = ed3 b :=
              Subtype.ext Sym2.eq_swap
            rw [heq]; exact hEd3 b
    intro x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h4 : (4 : ℚ) ≤ ((Finset.univ.filter (fun p : Fin 7 × Fin 3 => x ∈ fam p)).card : ℚ) := by exact_mod_cast hcnt x
    linarith
  let Pc := FractionalTotalColoring.ofIndexed CompC7 fam (fun _ => 1 / 4)
    (fun _ => by norm_num) hfam_ind hcov
  have hPc_wt : Pc.totalWeight = 21 / 4 := by
    rw [FractionalTotalColoring.totalWeight_ofIndexed]; simp [Finset.sum_const]; norm_num
  have hfrac : FracTotalEq CompC7 (21 / 4) := ⟨⟨Pc, hPc_wt⟩, hlb⟩
  let vc : Fin 7 → Fin 6 := ![0, 0, 1, 1, 2, 2, 3]
  let ec : Fin 7 → Fin 7 → Fin 6 := fun a b =>
    match min a.val b.val, max a.val b.val with
    | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 1 | 0, 5 => 4
    | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 5 | 1, 6 => 1
    | 2, 4 => 4 | 2, 5 => 3 | 2, 6 => 0
    | 3, 5 => 0 | 3, 6 => 4 | 4, 6 => 5 | _, _ => 0
  have hcol6 : HasProperTotalColoring CompC7 6 :=
    hasProperTotalColoring_of_sym vc ec (fun a b => by simp [ec, min_comm, max_comm])
      (by decide) (by decide) (by decide)
  have hchi : ChiTotalEq CompC7 6 := ⟨hcol6, fun m hm hc => by
    obtain ⟨P, hP⟩ := exists_frac_of_hasProperTotalColoring CompC7 hc
    have h1 := hlb P; rw [hP] at h1
    have h2 : (m : ℚ) ≤ 5 := by exact_mod_cast (show m ≤ 5 by omega)
    linarith⟩
  exact ⟨21 / 4, 6, hfrac, hchi, by norm_num⟩

/-! ## Section 3: Complete Structural Classification of Regular Graphs on $n \le 7$ Vertices -/

/-- Helper: in any `2`-regular graph, every vertex has 2 distinct neighbors, and given one
neighbor there is a unique other neighbor. -/
private theorem twoReg_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 2) (v : V) :
    ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ ∀ w, G.Adj v w ↔ w = a ∨ w = b := by
  have h2 : (G.neighborFinset v).card = 2 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hG v]
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp h2
  refine ⟨a, b, hab, (G.mem_neighborFinset v a).mp (hpair ▸ Finset.mem_insert_self _ _),
    (G.mem_neighborFinset v b).mp (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), fun w => ?_⟩
  rw [← G.mem_neighborFinset v w, hpair, Finset.mem_insert, Finset.mem_singleton]

/-- Helper: if `S` is a finset of `k` distinct vertices in `Fin n` and `k < n`, pick an element outside `S`. -/
private theorem exists_notMem_of_card_lt {n : ℕ} (S : Finset (Fin n)) (hlt : S.card < n) :
    ∃ x : Fin n, x ∉ S := by
  have hne : (Finset.univ \ S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (Finset.mem_sdiff.mp hx).2⟩

/-- Helper: if `S ⊆ Fin n` has `S.card = n`, then every `x : Fin n` lies in `S`. -/
private theorem mem_of_card_eq {n : ℕ} {S : Finset (Fin n)} (heq : S.card = n) (x : Fin n) :
    x ∈ S := by
  have h := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact heq)
  exact h ▸ Finset.mem_univ x

private theorem not_or2 {α : Type*} {x a b : α} (h1 : x ≠ a) (h2 : x ≠ b) : ¬ (x = a ∨ x = b) :=
  fun h => h.elim h1 h2

private theorem not_or3 {α : Type*} {x a b c : α} (h1 : x ≠ a) (h2 : x ≠ b) (h3 : x ≠ c) :
    ¬ (x = a ∨ x = b ∨ x = c) :=
  fun h => h.elim h1 (fun h' => h'.elim h2 h3)

private theorem or3_comm12 {p q r : Prop} (h : p ∨ q ∨ r) : q ∨ p ∨ r :=
  h.elim (Or.inr ∘ Or.inl) (fun h' => h'.elim Or.inl (Or.inr ∘ Or.inr))

/-- Helper: in any graph `G` with `G.degree v = r`, if `v` has `r` distinct neighbors inside `S`
then EVERY neighbor of `v` lies in `S`. -/
private theorem adj_mem_of_card_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {r : ℕ} (hdeg : G.degree v = r)
    {S : Finset V} (hsub : S ⊆ G.neighborFinset v) (hcard : S.card = r) {w : V} (hw : G.Adj v w) :
    w ∈ S := by
  have heq : S = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, hcard])
  rw [heq]; exact (G.mem_neighborFinset v w).mpr hw

/-- Helper: in `Fin n`, if a vertex `x` has degree `r` and at most `r` vertices are available
as neighbors (i.e. `G.neighborFinset x ⊆ T` and `T.card = r`), then `x` is adjacent to EVERY vertex in `T`. -/
private theorem adj_all_of_sub_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {r : ℕ} (hdeg : G.degree v = r)
    {T : Finset V} (hsub : G.neighborFinset v ⊆ T) (hcard : T.card = r) :
    ∀ w ∈ T, G.Adj v w := by
  have heq : G.neighborFinset v = T :=
    Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, hcard])
  intro w hw; exact (G.mem_neighborFinset v w).mp (heq ▸ hw)

/-- Every `2`-regular graph on `Fin 4` is isomorphic to `CompleteBipartite 2` ($C_4$). -/
private theorem fin4_twoRegular_iso_c4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 2) : Nonempty (G ≃g CompleteBipartite 2) := by
  obtain ⟨v1, v2, h12, h01, h02, hnb0⟩ := twoReg_neighbors hG 0
  have h0_ne1 : (0 : Fin 4) ≠ v1 := G.ne_of_adj h01
  have h0_ne2 : (0 : Fin 4) ≠ v2 := G.ne_of_adj h02
  have hcard3 : ({(0 : Fin 4), v1, v2} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne2]), Finset.card_pair h12]
  obtain ⟨v3, hv3⟩ := exists_notMem_of_card_lt {(0 : Fin 4), v1, v2} (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hv3
  obtain ⟨h30, h31, h32⟩ := hv3
  have hsub3 : G.neighborFinset v3 ⊆ {v1, v2} := by
    intro w hw; have hadj := (G.mem_neighborFinset v3 w).mp hw
    have h4 : ({(0 : Fin 4), v1, v2, v3} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne2, h30.symm]),
          Finset.card_insert_of_notMem (by simp [h12, h31.symm]), Finset.card_pair h32.symm]
    have hw_mem := mem_of_card_eq h4 w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem ⊢
    rcases hw_mem with rfl | rfl | rfl | rfl
    · exact absurd ((hnb0 v3).mp hadj.symm) (by simp [h31, h32])
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hadj (G.loopless.irrefl _)
  have hv3_all := adj_all_of_sub_card (hG v3) hsub3 (Finset.card_pair h12)
  have h31_adj : G.Adj v3 v1 := hv3_all v1 (Finset.mem_insert_self _ _)
  have h32_adj : G.Adj v3 v2 := hv3_all v2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  -- Map Fin 2 ⊕ Fin 2 ≃ Fin 4 via inl 0 ↦ 0, inl 1 ↦ v3, inr 0 ↦ v1, inr 1 ↦ v2
  let eqF : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
    { toFun := fun x => match x with | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
      invFun := fun i => match i with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1
      left_inv := fun x => by rcases x with a | a <;> fin_cases a <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let H4 : SimpleGraph (Fin 4) := SimpleGraph.comap eqF.symm (CompleteBipartite 2)
  have hiso_H4 : H4 ≃g CompleteBipartite 2 :=
    { toEquiv := eqF.symm, map_rel_iff' := fun {_ _} => Iff.rfl }
  have hH4_reg : H4.IsRegularOfDegree 2 := by
    intro v; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (H4.neighborFinset v).card = ((CompleteBipartite 2).neighborFinset (eqF.symm v)).card := by
      refine Finset.card_bij (fun w _ => eqF.symm w) ?_ ?_ ?_
      · intro w hw; exact ((CompleteBipartite 2).mem_neighborFinset _ _).mpr ((H4.mem_neighborFinset _ _).mp hw)
      · intro _ _ _ _ h; exact eqF.symm.injective h
      · intro u hu; exact ⟨eqF u, (H4.mem_neighborFinset _ _).mpr (by simpa [H4] using ((CompleteBipartite 2).mem_neighborFinset _ _).mp hu), eqF.symm_apply_apply u⟩
    rw [hbij, SimpleGraph.card_neighborFinset_eq_degree]
    have hcb : (CompleteBipartite 2).IsRegularOfDegree 2 := fun v => by revert v; decide
    exact hcb (eqF.symm v)
  let p : Fin 4 → Fin 4 := ![0, v3, v1, v2]
  have hp_inj : Function.Injective p := by
    intro a b h; fin_cases a <;> fin_cases b <;>
      simp [p, h0_ne1, h0_ne2, h12, h30, h31, h32, h0_ne1.symm, h0_ne2.symm, h12.symm, h30.symm, h31.symm, h32.symm] at h ⊢
  obtain ⟨e1⟩ := regular_iso_of_le hG hH4_reg p hp_inj (fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [H4, eqF, CompleteBipartite, p] at hij ⊢ <;>
      first | exact h01 | exact h02 | exact h01.symm | exact h02.symm
            | exact h31_adj | exact h32_adj | exact h31_adj.symm | exact h32_adj.symm)
  exact ⟨e1.trans hiso_H4⟩

/-- Every `2`-regular graph on `Fin 5` is isomorphic to `OddCycle 2` ($C_5$). -/
private theorem fin5_twoRegular_iso_c5 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 2) : Nonempty (G ≃g OddCycle 2) := by
  obtain ⟨v1, v4, h14, h01, h04, hnb0⟩ := twoReg_neighbors hG 0
  have h0_ne1 : (0 : Fin 5) ≠ v1 := G.ne_of_adj h01
  have h0_ne4 : (0 : Fin 5) ≠ v4 := G.ne_of_adj h04
  -- Can't have G.Adj v1 v4: the remaining 2 vertices would have max degree 1 inside themselves!
  have hnot14 : ¬ G.Adj v1 v4 := by
    intro h14_adj
    have h3 : ({(0 : Fin 5), v1, v4} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne4]), Finset.card_pair h14]
    obtain ⟨x, hx⟩ := exists_notMem_of_card_lt {(0 : Fin 5), v1, v4} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hx
    have hnb1 : ∀ w, G.Adj v1 w → w = 0 ∨ w = v4 := fun w hw => by
      have h := adj_mem_of_card_sub (hG v1) (S := {(0 : Fin 5), v4})
        (fun z hz => by
          simp at hz; rcases hz with rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr h01.symm
          · exact (G.mem_neighborFinset _ _).mpr h14_adj)
        (Finset.card_pair h0_ne4) hw
      simpa using h
    have hnb4 : ∀ w, G.Adj v4 w → w = 0 ∨ w = v1 := fun w hw => by
      have h := adj_mem_of_card_sub (hG v4) (S := {(0 : Fin 5), v1})
        (fun z hz => by
          simp at hz; rcases hz with rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr h04.symm
          · exact (G.mem_neighborFinset _ _).mpr h14_adj.symm)
        (Finset.card_pair h0_ne1) hw
      simpa using h
    have hsub_x : G.neighborFinset x ⊆ Finset.univ \ {(0 : Fin 5), v1, v4, x} := by
      intro w hw; have hadj := (G.mem_neighborFinset x w).mp hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => G.loopless.irrefl x (h ▸ hadj)⟩
      · subst h; rcases (hnb0 x).mp hadj.symm with rfl | rfl <;> tauto
      · subst h; rcases hnb1 x hadj.symm with rfl | rfl <;> tauto
      · subst h; rcases hnb4 x hadj.symm with rfl | rfl <;> tauto
    have hle := Finset.card_le_card hsub_x
    have h4 : ({(0 : Fin 5), v1, v4, x} : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne4, hx.1.symm]),
          Finset.card_insert_of_notMem (by simp [h14, hx.2.1.symm]), Finset.card_pair hx.2.2.symm]
    rw [SimpleGraph.card_neighborFinset_eq_degree, hG x, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, h4] at hle; omega
  obtain ⟨a, b, hab, h1a, h1b, hnb1⟩ := twoReg_neighbors hG v1
  have hv2_ex : ∃ v2 : Fin 5, G.Adj v1 v2 ∧ v2 ≠ 0 ∧ v2 ≠ v1 ∧ v2 ≠ v4 := by
    rcases (hnb1 0).mp h01.symm with rfl | rfl
    · exact ⟨b, h1b, hab.symm, (G.ne_of_adj h1b).symm, fun h => hnot14 (h ▸ h1b)⟩
    · exact ⟨a, h1a, hab, (G.ne_of_adj h1a).symm, fun h => hnot14 (h ▸ h1a)⟩
  obtain ⟨v2, h12, h20, h21, h24⟩ := hv2_ex
  have hcard4 : ({(0 : Fin 5), v1, v2, v4} : Finset (Fin 5)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h20.symm, h0_ne4]),
        Finset.card_insert_of_notMem (by simp [h21.symm, h14]), Finset.card_pair h24]
  obtain ⟨v3, hv3⟩ := exists_notMem_of_card_lt {(0 : Fin 5), v1, v2, v4} (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hv3
  obtain ⟨h30, h31, h32, h34⟩ := hv3
  have hcard5 : ({(0 : Fin 5), v1, v2, v3, v4} : Finset (Fin 5)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h20.symm, h30.symm, h0_ne4]),
        Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm, h14]),
        Finset.card_insert_of_notMem (by simp [h32.symm, h24]), Finset.card_pair h34]
  have hnb1' : ∀ w, G.Adj v1 w → w = 0 ∨ w = v2 := fun w hw => by
    have := adj_mem_of_card_sub (hG v1) (S := {(0 : Fin 5), v2})
      (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h01.symm; exact (G.mem_neighborFinset _ _).mpr h12)
      (Finset.card_pair h20.symm) hw
    simpa using this
  have hsub3 : G.neighborFinset v3 ⊆ {v2, v4} := by
    intro w hw; have hadj := (G.mem_neighborFinset v3 w).mp hw
    have hmem := mem_of_card_eq hcard5 w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · rcases (hnb0 v3).mp hadj.symm with h | h <;> tauto
    · rcases hnb1' v3 hadj.symm with h | h <;> tauto
    · exact Or.inl rfl
    · exact absurd hadj (G.loopless.irrefl _)
    · exact Or.inr rfl
  have hv3_all := adj_all_of_sub_card (hG v3) hsub3 (Finset.card_pair h24)
  have h23 : G.Adj v2 v3 := (hv3_all v2 (Finset.mem_insert_self _ _)).symm
  have h34_adj : G.Adj v3 v4 := hv3_all v4 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let p : Fin 5 → Fin 5 := ![0, v1, v2, v3, v4]
  have hp_inj : Function.Injective p := by
    intro i j h; fin_cases i <;> fin_cases j <;>
      simp [p, h0_ne1, h0_ne4, h14, h20, h21, h24, h30, h31, h32, h34,
        h0_ne1.symm, h0_ne4.symm, h14.symm, h20.symm, h21.symm, h24.symm, h30.symm, h31.symm, h32.symm, h34.symm] at h ⊢
  exact regular_iso_of_le hG (fun v => by revert v; decide : (OddCycle 2).IsRegularOfDegree 2) p hp_inj (fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [OddCycle, p] at hij ⊢ <;>
      first | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm
            | exact h34_adj | exact h34_adj.symm | exact h04 | exact h04.symm)

/-- Every `1`-regular graph on `Fin 6` is isomorphic to `K222Graphᶜ` ($3K_2$). -/
private theorem fin6_oneRegular_iso_threeK2 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 1) : Nonempty (G ≃g K222Graphᶜ) := by
  have hnb : ∀ v : Fin 6, ∃ w : Fin 6, G.Adj v w ∧ ∀ z, G.Adj v z → z = w := fun v => by
    have h1 : (G.neighborFinset v).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hG v]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    exact ⟨w, (G.mem_neighborFinset v w).mp (hw ▸ Finset.mem_singleton_self w),
      fun z hz => Finset.mem_singleton.mp (hw ▸ (G.mem_neighborFinset v z).mpr hz)⟩
  obtain ⟨v1, h01, h0u⟩ := hnb 0
  have h0_ne1 : (0 : Fin 6) ≠ v1 := G.ne_of_adj h01
  have hcard2 : ({(0 : Fin 6), v1} : Finset (Fin 6)).card = 2 := Finset.card_pair h0_ne1
  obtain ⟨v2, hv2⟩ := exists_notMem_of_card_lt {(0 : Fin 6), v1} (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hv2
  obtain ⟨v3, h23, h2u⟩ := hnb v2
  have h2_ne3 : v2 ≠ v3 := G.ne_of_adj h23
  have h3_ne0 : v3 ≠ 0 := fun h => hv2.2 (h0u v2 (h ▸ h23.symm))
  have h3_ne1 : v3 ≠ v1 := fun h => hv2.1 ((hnb v1).choose_spec.2 v2 (h ▸ h23.symm) |>.trans ((hnb v1).choose_spec.2 0 h01.symm).symm)
  have hcard4 : ({(0 : Fin 6), v1, v2, v3} : Finset (Fin 6)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h0_ne1, hv2.1.symm, h3_ne0.symm]),
        Finset.card_insert_of_notMem (by simp [hv2.2.symm, h3_ne1.symm]), Finset.card_pair h2_ne3]
  obtain ⟨v4, hv4⟩ := exists_notMem_of_card_lt {(0 : Fin 6), v1, v2, v3} (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hv4
  obtain ⟨v5, h45, _⟩ := hnb v4
  have h4_ne5 : v4 ≠ v5 := G.ne_of_adj h45
  have h5_ne0 : v5 ≠ 0 := fun h => hv4.2.1 (h0u v4 (h ▸ h45.symm))
  have h5_ne1 : v5 ≠ v1 := fun h => hv4.1 ((hnb v1).choose_spec.2 v4 (h ▸ h45.symm) |>.trans ((hnb v1).choose_spec.2 0 h01.symm).symm)
  have h5_ne2 : v5 ≠ v2 := fun h => hv4.2.2.2 (h2u v4 (h ▸ h45.symm))
  have h5_ne3 : v5 ≠ v3 := fun h => hv4.2.2.1 ((hnb v3).choose_spec.2 v4 (h ▸ h45.symm) |>.trans ((hnb v3).choose_spec.2 v2 h23.symm).symm)
  let p : Fin 6 → Fin 6 := ![0, v1, v2, v3, v4, v5]
  have hp_inj : Function.Injective p := by
    intro i j h; fin_cases i <;> fin_cases j <;>
      simp [p, h0_ne1, hv2.1, hv2.2, h2_ne3, h3_ne0, h3_ne1, hv4.1, hv4.2.1, hv4.2.2.1, hv4.2.2.2,
        h4_ne5, h5_ne0, h5_ne1, h5_ne2, h5_ne3,
        h0_ne1.symm, hv2.1.symm, hv2.2.symm, h2_ne3.symm, h3_ne0.symm, h3_ne1.symm,
        hv4.1.symm, hv4.2.1.symm, hv4.2.2.1.symm, hv4.2.2.2.symm,
        h4_ne5.symm, h5_ne0.symm, h5_ne1.symm, h5_ne2.symm, h5_ne3.symm] at h ⊢
  exact regular_iso_of_le hG (fun v => by revert v; decide : K222Graphᶜ.IsRegularOfDegree 1) p hp_inj (fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [K222Graph, p] at hij ⊢ <;>
      first | exact h01 | exact h01.symm | exact h23 | exact h23.symm | exact h45 | exact h45.symm)

/-- Every `2`-regular graph on `Fin 6` is isomorphic to `C6Graph` or `C3uC3Graph`. -/
private theorem fin6_twoRegular_classify (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 2) :
    Nonempty (G ≃g C6Graph) ∨ Nonempty (G ≃g C3uC3Graph) := by
  obtain ⟨v1, v5, h15, h01, h05, hnb0⟩ := twoReg_neighbors hG 0
  have h0_ne1 : (0 : Fin 6) ≠ v1 := G.ne_of_adj h01
  have h0_ne5 : (0 : Fin 6) ≠ v5 := G.ne_of_adj h05
  by_cases h15_adj : G.Adj v1 v5
  · -- Triangle {0, v1, v5}: remaining 3 vertices form a triangle -> C3uC3Graph
    right
    have hnb1 : ∀ w, G.Adj v1 w → w = 0 ∨ w = v5 := fun w hw => by
      simpa using adj_mem_of_card_sub (hG v1) (S := {(0 : Fin 6), v5})
        (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h01.symm; exact (G.mem_neighborFinset _ _).mpr h15_adj)
        (Finset.card_pair h0_ne5) hw
    have hnb5 : ∀ w, G.Adj v5 w → w = 0 ∨ w = v1 := fun w hw => by
      simpa using adj_mem_of_card_sub (hG v5) (S := {(0 : Fin 6), v1})
        (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h05.symm; exact (G.mem_neighborFinset _ _).mpr h15_adj.symm)
        (Finset.card_pair h0_ne1) hw
    have hcard3 : ({(0 : Fin 6), v1, v5} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne5]), Finset.card_pair h15]
    obtain ⟨w0, hw0⟩ := exists_notMem_of_card_lt {(0 : Fin 6), v1, v5} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw0
    have hcard4 : ({(0 : Fin 6), v1, v5, w0} : Finset (Fin 6)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne5, hw0.1.symm]),
          Finset.card_insert_of_notMem (by simp [h15, hw0.2.1.symm]), Finset.card_pair hw0.2.2.symm]
    obtain ⟨w1, hw1⟩ := exists_notMem_of_card_lt {(0 : Fin 6), v1, v5, w0} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw1
    have hcard5 : ({(0 : Fin 6), v1, v5, w0, w1} : Finset (Fin 6)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne5, hw0.1.symm, hw1.1.symm]),
          Finset.card_insert_of_notMem (by simp [h15, hw0.2.1.symm, hw1.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hw0.2.2.symm, hw1.2.2.1.symm]), Finset.card_pair hw1.2.2.2.symm]
    obtain ⟨w2, hw2⟩ := exists_notMem_of_card_lt {(0 : Fin 6), v1, v5, w0, w1} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hw2
    have hcard6 : ({(0 : Fin 6), v1, v5, w0, w1, w2} : Finset (Fin 6)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne5, hw0.1.symm, hw1.1.symm, hw2.1.symm]),
          Finset.card_insert_of_notMem (by simp [h15, hw0.2.1.symm, hw1.2.1.symm, hw2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hw0.2.2.symm, hw1.2.2.1.symm, hw2.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hw1.2.2.2.symm, hw2.2.2.2.1.symm]), Finset.card_pair hw2.2.2.2.2.symm]
    have hdisj_w : ∀ u ∈ ({w0, w1, w2} : Finset (Fin 6)), u ≠ 0 ∧ u ≠ v1 ∧ u ≠ v5 := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨hw0.1, hw0.2.1, hw0.2.2⟩
      · exact ⟨hw1.1, hw1.2.1, hw1.2.2.1⟩
      · exact ⟨hw2.1, hw2.2.1, hw2.2.2.1⟩
    have hno_tri : ∀ u, u ∈ ({w0, w1, w2} : Finset (Fin 6)) → ∀ z, G.Adj u z → z ∈ ({w0, w1, w2} : Finset (Fin 6)) := by
      intro u hu z huz
      have hu_out := hdisj_w u hu
      have hmem := mem_of_card_eq hcard6 z
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ((hnb0 u).mp huz.symm) (not_or2 hu_out.2.1 hu_out.2.2)
      · exact absurd (hnb1 u huz.symm) (not_or2 hu_out.1 hu_out.2.2)
      · exact absurd (hnb5 u huz.symm) (not_or2 hu_out.1 hu_out.2.1)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hw0_all := adj_all_of_sub_card (hG w0) (T := {w1, w2}) (fun z hz => by
      have hadj := (G.mem_neighborFinset w0 z).mp hz
      have h := hno_tri w0 (by simp) z hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl; exact absurd hadj (G.loopless.irrefl _); exact Or.inl rfl; exact Or.inr rfl)
      (Finset.card_pair hw2.2.2.2.2.symm)
    have hw1_all := adj_all_of_sub_card (hG w1) (T := {w0, w2}) (fun z hz => by
      have hadj := (G.mem_neighborFinset w1 z).mp hz
      have h := hno_tri w1 (by simp) z hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact absurd hadj (G.loopless.irrefl _); exact Or.inr rfl)
      (Finset.card_pair hw2.2.2.2.1.symm)
    have hw01 : G.Adj w0 w1 := hw0_all w1 (by simp)
    have hw02 : G.Adj w0 w2 := hw0_all w2 (by simp)
    have hw12 : G.Adj w1 w2 := hw1_all w2 (by simp)
    let p : Fin 6 → Fin 6 := ![0, v1, v5, w0, w1, w2]
    have hp_inj : Function.Injective p := by
      intro i j h; fin_cases i <;> fin_cases j <;>
        simp [p, h0_ne1, h0_ne5, h15, hw0.1, hw0.2.1, hw0.2.2, hw1.1, hw1.2.1, hw1.2.2.1, hw1.2.2.2,
          hw2.1, hw2.2.1, hw2.2.2.1, hw2.2.2.2.1, hw2.2.2.2.2,
          h0_ne1.symm, h0_ne5.symm, h15.symm, hw0.1.symm, hw0.2.1.symm, hw0.2.2.symm,
          hw1.1.symm, hw1.2.1.symm, hw1.2.2.1.symm, hw1.2.2.2.symm,
          hw2.1.symm, hw2.2.1.symm, hw2.2.2.1.symm, hw2.2.2.2.1.symm, hw2.2.2.2.2.symm] at h ⊢
    exact regular_iso_of_le hG (fun v => by revert v; decide : C3uC3Graph.IsRegularOfDegree 2) p hp_inj (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [C3uC3Graph, p] at hij ⊢ <;>
        first | exact h01 | exact h01.symm | exact h05 | exact h05.symm | exact h15_adj | exact h15_adj.symm
              | exact hw01 | exact hw01.symm | exact hw02 | exact hw02.symm | exact hw12 | exact hw12.symm)
  · -- No triangle at 0 -> must be C6Graph!
    left
    obtain ⟨a, b, hab, h1a, h1b, hnb1⟩ := twoReg_neighbors hG v1
    have hv2_ex : ∃ v2 : Fin 6, G.Adj v1 v2 ∧ v2 ≠ 0 ∧ v2 ≠ v1 ∧ v2 ≠ v5 := by
      rcases (hnb1 0).mp h01.symm with rfl | rfl
      · exact ⟨b, h1b, hab.symm, (G.ne_of_adj h1b).symm, fun h => h15_adj (h ▸ h1b)⟩
      · exact ⟨a, h1a, hab, (G.ne_of_adj h1a).symm, fun h => h15_adj (h ▸ h1a)⟩
    obtain ⟨v2, h12, h20, h21, h25⟩ := hv2_ex
    have hnb1' : ∀ w, G.Adj v1 w → w = 0 ∨ w = v2 := fun w hw => by
      simpa using adj_mem_of_card_sub (hG v1) (S := {(0 : Fin 6), v2})
        (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h01.symm; exact (G.mem_neighborFinset _ _).mpr h12)
        (Finset.card_pair h20.symm) hw
    -- Can't have G.Adj v2 v5 (else {0, v1, v2, v5} is a C_4 leaving 2 vertices of degree ≤ 1!)
    have hnot25 : ¬ G.Adj v2 v5 := by
      intro h25_adj
      have hnb2' : ∀ w, G.Adj v2 w → w = v1 ∨ w = v5 := fun w hw => by
        simpa using adj_mem_of_card_sub (hG v2) (S := {v1, v5})
          (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h12.symm; exact (G.mem_neighborFinset _ _).mpr h25_adj)
          (Finset.card_pair h15) hw
      have hnb5' : ∀ w, G.Adj v5 w → w = 0 ∨ w = v2 := fun w hw => by
        simpa using adj_mem_of_card_sub (hG v5) (S := {(0 : Fin 6), v2})
          (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h05.symm; exact (G.mem_neighborFinset _ _).mpr h25_adj.symm)
          (Finset.card_pair h20.symm) hw
      have hcard4 : ({(0 : Fin 6), v1, v2, v5} : Finset (Fin 6)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h20.symm, h0_ne5]),
            Finset.card_insert_of_notMem (by simp [h21.symm, h15]), Finset.card_pair h25]
      obtain ⟨x, hx⟩ := exists_notMem_of_card_lt {(0 : Fin 6), v1, v2, v5} (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hx
      have hsub_x : G.neighborFinset x ⊆ Finset.univ \ {(0 : Fin 6), v1, v2, v5, x} := by
        intro w hw; have hadj := (G.mem_neighborFinset x w).mp hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => G.loopless.irrefl x (h ▸ hadj)⟩
        · subst h; rcases (hnb0 x).mp hadj.symm with rfl | rfl <;> tauto
        · subst h; rcases hnb1' x hadj.symm with rfl | rfl <;> tauto
        · subst h; rcases hnb2' x hadj.symm with rfl | rfl <;> tauto
        · subst h; rcases hnb5' x hadj.symm with rfl | rfl <;> tauto
      have hle := Finset.card_le_card hsub_x
      have h5 : ({(0 : Fin 6), v1, v2, v5, x} : Finset (Fin 6)).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h20.symm, h0_ne5, hx.1.symm]),
            Finset.card_insert_of_notMem (by simp [h21.symm, h15, hx.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [h25, hx.2.2.1.symm]), Finset.card_pair hx.2.2.2.symm]
      rw [SimpleGraph.card_neighborFinset_eq_degree, hG x, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, h5] at hle; omega
    obtain ⟨c, d, hcd, h2c, h2d, hnb2⟩ := twoReg_neighbors hG v2
    have hv3_ex : ∃ v3 : Fin 6, G.Adj v2 v3 ∧ v3 ≠ 0 ∧ v3 ≠ v1 ∧ v3 ≠ v2 ∧ v3 ≠ v5 := by
      rcases (hnb2 v1).mp h12.symm with rfl | rfl
      · exact ⟨d, h2d, fun h => by rcases (hnb0 v2).mp (h ▸ h2d.symm) with rfl | rfl <;> tauto,
          hcd.symm, (G.ne_of_adj h2d).symm, fun h => hnot25 (h ▸ h2d)⟩
      · exact ⟨c, h2c, fun h => by rcases (hnb0 v2).mp (h ▸ h2c.symm) with rfl | rfl <;> tauto,
          hcd, (G.ne_of_adj h2c).symm, fun h => hnot25 (h ▸ h2c)⟩
    obtain ⟨v3, h23, h30, h31, h32, h35⟩ := hv3_ex
    have hnb2' : ∀ w, G.Adj v2 w → w = v1 ∨ w = v3 := fun w hw => by
      simpa using adj_mem_of_card_sub (hG v2) (S := {v1, v3})
        (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h12.symm; exact (G.mem_neighborFinset _ _).mpr h23)
        (Finset.card_pair h31.symm) hw
    have hcard5 : ({(0 : Fin 6), v1, v2, v3, v5} : Finset (Fin 6)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h20.symm, h30.symm, h0_ne5]),
          Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm, h15]),
          Finset.card_insert_of_notMem (by simp [h32.symm, h25]), Finset.card_pair h35]
    obtain ⟨v4, hv4⟩ := exists_notMem_of_card_lt {(0 : Fin 6), v1, v2, v3, v5} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hv4
    obtain ⟨h40, h41, h42, h43, h45⟩ := hv4
    have hcard6 : ({(0 : Fin 6), v1, v2, v3, v4, v5} : Finset (Fin 6)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h20.symm, h30.symm, h40.symm, h0_ne5]),
          Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm, h41.symm, h15]),
          Finset.card_insert_of_notMem (by simp [h32.symm, h42.symm, h25]),
          Finset.card_insert_of_notMem (by simp [h43.symm, h35]), Finset.card_pair h45]
    have hsub4 : G.neighborFinset v4 ⊆ {v3, v5} := by
      intro w hw; have hadj := (G.mem_neighborFinset v4 w).mp hw
      have hmem := mem_of_card_eq hcard6 w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ((hnb0 v4).mp hadj.symm) (not_or2 h41 h45)
      · exact absurd (hnb1' v4 hadj.symm) (not_or2 h40 h42)
      · exact absurd (hnb2' v4 hadj.symm) (not_or2 h41 h43)
      · exact Or.inl rfl
      · exact absurd hadj (G.loopless.irrefl _)
      · exact Or.inr rfl
    have hv4_all := adj_all_of_sub_card (hG v4) hsub4 (Finset.card_pair h35)
    have h34 : G.Adj v3 v4 := (hv4_all v3 (by simp)).symm
    have h45_adj : G.Adj v4 v5 := hv4_all v5 (by simp)
    let p : Fin 6 → Fin 6 := ![0, v1, v2, v3, v4, v5]
    have hp_inj : Function.Injective p := by
      intro i j h; fin_cases i <;> fin_cases j <;>
        simp [p, h0_ne1, h0_ne5, h15, h20, h21, h25, h30, h31, h32, h35, h40, h41, h42, h43, h45,
          h0_ne1.symm, h0_ne5.symm, h15.symm, h20.symm, h21.symm, h25.symm,
          h30.symm, h31.symm, h32.symm, h35.symm, h40.symm, h41.symm, h42.symm, h43.symm, h45.symm] at h ⊢
    exact regular_iso_of_le hG (fun v => by revert v; decide : C6Graph.IsRegularOfDegree 2) p hp_inj (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [C6Graph, p] at hij ⊢ <;>
        first | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm
              | exact h34 | exact h34.symm | exact h45_adj | exact h45_adj.symm | exact h05 | exact h05.symm)

/-- Every `3`-regular graph on `Fin 6` is isomorphic to `CompleteBipartite 3` ($K_{3,3}$) or
`PrismGraph 3` ($Y_3$). -/
private theorem fin6_threeRegular_classify (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) :
    Nonempty (G ≃g CompleteBipartite 3) ∨ Nonempty (G ≃g PrismGraph 3) := by
  by_cases htri : ∃ a b c : Fin 6, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c
  · -- Has a triangle {a, b, c} -> each has 1 neighbor outside {a, b, c};
    -- they must be pairwise distinct (if 2 share a neighbor x, remaining 2 vertices have sum of degrees inside 2 vertices = 6 - 1 = 5? Wait: even simpler, check!)
    right
    obtain ⟨a, b, c, hab, hbc, hac⟩ := htri
    have hne_ab : a ≠ b := G.ne_of_adj hab
    have hne_bc : b ≠ c := G.ne_of_adj hbc
    have hne_ac : a ≠ c := G.ne_of_adj hac
    have hthird : ∀ x y z : Fin 6, G.Adj x y → G.Adj x z → y ≠ z →
        ∃ x' : Fin 6, G.Adj x x' ∧ x' ≠ x ∧ x' ≠ y ∧ x' ≠ z ∧ ∀ w, G.Adj x w → w = y ∨ w = z ∨ w = x' := by
      intro x y z hxy hxz hyz
      have hcard3 : (G.neighborFinset x).card = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hG x]
      have hsub2 : ({y, z} : Finset (Fin 6)) ⊆ G.neighborFinset x := by
        intro w hw; simp at hw; rcases hw with rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr ‹_›
      have hne_sd : (G.neighborFinset x \ {y, z}).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub2, hcard3, Finset.card_pair hyz]; omega
      obtain ⟨x', hx'⟩ := hne_sd
      have hx'adj : G.Adj x x' := (G.mem_neighborFinset x x').mp (Finset.mem_sdiff.mp hx').1
      have hx'not : x' ≠ y ∧ x' ≠ z := by simpa using (Finset.mem_sdiff.mp hx').2
      refine ⟨x', hx'adj, (G.ne_of_adj hx'adj).symm, hx'not.1, hx'not.2, fun w hw => ?_⟩
      have h3 : ({y, z, x'} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hyz, hx'not.1.symm]), Finset.card_pair hx'not.2.symm]
      have hsub3 : ({y, z, x'} : Finset (Fin 6)) ⊆ G.neighborFinset x := by
        intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr ‹_›
      have hmem := adj_mem_of_card_sub (hG x) hsub3 h3 hw
      simpa using hmem
    obtain ⟨a', haa', ha'a, ha'b, ha'c, hnba⟩ := hthird a b c hab hac hne_bc
    obtain ⟨b', hbb', hb'b, hb'a, hb'c, hnbb⟩ := hthird b a c hab.symm hbc hne_ac
    obtain ⟨c', hcc', hc'c, hc'a, hc'b, hnbc⟩ := hthird c a b hac.symm hbc.symm hne_ab
    -- Cannot have two of a', b', c' equal (say x = a' = b'): then the 2 vertices outside {a,b,c,x}
    -- can have at most 1 neighbor inside themselves + 1 from c + 1 from x = 3, Wait: if x is adj to a and b,
    -- x has only 1 neighbor left; c has only 1 neighbor left; so sum of edges from {a,b,c,x} to remaining 2 vertices is ≤ 2,
    -- whereas each of the 2 remaining vertices needs ≥ 2 edges to {a,b,c,x} (total ≥ 4), impossible!
    have hno_eq : ∀ x y : Fin 6, x ≠ a → x ≠ b → x ≠ c →
        (G.Adj a x → G.Adj b x → False) := by
      intro x _ hxa hxb hxc hax hbx
      have h4 : ({a, b, c, x} : Finset (Fin 6)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, hxa.symm]),
            Finset.card_insert_of_notMem (by simp [hne_bc, hxb.symm]), Finset.card_pair hxc.symm]
      obtain ⟨y1, hy1⟩ := exists_notMem_of_card_lt {a, b, c, x} (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hy1
      have h5 : ({a, b, c, x, y1} : Finset (Fin 6)).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, hxa.symm, hy1.1.symm]),
            Finset.card_insert_of_notMem (by simp [hne_bc, hxb.symm, hy1.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hxc.symm, hy1.2.2.1.symm]), Finset.card_pair hy1.2.2.2.symm]
      obtain ⟨y2, hy2⟩ := exists_notMem_of_card_lt {a, b, c, x, y1} (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hy2
      have h6 : ({a, b, c, x, y1, y2} : Finset (Fin 6)).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, hxa.symm, hy1.1.symm, hy2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hne_bc, hxb.symm, hy1.2.1.symm, hy2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hxc.symm, hy1.2.2.1.symm, hy2.2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hy1.2.2.2.symm, hy2.2.2.2.1.symm]), Finset.card_pair hy2.2.2.2.2.symm]
      -- Neither a nor b is adjacent to y1 or y2 (since a's neighbors are {b, c, x} and b's are {a, c, x})
      have ha_sub : ∀ w, G.Adj a w → w = b ∨ w = c ∨ w = x := fun w hw => by
        simpa using adj_mem_of_card_sub (hG a) (S := {b, c, x})
          (fun z hz => by
            simp at hz; rcases hz with rfl | rfl | rfl
            · exact (G.mem_neighborFinset _ _).mpr hab
            · exact (G.mem_neighborFinset _ _).mpr hac
            · exact (G.mem_neighborFinset _ _).mpr hax)
          (by rw [Finset.card_insert_of_notMem (by simp [hne_bc, hxb.symm]), Finset.card_pair hxc.symm]) hw
      have hb_sub : ∀ w, G.Adj b w → w = a ∨ w = c ∨ w = x := fun w hw => by
        simpa using adj_mem_of_card_sub (hG b) (S := {a, c, x})
          (fun z hz => by
            simp at hz; rcases hz with rfl | rfl | rfl
            · exact (G.mem_neighborFinset _ _).mpr hab.symm
            · exact (G.mem_neighborFinset _ _).mpr hbc
            · exact (G.mem_neighborFinset _ _).mpr hbx)
          (by rw [Finset.card_insert_of_notMem (by simp [hne_ac, hxa.symm]), Finset.card_pair hxc.symm]) hw
      -- So y1's 3 neighbors must ALL lie in {c, x, y2}, hence y1 ~ c, y1 ~ x, y1 ~ y2!
      -- Same for y2 -> y2 ~ c, y2 ~ x! Then c has neighbors a, b, y1, y2 (degree ≥ 4), contradiction!
      have hy1_sub : G.neighborFinset y1 ⊆ {c, x, y2} := by
        intro w hw; have hadj := (G.mem_neighborFinset y1 w).mp hw
        have hm := mem_of_card_eq h6 w; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (ha_sub y1 hadj.symm) (not_or3 hy1.2.1 hy1.2.2.1 hy1.2.2.2)
        · exact absurd (hb_sub y1 hadj.symm) (not_or3 hy1.1 hy1.2.2.1 hy1.2.2.2)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact Or.inr (Or.inr rfl)
      have hy2_sub : G.neighborFinset y2 ⊆ {c, x, y1} := by
        intro w hw; have hadj := (G.mem_neighborFinset y2 w).mp hw
        have hm := mem_of_card_eq h6 w; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (ha_sub y2 hadj.symm) (not_or3 hy2.2.1 hy2.2.2.1 hy2.2.2.2.1)
        · exact absurd (hb_sub y2 hadj.symm) (not_or3 hy2.1 hy2.2.2.1 hy2.2.2.2.1)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hadj (G.loopless.irrefl _)
      have hy1_c : G.Adj c y1 := (adj_all_of_sub_card (hG y1) hy1_sub
        (by rw [Finset.card_insert_of_notMem (by simp [hxc.symm, hy2.2.2.1.symm]), Finset.card_pair hy2.2.2.2.1.symm]) c (by simp)).symm
      have hy2_c : G.Adj c y2 := (adj_all_of_sub_card (hG y2) hy2_sub
        (by rw [Finset.card_insert_of_notMem (by simp [hxc.symm, hy1.2.2.1.symm]), Finset.card_pair hy1.2.2.2.symm]) c (by simp)).symm
      rcases hnbc y1 hy1_c with h | h | h
      · exact hy1.1 h
      · exact hy1.2.1 h
      · rcases hnbc y2 hy2_c with h' | h' | h'
        · exact hy2.1 h'
        · exact hy2.2.1 h'
        · exact hy2.2.2.2.2 (h'.trans h.symm)
    have ha'b' : a' ≠ b' := fun h => hno_eq a' a' ha'a ha'b ha'c haa' (h ▸ hbb')
    have ha'c' : a' ≠ c' := by
      intro h; subst h
      -- Symmetric argument for a, c sharing a':
      have h4 : ({a, b, c, a'} : Finset (Fin 6)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, ha'a.symm]),
            Finset.card_insert_of_notMem (by simp [hne_bc, ha'b.symm]), Finset.card_pair ha'c.symm]
      obtain ⟨y1, hy1⟩ := exists_notMem_of_card_lt {a, b, c, a'} (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hy1
      have h5 : ({a, b, c, a', y1} : Finset (Fin 6)).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, ha'a.symm, hy1.1.symm]),
            Finset.card_insert_of_notMem (by simp [hne_bc, ha'b.symm, hy1.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [ha'c.symm, hy1.2.2.1.symm]), Finset.card_pair hy1.2.2.2.symm]
      obtain ⟨y2, hy2⟩ := exists_notMem_of_card_lt {a, b, c, a', y1} (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hy2
      have h6 : ({a, b, c, a', y1, y2} : Finset (Fin 6)).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, ha'a.symm, hy1.1.symm, hy2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hne_bc, ha'b.symm, hy1.2.1.symm, hy2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [ha'c.symm, hy1.2.2.1.symm, hy2.2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hy1.2.2.2.symm, hy2.2.2.2.1.symm]), Finset.card_pair hy2.2.2.2.2.symm]
      have hy1_b : G.Adj b y1 := (adj_all_of_sub_card (hG y1) (T := {b, a', y2}) (fun w hw => by
        have hadj := (G.mem_neighborFinset y1 w).mp hw; have hm := mem_of_card_eq h6 w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (hnba y1 hadj.symm) (not_or3 hy1.2.1 hy1.2.2.1 hy1.2.2.2)
        · exact Or.inl rfl
        · exact absurd (hnbc y1 hadj.symm) (not_or3 hy1.1 hy1.2.1 hy1.2.2.2)
        · exact Or.inr (Or.inl rfl)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact Or.inr (Or.inr rfl))
        (by rw [Finset.card_insert_of_notMem (by simp [ha'b.symm, hy2.2.1.symm]), Finset.card_pair hy2.2.2.2.1.symm]) b (by simp)).symm
      have hy2_b : G.Adj b y2 := (adj_all_of_sub_card (hG y2) (T := {b, a', y1}) (fun w hw => by
        have hadj := (G.mem_neighborFinset y2 w).mp hw; have hm := mem_of_card_eq h6 w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (hnba y2 hadj.symm) (not_or3 hy2.2.1 hy2.2.2.1 hy2.2.2.2.1)
        · exact Or.inl rfl
        · exact absurd (hnbc y2 hadj.symm) (not_or3 hy2.1 hy2.2.1 hy2.2.2.2.1)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hadj (G.loopless.irrefl _))
        (by rw [Finset.card_insert_of_notMem (by simp [ha'b.symm, hy1.2.1.symm]), Finset.card_pair hy1.2.2.2.symm]) b (by simp)).symm
      rcases hnbb y1 hy1_b with h | h | h; exact hy1.1 h; exact hy1.2.2.1 h
      rcases hnbb y2 hy2_b with h' | h' | h'; exact hy2.1 h'; exact hy2.2.2.1 h'; exact hy2.2.2.2.2 (h'.trans h.symm)
    have hb'c' : b' ≠ c' := by
      intro h; subst h
      have h4 : ({a, b, c, b'} : Finset (Fin 6)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, hb'a.symm]),
            Finset.card_insert_of_notMem (by simp [hne_bc, hb'b.symm]), Finset.card_pair hb'c.symm]
      obtain ⟨y1, hy1⟩ := exists_notMem_of_card_lt {a, b, c, b'} (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hy1
      have h5 : ({a, b, c, b', y1} : Finset (Fin 6)).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, hb'a.symm, hy1.1.symm]),
            Finset.card_insert_of_notMem (by simp [hne_bc, hb'b.symm, hy1.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hb'c.symm, hy1.2.2.1.symm]), Finset.card_pair hy1.2.2.2.symm]
      obtain ⟨y2, hy2⟩ := exists_notMem_of_card_lt {a, b, c, b', y1} (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hy2
      have h6 : ({a, b, c, b', y1, y2} : Finset (Fin 6)).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, hb'a.symm, hy1.1.symm, hy2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hne_bc, hb'b.symm, hy1.2.1.symm, hy2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hb'c.symm, hy1.2.2.1.symm, hy2.2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hy1.2.2.2.symm, hy2.2.2.2.1.symm]), Finset.card_pair hy2.2.2.2.2.symm]
      have hy1_a : G.Adj a y1 := (adj_all_of_sub_card (hG y1) (T := {a, b', y2}) (fun w hw => by
        have hadj := (G.mem_neighborFinset y1 w).mp hw; have hm := mem_of_card_eq h6 w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd (hnbb y1 hadj.symm) (not_or3 hy1.1 hy1.2.2.1 hy1.2.2.2)
        · exact absurd (hnbc y1 hadj.symm) (not_or3 hy1.1 hy1.2.1 hy1.2.2.2)
        · exact Or.inr (Or.inl rfl)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact Or.inr (Or.inr rfl))
        (by rw [Finset.card_insert_of_notMem (by simp [hb'a.symm, hy2.1.symm]), Finset.card_pair hy2.2.2.2.1.symm]) a (by simp)).symm
      have hy2_a : G.Adj a y2 := (adj_all_of_sub_card (hG y2) (T := {a, b', y1}) (fun w hw => by
        have hadj := (G.mem_neighborFinset y2 w).mp hw; have hm := mem_of_card_eq h6 w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd (hnbb y2 hadj.symm) (not_or3 hy2.1 hy2.2.2.1 hy2.2.2.2.1)
        · exact absurd (hnbc y2 hadj.symm) (not_or3 hy2.1 hy2.2.1 hy2.2.2.2.1)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hadj (G.loopless.irrefl _))
        (by rw [Finset.card_insert_of_notMem (by simp [hb'a.symm, hy1.1.symm]), Finset.card_pair hy1.2.2.2.symm]) a (by simp)).symm
      rcases hnba y1 hy1_a with h | h | h; exact hy1.2.1 h; exact hy1.2.2.1 h
      rcases hnba y2 hy2_a with h' | h' | h'; exact hy2.2.1 h'; exact hy2.2.2.1 h'; exact hy2.2.2.2.2 (h'.trans h.symm)
    -- Now {a, b, c, a', b', c'} are ALL 6 vertices, and {a', b', c'} must form a triangle!
    have hcard6 : ({a, b, c, a', b', c'} : Finset (Fin 6)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, ha'a.symm, hb'a.symm, hc'a.symm]),
          Finset.card_insert_of_notMem (by simp [hne_bc, ha'b.symm, hb'b.symm, hc'b.symm]),
          Finset.card_insert_of_notMem (by simp [ha'c.symm, hb'c.symm, hc'c.symm]),
          Finset.card_insert_of_notMem (by simp [ha'b', ha'c']), Finset.card_pair hb'c']
    have ha'_all := adj_all_of_sub_card (hG a') (T := {a, b', c'}) (fun w hw => by
      have hadj := (G.mem_neighborFinset a' w).mp hw; have hm := mem_of_card_eq hcard6 w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd (hnbb a' hadj.symm) (not_or3 ha'a ha'c ha'b')
      · exact absurd (hnbc a' hadj.symm) (not_or3 ha'a ha'b ha'c')
      · exact absurd hadj (G.loopless.irrefl _)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
      (by rw [Finset.card_insert_of_notMem (by simp [hb'a.symm, hc'a.symm]), Finset.card_pair hb'c'])
    have hb'_all := adj_all_of_sub_card (hG b') (T := {b, a', c'}) (fun w hw => by
      have hadj := (G.mem_neighborFinset b' w).mp hw; have hm := mem_of_card_eq hcard6 w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hnba b' hadj.symm) (not_or3 hb'b hb'c ha'b'.symm)
      · exact Or.inl rfl
      · exact absurd (hnbc b' hadj.symm) (not_or3 hb'a hb'b hb'c')
      · exact Or.inr (Or.inl rfl)
      · exact absurd hadj (G.loopless.irrefl _)
      · exact Or.inr (Or.inr rfl))
      (by rw [Finset.card_insert_of_notMem (by simp [ha'b.symm, hc'b.symm]), Finset.card_pair ha'c'])
    have ha'b'_adj : G.Adj a' b' := ha'_all b' (by simp)
    have ha'c'_adj : G.Adj a' c' := ha'_all c' (by simp)
    have hb'c'_adj : G.Adj b' c' := hb'_all c' (by simp)
    let p : Fin 6 → Fin 6 := ![a, b, c, a', b', c']
    have hp_inj : Function.Injective p := by
      intro i j h; fin_cases i <;> fin_cases j <;>
        simp [p, hne_ab, hne_bc, hne_ac, ha'a, ha'b, ha'c, hb'a, hb'b, hb'c, hc'a, hc'b, hc'c, ha'b', ha'c', hb'c',
          hne_ab.symm, hne_bc.symm, hne_ac.symm, ha'a.symm, ha'b.symm, ha'c.symm,
          hb'a.symm, hb'b.symm, hb'c.symm, hc'a.symm, hc'b.symm, hc'c.symm, ha'b'.symm, ha'c'.symm, hb'c'.symm] at h ⊢
    exact regular_iso_of_le hG (prismGraph_isRegularOfDegree (by omega : 3 ≤ 3)) p hp_inj (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [PrismGraph, p] at hij ⊢ <;>
        first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
              | exact haa' | exact haa'.symm | exact hbb' | exact hbb'.symm | exact hcc' | exact hcc'.symm
              | exact ha'b'_adj | exact ha'b'_adj.symm | exact ha'c'_adj | exact ha'c'_adj.symm
              | exact hb'c'_adj | exact hb'c'_adj.symm)
  · -- Triangle-free -> K_{3,3}!
    left
    push Not at htri
    have hcard0 : (G.neighborFinset 0).card = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hG 0]
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset 0).card)
    have h2 : ((G.neighborFinset 0).erase b0).card = 2 := by rw [Finset.card_erase_of_mem hb0, hcard0]
    obtain ⟨b1, b2, hb12, hpair⟩ := Finset.card_eq_two.mp h2
    have hb0_adj : G.Adj 0 b0 := (G.mem_neighborFinset 0 b0).mp hb0
    have hb1_mem : b1 ∈ (G.neighborFinset 0).erase b0 := hpair ▸ Finset.mem_insert_self _ _
    have hb2_mem : b2 ∈ (G.neighborFinset 0).erase b0 := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hb1_adj : G.Adj 0 b1 := (G.mem_neighborFinset 0 b1).mp (Finset.mem_of_mem_erase hb1_mem)
    have hb2_adj : G.Adj 0 b2 := (G.mem_neighborFinset 0 b2).mp (Finset.mem_of_mem_erase hb2_mem)
    have hb01 : b0 ≠ b1 := (Finset.ne_of_mem_erase hb1_mem).symm
    have hb02 : b0 ≠ b2 := (Finset.ne_of_mem_erase hb2_mem).symm
    have h0b0 : (0 : Fin 6) ≠ b0 := G.ne_of_adj hb0_adj
    have h0b1 : (0 : Fin 6) ≠ b1 := G.ne_of_adj hb1_adj
    have h0b2 : (0 : Fin 6) ≠ b2 := G.ne_of_adj hb2_adj
    have hcard4 : ({(0 : Fin 6), b0, b1, b2} : Finset (Fin 6)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h0b0, h0b1, h0b2]),
          Finset.card_insert_of_notMem (by simp [hb01, hb02]), Finset.card_pair hb12]
    obtain ⟨a1, ha1⟩ := exists_notMem_of_card_lt {(0 : Fin 6), b0, b1, b2} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at ha1
    have hcard5 : ({(0 : Fin 6), b0, b1, b2, a1} : Finset (Fin 6)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h0b0, h0b1, h0b2, ha1.1.symm]),
          Finset.card_insert_of_notMem (by simp [hb01, hb02, ha1.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hb12, ha1.2.2.1.symm]), Finset.card_pair ha1.2.2.2.symm]
    obtain ⟨a2, ha2⟩ := exists_notMem_of_card_lt {(0 : Fin 6), b0, b1, b2, a1} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at ha2
    have hcard6 : ({(0 : Fin 6), a1, a2, b0, b1, b2} : Finset (Fin 6)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [ha1.1.symm, ha2.1.symm, h0b0, h0b1, h0b2]),
          Finset.card_insert_of_notMem (by simp [ha2.2.2.2.2.symm, ha1.2.1, ha1.2.2.1, ha1.2.2.2]),
          Finset.card_insert_of_notMem (by simp [ha2.2.1, ha2.2.2.1, ha2.2.2.2.1]),
          Finset.card_insert_of_notMem (by simp [hb01, hb02]), Finset.card_pair hb12]
    -- Since G is triangle-free, {b0, b1, b2} is independent, so EVERY b_i has all 3 neighbors in {0, a1, a2}!
    have hB_to_A : ∀ x ∈ ({b0, b1, b2} : Finset (Fin 6)), G.Adj 0 x →
        G.Adj x a1 ∧ G.Adj x a2 := by
      intro x hx h0x
      have hsub : G.neighborFinset x ⊆ {(0 : Fin 6), a1, a2} := by
        intro w hw; have hadj := (G.mem_neighborFinset x w).mp hw
        have hm := mem_of_card_eq hcard6 w; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | hw' | hw' | hw'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · rw [hw'] at hadj; exact absurd hb0_adj (htri 0 x b0 h0x hadj)
        · rw [hw'] at hadj; exact absurd hb1_adj (htri 0 x b1 h0x hadj)
        · rw [hw'] at hadj; exact absurd hb2_adj (htri 0 x b2 h0x hadj)
      have hall := adj_all_of_sub_card (hG x) hsub
        (by rw [Finset.card_insert_of_notMem (by simp [ha1.1.symm, ha2.1.symm]), Finset.card_pair ha2.2.2.2.2.symm])
      exact ⟨hall a1 (by simp), hall a2 (by simp)⟩
    have ⟨hb0a1, hb0a2⟩ := hB_to_A b0 (by simp) hb0_adj
    have ⟨hb1a1, hb1a2⟩ := hB_to_A b1 (by simp) hb1_adj
    have ⟨hb2a1, hb2a2⟩ := hB_to_A b2 (by simp) hb2_adj
    let eqF : Fin 3 ⊕ Fin 3 ≃ Fin 6 :=
      { toFun := fun x => match x with | Sum.inl i => ⟨i.val, by omega⟩ | Sum.inr j => ⟨j.val + 3, by omega⟩
        invFun := fun k => if h : k.val < 3 then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - 3, by omega⟩
        left_inv := fun x => by rcases x with i | i <;> fin_cases i <;> rfl
        right_inv := fun k => by fin_cases k <;> rfl }
    let H6 : SimpleGraph (Fin 6) := SimpleGraph.comap eqF.symm (CompleteBipartite 3)
    have hiso_H6 : H6 ≃g CompleteBipartite 3 := { toEquiv := eqF.symm, map_rel_iff' := fun {_ _} => Iff.rfl }
    have hH6_reg : H6.IsRegularOfDegree 3 := by
      intro v; rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hbij : (H6.neighborFinset v).card = ((CompleteBipartite 3).neighborFinset (eqF.symm v)).card := by
        refine Finset.card_bij (fun w _ => eqF.symm w) ?_ ?_ ?_
        · intro w hw; exact ((CompleteBipartite 3).mem_neighborFinset _ _).mpr ((H6.mem_neighborFinset _ _).mp hw)
        · intro _ _ _ _ h; exact eqF.symm.injective h
        · intro u hu; exact ⟨eqF u, (H6.mem_neighborFinset _ _).mpr (by simpa [H6] using ((CompleteBipartite 3).mem_neighborFinset _ _).mp hu), eqF.symm_apply_apply u⟩
      rw [hbij, SimpleGraph.card_neighborFinset_eq_degree]
      have hcb : (CompleteBipartite 3).IsRegularOfDegree 3 := fun v => by revert v; decide
      exact hcb (eqF.symm v)
    let p : Fin 6 → Fin 6 := ![0, a1, a2, b0, b1, b2]
    have hp_inj : Function.Injective p := by
      intro i j h; fin_cases i <;> fin_cases j <;>
        simp [p, h0b0, h0b1, h0b2, hb01, hb02, hb12, ha1.1, ha1.2.1, ha1.2.2.1, ha1.2.2.2,
          ha2.1, ha2.2.1, ha2.2.2.1, ha2.2.2.2.1, ha2.2.2.2.2,
          h0b0.symm, h0b1.symm, h0b2.symm, hb01.symm, hb02.symm, hb12.symm,
          ha1.1.symm, ha1.2.1.symm, ha1.2.2.1.symm, ha1.2.2.2.symm,
          ha2.1.symm, ha2.2.1.symm, ha2.2.2.1.symm, ha2.2.2.2.1.symm, ha2.2.2.2.2.symm] at h ⊢
    obtain ⟨e1⟩ := regular_iso_of_le hG hH6_reg p hp_inj (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [H6, eqF, CompleteBipartite, p] at hij ⊢ <;>
        first | exact hb0_adj | exact hb0_adj.symm | exact hb1_adj | exact hb1_adj.symm | exact hb2_adj | exact hb2_adj.symm
              | exact hb0a1 | exact hb0a1.symm | exact hb0a2 | exact hb0a2.symm
              | exact hb1a1 | exact hb1a1.symm | exact hb1a2 | exact hb1a2.symm
              | exact hb2a1 | exact hb2a1.symm | exact hb2a2 | exact hb2a2.symm)
    exact ⟨e1.trans hiso_H6⟩

/-- Every `2`-regular graph on `Fin 7` is isomorphic to `OddCycle 3` ($C_7$) or `C3uC4` ($C_3 \sqcup C_4$). -/
private theorem fin7_twoRegular_classify (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 2) :
    Nonempty (G ≃g OddCycle 3) ∨ Nonempty (G ≃g C3uC4) := by
  -- Helper: given a 4-cycle c0-c1-c2-c3, the remaining 3 vertices form a triangle -> C3uC4
  have hof_c4 : ∀ c0 c1 c2 c3 : Fin 7,
      c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 → c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      G.Adj c0 c1 → G.Adj c1 c2 → G.Adj c2 c3 → G.Adj c3 c0 → Nonempty (G ≃g C3uC4) := by
    intro c0 c1 c2 c3 h01 h02 h03 h12 h13 h23 e01 e12 e23 e30
    have hnb_c0 : ∀ w, G.Adj c0 w → w = c1 ∨ w = c3 := fun w hw => by
      simpa using adj_mem_of_card_sub (hG c0) (S := {c1, c3})
        (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr e01; exact (G.mem_neighborFinset _ _).mpr e30.symm)
        (Finset.card_pair h13) hw
    have hnb_c1 : ∀ w, G.Adj c1 w → w = c0 ∨ w = c2 := fun w hw => by
      simpa using adj_mem_of_card_sub (hG c1) (S := {c0, c2})
        (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr e01.symm; exact (G.mem_neighborFinset _ _).mpr e12)
        (Finset.card_pair h02) hw
    have hnb_c2 : ∀ w, G.Adj c2 w → w = c1 ∨ w = c3 := fun w hw => by
      simpa using adj_mem_of_card_sub (hG c2) (S := {c1, c3})
        (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr e12.symm; exact (G.mem_neighborFinset _ _).mpr e23)
        (Finset.card_pair h13) hw
    have hnb_c3 : ∀ w, G.Adj c3 w → w = c2 ∨ w = c0 := fun w hw => by
      simpa using adj_mem_of_card_sub (hG c3) (S := {c2, c0})
        (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr e23.symm; exact (G.mem_neighborFinset _ _).mpr e30)
        (Finset.card_pair h02.symm) hw
    have h4 : ({c0, c1, c2, c3} : Finset (Fin 7)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    obtain ⟨t0, ht0⟩ := exists_notMem_of_card_lt {c0, c1, c2, c3} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at ht0
    have h5 : ({c0, c1, c2, c3, t0} : Finset (Fin 7)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, ht0.1.symm]),
          Finset.card_insert_of_notMem (by simp [h12, h13, ht0.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [h23, ht0.2.2.1.symm]), Finset.card_pair ht0.2.2.2.symm]
    obtain ⟨t1, ht1⟩ := exists_notMem_of_card_lt {c0, c1, c2, c3, t0} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at ht1
    have h6 : ({c0, c1, c2, c3, t0, t1} : Finset (Fin 7)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, ht0.1.symm, ht1.1.symm]),
          Finset.card_insert_of_notMem (by simp [h12, h13, ht0.2.1.symm, ht1.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [h23, ht0.2.2.1.symm, ht1.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [ht0.2.2.2.symm, ht1.2.2.2.1.symm]), Finset.card_pair ht1.2.2.2.2.symm]
    obtain ⟨t2, ht2⟩ := exists_notMem_of_card_lt {c0, c1, c2, c3, t0, t1} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at ht2
    have h7 : ({c0, c1, c2, c3, t0, t1, t2} : Finset (Fin 7)).card = 7 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, ht0.1.symm, ht1.1.symm, ht2.1.symm]),
          Finset.card_insert_of_notMem (by simp [h12, h13, ht0.2.1.symm, ht1.2.1.symm, ht2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [h23, ht0.2.2.1.symm, ht1.2.2.1.symm, ht2.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [ht0.2.2.2.symm, ht1.2.2.2.1.symm, ht2.2.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [ht1.2.2.2.2.symm, ht2.2.2.2.2.1.symm]), Finset.card_pair ht2.2.2.2.2.2.symm]
    have hdisj_t : ∀ u ∈ ({t0, t1, t2} : Finset (Fin 7)), u ≠ c0 ∧ u ≠ c1 ∧ u ≠ c2 ∧ u ≠ c3 := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨ht0.1, ht0.2.1, ht0.2.2.1, ht0.2.2.2⟩
      · exact ⟨ht1.1, ht1.2.1, ht1.2.2.1, ht1.2.2.2.1⟩
      · exact ⟨ht2.1, ht2.2.1, ht2.2.2.1, ht2.2.2.2.1⟩
    have hclosed : ∀ u ∈ ({t0, t1, t2} : Finset (Fin 7)), ∀ z, G.Adj u z → z ∈ ({t0, t1, t2} : Finset (Fin 7)) := by
      intro u hu z huz; have hu_out := hdisj_t u hu; have hm := mem_of_card_eq h7 z
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hnb_c0 u huz.symm) (not_or2 hu_out.2.1 hu_out.2.2.2)
      · exact absurd (hnb_c1 u huz.symm) (not_or2 hu_out.1 hu_out.2.2.1)
      · exact absurd (hnb_c2 u huz.symm) (not_or2 hu_out.2.1 hu_out.2.2.2)
      · exact absurd (hnb_c3 u huz.symm) (not_or2 hu_out.2.2.1 hu_out.1)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have ht0_all := adj_all_of_sub_card (hG t0) (T := {t1, t2}) (fun z hz => by
      have hadj := (G.mem_neighborFinset t0 z).mp hz; have h := hclosed t0 (by simp) z hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl; exact absurd hadj (G.loopless.irrefl _); exact Or.inl rfl; exact Or.inr rfl)
      (Finset.card_pair ht2.2.2.2.2.2.symm)
    have ht1_all := adj_all_of_sub_card (hG t1) (T := {t0, t2}) (fun z hz => by
      have hadj := (G.mem_neighborFinset t1 z).mp hz; have h := hclosed t1 (by simp) z hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact absurd hadj (G.loopless.irrefl _); exact Or.inr rfl)
      (Finset.card_pair ht2.2.2.2.2.1.symm)
    have et01 : G.Adj t0 t1 := ht0_all t1 (by simp)
    have et02 : G.Adj t0 t2 := ht0_all t2 (by simp)
    have et12 : G.Adj t1 t2 := ht1_all t2 (by simp)
    let p : Fin 7 → Fin 7 := ![t0, t1, t2, c0, c1, c2, c3]
    have hp_inj : Function.Injective p := by
      intro i j h; fin_cases i <;> fin_cases j <;>
        simp [p, h01, h02, h03, h12, h13, h23,
          ht0.1, ht0.2.1, ht0.2.2.1, ht0.2.2.2,
          ht1.1, ht1.2.1, ht1.2.2.1, ht1.2.2.2.1, ht1.2.2.2.2,
          ht2.1, ht2.2.1, ht2.2.2.1, ht2.2.2.2.1, ht2.2.2.2.2.1, ht2.2.2.2.2.2,
          h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
          ht0.1.symm, ht0.2.1.symm, ht0.2.2.1.symm, ht0.2.2.2.symm,
          ht1.1.symm, ht1.2.1.symm, ht1.2.2.1.symm, ht1.2.2.2.1.symm, ht1.2.2.2.2.symm,
          ht2.1.symm, ht2.2.1.symm, ht2.2.2.1.symm, ht2.2.2.2.1.symm, ht2.2.2.2.2.1.symm, ht2.2.2.2.2.2.symm] at h ⊢
    exact regular_iso_of_le hG (fun v => by revert v; decide : C3uC4.IsRegularOfDegree 2) p hp_inj (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [C3uC4, p] at hij ⊢ <;>
        first | exact et01 | exact et01.symm | exact et02 | exact et02.symm | exact et12 | exact et12.symm
              | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | exact e30 | exact e30.symm)
  -- Now walk from vertex 0
  obtain ⟨v1, v6, h16, h01, h06, hnb0⟩ := twoReg_neighbors hG 0
  have h0_ne1 : (0 : Fin 7) ≠ v1 := G.ne_of_adj h01
  have h0_ne6 : (0 : Fin 7) ≠ v6 := G.ne_of_adj h06
  by_cases h16_adj : G.Adj v1 v6
  · -- Triangle {0, v1, v6} -> remaining 4 vertices form a C_4 -> call hof_c4!
    right
    have hnb1 : ∀ w, G.Adj v1 w → w = 0 ∨ w = v6 := fun w hw => by
      simpa using adj_mem_of_card_sub (hG v1) (S := {(0 : Fin 7), v6})
        (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h01.symm; exact (G.mem_neighborFinset _ _).mpr h16_adj)
        (Finset.card_pair h0_ne6) hw
    have hnb6 : ∀ w, G.Adj v6 w → w = 0 ∨ w = v1 := fun w hw => by
      simpa using adj_mem_of_card_sub (hG v6) (S := {(0 : Fin 7), v1})
        (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h06.symm; exact (G.mem_neighborFinset _ _).mpr h16_adj.symm)
        (Finset.card_pair h0_ne1) hw
    have h3 : ({(0 : Fin 7), v1, v6} : Finset (Fin 7)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne6]), Finset.card_pair h16]
    obtain ⟨c0, hc0⟩ := exists_notMem_of_card_lt {(0 : Fin 7), v1, v6} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hc0
    obtain ⟨c1, c3, hc13, hc01, hc03, hnbc0⟩ := twoReg_neighbors hG c0
    have hc0_ne1 : c0 ≠ c1 := G.ne_of_adj hc01
    have hc0_ne3 : c0 ≠ c3 := G.ne_of_adj hc03
    have hout : ∀ u, u ∉ ({(0 : Fin 7), v1, v6} : Finset (Fin 7)) → ∀ z, G.Adj u z → z ∉ ({(0 : Fin 7), v1, v6} : Finset (Fin 7)) := by
      intro u hu z huz hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hu hz
      rcases hz with rfl | rfl | rfl
      · rcases (hnb0 u).mp huz.symm with h | h <;> tauto
      · rcases hnb1 u huz.symm with h | h <;> tauto
      · rcases hnb6 u huz.symm with h | h <;> tauto
    have hc1_out : c1 ≠ 0 ∧ c1 ≠ v1 ∧ c1 ≠ v6 := by
      have := hout c0 (by simp [hc0]) c1 hc01; simpa using this
    have hc3_out : c3 ≠ 0 ∧ c3 ≠ v1 ∧ c3 ≠ v6 := by
      have := hout c0 (by simp [hc0]) c3 hc03; simpa using this
    have h6 : ({(0 : Fin 7), v1, v6, c0, c1, c3} : Finset (Fin 7)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne6, hc0.1.symm, hc1_out.1.symm, hc3_out.1.symm]),
          Finset.card_insert_of_notMem (by simp [h16, hc0.2.1.symm, hc1_out.2.1.symm, hc3_out.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hc0.2.2.symm, hc1_out.2.2.symm, hc3_out.2.2.symm]),
          Finset.card_insert_of_notMem (by simp [hc0_ne1, hc0_ne3]), Finset.card_pair hc13]
    obtain ⟨c2, hc2⟩ := exists_notMem_of_card_lt {(0 : Fin 7), v1, v6, c0, c1, c3} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hc2
    have h7 : ({(0 : Fin 7), v1, v6, c0, c1, c2, c3} : Finset (Fin 7)).card = 7 := by
      rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne6, hc0.1.symm, hc1_out.1.symm, hc2.1.symm, hc3_out.1.symm]),
          Finset.card_insert_of_notMem (by simp [h16, hc0.2.1.symm, hc1_out.2.1.symm, hc2.2.1.symm, hc3_out.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hc0.2.2.symm, hc1_out.2.2.symm, hc2.2.2.1.symm, hc3_out.2.2.symm]),
          Finset.card_insert_of_notMem (by simp [hc0_ne1, hc2.2.2.2.1.symm, hc0_ne3]),
          Finset.card_insert_of_notMem (by simp [hc2.2.2.2.2.1.symm, hc13]), Finset.card_pair hc2.2.2.2.2.2]
    have hc2_all := adj_all_of_sub_card (hG c2) (T := {c1, c3}) (fun w hw => by
      have hadj := (G.mem_neighborFinset c2 w).mp hw
      have hm := mem_of_card_eq h7 w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ((hnb0 c2).mp hadj.symm) (not_or2 hc2.2.1 hc2.2.2.1)
      · exact absurd (hnb1 c2 hadj.symm) (not_or2 hc2.1 hc2.2.2.1)
      · exact absurd (hnb6 c2 hadj.symm) (not_or2 hc2.1 hc2.2.1)
      · exact absurd ((hnbc0 c2).mp hadj.symm) (not_or2 hc2.2.2.2.2.1 hc2.2.2.2.2.2)
      · exact Or.inl rfl
      · exact absurd hadj (G.loopless.irrefl _)
      · exact Or.inr rfl) (Finset.card_pair hc13)
    exact hof_c4 c0 c1 c2 c3 hc0_ne1 hc2.2.2.2.1.symm hc0_ne3 hc2.2.2.2.2.1.symm hc13 hc2.2.2.2.2.2
      hc01 (hc2_all c1 (by simp)).symm (hc2_all c3 (by simp)) hc03.symm
  · -- Extend path from v1
    obtain ⟨a, b, hab, h1a, h1b, hnb1⟩ := twoReg_neighbors hG v1
    have hv2_ex : ∃ v2 : Fin 7, G.Adj v1 v2 ∧ v2 ≠ 0 ∧ v2 ≠ v1 ∧ v2 ≠ v6 := by
      rcases (hnb1 0).mp h01.symm with rfl | rfl
      · exact ⟨b, h1b, hab.symm, (G.ne_of_adj h1b).symm, fun h => h16_adj (h ▸ h1b)⟩
      · exact ⟨a, h1a, hab, (G.ne_of_adj h1a).symm, fun h => h16_adj (h ▸ h1a)⟩
    obtain ⟨v2, h12, h20, h21, h26⟩ := hv2_ex
    by_cases h26_adj : G.Adj v2 v6
    · right
      exact hof_c4 0 v1 v2 v6 h0_ne1 h20.symm h0_ne6 h21.symm h16 h26 h01 h12 h26_adj h06.symm
    · have hnb1' : ∀ w, G.Adj v1 w → w = 0 ∨ w = v2 := fun w hw => by
        simpa using adj_mem_of_card_sub (hG v1) (S := {(0 : Fin 7), v2})
          (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h01.symm; exact (G.mem_neighborFinset _ _).mpr h12)
          (Finset.card_pair h20.symm) hw
      obtain ⟨c, d, hcd, h2c, h2d, hnb2⟩ := twoReg_neighbors hG v2
      have hv3_ex : ∃ v3 : Fin 7, G.Adj v2 v3 ∧ v3 ≠ 0 ∧ v3 ≠ v1 ∧ v3 ≠ v2 ∧ v3 ≠ v6 := by
        rcases (hnb2 v1).mp h12.symm with rfl | rfl
        · exact ⟨d, h2d, fun h => by rcases (hnb0 v2).mp (h ▸ h2d.symm) with rfl | rfl <;> tauto,
            hcd.symm, (G.ne_of_adj h2d).symm, fun h => h26_adj (h ▸ h2d)⟩
        · exact ⟨c, h2c, fun h => by rcases (hnb0 v2).mp (h ▸ h2c.symm) with rfl | rfl <;> tauto,
            hcd, (G.ne_of_adj h2c).symm, fun h => h26_adj (h ▸ h2c)⟩
      obtain ⟨v3, h23, h30, h31, h32, h36⟩ := hv3_ex
      have hnb2' : ∀ w, G.Adj v2 w → w = v1 ∨ w = v3 := fun w hw => by
        simpa using adj_mem_of_card_sub (hG v2) (S := {v1, v3})
          (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h12.symm; exact (G.mem_neighborFinset _ _).mpr h23)
          (Finset.card_pair h31.symm) hw
      -- Can't have G.Adj v3 v6 (would leave 2 vertices of degree ≤ 1!)
      have hnot36 : ¬ G.Adj v3 v6 := by
        intro h36_adj
        have hnb3' : ∀ w, G.Adj v3 w → w = v2 ∨ w = v6 := fun w hw => by
          simpa using adj_mem_of_card_sub (hG v3) (S := {v2, v6})
            (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h23.symm; exact (G.mem_neighborFinset _ _).mpr h36_adj)
            (Finset.card_pair h26) hw
        have hnb6' : ∀ w, G.Adj v6 w → w = 0 ∨ w = v3 := fun w hw => by
          simpa using adj_mem_of_card_sub (hG v6) (S := {(0 : Fin 7), v3})
            (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h06.symm; exact (G.mem_neighborFinset _ _).mpr h36_adj.symm)
            (Finset.card_pair h30.symm) hw
        have h5 : ({(0 : Fin 7), v1, v2, v3, v6} : Finset (Fin 7)).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h20.symm, h30.symm, h0_ne6]),
              Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm, h16]),
              Finset.card_insert_of_notMem (by simp [h32.symm, h26]), Finset.card_pair h36]
        obtain ⟨x, hx⟩ := exists_notMem_of_card_lt {(0 : Fin 7), v1, v2, v3, v6} (by omega)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hx
        have hsub_x : G.neighborFinset x ⊆ Finset.univ \ {(0 : Fin 7), v1, v2, v3, v6, x} := by
          intro w hw; have hadj := (G.mem_neighborFinset x w).mp hw
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => G.loopless.irrefl x (h ▸ hadj)⟩
          · subst h; rcases (hnb0 x).mp hadj.symm with rfl | rfl <;> tauto
          · subst h; rcases hnb1' x hadj.symm with rfl | rfl <;> tauto
          · subst h; rcases hnb2' x hadj.symm with rfl | rfl <;> tauto
          · subst h; rcases hnb3' x hadj.symm with rfl | rfl <;> tauto
          · subst h; rcases hnb6' x hadj.symm with rfl | rfl <;> tauto
        have hle := Finset.card_le_card hsub_x
        have h6 : ({(0 : Fin 7), v1, v2, v3, v6, x} : Finset (Fin 7)).card = 6 := by
          rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h20.symm, h30.symm, h0_ne6, hx.1.symm]),
              Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm, h16, hx.2.1.symm]),
              Finset.card_insert_of_notMem (by simp [h32.symm, h26, hx.2.2.1.symm]),
              Finset.card_insert_of_notMem (by simp [h36, hx.2.2.2.1.symm]), Finset.card_pair hx.2.2.2.2.symm]
        rw [SimpleGraph.card_neighborFinset_eq_degree, hG x, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, h6] at hle; omega
      -- Extend to v4, then v5 -> C_7!
      left
      obtain ⟨e, f, hef, h3e, h3f, hnb3⟩ := twoReg_neighbors hG v3
      have hv4_ex : ∃ v4 : Fin 7, G.Adj v3 v4 ∧ v4 ≠ 0 ∧ v4 ≠ v1 ∧ v4 ≠ v2 ∧ v4 ≠ v3 ∧ v4 ≠ v6 := by
        rcases (hnb3 v2).mp h23.symm with rfl | rfl
        · exact ⟨f, h3f, fun h => by rcases (hnb0 v3).mp (h ▸ h3f.symm) with rfl | rfl <;> tauto,
            fun h => by rcases hnb1' v3 (h ▸ h3f.symm) with rfl | rfl <;> tauto,
            hef.symm, (G.ne_of_adj h3f).symm, fun h => hnot36 (h ▸ h3f)⟩
        · exact ⟨e, h3e, fun h => by rcases (hnb0 v3).mp (h ▸ h3e.symm) with rfl | rfl <;> tauto,
            fun h => by rcases hnb1' v3 (h ▸ h3e.symm) with rfl | rfl <;> tauto,
            hef, (G.ne_of_adj h3e).symm, fun h => hnot36 (h ▸ h3e)⟩
      obtain ⟨v4, h34, h40, h41, h42, h43, h46⟩ := hv4_ex
      have hnb3' : ∀ w, G.Adj v3 w → w = v2 ∨ w = v4 := fun w hw => by
        simpa using adj_mem_of_card_sub (hG v3) (S := {v2, v4})
          (fun z hz => by simp at hz; rcases hz with rfl | rfl; exact (G.mem_neighborFinset _ _).mpr h23.symm; exact (G.mem_neighborFinset _ _).mpr h34)
          (Finset.card_pair h42.symm) hw
      have h6 : ({(0 : Fin 7), v1, v2, v3, v4, v6} : Finset (Fin 7)).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h20.symm, h30.symm, h40.symm, h0_ne6]),
            Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm, h41.symm, h16]),
            Finset.card_insert_of_notMem (by simp [h32.symm, h42.symm, h26]),
            Finset.card_insert_of_notMem (by simp [h43.symm, h36]), Finset.card_pair h46]
      obtain ⟨v5, hv5⟩ := exists_notMem_of_card_lt {(0 : Fin 7), v1, v2, v3, v4, v6} (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hv5
      obtain ⟨h50, h51, h52, h53, h54, h56⟩ := hv5
      have h7 : ({(0 : Fin 7), v1, v2, v3, v4, v5, v6} : Finset (Fin 7)).card = 7 := by
        rw [Finset.card_insert_of_notMem (by simp [h0_ne1, h20.symm, h30.symm, h40.symm, h50.symm, h0_ne6]),
            Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm, h41.symm, h51.symm, h16]),
            Finset.card_insert_of_notMem (by simp [h32.symm, h42.symm, h52.symm, h26]),
            Finset.card_insert_of_notMem (by simp [h43.symm, h53.symm, h36]),
            Finset.card_insert_of_notMem (by simp [h54.symm, h46]), Finset.card_pair h56]
      have hv5_all := adj_all_of_sub_card (hG v5) (T := {v4, v6}) (fun w hw => by
        have hadj := (G.mem_neighborFinset v5 w).mp hw
        have hm := mem_of_card_eq h7 w; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd ((hnb0 v5).mp hadj.symm) (not_or2 h51 h56)
        · exact absurd (hnb1' v5 hadj.symm) (not_or2 h50 h52)
        · exact absurd (hnb2' v5 hadj.symm) (not_or2 h51 h53)
        · exact absurd (hnb3' v5 hadj.symm) (not_or2 h52 h54)
        · exact Or.inl rfl
        · exact absurd hadj (G.loopless.irrefl _)
        · exact Or.inr rfl) (Finset.card_pair h46)
      have h45 : G.Adj v4 v5 := (hv5_all v4 (by simp)).symm
      have h56_adj : G.Adj v5 v6 := hv5_all v6 (by simp)
      let p : Fin 7 → Fin 7 := ![0, v1, v2, v3, v4, v5, v6]
      have hp_inj : Function.Injective p := by
        intro i j h; fin_cases i <;> fin_cases j <;>
          simp [p, h0_ne1, h0_ne6, h16, h20, h21, h26, h30, h31, h32, h36,
            h40, h41, h42, h43, h46, h50, h51, h52, h53, h54, h56,
            h0_ne1.symm, h0_ne6.symm, h16.symm, h20.symm, h21.symm, h26.symm,
            h30.symm, h31.symm, h32.symm, h36.symm, h40.symm, h41.symm, h42.symm, h43.symm, h46.symm,
            h50.symm, h51.symm, h52.symm, h53.symm, h54.symm, h56.symm] at h ⊢
      exact regular_iso_of_le hG (fun v => by revert v; decide : (OddCycle 3).IsRegularOfDegree 2) p hp_inj (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp [OddCycle, p] at hij ⊢ <;>
          first | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm
                | exact h34 | exact h34.symm | exact h45 | exact h45.symm | exact h56_adj | exact h56_adj.symm
                | exact h06 | exact h06.symm)

private theorem fin_regular_le_seven_zero_rounding_gap {n r : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (Gn : SimpleGraph (Fin n)) [DecidableRel Gn.Adj] (hreg_n : Gn.IsRegularOfDegree r) :
    ZeroRoundingGap Gn := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hr_le : r ≤ n - 1 := by
    have hdeg := hreg_n ⟨0, by omega⟩
    have hlt := Gn.degree_lt_card_verts ⟨0, by omega⟩
    rw [Fintype.card_fin] at hlt; omega
  have h2m : 2 * Gn.edgeFinset.card = n * r := by
    rw [← Gn.sum_degrees_eq_twice_card_edges]
    simp [hreg_n.degree_eq]
  by_cases hr0 : r = 0
  · subst hr0; exact zeroRoundingGap_of_deg0 Gn hreg_n
  by_cases hr1 : r = 1
  · subst hr1; exact zeroRoundingGap_of_deg1 Gn hreg_n
  by_cases hr_top : r = n - 1
  · have hGn_top : ∀ u v : Fin n, Gn.Adj u v ↔ u ≠ v := by
      intro u v
      constructor
      · exact Gn.ne_of_adj
      · intro huv
        have hsub : Gn.neighborFinset u ⊆ Finset.univ.erase u := fun w hw =>
          Finset.mem_erase.mpr ⟨(Gn.ne_of_adj ((Gn.mem_neighborFinset u w).mp hw)).symm, Finset.mem_univ w⟩
        exact adj_all_of_sub_card (hreg_n u) hsub
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]; omega)
          v (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
    have hiso_top : Gn ≃g (⊤ : SimpleGraph (Fin n)) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} => by simp [hGn_top] }
    exact (zeroRoundingGap_iff_of_iso hiso_top).mpr (zeroRoundingGap_of_complete (by omega))
  -- Remaining pairs (n, r) with n ≤ 7, 2 ≤ r ≤ n - 2, n * r even:
  -- (4, 2), (5, 2), (6, 2), (6, 3), (6, 4), (7, 2), (7, 4)!
  have hnr : (n = 4 ∧ r = 2) ∨ (n = 5 ∧ r = 2) ∨
      (n = 6 ∧ r = 2) ∨ (n = 6 ∧ r = 3) ∨ (n = 6 ∧ r = 4) ∨
      (n = 7 ∧ r = 2) ∨ (n = 7 ∧ r = 4) := by
    have hev : (n * r) % 2 = 0 := by omega
    have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hcases with h | h | h | h <;> rw [h] at hr_le hr_top hev ⊢ <;> omega
  rcases hnr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨e⟩ := fin4_twoRegular_iso_c4 Gn hreg_n
    exact (zeroRoundingGap_iff_of_iso e).mpr c4_zeroRoundingGap
  · obtain ⟨e⟩ := fin5_twoRegular_iso_c5 Gn hreg_n
    exact (zeroRoundingGap_iff_of_iso e).mpr c5_zeroRoundingGap
  · rcases fin6_twoRegular_classify Gn hreg_n with h | h
    · obtain ⟨e⟩ := h; exact (zeroRoundingGap_iff_of_iso e).mpr c6_zeroRoundingGap
    · obtain ⟨e⟩ := h; exact (zeroRoundingGap_iff_of_iso e).mpr c3uc3_zeroRoundingGap
  · rcases fin6_threeRegular_classify Gn hreg_n with h | h
    · obtain ⟨e⟩ := h; exact (zeroRoundingGap_iff_of_iso e).mpr k33_zeroRoundingGap
    · obtain ⟨e⟩ := h
      exact (zeroRoundingGap_iff_of_iso e).mpr
        (zeroRoundingGap_of_regular_type1 (prismGraph_isRegularOfDegree (by omega : 3 ≤ 3))
          (prism_type1_of_ne_five (n := 3) (by omega) (by omega)))
  · have hc_reg : Gnᶜ.IsRegularOfDegree 1 := compl_isRegular hreg_n (by omega)
    obtain ⟨ec⟩ := fin6_oneRegular_iso_threeK2 Gnᶜ hc_reg
    have e : Gn ≃g K222Graph := iso_of_compl_iso ec
    exact (zeroRoundingGap_iff_of_iso e).mpr k222_zeroRoundingGap
  · rcases fin7_twoRegular_classify Gn hreg_n with h | h
    · obtain ⟨e⟩ := h; exact (zeroRoundingGap_iff_of_iso e).mpr c7_zeroRoundingGap
    · obtain ⟨e⟩ := h; exact (zeroRoundingGap_iff_of_iso e).mpr c3uc4_zeroRoundingGap
  · have hc_reg : Gnᶜ.IsRegularOfDegree 2 := compl_isRegular hreg_n (by omega)
    rcases fin7_twoRegular_classify Gnᶜ hc_reg with h | h
    · obtain ⟨ec⟩ := h
      have hcc7 : CompC7ᶜ = OddCycle 3 := by ext u v; fin_cases u <;> fin_cases v <;> decide
      have e : Gn ≃g CompC7 :=
        iso_of_compl_iso (ec.trans { toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} => by simp [hcc7] })
      exact (zeroRoundingGap_iff_of_iso e).mpr compC7_zeroRoundingGap
    · obtain ⟨ec⟩ := h
      have hcc34 : CompC3uC4ᶜ = C3uC4 := by ext u v; fin_cases u <;> fin_cases v <;> decide
      have e : Gn ≃g CompC3uC4 :=
        iso_of_compl_iso (ec.trans { toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} => by simp [hcc34] })
      have hreg_c : CompC3uC4.IsRegularOfDegree 4 := fun v => by revert v; decide
      exact (zeroRoundingGap_iff_of_iso e).mpr
        (zeroRoundingGap_of_regular_type1 hreg_c n7_all_six_regular_zero_lp_gap.2.2.2.2.1)

private theorem zeroRoundingGap_of_equiv_fin {V : Type*} [Fintype V] [DecidableEq V]
    {n r : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) (eqV : V ≃ Fin n)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree r) :
    ZeroRoundingGap G := by
  letI : DecidableRel (SimpleGraph.comap eqV.symm G).Adj :=
    fun a b => inferInstanceAs (Decidable (G.Adj (eqV.symm a) (eqV.symm b)))
  have hiso : G ≃g SimpleGraph.comap eqV.symm G :=
    { toEquiv := eqV, map_rel_iff' := fun {a b} => by simp [SimpleGraph.comap] }
  have hreg_n : (SimpleGraph.comap eqV.symm G).IsRegularOfDegree r := by
    intro v; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : ((SimpleGraph.comap eqV.symm G).neighborFinset v).card = (G.neighborFinset (eqV.symm v)).card := by
      refine Finset.card_bij (fun w _ => eqV.symm w) ?_ ?_ ?_
      · intro w hw; exact (G.mem_neighborFinset _ _).mpr (((SimpleGraph.comap eqV.symm G).mem_neighborFinset _ _).mp hw)
      · intro _ _ _ _ h; exact eqV.symm.injective h
      · intro u hu
        exact ⟨eqV u, ((SimpleGraph.comap eqV.symm G).mem_neighborFinset _ _).mpr
          (by simpa [SimpleGraph.comap] using (G.mem_neighborFinset _ _).mp hu), eqV.symm_apply_apply u⟩
    rw [hbij, SimpleGraph.card_neighborFinset_eq_degree, hreg (eqV.symm v)]
  rw [zeroRoundingGap_iff_of_iso hiso]
  exact fin_regular_le_seven_zero_rounding_gap hn1 hn7 (SimpleGraph.comap eqV.symm G) hreg_n

/-- **Part 1 of Theorem `thm:nstar`**: EVERY regular graph on $n \le 7$ vertices satisfies
$\chi''(G) = \lceil \chi_f''(G) \rceil$ (`ZeroRoundingGap G`). -/
theorem regular_le_seven_zero_rounding_gap {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V ≤ 7) (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) : ZeroRoundingGap G := by
  by_cases h0 : Fintype.card V = 0
  · exact zeroRoundingGap_of_isEmpty (Fintype.card_eq_zero_iff.mp h0) G
  · exact zeroRoundingGap_of_equiv_fin (by omega) hcard (Fintype.equivFin V) G hreg

/-! ## Section 4: Connected Cubic Graphs on 8 Vertices & Theorem `thm:nstar` -/

/-- The 3 non-bipartite Type-1 connected cubic graphs on `Fin 8` (alongside $Q_3 = Y_4$ and $M_8$):
- `Cubic8A`: double diamond (two $K_4 - e$ joined by two edges);
- `Cubic8B`: $K_3$ matched to $K_{2,3}$;
- `Cubic8C`: $K_3$ matched to $K_2 \vee \overline{K_3}$ minus two edges (with one triangle edge on the 5-side). -/
def Cubic8A : SimpleGraph (Fin 8) where
  Adj u v :=
    let a := min u.val v.val; let b := max u.val v.val
    (a = 0 ∧ b ∈ ({1, 2, 3} : Finset ℕ)) ∨
    (a = 1 ∧ b ∈ ({2, 3} : Finset ℕ)) ∨
    (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 5) ∨
    (a = 4 ∧ b ∈ ({6, 7} : Finset ℕ)) ∨
    (a = 5 ∧ b ∈ ({6, 7} : Finset ℕ)) ∨ (a = 6 ∧ b = 7)
  symm := ⟨fun u v h => by simpa [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel Cubic8A.Adj := fun u v => by unfold Cubic8A; infer_instance

def Cubic8B : SimpleGraph (Fin 8) where
  Adj u v :=
    let a := min u.val v.val; let b := max u.val v.val
    (a = 0 ∧ b ∈ ({1, 2, 3} : Finset ℕ)) ∨
    (a = 1 ∧ b ∈ ({2, 4} : Finset ℕ)) ∨
    (a = 2 ∧ b = 5) ∨
    (a = 3 ∧ b ∈ ({6, 7} : Finset ℕ)) ∨
    (a = 4 ∧ b ∈ ({6, 7} : Finset ℕ)) ∨
    (a = 5 ∧ b ∈ ({6, 7} : Finset ℕ))
  symm := ⟨fun u v h => by simpa [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel Cubic8B.Adj := fun u v => by unfold Cubic8B; infer_instance

def Cubic8C : SimpleGraph (Fin 8) where
  Adj u v :=
    let a := min u.val v.val; let b := max u.val v.val
    (a = 0 ∧ b ∈ ({1, 2, 3} : Finset ℕ)) ∨
    (a = 1 ∧ b ∈ ({2, 4} : Finset ℕ)) ∨
    (a = 2 ∧ b = 5) ∨
    (a = 3 ∧ b ∈ ({4, 7} : Finset ℕ)) ∨
    (a = 4 ∧ b = 6) ∨
    (a = 5 ∧ b ∈ ({6, 7} : Finset ℕ)) ∨ (a = 6 ∧ b = 7)
  symm := ⟨fun u v h => by simpa [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel Cubic8C.Adj := fun u v => by unfold Cubic8C; infer_instance

private theorem cubic8A_isType1 : IsType1 Cubic8A := by
  have hreg : Cubic8A.IsRegularOfDegree 3 := fun v => by revert v; decide
  rw [IsType1, hreg.maxDegree_eq]
  let vc : Fin 8 → Fin 4 := ![0, 1, 2, 2, 3, 3, 0, 1]
  let ec : Fin 8 → Fin 8 → Fin 4 := fun a b =>
    match min a.val b.val, max a.val b.val with
    | 0, 1 => 2 | 0, 2 => 1 | 1, 2 => 3 | 0, 3 => 3 | 1, 3 => 0 | 2, 4 => 0
    | 3, 5 => 1 | 4, 6 => 1 | 4, 7 => 2 | 5, 6 => 2 | 5, 7 => 0 | 6, 7 => 3 | _, _ => 0
  exact hasProperTotalColoring_of_sym vc ec (fun a b => by simp [ec, min_comm, max_comm])
    (by decide) (by decide) (by decide)

private theorem cubic8B_isType1 : IsType1 Cubic8B := by
  have hreg : Cubic8B.IsRegularOfDegree 3 := fun v => by revert v; decide
  rw [IsType1, hreg.maxDegree_eq]
  let vc : Fin 8 → Fin 4 := ![0, 1, 2, 1, 2, 0, 3, 3]
  let ec : Fin 8 → Fin 8 → Fin 4 := fun a b =>
    match min a.val b.val, max a.val b.val with
    | 0, 1 => 2 | 0, 2 => 1 | 1, 2 => 0 | 0, 3 => 3 | 1, 4 => 3 | 2, 5 => 3
    | 3, 6 => 0 | 4, 6 => 1 | 5, 6 => 2 | 3, 7 => 2 | 4, 7 => 0 | 5, 7 => 1 | _, _ => 0
  exact hasProperTotalColoring_of_sym vc ec (fun a b => by simp [ec, min_comm, max_comm])
    (by decide) (by decide) (by decide)

private theorem cubic8C_isType1 : IsType1 Cubic8C := by
  have hreg : Cubic8C.IsRegularOfDegree 3 := fun v => by revert v; decide
  rw [IsType1, hreg.maxDegree_eq]
  let vc : Fin 8 → Fin 4 := ![0, 1, 2, 1, 3, 3, 0, 2]
  let ec : Fin 8 → Fin 8 → Fin 4 := fun a b =>
    match min a.val b.val, max a.val b.val with
    | 0, 1 => 2 | 0, 2 => 1 | 1, 2 => 3 | 0, 3 => 3 | 1, 4 => 0 | 2, 5 => 0
    | 6, 7 => 3 | 4, 6 => 1 | 5, 6 => 2 | 3, 7 => 0 | 5, 7 => 1 | 3, 4 => 2 | _, _ => 0
  exact hasProperTotalColoring_of_sym vc ec (fun a b => by simp [ec, min_comm, max_comm])
    (by decide) (by decide) (by decide)

/-- Helper: in any `3`-regular graph, if `v` has two distinct neighbors `y, z`, it has a unique
third neighbor `w ∉ {y, z}`. -/
private theorem threeReg_third {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z) :
    ∃ x' : V, G.Adj x x' ∧ x' ≠ x ∧ x' ≠ y ∧ x' ≠ z ∧ ∀ w, G.Adj x w → w = y ∨ w = z ∨ w = x' := by
  have hcard3 : (G.neighborFinset x).card = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hG x]
  have hsub2 : ({y, z} : Finset V) ⊆ G.neighborFinset x := by
    intro w hw; simp at hw; rcases hw with rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr ‹_›
  have hne_sd : (G.neighborFinset x \ {y, z}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub2, hcard3, Finset.card_pair hyz]; omega
  obtain ⟨x', hx'⟩ := hne_sd
  have hx'adj : G.Adj x x' := (G.mem_neighborFinset x x').mp (Finset.mem_sdiff.mp hx').1
  have hx'not : x' ≠ y ∧ x' ≠ z := by simpa using (Finset.mem_sdiff.mp hx').2
  refine ⟨x', hx'adj, (G.ne_of_adj hx'adj).symm, hx'not.1, hx'not.2, fun w hw => ?_⟩
  have h3 : ({y, z, x'} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hyz, hx'not.1.symm]), Finset.card_pair hx'not.2.symm]
  have hsub3 : ({y, z, x'} : Finset V) ⊆ G.neighborFinset x := by
    intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr ‹_›
  simpa using adj_mem_of_card_sub (hG x) hsub3 h3 hw

/-- Helper: in any connected graph `G`, a proper nonempty subset `S` cannot be closed under adjacency. -/
private theorem connected_not_closed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {S : Finset V}
    (hne : S.Nonempty) (hnot : ∃ y : V, y ∉ S) :
    ¬ (∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S) := by
  intro hclosed
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hnot
  obtain ⟨w⟩ := hconn x y
  have hwalk : ∀ {a b : V} (p : G.Walk a b), a ∈ S → b ∈ S := by
    intro a b p; induction p with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)
  exact hy (hwalk w hx)

set_option maxHeartbeats 2400000 in
/-- **Complete 5-Case Classification of Connected Cubic Graphs on 8 Vertices**:
Every connected `3`-regular graph on `Fin 8` is isomorphic to one of `Cubic8A`, `Cubic8B`,
`Cubic8C`, `PrismGraph 4` ($Q_3$), or `MobiusLadder 4` ($M_8$). -/
theorem cubic_eight_classify (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) (hconn : G.Connected) :
    Nonempty (G ≃g Cubic8A) ∨ Nonempty (G ≃g Cubic8B) ∨ Nonempty (G ≃g Cubic8C) ∨
    Nonempty (G ≃g PrismGraph 4) ∨ Nonempty (G ≃g MobiusLadder 4) := by
  -- Helper: diamond {a, b, c, d} (a~b, a~c, b~c, a~d, b~d, c≁d) -> Cubic8A!
  have hdiamond : ∀ a b c d : Fin 8,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      G.Adj a b → G.Adj b c → G.Adj a c → G.Adj a d → G.Adj b d →
      Nonempty (G ≃g Cubic8A) := by
    intro a b c d hab hac had hbc hbd hcd eab ebc eac ead ebd
    have hnba : ∀ w, G.Adj a w → w = b ∨ w = c ∨ w = d := fun w hw => by
      simpa using adj_mem_of_card_sub (hG a) (S := {b, c, d})
        (fun z hz => by
          simp at hz; rcases hz with rfl | rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr eab
          · exact (G.mem_neighborFinset _ _).mpr eac
          · exact (G.mem_neighborFinset _ _).mpr ead)
        (by rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]) hw
    have hnbb : ∀ w, G.Adj b w → w = a ∨ w = c ∨ w = d := fun w hw => by
      simpa using adj_mem_of_card_sub (hG b) (S := {a, c, d})
        (fun z hz => by
          simp at hz; rcases hz with rfl | rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr eab.symm
          · exact (G.mem_neighborFinset _ _).mpr ebc
          · exact (G.mem_neighborFinset _ _).mpr ebd)
        (by rw [Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_pair hcd]) hw
    obtain ⟨c', ecc', hc'c, hc'a, hc'b, hnbc⟩ := threeReg_third hG eac.symm ebc.symm hab
    obtain ⟨e, ede, hed, hea, heb, hnbd⟩ := threeReg_third hG ead.symm ebd.symm hab
    -- Can't have c' = d (would make {a,b,c,d} a K_4 component, contradicting hconn!)
    have hc'd : c' ≠ d := by
      intro h; subst c'
      have h4 : ({a, b, c, d} : Finset (Fin 8)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
      obtain ⟨y, hy⟩ := exists_notMem_of_card_lt {a, b, c, d} (by omega)
      refine connected_not_closed hconn ⟨a, by simp⟩ ⟨y, hy⟩ (fun u hu v huv => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | hu4
      · rcases hnba v huv with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rcases hnbb v huv with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rcases hnbc v huv with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rw [hu4] at huv
        have hnbd' : ∀ w, G.Adj d w → w = a ∨ w = b ∨ w = c := fun w hw => by
          simpa using adj_mem_of_card_sub (hG d) (S := {a, b, c})
            (fun z hz => by
              simp at hz; rcases hz with rfl | rfl | rfl
              · exact (G.mem_neighborFinset _ _).mpr ead.symm
              · exact (G.mem_neighborFinset _ _).mpr ebd.symm
              · exact (G.mem_neighborFinset _ _).mpr ecc'.symm)
            (by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]) hw
        rcases hnbd' v huv with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
    have hec : e ≠ c := fun h => absurd (hnbc d (h ▸ ede.symm)) (not_or3 had.symm hbd.symm hc'd.symm)
    -- Can't have c' = e (remaining 3 vertices would have sum of degrees inside 3 vertices = 9 - 1 = 8 > 6!)
    have hc'e : c' ≠ e := by
      intro h; subst h
      obtain ⟨f, eef, hfe, hfc, hfd, hnbe⟩ := threeReg_third hG ecc'.symm ede.symm hcd
      have hfa : f ≠ a := fun h => absurd (hnba c' (h ▸ eef.symm)) (not_or3 hc'b hc'c hc'd)
      have hfb : f ≠ b := fun h => absurd (hnbb c' (h ▸ eef.symm)) (not_or3 hc'a hc'c hc'd)
      have h6 : ({a, b, c, d, c', f} : Finset (Fin 8)).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hc'a.symm, hfa.symm]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd, hc'b.symm, hfb.symm]),
            Finset.card_insert_of_notMem (by simp [hcd, hc'c.symm, hfc.symm]),
            Finset.card_insert_of_notMem (by simp [hc'd.symm, hfd.symm]), Finset.card_pair hfe.symm]
      obtain ⟨g, hg⟩ := exists_notMem_of_card_lt {a, b, c, d, c', f} (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hg
      have h7 : ({a, b, c, d, c', f, g} : Finset (Fin 8)).card = 7 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hc'a.symm, hfa.symm, hg.1.symm]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd, hc'b.symm, hfb.symm, hg.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hcd, hc'c.symm, hfc.symm, hg.2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hc'd.symm, hfd.symm, hg.2.2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hfe.symm, hg.2.2.2.2.1.symm]), Finset.card_pair hg.2.2.2.2.2.symm]
      obtain ⟨h, hh⟩ := exists_notMem_of_card_lt {a, b, c, d, c', f, g} (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hh
      have h8 : ({a, b, c, d, c', f, g, h} : Finset (Fin 8)).card = 8 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hc'a.symm, hfa.symm, hg.1.symm, hh.1.symm]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd, hc'b.symm, hfb.symm, hg.2.1.symm, hh.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hcd, hc'c.symm, hfc.symm, hg.2.2.1.symm, hh.2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hc'd.symm, hfd.symm, hg.2.2.2.1.symm, hh.2.2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hfe.symm, hg.2.2.2.2.1.symm, hh.2.2.2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hg.2.2.2.2.2.symm, hh.2.2.2.2.2.1.symm]), Finset.card_pair hh.2.2.2.2.2.2.symm]
      -- g has all 3 neighbors inside {f, h} (size 2!), impossible!
      have hg_sub : G.neighborFinset g ⊆ {f, h} := by
        intro w hw; have hadj := (G.mem_neighborFinset g w).mp hw; have hm := mem_of_card_eq h8 w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (hnba g hadj.symm) (not_or3 hg.2.1 hg.2.2.1 hg.2.2.2.1)
        · exact absurd (hnbb g hadj.symm) (not_or3 hg.1 hg.2.2.1 hg.2.2.2.1)
        · exact absurd (hnbc g hadj.symm) (not_or3 hg.1 hg.2.1 hg.2.2.2.2.1)
        · exact absurd (hnbd g hadj.symm) (not_or3 hg.1 hg.2.1 hg.2.2.2.2.1)
        · exact absurd (hnbe g hadj.symm) (not_or3 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.2)
        · exact Or.inl rfl
        · exact absurd hadj (G.loopless.irrefl _)
        · exact Or.inr rfl
      have hle := Finset.card_le_card hg_sub
      rw [SimpleGraph.card_neighborFinset_eq_degree, hG g, Finset.card_pair hh.2.2.2.2.2.1.symm] at hle; omega
    -- Now {a, b, c, d, c', e} are 6 distinct vertices; remaining 2 vertices g, h have all 3 neighbors in {c', e, h} / {c', e, g}!
    have h6 : ({a, b, c, d, c', e} : Finset (Fin 8)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hc'a.symm, hea.symm]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd, hc'b.symm, heb.symm]),
          Finset.card_insert_of_notMem (by simp [hcd, hc'c.symm, hec.symm]),
          Finset.card_insert_of_notMem (by simp [hc'd.symm, hed.symm]), Finset.card_pair hc'e]
    obtain ⟨g, hg⟩ := exists_notMem_of_card_lt {a, b, c, d, c', e} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hg
    have h7 : ({a, b, c, d, c', e, g} : Finset (Fin 8)).card = 7 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hc'a.symm, hea.symm, hg.1.symm]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd, hc'b.symm, heb.symm, hg.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hcd, hc'c.symm, hec.symm, hg.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hc'd.symm, hed.symm, hg.2.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hc'e, hg.2.2.2.2.1.symm]), Finset.card_pair hg.2.2.2.2.2.symm]
    obtain ⟨h, hh⟩ := exists_notMem_of_card_lt {a, b, c, d, c', e, g} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hh
    have h8 : ({a, b, c, d, c', e, g, h} : Finset (Fin 8)).card = 8 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hc'a.symm, hea.symm, hg.1.symm, hh.1.symm]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd, hc'b.symm, heb.symm, hg.2.1.symm, hh.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hcd, hc'c.symm, hec.symm, hg.2.2.1.symm, hh.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hc'd.symm, hed.symm, hg.2.2.2.1.symm, hh.2.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hc'e, hg.2.2.2.2.1.symm, hh.2.2.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hg.2.2.2.2.2.symm, hh.2.2.2.2.2.1.symm]), Finset.card_pair hh.2.2.2.2.2.2.symm]
    have hg_all := adj_all_of_sub_card (hG g) (T := {c', e, h}) (fun w hw => by
      have hadj := (G.mem_neighborFinset g w).mp hw; have hm := mem_of_card_eq h8 w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hnba g hadj.symm) (not_or3 hg.2.1 hg.2.2.1 hg.2.2.2.1)
      · exact absurd (hnbb g hadj.symm) (not_or3 hg.1 hg.2.2.1 hg.2.2.2.1)
      · exact absurd (hnbc g hadj.symm) (not_or3 hg.1 hg.2.1 hg.2.2.2.2.1)
      · exact absurd (hnbd g hadj.symm) (not_or3 hg.1 hg.2.1 hg.2.2.2.2.2)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hadj (G.loopless.irrefl _)
      · exact Or.inr (Or.inr rfl))
      (by rw [Finset.card_insert_of_notMem (by simp [hc'e, hh.2.2.2.2.1.symm]), Finset.card_pair hh.2.2.2.2.2.1.symm])
    have hh_all := adj_all_of_sub_card (hG h) (T := {c', e, g}) (fun w hw => by
      have hadj := (G.mem_neighborFinset h w).mp hw; have hm := mem_of_card_eq h8 w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hnba h hadj.symm) (not_or3 hh.2.1 hh.2.2.1 hh.2.2.2.1)
      · exact absurd (hnbb h hadj.symm) (not_or3 hh.1 hh.2.2.1 hh.2.2.2.1)
      · exact absurd (hnbc h hadj.symm) (not_or3 hh.1 hh.2.1 hh.2.2.2.2.1)
      · exact absurd (hnbd h hadj.symm) (not_or3 hh.1 hh.2.1 hh.2.2.2.2.2.1)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hadj (G.loopless.irrefl _))
      (by rw [Finset.card_insert_of_notMem (by simp [hc'e, hg.2.2.2.2.1.symm]), Finset.card_pair hg.2.2.2.2.2.symm])
    have ec'g : G.Adj c' g := (hg_all c' (by simp)).symm
    have eeg : G.Adj e g := (hg_all e (by simp)).symm
    have egh : G.Adj g h := hg_all h (by simp)
    have ec'h : G.Adj c' h := (hh_all c' (by simp)).symm
    have eeh : G.Adj e h := (hh_all e (by simp)).symm
    let p : Fin 8 → Fin 8 := ![a, b, c, d, c', e, g, h]
    have hp_inj : Function.Injective p := by
      intro i j heq; fin_cases i <;> fin_cases j <;>
        simp [p, hab, hac, had, hbc, hbd, hcd, hc'a, hc'b, hc'c, hc'd, hea, heb, hec, hed, hc'e,
          hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2,
          hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1, hh.2.2.2.2.2.2,
          hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
          hc'a.symm, hc'b.symm, hc'c.symm, hc'd.symm, hea.symm, heb.symm, hec.symm, hed.symm, hc'e.symm,
          hg.1.symm, hg.2.1.symm, hg.2.2.1.symm, hg.2.2.2.1.symm, hg.2.2.2.2.1.symm, hg.2.2.2.2.2.symm,
          hh.1.symm, hh.2.1.symm, hh.2.2.1.symm, hh.2.2.2.1.symm, hh.2.2.2.2.1.symm, hh.2.2.2.2.2.1.symm, hh.2.2.2.2.2.2.symm] at heq ⊢
    exact regular_iso_of_le hG (fun v => by revert v; decide : Cubic8A.IsRegularOfDegree 3) p hp_inj (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [Cubic8A, p] at hij ⊢ <;>
        first | exact eab | exact eab.symm | exact eac | exact eac.symm | exact ebc | exact ebc.symm
              | exact ead | exact ead.symm | exact ebd | exact ebd.symm | exact ecc' | exact ecc'.symm
              | exact ede | exact ede.symm | exact ec'g | exact ec'g.symm | exact ec'h | exact ec'h.symm
              | exact eeg | exact eeg.symm | exact eeh | exact eeh.symm | exact egh | exact egh.symm)
  -- Case split: has a triangle vs triangle-free!
  by_cases htri : ∃ a b c : Fin 8, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c
  · obtain ⟨a, b, c, eab, ebc, eac⟩ := htri
    have hab : a ≠ b := G.ne_of_adj eab
    have hbc : b ≠ c := G.ne_of_adj ebc
    have hac : a ≠ c := G.ne_of_adj eac
    obtain ⟨a', eaa', ha'a, ha'b, ha'c, hnba⟩ := threeReg_third hG eab eac hbc
    obtain ⟨b', ebb', hb'b, hb'a, hb'c, hnbb⟩ := threeReg_third hG eab.symm ebc hac
    obtain ⟨c', ecc', hc'c, hc'a, hc'b, hnbc⟩ := threeReg_third hG eac.symm ebc.symm hab
    by_cases hab' : a' = b'
    · left; exact hdiamond a b c a' hab hac ha'a.symm hbc ha'b.symm ha'c.symm eab ebc eac eaa' (hab' ▸ ebb')
    by_cases hac' : a' = c'
    · left; exact hdiamond a c b a' hac hab ha'a.symm hbc.symm ha'c.symm ha'b.symm eac ebc.symm eab eaa' (hac' ▸ ecc')
    by_cases hbc' : b' = c'
    · left; exact hdiamond b c a b' hbc hab.symm hb'b.symm hac.symm hb'c.symm hb'a.symm ebc eac.symm eab.symm ebb' (hbc' ▸ ecc')
    change a' ≠ b' at hab'
    change a' ≠ c' at hac'
    change b' ≠ c' at hbc'
    -- Now {a, b, c, a', b', c'} are 6 distinct vertices; pick remaining 2 vertices x, y
    have h6 : ({a, b, c, a', b', c'} : Finset (Fin 8)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, ha'a.symm, hb'a.symm, hc'a.symm]),
          Finset.card_insert_of_notMem (by simp [hbc, ha'b.symm, hb'b.symm, hc'b.symm]),
          Finset.card_insert_of_notMem (by simp [ha'c.symm, hb'c.symm, hc'c.symm]),
          Finset.card_insert_of_notMem (by simp [hab', hac']), Finset.card_pair hbc']
    obtain ⟨x, hx⟩ := exists_notMem_of_card_lt {a, b, c, a', b', c'} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hx
    have h7 : ({a, b, c, a', b', c', x} : Finset (Fin 8)).card = 7 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, ha'a.symm, hb'a.symm, hc'a.symm, hx.1.symm]),
          Finset.card_insert_of_notMem (by simp [hbc, ha'b.symm, hb'b.symm, hc'b.symm, hx.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [ha'c.symm, hb'c.symm, hc'c.symm, hx.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hab', hac', hx.2.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hbc', hx.2.2.2.2.1.symm]), Finset.card_pair hx.2.2.2.2.2.symm]
    obtain ⟨y, hy⟩ := exists_notMem_of_card_lt {a, b, c, a', b', c', x} (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hy
    have h8 : ({a, b, c, a', b', c', x, y} : Finset (Fin 8)).card = 8 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, ha'a.symm, hb'a.symm, hc'a.symm, hx.1.symm, hy.1.symm]),
          Finset.card_insert_of_notMem (by simp [hbc, ha'b.symm, hb'b.symm, hc'b.symm, hx.2.1.symm, hy.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [ha'c.symm, hb'c.symm, hc'c.symm, hx.2.2.1.symm, hy.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hab', hac', hx.2.2.2.1.symm, hy.2.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hbc', hx.2.2.2.2.1.symm, hy.2.2.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hx.2.2.2.2.2.symm, hy.2.2.2.2.2.1.symm]), Finset.card_pair hy.2.2.2.2.2.2.symm]
    by_cases hxy : G.Adj x y
    · -- Subcase 1b(ii): x ~ y -> Cubic8C!
      -- Each of x, y has 2 neighbors in {a', b', c'}, missing 1 each
      have hx_sub : (G.neighborFinset x).erase y ⊆ {a', b', c'} := by
        intro w hw; have hne_y := Finset.ne_of_mem_erase hw
        have hadj := (G.mem_neighborFinset x w).mp (Finset.mem_of_mem_erase hw)
        have hm := mem_of_card_eq h8 w; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (hnba x hadj.symm) (not_or3 hx.2.1 hx.2.2.1 hx.2.2.2.1)
        · exact absurd (hnbb x hadj.symm) (not_or3 hx.1 hx.2.2.1 hx.2.2.2.2.1)
        · exact absurd (hnbc x hadj.symm) (not_or3 hx.1 hx.2.1 hx.2.2.2.2.2)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact absurd rfl hne_y
      have hy_sub : (G.neighborFinset y).erase x ⊆ {a', b', c'} := by
        intro w hw; have hne_x := Finset.ne_of_mem_erase hw
        have hadj := (G.mem_neighborFinset y w).mp (Finset.mem_of_mem_erase hw)
        have hm := mem_of_card_eq h8 w; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (hnba y hadj.symm) (not_or3 hy.2.1 hy.2.2.1 hy.2.2.2.1)
        · exact absurd (hnbb y hadj.symm) (not_or3 hy.1 hy.2.2.1 hy.2.2.2.2.1)
        · exact absurd (hnbc y hadj.symm) (not_or3 hy.1 hy.2.1 hy.2.2.2.2.2.1)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hne_x
        · exact absurd hadj (G.loopless.irrefl _)
      have hx2 : ((G.neighborFinset x).erase y).card = 2 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy), SimpleGraph.card_neighborFinset_eq_degree, hG x]
      have hy2 : ((G.neighborFinset y).erase x).card = 2 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset y x).mpr hxy.symm), SimpleGraph.card_neighborFinset_eq_degree, hG y]
      have hcard3' : ({a', b', c'} : Finset (Fin 8)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab', hac']), Finset.card_pair hbc']
      -- Extract the unique missing vertex of x and y in {a', b', c'}
      obtain ⟨mx, hmx⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hx_sub, hcard3', hx2])
      obtain ⟨my, hmy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hy_sub, hcard3', hy2])
      have hmx_in : mx ∈ ({a', b', c'} : Finset (Fin 8)) := (Finset.mem_sdiff.mp (hmx ▸ Finset.mem_singleton_self mx)).1
      have hmy_in : my ∈ ({a', b', c'} : Finset (Fin 8)) := (Finset.mem_sdiff.mp (hmy ▸ Finset.mem_singleton_self my)).1
      have hx_adj_of_ne : ∀ z ∈ ({a', b', c'} : Finset (Fin 8)), z ≠ mx → G.Adj x z := fun z hz hne => by
        by_contra hnot
        have : z ∈ ({a', b', c'} : Finset (Fin 8)) \ (G.neighborFinset x).erase y :=
          Finset.mem_sdiff.mpr ⟨hz, fun h => hnot ((G.mem_neighborFinset x z).mp (Finset.mem_of_mem_erase h))⟩
        rw [hmx, Finset.mem_singleton] at this; exact hne this
      have hy_adj_of_ne : ∀ z ∈ ({a', b', c'} : Finset (Fin 8)), z ≠ my → G.Adj y z := fun z hz hne => by
        by_contra hnot
        have : z ∈ ({a', b', c'} : Finset (Fin 8)) \ (G.neighborFinset y).erase x :=
          Finset.mem_sdiff.mpr ⟨hz, fun h => hnot ((G.mem_neighborFinset y z).mp (Finset.mem_of_mem_erase h))⟩
        rw [hmy, Finset.mem_singleton] at this; exact hne this
      have hx_not_mx : ¬ G.Adj x mx := fun h => by
        have h1 := (Finset.mem_sdiff.mp (hmx ▸ Finset.mem_singleton_self mx)).2
        have hne_my : mx ≠ y := by
          simp at hmx_in; rcases hmx_in with rfl | rfl | rfl
          · exact hy.2.2.2.1.symm
          · exact hy.2.2.2.2.1.symm
          · exact hy.2.2.2.2.2.1.symm
        exact h1 (Finset.mem_erase.mpr ⟨hne_my, (G.mem_neighborFinset x mx).mpr h⟩)
      have hy_not_my : ¬ G.Adj y my := fun h => by
        have h1 := (Finset.mem_sdiff.mp (hmy ▸ Finset.mem_singleton_self my)).2
        have hne_mx : my ≠ x := by
          simp at hmy_in; rcases hmy_in with rfl | rfl | rfl
          · exact hx.2.2.2.1.symm
          · exact hx.2.2.2.2.1.symm
          · exact hx.2.2.2.2.2.symm
        exact h1 (Finset.mem_erase.mpr ⟨hne_mx, (G.mem_neighborFinset y my).mpr h⟩)
      -- Can't have mx = my (then mx has neighbors only in {its triangle partner, other two of a',b',c'},
      -- forcing it adjacent to both other vertices of {a',b',c'}, giving those two degree 4!)
      have hmx_ne_my : mx ≠ my := by
        intro h; subst h
        -- The two vertices of {a', b', c'} \ {mx} are BOTH adjacent to x and y and their triangle partner,
        -- so they ALREADY have degree 3 and cannot be adjacent to mx; thus mx has degree ≤ 1, contradiction!
        have h2 : (({a', b', c'} : Finset (Fin 8)).erase mx).card = 2 := by rw [Finset.card_erase_of_mem hmx_in, hcard3']
        obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp h2
        have hu_mem : u ∈ ({a', b', c'} : Finset (Fin 8)) := Finset.mem_of_mem_erase (hpair ▸ Finset.mem_insert_self _ _)
        have hu_ne : u ≠ mx := Finset.ne_of_mem_erase (hpair ▸ Finset.mem_insert_self _ _)
        have hv_mem : v ∈ ({a', b', c'} : Finset (Fin 8)) := Finset.mem_of_mem_erase (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hv_ne : v ≠ mx := Finset.ne_of_mem_erase (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        -- u has 3 distinct neighbors: x, y, and its triangle partner t ∈ {a, b, c} -> cannot be adj to mx!
        have hnot_u_mx : ¬ G.Adj u mx := by
          intro humx
          have htri_u : ∃ t ∈ ({a, b, c} : Finset (Fin 8)), G.Adj u t := by
            simp at hu_mem; rcases hu_mem with rfl | rfl | rfl
            · exact ⟨a, by simp, eaa'.symm⟩
            · exact ⟨b, by simp, ebb'.symm⟩
            · exact ⟨c, by simp, ecc'.symm⟩
          obtain ⟨t, ht, hut⟩ := htri_u
          have htx : t ≠ x := by simp at ht; rcases ht with rfl | rfl | rfl; exact hx.1.symm; exact hx.2.1.symm; exact hx.2.2.1.symm
          have hty : t ≠ y := by simp at ht; rcases ht with rfl | rfl | rfl; exact hy.1.symm; exact hy.2.1.symm; exact hy.2.2.1.symm
          have htmx : t ≠ mx := by
            simp at ht hmx_in; rcases ht with rfl | rfl | rfl <;> rcases hmx_in with rfl | rfl | rfl
            · exact ha'a.symm
            · exact hb'a.symm
            · exact hc'a.symm
            · exact ha'b.symm
            · exact hb'b.symm
            · exact hc'b.symm
            · exact ha'c.symm
            · exact hb'c.symm
            · exact hc'c.symm
          have h4_sub : ({t, x, y, mx} : Finset (Fin 8)) ⊆ G.neighborFinset u := by
            intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl
            · exact (G.mem_neighborFinset _ _).mpr hut
            · exact (G.mem_neighborFinset _ _).mpr (hx_adj_of_ne u hu_mem hu_ne).symm
            · exact (G.mem_neighborFinset _ _).mpr (hy_adj_of_ne u hu_mem hu_ne).symm
            · exact (G.mem_neighborFinset _ _).mpr humx
          have hmx_nx : mx ≠ x := by simp at hmx_in; rcases hmx_in with rfl | rfl | rfl; exact hx.2.2.2.1.symm; exact hx.2.2.2.2.1.symm; exact hx.2.2.2.2.2.symm
          have hmx_ny : mx ≠ y := by simp at hmx_in; rcases hmx_in with rfl | rfl | rfl; exact hy.2.2.2.1.symm; exact hy.2.2.2.2.1.symm; exact hy.2.2.2.2.2.1.symm
          have h4_card : ({t, x, y, mx} : Finset (Fin 8)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [htx, hty, htmx]),
                Finset.card_insert_of_notMem (by simp [hy.2.2.2.2.2.2.symm, hmx_nx.symm]),
                Finset.card_pair hmx_ny.symm]
          have hle := Finset.card_le_card h4_sub
          rw [h4_card, SimpleGraph.card_neighborFinset_eq_degree, hG u] at hle; omega
        -- Same for v!
        have hnot_v_mx : ¬ G.Adj v mx := by
          intro hvmx
          have htri_v : ∃ t ∈ ({a, b, c} : Finset (Fin 8)), G.Adj v t := by
            simp at hv_mem; rcases hv_mem with rfl | rfl | rfl
            · exact ⟨a, by simp, eaa'.symm⟩
            · exact ⟨b, by simp, ebb'.symm⟩
            · exact ⟨c, by simp, ecc'.symm⟩
          obtain ⟨t, ht, hvt⟩ := htri_v
          have htx : t ≠ x := by simp at ht; rcases ht with rfl | rfl | rfl; exact hx.1.symm; exact hx.2.1.symm; exact hx.2.2.1.symm
          have hty : t ≠ y := by simp at ht; rcases ht with rfl | rfl | rfl; exact hy.1.symm; exact hy.2.1.symm; exact hy.2.2.1.symm
          have htmx : t ≠ mx := by
            simp at ht hmx_in; rcases ht with rfl | rfl | rfl <;> rcases hmx_in with rfl | rfl | rfl
            · exact ha'a.symm
            · exact hb'a.symm
            · exact hc'a.symm
            · exact ha'b.symm
            · exact hb'b.symm
            · exact hc'b.symm
            · exact ha'c.symm
            · exact hb'c.symm
            · exact hc'c.symm
          have h4_sub : ({t, x, y, mx} : Finset (Fin 8)) ⊆ G.neighborFinset v := by
            intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl
            · exact (G.mem_neighborFinset _ _).mpr hvt
            · exact (G.mem_neighborFinset _ _).mpr (hx_adj_of_ne v hv_mem hv_ne).symm
            · exact (G.mem_neighborFinset _ _).mpr (hy_adj_of_ne v hv_mem hv_ne).symm
            · exact (G.mem_neighborFinset _ _).mpr hvmx
          have hmx_nx : mx ≠ x := by simp at hmx_in; rcases hmx_in with rfl | rfl | rfl; exact hx.2.2.2.1.symm; exact hx.2.2.2.2.1.symm; exact hx.2.2.2.2.2.symm
          have hmx_ny : mx ≠ y := by simp at hmx_in; rcases hmx_in with rfl | rfl | rfl; exact hy.2.2.2.1.symm; exact hy.2.2.2.2.1.symm; exact hy.2.2.2.2.2.1.symm
          have h4_card : ({t, x, y, mx} : Finset (Fin 8)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [htx, hty, htmx]),
                Finset.card_insert_of_notMem (by simp [hy.2.2.2.2.2.2.symm, hmx_nx.symm]),
                Finset.card_pair hmx_ny.symm]
          have hle := Finset.card_le_card h4_sub
          rw [h4_card, SimpleGraph.card_neighborFinset_eq_degree, hG v] at hle; omega
        -- Now mx has neighbors only in {a, b, c} (at most 1!) -> degree ≤ 1, contradiction!
        have hmx_sub : G.neighborFinset mx ⊆ {a, b, c} := by
          intro w hw; have hadj := (G.mem_neighborFinset mx w).mp hw
          have hm := mem_of_card_eq h8 w; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | hw' | hw' | hw' | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · rw [hw'] at hadj
            by_cases h1 : a' = mx; exact absurd (h1 ▸ hadj) (G.loopless.irrefl _)
            have ha'uv : a' ∈ ({u, v} : Finset (Fin 8)) := hpair ▸ Finset.mem_erase.mpr ⟨h1, by simp⟩
            simp at ha'uv; rcases ha'uv with rfl | rfl; exact absurd hadj.symm hnot_u_mx; exact absurd hadj.symm hnot_v_mx
          · rw [hw'] at hadj
            by_cases h1 : b' = mx; exact absurd (h1 ▸ hadj) (G.loopless.irrefl _)
            have hb'uv : b' ∈ ({u, v} : Finset (Fin 8)) := hpair ▸ Finset.mem_erase.mpr ⟨h1, by simp⟩
            simp at hb'uv; rcases hb'uv with rfl | rfl; exact absurd hadj.symm hnot_u_mx; exact absurd hadj.symm hnot_v_mx
          · rw [hw'] at hadj
            by_cases h1 : c' = mx; exact absurd (h1 ▸ hadj) (G.loopless.irrefl _)
            have hc'uv : c' ∈ ({u, v} : Finset (Fin 8)) := hpair ▸ Finset.mem_erase.mpr ⟨h1, by simp⟩
            simp at hc'uv; rcases hc'uv with rfl | rfl; exact absurd hadj.symm hnot_u_mx; exact absurd hadj.symm hnot_v_mx
          · exact absurd hadj.symm hx_not_mx
          · exact absurd hadj.symm hy_not_my
        -- Even sharper: mx has at most 1 neighbor in {a, b, c}!
        have hmx_le1 : (G.neighborFinset mx).card ≤ 1 := by
          simp at hmx_in; rcases hmx_in with hmx_eq | hmx_eq | hmx_eq
          · rw [hmx_eq] at hmx_sub ⊢
            refine (Finset.card_le_card (t := {a}) fun w hw => ?_).trans (by simp)
            have h := hmx_sub hw; have hadj := (G.mem_neighborFinset a' w).mp hw
            simp at h ⊢; rcases h with rfl | rfl | rfl; rfl
            · exact absurd (hnbb a' hadj.symm) (not_or3 ha'a ha'c hab')
            · exact absurd (hnbc a' hadj.symm) (not_or3 ha'a ha'b hac')
          · rw [hmx_eq] at hmx_sub ⊢
            refine (Finset.card_le_card (t := {b}) fun w hw => ?_).trans (by simp)
            have h := hmx_sub hw; have hadj := (G.mem_neighborFinset b' w).mp hw
            simp at h ⊢; rcases h with rfl | rfl | rfl
            · exact absurd (hnba b' hadj.symm) (not_or3 hb'b hb'c hab'.symm)
            · rfl
            · exact absurd (hnbc b' hadj.symm) (not_or3 hb'a hb'b hbc')
          · rw [hmx_eq] at hmx_sub ⊢
            refine (Finset.card_le_card (t := {c}) fun w hw => ?_).trans (by simp)
            have h := hmx_sub hw; have hadj := (G.mem_neighborFinset c' w).mp hw
            simp at h ⊢; rcases h with rfl | rfl | rfl
            · exact absurd (hnba c' hadj.symm) (not_or3 hc'b hc'c hac'.symm)
            · exact absurd (hnbb c' hadj.symm) (not_or3 hc'a hc'c hbc'.symm)
            · rfl
        rw [SimpleGraph.card_neighborFinset_eq_degree, hG mx] at hmx_le1; omega
      -- Now mx ≠ my are two distinct elements of {a', b', c'}; let mz be the third!
      -- Helper to close Cubic8C given any permutation (p0, p1, p2, p3, p4, p5) of (a,b,c,a',b',c') where p3 = mx, p4 = my, p5 = mz:
      have hmakeC : ∀ (t0 t1 t2 u3 u4 u5 : Fin 8),
          t0 ≠ t1 → t0 ≠ t2 → t1 ≠ t2 →
          u3 ≠ t0 → u3 ≠ t1 → u3 ≠ t2 → u4 ≠ t0 → u4 ≠ t1 → u4 ≠ t2 → u5 ≠ t0 → u5 ≠ t1 → u5 ≠ t2 →
          u3 ≠ u4 → u3 ≠ u5 → u4 ≠ u5 →
          x ≠ t0 → x ≠ t1 → x ≠ t2 → x ≠ u3 → x ≠ u4 → x ≠ u5 →
          y ≠ t0 → y ≠ t1 → y ≠ t2 → y ≠ u3 → y ≠ u4 → y ≠ u5 →
          G.Adj t0 t1 → G.Adj t1 t2 → G.Adj t0 t2 →
          G.Adj t0 u3 → G.Adj t1 u4 → G.Adj t2 u5 →
          (∀ w, G.Adj t1 w → w = t0 ∨ w = t2 ∨ w = u4) →
          (∀ w, G.Adj t2 w → w = t0 ∨ w = t1 ∨ w = u5) →
          ¬ G.Adj x u3 → G.Adj x u4 → G.Adj x u5 → G.Adj y u3 → G.Adj y u5 →
          Nonempty (G ≃g Cubic8C) := by
        intro t0 t1 t2 u3 u4 u5 h01 h02 h12 h30 h31 h32 h40 h41 h42 h50 h51 h52 h34 h35 h45
          hx0 hx1 hx2 hx3 hx4 hx5 hy0 hy1 hy2 hy3 hy4 hy5
          et01 et12 et02 et03 et14 et25 hnb1' hnb2' hnx3 ex4 ex5 ey3 ey5
        -- u5 already has 3 neighbors {t2, x, y} so u3 ≁ u5!
        have hu5_nb : ∀ w, G.Adj u5 w → w = t2 ∨ w = x ∨ w = y := fun w hw => by
          simpa using adj_mem_of_card_sub (hG u5) (S := {t2, x, y})
            (fun z hz => by
              simp at hz; rcases hz with rfl | rfl | rfl
              · exact (G.mem_neighborFinset _ _).mpr et25.symm
              · exact (G.mem_neighborFinset _ _).mpr ex5.symm
              · exact (G.mem_neighborFinset _ _).mpr ey5.symm)
            (by rw [Finset.card_insert_of_notMem (by simp [hx2.symm, hy2.symm]), Finset.card_pair hy.2.2.2.2.2.2.symm]) hw
        have h8' : ({t0, t1, t2, u3, u4, u5, x, y} : Finset (Fin 8)).card = 8 := by
          rw [Finset.card_insert_of_notMem (by simp [h01, h02, h30.symm, h40.symm, h50.symm, hx0.symm, hy0.symm]),
              Finset.card_insert_of_notMem (by simp [h12, h31.symm, h41.symm, h51.symm, hx1.symm, hy1.symm]),
              Finset.card_insert_of_notMem (by simp [h32.symm, h42.symm, h52.symm, hx2.symm, hy2.symm]),
              Finset.card_insert_of_notMem (by simp [h34, h35, hx3.symm, hy3.symm]),
              Finset.card_insert_of_notMem (by simp [h45, hx4.symm, hy4.symm]),
              Finset.card_insert_of_notMem (by simp [hx5.symm, hy5.symm]), Finset.card_pair hy.2.2.2.2.2.2.symm]
        -- u3's 3 neighbors must be {t0, y, u4}, so G.Adj u3 u4!
        have eu34 : G.Adj u3 u4 := adj_all_of_sub_card (hG u3) (T := {t0, y, u4}) (fun w hw => by
          have hadj := (G.mem_neighborFinset u3 w).mp hw; have hm := mem_of_card_eq h8' w
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd (hnb1' u3 hadj.symm) (not_or3 h30 h32 h34)
          · exact absurd (hnb2' u3 hadj.symm) (not_or3 h30 h31 h35)
          · exact absurd hadj (G.loopless.irrefl _)
          · exact Or.inr (Or.inr rfl)
          · exact absurd (hu5_nb u3 hadj.symm) (not_or3 h32 hx3.symm hy3.symm)
          · exact absurd hadj.symm hnx3
          · exact Or.inr (Or.inl rfl))
          (by rw [Finset.card_insert_of_notMem (by simp [hy0.symm, h40.symm]), Finset.card_pair hy4]) u4 (by simp)
        let p : Fin 8 → Fin 8 := ![t0, t1, t2, u3, u4, u5, x, y]
        have hp_inj : Function.Injective p := by
          intro i j heq; fin_cases i <;> fin_cases j <;>
            simp [p, h01, h02, h12, h30, h31, h32, h40, h41, h42, h50, h51, h52, h34, h35, h45,
              hx0, hx1, hx2, hx3, hx4, hx5, hy0, hy1, hy2, hy3, hy4, hy5, hy.2.2.2.2.2.2,
              h01.symm, h02.symm, h12.symm, h30.symm, h31.symm, h32.symm, h40.symm, h41.symm, h42.symm,
              h50.symm, h51.symm, h52.symm, h34.symm, h35.symm, h45.symm,
              hx0.symm, hx1.symm, hx2.symm, hx3.symm, hx4.symm, hx5.symm,
              hy0.symm, hy1.symm, hy2.symm, hy3.symm, hy4.symm, hy5.symm, hy.2.2.2.2.2.2.symm] at heq ⊢
        exact regular_iso_of_le hG (fun v => by revert v; decide : Cubic8C.IsRegularOfDegree 3) p hp_inj (fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp [Cubic8C, p] at hij ⊢ <;>
            first | exact et01 | exact et01.symm | exact et12 | exact et12.symm | exact et02 | exact et02.symm
                  | exact et03 | exact et03.symm | exact et14 | exact et14.symm | exact et25 | exact et25.symm
                  | exact eu34 | exact eu34.symm | exact ex4 | exact ex4.symm | exact ex5 | exact ex5.symm
                  | exact ey3 | exact ey3.symm | exact ey5 | exact ey5.symm | exact hxy | exact hxy.symm)
      right; right; left
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmx_in hmy_in
      rcases hmx_in with hmx_eq | hmx_eq | hmx_eq <;> rcases hmy_in with hmy_eq | hmy_eq | hmy_eq
      · rw [hmx_eq, hmy_eq] at hmx_ne_my; exact absurd rfl hmx_ne_my
      · rw [hmx_eq] at hx_not_mx hx_adj_of_ne; rw [hmy_eq] at hy_adj_of_ne
        exact hmakeC a b c a' b' c' hab hac hbc ha'a ha'b ha'c hb'a hb'b hb'c hc'a hc'b hc'c hab' hac' hbc'
          hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2
          hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1
          eab ebc eac eaa' ebb' ecc' hnbb hnbc hx_not_mx
          (hx_adj_of_ne b' (by simp) hab'.symm) (hx_adj_of_ne c' (by simp) hac'.symm)
          (hy_adj_of_ne a' (by simp) hab') (hy_adj_of_ne c' (by simp) hbc'.symm)
      · rw [hmx_eq] at hx_not_mx hx_adj_of_ne; rw [hmy_eq] at hy_adj_of_ne
        exact hmakeC a c b a' c' b' hac hab hbc.symm ha'a ha'c ha'b hc'a hc'c hc'b hb'a hb'c hb'b hac' hab' hbc'.symm
          hx.1 hx.2.2.1 hx.2.1 hx.2.2.2.1 hx.2.2.2.2.2 hx.2.2.2.2.1
          hy.1 hy.2.2.1 hy.2.1 hy.2.2.2.1 hy.2.2.2.2.2.1 hy.2.2.2.2.1
          eac ebc.symm eab eaa' ecc' ebb' hnbc hnbb hx_not_mx
          (hx_adj_of_ne c' (by simp) hac'.symm) (hx_adj_of_ne b' (by simp) hab'.symm)
          (hy_adj_of_ne a' (by simp) hac') (hy_adj_of_ne b' (by simp) hbc')
      · rw [hmx_eq] at hx_not_mx hx_adj_of_ne; rw [hmy_eq] at hy_adj_of_ne
        exact hmakeC b a c b' a' c' hab.symm hbc hac hb'b hb'a hb'c ha'b ha'a ha'c hc'b hc'a hc'c hab'.symm hbc' hac'
          hx.2.1 hx.1 hx.2.2.1 hx.2.2.2.2.1 hx.2.2.2.1 hx.2.2.2.2.2
          hy.2.1 hy.1 hy.2.2.1 hy.2.2.2.2.1 hy.2.2.2.1 hy.2.2.2.2.2.1
          eab.symm eac ebc ebb' eaa' ecc' hnba (fun w hw => or3_comm12 (hnbc w hw)) hx_not_mx
          (hx_adj_of_ne a' (by simp) hab') (hx_adj_of_ne c' (by simp) hbc'.symm)
          (hy_adj_of_ne b' (by simp) hab'.symm) (hy_adj_of_ne c' (by simp) hac'.symm)
      · rw [hmx_eq, hmy_eq] at hmx_ne_my; exact absurd rfl hmx_ne_my
      · rw [hmx_eq] at hx_not_mx hx_adj_of_ne; rw [hmy_eq] at hy_adj_of_ne
        exact hmakeC b c a b' c' a' hbc hab.symm hac.symm hb'b hb'c hb'a hc'b hc'c hc'a ha'b ha'c ha'a hbc' hab'.symm hac'.symm
          hx.2.1 hx.2.2.1 hx.1 hx.2.2.2.2.1 hx.2.2.2.2.2 hx.2.2.2.1
          hy.2.1 hy.2.2.1 hy.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1 hy.2.2.2.1
          ebc eac.symm eab.symm ebb' ecc' eaa' (fun w hw => or3_comm12 (hnbc w hw)) hnba hx_not_mx
          (hx_adj_of_ne c' (by simp) hbc'.symm) (hx_adj_of_ne a' (by simp) hab')
          (hy_adj_of_ne b' (by simp) hbc') (hy_adj_of_ne a' (by simp) hac')
      · rw [hmx_eq] at hx_not_mx hx_adj_of_ne; rw [hmy_eq] at hy_adj_of_ne
        exact hmakeC c a b c' a' b' hac.symm hbc.symm hab hc'c hc'a hc'b ha'c ha'a ha'b hb'c hb'a hb'b hac'.symm hbc'.symm hab'
          hx.2.2.1 hx.1 hx.2.1 hx.2.2.2.2.2 hx.2.2.2.1 hx.2.2.2.2.1
          hy.2.2.1 hy.1 hy.2.1 hy.2.2.2.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1
          eac.symm eab ebc.symm ecc' eaa' ebb' (fun w hw => or3_comm12 (hnba w hw)) (fun w hw => or3_comm12 (hnbb w hw)) hx_not_mx
          (hx_adj_of_ne a' (by simp) hac') (hx_adj_of_ne b' (by simp) hbc')
          (hy_adj_of_ne c' (by simp) hac'.symm) (hy_adj_of_ne b' (by simp) hab'.symm)
      · rw [hmx_eq] at hx_not_mx hx_adj_of_ne; rw [hmy_eq] at hy_adj_of_ne
        exact hmakeC c b a c' b' a' hbc.symm hac.symm hab.symm hc'c hc'b hc'a hb'c hb'b hb'a ha'c ha'b ha'a hbc'.symm hac'.symm hab'.symm
          hx.2.2.1 hx.2.1 hx.1 hx.2.2.2.2.2 hx.2.2.2.2.1 hx.2.2.2.1
          hy.2.2.1 hy.2.1 hy.1 hy.2.2.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.1
          ebc.symm eab.symm eac.symm ecc' ebb' eaa' (fun w hw => or3_comm12 (hnbb w hw)) (fun w hw => or3_comm12 (hnba w hw)) hx_not_mx
          (hx_adj_of_ne b' (by simp) hbc') (hx_adj_of_ne a' (by simp) hac')
          (hy_adj_of_ne c' (by simp) hbc'.symm) (hy_adj_of_ne a' (by simp) hab')
      · rw [hmx_eq, hmy_eq] at hmx_ne_my; exact absurd rfl hmx_ne_my
    · -- Subcase 1b(i): ¬ G.Adj x y -> x and y both adjacent to all of {a', b', c'} -> Cubic8B!
      right; left
      have hx_all := adj_all_of_sub_card (hG x) (T := {a', b', c'}) (fun w hw => by
        have hadj := (G.mem_neighborFinset x w).mp hw; have hm := mem_of_card_eq h8 w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (hnba x hadj.symm) (not_or3 hx.2.1 hx.2.2.1 hx.2.2.2.1)
        · exact absurd (hnbb x hadj.symm) (not_or3 hx.1 hx.2.2.1 hx.2.2.2.2.1)
        · exact absurd (hnbc x hadj.symm) (not_or3 hx.1 hx.2.1 hx.2.2.2.2.2)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact absurd hadj hxy)
        (by rw [Finset.card_insert_of_notMem (by simp [hab', hac']), Finset.card_pair hbc'])
      have hy_all := adj_all_of_sub_card (hG y) (T := {a', b', c'}) (fun w hw => by
        have hadj := (G.mem_neighborFinset y w).mp hw; have hm := mem_of_card_eq h8 w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (hnba y hadj.symm) (not_or3 hy.2.1 hy.2.2.1 hy.2.2.2.1)
        · exact absurd (hnbb y hadj.symm) (not_or3 hy.1 hy.2.2.1 hy.2.2.2.2.1)
        · exact absurd (hnbc y hadj.symm) (not_or3 hy.1 hy.2.1 hy.2.2.2.2.2.1)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hadj.symm hxy
        · exact absurd hadj (G.loopless.irrefl _))
        (by rw [Finset.card_insert_of_notMem (by simp [hab', hac']), Finset.card_pair hbc'])
      have exa' : G.Adj a' x := (hx_all a' (by simp)).symm
      have exb' : G.Adj b' x := (hx_all b' (by simp)).symm
      have exc' : G.Adj c' x := (hx_all c' (by simp)).symm
      have eya' : G.Adj a' y := (hy_all a' (by simp)).symm
      have eyb' : G.Adj b' y := (hy_all b' (by simp)).symm
      have eyc' : G.Adj c' y := (hy_all c' (by simp)).symm
      let p : Fin 8 → Fin 8 := ![a, b, c, a', b', c', x, y]
      have hp_inj : Function.Injective p := by
        intro i j heq; fin_cases i <;> fin_cases j <;>
          simp [p, hab, hac, hbc, ha'a, ha'b, ha'c, hb'a, hb'b, hb'c, hc'a, hc'b, hc'c, hab', hac', hbc',
            hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2,
            hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2.1, hy.2.2.2.2.2.2,
            hab.symm, hac.symm, hbc.symm, ha'a.symm, ha'b.symm, ha'c.symm,
            hb'a.symm, hb'b.symm, hb'c.symm, hc'a.symm, hc'b.symm, hc'c.symm, hab'.symm, hac'.symm, hbc'.symm,
            hx.1.symm, hx.2.1.symm, hx.2.2.1.symm, hx.2.2.2.1.symm, hx.2.2.2.2.1.symm, hx.2.2.2.2.2.symm,
            hy.1.symm, hy.2.1.symm, hy.2.2.1.symm, hy.2.2.2.1.symm, hy.2.2.2.2.1.symm, hy.2.2.2.2.2.1.symm, hy.2.2.2.2.2.2.symm] at heq ⊢
      exact regular_iso_of_le hG (fun v => by revert v; decide : Cubic8B.IsRegularOfDegree 3) p hp_inj (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp [Cubic8B, p] at hij ⊢ <;>
          first | exact eab | exact eab.symm | exact eac | exact eac.symm | exact ebc | exact ebc.symm
                | exact eaa' | exact eaa'.symm | exact ebb' | exact ebb'.symm | exact ecc' | exact ecc'.symm
                | exact exa' | exact exa'.symm | exact exb' | exact exb'.symm | exact exc' | exact exc'.symm
                | exact eya' | exact eya'.symm | exact eyb' | exact eyb'.symm | exact eyc' | exact eyc'.symm)
  · -- Case 2: Triangle-free -> either Q_3 = PrismGraph 4 (W = K_{1,3}) or M_8 = MobiusLadder 4 (W = P_4)!
    right; right; right
    push Not at htri
    have hcard0 : (G.neighborFinset 0).card = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hG 0]
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset 0).card)
    obtain ⟨b, c, hbc, hpair0⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem ha, hcard0])
    have e0a : G.Adj 0 a := (G.mem_neighborFinset 0 a).mp ha
    have hb_er : b ∈ (G.neighborFinset 0).erase a := hpair0 ▸ Finset.mem_insert_self _ _
    have hc_er : c ∈ (G.neighborFinset 0).erase a := hpair0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have e0b : G.Adj 0 b := (G.mem_neighborFinset 0 b).mp (Finset.mem_of_mem_erase hb_er)
    have e0c : G.Adj 0 c := (G.mem_neighborFinset 0 c).mp (Finset.mem_of_mem_erase hc_er)
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb_er).symm
    have hac : a ≠ c := (Finset.ne_of_mem_erase hc_er).symm
    have h0a : (0 : Fin 8) ≠ a := G.ne_of_adj e0a
    have h0b : (0 : Fin 8) ≠ b := G.ne_of_adj e0b
    have h0c : (0 : Fin 8) ≠ c := G.ne_of_adj e0c
    have hnb0 : ∀ w, G.Adj 0 w ↔ w = a ∨ w = b ∨ w = c := fun w => by
      have hset : G.neighborFinset 0 = {a, b, c} := by
        rw [← Finset.insert_erase ha, hpair0]
      rw [← G.mem_neighborFinset 0 w, hset]; simp
    let N : Finset (Fin 8) := {a, b, c}
    let W : Finset (Fin 8) := Finset.univ \ {(0 : Fin 8), a, b, c}
    have hN_card : N.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hW_card : W.card = 4 := by
      have h4 : ({(0 : Fin 8), a, b, c} : Finset (Fin 8)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h0a, h0b, h0c]), hN_card]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h4]
    -- Every w ∈ W is not adjacent to 0, so its neighbors partition into N and W!
    have hw_not0 : ∀ w ∈ W, ¬ G.Adj 0 w := fun w hw h0w => by
      have hnot := (Finset.mem_sdiff.mp hw).2
      rcases (hnb0 w).mp h0w with rfl | rfl | rfl <;> exact hnot (by simp)
    -- Every u ∈ N has 0 as 1 neighbor and its other 2 neighbors in W (since N is independent by triangle-free!)
    have hN_degW : ∀ u ∈ N, (G.neighborFinset u ∩ W).card = 2 := by
      intro u hu
      have h0u : G.Adj 0 u := (hnb0 u).mpr (by simpa [N] using hu)
      have heq : G.neighborFinset u ∩ W = (G.neighborFinset u).erase 0 := by
        ext v; simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset, W, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨huv, hv0, _⟩; exact ⟨hv0, huv⟩
        · rintro ⟨hv0, huv⟩
          refine ⟨huv, hv0, fun h => ?_, fun h => ?_, fun h => ?_⟩
          · exact htri 0 u a h0u (h ▸ huv) e0a
          · exact htri 0 u b h0u (h ▸ huv) e0b
          · exact htri 0 u c h0u (h ▸ huv) e0c
      rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset u 0).mpr h0u.symm),
          SimpleGraph.card_neighborFinset_eq_degree, hG u]
    -- Sum of degrees inside W: ∑_{w ∈ W} |N(w) ∩ W| = 4*3 - ∑_{u ∈ N} |N(u) ∩ W| = 12 - 6 = 6!
    have hsum_W : ∑ w ∈ W, (G.neighborFinset w ∩ W).card = 6 := by
      have hpart : ∀ w ∈ W, (G.neighborFinset w ∩ W).card + (G.neighborFinset w ∩ N).card = 3 := by
        intro w hw
        have hdisj : Disjoint (G.neighborFinset w ∩ W) (G.neighborFinset w ∩ N) :=
          Finset.disjoint_left.mpr fun v h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (by
              have := (Finset.mem_inter.mp h2).2; simp [N] at this ⊢; tauto)
        have hunion : (G.neighborFinset w ∩ W) ∪ (G.neighborFinset w ∩ N) = G.neighborFinset w := by
          ext v; simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
            W, N, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hwv
            by_cases hvN : v = a ∨ v = b ∨ v = c
            · exact Or.inr ⟨hwv, hvN⟩
            · push Not at hvN
              have hv0 : v ≠ 0 := fun h => hw_not0 w hw (h ▸ hwv.symm)
              exact Or.inl ⟨hwv, hv0, hvN.1, hvN.2.1, hvN.2.2⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion, SimpleGraph.card_neighborFinset_eq_degree, hG w]
      have hsum_WN : ∑ w ∈ W, (G.neighborFinset w ∩ N).card = ∑ u ∈ N, (G.neighborFinset u ∩ W).card := by
        simp_rw [Finset.card_eq_sum_ones]
        have h1 : ∀ w ∈ W, (∑ _ ∈ G.neighborFinset w ∩ N, (1 : ℕ)) = ∑ u ∈ N, if G.Adj w u then 1 else 0 := fun w _ => by
          rw [← Finset.sum_filter]; congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, and_comm]
        have h2 : ∀ u ∈ N, (∑ _ ∈ G.neighborFinset u ∩ W, (1 : ℕ)) = ∑ w ∈ W, if G.Adj u w then 1 else 0 := fun u _ => by
          rw [← Finset.sum_filter]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by simp [G.adj_comm]
      have hsum3 : ∑ w ∈ W, ((G.neighborFinset w ∩ W).card + (G.neighborFinset w ∩ N).card) = 12 := by
        rw [Finset.sum_congr rfl hpart, Finset.sum_const, hW_card, smul_eq_mul]
      rw [Finset.sum_add_distrib, hsum_WN, Finset.sum_congr rfl hN_degW, Finset.sum_const, hN_card, smul_eq_mul] at hsum3
      omega
    -- Split: does some w₀ ∈ W have degree 3 inside W (K_{1,3} -> Q_3), or all ≤ 2 (P_4 -> M_8)?
    by_cases hstar : ∃ w₀ ∈ W, (G.neighborFinset w₀ ∩ W).card = 3
    · -- Subcase 2a: G[W] = K_{1,3} -> Q_3 = PrismGraph 4!
      left
      obtain ⟨w₀, hw₀W, hw₀_deg⟩ := hstar
      have hW_er : (W.erase w₀).card = 3 := by rw [Finset.card_erase_of_mem hw₀W, hW_card]
      have hsub_w0 : G.neighborFinset w₀ ∩ W ⊆ W.erase w₀ := fun v hv =>
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w₀ v).mp (Finset.mem_inter.mp hv).1)).symm,
          (Finset.mem_inter.mp hv).2⟩
      have heq_w0 : G.neighborFinset w₀ ∩ W = W.erase w₀ :=
        Finset.eq_of_subset_of_card_le hsub_w0 (by omega)
      -- Since G[W] is triangle-free and w₀ is adjacent to all 3 vertices of W.erase w₀, W.erase w₀ is independent!
      -- Hence every w ∈ W.erase w₀ has 1 neighbor in W (w₀) and 2 neighbors in N (missing 1 vertex of N)!
      -- Wait: each u ∈ N has 2 neighbors in W, and w₀ has NO neighbors in N (all 3 neighbors of w₀ are in W)!
      -- So between N (size 3) and W.erase w₀ (size 3), every vertex has degree 2, i.e., the non-edges form a bijection!
      have hmiss_N : ∀ u ∈ N, ∃! w ∈ W.erase w₀, ¬ G.Adj u w := by
        intro u hu
        have hu_sub : G.neighborFinset u ∩ W ⊆ W.erase w₀ := fun w hw => by
          refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hw).2⟩
          intro h; rw [h] at hw
          have hw0u : G.Adj w₀ u := ((G.mem_neighborFinset u w₀).mp (Finset.mem_inter.mp hw).1).symm
          have h4_sub : insert u (W.erase w₀) ⊆ G.neighborFinset w₀ := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact (G.mem_neighborFinset _ _).mpr hw0u
            · exact (Finset.mem_inter.mp (heq_w0 ▸ hz')).1
          have hu_not : u ∉ W.erase w₀ := fun h =>
            (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).2 (by simp [N] at hu ⊢; tauto)
          have hle := Finset.card_le_card h4_sub
          rw [Finset.card_insert_of_notMem hu_not, hW_er, SimpleGraph.card_neighborFinset_eq_degree, hG w₀] at hle; omega
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hu_sub, hW_er, hN_degW u hu])
        refine ⟨w, ⟨(Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1, fun hadj =>
          (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).2
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr hadj, Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1⟩)⟩,
          fun w' ⟨hw'W, hnot⟩ => ?_⟩
        have : w' ∈ (W.erase w₀) \ (G.neighborFinset u ∩ W) :=
          Finset.mem_sdiff.mpr ⟨hw'W, fun h => hnot ((G.mem_neighborFinset u w').mp (Finset.mem_inter.mp h).1)⟩
        rw [hw, Finset.mem_singleton] at this; exact this
      -- Each w ∈ W.erase w₀ has degree 2 in N (so misses 1 vertex of N), hence the 3 missing vertices for a, b, c are DISTINCT!
      have hw_degN : ∀ w ∈ W.erase w₀, (G.neighborFinset w ∩ N).card = 2 := by
        intro w hw
        have hw0w : G.Adj w₀ w := (G.mem_neighborFinset w₀ w).mp (Finset.mem_inter.mp (heq_w0 ▸ hw)).1
        have heq : G.neighborFinset w ∩ N = (G.neighborFinset w).erase w₀ := by
          ext z; simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hwz, hzN⟩
            exact ⟨fun h => (Finset.mem_sdiff.mp hw₀W).2 (by rw [← h]; simp [N] at hzN ⊢; tauto), hwz⟩
          · rintro ⟨hzw0, hwz⟩
            refine ⟨hwz, ?_⟩
            by_contra hznotN
            have hz0 : z ≠ 0 := fun h => hw_not0 w (Finset.mem_of_mem_erase hw) (h ▸ hwz.symm)
            have hzW : z ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by
              simp only [N, Finset.mem_insert, Finset.mem_singleton, not_or] at hznotN ⊢; tauto⟩
            have hz_er : z ∈ W.erase w₀ := Finset.mem_erase.mpr ⟨hzw0, hzW⟩
            exact htri w₀ w z hw0w hwz ((G.mem_neighborFinset w₀ z).mp (Finset.mem_inter.mp (heq_w0 ▸ hz_er)).1)
        rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset w w₀).mpr hw0w.symm),
            SimpleGraph.card_neighborFinset_eq_degree, hG w]
      obtain ⟨w1, ⟨hw1_er, hna1⟩, hwa_u⟩ := hmiss_N a (by simp [N])
      obtain ⟨w2, ⟨hw2_er, hnb2⟩, hwb_u⟩ := hmiss_N b (by simp [N])
      obtain ⟨w3, ⟨hw3_er, hnc3⟩, hwc_u⟩ := hmiss_N c (by simp [N])
      have hdistinct_w : ∀ u₁ u₂ : Fin 8, u₁ ∈ N → u₂ ∈ N → u₁ ≠ u₂ →
          ∀ w ∈ W.erase w₀, ¬ G.Adj u₁ w → ¬ G.Adj u₂ w → False := by
        intro u₁ u₂ hu₁ hu₂ hne w hw h1 h2
        have hsub : G.neighborFinset w ∩ N ⊆ N \ {u₁, u₂} := by
          intro z hz; refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).2, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq]
          exact ⟨fun h => h1 (by have h' := (G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1; rw [h] at h'; exact h'.symm),
                 fun h => h2 (by have h' := (G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1; rw [h] at h'; exact h'.symm)⟩
        have hle := Finset.card_le_card hsub
        have hsub2 : ({u₁, u₂} : Finset (Fin 8)) ⊆ N := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        rw [hw_degN w hw, Finset.card_sdiff_of_subset hsub2, hN_card, Finset.card_pair hne] at hle; omega
      have hw12 : w1 ≠ w2 := fun h => hdistinct_w a b (by simp [N]) (by simp [N]) hab w1 hw1_er hna1 (h ▸ hnb2)
      have hw13 : w1 ≠ w3 := fun h => hdistinct_w a c (by simp [N]) (by simp [N]) hac w1 hw1_er hna1 (h ▸ hnc3)
      have hw23 : w2 ≠ w3 := fun h => hdistinct_w b c (by simp [N]) (by simp [N]) hbc w2 hw2_er hnb2 (h ▸ hnc3)
      have hadj_a2 : G.Adj a w2 := by by_contra h; exact hw12 (hwa_u w2 ⟨hw2_er, h⟩).symm
      have hadj_a3 : G.Adj a w3 := by by_contra h; exact hw13 (hwa_u w3 ⟨hw3_er, h⟩).symm
      have hadj_b1 : G.Adj b w1 := by by_contra h; exact hw12 (hwb_u w1 ⟨hw1_er, h⟩)
      have hadj_b3 : G.Adj b w3 := by by_contra h; exact hw23 (hwb_u w3 ⟨hw3_er, h⟩).symm
      have hadj_c1 : G.Adj c w1 := by by_contra h; exact hw13 (hwc_u w1 ⟨hw1_er, h⟩)
      have hadj_c2 : G.Adj c w2 := by by_contra h; exact hw23 (hwc_u w2 ⟨hw2_er, h⟩)
      have ew01 : G.Adj w₀ w1 := (G.mem_neighborFinset w₀ w1).mp (Finset.mem_inter.mp (heq_w0 ▸ hw1_er)).1
      have ew02 : G.Adj w₀ w2 := (G.mem_neighborFinset w₀ w2).mp (Finset.mem_inter.mp (heq_w0 ▸ hw2_er)).1
      have ew03 : G.Adj w₀ w3 := (G.mem_neighborFinset w₀ w3).mp (Finset.mem_inter.mp (heq_w0 ▸ hw3_er)).1
      -- Map to PrismGraph 4: u0=0, u1=a, u2=w3, u3=b, v0=c, v1=w2, v2=w0, v3=w1!
      have hw_out : ∀ w ∈ W, w ≠ 0 ∧ w ≠ a ∧ w ≠ b ∧ w ≠ c := fun w hw => by
        have := (Finset.mem_sdiff.mp hw).2; simpa using this
      have ho0 := hw_out w₀ hw₀W
      have ho1 := hw_out w1 (Finset.mem_of_mem_erase hw1_er)
      have ho2 := hw_out w2 (Finset.mem_of_mem_erase hw2_er)
      have ho3 := hw_out w3 (Finset.mem_of_mem_erase hw3_er)
      have h01' : w₀ ≠ w1 := (Finset.ne_of_mem_erase hw1_er).symm
      have h02' : w₀ ≠ w2 := (Finset.ne_of_mem_erase hw2_er).symm
      have h03' : w₀ ≠ w3 := (Finset.ne_of_mem_erase hw3_er).symm
      let p : Fin 8 → Fin 8 := ![0, a, w3, b, c, w2, w₀, w1]
      have hp_inj : Function.Injective p := by
        intro i j heq; fin_cases i <;> fin_cases j <;>
          simp [p, h0a, h0b, h0c, hab, hac, hbc, hw12, hw13, hw23, h01', h02', h03',
            ho0.1, ho0.2.1, ho0.2.2.1, ho0.2.2.2, ho1.1, ho1.2.1, ho1.2.2.1, ho1.2.2.2,
            ho2.1, ho2.2.1, ho2.2.2.1, ho2.2.2.2, ho3.1, ho3.2.1, ho3.2.2.1, ho3.2.2.2,
            h0a.symm, h0b.symm, h0c.symm, hab.symm, hac.symm, hbc.symm,
            hw12.symm, hw13.symm, hw23.symm, h01'.symm, h02'.symm, h03'.symm,
            ho0.1.symm, ho0.2.1.symm, ho0.2.2.1.symm, ho0.2.2.2.symm,
            ho1.1.symm, ho1.2.1.symm, ho1.2.2.1.symm, ho1.2.2.2.symm,
            ho2.1.symm, ho2.2.1.symm, ho2.2.2.1.symm, ho2.2.2.2.symm,
            ho3.1.symm, ho3.2.1.symm, ho3.2.2.1.symm, ho3.2.2.2.symm] at heq ⊢
      exact regular_iso_of_le hG (prismGraph_isRegularOfDegree (by omega : 3 ≤ 4)) p hp_inj (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp [PrismGraph, p] at hij ⊢ <;>
          first | exact e0a | exact e0a.symm | exact e0b | exact e0b.symm | exact e0c | exact e0c.symm
                | exact hadj_a2 | exact hadj_a2.symm | exact hadj_a3 | exact hadj_a3.symm
                | exact hadj_b1 | exact hadj_b1.symm | exact hadj_b3 | exact hadj_b3.symm
                | exact hadj_c1 | exact hadj_c1.symm | exact hadj_c2 | exact hadj_c2.symm
                | exact ew01 | exact ew01.symm | exact ew02 | exact ew02.symm | exact ew03 | exact ew03.symm)
    · -- Subcase 2b: every w ∈ W has deg_W(w) ≤ 2 -> G[W] = P_4 -> M_8 = MobiusLadder 4!
      right
      push Not at hstar
      have hw_le2 : ∀ w ∈ W, (G.neighborFinset w ∩ W).card ≤ 2 := fun w hw => by
        have hsub : G.neighborFinset w ∩ W ⊆ W.erase w := fun z hz =>
          Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1)).symm,
            (Finset.mem_inter.mp hz).2⟩
        have hle := (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hw, hW_card])
        have hne3 := hstar w hw; omega
      -- No vertex in W has deg_W = 0 (else remaining 3 vertices have sum of degrees 6, hence a triangle!)
      have hw_ge1 : ∀ w ∈ W, 1 ≤ (G.neighborFinset w ∩ W).card := by
        intro w hw
        by_contra h0; push Not at h0
        have hw0 : (G.neighborFinset w ∩ W).card = 0 := by omega
        have hsum3 : ∑ z ∈ W.erase w, (G.neighborFinset z ∩ W).card = 6 := by
          have := Finset.add_sum_erase W (fun z => (G.neighborFinset z ∩ W).card) hw
          rw [hw0, zero_add] at this; omega
        have hall2 : ∀ z ∈ W.erase w, (G.neighborFinset z ∩ W).card = 2 := fun z hz => by
          have heq := Finset.sum_eq_sum_iff_of_le (s := W.erase w) (f := fun x => (G.neighborFinset x ∩ W).card)
            (g := fun _ => 2) (fun x hx => hw_le2 x (Finset.mem_of_mem_erase hx))
          have h6 : ∑ x ∈ W.erase w, (G.neighborFinset x ∩ W).card = ∑ _x ∈ W.erase w, 2 := by
            rw [hsum3, Finset.sum_const, Finset.card_erase_of_mem hw, hW_card, smul_eq_mul]
          exact heq.mp h6 z hz
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw, hW_card]; omega)
        obtain ⟨y, z, hyz, hpair⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hw, hW_card])
        have hsub_t : ∀ u ∈ W.erase w, G.neighborFinset u ∩ W ⊆ (W.erase w).erase u := fun u hu v hv => by
          refine Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hv).1)).symm,
            Finset.mem_erase.mpr ⟨fun h => ?_, (Finset.mem_inter.mp hv).2⟩⟩
          rw [h] at hv
          have huw : u ∈ G.neighborFinset w ∩ W := Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset w u).mpr ((G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hv).1).symm,
             Finset.mem_of_mem_erase hu⟩
          rw [Finset.card_eq_zero.mp hw0] at huw; exact Finset.notMem_empty u huw
        have hxy_adj : G.Adj x y := by
          have heq := Finset.eq_of_subset_of_card_le (hsub_t x hx)
            (by rw [hall2 x hx, Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hw, hW_card])
          have : y ∈ G.neighborFinset x ∩ W := heq ▸ hpair ▸ Finset.mem_insert_self _ _
          exact (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp this).1
        have hxz_adj : G.Adj x z := by
          have heq := Finset.eq_of_subset_of_card_le (hsub_t x hx)
            (by rw [hall2 x hx, Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hw, hW_card])
          have : z ∈ G.neighborFinset x ∩ W := heq ▸ hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact (G.mem_neighborFinset x z).mp (Finset.mem_inter.mp this).1
        have hy_mem : y ∈ W.erase w := Finset.mem_of_mem_erase (hpair ▸ Finset.mem_insert_self _ _)
        have hz_mem : z ∈ W.erase w := Finset.mem_of_mem_erase (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hyz_adj : G.Adj y z := by
          have heq := Finset.eq_of_subset_of_card_le (hsub_t y hy_mem)
            (by rw [hall2 y hy_mem, Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem hw, hW_card])
          have : z ∈ G.neighborFinset y ∩ W := heq ▸ Finset.mem_erase.mpr ⟨hyz.symm, hz_mem⟩
          exact (G.mem_neighborFinset y z).mp (Finset.mem_inter.mp this).1
        exact htri x y z hxy_adj hyz_adj hxz_adj
      -- So W has two vertices of deg_W = 2 (say w1, w2) and two of deg_W = 1 (say w0, w3) forming path w0-w1-w2-w3!
      have hcard_d2 : (W.filter (fun w => (G.neighborFinset w ∩ W).card = 2)).card = 2 := by
        have hsum_ind : ∑ w ∈ W, (G.neighborFinset w ∩ W).card =
            W.card + (W.filter (fun w => (G.neighborFinset w ∩ W).card = 2)).card := by
          rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w hw => ?_
          have h1 := hw_ge1 w hw; have h2 := hw_le2 w hw; split_ifs <;> omega
        rw [hsum_W, hW_card] at hsum_ind; omega
      obtain ⟨w1, w2, hw12, hd2_eq⟩ := Finset.card_eq_two.mp hcard_d2
      have hw1_f : w1 ∈ W.filter (fun w => (G.neighborFinset w ∩ W).card = 2) := hd2_eq ▸ Finset.mem_insert_self _ _
      have hw2_f : w2 ∈ W.filter (fun w => (G.neighborFinset w ∩ W).card = 2) := hd2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hw1W : w1 ∈ W := (Finset.mem_filter.mp hw1_f).1
      have hw2W : w2 ∈ W := (Finset.mem_filter.mp hw2_f).1
      have hw1_d : (G.neighborFinset w1 ∩ W).card = 2 := (Finset.mem_filter.mp hw1_f).2
      have hw2_d : (G.neighborFinset w2 ∩ W).card = 2 := (Finset.mem_filter.mp hw2_f).2
      have hcard_d1 : (W \ {w1, w2}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption),
            hW_card, Finset.card_pair hw12]
      obtain ⟨u0, u3, hu03, hd1_eq⟩ := Finset.card_eq_two.mp hcard_d1
      have hu0_s : u0 ∈ W \ {w1, w2} := hd1_eq ▸ Finset.mem_insert_self _ _
      have hu3_s : u3 ∈ W \ {w1, w2} := hd1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hu0W : u0 ∈ W := (Finset.mem_sdiff.mp hu0_s).1
      have hu3W : u3 ∈ W := (Finset.mem_sdiff.mp hu3_s).1
      have hu0_ne : u0 ≠ w1 ∧ u0 ≠ w2 := by simpa using (Finset.mem_sdiff.mp hu0_s).2
      have hu3_ne : u3 ≠ w1 ∧ u3 ≠ w2 := by simpa using (Finset.mem_sdiff.mp hu3_s).2
      have hu0_d : (G.neighborFinset u0 ∩ W).card = 1 := by
        have h1 := hw_ge1 u0 hu0W; have h2 := hw_le2 u0 hu0W
        have hne2 : (G.neighborFinset u0 ∩ W).card ≠ 2 := fun h => by
          have : u0 ∈ ({w1, w2} : Finset (Fin 8)) := hd2_eq ▸ Finset.mem_filter.mpr ⟨hu0W, h⟩
          simp at this; tauto
        omega
      have hu3_d : (G.neighborFinset u3 ∩ W).card = 1 := by
        have h1 := hw_ge1 u3 hu3W; have h2 := hw_le2 u3 hu3W
        have hne2 : (G.neighborFinset u3 ∩ W).card ≠ 2 := fun h => by
          have : u3 ∈ ({w1, w2} : Finset (Fin 8)) := hd2_eq ▸ Finset.mem_filter.mpr ⟨hu3W, h⟩
          simp at this; tauto
        omega
      -- w1 MUST be adjacent to w2 (otherwise w1 is adj to BOTH u0 and u3, and w2 is also adj to BOTH u0 and u3,
      -- giving u0 degree 2 inside W, contradiction!)
      have ew12 : G.Adj w1 w2 := by
        by_contra hnot
        have hsub1 : G.neighborFinset w1 ∩ W ⊆ {u0, u3} := fun z hz => by
          have hzW := (Finset.mem_inter.mp hz).2
          have hadj := (G.mem_neighborFinset w1 z).mp (Finset.mem_inter.mp hz).1
          have h1 : z ≠ w1 := (G.ne_of_adj hadj).symm
          have h2 : z ≠ w2 := fun h => hnot (h ▸ hadj)
          have : z ∈ W \ {w1, w2} := Finset.mem_sdiff.mpr ⟨hzW, by simp [h1, h2]⟩
          rwa [hd1_eq] at this
        have hsub2 : G.neighborFinset w2 ∩ W ⊆ {u0, u3} := fun z hz => by
          have hzW := (Finset.mem_inter.mp hz).2
          have hadj := (G.mem_neighborFinset w2 z).mp (Finset.mem_inter.mp hz).1
          have h1 : z ≠ w2 := (G.ne_of_adj hadj).symm
          have h2 : z ≠ w1 := fun h => hnot (h ▸ hadj).symm
          have : z ∈ W \ {w1, w2} := Finset.mem_sdiff.mpr ⟨hzW, by simp [h1, h2]⟩
          rwa [hd1_eq] at this
        have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [hw1_d, Finset.card_pair hu03])
        have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [hw2_d, Finset.card_pair hu03])
        have h1u0 : G.Adj u0 w1 := ((G.mem_neighborFinset w1 u0).mp (Finset.mem_inter.mp (heq1 ▸ Finset.mem_insert_self _ _)).1).symm
        have h2u0 : G.Adj u0 w2 := ((G.mem_neighborFinset w2 u0).mp (Finset.mem_inter.mp (heq2 ▸ Finset.mem_insert_self _ _)).1).symm
        have h2sub : ({w1, w2} : Finset (Fin 8)) ⊆ G.neighborFinset u0 ∩ W := fun z hz => by
          simp at hz; rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ‹_›, ‹_›⟩
        have hle := Finset.card_le_card h2sub; rw [Finset.card_pair hw12, hu0_d] at hle; omega
      -- Now w1 has a unique second neighbor in {u0, u3} (call it w0), and w2 has the other (call it w3)!
      have hex_path : ∃ w0 w3 : Fin 8, w0 ∈ W ∧ w3 ∈ W ∧
          w0 ≠ w1 ∧ w0 ≠ w2 ∧ w3 ≠ w1 ∧ w3 ≠ w2 ∧ w0 ≠ w3 ∧
          G.Adj w0 w1 ∧ G.Adj w2 w3 ∧
          (G.neighborFinset w0 ∩ W).card = 1 ∧ (G.neighborFinset w3 ∩ W).card = 1 := by
        have h1er : ((G.neighborFinset w1 ∩ W).erase w2).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 w2).mpr ew12, hw2W⟩), hw1_d]
        obtain ⟨z1, hz1⟩ := Finset.card_eq_one.mp h1er
        have hz1_mem := hz1 ▸ Finset.mem_singleton_self z1
        have hz1_ne2 : z1 ≠ w2 := Finset.ne_of_mem_erase hz1_mem
        have hz1_W : z1 ∈ W := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz1_mem)).2
        have hz1_adj : G.Adj w1 z1 := (G.mem_neighborFinset w1 z1).mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz1_mem)).1
        have hz1_ne1 : z1 ≠ w1 := (G.ne_of_adj hz1_adj).symm
        have hz1_in : z1 ∈ ({u0, u3} : Finset (Fin 8)) := hd1_eq ▸ Finset.mem_sdiff.mpr ⟨hz1_W, by simp [hz1_ne1, hz1_ne2]⟩
        -- w2's second neighbor z2 must be the OTHER element of {u0, u3} (not z1, since z1 has deg_W = 1)!
        have h2er : ((G.neighborFinset w2 ∩ W).erase w1).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w2 w1).mpr ew12.symm, hw1W⟩), hw2_d]
        obtain ⟨z2, hz2⟩ := Finset.card_eq_one.mp h2er
        have hz2_mem := hz2 ▸ Finset.mem_singleton_self z2
        have hz2_ne1 : z2 ≠ w1 := Finset.ne_of_mem_erase hz2_mem
        have hz2_W : z2 ∈ W := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz2_mem)).2
        have hz2_adj : G.Adj w2 z2 := (G.mem_neighborFinset w2 z2).mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz2_mem)).1
        have hz2_ne2 : z2 ≠ w2 := (G.ne_of_adj hz2_adj).symm
        have hz2_in : z2 ∈ ({u0, u3} : Finset (Fin 8)) := hd1_eq ▸ Finset.mem_sdiff.mpr ⟨hz2_W, by simp [hz2_ne1, hz2_ne2]⟩
        have hz12 : z1 ≠ z2 := fun h => by
          rw [← h] at hz2_adj; exact htri w1 w2 z1 ew12 hz2_adj hz1_adj
        simp at hz1_in hz2_in
        rcases hz1_in with h1 | h1 <;> rcases hz2_in with h2 | h2
        · rw [h1, h2] at hz12; exact absurd rfl hz12
        · rw [h1] at hz1_adj; rw [h2] at hz2_adj
          exact ⟨u0, u3, hu0W, hu3W, hu0_ne.1, hu0_ne.2, hu3_ne.1, hu3_ne.2, hu03, hz1_adj.symm, hz2_adj, hu0_d, hu3_d⟩
        · rw [h1] at hz1_adj; rw [h2] at hz2_adj
          exact ⟨u3, u0, hu3W, hu0W, hu3_ne.1, hu3_ne.2, hu0_ne.1, hu0_ne.2, hu03.symm, hz1_adj.symm, hz2_adj, hu3_d, hu0_d⟩
        · rw [h1, h2] at hz12; exact absurd rfl hz12
      obtain ⟨w0, w3, hw0W, hw3W, hw01, hw02, hw31, hw32, hw03, ew01, ew23, hw0_dW, hw3_dW⟩ := hex_path
      -- Compute N-degrees of w0, w1, w2, w3: deg_N(w1) = 1, deg_N(w2) = 1, deg_N(w0) = 2, deg_N(w3) = 2!
      have hdegN_eq : ∀ w ∈ W, (G.neighborFinset w ∩ N).card = 3 - (G.neighborFinset w ∩ W).card := by
        intro w hw
        have hdisj : Disjoint (G.neighborFinset w ∩ W) (G.neighborFinset w ∩ N) :=
          Finset.disjoint_left.mpr fun v h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (by
              have := (Finset.mem_inter.mp h2).2; simp [N] at this ⊢; tauto)
        have hunion : (G.neighborFinset w ∩ W) ∪ (G.neighborFinset w ∩ N) = G.neighborFinset w := by
          ext v; simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
            W, N, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hwv
            by_cases hvN : v = a ∨ v = b ∨ v = c
            · exact Or.inr ⟨hwv, hvN⟩
            · push Not at hvN; exact Or.inl ⟨hwv, fun h => hw_not0 w hw (h ▸ hwv.symm), hvN.1, hvN.2.1, hvN.2.2⟩
        have h3 : (G.neighborFinset w ∩ W).card + (G.neighborFinset w ∩ N).card = 3 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, SimpleGraph.card_neighborFinset_eq_degree, hG w]
        omega
      obtain ⟨na, hna⟩ := Finset.card_eq_one.mp (by rw [hdegN_eq w1 hw1W, hw1_d])
      obtain ⟨nb, hnb⟩ := Finset.card_eq_one.mp (by rw [hdegN_eq w2 hw2W, hw2_d])
      have hna_N : na ∈ N := (Finset.mem_inter.mp (hna ▸ Finset.mem_singleton_self na)).2
      have hna_adj : G.Adj w1 na := (G.mem_neighborFinset w1 na).mp (Finset.mem_inter.mp (hna ▸ Finset.mem_singleton_self na)).1
      have hnb_N : nb ∈ N := (Finset.mem_inter.mp (hnb ▸ Finset.mem_singleton_self nb)).2
      have hnb_adj : G.Adj w2 nb := (G.mem_neighborFinset w2 nb).mp (Finset.mem_inter.mp (hnb ▸ Finset.mem_singleton_self nb)).1
      have hna_ne_nb : na ≠ nb := fun h => htri w1 w2 na ew12 (h ▸ hnb_adj) hna_adj
      -- Let nc be the third element of N!
      have hcard_nc : (N \ {na, nb}).card = 1 := by
        rw [Finset.card_sdiff_of_subset (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption),
            hN_card, Finset.card_pair hna_ne_nb]
      obtain ⟨nc, hnc⟩ := Finset.card_eq_one.mp hcard_nc
      have hnc_N : nc ∈ N := (Finset.mem_sdiff.mp (hnc ▸ Finset.mem_singleton_self nc)).1
      have hnc_ne : nc ≠ na ∧ nc ≠ nb := by
        have h := (Finset.mem_sdiff.mp (hnc ▸ Finset.mem_singleton_self nc)).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at h
        exact h
      have hN_eq : N = {na, nb, nc} := by
        refine (Finset.eq_of_subset_of_card_le (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> assumption)
          (by rw [hN_card, Finset.card_insert_of_notMem (by simp [hna_ne_nb, hnc_ne.1.symm]), Finset.card_pair hnc_ne.2.symm])).symm
      -- w0 is NOT adjacent to na (triangle w0-w1-na!), so w0's 2 N-neighbors MUST be {nb, nc}!
      have hw0_sub : G.neighborFinset w0 ∩ N ⊆ {nb, nc} := fun z hz => by
        have hzN : z ∈ ({na, nb, nc} : Finset (Fin 8)) := hN_eq ▸ (Finset.mem_inter.mp hz).2
        have hw0z : G.Adj w0 z := (G.mem_neighborFinset w0 z).mp (Finset.mem_inter.mp hz).1
        simp at hzN ⊢
        rcases hzN with h | rfl | rfl
        · rw [h] at hw0z; exact absurd (htri w0 w1 na ew01 hna_adj hw0z) id
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hw0_eq : G.neighborFinset w0 ∩ N = {nb, nc} :=
        Finset.eq_of_subset_of_card_le hw0_sub (by rw [hdegN_eq w0 hw0W, hw0_dW, Finset.card_pair hnc_ne.2.symm])
      -- w3 is NOT adjacent to nb (triangle w2-w3-nb!), so w3's 2 N-neighbors MUST be {na, nc}!
      have hw3_sub : G.neighborFinset w3 ∩ N ⊆ {na, nc} := fun z hz => by
        have hzN : z ∈ ({na, nb, nc} : Finset (Fin 8)) := hN_eq ▸ (Finset.mem_inter.mp hz).2
        have hw3z : G.Adj w3 z := (G.mem_neighborFinset w3 z).mp (Finset.mem_inter.mp hz).1
        simp at hzN ⊢
        rcases hzN with rfl | h | rfl
        · exact Or.inl rfl
        · rw [h] at hw3z; exact absurd (htri w2 w3 nb ew23 hw3z hnb_adj) id
        · exact Or.inr rfl
      have hw3_eq : G.neighborFinset w3 ∩ N = {na, nc} :=
        Finset.eq_of_subset_of_card_le hw3_sub (by rw [hdegN_eq w3 hw3W, hw3_dW, Finset.card_pair hnc_ne.1.symm])
      have e0_na : G.Adj 0 na := (hnb0 na).mpr (by simpa [N] using hna_N)
      have e0_nb : G.Adj 0 nb := (hnb0 nb).mpr (by simpa [N] using hnb_N)
      have e0_nc : G.Adj 0 nc := (hnb0 nc).mpr (by simpa [N] using hnc_N)
      have ew0_nb : G.Adj w0 nb := (G.mem_neighborFinset w0 nb).mp (Finset.mem_inter.mp (hw0_eq ▸ Finset.mem_insert_self _ _)).1
      have ew0_nc : G.Adj w0 nc := (G.mem_neighborFinset w0 nc).mp (Finset.mem_inter.mp (hw0_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
      have ew3_na : G.Adj w3 na := (G.mem_neighborFinset w3 na).mp (Finset.mem_inter.mp (hw3_eq ▸ Finset.mem_insert_self _ _)).1
      have ew3_nc : G.Adj w3 nc := (G.mem_neighborFinset w3 nc).mp (Finset.mem_inter.mp (hw3_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
      -- Map to MobiusLadder 4 using verified perm (0, 1, 7, 4, 3, 2, 6, 5) inverted:
      -- M_8 vertices 0..7 <- [0, na, w1, w0, nc, w3, w2, nb]!
      have h0na : (0 : Fin 8) ≠ na := G.ne_of_adj e0_na
      have h0nb : (0 : Fin 8) ≠ nb := G.ne_of_adj e0_nb
      have h0nc : (0 : Fin 8) ≠ nc := G.ne_of_adj e0_nc
      have hw_out' : ∀ w ∈ W, w ≠ 0 ∧ w ≠ na ∧ w ≠ nb ∧ w ≠ nc := fun w hw => by
        have h : w ∉ insert (0 : Fin 8) N := (Finset.mem_sdiff.mp hw).2
        exact ⟨fun h' => h (h' ▸ Finset.mem_insert_self _ _),
               fun h' => h (h' ▸ Finset.mem_insert_of_mem hna_N),
               fun h' => h (h' ▸ Finset.mem_insert_of_mem hnb_N),
               fun h' => h (h' ▸ Finset.mem_insert_of_mem hnc_N)⟩
      have ho0 := hw_out' w0 hw0W
      have ho1 := hw_out' w1 hw1W
      have ho2 := hw_out' w2 hw2W
      have ho3 := hw_out' w3 hw3W
      let p : Fin 8 → Fin 8 := ![0, na, w1, w0, nc, w3, w2, nb]
      have hp_inj : Function.Injective p := by
        intro i j heq; fin_cases i <;> fin_cases j <;>
          simp [p, h0na, h0nb, h0nc, hna_ne_nb, hnc_ne.1, hnc_ne.2,
            hw01, hw02, hw03, hw12, hw31, hw32,
            ho0.1, ho0.2.1, ho0.2.2.1, ho0.2.2.2, ho1.1, ho1.2.1, ho1.2.2.1, ho1.2.2.2,
            ho2.1, ho2.2.1, ho2.2.2.1, ho2.2.2.2, ho3.1, ho3.2.1, ho3.2.2.1, ho3.2.2.2,
            h0na.symm, h0nb.symm, h0nc.symm, hna_ne_nb.symm, hnc_ne.1.symm, hnc_ne.2.symm,
            hw01.symm, hw02.symm, hw03.symm, hw12.symm, hw31.symm, hw32.symm,
            ho0.1.symm, ho0.2.1.symm, ho0.2.2.1.symm, ho0.2.2.2.symm,
            ho1.1.symm, ho1.2.1.symm, ho1.2.2.1.symm, ho1.2.2.2.symm,
            ho2.1.symm, ho2.2.1.symm, ho2.2.2.1.symm, ho2.2.2.2.symm,
            ho3.1.symm, ho3.2.1.symm, ho3.2.2.1.symm, ho3.2.2.2.symm] at heq ⊢
      exact regular_iso_of_le hG (mobiusLadder_isRegularOfDegree (by omega : 2 ≤ 4)) p hp_inj (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp [MobiusLadder, p] at hij ⊢ <;>
          first | exact e0_na | exact e0_na.symm | exact e0_nb | exact e0_nb.symm | exact e0_nc | exact e0_nc.symm
                | exact hna_adj | exact hna_adj.symm | exact hnb_adj | exact hnb_adj.symm
                | exact ew01 | exact ew01.symm | exact ew12 | exact ew12.symm | exact ew23 | exact ew23.symm
                | exact ew0_nb | exact ew0_nb.symm | exact ew0_nc | exact ew0_nc.symm
                | exact ew3_na | exact ew3_na.symm | exact ew3_nc | exact ew3_nc.symm)

/-- **Uniqueness of $M_8$**: Every connected cubic graph on `Fin 8` is either Type 1 or
isomorphic to `MobiusLadder 4` ($M_8$). -/
theorem cubic_eight_type2_iso_m8 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) (hconn : G.Connected) :
    IsType1 G ∨ Nonempty (G ≃g MobiusLadder 4) := by
  rcases cubic_eight_classify G hG hconn with h | h | h | h | hM8
  · obtain ⟨e⟩ := h; exact Or.inl ((isType1_iff_of_iso e).mpr cubic8A_isType1)
  · obtain ⟨e⟩ := h; exact Or.inl ((isType1_iff_of_iso e).mpr cubic8B_isType1)
  · obtain ⟨e⟩ := h; exact Or.inl ((isType1_iff_of_iso e).mpr cubic8C_isType1)
  · obtain ⟨e⟩ := h
    exact Or.inl ((isType1_iff_of_iso e).mpr (prism_type1_of_ne_five (n := 4) (by omega) (by omega)))
  · exact Or.inr hM8

private theorem mobius4_rim_adj :
    ∀ i : Fin 7, (MobiusLadder 4).Adj ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by decide

/-- **Paper Theorem `thm:nstar` ($n^*_{\mathrm{reg}} = 8$)**:
1. Every regular graph on $n \le 7$ vertices satisfies $\lceil \chi_f''(G) \rceil = \chi''(G)$ (`ZeroRoundingGap G`);
2. At order $8$, $M_8$ (`MobiusLadder 4`) is connected, $3$-regular, satisfies $\chi_f''(M_8) = 4$
   and $\chi''(M_8) = 5$, and has a strict rounding gap ($\neg \mathrm{ZeroRoundingGap}(M_8)$);
3. Among all connected cubic graphs on $8$ vertices, $M_8$ is the unique Type-2 graph up to isomorphism. -/
theorem paper_nstar :
    (∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V ≤ 7 →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ), G.IsRegularOfDegree r → ZeroRoundingGap G) ∧
    ((MobiusLadder 4).Connected ∧
     (MobiusLadder 4).IsRegularOfDegree 3 ∧
     FracTotalEq (MobiusLadder 4) 4 ∧
     ChiTotalEq (MobiusLadder 4) 5 ∧
     ¬ ZeroRoundingGap (MobiusLadder 4)) ∧
    (∀ (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → G.Connected → IsType1 G ∨ Nonempty (G ≃g MobiusLadder 4)) := by
  obtain ⟨-, -, hm8_reg, -, -, hm8_frac, hm8_t2⟩ := m8_stratum_iv_witness
  have hm8_chi : ChiTotalEq (MobiusLadder 4) 5 := by
    have h := chiTotalEq_of_isType2 (MobiusLadder 4) hm8_t2
    rwa [hm8_reg.maxDegree_eq] at h
  have hm8_conn : (MobiusLadder 4).Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    -- Path from 0 to any k : Fin 8 via rim edges i ~ i + 1
    have h0 : ∀ k : ℕ, (hk : k < 8) → (MobiusLadder 4).Reachable 0 ⟨k, hk⟩ := by
      intro k; induction k with
      | zero => intro _; exact SimpleGraph.Reachable.rfl
      | succ k ih =>
        intro hk
        have hadj : (MobiusLadder 4).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := mobius4_rim_adj ⟨k, by omega⟩
        exact (ih (by omega)).trans hadj.reachable
    exact (h0 u.val u.isLt).symm.trans (h0 v.val v.isLt)
  have hm8_gap : ¬ ZeroRoundingGap (MobiusLadder 4) := by
    rintro ⟨q, k, hfq, hck, hceil⟩
    -- Unique q = 4 and k = 5
    have hq4 : q = 4 := by
      obtain ⟨P4, hP4⟩ := hm8_frac.1
      obtain ⟨Pq, hPq⟩ := hfq.1
      exact le_antisymm (hP4 ▸ hfq.2 P4) (hPq ▸ hm8_frac.2 Pq)
    have hk5 : k = 5 := by
      by_contra hne
      by_cases hlt : k < 5
      · exact hm8_chi.2 k hlt hck.1
      · exact hck.2 5 (by omega) hm8_chi.1
    rw [hq4, hk5] at hceil; norm_num at hceil
  exact ⟨fun _ _ _ hcard G _ _ hreg => regular_le_seven_zero_rounding_gap hcard G hreg,
         ⟨hm8_conn, hm8_reg, hm8_frac, hm8_chi, hm8_gap⟩,
         fun G _ hreg hconn => cubic_eight_type2_iso_m8 G hreg hconn⟩

end VizingTotal
