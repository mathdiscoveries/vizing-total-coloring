/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import VizingTotal.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Tactic

/-!
# Theorem 1.3: Universal Chiral Potential & Five-Exception Möbius Frobenius Law (`VizingTotal.MobiusFrobenius`)

Formalizes the Möbius ladder chiral potential and five-exception Frobenius law unconditionally for every
cubic Möbius ladder $M_{2k}$ ($k \ge 2$):

- **Graph construction**: `MobiusLadder k : SimpleGraph (Fin (2 * k))` with rim $2k$-cycle
  and $k$ main-diagonal spokes ($3$-regular, $2k$ vertices, $3k$ edges, $5k$ total elements).
- **Dihedral orbit covering (`mobius_orbit_cover`)**: Exact $D_{2k}$ fiber counts ($2$ per vertex,
  $2$ per rim edge, $4$ per spoke) turning any list of verified total-matching seeds with
  profiles $(|S_i|, r_i, s_i)$ and weights $W_i \ge 0$ into a genuine `FractionalTotalColoring`.
- **Theorem 1.3(a) — Exact Chiral Potential & Universal Total Independence**:
  - `RungState` ($8$ states), integer potential `RungState.phi : RungState → ℤ`, and exhaustive
    transition audit (`39` legal transitions, `38` distinct directed arcs, `11` zero-slack arcs,
    max reduced weight `0`, zero-slack core splitting into two chiral $3$-cycles $C_+ \leftrightarrow C_-$
    swapped by the Möbius twist).
  - `mobius_total_indep_upper` & `mobius_total_indep_eq`:
    $\alpha(T(M_{2k})) = \lfloor (4k - 1)/3 \rfloor$ for **every** $k \ge 2$ (using the
    explicit $B_3^t B_1^s$ seed `mobiusSeedB3B1`).
- **Theorem 1.3(b) — Five-Exception Möbius Frobenius Law & All-$k$ Type-2 Classification**:
  - `frobenius_3_4_dichotomy` and `mobius_ratio_gt_four_iff`:
    $\frac{5k}{\lfloor (4k - 1)/3 \rfloor} > 4 \iff k \in \{2, 3, 5, 6, 9\}$.
  - `mobius_chi_f_eq_four` for every $k \in \{4, 7, 8\} \cup [10, \infty)$ via $B_3^t B_1^s$ + all-spokes.
  - Exact optimal primal-dual witnesses for all five sporadic half-orders:
    $k = 2$ ($5$), $k = 3$ ($5$), $k = 5$ ($25/6$), $k = 6$ ($30/7$), $k = 9$ ($45/11$).
  - `mobius_frobenius_five_exceptions`: complete closed-form $\chi_f''(M_{2k})$ for all $k \ge 2$.
  - `mobiusLadder_not_four_total_colorable`, `mobiusLadder_five_total_colorable`, and
    `mobiusLadder_isType2`: unconditional proof that $\chi''(M_{2k}) = 5$ (Type 2) for **every**
    $k \ge 2$ via the $5$-class chiral 4-total-coloring rung automaton.
-/

@[expose] public section

namespace VizingTotal

open Finset

/-! ## Section 1: The Cubic Möbius Ladder $M_{2k}$ ($k \ge 2$) -/

/-- Master modular-reduction helper for any sum or difference strictly below `2 * M`. -/
private theorem mod_lt_two_mul {M x : ℕ} (hx : x < 2 * M) :
    x % M = if x < M then x else x - M := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have h1 : (x - M) + M = x := by omega
    calc
      x % M = ((x - M) + M) % M := by rw [h1]
      _ = (x - M) % M := Nat.add_mod_right _ _
      _ = x - M := Nat.mod_eq_of_lt (by omega)

theorem MobiusLadder_symm (k : ℕ) :
    Symmetric (fun x y : Fin (2 * k) => x ≠ y ∧
      ((x.val + 1) % (2 * k) = y.val ∨ (y.val + 1) % (2 * k) = x.val ∨
       (x.val + k) % (2 * k) = y.val)) := by
  intro x y ⟨hne, h⟩
  refine ⟨hne.symm, ?_⟩
  rcases h with h1 | h2 | h3
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · right; right
    have hx := x.isLt; have hy := y.isLt
    rw [mod_lt_two_mul (by omega)] at h3 ⊢
    split_ifs at h3 ⊢ <;> omega

/-- Cubic Möbius ladder $M_{2k}$ on $\mathbb{Z}_{2k}$ with rim $2k$-cycle and $k$ diagonal spokes. -/
def MobiusLadder (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj x y := x ≠ y ∧
    ((x.val + 1) % (2 * k) = y.val ∨ (y.val + 1) % (2 * k) = x.val ∨
     (x.val + k) % (2 * k) = y.val)
  symm := ⟨MobiusLadder_symm k⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance instDecidableRelMobiusLadder (k : ℕ) : DecidableRel (MobiusLadder k).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧
    ((x.val + 1) % (2 * k) = y.val ∨ (y.val + 1) % (2 * k) = x.val ∨
     (x.val + k) % (2 * k) = y.val)))

theorem mobiusLadder_isRegularOfDegree {k : ℕ} (hk : 2 ≤ k) :
    (MobiusLadder k).IsRegularOfDegree 3 := by
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let n1 : Fin (2 * k) := ⟨(x.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
  let n2 : Fin (2 * k) := ⟨(x.val + 2 * k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
  let n3 : Fin (2 * k) := ⟨(x.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩
  have hx := x.isLt
  have hn1 : n1.val = if x.val + 1 < 2 * k then x.val + 1 else 0 := by
    dsimp [n1]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
  have hn2 : n2.val = if x.val = 0 then 2 * k - 1 else x.val - 1 := by
    dsimp [n2]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
  have hn3 : n3.val = if x.val < k then x.val + k else x.val - k := by
    dsimp [n3]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
  have h12 : n1 ≠ n2 := by intro h; have := congrArg Fin.val h; rw [hn1, hn2] at this; split_ifs at this <;> omega
  have h13 : n1 ≠ n3 := by intro h; have := congrArg Fin.val h; rw [hn1, hn3] at this; split_ifs at this <;> omega
  have h23 : n2 ≠ n3 := by intro h; have := congrArg Fin.val h; rw [hn2, hn3] at this; split_ifs at this <;> omega
  have hset : (MobiusLadder k).neighborFinset x = {n1, n2, n3} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change (x ≠ y ∧ ((x.val + 1) % (2 * k) = y.val ∨ (y.val + 1) % (2 * k) = x.val ∨
      (x.val + k) % (2 * k) = y.val)) ↔ (y = n1 ∨ y = n2 ∨ y = n3)
    have hy := y.isLt
    have hy1 : (y.val + 1) % (2 * k) = if y.val + 1 < 2 * k then y.val + 1 else 0 := by
      rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
    constructor
    · rintro ⟨_, h1 | h2 | h3⟩
      · exact Or.inl (Fin.ext h1.symm)
      · refine Or.inr (Or.inl (Fin.ext ?_))
        rw [hn2]; rw [hy1] at h2; split_ifs at h2 ⊢ <;> omega
      · exact Or.inr (Or.inr (Fin.ext h3.symm))
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun h => by have := congrArg Fin.val h; rw [hn1] at this; split_ifs at this <;> omega, Or.inl rfl⟩
      · refine ⟨fun h => by have := congrArg Fin.val h; rw [hn2] at this; split_ifs at this <;> omega,
                Or.inr (Or.inl ?_)⟩
        rw [hy1, hn2]; split_ifs <;> omega
      · exact ⟨fun h => by have := congrArg Fin.val h; rw [hn3] at this; split_ifs at this <;> omega,
               Or.inr (Or.inr rfl)⟩
  rw [hset]
  have hnot1 : n1 ∉ ({n2, n3} : Finset (Fin (2 * k))) := by simp [h12, h13]
  rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair h23]

theorem mobiusLadder_maxDegree {k : ℕ} (hk : 2 ≤ k) :
    (MobiusLadder k).maxDegree = 3 := by
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  exact (mobiusLadder_isRegularOfDegree hk).maxDegree_eq

theorem card_edges_mobiusLadder {k : ℕ} (hk : 2 ≤ k) :
    (MobiusLadder k).edgeFinset.card = 3 * k := by
  have h2m : 2 * (MobiusLadder k).edgeFinset.card = 2 * k * 3 := by
    rw [← (MobiusLadder k).sum_degrees_eq_twice_card_edges]
    simp [(mobiusLadder_isRegularOfDegree hk).degree_eq]
  omega

theorem card_totalElem_mobiusLadder {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (TotalElem (MobiusLadder k)) = 5 * k := by
  rw [card_totalElem, Fintype.card_fin, card_edges_mobiusLadder hk]
  omega

/-- Predicate distinguishing spoke edges `{j, j+k}` from rim edges `{x, x+1}` on $M_{2k}$. -/
def isSpokeEdge {k : ℕ} (e : (MobiusLadder k).edgeSet) : Bool :=
  Sym2.lift ⟨fun x y : Fin (2 * k) => decide ((x.val + k) % (2 * k) = y.val),
    by
      intro x y
      have hx := x.isLt; have hy := y.isLt
      have hiff : (x.val + k) % (2 * k) = y.val ↔ (y.val + k) % (2 * k) = x.val := by
        rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]
        split_ifs <;> omega
      simp [hiff]⟩ e.1

/-- Canonical rim edge `{i, (i + 1) % 2k}` in $M_{2k}$ ($k \ge 2$). -/
def rimEdge {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) : (MobiusLadder k).edgeSet :=
  ⟨s(i, ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩),
   ⟨fun h => nat_succ_mod_ne_self (by omega) i.isLt (congrArg Fin.val h).symm, Or.inl rfl⟩⟩

/-- Canonical spoke edge `{j, j + k}` in $M_{2k}$ ($k \ge 2$). -/
def spokeEdge {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : (MobiusLadder k).edgeSet :=
  ⟨s(⟨j.val, by have := j.isLt; omega⟩, ⟨j.val + k, by have := j.isLt; omega⟩),
   ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
    Or.inr (Or.inr (by dsimp only; exact Nat.mod_eq_of_lt (by have := j.isLt; omega)))⟩⟩

theorem rimEdge_inj {k : ℕ} (hk : 2 ≤ k) : Function.Injective (rimEdge hk) := by
  intro a b h
  have hv := congrArg Subtype.val h; unfold rimEdge at hv; dsimp only at hv
  rw [Sym2.eq_iff] at hv
  have ha := a.isLt; have hb := b.isLt
  rcases hv with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; dsimp only at h1v h2v
    rw [mod_lt_two_mul (by omega)] at h1v; rw [mod_lt_two_mul (by omega)] at h2v
    split_ifs at h1v h2v <;> omega

theorem spokeEdge_inj {k : ℕ} (hk : 2 ≤ k) : Function.Injective (spokeEdge hk) := by
  intro a b h
  have hv := congrArg Subtype.val h; unfold spokeEdge at hv; dsimp only at hv
  rw [Sym2.eq_iff] at hv
  have ha := a.isLt; have hb := b.isLt
  rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    (have h1v := congrArg Fin.val h1; dsimp only at h1v; apply Fin.ext; omega)

theorem rimEdge_mem_iff {k : ℕ} (hk : 2 ≤ k) (i v : Fin (2 * k)) :
    v ∈ (rimEdge hk i).1 ↔ v.val = i.val ∨ v.val = (i.val + 1) % (2 * k) := by
  unfold rimEdge; dsimp only
  rw [Sym2.mem_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)

theorem spokeEdge_mem_iff {k : ℕ} (hk : 2 ≤ k) (j : Fin k) (v : Fin (2 * k)) :
    v ∈ (spokeEdge hk j).1 ↔ v.val = j.val ∨ v.val = j.val + k := by
  unfold spokeEdge; dsimp only
  rw [Sym2.mem_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)

theorem isSpokeEdge_rimEdge {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) :
    isSpokeEdge (rimEdge hk i) = false := by
  unfold isSpokeEdge rimEdge
  simp only [Sym2.lift_mk, decide_eq_false_iff_not]
  have hi := i.isLt
  rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]
  split_ifs <;> omega

theorem isSpokeEdge_spokeEdge {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    isSpokeEdge (spokeEdge hk j) = true := by
  unfold isSpokeEdge spokeEdge
  simp only [Sym2.lift_mk, decide_eq_true_eq]
  have hj := j.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem exists_rimEdge_of_not_spoke {k : ℕ} (hk : 2 ≤ k) (e : (MobiusLadder k).edgeSet)
    (hns : isSpokeEdge e = false) : ∃ i : Fin (2 * k), e = rimEdge hk i := by
  rcases e with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ x y =>
    have hns' : (x.val + k) % (2 * k) ≠ y.val := by
      simpa [isSpokeEdge] using hns
    rcases hes.2 with h1 | h2 | h3
    · refine ⟨x, Subtype.ext ?_⟩
      unfold rimEdge; dsimp only
      rw [Sym2.eq_iff]; left
      exact ⟨rfl, Fin.ext h1.symm⟩
    · refine ⟨y, Subtype.ext ?_⟩
      unfold rimEdge; dsimp only
      rw [Sym2.eq_iff]; right
      exact ⟨Fin.ext h2.symm, rfl⟩
    · exact absurd h3 hns'

theorem exists_spokeEdge_of_spoke {k : ℕ} (hk : 2 ≤ k) (e : (MobiusLadder k).edgeSet)
    (hs : isSpokeEdge e = true) : ∃ j : Fin k, e = spokeEdge hk j := by
  rcases e with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ x y =>
    have hs' : (x.val + k) % (2 * k) = y.val := by simpa [isSpokeEdge] using hs
    have hx := x.isLt; have hy := y.isLt
    rw [mod_lt_two_mul (by omega)] at hs'
    by_cases hxk : x.val < k
    · have hy_val : y.val = x.val + k := by split_ifs at hs' <;> omega
      refine ⟨⟨x.val, hxk⟩, Subtype.ext ?_⟩
      unfold spokeEdge; dsimp only
      rw [Sym2.eq_iff]; left
      exact ⟨Fin.ext rfl, Fin.ext hy_val⟩
    · have hy_val : y.val = x.val - k := by split_ifs at hs' <;> omega
      refine ⟨⟨y.val, by omega⟩, Subtype.ext ?_⟩
      unfold spokeEdge; dsimp only
      rw [Sym2.eq_iff]; right
      exact ⟨Fin.ext (by dsimp only; omega), Fin.ext rfl⟩

/-! ## Section 2: Dihedral Group $D_{2k}$ Action and Universal Orbit Covering Lemma -/

/-- Action of $D_{2k} \cong \mathrm{Fin}\,2 \times \mathrm{Fin}(2k)$ on vertices of $M_{2k}$. -/
def dihedralAct {k : ℕ} (hk : 2 ≤ k) (g : Fin 2 × Fin (2 * k)) (x : Fin (2 * k)) : Fin (2 * k) :=
  if g.1.val = 0 then
    ⟨(x.val + g.2.val) % (2 * k), Nat.mod_lt _ (by omega)⟩
  else
    ⟨(2 * k + g.2.val - x.val) % (2 * k), Nat.mod_lt _ (by omega)⟩

theorem dihedralAct_inj {k : ℕ} (hk : 2 ≤ k) (g : Fin 2 × Fin (2 * k)) :
    Function.Injective (dihedralAct hk g) := by
  intro x y h
  unfold dihedralAct at h
  have hx := x.isLt; have hy := y.isLt; have hs := g.2.isLt
  split_ifs at h
  · have hv := congrArg Fin.val h; dsimp only at hv
    rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)] at hv
    apply Fin.ext; split_ifs at hv <;> omega
  · have hv := congrArg Fin.val h; dsimp only at hv
    rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)] at hv
    apply Fin.ext; split_ifs at hv <;> omega

theorem dihedralAct_adj {k : ℕ} (hk : 2 ≤ k) (g : Fin 2 × Fin (2 * k)) (x y : Fin (2 * k)) :
    (MobiusLadder k).Adj (dihedralAct hk g x) (dihedralAct hk g y) ↔ (MobiusLadder k).Adj x y := by
  have hx := x.isLt; have hy := y.isLt; have hs := g.2.isLt
  have hinj := dihedralAct_inj hk g
  have hne_iff : dihedralAct hk g x ≠ dihedralAct hk g y ↔ x ≠ y :=
    ⟨fun h heq => h (by rw [heq]), fun h heq => h (hinj heq)⟩
  unfold MobiusLadder
  dsimp only
  rw [hne_iff]
  refine and_congr_right fun _ => ?_
  unfold dihedralAct
  split_ifs with hg
  · have hpx : (x.val + g.2.val) % (2 * k) =
        if x.val + g.2.val < 2 * k then x.val + g.2.val else x.val + g.2.val - 2 * k :=
      mod_lt_two_mul (by omega)
    have hpy : (y.val + g.2.val) % (2 * k) =
        if y.val + g.2.val < 2 * k then y.val + g.2.val else y.val + g.2.val - 2 * k :=
      mod_lt_two_mul (by omega)
    have h1 : (((x.val + g.2.val) % (2 * k) + 1) % (2 * k) = (y.val + g.2.val) % (2 * k)) ↔
        (x.val + 1) % (2 * k) = y.val := by
      rw [hpx, hpy, mod_lt_two_mul (by split_ifs <;> omega), mod_lt_two_mul (by omega)]
      split_ifs <;> omega
    have h2 : (((y.val + g.2.val) % (2 * k) + 1) % (2 * k) = (x.val + g.2.val) % (2 * k)) ↔
        (y.val + 1) % (2 * k) = x.val := by
      rw [hpx, hpy, mod_lt_two_mul (by split_ifs <;> omega), mod_lt_two_mul (by omega)]
      split_ifs <;> omega
    have h3 : (((x.val + g.2.val) % (2 * k) + k) % (2 * k) = (y.val + g.2.val) % (2 * k)) ↔
        (x.val + k) % (2 * k) = y.val := by
      rw [hpx, hpy, mod_lt_two_mul (by split_ifs <;> omega), mod_lt_two_mul (by omega)]
      split_ifs <;> omega
    rw [h1, h2, h3]
  · have hpx : (2 * k + g.2.val - x.val) % (2 * k) =
        if 2 * k + g.2.val - x.val < 2 * k then 2 * k + g.2.val - x.val else g.2.val - x.val := by
      rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
    have hpy : (2 * k + g.2.val - y.val) % (2 * k) =
        if 2 * k + g.2.val - y.val < 2 * k then 2 * k + g.2.val - y.val else g.2.val - y.val := by
      rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
    have h1 : (((2 * k + g.2.val - x.val) % (2 * k) + 1) % (2 * k) =
        (2 * k + g.2.val - y.val) % (2 * k)) ↔ (y.val + 1) % (2 * k) = x.val := by
      rw [hpx, hpy, mod_lt_two_mul (by split_ifs <;> omega), mod_lt_two_mul (by omega)]
      split_ifs <;> omega
    have h2 : (((2 * k + g.2.val - y.val) % (2 * k) + 1) % (2 * k) =
        (2 * k + g.2.val - x.val) % (2 * k)) ↔ (x.val + 1) % (2 * k) = y.val := by
      rw [hpx, hpy, mod_lt_two_mul (by split_ifs <;> omega), mod_lt_two_mul (by omega)]
      split_ifs <;> omega
    have h3 : (((2 * k + g.2.val - x.val) % (2 * k) + k) % (2 * k) =
        (2 * k + g.2.val - y.val) % (2 * k)) ↔ (x.val + k) % (2 * k) = y.val := by
      rw [hpx, hpy, mod_lt_two_mul (by split_ifs <;> omega), mod_lt_two_mul (by omega)]
      split_ifs <;> omega
    rw [h1, h2, h3]; tauto

/-- Action of $D_{2k}$ on edges of $M_{2k}$. -/
def dihedralEdge {k : ℕ} (hk : 2 ≤ k) (g : Fin 2 × Fin (2 * k))
    (e : (MobiusLadder k).edgeSet) : (MobiusLadder k).edgeSet :=
  ⟨Sym2.map (dihedralAct hk g) e.1, by
    rcases e with ⟨es, hes⟩
    induction es using Sym2.ind with
    | _ x y => exact (dihedralAct_adj hk g x y).mpr hes⟩

/-- Action of $D_{2k}$ on total elements of $M_{2k}$. -/
def dihedralTotal {k : ℕ} (hk : 2 ≤ k) (g : Fin 2 × Fin (2 * k)) :
    TotalElem (MobiusLadder k) → TotalElem (MobiusLadder k)
  | Sum.inl v => Sum.inl (dihedralAct hk g v)
  | Sum.inr e => Sum.inr (dihedralEdge hk g e)

theorem dihedralTotal_inj {k : ℕ} (hk : 2 ≤ k) (g : Fin 2 × Fin (2 * k)) :
    Function.Injective (dihedralTotal hk g) := by
  rintro (u | e₁) (v | e₂) h
  · exact congrArg Sum.inl (dihedralAct_inj hk g (Sum.inl.inj h))
  · cases h
  · cases h
  · refine congrArg Sum.inr (Subtype.ext ?_)
    have hval := congrArg Subtype.val (Sum.inr.inj h)
    exact Sym2.map.injective (dihedralAct_inj hk g) hval

theorem dihedralTotal_adj {k : ℕ} (hk : 2 ≤ k) (g : Fin 2 × Fin (2 * k))
    (x y : TotalElem (MobiusLadder k)) :
    (TotalGraph (MobiusLadder k)).Adj (dihedralTotal hk g x) (dihedralTotal hk g y) ↔
      (TotalGraph (MobiusLadder k)).Adj x y := by
  have hinj := dihedralAct_inj hk g
  cases x with
  | inl u =>
    cases y with
    | inl v => exact dihedralAct_adj hk g u v
    | inr e =>
      change dihedralAct hk g u ∈ Sym2.map (dihedralAct hk g) e.1 ↔ u ∈ e.1
      rw [Sym2.mem_map]
      constructor
      · rintro ⟨w, hw, heq⟩; exact hinj heq ▸ hw
      · intro hu; exact ⟨u, hu, rfl⟩
  | inr e₁ =>
    cases y with
    | inl u =>
      change dihedralAct hk g u ∈ Sym2.map (dihedralAct hk g) e₁.1 ↔ u ∈ e₁.1
      rw [Sym2.mem_map]
      constructor
      · rintro ⟨w, hw, heq⟩; exact hinj heq ▸ hw
      · intro hu; exact ⟨u, hu, rfl⟩
    | inr e₂ =>
      change (dihedralEdge hk g e₁ ≠ dihedralEdge hk g e₂ ∧
          ∃ v, v ∈ Sym2.map (dihedralAct hk g) e₁.1 ∧ v ∈ Sym2.map (dihedralAct hk g) e₂.1) ↔
        (e₁ ≠ e₂ ∧ ∃ v, v ∈ e₁.1 ∧ v ∈ e₂.1)
      have heinj : dihedralEdge hk g e₁ ≠ dihedralEdge hk g e₂ ↔ e₁ ≠ e₂ := by
        constructor
        · intro h heq; exact h (by rw [heq])
        · intro h heq; exact h (Subtype.ext (Sym2.map.injective hinj (congrArg Subtype.val heq)))
      rw [heinj]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨v, hv1, hv2⟩
        rw [Sym2.mem_map] at hv1 hv2
        obtain ⟨w₁, hw₁, rfl⟩ := hv1
        obtain ⟨w₂, hw₂, heq⟩ := hv2
        exact ⟨w₁, hw₁, hinj heq ▸ hw₂⟩
      · rintro ⟨v, hv1, hv2⟩
        exact ⟨dihedralAct hk g v, Sym2.mem_map.mpr ⟨v, hv1, rfl⟩, Sym2.mem_map.mpr ⟨v, hv2, rfl⟩⟩

theorem dihedralImage_isTotalIndep {k : ℕ} (hk : 2 ≤ k) (g : Fin 2 × Fin (2 * k))
    {I : Finset (TotalElem (MobiusLadder k))} (hI : IsTotalIndep (MobiusLadder k) I) :
    IsTotalIndep (MobiusLadder k) (I.image (dihedralTotal hk g)) := by
  intro x hx y hy hadj
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  exact hI x₀ hx₀ y₀ hy₀ ((dihedralTotal_adj hk g x₀ y₀).mp hadj)

theorem isSpokeEdge_dihedralEdge {k : ℕ} (hk : 2 ≤ k) (g : Fin 2 × Fin (2 * k))
    (e : (MobiusLadder k).edgeSet) :
    isSpokeEdge (dihedralEdge hk g e) = isSpokeEdge e := by
  rcases e with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ x y =>
    have hx := x.isLt; have hy := y.isLt; have hs := g.2.isLt
    change decide (((dihedralAct hk g x).val + k) % (2 * k) = (dihedralAct hk g y).val) =
      decide ((x.val + k) % (2 * k) = y.val)
    unfold dihedralAct
    split_ifs with hg
    · have hiff : (((x.val + g.2.val) % (2 * k) + k) % (2 * k) = (y.val + g.2.val) % (2 * k)) ↔
          (x.val + k) % (2 * k) = y.val := by
        have hpx : (x.val + g.2.val) % (2 * k) =
            if x.val + g.2.val < 2 * k then x.val + g.2.val else x.val + g.2.val - 2 * k :=
          mod_lt_two_mul (by omega)
        have hpy : (y.val + g.2.val) % (2 * k) =
            if y.val + g.2.val < 2 * k then y.val + g.2.val else y.val + g.2.val - 2 * k :=
          mod_lt_two_mul (by omega)
        rw [hpx, hpy, mod_lt_two_mul (by split_ifs <;> omega), mod_lt_two_mul (by omega)]
        split_ifs <;> omega
      exact decide_eq_decide.mpr hiff
    · have hiff : (((2 * k + g.2.val - x.val) % (2 * k) + k) % (2 * k) =
          (2 * k + g.2.val - y.val) % (2 * k)) ↔ (x.val + k) % (2 * k) = y.val := by
        have hpx : (2 * k + g.2.val - x.val) % (2 * k) =
            if 2 * k + g.2.val - x.val < 2 * k then 2 * k + g.2.val - x.val else g.2.val - x.val := by
          rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
        have hpy : (2 * k + g.2.val - y.val) % (2 * k) =
            if 2 * k + g.2.val - y.val < 2 * k then 2 * k + g.2.val - y.val else g.2.val - y.val := by
          rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
        rw [hpx, hpy, mod_lt_two_mul (by split_ifs <;> omega), mod_lt_two_mul (by omega)]
        split_ifs <;> omega
      exact decide_eq_decide.mpr hiff

theorem dihedral_vertex_fiber_card {k : ℕ} (hk : 2 ≤ k) (u v : Fin (2 * k)) :
    (Finset.univ.filter (fun g : Fin 2 × Fin (2 * k) => dihedralAct hk g u = v)).card = 2 := by
  have hu := u.isLt; have hv := v.isLt
  let g0 : Fin 2 × Fin (2 * k) := (⟨0, by omega⟩, ⟨(2 * k + v.val - u.val) % (2 * k), Nat.mod_lt _ (by omega)⟩)
  let g1 : Fin 2 × Fin (2 * k) := (⟨1, by omega⟩, ⟨(u.val + v.val) % (2 * k), Nat.mod_lt _ (by omega)⟩)
  have hne : g0 ≠ g1 := by intro h; have := congrArg (fun p => p.1.val) h; simp [g0, g1] at this
  have hset : Finset.univ.filter (fun g : Fin 2 × Fin (2 * k) => dihedralAct hk g u = v) = {g0, g1} := by
    ext ⟨r, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    have hr := r.isLt; have hs := s.isLt
    unfold dihedralAct
    dsimp only
    constructor
    · intro heq
      have hval := congrArg Fin.val heq
      split_ifs at hval with hr0
      · dsimp only at hval; rw [mod_lt_two_mul (by omega)] at hval
        left; refine Prod.ext (Fin.ext hr0) (Fin.ext ?_)
        dsimp only [g0]; rw [mod_lt_two_mul (by omega)]; split_ifs at hval ⊢ <;> omega
      · dsimp only at hval; rw [mod_lt_two_mul (by omega)] at hval
        right; refine Prod.ext (Fin.ext (by dsimp only [g1]; omega)) (Fin.ext ?_)
        dsimp only [g1]; rw [mod_lt_two_mul (by omega)]; split_ifs at hval ⊢ <;> omega
    · rintro (h | h)
      · have hr0' : r.val = 0 := congrArg (fun p => p.1.val) h
        have hs0' : s.val = (2 * k + v.val - u.val) % (2 * k) := congrArg (fun p => p.2.val) h
        simp only [hr0', ↓reduceIte]; apply Fin.ext; dsimp only
        rw [hs0', mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]; split_ifs <;> omega
      · have hr1' : r.val = 1 := congrArg (fun p => p.1.val) h
        have hs1' : s.val = (u.val + v.val) % (2 * k) := congrArg (fun p => p.2.val) h
        have hnot0 : r.val ≠ 0 := by omega
        simp only [hnot0, ↓reduceIte]; apply Fin.ext; dsimp only
        rw [hs1', mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]; split_ifs <;> omega
  rw [hset, Finset.card_pair hne]

theorem dihedral_rim_fiber_card {k : ℕ} (hk : 2 ≤ k) (e₀ e : (MobiusLadder k).edgeSet)
    (h0 : isSpokeEdge e₀ = false) (h1 : isSpokeEdge e = false) :
    (Finset.univ.filter (fun g : Fin 2 × Fin (2 * k) => dihedralEdge hk g e₀ = e)).card = 2 := by
  obtain ⟨a, rfl⟩ := exists_rimEdge_of_not_spoke hk e₀ h0
  obtain ⟨b, rfl⟩ := exists_rimEdge_of_not_spoke hk e h1
  have ha := a.isLt; have hb := b.isLt
  have ha1 : (a.val + 1) % (2 * k) = if a.val + 1 < 2 * k then a.val + 1 else 0 := by
    rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
  have hb1 : (b.val + 1) % (2 * k) = if b.val + 1 < 2 * k then b.val + 1 else 0 := by
    rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
  let g0 : Fin 2 × Fin (2 * k) := (⟨0, by omega⟩, ⟨(2 * k + b.val - a.val) % (2 * k), Nat.mod_lt _ (by omega)⟩)
  let g1 : Fin 2 × Fin (2 * k) := (⟨1, by omega⟩, ⟨(a.val + b.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)
  have hne : g0 ≠ g1 := by intro h; have := congrArg (fun p => p.1.val) h; simp [g0, g1] at this
  have hset : Finset.univ.filter (fun g : Fin 2 × Fin (2 * k) => dihedralEdge hk g (rimEdge hk a) = rimEdge hk b) =
      {g0, g1} := by
    ext ⟨r, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    have hr := r.isLt; have hs := s.isLt
    constructor
    · intro heq
      have hsym : s(dihedralAct hk (r, s) a,
          dihedralAct hk (r, s) ⟨(a.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) =
          s(b, ⟨(b.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := congrArg Subtype.val heq
      unfold dihedralAct at hsym
      dsimp only at hsym
      split_ifs at hsym with hr0
      · rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨hL, _⟩ | ⟨hL, hR⟩
        · have hLv := congrArg Fin.val hL; dsimp only at hLv
          rw [mod_lt_two_mul (by omega)] at hLv
          left; refine Prod.ext (Fin.ext hr0) (Fin.ext ?_)
          dsimp only [g0]; rw [mod_lt_two_mul (by omega)]; split_ifs at hLv ⊢ <;> omega
        · have hLv := congrArg Fin.val hL; have hRv := congrArg Fin.val hR; dsimp only at hLv hRv
          rw [ha1] at hRv; rw [hb1] at hLv
          rw [mod_lt_two_mul (by omega)] at hLv
          rw [mod_lt_two_mul (by split_ifs <;> omega)] at hRv
          split_ifs at hLv hRv <;> omega
      · rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨hL, hR⟩ | ⟨hL, _⟩
        · have hLv := congrArg Fin.val hL; have hRv := congrArg Fin.val hR; dsimp only at hLv hRv
          rw [ha1, hb1] at hRv
          rw [mod_lt_two_mul (by omega)] at hLv
          rw [mod_lt_two_mul (by split_ifs <;> omega)] at hRv
          split_ifs at hLv hRv <;> omega
        · have hLv := congrArg Fin.val hL; dsimp only at hLv
          rw [hb1, mod_lt_two_mul (by omega)] at hLv
          right; refine Prod.ext (Fin.ext (by dsimp only [g1]; omega)) (Fin.ext ?_)
          dsimp only [g1]; rw [mod_lt_two_mul (by omega)]; split_ifs at hLv ⊢ <;> omega
    · rintro (h | h)
      · apply Subtype.ext
        have hr0' : r.val = 0 := congrArg (fun p => p.1.val) h
        have hs0' : s.val = (2 * k + b.val - a.val) % (2 * k) := congrArg (fun p => p.2.val) h
        have hs0'' : s.val = if 2 * k + b.val - a.val < 2 * k then 2 * k + b.val - a.val else b.val - a.val := by
          rw [hs0', mod_lt_two_mul (by omega)]; split_ifs <;> omega
        change s(dihedralAct hk (r, s) a,
            dihedralAct hk (r, s) ⟨(a.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) =
            s(b, ⟨(b.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)
        unfold dihedralAct; dsimp only; simp only [hr0', ↓reduceIte]
        rw [Sym2.eq_iff]; left
        constructor
        · apply Fin.ext; dsimp only
          rw [mod_lt_two_mul (by omega), hs0'']; split_ifs <;> omega
        · apply Fin.ext; dsimp only
          rw [ha1, hb1, mod_lt_two_mul (by split_ifs <;> omega), hs0'']; split_ifs <;> omega
      · apply Subtype.ext
        have hr1' : r.val = 1 := congrArg (fun p => p.1.val) h
        have hs1' : s.val = (a.val + b.val + 1) % (2 * k) := congrArg (fun p => p.2.val) h
        have hs1'' : s.val = if a.val + b.val + 1 < 2 * k then a.val + b.val + 1 else a.val + b.val + 1 - 2 * k := by
          rw [hs1', mod_lt_two_mul (by omega)]
        have hnot0 : r.val ≠ 0 := by omega
        change s(dihedralAct hk (r, s) a,
            dihedralAct hk (r, s) ⟨(a.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) =
            s(b, ⟨(b.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)
        unfold dihedralAct; dsimp only; simp only [hnot0, ↓reduceIte]
        rw [Sym2.eq_iff]; right
        constructor
        · apply Fin.ext; dsimp only
          rw [hb1, mod_lt_two_mul (by omega), hs1'']; split_ifs <;> omega
        · apply Fin.ext; dsimp only
          rw [ha1, mod_lt_two_mul (by split_ifs <;> omega), hs1'']; split_ifs <;> omega
  rw [hset, Finset.card_pair hne]

theorem dihedral_spoke_fiber_card {k : ℕ} (hk : 2 ≤ k) (e₀ e : (MobiusLadder k).edgeSet)
    (h0 : isSpokeEdge e₀ = true) (h1 : isSpokeEdge e = true) :
    (Finset.univ.filter (fun g : Fin 2 × Fin (2 * k) => dihedralEdge hk g e₀ = e)).card = 4 := by
  obtain ⟨a, rfl⟩ := exists_spokeEdge_of_spoke hk e₀ h0
  obtain ⟨b, rfl⟩ := exists_spokeEdge_of_spoke hk e h1
  have ha := a.isLt; have hb := b.isLt
  let g0a : Fin 2 × Fin (2 * k) := (⟨0, by omega⟩, ⟨(2 * k + b.val - a.val) % (2 * k), Nat.mod_lt _ (by omega)⟩)
  let g0b : Fin 2 × Fin (2 * k) := (⟨0, by omega⟩, ⟨(2 * k + b.val + k - a.val) % (2 * k), Nat.mod_lt _ (by omega)⟩)
  let g1a : Fin 2 × Fin (2 * k) := (⟨1, by omega⟩, ⟨(a.val + b.val) % (2 * k), Nat.mod_lt _ (by omega)⟩)
  let g1b : Fin 2 × Fin (2 * k) := (⟨1, by omega⟩, ⟨(a.val + b.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩)
  have hne0 : g0a ≠ g0b := by
    intro h; have hv := congrArg (fun p => p.2.val) h; dsimp [g0a, g0b] at hv
    rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)] at hv; split_ifs at hv <;> omega
  have hne1 : g1a ≠ g1b := by
    intro h; have hv := congrArg (fun p => p.2.val) h; dsimp [g1a, g1b] at hv
    rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)] at hv; split_ifs at hv <;> omega
  have h01a : g0a ≠ g1a := by intro h; have := congrArg (fun p => p.1.val) h; simp [g0a, g1a] at this
  have h01b : g0a ≠ g1b := by intro h; have := congrArg (fun p => p.1.val) h; simp [g0a, g1b] at this
  have h0b1a : g0b ≠ g1a := by intro h; have := congrArg (fun p => p.1.val) h; simp [g0b, g1a] at this
  have h0b1b : g0b ≠ g1b := by intro h; have := congrArg (fun p => p.1.val) h; simp [g0b, g1b] at this
  have hset : Finset.univ.filter (fun g : Fin 2 × Fin (2 * k) =>
      dihedralEdge hk g (spokeEdge hk a) = spokeEdge hk b) = {g0a, g0b, g1a, g1b} := by
    ext ⟨r, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    have hr := r.isLt; have hs := s.isLt
    constructor
    · intro heq
      have hsym : s(dihedralAct hk (r, s) ⟨a.val, by omega⟩,
          dihedralAct hk (r, s) ⟨a.val + k, by omega⟩) =
          s(⟨b.val, by omega⟩, ⟨b.val + k, by omega⟩) := congrArg Subtype.val heq
      unfold dihedralAct at hsym
      dsimp only at hsym
      split_ifs at hsym with hr0
      · rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨hL, _⟩ | ⟨hL, _⟩
        · have hLv := congrArg Fin.val hL; dsimp only at hLv
          rw [mod_lt_two_mul (by omega)] at hLv
          refine Or.inl (Prod.ext (Fin.ext hr0) (Fin.ext ?_))
          dsimp only [g0a]; rw [mod_lt_two_mul (by omega)]; split_ifs at hLv ⊢ <;> omega
        · have hLv := congrArg Fin.val hL; dsimp only at hLv
          rw [mod_lt_two_mul (by omega)] at hLv
          refine Or.inr (Or.inl (Prod.ext (Fin.ext hr0) (Fin.ext ?_)))
          dsimp only [g0b]; rw [mod_lt_two_mul (by omega)]; split_ifs at hLv ⊢ <;> omega
      · rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨hL, _⟩ | ⟨hL, _⟩
        · have hLv := congrArg Fin.val hL; dsimp only at hLv
          rw [mod_lt_two_mul (by omega)] at hLv
          refine Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext (by dsimp only [g1a]; omega)) (Fin.ext ?_))))
          dsimp only [g1a]; rw [mod_lt_two_mul (by omega)]; split_ifs at hLv ⊢ <;> omega
        · have hLv := congrArg Fin.val hL; dsimp only at hLv
          rw [mod_lt_two_mul (by omega)] at hLv
          refine Or.inr (Or.inr (Or.inr (Prod.ext (Fin.ext (by dsimp only [g1b]; omega)) (Fin.ext ?_))))
          dsimp only [g1b]; rw [mod_lt_two_mul (by omega)]; split_ifs at hLv ⊢ <;> omega
    · rintro (h | h | h | h)
      · apply Subtype.ext
        have hr0' : r.val = 0 := congrArg (fun p => p.1.val) h
        have hs0' : s.val = (2 * k + b.val - a.val) % (2 * k) := congrArg (fun p => p.2.val) h
        change s(dihedralAct hk (r, s) ⟨a.val, by omega⟩,
            dihedralAct hk (r, s) ⟨a.val + k, by omega⟩) =
            s(⟨b.val, by omega⟩, ⟨b.val + k, by omega⟩)
        unfold dihedralAct; dsimp only; simp only [hr0', ↓reduceIte]; rw [Sym2.eq_iff]; left
        constructor <;> (apply Fin.ext; dsimp only; rw [hs0', mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]; split_ifs <;> omega)
      · apply Subtype.ext
        have hr0' : r.val = 0 := congrArg (fun p => p.1.val) h
        have hs0' : s.val = (2 * k + b.val + k - a.val) % (2 * k) := congrArg (fun p => p.2.val) h
        change s(dihedralAct hk (r, s) ⟨a.val, by omega⟩,
            dihedralAct hk (r, s) ⟨a.val + k, by omega⟩) =
            s(⟨b.val, by omega⟩, ⟨b.val + k, by omega⟩)
        unfold dihedralAct; dsimp only; simp only [hr0', ↓reduceIte]; rw [Sym2.eq_iff]; right
        constructor <;> (apply Fin.ext; dsimp only; rw [hs0', mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]; split_ifs <;> omega)
      · apply Subtype.ext
        have hr1' : r.val = 1 := congrArg (fun p => p.1.val) h
        have hs1' : s.val = (a.val + b.val) % (2 * k) := congrArg (fun p => p.2.val) h
        have hnot0 : r.val ≠ 0 := by omega
        change s(dihedralAct hk (r, s) ⟨a.val, by omega⟩,
            dihedralAct hk (r, s) ⟨a.val + k, by omega⟩) =
            s(⟨b.val, by omega⟩, ⟨b.val + k, by omega⟩)
        unfold dihedralAct; dsimp only; simp only [hnot0, ↓reduceIte]; rw [Sym2.eq_iff]; left
        constructor <;> (apply Fin.ext; dsimp only; rw [hs1', mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]; split_ifs <;> omega)
      · apply Subtype.ext
        have hr1' : r.val = 1 := congrArg (fun p => p.1.val) h
        have hs1' : s.val = (a.val + b.val + k) % (2 * k) := congrArg (fun p => p.2.val) h
        have hnot0 : r.val ≠ 0 := by omega
        change s(dihedralAct hk (r, s) ⟨a.val, by omega⟩,
            dihedralAct hk (r, s) ⟨a.val + k, by omega⟩) =
            s(⟨b.val, by omega⟩, ⟨b.val + k, by omega⟩)
        unfold dihedralAct; dsimp only; simp only [hnot0, ↓reduceIte]; rw [Sym2.eq_iff]; right
        constructor <;> (apply Fin.ext; dsimp only; rw [hs1', mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]; split_ifs <;> omega)
  rw [hset]
  rw [Finset.card_insert_of_notMem (by simp [hne0, h01a, h01b]),
      Finset.card_insert_of_notMem (by simp [h0b1a, h0b1b]),
      Finset.card_pair hne1]

/-- Universal $D_{2k}$-orbit fractional covering lemma on $M_{2k}$: given finitely many
total-matching seeds `I_i` with orbit weights `W_i ≥ 0` whose weighted vertex/rim/spoke profiles
satisfy $\sum W_i |S_i| \ge 2k$, $\sum W_i r_i \ge 2k$, $\sum W_i s_i \ge k$, there exists a
`FractionalTotalColoring (MobiusLadder k)` of total weight $\sum W_i$. -/
theorem mobius_orbit_cover {k : ℕ} (hk : 2 ≤ k) {ι : Type*} [Fintype ι]
    (I : ι → Finset (TotalElem (MobiusLadder k))) (W : ι → ℚ)
    (hW : ∀ i, 0 ≤ W i)
    (hI : ∀ i, IsTotalIndep (MobiusLadder k) (I i))
    (hV : (2 * k : ℚ) ≤ ∑ i : ι, W i * ((indepVerts (MobiusLadder k) (I i)).card : ℚ))
    (hR : (2 * k : ℚ) ≤ ∑ i : ι, W i *
      (((indepEdges (MobiusLadder k) (I i)).filter (fun e => !isSpokeEdge e)).card : ℚ))
    (hS : (k : ℚ) ≤ ∑ i : ι, W i *
      (((indepEdges (MobiusLadder k) (I i)).filter (fun e => isSpokeEdge e)).card : ℚ)) :
    ∃ P : FractionalTotalColoring (MobiusLadder k), P.totalWeight = ∑ i : ι, W i := by
  have hkpos : (0 : ℚ) < (k : ℚ) := by positivity
  have h4kpos : (0 : ℚ) < 4 * (k : ℚ) := by positivity
  have h4kne : (4 * (k : ℚ)) ≠ 0 := ne_of_gt h4kpos
  let sets : ι × (Fin 2 × Fin (2 * k)) → Finset (TotalElem (MobiusLadder k)) :=
    fun p => (I p.1).image (dihedralTotal hk p.2)
  let wt : ι × (Fin 2 × Fin (2 * k)) → ℚ := fun p => W p.1 / (4 * (k : ℚ))
  have hwt_nonneg : ∀ p, 0 ≤ wt p := fun p => div_nonneg (hW p.1) (le_of_lt h4kpos)
  have hsets_indep : ∀ p, IsTotalIndep (MobiusLadder k) (sets p) :=
    fun p => dihedralImage_isTotalIndep hk p.2 (hI p.1)
  have hhit_count : ∀ (i : ι) (x : TotalElem (MobiusLadder k)),
      (∑ g : Fin 2 × Fin (2 * k), if x ∈ (I i).image (dihedralTotal hk g) then (1 : ℚ) else 0) =
      match x with
      | Sum.inl _ => 2 * ((indepVerts (MobiusLadder k) (I i)).card : ℚ)
      | Sum.inr e =>
        if isSpokeEdge e then
          4 * (((indepEdges (MobiusLadder k) (I i)).filter (fun e' => isSpokeEdge e')).card : ℚ)
        else
          2 * (((indepEdges (MobiusLadder k) (I i)).filter (fun e' => !isSpokeEdge e')).card : ℚ) := by
    intro i x
    -- Since dihedralTotal hk g is injective, x ∈ (I i).image (dihedralTotal hk g) iff ∃! y ∈ I i, dihedralTotal hk g y = x
    have hmem_sum : ∀ g : Fin 2 × Fin (2 * k),
        (if x ∈ (I i).image (dihedralTotal hk g) then (1 : ℚ) else 0) =
        ∑ y ∈ I i, if dihedralTotal hk g y = x then (1 : ℚ) else 0 := by
      intro g
      by_cases hx : x ∈ (I i).image (dihedralTotal hk g)
      · obtain ⟨y₀, hy₀, hy₀eq⟩ := Finset.mem_image.mp hx
        simp only [hx, ↓reduceIte]
        rw [Finset.sum_eq_single y₀]
        · simp [hy₀eq]
        · intro y _ hne
          have : dihedralTotal hk g y ≠ x := fun h => hne (dihedralTotal_inj hk g (h.trans hy₀eq.symm))
          simp [this]
        · intro h; exact absurd hy₀ h
      · simp only [hx, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun y hy => ?_
        have : dihedralTotal hk g y ≠ x := fun h => hx (Finset.mem_image.mpr ⟨y, hy, h⟩)
        simp [this]
    simp_rw [hmem_sum]
    rw [Finset.sum_comm]
    cases x with
    | inl v =>
      have hsplit : (∑ y ∈ I i, ∑ g : Fin 2 × Fin (2 * k),
          if dihedralTotal hk g y = Sum.inl v then (1 : ℚ) else 0) =
          ∑ u ∈ indepVerts (MobiusLadder k) (I i), ∑ g : Fin 2 × Fin (2 * k),
            if dihedralAct hk g u = v then (1 : ℚ) else 0 := by
        have hflt : (Finset.univ.filter (fun y : TotalElem (MobiusLadder k) => y ∈ I i)) = I i := by
          ext y; simp
        rw [← hflt, Finset.sum_filter, Fintype.sum_sum_type]
        have hright0 : (∑ e : (MobiusLadder k).edgeSet,
            if Sum.inr e ∈ I i then ∑ g : Fin 2 × Fin (2 * k),
              if dihedralTotal hk g (Sum.inr e) = Sum.inl v then (1 : ℚ) else 0 else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          split_ifs
          · refine Finset.sum_eq_zero fun g _ => by simp [dihedralTotal]
          · rfl
        rw [hright0, add_zero, indepVerts, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> simp [dihedralTotal]
      rw [hsplit]
      have h2 : ∀ u ∈ indepVerts (MobiusLadder k) (I i),
          (∑ g : Fin 2 × Fin (2 * k), if dihedralAct hk g u = v then (1 : ℚ) else 0) = 2 := by
        intro u _
        have hc : (Finset.univ.filter (fun g : Fin 2 × Fin (2 * k) => dihedralAct hk g u = v)).card = 2 :=
          dihedral_vertex_fiber_card hk u v
        have : (∑ g : Fin 2 × Fin (2 * k), if dihedralAct hk g u = v then (1 : ℚ) else 0) =
            ((Finset.univ.filter (fun g : Fin 2 × Fin (2 * k) => dihedralAct hk g u = v)).card : ℚ) := by
          rw [Finset.card_filter]; push_cast; rfl
        rw [this, hc]; norm_num
      rw [Finset.sum_congr rfl h2]
      simp [mul_comm]
    | inr e =>
      have hsplit : (∑ y ∈ I i, ∑ g : Fin 2 × Fin (2 * k),
          if dihedralTotal hk g y = Sum.inr e then (1 : ℚ) else 0) =
          ∑ e' ∈ indepEdges (MobiusLadder k) (I i), ∑ g : Fin 2 × Fin (2 * k),
            if dihedralEdge hk g e' = e then (1 : ℚ) else 0 := by
        have hflt : (Finset.univ.filter (fun y : TotalElem (MobiusLadder k) => y ∈ I i)) = I i := by
          ext y; simp
        rw [← hflt, Finset.sum_filter, Fintype.sum_sum_type]
        have hleft0 : (∑ u : Fin (2 * k),
            if Sum.inl u ∈ I i then ∑ g : Fin 2 × Fin (2 * k),
              if dihedralTotal hk g (Sum.inl u) = Sum.inr e then (1 : ℚ) else 0 else 0) = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          split_ifs
          · refine Finset.sum_eq_zero fun g _ => by simp [dihedralTotal]
          · rfl
        rw [hleft0, zero_add, indepEdges, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e' _ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> simp [dihedralTotal]
      rw [hsplit]
      by_cases hsp : isSpokeEdge e = true
      · simp only [hsp, ↓reduceIte]
        have hterm : ∀ e' ∈ indepEdges (MobiusLadder k) (I i),
            (∑ g : Fin 2 × Fin (2 * k), if dihedralEdge hk g e' = e then (1 : ℚ) else 0) =
            if isSpokeEdge e' then 4 else 0 := by
          intro e' _
          by_cases hsp' : isSpokeEdge e' = true
          · simp only [hsp', ↓reduceIte]
            have hc := dihedral_spoke_fiber_card hk e' e hsp' hsp
            have : (∑ g : Fin 2 × Fin (2 * k), if dihedralEdge hk g e' = e then (1 : ℚ) else 0) =
                ((Finset.univ.filter (fun g : Fin 2 × Fin (2 * k) => dihedralEdge hk g e' = e)).card : ℚ) := by
              rw [Finset.card_filter]; push_cast; rfl
            rw [this, hc]; norm_num
          · have hns' : isSpokeEdge e' = false := Bool.eq_false_iff.mpr hsp'
            simp only [hns', Bool.false_eq_true, ↓reduceIte]
            refine Finset.sum_eq_zero fun g _ => ?_
            have hne : dihedralEdge hk g e' ≠ e := by
              intro h
              have := congrArg isSpokeEdge h
              rw [isSpokeEdge_dihedralEdge] at this
              exact hsp' (this.trans hsp)
            simp [hne]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        simp [mul_comm]
      · have hns : isSpokeEdge e = false := Bool.eq_false_iff.mpr hsp
        simp only [hns, Bool.false_eq_true, ↓reduceIte]
        have hterm : ∀ e' ∈ indepEdges (MobiusLadder k) (I i),
            (∑ g : Fin 2 × Fin (2 * k), if dihedralEdge hk g e' = e then (1 : ℚ) else 0) =
            if !isSpokeEdge e' then 2 else 0 := by
          intro e' _
          by_cases hns' : isSpokeEdge e' = false
          · simp only [hns', Bool.not_false, ↓reduceIte]
            have hc := dihedral_rim_fiber_card hk e' e hns' hns
            have : (∑ g : Fin 2 × Fin (2 * k), if dihedralEdge hk g e' = e then (1 : ℚ) else 0) =
                ((Finset.univ.filter (fun g : Fin 2 × Fin (2 * k) => dihedralEdge hk g e' = e)).card : ℚ) := by
              rw [Finset.card_filter]; push_cast; rfl
            rw [this, hc]; norm_num
          · have hsp' : isSpokeEdge e' = true := Bool.eq_true_of_not_eq_false hns'
            simp only [hsp', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine Finset.sum_eq_zero fun g _ => ?_
            have hne : dihedralEdge hk g e' ≠ e := by
              intro h
              have := congrArg isSpokeEdge h
              rw [isSpokeEdge_dihedralEdge, hsp', hns] at this
              exact Bool.noConfusion this
            simp [hne]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        simp [mul_comm]
  have hcover : ∀ x : TotalElem (MobiusLadder k), 1 ≤ ∑ p : ι × (Fin 2 × Fin (2 * k)),
      if x ∈ sets p then wt p else 0 := by
    intro x
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : ι,
        (∑ g : Fin 2 × Fin (2 * k), if x ∈ sets (i, g) then wt (i, g) else 0) =
        (W i / (4 * (k : ℚ))) *
          (∑ g : Fin 2 × Fin (2 * k), if x ∈ (I i).image (dihedralTotal hk g) then (1 : ℚ) else 0) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => by dsimp [sets, wt]; split_ifs <;> ring
    simp_rw [hinner, hhit_count]
    cases x with
    | inl v =>
      have heq : (∑ i : ι, (W i / (4 * (k : ℚ))) *
          (2 * ((indepVerts (MobiusLadder k) (I i)).card : ℚ))) =
          (∑ i : ι, W i * ((indepVerts (MobiusLadder k) (I i)).card : ℚ)) / (2 * (k : ℚ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by field_simp; ring
      rw [heq, one_le_div (by positivity : (0 : ℚ) < 2 * (k : ℚ))]
      exact hV
    | inr e =>
      by_cases hsp : isSpokeEdge e = true
      · simp only [hsp, ↓reduceIte]
        have heq : (∑ i : ι, (W i / (4 * (k : ℚ))) *
            (4 * (((indepEdges (MobiusLadder k) (I i)).filter (fun e' => isSpokeEdge e')).card : ℚ))) =
            (∑ i : ι, W i *
              (((indepEdges (MobiusLadder k) (I i)).filter (fun e' => isSpokeEdge e')).card : ℚ)) / (k : ℚ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by field_simp
        rw [heq, one_le_div hkpos]
        exact hS
      · have hns : isSpokeEdge e = false := Bool.eq_false_iff.mpr hsp
        simp only [hns, Bool.false_eq_true, ↓reduceIte]
        have heq : (∑ i : ι, (W i / (4 * (k : ℚ))) *
            (2 * (((indepEdges (MobiusLadder k) (I i)).filter (fun e' => !isSpokeEdge e')).card : ℚ))) =
            (∑ i : ι, W i *
              (((indepEdges (MobiusLadder k) (I i)).filter (fun e' => !isSpokeEdge e')).card : ℚ)) / (2 * (k : ℚ)) := by
          rw [Finset.sum_div]
          have hmul : ∀ a c : ℚ, (a / (4 * (k : ℚ))) * (2 * c) = a * c / (2 * (k : ℚ)) :=
            fun a c => by field_simp; ring
          exact Finset.sum_congr rfl fun i _ => hmul _ _
        rw [heq, one_le_div (by positivity : (0 : ℚ) < 2 * (k : ℚ))]
        exact hR
  refine ⟨FractionalTotalColoring.ofIndexed (MobiusLadder k) sets wt hwt_nonneg hsets_indep hcover, ?_⟩
  rw [FractionalTotalColoring.totalWeight_ofIndexed, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [wt]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-! ## Section 3: Theorem 1.3(a) — Universal Chiral Potential & $\alpha(T(M_{2k})) = \lfloor (4k-1)/3 \rfloor$ -/

/-- The 8-state rung transfer state space $\Sigma = \{0, 1, 2\}^2 \setminus \{(1, 1)\}$. -/
inductive RungState : Type
  | s00 | s01 | s02 | s10 | s12 | s20 | s21 | s22
  deriving DecidableEq, Repr

/-- Top-rail component of a `RungState` in `{0, 1, 2}`. -/
def RungState.top (s : RungState) : Nat :=
  RungState.casesOn s 0 0 0 1 1 2 2 2

/-- Bottom-rail component of a `RungState` in `{0, 1, 2}`. -/
def RungState.bot (s : RungState) : Nat :=
  RungState.casesOn s 0 1 2 0 2 0 1 2

/-- Möbius rail-swap involution $\tau(a, b) = (b, a)$ on $\Sigma$. -/
def RungState.swap (s : RungState) : RungState :=
  RungState.casesOn s .s00 .s10 .s20 .s01 .s21 .s02 .s12 .s22

/-- Exact Bellman–Ford integer chiral potential $\phi : \Sigma \to \{0, 1, 2\}$. -/
def RungState.phi (s : RungState) : ℤ :=
  RungState.casesOn s 0 1 0 1 2 0 2 2

/-- Positive chiral 3-cycle $C_+ = \{(0,1), (2,0), (1,2)\}$. -/
def RungState.isPlus : RungState → Bool
  | .s01 | .s20 | .s12 => true
  | _ => false

/-- Negative chiral 3-cycle $C_- = \{(1,0), (0,2), (2,1)\}$. -/
def RungState.isMinus : RungState → Bool
  | .s10 | .s02 | .s21 => true
  | _ => false

/-- Mod-3 phase along the chiral 3-cycles $C_+$ and $C_-$ (used also for untwisted prism $L_{10}$). -/
def RungState.phase : RungState → Fin 3
  | .s01 | .s10 => ⟨0, by omega⟩
  | .s20 | .s02 => ⟨1, by omega⟩
  | .s12 | .s21 => ⟨2, by omega⟩
  | .s00 | .s22 => ⟨0, by omega⟩

theorem RungState.phi_swap (s : RungState) : s.swap.phi = s.phi := by cases s <;> rfl
theorem RungState.swap_swap (s : RungState) : s.swap.swap = s := by cases s <;> rfl
theorem RungState.isPlus_swap (s : RungState) : s.swap.isPlus = s.isMinus := by cases s <;> rfl
theorem RungState.isMinus_swap (s : RungState) : s.swap.isMinus = s.isPlus := by cases s <;> rfl
theorem RungState.top_swap (s : RungState) : s.swap.top = s.bot := by cases s <;> rfl
theorem RungState.bot_swap (s : RungState) : s.swap.bot = s.top := by cases s <;> rfl

/-- Complete list of the 8 states in $\Sigma$. -/
def allRungStates : List RungState :=
  [.s00, .s01, .s02, .s10, .s12, .s20, .s21, .s22]

/-- Single rung-to-rung transition datum `(src, dst, eu, ev, uin, vin, spin)`. -/
structure RungTransition where
  src : RungState
  dst : RungState
  eu : Bool
  ev : Bool
  uin : Bool
  vin : Bool
  spin : Bool
  deriving DecidableEq, Repr

/-- Exact legality predicate for a single rung transition in $T(M_{2k})$ or $T(L_{2k})$. -/
def RungTransition.isLegal (t : RungTransition) : Bool :=
  (!t.eu || t.src.top == 0) &&
  (!t.ev || t.src.bot == 0) &&
  !(t.uin && t.vin) &&
  (!t.spin || (!t.eu && !t.ev && !t.uin && !t.vin)) &&
  (!t.uin || (!t.eu && t.src.top != 1)) &&
  (!t.vin || (!t.ev && t.src.bot != 1)) &&
  (t.dst.top == if t.uin then 1 else if t.eu || t.spin then 2 else 0) &&
  (t.dst.bot == if t.vin then 1 else if t.ev || t.spin then 2 else 0)

/-- Element increment $\Delta|I|$ contributed by transition `t`. -/
def RungTransition.delta (t : RungTransition) : ℕ :=
  (if t.eu then 1 else 0) + (if t.ev then 1 else 0) +
  (if t.uin then 1 else 0) + (if t.vin then 1 else 0) + (if t.spin then 1 else 0)

/-- Reduced Bellman–Ford weight $\widetilde{w}(t) = 3\,\Delta|I| - 4 + \phi(\mathrm{src}) - \phi(\mathrm{dst})$. -/
def RungTransition.reducedWeight (t : RungTransition) : ℤ :=
  3 * (t.delta : ℤ) - 4 + t.src.phi - t.dst.phi

/-- Enumerate all `39` legal transitions directly from $\Sigma \times \{0,1\}^5$. -/
def allLegalTransitions : List RungTransition :=
  allRungStates.flatMap fun s =>
  allRungStates.flatMap fun d =>
  [false, true].flatMap fun eu =>
  [false, true].flatMap fun ev =>
  [false, true].flatMap fun uin =>
  [false, true].flatMap fun vin =>
  [false, true].filterMap fun spin =>
    let t : RungTransition := ⟨s, d, eu, ev, uin, vin, spin⟩
    if t.isLegal then some t else none

/-- Exact `m1-report.md` Theorem 1.3 Step 2 audit: `39` legal transitions, `38` distinct arcs,
`11` zero-slack arcs. -/
theorem chiral_potential_counts :
    allLegalTransitions.length = 39 ∧
    (allLegalTransitions.map (fun t => (t.src, t.dst))).dedup.length = 38 ∧
    ((allLegalTransitions.filter (fun t => t.reducedWeight == 0)).map
      (fun t => (t.src, t.dst))).dedup.length = 11 := by
  decide

private theorem mem_allRungStates (s : RungState) : s ∈ allRungStates := by
  cases s <;> decide

private def checkAllRungTransitions (P : RungTransition → Bool) : Bool :=
  allRungStates.all fun s =>
  allRungStates.all fun d =>
  [false, true].all fun eu =>
  [false, true].all fun ev =>
  [false, true].all fun uin =>
  [false, true].all fun vin =>
  [false, true].all fun spin =>
    P ⟨s, d, eu, ev, uin, vin, spin⟩

private theorem checkAllRungTransitions_sound {P : RungTransition → Bool}
    (h : checkAllRungTransitions P = true) (t : RungTransition) : P t = true := by
  rcases t with ⟨s, d, eu, ev, uin, vin, spin⟩
  unfold checkAllRungTransitions at h
  simp only [List.all_eq_true] at h
  have hB : ∀ b : Bool, b ∈ [false, true] := fun b => by cases b <;> decide
  exact h s (mem_allRungStates s) d (mem_allRungStates d)
    eu (hB eu) ev (hB ev) uin (hB uin) vin (hB vin) spin (hB spin)

/-- Universal Bellman–Ford non-positivity: every legal transition has $\widetilde{w}(t) \le 0$. -/
theorem legalTransition_reducedWeight_le_zero (t : RungTransition) (h : t.isLegal = true) :
    t.reducedWeight ≤ 0 := by
  have hc := checkAllRungTransitions_sound
    (P := fun x => !x.isLegal || decide (x.reducedWeight ≤ 0)) (by decide) t
  simp [h] at hc
  exact hc

/-- Zero-slack core obstruction 1: `(0, 0)` has in-degree `0` in the zero-slack subgraph. -/
theorem zeroSlack_dst_ne_s00 (t : RungTransition) (h : t.isLegal = true)
    (hw : t.reducedWeight = 0) : t.dst ≠ .s00 := by
  have hc := checkAllRungTransitions_sound
    (P := fun x => !(x.isLegal && decide (x.reducedWeight = 0)) || decide (x.dst ≠ .s00)) (by decide) t
  simp [h, hw] at hc
  exact hc

/-- Zero-slack core obstruction 2: once `(0, 0)` is excluded, `(2, 2)` also has in-degree `0`. -/
theorem zeroSlack_dst_ne_s22 (t : RungTransition) (h : t.isLegal = true)
    (hw : t.reducedWeight = 0) (hs : t.src ≠ .s00) : t.dst ≠ .s22 := by
  have hc := checkAllRungTransitions_sound
    (P := fun x => !(x.isLegal && decide (x.reducedWeight = 0) && decide (x.src ≠ .s00)) || decide (x.dst ≠ .s22))
    (by decide) t
  simp [h, hw, hs] at hc
  exact hc

/-- Zero-slack chirality invariance on $C_+$. -/
theorem zeroSlack_preserves_plus (t : RungTransition) (h : t.isLegal = true)
    (hw : t.reducedWeight = 0) (hp : t.src.isPlus = true) : t.dst.isPlus = true := by
  have hc := checkAllRungTransitions_sound
    (P := fun x => !(x.isLegal && decide (x.reducedWeight = 0) && x.src.isPlus) || x.dst.isPlus)
    (by decide) t
  simp [h, hw, hp] at hc
  exact hc

/-- Zero-slack chirality invariance on $C_-$. -/
theorem zeroSlack_preserves_minus (t : RungTransition) (h : t.isLegal = true)
    (hw : t.reducedWeight = 0) (hm : t.src.isMinus = true) : t.dst.isMinus = true := by
  have hc := checkAllRungTransitions_sound
    (P := fun x => !(x.isLegal && decide (x.reducedWeight = 0) && x.src.isMinus) || x.dst.isMinus)
    (by decide) t
  simp [h, hw, hm] at hc
  exact hc

/-- Every zero-slack transition inside $C_+ \cup C_-$ advances `phase` by $+1 \pmod 3$. -/
theorem zeroSlack_phase_step (t : RungTransition) (h : t.isLegal = true)
    (hw : t.reducedWeight = 0) (hs0 : t.src ≠ .s00) (hs2 : t.src ≠ .s22) :
    t.dst.phase.val = (t.src.phase.val + 1) % 3 := by
  have hc := checkAllRungTransitions_sound
    (P := fun x => !(x.isLegal && decide (x.reducedWeight = 0) && decide (x.src ≠ .s00) && decide (x.src ≠ .s22)) ||
      decide (x.dst.phase.val = (x.src.phase.val + 1) % 3))
    (by decide) t
  simp [h, hw, hs0, hs2] at hc
  exact hc

/-- Helper: reconstruct a `RungState` from a pair of `(top, bot)` rail indicators avoiding `(1, 1)`. -/
def rungStateOf (uIn eUIn vIn eVIn spIn : Bool) : RungState :=
  match uIn, eUIn || spIn, vIn, eVIn || spIn with
  | false, false, false, false => .s00
  | false, false, true,  _     => .s01
  | false, false, false, true  => .s02
  | true,  _,     false, false => .s10
  | true,  _,     false, true  => .s12
  | false, true,  false, false => .s20
  | false, true,  true,  _     => .s21
  | _,     _,     _,     _     => .s22

theorem rungStateOf_top {uIn eUIn vIn eVIn spIn : Bool} (huv : !(uIn && vIn)) :
    (rungStateOf uIn eUIn vIn eVIn spIn).top = if uIn then 1 else if eUIn || spIn then 2 else 0 := by
  cases uIn <;> cases eUIn <;> cases vIn <;> cases eVIn <;> cases spIn <;>
    simp [rungStateOf, RungState.top] at huv ⊢

theorem rungStateOf_bot {uIn eUIn vIn eVIn spIn : Bool} (huv : !(uIn && vIn)) :
    (rungStateOf uIn eUIn vIn eVIn spIn).bot = if vIn then 1 else if eVIn || spIn then 2 else 0 := by
  cases uIn <;> cases eUIn <;> cases vIn <;> cases eVIn <;> cases spIn <;>
    simp [rungStateOf, RungState.bot] at huv ⊢

theorem rungStateOf_swap {uIn eUIn vIn eVIn spIn : Bool} (huv : !(uIn && vIn)) :
    (rungStateOf uIn eUIn vIn eVIn spIn).swap = rungStateOf vIn eVIn uIn eUIn spIn := by
  cases uIn <;> cases eUIn <;> cases vIn <;> cases eVIn <;> cases spIn <;>
    simp [rungStateOf, RungState.swap] at huv ⊢

/-- Incoming top-rail rim edge at rung `j` of $M_{2k}$: `{j-1, j}` for `j > 0`, `{2k-1, 0}` for `j = 0`. -/
def mobiusPrevEdgeU {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : (MobiusLadder k).edgeSet :=
  rimEdge hk ⟨(j.val + 2 * k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩

/-- Incoming bottom-rail rim edge at rung `j` of $M_{2k}$: `{j-1+k, j+k}` for `j > 0`, `{k-1, k}` for `j = 0`. -/
def mobiusPrevEdgeV {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : (MobiusLadder k).edgeSet :=
  rimEdge hk ⟨(j.val + k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩

/-- **Theorem 1.3(a) Upper Bound**: For every $k \ge 2$, $\alpha(T(M_{2k})) \le \lfloor (4k - 1)/3 \rfloor$. -/
theorem mobius_total_indep_upper {k : ℕ} (hk : 2 ≤ k) :
    alphaTotal (MobiusLadder k) ≤ (4 * k - 1) / 3 := by
  refine alphaTotal_le_of_forall _ fun I hI => ?_
  -- Define Boolean membership indicators on each rung j : Fin k
  let uV : Fin k → Fin (2 * k) := fun j => ⟨j.val, by have := j.isLt; omega⟩
  let vV : Fin k → Fin (2 * k) := fun j => ⟨j.val + k, by have := j.isLt; omega⟩
  let uIn : Fin k → Bool := fun j => decide (Sum.inl (uV j) ∈ I)
  let vIn : Fin k → Bool := fun j => decide (Sum.inl (vV j) ∈ I)
  let eUIn : Fin k → Bool := fun j => decide (Sum.inr (mobiusPrevEdgeU hk j) ∈ I)
  let eVIn : Fin k → Bool := fun j => decide (Sum.inr (mobiusPrevEdgeV hk j) ∈ I)
  let spIn : Fin k → Bool := fun j => decide (Sum.inr (spokeEdge hk j) ∈ I)
  let σ : Fin k → RungState := fun j => rungStateOf (uIn j) (eUIn j) (vIn j) (eVIn j) (spIn j)
  -- Rung adjacency helpers
  have huv_not_both : ∀ j : Fin k, !(uIn j && vIn j) := by
    intro j
    by_contra h
    have hboth : uIn j = true ∧ vIn j = true := by
      cases hu : uIn j <;> cases hv : vIn j <;> simp [hu, hv] at h ⊢
    have hu' : Sum.inl (uV j) ∈ I := of_decide_eq_true hboth.1
    have hv' : Sum.inl (vV j) ∈ I := of_decide_eq_true hboth.2
    have hadj : (MobiusLadder k).Adj (uV j) (vV j) :=
      ⟨fun heq => by have := congrArg Fin.val heq; dsimp [uV, vV] at this; omega,
       Or.inr (Or.inr (by dsimp [uV, vV]; exact Nat.mod_eq_of_lt (by have := j.isLt; omega)))⟩
    exact hI _ hu' _ hv' hadj
  have hmem_prevU : ∀ j : Fin k, uV j ∈ (mobiusPrevEdgeU hk j).1 := by
    intro j
    rw [mobiusPrevEdgeU, rimEdge_mem_iff]; right
    dsimp only [uV]; have hj := j.isLt
    have h1 : (j.val + 2 * k - 1) % (2 * k) = if j.val = 0 then 2 * k - 1 else j.val - 1 := by
      rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
    rw [h1, mod_lt_two_mul (by split_ifs <;> omega)]; split_ifs <;> omega
  have hmem_prevV : ∀ j : Fin k, vV j ∈ (mobiusPrevEdgeV hk j).1 := by
    intro j
    rw [mobiusPrevEdgeV, rimEdge_mem_iff]; right
    dsimp only [vV]; have hj := j.isLt
    have h1 : (j.val + k - 1) % (2 * k) = j.val + k - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  have hmem_spU : ∀ j : Fin k, uV j ∈ (spokeEdge hk j).1 := fun j => Sym2.mem_mk_left _ _
  have hmem_spV : ∀ j : Fin k, vV j ∈ (spokeEdge hk j).1 := fun j => Sym2.mem_mk_right _ _
  -- Transition from rung j to rung (j + 1) % k (with twist when j = k - 1)
  let nextJ : Fin k → Fin k := fun j => ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let step : Fin k → RungTransition := fun j =>
    if j.val + 1 < k then
      ⟨σ j, σ (nextJ j), eUIn (nextJ j), eVIn (nextJ j),
       uIn (nextJ j), vIn (nextJ j), spIn (nextJ j)⟩
    else
      ⟨σ j, (σ ⟨0, by omega⟩).swap, eVIn ⟨0, by omega⟩, eUIn ⟨0, by omega⟩,
       vIn ⟨0, by omega⟩, uIn ⟨0, by omega⟩, spIn ⟨0, by omega⟩⟩
  -- Every transition `step j` is legal!
  have hstep_legal : ∀ j : Fin k, (step j).isLegal = true := by
    intro j
    have hj := j.isLt
    -- Helper proving legality from geometric edge/vertex incidences
    have hgeom : ∀ (s : RungState) (eu' ev' uin' vin' spin' : Bool)
        (xPrev yPrev xNext yNext : Fin (2 * k))
        (eXPrev eYPrev spPrev eXNext eYNext spNext : (MobiusLadder k).edgeSet),
        s = rungStateOf (decide (Sum.inl xPrev ∈ I)) (decide (Sum.inr eXPrev ∈ I))
                        (decide (Sum.inl yPrev ∈ I)) (decide (Sum.inr eYPrev ∈ I))
                        (decide (Sum.inr spPrev ∈ I)) →
        !(decide (Sum.inl xPrev ∈ I) && decide (Sum.inl yPrev ∈ I)) →
        eu' = decide (Sum.inr eXNext ∈ I) →
        ev' = decide (Sum.inr eYNext ∈ I) →
        uin' = decide (Sum.inl xNext ∈ I) →
        vin' = decide (Sum.inl yNext ∈ I) →
        spin' = decide (Sum.inr spNext ∈ I) →
        !(uin' && vin') →
        (MobiusLadder k).Adj xPrev xNext →
        (MobiusLadder k).Adj yPrev yNext →
        xPrev ∈ eXPrev.1 → xPrev ∈ spPrev.1 → xPrev ∈ eXNext.1 →
        eXPrev ≠ eXNext → spPrev ≠ eXNext →
        yPrev ∈ eYPrev.1 → yPrev ∈ spPrev.1 → yPrev ∈ eYNext.1 →
        eYPrev ≠ eYNext → spPrev ≠ eYNext →
        xNext ∈ eXNext.1 → xNext ∈ spNext.1 → eXNext ≠ spNext →
        yNext ∈ eYNext.1 → yNext ∈ spNext.1 → eYNext ≠ spNext →
        RungTransition.isLegal ⟨s, rungStateOf uin' eu' vin' ev' spin', eu', ev', uin', vin', spin'⟩ = true := by
      intro s eu' ev' uin' vin' spin' xP yP xN yN eXP eYP spP eXN eYN spN
        hs hxyP heu hev huin hvin hspin huvN hadjX hadjY
        hxP_eP hxP_sp hxP_eN hneXP hneSpX hyP_eP hyP_sp hyP_eN hneYP hneSpY
        hxN_eN hxN_sp hneXN hyN_eN hyN_sp hneYN
      unfold RungTransition.isLegal
      dsimp only
      rw [hs, rungStateOf_top hxyP, rungStateOf_bot hxyP, rungStateOf_top huvN, rungStateOf_bot huvN]
      subst heu hev huin hvin hspin
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne]
      refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, trivial⟩, trivial⟩
      · by_cases h : Sum.inr eXN ∈ I
        · right
          have h1 : Sum.inl xP ∉ I := fun hx => hI _ hx _ h hxP_eN
          have h2 : Sum.inr eXP ∉ I := fun he => hI _ he _ h ⟨hneXP, xP, hxP_eP, hxP_eN⟩
          have h3 : Sum.inr spP ∉ I := fun he => hI _ he _ h ⟨hneSpX, xP, hxP_sp, hxP_eN⟩
          simp [h1, h2, h3]
        · exact Or.inl h
      · by_cases h : Sum.inr eYN ∈ I
        · right
          have h1 : Sum.inl yP ∉ I := fun hy => hI _ hy _ h hyP_eN
          have h2 : Sum.inr eYP ∉ I := fun he => hI _ he _ h ⟨hneYP, yP, hyP_eP, hyP_eN⟩
          have h3 : Sum.inr spP ∉ I := fun he => hI _ he _ h ⟨hneSpY, yP, hyP_sp, hyP_eN⟩
          simp [h1, h2, h3]
        · exact Or.inl h
      · cases hb : (decide (Sum.inl xN ∈ I) && decide (Sum.inl yN ∈ I)) <;> simp [hb] at huvN ⊢
      · by_cases h : Sum.inr spN ∈ I
        · right
          refine ⟨⟨⟨fun h1 => hI _ h1 _ h ⟨hneXN, xN, hxN_eN, hxN_sp⟩,
                    fun h2 => hI _ h2 _ h ⟨hneYN, yN, hyN_eN, hyN_sp⟩⟩,
                  fun h3 => hI _ h3 _ h hxN_sp⟩,
                  fun h4 => hI _ h4 _ h hyN_sp⟩
        · exact Or.inl h
      · by_cases h : Sum.inl xN ∈ I
        · right
          refine ⟨fun h1 => hI _ h _ h1 hxN_eN, ?_⟩
          have h1 : Sum.inl xP ∉ I := fun hx => hI _ hx _ h hadjX
          simp only [h1, ↓reduceIte]
          split_ifs <;> decide
        · exact Or.inl h
      · by_cases h : Sum.inl yN ∈ I
        · right
          refine ⟨fun h1 => hI _ h _ h1 hyN_eN, ?_⟩
          have h1 : Sum.inl yP ∉ I := fun hy => hI _ hy _ h hadjY
          simp only [h1, ↓reduceIte]
          split_ifs <;> decide
        · exact Or.inl h
    unfold step
    split_ifs with hlt
    · have hnj : (nextJ j).val = j.val + 1 := Nat.mod_eq_of_lt hlt
      exact hgeom (σ j) (eUIn (nextJ j)) (eVIn (nextJ j)) (uIn (nextJ j)) (vIn (nextJ j)) (spIn (nextJ j))
        (uV j) (vV j) (uV (nextJ j)) (vV (nextJ j))
        (mobiusPrevEdgeU hk j) (mobiusPrevEdgeV hk j) (spokeEdge hk j)
        (mobiusPrevEdgeU hk (nextJ j)) (mobiusPrevEdgeV hk (nextJ j)) (spokeEdge hk (nextJ j))
        rfl (huv_not_both j) rfl rfl rfl rfl rfl (huv_not_both (nextJ j))
        ⟨fun h => by have := congrArg Fin.val h; dsimp [uV] at this; omega,
         Or.inl (by dsimp [uV]; rw [hnj, Nat.mod_eq_of_lt (by omega)])⟩
        ⟨fun h => by have := congrArg Fin.val h; dsimp [vV] at this; omega,
         Or.inl (by dsimp [vV]; rw [hnj, Nat.mod_eq_of_lt (by omega)]; omega)⟩
        (hmem_prevU j) (hmem_spU j)
        (by rw [mobiusPrevEdgeU, rimEdge_mem_iff]; left; dsimp only [uV]
            rw [hnj, mod_lt_two_mul (by omega)]; split_ifs <;> omega)
        (by intro h; have hv := congrArg Fin.val (rimEdge_inj hk h); dsimp only at hv
            rw [hnj] at hv; rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)] at hv
            split_ifs at hv <;> omega)
        (by intro h; have := congrArg isSpokeEdge h; rw [isSpokeEdge_spokeEdge, mobiusPrevEdgeU, isSpokeEdge_rimEdge] at this; exact Bool.noConfusion this)
        (hmem_prevV j) (hmem_spV j)
        (by rw [mobiusPrevEdgeV, rimEdge_mem_iff]; left; dsimp only [vV]
            rw [hnj, Nat.mod_eq_of_lt (by omega)]; omega)
        (by intro h; have hv := congrArg Fin.val (rimEdge_inj hk h); dsimp only at hv
            rw [hnj] at hv; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega)
        (by intro h; have := congrArg isSpokeEdge h; rw [isSpokeEdge_spokeEdge, mobiusPrevEdgeV, isSpokeEdge_rimEdge] at this; exact Bool.noConfusion this)
        (hmem_prevU (nextJ j)) (hmem_spU (nextJ j))
        (by intro h; have := congrArg isSpokeEdge h; rw [mobiusPrevEdgeU, isSpokeEdge_rimEdge, isSpokeEdge_spokeEdge] at this; exact Bool.noConfusion this)
        (hmem_prevV (nextJ j)) (hmem_spV (nextJ j))
        (by intro h; have := congrArg isSpokeEdge h; rw [mobiusPrevEdgeV, isSpokeEdge_rimEdge, isSpokeEdge_spokeEdge] at this; exact Bool.noConfusion this)
    · -- Möbius twist closing step j = k - 1 → 0
      have hjk : j.val = k - 1 := by omega
      have hswap_dst : (σ ⟨0, by omega⟩).swap =
          rungStateOf (vIn ⟨0, by omega⟩) (eVIn ⟨0, by omega⟩) (uIn ⟨0, by omega⟩) (eUIn ⟨0, by omega⟩) (spIn ⟨0, by omega⟩) :=
        rungStateOf_swap (huv_not_both ⟨0, by omega⟩)
      rw [hswap_dst]
      have huv0' : !(vIn ⟨0, by omega⟩ && uIn ⟨0, by omega⟩) := by
        rw [Bool.and_comm]; exact huv_not_both ⟨0, by omega⟩
      exact hgeom (σ j) (eVIn ⟨0, by omega⟩) (eUIn ⟨0, by omega⟩) (vIn ⟨0, by omega⟩) (uIn ⟨0, by omega⟩) (spIn ⟨0, by omega⟩)
        (uV j) (vV j) (vV ⟨0, by omega⟩) (uV ⟨0, by omega⟩)
        (mobiusPrevEdgeU hk j) (mobiusPrevEdgeV hk j) (spokeEdge hk j)
        (mobiusPrevEdgeV hk ⟨0, by omega⟩) (mobiusPrevEdgeU hk ⟨0, by omega⟩) (spokeEdge hk ⟨0, by omega⟩)
        rfl (huv_not_both j) rfl rfl rfl rfl rfl huv0'
        ⟨fun h => by have := congrArg Fin.val h; dsimp [uV, vV] at this; omega,
         Or.inl (by dsimp only [uV, vV]; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
        ⟨fun h => by have := congrArg Fin.val h; dsimp [uV, vV] at this; omega,
         Or.inl (by dsimp only [uV, vV]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega)⟩
        (hmem_prevU j) (hmem_spU j)
        (by rw [mobiusPrevEdgeV, rimEdge_mem_iff]; left; dsimp only [uV]
            rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by intro h; have hv := congrArg Fin.val (rimEdge_inj hk h); dsimp only at hv
            rw [mod_lt_two_mul (by omega), Nat.mod_eq_of_lt (by omega)] at hv; split_ifs at hv <;> omega)
        (by intro h; have := congrArg isSpokeEdge h; rw [isSpokeEdge_spokeEdge, mobiusPrevEdgeV, isSpokeEdge_rimEdge] at this; exact Bool.noConfusion this)
        (hmem_prevV j) (hmem_spV j)
        (by rw [mobiusPrevEdgeU, rimEdge_mem_iff]; left; dsimp only [vV]
            rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by intro h; have hv := congrArg Fin.val (rimEdge_inj hk h); dsimp only at hv
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega)
        (by intro h; have := congrArg isSpokeEdge h; rw [isSpokeEdge_spokeEdge, mobiusPrevEdgeU, isSpokeEdge_rimEdge] at this; exact Bool.noConfusion this)
        (hmem_prevV ⟨0, by omega⟩) (hmem_spV ⟨0, by omega⟩)
        (by intro h; have := congrArg isSpokeEdge h; rw [mobiusPrevEdgeV, isSpokeEdge_rimEdge, isSpokeEdge_spokeEdge] at this; exact Bool.noConfusion this)
        (hmem_prevU ⟨0, by omega⟩) (hmem_spU ⟨0, by omega⟩)
        (by intro h; have := congrArg isSpokeEdge h; rw [mobiusPrevEdgeU, isSpokeEdge_rimEdge, isSpokeEdge_spokeEdge] at this; exact Bool.noConfusion this)
  -- Sum of step deltas equals I.card
  have hsum_delta : ∑ j : Fin k, (step j).delta = I.card := by
    have hstep_d : ∀ j : Fin k, (step j).delta =
        (if eUIn (nextJ j) then 1 else 0) + (if eVIn (nextJ j) then 1 else 0) +
        (if uIn (nextJ j) then 1 else 0) + (if vIn (nextJ j) then 1 else 0) +
        (if spIn (nextJ j) then 1 else 0) := by
      intro j
      dsimp only [step, RungTransition.delta]
      by_cases hlt : j.val + 1 < k
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        have hnj0 : nextJ j = ⟨0, by omega⟩ := Fin.ext (by
          dsimp only [nextJ]; have := j.isLt; have hjk : j.val + 1 = k := by omega
          rw [hjk, Nat.mod_self])
        rw [hnj0]; omega
    simp_rw [hstep_d]
    have hbij : Function.Bijective nextJ := by
      refine (Fintype.bijective_iff_injective_and_card nextJ).mpr ⟨?_, rfl⟩
      intro a b h
      have hv := congrArg Fin.val h; dsimp only [nextJ] at hv
      have ha := a.isLt; have hb := b.isLt
      rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)] at hv
      apply Fin.ext; split_ifs at hv <;> omega
    have hreidx : ∀ f : Fin k → ℕ, (∑ j : Fin k, f (nextJ j)) = ∑ j : Fin k, f j :=
      fun f => Fintype.sum_bijective nextJ hbij _ _ (fun _ => rfl)
    rw [hreidx (fun j => (if eUIn j then 1 else 0) + (if eVIn j then 1 else 0) +
        (if uIn j then 1 else 0) + (if vIn j then 1 else 0) + (if spIn j then 1 else 0))]
    simp only [Finset.sum_add_distrib]
    -- Match with card_eq_indepVerts_add_indepEdges
    rw [card_eq_indepVerts_add_indepEdges]
    have hV_sum : (∑ j : Fin k, if uIn j then 1 else 0) + (∑ j : Fin k, if vIn j then 1 else 0) =
        (indepVerts (MobiusLadder k) I).card := by
      rw [indepVerts, Finset.card_filter]
      have hpart : (∑ x : Fin (2 * k), if Sum.inl x ∈ I then 1 else 0) =
          (∑ j : Fin k, if Sum.inl (uV j) ∈ I then 1 else 0) +
          (∑ j : Fin k, if Sum.inl (vV j) ∈ I then 1 else 0) := by
        let e : Fin k ⊕ Fin k ≃ Fin (2 * k) := {
          toFun := fun s => match s with | Sum.inl j => uV j | Sum.inr j => vV j
          invFun := fun x => if h : x.val < k then Sum.inl ⟨x.val, h⟩ else Sum.inr ⟨x.val - k, by omega⟩
          left_inv := by
            rintro (j | j)
            · dsimp only [uV]; simp only [j.isLt, ↓reduceDIte]
            · dsimp only [vV]; have hnot : ¬ (j.val + k < k) := by omega
              simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
          right_inv := by
            intro x; dsimp only
            split_ifs with hx
            · exact Fin.ext rfl
            · exact Fin.ext (by dsimp only [vV]; omega)
        }
        rw [← Fintype.sum_equiv e (fun s => if Sum.inl (e s) ∈ I then 1 else 0)
              (fun x => if Sum.inl x ∈ I then 1 else 0) (fun _ => rfl),
            Fintype.sum_sum_type]
        rfl
      rw [hpart]; simp [uIn, vIn]
    have hE_sum : (∑ j : Fin k, if eUIn j then 1 else 0) + (∑ j : Fin k, if eVIn j then 1 else 0) +
        (∑ j : Fin k, if spIn j then 1 else 0) = (indepEdges (MobiusLadder k) I).card := by
      rw [indepEdges, Finset.card_filter]
      have hrim_inj := rimEdge_inj hk
      have hsp_inj := spokeEdge_inj hk
      -- Split edges into rim (2k) and spoke (k)
      have hsplitE : (∑ e : (MobiusLadder k).edgeSet, if Sum.inr e ∈ I then 1 else 0) =
          (∑ i : Fin (2 * k), if Sum.inr (rimEdge hk i) ∈ I then 1 else 0) +
          (∑ j : Fin k, if Sum.inr (spokeEdge hk j) ∈ I then 1 else 0) := by
        let eEquiv : Fin (2 * k) ⊕ Fin k ≃ (MobiusLadder k).edgeSet :=
          Equiv.ofBijective
            (fun s => match s with | Sum.inl i => rimEdge hk i | Sum.inr j => spokeEdge hk j)
            ⟨by
              rintro (i₁ | j₁) (i₂ | j₂) h
              · exact congrArg Sum.inl (hrim_inj h)
              · exfalso; have := congrArg isSpokeEdge h; rw [isSpokeEdge_rimEdge, isSpokeEdge_spokeEdge] at this; exact Bool.noConfusion this
              · exfalso; have := congrArg isSpokeEdge h; rw [isSpokeEdge_spokeEdge, isSpokeEdge_rimEdge] at this; exact Bool.noConfusion this
              · exact congrArg Sum.inr (hsp_inj h),
             by
              intro e
              cases hsp : isSpokeEdge e
              · obtain ⟨i, rfl⟩ := exists_rimEdge_of_not_spoke hk e hsp; exact ⟨Sum.inl i, rfl⟩
              · obtain ⟨j, rfl⟩ := exists_spokeEdge_of_spoke hk e hsp; exact ⟨Sum.inr j, rfl⟩⟩
        rw [← Fintype.sum_equiv eEquiv (fun s => if Sum.inr (eEquiv s) ∈ I then 1 else 0)
              (fun e => if Sum.inr e ∈ I then 1 else 0) (fun _ => rfl),
            Fintype.sum_sum_type]
        rfl
      rw [hsplitE]
      congr 1
      · let fU : Fin k → Fin (2 * k) := fun j => ⟨(j.val + 2 * k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
        let fV : Fin k → Fin (2 * k) := fun j => ⟨(j.val + k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
        let eRim : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
          Equiv.ofBijective (fun s => match s with | Sum.inl j => fU j | Sum.inr j => fV j)
            ⟨by
              rintro (a | a) (b | b) h <;> (
                have hv := congrArg Fin.val h; dsimp only [fU, fV] at hv
                have ha := a.isLt; have hb := b.isLt)
              · rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)] at hv
                exact congrArg Sum.inl (Fin.ext (by split_ifs at hv <;> omega))
              · rw [mod_lt_two_mul (by omega), Nat.mod_eq_of_lt (by omega)] at hv
                exfalso; split_ifs at hv <;> omega
              · rw [Nat.mod_eq_of_lt (by omega), mod_lt_two_mul (by omega)] at hv
                exfalso; split_ifs at hv <;> omega
              · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
                exact congrArg Sum.inr (Fin.ext (by omega)),
             by
              intro x; have hx := x.isLt
              by_cases h1 : x.val = 2 * k - 1
              · refine ⟨Sum.inl ⟨0, by omega⟩, Fin.ext ?_⟩
                dsimp only [fU]; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · by_cases h2 : x.val < k - 1
                · refine ⟨Sum.inl ⟨x.val + 1, by omega⟩, Fin.ext ?_⟩
                  dsimp only [fU]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
                · refine ⟨Sum.inr ⟨x.val + 1 - k, by omega⟩, Fin.ext ?_⟩
                  dsimp only [fV]; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
        rw [← Fintype.sum_equiv eRim (fun s => if Sum.inr (rimEdge hk (eRim s)) ∈ I then 1 else 0)
              (fun i => if Sum.inr (rimEdge hk i) ∈ I then 1 else 0) (fun _ => rfl),
            Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          change (if decide (Sum.inr (mobiusPrevEdgeU hk j) ∈ I) = true then 1 else 0) =
            if Sum.inr (mobiusPrevEdgeU hk j) ∈ I then 1 else 0
          simp only [decide_eq_true_eq]
        · refine Finset.sum_congr rfl fun j _ => ?_
          change (if decide (Sum.inr (mobiusPrevEdgeV hk j) ∈ I) = true then 1 else 0) =
            if Sum.inr (mobiusPrevEdgeV hk j) ∈ I then 1 else 0
          simp only [decide_eq_true_eq]
      · simp [spIn]
    omega
  -- Telescope phi across the closed walk
  have hsum_phi : (∑ j : Fin k, ((step j).src.phi - (step j).dst.phi)) = 0 := by
    have hdst_phi : ∀ j : Fin k, (step j).dst.phi = (σ (nextJ j)).phi := by
      intro j
      unfold step
      split_ifs with hlt
      · rfl
      · have hnj0 : nextJ j = ⟨0, by omega⟩ := Fin.ext (by
          dsimp only [nextJ]; have := j.isLt; have hjk : j.val + 1 = k := by omega
          rw [hjk, Nat.mod_self])
        rw [hnj0, RungState.phi_swap]
    have hsrc_phi : ∀ j : Fin k, (step j).src.phi = (σ j).phi := by
      intro j; unfold step; split_ifs <;> rfl
    simp_rw [hsrc_phi, hdst_phi]
    rw [Finset.sum_sub_distrib]
    have hbij : Function.Bijective nextJ := by
      refine (Fintype.bijective_iff_injective_and_card nextJ).mpr ⟨?_, rfl⟩
      intro a b h
      have hv := congrArg Fin.val h; dsimp only [nextJ] at hv
      have ha := a.isLt; have hb := b.isLt
      rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)] at hv
      apply Fin.ext; split_ifs at hv <;> omega
    have hreidx_phi : (∑ j : Fin k, (σ (nextJ j)).phi) = ∑ j : Fin k, (σ j).phi :=
      Fintype.sum_bijective nextJ hbij (fun j => (σ (nextJ j)).phi) (fun j => (σ j).phi) (fun _ => rfl)
    rw [hreidx_phi, sub_self]
  -- Sum of reduced weights = 3 * I.card - 4 * k
  have hsum_w : (∑ j : Fin k, (step j).reducedWeight) = 3 * (I.card : ℤ) - 4 * (k : ℤ) := by
    have hrew : ∀ j : Fin k, (step j).reducedWeight =
        (3 * ((step j).delta : ℤ) - 4) + ((step j).src.phi - (step j).dst.phi) := by
      intro j; unfold RungTransition.reducedWeight; ring
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, hsum_phi, add_zero, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcast : (∑ j : Fin k, ((step j).delta : ℤ)) = (I.card : ℤ) := by exact_mod_cast hsum_delta
    rw [hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    ring
  have hle_zero : ∀ j : Fin k, (step j).reducedWeight ≤ 0 :=
    fun j => legalTransition_reducedWeight_le_zero (step j) (hstep_legal j)
  have hsum_le : (3 * (I.card : ℤ) - 4 * (k : ℤ)) ≤ 0 := by
    rw [← hsum_w]
    exact Finset.sum_nonpos fun j _ => hle_zero j
  -- Suppose for contradiction that 3 * I.card = 4 * k
  have hstrict : 3 * I.card < 4 * k := by
    by_contra hge
    have heq : 3 * (I.card : ℤ) - 4 * (k : ℤ) = 0 := by omega
    rw [← hsum_w] at heq
    have hall_zero : ∀ j : Fin k, (step j).reducedWeight = 0 := by
      intro j
      have hge0 : 0 ≤ (step j).reducedWeight := by
        have hrest : ∑ i ∈ Finset.univ.erase j, (step i).reducedWeight ≤ 0 :=
          Finset.sum_nonpos fun i _ => hle_zero i
        have hadd := Finset.add_sum_erase Finset.univ (fun i => (step i).reducedWeight) (Finset.mem_univ j)
        linarith
      linarith [hle_zero j]
    have hstep_src : ∀ j : Fin k, (step j).src = σ j := by
      intro j; dsimp only [step]; split_ifs <;> rfl
    have hstep_dst_last : (step ⟨k - 1, by omega⟩).dst = (σ ⟨0, by omega⟩).swap := by
      have hnotlt : ¬ (k - 1 + 1 < k) := by omega
      dsimp only [step]; simp only [hnotlt, ↓reduceIte]
    have hstep_dst_lt : ∀ (j : Fin k) (hlt : j.val + 1 < k), (step j).dst = σ ⟨j.val + 1, hlt⟩ := by
      intro j hlt
      dsimp only [step]; simp only [hlt, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp only [nextJ]; exact Nat.mod_eq_of_lt hlt)
    -- Every σ j ≠ s00
    have hno00 : ∀ j : Fin k, σ j ≠ .s00 := by
      intro j
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq]
        have hne := zeroSlack_dst_ne_s00 (step ⟨k - 1, by omega⟩) (hstep_legal _) (hall_zero _)
        rw [hstep_dst_last] at hne
        intro h; exact hne (by rw [h]; rfl)
      · let prev : Fin k := ⟨j.val - 1, by omega⟩
        have hne := zeroSlack_dst_ne_s00 (step prev) (hstep_legal prev) (hall_zero prev)
        have hlt : prev.val + 1 < k := by dsimp [prev]; have := j.isLt; omega
        have hdst : (step prev).dst = σ j := by
          rw [hstep_dst_lt prev hlt]; congr 1; exact Fin.ext (by dsimp only [prev]; omega)
        rwa [hdst] at hne
    -- Every σ j ≠ s22
    have hno22 : ∀ j : Fin k, σ j ≠ .s22 := by
      intro j
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq]
        have hsrc : (step ⟨k - 1, by omega⟩).src ≠ .s00 := by rw [hstep_src]; exact hno00 _
        have hne := zeroSlack_dst_ne_s22 (step ⟨k - 1, by omega⟩) (hstep_legal _) (hall_zero _) hsrc
        rw [hstep_dst_last] at hne
        intro h; exact hne (by rw [h]; rfl)
      · let prev : Fin k := ⟨j.val - 1, by omega⟩
        have hsrc : (step prev).src ≠ .s00 := by rw [hstep_src]; exact hno00 prev
        have hne := zeroSlack_dst_ne_s22 (step prev) (hstep_legal prev) (hall_zero prev) hsrc
        have hlt : prev.val + 1 < k := by dsimp [prev]; have := j.isLt; omega
        have hdst : (step prev).dst = σ j := by
          rw [hstep_dst_lt prev hlt]; congr 1; exact Fin.ext (by dsimp only [prev]; omega)
        rwa [hdst] at hne
    -- σ 0 is either in C_+ or in C_-
    have hchiral : (σ ⟨0, by omega⟩).isPlus = true ∨ (σ ⟨0, by omega⟩).isMinus = true := by
      have h00 := hno00 ⟨0, by omega⟩
      have h22 := hno22 ⟨0, by omega⟩
      cases h : σ ⟨0, by omega⟩ <;> simp [h, RungState.isPlus, RungState.isMinus] at h00 h22 ⊢
    rcases hchiral with hp0 | hm0
    · have hall_p : ∀ j : ℕ, (hj : j < k) → (σ ⟨j, hj⟩).isPlus = true := by
        intro j
        induction j with
        | zero => intro _; exact hp0
        | succ m ih =>
          intro hmk
          have hm : m < k := by omega
          have hsrc_p : (step ⟨m, hm⟩).src.isPlus = true := by rw [hstep_src]; exact ih hm
          have hdst_p := zeroSlack_preserves_plus (step ⟨m, hm⟩) (hstep_legal _) (hall_zero _) hsrc_p
          rwa [hstep_dst_lt ⟨m, hm⟩ hmk] at hdst_p
      have hlast_p : (step ⟨k - 1, by omega⟩).src.isPlus = true := by
        rw [hstep_src]; exact hall_p (k - 1) (by omega)
      have htwist_p := zeroSlack_preserves_plus (step ⟨k - 1, by omega⟩) (hstep_legal _) (hall_zero _) hlast_p
      rw [hstep_dst_last, RungState.isPlus_swap] at htwist_p
      cases h : σ ⟨0, by omega⟩ <;> simp [h, RungState.isPlus, RungState.isMinus] at hp0 htwist_p
    · have hall_m : ∀ j : ℕ, (hj : j < k) → (σ ⟨j, hj⟩).isMinus = true := by
        intro j
        induction j with
        | zero => intro _; exact hm0
        | succ m ih =>
          intro hmk
          have hm : m < k := by omega
          have hsrc_m : (step ⟨m, hm⟩).src.isMinus = true := by rw [hstep_src]; exact ih hm
          have hdst_m := zeroSlack_preserves_minus (step ⟨m, hm⟩) (hstep_legal _) (hall_zero _) hsrc_m
          rwa [hstep_dst_lt ⟨m, hm⟩ hmk] at hdst_m
      have hlast_m : (step ⟨k - 1, by omega⟩).src.isMinus = true := by
        rw [hstep_src]; exact hall_m (k - 1) (by omega)
      have htwist_m := zeroSlack_preserves_minus (step ⟨k - 1, by omega⟩) (hstep_legal _) (hall_zero _) hlast_m
      rw [hstep_dst_last, RungState.isMinus_swap] at htwist_m
      cases h : σ ⟨0, by omega⟩ <;> simp [h, RungState.isPlus, RungState.isMinus] at hm0 htwist_m
  omega

/-- Constructive $B_3^t B_1^s$ total matching on $M_{2k}$ ($t = \lfloor (k-1)/3 \rfloor$, $s = k - 3t \ge 1$). -/
def mobiusSeedB3B1 {k : ℕ} (hk : 2 ≤ k) : Finset (TotalElem (MobiusLadder k)) :=
  let t := (k - 1) / 3
  let topVerts : Finset (TotalElem (MobiusLadder k)) :=
    (Finset.univ : Finset (Fin t)).image (fun b => Sum.inl ⟨3 * b.val, by have := b.isLt; omega⟩)
  let botVerts : Finset (TotalElem (MobiusLadder k)) :=
    (Finset.univ : Finset (Fin t)).image (fun b => Sum.inl ⟨3 * b.val + 2 + k, by have := b.isLt; omega⟩)
  let topRims : Finset (TotalElem (MobiusLadder k)) :=
    (Finset.univ : Finset (Fin t)).image (fun b => Sum.inr (rimEdge hk ⟨3 * b.val + 1, by have := b.isLt; omega⟩))
  let botRims : Finset (TotalElem (MobiusLadder k)) :=
    (Finset.univ : Finset (Fin t)).image (fun b => Sum.inr (rimEdge hk ⟨3 * b.val + k, by have := b.isLt; omega⟩))
  let spokes : Finset (TotalElem (MobiusLadder k)) :=
    (Finset.univ.filter (fun j : Fin k => 3 * t ≤ j.val)).image (fun j => Sum.inr (spokeEdge hk j))
  topVerts ∪ botVerts ∪ topRims ∪ botRims ∪ spokes

theorem mobiusSeedB3B1_isTotalIndep {k : ℕ} (hk : 2 ≤ k) :
    IsTotalIndep (MobiusLadder k) (mobiusSeedB3B1 hk) := by
  set t := (k - 1) / 3
  have ht3 : 3 * t < k := by omega
  intro x hx y hy hadj
  unfold mobiusSeedB3B1 at hx hy
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hx hy
  -- Helper: adjacent vertices in MobiusLadder k differ by ±1 or k mod 2k
  have hadj_val : ∀ u v : Fin (2 * k), (MobiusLadder k).Adj u v →
      (u.val + 1) % (2 * k) = v.val ∨ (v.val + 1) % (2 * k) = u.val ∨ (u.val + k) % (2 * k) = v.val :=
    fun _ _ h => h.2
  rcases hx with ((((⟨b₁, rfl⟩ | ⟨b₁, rfl⟩) | ⟨b₁, rfl⟩) | ⟨b₁, rfl⟩) | ⟨j₁, hj₁, rfl⟩) <;>
  rcases hy with ((((⟨b₂, rfl⟩ | ⟨b₂, rfl⟩) | ⟨b₂, rfl⟩) | ⟨b₂, rfl⟩) | ⟨j₂, hj₂, rfl⟩)
  · -- topVert vs topVert
    have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hadj_val _ _ hadj with h | h | h <;> dsimp only at h <;> rw [Nat.mod_eq_of_lt (by omega)] at h <;> omega
  · -- topVert vs botVert
    have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hadj_val _ _ hadj with h | h | h <;> dsimp only at h
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · -- topVert vs topRim
    have h1 := b₁.isLt; have h2 := b₂.isLt
    change (⟨3 * b₁.val, _⟩ : Fin (2 * k)) ∈ (rimEdge hk _).1 at hadj
    rw [rimEdge_mem_iff] at hadj; dsimp only at hadj
    rw [Nat.mod_eq_of_lt (by omega)] at hadj; omega
  · -- topVert vs botRim
    have h1 := b₁.isLt; have h2 := b₂.isLt
    change (⟨3 * b₁.val, _⟩ : Fin (2 * k)) ∈ (rimEdge hk _).1 at hadj
    rw [rimEdge_mem_iff] at hadj; dsimp only at hadj
    rw [Nat.mod_eq_of_lt (by omega)] at hadj; omega
  · -- topVert vs spoke
    have h1 := b₁.isLt; have h2 := j₂.isLt
    change (⟨3 * b₁.val, _⟩ : Fin (2 * k)) ∈ (spokeEdge hk _).1 at hadj
    rw [spokeEdge_mem_iff] at hadj; dsimp only at hadj; omega
  · -- botVert vs topVert
    have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hadj_val _ _ hadj with h | h | h <;> dsimp only at h
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [mod_lt_two_mul (by omega)] at h; split_ifs at h <;> omega
  · -- botVert vs botVert
    have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hadj_val _ _ hadj with h | h | h <;> dsimp only at h
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [mod_lt_two_mul (by omega)] at h; split_ifs at h <;> omega
  · -- botVert vs topRim
    have h1 := b₁.isLt; have h2 := b₂.isLt
    change (⟨3 * b₁.val + 2 + k, _⟩ : Fin (2 * k)) ∈ (rimEdge hk _).1 at hadj
    rw [rimEdge_mem_iff] at hadj; dsimp only at hadj
    rw [Nat.mod_eq_of_lt (by omega)] at hadj; omega
  · -- botVert vs botRim
    have h1 := b₁.isLt; have h2 := b₂.isLt
    change (⟨3 * b₁.val + 2 + k, _⟩ : Fin (2 * k)) ∈ (rimEdge hk _).1 at hadj
    rw [rimEdge_mem_iff] at hadj; dsimp only at hadj
    rw [Nat.mod_eq_of_lt (by omega)] at hadj; omega
  · -- botVert vs spoke
    have h1 := b₁.isLt; have h2 := j₂.isLt
    change (⟨3 * b₁.val + 2 + k, _⟩ : Fin (2 * k)) ∈ (spokeEdge hk _).1 at hadj
    rw [spokeEdge_mem_iff] at hadj; dsimp only at hadj; omega
  · -- topRim vs topVert
    have h1 := b₁.isLt; have h2 := b₂.isLt
    change (⟨3 * b₂.val, _⟩ : Fin (2 * k)) ∈ (rimEdge hk _).1 at hadj
    rw [rimEdge_mem_iff] at hadj; dsimp only at hadj
    rw [Nat.mod_eq_of_lt (by omega)] at hadj; omega
  · -- topRim vs botVert
    have h1 := b₁.isLt; have h2 := b₂.isLt
    change (⟨3 * b₂.val + 2 + k, _⟩ : Fin (2 * k)) ∈ (rimEdge hk _).1 at hadj
    rw [rimEdge_mem_iff] at hadj; dsimp only at hadj
    rw [Nat.mod_eq_of_lt (by omega)] at hadj; omega
  · -- topRim vs topRim
    have h1 := b₁.isLt; have h2 := b₂.isLt
    obtain ⟨hne, v, hv1, hv2⟩ := hadj
    rw [rimEdge_mem_iff] at hv1 hv2; dsimp only at hv1 hv2
    rw [Nat.mod_eq_of_lt (by omega)] at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv2
    have hb : b₁ = b₂ := Fin.ext (by omega)
    subst hb; exact hne rfl
  · -- topRim vs botRim
    have h1 := b₁.isLt; have h2 := b₂.isLt
    obtain ⟨_, v, hv1, hv2⟩ := hadj
    rw [rimEdge_mem_iff] at hv1 hv2; dsimp only at hv1 hv2
    rw [Nat.mod_eq_of_lt (by omega)] at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
  · -- topRim vs spoke
    have h1 := b₁.isLt; have h2 := j₂.isLt
    obtain ⟨_, v, hv1, hv2⟩ := hadj
    rw [rimEdge_mem_iff] at hv1; rw [spokeEdge_mem_iff] at hv2; dsimp only at hv1 hv2
    rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega
  · -- botRim vs topVert
    have h1 := b₁.isLt; have h2 := b₂.isLt
    change (⟨3 * b₂.val, _⟩ : Fin (2 * k)) ∈ (rimEdge hk _).1 at hadj
    rw [rimEdge_mem_iff] at hadj; dsimp only at hadj
    rw [Nat.mod_eq_of_lt (by omega)] at hadj; omega
  · -- botRim vs botVert
    have h1 := b₁.isLt; have h2 := b₂.isLt
    change (⟨3 * b₂.val + 2 + k, _⟩ : Fin (2 * k)) ∈ (rimEdge hk _).1 at hadj
    rw [rimEdge_mem_iff] at hadj; dsimp only at hadj
    rw [Nat.mod_eq_of_lt (by omega)] at hadj; omega
  · -- botRim vs topRim
    have h1 := b₁.isLt; have h2 := b₂.isLt
    obtain ⟨_, v, hv1, hv2⟩ := hadj
    rw [rimEdge_mem_iff] at hv1 hv2; dsimp only at hv1 hv2
    rw [Nat.mod_eq_of_lt (by omega)] at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
  · -- botRim vs botRim
    have h1 := b₁.isLt; have h2 := b₂.isLt
    obtain ⟨hne, v, hv1, hv2⟩ := hadj
    rw [rimEdge_mem_iff] at hv1 hv2; dsimp only at hv1 hv2
    rw [Nat.mod_eq_of_lt (by omega)] at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv2
    have hb : b₁ = b₂ := Fin.ext (by omega)
    subst hb; exact hne rfl
  · -- botRim vs spoke
    have h1 := b₁.isLt; have h2 := j₂.isLt
    obtain ⟨_, v, hv1, hv2⟩ := hadj
    rw [rimEdge_mem_iff] at hv1; rw [spokeEdge_mem_iff] at hv2; dsimp only at hv1 hv2
    rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega
  · -- spoke vs topVert
    have h1 := j₁.isLt; have h2 := b₂.isLt
    change (⟨3 * b₂.val, _⟩ : Fin (2 * k)) ∈ (spokeEdge hk _).1 at hadj
    rw [spokeEdge_mem_iff] at hadj; dsimp only at hadj; omega
  · -- spoke vs botVert
    have h1 := j₁.isLt; have h2 := b₂.isLt
    change (⟨3 * b₂.val + 2 + k, _⟩ : Fin (2 * k)) ∈ (spokeEdge hk _).1 at hadj
    rw [spokeEdge_mem_iff] at hadj; dsimp only at hadj; omega
  · -- spoke vs topRim
    have h1 := j₁.isLt; have h2 := b₂.isLt
    obtain ⟨_, v, hv1, hv2⟩ := hadj
    rw [spokeEdge_mem_iff] at hv1; rw [rimEdge_mem_iff] at hv2; dsimp only at hv1 hv2
    rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
  · -- spoke vs botRim
    have h1 := j₁.isLt; have h2 := b₂.isLt
    obtain ⟨_, v, hv1, hv2⟩ := hadj
    rw [spokeEdge_mem_iff] at hv1; rw [rimEdge_mem_iff] at hv2; dsimp only at hv1 hv2
    rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
  · -- spoke vs spoke
    have h1 := j₁.isLt; have h2 := j₂.isLt
    obtain ⟨hne, v, hv1, hv2⟩ := hadj
    rw [spokeEdge_mem_iff] at hv1 hv2
    have hj : j₁ = j₂ := Fin.ext (by omega)
    subst hj; exact hne rfl

theorem mobiusSeedB3B1_profile {k : ℕ} (hk : 2 ≤ k) :
    (indepVerts (MobiusLadder k) (mobiusSeedB3B1 hk)).card = 2 * ((k - 1) / 3) ∧
    ((indepEdges (MobiusLadder k) (mobiusSeedB3B1 hk)).filter (fun e => !isSpokeEdge e)).card =
      2 * ((k - 1) / 3) ∧
    ((indepEdges (MobiusLadder k) (mobiusSeedB3B1 hk)).filter (fun e => isSpokeEdge e)).card =
      k - 3 * ((k - 1) / 3) := by
  set t := (k - 1) / 3
  have ht3 : 3 * t < k := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- Vertices = 2 * t
    have hV : indepVerts (MobiusLadder k) (mobiusSeedB3B1 hk) =
        ((Finset.univ : Finset (Fin t)).image (fun b => (⟨3 * b.val, by have := b.isLt; omega⟩ : Fin (2 * k)))) ∪
        ((Finset.univ : Finset (Fin t)).image (fun b => (⟨3 * b.val + 2 + k, by have := b.isLt; omega⟩ : Fin (2 * k)))) := by
      ext v; simp [indepVerts, mobiusSeedB3B1, Fin.ext_iff]; rfl
    rw [hV, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      · omega
      · intro a b h; have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
      · intro a b h; have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
    · rw [Finset.disjoint_left]
      intro v h1 h2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, h⟩ := Finset.mem_image.mp h2
      have hv := congrArg Fin.val h; dsimp only at hv
      have := a.isLt; have := b.isLt; omega
  · -- Rim edges = 2 * t
    have hR : (indepEdges (MobiusLadder k) (mobiusSeedB3B1 hk)).filter (fun e => !isSpokeEdge e) =
        ((Finset.univ : Finset (Fin t)).image (fun b => rimEdge hk ⟨3 * b.val + 1, by have := b.isLt; omega⟩)) ∪
        ((Finset.univ : Finset (Fin t)).image (fun b => rimEdge hk ⟨3 * b.val + k, by have := b.isLt; omega⟩)) := by
      ext e
      simp only [Finset.mem_filter, indepEdges, Finset.mem_univ, true_and, mobiusSeedB3B1,
        Finset.mem_union, Finset.mem_image, Sum.inr.injEq, reduceCtorEq, false_or, exists_false]
      constructor
      · rintro ⟨(⟨b, rfl⟩ | ⟨b, rfl⟩) | ⟨j, _, rfl⟩, hns⟩
        · exact Or.inl ⟨b, rfl⟩
        · exact Or.inr ⟨b, rfl⟩
        · rw [isSpokeEdge_spokeEdge] at hns; simp at hns
      · rintro (⟨b, rfl⟩ | ⟨b, rfl⟩)
        · exact ⟨Or.inl (Or.inl ⟨b, rfl⟩), by simp [isSpokeEdge_rimEdge]⟩
        · exact ⟨Or.inl (Or.inr ⟨b, rfl⟩), by simp [isSpokeEdge_rimEdge]⟩
    rw [hR, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      · omega
      · intro a b h; have hv := congrArg Fin.val (rimEdge_inj hk h); dsimp only at hv; exact Fin.ext (by omega)
      · intro a b h; have hv := congrArg Fin.val (rimEdge_inj hk h); dsimp only at hv; exact Fin.ext (by omega)
    · rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, h⟩ := Finset.mem_image.mp h2
      have hv := congrArg Fin.val (rimEdge_inj hk h); dsimp only at hv
      have := a.isLt; have := b.isLt; omega
  · -- Spoke edges = k - 3 * t
    have hS : (indepEdges (MobiusLadder k) (mobiusSeedB3B1 hk)).filter (fun e => isSpokeEdge e) =
        (Finset.univ.filter (fun j : Fin k => 3 * t ≤ j.val)).image (spokeEdge hk) := by
      ext e
      simp only [Finset.mem_filter, indepEdges, Finset.mem_univ, true_and, mobiusSeedB3B1,
        Finset.mem_union, Finset.mem_image, Sum.inr.injEq, reduceCtorEq, false_or, exists_false]
      constructor
      · rintro ⟨(⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨j, hj, rfl⟩, hsp⟩
        · rw [isSpokeEdge_rimEdge] at hsp; exact Bool.noConfusion hsp
        · rw [isSpokeEdge_rimEdge] at hsp; exact Bool.noConfusion hsp
        · exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Or.inr ⟨j, hj, rfl⟩, isSpokeEdge_spokeEdge hk j⟩
    rw [hS, Finset.card_image_of_injective _ (spokeEdge_inj hk)]
    have hcard_flt : (Finset.univ.filter (fun j : Fin k => 3 * t ≤ j.val)).card = k - 3 * t := by
      have himg : Finset.univ.filter (fun j : Fin k => 3 * t ≤ j.val) =
          (Finset.univ : Finset (Fin (k - 3 * t))).image (fun r => (⟨3 * t + r.val, by have := r.isLt; omega⟩ : Fin k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.val - 3 * t, by have := j.isLt; omega⟩, Fin.ext (by dsimp only; omega)⟩
        · rintro ⟨r, rfl⟩; dsimp only; omega
      rw [himg, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro a b h; have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
    exact hcard_flt

theorem card_mobiusSeedB3B1 {k : ℕ} (hk : 2 ≤ k) :
    (mobiusSeedB3B1 hk).card = (4 * k - 1) / 3 := by
  have ⟨hV, hR, hS⟩ := mobiusSeedB3B1_profile hk
  have hE : (indepEdges (MobiusLadder k) (mobiusSeedB3B1 hk)).card =
      ((indepEdges (MobiusLadder k) (mobiusSeedB3B1 hk)).filter (fun e => isSpokeEdge e)).card +
      ((indepEdges (MobiusLadder k) (mobiusSeedB3B1 hk)).filter (fun e => !isSpokeEdge e)).card := by
    have := Finset.card_filter_add_card_filter_not
      (s := indepEdges (MobiusLadder k) (mobiusSeedB3B1 hk)) (p := fun e => isSpokeEdge e = true)
    have heq : (indepEdges (MobiusLadder k) (mobiusSeedB3B1 hk)).filter (fun e => ¬ isSpokeEdge e = true) =
        (indepEdges (MobiusLadder k) (mobiusSeedB3B1 hk)).filter (fun e => !isSpokeEdge e) := by
      ext e; simp
    rw [heq] at this
    exact this.symm
  rw [card_eq_indepVerts_add_indepEdges, hE, hV, hR, hS]
  omega

/-- **Theorem 1.3(a)**: For **every** integer $k \ge 2$, $\alpha(T(M_{2k})) = \lfloor (4k - 1)/3 \rfloor$. -/
theorem mobius_total_indep_eq {k : ℕ} (hk : 2 ≤ k) :
    alphaTotal (MobiusLadder k) = (4 * k - 1) / 3 :=
  le_antisymm (mobius_total_indep_upper hk)
    (card_mobiusSeedB3B1 hk ▸ card_le_alphaTotal _ (mobiusSeedB3B1_isTotalIndep hk))

/-! ## Section 4: Theorem 1.3(b) — Five-Exception Möbius Frobenius Law -/

/-- The five sporadic half-orders $\{2, 3, 5, 6, 9\}$ where $\chi_f''(M_{2k}) > 4$. -/
def mobiusSporadicSet : Finset ℕ := {2, 3, 5, 6, 9}

/-- Sylvester Frobenius characterization of $\langle 3, 4 \rangle + 4$: for $k \ge 2$,
$k = 4a + 3b$ ($a \ge 1, b \ge 0$) iff $k \notin \{2, 3, 5, 6, 9\}$. -/
theorem frobenius_3_4_dichotomy {k : ℕ} (hk : 2 ≤ k) :
    (∃ a b : ℕ, 1 ≤ a ∧ k = 4 * a + 3 * b) ↔ k ∉ mobiusSporadicSet := by
  unfold mobiusSporadicSet
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨a, b, ha, rfl⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨h2, h3, h5, h6, h9⟩
    set t := (k - 1) / 3
    set s := k - 3 * t
    have hs_ge : 1 ≤ s := by omega
    have hs_le : s ≤ t := by omega
    exact ⟨s, t - s, hs_ge, by omega⟩

/-- Exact rational arithmetic dichotomy: for $k \ge 2$,
$\frac{5k}{\lfloor (4k - 1)/3 \rfloor} > 4 \iff k \in \{2, 3, 5, 6, 9\}$. -/
theorem mobius_ratio_gt_four_iff {k : ℕ} (hk : 2 ≤ k) :
    ((5 * k : ℚ) / (((4 * k - 1) / 3 : ℕ) : ℚ) > 4) ↔ k ∈ mobiusSporadicSet := by
  have hden_pos : (0 : ℚ) < (((4 * k - 1) / 3 : ℕ) : ℚ) := by
    have : 0 < (4 * k - 1) / 3 := by omega
    exact_mod_cast this
  rw [gt_iff_lt, lt_div_iff₀ hden_pos]
  have hnat : (4 : ℚ) * (((4 * k - 1) / 3 : ℕ) : ℚ) < (5 * k : ℚ) ↔
      4 * ((4 * k - 1) / 3) < 5 * k := by
    exact_mod_cast Iff.rfl
  rw [hnat]
  unfold mobiusSporadicSet
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have hlt10 : k < 10 := by omega
    interval_cases k <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> omega

/-- All-spoke total matching $I_{\mathrm{sp}} = \emptyset \sqcup E_{\mathrm{sp}}$ on $M_{2k}$. -/
def mobiusAllSpokes {k : ℕ} (hk : 2 ≤ k) : Finset (TotalElem (MobiusLadder k)) :=
  Finset.univ.image (fun j : Fin k => Sum.inr (spokeEdge hk j))

theorem mobiusAllSpokes_isTotalIndep {k : ℕ} (hk : 2 ≤ k) :
    IsTotalIndep (MobiusLadder k) (mobiusAllSpokes hk) := by
  intro x hx y hy hadj
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  unfold spokeEdge at hv1 hv2; dsimp only at hv1 hv2
  rw [Sym2.mem_iff] at hv1 hv2
  have ha := a.isLt; have hb := b.isLt
  rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;>
    (have hv := congrArg Fin.val h; dsimp only at hv;
     first | omega | (have hab : a = b := Fin.ext (by omega); subst hab; exact hne rfl))

theorem mobiusAllSpokes_profile {k : ℕ} (hk : 2 ≤ k) :
    (indepVerts (MobiusLadder k) (mobiusAllSpokes hk)).card = 0 ∧
    ((indepEdges (MobiusLadder k) (mobiusAllSpokes hk)).filter (fun e => !isSpokeEdge e)).card = 0 ∧
    ((indepEdges (MobiusLadder k) (mobiusAllSpokes hk)).filter (fun e => isSpokeEdge e)).card = k := by
  have hsp_inj : Function.Injective (spokeEdge hk) := by
    intro a b h
    have hv := congrArg Subtype.val h; unfold spokeEdge at hv; dsimp only at hv
    rw [Sym2.eq_iff] at hv; have ha := a.isLt; have hb := b.isLt
    rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (have h1v := congrArg Fin.val h1; dsimp only at h1v; apply Fin.ext; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv; simp [indepVerts, mobiusAllSpokes] at hv
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    simp only [Finset.mem_filter, indepEdges, Finset.mem_univ, true_and, mobiusAllSpokes,
      Finset.mem_image, Sum.inr.injEq] at he
    obtain ⟨⟨j, rfl⟩, hns⟩ := he
    rw [isSpokeEdge_spokeEdge] at hns; simp at hns
  · have hset : (indepEdges (MobiusLadder k) (mobiusAllSpokes hk)).filter (fun e => isSpokeEdge e) =
        Finset.univ.image (spokeEdge hk) := by
      ext e
      simp only [Finset.mem_filter, indepEdges, Finset.mem_univ, true_and, mobiusAllSpokes,
        Finset.mem_image, Sum.inr.injEq]
      constructor
      · rintro ⟨⟨j, rfl⟩, _⟩; exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨⟨j, rfl⟩, isSpokeEdge_spokeEdge hk j⟩
    rw [hset, Finset.card_image_of_injective _ hsp_inj, Finset.card_univ, Fintype.card_fin]

/-- For every non-sporadic $k \in \{4, 7, 8\} \cup [10, \infty)$, exact $\chi_f''(M_{2k}) = 4$. -/
theorem mobius_chi_f_eq_four {k : ℕ} (hk : 2 ≤ k) (hns : k ∉ mobiusSporadicSet) :
    (∃ P : FractionalTotalColoring (MobiusLadder k), P.totalWeight = 4) ∧
    (∀ P : FractionalTotalColoring (MobiusLadder k), (4 : ℚ) ≤ P.totalWeight) := by
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, fun P => by
    have h := regular_fractional_ge (MobiusLadder k) (mobiusLadder_isRegularOfDegree hk) P
    norm_num at h; exact h⟩
  set t := (k - 1) / 3
  set s := k - 3 * t
  have hts : 1 ≤ t ∧ 1 ≤ s ∧ s ≤ t := by
    unfold mobiusSporadicSet at hns
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hns
    omega
  have htpos : (0 : ℚ) < (t : ℚ) := by have := hts.1; positivity
  have htne : (t : ℚ) ≠ 0 := ne_of_gt htpos
  have hk_eq : (k : ℚ) = 3 * (t : ℚ) + (s : ℚ) := by
    have : k = 3 * t + s := by omega
    exact_mod_cast this
  let sets : Fin 2 → Finset (TotalElem (MobiusLadder k)) :=
    fun i => if i.val = 0 then mobiusSeedB3B1 hk else mobiusAllSpokes hk
  let W : Fin 2 → ℚ :=
    fun i => if i.val = 0 then (k : ℚ) / (t : ℚ) else ((t - s : ℕ) : ℚ) / (t : ℚ)
  have ⟨hV0, hR0, hS0⟩ := mobiusSeedB3B1_profile hk
  change (indepVerts (MobiusLadder k) (mobiusSeedB3B1 hk)).card = 2 * t at hV0
  change ((indepEdges (MobiusLadder k) (mobiusSeedB3B1 hk)).filter (fun e => !isSpokeEdge e)).card = 2 * t at hR0
  change ((indepEdges (MobiusLadder k) (mobiusSeedB3B1 hk)).filter (fun e => isSpokeEdge e)).card = s at hS0
  have ⟨hV1, hR1, hS1⟩ := mobiusAllSpokes_profile hk
  obtain ⟨P, hP⟩ := mobius_orbit_cover hk sets W
    (fun i => by fin_cases i <;> dsimp [W] <;> positivity)
    (fun i => by fin_cases i <;> dsimp [sets] <;> [exact mobiusSeedB3B1_isTotalIndep hk; exact mobiusAllSpokes_isTotalIndep hk])
    (by
      rw [Fin.sum_univ_two]; dsimp [sets, W]
      rw [hV0, hV1]; push_cast; exact le_of_eq (by field_simp; ring))
    (by
      rw [Fin.sum_univ_two]; dsimp [sets, W]
      rw [hR0, hR1]; push_cast; exact le_of_eq (by field_simp; ring))
    (by
      rw [Fin.sum_univ_two]; dsimp [sets, W]
      rw [hS0, hS1]
      have hts_cast : ((t - s : ℕ) : ℚ) = (t : ℚ) - (s : ℚ) := by
        rw [Nat.cast_sub hts.2.2]
      rw [hts_cast]; exact le_of_eq (by field_simp; ring))
  refine ⟨P, ?_⟩
  rw [hP, Fin.sum_univ_two]
  dsimp [W]
  have hts_cast : ((t - s : ℕ) : ℚ) = (t : ℚ) - (s : ℚ) := Nat.cast_sub hts.2.2
  rw [hts_cast, hk_eq]
  field_simp
  ring

/-- Helper to build a concrete seed on `MobiusLadder k` from explicit vertex and edge lists. -/
def mobiusConcreteSeed {k : ℕ} (hk : 2 ≤ k) (vs : List (Fin (2 * k)))
    (rims : List (Fin (2 * k))) (spokes : List (Fin k)) : Finset (TotalElem (MobiusLadder k)) :=
  (vs.map Sum.inl ++ rims.map (fun i => Sum.inr (rimEdge hk i)) ++
   spokes.map (fun j => Sum.inr (spokeEdge hk j))).toFinset

/-- Fast list-level boolean checker for concrete seeds on $M_{2k}$ ($k \ge 2$). -/
private def checkMobiusSeed {k : ℕ} (hk : 2 ≤ k)
    (vs rims : List (Fin (2 * k))) (spokes : List (Fin k)) : Bool :=
  let rimEnd (i : Fin (2 * k)) : Fin (2 * k) × Fin (2 * k) :=
    (i, ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)
  let spEnd (j : Fin k) : Fin (2 * k) × Fin (2 * k) :=
    (⟨j.val, by have := j.isLt; omega⟩, ⟨j.val + k, by have := j.isLt; omega⟩)
  let vertAdj (x y : Fin (2 * k)) : Bool :=
    (x != y) &&
    (((x.val + 1) % (2 * k) == y.val) || ((y.val + 1) % (2 * k) == x.val) ||
     ((x.val + k) % (2 * k) == y.val))
  (vs.dedup == vs) && (rims.dedup == rims) && (spokes.dedup == spokes) &&
  (vs.all fun u => vs.all fun v => !vertAdj u v) &&
  (vs.all fun u => rims.all fun i => let p := rimEnd i; u != p.1 && u != p.2) &&
  (vs.all fun u => spokes.all fun j => let p := spEnd j; u != p.1 && u != p.2) &&
  (rims.all fun i₁ => rims.all fun i₂ =>
    if i₁ == i₂ then true else
    let p := rimEnd i₁; let q := rimEnd i₂
    p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2) &&
  (rims.all fun i => spokes.all fun j =>
    let p := rimEnd i; let q := spEnd j
    p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2)

private theorem checkMobiusSeed_sound {k : ℕ} (hk : 2 ≤ k)
    {vs rims : List (Fin (2 * k))} {spokes : List (Fin k)}
    (hchk : checkMobiusSeed hk vs rims spokes = true) :
    IsTotalIndep (MobiusLadder k) (mobiusConcreteSeed hk vs rims spokes) ∧
    (indepVerts (MobiusLadder k) (mobiusConcreteSeed hk vs rims spokes)).card = vs.length ∧
    ((indepEdges (MobiusLadder k) (mobiusConcreteSeed hk vs rims spokes)).filter (fun e => !isSpokeEdge e)).card = rims.length ∧
    ((indepEdges (MobiusLadder k) (mobiusConcreteSeed hk vs rims spokes)).filter (fun e => isSpokeEdge e)).card = spokes.length := by
  unfold checkMobiusSeed at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    bne_iff_ne, ite_eq_left_iff] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hndV, hndR⟩, hndS⟩, hVV⟩, hVR⟩, hVS⟩, hRR⟩, hRS⟩
  have hnodV : vs.Nodup := List.dedup_eq_self.mp hndV
  have hnodR : rims.Nodup := List.dedup_eq_self.mp hndR
  have hnodS : spokes.Nodup := List.dedup_eq_self.mp hndS
  have hrim_inj := rimEdge_inj hk
  have hsp_inj := spokeEdge_inj hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- IsTotalIndep
    intro x hx y hy hadj
    unfold mobiusConcreteSeed at hx hy
    simp only [List.mem_toFinset, List.mem_append, List.mem_map] at hx hy
    rcases hx with (⟨u, hu, rfl⟩ | ⟨i₁, hi₁, rfl⟩) | ⟨j₁, hj₁, rfl⟩ <;>
    rcases hy with (⟨v, hv, rfl⟩ | ⟨i₂, hi₂, rfl⟩) | ⟨j₂, hj₂, rfl⟩
    · have h0 := hVV u hu v hv
      rcases hadj with ⟨hne, h1 | h2 | h3⟩
      · simp [hne, h1] at h0
      · simp [hne, h2] at h0
      · simp [hne, h3] at h0
    · have ⟨h1, h2⟩ := hVR u hu i₂ hi₂
      unfold rimEdge at hadj; dsimp only [TotalGraph, totalAdj] at hadj
      rcases Sym2.mem_iff.mp hadj with h | h <;> [exact h1 h; exact h2 h]
    · have ⟨h1, h2⟩ := hVS u hu j₂ hj₂
      unfold spokeEdge at hadj; dsimp only [TotalGraph, totalAdj] at hadj
      rcases Sym2.mem_iff.mp hadj with h | h <;> [exact h1 h; exact h2 h]
    · have ⟨h1, h2⟩ := hVR v hv i₁ hi₁
      unfold rimEdge at hadj; dsimp only [TotalGraph, totalAdj] at hadj
      rcases Sym2.mem_iff.mp hadj with h | h <;> [exact h1 h; exact h2 h]
    · obtain ⟨hne, w, hw1, hw2⟩ := hadj
      have hne_i : i₁ ≠ i₂ := fun h => hne (by rw [h])
      have ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hRR i₁ hi₁ i₂ hi₂ hne_i
      unfold rimEdge at hw1 hw2; dsimp only at hw1 hw2
      rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
      · exact h4 h
    · obtain ⟨_, w, hw1, hw2⟩ := hadj
      have ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hRS i₁ hi₁ j₂ hj₂
      unfold rimEdge at hw1; unfold spokeEdge at hw2; dsimp only at hw1 hw2
      rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
      · exact h4 h
    · have ⟨h1, h2⟩ := hVS v hv j₁ hj₁
      unfold spokeEdge at hadj; dsimp only [TotalGraph, totalAdj] at hadj
      rcases Sym2.mem_iff.mp hadj with h | h <;> [exact h1 h; exact h2 h]
    · obtain ⟨_, w, hw1, hw2⟩ := hadj
      have ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hRS i₂ hi₂ j₁ hj₁
      unfold spokeEdge at hw1; unfold rimEdge at hw2; dsimp only at hw1 hw2
      rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with h | h
      · exact h1 h.symm
      · exact h3 h.symm
      · exact h2 h.symm
      · exact h4 h.symm
    · obtain ⟨hne, w, hw1, hw2⟩ := hadj
      unfold spokeEdge at hw1 hw2; dsimp only at hw1 hw2
      have h1lt := j₁.isLt; have h2lt := j₂.isLt
      rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with h | h <;>
        (have hv := congrArg Fin.val h; dsimp only at hv;
         first | omega | (have hj : j₁ = j₂ := Fin.ext (by omega); subst hj; exact hne rfl))
  · -- Vertices card = vs.length
    have hV : indepVerts (MobiusLadder k) (mobiusConcreteSeed hk vs rims spokes) = vs.toFinset := by
      ext v; simp [indepVerts, mobiusConcreteSeed]
    rw [hV, List.toFinset_card_of_nodup hnodV]
  · -- Rim edges card = rims.length
    have hR : (indepEdges (MobiusLadder k) (mobiusConcreteSeed hk vs rims spokes)).filter (fun e => !isSpokeEdge e) =
        (rims.map (rimEdge hk)).toFinset := by
      ext e
      simp only [Finset.mem_filter, indepEdges, Finset.mem_univ, true_and, mobiusConcreteSeed,
        List.mem_toFinset, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
        and_false, exists_false, false_or]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩ | ⟨j, _, rfl⟩, hns⟩
        · exact ⟨i, hi, rfl⟩
        · rw [isSpokeEdge_spokeEdge] at hns; simp at hns
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Or.inl ⟨i, hi, rfl⟩, by simp [isSpokeEdge_rimEdge]⟩
    rw [hR, List.toFinset_card_of_nodup (hnodR.map hrim_inj), List.length_map]
  · -- Spoke edges card = spokes.length
    have hS : (indepEdges (MobiusLadder k) (mobiusConcreteSeed hk vs rims spokes)).filter (fun e => isSpokeEdge e) =
        (spokes.map (spokeEdge hk)).toFinset := by
      ext e
      simp only [Finset.mem_filter, indepEdges, Finset.mem_univ, true_and, mobiusConcreteSeed,
        List.mem_toFinset, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
        and_false, exists_false, false_or]
      constructor
      · rintro ⟨⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩, hsp⟩
        · rw [isSpokeEdge_rimEdge] at hsp; exact Bool.noConfusion hsp
        · exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Or.inr ⟨j, hj, rfl⟩, isSpokeEdge_spokeEdge hk j⟩
    rw [hS, List.toFinset_card_of_nodup (hnodS.map hsp_inj), List.length_map]

/-- Universal sporadic lower bound: $\frac{5k}{\lfloor (4k-1)/3 \rfloor} \le \chi_f''(M_{2k})$ for all $k \ge 2$. -/
theorem mobius_fractional_ge_ratio {k : ℕ} (hk : 2 ≤ k) (P : FractionalTotalColoring (MobiusLadder k)) :
    ((5 * k : ℚ) / (((4 * k - 1) / 3 : ℕ) : ℚ)) ≤ P.totalWeight := by
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  have h := fractional_ge_card_div_alpha (MobiusLadder k) P
  rw [Fintype.card_fin, card_edges_mobiusLadder hk, mobius_total_indep_eq hk] at h
  have hnum : ((2 * k : ℕ) : ℚ) + ((3 * k : ℕ) : ℚ) = 5 * (k : ℚ) := by push_cast; ring
  rwa [hnum] at h

/-- Sporadic case $k = 2$ ($M_4 \cong K_4$): exact $\chi_f''(M_4) = 5$. -/
theorem mobius_chi_f_k2 :
    (∃ P : FractionalTotalColoring (MobiusLadder 2), P.totalWeight = 5) ∧
    (∀ P : FractionalTotalColoring (MobiusLadder 2), (5 : ℚ) ≤ P.totalWeight) := by
  refine ⟨?_, fun P => by
    have h := mobius_fractional_ge_ratio (k := 2) (by omega) P
    norm_num at h; exact h⟩
  let s0 := mobiusConcreteSeed (k := 2) (by omega) [] [] [0, 1]
  let s1 := mobiusConcreteSeed (k := 2) (by omega) [1] [2] []
  let sets : Fin 2 → Finset (TotalElem (MobiusLadder 2)) := ![s0, s1]
  let W : Fin 2 → ℚ := ![1, 4]
  have ⟨hs0, hv0, hr0, hsp0⟩ := checkMobiusSeed_sound (k := 2) (by omega) (vs := []) (rims := []) (spokes := [0, 1]) (by decide)
  have ⟨hs1, hv1, hr1, hsp1⟩ := checkMobiusSeed_sound (k := 2) (by omega) (vs := [1]) (rims := [2]) (spokes := []) (by decide)
  obtain ⟨P, hP⟩ := mobius_orbit_cover (k := 2) (by omega) sets W
    (fun i => by fin_cases i <;> norm_num [W])
    (fun i => by fin_cases i <;> [exact hs0; exact hs1])
    (by rw [Fin.sum_univ_two]; dsimp [sets, W, s0, s1]; rw [hv0, hv1]; norm_num)
    (by rw [Fin.sum_univ_two]; dsimp [sets, W, s0, s1]; rw [hr0, hr1]; norm_num)
    (by rw [Fin.sum_univ_two]; dsimp [sets, W, s0, s1]; rw [hsp0, hsp1]; norm_num)
  exact ⟨P, by rw [hP, Fin.sum_univ_two]; norm_num [W]⟩

/-- Sporadic case $k = 3$ ($M_6 \cong K_{3,3}$): exact $\chi_f''(M_6) = 5$. -/
theorem mobius_chi_f_k3 :
    (∃ P : FractionalTotalColoring (MobiusLadder 3), P.totalWeight = 5) ∧
    (∀ P : FractionalTotalColoring (MobiusLadder 3), (5 : ℚ) ≤ P.totalWeight) := by
  refine ⟨?_, fun P => by
    have h := mobius_fractional_ge_ratio (k := 3) (by omega) P
    norm_num at h; exact h⟩
  let s0 := mobiusConcreteSeed (k := 3) (by omega) [] [] [0, 1, 2]
  let s1 := mobiusConcreteSeed (k := 3) (by omega) [] [0, 3] [2]
  let s2 := mobiusConcreteSeed (k := 3) (by omega) [2, 4] [0] []
  let sets : Fin 3 → Finset (TotalElem (MobiusLadder 3)) := ![s0, s1, s2]
  let W : Fin 3 → ℚ := ![1 / 2, 3 / 2, 3]
  have ⟨hs0, hv0, hr0, hsp0⟩ := checkMobiusSeed_sound (k := 3) (by omega) (vs := []) (rims := []) (spokes := [0, 1, 2]) (by decide)
  have ⟨hs1, hv1, hr1, hsp1⟩ := checkMobiusSeed_sound (k := 3) (by omega) (vs := []) (rims := [0, 3]) (spokes := [2]) (by decide)
  have ⟨hs2, hv2, hr2, hsp2⟩ := checkMobiusSeed_sound (k := 3) (by omega) (vs := [2, 4]) (rims := [0]) (spokes := []) (by decide)
  obtain ⟨P, hP⟩ := mobius_orbit_cover (k := 3) (by omega) sets W
    (fun i => by fin_cases i <;> norm_num [W])
    (fun i => by fin_cases i <;> [exact hs0; exact hs1; exact hs2])
    (by rw [Fin.sum_univ_three]; dsimp [sets, W, s0, s1, s2]; rw [hv0, hv1, hv2]; norm_num)
    (by rw [Fin.sum_univ_three]; dsimp [sets, W, s0, s1, s2]; rw [hr0, hr1, hr2]; norm_num)
    (by rw [Fin.sum_univ_three]; dsimp [sets, W, s0, s1, s2]; rw [hsp0, hsp1, hsp2]; norm_num)
  exact ⟨P, by rw [hP, Fin.sum_univ_three]; norm_num [W]⟩

/-- Sporadic case $k = 5$ ($M_{10}$): exact $\chi_f''(M_{10}) = 25/6$. -/
theorem mobius_chi_f_k5 :
    (∃ P : FractionalTotalColoring (MobiusLadder 5), P.totalWeight = 25 / 6) ∧
    (∀ P : FractionalTotalColoring (MobiusLadder 5), (25 / 6 : ℚ) ≤ P.totalWeight) := by
  refine ⟨?_, fun P => by
    have h := mobius_fractional_ge_ratio (k := 5) (by omega) P
    norm_num at h; exact h⟩
  let s0 := mobiusConcreteSeed (k := 5) (by omega) [3, 6] [1, 7] [0, 4]
  let s1 := mobiusConcreteSeed (k := 5) (by omega) [1, 4, 7] [2, 5, 8] []
  let sets : Fin 2 → Finset (TotalElem (MobiusLadder 5)) := ![s0, s1]
  let W : Fin 2 → ℚ := ![5 / 2, 5 / 3]
  have ⟨hs0, hv0, hr0, hsp0⟩ := checkMobiusSeed_sound (k := 5) (by omega) (vs := [3, 6]) (rims := [1, 7]) (spokes := [0, 4]) (by decide)
  have ⟨hs1, hv1, hr1, hsp1⟩ := checkMobiusSeed_sound (k := 5) (by omega) (vs := [1, 4, 7]) (rims := [2, 5, 8]) (spokes := []) (by decide)
  obtain ⟨P, hP⟩ := mobius_orbit_cover (k := 5) (by omega) sets W
    (fun i => by fin_cases i <;> norm_num [W])
    (fun i => by fin_cases i <;> [exact hs0; exact hs1])
    (by rw [Fin.sum_univ_two]; dsimp [sets, W, s0, s1]; rw [hv0, hv1]; norm_num)
    (by rw [Fin.sum_univ_two]; dsimp [sets, W, s0, s1]; rw [hr0, hr1]; norm_num)
    (by rw [Fin.sum_univ_two]; dsimp [sets, W, s0, s1]; rw [hsp0, hsp1]; norm_num)
  exact ⟨P, by rw [hP, Fin.sum_univ_two]; norm_num [W]⟩

/-- Sporadic case $k = 6$ ($M_{12}$): exact $\chi_f''(M_{12}) = 30/7$. -/
theorem mobius_chi_f_k6 :
    (∃ P : FractionalTotalColoring (MobiusLadder 6), P.totalWeight = 30 / 7) ∧
    (∀ P : FractionalTotalColoring (MobiusLadder 6), (30 / 7 : ℚ) ≤ P.totalWeight) := by
  refine ⟨?_, fun P => by
    have h := mobius_fractional_ge_ratio (k := 6) (by omega) P
    norm_num at h; exact h⟩
  let s0 := mobiusConcreteSeed (k := 6) (by omega) [3, 7] [1, 8] [0, 4, 5]
  let s1 := mobiusConcreteSeed (k := 6) (by omega) [1, 4, 8] [2, 6, 9] [5]
  let sets : Fin 2 → Finset (TotalElem (MobiusLadder 6)) := ![s0, s1]
  let W : Fin 2 → ℚ := ![6 / 7, 24 / 7]
  have ⟨hs0, hv0, hr0, hsp0⟩ := checkMobiusSeed_sound (k := 6) (by omega) (vs := [3, 7]) (rims := [1, 8]) (spokes := [0, 4, 5]) (by decide)
  have ⟨hs1, hv1, hr1, hsp1⟩ := checkMobiusSeed_sound (k := 6) (by omega) (vs := [1, 4, 8]) (rims := [2, 6, 9]) (spokes := [5]) (by decide)
  obtain ⟨P, hP⟩ := mobius_orbit_cover (k := 6) (by omega) sets W
    (fun i => by fin_cases i <;> norm_num [W])
    (fun i => by fin_cases i <;> [exact hs0; exact hs1])
    (by rw [Fin.sum_univ_two]; dsimp [sets, W, s0, s1]; rw [hv0, hv1]; norm_num)
    (by rw [Fin.sum_univ_two]; dsimp [sets, W, s0, s1]; rw [hr0, hr1]; norm_num)
    (by rw [Fin.sum_univ_two]; dsimp [sets, W, s0, s1]; rw [hsp0, hsp1]; norm_num)
  exact ⟨P, by rw [hP, Fin.sum_univ_two]; norm_num [W]⟩

/-- Sporadic case $k = 9$ ($M_{18}$): exact $\chi_f''(M_{18}) = 45/11$. -/
theorem mobius_chi_f_k9 :
    (∃ P : FractionalTotalColoring (MobiusLadder 9), P.totalWeight = 45 / 11) ∧
    (∀ P : FractionalTotalColoring (MobiusLadder 9), (45 / 11 : ℚ) ≤ P.totalWeight) := by
  refine ⟨?_, fun P => by
    have h := mobius_fractional_ge_ratio (k := 9) (by omega) P
    norm_num at h; exact h⟩
  let s0 := mobiusConcreteSeed (k := 9) (by omega) [3, 6, 10, 13] [1, 4, 11, 14] [0, 7, 8]
  let s1 := mobiusConcreteSeed (k := 9) (by omega) [1, 4, 7, 11, 14] [2, 5, 9, 12, 15] [8]
  let sets : Fin 2 → Finset (TotalElem (MobiusLadder 9)) := ![s0, s1]
  let W : Fin 2 → ℚ := ![27 / 11, 18 / 11]
  have ⟨hs0, hv0, hr0, hsp0⟩ := checkMobiusSeed_sound (k := 9) (by omega)
    (vs := [3, 6, 10, 13]) (rims := [1, 4, 11, 14]) (spokes := [0, 7, 8]) (by decide)
  have ⟨hs1, hv1, hr1, hsp1⟩ := checkMobiusSeed_sound (k := 9) (by omega)
    (vs := [1, 4, 7, 11, 14]) (rims := [2, 5, 9, 12, 15]) (spokes := [8]) (by decide)
  obtain ⟨P, hP⟩ := mobius_orbit_cover (k := 9) (by omega) sets W
    (fun i => by fin_cases i <;> norm_num [W])
    (fun i => by fin_cases i <;> [exact hs0; exact hs1])
    (by rw [Fin.sum_univ_two]; dsimp [sets, W, s0, s1]; rw [hv0, hv1]; norm_num)
    (by rw [Fin.sum_univ_two]; dsimp [sets, W, s0, s1]; rw [hr0, hr1]; norm_num)
    (by rw [Fin.sum_univ_two]; dsimp [sets, W, s0, s1]; rw [hsp0, hsp1]; norm_num)
  exact ⟨P, by rw [hP, Fin.sum_univ_two]; norm_num [W]⟩

/-- Closed-form exact fractional total chromatic number of $M_{2k}$ ($k \ge 2$). -/
def mobiusChiF (k : ℕ) : ℚ :=
  if k = 2 ∨ k = 3 then 5
  else if k = 5 then 25 / 6
  else if k = 6 then 30 / 7
  else if k = 9 then 45 / 11
  else 4

/-- **Theorem 1.3(b) — Five-Exception Möbius Frobenius Law**: For every $k \ge 2$,
$\chi_f''(M_{2k}) = \mathrm{mobiusChiF}(k)$, and $\chi_f''(M_{2k}) > 4 \iff k \in \{2, 3, 5, 6, 9\}$. -/
theorem mobius_frobenius_five_exceptions {k : ℕ} (hk : 2 ≤ k) :
    ((∃ P : FractionalTotalColoring (MobiusLadder k), P.totalWeight = mobiusChiF k) ∧
     (∀ P : FractionalTotalColoring (MobiusLadder k), mobiusChiF k ≤ P.totalWeight)) ∧
    (4 < mobiusChiF k ↔ k ∈ mobiusSporadicSet) := by
  constructor
  · by_cases h2 : k = 2
    · subst h2; simpa [mobiusChiF] using mobius_chi_f_k2
    · by_cases h3 : k = 3
      · subst h3; simpa [mobiusChiF] using mobius_chi_f_k3
      · by_cases h5 : k = 5
        · subst h5; simpa [mobiusChiF] using mobius_chi_f_k5
        · by_cases h6 : k = 6
          · subst h6; simpa [mobiusChiF] using mobius_chi_f_k6
          · by_cases h9 : k = 9
            · subst h9; simpa [mobiusChiF] using mobius_chi_f_k9
            · have hns : k ∉ mobiusSporadicSet := by
                simp [mobiusSporadicSet, h2, h3, h5, h6, h9]
              have hval : mobiusChiF k = 4 := by simp [mobiusChiF, h2, h3, h5, h6, h9]
              rw [hval]
              exact mobius_chi_f_eq_four hk hns
  · unfold mobiusChiF mobiusSporadicSet
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> norm_num <;> omega

/-! ## Section 5: Unconditional Type-2 Classification $\chi''(M_{2k}) = 5$ for Every $k \ge 2$ -/

/-- Valid 4-total-coloring boundary state `(u, v, eu, ev)` between consecutive rungs of $M_{2k}$,
satisfying `u ≠ v`, `eu ≠ u`, `ev ≠ v`. -/
def FourStepRel (u v eu ev u' v' eu' ev' : Fin 4) : Prop :=
  u ≠ v ∧ eu ≠ u ∧ ev ≠ v ∧
  u' ≠ v' ∧ eu' ≠ u' ∧ ev' ≠ v' ∧
  u' ≠ u ∧ u' ≠ eu ∧ v' ≠ v ∧ v' ≠ ev ∧
  ∃ c : Fin 4, c ≠ u' ∧ c ≠ v' ∧ c ≠ eu ∧ c ≠ ev ∧
    eu' ≠ eu ∧ eu' ≠ u' ∧ eu' ≠ c ∧
    ev' ≠ ev ∧ ev' ≠ v' ∧ ev' ≠ c

/-- 5-class chiral classification of 4-total-coloring boundary states `(u, v, eu, ev)`:
- `0`: `eu = v ∧ ev ≠ u` (positive chiral trap `L`)
- `1`: `eu ≠ v ∧ ev = u` (negative chiral trap `R`, swapped with `L` by Möbius twist)
- `2`: `eu = v ∧ ev = u` (dead end `T` — zero outgoing transitions!)
- `3`: `eu ≠ v ∧ ev ≠ u ∧ eu = ev` (transient `B` — forces transition into dead end `T`!)
- `4`: `eu ≠ v ∧ ev ≠ u ∧ eu ≠ ev` (transient `A` — transitions only into `{B, L, R}`) -/
def fourStateClass (u v eu ev : Fin 4) : Fin 5 :=
  if eu = v ∧ ev ≠ u then ⟨0, by omega⟩
  else if eu ≠ v ∧ ev = u then ⟨1, by omega⟩
  else if eu = v ∧ ev = u then ⟨2, by omega⟩
  else if eu = ev then ⟨3, by omega⟩
  else ⟨4, by omega⟩

private def allFin4 : List (Fin 4) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩]

private theorem mem_allFin4 (x : Fin 4) : x ∈ allFin4 := by
  fin_cases x <;> decide

private def checkFourStepLaws : Bool :=
  allFin4.all fun u =>
  allFin4.all fun v =>
  if u == v then true else
  allFin4.all fun eu =>
  if eu == u then true else
  allFin4.all fun ev =>
  if ev == v then true else
  let cls1 := fourStateClass u v eu ev
  allFin4.all fun u' =>
  if u' == u || u' == eu then true else
  allFin4.all fun v' =>
  if v' == v || v' == ev || v' == u' then true else
  allFin4.all fun c =>
  if c == u' || c == v' || c == eu || c == ev then true else
  allFin4.all fun eu' =>
  if eu' == eu || eu' == u' || eu' == c then true else
  allFin4.all fun ev' =>
  if ev' == ev || ev' == v' || ev' == c then true else
  let cls2 := fourStateClass u' v' eu' ev'
  (cls1 != ⟨2, by omega⟩) &&
  (!(cls1 == ⟨3, by omega⟩) || cls2 == ⟨2, by omega⟩) &&
  (!(cls1 == ⟨4, by omega⟩) || cls2 != ⟨4, by omega⟩) &&
  (!(cls1 == ⟨0, by omega⟩) || cls2 == ⟨0, by omega⟩) &&
  (!(cls1 == ⟨1, by omega⟩) || cls2 == ⟨1, by omega⟩)

theorem fourStep_class_laws (u v eu ev u' v' eu' ev' : Fin 4)
    (h : FourStepRel u v eu ev u' v' eu' ev') :
    (fourStateClass u v eu ev ≠ ⟨2, by omega⟩) ∧
    (fourStateClass u v eu ev = ⟨3, by omega⟩ → fourStateClass u' v' eu' ev' = ⟨2, by omega⟩) ∧
    (fourStateClass u v eu ev = ⟨4, by omega⟩ → fourStateClass u' v' eu' ev' ≠ ⟨4, by omega⟩) ∧
    (fourStateClass u v eu ev = ⟨0, by omega⟩ → fourStateClass u' v' eu' ev' = ⟨0, by omega⟩) ∧
    (fourStateClass u v eu ev = ⟨1, by omega⟩ → fourStateClass u' v' eu' ev' = ⟨1, by omega⟩) := by
  have hchk : checkFourStepLaws = true := by decide
  unfold checkFourStepLaws at hchk
  simp only [List.all_eq_true] at hchk
  rcases h with ⟨huv, heu, hev, huv', heu', hev', hu'u, hu'eu, hv'v, hv'ev, c,
    hcu', hcv', hceu, hcev, heu'eu, heu'u', heu'c, hev'ev, hev'v', hev'c⟩
  have h1 := hchk u (mem_allFin4 u) v (mem_allFin4 v)
  simp only [huv, beq_iff_eq, ↓reduceIte, List.all_eq_true] at h1
  have h2 := h1 eu (mem_allFin4 eu)
  simp only [heu, ↓reduceIte, List.all_eq_true] at h2
  have h3 := h2 ev (mem_allFin4 ev)
  simp only [hev, ↓reduceIte, List.all_eq_true] at h3
  have h4 := h3 u' (mem_allFin4 u')
  simp only [Bool.or_eq_true, beq_iff_eq, hu'u, hu'eu, or_self, ↓reduceIte, List.all_eq_true] at h4
  have h5 := h4 v' (mem_allFin4 v')
  simp only [hv'v, hv'ev, huv'.symm, or_self, ↓reduceIte, List.all_eq_true] at h5
  have h6 := h5 c (mem_allFin4 c)
  simp only [hcu', hcv', hceu, hcev, or_self, ↓reduceIte, List.all_eq_true] at h6
  have h7 := h6 eu' (mem_allFin4 eu')
  simp only [heu'eu, heu'u', heu'c, or_self, ↓reduceIte, List.all_eq_true] at h7
  have h8 := h7 ev' (mem_allFin4 ev')
  simp only [hev'ev, hev'v', hev'c, or_self, ↓reduceIte,
    Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq] at h8
  rcases h8 with ⟨⟨⟨⟨hc2, hc3⟩, hc4⟩, hc0⟩, hc1⟩
  refine ⟨hc2, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hc3 with h' | h'; exact absurd h h'; exact h'
  · rcases hc4 with h' | h'; exact absurd h h'; exact h'
  · rcases hc0 with h' | h'; exact absurd h h'; exact h'
  · rcases hc1 with h' | h'; exact absurd h h'; exact h'

private theorem fourStateClass_swap (u v eu ev : Fin 4) :
    (fourStateClass v u ev eu = ⟨2, by omega⟩ ↔ fourStateClass u v eu ev = ⟨2, by omega⟩) ∧
    (fourStateClass v u ev eu = ⟨4, by omega⟩ ↔ fourStateClass u v eu ev = ⟨4, by omega⟩) ∧
    (fourStateClass v u ev eu = ⟨0, by omega⟩ ↔ fourStateClass u v eu ev = ⟨1, by omega⟩) ∧
    (fourStateClass v u ev eu = ⟨1, by omega⟩ ↔ fourStateClass u v eu ev = ⟨0, by omega⟩) := by
  revert u v eu ev; decide

/-- Unconditional 4-total-uncolorability of EVERY Möbius ladder $M_{2k}$ ($k \ge 2$). -/
theorem mobiusLadder_not_four_total_colorable {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasProperTotalColoring (MobiusLadder k) 4 := by
  rintro ⟨f, hf⟩
  let uV : Fin k → Fin (2 * k) := fun j => ⟨j.val, by have := j.isLt; omega⟩
  let vV : Fin k → Fin (2 * k) := fun j => ⟨j.val + k, by have := j.isLt; omega⟩
  -- Boundary state after rung j: (f(u_j), f(v_j), f(outRimU j), f(outRimV j))
  let outU : Fin k → (MobiusLadder k).edgeSet := fun j => rimEdge hk (uV j)
  let outV : Fin k → (MobiusLadder k).edgeSet := fun j => rimEdge hk (vV j)
  let cls : Fin k → Fin 5 := fun j =>
    fourStateClass (f (Sum.inl (uV j))) (f (Sum.inl (vV j)))
      (f (Sum.inr (outU j))) (f (Sum.inr (outV j)))
  have hvalid_rung : ∀ j : Fin k,
      f (Sum.inl (uV j)) ≠ f (Sum.inl (vV j)) ∧
      f (Sum.inr (outU j)) ≠ f (Sum.inl (uV j)) ∧
      f (Sum.inr (outV j)) ≠ f (Sum.inl (vV j)) := by
    intro j
    have hj := j.isLt
    refine ⟨hf _ _ ⟨fun h => by have := congrArg Fin.val h; dsimp [uV, vV] at this; omega,
                     Or.inr (Or.inr (by dsimp [uV, vV]; exact Nat.mod_eq_of_lt (by omega)))⟩,
            hf _ _ (Sym2.mem_mk_left _ _),
            hf _ _ (Sym2.mem_mk_left _ _)⟩
  -- Untwisted step j → j + 1 (for j + 1 < k)
  have hstep_untwist : ∀ (j : Fin k) (hlt : j.val + 1 < k),
      FourStepRel (f (Sum.inl (uV j))) (f (Sum.inl (vV j)))
        (f (Sum.inr (outU j))) (f (Sum.inr (outV j)))
        (f (Sum.inl (uV ⟨j.val + 1, hlt⟩))) (f (Sum.inl (vV ⟨j.val + 1, hlt⟩)))
        (f (Sum.inr (outU ⟨j.val + 1, hlt⟩))) (f (Sum.inr (outV ⟨j.val + 1, hlt⟩))) := by
    intro j hlt
    let j' : Fin k := ⟨j.val + 1, hlt⟩
    have hj := j.isLt
    have h1 := hvalid_rung j
    have h2 := hvalid_rung j'
    have hmem_u' : uV j' ∈ (outU j).1 := by
      dsimp only [outU]; rw [rimEdge_mem_iff]; right; dsimp only [uV, j']; rw [Nat.mod_eq_of_lt (by omega)]
    have hmem_v' : vV j' ∈ (outV j).1 := by
      dsimp only [outV]; rw [rimEdge_mem_iff]; right; dsimp only [vV, j']; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hne_outU : outU j' ≠ outU j := by
      intro h; have hv := congrArg Fin.val (rimEdge_inj hk h); dsimp only [uV, j'] at hv; omega
    have hne_outV : outV j' ≠ outV j := by
      intro h; have hv := congrArg Fin.val (rimEdge_inj hk h); dsimp only [vV, j'] at hv; omega
    have hne_sp_eU : spokeEdge hk j' ≠ outU j := by
      intro h; have := congrArg isSpokeEdge h; dsimp only [outU] at this; rw [isSpokeEdge_spokeEdge, isSpokeEdge_rimEdge] at this; exact Bool.noConfusion this
    have hne_sp_eV : spokeEdge hk j' ≠ outV j := by
      intro h; have := congrArg isSpokeEdge h; dsimp only [outV] at this; rw [isSpokeEdge_spokeEdge, isSpokeEdge_rimEdge] at this; exact Bool.noConfusion this
    have hne_outU_sp : outU j' ≠ spokeEdge hk j' := by
      intro h; have := congrArg isSpokeEdge h; dsimp only [outU] at this; rw [isSpokeEdge_rimEdge, isSpokeEdge_spokeEdge] at this; exact Bool.noConfusion this
    have hne_outV_sp : outV j' ≠ spokeEdge hk j' := by
      intro h; have := congrArg isSpokeEdge h; dsimp only [outV] at this; rw [isSpokeEdge_rimEdge, isSpokeEdge_spokeEdge] at this; exact Bool.noConfusion this
    refine ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2,
      hf _ _ ⟨fun h => by have := congrArg Fin.val h; dsimp [uV, j'] at this; omega,
              Or.inr (Or.inl (by dsimp [uV, j']; exact Nat.mod_eq_of_lt (by omega)))⟩,
      hf _ _ hmem_u',
      hf _ _ ⟨fun h => by have := congrArg Fin.val h; dsimp [vV, j'] at this; omega,
              Or.inr (Or.inl (by dsimp [vV, j']; rw [Nat.mod_eq_of_lt (by omega)]; omega))⟩,
      hf _ _ hmem_v',
      f (Sum.inr (spokeEdge hk j')),
      hf _ _ (Sym2.mem_mk_left _ _),
      hf _ _ (Sym2.mem_mk_right _ _),
      hf _ _ ⟨hne_sp_eU, uV j', Sym2.mem_mk_left _ _, hmem_u'⟩,
      hf _ _ ⟨hne_sp_eV, vV j', Sym2.mem_mk_right _ _, hmem_v'⟩,
      hf _ _ ⟨hne_outU, uV j', Sym2.mem_mk_left _ _, hmem_u'⟩,
      h2.2.1,
      hf _ _ ⟨hne_outU_sp, uV j', Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩,
      hf _ _ ⟨hne_outV, vV j', Sym2.mem_mk_left _ _, hmem_v'⟩,
      h2.2.2,
      hf _ _ ⟨hne_outV_sp, vV j', Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩⟩
  -- Twisted step k - 1 → 0 (swapping u_0 and v_0!)
  have hstep_twist :
      FourStepRel (f (Sum.inl (uV ⟨k - 1, by omega⟩))) (f (Sum.inl (vV ⟨k - 1, by omega⟩)))
        (f (Sum.inr (outU ⟨k - 1, by omega⟩))) (f (Sum.inr (outV ⟨k - 1, by omega⟩)))
        (f (Sum.inl (vV ⟨0, by omega⟩))) (f (Sum.inl (uV ⟨0, by omega⟩)))
        (f (Sum.inr (outV ⟨0, by omega⟩))) (f (Sum.inr (outU ⟨0, by omega⟩))) := by
    let last : Fin k := ⟨k - 1, by omega⟩
    let zero : Fin k := ⟨0, by omega⟩
    have h1 := hvalid_rung last
    have h2 := hvalid_rung zero
    have hmem_v0 : vV zero ∈ (outU last).1 := by
      dsimp only [outU]; rw [rimEdge_mem_iff]; right; dsimp only [uV, vV, last, zero]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hmem_u0 : uV zero ∈ (outV last).1 := by
      dsimp only [outV]; rw [rimEdge_mem_iff]; right; dsimp only [uV, vV, last, zero]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega
    have hne_outV : outV zero ≠ outU last := by
      intro h; have hv := congrArg Fin.val (rimEdge_inj hk h); dsimp only [uV, vV, last, zero] at hv; omega
    have hne_outU : outU zero ≠ outV last := by
      intro h; have hv := congrArg Fin.val (rimEdge_inj hk h); dsimp only [uV, vV, last, zero] at hv; omega
    have hne_sp_eU : spokeEdge hk zero ≠ outU last := by
      intro h; have := congrArg isSpokeEdge h; dsimp only [outU] at this; rw [isSpokeEdge_spokeEdge, isSpokeEdge_rimEdge] at this; exact Bool.noConfusion this
    have hne_sp_eV : spokeEdge hk zero ≠ outV last := by
      intro h; have := congrArg isSpokeEdge h; dsimp only [outV] at this; rw [isSpokeEdge_spokeEdge, isSpokeEdge_rimEdge] at this; exact Bool.noConfusion this
    have hne_outV_sp : outV zero ≠ spokeEdge hk zero := by
      intro h; have := congrArg isSpokeEdge h; dsimp only [outV] at this; rw [isSpokeEdge_rimEdge, isSpokeEdge_spokeEdge] at this; exact Bool.noConfusion this
    have hne_outU_sp : outU zero ≠ spokeEdge hk zero := by
      intro h; have := congrArg isSpokeEdge h; dsimp only [outU] at this; rw [isSpokeEdge_rimEdge, isSpokeEdge_spokeEdge] at this; exact Bool.noConfusion this
    refine ⟨h1.1, h1.2.1, h1.2.2, h2.1.symm, h2.2.2, h2.2.1,
      hf _ _ ⟨fun h => by have := congrArg Fin.val h; dsimp [uV, vV, last, zero] at this; omega,
              Or.inr (Or.inl (by dsimp only [uV, vV, last, zero]; rw [Nat.mod_eq_of_lt (by omega)]; omega))⟩,
      hf _ _ hmem_v0,
      hf _ _ ⟨fun h => by have := congrArg Fin.val h; dsimp [uV, vV, last, zero] at this; omega,
              Or.inr (Or.inl (by dsimp only [uV, vV, last, zero]; rw [mod_lt_two_mul (by omega)]; split_ifs <;> omega))⟩,
      hf _ _ hmem_u0,
      f (Sum.inr (spokeEdge hk zero)),
      hf _ _ (Sym2.mem_mk_right _ _),
      hf _ _ (Sym2.mem_mk_left _ _),
      hf _ _ ⟨hne_sp_eU, vV zero, Sym2.mem_mk_right _ _, hmem_v0⟩,
      hf _ _ ⟨hne_sp_eV, uV zero, Sym2.mem_mk_left _ _, hmem_u0⟩,
      hf _ _ ⟨hne_outV, vV zero, Sym2.mem_mk_left _ _, hmem_v0⟩,
      h2.2.2,
      hf _ _ ⟨hne_outV_sp, vV zero, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩,
      hf _ _ ⟨hne_outU, uV zero, Sym2.mem_mk_left _ _, hmem_u0⟩,
      h2.2.1,
      hf _ _ ⟨hne_outU_sp, uV zero, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩⟩
  -- Next-state class laws
  have hnext : ∀ j : Fin k,
      (cls j ≠ ⟨2, by omega⟩) ∧
      (cls j = ⟨3, by omega⟩ → cls ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = ⟨2, by omega⟩) ∧
      (cls j = ⟨4, by omega⟩ → cls ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ ≠ ⟨4, by omega⟩) ∧
      (cls j = ⟨0, by omega⟩ →
        (if hlt : j.val + 1 < k then cls ⟨j.val + 1, hlt⟩ = ⟨0, by omega⟩ else cls ⟨0, by omega⟩ = ⟨1, by omega⟩)) ∧
      (cls j = ⟨1, by omega⟩ →
        (if hlt : j.val + 1 < k then cls ⟨j.val + 1, hlt⟩ = ⟨1, by omega⟩ else cls ⟨0, by omega⟩ = ⟨0, by omega⟩)) := by
    intro j
    by_cases hlt : j.val + 1 < k
    · have hl := fourStep_class_laws _ _ _ _ _ _ _ _ (hstep_untwist j hlt)
      have hmod : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val + 1, hlt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hmod]
      refine ⟨hl.1, hl.2.1, hl.2.2.1,
        fun h => by simp only [hlt, ↓reduceDIte]; exact hl.2.2.2.1 h,
        fun h => by simp only [hlt, ↓reduceDIte]; exact hl.2.2.2.2 h⟩
    · have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
      have hl := fourStep_class_laws _ _ _ _ _ _ _ _ hstep_twist
      have hmod : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp only
        have hjk : j.val + 1 = k := by have := j.isLt; omega
        rw [hjk, Nat.mod_self]
      rw [hmod]
      have hsw0 := fourStateClass_swap (f (Sum.inl (uV ⟨0, by omega⟩))) (f (Sum.inl (vV ⟨0, by omega⟩)))
        (f (Sum.inr (outU ⟨0, by omega⟩))) (f (Sum.inr (outV ⟨0, by omega⟩)))
      refine ⟨hj_eq ▸ hl.1,
        fun h => hsw0.1.mp (hl.2.1 (hj_eq ▸ h)),
        fun h h4 => hl.2.2.1 (hj_eq ▸ h) (hsw0.2.1.mpr h4),
        fun h => by simp only [hlt, ↓reduceDIte]; exact hsw0.2.2.1.mp (hl.2.2.2.1 (hj_eq ▸ h)),
        fun h => by simp only [hlt, ↓reduceDIte]; exact hsw0.2.2.2.mp (hl.2.2.2.2 (hj_eq ▸ h))⟩
  -- Eliminate classes 2, 3, then show trapping in {0, 1} contradicts the Möbius twist!
  have hno2 : ∀ j : Fin k, cls j ≠ ⟨2, by omega⟩ := fun j => (hnext j).1
  have hno3 : ∀ j : Fin k, cls j ≠ ⟨3, by omega⟩ := fun j h3 => hno2 _ ((hnext j).2.1 h3)
  have h0_to_0 : ∀ j : ℕ, (hj : j < k) → cls ⟨0, by omega⟩ = ⟨0, by omega⟩ → cls ⟨j, hj⟩ = ⟨0, by omega⟩ := by
    intro j; induction j with
    | zero => intro _ h; exact h
    | succ m ih =>
      intro hmk h0
      have hstep := (hnext ⟨m, by omega⟩).2.2.2.1 (ih (by omega) h0)
      simp only [hmk, ↓reduceDIte] at hstep
      exact hstep
  have h1_to_1 : ∀ j : ℕ, (hj : j < k) → cls ⟨0, by omega⟩ = ⟨1, by omega⟩ → cls ⟨j, hj⟩ = ⟨1, by omega⟩ := by
    intro j; induction j with
    | zero => intro _ h; exact h
    | succ m ih =>
      intro hmk h1
      have hstep := (hnext ⟨m, by omega⟩).2.2.2.2 (ih (by omega) h1)
      simp only [hmk, ↓reduceDIte] at hstep
      exact hstep
  -- Once in {0, 1}, stays in {0, 1} forever (flipping at twist) — can NEVER hit 4!
  have htrap01 : ∀ j : Fin k, (cls j = ⟨0, by omega⟩ ∨ cls j = ⟨1, by omega⟩) →
      (cls ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = ⟨0, by omega⟩ ∨
       cls ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = ⟨1, by omega⟩) := by
    intro j hj01
    by_cases hlt : j.val + 1 < k
    · have hmod : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val + 1, hlt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hmod]
      rcases hj01 with h0 | h1
      · left; have h := (hnext j).2.2.2.1 h0; simp only [hlt, ↓reduceDIte] at h; exact h
      · right; have h := (hnext j).2.2.2.2 h1; simp only [hlt, ↓reduceDIte] at h; exact h
    · have hmod : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp only
        have hjk : j.val + 1 = k := by have := j.isLt; omega
        rw [hjk, Nat.mod_self]
      rw [hmod]
      rcases hj01 with h0 | h1
      · right; have h := (hnext j).2.2.2.1 h0; simp only [hlt, ↓reduceDIte] at h; exact h
      · left; have h := (hnext j).2.2.2.2 h1; simp only [hlt, ↓reduceDIte] at h; exact h
  have hno4 : ∀ j : Fin k, cls j ≠ ⟨4, by omega⟩ := by
    intro j h4
    -- Next state is not 2, not 3, not 4, hence is in {0, 1}, and stays in {0, 1} all the way back to j!
    have hstep01 : ∀ m : ℕ, cls ⟨(j.val + 1 + m) % k, Nat.mod_lt _ (by omega)⟩ = ⟨0, by omega⟩ ∨
        cls ⟨(j.val + 1 + m) % k, Nat.mod_lt _ (by omega)⟩ = ⟨1, by omega⟩ := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.add_zero]
        have hn2 := hno2 ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
        have hn3 := hno3 ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
        have hn4 := (hnext j).2.2.1 h4
        have hlt := (cls ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩).isLt
        have c2 : (cls ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩).val ≠ 2 :=
          fun h => hn2 (Fin.ext (by dsimp only; exact h))
        have c3 : (cls ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩).val ≠ 3 :=
          fun h => hn3 (Fin.ext (by dsimp only; exact h))
        have c4 : (cls ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩).val ≠ 4 :=
          fun h => hn4 (Fin.ext (by dsimp only; exact h))
        by_cases h0 : (cls ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩).val = 0
        · left; exact Fin.ext h0
        · right; exact Fin.ext (by dsimp only; omega)
      | succ m ih =>
        have ht := htrap01 ⟨(j.val + 1 + m) % k, Nat.mod_lt _ (by omega)⟩ ih
        have hmod : ((j.val + 1 + m) % k + 1) % k = (j.val + 1 + (m + 1)) % k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [hmod] using ht
    have hback := hstep01 (k - 1)
    have hmod_back : (j.val + 1 + (k - 1)) % k = j.val := by
      have : j.val + 1 + (k - 1) = j.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hfeq : (⟨(j.val + 1 + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext hmod_back
    rw [hfeq, h4] at hback
    rcases hback with h | h <;> (have hv := congrArg Fin.val h; dsimp only at hv; omega)
  -- Therefore cls 0 ∈ {0, 1}, and in either case the twist forces cls 0 to flip!
  have h0_in_01 : cls ⟨0, by omega⟩ = ⟨0, by omega⟩ ∨ cls ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    have hn2 := hno2 ⟨0, by omega⟩
    have hn3 := hno3 ⟨0, by omega⟩
    have hn4 := hno4 ⟨0, by omega⟩
    have hlt := (cls ⟨0, by omega⟩).isLt
    have c2 : (cls ⟨0, by omega⟩).val ≠ 2 := fun h => hn2 (Fin.ext (by dsimp only; exact h))
    have c3 : (cls ⟨0, by omega⟩).val ≠ 3 := fun h => hn3 (Fin.ext (by dsimp only; exact h))
    have c4 : (cls ⟨0, by omega⟩).val ≠ 4 := fun h => hn4 (Fin.ext (by dsimp only; exact h))
    by_cases h0 : (cls ⟨0, by omega⟩).val = 0
    · left; exact Fin.ext h0
    · right; exact Fin.ext (by dsimp only; omega)
  rcases h0_in_01 with h0 | h1
  · have hlast := h0_to_0 (k - 1) (by omega) h0
    have hflip := (hnext ⟨k - 1, by omega⟩).2.2.2.1 hlast
    have hnotlt : ¬ (k - 1 + 1 < k) := by omega
    simp only [hnotlt, ↓reduceDIte] at hflip
    rw [h0] at hflip
    have hv := congrArg Fin.val hflip; dsimp only at hv; omega
  · have hlast := h1_to_1 (k - 1) (by omega) h1
    have hflip := (hnext ⟨k - 1, by omega⟩).2.2.2.2 hlast
    have hnotlt : ¬ (k - 1 + 1 < k) := by omega
    simp only [hnotlt, ↓reduceDIte] at hflip
    rw [h1] at hflip
    have hv := congrArg Fin.val hflip; dsimp only at hv; omega

/-- Explicit 5-total coloring of EVERY Möbius ladder $M_{2k}$ ($k \ge 2$). -/
theorem mobiusLadder_five_total_colorable {k : ℕ} (hk : 2 ≤ k) :
    HasProperTotalColoring (MobiusLadder k) 5 := by
  by_cases hk2 : k = 2
  · subst hk2
    -- M_4 ≅ K_4: vertex v ↦ (2*v) % 5, edge {u, w} ↦ (u + w) % 5
    let edgeVal : (MobiusLadder 2).edgeSet → Fin 5 := fun ⟨es, _⟩ =>
      Sym2.lift ⟨fun u v => ⟨(u.val + v.val) % 5, Nat.mod_lt _ (by omega)⟩,
        fun u v => by simp [add_comm]⟩ es
    refine ⟨fun x => match x with
      | Sum.inl v => ⟨(2 * v.val) % 5, Nat.mod_lt _ (by omega)⟩
      | Sum.inr e => edgeVal e, ?_⟩
    intro x y hadj
    cases x with
    | inl u =>
      cases y with
      | inl v => fin_cases u <;> fin_cases v <;> simp [MobiusLadder] at hadj ⊢
      | inr e =>
        rcases e with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ a b =>
          intro heq
          have ha := a.isLt; have hb := b.isLt; have hu := u.isLt
          have hab : a.val ≠ b.val := fun h => hes.1 (Fin.ext h)
          have hv := congrArg Fin.val heq
          simp only [edgeVal, Sym2.lift_mk] at hv
          rcases Sym2.mem_iff.mp hadj with h | h <;> (have hu' := congrArg Fin.val h; omega)
    | inr e₁ =>
      cases y with
      | inl u =>
        rcases e₁ with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ a b =>
          intro heq
          have ha := a.isLt; have hb := b.isLt; have hu := u.isLt
          have hab : a.val ≠ b.val := fun h => hes.1 (Fin.ext h)
          have hv := congrArg Fin.val heq
          simp only [edgeVal, Sym2.lift_mk] at hv
          rcases Sym2.mem_iff.mp hadj with h | h <;> (have hu' := congrArg Fin.val h; omega)
      | inr e₂ =>
        rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
        induction es₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction es₂ using Sym2.ind with
          | _ a₂ b₂ =>
            obtain ⟨hne, v, hv1, hv2⟩ := hadj
            intro heq
            have ha1 := a₁.isLt; have hb1 := b₁.isLt; have ha2 := a₂.isLt; have hb2 := b₂.isLt
            have hv := congrArg Fin.val heq
            simp only [edgeVal, Sym2.lift_mk] at hv
            rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv2 with h | h
            · subst h; have : b₁ = b₂ := Fin.ext (by omega); subst this; exact hne rfl
            · subst h; have : b₁ = a₂ := Fin.ext (by omega); subst this; exact hne (Subtype.ext Sym2.eq_swap)
            · subst h; have : a₁ = b₂ := Fin.ext (by omega); subst this; exact hne (Subtype.ext Sym2.eq_swap)
            · subst h; have : a₁ = a₂ := Fin.ext (by omega); subst this; exact hne rfl
  · -- k ≥ 3: all rim edges {x, x+1} get color x % 2 ∈ {0, 1}; vertices & spokes use {2, 3, 4}!
    have hk3 : 3 ≤ k := by omega
    let vCol : Fin (2 * k) → Fin 5 := fun x =>
      if k % 2 = 1 then
        if x.val % 2 = 0 then ⟨3, by omega⟩ else ⟨4, by omega⟩
      else
        if x.val < k then
          if x.val = 0 then ⟨2, by omega⟩
          else if x.val = 1 then ⟨3, by omega⟩
          else if x.val % 2 = 0 then ⟨4, by omega⟩ else ⟨3, by omega⟩
        else
          let j := x.val - k
          if j = 0 then ⟨4, by omega⟩
          else if j = 1 then ⟨2, by omega⟩
          else if j % 2 = 0 then ⟨3, by omega⟩ else ⟨4, by omega⟩
    let spCol : Fin k → Fin 5 := fun j =>
      if k % 2 = 1 then ⟨2, by omega⟩
      else if j.val = 0 then ⟨3, by omega⟩
      else if j.val = 1 then ⟨4, by omega⟩
      else ⟨2, by omega⟩
    let eCol : (MobiusLadder k).edgeSet → Fin 5 := fun e =>
      Sym2.lift ⟨fun x y : Fin (2 * k) =>
        if (x.val + k) % (2 * k) = y.val then
          spCol ⟨min x.val y.val % k, Nat.mod_lt _ (by omega)⟩
        else if (x.val + 1) % (2 * k) = y.val then ⟨x.val % 2, by omega⟩
        else if (y.val + 1) % (2 * k) = x.val then ⟨y.val % 2, by omega⟩
        else ⟨0, by omega⟩,
        by
          intro x y
          have hx := x.isLt; have hy := y.isLt
          have hsp_iff : (x.val + k) % (2 * k) = y.val ↔ (y.val + k) % (2 * k) = x.val := by
            rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]; split_ifs <;> omega
          by_cases hsp : (x.val + k) % (2 * k) = y.val
          · have hsp' := hsp_iff.mp hsp
            simp [hsp, hsp', min_comm]
          · have hsp' : (y.val + k) % (2 * k) ≠ x.val := fun h => hsp (hsp_iff.mpr h)
            simp only [hsp, hsp', ↓reduceIte]
            by_cases h1 : (x.val + 1) % (2 * k) = y.val
            · have h2 : (y.val + 1) % (2 * k) ≠ x.val := by
                rw [mod_lt_two_mul (by omega)] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
              simp only [h1, h2, ↓reduceIte]
            · by_cases h2 : (y.val + 1) % (2 * k) = x.val
              · simp only [h1, h2, ↓reduceIte]
              · simp only [h1, h2, ↓reduceIte]⟩ e.1
    have hv_ge2 : ∀ x : Fin (2 * k), 2 ≤ (vCol x).val := by
      intro x; dsimp only [vCol]; split_ifs <;> dsimp only <;> omega
    have hsp_ge2 : ∀ j : Fin k, 2 ≤ (spCol j).val := by
      intro j; dsimp only [spCol]; split_ifs <;> dsimp only <;> omega
    have hv_ne_adj : ∀ x y : Fin (2 * k), (MobiusLadder k).Adj x y → vCol x ≠ vCol y := by
      intro x y ⟨_, hadj⟩ heq
      have hval := congrArg Fin.val heq
      have hx := x.isLt; have hy := y.isLt
      have hrel : (if x.val + 1 < 2 * k then x.val + 1 else 0) = y.val ∨
                  (if y.val + 1 < 2 * k then y.val + 1 else 0) = x.val ∨
                  (if x.val < k then x.val + k else x.val - k) = y.val := by
        rcases hadj with h1 | h2 | h3
        · left; rw [mod_lt_two_mul (by omega)] at h1; split_ifs at h1 ⊢ <;> omega
        · right; left; rw [mod_lt_two_mul (by omega)] at h2; split_ifs at h2 ⊢ <;> omega
        · right; right; rw [mod_lt_two_mul (by omega)] at h3; split_ifs at h3 ⊢ <;> omega
      dsimp only [vCol] at hval
      split_ifs at hval <;> dsimp only at hval <;>
        (rcases hrel with h1 | h1 | h1 <;> split_ifs at h1 <;> omega)
    have heCol_spoke : ∀ j : Fin k, eCol (spokeEdge hk j) = spCol j := by
      intro j
      have hj := j.isLt
      simp only [eCol, spokeEdge, Sym2.lift_mk]
      have hsp : (j.val + k) % (2 * k) = j.val + k := Nat.mod_eq_of_lt (by omega)
      simp only [hsp, ↓reduceIte]
      congr 1; apply Fin.ext; dsimp only
      have hmin : min j.val (j.val + k) = j.val := min_eq_left (by omega)
      rw [hmin, Nat.mod_eq_of_lt hj]
    have heCol_rim : ∀ i : Fin (2 * k), eCol (rimEdge hk i) = ⟨i.val % 2, by omega⟩ := by
      intro i
      have hi := i.isLt
      simp only [eCol, rimEdge, Sym2.lift_mk]
      have hns : (i.val + k) % (2 * k) ≠ (i.val + 1) % (2 * k) := by
        rw [mod_lt_two_mul (by omega), mod_lt_two_mul (by omega)]; split_ifs <;> omega
      simp only [hns, ↓reduceIte]
    have hve_ne : ∀ (u : Fin (2 * k)) (e : (MobiusLadder k).edgeSet), u ∈ e.1 → vCol u ≠ eCol e := by
      intro u e hmem heq
      have hval := congrArg Fin.val heq
      have hu := u.isLt; have hu2 := hv_ge2 u
      cases hsp : isSpokeEdge e
      · obtain ⟨i, rfl⟩ := exists_rimEdge_of_not_spoke hk e hsp
        rw [heCol_rim] at hval; dsimp only at hval; omega
      · obtain ⟨j, rfl⟩ := exists_spokeEdge_of_spoke hk e hsp
        rw [heCol_spoke] at hval
        rw [spokeEdge_mem_iff] at hmem
        have hj := j.isLt
        dsimp only [vCol, spCol] at hval
        split_ifs at hval <;> dsimp only at hval <;> omega
    refine ⟨fun x => match x with | Sum.inl v => vCol v | Sum.inr e => eCol e, ?_⟩
    intro x y hadj
    cases x with
    | inl u =>
      cases y with
      | inl v => exact hv_ne_adj u v hadj
      | inr e => exact hve_ne u e hadj
    | inr e₁ =>
      cases y with
      | inl u => exact (hve_ne u e₁ hadj).symm
      | inr e₂ =>
        obtain ⟨hne, v, hv1, hv2⟩ := hadj
        intro heq
        change eCol e₁ = eCol e₂ at heq
        have hval := congrArg Fin.val heq
        cases hsp1 : isSpokeEdge e₁ <;> cases hsp2 : isSpokeEdge e₂
        · obtain ⟨i₁, rfl⟩ := exists_rimEdge_of_not_spoke hk e₁ hsp1
          obtain ⟨i₂, rfl⟩ := exists_rimEdge_of_not_spoke hk e₂ hsp2
          rw [heCol_rim, heCol_rim] at hval; dsimp only at hval
          rw [rimEdge_mem_iff] at hv1 hv2
          have h1lt := i₁.isLt; have h2lt := i₂.isLt
          have hne_i : i₁.val ≠ i₂.val := fun h => hne (congrArg (rimEdge hk) (Fin.ext h))
          rw [mod_lt_two_mul (by omega)] at hv1
          rw [mod_lt_two_mul (by omega)] at hv2
          split_ifs at hv1 hv2 <;> omega
        · obtain ⟨i₁, rfl⟩ := exists_rimEdge_of_not_spoke hk e₁ hsp1
          obtain ⟨j₂, rfl⟩ := exists_spokeEdge_of_spoke hk e₂ hsp2
          rw [heCol_rim, heCol_spoke] at hval; dsimp only at hval
          have := hsp_ge2 j₂; omega
        · obtain ⟨j₁, rfl⟩ := exists_spokeEdge_of_spoke hk e₁ hsp1
          obtain ⟨i₂, rfl⟩ := exists_rimEdge_of_not_spoke hk e₂ hsp2
          rw [heCol_spoke, heCol_rim] at hval; dsimp only at hval
          have := hsp_ge2 j₁; omega
        · obtain ⟨j₁, rfl⟩ := exists_spokeEdge_of_spoke hk e₁ hsp1
          obtain ⟨j₂, rfl⟩ := exists_spokeEdge_of_spoke hk e₂ hsp2
          rw [spokeEdge_mem_iff] at hv1 hv2
          have h1lt := j₁.isLt; have h2lt := j₂.isLt
          exact hne (congrArg (spokeEdge hk) (Fin.ext (by omega)))

/-- **Theorem 1.3 Type-2 Classification**: Every Möbius ladder $M_{2k}$ ($k \ge 2$) is Type 2
($\chi''(M_{2k}) = 5$). -/
theorem mobiusLadder_isType2 {k : ℕ} (hk : 2 ≤ k) :
    IsType2 (MobiusLadder k) := by
  rw [IsType2, mobiusLadder_maxDegree hk]
  exact ⟨mobiusLadder_not_four_total_colorable hk, mobiusLadder_five_total_colorable hk⟩

end VizingTotal
