/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import VizingTotal.Basic
public import VizingTotal.MobiusFrobenius
public import VizingTotal.AuxiliaryKempe
public import VizingTotal.PaperDraft1
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic

/-!
# Theorem `thm:prism`: Exact Total and Fractional Total Chromatic Numbers of Prisms (`VizingTotal.Prisms`)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Proves **Theorem `thm:prism`** unconditionally in pure-kernel Lean 4 for every $n \ge 3$:
- `PrismGraph n` is the cubic prism $Y_n = C_n \square K_2$ on `Fin (2 * n)` (matching `PrismL10`
  definitionally at $n = 5$).
- `prism_alphaTotal_eq`: $\alpha_T(Y_n) = \lfloor 4n / 3 \rfloor$ for all $n \ge 3$ (upper bound via
  the chiral rung-transition potential `legalTransition_reducedWeight_le_zero`, lower bound via
  the explicit $B_3^t B_1^s$ total matching).
- `prism_type1_of_ne_five` & `prism_fracTotalEq_four_of_ne_five`: For every $n \ge 3$ with
  $n \ne 5$, $Y_n$ is Type 1 ($\chi''(Y_n) = \chi_f''(Y_n) = 4$) via the explicit $T_3^a T_4^b$
  rung-tile construction.
- `paper_prism`: Complete theorem statement including $\lceil \chi_f''(Y_n) \rceil = \chi''(Y_n)$
  for every $n \ge 3$.
-/

@[expose] public section

namespace VizingTotal

open Finset

/-! ## Section 1: The Prism Graph $Y_n = C_n \square K_2$ -/

private theorem prism_mod_lt_two_mul {n x : ℕ} (hx : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have h1 : (x - n) + n = x := by omega
    calc x % n = ((x - n) + n) % n := by rw [h1]
      _ = (x - n) % n := Nat.add_mod_right _ _
      _ = x - n := Nat.mod_eq_of_lt (by omega)

theorem PrismGraph_symm (n : ℕ) :
    Symmetric (fun x y : Fin (2 * n) => x ≠ y ∧
      ((x.val < n ∧ y.val < n ∧ ((x.val + 1) % n = y.val ∨ (y.val + 1) % n = x.val)) ∨
       (n ≤ x.val ∧ n ≤ y.val ∧ ((x.val - n + 1) % n = y.val - n ∨ (y.val - n + 1) % n = x.val - n)) ∨
       (x.val < n ∧ y.val = x.val + n) ∨
       (y.val < n ∧ x.val = y.val + n))) := by
  intro x y ⟨hne, h⟩; refine ⟨hne.symm, ?_⟩; tauto

/-- The prism graph $Y_n = C_n \square K_2$ on `Fin (2 * n)`:
top $n$-cycle on `0 .. n-1`, bottom $n$-cycle on `n .. 2n-1`, and spokes `(j, j + n)`.
At $n = 5$, this is definitionally `PrismL10`. -/
def PrismGraph (n : ℕ) : SimpleGraph (Fin (2 * n)) where
  Adj x y := x ≠ y ∧
    ((x.val < n ∧ y.val < n ∧ ((x.val + 1) % n = y.val ∨ (y.val + 1) % n = x.val)) ∨
     (n ≤ x.val ∧ n ≤ y.val ∧ ((x.val - n + 1) % n = y.val - n ∨ (y.val - n + 1) % n = x.val - n)) ∨
     (x.val < n ∧ y.val = x.val + n) ∨
     (y.val < n ∧ x.val = y.val + n))
  symm := ⟨PrismGraph_symm n⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance instDecidableRelPrismGraph (n : ℕ) : DecidableRel (PrismGraph n).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧
    ((x.val < n ∧ y.val < n ∧ ((x.val + 1) % n = y.val ∨ (y.val + 1) % n = x.val)) ∨
     (n ≤ x.val ∧ n ≤ y.val ∧ ((x.val - n + 1) % n = y.val - n ∨ (y.val - n + 1) % n = x.val - n)) ∨
     (x.val < n ∧ y.val = x.val + n) ∨
     (y.val < n ∧ x.val = y.val + n))))

/-- At $n = 5$, `PrismGraph 5` is identical to `PrismL10`. -/
theorem prismGraph_five_eq_prismL10 : PrismGraph 5 = PrismL10 := rfl

/-- Top-rail vertex $u_j$ of $Y_n$. -/
def prismU {n : ℕ} (j : Fin n) : Fin (2 * n) :=
  ⟨j.val, by have := j.isLt; omega⟩

/-- Bottom-rail vertex $v_j$ of $Y_n$. -/
def prismV {n : ℕ} (j : Fin n) : Fin (2 * n) :=
  ⟨j.val + n, by have := j.isLt; omega⟩

/-- Cyclic successor `(j + 1) % n` on `Fin n`. -/
def prismNext {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : Fin n :=
  ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor `(j + n - 1) % n` on `Fin n`. -/
def prismPrev {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : Fin n :=
  ⟨(j.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩

theorem prismNext_val {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    (prismNext hn j).val = if j.val + 1 < n then j.val + 1 else 0 := by
  dsimp [prismNext]; have := j.isLt
  rw [prism_mod_lt_two_mul (by omega)]; split_ifs <;> omega

theorem prismPrev_val {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    (prismPrev hn j).val = if j.val = 0 then n - 1 else j.val - 1 := by
  dsimp [prismPrev]; have := j.isLt
  rw [prism_mod_lt_two_mul (by omega)]; split_ifs <;> omega

theorem prismNext_bijective {n : ℕ} (hn : 1 ≤ n) : Function.Bijective (prismNext hn) := by
  refine (Fintype.bijective_iff_injective_and_card (prismNext hn)).mpr ⟨?_, rfl⟩
  intro a b h
  have hv := congrArg Fin.val h
  rw [prismNext_val, prismNext_val] at hv
  have ha := a.isLt; have hb := b.isLt
  apply Fin.ext; split_ifs at hv <;> omega

theorem prismPrev_next {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    prismPrev hn (prismNext hn j) = j := by
  apply Fin.ext
  have hj := j.isLt
  by_cases h : j.val + 1 < n
  · rw [prismPrev_val, prismNext_val]; simp only [h, ↓reduceIte]
    have hne : j.val + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]; omega
  · rw [prismPrev_val, prismNext_val]; simp only [h, ↓reduceIte]; omega

theorem prismNext_prev {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    prismNext hn (prismPrev hn j) = j := by
  apply Fin.ext
  have hj := j.isLt
  rw [prismNext_val, prismPrev_val]
  split_ifs <;> omega

/-- Canonical top-rim edge `{u_j, u_{j+1}}` of $Y_n$ ($n \ge 3$). -/
def prismTopEdge {n : ℕ} (hn : 3 ≤ n) (j : Fin n) : (PrismGraph n).edgeSet :=
  ⟨s(prismU j, prismU (prismNext (by omega) j)), by
    have hj := j.isLt
    refine ⟨fun h => ?_, Or.inl ⟨hj, (prismNext (by omega) j).isLt, Or.inl rfl⟩⟩
    have hv := congrArg Fin.val h; dsimp [prismU] at hv
    rw [prismNext_val] at hv; split_ifs at hv <;> omega⟩

/-- Canonical bottom-rim edge `{v_j, v_{j+1}}` of $Y_n$ ($n \ge 3$). -/
def prismBotEdge {n : ℕ} (hn : 3 ≤ n) (j : Fin n) : (PrismGraph n).edgeSet :=
  ⟨s(prismV j, prismV (prismNext (by omega) j)), by
    have hj := j.isLt
    refine ⟨fun h => ?_, Or.inr (Or.inl ⟨by dsimp [prismV]; omega, by dsimp [prismV]; omega, Or.inl ?_⟩)⟩
    · have hv := congrArg Fin.val h; dsimp [prismV] at hv
      rw [prismNext_val] at hv; split_ifs at hv <;> omega
    · dsimp [prismV, prismNext]
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel]⟩

/-- Canonical spoke edge `{u_j, v_j}` of $Y_n$ ($n \ge 3$). -/
def prismSpokeEdge {n : ℕ} (hn : 3 ≤ n) (j : Fin n) : (PrismGraph n).edgeSet :=
  ⟨s(prismU j, prismV j), by
    have hj := j.isLt
    refine ⟨fun h => ?_, Or.inr (Or.inr (Or.inl ⟨hj, rfl⟩))⟩
    have hv := congrArg Fin.val h; dsimp [prismU, prismV] at hv; omega⟩

theorem prismGraph_isRegularOfDegree {n : ℕ} (hn : 3 ≤ n) :
    (PrismGraph n).IsRegularOfDegree 3 := by
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hx := x.isLt
  by_cases htop : x.val < n
  · let j : Fin n := ⟨x.val, htop⟩
    let n1 := prismU (prismNext (by omega) j)
    let n2 := prismU (prismPrev (by omega) j)
    let n3 := prismV j
    have h12 : n1 ≠ n2 := by
      intro h; have hv := congrArg Fin.val h; dsimp [n1, n2, prismU] at hv
      rw [prismNext_val, prismPrev_val] at hv; dsimp [j] at hv; split_ifs at hv <;> omega
    have h13 : n1 ≠ n3 := by
      intro h; have hv := congrArg Fin.val h; dsimp [n1, n3, prismU, prismV] at hv
      have := (prismNext (by omega) j).isLt; omega
    have h23 : n2 ≠ n3 := by
      intro h; have hv := congrArg Fin.val h; dsimp [n2, n3, prismU, prismV] at hv
      have := (prismPrev (by omega) j).isLt; omega
    have hset : (PrismGraph n).neighborFinset x = {n1, n2, n3} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      have hy := y.isLt
      constructor
      · rintro ⟨hne, ⟨_, hy1, h1 | h2⟩ | ⟨hx2, _, _⟩ | ⟨_, hy3⟩ | ⟨hy4, hx4⟩⟩
        · left; apply Fin.ext; dsimp [n1, prismU, prismNext, j]; exact h1.symm
        · right; left; apply Fin.ext; dsimp [n2, prismU]; rw [prismPrev_val]; dsimp [j]
          rw [prism_mod_lt_two_mul (by omega)] at h2; split_ifs at h2 ⊢ <;> omega
        · omega
        · right; right; apply Fin.ext; dsimp [n3, prismV, j]; exact hy3
        · omega
      · rintro (rfl | rfl | rfl)
        · refine ⟨fun h => ?_, Or.inl ⟨htop, (prismNext (by omega) j).isLt, Or.inl rfl⟩⟩
          have hv := congrArg Fin.val h; dsimp [n1, prismU] at hv; rw [prismNext_val] at hv
          dsimp [j] at hv; split_ifs at hv <;> omega
        · refine ⟨fun h => ?_, Or.inl ⟨htop, (prismPrev (by omega) j).isLt, Or.inr ?_⟩⟩
          · have hv := congrArg Fin.val h; dsimp [n2, prismU] at hv; rw [prismPrev_val] at hv
            dsimp [j] at hv; split_ifs at hv <;> omega
          · dsimp [n2, prismU]; rw [prismPrev_val]; dsimp [j]
            rw [prism_mod_lt_two_mul (by split_ifs <;> omega)]; split_ifs <;> omega
        · refine ⟨fun h => ?_, Or.inr (Or.inr (Or.inl ⟨htop, rfl⟩))⟩
          have hv := congrArg Fin.val h; dsimp [n3, prismV, j] at hv; omega
    rw [hset, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  · let j : Fin n := ⟨x.val - n, by omega⟩
    let n1 := prismV (prismNext (by omega) j)
    let n2 := prismV (prismPrev (by omega) j)
    let n3 := prismU j
    have h12 : n1 ≠ n2 := by
      intro h; have hv := congrArg Fin.val h; dsimp [n1, n2, prismV] at hv
      rw [prismNext_val, prismPrev_val] at hv; dsimp [j] at hv; split_ifs at hv <;> omega
    have h13 : n1 ≠ n3 := by
      intro h; have hv := congrArg Fin.val h; dsimp [n1, n3, prismU, prismV] at hv
      have := j.isLt; omega
    have h23 : n2 ≠ n3 := by
      intro h; have hv := congrArg Fin.val h; dsimp [n2, n3, prismU, prismV] at hv
      have := j.isLt; omega
    have hset : (PrismGraph n).neighborFinset x = {n1, n2, n3} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      have hy := y.isLt
      constructor
      · rintro ⟨hne, ⟨hx1, _, _⟩ | ⟨_, hy2, h1 | h2⟩ | ⟨hx3, _⟩ | ⟨hy4, hx4⟩⟩
        · omega
        · left; apply Fin.ext; dsimp [n1, prismV, prismNext, j]; omega
        · right; left; apply Fin.ext; dsimp [n2, prismV]; rw [prismPrev_val]; dsimp [j]
          rw [prism_mod_lt_two_mul (by omega)] at h2; split_ifs at h2 ⊢ <;> omega
        · omega
        · right; right; apply Fin.ext; dsimp [n3, prismU, j]; omega
      · rintro (rfl | rfl | rfl)
        · refine ⟨fun h => ?_, Or.inr (Or.inl ⟨by omega, by dsimp [n1, prismV]; omega, Or.inl ?_⟩)⟩
          · have hv := congrArg Fin.val h; dsimp [n1, prismV] at hv; rw [prismNext_val] at hv
            dsimp [j] at hv; split_ifs at hv <;> omega
          · dsimp [n1, prismV, prismNext, j]; omega
        · refine ⟨fun h => ?_, Or.inr (Or.inl ⟨by omega, by dsimp [n2, prismV]; omega, Or.inr ?_⟩)⟩
          · have hv := congrArg Fin.val h; dsimp [n2, prismV] at hv; rw [prismPrev_val] at hv
            dsimp [j] at hv; split_ifs at hv <;> omega
          · dsimp [n2, prismV]; rw [prismPrev_val]; dsimp [j]
            have hsub : (if x.val - n = 0 then n - 1 else x.val - n - 1) + n - n =
                if x.val - n = 0 then n - 1 else x.val - n - 1 := by omega
            rw [hsub, prism_mod_lt_two_mul (by split_ifs <;> omega)]; split_ifs <;> omega
        · refine ⟨fun h => ?_, Or.inr (Or.inr (Or.inr ⟨by dsimp [n3, prismU, j]; omega, by dsimp [n3, prismU, j]; omega⟩))⟩
          have hv := congrArg Fin.val h; dsimp [n3, prismU, j] at hv; omega
    rw [hset, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

theorem prismGraph_maxDegree {n : ℕ} (hn : 3 ≤ n) : (PrismGraph n).maxDegree = 3 := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  exact (prismGraph_isRegularOfDegree hn).maxDegree_eq

theorem card_edges_prismGraph {n : ℕ} (hn : 3 ≤ n) : (PrismGraph n).edgeFinset.card = 3 * n := by
  have h2m : 2 * (PrismGraph n).edgeFinset.card = 2 * n * 3 := by
    rw [← (PrismGraph n).sum_degrees_eq_twice_card_edges]
    simp [(prismGraph_isRegularOfDegree hn).degree_eq]
  omega

theorem prismTopEdge_inj {n : ℕ} (hn : 3 ≤ n) : Function.Injective (prismTopEdge hn) := by
  intro a b h
  have hv := congrArg Subtype.val h; unfold prismTopEdge at hv; dsimp only at hv
  rw [Sym2.eq_iff] at hv
  have ha := a.isLt; have hb := b.isLt
  rcases hv with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have hv1 := congrArg Fin.val h1; dsimp [prismU] at hv1; exact Fin.ext hv1
  · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    dsimp [prismU] at hv1 hv2; rw [prismNext_val] at hv1 hv2
    split_ifs at hv1 hv2 <;> omega

theorem prismBotEdge_inj {n : ℕ} (hn : 3 ≤ n) : Function.Injective (prismBotEdge hn) := by
  intro a b h
  have hv := congrArg Subtype.val h; unfold prismBotEdge at hv; dsimp only at hv
  rw [Sym2.eq_iff] at hv
  have ha := a.isLt; have hb := b.isLt
  rcases hv with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have hv1 := congrArg Fin.val h1; dsimp [prismV] at hv1; exact Fin.ext (by omega)
  · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    dsimp [prismV] at hv1 hv2; rw [prismNext_val] at hv1 hv2
    split_ifs at hv1 hv2 <;> omega

theorem prismSpokeEdge_inj {n : ℕ} (hn : 3 ≤ n) : Function.Injective (prismSpokeEdge hn) := by
  intro a b h
  have hv := congrArg Subtype.val h; unfold prismSpokeEdge at hv; dsimp only at hv
  rw [Sym2.eq_iff] at hv
  have ha := a.isLt; have hb := b.isLt
  rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
  · have hv1 := congrArg Fin.val h1; dsimp [prismU] at hv1; exact Fin.ext hv1
  · have hv1 := congrArg Fin.val h1; dsimp [prismU, prismV] at hv1; omega

theorem prismTop_ne_bot {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    prismTopEdge hn a ≠ prismBotEdge hn b := by
  intro h; have hv := congrArg Subtype.val h; unfold prismTopEdge prismBotEdge at hv; dsimp only at hv
  rw [Sym2.eq_iff] at hv
  have ha := a.isLt; have hb := b.isLt
  rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    (have := congrArg Fin.val h1; dsimp [prismU, prismV] at this; omega)

theorem prismTop_ne_spoke {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    prismTopEdge hn a ≠ prismSpokeEdge hn b := by
  intro h; have hv := congrArg Subtype.val h; unfold prismTopEdge prismSpokeEdge at hv; dsimp only at hv
  rw [Sym2.eq_iff] at hv
  have ha := (prismNext (by omega) a).isLt; have hb := b.isLt
  rcases hv with ⟨_, h2⟩ | ⟨h1, _⟩
  · have := congrArg Fin.val h2; dsimp [prismU, prismV] at this; omega
  · have := congrArg Fin.val h1; dsimp [prismU, prismV] at this; have := a.isLt; omega

theorem prismBot_ne_spoke {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    prismBotEdge hn a ≠ prismSpokeEdge hn b := by
  intro h; have hv := congrArg Subtype.val h; unfold prismBotEdge prismSpokeEdge at hv; dsimp only at hv
  rw [Sym2.eq_iff] at hv
  have ha := a.isLt; have hb := b.isLt
  rcases hv with ⟨h1, _⟩ | ⟨_, h2⟩
  · have := congrArg Fin.val h1; dsimp [prismU, prismV] at this; omega
  · have := congrArg Fin.val h2; dsimp [prismU, prismV] at this; have := (prismNext (by omega) a).isLt; omega

/-! ## Section 2: Exact Total Independence Number $\alpha_T(Y_n) = \lfloor 4n / 3 \rfloor$ -/

/-- Constructive $B_3^t B_1^s$ total matching on $Y_n$ ($t = \lfloor n/3 \rfloor$, $s = n \bmod 3$). -/
def prismSeed {n : ℕ} (hn : 3 ≤ n) : Finset (TotalElem (PrismGraph n)) :=
  let t := n / 3
  let topVerts : Finset (TotalElem (PrismGraph n)) :=
    (Finset.univ : Finset (Fin t)).image (fun b => Sum.inl (prismU ⟨3 * b.val, by have := b.isLt; omega⟩))
  let botVerts : Finset (TotalElem (PrismGraph n)) :=
    (Finset.univ : Finset (Fin t)).image (fun b => Sum.inl (prismV ⟨3 * b.val + 2, by have := b.isLt; omega⟩))
  let topRims : Finset (TotalElem (PrismGraph n)) :=
    (Finset.univ : Finset (Fin t)).image (fun b => Sum.inr (prismTopEdge hn ⟨3 * b.val + 1, by have := b.isLt; omega⟩))
  let botRims : Finset (TotalElem (PrismGraph n)) :=
    (Finset.univ : Finset (Fin t)).image (fun b => Sum.inr (prismBotEdge hn ⟨3 * b.val, by have := b.isLt; omega⟩))
  let spokes : Finset (TotalElem (PrismGraph n)) :=
    (Finset.univ.filter (fun j : Fin n => 3 * t ≤ j.val)).image (fun j => Sum.inr (prismSpokeEdge hn j))
  topVerts ∪ botVerts ∪ topRims ∪ botRims ∪ spokes

theorem prismSeed_isTotalIndep {n : ℕ} (hn : 3 ≤ n) :
    IsTotalIndep (PrismGraph n) (prismSeed hn) := by
  set t := n / 3
  have ht3 : 3 * t ≤ n := by omega
  intro x hx y hy hadj
  unfold prismSeed at hx hy
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hx hy
  have hmemU : ∀ (j : Fin n) (x : Fin (2 * n)), x ∈ (prismTopEdge hn j).1 →
      x.val = j.val ∨ x.val = (j.val + 1) % n := by
    intro j x h; rcases Sym2.mem_iff.mp h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hmemV : ∀ (j : Fin n) (x : Fin (2 * n)), x ∈ (prismBotEdge hn j).1 →
      x.val = j.val + n ∨ x.val = (j.val + 1) % n + n := by
    intro j x h; rcases Sym2.mem_iff.mp h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hmemS : ∀ (j : Fin n) (x : Fin (2 * n)), x ∈ (prismSpokeEdge hn j).1 →
      x.val = j.val ∨ x.val = j.val + n := by
    intro j x h; rcases Sym2.mem_iff.mp h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hx with ((((⟨b₁, rfl⟩ | ⟨b₁, rfl⟩) | ⟨b₁, rfl⟩) | ⟨b₁, rfl⟩) | ⟨j₁, hj₁, rfl⟩) <;>
  rcases hy with ((((⟨b₂, rfl⟩ | ⟨b₂, rfl⟩) | ⟨b₂, rfl⟩) | ⟨b₂, rfl⟩) | ⟨j₂, hj₂, rfl⟩)
  · have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hadj with ⟨hne, ⟨_, _, h | h⟩ | ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
    · dsimp [prismU] at h; rw [prism_mod_lt_two_mul (by omega)] at h; split_ifs at h <;> omega
    · dsimp [prismU] at h; rw [prism_mod_lt_two_mul (by omega)] at h; split_ifs at h <;> omega
    · dsimp [prismU] at h; omega
    · dsimp [prismU] at h; omega
    · dsimp [prismU] at h; omega
  · have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hadj with ⟨_, ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, h⟩ | ⟨h, _⟩⟩ <;> dsimp [prismU, prismV] at h <;> omega
  · have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hmemU _ _ hadj with h | h <;> dsimp [prismU] at h
    · omega
    · rw [prism_mod_lt_two_mul (by omega)] at h; split_ifs at h <;> omega
  · have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hmemV _ _ hadj with h | h <;> dsimp [prismU] at h <;> omega
  · have h1 := b₁.isLt; have h2 := j₂.isLt
    rcases hmemS _ _ hadj with h | h <;> dsimp [prismU] at h <;> omega
  · have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hadj with ⟨_, ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩⟩ <;> dsimp [prismU, prismV] at h <;> omega
  · have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hadj with ⟨hne, ⟨h, _, _⟩ | ⟨_, _, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
    · dsimp [prismV] at h; omega
    · dsimp [prismV] at h
      have hs1 : 3 * b₁.val + 2 + n - n = 3 * b₁.val + 2 := by omega
      have hs2 : 3 * b₂.val + 2 + n - n = 3 * b₂.val + 2 := by omega
      rw [hs1, hs2, prism_mod_lt_two_mul (by omega)] at h; split_ifs at h <;> omega
    · dsimp [prismV] at h
      have hs1 : 3 * b₁.val + 2 + n - n = 3 * b₁.val + 2 := by omega
      have hs2 : 3 * b₂.val + 2 + n - n = 3 * b₂.val + 2 := by omega
      rw [hs1, hs2, prism_mod_lt_two_mul (by omega)] at h; split_ifs at h <;> omega
    · dsimp [prismV] at h; omega
    · dsimp [prismV] at h; omega
  · have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hmemU _ _ hadj with h | h <;> dsimp [prismV] at h
    · omega
    · have := Nat.mod_lt (3 * b₂.val + 1 + 1) (by omega : 0 < n); omega
  · have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hmemV _ _ hadj with h | h <;> dsimp [prismV] at h
    · omega
    · rw [prism_mod_lt_two_mul (by omega)] at h; split_ifs at h <;> omega
  · have h1 := b₁.isLt; have h2 := j₂.isLt
    rcases hmemS _ _ hadj with h | h <;> dsimp [prismV] at h <;> omega
  · have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hmemU _ _ hadj with h | h <;> dsimp [prismU] at h
    · omega
    · rw [prism_mod_lt_two_mul (by omega)] at h; split_ifs at h <;> omega
  · have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hmemU _ _ hadj with h | h <;> dsimp [prismV] at h
    · omega
    · have := Nat.mod_lt (3 * b₁.val + 1 + 1) (by omega : 0 < n); omega
  · obtain ⟨hne, v, hv1, hv2⟩ := hadj
    have h1 := b₁.isLt; have h2 := b₂.isLt
    have hbne : b₁.val ≠ b₂.val := fun h => hne (by have : b₁ = b₂ := Fin.ext h; subst this; rfl)
    rcases hmemU _ _ hv1 with h1' | h1' <;> rcases hmemU _ _ hv2 with h2' | h2' <;> dsimp only at h1' h2'
    · omega
    · rw [prism_mod_lt_two_mul (by omega)] at h2'; split_ifs at h2' <;> omega
    · rw [prism_mod_lt_two_mul (by omega)] at h1'; split_ifs at h1' <;> omega
    · rw [prism_mod_lt_two_mul (by omega)] at h1' h2'; split_ifs at h1' h2' <;> omega
  · obtain ⟨_, v, hv1, hv2⟩ := hadj
    have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hmemU _ _ hv1 with h1' | h1' <;> rcases hmemV _ _ hv2 with h2' | h2' <;> dsimp only at h1' h2'
    · omega
    · omega
    · have := Nat.mod_lt (3 * b₁.val + 1 + 1) (by omega : 0 < n); omega
    · have := Nat.mod_lt (3 * b₁.val + 1 + 1) (by omega : 0 < n); omega
  · obtain ⟨_, v, hv1, hv2⟩ := hadj
    have h1 := b₁.isLt; have h2 := j₂.isLt
    rcases hmemU _ _ hv1 with h1' | h1' <;> rcases hmemS _ _ hv2 with h2' | h2' <;> dsimp only at h1' h2'
    · omega
    · omega
    · rw [prism_mod_lt_two_mul (by omega)] at h1'; split_ifs at h1' <;> omega
    · have := Nat.mod_lt (3 * b₁.val + 1 + 1) (by omega : 0 < n); omega
  · have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hmemV _ _ hadj with h | h <;> dsimp [prismU] at h <;> omega
  · have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hmemV _ _ hadj with h | h <;> dsimp [prismV] at h
    · omega
    · rw [prism_mod_lt_two_mul (by omega)] at h; split_ifs at h <;> omega
  · obtain ⟨_, v, hv1, hv2⟩ := hadj
    have h1 := b₁.isLt; have h2 := b₂.isLt
    rcases hmemV _ _ hv1 with h1' | h1' <;> rcases hmemU _ _ hv2 with h2' | h2' <;> dsimp only at h1' h2'
    · omega
    · have := Nat.mod_lt (3 * b₂.val + 1 + 1) (by omega : 0 < n); omega
    · omega
    · have := Nat.mod_lt (3 * b₂.val + 1 + 1) (by omega : 0 < n); omega
  · obtain ⟨hne, v, hv1, hv2⟩ := hadj
    have h1 := b₁.isLt; have h2 := b₂.isLt
    have hbne : b₁.val ≠ b₂.val := fun h => hne (by have : b₁ = b₂ := Fin.ext h; subst this; rfl)
    rcases hmemV _ _ hv1 with h1' | h1' <;> rcases hmemV _ _ hv2 with h2' | h2' <;> dsimp only at h1' h2'
    · omega
    · rw [prism_mod_lt_two_mul (by omega)] at h2'; split_ifs at h2' <;> omega
    · rw [prism_mod_lt_two_mul (by omega)] at h1'; split_ifs at h1' <;> omega
    · rw [prism_mod_lt_two_mul (by omega)] at h1' h2'; split_ifs at h1' h2' <;> omega
  · obtain ⟨_, v, hv1, hv2⟩ := hadj
    have h1 := b₁.isLt; have h2 := j₂.isLt
    rcases hmemV _ _ hv1 with h1' | h1' <;> rcases hmemS _ _ hv2 with h2' | h2' <;> dsimp only at h1' h2'
    · omega
    · omega
    · omega
    · rw [prism_mod_lt_two_mul (by omega)] at h1'; split_ifs at h1' <;> omega
  · have h1 := j₁.isLt; have h2 := b₂.isLt
    rcases hmemS _ _ hadj with h | h <;> dsimp [prismU] at h <;> omega
  · have h1 := j₁.isLt; have h2 := b₂.isLt
    rcases hmemS _ _ hadj with h | h <;> dsimp [prismV] at h <;> omega
  · obtain ⟨_, v, hv1, hv2⟩ := hadj
    have h1 := j₁.isLt; have h2 := b₂.isLt
    rcases hmemS _ _ hv1 with h1' | h1' <;> rcases hmemU _ _ hv2 with h2' | h2' <;> dsimp only at h1' h2'
    · omega
    · rw [prism_mod_lt_two_mul (by omega)] at h2'; split_ifs at h2' <;> omega
    · omega
    · have := Nat.mod_lt (3 * b₂.val + 1 + 1) (by omega : 0 < n); omega
  · obtain ⟨_, v, hv1, hv2⟩ := hadj
    have h1 := j₁.isLt; have h2 := b₂.isLt
    rcases hmemS _ _ hv1 with h1' | h1' <;> rcases hmemV _ _ hv2 with h2' | h2' <;> dsimp only at h1' h2'
    · omega
    · omega
    · omega
    · rw [prism_mod_lt_two_mul (by omega)] at h2'; split_ifs at h2' <;> omega
  · obtain ⟨hne, v, hv1, hv2⟩ := hadj
    have h1 := j₁.isLt; have h2 := j₂.isLt
    have hjne : j₁.val ≠ j₂.val := fun h => hne (by congr 1; exact Fin.ext h)
    rcases hmemS _ _ hv1 with h1' | h1' <;> rcases hmemS _ _ hv2 with h2' | h2' <;> omega

theorem card_prismSeed {n : ℕ} (hn : 3 ≤ n) :
    (prismSeed hn).card = (4 * n) / 3 := by
  set t := n / 3
  let topVerts : Finset (TotalElem (PrismGraph n)) :=
    (Finset.univ : Finset (Fin t)).image (fun b => Sum.inl (prismU ⟨3 * b.val, by have := b.isLt; omega⟩))
  let botVerts : Finset (TotalElem (PrismGraph n)) :=
    (Finset.univ : Finset (Fin t)).image (fun b => Sum.inl (prismV ⟨3 * b.val + 2, by have := b.isLt; omega⟩))
  let topRims : Finset (TotalElem (PrismGraph n)) :=
    (Finset.univ : Finset (Fin t)).image (fun b => Sum.inr (prismTopEdge hn ⟨3 * b.val + 1, by have := b.isLt; omega⟩))
  let botRims : Finset (TotalElem (PrismGraph n)) :=
    (Finset.univ : Finset (Fin t)).image (fun b => Sum.inr (prismBotEdge hn ⟨3 * b.val, by have := b.isLt; omega⟩))
  let spokes : Finset (TotalElem (PrismGraph n)) :=
    (Finset.univ.filter (fun j : Fin n => 3 * t ≤ j.val)).image (fun j => Sum.inr (prismSpokeEdge hn j))
  change (topVerts ∪ botVerts ∪ topRims ∪ botRims ∪ spokes).card = (4 * n) / 3
  have hd1 : Disjoint topVerts botVerts := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [topVerts, botVerts, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, hb⟩ := hy
    have := congrArg Fin.val (Sum.inl.inj hb); dsimp [prismU, prismV] at this
    have := a.isLt; have := b.isLt; omega
  have hd2 : Disjoint (topVerts ∪ botVerts) topRims := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [topVerts, botVerts, topRims, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hy with ⟨_, _, h⟩ <;> cases h
  have hd3 : Disjoint (topVerts ∪ botVerts ∪ topRims) botRims := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [topVerts, botVerts, topRims, botRims, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨a, _, rfl⟩ <;> rcases hy with ⟨b, _, h⟩
    · cases h
    · cases h
    · exact prismTop_ne_bot hn _ _ (Sum.inr.inj h).symm
  have hd4 : Disjoint (topVerts ∪ botVerts ∪ topRims ∪ botRims) spokes := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [topVerts, botVerts, topRims, botRims, spokes, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩ <;> rcases hy with ⟨b, _, h⟩
    · cases h
    · cases h
    · exact prismTop_ne_spoke hn _ _ (Sum.inr.inj h).symm
    · exact prismBot_ne_spoke hn _ _ (Sum.inr.inj h).symm
  rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hc1 : topVerts.card = t := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val (Sum.inl.inj h); dsimp [prismU] at this; exact Fin.ext (by omega))]
    simp
  have hc2 : botVerts.card = t := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val (Sum.inl.inj h); dsimp [prismV] at this; exact Fin.ext (by omega))]
    simp
  have hc3 : topRims.card = t := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val (prismTopEdge_inj hn (Sum.inr.inj h)); dsimp only at this; exact Fin.ext (by omega))]
    simp
  have hc4 : botRims.card = t := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val (prismBotEdge_inj hn (Sum.inr.inj h)); dsimp only at this; exact Fin.ext (by omega))]
    simp
  have hc5 : spokes.card = n - 3 * t := by
    rw [Finset.card_image_of_injective _ (fun a b h => prismSpokeEdge_inj hn (Sum.inr.inj h))]
    have hbij : (Finset.univ.filter (fun j : Fin n => 3 * t ≤ j.val)).card =
        (Finset.univ : Finset (Fin (n - 3 * t))).card := by
      refine Finset.card_bij (fun j hj => ⟨j.val - 3 * t, by have := j.isLt; have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb h
        have hv := congrArg Fin.val h; dsimp only at hv
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro k _
        refine ⟨⟨k.val + 3 * t, by have := k.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [hc1, hc2, hc3, hc4, hc5]
  omega

/-- Exact total independence number of every prism $Y_n$ ($n \ge 3$): $\alpha_T(Y_n) = \lfloor 4n/3 \rfloor$. -/
theorem prism_alphaTotal_eq {n : ℕ} (hn : 3 ≤ n) :
    alphaTotal (PrismGraph n) = (4 * n) / 3 := by
  apply le_antisymm
  · refine alphaTotal_le_of_forall (PrismGraph n) fun I hI => ?_
    let prevJ := prismPrev (n := n) (by omega)
    let nextJ := prismNext (n := n) (by omega)
    let uIn : Fin n → Bool := fun j => decide (Sum.inl (prismU j) ∈ I)
    let vIn : Fin n → Bool := fun j => decide (Sum.inl (prismV j) ∈ I)
    let eUIn : Fin n → Bool := fun j => decide (Sum.inr (prismTopEdge hn (prevJ j)) ∈ I)
    let eVIn : Fin n → Bool := fun j => decide (Sum.inr (prismBotEdge hn (prevJ j)) ∈ I)
    let spIn : Fin n → Bool := fun j => decide (Sum.inr (prismSpokeEdge hn j) ∈ I)
    let σ : Fin n → RungState := fun j => rungStateOf (uIn j) (eUIn j) (vIn j) (eVIn j) (spIn j)
    let step : Fin n → RungTransition := fun j =>
      ⟨σ j, σ (nextJ j), eUIn (nextJ j), eVIn (nextJ j),
       uIn (nextJ j), vIn (nextJ j), spIn (nextJ j)⟩
    have huv_not_both : ∀ j : Fin n, !(uIn j && vIn j) := by
      intro j; by_contra h
      have hboth : uIn j = true ∧ vIn j = true := by
        cases hu : uIn j <;> cases hv : vIn j <;> simp [hu, hv] at h ⊢
      have hadj : (PrismGraph n).Adj (prismU j) (prismV j) := (prismSpokeEdge hn j).2
      exact hI _ (of_decide_eq_true hboth.1) _ (of_decide_eq_true hboth.2) hadj
    have hstep_legal : ∀ j : Fin n, (step j).isLegal = true := by
      intro j
      let j' := nextJ j
      have hprev_j' : prevJ j' = j := prismPrev_next (by omega) j
      have hprev_ne : prevJ j ≠ j := by
        intro h; have hv := congrArg Fin.val h; dsimp [prevJ] at hv; rw [prismPrev_val] at hv
        have := j.isLt; split_ifs at hv <;> omega
      have hadjU : (PrismGraph n).Adj (prismU j) (prismU j') := (prismTopEdge hn j).2
      have hadjV : (PrismGraph n).Adj (prismV j) (prismV j') := (prismBotEdge hn j).2
      have huP_eP : prismU j ∈ (prismTopEdge hn (prevJ j)).1 := by
        have : prismNext (by omega) (prevJ j) = j := prismNext_prev (by omega) j
        rw [prismTopEdge, Sym2.mem_iff]; right; rw [this]
      have huP_sp : prismU j ∈ (prismSpokeEdge hn j).1 := Sym2.mem_mk_left _ _
      have huP_eN : prismU j ∈ (prismTopEdge hn (prevJ j')).1 := by
        rw [hprev_j']; exact Sym2.mem_mk_left _ _
      have hneUP : prismTopEdge hn (prevJ j) ≠ prismTopEdge hn (prevJ j') := by
        rw [hprev_j']; intro h; exact hprev_ne (prismTopEdge_inj hn h)
      have hneSpU : prismSpokeEdge hn j ≠ prismTopEdge hn (prevJ j') :=
        (prismTop_ne_spoke hn _ _).symm
      have hvP_eP : prismV j ∈ (prismBotEdge hn (prevJ j)).1 := by
        have : prismNext (by omega) (prevJ j) = j := prismNext_prev (by omega) j
        rw [prismBotEdge, Sym2.mem_iff]; right; rw [this]
      have hvP_sp : prismV j ∈ (prismSpokeEdge hn j).1 := Sym2.mem_mk_right _ _
      have hvP_eN : prismV j ∈ (prismBotEdge hn (prevJ j')).1 := by
        rw [hprev_j']; exact Sym2.mem_mk_left _ _
      have hneVP : prismBotEdge hn (prevJ j) ≠ prismBotEdge hn (prevJ j') := by
        rw [hprev_j']; intro h; exact hprev_ne (prismBotEdge_inj hn h)
      have hneSpV : prismSpokeEdge hn j ≠ prismBotEdge hn (prevJ j') :=
        (prismBot_ne_spoke hn _ _).symm
      have huN_eN : prismU j' ∈ (prismTopEdge hn (prevJ j')).1 := by
        rw [hprev_j']; exact Sym2.mem_mk_right _ _
      have huN_sp : prismU j' ∈ (prismSpokeEdge hn j').1 := Sym2.mem_mk_left _ _
      have hneUN : prismTopEdge hn (prevJ j') ≠ prismSpokeEdge hn j' := prismTop_ne_spoke hn _ _
      have hvN_eN : prismV j' ∈ (prismBotEdge hn (prevJ j')).1 := by
        rw [hprev_j']; exact Sym2.mem_mk_right _ _
      have hvN_sp : prismV j' ∈ (prismSpokeEdge hn j').1 := Sym2.mem_mk_right _ _
      have hneVN : prismBotEdge hn (prevJ j') ≠ prismSpokeEdge hn j' := prismBot_ne_spoke hn _ _
      unfold step RungTransition.isLegal
      dsimp only
      rw [rungStateOf_top (huv_not_both j), rungStateOf_bot (huv_not_both j),
          rungStateOf_top (huv_not_both j'), rungStateOf_bot (huv_not_both j')]
      simp only [uIn, vIn, eUIn, eVIn, spIn, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne]
      refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, rfl⟩, rfl⟩
      · by_cases h : Sum.inr (prismTopEdge hn (prevJ j')) ∈ I
        · right
          have h1 : Sum.inl (prismU j) ∉ I := fun hx => hI _ hx _ h huP_eN
          have h2 : Sum.inr (prismTopEdge hn (prevJ j)) ∉ I := fun he => hI _ he _ h ⟨hneUP, prismU j, huP_eP, huP_eN⟩
          have h3 : Sum.inr (prismSpokeEdge hn j) ∉ I := fun he => hI _ he _ h ⟨hneSpU, prismU j, huP_sp, huP_eN⟩
          simp [h1, h2, h3]
        · exact Or.inl h
      · by_cases h : Sum.inr (prismBotEdge hn (prevJ j')) ∈ I
        · right
          have h1 : Sum.inl (prismV j) ∉ I := fun hy => hI _ hy _ h hvP_eN
          have h2 : Sum.inr (prismBotEdge hn (prevJ j)) ∉ I := fun he => hI _ he _ h ⟨hneVP, prismV j, hvP_eP, hvP_eN⟩
          have h3 : Sum.inr (prismSpokeEdge hn j) ∉ I := fun he => hI _ he _ h ⟨hneSpV, prismV j, hvP_sp, hvP_eN⟩
          simp [h1, h2, h3]
        · exact Or.inl h
      · have huvN := huv_not_both j'
        cases hb : (decide (Sum.inl (prismU j') ∈ I) && decide (Sum.inl (prismV j') ∈ I)) <;>
          simp [uIn, vIn, hb] at huvN ⊢
      · by_cases h : Sum.inr (prismSpokeEdge hn j') ∈ I
        · right
          refine ⟨⟨⟨fun h1 => hI _ h1 _ h ⟨hneUN, prismU j', huN_eN, huN_sp⟩,
                    fun h2 => hI _ h2 _ h ⟨hneVN, prismV j', hvN_eN, hvN_sp⟩⟩,
                  fun h3 => hI _ h3 _ h huN_sp⟩,
                  fun h4 => hI _ h4 _ h hvN_sp⟩
        · exact Or.inl h
      · by_cases h : Sum.inl (prismU j') ∈ I
        · right
          refine ⟨fun h1 => hI _ h _ h1 huN_eN, ?_⟩
          have h1 : Sum.inl (prismU j) ∉ I := fun hx => hI _ hx _ h hadjU
          simp only [h1, ↓reduceIte]; split_ifs <;> decide
        · exact Or.inl h
      · by_cases h : Sum.inl (prismV j') ∈ I
        · right
          refine ⟨fun h1 => hI _ h _ h1 hvN_eN, ?_⟩
          have h1 : Sum.inl (prismV j) ∉ I := fun hy => hI _ hy _ h hadjV
          simp only [h1, ↓reduceIte]; split_ifs <;> decide
        · exact Or.inl h
    have hbij_next : Function.Bijective nextJ := prismNext_bijective (by omega)
    have hsum_delta : ∑ j : Fin n, (step j).delta = I.card := by
      have hreidx : (∑ j : Fin n, (step j).delta) =
          ∑ j : Fin n, ((if eUIn j then 1 else 0) + (if eVIn j then 1 else 0) +
                        (if uIn j then 1 else 0) + (if vIn j then 1 else 0) +
                        (if spIn j then 1 else 0)) :=
        Fintype.sum_bijective nextJ hbij_next _ _ (fun _ => rfl)
      rw [hreidx]
      simp only [Finset.sum_add_distrib]
      rw [card_eq_indepVerts_add_indepEdges]
      have hV_sum : (∑ j : Fin n, if uIn j then 1 else 0) + (∑ j : Fin n, if vIn j then 1 else 0) =
          (indepVerts (PrismGraph n) I).card := by
        rw [indepVerts, Finset.card_filter]
        let eV : Fin n ⊕ Fin n ≃ Fin (2 * n) := {
          toFun := fun s => match s with | Sum.inl j => prismU j | Sum.inr j => prismV j
          invFun := fun x => if h : x.val < n then Sum.inl ⟨x.val, h⟩ else Sum.inr ⟨x.val - n, by omega⟩
          left_inv := by
            rintro (j | j)
            · simp [prismU, j.isLt]
            · have hnot : ¬ (j.val + n < n) := by omega
              dsimp [prismV]; simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
          right_inv := by
            intro x; dsimp only; split_ifs with hx
            · exact Fin.ext rfl
            · exact Fin.ext (by dsimp [prismV]; omega)
        }
        rw [← Fintype.sum_equiv eV (fun s => if Sum.inl (eV s) ∈ I then 1 else 0)
              (fun x => if Sum.inl x ∈ I then 1 else 0) (fun _ => rfl),
            Fintype.sum_sum_type]
        simp [uIn, vIn, eV]
      have hE_sum : (∑ j : Fin n, if eUIn j then 1 else 0) + (∑ j : Fin n, if eVIn j then 1 else 0) +
          (∑ j : Fin n, if spIn j then 1 else 0) = (indepEdges (PrismGraph n) I).card := by
        rw [indepEdges, Finset.card_filter]
        have hprev_inj : Function.Injective prevJ := by
          intro a b h
          have h' : nextJ (prevJ a) = nextJ (prevJ b) := congrArg nextJ h
          dsimp only [nextJ, prevJ] at h'
          rwa [prismNext_prev, prismNext_prev] at h'
        let fE : (Fin n ⊕ Fin n) ⊕ Fin n → (PrismGraph n).edgeSet := fun s =>
          match s with
          | Sum.inl (Sum.inl j) => prismTopEdge hn (prevJ j)
          | Sum.inl (Sum.inr j) => prismBotEdge hn (prevJ j)
          | Sum.inr j => prismSpokeEdge hn j
        have hfE_inj : Function.Injective fE := by
          rintro ((a | a) | a) ((b | b) | b) h
          · exact congrArg (Sum.inl ∘ Sum.inl) (hprev_inj (prismTopEdge_inj hn h))
          · exact absurd h (prismTop_ne_bot hn _ _)
          · exact absurd h (prismTop_ne_spoke hn _ _)
          · exact absurd h.symm (prismTop_ne_bot hn _ _)
          · exact congrArg (Sum.inl ∘ Sum.inr) (hprev_inj (prismBotEdge_inj hn h))
          · exact absurd h (prismBot_ne_spoke hn _ _)
          · exact absurd h.symm (prismTop_ne_spoke hn _ _)
          · exact absurd h.symm (prismBot_ne_spoke hn _ _)
          · exact congrArg Sum.inr (prismSpokeEdge_inj hn h)
        have hfE_bij : Function.Bijective fE := by
          refine (Fintype.bijective_iff_injective_and_card fE).mpr ⟨hfE_inj, ?_⟩
          rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
              card_edgeSet_eq_card_edgeFinset, card_edges_prismGraph hn]
          omega
        let eE := Equiv.ofBijective fE hfE_bij
        rw [← Fintype.sum_equiv eE (fun s => if Sum.inr (eE s) ∈ I then 1 else 0)
              (fun e => if Sum.inr e ∈ I then 1 else 0) (fun _ => rfl),
            Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [eE, Equiv.ofBijective_apply, fE, eUIn, eVIn, spIn, decide_eq_true_eq]
      omega
    have hsum_phi : (∑ j : Fin n, ((step j).src.phi - (step j).dst.phi)) = 0 := by
      change (∑ j : Fin n, ((σ j).phi - (σ (nextJ j)).phi)) = 0
      rw [Finset.sum_sub_distrib]
      have hreidx_phi : (∑ j : Fin n, (σ (nextJ j)).phi) = ∑ j : Fin n, (σ j).phi :=
        Fintype.sum_bijective nextJ hbij_next (fun j => (σ (nextJ j)).phi) (fun j => (σ j).phi) (fun _ => rfl)
      rw [hreidx_phi, sub_self]
    have hsum_w : (∑ j : Fin n, (step j).reducedWeight) = 3 * (I.card : ℤ) - 4 * (n : ℤ) := by
      have hrew : ∀ j : Fin n, (step j).reducedWeight =
          (3 * ((step j).delta : ℤ) - 4) + ((step j).src.phi - (step j).dst.phi) := by
        intro j; unfold RungTransition.reducedWeight; ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, hsum_phi, add_zero, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hcast : (∑ j : Fin n, ((step j).delta : ℤ)) = (I.card : ℤ) := by exact_mod_cast hsum_delta
      rw [hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]; ring
    have hle0 : (3 * (I.card : ℤ) - 4 * (n : ℤ)) ≤ 0 := by
      rw [← hsum_w]
      exact Finset.sum_nonpos fun j _ => legalTransition_reducedWeight_le_zero (step j) (hstep_legal j)
    omega
  · rw [← card_prismSeed hn]
    exact card_le_alphaTotal (PrismGraph n) (prismSeed_isTotalIndep hn)

/-! ## Section 3: Rung-Tile Type-1 Coloring for Every $n \ge 3$, $n \ne 5$ -/

/-- A 5-tuple of colors `(cu, cv, cs, ru, rv)` for rung `j`:
`cu = c(u_j)`, `cv = c(v_j)`, `cs = c(u_j v_j)`, `ru = c(u_j u_{j+1})`, `rv = c(v_j v_{j+1})`. -/
structure RungCol where
  cu : Fin 4
  cv : Fin 4
  cs : Fin 4
  ru : Fin 4
  rv : Fin 4
  deriving DecidableEq

/-- Local compatibility of two consecutive rung colorings `(r1, r2)` checking all total-graph
constraints around rung `j+1` and along the edges joining rung `j` to rung `j+1`. -/
def rungPairOk (r1 r2 : RungCol) : Bool :=
  (r2.cu != r1.ru) && (r2.cu != r2.ru) && (r2.cu != r2.cs) &&
  (r1.ru != r2.ru) && (r1.ru != r2.cs) && (r2.ru != r2.cs) &&
  (r2.cv != r1.rv) && (r2.cv != r2.rv) && (r2.cv != r2.cs) &&
  (r1.rv != r2.rv) && (r1.rv != r2.cs) && (r2.rv != r2.cs) &&
  (r1.cu != r2.cu) && (r1.cv != r2.cv) && (r2.cu != r2.cv)

/-- Tile $T_3$ of length 3 for 4-total coloring prisms. -/
def prismTile3 : Fin 3 → RungCol
  | ⟨0, _⟩ => ⟨0, 1, 3, 2, 0⟩
  | ⟨1, _⟩ => ⟨1, 2, 3, 0, 1⟩
  | ⟨2, _⟩ => ⟨2, 0, 3, 1, 2⟩

/-- Tile $T_4$ of length 4 for 4-total coloring prisms. -/
def prismTile4 : Fin 4 → RungCol
  | ⟨0, _⟩ => ⟨0, 1, 3, 2, 0⟩
  | ⟨1, _⟩ => ⟨3, 2, 1, 0, 3⟩
  | ⟨2, _⟩ => ⟨1, 0, 2, 3, 1⟩
  | ⟨3, _⟩ => ⟨2, 3, 0, 1, 2⟩

theorem prismTiles_internal_and_junctions :
    rungPairOk (prismTile3 0) (prismTile3 1) = true ∧
    rungPairOk (prismTile3 1) (prismTile3 2) = true ∧
    rungPairOk (prismTile4 0) (prismTile4 1) = true ∧
    rungPairOk (prismTile4 1) (prismTile4 2) = true ∧
    rungPairOk (prismTile4 2) (prismTile4 3) = true ∧
    rungPairOk (prismTile3 2) (prismTile3 0) = true ∧
    rungPairOk (prismTile3 2) (prismTile4 0) = true ∧
    rungPairOk (prismTile4 3) (prismTile3 0) = true ∧
    rungPairOk (prismTile4 3) (prismTile4 0) = true := by
  decide

private theorem prismPrev_of_succ_mod {n : ℕ} (hn : 3 ≤ n) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a + 1) % n = b) : prismPrev (by omega) ⟨b, hb⟩ = ⟨a, ha⟩ := by
  apply Fin.ext
  rw [prismPrev_val]; dsimp only
  rw [prism_mod_lt_two_mul (by omega)] at h
  split_ifs at h ⊢ <;> omega

/-- Any cyclic sequence of $n \ge 3$ rung colorings satisfying `rungPairOk` on every consecutive
pair yields a proper 4-total coloring of `PrismGraph n`. -/
theorem prism_four_coloring_of_rungCols {n : ℕ} (hn : 3 ≤ n) (r : Fin n → RungCol)
    (hok : ∀ j : Fin n, rungPairOk (r j) (r (prismNext (by omega) j)) = true) :
    HasProperTotalColoring (PrismGraph n) 4 := by
  let prevJ := prismPrev (n := n) (by omega)
  let nextJ := prismNext (n := n) (by omega)
  have hok' : ∀ j : Fin n, rungPairOk (r (prevJ j)) (r j) = true := fun j => by
    have h := hok (prevJ j); rwa [prismNext_prev] at h
  have hstarU : ∀ j : Fin n,
      (r j).cu ≠ (r (prevJ j)).ru ∧ (r j).cu ≠ (r j).ru ∧ (r j).cu ≠ (r j).cs ∧
      (r (prevJ j)).ru ≠ (r j).ru ∧ (r (prevJ j)).ru ≠ (r j).cs ∧ (r j).ru ≠ (r j).cs := by
    intro j; have h := hok' j; unfold rungPairOk at h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
           h.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.2,
           h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2⟩
  have hstarV : ∀ j : Fin n,
      (r j).cv ≠ (r (prevJ j)).rv ∧ (r j).cv ≠ (r j).rv ∧ (r j).cv ≠ (r j).cs ∧
      (r (prevJ j)).rv ≠ (r j).rv ∧ (r (prevJ j)).rv ≠ (r j).cs ∧ (r j).rv ≠ (r j).cs := by
    intro j; have h := hok' j; unfold rungPairOk at h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact ⟨h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
           h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2⟩
  have hvadj : ∀ j : Fin n,
      (r (prevJ j)).cu ≠ (r j).cu ∧ (r (prevJ j)).cv ≠ (r j).cv ∧ (r j).cu ≠ (r j).cv := by
    intro j; have h := hok' j; unfold rungPairOk at h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact ⟨h.1.1.2, h.1.2, h.2⟩
  let vCol : Fin (2 * n) → Fin 4 := fun x =>
    if hx : x.val < n then (r ⟨x.val, hx⟩).cu else (r ⟨x.val - n, by have := x.isLt; omega⟩).cv
  let eColPair : Fin (2 * n) → Fin (2 * n) → Fin 4 := fun x y =>
    if hx : x.val < n then
      if hy : y.val < n then
        if (x.val + 1) % n = y.val then (r ⟨x.val, hx⟩).ru
        else if (y.val + 1) % n = x.val then (r ⟨y.val, hy⟩).ru
        else 0
      else (r ⟨x.val, hx⟩).cs
    else
      if hy : y.val < n then (r ⟨y.val, hy⟩).cs
      else
        if (x.val - n + 1) % n = y.val - n then (r ⟨x.val - n, by have := x.isLt; omega⟩).rv
        else if (y.val - n + 1) % n = x.val - n then (r ⟨y.val - n, by have := y.isLt; omega⟩).rv
        else 0
  have heSym : ∀ x y : Fin (2 * n), eColPair x y = eColPair y x := by
    intro x y; dsimp only [eColPair]
    have hxlt := x.isLt; have hylt := y.isLt
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · simp only [hx, hy, ↓reduceDIte]
      by_cases h1 : (x.val + 1) % n = y.val <;> by_cases h2 : (y.val + 1) % n = x.val
      · rw [prism_mod_lt_two_mul (by omega)] at h1 h2; split_ifs at h1 h2 <;> omega
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp only [hx, hy, ↓reduceDIte]
      by_cases h1 : (x.val - n + 1) % n = y.val - n <;> by_cases h2 : (y.val - n + 1) % n = x.val - n
      · rw [prism_mod_lt_two_mul (by omega)] at h1 h2; split_ifs at h1 h2 <;> omega
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  have hvv : ∀ x y : Fin (2 * n), (PrismGraph n).Adj x y → vCol x ≠ vCol y := by
    intro x y hadj
    have hxlt := x.isLt; have hylt := y.isLt
    rcases hadj with ⟨_, ⟨hx, hy, h1 | h2⟩ | ⟨hx, hy, h1 | h2⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · dsimp only [vCol]; simp only [hx, hy, ↓reduceDIte]
      have hprev : prevJ ⟨y.val, hy⟩ = ⟨x.val, hx⟩ := prismPrev_of_succ_mod hn hx hy h1
      simpa [hprev] using (hvadj ⟨y.val, hy⟩).1
    · dsimp only [vCol]; simp only [hx, hy, ↓reduceDIte]
      have hprev : prevJ ⟨x.val, hx⟩ = ⟨y.val, hy⟩ := prismPrev_of_succ_mod hn hy hx h2
      have := (hvadj ⟨x.val, hx⟩).1.symm; rwa [hprev] at this
    · dsimp only [vCol]
      have hnx : ¬ (x.val < n) := by omega
      have hny : ¬ (y.val < n) := by omega
      simp only [hnx, hny, ↓reduceDIte]
      have hprev : prevJ ⟨y.val - n, by omega⟩ = ⟨x.val - n, by omega⟩ :=
        prismPrev_of_succ_mod hn (by omega) (by omega) h1
      simpa [hprev] using (hvadj ⟨y.val - n, by omega⟩).2.1
    · dsimp only [vCol]
      have hnx : ¬ (x.val < n) := by omega
      have hny : ¬ (y.val < n) := by omega
      simp only [hnx, hny, ↓reduceDIte]
      have hprev : prevJ ⟨x.val - n, by omega⟩ = ⟨y.val - n, by omega⟩ :=
        prismPrev_of_succ_mod hn (by omega) (by omega) h2
      have := (hvadj ⟨x.val - n, by omega⟩).2.1.symm; rwa [hprev] at this
    · dsimp only [vCol]
      have hny : ¬ (y.val < n) := by omega
      simp only [hx, hny, ↓reduceDIte]
      have heq : (⟨y.val - n, by omega⟩ : Fin n) = ⟨x.val, hx⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]; exact (hvadj ⟨x.val, hx⟩).2.2
    · dsimp only [vCol]
      have hnx : ¬ (x.val < n) := by omega
      simp only [hnx, hy, ↓reduceDIte]
      have heq : (⟨x.val - n, by omega⟩ : Fin n) = ⟨y.val, hy⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]; exact (hvadj ⟨y.val, hy⟩).2.2.symm
  have hve : ∀ w z : Fin (2 * n), (PrismGraph n).Adj w z → vCol w ≠ eColPair w z := by
    intro w z hadj
    have hwlt := w.isLt; have hzlt := z.isLt
    rcases hadj with ⟨_, ⟨hw, hz, h1 | h2⟩ | ⟨hw, hz, h1 | h2⟩ | ⟨hw, hz⟩ | ⟨hz, hw⟩⟩
    · dsimp only [vCol, eColPair]; simp only [hw, hz, h1, ↓reduceDIte, ↓reduceIte]
      exact (hstarU ⟨w.val, hw⟩).2.1
    · dsimp only [vCol, eColPair]; simp only [hw, hz, ↓reduceDIte]
      have hnot1 : (w.val + 1) % n ≠ z.val := by
        intro h1; rw [prism_mod_lt_two_mul (by omega)] at h1 h2; split_ifs at h1 h2 <;> omega
      simp only [hnot1, h2, ↓reduceIte]
      have hprev : prevJ ⟨w.val, hw⟩ = ⟨z.val, hz⟩ := prismPrev_of_succ_mod hn hz hw h2
      rw [← hprev]; exact (hstarU ⟨w.val, hw⟩).1
    · dsimp only [vCol, eColPair]
      have hnw : ¬ (w.val < n) := by omega
      have hnz : ¬ (z.val < n) := by omega
      simp only [hnw, hnz, h1, ↓reduceDIte, ↓reduceIte]
      exact (hstarV ⟨w.val - n, by omega⟩).2.1
    · dsimp only [vCol, eColPair]
      have hnw : ¬ (w.val < n) := by omega
      have hnz : ¬ (z.val < n) := by omega
      simp only [hnw, hnz, ↓reduceDIte]
      have hnot1 : (w.val - n + 1) % n ≠ z.val - n := by
        intro h1; rw [prism_mod_lt_two_mul (by omega)] at h1 h2; split_ifs at h1 h2 <;> omega
      simp only [hnot1, h2, ↓reduceIte]
      have hprev : prevJ ⟨w.val - n, by omega⟩ = ⟨z.val - n, by omega⟩ :=
        prismPrev_of_succ_mod hn (by omega) (by omega) h2
      rw [← hprev]; exact (hstarV ⟨w.val - n, by omega⟩).1
    · dsimp only [vCol, eColPair]
      have hnz : ¬ (z.val < n) := by omega
      simp only [hw, hnz, ↓reduceDIte]
      exact (hstarU ⟨w.val, hw⟩).2.2.1
    · dsimp only [vCol, eColPair]
      have hnw : ¬ (w.val < n) := by omega
      simp only [hnw, hz, ↓reduceDIte]
      have heq : (⟨w.val - n, by omega⟩ : Fin n) = ⟨z.val, hz⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]; exact (hstarV ⟨z.val, hz⟩).2.2.1
  have hee : ∀ w a b : Fin (2 * n), (PrismGraph n).Adj w a → (PrismGraph n).Adj w b → a ≠ b →
      eColPair w a ≠ eColPair w b := by
    intro w a b hwa hwb hab
    have hwlt := w.isLt; have halt := a.isLt; have hblt := b.isLt
    by_cases hw : w.val < n
    · let j : Fin n := ⟨w.val, hw⟩
      have hclass : ∀ z : Fin (2 * n), (PrismGraph n).Adj w z →
          (z = prismU (nextJ j) ∧ eColPair w z = (r j).ru) ∨
          (z = prismU (prevJ j) ∧ eColPair w z = (r (prevJ j)).ru) ∨
          (z = prismV j ∧ eColPair w z = (r j).cs) := by
        intro z hz; have hzlt := z.isLt
        rcases hz with ⟨_, ⟨_, hz1, h1 | h2⟩ | ⟨hw2, _, _⟩ | ⟨_, hz3⟩ | ⟨hz4, hw4⟩⟩
        · left; refine ⟨Fin.ext (by dsimp [prismU, nextJ, j]; exact h1.symm), ?_⟩
          dsimp only [eColPair]; simp only [hw, hz1, h1, ↓reduceDIte, ↓reduceIte]; rfl
        · right; left
          have hprev : prevJ j = ⟨z.val, hz1⟩ := prismPrev_of_succ_mod hn hz1 hw h2
          refine ⟨Fin.ext (by dsimp [prismU]; rw [hprev]), ?_⟩
          dsimp only [eColPair]; simp only [hw, hz1, ↓reduceDIte]
          have hnot1 : (w.val + 1) % n ≠ z.val := by
            intro h1; rw [prism_mod_lt_two_mul (by omega)] at h1 h2; split_ifs at h1 h2 <;> omega
          simp only [hnot1, h2, ↓reduceIte, hprev]
        · omega
        · right; right; refine ⟨Fin.ext (by dsimp [prismV, j]; exact hz3), ?_⟩
          have hnz : ¬ (z.val < n) := by omega
          dsimp only [eColPair]; simp only [hw, hnz, ↓reduceDIte]; rfl
        · omega
      rcases hclass a hwa with ⟨ha, hca⟩ | ⟨ha, hca⟩ | ⟨ha, hca⟩ <;>
      rcases hclass b hwb with ⟨hb, hcb⟩ | ⟨hb, hcb⟩ | ⟨hb, hcb⟩
      · exact absurd (ha.trans hb.symm) hab
      · rw [hca, hcb]; exact (hstarU j).2.2.2.1.symm
      · rw [hca, hcb]; exact (hstarU j).2.2.2.2.2
      · rw [hca, hcb]; exact (hstarU j).2.2.2.1
      · exact absurd (ha.trans hb.symm) hab
      · rw [hca, hcb]; exact (hstarU j).2.2.2.2.1
      · rw [hca, hcb]; exact (hstarU j).2.2.2.2.2.symm
      · rw [hca, hcb]; exact (hstarU j).2.2.2.2.1.symm
      · exact absurd (ha.trans hb.symm) hab
    · let j : Fin n := ⟨w.val - n, by omega⟩
      have hclass : ∀ z : Fin (2 * n), (PrismGraph n).Adj w z →
          (z = prismV (nextJ j) ∧ eColPair w z = (r j).rv) ∨
          (z = prismV (prevJ j) ∧ eColPair w z = (r (prevJ j)).rv) ∨
          (z = prismU j ∧ eColPair w z = (r j).cs) := by
        intro z hz; have hzlt := z.isLt
        rcases hz with ⟨_, ⟨hw1, _, _⟩ | ⟨_, hz2, h1 | h2⟩ | ⟨hw3, _⟩ | ⟨hz4, hw4⟩⟩
        · omega
        · left; refine ⟨Fin.ext (by dsimp [prismV, nextJ, prismNext, j]; rw [h1]; omega), ?_⟩
          have hnz : ¬ (z.val < n) := by omega
          dsimp only [eColPair]; simp only [hw, hnz, h1, ↓reduceDIte, ↓reduceIte]; rfl
        · right; left
          have hprev : prevJ j = ⟨z.val - n, by omega⟩ :=
            prismPrev_of_succ_mod hn (by omega) (by omega) h2
          refine ⟨Fin.ext (by dsimp [prismV]; rw [hprev]; dsimp only; omega), ?_⟩
          have hnz : ¬ (z.val < n) := by omega
          dsimp only [eColPair]; simp only [hw, hnz, ↓reduceDIte]
          have hnot1 : (w.val - n + 1) % n ≠ z.val - n := by
            intro h1; rw [prism_mod_lt_two_mul (by omega)] at h1 h2; split_ifs at h1 h2 <;> omega
          simp only [hnot1, h2, ↓reduceIte, hprev]
        · omega
        · right; right
          have hzj : (⟨z.val, hz4⟩ : Fin n) = j := Fin.ext (by dsimp [j]; omega)
          refine ⟨Fin.ext (by dsimp [prismU, j]; omega), ?_⟩
          dsimp only [eColPair]; simp only [hw, hz4, ↓reduceDIte, hzj]
      rcases hclass a hwa with ⟨ha, hca⟩ | ⟨ha, hca⟩ | ⟨ha, hca⟩ <;>
      rcases hclass b hwb with ⟨hb, hcb⟩ | ⟨hb, hcb⟩ | ⟨hb, hcb⟩
      · exact absurd (ha.trans hb.symm) hab
      · rw [hca, hcb]; exact (hstarV j).2.2.2.1.symm
      · rw [hca, hcb]; exact (hstarV j).2.2.2.2.2
      · rw [hca, hcb]; exact (hstarV j).2.2.2.1
      · exact absurd (ha.trans hb.symm) hab
      · rw [hca, hcb]; exact (hstarV j).2.2.2.2.1
      · rw [hca, hcb]; exact (hstarV j).2.2.2.2.2.symm
      · rw [hca, hcb]; exact (hstarV j).2.2.2.2.1.symm
      · exact absurd (ha.trans hb.symm) hab
  let eCol : (PrismGraph n).edgeSet → Fin 4 := fun e => Sym2.lift ⟨eColPair, heSym⟩ e.1
  refine ⟨fun x => match x with | Sum.inl v => vCol v | Sum.inr e => eCol e, ?_⟩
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
        · change vCol u ≠ eColPair a b; rw [h, heSym a b]; exact hve b a ((PrismGraph n).adj_comm a b |>.mp hes)
  | inr e₁ =>
    cases y with
    | inl u =>
      rcases e₁ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hadj with h | h
        · rw [h]; exact (hve a b hes).symm
        · change eColPair a b ≠ vCol u; rw [h, heSym a b]; exact (hve b a ((PrismGraph n).adj_comm a b |>.mp hes)).symm
    | inr e₂ =>
      rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
      induction es₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction es₂ using Sym2.ind with
        | _ a₂ b₂ =>
          obtain ⟨hne, w, hw1, hw2⟩ := hadj
          have hne_sym : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
          change eColPair a₁ b₁ ≠ eColPair a₂ b₂
          rcases Sym2.mem_iff.mp hw1 with h1 | h1 <;> rcases Sym2.mem_iff.mp hw2 with h2 | h2
          · rw [← h1] at hes₁ hne_sym ⊢; rw [← h2] at hes₂ hne_sym ⊢
            exact hee w b₁ b₂ hes₁ hes₂ (fun h => hne_sym (by rw [h]))
          · rw [← h1] at hes₁ hne_sym ⊢; rw [← h2] at hes₂ hne_sym ⊢
            rw [heSym a₂ w]
            exact hee w b₁ a₂ hes₁ ((PrismGraph n).adj_comm a₂ w |>.mp hes₂) (fun h => hne_sym (by rw [h, Sym2.eq_swap]))
          · rw [← h1] at hes₁ hne_sym ⊢; rw [← h2] at hes₂ hne_sym ⊢
            rw [heSym a₁ w]
            exact hee w a₁ b₂ ((PrismGraph n).adj_comm a₁ w |>.mp hes₁) hes₂ (fun h => hne_sym (by rw [h, Sym2.eq_swap]))
          · rw [← h1] at hes₁ hne_sym ⊢; rw [← h2] at hes₂ hne_sym ⊢
            rw [heSym a₁ w, heSym a₂ w]
            exact hee w a₁ a₂ ((PrismGraph n).adj_comm a₁ w |>.mp hes₁) ((PrismGraph n).adj_comm a₂ w |>.mp hes₂)
              (fun h => hne_sym (by rw [h]))

/-- Every prism $Y_n$ with $n \ge 3$ and $n \ne 5$ is Type 1 ($\chi''(Y_n) = 4$). -/
theorem prism_type1_of_ne_five {n : ℕ} (hn : 3 ≤ n) (hne5 : n ≠ 5) :
    IsType1 (PrismGraph n) := by
  rw [IsType1, prismGraph_maxDegree hn]
  let b := n % 3
  let a := (n - 4 * b) / 3
  have h3a4b : 3 * a + 4 * b = n := by dsimp [a, b]; omega
  let r : Fin n → RungCol := fun j =>
    if j.val < 3 * a then prismTile3 ⟨j.val % 3, Nat.mod_lt _ (by omega)⟩
    else prismTile4 ⟨(j.val - 3 * a) % 4, Nat.mod_lt _ (by omega)⟩
  have hT := prismTiles_internal_and_junctions
  refine prism_four_coloring_of_rungCols hn r fun j => ?_
  have hj := j.isLt
  have hnj : (prismNext (by omega) j).val = if j.val + 1 < n then j.val + 1 else 0 := prismNext_val (by omega) j
  by_cases h1 : j.val < 3 * a
  · by_cases h2 : j.val + 1 < 3 * a
    · have hlt_n : j.val + 1 < n := by omega
      have hr1 : r j = prismTile3 ⟨j.val % 3, Nat.mod_lt _ (by omega)⟩ := by simp [r, h1]
      have hr2 : r (prismNext (by omega) j) = prismTile3 ⟨(j.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ := by
        simp only [r, hnj, hlt_n, ↓reduceIte, h2]
      rw [hr1, hr2]
      have hm : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
      rcases hm with hm | hm | hm
      · have hm1 : (j.val + 1) % 3 = 1 := by omega
        simp only [hm, hm1]; exact hT.1
      · have hm1 : (j.val + 1) % 3 = 2 := by omega
        simp only [hm, hm1]; exact hT.2.1
      · have hm1 : (j.val + 1) % 3 = 0 := by omega
        simp only [hm, hm1]; exact hT.2.2.2.2.2.1
    · have hjm : j.val % 3 = 2 := by omega
      have hr1 : r j = prismTile3 2 := by simp only [r, h1, ↓reduceIte, hjm]; rfl
      rw [hr1]
      by_cases hlt_n : j.val + 1 < n
      · have hr2 : r (prismNext (by omega) j) = prismTile4 0 := by
          simp only [r, hnj, hlt_n, ↓reduceIte, h2]
          have hz : (j.val + 1 - 3 * a) % 4 = 0 := by omega
          simp only [hz]; rfl
        rw [hr2]; exact hT.2.2.2.2.2.2.1
      · have h0lt : 0 < 3 * a := by omega
        have hr2 : r (prismNext (by omega) j) = prismTile3 0 := by
          simp only [r, hnj, hlt_n, ↓reduceIte, h0lt]; rfl
        rw [hr2]; exact hT.2.2.2.2.2.1
  · by_cases hlt_n : j.val + 1 < n
    · have h2 : ¬ (j.val + 1 < 3 * a) := by omega
      have hr1 : r j = prismTile4 ⟨(j.val - 3 * a) % 4, Nat.mod_lt _ (by omega)⟩ := by simp [r, h1]
      have hr2 : r (prismNext (by omega) j) = prismTile4 ⟨(j.val + 1 - 3 * a) % 4, Nat.mod_lt _ (by omega)⟩ := by
        simp only [r, hnj, hlt_n, ↓reduceIte, h2]
      rw [hr1, hr2]
      have hm : (j.val - 3 * a) % 4 = 0 ∨ (j.val - 3 * a) % 4 = 1 ∨
                (j.val - 3 * a) % 4 = 2 ∨ (j.val - 3 * a) % 4 = 3 := by omega
      rcases hm with hm | hm | hm | hm
      · have hm1 : (j.val + 1 - 3 * a) % 4 = 1 := by omega
        simp only [hm, hm1]; exact hT.2.2.1
      · have hm1 : (j.val + 1 - 3 * a) % 4 = 2 := by omega
        simp only [hm, hm1]; exact hT.2.2.2.1
      · have hm1 : (j.val + 1 - 3 * a) % 4 = 3 := by omega
        simp only [hm, hm1]; exact hT.2.2.2.2.1
      · have hm1 : (j.val + 1 - 3 * a) % 4 = 0 := by omega
        simp only [hm, hm1]; exact hT.2.2.2.2.2.2.2.2
    · have hjm : (j.val - 3 * a) % 4 = 3 := by omega
      have hr1 : r j = prismTile4 3 := by simp only [r, h1, ↓reduceIte, hjm]; rfl
      rw [hr1]
      by_cases ha0 : 0 < 3 * a
      · have hr2 : r (prismNext (by omega) j) = prismTile3 0 := by
          simp only [r, hnj, hlt_n, ↓reduceIte, ha0]; rfl
        rw [hr2]; exact hT.2.2.2.2.2.2.2.1
      · have hr2 : r (prismNext (by omega) j) = prismTile4 0 := by
          simp only [r, hnj, hlt_n, ↓reduceIte, ha0]
          have hz : (0 - 3 * a) % 4 = 0 := by omega
          simp only [hz]; rfl
        rw [hr2]; exact hT.2.2.2.2.2.2.2.2

/-- Exact fractional total chromatic number $\chi_f''(Y_n) = 4$ for every $n \ge 3$, $n \ne 5$. -/
theorem prism_fracTotalEq_four_of_ne_five {n : ℕ} (hn : 3 ≤ n) (hne5 : n ≠ 5) :
    FracTotalEq (PrismGraph n) 4 := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, fun P => ?_⟩
  · have h1 := prism_type1_of_ne_five hn hne5
    rw [IsType1, prismGraph_maxDegree hn] at h1
    obtain ⟨P, hP⟩ := exists_frac_of_hasProperTotalColoring (PrismGraph n) h1
    exact ⟨P, by rw [hP]; norm_num⟩
  · have h := regular_fractional_ge (PrismGraph n) (prismGraph_isRegularOfDegree hn) P
    norm_num at h; exact h

/-- Exact total chromatic number predicate: `k` colors suffice and no `m < k` colors suffice. -/
def ChiTotalEq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Prop :=
  HasProperTotalColoring G k ∧ ∀ m : ℕ, m < k → ¬ HasProperTotalColoring G m

theorem chiTotalEq_of_isType1 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : IsType1 G) :
    ChiTotalEq G (G.maxDegree + 1) :=
  ⟨h, fun m hm hc => by have := maxDegree_add_one_le_of_totalColoring G hc; omega⟩

theorem chiTotalEq_of_isType2 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : IsType2 G) :
    ChiTotalEq G (G.maxDegree + 2) := by
  refine ⟨h.2, fun m hm hc => ?_⟩
  have hge := maxDegree_add_one_le_of_totalColoring G hc
  have hmeq : m = G.maxDegree + 1 := by omega
  subst hmeq
  exact h.1 hc

/-- **Paper Theorem `thm:prism` (Prisms $Y_n = C_n \square K_2$)**:
For every $n \ge 3$:
1. $\alpha_T(Y_n) = \lfloor 4n / 3 \rfloor$;
2. If $n \ne 5$, then $\chi_f''(Y_n) = 4$, $\chi''(Y_n) = 4$, and $Y_n$ is Type 1;
3. For $n = 5$, $\chi_f''(Y_5) = 25/6$, $\chi''(Y_5) = 5$, and $Y_5$ is Type 2;
4. In particular, $\lceil \chi_f''(Y_n) \rceil = \chi''(Y_n)$ for every $n \ge 3$. -/
theorem paper_prism {n : ℕ} (hn : 3 ≤ n) :
    alphaTotal (PrismGraph n) = (4 * n) / 3 ∧
    (n ≠ 5 → FracTotalEq (PrismGraph n) 4 ∧ ChiTotalEq (PrismGraph n) 4 ∧ IsType1 (PrismGraph n)) ∧
    (n = 5 → FracTotalEq (PrismGraph n) (25 / 6) ∧ ChiTotalEq (PrismGraph n) 5 ∧ IsType2 (PrismGraph n)) ∧
    (∃ (q : ℚ) (k : ℕ), FracTotalEq (PrismGraph n) q ∧ ChiTotalEq (PrismGraph n) k ∧ ⌈q⌉ = (k : ℤ)) := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have hne : n ≠ 5 → FracTotalEq (PrismGraph n) 4 ∧ ChiTotalEq (PrismGraph n) 4 ∧ IsType1 (PrismGraph n) := by
    intro hne5
    have ht1 := prism_type1_of_ne_five hn hne5
    have hchi := chiTotalEq_of_isType1 (PrismGraph n) ht1
    rw [prismGraph_maxDegree hn] at hchi
    exact ⟨prism_fracTotalEq_four_of_ne_five hn hne5, hchi, ht1⟩
  have heq5 : n = 5 → FracTotalEq (PrismGraph n) (25 / 6) ∧ ChiTotalEq (PrismGraph n) 5 ∧ IsType2 (PrismGraph n) := by
    rintro rfl
    change FracTotalEq PrismL10 (25 / 6) ∧ ChiTotalEq PrismL10 5 ∧ IsType2 PrismL10
    have hw := prismL10_stratum_iii_witness
    have hchi := chiTotalEq_of_isType2 PrismL10 hw.2.2.2.2.2.2
    rw [prismL10_maxDegree] at hchi
    exact ⟨hw.2.2.2.2.2.1, hchi, hw.2.2.2.2.2.2⟩
  refine ⟨prism_alphaTotal_eq hn, hne, heq5, ?_⟩
  by_cases h5 : n = 5
  · obtain ⟨hf, hc, _⟩ := heq5 h5
    exact ⟨25 / 6, 5, hf, hc, by norm_num⟩
  · obtain ⟨hf, hc, _⟩ := hne h5
    exact ⟨4, 4, hf, hc, by norm_num⟩

end VizingTotal
