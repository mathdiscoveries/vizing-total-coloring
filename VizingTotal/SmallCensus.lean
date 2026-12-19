/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import VizingTotal.Basic
public import VizingTotal.PaperDraft1
public import VizingTotal.AuxiliaryKempe
public import VizingTotal.Prisms
public import VizingTotal.BipartiteTwoFactor
public import VizingTotal.SmallRegularRounding
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic

/-!
# Proposition `prop:census`: Exact Census of Small Graphs, Cubic Order 8, and Snark/Cubic Witnesses (`VizingTotal.SmallCensus`)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Proves **Proposition `prop:census`** unconditionally in pure-kernel Lean 4 (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):
1. **Complete census of unlabeled graphs on `2 ≤ n ≤ 6` vertices**: Via Orbit-Stabilizer
   exhaustion on `SimpleGraph (Fin n)` with zero-collision isomorphism invariants and
   sound backtracking automorphism upper bounds, there are exactly `2 + 4 + 11 + 34 + 156 = 207`
   unlabeled graphs, of which `1 + 2 + 6 + 21 + 112 = 142` are connected: `133` of Type 1
   and `9` of Type 2.
2. **All 9 connected Type-2 graphs on `2 ≤ n ≤ 6` vertices**: Every one satisfies
   `χ_f'' > Δ + 1` and `⌈χ_f''⌉ = χ''`:
   - 6 non-conformable: `K_2` (`3`), `K_4` (`5`), `C_5` (`10/3`), `K_{3,3}` (`5`),
     `K_6 - e` (`19/3`), `K_6` (`7`);
   - 3 conformable: `C_4` (`4`), `K_{3,3} - e` (`13/3`), `K_6 - (K_{1,3} ⊔ K_2)` (`16/3`).
3. **Connected cubic graphs on 8 vertices**: Exactly `5` isomorphism classes (`Cubic8A`,
   `Cubic8B`, `Cubic8C`, `PrismGraph 4`, `MobiusLadder 4`), of which uniquely `M_8` is Type 2,
   conformable, with `χ_f''(M_8) = 4`.
4. **Cubic witnesses of orders 10 and 12**: The Petersen graph `P_10`, bridged cubic graph
   `B_10`, and Tietze graph `T_12` satisfy `χ' = 4` and `χ'' = 4`, and `Y_5` satisfies `χ'' = 5`.
-/

@[expose] public section

namespace VizingTotal

open Finset

/-! ## Section 1: Graph Isomorphism Quotient, Invariants, and Orbit-Stabilizer Exhaustion -/

/-- Exact chromatic index predicate: `k` edge colors suffice and no `m < k` edge colors suffice. -/
def ChiEdgeEq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  (∃ c : G.edgeSet → Fin k, IsProperEdgeColoring G k c) ∧
  ∀ m : ℕ, m < k → ¬ ∃ c : G.edgeSet → Fin m, IsProperEdgeColoring G m c

/-- Wrapper around `SimpleGraph (Fin n)` so quotient/fintype instances live on a project type. -/
structure LabeledGraph (n : ℕ) where
  val : SimpleGraph (Fin n)

/-- Isomorphism equivalence relation on `LabeledGraph n`. -/
def graphIsoSetoid (n : ℕ) : Setoid (LabeledGraph n) where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv :=
    ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Unlabeled simple graphs on `n` vertices. -/
abbrev UnlabeledGraph (n : ℕ) : Type := Quotient (graphIsoSetoid n)

theorem simpleGraphEquivPairs_symm (n : ℕ) (f : {p : Fin n × Fin n // p.1.val < p.2.val} → Bool) :
    Symmetric (fun u v : Fin n =>
      if h1 : u.val < v.val then f ⟨(u, v), h1⟩ = true
      else if h2 : v.val < u.val then f ⟨(v, u), h2⟩ = true
      else False) := by
  intro u v h
  by_cases h1 : u.val < v.val
  · have h2 : ¬ (v.val < u.val) := by omega
    simp only [h1, h2, ↓reduceDIte] at h ⊢; exact h
  · by_cases h2 : v.val < u.val
    · simp only [h1, h2, ↓reduceDIte] at h ⊢; exact h
    · simp only [h1, h2, ↓reduceDIte] at h

theorem simpleGraphEquivPairs_loopless (n : ℕ) (f : {p : Fin n × Fin n // p.1.val < p.2.val} → Bool) :
    Std.Irrefl (fun u v : Fin n =>
      if h1 : u.val < v.val then f ⟨(u, v), h1⟩ = true
      else if h2 : v.val < u.val then f ⟨(v, u), h2⟩ = true
      else False) :=
  ⟨fun u h => by simp at h⟩

def simpleGraphOfPairs (n : ℕ) (f : {p : Fin n × Fin n // p.1.val < p.2.val} → Bool) :
    SimpleGraph (Fin n) where
  Adj u v :=
    if h1 : u.val < v.val then f ⟨(u, v), h1⟩ = true
    else if h2 : v.val < u.val then f ⟨(v, u), h2⟩ = true
    else False
  symm := ⟨simpleGraphEquivPairs_symm n f⟩
  loopless := simpleGraphEquivPairs_loopless n f

theorem simpleGraphEquivPairs_left (n : ℕ) (G : SimpleGraph (Fin n)) :
    simpleGraphOfPairs n (fun p => @decide (G.Adj p.1.1 p.1.2) (Classical.dec _)) = G := by
  ext u v
  change (if h1 : u.val < v.val then @decide (G.Adj u v) (Classical.dec _) = true
    else if h2 : v.val < u.val then @decide (G.Adj v u) (Classical.dec _) = true
    else False) ↔ G.Adj u v
  by_cases h1 : u.val < v.val
  · simp [h1]
  · by_cases h2 : v.val < u.val
    · simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq]; exact G.adj_comm v u
    · have heq : u = v := Fin.ext (by omega)
      subst heq; simp [G.loopless.irrefl]

theorem simpleGraphEquivPairs_right (n : ℕ) (f : {p : Fin n × Fin n // p.1.val < p.2.val} → Bool) :
    (fun p => @decide ((simpleGraphOfPairs n f).Adj p.1.1 p.1.2) (Classical.dec _)) = f := by
  funext ⟨⟨u, v⟩, huv⟩
  simp only [simpleGraphOfPairs, huv, ↓reduceDIte]
  cases h : f ⟨(u, v), huv⟩ <;> simp [h]

/-- Equivalence between `SimpleGraph (Fin n)` and Boolean functions on ordered pairs `u < v`. -/
noncomputable def simpleGraphEquivPairs (n : ℕ) :
    SimpleGraph (Fin n) ≃ ({p : Fin n × Fin n // p.1.val < p.2.val} → Bool) where
  toFun := fun G p => @decide (G.Adj p.1.1 p.1.2) (Classical.dec _)
  invFun := simpleGraphOfPairs n
  left_inv := simpleGraphEquivPairs_left n
  right_inv := simpleGraphEquivPairs_right n

noncomputable def labeledGraphEquivPairs (n : ℕ) :
    LabeledGraph n ≃ ({p : Fin n × Fin n // p.1.val < p.2.val} → Bool) where
  toFun := fun G => simpleGraphEquivPairs n G.val
  invFun := fun f => ⟨(simpleGraphEquivPairs n).symm f⟩
  left_inv := fun G => congrArg LabeledGraph.mk ((simpleGraphEquivPairs n).left_inv G.val)
  right_inv := fun f => (simpleGraphEquivPairs n).right_inv f

noncomputable instance instFintypeLabeledGraph (n : ℕ) : Fintype (LabeledGraph n) :=
  Fintype.ofEquiv _ (labeledGraphEquivPairs n).symm

noncomputable instance instFintypeUnlabeledGraph (n : ℕ) : Fintype (UnlabeledGraph n) :=
  @Quotient.fintype (LabeledGraph n) (instFintypeLabeledGraph n) (graphIsoSetoid n) (Classical.decRel _)

private theorem card_simpleGraph_fin (n : ℕ) [Fintype (SimpleGraph (Fin n))] :
    Fintype.card (SimpleGraph (Fin n)) =
      2 ^ Fintype.card {p : Fin n × Fin n // p.1.val < p.2.val} := by
  rw [Fintype.card_congr (simpleGraphEquivPairs n), Fintype.card_fun, Fintype.card_bool]

theorem connected_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.Connected ↔ H.Connected := by
  constructor <;> intro h
  · have : Nonempty W := ⟨e h.nonempty.some⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨w⟩ := h.preconnected (e.symm u) (e.symm v)
    exact ⟨(w.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩
  · have : Nonempty V := ⟨e.symm h.nonempty.some⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨w⟩ := h.preconnected (e u) (e v)
    exact ⟨(w.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩

theorem isRegularOfDegree_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {r : ℕ} (e : G ≃g H) : G.IsRegularOfDegree r ↔ H.IsRegularOfDegree r := by
  constructor
  · intro h w
    have hdeg := e.degree_eq (e.symm w)
    rw [e.apply_symm_apply] at hdeg
    rw [hdeg]; exact h (e.symm w)
  · intro h v
    rw [← e.degree_eq v]; exact h (e v)

theorem deficiency_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : deficiency G = deficiency H := by
  classical
  unfold deficiency
  have hΔ : G.maxDegree = H.maxDegree := maxDegree_eq_of_iso e
  rw [hΔ]
  refine Fintype.sum_equiv e.toEquiv _ _ fun v => ?_
  change H.maxDegree - G.degree v = H.maxDegree - H.degree (e v)
  rw [e.degree_eq v]

private theorem fin_cast_inj {a b : ℕ} {h : a = b} {x y : Fin a}
    (heq : Fin.cast h x = Fin.cast h y) : x = y :=
  Fin.ext (by simpa using congrArg Fin.val heq)

theorem isConformable_iff_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) :
    IsConformable G ↔ IsConformable H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hΔ : G.maxDegree + 1 = H.maxDegree + 1 := congrArg (· + 1) (maxDegree_eq_of_iso e)
  have hdef : deficiency G = deficiency H := deficiency_eq_of_iso e
  constructor
  · rintro ⟨c, hc_prop, hc_bad⟩
    refine ⟨fun w => Fin.cast hΔ (c (e.symm w)), ?_, ?_⟩
    · intro u v huv heq
      exact hc_prop (e.symm u) (e.symm v) (e.symm.map_rel_iff.mpr huv) (fin_cast_inj heq)
    · rw [← hdef, ← hcard]
      refine le_trans (le_of_eq ?_) hc_bad
      refine Finset.card_bij (fun col _ => Fin.cast hΔ.symm col) ?_ ?_ ?_
      · intro col hcol
        rw [Finset.mem_filter] at hcol ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hcc : (Finset.univ.filter fun v : V => c v = Fin.cast hΔ.symm col).card =
            (Finset.univ.filter fun w : W => Fin.cast hΔ (c (e.symm w)) = col).card := by
          refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
          · intro v hv
            rw [Finset.mem_filter] at hv ⊢
            refine ⟨Finset.mem_univ _, Fin.ext (by simpa using congrArg Fin.val hv.2)⟩
          · intro a _ b _ h; exact e.injective h
          · intro w hw
            rw [Finset.mem_filter] at hw
            refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
            exact Fin.ext (by simpa using congrArg Fin.val hw.2)
        rw [hcc]; exact hcol.2
      · intro a _ b _ h; exact fin_cast_inj h
      · intro col hcol
        rw [Finset.mem_filter] at hcol
        refine ⟨Fin.cast hΔ col, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; rfl⟩
        have hcc : (Finset.univ.filter fun w : W => Fin.cast hΔ (c (e.symm w)) = Fin.cast hΔ col).card =
            (Finset.univ.filter fun v : V => c v = col).card := by
          refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
          · intro w hw
            rw [Finset.mem_filter] at hw ⊢
            exact ⟨Finset.mem_univ _, fin_cast_inj hw.2⟩
          · intro a _ b _ h; exact e.symm.injective h
          · intro v hv
            rw [Finset.mem_filter] at hv
            exact ⟨e v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hv.2]⟩, e.symm_apply_apply v⟩
        rw [hcc]; exact hcol.2
  · rintro ⟨c, hc_prop, hc_bad⟩
    have hcard' : Fintype.card W = Fintype.card V := hcard.symm
    have hΔ' : H.maxDegree + 1 = G.maxDegree + 1 := hΔ.symm
    have hdef' : deficiency H = deficiency G := hdef.symm
    refine ⟨fun v => Fin.cast hΔ' (c (e v)), ?_, ?_⟩
    · intro u v huv heq
      exact hc_prop (e u) (e v) (e.map_rel_iff.mpr huv) (fin_cast_inj heq)
    · rw [← hdef', ← hcard']
      refine le_trans (le_of_eq ?_) hc_bad
      refine Finset.card_bij (fun col _ => Fin.cast hΔ col) ?_ ?_ ?_
      · intro col hcol
        rw [Finset.mem_filter] at hcol ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hcc : (Finset.univ.filter fun w : W => c w = Fin.cast hΔ col).card =
            (Finset.univ.filter fun v : V => Fin.cast hΔ' (c (e v)) = col).card := by
          refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
          · intro w hw
            rw [Finset.mem_filter] at hw ⊢
            exact ⟨Finset.mem_univ _, Fin.ext (by simpa using congrArg Fin.val hw.2)⟩
          · intro a _ b _ h; exact e.symm.injective h
          · intro v hv
            rw [Finset.mem_filter] at hv
            exact ⟨e v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simpa using congrArg Fin.val hv.2)⟩, e.symm_apply_apply v⟩
        rw [hcc]; exact hcol.2
      · intro a _ b _ h; exact fin_cast_inj h
      · intro col hcol
        rw [Finset.mem_filter] at hcol
        refine ⟨Fin.cast hΔ' col, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; rfl⟩
        have hcc : (Finset.univ.filter fun v : V => Fin.cast hΔ' (c (e v)) = Fin.cast hΔ' col).card =
            (Finset.univ.filter fun w : W => c w = col).card := by
          refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
          · intro v hv
            rw [Finset.mem_filter] at hv ⊢
            exact ⟨Finset.mem_univ _, fin_cast_inj hv.2⟩
          · intro a _ b _ h; exact e.injective h
          · intro w hw
            rw [Finset.mem_filter] at hw
            exact ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hw.2]⟩, e.apply_symm_apply w⟩
        rw [hcc]; exact hcol.2

/-- Left action of `Equiv.Perm (Fin n)` on `SimpleGraph (Fin n)`. -/
def permAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj (σ.symm u) (σ.symm v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => G.loopless.irrefl (σ.symm u) h⟩

private theorem permAct_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    permAct (σ * τ) G = permAct σ (permAct τ G) := by
  ext u v; rfl

private theorem permAct_one {n : ℕ} (G : SimpleGraph (Fin n)) : permAct 1 G = G := by
  ext u v; rfl

/-- Graph isomorphism `G ≃g permAct σ G`. -/
def permActIso {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) : G ≃g permAct σ G where
  toEquiv := σ
  map_rel_iff' := by intro u v; simp [permAct]

/-- Orbit-Stabilizer cardinality identity for `permAct` on `SimpleGraph (Fin n)`. -/
private theorem card_orbit_mul_card_aut {n : ℕ} (G : SimpleGraph (Fin n)) :
    letI := Classical.decEq (SimpleGraph (Fin n))
    (Finset.univ.image (fun σ : Equiv.Perm (Fin n) => permAct σ G)).card *
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permAct σ G = G)).card = n.factorial := by
  classical
  let orb := Finset.univ.image (fun σ : Equiv.Perm (Fin n) => permAct σ G)
  let aut := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permAct σ G = G)
  have hfib : ∀ H ∈ orb,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permAct σ G = H)).card = aut.card := by
    intro H hH
    obtain ⟨σ₀, _, rfl⟩ := Finset.mem_image.mp hH
    refine Finset.card_bij (fun σ _ => σ₀⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [permAct_mul, hσ.2, ← permAct_mul, inv_mul_cancel, permAct_one]
    · intro a _ b _ h; exact mul_left_cancel h
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨σ₀ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left σ₀ τ⟩
      rw [permAct_mul, hτ.2]
  have hsum : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ H ∈ orb, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permAct σ G = H)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => permAct σ G) (t := orb)]
    intro σ _; exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum.symm

/-! ### Bit-encoded graphs, fast isomorphism invariants, and backtracking automorphism bound -/

/-- Canonical bit index for unordered pair `{u, v}` (`u ≠ v`). -/
def pairBit (u v : ℕ) : ℕ :=
  let a := min u v
  let b := max u v
  b * (b - 1) / 2 + a

private theorem pairBit_symm (u v : ℕ) : pairBit u v = pairBit v u := by
  simp [pairBit, min_comm, max_comm]

/-- Adjacency predicate for bitmask-encoded graph. -/
def bitAdj (mask u v : ℕ) : Bool :=
  (u != v) && mask.testBit (pairBit u v)

private theorem bitAdj_symm (mask u v : ℕ) : bitAdj mask u v = bitAdj mask v u := by
  unfold bitAdj
  rw [pairBit_symm u v]
  by_cases h : u = v
  · subst h; simp
  · have h1 : (u != v) = true := bne_iff_ne.mpr h
    have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [h1, h2]

theorem bitGraph_symm (n mask : ℕ) :
    Symmetric (fun u v : Fin n => bitAdj mask u.val v.val = true) := by
  intro u v h; rw [bitAdj_symm]; exact h

theorem bitGraph_loopless (n mask : ℕ) :
    Std.Irrefl (fun u v : Fin n => bitAdj mask u.val v.val = true) :=
  ⟨fun u h => by simp [bitAdj] at h⟩

/-- `SimpleGraph (Fin n)` encoded by bitmask `mask`. -/
def bitGraph (n mask : ℕ) : SimpleGraph (Fin n) where
  Adj u v := bitAdj mask u.val v.val = true
  symm := ⟨bitGraph_symm n mask⟩
  loopless := bitGraph_loopless n mask

instance instDecidableRelBitGraph (n mask : ℕ) : DecidableRel (bitGraph n mask).Adj :=
  fun u v => inferInstanceAs (Decidable (bitAdj mask u.val v.val = true))

/-- Recursive sum over `0 .. n - 1` for fast kernel evaluation. -/
def sumFin : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => sumFin k f + f k

private theorem sumFin_eq_sum (n : ℕ) (f : ℕ → ℕ) : sumFin n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => rw [sumFin, Fin.sum_univ_castSucc, ih]; rfl

/-- Graph-level isomorphism invariants via sums over `Fin n`. -/
def vDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ :=
  ∑ v : Fin n, if G.Adj u v then 1 else 0

def vTri {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ :=
  ∑ v : Fin n, ∑ w : Fin n, if G.Adj u v ∧ G.Adj u w ∧ G.Adj v w then 1 else 0

def vNbD {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ :=
  ∑ v : Fin n, if G.Adj u v then 7 ^ vDeg G v else 0

def vNbT {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ :=
  ∑ v : Fin n, if G.Adj u v then vTri G v * 7 ^ vDeg G v else 0

def vNbT2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℕ :=
  ∑ v : Fin n, if G.Adj u v then vTri G v ^ 2 else 0

abbrev VSig := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev GInv := ℕ × ℕ × ℕ × ℕ

def vSig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : VSig :=
  (vDeg G u, vTri G u, vNbD G u, vNbT G u, vNbT2 G u)

def gInv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : GInv :=
  (∑ u : Fin n, 7 ^ (vSig G u).1,
   ∑ u : Fin n, ((vSig G u).1 * 25 + (vSig G u).2.1) * ((vSig G u).2.2.1 + 1),
   ∑ u : Fin n, (((vSig G u).1 + 1) * ((vSig G u).2.2.2.1 + 1) +
                 ((vSig G u).2.1 + 1) * ((vSig G u).2.2.2.2 + 1)),
   ∑ u : Fin n, ((vSig G u).2.2.1 + 3 * (vSig G u).2.1 + 1) ^ 2)

private theorem vDeg_iso {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (u : Fin n) : vDeg G u = vDeg H (e u) := by
  unfold vDeg
  refine Fintype.sum_equiv e.toEquiv _ _ fun v => ?_
  simp [e.map_rel_iff]

private theorem vTri_iso {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (u : Fin n) : vTri G u = vTri H (e u) := by
  unfold vTri
  refine Fintype.sum_equiv e.toEquiv _ _ fun v => ?_
  refine Fintype.sum_equiv e.toEquiv _ _ fun w => ?_
  simp [e.map_rel_iff]

private theorem vSig_iso {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (u : Fin n) : vSig G u = vSig H (e u) := by
  unfold vSig
  have hd : vDeg G u = vDeg H (e u) := vDeg_iso e u
  have ht : vTri G u = vTri H (e u) := vTri_iso e u
  have hnbd : vNbD G u = vNbD H (e u) := by
    unfold vNbD; refine Fintype.sum_equiv e.toEquiv _ _ fun v => ?_
    simp [e.map_rel_iff, vDeg_iso e v]
  have hnbt : vNbT G u = vNbT H (e u) := by
    unfold vNbT; refine Fintype.sum_equiv e.toEquiv _ _ fun v => ?_
    simp [e.map_rel_iff, vDeg_iso e v, vTri_iso e v]
  have hnbt2 : vNbT2 G u = vNbT2 H (e u) := by
    unfold vNbT2; refine Fintype.sum_equiv e.toEquiv _ _ fun v => ?_
    simp [e.map_rel_iff, vTri_iso e v]
  simp [hd, ht, hnbd, hnbt, hnbt2]

theorem gInv_iso {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) : gInv G = gInv H := by
  unfold gInv
  refine Prod.ext (Fintype.sum_equiv e.toEquiv _ _ fun u => by simp [vSig_iso e u])
    (Prod.ext (Fintype.sum_equiv e.toEquiv _ _ fun u => by simp [vSig_iso e u])
      (Prod.ext (Fintype.sum_equiv e.toEquiv _ _ fun u => by simp [vSig_iso e u])
        (Fintype.sum_equiv e.toEquiv _ _ fun u => by simp [vSig_iso e u])))

/-- Fast precomputed versions of `vDeg`, `vTri`, `vSig`, `gInv` on `bitGraph n mask`. -/
def fastDeg (n mask u : ℕ) : ℕ := sumFin n fun v => if bitAdj mask u v then 1 else 0
def fastTri (n mask u : ℕ) : ℕ :=
  sumFin n fun v => sumFin n fun w =>
    if bitAdj mask u v && bitAdj mask u w && bitAdj mask v w then 1 else 0

def fastVSigs (n mask : ℕ) : List VSig :=
  let degs := (List.range n).map (fastDeg n mask)
  let tris := (List.range n).map (fastTri n mask)
  (List.range n).map fun u =>
    (degs.getD u 0,
     tris.getD u 0,
     sumFin n fun v => if bitAdj mask u v then 7 ^ degs.getD v 0 else 0,
     sumFin n fun v => if bitAdj mask u v then tris.getD v 0 * 7 ^ degs.getD v 0 else 0,
     sumFin n fun v => if bitAdj mask u v then tris.getD v 0 ^ 2 else 0)

def fastGInvOfSigs (n : ℕ) (sigs : List VSig) : GInv :=
  (sumFin n fun u => 7 ^ (sigs.getD u default).1,
   sumFin n fun u => ((sigs.getD u default).1 * 25 + (sigs.getD u default).2.1) * ((sigs.getD u default).2.2.1 + 1),
   sumFin n fun u => (((sigs.getD u default).1 + 1) * ((sigs.getD u default).2.2.2.1 + 1) +
                      ((sigs.getD u default).2.1 + 1) * ((sigs.getD u default).2.2.2.2 + 1)),
   sumFin n fun u => ((sigs.getD u default).2.2.1 + 3 * (sigs.getD u default).2.1 + 1) ^ 2)

def fastGInv (n mask : ℕ) : GInv :=
  fastGInvOfSigs n (fastVSigs n mask)

private theorem fastDeg_eq (n mask : ℕ) (u : Fin n) :
    fastDeg n mask u.val = vDeg (bitGraph n mask) u := by
  unfold fastDeg vDeg
  rw [sumFin_eq_sum]
  refine Finset.sum_congr rfl fun v _ => by
    by_cases h : bitAdj mask u.val v.val = true <;> simp [bitGraph, h]

private theorem vDeg_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    vDeg G u = G.degree u := by
  rw [vDeg, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v; simp [SimpleGraph.mem_neighborFinset]

private theorem fastTri_eq (n mask : ℕ) (u : Fin n) :
    fastTri n mask u.val = vTri (bitGraph n mask) u := by
  unfold fastTri vTri
  simp only [sumFin_eq_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
    by_cases h1 : bitAdj mask u.val v.val = true <;>
    by_cases h2 : bitAdj mask u.val w.val = true <;>
    by_cases h3 : bitAdj mask v.val w.val = true <;>
      simp [bitGraph, h1, h2, h3]

private theorem map_range_getD {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) (u : Fin n) :
    ((List.range n).map f).getD u.val d = f u.val := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range u.isLt]
  simp

private theorem fastVSigs_getD_eq (n mask : ℕ) (u : Fin n) :
    (fastVSigs n mask).getD u.val default = vSig (bitGraph n mask) u := by
  unfold fastVSigs
  rw [map_range_getD]
  simp only [sumFin_eq_sum, map_range_getD, fastDeg_eq, fastTri_eq]
  rfl

private theorem fastGInv_eq (n mask : ℕ) : fastGInv n mask = gInv (bitGraph n mask) := by
  unfold fastGInv fastGInvOfSigs gInv
  simp only [sumFin_eq_sum, fastVSigs_getD_eq]

/-- Backtracking adjacency-compatibility check against already chosen images `chosen`. -/
def checkCompat (mask pos : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | c :: cs, w, i => (bitAdj mask i pos == bitAdj mask c w) && checkCompat mask pos cs w (i + 1)

private theorem checkCompat_of_forall (mask pos w : ℕ) (chosen : List ℕ) (i : ℕ)
    (h : ∀ j < chosen.length, bitAdj mask (i + j) pos = bitAdj mask (chosen.getD j 0) w) :
    checkCompat mask pos chosen w i = true := by
  induction chosen generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [checkCompat, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, ih (i + 1) fun j hj => ?_⟩
    · have := h 0 (by simp); simpa using this
    · have := h (j + 1) (by simp; omega)
      simpa [add_assoc, add_comm 1 j] using this

/-- Backtracking upper bound on `|(graphAut (bitGraph n mask))|`. -/
def countAutAux (n mask : ℕ) (sigs : List VSig) (used : ℕ) (chosen : List ℕ) : ℕ → ℕ
  | 0 => 1
  | rem + 1 =>
    let pos := n - (rem + 1)
    let sp := sigs.getD pos default
    sumFin n fun w =>
      if !used.testBit w && (sigs.getD w default == sp) && checkCompat mask pos chosen w 0
      then countAutAux n mask sigs (used ||| (1 <<< w)) (chosen ++ [w]) rem
      else 0

def fastCountAut (n mask : ℕ) : ℕ :=
  countAutAux n mask (fastVSigs n mask) 0 [] n

private theorem list_getD_append_left {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_getD_append_singleton {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]

private theorem testBit_one_eq_true_iff (k : ℕ) : (1 : ℕ).testBit k = true ↔ k = 0 := by
  cases k with
  | zero => simp
  | succ m =>
    have hlt : 1 < 2 ^ (m + 1) := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt, Nat.and_zero,
      bne_self_eq_false, Bool.false_eq_true, false_iff, Nat.succ_ne_zero]

private theorem card_aut_filter_le_countAutAux (n mask : ℕ) :
    letI := Classical.decEq (SimpleGraph (Fin n))
    ∀ (rem : ℕ) (hrem : rem ≤ n) (used : ℕ) (chosen : List ℕ),
      chosen.length = n - rem →
      (∀ w < n, used.testBit w = true ↔ w ∈ chosen) →
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        permAct σ (bitGraph n mask) = bitGraph n mask ∧
        ∀ (i : ℕ) (hi : i < n - rem), (σ ⟨i, by omega⟩).val = chosen.getD i 0).card ≤
      countAutAux n mask (fastVSigs n mask) used chosen rem := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro _ used chosen _ _
    simp only [countAutAux]
    rw [Finset.card_le_one]
    intro σ₁ h₁ σ₂ h₂
    have hf₁ := (Finset.mem_filter.mp h₁).2.2
    have hf₂ := (Finset.mem_filter.mp h₂).2.2
    ext i
    have hi : i.val < n - 0 := by have := i.isLt; omega
    exact (hf₁ i.val hi).trans (hf₂ i.val hi).symm
  | succ rem ih =>
    intro hrem used chosen hlen hused
    let sigs := fastVSigs n mask
    let pos := n - (rem + 1)
    have hpos_lt : pos < n := by omega
    let S := Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      permAct σ (bitGraph n mask) = bitGraph n mask ∧
      ∀ (i : ℕ) (hi : i < pos), (σ ⟨i, by omega⟩).val = chosen.getD i 0
    let F : Fin n → Finset (Equiv.Perm (Fin n)) := fun w =>
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        permAct σ (bitGraph n mask) = bitGraph n mask ∧
        ∀ (i : ℕ) (hi : i < n - rem), (σ ⟨i, by omega⟩).val = (chosen ++ [w.val]).getD i 0
    let okW : Fin n → Bool := fun w =>
      !used.testBit w.val && (sigs.getD w.val default == sigs.getD pos default) &&
      checkCompat mask pos chosen w.val 0
    have hsub : S ⊆ (Finset.univ.filter (fun w : Fin n => okW w = true)).biUnion F := by
      intro σ hσ
      obtain ⟨hact, hpre⟩ := (Finset.mem_filter.mp hσ).2
      let w : Fin n := σ ⟨pos, hpos_lt⟩
      refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [okW, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · cases htb : used.testBit w.val
          · rfl
          · exfalso
            have hw_mem : w.val ∈ chosen := (hused w.val w.isLt).mp htb
            obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hw_mem
            have hi_pos : i < pos := by omega
            have hσi : (σ ⟨i, by omega⟩).val = w.val := by
              rw [hpre i hi_pos, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; exact hi_eq
            have heq : (⟨i, by omega⟩ : Fin n) = ⟨pos, hpos_lt⟩ := σ.injective (Fin.ext hσi)
            have : i = pos := congrArg Fin.val heq
            omega
        · let he : bitGraph n mask ≃g bitGraph n mask :=
            { toEquiv := σ
              map_rel_iff' := fun {a b} => by
                change (bitGraph n mask).Adj (σ a) (σ b) ↔ (bitGraph n mask).Adj a b
                conv_lhs => rw [← hact]
                simp [permAct] }
          have hvs : vSig (bitGraph n mask) ⟨pos, hpos_lt⟩ = vSig (bitGraph n mask) w := vSig_iso he ⟨pos, hpos_lt⟩
          dsimp only [sigs]
          rw [fastVSigs_getD_eq n mask w, fastVSigs_getD_eq n mask ⟨pos, hpos_lt⟩]
          exact hvs.symm
        · refine checkCompat_of_forall mask pos w.val chosen 0 fun j hj => ?_
          have hj_pos : j < pos := by omega
          let he : bitGraph n mask ≃g bitGraph n mask :=
            { toEquiv := σ
              map_rel_iff' := fun {a b} => by
                change (bitGraph n mask).Adj (σ a) (σ b) ↔ (bitGraph n mask).Adj a b
                conv_lhs => rw [← hact]
                simp [permAct] }
          have hiff : (bitGraph n mask).Adj ⟨j, by omega⟩ ⟨pos, hpos_lt⟩ ↔
              (bitGraph n mask).Adj (σ ⟨j, by omega⟩) w := he.map_rel_iff.symm
          have hσj : σ ⟨j, by omega⟩ = ⟨chosen.getD j 0, by
              have := (σ ⟨j, by omega⟩).isLt; rw [← hpre j hj_pos]; exact this⟩ :=
            Fin.ext (hpre j hj_pos)
          rw [hσj] at hiff
          simp only [zero_add, bitGraph] at hiff ⊢
          cases h1 : bitAdj mask j pos <;> cases h2 : bitAdj mask (chosen.getD j 0) w.val <;>
            simp_all [List.getD_eq_getElem?_getD]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact, fun i hi => ?_⟩
        by_cases hip : i < pos
        · rw [list_getD_append_left chosen [w.val] i 0 (by omega)]; exact hpre i hip
        · have hieq : i = pos := by omega
          subst hieq
          have hget : (chosen ++ [w.val]).getD pos 0 = w.val := by
            have hlen' : chosen.length = pos := hlen
            rw [← hlen']; exact list_getD_append_singleton chosen w.val 0
          exact hget.symm
    have hcard_le : S.card ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin n => okW w = true), (F w).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hstep_le : ∑ w ∈ Finset.univ.filter (fun w : Fin n => okW w = true), (F w).card ≤
        ∑ w : Fin n, if okW w = true then
          countAutAux n mask sigs (used ||| (1 <<< w.val)) (chosen ++ [w.val]) rem else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with hok
      · refine ih (by omega) (used ||| (1 <<< w.val)) (chosen ++ [w.val]) (by simp [hlen]; omega) ?_
        intro x hx
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, List.mem_append, List.mem_singleton]
        rw [hused x hx]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · right
            by_cases hge : w.val ≤ x
            · simp only [hge, decide_true, Bool.true_and, testBit_one_eq_true_iff] at h
              omega
            · simp [hge] at h
        · rintro (h | rfl)
          · exact Or.inl h
          · right; simp
      · exact le_rfl
    have hrhs : countAutAux n mask sigs used chosen (rem + 1) =
        ∑ w : Fin n, if okW w = true then
          countAutAux n mask sigs (used ||| (1 <<< w.val)) (chosen ++ [w.val]) rem else 0 := by
      rw [countAutAux, sumFin_eq_sum]
    rw [hrhs]
    exact hcard_le.trans hstep_le

private theorem card_aut_le_fastCountAut (n mask : ℕ) :
    letI := Classical.decEq (SimpleGraph (Fin n))
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      permAct σ (bitGraph n mask) = bitGraph n mask)).card ≤ fastCountAut n mask := by
  classical
  have h := card_aut_filter_le_countAutAux n mask n le_rfl 0 [] (by simp) (by intro w _; simp)
  refine le_trans (le_of_eq ?_) h
  congr 1; ext σ; simp

/-- Bool connectedness checker on `bitGraph n mask` (exact iff `Connected` for `0 < n`). -/
def reachStep (n mask vis : ℕ) : ℕ :=
  (List.range n).foldl (fun acc v =>
    if (List.range n).any (fun u => vis.testBit u && bitAdj mask u v)
    then acc ||| (1 <<< v) else acc) vis

def reachIter (n mask : ℕ) : ℕ → ℕ → ℕ
  | 0, vis => vis
  | k + 1, vis => reachIter n mask k (reachStep n mask vis)

def checkConnected (n mask : ℕ) : Bool :=
  let r := reachIter n mask n 1
  (List.range n).all (fun v => r.testBit v)

private theorem reachStep_testBit_iff (n mask vis : ℕ) (v : ℕ) (hv : v < n) :
    (reachStep n mask vis).testBit v = true ↔
      vis.testBit v = true ∨ ∃ u < n, vis.testBit u = true ∧ bitAdj mask u v = true := by
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      (l.foldl (fun acc w =>
        if (List.range n).any (fun u => vis.testBit u && bitAdj mask u w)
        then acc ||| (1 <<< w) else acc) init).testBit v = true ↔
      init.testBit v = true ∨ (v ∈ l ∧ ∃ u < n, vis.testBit u = true ∧ bitAdj mask u v = true) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons w ws ih =>
      intro init
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      by_cases hany : (List.range n).any (fun u => vis.testBit u && bitAdj mask u w) = true
      · simp only [hany, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
        have h1w : (1 <<< w).testBit v = true ↔ v = w := by
          rw [Nat.testBit_shiftLeft]
          by_cases hge : w ≤ v
          · simp only [hge, decide_true, Bool.true_and, testBit_one_eq_true_iff]
            omega
          · simp only [hge, decide_false, Bool.false_and, Bool.false_eq_true, false_iff]; omega
        rw [h1w]
        rw [List.any_eq_true] at hany
        obtain ⟨u0, hu0_mem, hu0_ok⟩ := hany
        rw [List.mem_range] at hu0_mem
        rw [Bool.and_eq_true] at hu0_ok
        constructor
        · rintro ((h | rfl) | ⟨hmem, hex⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inl rfl, u0, hu0_mem, hu0_ok⟩
          · exact Or.inr ⟨Or.inr hmem, hex⟩
        · rintro (h | ⟨rfl | hmem, hex⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hmem, hex⟩
      · simp only [hany, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (h | ⟨hmem, hex⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr hmem, hex⟩
        · rintro (h | ⟨rfl | hmem, u, hu, hvu, hadj⟩)
          · exact Or.inl h
          · exfalso; apply hany
            rw [List.any_eq_true]
            exact ⟨u, List.mem_range.mpr hu, by simp [hvu, hadj]⟩
          · exact Or.inr ⟨hmem, u, hu, hvu, hadj⟩
  have h := hfold (List.range n) vis
  simpa [reachStep, List.mem_range, hv] using h

private theorem reachIter_reachable {n mask : ℕ} (hn : 0 < n) :
    ∀ (k : ℕ) (v : Fin n),
      (reachIter n mask k 1).testBit v.val = true →
      (bitGraph n mask).Reachable ⟨0, hn⟩ v := by
  intro k
  induction k with
  | zero =>
    intro v hv
    simp only [reachIter, testBit_one_eq_true_iff] at hv
    have : v = ⟨0, hn⟩ := Fin.ext hv
    rw [this]
  | succ k ih =>
    have hcomm : ∀ (m vis : ℕ), reachIter n mask (m + 1) vis = reachStep n mask (reachIter n mask m vis) := by
      intro m
      induction m with
      | zero => intro vis; rfl
      | succ m ihm => intro vis; exact ihm (reachStep n mask vis)
    intro v hv
    rw [hcomm k 1, reachStep_testBit_iff n mask _ v.val v.isLt] at hv
    rcases hv with hprev | ⟨u, hu, huprev, hadj⟩
    · exact ih v hprev
    · exact (ih ⟨u, hu⟩ huprev).trans (SimpleGraph.Adj.reachable hadj)

theorem checkConnected_iff {n mask : ℕ} (hn : 0 < n) :
    checkConnected n mask = true ↔ (bitGraph n mask).Connected := by
  have hcomm : ∀ (m vis : ℕ), reachIter n mask (m + 1) vis = reachStep n mask (reachIter n mask m vis) := by
    intro m; induction m with | zero => intro _; rfl | succ m ihm => intro vis; exact ihm (reachStep n mask vis)
  constructor
  · intro h
    unfold checkConnected at h
    rw [List.all_eq_true] at h
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hu := reachIter_reachable hn n u (h u.val (List.mem_range.mpr u.isLt))
    have hv := reachIter_reachable hn n v (h v.val (List.mem_range.mpr v.isLt))
    exact hu.symm.trans hv
  · intro hconn
    by_contra hfalse
    let hset : ℕ → Finset (Fin n) := fun k =>
      Finset.univ.filter fun v : Fin n => (reachIter n mask k 1).testBit v.val = true
    have hmono : ∀ k : ℕ, hset k ⊆ hset (k + 1) := fun k v hv => by
      dsimp only [hset] at hv ⊢
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hcomm k 1, reachStep_testBit_iff n mask _ v.val v.isLt]
      exact Or.inl hv.2
    have h0_mem : (⟨0, hn⟩ : Fin n) ∈ hset 0 := by
      simp [hset, reachIter, testBit_one_eq_true_iff]
    have h0_card : 1 ≤ (hset 0).card := Finset.card_pos.mpr ⟨⟨0, hn⟩, h0_mem⟩
    have hex_eq : ∃ k < n, hset (k + 1) = hset k := by
      by_contra hstrict
      push Not at hstrict
      have hgrow : ∀ k ≤ n, k + 1 ≤ (hset k).card := by
        intro k
        induction k with
        | zero => intro _; exact h0_card
        | succ k ih =>
          intro hk
          have hss : hset k ⊂ hset (k + 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hmono k, fun h => hstrict k (by omega) h.symm⟩
          have hlt := Finset.card_lt_card hss
          have := ih (by omega); omega
      have hge := hgrow n le_rfl
      have hle : (hset n).card ≤ n := by
        calc (hset n).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := Fintype.card_fin n
      omega
    obtain ⟨k, hkn, hkeq⟩ := hex_eq
    have hclosed : ∀ u v : Fin n, u ∈ hset k → (bitGraph n mask).Adj u v → v ∈ hset k := by
      intro u v hu hadj
      rw [← hkeq]
      dsimp only [hset] at hu ⊢
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hcomm k 1, reachStep_testBit_iff n mask _ v.val v.isLt]
      exact Or.inr ⟨u.val, u.isLt, (Finset.mem_filter.mp hu).2, hadj⟩
    have hreach_closed : ∀ u v : Fin n, (bitGraph n mask).Reachable u v → u ∈ hset k → v ∈ hset k := by
      intro u v ⟨w⟩
      induction w with
      | nil => exact id
      | cons hadj _ ih => intro hu; exact ih (hclosed _ _ hu hadj)
    have h0_k : (⟨0, hn⟩ : Fin n) ∈ hset k := by
      have hle0 : ∀ m : ℕ, hset 0 ⊆ hset m := fun m => by
        induction m with | zero => exact Finset.Subset.rfl | succ m ih => exact ih.trans (hmono m)
      exact hle0 k h0_mem
    have hall_k : ∀ v : Fin n, v ∈ hset k := fun v => hreach_closed ⟨0, hn⟩ v (hconn.preconnected _ _) h0_k
    have hle_n : ∀ m : ℕ, k ≤ m → hset k ⊆ hset m := fun m hm => by
      induction m with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0
        exact Finset.Subset.rfl
      | succ m ih =>
        by_cases hkm : k ≤ m
        · exact (ih hkm).trans (hmono m)
        · have hk1 : k = m + 1 := by omega
          subst hk1
          exact Finset.Subset.rfl
    apply hfalse
    unfold checkConnected
    rw [List.all_eq_true]
    intro v hv
    rw [List.mem_range] at hv
    exact (Finset.mem_filter.mp (hle_n n (by omega) (hall_k ⟨v, hv⟩))).2

/-- Bool checker for `maxDegree = delta`. -/
def checkMaxDeg (n mask delta : ℕ) : Bool :=
  (List.range n).all (fun u => decide (fastDeg n mask u ≤ delta)) &&
  (List.range n).any (fun u => fastDeg n mask u == delta)

theorem maxDegree_eq_of_checkMaxDeg {n mask delta : ℕ} (h : checkMaxDeg n mask delta = true) :
    (bitGraph n mask).maxDegree = delta := by
  unfold checkMaxDeg at h
  rw [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hle, ⟨u0, hu0_mem, hu0_eq⟩⟩ := h
  rw [List.mem_range] at hu0_mem
  rw [beq_iff_eq] at hu0_eq
  have hd_le : ∀ v : Fin n, (bitGraph n mask).degree v ≤ delta := fun v => by
    have := hle v.val (List.mem_range.mpr v.isLt)
    rw [decide_eq_true_eq, fastDeg_eq, vDeg_eq_degree] at this; exact this
  have hd_u0 : (bitGraph n mask).degree ⟨u0, hu0_mem⟩ = delta := by
    rw [← vDeg_eq_degree, ← fastDeg_eq]; exact hu0_eq
  haveI : Nonempty (Fin n) := ⟨⟨u0, hu0_mem⟩⟩
  obtain ⟨vmax, hvmax⟩ := (bitGraph n mask).exists_maximal_degree_vertex
  have h1 : (bitGraph n mask).maxDegree ≤ delta := hvmax ▸ hd_le vmax
  have h2 : delta ≤ (bitGraph n mask).maxDegree := by
    rw [← hd_u0]; exact (bitGraph n mask).degree_le_maxDegree ⟨u0, hu0_mem⟩
  omega

/-- Bool checker for a proper `k`-total coloring of `bitGraph n mask`.
`col` lists vertex colors `0..n-1` followed by edge colors indexed by `pairBit u v`. -/
def checkTotalCol (n mask k : ℕ) (col : List ℕ) : Bool :=
  col.all (fun c => decide (c < k)) &&
  (List.range n).all (fun u =>
    (List.range n).all (fun v =>
      if bitAdj mask u v then
        let cu := col.getD u 0
        let cv := col.getD v 0
        let ce := col.getD (n + pairBit u v) 0
        (cu != cv) && (cu != ce) && (cv != ce)
      else true)) &&
  (List.range n).all (fun w =>
    (List.range n).all (fun u =>
      (List.range n).all (fun v =>
        if (u != v) && bitAdj mask w u && bitAdj mask w v then
          col.getD (n + pairBit w u) 0 != col.getD (n + pairBit w v) 0
        else true)))

theorem hasProperTotalColoring_of_checkTotalCol {n mask k : ℕ} {col : List ℕ}
    (hk : 0 < k) (h : checkTotalCol n mask k col = true) :
    HasProperTotalColoring (bitGraph n mask) k := by
  unfold checkTotalCol at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hcol_lt, hve⟩, hee⟩ := h
  have hget_lt : ∀ i : ℕ, col.getD i 0 < k := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    cases hg : col[i]? with
    | none => simpa using hk
    | some c => simpa using hcol_lt c (List.mem_of_getElem? hg)
  let vc : Fin n → Fin k := fun u => ⟨col.getD u.val 0, hget_lt u.val⟩
  let ec : Fin n → Fin n → Fin k := fun u v => ⟨col.getD (n + pairBit u.val v.val) 0, hget_lt _⟩
  have hsym : ∀ u v : Fin n, ec u v = ec v u := fun u v => by
    apply Fin.ext; dsimp [ec]; rw [pairBit_symm]
  refine ⟨fun x => match x with
    | Sum.inl u => vc u
    | Sum.inr e => Sym2.lift ⟨ec, hsym⟩ e.1, fun x y hadj => ?_⟩
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      have h1 := hve u.val (List.mem_range.mpr u.isLt) v.val (List.mem_range.mpr v.isLt)
      have hadj' : bitAdj mask u.val v.val = true := hadj
      simp only [hadj', ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h1
      intro heq; exact h1.1.1 (congrArg Fin.val heq)
    | inr e =>
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        have h1 := hve a.val (List.mem_range.mpr a.isLt) b.val (List.mem_range.mpr b.isLt)
        have hadj' : bitAdj mask a.val b.val = true := hes
        simp only [hadj', ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h1
        rcases Sym2.mem_iff.mp hadj with rfl | rfl
        · intro heq; exact h1.1.2 (congrArg Fin.val heq)
        · intro heq; exact h1.2 (congrArg Fin.val heq)
  | inr e₁ =>
    cases y with
    | inl u =>
      rcases e₁ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        have h1 := hve a.val (List.mem_range.mpr a.isLt) b.val (List.mem_range.mpr b.isLt)
        have hadj' : bitAdj mask a.val b.val = true := hes
        simp only [hadj', ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h1
        rcases Sym2.mem_iff.mp hadj with rfl | rfl
        · intro heq; exact h1.1.2 (congrArg Fin.val heq).symm
        · intro heq; exact h1.2 (congrArg Fin.val heq).symm
    | inr e₂ =>
      rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
      induction es₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction es₂ using Sym2.ind with
        | _ a₂ b₂ =>
          obtain ⟨hne, w, hw1, hw2⟩ := hadj
          have hne_s : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
          change ec a₁ b₁ ≠ ec a₂ b₂
          have hchk : ∀ u v : Fin n, (bitGraph n mask).Adj w u → (bitGraph n mask).Adj w v →
              u ≠ v → ec w u ≠ ec w v := fun u v hwu hwv huv heq => by
            have h1 := hee w.val (List.mem_range.mpr w.isLt) u.val (List.mem_range.mpr u.isLt)
              v.val (List.mem_range.mpr v.isLt)
            have hne_val : (u.val != v.val) = true := bne_iff_ne.mpr (fun h => huv (Fin.ext h))
            have hwu' : bitAdj mask w.val u.val = true := hwu
            have hwv' : bitAdj mask w.val v.val = true := hwv
            simp only [hne_val, hwu', hwv', Bool.and_true, and_self, ↓reduceIte, bne_iff_ne] at h1
            exact h1 (congrArg Fin.val heq)
          rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with rfl | rfl
          · exact hchk b₁ b₂ hes₁ hes₂ (fun h => hne_s (by rw [h]))
          · rw [hsym a₂ w]; exact hchk b₁ a₂ hes₁ hes₂.symm (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · rw [hsym a₁ w]; exact hchk a₁ b₂ hes₁.symm hes₂ (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · rw [hsym a₁ w, hsym a₂ w]; exact hchk a₁ a₂ hes₁.symm hes₂.symm (fun h => hne_s (by rw [h]))

/-- Bool checker for fractional primal certificates `(wtNum, vMask, eMask)` with common denominator `den`. -/
def checkIndepSet (n mask vm em : ℕ) : Bool :=
  (List.range n).all (fun u =>
    (List.range n).all (fun v =>
      if bitAdj mask u v then
        !(vm.testBit u && vm.testBit v) &&
        !(em.testBit (pairBit u v) && (vm.testBit u || vm.testBit v))
      else true)) &&
  (List.range n).all (fun w =>
    (List.range n).all (fun u =>
      (List.range n).all (fun v =>
        if (u != v) && bitAdj mask w u && bitAdj mask w v then
          !(em.testBit (pairBit w u) && em.testBit (pairBit w v))
        else true)))

def checkFracPrimal (n mask den : ℕ) (sets : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (0 < den) &&
  sets.all (fun s => checkIndepSet n mask s.2.1 s.2.2) &&
  (List.range n).all (fun v =>
    decide (den ≤ (sets.map (fun s => if s.2.1.testBit v then s.1 else 0)).sum)) &&
  (List.range n).all (fun u =>
    (List.range n).all (fun v =>
      if bitAdj mask u v then
        decide (den ≤ (sets.map (fun s => if s.2.2.testBit (pairBit u v) then s.1 else 0)).sum)
      else true))

private theorem list_sum_map_eq_fin_sum {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    change f a + ∑ i : Fin t.length, f t[i] = ∑ i : Fin (t.length + 1), f (a :: t)[i]
    rw [Fin.sum_univ_succ]; rfl

theorem exists_frac_of_checkFracPrimal {n mask den : ℕ} {sets : List (ℕ × ℕ × ℕ)}
    (h : checkFracPrimal n mask den sets = true) :
    ∃ P : FractionalTotalColoring (bitGraph n mask),
      P.totalWeight = ((sets.map Prod.fst).sum : ℚ) / (den : ℚ) := by
  unfold checkFracPrimal at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hden, hind⟩, hvcov⟩, hecov⟩ := h
  let G := bitGraph n mask
  let edgeBit : G.edgeSet → ℕ := fun e =>
    Sym2.lift ⟨fun (u v : Fin n) => pairBit u.val v.val, fun u v => pairBit_symm u.val v.val⟩ e.1
  let toSet : Fin sets.length → Finset (TotalElem G) := fun i =>
    Finset.univ.filter fun x : TotalElem G =>
      (match x with
       | Sum.inl v => (sets[i]).2.1.testBit v.val
       | Sum.inr e => (sets[i]).2.2.testBit (edgeBit e)) = true
  let wt : Fin sets.length → ℚ := fun i => ((sets[i]).1 : ℚ) / (den : ℚ)
  have hnonneg : ∀ i, 0 ≤ wt i := fun i => by positivity
  have hindep : ∀ i, IsTotalIndep G (toSet i) := by
    intro i x hx y hy hadj
    have hsi := hind sets[i] (List.getElem_mem i.isLt)
    unfold checkIndepSet at hsi
    simp only [Bool.and_eq_true, List.all_eq_true] at hsi
    obtain ⟨hve, hee⟩ := hsi
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        dsimp only at hx' hy'
        have h1 := hve u.val (List.mem_range.mpr u.isLt) v.val (List.mem_range.mpr v.isLt)
        have ha : bitAdj mask u.val v.val = true := hadj
        simp only [ha, ↓reduceIte, Bool.and_eq_true] at h1
        simp_all [Fin.getElem_fin]
      | inr e =>
        rcases e with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ a b =>
          have h1 := hve a.val (List.mem_range.mpr a.isLt) b.val (List.mem_range.mpr b.isLt)
          have ha : bitAdj mask a.val b.val = true := hes
          simp only [ha, ↓reduceIte, Bool.and_eq_true] at h1
          have heb : edgeBit ⟨s(a, b), hes⟩ = pairBit a.val b.val := rfl
          dsimp only at hx' hy'; rw [heb] at hy'
          rcases Sym2.mem_iff.mp hadj with rfl | rfl <;> simp_all [Fin.getElem_fin]
    | inr e₁ =>
      cases y with
      | inl u =>
        rcases e₁ with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ a b =>
          have h1 := hve a.val (List.mem_range.mpr a.isLt) b.val (List.mem_range.mpr b.isLt)
          have ha : bitAdj mask a.val b.val = true := hes
          simp only [ha, ↓reduceIte, Bool.and_eq_true] at h1
          have heb : edgeBit ⟨s(a, b), hes⟩ = pairBit a.val b.val := rfl
          dsimp only at hx' hy'; rw [heb] at hx'
          rcases Sym2.mem_iff.mp hadj with rfl | rfl <;> simp_all [Fin.getElem_fin]
      | inr e₂ =>
        rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
        induction es₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction es₂ using Sym2.ind with
          | _ a₂ b₂ =>
            obtain ⟨hne, w, hw1, hw2⟩ := hadj
            have hne_s : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
            have heb1 : edgeBit ⟨s(a₁, b₁), hes₁⟩ = pairBit a₁.val b₁.val := rfl
            have heb2 : edgeBit ⟨s(a₂, b₂), hes₂⟩ = pairBit a₂.val b₂.val := rfl
            dsimp only at hx' hy'; rw [heb1] at hx'; rw [heb2] at hy'
            have hchk : ∀ u v : Fin n, G.Adj w u → G.Adj w v → u ≠ v →
                (sets[i]).2.2.testBit (pairBit w.val u.val) = true →
                (sets[i]).2.2.testBit (pairBit w.val v.val) = true → False := by
              intro u v hwu hwv huv htu htv
              have h1 := hee w.val (List.mem_range.mpr w.isLt) u.val (List.mem_range.mpr u.isLt)
                v.val (List.mem_range.mpr v.isLt)
              have hnev : (u.val != v.val) = true := bne_iff_ne.mpr (fun h => huv (Fin.ext h))
              have hwu' : bitAdj mask w.val u.val = true := hwu
              have hwv' : bitAdj mask w.val v.val = true := hwv
              simp only [hnev, hwu', hwv', Bool.and_true, and_self, ↓reduceIte, htu, htv] at h1
              exact Bool.false_ne_true h1
            rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with rfl | rfl
            · exact hchk b₁ b₂ hes₁ hes₂ (fun h => hne_s (by rw [h])) hx' hy'
            · rw [pairBit_symm a₂.val w.val] at hy'
              exact hchk b₁ a₂ hes₁ hes₂.symm (fun h => hne_s (by rw [h, Sym2.eq_swap])) hx' hy'
            · rw [pairBit_symm a₁.val w.val] at hx'
              exact hchk a₁ b₂ hes₁.symm hes₂ (fun h => hne_s (by rw [h, Sym2.eq_swap])) hx' hy'
            · rw [pairBit_symm a₁.val w.val] at hx'; rw [pairBit_symm a₂.val w.val] at hy'
              exact hchk a₁ a₂ hes₁.symm hes₂.symm (fun h => hne_s (by rw [h])) hx' hy'
  have hcover : ∀ x : TotalElem G, 1 ≤ ∑ i : Fin sets.length, if x ∈ toSet i then wt i else 0 := by
    intro x
    have hden_pos : (0 : ℚ) < (den : ℚ) := Nat.cast_pos.mpr hden
    cases x with
    | inl v =>
      have hv := hvcov v.val (List.mem_range.mpr v.isLt)
      rw [list_sum_map_eq_fin_sum] at hv
      have hcast : (den : ℚ) ≤ ∑ i : Fin sets.length, if (sets[i]).2.1.testBit v.val = true then ((sets[i]).1 : ℚ) else 0 := by
        have hvq : (den : ℚ) ≤ ((∑ i : Fin sets.length, if (sets[i]).2.1.testBit v.val then (sets[i]).1 else 0 : ℕ) : ℚ) := by
          exact_mod_cast hv
        rw [Nat.cast_sum] at hvq
        refine hvq.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        cases hb : (sets[i]).2.1.testBit v.val <;> simp
      have hrew : (∑ i : Fin sets.length, if Sum.inl v ∈ toSet i then wt i else 0) =
          (∑ i : Fin sets.length, if (sets[i]).2.1.testBit v.val = true then ((sets[i]).1 : ℚ) else 0) / (den : ℚ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, wt]
        split_ifs <;> simp
      rw [hrew, le_div_iff₀ hden_pos, one_mul]; exact hcast
    | inr e =>
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        have he := hecov a.val (List.mem_range.mpr a.isLt) b.val (List.mem_range.mpr b.isLt)
        have ha : bitAdj mask a.val b.val = true := hes
        simp only [ha, ↓reduceIte, decide_eq_true_eq] at he
        rw [list_sum_map_eq_fin_sum] at he
        have hcast : (den : ℚ) ≤ ∑ i : Fin sets.length, if (sets[i]).2.2.testBit (pairBit a.val b.val) = true then ((sets[i]).1 : ℚ) else 0 := by
          have heq : (den : ℚ) ≤ ((∑ i : Fin sets.length, if (sets[i]).2.2.testBit (pairBit a.val b.val) then (sets[i]).1 else 0 : ℕ) : ℚ) := by
            exact_mod_cast he
          rw [Nat.cast_sum] at heq
          refine heq.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          cases hb : (sets[i]).2.2.testBit (pairBit a.val b.val) <;> simp
        have hrew : (∑ i : Fin sets.length, if Sum.inr ⟨s(a, b), hes⟩ ∈ toSet i then wt i else 0) =
            (∑ i : Fin sets.length, if (sets[i]).2.2.testBit (pairBit a.val b.val) = true then ((sets[i]).1 : ℚ) else 0) / (den : ℚ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, wt, edgeBit]
          change (if (sets[i]).2.2.testBit (pairBit a.val b.val) = true then ((sets[i]).1 : ℚ) / (den : ℚ) else 0) = _
          split_ifs <;> simp
        rw [hrew, le_div_iff₀ hden_pos, one_mul]; exact hcast
  refine ⟨FractionalTotalColoring.ofIndexed G toSet wt hnonneg hindep hcover, ?_⟩
  rw [FractionalTotalColoring.totalWeight_ofIndexed]
  simp only [wt, ← Finset.sum_div]
  rw [list_sum_map_eq_fin_sum, Nat.cast_sum]

/-- Master Orbit-Stabilizer completeness theorem for a list of representatives on `Fin n`. -/
def listHas {α : Type*} [BEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => (x == y) || listHas x ys

private theorem not_mem_of_listHas_false {α : Type*} [BEq α] [LawfulBEq α] (x : α) :
    ∀ xs : List α, listHas x xs = false → x ∉ xs
  | [], _ => by simp
  | y :: ys, h => by
    simp only [listHas, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact h.1 rfl
    · exact not_mem_of_listHas_false x ys h.2 hm

def checkNodup {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !listHas x xs && checkNodup xs

private theorem nodup_of_checkNodup {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ l : List α, checkNodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [checkNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨not_mem_of_listHas_false x xs h.1, nodup_of_checkNodup xs h.2⟩

def checkCensusEntry (n : ℕ) (e : ℕ × ℕ × Bool × ℕ × List ℕ) : Bool :=
  decide (0 < e.2.1) &&
  (n.factorial % e.2.1 == 0) &&
  decide (fastCountAut n e.1 ≤ e.2.1) &&
  (checkConnected n e.1 == e.2.2.1) &&
  (checkMaxDeg n e.1 e.2.2.2.1) &&
  (if e.2.2.2.2.isEmpty then true
   else checkTotalCol n e.1 (e.2.2.2.1 + 1) e.2.2.2.2)

private theorem idx_eq_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {i j : Fin l.length} (heq : f l[i] = f l[j]) : i = j := by
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hi : i.val < (l.map f).length := by rw [List.length_map]; exact i.isLt
  have hj : j.val < (l.map f).length := by rw [List.length_map]; exact j.isLt
  have h1 : (l.map f)[i.val]'hi = (l.map f)[j.val]'hj := by
    simp only [List.getElem_map]; exact heq
  have h2 : (⟨i.val, hi⟩ : Fin (l.map f).length) = ⟨j.val, hj⟩ := hinj h1
  exact Fin.ext (Fin.mk.inj h2)

private theorem census_table_complete {n : ℕ} (hn : 0 < n)
    (hpairs : Fintype.card {p : Fin n × Fin n // p.1.val < p.2.val} = n * (n - 1) / 2)
    (tab : List (ℕ × ℕ × Bool × ℕ × List ℕ))
    (hnodup_b : checkNodup (tab.map (fun e => fastGInv n e.1)) = true)
    (hall_b : tab.all (checkCensusEntry n) = true)
    (hsum_eq : (tab.map (fun e => n.factorial / e.2.1)).sum = 2 ^ (n * (n - 1) / 2)) :
    let repG : Fin tab.length → SimpleGraph (Fin n) := fun i => bitGraph n (tab[i]).1
    (Function.Bijective (fun i : Fin tab.length => Quotient.mk (graphIsoSetoid n) ⟨repG i⟩)) ∧
    (∀ i : Fin tab.length, (repG i).Connected ↔ (tab[i]).2.2.1 = true) ∧
    (∀ i : Fin tab.length, (repG i).maxDegree = (tab[i]).2.2.2.1) ∧
    (∀ i : Fin tab.length, (tab[i]).2.2.2.2.isEmpty = false → IsType1 (repG i)) := by
  classical
  letI : Fintype (SimpleGraph (Fin n)) := Fintype.ofEquiv _ (simpleGraphEquivPairs n).symm
  have hall : ∀ e ∈ tab, checkCensusEntry n e = true := List.all_eq_true.mp hall_b
  have hnodup : (tab.map (fun e => fastGInv n e.1)).Nodup := nodup_of_checkNodup _ hnodup_b
  let repG : Fin tab.length → SimpleGraph (Fin n) := fun i => bitGraph n (tab[i]).1
  have hpair_ne : ∀ i j : Fin tab.length, i ≠ j → IsEmpty (repG i ≃g repG j) := by
    intro i j hij
    refine ⟨fun e => ?_⟩
    have hg : gInv (repG i) = gInv (repG j) := gInv_iso e
    rw [← fastGInv_eq, ← fastGInv_eq] at hg
    exact hij (idx_eq_of_nodup_map hnodup hg)
  let orb : Fin tab.length → Finset (SimpleGraph (Fin n)) := fun i =>
    Finset.univ.image (fun σ : Equiv.Perm (Fin n) => permAct σ (repG i))
  have hdisj : ∀ i j : Fin tab.length, i ≠ j → Disjoint (orb i) (orb j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro G hGi hGj
    obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp hGi
    obtain ⟨σ₂, _, h2⟩ := Finset.mem_image.mp hGj
    have e1 : repG i ≃g permAct σ₁ (repG i) := permActIso σ₁ (repG i)
    have e2 : repG j ≃g permAct σ₁ (repG i) := h2 ▸ permActIso σ₂ (repG j)
    exact (hpair_ne i j hij).false (e1.trans e2.symm)
  have horb_ge : ∀ i : Fin tab.length, n.factorial / (tab[i]).2.1 ≤ (orb i).card := by
    intro i
    have hi := hall tab[i] (List.getElem_mem i.isLt)
    unfold checkCensusEntry at hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
    obtain ⟨⟨⟨⟨⟨hpos, hdvd⟩, haut_le⟩, _⟩, _⟩, _⟩ := hi
    have hos := card_orbit_mul_card_aut (repG i)
    have hle_aut : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        permAct σ (repG i) = repG i)).card ≤ (tab[i]).2.1 :=
      (card_aut_le_fastCountAut n (tab[i]).1).trans haut_le
    have hmul : n.factorial / (tab[i]).2.1 * (tab[i]).2.1 = n.factorial :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
    have hle2 : (orb i).card * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        permAct σ (repG i) = repG i)).card ≤ (orb i).card * (tab[i]).2.1 :=
      Nat.mul_le_mul_left _ hle_aut
    rw [hos, ← hmul] at hle2
    exact Nat.le_of_mul_le_mul_right hle2 hpos
  have htot_eq : (Finset.univ.biUnion orb).card = Fintype.card (SimpleGraph (Fin n)) := by
    have hle_top : (Finset.univ.biUnion orb).card ≤ Fintype.card (SimpleGraph (Fin n)) := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    have hcard_u : (Finset.univ.biUnion orb).card = ∑ i : Fin tab.length, (orb i).card :=
      Finset.card_biUnion fun i _ j _ hij => hdisj i j hij
    have hsum_ge : 2 ^ (n * (n - 1) / 2) ≤ ∑ i : Fin tab.length, (orb i).card := by
      rw [← hsum_eq, list_sum_map_eq_fin_sum]
      exact Finset.sum_le_sum fun i _ => horb_ge i
    have hsg : Fintype.card (SimpleGraph (Fin n)) = 2 ^ (n * (n - 1) / 2) := by
      rw [card_simpleGraph_fin n, hpairs]
    omega
  have huniv_eq : Finset.univ.biUnion orb = Finset.univ :=
    Finset.eq_univ_of_card _ htot_eq
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j heq
    by_contra hij
    exact (hpair_ne i j hij).false (Quotient.exact heq).some
  · intro q
    refine Quotient.inductionOn q fun ⟨G⟩ => ?_
    have hmem : G ∈ Finset.univ.biUnion orb := by rw [huniv_eq]; exact Finset.mem_univ G
    obtain ⟨i, _, hGi⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hGi
    exact ⟨i, Quotient.sound ⟨permActIso σ (repG i)⟩⟩
  · intro i
    have hi := hall tab[i] (List.getElem_mem i.isLt)
    unfold checkCensusEntry at hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
    rw [← checkConnected_iff hn, hi.1.1.2]
  · intro i
    have hi := hall tab[i] (List.getElem_mem i.isLt)
    unfold checkCensusEntry at hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
    exact maxDegree_eq_of_checkMaxDeg hi.1.2
  · intro i hne
    have hi := hall tab[i] (List.getElem_mem i.isLt)
    unfold checkCensusEntry at hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
    have hcol := hi.2
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hcol
    rw [IsType1, maxDegree_eq_of_checkMaxDeg hi.1.2]
    exact hasProperTotalColoring_of_checkTotalCol (by omega) hcol

/-! ## Section 2: All 207 Unlabeled Graph Representatives for `2 ≤ n ≤ 6` -/

def reps2 : List (ℕ × ℕ × Bool × ℕ × List ℕ) := [
  (0, 2, false, 0, []),
  (1, 2, true, 1, [])
]
def reps3 : List (ℕ × ℕ × Bool × ℕ × List ℕ) := [
  (0, 6, false, 0, []),
  (1, 2, false, 1, []),
  (3, 2, true, 2, [0, 2, 1, 1, 2, 0]),
  (7, 6, true, 2, [0, 1, 2, 2, 1, 0])
]
def reps4 : List (ℕ × ℕ × Bool × ℕ × List ℕ) := [
  (0, 24, false, 0, []),
  (1, 4, false, 1, []),
  (3, 2, false, 2, []),
  (11, 6, true, 3, [0, 2, 1, 1, 1, 2, 0, 3, 0, 0]),
  (7, 6, false, 2, []),
  (12, 8, false, 1, []),
  (13, 2, true, 2, [0, 1, 2, 2, 2, 0, 0, 1, 0, 0]),
  (15, 2, true, 3, [0, 2, 1, 1, 1, 2, 0, 3, 0, 0]),
  (30, 8, true, 2, []),
  (31, 4, true, 3, [0, 1, 2, 2, 2, 1, 3, 3, 0, 0]),
  (63, 24, true, 3, [])
]
def reps5 : List (ℕ × ℕ × Bool × ℕ × List ℕ) := [
  (0, 120, false, 0, []),
  (1, 12, false, 1, []),
  (3, 4, false, 2, []),
  (11, 6, false, 3, []),
  (75, 24, true, 4, [0, 2, 1, 1, 1, 1, 2, 0, 3, 0, 0, 4, 0, 0, 0]),
  (7, 12, false, 2, []),
  (12, 8, false, 1, []),
  (13, 2, false, 2, []),
  (15, 2, false, 3, []),
  (76, 4, false, 2, []),
  (77, 2, true, 3, [0, 2, 1, 1, 1, 1, 0, 0, 2, 0, 0, 3, 0, 0, 0]),
  (79, 4, true, 4, [0, 2, 1, 1, 1, 1, 2, 0, 3, 0, 0, 4, 0, 0, 0]),
  (30, 8, false, 2, []),
  (31, 4, false, 3, []),
  (86, 2, true, 2, [0, 2, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0]),
  (87, 2, true, 3, [0, 1, 2, 0, 1, 2, 1, 0, 0, 3, 0, 3, 0, 0, 0]),
  (94, 2, true, 3, [0, 0, 2, 3, 1, 0, 1, 3, 2, 1, 0, 3, 0, 0, 0]),
  (95, 2, true, 4, [0, 2, 1, 1, 1, 1, 2, 3, 3, 0, 0, 4, 0, 0, 0]),
  (222, 12, true, 3, [0, 0, 2, 3, 1, 0, 1, 3, 2, 1, 0, 3, 2, 0, 0]),
  (223, 12, true, 4, [0, 1, 2, 2, 2, 2, 1, 4, 3, 0, 0, 4, 3, 0, 0]),
  (63, 24, false, 3, []),
  (116, 12, false, 2, []),
  (117, 2, true, 3, [2, 0, 1, 2, 1, 1, 0, 2, 0, 3, 0, 0, 0, 0, 0]),
  (119, 2, true, 3, [0, 1, 2, 0, 2, 2, 3, 0, 0, 3, 1, 1, 0, 0, 0]),
  (127, 6, true, 4, [0, 2, 4, 1, 1, 1, 2, 3, 3, 4, 0, 4, 0, 0, 0]),
  (235, 8, true, 4, [0, 2, 1, 2, 1, 1, 2, 0, 3, 0, 0, 4, 0, 0, 0]),
  (236, 10, true, 2, []),
  (237, 2, true, 3, [0, 1, 0, 3, 2, 2, 0, 3, 1, 0, 2, 3, 0, 0, 0]),
  (239, 2, true, 4, [0, 2, 1, 2, 1, 1, 2, 3, 3, 0, 0, 4, 0, 0, 0]),
  (254, 4, true, 3, [0, 0, 1, 2, 3, 0, 2, 3, 3, 1, 0, 1, 2, 0, 0]),
  (255, 4, true, 4, [0, 1, 3, 4, 2, 2, 1, 4, 3, 0, 2, 4, 3, 0, 0]),
  (507, 8, true, 4, [0, 2, 3, 1, 1, 1, 2, 0, 3, 0, 4, 4, 3, 0, 0]),
  (511, 12, true, 4, [0, 1, 2, 3, 4, 2, 4, 3, 1, 4, 0, 3, 0, 1, 0]),
  (1023, 120, true, 4, [0, 1, 2, 3, 4, 2, 4, 3, 1, 4, 0, 3, 0, 1, 2])
]
def reps6 : List (ℕ × ℕ × Bool × ℕ × List ℕ) := [
  (0, 720, false, 0, []),
  (1, 48, false, 1, []),
  (3, 12, false, 2, []),
  (11, 12, false, 3, []),
  (75, 24, false, 4, []),
  (1099, 120, true, 5, [0, 2, 1, 1, 1, 1, 1, 2, 0, 3, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 0]),
  (7, 36, false, 2, []),
  (12, 16, false, 1, []),
  (13, 4, false, 2, []),
  (15, 4, false, 3, []),
  (76, 4, false, 2, []),
  (77, 2, false, 3, []),
  (79, 4, false, 4, []),
  (1100, 12, false, 3, []),
  (1101, 6, true, 4, [0, 2, 1, 1, 1, 1, 1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0]),
  (1103, 12, true, 5, [0, 2, 1, 1, 1, 1, 1, 2, 0, 3, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 0]),
  (30, 16, false, 2, []),
  (31, 8, false, 3, []),
  (86, 2, false, 2, []),
  (87, 2, false, 3, []),
  (94, 2, false, 3, []),
  (95, 2, false, 4, []),
  (1108, 8, false, 2, []),
  (1109, 8, true, 3, [0, 1, 2, 0, 2, 1, 2, 0, 0, 0, 3, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  (1110, 2, true, 3, [0, 1, 2, 0, 1, 1, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0]),
  (1111, 2, true, 4, [0, 2, 1, 0, 1, 1, 1, 2, 0, 0, 3, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0]),
  (1118, 4, true, 4, [0, 0, 2, 1, 1, 1, 0, 1, 3, 2, 4, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0]),
  (1119, 4, true, 5, [0, 2, 1, 1, 1, 1, 1, 2, 3, 3, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 0]),
  (222, 12, false, 3, []),
  (223, 12, false, 4, []),
  (1182, 4, true, 3, [0, 0, 2, 3, 1, 1, 0, 1, 3, 2, 1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0]),
  (1183, 4, true, 4, [0, 1, 2, 2, 0, 1, 2, 1, 3, 3, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0]),
  (1246, 6, true, 4, [0, 1, 2, 4, 4, 1, 0, 1, 0, 2, 3, 0, 3, 2, 0, 0, 4, 0, 0, 0, 0]),
  (1247, 6, true, 5, [0, 2, 1, 1, 1, 1, 1, 2, 4, 3, 0, 0, 4, 3, 0, 0, 5, 0, 0, 0, 0]),
  (3294, 48, true, 4, [0, 1, 2, 4, 2, 3, 0, 1, 0, 2, 3, 0, 3, 4, 0, 0, 4, 2, 0, 0, 0]),
  (3295, 48, true, 5, [0, 1, 2, 2, 2, 2, 2, 1, 5, 3, 0, 0, 4, 3, 0, 0, 5, 4, 0, 0, 0]),
  (63, 48, false, 3, []),
  (116, 12, false, 2, []),
  (117, 2, false, 3, []),
  (119, 2, false, 3, []),
  (127, 6, false, 4, []),
  (1140, 12, false, 2, []),
  (1141, 4, true, 3, [0, 1, 2, 0, 2, 1, 2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  (1143, 4, true, 4, [0, 2, 1, 0, 1, 1, 1, 2, 0, 0, 3, 4, 3, 0, 0, 0, 4, 0, 0, 0, 0]),
  (1151, 12, true, 5, [0, 2, 3, 1, 1, 1, 1, 2, 0, 3, 4, 5, 4, 0, 0, 0, 5, 0, 0, 0, 0]),
  (235, 8, false, 4, []),
  (1184, 48, false, 1, []),
  (1185, 4, false, 2, []),
  (1187, 2, true, 3, [0, 2, 1, 2, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  (1194, 4, false, 3, []),
  (1195, 2, true, 4, [0, 2, 1, 2, 1, 1, 1, 2, 0, 3, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  (1259, 8, true, 5, [0, 2, 1, 2, 1, 1, 1, 2, 0, 3, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 0]),
  (236, 10, false, 2, []),
  (237, 2, false, 3, []),
  (239, 2, false, 4, []),
  (1191, 6, true, 3, [0, 1, 2, 0, 0, 1, 2, 1, 0, 0, 0, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0]),
  (1196, 2, true, 2, [0, 0, 2, 1, 1, 2, 0, 0, 1, 2, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0]),
  (1197, 2, true, 3, [0, 1, 0, 3, 2, 1, 2, 0, 3, 1, 0, 2, 0, 0, 0, 0, 3, 0, 0, 0, 0]),
  (1198, 1, true, 3, [0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 0, 3, 0, 0, 0, 0]),
  (1199, 1, true, 4, [0, 2, 1, 2, 1, 1, 1, 2, 3, 3, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  (1260, 2, true, 3, [0, 2, 0, 2, 1, 1, 0, 0, 1, 1, 0, 3, 2, 0, 0, 0, 3, 0, 0, 0, 0]),
  (1261, 1, true, 4, [0, 2, 0, 3, 1, 1, 1, 0, 3, 2, 0, 1, 3, 0, 0, 0, 4, 0, 0, 0, 0]),
  (1263, 2, true, 5, [0, 2, 1, 2, 1, 1, 1, 2, 3, 3, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 0]),
  (254, 4, false, 3, []),
  (255, 4, false, 4, []),
  (1214, 4, true, 3, [0, 0, 1, 2, 1, 2, 0, 2, 3, 3, 1, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0]),
  (1215, 4, true, 4, [0, 1, 3, 4, 0, 1, 2, 1, 4, 3, 0, 2, 0, 3, 0, 0, 4, 0, 0, 0, 0]),
  (1268, 2, true, 3, [2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0]),
  (1269, 2, true, 4, [2, 0, 1, 2, 1, 0, 1, 0, 2, 0, 3, 0, 0, 4, 0, 0, 3, 0, 0, 0, 0]),
  (1270, 1, true, 3, [0, 3, 1, 0, 1, 2, 0, 2, 0, 0, 1, 3, 3, 2, 0, 0, 1, 0, 0, 0, 0]),
  (1271, 1, true, 4, [0, 1, 2, 3, 2, 1, 2, 1, 3, 0, 4, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0]),
  (1278, 2, true, 4, [0, 0, 2, 1, 2, 1, 0, 1, 3, 2, 4, 0, 3, 1, 0, 0, 4, 0, 0, 0, 0]),
  (1279, 2, true, 5, [0, 2, 3, 4, 1, 1, 1, 2, 4, 3, 0, 1, 4, 3, 0, 0, 5, 0, 0, 0, 0]),
  (3296, 16, false, 2, []),
  (3297, 8, false, 3, []),
  (3298, 2, true, 3, [0, 3, 2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 3, 2, 0, 0, 0]),
  (3299, 2, true, 4, [0, 2, 1, 2, 1, 1, 1, 2, 0, 0, 0, 0, 3, 0, 0, 0, 4, 3, 0, 0, 0]),
  (3306, 4, true, 4, [0, 3, 2, 1, 1, 1, 0, 1, 0, 2, 0, 0, 3, 0, 0, 0, 4, 2, 0, 0, 0]),
  (3307, 4, true, 5, [0, 2, 1, 2, 1, 1, 1, 2, 0, 3, 0, 0, 4, 0, 0, 0, 5, 3, 0, 0, 0]),
  (3302, 4, true, 3, [0, 0, 1, 2, 3, 2, 0, 2, 3, 0, 0, 0, 1, 2, 0, 0, 3, 1, 0, 0, 0]),
  (3303, 4, true, 4, [0, 1, 2, 1, 2, 2, 2, 1, 4, 0, 0, 0, 3, 0, 0, 0, 4, 3, 0, 0, 0]),
  (3308, 4, true, 3, [0, 3, 0, 2, 1, 1, 0, 0, 1, 1, 0, 3, 2, 0, 0, 0, 3, 2, 0, 0, 0]),
  (3309, 4, true, 4, [0, 1, 0, 3, 2, 2, 2, 0, 4, 1, 0, 2, 3, 0, 0, 0, 4, 3, 0, 0, 0]),
  (3310, 2, true, 4, [0, 1, 2, 1, 4, 2, 0, 1, 0, 2, 0, 3, 3, 2, 0, 0, 4, 3, 0, 0, 0]),
  (3311, 2, true, 5, [0, 2, 1, 2, 1, 1, 1, 2, 4, 3, 0, 0, 4, 0, 0, 0, 5, 3, 0, 0, 0]),
  (3326, 8, true, 4, [0, 3, 2, 4, 1, 1, 0, 1, 0, 2, 1, 3, 3, 4, 0, 0, 4, 2, 0, 0, 0]),
  (3327, 8, true, 5, [0, 1, 3, 4, 2, 2, 2, 1, 5, 3, 0, 2, 4, 3, 0, 0, 5, 4, 0, 0, 0]),
  (507, 8, false, 4, []),
  (1465, 2, true, 3, [0, 1, 0, 2, 2, 1, 2, 0, 0, 1, 0, 3, 0, 3, 1, 0, 3, 0, 0, 0, 0]),
  (1467, 2, true, 4, [0, 2, 3, 1, 1, 1, 1, 2, 0, 3, 0, 4, 0, 3, 0, 0, 4, 0, 0, 0, 0]),
  (1531, 8, true, 5, [0, 2, 3, 1, 1, 1, 1, 2, 0, 3, 0, 4, 4, 3, 0, 0, 5, 0, 0, 0, 0]),
  (511, 12, false, 4, []),
  (1468, 2, true, 3, [1, 0, 1, 2, 2, 0, 0, 0, 2, 0, 1, 3, 0, 3, 0, 0, 2, 0, 0, 0, 0]),
  (1469, 1, true, 4, [2, 0, 3, 1, 1, 0, 1, 0, 2, 0, 3, 4, 0, 4, 0, 0, 3, 0, 0, 0, 0]),
  (1471, 2, true, 4, [0, 1, 2, 3, 3, 1, 2, 4, 3, 1, 4, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0]),
  (1532, 4, true, 3, [0, 3, 2, 1, 1, 2, 0, 0, 1, 2, 0, 3, 3, 2, 0, 0, 1, 0, 0, 0, 0]),
  (1533, 2, true, 4, [0, 1, 4, 2, 2, 1, 2, 0, 3, 1, 4, 0, 3, 0, 1, 0, 4, 0, 0, 0, 0]),
  (1535, 4, true, 5, [0, 2, 3, 4, 1, 1, 1, 2, 4, 3, 0, 1, 4, 3, 0, 0, 5, 0, 0, 0, 0]),
  (3440, 12, true, 2, [0, 1, 2, 0, 1, 2, 0, 0, 0, 0, 2, 1, 2, 0, 0, 0, 1, 0, 0, 0, 0]),
  (3441, 2, true, 3, [0, 1, 1, 0, 2, 2, 2, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 0, 0, 0, 0]),
  (3443, 2, true, 4, [0, 2, 1, 4, 2, 1, 1, 2, 0, 0, 3, 0, 3, 0, 4, 0, 4, 0, 0, 0, 0]),
  (3448, 4, true, 3, [0, 3, 0, 1, 3, 1, 0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 3, 2, 0, 0, 0]),
  (3449, 1, true, 4, [0, 2, 2, 1, 1, 1, 1, 0, 0, 2, 3, 0, 3, 0, 4, 0, 4, 0, 0, 0, 0]),
  (3451, 2, true, 5, [0, 2, 3, 1, 1, 1, 1, 2, 0, 3, 0, 4, 4, 0, 0, 0, 5, 3, 0, 0, 0]),
  (3447, 6, true, 4, [0, 1, 2, 3, 1, 2, 2, 1, 3, 0, 4, 0, 3, 0, 4, 0, 4, 0, 0, 0, 0]),
  (3452, 2, true, 3, [0, 3, 0, 1, 3, 1, 0, 0, 1, 2, 0, 3, 1, 0, 2, 0, 3, 2, 0, 0, 0]),
  (3453, 1, true, 4, [0, 1, 4, 2, 2, 2, 2, 0, 3, 1, 4, 0, 3, 0, 1, 0, 4, 0, 0, 0, 0]),
  (3455, 2, true, 5, [0, 2, 3, 4, 1, 1, 1, 2, 4, 3, 0, 1, 4, 0, 0, 0, 5, 3, 0, 0, 0]),
  (3576, 8, true, 3, []),
  (3577, 4, true, 4, [0, 1, 3, 2, 2, 2, 2, 0, 0, 1, 4, 0, 3, 0, 1, 0, 4, 3, 0, 0, 0]),
  (3578, 2, true, 4, [0, 3, 2, 1, 1, 2, 0, 1, 0, 2, 0, 3, 3, 2, 0, 0, 4, 1, 0, 0, 0]),
  (3579, 2, true, 5, [0, 2, 3, 1, 1, 1, 1, 2, 0, 3, 0, 4, 4, 3, 0, 0, 5, 4, 0, 0, 0]),
  (3582, 4, true, 4, [0, 3, 1, 2, 2, 1, 0, 2, 0, 1, 4, 3, 3, 1, 4, 0, 4, 2, 0, 0, 0]),
  (3583, 4, true, 5, [0, 1, 3, 4, 2, 2, 2, 1, 5, 3, 0, 2, 4, 3, 0, 0, 5, 4, 0, 0, 0]),
  (7672, 72, true, 3, []),
  (7673, 12, true, 4, [0, 1, 3, 2, 2, 2, 2, 0, 0, 1, 4, 0, 3, 0, 4, 0, 4, 3, 1, 0, 0]),
  (7675, 12, true, 5, [0, 2, 4, 1, 1, 3, 1, 2, 0, 3, 0, 5, 4, 3, 0, 0, 5, 4, 1, 0, 0]),
  (7679, 36, true, 5, [0, 1, 2, 3, 3, 4, 2, 3, 4, 1, 5, 0, 4, 0, 5, 0, 5, 3, 1, 0, 0]),
  (1023, 120, false, 4, []),
  (1972, 48, false, 3, []),
  (1973, 6, true, 4, [1, 0, 2, 4, 1, 2, 4, 0, 1, 0, 2, 3, 0, 3, 4, 0, 0, 0, 0, 0, 0]),
  (1975, 4, true, 4, [2, 0, 1, 4, 2, 1, 1, 4, 2, 0, 3, 0, 0, 4, 3, 1, 0, 0, 0, 0, 0]),
  (1983, 6, true, 4, [0, 1, 2, 3, 4, 1, 2, 4, 3, 1, 4, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0]),
  (2047, 24, true, 5, [0, 2, 4, 1, 3, 1, 1, 2, 3, 3, 4, 0, 4, 0, 1, 2, 5, 0, 0, 0, 0]),
  (3873, 72, false, 2, []),
  (3875, 8, true, 3, [0, 2, 1, 2, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 3, 1, 3, 0, 0, 0, 0]),
  (3883, 4, true, 4, [0, 1, 2, 1, 0, 2, 3, 1, 0, 2, 0, 0, 0, 0, 3, 4, 4, 0, 0, 0, 0]),
  (3947, 12, true, 5, [0, 1, 2, 3, 1, 2, 4, 1, 0, 2, 0, 0, 3, 0, 4, 5, 5, 0, 0, 0, 0]),
  (3885, 4, true, 3, [0, 1, 0, 3, 2, 2, 2, 0, 3, 1, 0, 2, 0, 0, 1, 0, 3, 0, 0, 0, 0]),
  (3887, 2, true, 4, [0, 2, 1, 2, 0, 1, 1, 2, 3, 3, 0, 0, 0, 0, 4, 1, 4, 0, 0, 0, 0]),
  (3948, 4, true, 3, [0, 1, 0, 1, 2, 2, 0, 0, 2, 2, 0, 3, 3, 0, 1, 0, 1, 0, 0, 0, 0]),
  (3949, 2, true, 4, [0, 2, 0, 3, 1, 1, 1, 0, 3, 2, 0, 1, 3, 0, 2, 0, 4, 0, 0, 0, 0]),
  (3950, 4, true, 4, [0, 0, 1, 3, 4, 2, 0, 2, 3, 1, 0, 4, 3, 0, 0, 2, 4, 1, 0, 0, 0]),
  (3951, 2, true, 5, [0, 1, 2, 4, 1, 2, 2, 1, 4, 3, 0, 0, 4, 0, 3, 2, 5, 0, 0, 0, 0]),
  (3903, 8, true, 4, [0, 1, 2, 3, 0, 2, 2, 4, 3, 1, 4, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0]),
  (3958, 2, true, 4, [2, 3, 0, 2, 1, 1, 0, 1, 2, 0, 1, 3, 3, 0, 4, 0, 0, 4, 0, 0, 0]),
  (3959, 2, true, 4, [0, 1, 2, 4, 1, 2, 2, 1, 4, 0, 0, 3, 3, 0, 0, 2, 4, 3, 0, 0, 0]),
  (3966, 2, true, 4, [0, 3, 1, 2, 3, 1, 0, 2, 0, 4, 1, 3, 1, 0, 4, 0, 3, 2, 0, 0, 0]),
  (3967, 2, true, 5, [0, 2, 3, 1, 2, 1, 1, 2, 0, 3, 4, 5, 4, 0, 1, 0, 5, 3, 0, 0, 0]),
  (4094, 12, true, 4, []),
  (4095, 12, true, 5, [0, 1, 3, 4, 2, 2, 2, 1, 5, 3, 0, 2, 4, 3, 0, 1, 5, 4, 0, 0, 0]),
  (7902, 16, true, 4, [0, 0, 2, 3, 1, 1, 0, 1, 3, 2, 1, 0, 3, 4, 0, 0, 4, 2, 0, 0, 0]),
  (7903, 16, true, 5, [0, 1, 3, 4, 2, 2, 2, 1, 5, 3, 0, 0, 4, 3, 0, 1, 5, 4, 0, 0, 0]),
  (7915, 10, true, 5, [0, 2, 4, 2, 1, 1, 1, 2, 0, 3, 0, 1, 4, 3, 0, 0, 5, 0, 3, 0, 0]),
  (7916, 12, true, 3, [0, 0, 2, 1, 2, 1, 0, 0, 1, 2, 0, 3, 1, 3, 0, 0, 3, 2, 0, 0, 0]),
  (7917, 2, true, 4, [0, 1, 0, 3, 2, 2, 2, 0, 4, 1, 0, 2, 3, 0, 0, 4, 4, 3, 1, 0, 0]),
  (7919, 2, true, 5, [0, 2, 3, 4, 1, 1, 1, 2, 4, 3, 0, 1, 4, 0, 0, 2, 5, 3, 0, 0, 0]),
  (7934, 4, true, 4, [0, 0, 1, 2, 3, 3, 0, 2, 3, 3, 1, 4, 1, 4, 0, 0, 4, 2, 0, 0, 0]),
  (7935, 4, true, 5, [0, 1, 3, 4, 2, 2, 2, 1, 5, 3, 0, 2, 4, 3, 0, 1, 5, 4, 0, 0, 0]),
  (8185, 8, true, 4, [0, 1, 0, 2, 3, 2, 2, 0, 0, 4, 3, 1, 1, 4, 2, 0, 3, 0, 4, 0, 0]),
  (8187, 4, true, 5, [0, 2, 4, 1, 3, 1, 1, 2, 0, 3, 4, 5, 4, 0, 1, 2, 5, 3, 0, 0, 0]),
  (8191, 12, true, 5, [0, 1, 2, 3, 4, 3, 2, 4, 3, 1, 5, 0, 3, 0, 5, 2, 5, 4, 1, 0, 0]),
  (16350, 48, true, 4, [0, 0, 1, 1, 2, 2, 0, 2, 4, 3, 2, 0, 1, 3, 0, 4, 4, 1, 3, 0, 0]),
  (16351, 16, true, 5, [0, 1, 4, 4, 2, 2, 2, 1, 5, 3, 0, 0, 4, 3, 0, 5, 5, 4, 3, 1, 0]),
  (16383, 48, true, 5, []),
  (32767, 720, true, 5, [])
]

private theorem check2_nodup : checkNodup (reps2.map (fun e => fastGInv 2 e.1)) = true := rfl
private theorem check2_all : reps2.all (checkCensusEntry 2) = true := rfl
private theorem check2_sum : (reps2.map (fun e => Nat.factorial 2 / e.2.1)).sum = 2 ^ (2 * (2 - 1) / 2) := rfl

private theorem check3_nodup : checkNodup (reps3.map (fun e => fastGInv 3 e.1)) = true := rfl
private theorem check3_all : reps3.all (checkCensusEntry 3) = true := rfl
private theorem check3_sum : (reps3.map (fun e => Nat.factorial 3 / e.2.1)).sum = 2 ^ (3 * (3 - 1) / 2) := rfl

private theorem check4_nodup : checkNodup (reps4.map (fun e => fastGInv 4 e.1)) = true := rfl
private theorem check4_all : reps4.all (checkCensusEntry 4) = true := rfl
private theorem check4_sum : (reps4.map (fun e => Nat.factorial 4 / e.2.1)).sum = 2 ^ (4 * (4 - 1) / 2) := rfl

private theorem check5_nodup : checkNodup (reps5.map (fun e => fastGInv 5 e.1)) = true := rfl
private theorem check5_all : reps5.all (checkCensusEntry 5) = true := rfl
private theorem check5_sum : (reps5.map (fun e => Nat.factorial 5 / e.2.1)).sum = 2 ^ (5 * (5 - 1) / 2) := rfl

set_option maxRecDepth 20000 in
private theorem check6_nodup : checkNodup (reps6.map (fun e => fastGInv 6 e.1)) = true := rfl
private theorem check6_all_a : (reps6.take 50).all (checkCensusEntry 6) = true := rfl
private theorem check6_all_b : ((reps6.drop 50).take 50).all (checkCensusEntry 6) = true := rfl
private theorem check6_all_c : (reps6.drop 100).all (checkCensusEntry 6) = true := rfl
private theorem check6_all : reps6.all (checkCensusEntry 6) = true := by
  have h1 : reps6 = reps6.take 50 ++ ((reps6.drop 50).take 50 ++ reps6.drop 100) := by
    have hsplit : reps6.drop 50 = (reps6.drop 50).take 50 ++ (reps6.drop 50).drop 50 :=
      (List.take_append_drop 50 (reps6.drop 50)).symm
    rw [List.drop_drop] at hsplit
    rw [← hsplit, List.take_append_drop]
  rw [h1, List.all_append, List.all_append, check6_all_a, check6_all_b, check6_all_c]
  rfl
set_option maxRecDepth 20000 in
private theorem check6_sum : (reps6.map (fun e => Nat.factorial 6 / e.2.1)).sum = 2 ^ (6 * (6 - 1) / 2) := rfl

/-- Helper predicates on `UnlabeledGraph n` lifted from isomorphism-invariant graph properties. -/
def UnlabeledConnected {n : ℕ} : UnlabeledGraph n → Prop :=
  Quotient.lift (fun G => G.val.Connected) (fun _ _ ⟨e⟩ => propext (connected_iff_of_iso e))

theorem unlabeledIsType1_sound {n : ℕ} (G H : LabeledGraph n) (h : (graphIsoSetoid n).r G H) :
    (@IsType1 (Fin n) _ G.val (Classical.decRel G.val.Adj)) = (@IsType1 (Fin n) _ H.val (Classical.decRel H.val.Adj)) := by
  rcases h with ⟨e⟩
  exact propext (@isType1_iff_of_iso (Fin n) (Fin n) _ _ _ _ G.val (Classical.decRel G.val.Adj) H.val (Classical.decRel H.val.Adj) e)

theorem unlabeledIsType2_sound {n : ℕ} (G H : LabeledGraph n) (h : (graphIsoSetoid n).r G H) :
    (@IsType2 (Fin n) _ G.val (Classical.decRel G.val.Adj)) = (@IsType2 (Fin n) _ H.val (Classical.decRel H.val.Adj)) := by
  rcases h with ⟨e⟩
  exact propext (@isType2_iff_of_iso (Fin n) (Fin n) _ _ _ _ G.val (Classical.decRel G.val.Adj) H.val (Classical.decRel H.val.Adj) e)

def UnlabeledIsType1 {n : ℕ} : UnlabeledGraph n → Prop :=
  Quotient.lift (fun G => @IsType1 (Fin n) _ G.val (Classical.decRel G.val.Adj)) unlabeledIsType1_sound

def UnlabeledIsType2 {n : ℕ} : UnlabeledGraph n → Prop :=
  Quotient.lift (fun G => @IsType2 (Fin n) _ G.val (Classical.decRel G.val.Adj)) unlabeledIsType2_sound

/-! ## Section 3: The 9 Connected Type-2 Graphs on `2 ≤ n ≤ 6` Vertices -/

/-- The 9 connected Type-2 graphs on `2 ≤ n ≤ 6` vertices, matching `reps2..reps6` exactly. -/
abbrev T2_K2 : SimpleGraph (Fin 2) := bitGraph 2 1
abbrev T2_C4 : SimpleGraph (Fin 4) := bitGraph 4 30
abbrev T2_K4 : SimpleGraph (Fin 4) := bitGraph 4 63
abbrev T2_C5 : SimpleGraph (Fin 5) := bitGraph 5 236
abbrev T2_K33MinusE : SimpleGraph (Fin 6) := bitGraph 6 3576
abbrev T2_K33 : SimpleGraph (Fin 6) := bitGraph 6 7672
abbrev T2_K6MinusK13K2 : SimpleGraph (Fin 6) := bitGraph 6 4094
abbrev T2_K6MinusE : SimpleGraph (Fin 6) := bitGraph 6 16383
abbrev T2_K6 : SimpleGraph (Fin 6) := bitGraph 6 32767

private theorem edgeFinset_card_bitGraph {n mask m : ℕ}
    (h : sumFin n (fastDeg n mask) = 2 * m) : (bitGraph n mask).edgeFinset.card = m := by
  have h2m : 2 * (bitGraph n mask).edgeFinset.card = 2 * m := by
    rw [← (bitGraph n mask).sum_degrees_eq_twice_card_edges, ← h, sumFin_eq_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← vDeg_eq_degree, ← fastDeg_eq]
  omega

/-- Helper predicate selecting vertices via `keepV` and all edges. -/
private def keepElem {V : Type*} {G : SimpleGraph V} (keepV : V → Bool) : TotalElem G → Bool
  | Sum.inl v => keepV v
  | Sum.inr _ => true

/-- Helper: uniform dual `y = 1/c` on all elements except an optional omitted vertex `keepV`. -/
private theorem fractional_ge_omit_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (keepV : V → Bool) (c : ℕ) (hc : 0 < c)
    (hbound : ∀ I : Finset (TotalElem G), IsTotalIndep G I →
      (I.filter fun x => keepElem keepV x = true).card ≤ c)
    (P : FractionalTotalColoring G) :
    (((Finset.univ.filter fun v : V => keepV v = true).card + G.edgeFinset.card : ℕ) : ℚ) / (c : ℚ) ≤
      P.totalWeight := by
  let D : FractionalTotalDual G :=
    { y := fun x => if keepElem keepV x = true then (1 : ℚ) / (c : ℚ) else 0
      nonneg := fun x => by split_ifs <;> positivity
      feasible := fun I hI => by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hle : (I.filter fun x => keepElem keepV x = true).card ≤ c := hbound I hI
        rw [div_le_one (Nat.cast_pos.mpr hc)]
        exact_mod_cast hle }
  have hdw : D.dualWeight =
      (((Finset.univ.filter fun v : V => keepV v = true).card + G.edgeFinset.card : ℕ) : ℚ) / (c : ℚ) := by
    unfold FractionalTotalDual.dualWeight
    rw [Fintype.sum_sum_type]
    have h1 : (∑ v : V, D.y (Sum.inl v)) =
        ((Finset.univ.filter fun v : V => keepV v = true).card : ℚ) * ((1 : ℚ) / (c : ℚ)) := by
      have hcongr : (∑ v : V, D.y (Sum.inl v)) =
          ∑ v : V, if keepV v = true then (1 : ℚ) / (c : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : keepV v = true <;> simp [D, keepElem, hv]
      rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ e : G.edgeSet, D.y (Sum.inr e)) = (G.edgeFinset.card : ℚ) * ((1 : ℚ) / (c : ℚ)) := by
      have hcongr : (∑ e : G.edgeSet, D.y (Sum.inr e)) = ∑ _ : G.edgeSet, (1 : ℚ) / (c : ℚ) := by
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp [D, keepElem]
      rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_edgeSet_eq_card_edgeFinset]
    rw [h1, h2]
    push_cast; ring
  rw [← hdw]
  exact fractional_weak_duality G P D

/-- Helper: from `FracTotalEq G q` with `Δ + 1 < q`, plus a proper `(Δ + 2)`-total coloring and `⌈q⌉ = Δ + 2`,
deduce `IsType2 G`, `ChiTotalEq G (Δ + 2)`, `ZeroRoundingGap G`, and `(Δ : ℚ) + 1 < q`. -/
private theorem type2_and_zeroGap_of_frac {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℚ} {d : ℕ}
    (hΔ : G.maxDegree = d) (hfrac : FracTotalEq G q) (hgt : (d : ℚ) + 1 < q)
    (hcol : HasProperTotalColoring G (d + 2)) (hceil : ⌈q⌉ = (d + 2 : ℤ)) :
    IsType2 G ∧ ChiTotalEq G (d + 2) ∧ ZeroRoundingGap G ∧ (G.maxDegree : ℚ) + 1 < q := by
  have hno : ¬ HasProperTotalColoring G (d + 1) := by
    intro hc
    obtain ⟨P, hP⟩ := exists_frac_of_hasProperTotalColoring G hc
    have hle := hfrac.2 P
    rw [hP] at hle; push_cast at hle; linarith
  have ht2 : IsType2 G := by rw [IsType2, hΔ]; exact ⟨hno, hcol⟩
  have hchi : ChiTotalEq G (d + 2) := by
    have := chiTotalEq_of_isType2 G ht2; rwa [hΔ] at this
  exact ⟨ht2, hchi, ⟨q, d + 2, hfrac, hchi, by exact_mod_cast hceil⟩, by rw [hΔ]; exact hgt⟩

/-- Helper: `IsConformable` witness from explicit vertex coloring on `Fin n`. -/
private theorem conformable_of_col {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΔ : G.maxDegree = d) (c : Fin n → Fin (d + 1))
    (hprop : ∀ u v : Fin n, G.Adj u v → c u ≠ c v)
    (hbad : (Finset.univ.filter fun col : Fin (d + 1) =>
      (Finset.univ.filter fun v : Fin n => c v = col).card % 2 ≠ n % 2).card ≤ deficiency G) :
    IsConformable G := by
  have hΔ1 : d + 1 = G.maxDegree + 1 := congrArg (· + 1) hΔ.symm
  refine ⟨fun v => Fin.cast hΔ1 (c v), fun u v huv heq => hprop u v huv (fin_cast_inj heq), ?_⟩
  refine le_trans (le_of_eq ?_) hbad
  refine Finset.card_bij (fun col _ => Fin.cast hΔ1.symm col) ?_ ?_ ?_
  · intro col hcol
    rw [Finset.mem_filter] at hcol ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hfe : (Finset.univ.filter fun v : Fin n => c v = Fin.cast hΔ1.symm col) =
        (Finset.univ.filter fun v : Fin n => Fin.cast hΔ1 (c v) = col) := by
      ext v; simp [Fin.ext_iff]
    rw [hfe]; simpa [Fintype.card_fin] using hcol.2
  · intro a _ b _ h; exact fin_cast_inj h
  · intro col hcol
    rw [Finset.mem_filter] at hcol
    refine ⟨Fin.cast hΔ1 col, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; rfl⟩
    have hfe : (Finset.univ.filter fun v : Fin n => Fin.cast hΔ1 (c v) = Fin.cast hΔ1 col) =
        (Finset.univ.filter fun v : Fin n => c v = col) := by
      ext v; simp [Fin.ext_iff]
    rw [hfe]; simpa [Fintype.card_fin] using hcol.2

/-- 1. `K_2` (`T2_K2 = bitGraph 2 1`): `χ_f'' = 3`, Type 2, `⌈χ_f''⌉ = χ'' = 3`, non-conformable. -/
theorem t2_K2_props :
    T2_K2 = (⊤ : SimpleGraph (Fin 2)) ∧
    FracTotalEq T2_K2 3 ∧ IsType2 T2_K2 ∧ ChiTotalEq T2_K2 3 ∧
    ZeroRoundingGap T2_K2 ∧ ¬ IsConformable T2_K2 := by
  have heq : T2_K2 = (⊤ : SimpleGraph (Fin 2)) := by
    ext u v; fin_cases u <;> fin_cases v <;> decide
  have hΔ : T2_K2.maxDegree = 1 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 2 1 1 = true)
  have hcol : HasProperTotalColoring T2_K2 3 :=
    hasProperTotalColoring_of_checkTotalCol (by omega) (rfl : checkTotalCol 2 1 3 [0, 1, 2] = true)
  have hfrac : FracTotalEq T2_K2 3 := by
    refine ⟨exists_frac_of_hasProperTotalColoring T2_K2 hcol, fun P => ?_⟩
    have h := fractional_ge_omegaTotal T2_K2 P
    rw [omegaTotal_eq_three_of_maxDegree_eq_one T2_K2 hΔ] at h
    exact_mod_cast h
  have ⟨ht2, hchi, hzg, _⟩ := type2_and_zeroGap_of_frac T2_K2 hΔ hfrac (by norm_num) hcol (by norm_num)
  have hnc : ¬ IsConformable T2_K2 := by
    rintro ⟨c, hc_prop, hc_bad⟩
    have hdef : deficiency T2_K2 = 0 := by
      have h := deficiency_add_two_mul_edges T2_K2
      have hE := edgeFinset_card_bitGraph (n := 2) (mask := 1) (m := 1) rfl
      rw [hE, Fintype.card_fin, hΔ] at h; omega
    rw [hdef, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc_bad
    have hne : c 0 ≠ c 1 := hc_prop 0 1 (by decide)
    have hc0 : (Finset.univ.filter fun v : Fin 2 => c v = c 0) = {0} := by
      ext v; fin_cases v <;> simp [hne.symm]
    have h0 := hc_bad (Finset.mem_univ (c 0))
    rw [hc0, Finset.card_singleton, Fintype.card_fin] at h0; simp at h0
  exact ⟨heq, hfrac, ht2, hchi, hzg, hnc⟩

/-- 2. `C_4` (`T2_C4 = bitGraph 4 30`): isomorphic to `K_{2,2}`, `χ_f'' = 4`, Type 2, conformable. -/
theorem t2_C4_props :
    Nonempty (T2_C4 ≃g CompleteBipartite 2) ∧
    FracTotalEq T2_C4 4 ∧ IsType2 T2_C4 ∧ ChiTotalEq T2_C4 4 ∧
    ZeroRoundingGap T2_C4 ∧ IsConformable T2_C4 := by
  let e : T2_C4 ≃g CompleteBipartite 2 :=
    { toFun := fun v => match v with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1
      invFun := fun x => match x with | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
      left_inv := fun v => by fin_cases v <;> rfl
      right_inv := fun x => by rcases x with i | i <;> fin_cases i <;> rfl
      map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide }
  have hΔ : T2_C4.maxDegree = 2 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 4 30 2 = true)
  have hfrac : FracTotalEq T2_C4 4 := by
    have h := completeBipartite_fracTotalEq (n := 2) (by omega)
    norm_num at h
    exact (fracTotalEq_iff_of_iso e).mpr h
  have hcol : HasProperTotalColoring T2_C4 4 :=
    hasProperTotalColoring_of_checkTotalCol (by omega)
      (rfl : checkTotalCol 4 30 4 [0, 0, 1, 3, 0, 2, 3, 1, 2, 0] = true)
  have ⟨ht2, hchi, hzg, _⟩ := type2_and_zeroGap_of_frac T2_C4 hΔ hfrac (by norm_num) hcol (by norm_num)
  have hconf : IsConformable T2_C4 := by
    have hdef : deficiency T2_C4 = 0 := by
      have h := deficiency_add_two_mul_edges T2_C4
      have hE := edgeFinset_card_bitGraph (n := 4) (mask := 30) (m := 4) rfl
      rw [hE, Fintype.card_fin, hΔ] at h; omega
    exact conformable_of_col T2_C4 hΔ ![0, 0, 1, 1] (by decide) (by rw [hdef]; decide)
  exact ⟨⟨e⟩, hfrac, ht2, hchi, hzg, hconf⟩

/-- 3. `K_4` (`T2_K4 = bitGraph 4 63`): `χ_f'' = 5`, Type 2, non-conformable. -/
theorem t2_K4_props :
    T2_K4 = (⊤ : SimpleGraph (Fin 4)) ∧
    FracTotalEq T2_K4 5 ∧ IsType2 T2_K4 ∧ ChiTotalEq T2_K4 5 ∧
    ZeroRoundingGap T2_K4 ∧ ¬ IsConformable T2_K4 := by
  have heq : T2_K4 = (⊤ : SimpleGraph (Fin 4)) := by
    ext u v; fin_cases u <;> fin_cases v <;> decide
  have hΔ : T2_K4.maxDegree = 3 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 4 63 3 = true)
  have hE : T2_K4.edgeFinset.card = 6 := edgeFinset_card_bitGraph (n := 4) (mask := 63) (m := 6) rfl
  have hcol : HasProperTotalColoring T2_K4 5 :=
    hasProperTotalColoring_of_checkTotalCol (by omega)
      (rfl : checkTotalCol 4 63 5 [0, 1, 2, 3, 2, 4, 3, 1, 4, 0] = true)
  have hfrac : FracTotalEq T2_K4 5 := by
    refine ⟨exists_frac_of_hasProperTotalColoring T2_K4 hcol, fun P => ?_⟩
    have hlb := fractional_ge_omit_vertex T2_K4 (fun _ => true) 2 (by omega) (fun I hI => ?_) P
    · have hV : (Finset.univ.filter fun _ : Fin 4 => true = true).card = 4 := by decide
      rw [hV, hE] at hlb; norm_num at hlb; exact hlb
    · have h1 := card_verts_add_two_mul_edges_le T2_K4 hI
      rw [Fintype.card_fin] at h1
      have hS : (indepVerts T2_K4 I).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb; by_contra hne
        exact hI _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 (by rw [heq]; exact hne)
      have hfilt : (I.filter fun x => keepElem (fun _ : Fin 4 => true) x = true) = I := by
        ext x; rw [Finset.mem_filter]; cases x <;> simp only [keepElem, and_true]
      rw [hfilt, card_eq_indepVerts_add_indepEdges]; omega
  have ⟨ht2, hchi, hzg, _⟩ := type2_and_zeroGap_of_frac T2_K4 hΔ hfrac (by norm_num) hcol (by norm_num)
  have hnc : ¬ IsConformable T2_K4 := by
    rintro ⟨c, hc_prop, hc_bad⟩
    have hdef : deficiency T2_K4 = 0 := by
      have h := deficiency_add_two_mul_edges T2_K4; rw [hE, Fintype.card_fin, hΔ] at h; omega
    rw [hdef, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc_bad
    have hc0 : (Finset.univ.filter fun v : Fin 4 => c v = c 0) = {0} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; by_contra hne; exact hc_prop v 0 (by rw [heq]; exact hne) h
      · rintro rfl; rfl
    have h0 := hc_bad (Finset.mem_univ (c 0))
    rw [hc0, Finset.card_singleton, Fintype.card_fin] at h0; simp at h0
  exact ⟨heq, hfrac, ht2, hchi, hzg, hnc⟩

/-- 4. `C_5` (`T2_C5 = bitGraph 5 236`): isomorphic to `OddCycle 2`, `χ_f'' = 10/3`, Type 2, non-conformable. -/
theorem t2_C5_props :
    Nonempty (T2_C5 ≃g OddCycle 2) ∧
    FracTotalEq T2_C5 (10 / 3) ∧ IsType2 T2_C5 ∧ ChiTotalEq T2_C5 4 ∧
    ZeroRoundingGap T2_C5 ∧ ¬ IsConformable T2_C5 := by
  let e : T2_C5 ≃g OddCycle 2 :=
    { toFun := ![0, 3, 2, 1, 4]
      invFun := ![0, 3, 2, 1, 4]
      left_inv := fun v => by fin_cases v <;> rfl
      right_inv := fun v => by fin_cases v <;> rfl
      map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide }
  have hΔ : T2_C5.maxDegree = 2 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 5 236 2 = true)
  have hE : T2_C5.edgeFinset.card = 5 := edgeFinset_card_bitGraph (n := 5) (mask := 236) (m := 5) rfl
  have hcol : HasProperTotalColoring T2_C5 4 :=
    hasProperTotalColoring_of_checkTotalCol (by omega)
      (rfl : checkTotalCol 5 236 4 [0, 1, 0, 1, 2, 0, 0, 2, 2, 0, 3, 1, 0, 0, 0] = true)
  let primalC5 : List (ℕ × ℕ × ℕ) :=
    [(1, 3, 32), (1, 5, 128), (1, 1, 160), (1, 24, 4), (1, 10, 64),
     (1, 8, 68), (1, 20, 8), (1, 16, 12), (1, 4, 136), (1, 2, 96)]
  have hfrac : FracTotalEq T2_C5 (10 / 3) := by
    refine ⟨?_, fun P => ?_⟩
    · obtain ⟨P, hP⟩ := exists_frac_of_checkFracPrimal (rfl : checkFracPrimal 5 236 3 primalC5 = true)
      have hs : (primalC5.map Prod.fst).sum = 10 := rfl
      exact ⟨P, by rw [hP, hs]; norm_num⟩
    · have hlb := fractional_ge_omit_vertex T2_C5 (fun _ => true) 3 (by omega) (fun I hI => ?_) P
      · have hV : (Finset.univ.filter fun _ : Fin 5 => true = true).card = 5 := by decide
        rw [hV, hE] at hlb; norm_num at hlb; exact hlb
      · have h1 := card_verts_add_two_mul_edges_le T2_C5 hI
        rw [Fintype.card_fin] at h1
        have hS : (indepVerts T2_C5 I).card ≤ 2 := by
          have hno3 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
              T2_C5.Adj a b ∨ T2_C5.Adj a c ∨ T2_C5.Adj b c := by decide
          by_contra hgt; push Not at hgt
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (indepVerts T2_C5 I).card)
          have hcard2 : 1 ≤ ((indepVerts T2_C5 I).erase a |>.erase b).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
                Finset.card_erase_of_mem ha]; omega
          obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard2
          have hcb := (Finset.mem_erase.mp hc).1
          have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          have hc' := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
          rcases hno3 a b c hab hca.symm hcb.symm with h | h | h
          · exact hI _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 h
          · exact hI _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hc').2 h
          · exact hI _ (Finset.mem_filter.mp hb).2 _ (Finset.mem_filter.mp hc').2 h
        have hfilt : (I.filter fun x => keepElem (fun _ : Fin 5 => true) x = true) = I := by
          ext x; rw [Finset.mem_filter]; cases x <;> simp only [keepElem, and_true]
        rw [hfilt, card_eq_indepVerts_add_indepEdges]; omega
  have ⟨ht2, hchi, hzg, _⟩ := type2_and_zeroGap_of_frac T2_C5 hΔ hfrac (by norm_num) hcol (by norm_num)
  have hnc : ¬ IsConformable T2_C5 := by
    rintro ⟨c, hc_prop, hc_bad⟩
    have hdef : deficiency T2_C5 = 0 := by
      have h := deficiency_add_two_mul_edges T2_C5; rw [hE, Fintype.card_fin, hΔ] at h; omega
    rw [hdef, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc_bad
    have hno3 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
        T2_C5.Adj a b ∨ T2_C5.Adj a c ∨ T2_C5.Adj b c := by decide
    have hle1 : ∀ col : Fin (T2_C5.maxDegree + 1),
        (Finset.univ.filter fun v : Fin 5 => c v = col).card ≤ 1 := by
      intro col
      have hodd : (Finset.univ.filter fun v : Fin 5 => c v = col).card % 2 = 1 := by
        have h := hc_bad (Finset.mem_univ col); rw [Fintype.card_fin] at h; omega
      have hle2 : (Finset.univ.filter fun v : Fin 5 => c v = col).card ≤ 2 := by
        by_contra hgt; push Not at hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun v : Fin 5 => c v = col).card)
        have hc3 : 1 ≤ ((Finset.univ.filter fun v : Fin 5 => c v = col).erase a |>.erase b).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
              Finset.card_erase_of_mem ha]; omega
        obtain ⟨d, hd⟩ := Finset.card_pos.mp hc3
        have hdb := (Finset.mem_erase.mp hd).1
        have hda := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
        have hd' := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
        have hca := (Finset.mem_filter.mp ha).2
        have hcb := (Finset.mem_filter.mp hb).2
        have hcd := (Finset.mem_filter.mp hd').2
        rcases hno3 a b d hab hda.symm hdb.symm with h | h | h
        · exact hc_prop a b h (hca.trans hcb.symm)
        · exact hc_prop a d h (hca.trans hcd.symm)
        · exact hc_prop b d h (hcb.trans hcd.symm)
      omega
    have hsum : ∑ col : Fin (T2_C5.maxDegree + 1),
        (Finset.univ.filter fun v : Fin 5 => c v = col).card = 5 := by
      have heq : ∀ col, (Finset.univ.filter fun v : Fin 5 => c v = col).card =
          ∑ v : Fin 5, if c v = col then 1 else 0 := fun col => by rw [Finset.card_filter]
      simp_rw [heq]; rw [Finset.sum_comm]; simp
    have hbound : ∑ col : Fin (T2_C5.maxDegree + 1),
        (Finset.univ.filter fun v : Fin 5 => c v = col).card ≤ T2_C5.maxDegree + 1 := by
      calc _ ≤ ∑ _col : Fin (T2_C5.maxDegree + 1), 1 := Finset.sum_le_sum fun col _ => hle1 col
        _ = T2_C5.maxDegree + 1 := by simp
    omega
  exact ⟨⟨e⟩, hfrac, ht2, hchi, hzg, hnc⟩

/-- 5. `K_{3,3} - e` (`T2_K33MinusE = bitGraph 6 3576`): `χ_f'' = 13/3`, Type 2, conformable. -/
theorem t2_K33MinusE_props :
    FracTotalEq T2_K33MinusE (13 / 3) ∧ IsType2 T2_K33MinusE ∧ ChiTotalEq T2_K33MinusE 5 ∧
    ZeroRoundingGap T2_K33MinusE ∧ IsConformable T2_K33MinusE := by
  have hΔ : T2_K33MinusE.maxDegree = 3 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 6 3576 3 = true)
  have hE : T2_K33MinusE.edgeFinset.card = 8 := edgeFinset_card_bitGraph (n := 6) (mask := 3576) (m := 8) rfl
  have hcol : HasProperTotalColoring T2_K33MinusE 5 :=
    hasProperTotalColoring_of_checkTotalCol (by omega)
      (rfl : checkTotalCol 6 3576 5 [0, 0, 4, 1, 2, 2, 0, 0, 0, 2, 3, 0, 1, 4, 3, 0, 3, 1, 0, 0, 0] = true)
  let primal : List (ℕ × ℕ × ℕ) :=
    [(1, 36, 136), (2, 36, 80), (2, 8, 1152), (1, 8, 2304), (2, 16, 2056),
     (1, 16, 1056), (1, 3, 32), (1, 2, 96), (1, 3, 256), (1, 1, 272)]
  have hfrac : FracTotalEq T2_K33MinusE (13 / 3) := by
    refine ⟨?_, fun P => ?_⟩
    · obtain ⟨P, hP⟩ := exists_frac_of_checkFracPrimal (rfl : checkFracPrimal 6 3576 3 primal = true)
      have hs : (primal.map Prod.fst).sum = 13 := rfl
      exact ⟨P, by rw [hP, hs]; norm_num⟩
    · let keepV : Fin 6 → Bool := fun v => v != 2
      have hlb := fractional_ge_omit_vertex T2_K33MinusE keepV 3 (by omega) (fun I hI => ?_) P
      · have hV : (Finset.univ.filter fun v : Fin 6 => keepV v = true).card = 5 := by decide
        rw [hV, hE] at hlb; norm_num at hlb; exact hlb
      · let sL := Finset.univ.filter fun v : Fin 6 => v.val < 2 ∧ Sum.inl v ∈ I
        let sR := Finset.univ.filter fun v : Fin 6 => 3 ≤ v.val ∧ Sum.inl v ∈ I
        let M := indepEdges T2_K33MinusE I
        have hcard_filt : (I.filter fun x => keepElem keepV x = true).card =
            sL.card + sR.card + M.card := by
          let inlV : Fin 6 → TotalElem T2_K33MinusE := Sum.inl
          let inrE : T2_K33MinusE.edgeSet → TotalElem T2_K33MinusE := Sum.inr
          have hpart : (I.filter fun x => keepElem keepV x = true) =
              (sL.image inlV ∪ sR.image inlV) ∪ M.image inrE := by
            ext x; rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_image]
            cases x with
            | inl v =>
              simp only [keepElem, keepV, bne_iff_ne, sL, sR, inlV, inrE, Finset.mem_filter, Finset.mem_univ, true_and,
                Sum.inl.injEq, exists_eq_right, reduceCtorEq]
              fin_cases v <;> simp
            | inr e =>
              simp [keepElem, M, indepEdges, inlV, inrE]
          have hd1 : Disjoint (sL.image inlV) (sR.image inlV) := by
            rw [Finset.disjoint_left]; intro x hx hy
            simp only [Finset.mem_image, sL, sR, inlV, Finset.mem_filter] at hx hy
            obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, hEq⟩ := hy
            have := Sum.inl.inj hEq; subst this; omega
          have hd2 : Disjoint (sL.image inlV ∪ sR.image inlV) (M.image inrE) := by
            rw [Finset.disjoint_left]; intro x hx hy
            simp only [Finset.mem_union, Finset.mem_image] at hx hy
            rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hy with ⟨_, _, h⟩ <;> cases h
          rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
              Finset.card_image_of_injective _ Sum.inl_injective,
              Finset.card_image_of_injective _ Sum.inl_injective,
              Finset.card_image_of_injective _ Sum.inr_injective]
        rw [hcard_filt]
        have hM_left : ∀ e : T2_K33MinusE.edgeSet, ∃ u : Fin 6, u.val ≤ 2 ∧ u ∈ e.1 := fun ⟨es, hes⟩ => by
          induction es using Sym2.ind with
          | _ a b =>
            have h : a.val ≤ 2 ∨ b.val ≤ 2 := by revert a b hes; decide
            rcases h with ha | hb
            · exact ⟨a, ha, Sym2.mem_mk_left _ _⟩
            · exact ⟨b, hb, Sym2.mem_mk_right _ _⟩
        have hM_right : ∀ e : T2_K33MinusE.edgeSet, ∃ v : Fin 6, 3 ≤ v.val ∧ v ∈ e.1 := fun ⟨es, hes⟩ => by
          induction es using Sym2.ind with
          | _ a b =>
            have h : 3 ≤ a.val ∨ 3 ≤ b.val := by revert a b hes; decide
            rcases h with ha | hb
            · exact ⟨a, ha, Sym2.mem_mk_left _ _⟩
            · exact ⟨b, hb, Sym2.mem_mk_right _ _⟩
        have hML : sL.card + M.card ≤ 3 := by
          choose fL hfL_le hfL_mem using hM_left
          have hsub : M.image fL ⊆ (Finset.univ.filter fun u : Fin 6 => u.val ≤ 2) \ sL := by
            intro u hu
            obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hu
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfL_le e⟩, fun hs => ?_⟩
            exact hI _ (Finset.mem_filter.mp hs).2.2 _ (Finset.mem_filter.mp heM).2 (hfL_mem e)
          have hinj : Set.InjOn fL M := fun e₁ he₁ e₂ he₂ hEq => by
            by_contra hne
            exact hI _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2
              ⟨hne, fL e₁, hfL_mem e₁, hEq ▸ hfL_mem e₂⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn hinj] at hle
          have hsL_sub : sL ⊆ Finset.univ.filter fun u : Fin 6 => u.val ≤ 2 := fun u hu =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hu).2.1; omega⟩
          rw [Finset.card_sdiff_of_subset hsL_sub] at hle
          have hc3 : (Finset.univ.filter fun u : Fin 6 => u.val ≤ 2).card = 3 := by decide
          have hsL_le3 : sL.card ≤ 3 := hc3 ▸ Finset.card_le_card hsL_sub
          rw [hc3] at hle; omega
        have hMR : sR.card + M.card ≤ 3 := by
          choose fR hfR_ge hfR_mem using hM_right
          have hsub : M.image fR ⊆ (Finset.univ.filter fun v : Fin 6 => 3 ≤ v.val) \ sR := by
            intro v hv
            obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hv
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfR_ge e⟩, fun hs => ?_⟩
            exact hI _ (Finset.mem_filter.mp hs).2.2 _ (Finset.mem_filter.mp heM).2 (hfR_mem e)
          have hinj : Set.InjOn fR M := fun e₁ he₁ e₂ he₂ hEq => by
            by_contra hne
            exact hI _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2
              ⟨hne, fR e₁, hfR_mem e₁, hEq ▸ hfR_mem e₂⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn hinj] at hle
          have hsR_sub : sR ⊆ Finset.univ.filter fun v : Fin 6 => 3 ≤ v.val := fun v hv =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
          rw [Finset.card_sdiff_of_subset hsR_sub] at hle
          have hc3 : (Finset.univ.filter fun v : Fin 6 => 3 ≤ v.val).card = 3 := by decide
          have hsR_le3 : sR.card ≤ 3 := hc3 ▸ Finset.card_le_card hsR_sub
          rw [hc3] at hle; omega
        by_cases hL0 : sL.card = 0
        · omega
        · by_cases hR0 : sR.card = 0
          · omega
          · exfalso
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hL0)
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hR0)
            have hbi : ∀ a b : Fin 6, a.val < 2 → 3 ≤ b.val → T2_K33MinusE.Adj a b := by decide
            exact hI _ (Finset.mem_filter.mp hu).2.2 _ (Finset.mem_filter.mp hv).2.2
              (hbi u v (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hv).2.1)
  have ⟨ht2, hchi, hzg, _⟩ := type2_and_zeroGap_of_frac T2_K33MinusE hΔ hfrac (by norm_num) hcol (by norm_num)
  have hconf : IsConformable T2_K33MinusE := by
    have hdef : deficiency T2_K33MinusE = 2 := by
      have h := deficiency_add_two_mul_edges T2_K33MinusE; rw [hE, Fintype.card_fin, hΔ] at h; omega
    exact conformable_of_col T2_K33MinusE hΔ ![0, 0, 0, 1, 1, 1] (by decide) (by rw [hdef]; decide)
  exact ⟨hfrac, ht2, hchi, hzg, hconf⟩

/-- 6. `K_{3,3}` (`T2_K33 = bitGraph 6 7672`): isomorphic to `CompleteBipartite 3`, `χ_f'' = 5`, Type 2, non-conformable. -/
theorem t2_K33_props :
    Nonempty (T2_K33 ≃g CompleteBipartite 3) ∧
    FracTotalEq T2_K33 5 ∧ IsType2 T2_K33 ∧ ChiTotalEq T2_K33 5 ∧
    ZeroRoundingGap T2_K33 ∧ ¬ IsConformable T2_K33 := by
  let e : T2_K33 ≃g CompleteBipartite 3 :=
    { toFun := fun v => match v with
        | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inl 2
        | 3 => Sum.inr 0 | 4 => Sum.inr 1 | 5 => Sum.inr 2
      invFun := fun x => match x with
        | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inl 2 => 2
        | Sum.inr 0 => 3 | Sum.inr 1 => 4 | Sum.inr 2 => 5
      left_inv := fun v => by fin_cases v <;> rfl
      right_inv := fun x => by rcases x with i | i <;> fin_cases i <;> rfl
      map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide }
  have hΔ : T2_K33.maxDegree = 3 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 6 7672 3 = true)
  have hE : T2_K33.edgeFinset.card = 9 := edgeFinset_card_bitGraph (n := 6) (mask := 7672) (m := 9) rfl
  have hfrac : FracTotalEq T2_K33 5 := by
    have h := completeBipartite_fracTotalEq (n := 3) (by omega)
    norm_num at h
    exact (fracTotalEq_iff_of_iso e).mpr h
  have hcol : HasProperTotalColoring T2_K33 5 :=
    hasProperTotalColoring_of_checkTotalCol (by omega)
      (rfl : checkTotalCol 6 7672 5 [0, 0, 0, 1, 2, 4, 0, 0, 0, 2, 3, 4, 1, 4, 3, 0, 3, 1, 2, 0, 0] = true)
  have ⟨ht2, hchi, hzg, _⟩ := type2_and_zeroGap_of_frac T2_K33 hΔ hfrac (by norm_num) hcol (by norm_num)
  have hnc : ¬ IsConformable T2_K33 := by
    rintro ⟨c, hc_prop, hc_bad⟩
    have hdef : deficiency T2_K33 = 0 := by
      have h := deficiency_add_two_mul_edges T2_K33; rw [hE, Fintype.card_fin, hΔ] at h; omega
    rw [hdef, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc_bad
    have hbi : ∀ u v : Fin 6, u.val < 3 → ¬ v.val < 3 → T2_K33.Adj u v := by decide
    have heven_left : ∀ col : Fin (T2_K33.maxDegree + 1),
        (Finset.univ.filter fun v : Fin 6 => v.val < 3 ∧ c v = col).card % 2 = 0 := by
      intro col
      have hce : (Finset.univ.filter fun v : Fin 6 => c v = col).card % 2 = 0 := by
        have h := hc_bad (Finset.mem_univ col); rw [Fintype.card_fin] at h; omega
      by_cases hL : ∃ u : Fin 6, u.val < 3 ∧ c u = col
      · obtain ⟨u, huL, hcu⟩ := hL
        have heq : (Finset.univ.filter fun v : Fin 6 => v.val < 3 ∧ c v = col) =
            (Finset.univ.filter fun v : Fin 6 => c v = col) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hcv; by_contra hge
          exact hc_prop u v (hbi u v huL hge) (hcu.trans hcv.symm)
        rw [heq]; exact hce
      · push Not at hL
        have hemp : (Finset.univ.filter fun v : Fin 6 => v.val < 3 ∧ c v = col) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro v _ ⟨hv1, hv2⟩; exact hL v hv1 hv2
        rw [hemp]; simp
    have hsum : ∑ col : Fin (T2_K33.maxDegree + 1),
        (Finset.univ.filter fun v : Fin 6 => v.val < 3 ∧ c v = col).card = 3 := by
      have heq : ∀ col, (Finset.univ.filter fun v : Fin 6 => v.val < 3 ∧ c v = col).card =
          ∑ v : Fin 6, if v.val < 3 ∧ c v = col then 1 else 0 := fun col => by rw [Finset.card_filter]
      simp_rw [heq]; rw [Finset.sum_comm]
      have h1 : ∀ v : Fin 6, (∑ col : Fin (T2_K33.maxDegree + 1), if v.val < 3 ∧ c v = col then 1 else 0) =
          if v.val < 3 then 1 else 0 := fun v => by by_cases hv : v.val < 3 <;> simp [hv]
      simp_rw [h1]; decide
    have hsum_even : (∑ col : Fin (T2_K33.maxDegree + 1),
        (Finset.univ.filter fun v : Fin 6 => v.val < 3 ∧ c v = col).card) % 2 = 0 := by
      have hdvd : 2 ∣ ∑ col : Fin (T2_K33.maxDegree + 1),
          (Finset.univ.filter fun v : Fin 6 => v.val < 3 ∧ c v = col).card :=
        Finset.dvd_sum fun col _ => Nat.dvd_of_mod_eq_zero (heven_left col)
      exact Nat.mod_eq_zero_of_dvd hdvd
    omega
  exact ⟨⟨e⟩, hfrac, ht2, hchi, hzg, hnc⟩

/-- 7. `K_6 - (K_{1,3} ⊔ K_2)` (`T2_K6MinusK13K2 = bitGraph 6 4094`): `χ_f'' = 16/3`, Type 2, conformable. -/
theorem t2_K6MinusK13K2_props :
    FracTotalEq T2_K6MinusK13K2 (16 / 3) ∧ IsType2 T2_K6MinusK13K2 ∧ ChiTotalEq T2_K6MinusK13K2 6 ∧
    ZeroRoundingGap T2_K6MinusK13K2 ∧ IsConformable T2_K6MinusK13K2 := by
  have hΔ : T2_K6MinusK13K2.maxDegree = 4 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 6 4094 4 = true)
  have hE : T2_K6MinusK13K2.edgeFinset.card = 11 := edgeFinset_card_bitGraph (n := 6) (mask := 4094) (m := 11) rfl
  have hcol : HasProperTotalColoring T2_K6MinusK13K2 6 :=
    hasProperTotalColoring_of_checkTotalCol (by omega)
      (rfl : checkTotalCol 6 4094 6 [0, 0, 1, 2, 3, 1, 0, 2, 3, 3, 1, 4, 1, 4, 0, 5, 4, 2, 0, 0, 0] = true)
  let primal : List (ℕ × ℕ × ℕ) :=
    [(1, 1, 160), (1, 1, 2080), (1, 1, 2304), (2, 2, 264), (1, 2, 96), (1, 36, 136),
     (2, 40, 68), (3, 48, 18), (1, 4, 1536), (1, 8, 1152), (1, 0, 1540), (1, 4, 2560)]
  have hfrac : FracTotalEq T2_K6MinusK13K2 (16 / 3) := by
    refine ⟨?_, fun P => ?_⟩
    · obtain ⟨P, hP⟩ := exists_frac_of_checkFracPrimal (rfl : checkFracPrimal 6 4094 3 primal = true)
      have hs : (primal.map Prod.fst).sum = 16 := rfl
      exact ⟨P, by rw [hP, hs]; norm_num⟩
    · let keepV : Fin 6 → Bool := fun v => v != 5
      have hlb := fractional_ge_omit_vertex T2_K6MinusK13K2 keepV 3 (by omega) (fun I hI => ?_) P
      · have hV : (Finset.univ.filter fun v : Fin 6 => keepV v = true).card = 5 := by decide
        rw [hV, hE] at hlb; norm_num at hlb; exact hlb
      · let S := Finset.univ.filter fun v : Fin 6 => v ≠ 5 ∧ Sum.inl v ∈ I
        let M := indepEdges T2_K6MinusK13K2 I
        have hcard_filt : (I.filter fun x => keepElem keepV x = true).card =
            S.card + M.card := by
          have hpart : (I.filter fun x => keepElem keepV x = true) =
              S.image Sum.inl ∪ M.image Sum.inr := by
            ext x; rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
            cases x with
            | inl v =>
              simp [keepElem, keepV, bne_iff_ne, S, and_comm]
            | inr e =>
              simp [keepElem, M, indepEdges]
          have hd : Disjoint (S.image Sum.inl) (M.image Sum.inr) := by
            rw [Finset.disjoint_left]; intro x hx hy
            simp only [Finset.mem_image] at hx hy
            obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hy; cases h
          rw [hpart, Finset.card_union_of_disjoint hd,
              Finset.card_image_of_injective _ Sum.inl_injective,
              Finset.card_image_of_injective _ Sum.inr_injective]
        rw [hcard_filt]
        have h1 : (indepVerts T2_K6MinusK13K2 I).card + 2 * M.card ≤ 6 := by
          have h := card_verts_add_two_mul_edges_le T2_K6MinusK13K2 hI
          rwa [Fintype.card_fin] at h
        have hS_sub : S ⊆ indepVerts T2_K6MinusK13K2 I := fun v hv =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩
        have hSle : S.card ≤ (indepVerts T2_K6MinusK13K2 I).card := Finset.card_le_card hS_sub
        by_cases hS1 : S.card ≤ 1
        · omega
        · have h01 : S = {0, 1} := by
            have hall_pair : ∀ a b : Fin 6, a ≠ 5 → b ≠ 5 → a ≠ b → ¬ T2_K6MinusK13K2.Adj a b →
                (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
            have hna := (Finset.mem_filter.mp ha).2.1
            have hnb := (Finset.mem_filter.mp hb).2.1
            have hnab : ¬ T2_K6MinusK13K2.Adj a b := hI _ (Finset.mem_filter.mp ha).2.2 _ (Finset.mem_filter.mp hb).2.2
            have h01_mem : (0 : Fin 6) ∈ S ∧ (1 : Fin 6) ∈ S := by
              rcases hall_pair a b hna hnb hab hnab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨ha, hb⟩
              · exact ⟨hb, ha⟩
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx
              by_contra hne; push Not at hne
              have hx5 := (Finset.mem_filter.mp hx).2.1
              have hnx0 : ¬ T2_K6MinusK13K2.Adj x 0 :=
                hI _ (Finset.mem_filter.mp hx).2.2 _ (Finset.mem_filter.mp h01_mem.1).2.2
              rcases hall_pair x 0 hx5 (by decide) hne.1 hnx0 with ⟨h1', _⟩ | ⟨h1', _⟩
              · exact hne.1 h1'
              · exact hne.2 h1'
            · rintro (rfl | rfl); exact h01_mem.1; exact h01_mem.2
          have hSc : S.card = 2 := by rw [h01]; decide
          have hM1 : M.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro e₁ he₁ e₂ he₂
            by_contra hne
            have h0S : (0 : Fin 6) ∈ S := by rw [h01]; simp
            have h1S : (1 : Fin 6) ∈ S := by rw [h01]; simp
            have hno015 : ∀ e ∈ M, (0 : Fin 6) ∉ e.1 ∧ (1 : Fin 6) ∉ e.1 ∧ (5 : Fin 6) ∉ e.1 := by
              intro e he
              have h0m : (0 : Fin 6) ∉ e.1 := fun h =>
                hI (Sum.inl 0) (Finset.mem_filter.mp h0S).2.2 (Sum.inr e) (Finset.mem_filter.mp he).2 h
              have h1m : (1 : Fin 6) ∉ e.1 := fun h =>
                hI (Sum.inl 1) (Finset.mem_filter.mp h1S).2.2 (Sum.inr e) (Finset.mem_filter.mp he).2 h
              refine ⟨h0m, h1m, fun h5 => ?_⟩
              rcases e with ⟨es, hes⟩
              induction es using Sym2.ind with
              | _ u v =>
                have h5nb : ∀ x y : Fin 6, T2_K6MinusK13K2.Adj x y → (5 = x ∨ 5 = y) →
                    x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1 := by decide
                rcases h5nb u v hes (Sym2.mem_iff.mp h5) with rfl | rfl | rfl | rfl
                · exact h0m (Sym2.mem_mk_left _ _)
                · exact h1m (Sym2.mem_mk_left _ _)
                · exact h0m (Sym2.mem_mk_right _ _)
                · exact h1m (Sym2.mem_mk_right _ _)
            have hsub234 : ∀ e ∈ M, (Finset.univ.filter fun v : Fin 6 => v ∈ e.1) ⊆ ({2, 3, 4} : Finset (Fin 6)) := by
              intro e he v hv
              have hv' := (Finset.mem_filter.mp hv).2
              obtain ⟨h0, h1', h5⟩ := hno015 e he
              fin_cases v <;> simp_all
            have hd12 : Disjoint (Finset.univ.filter fun v : Fin 6 => v ∈ e₁.1)
                (Finset.univ.filter fun v : Fin 6 => v ∈ e₂.1) := by
              rw [Finset.disjoint_left]; intro v hv1 hv2
              exact hI _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2
                ⟨hne, v, (Finset.mem_filter.mp hv1).2, (Finset.mem_filter.mp hv2).2⟩
            have h4le3 := Finset.card_le_card (Finset.union_subset (hsub234 e₁ he₁) (hsub234 e₂ he₂))
            rw [Finset.card_union_of_disjoint hd12, card_endpoints_edge, card_endpoints_edge] at h4le3
            have hc3 : ({2, 3, 4} : Finset (Fin 6)).card = 3 := by decide
            omega
          omega
  have ⟨ht2, hchi, hzg, _⟩ := type2_and_zeroGap_of_frac T2_K6MinusK13K2 hΔ hfrac (by norm_num) hcol (by norm_num)
  have hconf : IsConformable T2_K6MinusK13K2 := by
    have hdef : deficiency T2_K6MinusK13K2 = 2 := by
      have h := deficiency_add_two_mul_edges T2_K6MinusK13K2; rw [hE, Fintype.card_fin, hΔ] at h; omega
    exact conformable_of_col T2_K6MinusK13K2 hΔ ![0, 0, 1, 2, 3, 1] (by decide) (by rw [hdef]; decide)
  exact ⟨hfrac, ht2, hchi, hzg, hconf⟩

/-- 8. `K_6 - e` (`T2_K6MinusE = bitGraph 6 16383`): `χ_f'' = 19/3`, Type 2, non-conformable. -/
theorem t2_K6MinusE_props :
    FracTotalEq T2_K6MinusE (19 / 3) ∧ IsType2 T2_K6MinusE ∧ ChiTotalEq T2_K6MinusE 7 ∧
    ZeroRoundingGap T2_K6MinusE ∧ ¬ IsConformable T2_K6MinusE := by
  have hΔ : T2_K6MinusE.maxDegree = 5 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 6 16383 5 = true)
  have hE : T2_K6MinusE.edgeFinset.card = 14 := edgeFinset_card_bitGraph (n := 6) (mask := 16383) (m := 14) rfl
  have hcol : HasProperTotalColoring T2_K6MinusE 7 :=
    hasProperTotalColoring_of_checkTotalCol (by omega)
      (rfl : checkTotalCol 6 16383 7 [0, 1, 2, 3, 4, 4, 2, 4, 5, 1, 4, 0, 3, 0, 1, 5, 5, 3, 6, 2, 0] = true)
  let primal : List (ℕ × ℕ × ℕ) :=
    [(1, 1, 272), (1, 1, 2560), (1, 1, 4608), (1, 2, 514), (1, 2, 1280), (1, 2, 8448),
     (1, 4, 136), (2, 4, 2056), (1, 8, 130), (2, 8, 1028), (3, 48, 33),
     (1, 0, 8260), (2, 0, 4176), (1, 0, 8322)]
  have hfrac : FracTotalEq T2_K6MinusE (19 / 3) := by
    refine ⟨?_, fun P => ?_⟩
    · obtain ⟨P, hP⟩ := exists_frac_of_checkFracPrimal (rfl : checkFracPrimal 6 16383 3 primal = true)
      have hs : (primal.map Prod.fst).sum = 19 := rfl
      exact ⟨P, by rw [hP, hs]; norm_num⟩
    · let keepV : Fin 6 → Bool := fun v => v != 5
      have hlb := fractional_ge_omit_vertex T2_K6MinusE keepV 3 (by omega) (fun I hI => ?_) P
      · have hV : (Finset.univ.filter fun v : Fin 6 => keepV v = true).card = 5 := by decide
        rw [hV, hE] at hlb; norm_num at hlb; exact hlb
      · let S := Finset.univ.filter fun v : Fin 6 => v ≠ 5 ∧ Sum.inl v ∈ I
        let M := indepEdges T2_K6MinusE I
        have hcard_filt : (I.filter fun x => keepElem keepV x = true).card =
            S.card + M.card := by
          have hpart : (I.filter fun x => keepElem keepV x = true) =
              S.image Sum.inl ∪ M.image Sum.inr := by
            ext x; rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
            cases x with
            | inl v =>
              simp [keepElem, keepV, bne_iff_ne, S, and_comm]
            | inr e =>
              simp [keepElem, M, indepEdges]
          have hd : Disjoint (S.image Sum.inl) (M.image Sum.inr) := by
            rw [Finset.disjoint_left]; intro x hx hy
            simp only [Finset.mem_image] at hx hy
            obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hy; cases h
          rw [hpart, Finset.card_union_of_disjoint hd,
              Finset.card_image_of_injective _ Sum.inl_injective,
              Finset.card_image_of_injective _ Sum.inr_injective]
        rw [hcard_filt]
        have h1 : (indepVerts T2_K6MinusE I).card + 2 * M.card ≤ 6 := by
          have h := card_verts_add_two_mul_edges_le T2_K6MinusE hI
          rwa [Fintype.card_fin] at h
        have hSle : S.card ≤ (indepVerts T2_K6MinusE I).card :=
          Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩
        have hK5 : ∀ a b : Fin 6, a ≠ 5 → b ≠ 5 → a ≠ b → T2_K6MinusE.Adj a b := by decide
        have hS1 : S.card ≤ 1 := by
          rw [Finset.card_le_one]; intro a ha b hb; by_contra hne
          exact hI _ (Finset.mem_filter.mp ha).2.2 _ (Finset.mem_filter.mp hb).2.2
            (hK5 a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1 hne)
        omega
  have ⟨ht2, hchi, hzg, _⟩ := type2_and_zeroGap_of_frac T2_K6MinusE hΔ hfrac (by norm_num) hcol (by norm_num)
  have hnc : ¬ IsConformable T2_K6MinusE := by
    rintro ⟨c, hc_prop, hc_bad⟩
    have hdef : deficiency T2_K6MinusE = 2 := by
      have h := deficiency_add_two_mul_edges T2_K6MinusE; rw [hE, Fintype.card_fin, hΔ] at h; omega
    have huniv : ∀ u : Fin 6, u.val < 4 → ∀ v : Fin 6, v ≠ u → T2_K6MinusE.Adj u v := by decide
    have hsing : ∀ u : Fin 6, u.val < 4 → (Finset.univ.filter fun v : Fin 6 => c v = c u) = {u} := by
      intro u hu; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; by_contra hne; exact hc_prop u v (huniv u hu v hne) h.symm
      · rintro rfl; rfl
    have hinj : Set.InjOn c (Finset.univ.filter fun u : Fin 6 => u.val < 4) := by
      intro a ha b hb heq
      by_contra hne
      exact hc_prop a b (huniv a (Finset.mem_filter.mp ha).2 b (Ne.symm hne)) heq
    have hsub : (Finset.univ.filter fun u : Fin 6 => u.val < 4).image c ⊆
        Finset.univ.filter fun col : Fin (T2_K6MinusE.maxDegree + 1) =>
          (Finset.univ.filter fun v : Fin 6 => c v = col).card % 2 ≠ Fintype.card (Fin 6) % 2 := by
      intro col hcol
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hcol
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hsing u (Finset.mem_filter.mp hu).2, Finset.card_singleton, Fintype.card_fin]; decide
    have h4le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at h4le
    have hc4 : (Finset.univ.filter fun u : Fin 6 => u.val < 4).card = 4 := by decide
    omega
  exact ⟨hfrac, ht2, hchi, hzg, hnc⟩

/-- 9. `K_6` (`T2_K6 = bitGraph 6 32767`): `χ_f'' = 7`, Type 2, non-conformable. -/
theorem t2_K6_props :
    T2_K6 = (⊤ : SimpleGraph (Fin 6)) ∧
    FracTotalEq T2_K6 7 ∧ IsType2 T2_K6 ∧ ChiTotalEq T2_K6 7 ∧
    ZeroRoundingGap T2_K6 ∧ ¬ IsConformable T2_K6 := by
  have heq : T2_K6 = (⊤ : SimpleGraph (Fin 6)) := by
    ext u v; fin_cases u <;> fin_cases v <;> decide
  have hΔ : T2_K6.maxDegree = 5 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 6 32767 5 = true)
  have hE : T2_K6.edgeFinset.card = 15 := edgeFinset_card_bitGraph (n := 6) (mask := 32767) (m := 15) rfl
  have hcol : HasProperTotalColoring T2_K6 7 :=
    hasProperTotalColoring_of_checkTotalCol (by omega)
      (rfl : checkTotalCol 6 32767 7 [0, 1, 2, 3, 4, 5, 2, 6, 5, 1, 6, 4, 3, 0, 1, 5, 4, 3, 0, 2, 6] = true)
  have hfrac : FracTotalEq T2_K6 7 := by
    refine ⟨exists_frac_of_hasProperTotalColoring T2_K6 hcol, fun P => ?_⟩
    have hlb := fractional_ge_omit_vertex T2_K6 (fun _ => true) 3 (by omega) (fun I hI => ?_) P
    · have hV : (Finset.univ.filter fun _ : Fin 6 => true = true).card = 6 := by decide
      rw [hV, hE] at hlb; norm_num at hlb; exact hlb
    · have h1 := card_verts_add_two_mul_edges_le T2_K6 hI
      rw [Fintype.card_fin] at h1
      have hS : (indepVerts T2_K6 I).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb; by_contra hne
        exact hI _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 (by rw [heq]; exact hne)
      have hfilt : (I.filter fun x => keepElem (fun _ : Fin 6 => true) x = true) = I := by
        ext x; rw [Finset.mem_filter]; cases x <;> simp only [keepElem, and_true]
      rw [hfilt, card_eq_indepVerts_add_indepEdges]; omega
  have ⟨ht2, hchi, hzg, _⟩ := type2_and_zeroGap_of_frac T2_K6 hΔ hfrac (by norm_num) hcol (by norm_num)
  have hnc : ¬ IsConformable T2_K6 := by
    rintro ⟨c, hc_prop, hc_bad⟩
    have hdef : deficiency T2_K6 = 0 := by
      have h := deficiency_add_two_mul_edges T2_K6; rw [hE, Fintype.card_fin, hΔ] at h; omega
    rw [hdef, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc_bad
    have hc0 : (Finset.univ.filter fun v : Fin 6 => c v = c 0) = {0} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; by_contra hne; exact hc_prop v 0 (by rw [heq]; exact hne) h
      · rintro rfl; rfl
    have h0 := hc_bad (Finset.mem_univ (c 0))
    rw [hc0, Finset.card_singleton, Fintype.card_fin] at h0; simp at h0
  exact ⟨heq, hfrac, ht2, hchi, hzg, hnc⟩

/-- Exact census counts helper for `2 ≤ n ≤ 6`. -/
private theorem census_counts_for (n : ℕ) (hn : 0 < n)
    (hpairs : Fintype.card {p : Fin n × Fin n // p.1.val < p.2.val} = n * (n - 1) / 2)
    (tab : List (ℕ × ℕ × Bool × ℕ × List ℕ))
    (hnodup : checkNodup (tab.map (fun e => fastGInv n e.1)) = true)
    (hall : tab.all (checkCensusEntry n) = true)
    (hsum : (tab.map (fun e => n.factorial / e.2.1)).sum = 2 ^ (n * (n - 1) / 2))
    (ht2 : ∀ i : Fin tab.length, (tab[i]).2.2.1 = true → (tab[i]).2.2.2.2.isEmpty = true →
      IsType2 (bitGraph n (tab[i]).1)) :
    letI := Classical.decPred (@UnlabeledConnected n)
    letI := Classical.decPred (fun q : UnlabeledGraph n => UnlabeledConnected q ∧ UnlabeledIsType1 q)
    letI := Classical.decPred (fun q : UnlabeledGraph n => UnlabeledConnected q ∧ UnlabeledIsType2 q)
    Fintype.card (UnlabeledGraph n) = tab.length ∧
    (Finset.univ.filter fun q : UnlabeledGraph n => UnlabeledConnected q).card =
      (tab.filter fun e => e.2.2.1).length ∧
    (Finset.univ.filter fun q : UnlabeledGraph n => UnlabeledConnected q ∧ UnlabeledIsType1 q).card =
      (tab.filter fun e => e.2.2.1 && !e.2.2.2.2.isEmpty).length ∧
    (Finset.univ.filter fun q : UnlabeledGraph n => UnlabeledConnected q ∧ UnlabeledIsType2 q).card =
      (tab.filter fun e => e.2.2.1 && e.2.2.2.2.isEmpty).length := by
  classical
  obtain ⟨hbij, hconn, _, ht1⟩ := census_table_complete hn hpairs tab hnodup hall hsum
  let f : Fin tab.length → UnlabeledGraph n := fun i => Quotient.mk (graphIsoSetoid n) ⟨bitGraph n (tab[i]).1⟩
  have hcard_u : Fintype.card (UnlabeledGraph n) = tab.length := by
    rw [← Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_fin]
  have hfilter_len : ∀ (P : (ℕ × ℕ × Bool × ℕ × List ℕ) → Bool),
      (Finset.univ.filter fun i : Fin tab.length => P tab[i] = true).card = (tab.filter P).length := by
    intro P
    have h1 : ∀ (l : List (ℕ × ℕ × Bool × ℕ × List ℕ)),
        (l.filter P).length = (l.map fun x => if P x = true then 1 else 0).sum := fun l => by
      induction l with
      | nil => simp
      | cons a t ih =>
        cases hPa : P a
        · simp [hPa, ih]
        · simp [hPa, ih, Nat.add_comm]
    rw [h1 tab, list_sum_map_eq_fin_sum, Finset.card_filter]
  have hconn_card : (Finset.univ.filter fun q : UnlabeledGraph n => UnlabeledConnected q).card =
      (tab.filter fun e => e.2.2.1).length := by
    rw [← hfilter_len]
    refine (Finset.card_bij (fun i _ => f i) ?_ ?_ ?_).symm
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, (hconn i).mpr hi.2⟩
    · intro a _ b _ h; exact hbij.1 h
    · intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨i, rfl⟩ := hbij.2 q
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hconn i).mp hq.2⟩, rfl⟩
  have ht1_card : (Finset.univ.filter fun q : UnlabeledGraph n => UnlabeledConnected q ∧ UnlabeledIsType1 q).card =
      (tab.filter fun e => e.2.2.1 && !e.2.2.2.2.isEmpty).length := by
    rw [← hfilter_len]
    refine (Finset.card_bij (fun i _ => f i) ?_ ?_ ?_).symm
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
      refine ⟨Finset.mem_univ _, (hconn i).mpr hi.2.1, ?_⟩
      change @IsType1 (Fin n) _ (bitGraph n (tab[i]).1) (Classical.decRel _)
      exact (@isType1_iff_of_iso _ _ _ _ _ _ (bitGraph n (tab[i]).1) (instDecidableRelBitGraph n (tab[i]).1)
        (bitGraph n (tab[i]).1) (Classical.decRel _) SimpleGraph.Iso.refl).mp (ht1 i hi.2.2)
    · intro a _ b _ h; exact hbij.1 h
    · intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨i, rfl⟩ := hbij.2 q
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hc : (tab[i]).2.2.1 = true := (hconn i).mp hq.2.1
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨hc, ?_⟩
      cases hemp : (tab[i]).2.2.2.2.isEmpty
      · rfl
      · exfalso
        have ht1_bit : IsType1 (bitGraph n (tab[i]).1) :=
          (@isType1_iff_of_iso _ _ _ _ _ _ (bitGraph n (tab[i]).1) (instDecidableRelBitGraph n (tab[i]).1)
            (bitGraph n (tab[i]).1) (Classical.decRel _) SimpleGraph.Iso.refl).mpr hq.2.2
        exact (ht2 i hc hemp).1 ht1_bit
  have ht2_card : (Finset.univ.filter fun q : UnlabeledGraph n => UnlabeledConnected q ∧ UnlabeledIsType2 q).card =
      (tab.filter fun e => e.2.2.1 && e.2.2.2.2.isEmpty).length := by
    rw [← hfilter_len]
    refine (Finset.card_bij (fun i _ => f i) ?_ ?_ ?_).symm
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      simp only [Bool.and_eq_true] at hi
      refine ⟨Finset.mem_univ _, (hconn i).mpr hi.2.1, ?_⟩
      change @IsType2 (Fin n) _ (bitGraph n (tab[i]).1) (Classical.decRel _)
      exact (@isType2_iff_of_iso _ _ _ _ _ _ (bitGraph n (tab[i]).1) (instDecidableRelBitGraph n (tab[i]).1)
        (bitGraph n (tab[i]).1) (Classical.decRel _) SimpleGraph.Iso.refl).mp (ht2 i hi.2.1 hi.2.2)
    · intro a _ b _ h; exact hbij.1 h
    · intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨i, rfl⟩ := hbij.2 q
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hc : (tab[i]).2.2.1 = true := (hconn i).mp hq.2.1
      simp only [Bool.and_eq_true]
      refine ⟨hc, ?_⟩
      cases hemp : (tab[i]).2.2.2.2.isEmpty
      · exfalso
        have ht1_cls : UnlabeledIsType1 (f i) :=
          (@isType1_iff_of_iso _ _ _ _ _ _ (bitGraph n (tab[i]).1) (instDecidableRelBitGraph n (tab[i]).1)
            (bitGraph n (tab[i]).1) (Classical.decRel _) SimpleGraph.Iso.refl).mp (ht1 i hemp)
        exact hq.2.2.1 ht1_cls
      · rfl
  exact ⟨hcard_u, by convert hconn_card, by convert ht1_card, by convert ht2_card⟩

theorem census_n2 :
    Fintype.card (UnlabeledGraph 2) = 2 ∧
    (letI := Classical.decPred (@UnlabeledConnected 2); (Finset.univ.filter fun q : UnlabeledGraph 2 => UnlabeledConnected q).card = 1) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 2 => UnlabeledConnected q ∧ UnlabeledIsType1 q);
      (Finset.univ.filter fun q : UnlabeledGraph 2 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card = 0) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 2 => UnlabeledConnected q ∧ UnlabeledIsType2 q);
      (Finset.univ.filter fun q : UnlabeledGraph 2 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card = 1) ∧
    (∀ (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj], G.Connected → IsType1 G ∨ Nonempty (G ≃g T2_K2)) := by
  classical
  have ht2 : ∀ i : Fin reps2.length, (reps2[i]).2.2.1 = true → (reps2[i]).2.2.2.2.isEmpty = true →
      IsType2 (bitGraph 2 (reps2[i]).1) := fun i hc he => by
    fin_cases i
    · simp [reps2] at hc
    · exact t2_K2_props.2.2.1
  have h := census_counts_for 2 (by omega) (by decide) reps2 check2_nodup check2_all check2_sum ht2
  obtain ⟨hbij, hconn, _, _⟩ := census_table_complete (by omega) (by decide) reps2 check2_nodup check2_all check2_sum
  refine ⟨by rw [h.1]; rfl,
    by (conv_rhs => rw [show (1 : ℕ) = (reps2.filter fun e => e.2.2.1).length from rfl]); convert h.2.1,
    by (conv_rhs => rw [show (0 : ℕ) = (reps2.filter fun e => e.2.2.1 && !e.2.2.2.2.isEmpty).length from rfl]); convert h.2.2.1,
    by (conv_rhs => rw [show (1 : ℕ) = (reps2.filter fun e => e.2.2.1 && e.2.2.2.2.isEmpty).length from rfl]); convert h.2.2.2,
    fun G _ hGc => ?_⟩
  obtain ⟨i, hi⟩ := hbij.2 (Quotient.mk (graphIsoSetoid 2) ⟨G⟩)
  obtain ⟨e⟩ := Quotient.exact hi
  have hcb : (reps2[i]).2.2.1 = true := (hconn i).mp ((connected_iff_of_iso e).mpr hGc)
  fin_cases i
  · simp [reps2] at hcb
  · exact Or.inr ⟨e.symm⟩

theorem census_n3 :
    Fintype.card (UnlabeledGraph 3) = 4 ∧
    (letI := Classical.decPred (@UnlabeledConnected 3); (Finset.univ.filter fun q : UnlabeledGraph 3 => UnlabeledConnected q).card = 2) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 3 => UnlabeledConnected q ∧ UnlabeledIsType1 q);
      (Finset.univ.filter fun q : UnlabeledGraph 3 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card = 2) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 3 => UnlabeledConnected q ∧ UnlabeledIsType2 q);
      (Finset.univ.filter fun q : UnlabeledGraph 3 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card = 0) ∧
    (∀ (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj], G.Connected → IsType1 G) := by
  classical
  have ht2 : ∀ i : Fin reps3.length, (reps3[i]).2.2.1 = true → (reps3[i]).2.2.2.2.isEmpty = true →
      IsType2 (bitGraph 3 (reps3[i]).1) := fun i hc he => by
    fin_cases i <;> simp [reps3] at hc he
  have h := census_counts_for 3 (by omega) (by decide) reps3 check3_nodup check3_all check3_sum ht2
  obtain ⟨hbij, hconn, _, ht1⟩ := census_table_complete (by omega) (by decide) reps3 check3_nodup check3_all check3_sum
  refine ⟨by rw [h.1]; rfl,
    by (conv_rhs => rw [show (2 : ℕ) = (reps3.filter fun e => e.2.2.1).length from rfl]); convert h.2.1,
    by (conv_rhs => rw [show (2 : ℕ) = (reps3.filter fun e => e.2.2.1 && !e.2.2.2.2.isEmpty).length from rfl]); convert h.2.2.1,
    by (conv_rhs => rw [show (0 : ℕ) = (reps3.filter fun e => e.2.2.1 && e.2.2.2.2.isEmpty).length from rfl]); convert h.2.2.2,
    fun G _ hGc => ?_⟩
  obtain ⟨i, hi⟩ := hbij.2 (Quotient.mk (graphIsoSetoid 3) ⟨G⟩)
  obtain ⟨e⟩ := Quotient.exact hi
  have hcb : (reps3[i]).2.2.1 = true := (hconn i).mp ((connected_iff_of_iso e).mpr hGc)
  have hall : ∀ x ∈ reps3, x.2.2.1 = true → x.2.2.2.2.isEmpty = false := by decide
  exact (isType1_iff_of_iso e).mp (ht1 i (hall _ (List.getElem_mem i.isLt) hcb))

theorem census_n4 :
    Fintype.card (UnlabeledGraph 4) = 11 ∧
    (letI := Classical.decPred (@UnlabeledConnected 4); (Finset.univ.filter fun q : UnlabeledGraph 4 => UnlabeledConnected q).card = 6) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 4 => UnlabeledConnected q ∧ UnlabeledIsType1 q);
      (Finset.univ.filter fun q : UnlabeledGraph 4 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card = 4) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 4 => UnlabeledConnected q ∧ UnlabeledIsType2 q);
      (Finset.univ.filter fun q : UnlabeledGraph 4 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card = 2) ∧
    (∀ (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj], G.Connected →
      IsType1 G ∨ Nonempty (G ≃g T2_C4) ∨ Nonempty (G ≃g T2_K4)) := by
  classical
  have honly : ∀ i : Fin reps4.length, (reps4[i]).2.2.1 = true → (reps4[i]).2.2.2.2.isEmpty = true →
      (reps4[i]).1 = 30 ∨ (reps4[i]).1 = 63 := by decide
  have ht2 : ∀ i : Fin reps4.length, (reps4[i]).2.2.1 = true → (reps4[i]).2.2.2.2.isEmpty = true →
      IsType2 (bitGraph 4 (reps4[i]).1) := fun i hc he => by
    rcases honly i hc he with h30 | h63
    · rw [h30]; exact t2_C4_props.2.2.1
    · rw [h63]; exact t2_K4_props.2.2.1
  have h := census_counts_for 4 (by omega) (by decide) reps4 check4_nodup check4_all check4_sum ht2
  obtain ⟨hbij, hconn, _, ht1⟩ := census_table_complete (by omega) (by decide) reps4 check4_nodup check4_all check4_sum
  refine ⟨by rw [h.1]; rfl,
    by (conv_rhs => rw [show (6 : ℕ) = (reps4.filter fun e => e.2.2.1).length from rfl]); convert h.2.1,
    by (conv_rhs => rw [show (4 : ℕ) = (reps4.filter fun e => e.2.2.1 && !e.2.2.2.2.isEmpty).length from rfl]); convert h.2.2.1,
    by (conv_rhs => rw [show (2 : ℕ) = (reps4.filter fun e => e.2.2.1 && e.2.2.2.2.isEmpty).length from rfl]); convert h.2.2.2,
    fun G _ hGc => ?_⟩
  obtain ⟨i, hi⟩ := hbij.2 (Quotient.mk (graphIsoSetoid 4) ⟨G⟩)
  obtain ⟨e⟩ := Quotient.exact hi
  dsimp only at e
  have hcb : (reps4[i]).2.2.1 = true := (hconn i).mp ((connected_iff_of_iso e).mpr hGc)
  cases he : (reps4[i]).2.2.2.2.isEmpty
  · exact Or.inl ((isType1_iff_of_iso e).mp (ht1 i he))
  · rcases honly i hcb he with h30 | h63
    · exact Or.inr (Or.inl ⟨by rw [h30] at e; exact e.symm⟩)
    · exact Or.inr (Or.inr ⟨by rw [h63] at e; exact e.symm⟩)

theorem census_n5 :
    Fintype.card (UnlabeledGraph 5) = 34 ∧
    (letI := Classical.decPred (@UnlabeledConnected 5); (Finset.univ.filter fun q : UnlabeledGraph 5 => UnlabeledConnected q).card = 21) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 5 => UnlabeledConnected q ∧ UnlabeledIsType1 q);
      (Finset.univ.filter fun q : UnlabeledGraph 5 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card = 20) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 5 => UnlabeledConnected q ∧ UnlabeledIsType2 q);
      (Finset.univ.filter fun q : UnlabeledGraph 5 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card = 1) ∧
    (∀ (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj], G.Connected →
      IsType1 G ∨ Nonempty (G ≃g T2_C5)) := by
  classical
  have honly : ∀ i : Fin reps5.length, (reps5[i]).2.2.1 = true → (reps5[i]).2.2.2.2.isEmpty = true →
      (reps5[i]).1 = 236 := by decide
  have ht2 : ∀ i : Fin reps5.length, (reps5[i]).2.2.1 = true → (reps5[i]).2.2.2.2.isEmpty = true →
      IsType2 (bitGraph 5 (reps5[i]).1) := fun i hc he => by
    rw [honly i hc he]; exact t2_C5_props.2.2.1
  have h := census_counts_for 5 (by omega) (by decide) reps5 check5_nodup check5_all check5_sum ht2
  obtain ⟨hbij, hconn, _, ht1⟩ := census_table_complete (by omega) (by decide) reps5 check5_nodup check5_all check5_sum
  refine ⟨by rw [h.1]; rfl,
    by (conv_rhs => rw [show (21 : ℕ) = (reps5.filter fun e => e.2.2.1).length from rfl]); convert h.2.1,
    by (conv_rhs => rw [show (20 : ℕ) = (reps5.filter fun e => e.2.2.1 && !e.2.2.2.2.isEmpty).length from rfl]); convert h.2.2.1,
    by (conv_rhs => rw [show (1 : ℕ) = (reps5.filter fun e => e.2.2.1 && e.2.2.2.2.isEmpty).length from rfl]); convert h.2.2.2,
    fun G _ hGc => ?_⟩
  obtain ⟨i, hi⟩ := hbij.2 (Quotient.mk (graphIsoSetoid 5) ⟨G⟩)
  obtain ⟨e⟩ := Quotient.exact hi
  dsimp only at e
  have hcb : (reps5[i]).2.2.1 = true := (hconn i).mp ((connected_iff_of_iso e).mpr hGc)
  cases he : (reps5[i]).2.2.2.2.isEmpty
  · exact Or.inl ((isType1_iff_of_iso e).mp (ht1 i he))
  · exact Or.inr ⟨by rw [honly i hcb he] at e; exact e.symm⟩

set_option maxRecDepth 4000 in
theorem census_n6 :
    Fintype.card (UnlabeledGraph 6) = 156 ∧
    (letI := Classical.decPred (@UnlabeledConnected 6); (Finset.univ.filter fun q : UnlabeledGraph 6 => UnlabeledConnected q).card = 112) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 6 => UnlabeledConnected q ∧ UnlabeledIsType1 q);
      (Finset.univ.filter fun q : UnlabeledGraph 6 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card = 107) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 6 => UnlabeledConnected q ∧ UnlabeledIsType2 q);
      (Finset.univ.filter fun q : UnlabeledGraph 6 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card = 5) ∧
    (∀ (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj], G.Connected →
      IsType1 G ∨ Nonempty (G ≃g T2_K33MinusE) ∨ Nonempty (G ≃g T2_K33) ∨
      Nonempty (G ≃g T2_K6MinusK13K2) ∨ Nonempty (G ≃g T2_K6MinusE) ∨ Nonempty (G ≃g T2_K6)) := by
  classical
  have honly : ∀ i : Fin reps6.length, (reps6[i]).2.2.1 = true → (reps6[i]).2.2.2.2.isEmpty = true →
      (reps6[i]).1 = 3576 ∨ (reps6[i]).1 = 7672 ∨ (reps6[i]).1 = 4094 ∨
      (reps6[i]).1 = 16383 ∨ (reps6[i]).1 = 32767 := by decide
  have ht2 : ∀ i : Fin reps6.length, (reps6[i]).2.2.1 = true → (reps6[i]).2.2.2.2.isEmpty = true →
      IsType2 (bitGraph 6 (reps6[i]).1) := fun i hc he => by
    rcases honly i hc he with h1 | h2 | h3 | h4 | h5
    · rw [h1]; exact t2_K33MinusE_props.2.1
    · rw [h2]; exact t2_K33_props.2.2.1
    · rw [h3]; exact t2_K6MinusK13K2_props.2.1
    · rw [h4]; exact t2_K6MinusE_props.2.1
    · rw [h5]; exact t2_K6_props.2.2.1
  have h := census_counts_for 6 (by omega) (by decide) reps6 check6_nodup check6_all check6_sum ht2
  obtain ⟨hbij, hconn, _, ht1⟩ := census_table_complete (by omega) (by decide) reps6 check6_nodup check6_all check6_sum
  refine ⟨by rw [h.1]; rfl,
    by (conv_rhs => rw [show (112 : ℕ) = (reps6.filter fun e => e.2.2.1).length from rfl]); convert h.2.1,
    by (conv_rhs => rw [show (107 : ℕ) = (reps6.filter fun e => e.2.2.1 && !e.2.2.2.2.isEmpty).length from rfl]); convert h.2.2.1,
    by (conv_rhs => rw [show (5 : ℕ) = (reps6.filter fun e => e.2.2.1 && e.2.2.2.2.isEmpty).length from rfl]); convert h.2.2.2,
    fun G _ hGc => ?_⟩
  obtain ⟨i, hi⟩ := hbij.2 (Quotient.mk (graphIsoSetoid 6) ⟨G⟩)
  obtain ⟨e⟩ := Quotient.exact hi
  dsimp only at e
  have hcb : (reps6[i]).2.2.1 = true := (hconn i).mp ((connected_iff_of_iso e).mpr hGc)
  cases he : (reps6[i]).2.2.2.2.isEmpty
  · exact Or.inl ((isType1_iff_of_iso e).mp (ht1 i he))
  · rcases honly i hcb he with h1 | h2 | h3 | h4 | h5
    · exact Or.inr (Or.inl ⟨by rw [h1] at e; exact e.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [h2] at e; exact e.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h3] at e; exact e.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h4] at e; exact e.symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [h5] at e; exact e.symm⟩))))

/-! ## Section 4: The 5 Connected Cubic Graphs on 8 Vertices -/

theorem unlabeledConnCubic8_sound (G H : LabeledGraph 8) (h : (graphIsoSetoid 8).r G H) :
    (G.val.Connected ∧ @SimpleGraph.IsRegularOfDegree (Fin 8) G.val (fun v => @Subtype.fintype _ _ (Classical.decPred _) _) 3) =
    (H.val.Connected ∧ @SimpleGraph.IsRegularOfDegree (Fin 8) H.val (fun v => @Subtype.fintype _ _ (Classical.decPred _) _) 3) := by
  rcases h with ⟨e⟩
  classical
  exact propext ⟨fun ⟨h1, h2⟩ => ⟨(connected_iff_of_iso e).mp h1, (isRegularOfDegree_iff_of_iso e).mp h2⟩,
                 fun ⟨h1, h2⟩ => ⟨(connected_iff_of_iso e).mpr h1, (isRegularOfDegree_iff_of_iso e).mpr h2⟩⟩

def UnlabeledConnCubic8 : UnlabeledGraph 8 → Prop :=
  Quotient.lift (fun G => G.val.Connected ∧ @SimpleGraph.IsRegularOfDegree (Fin 8) G.val (fun v => @Subtype.fintype _ _ (Classical.decPred _) _) 3)
    unlabeledConnCubic8_sound

private def totalTri {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ∑ u : Fin n, vTri G u

private theorem totalTri_iso {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) : totalTri G = totalTri H :=
  Fintype.sum_equiv e.toEquiv _ _ fun u => vTri_iso e u

/-- Exact count of connected cubic graphs on 8 vertices = 5, with `M_8` uniquely Type 2. -/
theorem cubic_eight_five_classes :
    letI := Classical.decPred UnlabeledConnCubic8
    letI := Classical.decPred (fun q : UnlabeledGraph 8 => UnlabeledConnCubic8 q ∧ UnlabeledIsType2 q)
    (Finset.univ.filter UnlabeledConnCubic8).card = 5 ∧
    (Finset.univ.filter fun q : UnlabeledGraph 8 => UnlabeledConnCubic8 q ∧ UnlabeledIsType2 q) =
      {Quotient.mk (graphIsoSetoid 8) ⟨MobiusLadder 4⟩} ∧
    IsConformable (MobiusLadder 4) ∧ FracTotalEq (MobiusLadder 4) 4 := by
  let reps : Fin 5 → SimpleGraph (Fin 8) :=
    ![Cubic8A, Cubic8B, Cubic8C, PrismGraph 4, MobiusLadder 4]
  have hA_cc : Cubic8A.Connected ∧ Cubic8A.IsRegularOfDegree 3 := by
    refine ⟨SimpleGraph.Connected.mk fun u v => ?_, fun v => by revert v; decide⟩
    have h0 : ∀ w : Fin 8, Cubic8A.Reachable 0 w := fun w => by
      have e01 : Cubic8A.Adj 0 1 := by decide
      have e02 : Cubic8A.Adj 0 2 := by decide
      have e03 : Cubic8A.Adj 0 3 := by decide
      have e24 : Cubic8A.Adj 2 4 := by decide
      have e35 : Cubic8A.Adj 3 5 := by decide
      have e46 : Cubic8A.Adj 4 6 := by decide
      have e47 : Cubic8A.Adj 4 7 := by decide
      fin_cases w
      · exact .rfl
      · exact e01.reachable
      · exact e02.reachable
      · exact e03.reachable
      · exact e02.reachable.trans e24.reachable
      · exact e03.reachable.trans e35.reachable
      · exact e02.reachable.trans (e24.reachable.trans e46.reachable)
      · exact e02.reachable.trans (e24.reachable.trans e47.reachable)
    exact (h0 u).symm.trans (h0 v)
  have hB_cc : Cubic8B.Connected ∧ Cubic8B.IsRegularOfDegree 3 := by
    refine ⟨SimpleGraph.Connected.mk fun u v => ?_, fun v => by revert v; decide⟩
    have h0 : ∀ w : Fin 8, Cubic8B.Reachable 0 w := fun w => by
      have e01 : Cubic8B.Adj 0 1 := by decide
      have e02 : Cubic8B.Adj 0 2 := by decide
      have e03 : Cubic8B.Adj 0 3 := by decide
      have e14 : Cubic8B.Adj 1 4 := by decide
      have e25 : Cubic8B.Adj 2 5 := by decide
      have e36 : Cubic8B.Adj 3 6 := by decide
      have e37 : Cubic8B.Adj 3 7 := by decide
      fin_cases w
      · exact .rfl
      · exact e01.reachable
      · exact e02.reachable
      · exact e03.reachable
      · exact e01.reachable.trans e14.reachable
      · exact e02.reachable.trans e25.reachable
      · exact e03.reachable.trans e36.reachable
      · exact e03.reachable.trans e37.reachable
    exact (h0 u).symm.trans (h0 v)
  have hC_cc : Cubic8C.Connected ∧ Cubic8C.IsRegularOfDegree 3 := by
    refine ⟨SimpleGraph.Connected.mk fun u v => ?_, fun v => by revert v; decide⟩
    have h0 : ∀ w : Fin 8, Cubic8C.Reachable 0 w := fun w => by
      have e01 : Cubic8C.Adj 0 1 := by decide
      have e02 : Cubic8C.Adj 0 2 := by decide
      have e03 : Cubic8C.Adj 0 3 := by decide
      have e14 : Cubic8C.Adj 1 4 := by decide
      have e25 : Cubic8C.Adj 2 5 := by decide
      have e46 : Cubic8C.Adj 4 6 := by decide
      have e37 : Cubic8C.Adj 3 7 := by decide
      fin_cases w
      · exact .rfl
      · exact e01.reachable
      · exact e02.reachable
      · exact e03.reachable
      · exact e01.reachable.trans e14.reachable
      · exact e02.reachable.trans e25.reachable
      · exact e01.reachable.trans (e14.reachable.trans e46.reachable)
      · exact e03.reachable.trans e37.reachable
    exact (h0 u).symm.trans (h0 v)
  have hQ_cc : (PrismGraph 4).Connected ∧ (PrismGraph 4).IsRegularOfDegree 3 := by
    refine ⟨SimpleGraph.Connected.mk fun u v => ?_, prismGraph_isRegularOfDegree (by omega)⟩
    have h0 : ∀ w : Fin 8, (PrismGraph 4).Reachable 0 w := fun w => by
      have e01 : (PrismGraph 4).Adj 0 1 := by decide
      have e12 : (PrismGraph 4).Adj 1 2 := by decide
      have e23 : (PrismGraph 4).Adj 2 3 := by decide
      have e04 : (PrismGraph 4).Adj 0 4 := by decide
      have e15 : (PrismGraph 4).Adj 1 5 := by decide
      have e26 : (PrismGraph 4).Adj 2 6 := by decide
      have e37 : (PrismGraph 4).Adj 3 7 := by decide
      fin_cases w
      · exact .rfl
      · exact e01.reachable
      · exact e01.reachable.trans e12.reachable
      · exact e01.reachable.trans (e12.reachable.trans e23.reachable)
      · exact e04.reachable
      · exact e01.reachable.trans e15.reachable
      · exact e01.reachable.trans (e12.reachable.trans e26.reachable)
      · exact e01.reachable.trans (e12.reachable.trans (e23.reachable.trans e37.reachable))
    exact (h0 u).symm.trans (h0 v)
  have hM_cc : (MobiusLadder 4).Connected ∧ (MobiusLadder 4).IsRegularOfDegree 3 :=
    ⟨paper_nstar.2.1.1, m8_stratum_iv_witness.2.2.1⟩
  have htA : totalTri Cubic8A = 24 := by decide
  have htB : totalTri Cubic8B = 6 := by decide
  have htC : totalTri Cubic8C = 12 := by decide
  have htQ : totalTri (PrismGraph 4) = 0 := by decide
  have htM : totalTri (MobiusLadder 4) = 0 := by decide
  have hQt1 : IsType1 (PrismGraph 4) := prism_type1_of_ne_five (n := 4) (by omega) (by omega)
  have hMt2 : IsType2 (MobiusLadder 4) := m8_stratum_iv_witness.2.2.2.2.2.2
  have hrep_inj : Function.Injective (fun i : Fin 5 => Quotient.mk (graphIsoSetoid 8) ⟨reps i⟩) := by
    intro i j heq
    obtain ⟨e⟩ := Quotient.exact heq
    fin_cases i <;> fin_cases j <;> dsimp [reps] at e ⊢
    all_goals try rfl
    all_goals
      first
      | (have htri := totalTri_iso e; rw [htA, htB] at htri; omega)
      | (have htri := totalTri_iso e; rw [htA, htC] at htri; omega)
      | (have htri := totalTri_iso e; rw [htA, htQ] at htri; omega)
      | (have htri := totalTri_iso e; rw [htA, htM] at htri; omega)
      | (have htri := totalTri_iso e; rw [htB, htA] at htri; omega)
      | (have htri := totalTri_iso e; rw [htB, htC] at htri; omega)
      | (have htri := totalTri_iso e; rw [htB, htQ] at htri; omega)
      | (have htri := totalTri_iso e; rw [htB, htM] at htri; omega)
      | (have htri := totalTri_iso e; rw [htC, htA] at htri; omega)
      | (have htri := totalTri_iso e; rw [htC, htB] at htri; omega)
      | (have htri := totalTri_iso e; rw [htC, htQ] at htri; omega)
      | (have htri := totalTri_iso e; rw [htC, htM] at htri; omega)
      | (have htri := totalTri_iso e; rw [htQ, htA] at htri; omega)
      | (have htri := totalTri_iso e; rw [htQ, htB] at htri; omega)
      | (have htri := totalTri_iso e; rw [htQ, htC] at htri; omega)
      | (have htri := totalTri_iso e; rw [htM, htA] at htri; omega)
      | (have htri := totalTri_iso e; rw [htM, htB] at htri; omega)
      | (have htri := totalTri_iso e; rw [htM, htC] at htri; omega)
      | (exfalso; exact hMt2.1 ((isType1_iff_of_iso e).mp hQt1))
      | (exfalso; exact hMt2.1 ((isType1_iff_of_iso e).mpr hQt1))
  classical
  have hset_eq : (Finset.univ.filter UnlabeledConnCubic8) =
      Finset.univ.image (fun i : Fin 5 => Quotient.mk (graphIsoSetoid 8) ⟨reps i⟩) := by
    ext q
    refine Quotient.inductionOn q fun ⟨G⟩ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hGc, hGr⟩
      rcases cubic_eight_classify G hGr hGc with h1 | h2 | h3 | h4 | h5
      · obtain ⟨e⟩ := h1; exact ⟨0, Quotient.sound ⟨e.symm⟩⟩
      · obtain ⟨e⟩ := h2; exact ⟨1, Quotient.sound ⟨e.symm⟩⟩
      · obtain ⟨e⟩ := h3; exact ⟨2, Quotient.sound ⟨e.symm⟩⟩
      · obtain ⟨e⟩ := h4; exact ⟨3, Quotient.sound ⟨e.symm⟩⟩
      · obtain ⟨e⟩ := h5; exact ⟨4, Quotient.sound ⟨e.symm⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨e⟩ := Quotient.exact hi
      fin_cases i <;> dsimp [reps] at e
      · exact ⟨(connected_iff_of_iso e).mp hA_cc.1, (isRegularOfDegree_iff_of_iso e).mp hA_cc.2⟩
      · exact ⟨(connected_iff_of_iso e).mp hB_cc.1, (isRegularOfDegree_iff_of_iso e).mp hB_cc.2⟩
      · exact ⟨(connected_iff_of_iso e).mp hC_cc.1, (isRegularOfDegree_iff_of_iso e).mp hC_cc.2⟩
      · exact ⟨(connected_iff_of_iso e).mp hQ_cc.1, (isRegularOfDegree_iff_of_iso e).mp hQ_cc.2⟩
      · exact ⟨(connected_iff_of_iso e).mp hM_cc.1, (isRegularOfDegree_iff_of_iso e).mp hM_cc.2⟩
  have hcard5 : (Finset.univ.filter UnlabeledConnCubic8).card = 5 := by
    rw [hset_eq, Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_fin]
  have huniq : (Finset.univ.filter fun q : UnlabeledGraph 8 => UnlabeledConnCubic8 q ∧ UnlabeledIsType2 q) =
      {Quotient.mk (graphIsoSetoid 8) ⟨MobiusLadder 4⟩} := by
    ext q
    refine Quotient.inductionOn q fun ⟨G⟩ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hGc, hGr⟩, hGt2⟩
      rcases cubic_eight_type2_iso_m8 G hGr hGc with hGt1 | hM
      · exact absurd hGt1 hGt2.1
      · exact Quotient.sound hM
    · intro hq
      obtain ⟨e⟩ := Quotient.exact hq
      exact ⟨⟨(connected_iff_of_iso e).mpr hM_cc.1, (isRegularOfDegree_iff_of_iso e).mpr hM_cc.2⟩,
             (isType2_iff_of_iso e).mpr hMt2⟩
  exact ⟨by convert hcard5, by convert huniq, m8_stratum_iv_witness.2.2.2.1, m8_stratum_iv_witness.2.2.2.2.2.1⟩

/-! ## Section 5: Cubic Witnesses `P_10` (Petersen), `B_10` (Bridged), `T_12` (Tietze), and `Y_5` -/

/-- Helper to build a proper `k`-total coloring from symmetric vertex/edge color maps. -/
private theorem hasProperTotalColoring_sym {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (vc : V → Fin k) (ec : V → V → Fin k) (hsym : ∀ u v, ec u v = ec v u)
    (hvv : ∀ u v, G.Adj u v → vc u ≠ vc v)
    (hve : ∀ u v, G.Adj u v → vc u ≠ ec u v)
    (hee : ∀ w u v, G.Adj w u → G.Adj w v → u ≠ v → ec w u ≠ ec w v) :
    HasProperTotalColoring G k := by
  refine ⟨fun x => match x with | Sum.inl v => vc v | Sum.inr e => Sym2.lift ⟨ec, hsym⟩ e.1,
    fun x y hadj => ?_⟩
  cases x with
  | inl u => cases y with
    | inl v => exact hvv u v hadj
    | inr e =>
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hadj with rfl | rfl
        · exact hve u b hes
        · change vc u ≠ ec a u; rw [hsym a u]; exact hve u a hes.symm
  | inr e₁ => cases y with
    | inl u =>
      rcases e₁ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hadj with rfl | rfl
        · exact (hve u b hes).symm
        · change ec a u ≠ vc u; rw [hsym a u]; exact (hve u a hes.symm).symm
    | inr e₂ =>
      rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
      induction es₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction es₂ using Sym2.ind with
        | _ a₂ b₂ =>
          obtain ⟨hne, w, hw1, hw2⟩ := hadj
          have hne_s : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
          change ec a₁ b₁ ≠ ec a₂ b₂
          rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with rfl | rfl
          · exact hee w b₁ b₂ hes₁ hes₂ (fun h => hne_s (by rw [h]))
          · rw [hsym a₂ w]; exact hee w b₁ a₂ hes₁ hes₂.symm (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · rw [hsym a₁ w]; exact hee w a₁ b₂ hes₁.symm hes₂ (fun h => hne_s (by rw [h, Sym2.eq_swap]))
          · rw [hsym a₁ w, hsym a₂ w]; exact hee w a₁ a₂ hes₁.symm hes₂.symm (fun h => hne_s (by rw [h]))

/-- Helper to build a proper `k`-edge coloring from a symmetric edge color map. -/
private theorem exists_edgeColoring_sym {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (ec : V → V → Fin k) (hsym : ∀ u v, ec u v = ec v u)
    (hee : ∀ w u v, G.Adj w u → G.Adj w v → u ≠ v → ec w u ≠ ec w v) :
    ∃ c : G.edgeSet → Fin k, IsProperEdgeColoring G k c := by
  refine ⟨fun e => Sym2.lift ⟨ec, hsym⟩ e.1, fun e₁ e₂ hne ⟨w, hw1, hw2⟩ => ?_⟩
  rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
  induction es₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction es₂ using Sym2.ind with
    | _ a₂ b₂ =>
      have hne_s : s(a₁, b₁) ≠ s(a₂, b₂) := fun h => hne (Subtype.ext h)
      change ec a₁ b₁ ≠ ec a₂ b₂
      rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with rfl | rfl
      · exact hee w b₁ b₂ hes₁ hes₂ (fun h => hne_s (by rw [h]))
      · rw [hsym a₂ w]; exact hee w b₁ a₂ hes₁ hes₂.symm (fun h => hne_s (by rw [h, Sym2.eq_swap]))
      · rw [hsym a₁ w]; exact hee w a₁ b₂ hes₁.symm hes₂ (fun h => hne_s (by rw [h, Sym2.eq_swap]))
      · rw [hsym a₁ w, hsym a₂ w]; exact hee w a₁ a₂ hes₁.symm hes₂.symm (fun h => hne_s (by rw [h]))

private theorem edgeColoring_ge_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {c : G.edgeSet → Fin k}
    (hc : IsProperEdgeColoring G k c) (v : V) : G.degree v ≤ k := by
  let f : G.neighborFinset v → Fin k := fun w => c ⟨s(v, w.1), (SimpleGraph.mem_neighborFinset G v w.1).mp w.2⟩
  have hinj : Function.Injective f := by
    intro a b h
    by_contra hne
    have hab : a.1 ≠ b.1 := fun h1 => hne (Subtype.ext h1)
    have hene : (⟨s(v, a.1), (SimpleGraph.mem_neighborFinset G v a.1).mp a.2⟩ : G.edgeSet) ≠
        ⟨s(v, b.1), (SimpleGraph.mem_neighborFinset G v b.1).mp b.2⟩ := by
      intro hEq; have hv := congrArg Subtype.val hEq; dsimp only at hv
      rw [Sym2.eq_iff] at hv
      rcases hv with ⟨_, h1⟩ | ⟨h1, _⟩
      · exact hab h1
      · exact G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v b.1).mp b.2) h1
    exact hc _ _ hene ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ h
  have hle := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree] using hle

def petersenAdj (u v : Fin 10) : Prop :=
  let a := min u.val v.val; let b := max u.val v.val
  (a = 0 ∧ (b = 1 ∨ b = 4 ∨ b = 5)) ∨
  (a = 1 ∧ (b = 2 ∨ b = 6)) ∨
  (a = 2 ∧ (b = 3 ∨ b = 7)) ∨
  (a = 3 ∧ (b = 4 ∨ b = 8)) ∨
  (a = 4 ∧ b = 9) ∨
  (a = 5 ∧ (b = 7 ∨ b = 8)) ∨
  (a = 6 ∧ (b = 8 ∨ b = 9)) ∨
  (a = 7 ∧ b = 9)

theorem PetersenGraph_symm : Symmetric petersenAdj := by
  intro u v h; unfold petersenAdj at h ⊢; simpa [min_comm, max_comm] using h

theorem PetersenGraph_loopless : Std.Irrefl petersenAdj :=
  ⟨fun u h => by unfold petersenAdj at h; fin_cases u <;> simp at h⟩

/-- The Petersen graph `P_10` on `Fin 10`: outer 5-cycle `0-1-2-3-4-0`, inner 5-star `5-7-9-6-8-5`,
and spokes `i-(5+i)`. -/
def PetersenGraph : SimpleGraph (Fin 10) where
  Adj := petersenAdj
  symm := ⟨PetersenGraph_symm⟩
  loopless := PetersenGraph_loopless

instance instDecidableRelPetersenGraph : DecidableRel PetersenGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (let a := min u.val v.val; let b := max u.val v.val;
    (a = 0 ∧ (b = 1 ∨ b = 4 ∨ b = 5)) ∨ (a = 1 ∧ (b = 2 ∨ b = 6)) ∨
    (a = 2 ∧ (b = 3 ∨ b = 7)) ∨ (a = 3 ∧ (b = 4 ∨ b = 8)) ∨ (a = 4 ∧ b = 9) ∨
    (a = 5 ∧ (b = 7 ∨ b = 8)) ∨ (a = 6 ∧ (b = 8 ∨ b = 9)) ∨ (a = 7 ∧ b = 9)))

/-- The 12 remaining edges of `P_10` after fixing the 3 edges at vertex `0`. -/
private def p10RemEdges : List (Fin 10 × Fin 10) :=
  [(1, 2), (1, 6), (2, 3), (2, 7), (3, 4), (3, 8), (4, 9), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)]

private def p10No3EdgeAux (used : Fin 10 → ℕ) : List (Fin 10 × Fin 10) → Bool
  | [] => false
  | (u, v) :: rest =>
    [0, 1, 2].all fun c =>
      if (used u).testBit c || (used v).testBit c then true
      else
        let used' := fun x => if (x == u) || (x == v) then used x ||| (1 <<< c) else used x
        p10No3EdgeAux used' rest

private def p10InitUsed : Fin 10 → ℕ :=
  fun x => match x.val with
    | 0 => 7 | 1 => 1 | 4 => 2 | 5 => 4 | _ => 0

private theorem p10_dfs_true : p10No3EdgeAux p10InitUsed p10RemEdges = true := rfl

private theorem p10No3EdgeAux_sound :
    ∀ (es : List (Fin 10 × Fin 10)) (used : Fin 10 → ℕ)
      (c : PetersenGraph.edgeSet → Fin 3),
      IsProperEdgeColoring PetersenGraph 3 c →
      (∀ p ∈ es, PetersenGraph.Adj p.1 p.2) →
      (∀ p ∈ es, ∀ col : Fin 3, (used p.1).testBit col.val = true →
        ∀ h : PetersenGraph.Adj p.1 p.2, c ⟨s(p.1, p.2), h⟩ ≠ col) →
      (∀ p ∈ es, ∀ col : Fin 3, (used p.2).testBit col.val = true →
        ∀ h : PetersenGraph.Adj p.1 p.2, c ⟨s(p.1, p.2), h⟩ ≠ col) →
      es.Pairwise (fun p q => s(p.1, p.2) ≠ s(q.1, q.2)) →
      p10No3EdgeAux used es = true → False := by
  intro es
  induction es with
  | nil => intro _ _ _ _ _ _ _ h; simp [p10No3EdgeAux] at h
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    intro used c hc hadj hu1 hu2 hpw htrue
    have huv : PetersenGraph.Adj u v := hadj (u, v) List.mem_cons_self
    let col : Fin 3 := c ⟨s(u, v), huv⟩
    have hmem_col : col.val ∈ ([0, 1, 2] : List ℕ) := by
      have := col.isLt; simp; omega
    simp only [p10No3EdgeAux, List.all_eq_true] at htrue
    have hstep := htrue col.val hmem_col
    have hnot_u : (used u).testBit col.val = false := by
      cases h : (used u).testBit col.val
      · rfl
      · exact absurd rfl (hu1 (u, v) List.mem_cons_self col h huv)
    have hnot_v : (used v).testBit col.val = false := by
      cases h : (used v).testBit col.val
      · rfl
      · exact absurd rfl (hu2 (u, v) List.mem_cons_self col h huv)
    simp only [hnot_u, hnot_v, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep
    have hpw_cons := List.pairwise_cons.mp hpw
    have htest_bit_eq : ∀ k : ℕ, (1 <<< col.val).testBit k = true → k = col.val := by
      intro k hk; rw [Nat.testBit_shiftLeft] at hk
      by_cases hge : col.val ≤ k
      · simp only [hge, decide_true, Bool.true_and, testBit_one_eq_true_iff] at hk
        omega
      · simp [hge] at hk
    refine ih _ c hc (fun q hq => hadj q (List.mem_cons_of_mem _ hq)) ?_ ?_ hpw_cons.2 hstep
    · intro q hq d hd hqadj
      have hne_e : (⟨s(q.1, q.2), hqadj⟩ : PetersenGraph.edgeSet) ≠ ⟨s(u, v), huv⟩ :=
        fun h => (hpw_cons.1 q hq).symm (congrArg Subtype.val h)
      by_cases hquv : q.1 = u ∨ q.1 = v
      · have hbt : ((q.1 == u) || (q.1 == v)) = true := by
          rcases hquv with h | h <;> simp [h]
        simp only [hbt, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hd
        rcases hd with h1 | h2
        · exact hu1 q (List.mem_cons_of_mem _ hq) d h1 hqadj
        · have hdc : d = col := Fin.ext (htest_bit_eq d.val h2)
          rw [hdc]
          refine hc _ _ hne_e ⟨q.1, Sym2.mem_mk_left _ _, ?_⟩
          rcases hquv with h | h <;> rw [h]
          · exact Sym2.mem_mk_left _ _
          · exact Sym2.mem_mk_right _ _
      · push Not at hquv
        have hbf : ((q.1 == u) || (q.1 == v)) = false := by simp [hquv.1, hquv.2]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hd
        exact hu1 q (List.mem_cons_of_mem _ hq) d hd hqadj
    · intro q hq d hd hqadj
      have hne_e : (⟨s(q.1, q.2), hqadj⟩ : PetersenGraph.edgeSet) ≠ ⟨s(u, v), huv⟩ :=
        fun h => (hpw_cons.1 q hq).symm (congrArg Subtype.val h)
      by_cases hquv : q.2 = u ∨ q.2 = v
      · have hbt : ((q.2 == u) || (q.2 == v)) = true := by
          rcases hquv with h | h <;> simp [h]
        simp only [hbt, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hd
        rcases hd with h1 | h2
        · exact hu2 q (List.mem_cons_of_mem _ hq) d h1 hqadj
        · have hdc : d = col := Fin.ext (htest_bit_eq d.val h2)
          rw [hdc]
          refine hc _ _ hne_e ⟨q.2, Sym2.mem_mk_right _ _, ?_⟩
          rcases hquv with h | h <;> rw [h]
          · exact Sym2.mem_mk_left _ _
          · exact Sym2.mem_mk_right _ _
      · push Not at hquv
        have hbf : ((q.2 == u) || (q.2 == v)) = false := by simp [hquv.1, hquv.2]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hd
        exact hu2 q (List.mem_cons_of_mem _ hq) d hd hqadj

theorem petersen_no_three_edge_coloring :
    ¬ ∃ c : PetersenGraph.edgeSet → Fin 3, IsProperEdgeColoring PetersenGraph 3 c := by
  rintro ⟨c₀, hc₀⟩
  let e01 : PetersenGraph.edgeSet := ⟨s(0, 1), by decide⟩
  let e04 : PetersenGraph.edgeSet := ⟨s(0, 4), by decide⟩
  let e05 : PetersenGraph.edgeSet := ⟨s(0, 5), by decide⟩
  have h01_04 : c₀ e01 ≠ c₀ e04 := hc₀ e01 e04 (by decide) ⟨0, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have h01_05 : c₀ e01 ≠ c₀ e05 := hc₀ e01 e05 (by decide) ⟨0, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have h04_05 : c₀ e04 ≠ c₀ e05 := hc₀ e04 e05 (by decide) ⟨0, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  let σ : Fin 3 → Fin 3 := fun x =>
    if x = c₀ e01 then 0 else if x = c₀ e04 then 1 else 2
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    have htri : ∀ x : Fin 3, x = c₀ e01 ∨ x = c₀ e04 ∨ x = c₀ e05 := fun x => by
      have ha := (c₀ e01).isLt; have hb := (c₀ e04).isLt; have hc := (c₀ e05).isLt; have hx := x.isLt
      have h1 : (c₀ e01).val ≠ (c₀ e04).val := fun h => h01_04 (Fin.ext h)
      have h2 : (c₀ e01).val ≠ (c₀ e05).val := fun h => h01_05 (Fin.ext h)
      have h3 : (c₀ e04).val ≠ (c₀ e05).val := fun h => h04_05 (Fin.ext h)
      by_cases hx1 : x.val = (c₀ e01).val; · left; exact Fin.ext hx1
      by_cases hx2 : x.val = (c₀ e04).val; · right; left; exact Fin.ext hx2
      right; right; exact Fin.ext (by omega)
    rcases htri a with rfl | rfl | rfl <;> rcases htri b with rfl | rfl | rfl <;>
      simp [σ, h01_04.symm, h01_05.symm, h04_05.symm] at hab ⊢
  let c : PetersenGraph.edgeSet → Fin 3 := fun e => σ (c₀ e)
  have hc : IsProperEdgeColoring PetersenGraph 3 c :=
    fun e₁ e₂ hne hsh heq => hc₀ e₁ e₂ hne hsh (hσ_inj heq)
  have hc01 : c e01 = 0 := by simp [c, σ]
  have hc04 : c e04 = 1 := by simp [c, σ, h01_04.symm]
  have hc05 : c e05 = 2 := by simp [c, σ, h01_05.symm, h04_05.symm]
  have hchk1 : ∀ p ∈ p10RemEdges, ∀ col : Fin 3, (p10InitUsed p.1).testBit col.val = true →
      (p.1 = 1 ∧ col = 0 ∧ s(p.1, p.2) ≠ s(0, 1)) ∨
      (p.1 = 4 ∧ col = 1 ∧ s(p.1, p.2) ≠ s(0, 4)) ∨
      (p.1 = 5 ∧ col = 2 ∧ s(p.1, p.2) ≠ s(0, 5)) := by decide
  have hchk2 : ∀ p ∈ p10RemEdges, ∀ col : Fin 3, (p10InitUsed p.2).testBit col.val = true →
      p.2 = 4 ∧ col = 1 ∧ s(p.1, p.2) ≠ s(0, 4) := by decide
  refine p10No3EdgeAux_sound p10RemEdges p10InitUsed c hc (by decide) ?_ ?_ (by decide) p10_dfs_true
  · intro p hp col htb hadj
    rcases hchk1 p hp col htb with ⟨h1, rfl, hne⟩ | ⟨h1, rfl, hne⟩ | ⟨h1, rfl, hne⟩
    · rw [← hc01]; exact hc _ e01 (fun h => hne (congrArg Subtype.val h))
        ⟨1, h1 ▸ Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
    · rw [← hc04]; exact hc _ e04 (fun h => hne (congrArg Subtype.val h))
        ⟨4, h1 ▸ Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
    · rw [← hc05]; exact hc _ e05 (fun h => hne (congrArg Subtype.val h))
        ⟨5, h1 ▸ Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  · intro p hp col htb hadj
    obtain ⟨h2, rfl, hne⟩ := hchk2 p hp col htb
    rw [← hc04]; exact hc _ e04 (fun h => hne (congrArg Subtype.val h))
      ⟨4, h2 ▸ Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩

/-- Petersen graph: 3-regular, `χ'(P_10) = 4`, `χ''(P_10) = 4`. -/
theorem petersen_chiEdge_chiTotal :
    PetersenGraph.IsRegularOfDegree 3 ∧
    ChiEdgeEq PetersenGraph 4 ∧ ChiTotalEq PetersenGraph 4 := by
  have hreg : PetersenGraph.IsRegularOfDegree 3 := fun v => by revert v; decide
  have h4e : ∃ c : PetersenGraph.edgeSet → Fin 4, IsProperEdgeColoring PetersenGraph 4 c := by
    let ec : Fin 10 → Fin 10 → Fin 4 := fun u v =>
      match min u.val v.val, max u.val v.val with
      | 0, 1 => 0 | 0, 4 => 1 | 0, 5 => 2 | 1, 2 => 1 | 1, 6 => 2
      | 2, 3 => 0 | 2, 7 => 2 | 3, 4 => 2 | 3, 8 => 1 | 4, 9 => 0
      | 5, 7 => 1 | 5, 8 => 0 | 6, 8 => 3 | 6, 9 => 1 | 7, 9 => 3 | _, _ => 0
    exact exists_edgeColoring_sym ec (fun u v => by simp [ec, min_comm, max_comm]) (by decide)
  have hchiE : ChiEdgeEq PetersenGraph 4 := by
    refine ⟨h4e, fun m hm ⟨c, hc⟩ => ?_⟩
    have h3 : 3 ≤ m := by have := edgeColoring_ge_degree hc 0; rw [hreg 0] at this; exact this
    have hm3 : m = 3 := by omega
    subst hm3; exact petersen_no_three_edge_coloring ⟨c, hc⟩
  have h4t : HasProperTotalColoring PetersenGraph 4 := by
    let vc : Fin 10 → Fin 4 := ![0, 1, 2, 0, 2, 1, 0, 0, 3, 3]
    let ec : Fin 10 → Fin 10 → Fin 4 := fun u v =>
      match min u.val v.val, max u.val v.val with
      | 0, 1 => 2 | 0, 4 => 1 | 0, 5 => 3 | 1, 2 => 0 | 1, 6 => 3
      | 2, 3 => 1 | 2, 7 => 3 | 3, 4 => 3 | 3, 8 => 2 | 4, 9 => 0
      | 5, 7 => 2 | 5, 8 => 0 | 6, 8 => 1 | 6, 9 => 2 | 7, 9 => 1 | _, _ => 0
    exact hasProperTotalColoring_sym vc ec (fun u v => by simp [ec, min_comm, max_comm])
      (by decide) (by decide) (by decide)
  have ht1 : IsType1 PetersenGraph := by rw [IsType1, hreg.maxDegree_eq]; exact h4t
  have hchiT : ChiTotalEq PetersenGraph 4 := by
    have := chiTotalEq_of_isType1 PetersenGraph ht1; rwa [hreg.maxDegree_eq] at this
  exact ⟨hreg, hchiE, hchiT⟩

def bridgedCubic10Adj (u v : Fin 10) : Prop :=
  let a := min u.val v.val; let b := max u.val v.val
  (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨
  (a = 1 ∧ (b = 2 ∨ b = 4)) ∨
  (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 9) ∨
  (a = 5 ∧ (b = 6 ∨ b = 7 ∨ b = 8)) ∨
  (a = 6 ∧ (b = 7 ∨ b = 9)) ∨
  (a = 7 ∧ b = 8) ∨ (a = 8 ∧ b = 9)

theorem BridgedCubic10_symm : Symmetric bridgedCubic10Adj := by
  intro u v h; unfold bridgedCubic10Adj at h ⊢; simpa [min_comm, max_comm] using h

theorem BridgedCubic10_loopless : Std.Irrefl bridgedCubic10Adj :=
  ⟨fun u h => by unfold bridgedCubic10Adj at h; fin_cases u <;> simp at h⟩

/-- Cubic graph `B_10` on `Fin 10` with bridge `4 - 9` (matching `checks/census.py`). -/
def BridgedCubic10 : SimpleGraph (Fin 10) where
  Adj := bridgedCubic10Adj
  symm := ⟨BridgedCubic10_symm⟩
  loopless := BridgedCubic10_loopless

instance instDecidableRelBridgedCubic10 : DecidableRel BridgedCubic10.Adj :=
  fun u v => inferInstanceAs (Decidable (let a := min u.val v.val; let b := max u.val v.val;
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ (b = 2 ∨ b = 4)) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 9) ∨
    (a = 5 ∧ (b = 6 ∨ b = 7 ∨ b = 8)) ∨ (a = 6 ∧ (b = 7 ∨ b = 9)) ∨
    (a = 7 ∧ b = 8) ∨ (a = 8 ∧ b = 9)))

/-- Every cubic graph with a bridge has no proper 3-edge coloring (odd cut parity):
applied directly to `B_10` across the cut `{0, 1, 2, 3, 4}` (bridge `4 - 9`). -/
theorem bridgedCubic10_no_three_edge_coloring :
    ¬ ∃ c : BridgedCubic10.edgeSet → Fin 3, IsProperEdgeColoring BridgedCubic10 3 c := by
  rintro ⟨c, hc⟩
  have hreg : BridgedCubic10.IsRegularOfDegree 3 := fun v => by revert v; decide
  let S : Finset (Fin 10) := Finset.univ.filter fun v : Fin 10 => v.val < 5
  let bridge : BridgedCubic10.edgeSet := ⟨s(4, 9), by decide⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin 3, γ ≠ c bridge := by
    by_cases h0 : (0 : Fin 3) = c bridge
    · exact ⟨1, by rw [← h0]; decide⟩
    · exact ⟨0, h0⟩
  have hdeg_γ : ∀ v ∈ S,
      (Finset.univ.filter fun e : BridgedCubic10.edgeSet => v ∈ e.1 ∧ c e = γ).card = 1 := by
    intro v _
    let inc := Finset.univ.filter fun e : BridgedCubic10.edgeSet => v ∈ e.1
    have hcard_inc : inc.card = 3 := by
      have hbij : (BridgedCubic10.neighborFinset v).card = inc.card := by
        refine Finset.card_bij (fun w hw => ⟨s(v, w), (SimpleGraph.mem_neighborFinset ..).mp hw⟩) ?_ ?_ ?_
        · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left _ _⟩
        · intro a ha b hb hEq
          have hv := congrArg Subtype.val hEq; dsimp only at hv; rw [Sym2.eq_iff] at hv
          rcases hv with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (BridgedCubic10.ne_of_adj ((SimpleGraph.mem_neighborFinset ..).mp hb))
        · intro e he
          have hvm := (Finset.mem_filter.mp he).2
          rcases e with ⟨es, hes⟩
          induction es using Sym2.ind with
          | _ a b =>
            rcases Sym2.mem_iff.mp hvm with rfl | rfl
            · exact ⟨b, (SimpleGraph.mem_neighborFinset ..).mpr hes, rfl⟩
            · exact ⟨a, (SimpleGraph.mem_neighborFinset ..).mpr hes.symm, Subtype.ext Sym2.eq_swap⟩
      rw [← hbij, SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    have hinj : Set.InjOn c inc := fun e₁ he₁ e₂ he₂ hEq => by
      by_contra hne
      exact hc e₁ e₂ hne ⟨v, (Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2⟩ hEq
    have hsurj : inc.image c = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hcard_inc, Fintype.card_fin])
    have hmem : γ ∈ inc.image c := by rw [hsurj]; exact Finset.mem_univ γ
    obtain ⟨e₀, he₀_inc, he₀_col⟩ := Finset.mem_image.mp hmem
    have hsing : (Finset.univ.filter fun e : BridgedCubic10.edgeSet => v ∈ e.1 ∧ c e = γ) = {e₀} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hce⟩
        exact hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) he₀_inc (hce.trans he₀_col.symm)
      · rintro rfl; exact ⟨(Finset.mem_filter.mp he₀_inc).2, he₀_col⟩
    rw [hsing, Finset.card_singleton]
  have hsum_odd : (∑ v ∈ S, (Finset.univ.filter fun e : BridgedCubic10.edgeSet => v ∈ e.1 ∧ c e = γ).card) = 5 := by
    rw [Finset.sum_congr rfl hdeg_γ, Finset.sum_const, smul_eq_mul, mul_one]
    decide
  have hsum_swap : (∑ v ∈ S, (Finset.univ.filter fun e : BridgedCubic10.edgeSet => v ∈ e.1 ∧ c e = γ).card) =
      ∑ e : BridgedCubic10.edgeSet, if c e = γ then (S.filter fun v => v ∈ e.1).card else 0 := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hce : c e = γ <;> simp [hce]
  have heven_each : ∀ e : BridgedCubic10.edgeSet,
      (if c e = γ then (S.filter fun v => v ∈ e.1).card else 0) % 2 = 0 := by
    intro e
    split_ifs with hce
    · have hne_br : e ≠ bridge := fun h => hγ (h ▸ hce).symm
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        have hsame : (a.val < 5 ∧ b.val < 5) ∨ (¬ a.val < 5 ∧ ¬ b.val < 5) := by
          have hnot49 : s(a, b) ≠ s(4, 9) := fun h => hne_br (Subtype.ext h)
          have hchk : ∀ x y : Fin 10, BridgedCubic10.Adj x y →
              s(x, y) ≠ s(4, 9) → (x.val < 5 ∧ y.val < 5) ∨ (¬ x.val < 5 ∧ ¬ y.val < 5) := by decide
          exact hchk a b hes hnot49
        have hab : a ≠ b := BridgedCubic10.ne_of_adj hes
        rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hset : S.filter (fun v => v ∈ s(a, b)) = {a, b} := by
            ext v; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, h⟩; exact h
            · rintro (rfl | rfl); exact ⟨ha, Or.inl rfl⟩; exact ⟨hb, Or.inr rfl⟩
          rw [hset, Finset.card_pair hab]
        · have hset : S.filter (fun v => v ∈ s(a, b)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro v hv hmem
            have hv5 := (Finset.mem_filter.mp hv).2
            rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> contradiction
          rw [hset]; simp
    · simp
  have hdvd : 2 ∣ ∑ e : BridgedCubic10.edgeSet, if c e = γ then (S.filter fun v => v ∈ e.1).card else 0 :=
    Finset.dvd_sum fun e _ => Nat.dvd_of_mod_eq_zero (heven_each e)
  have hmod : (∑ e : BridgedCubic10.edgeSet, if c e = γ then (S.filter fun v => v ∈ e.1).card else 0) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd hdvd
  rw [← hsum_swap, hsum_odd] at hmod; omega

/-- `B_10`: connected cubic with bridge `4 - 9`, `χ'(B_10) = 4`, `χ''(B_10) = 4`. -/
theorem bridgedCubic10_chiEdge_chiTotal :
    BridgedCubic10.Connected ∧ BridgedCubic10.IsRegularOfDegree 3 ∧
    (∃ e : BridgedCubic10.edgeSet, ¬ (deleteEdges BridgedCubic10 {e}).Connected) ∧
    ChiEdgeEq BridgedCubic10 4 ∧ ChiTotalEq BridgedCubic10 4 := by
  have hreg : BridgedCubic10.IsRegularOfDegree 3 := fun v => by revert v; decide
  have hconn : BridgedCubic10.Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    have h0 : ∀ w : Fin 10, BridgedCubic10.Reachable 0 w := fun w => by
      have e01 : BridgedCubic10.Adj 0 1 := by decide
      have e02 : BridgedCubic10.Adj 0 2 := by decide
      have e03 : BridgedCubic10.Adj 0 3 := by decide
      have e14 : BridgedCubic10.Adj 1 4 := by decide
      have e49 : BridgedCubic10.Adj 4 9 := by decide
      have e69 : BridgedCubic10.Adj 6 9 := by decide
      have e56 : BridgedCubic10.Adj 5 6 := by decide
      have e57 : BridgedCubic10.Adj 5 7 := by decide
      have e58 : BridgedCubic10.Adj 5 8 := by decide
      fin_cases w
      · exact .rfl
      · exact e01.reachable
      · exact e02.reachable
      · exact e03.reachable
      · exact e01.reachable.trans e14.reachable
      · exact e01.reachable.trans (e14.reachable.trans (e49.reachable.trans (e69.symm.reachable.trans e56.symm.reachable)))
      · exact e01.reachable.trans (e14.reachable.trans (e49.reachable.trans e69.symm.reachable))
      · exact e01.reachable.trans (e14.reachable.trans (e49.reachable.trans (e69.symm.reachable.trans (e56.symm.reachable.trans e57.reachable))))
      · exact e01.reachable.trans (e14.reachable.trans (e49.reachable.trans (e69.symm.reachable.trans (e56.symm.reachable.trans e58.reachable))))
      · exact e01.reachable.trans (e14.reachable.trans e49.reachable)
    exact (h0 u).symm.trans (h0 v)
  have hbridge : ∃ e : BridgedCubic10.edgeSet, ¬ (deleteEdges BridgedCubic10 {e}).Connected := by
    refine ⟨⟨s(4, 9), by decide⟩, fun hdel => ?_⟩
    obtain ⟨w⟩ := hdel.preconnected 0 9
    have hstay : ∀ {u v : Fin 10}, (deleteEdges BridgedCubic10 {⟨s(4, 9), by decide⟩}).Walk u v →
        u.val < 5 → v.val < 5 := by
      intro u v wk
      induction wk with
      | nil => exact id
      | cons hadj _ ih =>
        intro hu; apply ih
        have hstep : ∀ a b : Fin 10, BridgedCubic10.Adj a b → s(4, 9) ≠ s(a, b) →
            a.val < 5 → b.val < 5 := by decide
        exact hstep _ _ hadj.1 (hadj.2 ⟨s(4, 9), by decide⟩ (Finset.mem_singleton_self _)) hu
    have := hstay w (by decide); omega
  have h4e : ∃ c : BridgedCubic10.edgeSet → Fin 4, IsProperEdgeColoring BridgedCubic10 4 c := by
    let ec : Fin 10 → Fin 10 → Fin 4 := fun u v =>
      match min u.val v.val, max u.val v.val with
      | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 1, 2 => 2 | 1, 4 => 1
      | 2, 3 => 0 | 3, 4 => 3 | 4, 9 => 0 | 5, 6 => 0 | 5, 7 => 2
      | 5, 8 => 1 | 6, 7 => 3 | 6, 9 => 1 | 7, 8 => 0 | 8, 9 => 2 | _, _ => 0
    exact exists_edgeColoring_sym ec (fun u v => by simp [ec, min_comm, max_comm]) (by decide)
  have hchiE : ChiEdgeEq BridgedCubic10 4 := by
    refine ⟨h4e, fun m hm ⟨c, hc⟩ => ?_⟩
    have h3 : 3 ≤ m := by have := edgeColoring_ge_degree hc 0; rw [hreg 0] at this; exact this
    have hm3 : m = 3 := by omega
    subst hm3; exact bridgedCubic10_no_three_edge_coloring ⟨c, hc⟩
  have h4t : HasProperTotalColoring BridgedCubic10 4 := by
    let vc : Fin 10 → Fin 4 := ![0, 1, 2, 1, 3, 3, 1, 2, 1, 0]
    let ec : Fin 10 → Fin 10 → Fin 4 := fun u v =>
      match min u.val v.val, max u.val v.val with
      | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 3 | 1, 2 => 3 | 1, 4 => 0
      | 2, 3 => 0 | 3, 4 => 2 | 4, 9 => 1 | 5, 6 => 0 | 5, 7 => 1
      | 5, 8 => 2 | 6, 7 => 3 | 6, 9 => 2 | 7, 8 => 0 | 8, 9 => 3 | _, _ => 0
    exact hasProperTotalColoring_sym vc ec (fun u v => by simp [ec, min_comm, max_comm])
      (by decide) (by decide) (by decide)
  have ht1 : IsType1 BridgedCubic10 := by rw [IsType1, hreg.maxDegree_eq]; exact h4t
  have hchiT : ChiTotalEq BridgedCubic10 4 := by
    have := chiTotalEq_of_isType1 BridgedCubic10 ht1; rwa [hreg.maxDegree_eq] at this
  exact ⟨hconn, hreg, hbridge, hchiE, hchiT⟩

def tietzeAdj (u v : Fin 12) : Prop :=
  let a := min u.val v.val; let b := max u.val v.val
  (a = 0 ∧ (b = 1 ∨ b = 10 ∨ b = 11)) ∨
  (a = 1 ∧ (b = 2 ∨ b = 6)) ∨
  (a = 2 ∧ (b = 3 ∨ b = 7)) ∨
  (a = 3 ∧ (b = 4 ∨ b = 8)) ∨
  (a = 4 ∧ (b = 9 ∨ b = 10)) ∨
  (a = 5 ∧ (b = 7 ∨ b = 8 ∨ b = 11)) ∨
  (a = 6 ∧ (b = 8 ∨ b = 9)) ∨
  (a = 7 ∧ b = 9) ∨
  (a = 10 ∧ b = 11)

theorem TietzeGraph_symm : Symmetric tietzeAdj := by
  intro u v h; unfold tietzeAdj at h ⊢; simpa [min_comm, max_comm] using h

theorem TietzeGraph_loopless : Std.Irrefl tietzeAdj :=
  ⟨fun u h => by unfold tietzeAdj at h; fin_cases u <;> simp at h⟩

/-- The Tietze graph `T_12` on `Fin 12` (obtained from `P_10` by expanding vertex `0` into triangle `{0, 10, 11}`). -/
def TietzeGraph : SimpleGraph (Fin 12) where
  Adj := tietzeAdj
  symm := ⟨TietzeGraph_symm⟩
  loopless := TietzeGraph_loopless

instance instDecidableRelTietzeGraph : DecidableRel TietzeGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (let a := min u.val v.val; let b := max u.val v.val;
    (a = 0 ∧ (b = 1 ∨ b = 10 ∨ b = 11)) ∨ (a = 1 ∧ (b = 2 ∨ b = 6)) ∨
    (a = 2 ∧ (b = 3 ∨ b = 7)) ∨ (a = 3 ∧ (b = 4 ∨ b = 8)) ∨ (a = 4 ∧ (b = 9 ∨ b = 10)) ∨
    (a = 5 ∧ (b = 7 ∨ b = 8 ∨ b = 11)) ∨ (a = 6 ∧ (b = 8 ∨ b = 9)) ∨
    (a = 7 ∧ b = 9) ∨ (a = 10 ∧ b = 11)))

/-- Contracting triangle `{0, 10, 11}` of `T_12` onto vertex `0` of `P_10` reduces 3-edge-coloring
of `T_12` to `P_10`. -/
theorem tietze_no_three_edge_coloring :
    ¬ ∃ c : TietzeGraph.edgeSet → Fin 3, IsProperEdgeColoring TietzeGraph 3 c := by
  rintro ⟨c, hc⟩
  let liftV : Fin 10 → Fin 12 := fun v => ⟨v.val, by omega⟩
  let liftPair : Fin 10 → Fin 10 → Fin 12 × Fin 12 := fun u v =>
    if u = 0 ∧ v = 4 then (10, 4)
    else if u = 4 ∧ v = 0 then (4, 10)
    else if u = 0 ∧ v = 5 then (11, 5)
    else if u = 5 ∧ v = 0 then (5, 11)
    else (liftV u, liftV v)
  have hlift_adj : ∀ u v : Fin 10, PetersenGraph.Adj u v →
      TietzeGraph.Adj (liftPair u v).1 (liftPair u v).2 := by decide
  have hlift_sym : ∀ u v : Fin 10, s((liftPair u v).1, (liftPair u v).2) = s((liftPair v u).1, (liftPair v u).2) := by
    intro u v; fin_cases u <;> fin_cases v <;> decide
  let colPair : Fin 10 → Fin 10 → Fin 3 := fun u v =>
    if h : PetersenGraph.Adj u v then c ⟨s((liftPair u v).1, (liftPair u v).2), hlift_adj u v h⟩ else 0
  have hcol_sym : ∀ u v : Fin 10, colPair u v = colPair v u := by
    intro u v
    by_cases h : PetersenGraph.Adj u v
    · have h' : PetersenGraph.Adj v u := h.symm
      simp only [colPair, h, h', ↓reduceDIte]
      congr 1; exact Subtype.ext (hlift_sym u v)
    · have h' : ¬ PetersenGraph.Adj v u := fun hs => h hs.symm
      simp only [colPair, h, h', ↓reduceDIte]
  let t010 : TietzeGraph.edgeSet := ⟨s(0, 10), by decide⟩
  let t011 : TietzeGraph.edgeSet := ⟨s(0, 11), by decide⟩
  let t1011 : TietzeGraph.edgeSet := ⟨s(10, 11), by decide⟩
  let e01 : TietzeGraph.edgeSet := ⟨s(0, 1), by decide⟩
  let e104 : TietzeGraph.edgeSet := ⟨s(10, 4), by decide⟩
  let e115 : TietzeGraph.edgeSet := ⟨s(11, 5), by decide⟩
  have h_all3 : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by decide
  have he01 : c e01 = c t1011 := h_all3 (c t010) (c t011) (c e01) (c t1011)
    (hc t010 t011 (by decide) ⟨0, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
    (hc e01 t010 (by decide) ⟨0, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
    (hc e01 t011 (by decide) ⟨0, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
    (hc t1011 t010 (by decide) ⟨10, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩)
    (hc t1011 t011 (by decide) ⟨11, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩)
  have he104 : c e104 = c t011 := h_all3 (c t010) (c t1011) (c e104) (c t011)
    (hc t010 t1011 (by decide) ⟨10, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
    (hc e104 t010 (by decide) ⟨10, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩)
    (hc e104 t1011 (by decide) ⟨10, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
    (hc t011 t010 (by decide) ⟨0, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
    (hc t011 t1011 (by decide) ⟨11, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩)
  have he115 : c e115 = c t010 := h_all3 (c t011) (c t1011) (c e115) (c t010)
    (hc t011 t1011 (by decide) ⟨11, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩)
    (hc e115 t011 (by decide) ⟨11, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩)
    (hc e115 t1011 (by decide) ⟨11, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩)
    (hc t010 t011 (by decide) ⟨0, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
    (hc t010 t1011 (by decide) ⟨10, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
  have h01_104 : c e01 ≠ c e104 := by rw [he01, he104]; exact hc t1011 t011 (by decide) ⟨11, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
  have h01_115 : c e01 ≠ c e115 := by rw [he01, he115]; exact hc t1011 t010 (by decide) ⟨10, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  have h104_115 : c e104 ≠ c e115 := by rw [he104, he115]; exact hc t011 t010 (by decide) ⟨0, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have hmem_lift : ∀ a b : Fin 10, a ≠ 0 → PetersenGraph.Adj a b →
      liftV a ∈ s((liftPair a b).1, (liftPair a b).2) := by decide
  have hne_lift : ∀ a b d : Fin 10, a ≠ 0 → PetersenGraph.Adj a b → PetersenGraph.Adj a d →
      b ≠ d → s((liftPair a b).1, (liftPair a b).2) ≠ s((liftPair a d).1, (liftPair a d).2) := by decide
  apply petersen_no_three_edge_coloring
  refine exists_edgeColoring_sym colPair hcol_sym fun w u v hwu hwv huv => ?_
  simp only [colPair, hwu, hwv, ↓reduceDIte]
  by_cases hw0 : w = 0
  · subst hw0
    have hnb : ∀ z : Fin 10, PetersenGraph.Adj 0 z → z = 1 ∨ z = 4 ∨ z = 5 := by decide
    rcases hnb u hwu with rfl | rfl | rfl <;> rcases hnb v hwv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact h01_104
    · exact h01_115
    · exact h01_104.symm
    · exact absurd rfl huv
    · exact h104_115
    · exact h01_115.symm
    · exact h104_115.symm
    · exact absurd rfl huv
  · have hsh : ∃ z : Fin 12, z ∈ s((liftPair w u).1, (liftPair w u).2) ∧
        z ∈ s((liftPair w v).1, (liftPair w v).2) :=
      ⟨liftV w, hmem_lift w u hw0 hwu, hmem_lift w v hw0 hwv⟩
    have hne : (⟨s((liftPair w u).1, (liftPair w u).2), hlift_adj w u hwu⟩ : TietzeGraph.edgeSet) ≠
        ⟨s((liftPair w v).1, (liftPair w v).2), hlift_adj w v hwv⟩ :=
      fun hEq => hne_lift w u v hw0 hwu hwv huv (congrArg Subtype.val hEq)
    exact hc _ _ hne hsh

/-- Tietze graph `T_12`: 3-regular, `χ'(T_12) = 4`, `χ''(T_12) = 4`. -/
theorem tietze_chiEdge_chiTotal :
    TietzeGraph.IsRegularOfDegree 3 ∧
    ChiEdgeEq TietzeGraph 4 ∧ ChiTotalEq TietzeGraph 4 := by
  have hreg : TietzeGraph.IsRegularOfDegree 3 := fun v => by revert v; decide
  have h4e : ∃ c : TietzeGraph.edgeSet → Fin 4, IsProperEdgeColoring TietzeGraph 4 c := by
    let ec : Fin 12 → Fin 12 → Fin 4 := fun u v =>
      match min u.val v.val, max u.val v.val with
      | 0, 1 => 0 | 0, 10 => 1 | 0, 11 => 2 | 1, 2 => 1 | 1, 6 => 2
      | 2, 3 => 0 | 2, 7 => 2 | 3, 4 => 1 | 3, 8 => 2 | 4, 9 => 0
      | 4, 10 => 2 | 5, 7 => 0 | 5, 8 => 3 | 5, 11 => 1 | 6, 8 => 0
      | 6, 9 => 1 | 7, 9 => 3 | 10, 11 => 0 | _, _ => 0
    exact exists_edgeColoring_sym ec (fun u v => by simp [ec, min_comm, max_comm]) (by decide)
  have hchiE : ChiEdgeEq TietzeGraph 4 := by
    refine ⟨h4e, fun m hm ⟨c, hc⟩ => ?_⟩
    have h3 : 3 ≤ m := by have := edgeColoring_ge_degree hc 0; rw [hreg 0] at this; exact this
    have hm3 : m = 3 := by omega
    subst hm3; exact tietze_no_three_edge_coloring ⟨c, hc⟩
  have h4t : HasProperTotalColoring TietzeGraph 4 := by
    let vc : Fin 12 → Fin 4 := ![0, 1, 2, 0, 1, 3, 0, 0, 1, 3, 2, 1]
    let ec : Fin 12 → Fin 12 → Fin 4 := fun u v =>
      match min u.val v.val, max u.val v.val with
      | 0, 1 => 2 | 0, 10 => 1 | 0, 11 => 3 | 1, 2 => 0 | 1, 6 => 3
      | 2, 3 => 1 | 2, 7 => 3 | 3, 4 => 2 | 3, 8 => 3 | 4, 9 => 0
      | 4, 10 => 3 | 5, 7 => 1 | 5, 8 => 0 | 5, 11 => 2 | 6, 8 => 2
      | 6, 9 => 1 | 7, 9 => 2 | 10, 11 => 0 | _, _ => 0
    exact hasProperTotalColoring_sym vc ec (fun u v => by simp [ec, min_comm, max_comm])
      (by decide) (by decide) (by decide)
  have ht1 : IsType1 TietzeGraph := by rw [IsType1, hreg.maxDegree_eq]; exact h4t
  have hchiT : ChiTotalEq TietzeGraph 4 := by
    have := chiTotalEq_of_isType1 TietzeGraph ht1; rwa [hreg.maxDegree_eq] at this
  exact ⟨hreg, hchiE, hchiT⟩

/-! ## Section 6: Master Proposition `prop:census` (`paper_census`) -/

/-- **Paper Proposition `prop:census` (Complete census of small graphs, cubic order 8, and cubic witnesses)**:
1. Among the `2 + 4 + 11 + 34 + 156 = 207` unlabeled graphs on `2` to `6` vertices,
   `1 + 2 + 6 + 21 + 112 = 142` are connected: `0 + 2 + 4 + 20 + 107 = 133` are Type 1 and
   `1 + 0 + 2 + 1 + 5 = 9` are Type 2;
2. Every one of the `9` connected Type-2 graphs satisfies `χ_f'' > Δ + 1` and `⌈χ_f''⌉ = χ''`:
   - `6` non-conformable: `K_2 (3)`, `K_4 (5)`, `C_5 (10/3)`, `K_{3,3} (5)`, `K_6 - e (19/3)`, `K_6 (7)`;
   - `3` conformable: `C_4 (4)`, `K_{3,3} - e (13/3)`, `K_6 - (K_{1,3} ⊔ K_2) (16/3)`;
3. Among the `5` connected cubic graphs on `8` vertices, uniquely `M_8` is Type 2; it is
   conformable and satisfies `χ_f''(M_8) = 4`;
4. The Petersen graph `P_10`, bridged cubic graph `B_10`, and Tietze graph `T_12` have
   chromatic index `χ' = 4` and total chromatic number `χ'' = 4`, and `Y_5` has `χ'' = 5`. -/
theorem paper_census :
    (Fintype.card (UnlabeledGraph 2) + Fintype.card (UnlabeledGraph 3) +
      Fintype.card (UnlabeledGraph 4) + Fintype.card (UnlabeledGraph 5) +
      Fintype.card (UnlabeledGraph 6) = 207) ∧
    (letI := Classical.decPred (@UnlabeledConnected 2)
     letI := Classical.decPred (@UnlabeledConnected 3)
     letI := Classical.decPred (@UnlabeledConnected 4)
     letI := Classical.decPred (@UnlabeledConnected 5)
     letI := Classical.decPred (@UnlabeledConnected 6)
     (Finset.univ.filter fun q : UnlabeledGraph 2 => UnlabeledConnected q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 3 => UnlabeledConnected q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 4 => UnlabeledConnected q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 5 => UnlabeledConnected q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 6 => UnlabeledConnected q).card = 142) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 2 => UnlabeledConnected q ∧ UnlabeledIsType1 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 3 => UnlabeledConnected q ∧ UnlabeledIsType1 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 4 => UnlabeledConnected q ∧ UnlabeledIsType1 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 5 => UnlabeledConnected q ∧ UnlabeledIsType1 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 6 => UnlabeledConnected q ∧ UnlabeledIsType1 q)
     (Finset.univ.filter fun q : UnlabeledGraph 2 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 3 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 4 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 5 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 6 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card = 133) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 2 => UnlabeledConnected q ∧ UnlabeledIsType2 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 3 => UnlabeledConnected q ∧ UnlabeledIsType2 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 4 => UnlabeledConnected q ∧ UnlabeledIsType2 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 5 => UnlabeledConnected q ∧ UnlabeledIsType2 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 6 => UnlabeledConnected q ∧ UnlabeledIsType2 q)
     (Finset.univ.filter fun q : UnlabeledGraph 2 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 3 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 4 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 5 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 6 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card = 9) ∧
    ((FracTotalEq T2_K2 3 ∧ ZeroRoundingGap T2_K2 ∧ ¬ IsConformable T2_K2) ∧
     (FracTotalEq T2_K4 5 ∧ ZeroRoundingGap T2_K4 ∧ ¬ IsConformable T2_K4) ∧
     (FracTotalEq T2_C5 (10 / 3) ∧ ZeroRoundingGap T2_C5 ∧ ¬ IsConformable T2_C5) ∧
     (FracTotalEq T2_K33 5 ∧ ZeroRoundingGap T2_K33 ∧ ¬ IsConformable T2_K33) ∧
     (FracTotalEq T2_K6MinusE (19 / 3) ∧ ZeroRoundingGap T2_K6MinusE ∧ ¬ IsConformable T2_K6MinusE) ∧
     (FracTotalEq T2_K6 7 ∧ ZeroRoundingGap T2_K6 ∧ ¬ IsConformable T2_K6)) ∧
    ((FracTotalEq T2_C4 4 ∧ ZeroRoundingGap T2_C4 ∧ IsConformable T2_C4) ∧
     (FracTotalEq T2_K33MinusE (13 / 3) ∧ ZeroRoundingGap T2_K33MinusE ∧ IsConformable T2_K33MinusE) ∧
     (FracTotalEq T2_K6MinusK13K2 (16 / 3) ∧ ZeroRoundingGap T2_K6MinusK13K2 ∧ IsConformable T2_K6MinusK13K2)) ∧
    (letI := Classical.decPred UnlabeledConnCubic8
     letI := Classical.decPred (fun q : UnlabeledGraph 8 => UnlabeledConnCubic8 q ∧ UnlabeledIsType2 q)
     (Finset.univ.filter UnlabeledConnCubic8).card = 5 ∧
     (Finset.univ.filter fun q : UnlabeledGraph 8 => UnlabeledConnCubic8 q ∧ UnlabeledIsType2 q) =
       {Quotient.mk (graphIsoSetoid 8) ⟨MobiusLadder 4⟩} ∧
     IsConformable (MobiusLadder 4) ∧ FracTotalEq (MobiusLadder 4) 4) ∧
    ((ChiEdgeEq PetersenGraph 4 ∧ ChiTotalEq PetersenGraph 4) ∧
     (ChiEdgeEq BridgedCubic10 4 ∧ ChiTotalEq BridgedCubic10 4) ∧
     (ChiEdgeEq TietzeGraph 4 ∧ ChiTotalEq TietzeGraph 4) ∧
     ChiTotalEq (PrismGraph 5) 5) := by
  have h2 := census_n2
  have h3 := census_n3
  have h4 := census_n4
  have h5 := census_n5
  have h6 := census_n6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, cubic_eight_five_classes, ?_⟩
  · rw [h2.1, h3.1, h4.1, h5.1, h6.1]
  · rw [h2.2.1, h3.2.1, h4.2.1, h5.2.1, h6.2.1]
  · rw [h2.2.2.1, h3.2.2.1, h4.2.2.1, h5.2.2.1, h6.2.2.1]
  · rw [h2.2.2.2.1, h3.2.2.2.1, h4.2.2.2.1, h5.2.2.2.1, h6.2.2.2.1]
  · exact ⟨⟨t2_K2_props.2.1, t2_K2_props.2.2.2.2.1, t2_K2_props.2.2.2.2.2⟩,
           ⟨t2_K4_props.2.1, t2_K4_props.2.2.2.2.1, t2_K4_props.2.2.2.2.2⟩,
           ⟨t2_C5_props.2.1, t2_C5_props.2.2.2.2.1, t2_C5_props.2.2.2.2.2⟩,
           ⟨t2_K33_props.2.1, t2_K33_props.2.2.2.2.1, t2_K33_props.2.2.2.2.2⟩,
           ⟨t2_K6MinusE_props.1, t2_K6MinusE_props.2.2.2.1, t2_K6MinusE_props.2.2.2.2⟩,
           ⟨t2_K6_props.2.1, t2_K6_props.2.2.2.2.1, t2_K6_props.2.2.2.2.2⟩⟩
  · exact ⟨⟨t2_C4_props.2.1, t2_C4_props.2.2.2.2.1, t2_C4_props.2.2.2.2.2⟩,
           ⟨t2_K33MinusE_props.1, t2_K33MinusE_props.2.2.2.1, t2_K33MinusE_props.2.2.2.2⟩,
           ⟨t2_K6MinusK13K2_props.1, t2_K6MinusK13K2_props.2.2.2.1, t2_K6MinusK13K2_props.2.2.2.2⟩⟩
  · exact ⟨⟨petersen_chiEdge_chiTotal.2.1, petersen_chiEdge_chiTotal.2.2⟩,
           ⟨bridgedCubic10_chiEdge_chiTotal.2.2.2.1, bridgedCubic10_chiEdge_chiTotal.2.2.2.2⟩,
           ⟨tietze_chiEdge_chiTotal.2.1, tietze_chiEdge_chiTotal.2.2⟩,
           ((paper_prism (n := 5) (by omega)).2.2.1 rfl).2.1⟩

/-- **Complete statement of Proposition `prop:census`:**
Extends `paper_census` with:
- the explicit classification conjuncts from `census_n2`–`census_n6` establishing that every
  connected graph on `2 ≤ n ≤ 6` vertices is Type 1 or isomorphic to one of the 9 named
  `T2_*` graphs;
- explicit maximum degree `Δ` and strict fractional excess `(Δ : ℚ) + 1 < χ_f''` for all 9
  connected Type-2 graphs;
- the 3-regularity of `PetersenGraph` and `TietzeGraph` and the connectedness, 3-regularity,
  and bridge existence of `BridgedCubic10`. -/
theorem paper_census_full :
    (Fintype.card (UnlabeledGraph 2) + Fintype.card (UnlabeledGraph 3) +
      Fintype.card (UnlabeledGraph 4) + Fintype.card (UnlabeledGraph 5) +
      Fintype.card (UnlabeledGraph 6) = 207) ∧
    (letI := Classical.decPred (@UnlabeledConnected 2)
     letI := Classical.decPred (@UnlabeledConnected 3)
     letI := Classical.decPred (@UnlabeledConnected 4)
     letI := Classical.decPred (@UnlabeledConnected 5)
     letI := Classical.decPred (@UnlabeledConnected 6)
     (Finset.univ.filter fun q : UnlabeledGraph 2 => UnlabeledConnected q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 3 => UnlabeledConnected q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 4 => UnlabeledConnected q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 5 => UnlabeledConnected q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 6 => UnlabeledConnected q).card = 142) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 2 => UnlabeledConnected q ∧ UnlabeledIsType1 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 3 => UnlabeledConnected q ∧ UnlabeledIsType1 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 4 => UnlabeledConnected q ∧ UnlabeledIsType1 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 5 => UnlabeledConnected q ∧ UnlabeledIsType1 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 6 => UnlabeledConnected q ∧ UnlabeledIsType1 q)
     (Finset.univ.filter fun q : UnlabeledGraph 2 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 3 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 4 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 5 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 6 => UnlabeledConnected q ∧ UnlabeledIsType1 q).card = 133) ∧
    (letI := Classical.decPred (fun q : UnlabeledGraph 2 => UnlabeledConnected q ∧ UnlabeledIsType2 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 3 => UnlabeledConnected q ∧ UnlabeledIsType2 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 4 => UnlabeledConnected q ∧ UnlabeledIsType2 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 5 => UnlabeledConnected q ∧ UnlabeledIsType2 q)
     letI := Classical.decPred (fun q : UnlabeledGraph 6 => UnlabeledConnected q ∧ UnlabeledIsType2 q)
     (Finset.univ.filter fun q : UnlabeledGraph 2 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 3 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 4 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 5 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card +
     (Finset.univ.filter fun q : UnlabeledGraph 6 => UnlabeledConnected q ∧ UnlabeledIsType2 q).card = 9) ∧
    ((∀ (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj], G.Connected → IsType1 G ∨ Nonempty (G ≃g T2_K2)) ∧
     (∀ (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj], G.Connected → IsType1 G) ∧
     (∀ (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj], G.Connected →
       IsType1 G ∨ Nonempty (G ≃g T2_C4) ∨ Nonempty (G ≃g T2_K4)) ∧
     (∀ (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj], G.Connected →
       IsType1 G ∨ Nonempty (G ≃g T2_C5)) ∧
     (∀ (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj], G.Connected →
       IsType1 G ∨ Nonempty (G ≃g T2_K33MinusE) ∨ Nonempty (G ≃g T2_K33) ∨
       Nonempty (G ≃g T2_K6MinusK13K2) ∨ Nonempty (G ≃g T2_K6MinusE) ∨ Nonempty (G ≃g T2_K6))) ∧
    ((T2_K2.maxDegree = 1 ∧ (T2_K2.maxDegree : ℚ) + 1 < 3 ∧
        FracTotalEq T2_K2 3 ∧ ZeroRoundingGap T2_K2 ∧ ¬ IsConformable T2_K2) ∧
     (T2_K4.maxDegree = 3 ∧ (T2_K4.maxDegree : ℚ) + 1 < 5 ∧
        FracTotalEq T2_K4 5 ∧ ZeroRoundingGap T2_K4 ∧ ¬ IsConformable T2_K4) ∧
     (T2_C5.maxDegree = 2 ∧ (T2_C5.maxDegree : ℚ) + 1 < (10 / 3 : ℚ) ∧
        FracTotalEq T2_C5 (10 / 3) ∧ ZeroRoundingGap T2_C5 ∧ ¬ IsConformable T2_C5) ∧
     (T2_K33.maxDegree = 3 ∧ (T2_K33.maxDegree : ℚ) + 1 < 5 ∧
        FracTotalEq T2_K33 5 ∧ ZeroRoundingGap T2_K33 ∧ ¬ IsConformable T2_K33) ∧
     (T2_K6MinusE.maxDegree = 5 ∧ (T2_K6MinusE.maxDegree : ℚ) + 1 < (19 / 3 : ℚ) ∧
        FracTotalEq T2_K6MinusE (19 / 3) ∧ ZeroRoundingGap T2_K6MinusE ∧ ¬ IsConformable T2_K6MinusE) ∧
     (T2_K6.maxDegree = 5 ∧ (T2_K6.maxDegree : ℚ) + 1 < 7 ∧
        FracTotalEq T2_K6 7 ∧ ZeroRoundingGap T2_K6 ∧ ¬ IsConformable T2_K6)) ∧
    ((T2_C4.maxDegree = 2 ∧ (T2_C4.maxDegree : ℚ) + 1 < 4 ∧
        FracTotalEq T2_C4 4 ∧ ZeroRoundingGap T2_C4 ∧ IsConformable T2_C4) ∧
     (T2_K33MinusE.maxDegree = 3 ∧ (T2_K33MinusE.maxDegree : ℚ) + 1 < (13 / 3 : ℚ) ∧
        FracTotalEq T2_K33MinusE (13 / 3) ∧ ZeroRoundingGap T2_K33MinusE ∧ IsConformable T2_K33MinusE) ∧
     (T2_K6MinusK13K2.maxDegree = 4 ∧ (T2_K6MinusK13K2.maxDegree : ℚ) + 1 < (16 / 3 : ℚ) ∧
        FracTotalEq T2_K6MinusK13K2 (16 / 3) ∧ ZeroRoundingGap T2_K6MinusK13K2 ∧ IsConformable T2_K6MinusK13K2)) ∧
    (letI := Classical.decPred UnlabeledConnCubic8
     letI := Classical.decPred (fun q : UnlabeledGraph 8 => UnlabeledConnCubic8 q ∧ UnlabeledIsType2 q)
     (Finset.univ.filter UnlabeledConnCubic8).card = 5 ∧
     (Finset.univ.filter fun q : UnlabeledGraph 8 => UnlabeledConnCubic8 q ∧ UnlabeledIsType2 q) =
       {Quotient.mk (graphIsoSetoid 8) ⟨MobiusLadder 4⟩} ∧
     IsConformable (MobiusLadder 4) ∧ FracTotalEq (MobiusLadder 4) 4) ∧
    ((PetersenGraph.IsRegularOfDegree 3 ∧ ChiEdgeEq PetersenGraph 4 ∧ ChiTotalEq PetersenGraph 4) ∧
     (BridgedCubic10.Connected ∧ BridgedCubic10.IsRegularOfDegree 3 ∧
      (∃ e : BridgedCubic10.edgeSet, ¬ (deleteEdges BridgedCubic10 {e}).Connected) ∧
      ChiEdgeEq BridgedCubic10 4 ∧ ChiTotalEq BridgedCubic10 4) ∧
     (TietzeGraph.IsRegularOfDegree 3 ∧ ChiEdgeEq TietzeGraph 4 ∧ ChiTotalEq TietzeGraph 4) ∧
     ChiTotalEq (PrismGraph 5) 5) := by
  have hbase := paper_census
  have hd_K2 : T2_K2.maxDegree = 1 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 2 1 1 = true)
  have hd_C4 : T2_C4.maxDegree = 2 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 4 30 2 = true)
  have hd_K4 : T2_K4.maxDegree = 3 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 4 63 3 = true)
  have hd_C5 : T2_C5.maxDegree = 2 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 5 236 2 = true)
  have hd_K33m : T2_K33MinusE.maxDegree = 3 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 6 3576 3 = true)
  have hd_K33 : T2_K33.maxDegree = 3 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 6 7672 3 = true)
  have hd_K6m : T2_K6MinusK13K2.maxDegree = 4 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 6 4094 4 = true)
  have hd_K6e : T2_K6MinusE.maxDegree = 5 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 6 16383 5 = true)
  have hd_K6 : T2_K6.maxDegree = 5 := maxDegree_eq_of_checkMaxDeg (rfl : checkMaxDeg 6 32767 5 = true)
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1,
    ⟨census_n2.2.2.2.2, census_n3.2.2.2.2, census_n4.2.2.2.2, census_n5.2.2.2.2, census_n6.2.2.2.2⟩,
    ?_, ?_, cubic_eight_five_classes,
    ⟨petersen_chiEdge_chiTotal, bridgedCubic10_chiEdge_chiTotal, tietze_chiEdge_chiTotal,
     ((paper_prism (n := 5) (by omega)).2.2.1 rfl).2.1⟩⟩
  · exact ⟨⟨hd_K2, by rw [hd_K2]; norm_num, hbase.2.2.2.2.1.1⟩,
           ⟨hd_K4, by rw [hd_K4]; norm_num, hbase.2.2.2.2.1.2.1⟩,
           ⟨hd_C5, by rw [hd_C5]; norm_num, hbase.2.2.2.2.1.2.2.1⟩,
           ⟨hd_K33, by rw [hd_K33]; norm_num, hbase.2.2.2.2.1.2.2.2.1⟩,
           ⟨hd_K6e, by rw [hd_K6e]; norm_num, hbase.2.2.2.2.1.2.2.2.2.1⟩,
           ⟨hd_K6, by rw [hd_K6]; norm_num, hbase.2.2.2.2.1.2.2.2.2.2⟩⟩
  · exact ⟨⟨hd_C4, by rw [hd_C4]; norm_num, hbase.2.2.2.2.2.1.1⟩,
           ⟨hd_K33m, by rw [hd_K33m]; norm_num, hbase.2.2.2.2.2.1.2.1⟩,
           ⟨hd_K6m, by rw [hd_K6m]; norm_num, hbase.2.2.2.2.2.1.2.2⟩⟩

end VizingTotal
