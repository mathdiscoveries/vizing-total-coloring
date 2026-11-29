/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

@[expose] public section

namespace VizingTotal

open Finset

section CoreDefsBase
variable {V : Type*}

abbrev TotalElem (G : SimpleGraph V) : Type _ := V ⊕ G.edgeSet

def totalAdj (G : SimpleGraph V) (x y : TotalElem G) : Prop :=
  Sum.casesOn x
    (fun u => Sum.casesOn y (fun v => G.Adj u v) (fun e => u ∈ e.1))
    (fun e₁ => Sum.casesOn y (fun u => u ∈ e₁.1) (fun e₂ => e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1))

theorem totalAdj_symm (G : SimpleGraph V) : Std.Symm (totalAdj G) := by sorry

theorem totalAdj_loopless (G : SimpleGraph V) : Std.Irrefl (totalAdj G) := by sorry

def TotalGraph (G : SimpleGraph V) : SimpleGraph (TotalElem G) where
  Adj := totalAdj G
  symm := totalAdj_symm G
  loopless := totalAdj_loopless G

instance instDecidableRelTotalGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (TotalGraph G).Adj :=
  fun x y =>
    Sum.casesOn x
      (fun u => Sum.casesOn y
        (fun v => inferInstanceAs (Decidable (G.Adj u v)))
        (fun e => inferInstanceAs (Decidable (u ∈ e.1))))
      (fun e₁ => Sum.casesOn y
        (fun u => inferInstanceAs (Decidable (u ∈ e₁.1)))
        (fun e₂ => inferInstanceAs (Decidable (e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1))))

end CoreDefsBase

section CoreDefsGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def IsTotalIndep (I : Finset (TotalElem G)) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ (TotalGraph G).Adj x y

instance instDecidablePredIsTotalIndep : DecidablePred (IsTotalIndep G) :=
  fun I => inferInstanceAs (Decidable (∀ x ∈ I, ∀ y ∈ I, ¬ (TotalGraph G).Adj x y))

def indepVerts (I : Finset (TotalElem G)) : Finset V :=
  Finset.univ.filter (fun v : V => Sum.inl v ∈ I)

def indepEdges (I : Finset (TotalElem G)) : Finset G.edgeSet :=
  Finset.univ.filter (fun e : G.edgeSet => Sum.inr e ∈ I)

def alphaTotal : ℕ :=
  (Finset.univ.filter (IsTotalIndep G)).sup Finset.card

def IsTotalClique (Q : Finset (TotalElem G)) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (TotalGraph G).Adj x y

instance instDecidablePredIsTotalClique : DecidablePred (IsTotalClique G) :=
  fun Q => inferInstanceAs (Decidable (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (TotalGraph G).Adj x y))

def omegaTotal : ℕ :=
  (Finset.univ.filter (IsTotalClique G)).sup Finset.card

def IsProperTotalColoring (k : ℕ) (f : TotalElem G → Fin k) : Prop :=
  ∀ x y : TotalElem G, (TotalGraph G).Adj x y → f x ≠ f y

def HasProperTotalColoring (k : ℕ) : Prop :=
  ∃ f : TotalElem G → Fin k, IsProperTotalColoring G k f

def colorClass {k : ℕ} (f : TotalElem G → Fin k) (c : Fin k) : Finset (TotalElem G) :=
  Finset.univ.filter (fun x => f x = c)

def IsType1 : Prop :=
  HasProperTotalColoring G (G.maxDegree + 1)

def IsType2 : Prop :=
  ¬ HasProperTotalColoring G (G.maxDegree + 1) ∧ HasProperTotalColoring G (G.maxDegree + 2)

def deficiency : ℕ :=
  ∑ v : V, (G.maxDegree - G.degree v)

def IsStarSaturated (I : Finset (TotalElem G)) : Prop :=
  IsTotalIndep G I ∧ (indepVerts G I).card + 2 * (indepEdges G I).card = Fintype.card V

/-- Chetwynd–Hilton conformability: existence of a proper $(\Delta+1)$-vertex coloring with at most
$\mathrm{def}(G)$ color classes whose cardinality has parity distinct from $|V| \bmod 2$. -/

def IsConformable : Prop :=
  ∃ c : V → Fin (G.maxDegree + 1),
    (∀ u v : V, G.Adj u v → c u ≠ c v) ∧
    (Finset.univ.filter (fun col : Fin (G.maxDegree + 1) =>
      (Finset.univ.filter (fun v : V => c v = col)).card % 2 ≠ Fintype.card V % 2)).card ≤
      deficiency G

structure FractionalTotalColoring where
  w : Finset (TotalElem G) → ℚ
  nonneg : ∀ I, 0 ≤ w I
  support_indep : ∀ I, w I ≠ 0 → IsTotalIndep G I
  cover : ∀ x : TotalElem G, 1 ≤ ∑ I : Finset (TotalElem G), if x ∈ I then w I else 0

def FractionalTotalColoring.totalWeight (P : FractionalTotalColoring G) : ℚ :=
  ∑ I : Finset (TotalElem G), P.w I

def FracTotalEq (q : ℚ) : Prop :=
  (∃ P : FractionalTotalColoring G, P.totalWeight = q) ∧
  ∀ P : FractionalTotalColoring G, q ≤ P.totalWeight

end CoreDefsGraph

section FamiliesBase

def IsBipartiteParts {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) : Prop :=
  ∀ u v : Fin n ⊕ Fin n, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)

/-- Theorem 1.2(a): Every total matching of an $(n-k)$-regular bipartite graph on `Fin n ⊕ Fin n`
satisfies $|I| \le n + k$. -/

theorem CompleteBipartite_symm (n : ℕ) :
    Symmetric (fun u v : Fin n ⊕ Fin n => (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) := by sorry

theorem CompleteBipartite_loopless (n : ℕ) :
    Std.Irrefl (fun u v : Fin n ⊕ Fin n => (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) := by sorry

def CompleteBipartite (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨CompleteBipartite_symm n⟩
  loopless := CompleteBipartite_loopless n

instance instDecidableRelCompleteBipartite (n : ℕ) : DecidableRel (CompleteBipartite n).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))


theorem CrownGraph_symm (n : ℕ) :
    Std.Symm (fun u v : Fin n ⊕ Fin n =>
      Sum.casesOn u (fun i => Sum.casesOn v (fun _ => False) (fun j => i ≠ j))
        (fun j => Sum.casesOn v (fun i => i ≠ j) (fun _ => False))) := by sorry

theorem CrownGraph_loopless (n : ℕ) :
    Std.Irrefl (fun u v : Fin n ⊕ Fin n =>
      Sum.casesOn u (fun i => Sum.casesOn v (fun _ => False) (fun j => i ≠ j))
        (fun j => Sum.casesOn v (fun i => i ≠ j) (fun _ => False))) := by sorry

def CrownGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v :=
    Sum.casesOn u
      (fun i => Sum.casesOn v (fun _ => False) (fun j => i ≠ j))
      (fun j => Sum.casesOn v (fun i => i ≠ j) (fun _ => False))
  symm := CrownGraph_symm n
  loopless := CrownGraph_loopless n

instance instDecidableRelCrownGraph (n : ℕ) : DecidableRel (CrownGraph n).Adj :=
  fun u v =>
    Sum.casesOn u
      (fun i => Sum.casesOn v (fun _ => inferInstanceAs (Decidable False)) (fun j => inferInstanceAs (Decidable (i ≠ j))))
      (fun j => Sum.casesOn v (fun i => inferInstanceAs (Decidable (i ≠ j))) (fun _ => inferInstanceAs (Decidable False)))

theorem PrismGraph_symm (n : ℕ) :
    Symmetric (fun x y : Fin (2 * n) => x ≠ y ∧
      ((x.val < n ∧ y.val < n ∧ ((x.val + 1) % n = y.val ∨ (y.val + 1) % n = x.val)) ∨
       (n ≤ x.val ∧ n ≤ y.val ∧ ((x.val - n + 1) % n = y.val - n ∨ (y.val - n + 1) % n = x.val - n)) ∨
       (x.val < n ∧ y.val = x.val + n) ∨
       (y.val < n ∧ x.val = y.val + n))) := by sorry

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

def ChiTotalEq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Prop :=
  HasProperTotalColoring G k ∧ ∀ m : ℕ, m < k → ¬ HasProperTotalColoring G m

def ZeroRoundingGap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (q : ℚ) (k : ℕ), FracTotalEq G q ∧ ChiTotalEq G k ∧ ⌈q⌉ = (k : ℤ)

theorem MobiusLadder_symm (k : ℕ) :
    Symmetric (fun x y : Fin (2 * k) => x ≠ y ∧
      ((x.val + 1) % (2 * k) = y.val ∨ (y.val + 1) % (2 * k) = x.val ∨
       (x.val + k) % (2 * k) = y.val)) := by sorry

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

inductive RungState : Type
  | s00 | s01 | s02 | s10 | s12 | s20 | s21 | s22
  deriving DecidableEq, Repr

def RungState.top (s : RungState) : Nat :=
  RungState.casesOn s 0 0 0 1 1 2 2 2

def RungState.bot (s : RungState) : Nat :=
  RungState.casesOn s 0 1 2 0 2 0 1 2

def RungState.phi (s : RungState) : ℤ :=
  RungState.casesOn s 0 1 0 1 2 0 2 2

def allRungStates : List RungState :=
  [.s00, .s01, .s02, .s10, .s12, .s20, .s21, .s22]

structure RungTransition where
  src : RungState
  dst : RungState
  eu : Bool
  ev : Bool
  uin : Bool
  vin : Bool
  spin : Bool
  deriving DecidableEq, Repr

def RungTransition.isLegal (t : RungTransition) : Bool :=
  (!t.eu || t.src.top == 0) &&
  (!t.ev || t.src.bot == 0) &&
  !(t.uin && t.vin) &&
  (!t.spin || (!t.eu && !t.ev && !t.uin && !t.vin)) &&
  (!t.uin || (!t.eu && t.src.top != 1)) &&
  (!t.vin || (!t.ev && t.src.bot != 1)) &&
  (t.dst.top == if t.uin then 1 else if t.eu || t.spin then 2 else 0) &&
  (t.dst.bot == if t.vin then 1 else if t.ev || t.spin then 2 else 0)

def RungTransition.delta (t : RungTransition) : ℕ :=
  (if t.eu then 1 else 0) + (if t.ev then 1 else 0) +
  (if t.uin then 1 else 0) + (if t.vin then 1 else 0) + (if t.spin then 1 else 0)

def RungTransition.reducedWeight (t : RungTransition) : ℤ :=
  3 * (t.delta : ℤ) - 4 + t.src.phi - t.dst.phi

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

def mobiusChiF (k : ℕ) : ℚ :=
  if k = 2 ∨ k = 3 then 5
  else if k = 5 then 25 / 6
  else if k = 6 then 30 / 7
  else if k = 9 then 45 / 11
  else 4


end FamiliesBase

section PeelDefs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure IndependentSeedPeelCertificate (A : Finset V) (q : ℕ) where
  seed_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v
  order : List V
  nodup : order.Nodup
  covers_compl : ∀ v : V, v ∈ order ↔ v ∉ A
  peel_bound : ∀ i : Fin order.length,
    (Finset.univ.filter (fun j : Fin order.length =>
      i.val < j.val ∧ G.Adj (order.get i) (order.get j))).card <
      q - G.degree (order.get i)

/-- Strict $f$-degeneracy of the induced subgraph $G[U]$: every nonempty subset $F \subseteq U$
contains a vertex $v \in F$ with $d_{G[F]}(v) < f(v)$. -/

def IsStrictFDegenerate (U : Finset V) (f : V → ℕ) : Prop :=
  ∀ F : Finset V, F ⊆ U → F.Nonempty → ∃ v ∈ F, (F.filter (G.Adj v)).card < f v

def maxDegVerts : Finset V :=
  Finset.univ.filter (fun v => G.degree v = G.maxDegree)

def CoreIsBipartite : Prop :=
  ∃ c : V → Fin 2, ∀ u ∈ maxDegVerts G, ∀ v ∈ maxDegVerts G, G.Adj u v → c u ≠ c v


end PeelDefs

section OddCycleDefs

def OddCycle (m : ℕ) : SimpleGraph (Fin (2 * m + 1)) where
  Adj u v := u ≠ v ∧ ((u.val + 1) % (2 * m + 1) = v.val ∨ (v.val + 1) % (2 * m + 1) = u.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelOddCycle (m : ℕ) : DecidableRel (OddCycle m).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u.val + 1) % (2 * m + 1) = v.val ∨ (v.val + 1) % (2 * m + 1) = u.val)))

end OddCycleDefs

section AuxFanDefs
variable {V : Type*} [Fintype V] [DecidableEq V]

structure IsAuxiliaryClassMember (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (v₀ : V) (J : Finset H.edgeSet) : Prop where
  maxDegree_bound : H.maxDegree ≤ D
  card_distinguished : J.card = D
  center_degree_lower : 2 ≤ H.degree v₀
  center_degree_upper : H.degree v₀ ≤ D
  star_subset : ∀ e : H.edgeSet, v₀ ∈ e.1 → e ∈ J
  exact_coverage : ∀ v : V, v ≠ v₀ → ∃! e : H.edgeSet, e ∈ J ∧ v ∈ e.1

def auxMatching (H : SimpleGraph V) [DecidableRel H.Adj] (v₀ : V) (J : Finset H.edgeSet) :
    Finset H.edgeSet :=
  J.filter (fun e => v₀ ∉ e.1)

def IsProperEdgeColoring (H : SimpleGraph V) (k : ℕ) (c : H.edgeSet → Fin k) : Prop :=
  ∀ e₁ e₂ : H.edgeSet, e₁ ≠ e₂ → (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) → c e₁ ≠ c e₂

def IsRainbowOn (H : SimpleGraph V) (k : ℕ) (J : Finset H.edgeSet) (c : H.edgeSet → Fin k) : Prop :=
  ∀ e₁ ∈ J, ∀ e₂ ∈ J, c e₁ = c e₂ → e₁ = e₂

/-- **Proposition 2.1(1)**: When $p = |M| = 0$ ($d_H(v_0) = D$), EVERY proper $k$-edge coloring
of `H` is automatically rainbow on `J` (since every edge of `J` contains `v₀`). -/

def IsKempeClosed (H : SimpleGraph V) (k : ℕ) (c : H.edgeSet → Fin k)
    (a b : Fin k) (S : Finset H.edgeSet) : Prop :=
  (∀ e ∈ S, c e = a ∨ c e = b) ∧
  ∀ e₁ ∈ S, ∀ e₂ : H.edgeSet, e₁ ≠ e₂ → (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) →
    (c e₂ = a ∨ c e₂ = b) → e₂ ∈ S

def kempeFlip {H : SimpleGraph V} {k : ℕ} [DecidableEq H.edgeSet]
    (c : H.edgeSet → Fin k) (a b : Fin k) (S : Finset H.edgeSet) (e : H.edgeSet) : Fin k :=
  if e ∈ S then (if c e = a then b else a) else c e

def IsProperPartialEdgeColoring (H : SimpleGraph V) (k : ℕ) (φ : H.edgeSet → Option (Fin k)) : Prop :=
  ∀ e₁ e₂ : H.edgeSet, e₁ ≠ e₂ → (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) →
    ∀ c : Fin k, φ e₁ = some c → φ e₂ ≠ some c

def coloredEdges (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ)
    (φ : H.edgeSet → Option (Fin k)) : Finset H.edgeSet :=
  Finset.univ.filter (fun e => (φ e).isSome)

def colorMissingAt (H : SimpleGraph V) (k : ℕ) (φ : H.edgeSet → Option (Fin k))
    (v : V) (c : Fin k) : Prop :=
  ∀ e : H.edgeSet, v ∈ e.1 → φ e ≠ some c

def IsEdgeMatching (H : SimpleGraph V) (M : Finset H.edgeSet) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁.1 → v ∉ e₂.1

def deleteEdges (H : SimpleGraph V) (M : Finset H.edgeSet) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ ∀ e ∈ M, e.1 ≠ s(u, v)
  symm := ⟨fun _ _ ⟨h, hm⟩ => ⟨h.symm, fun e he hEq => hm e he (hEq.trans Sym2.eq_swap)⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => H.loopless.irrefl u h⟩

instance instDecidableRelDeleteEdges (H : SimpleGraph V) [DecidableRel H.Adj]
    (M : Finset H.edgeSet) : DecidableRel (deleteEdges H M).Adj :=
  fun u v => inferInstanceAs (Decidable (H.Adj u v ∧ ∀ e ∈ M, e.1 ≠ s(u, v)))

def IsMaximalMatchingAvoiding (H : SimpleGraph V) (B : Finset V) (Forb : Finset H.edgeSet)
    (M' : Finset H.edgeSet) : Prop :=
  IsEdgeMatching H M' ∧
  (∀ e ∈ M', ∀ v : V, v ∈ e.1 → v ∉ B) ∧
  (∀ e ∈ M', e ∉ Forb) ∧
  (∀ u v : V, (huv : H.Adj u v) → u ∉ B → v ∉ B → (⟨s(u, v), huv⟩ : H.edgeSet) ∉ Forb →
    (∃ e ∈ M', u ∈ e.1) ∨ (∃ e ∈ M', v ∈ e.1))

end AuxFanDefs

section AuxWitnessDefs

theorem auxCexGraph_symm :
    Symmetric (fun u v : Fin 5 =>
      (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
      (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
      (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
      ((u.val = 1 ∨ u.val = 2) ∧ (v.val = 3 ∨ v.val = 4)) ∨
      ((v.val = 1 ∨ v.val = 2) ∧ (u.val = 3 ∨ u.val = 4))) := by sorry

theorem auxCexGraph_loopless :
    Std.Irrefl (fun u v : Fin 5 =>
      (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
      (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
      (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
      ((u.val = 1 ∨ u.val = 2) ∧ (v.val = 3 ∨ v.val = 4)) ∨
      ((v.val = 1 ∨ v.val = 2) ∧ (u.val = 3 ∨ u.val = 4))) := by sorry

def auxCexGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
    (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
    ((u.val = 1 ∨ u.val = 2) ∧ (v.val = 3 ∨ v.val = 4)) ∨
    ((v.val = 1 ∨ v.val = 2) ∧ (u.val = 3 ∨ u.val = 4))
  symm := ⟨auxCexGraph_symm⟩
  loopless := auxCexGraph_loopless

instance instDecidableRelAuxCexGraph : DecidableRel auxCexGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
    (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
    ((u.val = 1 ∨ u.val = 2) ∧ (v.val = 3 ∨ v.val = 4)) ∨
    ((v.val = 1 ∨ v.val = 2) ∧ (u.val = 3 ∨ u.val = 4))))

theorem cexE01_mem : s((0 : Fin 5), (1 : Fin 5)) ∈ auxCexGraph.edgeSet := by sorry

theorem cexE02_mem : s((0 : Fin 5), (2 : Fin 5)) ∈ auxCexGraph.edgeSet := by sorry

theorem cexE34_mem : s((3 : Fin 5), (4 : Fin 5)) ∈ auxCexGraph.edgeSet := by sorry

theorem cexE13_mem : s((1 : Fin 5), (3 : Fin 5)) ∈ auxCexGraph.edgeSet := by sorry

theorem cexE14_mem : s((1 : Fin 5), (4 : Fin 5)) ∈ auxCexGraph.edgeSet := by sorry

theorem cexE23_mem : s((2 : Fin 5), (3 : Fin 5)) ∈ auxCexGraph.edgeSet := by sorry

def cexE01 : auxCexGraph.edgeSet := ⟨s(0, 1), cexE01_mem⟩

def cexE02 : auxCexGraph.edgeSet := ⟨s(0, 2), cexE02_mem⟩

def cexE34 : auxCexGraph.edgeSet := ⟨s(3, 4), cexE34_mem⟩

def cexE13 : auxCexGraph.edgeSet := ⟨s(1, 3), cexE13_mem⟩

def cexE14 : auxCexGraph.edgeSet := ⟨s(1, 4), cexE14_mem⟩

def cexE23 : auxCexGraph.edgeSet := ⟨s(2, 3), cexE23_mem⟩

def auxCexJ : Finset auxCexGraph.edgeSet := {cexE01, cexE02, cexE34}

def auxCexPsi (e : auxCexGraph.edgeSet) : Fin 4 :=
  if e = cexE01 then 0
  else if e = cexE02 then 1
  else if e = cexE34 then 0
  else if e = cexE13 then 2
  else if e = cexE14 then 3
  else if e = cexE23 then 3
  else 2

theorem PrismL10_symm :
    Symmetric (fun x y : Fin 10 => x ≠ y ∧
      ((x.val < 5 ∧ y.val < 5 ∧ ((x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val)) ∨
       (5 ≤ x.val ∧ 5 ≤ y.val ∧ ((x.val - 5 + 1) % 5 = y.val - 5 ∨ (y.val - 5 + 1) % 5 = x.val - 5)) ∨
       (x.val < 5 ∧ y.val = x.val + 5) ∨
       (y.val < 5 ∧ x.val = y.val + 5))) := by sorry

def PrismL10 : SimpleGraph (Fin 10) where
  Adj x y := x ≠ y ∧
    ((x.val < 5 ∧ y.val < 5 ∧ ((x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val)) ∨
     (5 ≤ x.val ∧ 5 ≤ y.val ∧ ((x.val - 5 + 1) % 5 = y.val - 5 ∨ (y.val - 5 + 1) % 5 = x.val - 5)) ∨
     (x.val < 5 ∧ y.val = x.val + 5) ∨
     (y.val < 5 ∧ x.val = y.val + 5))
  symm := ⟨PrismL10_symm⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance instDecidableRelPrismL10 : DecidableRel PrismL10.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧
    ((x.val < 5 ∧ y.val < 5 ∧ ((x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val)) ∨
     (5 ≤ x.val ∧ 5 ≤ y.val ∧ ((x.val - 5 + 1) % 5 = y.val - 5 ∨ (y.val - 5 + 1) % 5 = x.val - 5)) ∨
     (x.val < 5 ∧ y.val = x.val + 5) ∨
     (y.val < 5 ∧ x.val = y.val + 5))))

def CompC7 : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ¬ (OddCycle 3).Adj u v
  symm := ⟨fun u v ⟨hne, h⟩ => ⟨hne.symm, fun h' => h (((OddCycle 3).adj_comm v u).mp h')⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance instDecidableRelCompC7 : DecidableRel CompC7.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ (OddCycle 3).Adj u v))

/-- **Theorem 3.1(b) Analytic Proof for $\overline{C_7}$**: $\alpha(T(\overline{C_7})) \le 4$,
hence $\chi_f''(\overline{C_7}) \ge \frac{21}{4} > 5 = r + 1$ (no LP gap at $n = 7$!). -/

theorem CompC3uC4_symm :
    Symmetric (fun u v : Fin 7 =>
      (u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val) ∨
      (u.val = 3 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 3) ∨
      (u.val = 4 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 4)) := by sorry

theorem CompC3uC4_loopless :
    Std.Irrefl (fun u v : Fin 7 =>
      (u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val) ∨
      (u.val = 3 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 3) ∨
      (u.val = 4 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 4)) := by sorry

def CompC3uC4 : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val) ∨
    (u.val = 3 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 3) ∨
    (u.val = 4 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 4)
  symm := ⟨CompC3uC4_symm⟩
  loopless := CompC3uC4_loopless

instance instDecidableRelCompC3uC4 : DecidableRel CompC3uC4.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val) ∨
    (u.val = 3 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 3) ∨
    (u.val = 4 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 4)))

/-- **Theorem 3.1(b) XOR Latin-Square Witness for $\overline{C_3 \sqcup C_4}$**:
4-regular on 7 vertices and **Type 1** ($\chi_f'' = \chi'' = 5$, zero LP gap!). -/

theorem C3uC4_symm :
    Symmetric (fun u v : Fin 7 =>
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
      (u.val = 3 ∧ (v.val = 4 ∨ v.val = 6)) ∨
      (u.val = 4 ∧ (v.val = 3 ∨ v.val = 5)) ∨
      (u.val = 5 ∧ (v.val = 4 ∨ v.val = 6)) ∨
      (u.val = 6 ∧ (v.val = 5 ∨ v.val = 3))) := by sorry

theorem C3uC4_loopless :
    Std.Irrefl (fun u v : Fin 7 =>
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
      (u.val = 3 ∧ (v.val = 4 ∨ v.val = 6)) ∨
      (u.val = 4 ∧ (v.val = 3 ∨ v.val = 5)) ∨
      (u.val = 5 ∧ (v.val = 4 ∨ v.val = 6)) ∨
      (u.val = 6 ∧ (v.val = 5 ∨ v.val = 3))) := by sorry

def C3uC4 : SimpleGraph (Fin 7) where
  Adj u v :=
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (u.val = 3 ∧ (v.val = 4 ∨ v.val = 6)) ∨
    (u.val = 4 ∧ (v.val = 3 ∨ v.val = 5)) ∨
    (u.val = 5 ∧ (v.val = 4 ∨ v.val = 6)) ∨
    (u.val = 6 ∧ (v.val = 5 ∨ v.val = 3))
  symm := ⟨C3uC4_symm⟩
  loopless := C3uC4_loopless

instance instDecidableRelC3uC4 : DecidableRel C3uC4.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (u.val = 3 ∧ (v.val = 4 ∨ v.val = 6)) ∨
    (u.val = 4 ∧ (v.val = 3 ∨ v.val = 5)) ∨
    (u.val = 5 ∧ (v.val = 4 ∨ v.val = 6)) ∨
    (u.val = 6 ∧ (v.val = 5 ∨ v.val = 3))))


end AuxWitnessDefs

section SeparatingDefs

theorem KBi_symm (a b : ℕ) :
    Symmetric (fun u v : Fin a ⊕ Fin b => (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) := by sorry

theorem KBi_loopless (a b : ℕ) :
    Std.Irrefl (fun u v : Fin a ⊕ Fin b => (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) := by sorry

def KBi (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨KBi_symm a b⟩
  loopless := KBi_loopless a b

instance instDecidableRelKBi (a b : ℕ) : DecidableRel (KBi a b).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))

def kbiEdge {a b : ℕ} (p : Fin a) (t : Fin b) : (KBi a b).edgeSet :=
  ⟨s(Sum.inl p, Sum.inr t), Or.inl ⟨rfl, rfl⟩⟩

def IsProperTotalColoringIn {V C : Type*} (G : SimpleGraph V) (ψ : TotalElem G → C) : Prop :=
  ∀ x y : TotalElem G, (TotalGraph G).Adj x y → ψ x ≠ ψ y

/-- **Theorem 2.3(a)**: Monochromatic $(\Delta-1)$-Side Forcing Lemma on $K_{\Delta-1,\Delta}$
($\Delta \ge 2$) over an arbitrary $(\Delta+1)$-element palette `C`. -/

inductive GDeltaVert (Δ : ℕ) : Type
  | priv (i : Fin (Δ + 1)) (r : Fin (Δ - 1))
  | term (i j : Fin (Δ + 1)) (hne : i ≠ j)
  deriving DecidableEq

theorem gDeltaVertEquiv_left (Δ : ℕ) :
    Function.LeftInverse
      (fun x : (Fin (Δ + 1) × Fin (Δ - 1)) ⊕ {p : Fin (Δ + 1) × Fin (Δ + 1) // p.1 ≠ p.2} =>
        Sum.casesOn x (fun p => GDeltaVert.priv p.1 p.2) (fun s => GDeltaVert.term s.1.1 s.1.2 s.2))
      (fun v : GDeltaVert Δ => GDeltaVert.casesOn v (fun i r => Sum.inl (i, r)) (fun i j hne => Sum.inr ⟨(i, j), hne⟩)) := by sorry

theorem gDeltaVertEquiv_right (Δ : ℕ) :
    Function.RightInverse
      (fun x : (Fin (Δ + 1) × Fin (Δ - 1)) ⊕ {p : Fin (Δ + 1) × Fin (Δ + 1) // p.1 ≠ p.2} =>
        Sum.casesOn x (fun p => GDeltaVert.priv p.1 p.2) (fun s => GDeltaVert.term s.1.1 s.1.2 s.2))
      (fun v : GDeltaVert Δ => GDeltaVert.casesOn v (fun i r => Sum.inl (i, r)) (fun i j hne => Sum.inr ⟨(i, j), hne⟩)) := by sorry

def gDeltaVertEquiv (Δ : ℕ) :
    GDeltaVert Δ ≃ (Fin (Δ + 1) × Fin (Δ - 1)) ⊕ {p : Fin (Δ + 1) × Fin (Δ + 1) // p.1 ≠ p.2} where
  toFun v := GDeltaVert.casesOn v (fun i r => Sum.inl (i, r)) (fun i j hne => Sum.inr ⟨(i, j), hne⟩)
  invFun x := Sum.casesOn x (fun p => .priv p.1 p.2) (fun s => .term s.1.1 s.1.2 s.2)
  left_inv := gDeltaVertEquiv_left Δ
  right_inv := gDeltaVertEquiv_right Δ

instance instFintypeGDeltaVert (Δ : ℕ) : Fintype (GDeltaVert Δ) :=
  Fintype.ofEquiv _ (gDeltaVertEquiv Δ).symm

def gDeltaAdj {Δ : ℕ} (u v : GDeltaVert Δ) : Prop :=
  GDeltaVert.casesOn u
    (fun i _ => GDeltaVert.casesOn v (fun _ _ => False) (fun i' _ _ => i = i'))
    (fun i j _ => GDeltaVert.casesOn v (fun i' _ => i' = i) (fun i' j' _ => i = j' ∧ j = i'))

theorem GDeltaStar_symm (Δ : ℕ) : Symmetric (@gDeltaAdj Δ) := by sorry

theorem GDeltaStar_loopless (Δ : ℕ) : Std.Irrefl (@gDeltaAdj Δ) := by sorry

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

def crossEdge {Δ : ℕ} (i j : Fin (Δ + 1)) (hne : i ≠ j) : (GDeltaStar Δ).edgeSet :=
  ⟨s(.term i j hne, .term j i hne.symm), ⟨rfl, rfl⟩⟩

def IsEquitableTotalColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (f : TotalElem G → Fin k) : Prop :=
  IsProperTotalColoring G k f ∧
    ∀ c₁ c₂ : Fin k, (colorClass G f c₁).card ≤ (colorClass G f c₂).card + 1

/-- **Theorem 2.3(c.2)**: Every proper $(\Delta+1)$-total coloring of $G_\Delta^*$ ($\Delta \ge 3$)
forces a single global color $c^*$ on all private vertices and all cross-edges, with exact class
sizes $2|\phi^{-1}(c^*)| = (\Delta+1)(3\Delta-2)$ and $|\phi^{-1}(\gamma)| = \Delta(\Delta+1)$
($\forall \gamma \ne c^*$), giving spread $\ge 2$. -/

def IsProperListTotalColoring {V C : Type*} (G : SimpleGraph V)
    (L : TotalElem G → Finset C) (f : TotalElem G → C) : Prop :=
  (∀ x, f x ∈ L x) ∧ ∀ x y : TotalElem G, (TotalGraph G).Adj x y → f x ≠ f y

def HasListTotalColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (C : Type) [Fintype C] [DecidableEq C] (L : TotalElem G → Finset C),
    (∀ x, (L x).card = k) → ∃ f : TotalElem G → C, IsProperListTotalColoring G L f

/-- Uniform Erdős–Ko–Rado / Triangle Exclusion Lemma (`m1-report.md` Theorem 2.3(c.3)):
If $S_0, \dots, S_\Delta$ ($\Delta \ge 3$) are pairwise intersecting $2$-element subsets of
$\mathrm{Fin}(\Delta + 2)$ with $i \in S_i$ for every $i \in \mathrm{Fin}(\Delta + 1)$, then
there MUST exist a common element $\omega^* \in \bigcap_{i=0}^\Delta S_i$ (because any
triangle-type pairwise intersecting family has $|\bigcup_i S_i| \le 3 < 4 \le \Delta + 1$). -/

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

inductive HDeltaVert (Δ : ℕ) where
  | priv (b : Fin 2) (r : Fin (Δ - 1)) : HDeltaVert Δ
  | term (b : Fin 2) (j : Fin Δ) : HDeltaVert Δ
  deriving DecidableEq

abbrev hDeltaVertFromSum (Δ : ℕ) (x : (Fin 2 × Fin (Δ - 1)) ⊕ (Fin 2 × Fin Δ)) : HDeltaVert Δ :=
  Sum.casesOn x (fun p => .priv p.1 p.2) (fun p => .term p.1 p.2)

abbrev hDeltaVertToSum (Δ : ℕ) (v : HDeltaVert Δ) : (Fin 2 × Fin (Δ - 1)) ⊕ (Fin 2 × Fin Δ) :=
  HDeltaVert.casesOn v (fun b r => Sum.inl (b, r)) (fun b j => Sum.inr (b, j))

theorem hDeltaVert_left (Δ : ℕ) : Function.LeftInverse (hDeltaVertToSum Δ) (hDeltaVertFromSum Δ) := by sorry

theorem hDeltaVert_right (Δ : ℕ) : Function.RightInverse (hDeltaVertToSum Δ) (hDeltaVertFromSum Δ) := by sorry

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
        (fun b₁ j₁ => HDeltaVert.casesOn v (fun b₂ _ => b₁ = b₂) (fun b₂ j₂ => b₁ ≠ b₂ ∧ j₁ = j₂))) := by sorry

theorem HDeltaStar_loopless (Δ : ℕ) :
    Std.Irrefl (fun u v : HDeltaVert Δ =>
      HDeltaVert.casesOn u
        (fun b₁ _ => HDeltaVert.casesOn v (fun _ _ => False) (fun b₂ _ => b₁ = b₂))
        (fun b₁ j₁ => HDeltaVert.casesOn v (fun b₂ _ => b₁ = b₂) (fun b₂ j₂ => b₁ ≠ b₂ ∧ j₁ = j₂))) := by sorry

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

def hDeltaIntEdge {Δ : ℕ} (b : Fin 2) (r : Fin (Δ - 1)) (j : Fin Δ) : (HDeltaStar Δ).edgeSet :=
  ⟨s(.priv b r, .term b j), rfl⟩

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

inductive HFourVert where
  | priv (i : Fin 4) (r : Fin 3) : HFourVert
  | term (i : Fin 4) (j : Fin 4) : HFourVert
  deriving DecidableEq

abbrev hFourVertFromSum (x : (Fin 4 × Fin 3) ⊕ (Fin 4 × Fin 4)) : HFourVert :=
  Sum.casesOn x (fun p => .priv p.1 p.2) (fun p => .term p.1 p.2)

abbrev hFourVertToSum (v : HFourVert) : (Fin 4 × Fin 3) ⊕ (Fin 4 × Fin 4) :=
  HFourVert.casesOn v (fun i r => Sum.inl (i, r)) (fun i j => Sum.inr (i, j))

theorem hFourVert_left : Function.LeftInverse hFourVertToSum hFourVertFromSum := by sorry

theorem hFourVert_right : Function.RightInverse hFourVertToSum hFourVertFromSum := by sorry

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
            ((i₁.val = (i₂.val + 1) % 4) ∧ ((j₂.val = 2 ∧ j₁.val = 0) ∨ (j₂.val = 3 ∧ j₁.val = 1)))))) := by sorry

theorem HFourGraph_loopless :
    Std.Irrefl (fun u v : HFourVert =>
      HFourVert.casesOn u
        (fun i₁ _ => HFourVert.casesOn v (fun _ _ => False) (fun i₂ _ => i₁ = i₂))
        (fun i₁ j₁ => HFourVert.casesOn v
          (fun i₂ _ => i₁ = i₂)
          (fun i₂ j₂ =>
            ((i₂.val = (i₁.val + 1) % 4) ∧ ((j₁.val = 2 ∧ j₂.val = 0) ∨ (j₁.val = 3 ∧ j₂.val = 1))) ∨
            ((i₁.val = (i₂.val + 1) % 4) ∧ ((j₂.val = 2 ∧ j₁.val = 0) ∨ (j₂.val = 3 ∧ j₁.val = 1)))))) := by sorry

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

end SeparatingDefs

section IsoTransportDefs
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem mapEdgeIso_toFun_mem {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ed : G.edgeSet) :
    Sym2.map e ed.1 ∈ H.edgeSet := by sorry

theorem mapEdgeIso_invFun_mem {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ed : H.edgeSet) :
    Sym2.map e.symm ed.1 ∈ G.edgeSet := by sorry

theorem mapEdgeIso_left {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ed : G.edgeSet) :
    (⟨Sym2.map e.symm (Sym2.map e ed.1), mapEdgeIso_invFun_mem e ⟨Sym2.map e ed.1, mapEdgeIso_toFun_mem e ed⟩⟩ : G.edgeSet) = ed := by sorry

theorem mapEdgeIso_right {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ed : H.edgeSet) :
    (⟨Sym2.map e (Sym2.map e.symm ed.1), mapEdgeIso_toFun_mem e ⟨Sym2.map e.symm ed.1, mapEdgeIso_invFun_mem e ed⟩⟩ : H.edgeSet) = ed := by sorry

def mapEdgeIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeSet ≃ H.edgeSet where
  toFun ed := ⟨Sym2.map e ed.1, mapEdgeIso_toFun_mem e ed⟩
  invFun ed := ⟨Sym2.map e.symm ed.1, mapEdgeIso_invFun_mem e ed⟩
  left_inv := mapEdgeIso_left e
  right_inv := mapEdgeIso_right e

def mapTotalElemIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    TotalElem G ≃ TotalElem H :=
  Equiv.sumCongr e.toEquiv (mapEdgeIso e)








end IsoTransportDefs

section BipartiteCensusDefs

def IsBipartiteTwoFactor {n : ℕ} (F : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel F.Adj] : Prop :=
  F ≤ CompleteBipartite n ∧ F.IsRegularOfDegree 2

def IsC4FreeBipartite {n : ℕ} (F : SimpleGraph (Fin n ⊕ Fin n)) : Prop :=
  ∀ u₁ u₂ v₁ v₂ : Fin n, u₁ ≠ u₂ → v₁ ≠ v₂ →
    ¬ (F.Adj (Sum.inl u₁) (Sum.inr v₁) ∧ F.Adj (Sum.inl u₁) (Sum.inr v₂) ∧
       F.Adj (Sum.inl u₂) (Sum.inr v₁) ∧ F.Adj (Sum.inl u₂) (Sum.inr v₂))

def knnMinus {n : ℕ} (F : SimpleGraph (Fin n ⊕ Fin n)) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := (CompleteBipartite n).Adj x y ∧ ¬ F.Adj x y
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩
  loopless := ⟨fun x ⟨h1, _⟩ => (CompleteBipartite n).loopless.irrefl x h1⟩

instance instDecidableRelKnnMinus {n : ℕ} (F : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel F.Adj] : DecidableRel (knnMinus F).Adj :=
  fun x y => inferInstanceAs (Decidable ((CompleteBipartite n).Adj x y ∧ ¬ F.Adj x y))

theorem C4SplitFactor_symm (n : ℕ) :
    Std.Symm (fun x y : Fin n ⊕ Fin n =>
      Sum.casesOn x
        (fun i => Sum.casesOn y (fun _ => False) (fun j =>
          (i.val < 2 ∧ j.val < 2) ∨
          (2 ≤ i.val ∧ 2 ≤ j.val ∧ (j.val - 2 = i.val - 2 ∨ j.val - 2 = (i.val - 2 + 1) % (n - 2)))))
        (fun j => Sum.casesOn y (fun i =>
          (i.val < 2 ∧ j.val < 2) ∨
          (2 ≤ i.val ∧ 2 ≤ j.val ∧ (j.val - 2 = i.val - 2 ∨ j.val - 2 = (i.val - 2 + 1) % (n - 2))))
          (fun _ => False))) := by sorry

theorem C4SplitFactor_loopless (n : ℕ) :
    Std.Irrefl (fun x y : Fin n ⊕ Fin n =>
      Sum.casesOn x
        (fun i => Sum.casesOn y (fun _ => False) (fun j =>
          (i.val < 2 ∧ j.val < 2) ∨
          (2 ≤ i.val ∧ 2 ≤ j.val ∧ (j.val - 2 = i.val - 2 ∨ j.val - 2 = (i.val - 2 + 1) % (n - 2)))))
        (fun j => Sum.casesOn y (fun i =>
          (i.val < 2 ∧ j.val < 2) ∨
          (2 ≤ i.val ∧ 2 ≤ j.val ∧ (j.val - 2 = i.val - 2 ∨ j.val - 2 = (i.val - 2 + 1) % (n - 2))))
          (fun _ => False))) := by sorry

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

def ChiEdgeEq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  (∃ c : G.edgeSet → Fin k, IsProperEdgeColoring G k c) ∧
  ∀ m : ℕ, m < k → ¬ ∃ c : G.edgeSet → Fin m, IsProperEdgeColoring G m c

def graphIsoSetoid (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv :=
    ⟨fun G => ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

abbrev UnlabeledGraph (n : ℕ) : Type := Quotient (graphIsoSetoid n)


theorem simpleGraphEquivPairs_symm (n : ℕ) (f : {p : Fin n × Fin n // p.1.val < p.2.val} → Bool) :
    Symmetric (fun u v : Fin n =>
      if h1 : u.val < v.val then f ⟨(u, v), h1⟩ = true
      else if h2 : v.val < u.val then f ⟨(v, u), h2⟩ = true
      else False) := by sorry

theorem simpleGraphEquivPairs_loopless (n : ℕ) (f : {p : Fin n × Fin n // p.1.val < p.2.val} → Bool) :
    Std.Irrefl (fun u v : Fin n =>
      if h1 : u.val < v.val then f ⟨(u, v), h1⟩ = true
      else if h2 : v.val < u.val then f ⟨(v, u), h2⟩ = true
      else False) := by sorry

def simpleGraphOfPairs (n : ℕ) (f : {p : Fin n × Fin n // p.1.val < p.2.val} → Bool) :
    SimpleGraph (Fin n) where
  Adj u v :=
    if h1 : u.val < v.val then f ⟨(u, v), h1⟩ = true
    else if h2 : v.val < u.val then f ⟨(v, u), h2⟩ = true
    else False
  symm := ⟨simpleGraphEquivPairs_symm n f⟩
  loopless := simpleGraphEquivPairs_loopless n f

theorem simpleGraphEquivPairs_left (n : ℕ) (G : SimpleGraph (Fin n)) :
    simpleGraphOfPairs n (fun p => @decide (G.Adj p.1.1 p.1.2) (Classical.dec _)) = G := by sorry

theorem simpleGraphEquivPairs_right (n : ℕ) (f : {p : Fin n × Fin n // p.1.val < p.2.val} → Bool) :
    (fun p => @decide ((simpleGraphOfPairs n f).Adj p.1.1 p.1.2) (Classical.dec _)) = f := by sorry

noncomputable def simpleGraphEquivPairs (n : ℕ) :
    SimpleGraph (Fin n) ≃ ({p : Fin n × Fin n // p.1.val < p.2.val} → Bool) where
  toFun := fun G p => @decide (G.Adj p.1.1 p.1.2) (Classical.dec _)
  invFun := simpleGraphOfPairs n
  left_inv := simpleGraphEquivPairs_left n
  right_inv := simpleGraphEquivPairs_right n

noncomputable instance instFintypeSimpleGraphFin (n : ℕ) : Fintype (SimpleGraph (Fin n)) :=
  Fintype.ofEquiv _ (simpleGraphEquivPairs n).symm

noncomputable instance instFintypeUnlabeledGraph (n : ℕ) : Fintype (UnlabeledGraph n) :=
  @Quotient.fintype (SimpleGraph (Fin n)) (instFintypeSimpleGraphFin n) (graphIsoSetoid n) (Classical.decRel _)

theorem connected_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.Connected ↔ H.Connected := by sorry

def pairBit (u v : ℕ) : ℕ :=
  let a := min u v
  let b := max u v
  b * (b - 1) / 2 + a

def bitAdj (mask u v : ℕ) : Bool :=
  (u != v) && mask.testBit (pairBit u v)

theorem bitGraph_symm (n mask : ℕ) :
    Symmetric (fun u v : Fin n => bitAdj mask u.val v.val = true) := by sorry

theorem bitGraph_loopless (n mask : ℕ) :
    Std.Irrefl (fun u v : Fin n => bitAdj mask u.val v.val = true) := by sorry

def bitGraph (n mask : ℕ) : SimpleGraph (Fin n) where
  Adj u v := bitAdj mask u.val v.val = true
  symm := ⟨bitGraph_symm n mask⟩
  loopless := bitGraph_loopless n mask

instance instDecidableRelBitGraph (n mask : ℕ) : DecidableRel (bitGraph n mask).Adj :=
  fun u v => inferInstanceAs (Decidable (bitAdj mask u.val v.val = true))

def UnlabeledConnected {n : ℕ} : UnlabeledGraph n → Prop :=
  Quotient.lift (fun G => G.Connected) (fun _ _ ⟨e⟩ => propext (connected_iff_of_iso e))

theorem unlabeledIsType1_sound {n : ℕ} (G H : SimpleGraph (Fin n)) (h : (graphIsoSetoid n).r G H) :
    (@IsType1 (Fin n) _ G (Classical.decRel G.Adj)) = (@IsType1 (Fin n) _ H (Classical.decRel H.Adj)) := by sorry

theorem unlabeledIsType2_sound {n : ℕ} (G H : SimpleGraph (Fin n)) (h : (graphIsoSetoid n).r G H) :
    (@IsType2 (Fin n) _ G (Classical.decRel G.Adj)) = (@IsType2 (Fin n) _ H (Classical.decRel H.Adj)) := by sorry

def UnlabeledIsType1 {n : ℕ} : UnlabeledGraph n → Prop :=
  Quotient.lift (fun G => @IsType1 (Fin n) _ G (Classical.decRel G.Adj)) unlabeledIsType1_sound

def UnlabeledIsType2 {n : ℕ} : UnlabeledGraph n → Prop :=
  Quotient.lift (fun G => @IsType2 (Fin n) _ G (Classical.decRel G.Adj)) unlabeledIsType2_sound

abbrev T2_K2 : SimpleGraph (Fin 2) := bitGraph 2 1

abbrev T2_C4 : SimpleGraph (Fin 4) := bitGraph 4 30

abbrev T2_K4 : SimpleGraph (Fin 4) := bitGraph 4 63

abbrev T2_C5 : SimpleGraph (Fin 5) := bitGraph 5 236

abbrev T2_K33MinusE : SimpleGraph (Fin 6) := bitGraph 6 3576

abbrev T2_K33 : SimpleGraph (Fin 6) := bitGraph 6 7672

abbrev T2_K6MinusK13K2 : SimpleGraph (Fin 6) := bitGraph 6 4094

abbrev T2_K6MinusE : SimpleGraph (Fin 6) := bitGraph 6 16383

abbrev T2_K6 : SimpleGraph (Fin 6) := bitGraph 6 32767

theorem unlabeledConnCubic8_sound (G H : SimpleGraph (Fin 8)) (h : (graphIsoSetoid 8).r G H) :
    (G.Connected ∧ @SimpleGraph.IsRegularOfDegree (Fin 8) G (fun v => @Subtype.fintype _ _ (Classical.decPred _) _) 3) =
    (H.Connected ∧ @SimpleGraph.IsRegularOfDegree (Fin 8) H (fun v => @Subtype.fintype _ _ (Classical.decPred _) _) 3) := by sorry

def UnlabeledConnCubic8 : UnlabeledGraph 8 → Prop :=
  Quotient.lift (fun G => G.Connected ∧ @SimpleGraph.IsRegularOfDegree (Fin 8) G (fun v => @Subtype.fintype _ _ (Classical.decPred _) _) 3)
    unlabeledConnCubic8_sound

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

theorem PetersenGraph_symm : Symmetric petersenAdj := by sorry

theorem PetersenGraph_loopless : Std.Irrefl petersenAdj := by sorry

def PetersenGraph : SimpleGraph (Fin 10) where
  Adj := petersenAdj
  symm := ⟨PetersenGraph_symm⟩
  loopless := PetersenGraph_loopless

instance instDecidableRelPetersenGraph : DecidableRel PetersenGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (let a := min u.val v.val; let b := max u.val v.val;
    (a = 0 ∧ (b = 1 ∨ b = 4 ∨ b = 5)) ∨ (a = 1 ∧ (b = 2 ∨ b = 6)) ∨
    (a = 2 ∧ (b = 3 ∨ b = 7)) ∨ (a = 3 ∧ (b = 4 ∨ b = 8)) ∨ (a = 4 ∧ b = 9) ∨
    (a = 5 ∧ (b = 7 ∨ b = 8)) ∨ (a = 6 ∧ (b = 8 ∨ b = 9)) ∨ (a = 7 ∧ b = 9)))

def bridgedCubic10Adj (u v : Fin 10) : Prop :=
  let a := min u.val v.val; let b := max u.val v.val
  (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨
  (a = 1 ∧ (b = 2 ∨ b = 4)) ∨
  (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 9) ∨
  (a = 5 ∧ (b = 6 ∨ b = 7 ∨ b = 8)) ∨
  (a = 6 ∧ (b = 7 ∨ b = 9)) ∨
  (a = 7 ∧ b = 8) ∨ (a = 8 ∧ b = 9)

theorem BridgedCubic10_symm : Symmetric bridgedCubic10Adj := by sorry

theorem BridgedCubic10_loopless : Std.Irrefl bridgedCubic10Adj := by sorry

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

theorem TietzeGraph_symm : Symmetric tietzeAdj := by sorry

theorem TietzeGraph_loopless : Std.Irrefl tietzeAdj := by sorry

def TietzeGraph : SimpleGraph (Fin 12) where
  Adj := tietzeAdj
  symm := ⟨TietzeGraph_symm⟩
  loopless := TietzeGraph_loopless

instance instDecidableRelTietzeGraph : DecidableRel TietzeGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (let a := min u.val v.val; let b := max u.val v.val;
    (a = 0 ∧ (b = 1 ∨ b = 10 ∨ b = 11)) ∨ (a = 1 ∧ (b = 2 ∨ b = 6)) ∨
    (a = 2 ∧ (b = 3 ∨ b = 7)) ∨ (a = 3 ∧ (b = 4 ∨ b = 8)) ∨
    (a = 4 ∧ (b = 9 ∨ b = 10)) ∨ (a = 5 ∧ (b = 7 ∨ b = 8 ∨ b = 11)) ∨
    (a = 6 ∧ (b = 8 ∨ b = 9)) ∨ (a = 7 ∧ b = 9) ∨ (a = 10 ∧ b = 11)))


end BipartiteCensusDefs

/-! ## Compared Theorems (29 total) -/

section TheoremsGeneralGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem paper_clique [Nonempty V] :
    (G.maxDegree = 1 → omegaTotal G = 3) ∧
    (G.maxDegree ≠ 1 → omegaTotal G = G.maxDegree + 1) ∧
    ∀ P : FractionalTotalColoring G, (omegaTotal G : ℚ) ≤ P.totalWeight := by sorry

theorem paper_deficiency_dual [Nonempty V] :
    (∀ P : FractionalTotalColoring G,
      1 + (2 * (G.edgeFinset.card : ℚ)) / (Fintype.card V : ℚ) ≤ P.totalWeight ∧
      (G.maxDegree : ℚ) + 1 - (deficiency G : ℚ) / (Fintype.card V : ℚ) ≤ P.totalWeight) ∧
    ∀ r : ℕ, G.IsRegularOfDegree r → ∀ P : FractionalTotalColoring G,
      ((r : ℚ) + 1 ≤ P.totalWeight) ∧
      (P.totalWeight = (r : ℚ) + 1 ↔
        (∀ x : TotalElem G,
          (∑ I : Finset (TotalElem G), if x ∈ I then P.w I else 0) = 1) ∧
        (∀ I : Finset (TotalElem G), P.w I ≠ 0 → IsStarSaturated G I)) := by sorry

theorem paper_conformable (ht1 : IsType1 G) : IsConformable G := by sorry

theorem paper_peel :
    (∀ A : Finset V, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → ∀ q : ℕ,
      (Nonempty (IndependentSeedPeelCertificate G A q) ↔
        IsStrictFDegenerate G Aᶜ (fun v => q - G.degree v))) ∧
    (∀ A : Finset V, Nonempty (IndependentSeedPeelCertificate G A (G.maxDegree + 1)) →
      CoreIsBipartite G) ∧
    (∀ (m : ℕ) (cyc : Fin (2 * m + 1) → V),
      (∀ i, cyc i ∈ maxDegVerts G) →
      (∀ i : Fin (2 * m + 1), G.Adj (cyc i)
        (cyc ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩)) →
      ∀ A : Finset V, IsEmpty (IndependentSeedPeelCertificate G A (G.maxDegree + 1))) := by sorry

theorem paper_peel_regular [Nonempty V] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    ((∃ A : Finset V, Nonempty (IndependentSeedPeelCertificate G A (r + 1))) ↔
      Nonempty (G.Coloring (Fin 2))) ∧
    (G.Connected → ∀ (col : G.Coloring (Fin 2)) (A : Finset V),
      (Nonempty (IndependentSeedPeelCertificate G A (r + 1)) ↔
        (A = Finset.univ.filter (fun v => col v = ⟨0, by omega⟩) ∨
         A = Finset.univ.filter (fun v => col v = ⟨1, by omega⟩)))) := by sorry

end TheoremsGeneralGraph

section TheoremsVertexType
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem paper_aux_counts {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ} {v₀ : V}
    {J : Finset H.edgeSet} (hmem : IsAuxiliaryClassMember H D v₀ J) :
    H.degree v₀ + (auxMatching H v₀ J).card = D ∧
    Fintype.card V = 1 + H.degree v₀ + 2 * (auxMatching H v₀ J).card ∧
    ((auxMatching H v₀ J).card = 0 → ∀ (k : ℕ) (c : H.edgeSet → Fin k),
      IsProperEdgeColoring H k c → IsRainbowOn H k J c) := by sorry

theorem paper_aux_monotone {H₁ H₂ : SimpleGraph V} [DecidableRel H₁.Adj]
    [DecidableRel H₂.Adj] {D k : ℕ} {v₀ : V} {J₁ : Finset H₁.edgeSet}
    (hle : H₁ ≤ H₂) (hmem₁ : IsAuxiliaryClassMember H₁ D v₀ J₁)
    (hΔ₂ : H₂.maxDegree ≤ D) (hstar_eq : ∀ w : V, H₂.Adj v₀ w → H₁.Adj v₀ w) :
    let liftE : H₁.edgeSet → H₂.edgeSet := fun e => ⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩
    let J₂ : Finset H₂.edgeSet := J₁.image liftE
    IsAuxiliaryClassMember H₂ D v₀ J₂ ∧
      ((∃ c₂ : H₂.edgeSet → Fin k, IsProperEdgeColoring H₂ k c₂ ∧ IsRainbowOn H₂ k J₂ c₂) →
       (∃ c₁ : H₁.edgeSet → Fin k, IsProperEdgeColoring H₁ k c₁ ∧ IsRainbowOn H₁ k J₁ c₁)) := by sorry

theorem paper_fanpeel_full {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ} (hD : 3 ≤ D) :
    (∀ (_hΔ : ∀ v : V, H.degree v ≤ D)
      {v₀ x y : V} (_hv₀ : H.degree v₀ ≤ D - 1) (hxy : H.Adj x y)
      (_hx0 : x ≠ v₀) (_hy0 : y ≠ v₀) (_hx_nadj : ¬ H.Adj v₀ x) (_hy_nadj : ¬ H.Adj v₀ y)
      {M' : Finset H.edgeSet} (_hM' : IsMaximalMatchingAvoiding H {v₀, x, y} ∅ M'),
      let exy : H.edgeSet := ⟨s(x, y), hxy⟩
      let Mc : Finset H.edgeSet := insert exy M'
      let starPlus : Finset H.edgeSet := insert exy (Finset.univ.filter (fun e : H.edgeSet => v₀ ∈ e.1))
      IsEdgeMatching H Mc ∧
      (∀ u v : V, (deleteEdges H Mc).degree u = D → (deleteEdges H Mc).degree v = D →
        ¬ (deleteEdges H Mc).Adj u v) ∧
      (∃ c' : (deleteEdges H Mc).edgeSet → Fin D, IsProperEdgeColoring (deleteEdges H Mc) D c') ∧
      (∀ c' : (deleteEdges H Mc).edgeSet → Fin D, IsProperEdgeColoring (deleteEdges H Mc) D c' →
        ∃ c : H.edgeSet → Fin (D + 1),
          (∀ e ∈ Mc, c e = Fin.last D) ∧
          (∀ (e : H.edgeSet) (he : e.1 ∈ (deleteEdges H Mc).edgeSet),
            c e = (c' ⟨e.1, he⟩).castSucc) ∧
          IsProperEdgeColoring H (D + 1) c ∧
          IsRainbowOn H (D + 1) starPlus c)) ∧
    (∀ {v₀ : V} {J : Finset H.edgeSet},
      IsAuxiliaryClassMember H D v₀ J → (auxMatching H v₀ J).card = 1 →
      ∃ c : H.edgeSet → Fin (D + 1),
        IsProperEdgeColoring H (D + 1) c ∧ IsRainbowOn H (D + 1) J c) := by sorry

theorem vizing_fan_lemma {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    {φ : H.edgeSet → Option (Fin k)} (hφ : IsProperPartialEdgeColoring H k φ)
    {v w : V} (hvw : H.Adj v w) (hun : φ ⟨s(v, w), hvw⟩ = none)
    (hv_miss : ∃ c : Fin k, colorMissingAt H k φ v c)
    (hnb_miss : ∀ y : V, y = w ∨ (∃ h : H.Adj v y, (φ ⟨s(v, y), h⟩).isSome) →
      ∃ c : Fin k, colorMissingAt H k φ y c) :
    ∃ ψ : H.edgeSet → Option (Fin k),
      IsProperPartialEdgeColoring H k ψ ∧
      coloredEdges H k ψ = insert ⟨s(v, w), hvw⟩ (coloredEdges H k φ) := by sorry

theorem paper_forestpeel {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ}
    {v₀ : V} {J : Finset H.edgeSet}
    (hmem : IsAuxiliaryClassMember H D v₀ J)
    {x₁ y₁ : V} (hxy : H.Adj x₁ y₁) (e₂ : H.edgeSet)
    (hne : (⟨s(x₁, y₁), hxy⟩ : H.edgeSet) ≠ e₂)
    (hM_eq : auxMatching H v₀ J = {⟨s(x₁, y₁), hxy⟩, e₂})
    {M₁' : Finset H.edgeSet} (hM₁' : IsMaximalMatchingAvoiding H {v₀, x₁, y₁} {e₂} M₁') :
    let e₁ : H.edgeSet := ⟨s(x₁, y₁), hxy⟩
    let MD : Finset H.edgeSet := insert e₁ M₁'
    IsEdgeMatching H MD ∧
    ∀ u v : V, (deleteEdges H MD).Adj u v →
      (deleteEdges H MD).degree u = D → (deleteEdges H MD).degree v = D →
      s(u, v) = e₂.1 := by sorry

end TheoremsVertexType

section TheoremsStandalone

theorem paper_mobius {k : ℕ} (hk : 2 ≤ k) :
    alphaTotal (MobiusLadder k) = (4 * k - 1) / 3 ∧
    ((∃ P : FractionalTotalColoring (MobiusLadder k), P.totalWeight = mobiusChiF k) ∧
      (∀ P : FractionalTotalColoring (MobiusLadder k), mobiusChiF k ≤ P.totalWeight)) ∧
    (4 < mobiusChiF k ↔ k ∈ ({2, 3, 5, 6, 9} : Finset ℕ)) ∧
    ((∃ a b : ℕ, 1 ≤ a ∧ k = 4 * a + 3 * b) ↔ k ∉ ({2, 3, 5, 6, 9} : Finset ℕ)) ∧
    IsType2 (MobiusLadder k) := by sorry

theorem paper_prism {n : ℕ} (hn : 3 ≤ n) :
    alphaTotal (PrismGraph n) = (4 * n) / 3 ∧
    (n ≠ 5 → FracTotalEq (PrismGraph n) 4 ∧ ChiTotalEq (PrismGraph n) 4 ∧ IsType1 (PrismGraph n)) ∧
    (n = 5 → FracTotalEq (PrismGraph n) (25 / 6) ∧ ChiTotalEq (PrismGraph n) 5 ∧ IsType2 (PrismGraph n)) ∧
    (∃ (q : ℚ) (k : ℕ), FracTotalEq (PrismGraph n) q ∧ ChiTotalEq (PrismGraph n) k ∧ ⌈q⌉ = (k : ℤ)) := by sorry

theorem paper_twofactor {n : ℕ} (hn : 3 ≤ n) (F : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel F.Adj] (hF : IsBipartiteTwoFactor F) (hc4 : IsC4FreeBipartite F) :
    let G := knnMinus F
    G.IsRegularOfDegree (n - 2) ∧
    IsBipartiteParts G ∧
    IsType2 G ∧
    ChiTotalEq G n ∧
    alphaTotal G ≤ n + 1 ∧
    ∀ P : FractionalTotalColoring G, ((n : ℚ) ^ 2) / ((n : ℚ) + 1) ≤ P.totalWeight := by sorry

theorem paper_c2n {n : ℕ} (hn : 4 ≤ n) (C : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel C.Adj]
    (hF : IsBipartiteTwoFactor C) (hconn : C.Connected) :
    FracTotalEq (knnMinus C) ((n : ℚ) ^ 2 / ((n : ℚ) + 1)) ∧
    ChiTotalEq (knnMinus C) n ∧
    IsType2 (knnMinus C) := by sorry

theorem paper_nstar :
    (∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V ≤ 7 →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ), G.IsRegularOfDegree r → ZeroRoundingGap G) ∧
    ((MobiusLadder 4).Connected ∧
     (MobiusLadder 4).IsRegularOfDegree 3 ∧
     FracTotalEq (MobiusLadder 4) 4 ∧
     ChiTotalEq (MobiusLadder 4) 5 ∧
     ¬ ZeroRoundingGap (MobiusLadder 4)) ∧
    (∀ (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → G.Connected → IsType1 G ∨ Nonempty (G ≃g MobiusLadder 4)) := by sorry

theorem kempe_dist_eq_two_counterexample :
    Fintype.card (Fin 5) = 5 ∧
    auxCexGraph.edgeFinset.card = 7 ∧
    IsAuxiliaryClassMember auxCexGraph 3 0 auxCexJ ∧
    IsProperEdgeColoring auxCexGraph 4 auxCexPsi ∧
    ¬ IsRainbowOn auxCexGraph 4 auxCexJ auxCexPsi ∧
    (∀ (a b : Fin 4) (S : Finset auxCexGraph.edgeSet),
      IsKempeClosed auxCexGraph 4 auxCexPsi a b S →
      ¬ IsRainbowOn auxCexGraph 4 auxCexJ (kempeFlip auxCexPsi a b S)) ∧
    (∃ (a₁ b₁ a₂ b₂ : Fin 4) (S₁ S₂ : Finset auxCexGraph.edgeSet),
      IsKempeClosed auxCexGraph 4 auxCexPsi a₁ b₁ S₁ ∧
      let ψ₁ := kempeFlip auxCexPsi a₁ b₁ S₁
      IsKempeClosed auxCexGraph 4 ψ₁ a₂ b₂ S₂ ∧
      let ψ₂ := kempeFlip ψ₁ a₂ b₂ S₂
      IsProperEdgeColoring auxCexGraph 4 ψ₂ ∧
      IsRainbowOn auxCexGraph 4 auxCexJ ψ₂) := by sorry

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
    ¬ HasListTotalColoring (GDeltaStar Δ) (Δ + 1) := by sorry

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
        (colorClass (GDeltaStar (2 * q)) φ c).card = 4 * q * q + q - 1)).card = q + 1) := by sorry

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
      ∃ f : TotalElem (HDeltaStar 4) → α, IsProperListTotalColoring (HDeltaStar 4) L f) := by sorry

theorem paper_bipartite :
    (∀ (n k : ℕ) (_ : k ≤ n) (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj],
      IsBipartiteParts G → G.IsRegularOfDegree (n - k) →
      (∀ I : Finset (TotalElem G), IsTotalIndep G I → I.card ≤ n + k) ∧
      (1 ≤ n → ∀ P : FractionalTotalColoring G,
        ((n * (n - k + 2) : ℕ) : ℚ) / ((n + k : ℕ) : ℚ) ≤ P.totalWeight)) ∧
    (∀ n : ℕ, 1 ≤ n →
      IsType2 (CompleteBipartite n) ∧ FracTotalEq (CompleteBipartite n) ((n : ℚ) + 2)) ∧
    (IsType2 (CrownGraph 2) ∧ FracTotalEq (CrownGraph 2) 3) ∧
    (∀ n : ℕ, 3 ≤ n → IsType1 (CrownGraph n) ∧ FracTotalEq (CrownGraph n) (n : ℚ)) := by sorry

theorem paper_complete :
    (∀ r : ℕ, IsType1 (⊤ : SimpleGraph (Fin (2 * r + 1)))) ∧
    (∀ r : ℕ, 1 ≤ r → IsType2 (⊤ : SimpleGraph (Fin (2 * r)))) := by sorry

theorem paper_c4split_of_iso :
    (∀ (F : SimpleGraph (Fin 4 ⊕ Fin 4)) [DecidableRel F.Adj],
      IsBipartiteTwoFactor F → Nonempty (F ≃g C4SplitFactor 4) → IsType2 (knnMinus F)) ∧
    (∀ (F : SimpleGraph (Fin 6 ⊕ Fin 6)) [DecidableRel F.Adj],
      IsBipartiteTwoFactor F → Nonempty (F ≃g C4SplitFactor 6) → IsType1 (knnMinus F)) ∧
    (∀ {n : ℕ}, 5 ≤ n → n % 2 = 1 → ∀ (F : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel F.Adj],
      IsBipartiteTwoFactor F → Nonempty (F ≃g C4SplitFactor n) → IsType1 (knnMinus F)) := by sorry

theorem paper_chiral_table :
    allLegalTransitions.length = 39 ∧
    (allLegalTransitions.map (fun t => (t.src, t.dst))).dedup.length = 38 ∧
    ((allLegalTransitions.filter (fun t => t.reducedWeight == 0)).map
      (fun t => (t.src, t.dst))).dedup.length = 11 ∧
    ∀ t : RungTransition, t.isLegal = true → t.reducedWeight ≤ 0 := by sorry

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
       {Quotient.mk (graphIsoSetoid 8) (MobiusLadder 4)} ∧
     IsConformable (MobiusLadder 4) ∧ FracTotalEq (MobiusLadder 4) 4) ∧
    ((PetersenGraph.IsRegularOfDegree 3 ∧ ChiEdgeEq PetersenGraph 4 ∧ ChiTotalEq PetersenGraph 4) ∧
     (BridgedCubic10.Connected ∧ BridgedCubic10.IsRegularOfDegree 3 ∧
      (∃ e : BridgedCubic10.edgeSet, ¬ (deleteEdges BridgedCubic10 {e}).Connected) ∧
      ChiEdgeEq BridgedCubic10 4 ∧ ChiTotalEq BridgedCubic10 4) ∧
     (TietzeGraph.IsRegularOfDegree 3 ∧ ChiEdgeEq TietzeGraph 4 ∧ ChiTotalEq TietzeGraph 4) ∧
     ChiTotalEq (PrismGraph 5) 5) := by sorry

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
      IsType1 CompC3uC4 ∧ IsType1 (⊤ : SimpleGraph (Fin 7))) := by sorry

theorem paper_peel_odd_cycle_complete :
    (∀ m : ℕ, 1 ≤ m → ∀ A : Finset (Fin (2 * m + 1)),
      IsEmpty (IndependentSeedPeelCertificate (OddCycle m) A ((OddCycle m).maxDegree + 1))) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ A : Finset (Fin n),
      IsEmpty (IndependentSeedPeelCertificate (⊤ : SimpleGraph (Fin n)) A
        ((⊤ : SimpleGraph (Fin n)).maxDegree + 1))) := by sorry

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
        (Finset.univ.filter (fun e : (KBi (Δ - 1) Δ).edgeSet => ψ (Sum.inr e) = γ)).card = Δ - 1) := by sorry

theorem gDeltaStar_three_profile :
    Fintype.card (GDeltaVert 3) = 20 ∧
    (GDeltaStar 3).edgeFinset.card = 30 ∧
    ∀ {φ : TotalElem (GDeltaStar 3) → Fin 4}, IsProperTotalColoring (GDeltaStar 3) 4 φ →
      ∃ cStar : Fin 4, (colorClass (GDeltaStar 3) φ cStar).card = 14 ∧
        ∀ γ ≠ cStar, (colorClass (GDeltaStar 3) φ γ).card = 12 := by sorry

theorem paper_hFourFour :
    Fintype.card HFourVert = 28 ∧
    HFourGraph.edgeFinset.card = 56 ∧
    HFourGraph.IsRegularOfDegree 4 ∧
    Nonempty (HFourGraph.Coloring (Fin 2)) ∧
    IsType1 HFourGraph ∧
    ChiListTotalEq HFourGraph 6 := by sorry

end TheoremsStandalone

end VizingTotal
