/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Sym.Sym2

import Mathlib.Tactic

/-!
# Core Total-Graph Framework, Theorem 1.1, and Theorem 1.2 (`VizingTotal.Basic`)

Foundational Mathlib `SimpleGraph` definitions and unconditional theorems for total coloring
(`vizing-total-coloring`):

- **Total graph $T(G)$, total matchings, total colorings, and fractional LP duality**:
  - `TotalElem G := V ⊕ G.edgeSet`, `TotalGraph G`, `IsTotalIndep G`, `alphaTotal G`,
    `IsTotalClique G`, `omegaTotal G`,
  - `IsProperTotalColoring G k f`, `HasProperTotalColoring G k`, `IsType1 G`, `IsType2 G`,
    `deficiency G`, `IsStarSaturated G`, `IsConformable G`,
  - `FractionalTotalColoring G`, `FractionalTotalDual G`, exact weak LP duality
    `fractional_weak_duality`, and `fractional_ge_card_div_alpha`.
- **Theorem 1.1 (Total Clique Identity, Deficiency Dual Bound, & Star-Saturated Slackness)**:
  - `omegaTotal_eq_three_of_maxDegree_eq_one` ($\Delta(G) = 1 \implies \omega(T(G)) = 3$),
  - `omegaTotal_eq_maxDegree_add_one` ($\Delta(G) \ne 1 \implies \omega(T(G)) = \Delta(G) + 1$),
  - `deficiency_dual_bound` ($\chi_f''(G) \ge 1 + 2m/n = \Delta + 1 - \mathrm{def}(G)/n$),
  - `regular_star_saturated_complementary_slackness` ($\chi_f''(G) = r + 1$ iff primal weights
    are exact coverings supported exclusively on star-saturated total matchings),
  - `conformable_of_type1` (Chetwynd–Hilton parity conformability of every Type-1 graph).
- **Theorem 1.2 (Dense $(n-k)$-Regular Bipartite Bound & $K_{n,n}$ vs. Crown $C\!r_n$ Dichotomy)**:
  - `regular_bipartite_totalIndep_bound` ($\alpha(T(G)) \le n + k$) and
    `regular_bipartite_fractional_bound` ($\chi_f''(G) \ge \frac{n(n-k+2)}{n+k}$),
  - `completeBipartite_isType2` ($\chi_f''(K_{n,n}) = \chi''(K_{n,n}) = n + 2$ for all $n \ge 1$),
  - `crownGraph_two_isType2` and `crownGraph_isType1` ($\chi_f''(C\!r_n) = \chi''(C\!r_n) = n$
    for all $n \ge 3$, via closed-form odd/even superdiagonal-transversal idempotent Latin squares),
  - `completeGraph_odd_isType1` and `completeGraph_even_isType2`.
-/

@[expose] public section

namespace VizingTotal

open Finset

/-! ## Section 1: Total Graph, Total Matchings, and Total Colorings -/

section CoreDefs

variable {V : Type*}

/-- Elements of the total graph $T(G)$: disjoint union of vertices and edges of `G`. -/
abbrev TotalElem (G : SimpleGraph V) : Type _ := V ⊕ G.edgeSet

/-- Adjacency relation on the total graph $T(G)$. -/
def totalAdj (G : SimpleGraph V) (x y : TotalElem G) : Prop :=
  Sum.casesOn x
    (fun u => Sum.casesOn y (fun v => G.Adj u v) (fun e => u ∈ e.1))
    (fun e₁ => Sum.casesOn y (fun u => u ∈ e₁.1) (fun e₂ => e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1))

theorem totalAdj_symm (G : SimpleGraph V) : Std.Symm (totalAdj G) := by
  constructor
  rintro (u | e₁) (v | e₂) h
  · exact (G.adj_comm u v).mp h
  · exact h
  · exact h
  · exact ⟨h.1.symm, h.2.imp fun _ hv => ⟨hv.2, hv.1⟩⟩

theorem totalAdj_loopless (G : SimpleGraph V) : Std.Irrefl (totalAdj G) := by
  constructor
  rintro (u | e) h
  · exact G.loopless.irrefl u h
  · exact h.1 rfl

/-- The total graph $T(G)$ of a Mathlib `SimpleGraph V`. -/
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

/-- Two distinct vertices inside an unordered pair `e : Sym2 V` uniquely determine `e = s(u, v)`. -/
theorem sym2_eq_of_mem_of_ne {u v : V} {e : Sym2 V}
    (huv : u ≠ v) (hu : u ∈ e) (hv : v ∈ e) : e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, Sym2.eq_iff] at hu hv ⊢
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl huv

/-- Every edge of a simple graph has exactly `2` endpoints. -/
theorem card_endpoints_edge [Fintype V] [DecidableEq V] (G : SimpleGraph V) (e : G.edgeSet) :
    (Finset.univ.filter (fun v : V => v ∈ e.1)).card = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u w =>
    have huw : u ≠ w := G.ne_of_adj he
    have hset : (Finset.univ.filter (fun v : V => v ∈ s(u, w))) = {u, w} := by
      ext v
      simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair huw]

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem card_edgeSet_eq_card_edgeFinset :
    Fintype.card G.edgeSet = G.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset, Set.toFinset_card]

omit [DecidableEq V] in
/-- Total element count equals $|V| + |E|$. -/
theorem card_totalElem :
    Fintype.card (TotalElem G) = Fintype.card V + G.edgeFinset.card := by
  rw [Fintype.card_sum, card_edgeSet_eq_card_edgeFinset]

/-- A finset of elements of $T(G)$ is a total independent set (total matching) iff pairwise
non-adjacent in $T(G)$. -/
def IsTotalIndep (I : Finset (TotalElem G)) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ (TotalGraph G).Adj x y

instance instDecidablePredIsTotalIndep : DecidablePred (IsTotalIndep G) :=
  fun I => inferInstanceAs (Decidable (∀ x ∈ I, ∀ y ∈ I, ¬ (TotalGraph G).Adj x y))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem isTotalIndep_empty : IsTotalIndep G ∅ := by
  intro x hx
  exact absurd hx (Finset.notMem_empty x)

/-- Vertex subset $S = I \cap V$ of a subset $I \subseteq V \sqcup E$. -/
def indepVerts (I : Finset (TotalElem G)) : Finset V :=
  Finset.univ.filter (fun v : V => Sum.inl v ∈ I)

/-- Edge subset $M = I \cap E$ of a subset $I \subseteq V \sqcup E$. -/
def indepEdges (I : Finset (TotalElem G)) : Finset G.edgeSet :=
  Finset.univ.filter (fun e : G.edgeSet => Sum.inr e ∈ I)

theorem card_eq_indepVerts_add_indepEdges (I : Finset (TotalElem G)) :
    I.card = (indepVerts G I).card + (indepEdges G I).card := by
  have h1 : I.card = ∑ x : TotalElem G, if x ∈ I then 1 else 0 := by
    simp
  rw [h1, Fintype.sum_sum_type]
  simp only [indepVerts, indepEdges, Finset.card_filter]

/-- Number of elements of `I` saturating vertex `v` (either `v ∈ I` or an edge of `I` incident to `v`). -/
def satCount (I : Finset (TotalElem G)) (v : V) : ℕ :=
  (if Sum.inl v ∈ I then 1 else 0) +
    ((indepEdges G I).filter (fun e : G.edgeSet => v ∈ e.1)).card

theorem satCount_le_one {I : Finset (TotalElem G)} (hI : IsTotalIndep G I) (v : V) :
    satCount G I v ≤ 1 := by
  unfold satCount
  by_cases hv : Sum.inl v ∈ I
  · have hemp : (indepEdges G I).filter (fun e : G.edgeSet => v ∈ e.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hve
      have heI : Sum.inr e ∈ I := (Finset.mem_filter.mp he).2
      exact hI (Sum.inl v) hv (Sum.inr e) heI hve
    simp [hv, hemp]
  · simp only [hv, ↓reduceIte, zero_add]
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rw [Finset.mem_filter] at he₁ he₂
    by_contra hne
    have h1 : Sum.inr e₁ ∈ I := (Finset.mem_filter.mp he₁.1).2
    have h2 : Sum.inr e₂ ∈ I := (Finset.mem_filter.mp he₂.1).2
    exact hI (Sum.inr e₁) h1 (Sum.inr e₂) h2 ⟨hne, v, he₁.2, he₂.2⟩

theorem sum_satCount (I : Finset (TotalElem G)) :
    ∑ v : V, satCount G I v = (indepVerts G I).card + 2 * (indepEdges G I).card := by
  unfold satCount
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [indepVerts, Finset.card_filter]
  · simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h2 : ∀ e ∈ indepEdges G I,
        (∑ v : V, if v ∈ e.1 then 1 else 0) = 2 := by
      intro e _
      rw [← Finset.card_filter]
      exact card_endpoints_edge G e
    rw [Finset.sum_congr rfl h2]
    simp [mul_comm]

/-- Fundamental star-saturation inequality: $|S| + 2|M| \le |V|$ for every total matching $S \sqcup M$. -/
theorem card_verts_add_two_mul_edges_le {I : Finset (TotalElem G)} (hI : IsTotalIndep G I) :
    (indepVerts G I).card + 2 * (indepEdges G I).card ≤ Fintype.card V := by
  rw [← sum_satCount G I]
  calc ∑ v : V, satCount G I v
      ≤ ∑ _v : V, 1 := Finset.sum_le_sum (fun v _ => satCount_le_one G hI v)
    _ = Fintype.card V := by simp

/-- Total independence number $\alpha(T(G))$. -/
def alphaTotal : ℕ :=
  (Finset.univ.filter (IsTotalIndep G)).sup Finset.card

theorem card_le_alphaTotal {I : Finset (TotalElem G)} (hI : IsTotalIndep G I) :
    I.card ≤ alphaTotal G :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)

theorem alphaTotal_le_of_forall {B : ℕ} (hB : ∀ I, IsTotalIndep G I → I.card ≤ B) :
    alphaTotal G ≤ B := by
  unfold alphaTotal
  rw [Finset.sup_le_iff]
  intro I hI
  exact hB I (Finset.mem_filter.mp hI).2

theorem exists_isTotalIndep_card_eq_alphaTotal :
    ∃ I : Finset (TotalElem G), IsTotalIndep G I ∧ I.card = alphaTotal G := by
  have hne : (Finset.univ.filter (IsTotalIndep G)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, isTotalIndep_empty G⟩⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  refine ⟨I, (Finset.mem_filter.mp hI).2, le_antisymm (card_le_alphaTotal G (Finset.mem_filter.mp hI).2) ?_⟩
  exact alphaTotal_le_of_forall G (fun J hJ => hmax J (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩))

theorem alphaTotal_pos [Nonempty V] : 0 < alphaTotal G := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsing : IsTotalIndep G {Sum.inl v₀} := by
    intro x hx y hy hadj
    rw [Finset.mem_singleton] at hx hy
    subst hx; subst hy
    exact (TotalGraph G).loopless.irrefl _ hadj
  have h1 : 1 ≤ alphaTotal G := by
    simpa using card_le_alphaTotal G hsing
  omega

/-- A finset of elements of $T(G)$ is a clique iff pairwise adjacent on distinct elements. -/
def IsTotalClique (Q : Finset (TotalElem G)) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (TotalGraph G).Adj x y

instance instDecidablePredIsTotalClique : DecidablePred (IsTotalClique G) :=
  fun Q => inferInstanceAs (Decidable (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (TotalGraph G).Adj x y))

/-- Clique number $\omega(T(G))$ of the total graph. -/
def omegaTotal : ℕ :=
  (Finset.univ.filter (IsTotalClique G)).sup Finset.card

theorem card_le_omegaTotal {Q : Finset (TotalElem G)} (hQ : IsTotalClique G Q) :
    Q.card ≤ omegaTotal G :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQ⟩)

theorem omegaTotal_le_of_forall {B : ℕ} (hB : ∀ Q, IsTotalClique G Q → Q.card ≤ B) :
    omegaTotal G ≤ B := by
  unfold omegaTotal
  rw [Finset.sup_le_iff]
  intro Q hQ
  exact hB Q (Finset.mem_filter.mp hQ).2

/-- Proper $k$-total coloring of `G`. -/
def IsProperTotalColoring (k : ℕ) (f : TotalElem G → Fin k) : Prop :=
  ∀ x y : TotalElem G, (TotalGraph G).Adj x y → f x ≠ f y

/-- Existence of a proper $k$-total coloring of `G`. -/
def HasProperTotalColoring (k : ℕ) : Prop :=
  ∃ f : TotalElem G → Fin k, IsProperTotalColoring G k f

/-- Color class $f^{-1}(c)$ of a total coloring `f`. -/
def colorClass {k : ℕ} (f : TotalElem G → Fin k) (c : Fin k) : Finset (TotalElem G) :=
  Finset.univ.filter (fun x => f x = c)

omit [DecidableEq V] in
theorem colorClass_isTotalIndep {k : ℕ} {f : TotalElem G → Fin k}
    (hf : IsProperTotalColoring G k f) (c : Fin k) :
    IsTotalIndep G (colorClass G f c) := by
  intro x hx y hy hadj
  have hfx : f x = c := (Finset.mem_filter.mp hx).2
  have hfy : f y = c := (Finset.mem_filter.mp hy).2
  exact hf x y hadj (hfx.trans hfy.symm)

/-- The closed star $\{v\} \cup \delta_G(v)$ in $T(G)$. -/
def starClique (v : V) : Finset (TotalElem G) :=
  insert (Sum.inl v)
    (((Finset.univ : Finset G.edgeSet).filter (fun e : G.edgeSet => v ∈ e.1)).map
      ⟨Sum.inr, Sum.inr_injective⟩)

theorem starClique_isTotalClique (v : V) : IsTotalClique G (starClique G v) := by
  intro x hx y hy hne
  unfold starClique at hx hy
  simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk] at hx hy
  rcases hx with rfl | ⟨e₁, he₁, rfl⟩ <;> rcases hy with rfl | ⟨e₂, he₂, rfl⟩
  · exact absurd rfl hne
  · exact he₂
  · exact he₁
  · exact ⟨fun h => hne (congrArg Sum.inr h), v, he₁, he₂⟩

theorem card_starClique (v : V) : (starClique G v).card = G.degree v + 1 := by
  unfold starClique
  rw [Finset.card_insert_of_notMem]
  · rw [Finset.card_map]
    have hbij : ((Finset.univ : Finset G.edgeSet).filter (fun e : G.edgeSet => v ∈ e.1)).card =
        (G.incidenceFinset v).card := by
      refine Finset.card_bij (fun (e : G.edgeSet) _ => e.1) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he
        exact G.mem_incidenceFinset.mpr ⟨e.2, he.2⟩
      · intro e₁ _ e₂ _ h
        exact Subtype.ext h
      · intro s hs
        rw [G.mem_incidenceFinset] at hs
        exact ⟨⟨s, hs.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩, rfl⟩
    rw [hbij, SimpleGraph.card_incidenceFinset_eq_degree]
  · simp

omit [Fintype V] [DecidableRel G.Adj] in
theorem clique_card_le_of_totalColoring {k : ℕ} {f : TotalElem G → Fin k}
    (hf : IsProperTotalColoring G k f) {Q : Finset (TotalElem G)} (hQ : IsTotalClique G Q) :
    Q.card ≤ k := by
  have hinj : Set.InjOn f (Q : Set (TotalElem G)) := by
    intro x hx y hy hxy
    by_contra hne
    exact hf x y (hQ x hx y hy hne) hxy
  calc Q.card = (Q.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = k := Fintype.card_fin k

theorem omegaTotal_le_of_totalColoring {k : ℕ} (hk : HasProperTotalColoring G k) :
    omegaTotal G ≤ k := by
  obtain ⟨f, hf⟩ := hk
  exact omegaTotal_le_of_forall G (fun Q hQ => clique_card_le_of_totalColoring G hf hQ)

theorem maxDegree_add_one_le_of_totalColoring [Nonempty V] {k : ℕ}
    (hk : HasProperTotalColoring G k) : G.maxDegree + 1 ≤ k := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  obtain ⟨f, hf⟩ := hk
  have hle := clique_card_le_of_totalColoring G hf (starClique_isTotalClique G v)
  rw [card_starClique, ← hv] at hle
  exact hle

/-- Type 1: $\chi''(G) = \Delta(G) + 1$. -/
def IsType1 : Prop :=
  HasProperTotalColoring G (G.maxDegree + 1)

/-- Type 2: $\chi''(G) = \Delta(G) + 2$. -/
def IsType2 : Prop :=
  ¬ HasProperTotalColoring G (G.maxDegree + 1) ∧ HasProperTotalColoring G (G.maxDegree + 2)

/-- Deficiency $\mathrm{def}(G) = \sum_{v \in V} (\Delta(G) - d_G(v))$. -/
def deficiency : ℕ :=
  ∑ v : V, (G.maxDegree - G.degree v)

omit [DecidableEq V] in
theorem deficiency_add_two_mul_edges :
    deficiency G + 2 * G.edgeFinset.card = Fintype.card V * G.maxDegree := by
  unfold deficiency
  rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
  have hterm : ∀ v : V, (G.maxDegree - G.degree v) + G.degree v = G.maxDegree := fun v =>
    Nat.sub_add_cancel (G.degree_le_maxDegree v)
  simp [hterm]

/-- A total matching $I = S \sqcup M$ is star-saturated iff $|S| + 2|M| = |V|$. -/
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

/-! ## Section 2: Fractional Total Coloring LP and Exact Weak Duality -/

/-- A primal feasible fractional total coloring of `G` over `ℚ`. -/
structure FractionalTotalColoring where
  w : Finset (TotalElem G) → ℚ
  nonneg : ∀ I, 0 ≤ w I
  support_indep : ∀ I, w I ≠ 0 → IsTotalIndep G I
  cover : ∀ x : TotalElem G, 1 ≤ ∑ I : Finset (TotalElem G), if x ∈ I then w I else 0

/-- Total primal weight $\sum_{I} w_I$. -/
def FractionalTotalColoring.totalWeight (P : FractionalTotalColoring G) : ℚ :=
  ∑ I : Finset (TotalElem G), P.w I

/-- A dual feasible fractional total weighting of `G` over `ℚ`. -/
structure FractionalTotalDual where
  y : TotalElem G → ℚ
  nonneg : ∀ x, 0 ≤ y x
  feasible : ∀ I, IsTotalIndep G I → ∑ x ∈ I, y x ≤ 1

/-- Total dual value $\sum_{x \in V \sqcup E} y_x$. -/
def FractionalTotalDual.dualWeight (D : FractionalTotalDual G) : ℚ :=
  ∑ x : TotalElem G, D.y x

/-- Exact weak LP duality: every dual feasible weighting bounds every primal fractional coloring. -/
theorem fractional_weak_duality (P : FractionalTotalColoring G) (D : FractionalTotalDual G) :
    D.dualWeight ≤ P.totalWeight := by
  unfold FractionalTotalDual.dualWeight FractionalTotalColoring.totalWeight
  calc ∑ x : TotalElem G, D.y x
      ≤ ∑ x : TotalElem G, D.y x * (∑ I : Finset (TotalElem G), if x ∈ I then P.w I else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        calc D.y x = D.y x * 1 := (mul_one _).symm
          _ ≤ D.y x * (∑ I : Finset (TotalElem G), if x ∈ I then P.w I else 0) :=
            mul_le_mul_of_nonneg_left (P.cover x) (D.nonneg x)
    _ = ∑ x : TotalElem G, ∑ I : Finset (TotalElem G),
          if x ∈ I then D.y x * P.w I else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
    _ = ∑ I : Finset (TotalElem G), ∑ x : TotalElem G,
          if x ∈ I then D.y x * P.w I else 0 := Finset.sum_comm
    _ = ∑ I : Finset (TotalElem G), P.w I * (∑ x ∈ I, D.y x) := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hflt : Finset.univ.filter (fun x : TotalElem G => x ∈ I) = I := by
          ext x; simp
        rw [hflt]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    _ ≤ ∑ I : Finset (TotalElem G), P.w I := by
        refine Finset.sum_le_sum fun I _ => ?_
        by_cases hw : P.w I = 0
        · simp [hw]
        · calc P.w I * (∑ x ∈ I, D.y x)
              ≤ P.w I * 1 := mul_le_mul_of_nonneg_left (D.feasible I (P.support_indep I hw)) (P.nonneg I)
            _ = P.w I := mul_one _

/-- Uniform dual bound: $(|V| + |E|) / \alpha(T(G)) \le \chi_f''(G)$. -/
theorem fractional_ge_card_div_alpha [Nonempty V] (P : FractionalTotalColoring G) :
    ((Fintype.card V + G.edgeFinset.card : ℚ) / (alphaTotal G : ℚ)) ≤ P.totalWeight := by
  have hpos : (0 : ℚ) < (alphaTotal G : ℚ) := Nat.cast_pos.mpr (alphaTotal_pos G)
  let D : FractionalTotalDual G := {
    y := fun _ => (1 : ℚ) / (alphaTotal G : ℚ)
    nonneg := fun _ => by positivity
    feasible := fun I hI => by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_one_div, div_le_one hpos]
      exact_mod_cast card_le_alphaTotal G hI
  }
  have hweak := fractional_weak_duality G P D
  have hdw : D.dualWeight = ((Fintype.card V + G.edgeFinset.card : ℚ) / (alphaTotal G : ℚ)) := by
    unfold FractionalTotalDual.dualWeight
    simp only [D, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, card_totalElem]
    push_cast
    rfl
  rwa [hdw] at hweak

/-- Construct a `FractionalTotalColoring G` from any finitely-indexed family of total matchings. -/
def FractionalTotalColoring.ofIndexed {ι : Type*} [Fintype ι]
    (sets : ι → Finset (TotalElem G)) (wt : ι → ℚ)
    (hnonneg : ∀ i, 0 ≤ wt i)
    (hindep : ∀ i, IsTotalIndep G (sets i))
    (hcover : ∀ x : TotalElem G, 1 ≤ ∑ i : ι, if x ∈ sets i then wt i else 0) :
    FractionalTotalColoring G where
  w := fun J => ∑ i : ι, if sets i = J then wt i else 0
  nonneg := fun J => Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hnonneg i; exact le_rfl]
  support_indep := fun J hne => by
    by_contra hni
    apply hne
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · exfalso; exact hni (h ▸ hindep i)
    · rfl
  cover := fun x => by
    have hrew : (∑ J : Finset (TotalElem G), if x ∈ J then ∑ i : ι, if sets i = J then wt i else 0 else 0) =
        ∑ i : ι, if x ∈ sets i then wt i else 0 := by
      calc (∑ J : Finset (TotalElem G), if x ∈ J then ∑ i : ι, if sets i = J then wt i else 0 else 0)
          = ∑ J : Finset (TotalElem G), ∑ i : ι, if x ∈ J ∧ sets i = J then wt i else 0 := by
              refine Finset.sum_congr rfl fun J _ => ?_
              by_cases hx : x ∈ J <;> simp [hx]
        _ = ∑ i : ι, ∑ J : Finset (TotalElem G), if x ∈ J ∧ sets i = J then wt i else 0 :=
              Finset.sum_comm
        _ = ∑ i : ι, if x ∈ sets i then wt i else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single (sets i)]
              · simp
              · intro J _ hne
                simp [Ne.symm hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hrew]
    exact hcover x

theorem FractionalTotalColoring.totalWeight_ofIndexed {ι : Type*} [Fintype ι]
    (sets : ι → Finset (TotalElem G)) (wt : ι → ℚ)
    (hnonneg : ∀ i, 0 ≤ wt i)
    (hindep : ∀ i, IsTotalIndep G (sets i))
    (hcover : ∀ x : TotalElem G, 1 ≤ ∑ i : ι, if x ∈ sets i then wt i else 0) :
    (FractionalTotalColoring.ofIndexed G sets wt hnonneg hindep hcover).totalWeight =
      ∑ i : ι, wt i := by
  unfold FractionalTotalColoring.totalWeight FractionalTotalColoring.ofIndexed
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (sets i)]
  · simp
  · intro J _ hne; simp [Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every proper $k$-total coloring induces a fractional total coloring of weight $k$. -/
def FractionalTotalColoring.ofProperTotalColoring {k : ℕ} {f : TotalElem G → Fin k}
    (hf : IsProperTotalColoring G k f) : FractionalTotalColoring G :=
  FractionalTotalColoring.ofIndexed G (colorClass G f) (fun _ => 1)
    (fun _ => zero_le_one)
    (fun c => colorClass_isTotalIndep G hf c)
    (fun x => by
      have : (∑ c : Fin k, if x ∈ colorClass G f c then (1 : ℚ) else 0) = 1 := by
        rw [Finset.sum_eq_single (f x)]
        · simp [colorClass]
        · intro c _ hne; simp [colorClass, Ne.symm hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      linarith)

theorem FractionalTotalColoring.totalWeight_ofProperTotalColoring {k : ℕ}
    {f : TotalElem G → Fin k} (hf : IsProperTotalColoring G k f) :
    (FractionalTotalColoring.ofProperTotalColoring G hf).totalWeight = (k : ℚ) := by
  unfold FractionalTotalColoring.ofProperTotalColoring
  rw [FractionalTotalColoring.totalWeight_ofIndexed]
  simp

theorem not_hasProperTotalColoring_of_dual_gt {k : ℕ} (D : FractionalTotalDual G)
    (hgt : (k : ℚ) < D.dualWeight) : ¬ HasProperTotalColoring G k := by
  rintro ⟨f, hf⟩
  have hle := fractional_weak_duality G (FractionalTotalColoring.ofProperTotalColoring G hf) D
  rw [FractionalTotalColoring.totalWeight_ofProperTotalColoring] at hle
  linarith

/-! ## Section 3: Theorem 1.1 (Total Clique Identity, Deficiency Dual Bound, & Star-Saturated Slackness) -/

/-- Theorem 1.1(a), case $\Delta(G) = 1$: $\omega(T(G)) = 3$. -/
theorem omegaTotal_eq_three_of_maxDegree_eq_one [Nonempty V] (hΔ : G.maxDegree = 1) :
    omegaTotal G = 3 := by
  apply le_antisymm
  · refine omegaTotal_le_of_forall G fun Q hQ => ?_
    rw [card_eq_indepVerts_add_indepEdges]
    have hE_le : (indepEdges G Q).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      by_contra hne
      have h1 : Sum.inr e₁ ∈ Q := (Finset.mem_filter.mp he₁).2
      have h2 : Sum.inr e₂ ∈ Q := (Finset.mem_filter.mp he₂).2
      have hadj : (TotalGraph G).Adj (Sum.inr e₁) (Sum.inr e₂) :=
        hQ _ h1 _ h2 (fun h => hne (Sum.inr.inj h))
      obtain ⟨_, v, hv₁, hv₂⟩ := hadj
      have hinc1 : e₁.1 ∈ G.incidenceFinset v := G.mem_incidenceFinset.mpr ⟨e₁.2, hv₁⟩
      have hinc2 : e₂.1 ∈ G.incidenceFinset v := G.mem_incidenceFinset.mpr ⟨e₂.2, hv₂⟩
      have hne_s : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
      have h2le : 2 ≤ (G.incidenceFinset v).card := by
        calc 2 = ({e₁.1, e₂.1} : Finset (Sym2 V)).card := (Finset.card_pair hne_s).symm
          _ ≤ (G.incidenceFinset v).card := Finset.card_le_card (by
              intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with rfl | rfl <;> assumption)
      rw [SimpleGraph.card_incidenceFinset_eq_degree] at h2le
      have hdeg := G.degree_le_maxDegree v
      omega
    have hV_le : (indepVerts G Q).card ≤ 2 := by
      by_cases hemp : (indepVerts G Q).Nonempty
      · obtain ⟨u, hu⟩ := hemp
        have hsub : indepVerts G Q ⊆ insert u (G.neighborFinset u) := by
          intro w hw
          by_cases hwu : w = u
          · exact Finset.mem_insert.mpr (Or.inl hwu)
          · refine Finset.mem_insert.mpr (Or.inr ((G.mem_neighborFinset u w).mpr ?_))
            have huQ : Sum.inl u ∈ Q := (Finset.mem_filter.mp hu).2
            have hwQ : Sum.inl w ∈ Q := (Finset.mem_filter.mp hw).2
            exact hQ _ huQ _ hwQ (fun h => hwu (Sum.inl.inj h).symm)
        have hle := Finset.card_le_card hsub
        have h1 := Finset.card_insert_le u (G.neighborFinset u)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
        have hdeg := G.degree_le_maxDegree u
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
    omega
  · obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
    have hdu : G.degree u = 1 := hu.symm.trans hΔ
    have hne : (G.neighborFinset u).Nonempty := by
      rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree, hdu]; omega
    obtain ⟨w, hw⟩ := hne
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have huw : u ≠ w := G.ne_of_adj hadj
    let e : G.edgeSet := ⟨s(u, w), hadj⟩
    let Q : Finset (TotalElem G) := {Sum.inl u, Sum.inl w, Sum.inr e}
    have hQ : IsTotalClique G Q := by
      intro x hx y hy hxy
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hadj
      · exact Sym2.mem_mk_left u w
      · exact (G.adj_comm u w).mp hadj
      · exact absurd rfl hxy
      · exact Sym2.mem_mk_right u w
      · exact Sym2.mem_mk_left u w
      · exact Sym2.mem_mk_right u w
      · exact absurd rfl hxy
    have hcard : Q.card = 3 := by
      have h1 : Sum.inl u ∉ ({Sum.inl w, Sum.inr e} : Finset (TotalElem G)) := by
        simp [huw]
      have h2 : Sum.inl w ∉ ({Sum.inr e} : Finset (TotalElem G)) := by simp
      simp [Q, h1, h2]
    simpa [hcard] using card_le_omegaTotal G hQ

/-- Theorem 1.1(a), case $\Delta(G) \ne 1$: $\omega(T(G)) = \Delta(G) + 1$. -/
theorem omegaTotal_eq_maxDegree_add_one [Nonempty V] (hΔ : G.maxDegree ≠ 1) :
    omegaTotal G = G.maxDegree + 1 := by
  apply le_antisymm
  · refine omegaTotal_le_of_forall G fun Q hQ => ?_
    rw [card_eq_indepVerts_add_indepEdges]
    set QV := indepVerts G Q
    set QE := indepEdges G Q
    by_cases hΔ0 : G.maxDegree = 0
    · have hQE0 : QE = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨e, he⟩ _
        induction e using Sym2.ind with
        | _ u w =>
          have hdeg : 1 ≤ G.degree u := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.one_le_card]
            exact ⟨w, (G.mem_neighborFinset u w).mpr he⟩
          have hle := G.degree_le_maxDegree u
          omega
      have hQV1 : QV.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro u hu w hw
        by_contra hne
        have hadj : G.Adj u w :=
          hQ _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hw).2 (fun h => hne (Sum.inl.inj h))
        have hdeg : 1 ≤ G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.one_le_card]
          exact ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
        have hle := G.degree_le_maxDegree u
        omega
      rw [hQE0, Finset.card_empty]; omega
    · have hΔ2 : 2 ≤ G.maxDegree := by omega
      by_cases hV0 : QV.card = 0
      · rw [hV0, zero_add]
        by_cases hE0 : QE.card = 0
        · omega
        · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hE0)
          rcases e₀ with ⟨e₀s, he₀s⟩
          induction e₀s using Sym2.ind with
          | _ u w =>
            have huw : u ≠ w := G.ne_of_adj he₀s
            by_cases hall_u : ∀ e ∈ QE, u ∈ e.1
            · have hle : QE.card ≤ G.degree u := by
                rw [← SimpleGraph.card_incidenceFinset_eq_degree]
                refine Finset.card_le_card_of_injOn (fun e : G.edgeSet => e.1) ?_ ?_
                · intro e he; exact G.mem_incidenceFinset.mpr ⟨e.2, hall_u e he⟩
                · intro e₁ _ e₂ _ h; exact Subtype.ext h
              have hdeg := G.degree_le_maxDegree u
              omega
            · push Not at hall_u
              obtain ⟨e₁, he₁, hu_not⟩ := hall_u
              have hne10 : e₁ ≠ ⟨s(u, w), he₀s⟩ := by
                rintro rfl; exact hu_not (Sym2.mem_mk_left u w)
              have hadj10 := hQ _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₀).2
                (fun h => hne10 (Sum.inr.inj h))
              obtain ⟨_, v₁, hv₁1, hv₁0⟩ := hadj10
              have hv₁w : v₁ = w := by
                rcases Sym2.mem_iff.mp hv₁0 with rfl | rfl
                · exact absurd hv₁1 hu_not
                · rfl
              rw [hv₁w] at hv₁1
              rcases e₁ with ⟨e₁s, he₁s⟩
              induction e₁s using Sym2.ind with
              | _ a b =>
                have hw_ab : w = a ∨ w = b := Sym2.mem_iff.mp hv₁1
                obtain ⟨z, hz_eq, hzu, hzw⟩ : ∃ z : V, s(a, b) = s(w, z) ∧ z ≠ u ∧ z ≠ w := by
                  rcases hw_ab with hwa | hwb
                  · refine ⟨b, hwa ▸ rfl, ?_, hwa ▸ (G.ne_of_adj he₁s).symm⟩
                    intro hbu; exact hu_not (hbu ▸ Sym2.mem_mk_right a b)
                  · refine ⟨a, hwb ▸ Sym2.eq_swap, ?_, hwb ▸ G.ne_of_adj he₁s⟩
                    intro hau; exact hu_not (hau ▸ Sym2.mem_mk_left a b)
                by_cases hall_w : ∀ e ∈ QE, w ∈ e.1
                · have hle : QE.card ≤ G.degree w := by
                    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
                    refine Finset.card_le_card_of_injOn (fun e : G.edgeSet => e.1) ?_ ?_
                    · intro e he; exact G.mem_incidenceFinset.mpr ⟨e.2, hall_w e he⟩
                    · intro e₁' _ e₂' _ h; exact Subtype.ext h
                  have hdeg := G.degree_le_maxDegree w
                  omega
                · push Not at hall_w
                  obtain ⟨e₂, he₂, hw_not⟩ := hall_w
                  have he₂_eq : e₂.1 = s(u, z) := by
                    have hne20 : e₂ ≠ ⟨s(u, w), he₀s⟩ := by
                      rintro rfl; exact hw_not (Sym2.mem_mk_right u w)
                    obtain ⟨_, x, hx2, hx0⟩ := hQ _ (Finset.mem_filter.mp he₂).2
                      _ (Finset.mem_filter.mp he₀).2 (fun h => hne20 (Sum.inr.inj h))
                    have hxu : x = u := by
                      rcases Sym2.mem_iff.mp hx0 with rfl | rfl
                      · rfl
                      · exact absurd hx2 hw_not
                    have hne21 : e₂ ≠ ⟨s(a, b), he₁s⟩ := by
                      rintro rfl; exact hw_not hv₁1
                    obtain ⟨_, y, hy2, hy1⟩ := hQ _ (Finset.mem_filter.mp he₂).2
                      _ (Finset.mem_filter.mp he₁).2 (fun h => hne21 (Sum.inr.inj h))
                    dsimp only at hy1
                    rw [hz_eq] at hy1
                    have hyz : y = z := by
                      rcases Sym2.mem_iff.mp hy1 with rfl | rfl
                      · exact absurd hy2 hw_not
                      · rfl
                    subst hxu; subst hyz
                    exact sym2_eq_of_mem_of_ne hzu.symm hx2 hy2
                  have hQE_sub : (QE.image (fun e : G.edgeSet => e.1)) ⊆ {s(u, w), s(w, z), s(u, z)} := by
                    intro s hs
                    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    by_cases h1 : e = ⟨s(u, w), he₀s⟩
                    · exact Or.inl (congrArg Subtype.val h1)
                    · by_cases h2 : e = ⟨s(a, b), he₁s⟩
                      · exact Or.inr (Or.inl ((congrArg Subtype.val h2).trans hz_eq))
                      · by_cases h3 : e = e₂
                        · exact Or.inr (Or.inr ((congrArg Subtype.val h3).trans he₂_eq))
                        · obtain ⟨_, p1, hp1e, hp10⟩ := hQ _ (Finset.mem_filter.mp he).2
                            _ (Finset.mem_filter.mp he₀).2 (fun h => h1 (Sum.inr.inj h))
                          obtain ⟨_, p2, hp2e, hp21⟩ := hQ _ (Finset.mem_filter.mp he).2
                            _ (Finset.mem_filter.mp he₁).2 (fun h => h2 (Sum.inr.inj h))
                          obtain ⟨_, p3, hp3e, hp32⟩ := hQ _ (Finset.mem_filter.mp he).2
                            _ (Finset.mem_filter.mp he₂).2 (fun h => h3 (Sum.inr.inj h))
                          dsimp only at hp21 hp32
                          rw [hz_eq] at hp21; rw [he₂_eq] at hp32
                          rcases Sym2.mem_iff.mp hp10 with rfl | rfl
                          · rcases Sym2.mem_iff.mp hp21 with rfl | rfl
                            · exact Or.inl (sym2_eq_of_mem_of_ne huw hp1e hp2e)
                            · exact Or.inr (Or.inr (sym2_eq_of_mem_of_ne hzu.symm hp1e hp2e))
                          · rcases Sym2.mem_iff.mp hp32 with rfl | rfl
                            · exact Or.inl (sym2_eq_of_mem_of_ne huw hp3e hp1e)
                            · exact Or.inr (Or.inl (sym2_eq_of_mem_of_ne hzw.symm hp1e hp3e))
                  have hcard_le : QE.card ≤ 3 := by
                    calc QE.card = (QE.image (fun e : G.edgeSet => e.1)).card :=
                          (Finset.card_image_of_injective QE Subtype.val_injective).symm
                      _ ≤ ({s(u, w), s(w, z), s(u, z)} : Finset (Sym2 V)).card :=
                          Finset.card_le_card hQE_sub
                      _ ≤ 3 := by
                          calc ({s(u, w), s(w, z), s(u, z)} : Finset (Sym2 V)).card
                              ≤ ({s(w, z), s(u, z)} : Finset (Sym2 V)).card + 1 := Finset.card_insert_le _ _
                            _ ≤ ({s(u, z)} : Finset (Sym2 V)).card + 1 + 1 := by
                                linarith [Finset.card_insert_le s(w, z) {s(u, z)}]
                            _ = 3 := by simp
                  omega
      · by_cases hV1 : QV.card = 1
        · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hV1
          have huQ : Sum.inl u ∈ Q := by
            have : u ∈ QV := by rw [hu]; exact Finset.mem_singleton_self u
            exact (Finset.mem_filter.mp this).2
          have hle : QE.card ≤ G.degree u := by
            rw [← SimpleGraph.card_incidenceFinset_eq_degree]
            refine Finset.card_le_card_of_injOn (fun e : G.edgeSet => e.1) ?_ ?_
            · intro e he
              have heQ : Sum.inr e ∈ Q := (Finset.mem_filter.mp he).2
              have hinc : u ∈ e.1 := hQ _ huQ _ heQ (by simp)
              exact G.mem_incidenceFinset.mpr ⟨e.2, hinc⟩
            · intro e₁ _ e₂ _ h; exact Subtype.ext h
          have hdeg := G.degree_le_maxDegree u
          omega
        · by_cases hV2 : QV.card = 2
          · obtain ⟨u, w, huw, hpair⟩ := Finset.card_eq_two.mp hV2
            have huQV : u ∈ QV := hpair ▸ Finset.mem_insert_self u {w}
            have hwQV : w ∈ QV := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
            have huQ : Sum.inl u ∈ Q := (Finset.mem_filter.mp huQV).2
            have hwQ : Sum.inl w ∈ Q := (Finset.mem_filter.mp hwQV).2
            have hE1 : QE.card ≤ 1 := by
              rw [Finset.card_le_one]
              intro e₁ he₁ e₂ he₂
              have h1u : u ∈ e₁.1 := hQ _ huQ _ (Finset.mem_filter.mp he₁).2 (by simp)
              have h1w : w ∈ e₁.1 := hQ _ hwQ _ (Finset.mem_filter.mp he₁).2 (by simp)
              have h2u : u ∈ e₂.1 := hQ _ huQ _ (Finset.mem_filter.mp he₂).2 (by simp)
              have h2w : w ∈ e₂.1 := hQ _ hwQ _ (Finset.mem_filter.mp he₂).2 (by simp)
              exact Subtype.ext ((sym2_eq_of_mem_of_ne huw h1u h1w).trans
                (sym2_eq_of_mem_of_ne huw h2u h2w).symm)
            omega
          · have hV3 : 3 ≤ QV.card := by omega
            have hE0 : QE = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro e he
              have heQ : Sum.inr e ∈ Q := (Finset.mem_filter.mp he).2
              have hsub : QV ⊆ Finset.univ.filter (fun v : V => v ∈ e.1) := by
                intro v hv
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
                  hQ _ (Finset.mem_filter.mp hv).2 _ heQ (by simp)⟩
              have hle := Finset.card_le_card hsub
              rw [card_endpoints_edge] at hle
              omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < QV.card)
            have hsub : QV ⊆ insert u (G.neighborFinset u) := by
              intro w hw
              by_cases hwu : w = u
              · exact Finset.mem_insert.mpr (Or.inl hwu)
              · refine Finset.mem_insert.mpr (Or.inr ((G.mem_neighborFinset u w).mpr ?_))
                exact hQ _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hw).2
                  (fun h => hwu (Sum.inl.inj h).symm)
            have hle := Finset.card_le_card hsub
            have h1 := Finset.card_insert_le u (G.neighborFinset u)
            rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
            have hdeg := G.degree_le_maxDegree u
            rw [hE0, Finset.card_empty]
            omega
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hle := card_le_omegaTotal G (starClique_isTotalClique G v)
    rw [card_starClique, ← hv] at hle
    exact hle

/-- Star-saturation dual weighting $y^*_v = 1/n$, $y^*_e = 2/n$. -/
def starDual [Nonempty V] : FractionalTotalDual G where
  y := fun x => match x with
    | Sum.inl _ => (1 : ℚ) / (Fintype.card V : ℚ)
    | Sum.inr _ => (2 : ℚ) / (Fintype.card V : ℚ)
  nonneg := fun x => by cases x <;> positivity
  feasible := fun I hI => by
    have hn : (0 : ℚ) < (Fintype.card V : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : (∑ x ∈ I, match x with
        | Sum.inl _ => (1 : ℚ) / (Fintype.card V : ℚ)
        | Sum.inr _ => (2 : ℚ) / (Fintype.card V : ℚ)) =
        (((indepVerts G I).card + 2 * (indepEdges G I).card : ℕ) : ℚ) / (Fintype.card V : ℚ) := by
      have h1 : (∑ x ∈ I, match x with
          | Sum.inl _ => (1 : ℚ) / (Fintype.card V : ℚ)
          | Sum.inr _ => (2 : ℚ) / (Fintype.card V : ℚ)) =
          ∑ x : TotalElem G, if x ∈ I then (match x with
            | Sum.inl _ => (1 : ℚ) / (Fintype.card V : ℚ)
            | Sum.inr _ => (2 : ℚ) / (Fintype.card V : ℚ)) else 0 := by
        rw [← Finset.sum_filter]
        congr 1; ext x; simp
      rw [h1, Fintype.sum_sum_type]
      simp only [indepVerts, indepEdges, Finset.card_filter]
      push_cast
      rw [add_div, Finset.sum_div, Finset.mul_sum, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      · refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [hsum, div_le_one hn]
    exact_mod_cast card_verts_add_two_mul_edges_le G hI

theorem starDual_weight [Nonempty V] :
    (starDual G).dualWeight = 1 + (2 * (G.edgeFinset.card : ℚ)) / (Fintype.card V : ℚ) := by
  have hn : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold FractionalTotalDual.dualWeight starDual
  dsimp only
  rw [Fintype.sum_sum_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_edgeSet_eq_card_edgeFinset]
  field_simp

/-- Theorem 1.1(b), Deficiency Dual Bound: $\chi_f''(G) \ge 1 + 2m/n = \Delta(G) + 1 - \mathrm{def}(G)/n$. -/
theorem deficiency_dual_bound [Nonempty V] (P : FractionalTotalColoring G) :
    1 + (2 * (G.edgeFinset.card : ℚ)) / (Fintype.card V : ℚ) ≤ P.totalWeight ∧
    (G.maxDegree : ℚ) + 1 - (deficiency G : ℚ) / (Fintype.card V : ℚ) ≤ P.totalWeight := by
  have h1 := fractional_weak_duality G P (starDual G)
  rw [starDual_weight] at h1
  have hn : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdef : ((deficiency G : ℚ) + 2 * (G.edgeFinset.card : ℚ)) =
      (Fintype.card V : ℚ) * (G.maxDegree : ℚ) := by
    exact_mod_cast deficiency_add_two_mul_edges G
  have heq : (G.maxDegree : ℚ) + 1 - (deficiency G : ℚ) / (Fintype.card V : ℚ) =
      1 + (2 * (G.edgeFinset.card : ℚ)) / (Fintype.card V : ℚ) := by
    field_simp
    linarith
  exact ⟨h1, heq ▸ h1⟩

/-- For any $r$-regular graph on a nonempty vertex set, $\chi_f''(G) \ge r + 1$. -/
theorem regular_fractional_ge [Nonempty V] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (P : FractionalTotalColoring G) : (r : ℚ) + 1 ≤ P.totalWeight := by
  have h1 := (deficiency_dual_bound G P).1
  have h2m : 2 * G.edgeFinset.card = Fintype.card V * r := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp [hreg.degree_eq]
  have hn : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2mq : 2 * (G.edgeFinset.card : ℚ) = (Fintype.card V : ℚ) * (r : ℚ) := by
    exact_mod_cast h2m
  have heq : 1 + (2 * (G.edgeFinset.card : ℚ)) / (Fintype.card V : ℚ) = (r : ℚ) + 1 := by
    rw [h2mq]
    field_simp
    ring
  linarith

/-- Theorem 1.1(b), Star-Saturated Complementary Slackness: on an $r$-regular graph, a fractional
total coloring achieves weight $r + 1$ iff it covers every element with equality $1$ and is
supported exclusively on star-saturated total matchings. -/
theorem regular_star_saturated_complementary_slackness [Nonempty V] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (P : FractionalTotalColoring G) :
    P.totalWeight = (r : ℚ) + 1 ↔
      (∀ x : TotalElem G, (∑ I : Finset (TotalElem G), if x ∈ I then P.w I else 0) = 1) ∧
      (∀ I : Finset (TotalElem G), P.w I ≠ 0 → IsStarSaturated G I) := by
  have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn : (Fintype.card V : ℚ) ≠ 0 := ne_of_gt hn_pos
  have h2m : 2 * G.edgeFinset.card = Fintype.card V * r := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp [hreg.degree_eq]
  have h2mq : 2 * (G.edgeFinset.card : ℚ) = (Fintype.card V : ℚ) * (r : ℚ) := by
    exact_mod_cast h2m
  have hdual_val : (starDual G).dualWeight = (r : ℚ) + 1 := by
    rw [starDual_weight, h2mq]
    field_simp
    ring
  have hy_pos : ∀ x : TotalElem G, 0 < (starDual G).y x := by
    intro x; cases x <;> dsimp [starDual] <;> positivity
  have hsum_y_eq : ∀ I : Finset (TotalElem G),
      (∑ x ∈ I, (starDual G).y x) =
        (((indepVerts G I).card + 2 * (indepEdges G I).card : ℕ) : ℚ) / (Fintype.card V : ℚ) := by
    intro I
    have h1 : (∑ x ∈ I, (starDual G).y x) =
        ∑ x : TotalElem G, if x ∈ I then (starDual G).y x else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext x; simp
    rw [h1, Fintype.sum_sum_type]
    simp only [starDual, indepVerts, indepEdges, Finset.card_filter]
    push_cast
    rw [add_div, Finset.sum_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    · refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  have hbridge :
      ∑ x : TotalElem G, (starDual G).y x * (∑ I : Finset (TotalElem G), if x ∈ I then P.w I else 0) =
      ∑ I : Finset (TotalElem G), P.w I * (∑ x ∈ I, (starDual G).y x) := by
    calc ∑ x : TotalElem G, (starDual G).y x * (∑ I : Finset (TotalElem G), if x ∈ I then P.w I else 0)
        = ∑ x : TotalElem G, ∑ I : Finset (TotalElem G),
            if x ∈ I then (starDual G).y x * P.w I else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
      _ = ∑ I : Finset (TotalElem G), ∑ x : TotalElem G,
            if x ∈ I then (starDual G).y x * P.w I else 0 := Finset.sum_comm
      _ = ∑ I : Finset (TotalElem G), P.w I * (∑ x ∈ I, (starDual G).y x) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hflt : Finset.univ.filter (fun x : TotalElem G => x ∈ I) = I := by ext x; simp
          rw [hflt]
          refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  constructor
  · intro htot
    have hstep1 : (starDual G).dualWeight ≤
        ∑ x : TotalElem G, (starDual G).y x *
          (∑ I : Finset (TotalElem G), if x ∈ I then P.w I else 0) := by
      refine Finset.sum_le_sum fun x _ => ?_
      simpa using mul_le_mul_of_nonneg_left (P.cover x) (le_of_lt (hy_pos x))
    have hstep2 : ∑ I : Finset (TotalElem G), P.w I * (∑ x ∈ I, (starDual G).y x) ≤ P.totalWeight := by
      refine Finset.sum_le_sum fun I _ => ?_
      by_cases hw : P.w I = 0
      · simp [hw]
      · simpa using mul_le_mul_of_nonneg_left ((starDual G).feasible I (P.support_indep I hw)) (P.nonneg I)
    have heq1 : ∑ x : TotalElem G, (starDual G).y x *
        (∑ I : Finset (TotalElem G), if x ∈ I then P.w I else 0) = (starDual G).dualWeight := by
      linarith
    have heq2 : ∑ I : Finset (TotalElem G), P.w I * (∑ x ∈ I, (starDual G).y x) = P.totalWeight := by
      linarith
    constructor
    · intro x
      have hterm_eq : ∀ z ∈ (Finset.univ : Finset (TotalElem G)),
          (starDual G).y z = (starDual G).y z *
            (∑ I : Finset (TotalElem G), if z ∈ I then P.w I else 0) := by
        have := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (TotalElem G)))
          (f := fun z => (starDual G).y z)
          (g := fun z => (starDual G).y z * (∑ I : Finset (TotalElem G), if z ∈ I then P.w I else 0))
          (fun z _ => by simpa using mul_le_mul_of_nonneg_left (P.cover z) (le_of_lt (hy_pos z)))
        exact this.mp heq1.symm
      have hx := hterm_eq x (Finset.mem_univ x)
      have hyne : (starDual G).y x ≠ 0 := ne_of_gt (hy_pos x)
      have : (starDual G).y x * 1 = (starDual G).y x *
          (∑ I : Finset (TotalElem G), if x ∈ I then P.w I else 0) := by simpa using hx
      exact (mul_left_cancel₀ hyne this).symm
    · intro I hne
      have hI := P.support_indep I hne
      have hterm_eq : ∀ J ∈ (Finset.univ : Finset (Finset (TotalElem G))),
          P.w J * (∑ x ∈ J, (starDual G).y x) = P.w J := by
        have := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Finset (TotalElem G))))
          (f := fun J => P.w J * (∑ x ∈ J, (starDual G).y x))
          (g := fun J => P.w J)
          (fun J _ => by
            by_cases hw : P.w J = 0
            · simp [hw]
            · simpa using mul_le_mul_of_nonneg_left ((starDual G).feasible J (P.support_indep J hw)) (P.nonneg J))
        exact this.mp heq2
      have hJI := hterm_eq I (Finset.mem_univ I)
      have hsum1 : ∑ x ∈ I, (starDual G).y x = 1 :=
        mul_left_cancel₀ hne (by simpa using hJI)
      rw [hsum_y_eq, div_eq_one_iff_eq hn] at hsum1
      exact ⟨hI, by exact_mod_cast hsum1⟩
  · rintro ⟨hcov, hsat⟩
    have h1 : ∑ x : TotalElem G, (starDual G).y x *
        (∑ I : Finset (TotalElem G), if x ∈ I then P.w I else 0) = (r : ℚ) + 1 := by
      simp_rw [hcov, mul_one]
      exact hdual_val
    have h2 : ∑ I : Finset (TotalElem G), P.w I * (∑ x ∈ I, (starDual G).y x) = P.totalWeight := by
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hw : P.w I = 0
      · simp [hw]
      · rw [hsum_y_eq, (hsat I hw).2, div_self hn, mul_one]
    linarith

/-- Chetwynd–Hilton Conformability Theorem: every Type-1 graph is conformable. -/
theorem conformable_of_type1 (ht1 : IsType1 G) : IsConformable G := by
  obtain ⟨f, hf⟩ := ht1
  refine ⟨fun v => f (Sum.inl v), ?_, ?_⟩
  · intro u v hadj
    exact hf (Sum.inl u) (Sum.inl v) hadj
  · have hvsat : ∀ v : V,
        ∑ c : Fin (G.maxDegree + 1), satCount G (colorClass G f c) v = G.degree v + 1 := by
      intro v
      unfold satCount
      rw [Finset.sum_add_distrib]
      have h1 : (∑ c : Fin (G.maxDegree + 1), if Sum.inl v ∈ colorClass G f c then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single (f (Sum.inl v))]
        · simp [colorClass]
        · intro c _ hne; simp [colorClass, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (∑ c : Fin (G.maxDegree + 1),
          ((indepEdges G (colorClass G f c)).filter (fun e : G.edgeSet => v ∈ e.1)).card) =
          G.degree v := by
        simp_rw [Finset.card_filter]
        have hstep : ∀ c : Fin (G.maxDegree + 1),
            (∑ e ∈ indepEdges G (colorClass G f c), if v ∈ e.1 then 1 else 0) =
            ∑ e : G.edgeSet, if f (Sum.inr e) = c ∧ v ∈ e.1 then 1 else 0 := by
          intro c
          rw [indepEdges, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hc : f (Sum.inr e) = c <;> by_cases hv : v ∈ e.1 <;> simp [colorClass, hc, hv]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        have hinner : ∀ e : G.edgeSet,
            (∑ c : Fin (G.maxDegree + 1), if f (Sum.inr e) = c ∧ v ∈ e.1 then 1 else 0) =
            if v ∈ e.1 then 1 else 0 := by
          intro e
          by_cases hv : v ∈ e.1
          · rw [Finset.sum_eq_single (f (Sum.inr e))]
            · simp [hv]
            · intro c _ hne; simp [hv, Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hv]
        simp_rw [hinner]
        rw [← Finset.card_filter]
        have hbij : ((Finset.univ : Finset G.edgeSet).filter (fun e : G.edgeSet => v ∈ e.1)).card =
            (G.incidenceFinset v).card := by
          refine Finset.card_bij (fun (e : G.edgeSet) _ => e.1) ?_ ?_ ?_
          · intro e he; exact G.mem_incidenceFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
          · intro s hs
            rw [G.mem_incidenceFinset] at hs
            exact ⟨⟨s, hs.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩, rfl⟩
        rw [hbij, SimpleGraph.card_incidenceFinset_eq_degree]
      rw [h1, h2, add_comm]
    have hslack_sum : ∑ c : Fin (G.maxDegree + 1),
        (Fintype.card V - ((indepVerts G (colorClass G f c)).card +
          2 * (indepEdges G (colorClass G f c)).card)) = deficiency G := by
      have hle : ∀ c : Fin (G.maxDegree + 1),
          (indepVerts G (colorClass G f c)).card + 2 * (indepEdges G (colorClass G f c)).card ≤
            Fintype.card V :=
        fun c => card_verts_add_two_mul_edges_le G (colorClass_isTotalIndep G hf c)
      have htot : (∑ c : Fin (G.maxDegree + 1),
          ((Fintype.card V - ((indepVerts G (colorClass G f c)).card +
            2 * (indepEdges G (colorClass G f c)).card)) +
          ((indepVerts G (colorClass G f c)).card +
            2 * (indepEdges G (colorClass G f c)).card))) =
          (G.maxDegree + 1) * Fintype.card V := by
        simp_rw [fun c => Nat.sub_add_cancel (hle c)]
        simp
      rw [Finset.sum_add_distrib] at htot
      have hsat_tot : (∑ c : Fin (G.maxDegree + 1),
          ((indepVerts G (colorClass G f c)).card +
            2 * (indepEdges G (colorClass G f c)).card)) =
          Fintype.card V + 2 * G.edgeFinset.card := by
        simp_rw [← sum_satCount G]
        rw [Finset.sum_comm]
        simp_rw [hvsat]
        rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges]
        simp [add_comm]
      have hdef : deficiency G + 2 * G.edgeFinset.card = Fintype.card V * G.maxDegree :=
        deficiency_add_two_mul_edges G
      have hmul : (G.maxDegree + 1) * Fintype.card V = Fintype.card V + Fintype.card V * G.maxDegree := by ring
      omega
    rw [← hslack_sum]
    have hsub : ∀ c : Fin (G.maxDegree + 1),
        (if (Finset.univ.filter (fun v : V => f (Sum.inl v) = c)).card % 2 ≠ Fintype.card V % 2
          then 1 else 0) ≤
        Fintype.card V - ((indepVerts G (colorClass G f c)).card +
          2 * (indepEdges G (colorClass G f c)).card) := by
      intro c
      split_ifs with hpar
      · have hle := card_verts_add_two_mul_edges_le G (colorClass_isTotalIndep G hf c)
        have hSc : (indepVerts G (colorClass G f c)).card =
            (Finset.univ.filter (fun v : V => f (Sum.inl v) = c)).card := by
          congr 1; ext v; simp [indepVerts, colorClass]
        rw [hSc] at hle ⊢
        omega
      · exact Nat.zero_le _
    calc (Finset.univ.filter (fun col : Fin (G.maxDegree + 1) =>
            (Finset.univ.filter (fun v : V => f (Sum.inl v) = col)).card % 2 ≠
              Fintype.card V % 2)).card
        = ∑ c : Fin (G.maxDegree + 1),
            if (Finset.univ.filter (fun v : V => f (Sum.inl v) = c)).card % 2 ≠
                Fintype.card V % 2 then 1 else 0 := by
          rw [Finset.card_filter]
      _ ≤ ∑ c : Fin (G.maxDegree + 1),
            (Fintype.card V - ((indepVerts G (colorClass G f c)).card +
              2 * (indepEdges G (colorClass G f c)).card)) :=
          Finset.sum_le_sum fun c _ => hsub c

end CoreDefs

/-! ## Section 4: Theorem 1.2 (Dense $(n-k)$-Regular Bipartite Bound & $K_{n,n}$ vs. Crown $C\!r_n$) -/

section Theorem12

/-- A simple graph on `Fin n ⊕ Fin n` is bipartite across the `inl`/`inr` parts. -/
def IsBipartiteParts {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) : Prop :=
  ∀ u v : Fin n ⊕ Fin n, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)

/-- Theorem 1.2(a): Every total matching of an $(n-k)$-regular bipartite graph on `Fin n ⊕ Fin n`
satisfies $|I| \le n + k$. -/
theorem regular_bipartite_totalIndep_bound {n k : ℕ} (hk : k ≤ n)
    (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (hbip : IsBipartiteParts G) (hreg : G.IsRegularOfDegree (n - k))
    {I : Finset (TotalElem G)} (hI : IsTotalIndep G I) :
    I.card ≤ n + k := by
  set SA : Finset (Fin n) := Finset.univ.filter (fun a => Sum.inl (Sum.inl a) ∈ I)
  set SB : Finset (Fin n) := Finset.univ.filter (fun b => Sum.inl (Sum.inr b) ∈ I)
  set M := indepEdges G I
  have hS_card : (indepVerts G I).card = SA.card + SB.card := by
    have h1 : (indepVerts G I).card = ∑ v : Fin n ⊕ Fin n, if Sum.inl v ∈ I then 1 else 0 := by
      rw [indepVerts, Finset.card_filter]
    rw [h1, Fintype.sum_sum_type]
    simp only [SA, SB, Finset.card_filter]
  have hM_le_A : M.card ≤ n - SA.card := by
    have hleft : ∀ e ∈ M, ∃ a : Fin n, Sum.inl a ∈ e.1 ∧ a ∉ SA := by
      intro e he
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ x y =>
        rcases hbip x y hes with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · cases x with
          | inl a =>
            refine ⟨a, Sym2.mem_mk_left _ _, ?_⟩
            intro haSA
            exact hI (Sum.inl (Sum.inl a)) (Finset.mem_filter.mp haSA).2
              (Sum.inr ⟨s(Sum.inl a, y), hes⟩) (Finset.mem_filter.mp he).2
              (Sym2.mem_mk_left _ _)
          | inr _ => simp at hx
        · cases y with
          | inl a =>
            refine ⟨a, Sym2.mem_mk_right _ _, ?_⟩
            intro haSA
            exact hI (Sum.inl (Sum.inl a)) (Finset.mem_filter.mp haSA).2
              (Sum.inr ⟨s(x, Sum.inl a), hes⟩) (Finset.mem_filter.mp he).2
              (Sym2.mem_mk_right _ _)
          | inr _ => simp at hy
    classical
    choose fA hfA_mem hfA_not using hleft
    have hcard : M.card ≤ (Finset.univ \ SA).card := by
      by_cases hM0 : M = ∅
      · rw [hM0, Finset.card_empty]; exact Nat.zero_le _
      · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hM0
        refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ M then fA e h else fA e₀ he₀) ?_ ?_
        · intro e he
          rw [Finset.mem_coe] at he ⊢
          simp only [he, ↓reduceDIte, Finset.mem_sdiff]
          exact ⟨Finset.mem_univ _, hfA_not e he⟩
        · intro e₁ he₁ e₂ he₂ heq
          rw [Finset.mem_coe] at he₁ he₂
          simp only [he₁, he₂, ↓reduceDIte] at heq
          by_contra hne
          have h1 : Sum.inr e₁ ∈ I := (Finset.mem_filter.mp he₁).2
          have h2 : Sum.inr e₂ ∈ I := (Finset.mem_filter.mp he₂).2
          have hmem2 : Sum.inl (fA e₁ he₁) ∈ e₂.1 := by rw [heq]; exact hfA_mem e₂ he₂
          exact hI _ h1 _ h2 ⟨hne, Sum.inl (fA e₁ he₁), hfA_mem e₁ he₁, hmem2⟩
    simpa [Finset.card_sdiff, Finset.subset_univ] using hcard
  have hM_le_B : M.card ≤ n - SB.card := by
    have hright : ∀ e ∈ M, ∃ b : Fin n, Sum.inr b ∈ e.1 ∧ b ∉ SB := by
      intro e he
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ x y =>
        rcases hbip x y hes with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · cases y with
          | inr b =>
            refine ⟨b, Sym2.mem_mk_right _ _, ?_⟩
            intro hbSB
            exact hI (Sum.inl (Sum.inr b)) (Finset.mem_filter.mp hbSB).2
              (Sum.inr ⟨s(x, Sum.inr b), hes⟩) (Finset.mem_filter.mp he).2
              (Sym2.mem_mk_right _ _)
          | inl _ => simp at hy
        · cases x with
          | inr b =>
            refine ⟨b, Sym2.mem_mk_left _ _, ?_⟩
            intro hbSB
            exact hI (Sum.inl (Sum.inr b)) (Finset.mem_filter.mp hbSB).2
              (Sum.inr ⟨s(Sum.inr b, y), hes⟩) (Finset.mem_filter.mp he).2
              (Sym2.mem_mk_left _ _)
          | inl _ => simp at hx
    classical
    choose fB hfB_mem hfB_not using hright
    have hcard : M.card ≤ (Finset.univ \ SB).card := by
      by_cases hM0 : M = ∅
      · rw [hM0, Finset.card_empty]; exact Nat.zero_le _
      · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hM0
        refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ M then fB e h else fB e₀ he₀) ?_ ?_
        · intro e he
          rw [Finset.mem_coe] at he ⊢
          simp only [he, ↓reduceDIte, Finset.mem_sdiff]
          exact ⟨Finset.mem_univ _, hfB_not e he⟩
        · intro e₁ he₁ e₂ he₂ heq
          rw [Finset.mem_coe] at he₁ he₂
          simp only [he₁, he₂, ↓reduceDIte] at heq
          by_contra hne
          have h1 : Sum.inr e₁ ∈ I := (Finset.mem_filter.mp he₁).2
          have h2 : Sum.inr e₂ ∈ I := (Finset.mem_filter.mp he₂).2
          have hmem2 : Sum.inr (fB e₁ he₁) ∈ e₂.1 := by rw [heq]; exact hfB_mem e₂ he₂
          exact hI _ h1 _ h2 ⟨hne, Sum.inr (fB e₁ he₁), hfB_mem e₁ he₁, hmem2⟩
    simpa [Finset.card_sdiff, Finset.subset_univ] using hcard
  have hSA_le : SA.card ≤ n := by simpa using Finset.card_le_univ SA
  have hSB_le : SB.card ≤ n := by simpa using Finset.card_le_univ SB
  rw [card_eq_indepVerts_add_indepEdges, hS_card]
  by_cases hA0 : SA.card = 0
  · change SA.card + SB.card + M.card ≤ n + k
    omega
  · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hA0)
    let NB : Finset (Fin n) := Finset.univ.filter (fun b => G.Adj (Sum.inl a₀) (Sum.inr b))
    have hNB_card : NB.card = n - k := by
      have hbij : NB.card = (G.neighborFinset (Sum.inl a₀)).card := by
        refine Finset.card_bij (fun b _ => Sum.inr b) ?_ ?_ ?_
        · intro b hb; exact (G.mem_neighborFinset (Sum.inl a₀) (Sum.inr b)).mpr (Finset.mem_filter.mp hb).2
        · intro b₁ _ b₂ _ h; exact Sum.inr.inj h
        · intro v hv
          have hadj := (G.mem_neighborFinset (Sum.inl a₀) v).mp hv
          cases v with
          | inl a =>
            rcases hbip _ _ hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
          | inr b =>
            exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hadj⟩, rfl⟩
      rw [hbij, SimpleGraph.card_neighborFinset_eq_degree, hreg (Sum.inl a₀)]
    have hdisj : Disjoint SB NB := by
      rw [Finset.disjoint_left]
      intro b hbSB hbNB
      exact hI (Sum.inl (Sum.inl a₀)) (Finset.mem_filter.mp ha₀).2
        (Sum.inl (Sum.inr b)) (Finset.mem_filter.mp hbSB).2
        (Finset.mem_filter.mp hbNB).2
    have hsum_le : SB.card + NB.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa using Finset.card_le_univ (SB ∪ NB)
    change SA.card + SB.card + M.card ≤ n + k
    omega

/-- Theorem 1.2(a), Fractional Bound: $\chi_f''(G) \ge \frac{n(n-k+2)}{n+k}$ for every
$(n-k)$-regular bipartite graph on `Fin n ⊕ Fin n` ($n \ge 1, k \le n$). -/
theorem regular_bipartite_fractional_bound {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (hbip : IsBipartiteParts G) (hreg : G.IsRegularOfDegree (n - k))
    (P : FractionalTotalColoring G) :
    ((n * (n - k + 2) : ℕ) : ℚ) / ((n + k : ℕ) : ℚ) ≤ P.totalWeight := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have halpha_le : alphaTotal G ≤ n + k :=
    alphaTotal_le_of_forall G (fun I hI => regular_bipartite_totalIndep_bound hk G hbip hreg hI)
  have halpha_pos : (0 : ℚ) < (alphaTotal G : ℚ) := Nat.cast_pos.mpr (alphaTotal_pos G)
  have hV : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; ring
  have h2m : 2 * G.edgeFinset.card = 2 * (n * (n - k)) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, hV]
    ring
  have hE : G.edgeFinset.card = n * (n - k) := by omega
  have htot : Fintype.card (Fin n ⊕ Fin n) + G.edgeFinset.card = n * (n - k + 2) := by
    rw [hV, hE]; ring
  have hlb := fractional_ge_card_div_alpha G P
  have hstep : ((n * (n - k + 2) : ℕ) : ℚ) / ((n + k : ℕ) : ℚ) ≤
      ((Fintype.card (Fin n ⊕ Fin n) + G.edgeFinset.card : ℚ) / (alphaTotal G : ℚ)) := by
    have hnum : (Fintype.card (Fin n ⊕ Fin n) + G.edgeFinset.card : ℚ) =
        ((n * (n - k + 2) : ℕ) : ℚ) := by exact_mod_cast htot
    rw [hnum]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) halpha_pos (by exact_mod_cast halpha_le)
  exact le_trans hstep hlb

theorem CompleteBipartite_symm (n : ℕ) :
    Symmetric (fun u v : Fin n ⊕ Fin n => (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) := by
  intro u v h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]

theorem CompleteBipartite_loopless (n : ℕ) :
    Std.Irrefl (fun u v : Fin n ⊕ Fin n => (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) :=
  ⟨by rintro (a | b) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp at h1 h2⟩

/-- Complete bipartite graph $K_{n,n}$ on `Fin n ⊕ Fin n`. -/
def CompleteBipartite (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨CompleteBipartite_symm n⟩
  loopless := CompleteBipartite_loopless n

instance instDecidableRelCompleteBipartite (n : ℕ) : DecidableRel (CompleteBipartite n).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))

theorem completeBipartite_isBipartiteParts (n : ℕ) : IsBipartiteParts (CompleteBipartite n) :=
  fun _ _ h => h

/-- Variable-modulus additive cancellation: $(a + b) \bmod n = (a + c) \bmod n$ with $b, c < n$ forces $b = c$. -/
theorem nat_mod_add_cancel_left {n a b c : ℕ} (hb : b < n) (hc : c < n)
    (h : (a + b) % n = (a + c) % n) : b = c := by
  have h1 := Nat.div_add_mod (a + b) n
  have h2 := Nat.div_add_mod (a + c) n
  by_cases hq : (a + b) / n = (a + c) / n
  · rw [hq, h] at h1; omega
  · by_cases hlt : (a + b) / n < (a + c) / n
    · have : n * ((a + b) / n + 1) ≤ n * ((a + c) / n) := Nat.mul_le_mul_left n hlt
      have : n * ((a + b) / n) + n ≤ n * ((a + c) / n) := by linarith
      omega
    · have hgt : (a + c) / n < (a + b) / n := by omega
      have : n * ((a + c) / n + 1) ≤ n * ((a + b) / n) := Nat.mul_le_mul_left n hgt
      have : n * ((a + c) / n) + n ≤ n * ((a + b) / n) := by linarith
      omega

/-- Variable-modulus doubling injectivity modulo an odd modulus $m$. -/
theorem nat_two_mul_mod_odd_inj {m a b : ℕ} (hodd : m % 2 = 1) (ha : a < m) (hb : b < m)
    (h : (2 * a) % m = (2 * b) % m) : a = b := by
  have h1 := Nat.div_add_mod (2 * a) m
  have h2 := Nat.div_add_mod (2 * b) m
  have hq1 : (2 * a) / m ≤ 1 := by
    by_contra hge
    have : 2 ≤ (2 * a) / m := by omega
    have : m * 2 ≤ m * ((2 * a) / m) := Nat.mul_le_mul_left m this
    omega
  have hq2 : (2 * b) / m ≤ 1 := by
    by_contra hge
    have : 2 ≤ (2 * b) / m := by omega
    have : m * 2 ≤ m * ((2 * b) / m) := Nat.mul_le_mul_left m this
    omega
  by_cases hq : (2 * a) / m = (2 * b) / m
  · rw [hq, h] at h1; omega
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq1 with h0 | h1' <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq2 with h0' | h1''
    · exact absurd (h0.trans h0'.symm) hq
    · rw [h0, mul_zero, zero_add, h] at h1; rw [h1'', mul_one] at h2; omega
    · rw [h1', mul_one, h] at h1; rw [h0', mul_zero, zero_add] at h2; omega
    · exact absurd (h1'.trans h1''.symm) hq

theorem nat_succ_mod_ne_self {m a : ℕ} (hm : 2 ≤ m) (ha : a < m) : (a + 1) % m ≠ a := by
  by_cases hlt : a + 1 < m
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have : a + 1 = m := by omega
    rw [this, Nat.mod_self]; omega

theorem completeBipartite_isRegularOfDegree (n : ℕ) :
    (CompleteBipartite n).IsRegularOfDegree n := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | inl a =>
    have hset : (CompleteBipartite n).neighborFinset (Sum.inl a) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (x | y)
      · rw [SimpleGraph.mem_neighborFinset]; simp [CompleteBipartite]
      · rw [SimpleGraph.mem_neighborFinset]; simp [CompleteBipartite]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  | inr b =>
    have hset : (CompleteBipartite n).neighborFinset (Sum.inr b) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (x | y)
      · rw [SimpleGraph.mem_neighborFinset]; simp [CompleteBipartite]
      · rw [SimpleGraph.mem_neighborFinset]; simp [CompleteBipartite]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem completeBipartite_maxDegree {n : ℕ} (hn : 1 ≤ n) :
    (CompleteBipartite n).maxDegree = n := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  exact (completeBipartite_isRegularOfDegree n).maxDegree_eq

/-- Theorem 1.2(b.1): $\chi_f''(K_{n,n}) \ge n + 2$ for all $n \ge 1$. -/
theorem completeBipartite_fractional_ge {n : ℕ} (hn : 1 ≤ n)
    (P : FractionalTotalColoring (CompleteBipartite n)) :
    (n : ℚ) + 2 ≤ P.totalWeight := by
  have h := regular_bipartite_fractional_bound hn (Nat.zero_le n) (CompleteBipartite n)
    (completeBipartite_isBipartiteParts n)
    (by simpa using completeBipartite_isRegularOfDegree n) P
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have heq : (((n * (n - 0 + 2) : ℕ) : ℚ) / ((n + 0 : ℕ) : ℚ)) = (n : ℚ) + 2 := by
    simp only [Nat.sub_zero, Nat.add_zero]
    push_cast
    field_simp
  rwa [heq] at h

/-- Theorem 1.2(b.1): $\chi''(K_{n,n}) = n + 2$ (Type 2) for all $n \ge 1$. -/
theorem completeBipartite_isType2 {n : ℕ} (hn : 1 ≤ n) :
    IsType2 (CompleteBipartite n) := by
  rw [IsType2, completeBipartite_maxDegree hn]
  constructor
  · intro ⟨f, hf⟩
    have hle := completeBipartite_fractional_ge hn
      (FractionalTotalColoring.ofProperTotalColoring _ hf)
    rw [FractionalTotalColoring.totalWeight_ofProperTotalColoring] at hle
    push_cast at hle
    linarith
  · let edgeVal : (CompleteBipartite n).edgeSet → Fin (n + 2) := fun ⟨es, _⟩ =>
      Sym2.lift ⟨fun x y => match x, y with
        | Sum.inl a, Sum.inr b => ⟨(a.val + b.val) % n, by have := Nat.mod_lt (a.val + b.val) (by omega : 0 < n); omega⟩
        | Sum.inr b, Sum.inl a => ⟨(a.val + b.val) % n, by have := Nat.mod_lt (a.val + b.val) (by omega : 0 < n); omega⟩
        | _, _ => ⟨0, by omega⟩,
        by rintro (a | b) (c | d) <;> rfl⟩ es
    refine ⟨fun x => match x with
      | Sum.inl (Sum.inl _) => ⟨n, by omega⟩
      | Sum.inl (Sum.inr _) => ⟨n + 1, by omega⟩
      | Sum.inr e => edgeVal e, ?_⟩
    intro x y hadj
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        cases u <;> cases v <;> simp [TotalGraph, totalAdj, CompleteBipartite, Fin.ext_iff] at hadj ⊢
      | inr e =>
        rcases e with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ a b =>
          cases a with
          | inl a' =>
            cases b with
            | inl _ => simp [CompleteBipartite] at hes
            | inr b' =>
              cases u <;> simp [edgeVal, Fin.ext_iff] <;>
                have := Nat.mod_lt (a'.val + b'.val) (by omega : 0 < n) <;> omega
          | inr b' =>
            cases b with
            | inr _ => simp [CompleteBipartite] at hes
            | inl a' =>
              cases u <;> simp [edgeVal, Fin.ext_iff] <;>
                have := Nat.mod_lt (a'.val + b'.val) (by omega : 0 < n) <;> omega
    | inr e₁ =>
      cases y with
      | inl u =>
        rcases e₁ with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ a b =>
          cases a with
          | inl a' =>
            cases b with
            | inl _ => simp [CompleteBipartite] at hes
            | inr b' =>
              cases u <;> simp [edgeVal, Fin.ext_iff] <;>
                have := Nat.mod_lt (a'.val + b'.val) (by omega : 0 < n) <;> omega
          | inr b' =>
            cases b with
            | inr _ => simp [CompleteBipartite] at hes
            | inl a' =>
              cases u <;> simp [edgeVal, Fin.ext_iff] <;>
                have := Nat.mod_lt (a'.val + b'.val) (by omega : 0 < n) <;> omega
      | inr e₂ =>
        obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
        rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
        induction es₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction es₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have hmod : ∀ i j₁ j₂ : Fin n, j₁ ≠ j₂ → (i.val + j₁.val) % n ≠ (i.val + j₂.val) % n :=
              fun i j₁ j₂ hneq hmeq => hneq (Fin.ext (nat_mod_add_cancel_left j₁.isLt j₂.isLt hmeq))
            cases a₁ with
            | inl p₁ =>
              cases b₁ with
              | inl _ => simp [CompleteBipartite] at hes₁
              | inr q₁ =>
                cases a₂ with
                | inl p₂ =>
                  cases b₂ with
                  | inl _ => simp [CompleteBipartite] at hes₂
                  | inr q₂ =>
                    simp only [Sym2.mem_iff] at hv₁ hv₂
                    intro hcol
                    have hv := congrArg Fin.val hcol
                    simp only [edgeVal, Sym2.lift_mk] at hv
                    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> try cases h
                    · exact hmod p₁ q₁ q₂ (fun hq => hne (by subst hq; rfl)) hv
                    · exact hmod q₁ p₁ p₂ (fun hp => hne (by subst hp; rfl))
                        (by simpa [add_comm] using hv)
                | inr q₂ =>
                  cases b₂ with
                  | inr _ => simp [CompleteBipartite] at hes₂
                  | inl p₂ =>
                    simp only [Sym2.mem_iff] at hv₁ hv₂
                    intro hcol
                    have hv := congrArg Fin.val hcol
                    simp only [edgeVal, Sym2.lift_mk] at hv
                    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> try cases h
                    · exact hmod p₁ q₁ q₂ (fun hq => hne (by subst hq; exact Subtype.ext Sym2.eq_swap)) hv
                    · exact hmod q₁ p₁ p₂ (fun hp => hne (by subst hp; exact Subtype.ext Sym2.eq_swap))
                        (by simpa [add_comm] using hv)
            | inr q₁ =>
              cases b₁ with
              | inr _ => simp [CompleteBipartite] at hes₁
              | inl p₁ =>
                cases a₂ with
                | inl p₂ =>
                  cases b₂ with
                  | inl _ => simp [CompleteBipartite] at hes₂
                  | inr q₂ =>
                    simp only [Sym2.mem_iff] at hv₁ hv₂
                    intro hcol
                    have hv := congrArg Fin.val hcol
                    simp only [edgeVal, Sym2.lift_mk] at hv
                    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> try cases h
                    · exact hmod q₁ p₁ p₂ (fun hp => hne (by subst hp; exact Subtype.ext Sym2.eq_swap))
                        (by simpa [add_comm] using hv)
                    · exact hmod p₁ q₁ q₂ (fun hq => hne (by subst hq; exact Subtype.ext Sym2.eq_swap)) hv
                | inr q₂ =>
                  cases b₂ with
                  | inr _ => simp [CompleteBipartite] at hes₂
                  | inl p₂ =>
                    simp only [Sym2.mem_iff] at hv₁ hv₂
                    intro hcol
                    have hv := congrArg Fin.val hcol
                    simp only [edgeVal, Sym2.lift_mk] at hv
                    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> try cases h
                    · exact hmod q₁ p₁ p₂ (fun hp => hne (by subst hp; rfl))
                        (by simpa [add_comm] using hv)
                    · exact hmod p₁ q₁ q₂ (fun hq => hne (by subst hq; rfl)) hv

theorem CrownGraph_symm (n : ℕ) :
    Std.Symm (fun u v : Fin n ⊕ Fin n =>
      Sum.casesOn u (fun i => Sum.casesOn v (fun _ => False) (fun j => i ≠ j))
        (fun j => Sum.casesOn v (fun i => i ≠ j) (fun _ => False))) :=
  ⟨by rintro (i | j) (k | l) h <;> exact h⟩

theorem CrownGraph_loopless (n : ℕ) :
    Std.Irrefl (fun u v : Fin n ⊕ Fin n =>
      Sum.casesOn u (fun i => Sum.casesOn v (fun _ => False) (fun j => i ≠ j))
        (fun j => Sum.casesOn v (fun i => i ≠ j) (fun _ => False))) :=
  ⟨by rintro (i | j) h <;> exact h⟩

/-- Crown graph $C\!r_n = K_{n,n} - nK_2$ on `Fin n ⊕ Fin n`. -/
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

theorem crownGraph_isBipartiteParts (n : ℕ) : IsBipartiteParts (CrownGraph n) := by
  rintro (i | j) (k | l) h <;> simp [CrownGraph] at h ⊢

theorem crownGraph_isRegularOfDegree {n : ℕ} (_hn : 1 ≤ n) :
    (CrownGraph n).IsRegularOfDegree (n - 1) := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | inl i =>
    have hset : (CrownGraph n).neighborFinset (Sum.inl i) =
        (Finset.univ.erase i).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (x | y)
      · rw [SimpleGraph.mem_neighborFinset]; simp [CrownGraph]
      · rw [SimpleGraph.mem_neighborFinset]; simp [CrownGraph, ne_comm]
    rw [hset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  | inr j =>
    have hset : (CrownGraph n).neighborFinset (Sum.inr j) =
        (Finset.univ.erase j).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (x | y)
      · rw [SimpleGraph.mem_neighborFinset]; simp [CrownGraph]
      · rw [SimpleGraph.mem_neighborFinset]; simp [CrownGraph]
    rw [hset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]

theorem crownGraph_maxDegree {n : ℕ} (hn : 1 ≤ n) :
    (CrownGraph n).maxDegree = n - 1 := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  exact (crownGraph_isRegularOfDegree hn).maxDegree_eq

/-- Theorem 1.2(b.2) base case $n = 2$: $C\!r_2 \cong 2K_2$ has $\omega(T(C\!r_2)) = 3$ and is Type 2. -/
theorem crownGraph_two_isType2 : IsType2 (CrownGraph 2) := by
  have hΔ : (CrownGraph 2).maxDegree = 1 := crownGraph_maxDegree (by omega)
  rw [IsType2, hΔ]
  constructor
  · intro hcol
    have hle := omegaTotal_le_of_totalColoring (CrownGraph 2) hcol
    have hom := omegaTotal_eq_three_of_maxDegree_eq_one (CrownGraph 2) hΔ
    omega
  · refine ⟨fun x => match x with
      | Sum.inl (Sum.inl _) => ⟨0, by omega⟩
      | Sum.inl (Sum.inr _) => ⟨1, by omega⟩
      | Sum.inr _ => ⟨2, by omega⟩, ?_⟩
    intro x y hadj
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        cases u <;> cases v <;> simp [TotalGraph, totalAdj, CrownGraph, Fin.ext_iff] at hadj ⊢
      | inr e =>
        cases u <;> simp
    | inr e₁ =>
      cases y with
      | inl u =>
        cases u <;> simp
      | inr e₂ =>
        obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
        have hdeg : (CrownGraph 2).degree v = 1 := crownGraph_isRegularOfDegree (by omega) v
        have h1 : e₁.1 ∈ (CrownGraph 2).incidenceFinset v :=
          (CrownGraph 2).mem_incidenceFinset.mpr ⟨e₁.2, hv₁⟩
        have h2 : e₂.1 ∈ (CrownGraph 2).incidenceFinset v :=
          (CrownGraph 2).mem_incidenceFinset.mpr ⟨e₂.2, hv₂⟩
        have hcard1 : ((CrownGraph 2).incidenceFinset v).card = 1 := by
          rw [SimpleGraph.card_incidenceFinset_eq_degree, hdeg]
        exact absurd (Subtype.ext (Finset.card_le_one.mp (le_of_eq hcard1) e₁.1 h1 e₂.1 h2)) hne

/-- Closed-form idempotent Latin square of order $n \ge 3$:
- Odd $n = 2q + 1$: $L_{i,j} = (q + 1)(i + j) \bmod n$.
- Even $n = 2q \ge 4$: superdiagonal transversal prolongation of order $m = 2q - 1$. -/
def idempotentLatin (n : ℕ) (hn : 3 ≤ n) (i j : Fin n) : Fin n :=
  if n % 2 = 1 then
    ⟨(((n + 1) / 2) * (i.val + j.val)) % n, Nat.mod_lt _ (by omega)⟩
  else
    let m := n - 1
    let q := n / 2
    if i.val = m ∧ j.val = m then ⟨m, by omega⟩
    else if i.val = m then ⟨(q * ((j.val + m - 1) % m + j.val)) % m, by
      have := Nat.mod_lt (q * ((j.val + m - 1) % m + j.val)) (by omega : 0 < m); omega⟩
    else if j.val = m then ⟨(q * (i.val + (i.val + 1) % m)) % m, by
      have := Nat.mod_lt (q * (i.val + (i.val + 1) % m)) (by omega : 0 < m); omega⟩
    else if j.val = (i.val + 1) % m then ⟨m, by omega⟩
    else ⟨(q * (i.val + j.val)) % m, by
      have := Nat.mod_lt (q * (i.val + j.val)) (by omega : 0 < m); omega⟩

private theorem odd_half_mul_eq {m q a b : ℕ} (hm : m = 2 * q - 1) (hq : 2 ≤ q)
    (ha : a < m) (hb : b < m) (h : (q * a) % m = (q * b) % m) : a = b := by
  have h2q : (2 * q) % m = 1 := by
    have : 2 * q = m + 1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmul : (2 * (q * a)) % m = (2 * (q * b)) % m := by
    rw [Nat.mul_mod, h, ← Nat.mul_mod]
  have ha' : (2 * (q * a)) % m = a := by
    rw [← mul_assoc, Nat.mul_mod, h2q, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt ha]
  have hb' : (2 * (q * b)) % m = b := by
    rw [← mul_assoc, Nat.mul_mod, h2q, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hb]
  omega

private theorem odd_half_two_mul {m q a : ℕ} (hm : m = 2 * q - 1) (hq : 2 ≤ q) (ha : a < m) :
    (q * (a + a)) % m = a := by
  have h2q : (2 * q) % m = 1 := by
    have : 2 * q = m + 1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have : q * (a + a) = (2 * q) * a := by ring
  rw [this, Nat.mul_mod, h2q, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt ha]

theorem idempotentLatin_diag {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    idempotentLatin n hn i i = i := by
  unfold idempotentLatin
  dsimp only
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte]
    apply Fin.ext; dsimp only
    exact odd_half_two_mul (q := (n + 1) / 2) (by omega) (by omega) i.isLt
  · simp only [hodd, ↓reduceIte]
    have hi := i.isLt
    by_cases him : i.val = n - 1
    · simp only [him, and_self, ↓reduceIte]; exact Fin.ext him.symm
    · have hlt : i.val < n - 1 := by omega
      have hns : i.val ≠ (i.val + 1) % (n - 1) := (nat_succ_mod_ne_self (by omega) hlt).symm
      simp only [him, and_self, hns, ↓reduceIte]
      apply Fin.ext; dsimp only
      exact odd_half_two_mul (q := n / 2) (by omega) (by omega) hlt

theorem idempotentLatin_row_inj {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    Function.Injective (fun j => idempotentLatin n hn i j) := by
  intro j₁ j₂ heq
  have hval := congrArg Fin.val heq
  unfold idempotentLatin at hval
  dsimp only at hval
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte] at hval
    apply Fin.ext
    have hmod : (i.val + j₁.val) % n = (i.val + j₂.val) % n := by
      have h1 : (((n + 1) / 2) * ((i.val + j₁.val) % n)) % n =
          (((n + 1) / 2) * ((i.val + j₂.val) % n)) % n := by
        simpa [Nat.mul_mod] using hval
      exact odd_half_mul_eq (q := (n + 1) / 2) (by omega) (by omega)
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
    exact nat_mod_add_cancel_left j₁.isLt j₂.isLt hmod
  · simp only [hodd, ↓reduceIte] at hval
    have hm_eq : n - 1 = 2 * (n / 2) - 1 := by omega
    have hq2 : 2 ≤ n / 2 := by omega
    have hm3 : 3 ≤ n - 1 := by omega
    have hm_odd : (n - 1) % 2 = 1 := by omega
    have hlt_m : ∀ x : ℕ, ((n / 2) * x) % (n - 1) < n - 1 := fun x => Nat.mod_lt _ (by omega)
    apply Fin.ext
    by_cases him : i.val = n - 1
    · by_cases hj1m : j₁.val = n - 1 <;> by_cases hj2m : j₂.val = n - 1
      · omega
      · simp only [him, hj1m, hj2m, and_self, and_false, ↓reduceIte] at hval
        exact absurd hval (ne_of_gt (hlt_m _))
      · simp only [him, hj1m, hj2m, and_self, and_false, ↓reduceIte] at hval
        exact absurd hval.symm (ne_of_gt (hlt_m _))
      · simp only [him, hj1m, hj2m, and_false, ↓reduceIte] at hval
        have h1 : ((n / 2) * (((j₁.val + (n - 1) - 1) % (n - 1) + j₁.val) % (n - 1))) % (n - 1) =
            ((n / 2) * (((j₂.val + (n - 1) - 1) % (n - 1) + j₂.val) % (n - 1))) % (n - 1) := by
          simpa [Nat.mul_mod] using hval
        have h2 := odd_half_mul_eq hm_eq hq2 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
        have hlt1 : j₁.val < n - 1 := by have := j₁.isLt; omega
        have hlt2 : j₂.val < n - 1 := by have := j₂.isLt; omega
        have hdoub : ∀ x < n - 1, ((x + (n - 1) - 1) % (n - 1) + x) % (n - 1) =
            (2 * x + (n - 2)) % (n - 1) := by
          intro x hx
          by_cases hx0 : x = 0
          · subst hx0
            have h1' : (0 + (n - 1) - 1) = n - 2 := by omega
            rw [h1', Nat.mod_eq_of_lt (by omega : n - 2 < n - 1)]
            simp
          · have : (x + (n - 1) - 1) % (n - 1) = x - 1 := by
              have hsub : x + (n - 1) - 1 = (x - 1) + (n - 1) := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this]
            have hsub2 : 2 * x + (n - 2) = (x - 1 + x) + (n - 1) := by omega
            rw [hsub2, Nat.add_mod_right]
        rw [hdoub _ hlt1, hdoub _ hlt2] at h2
        have h2add : ((n - 2) + (2 * j₁.val) % (n - 1)) % (n - 1) =
            ((n - 2) + (2 * j₂.val) % (n - 1)) % (n - 1) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_comm (n - 2),
              Nat.add_mod (n - 2), Nat.mod_mod, ← Nat.add_mod, add_comm (n - 2)]
          exact h2
        have h2mod := nat_mod_add_cancel_left (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h2add
        exact nat_two_mul_mod_odd_inj hm_odd hlt1 hlt2 h2mod
    · have hi_lt : i.val < n - 1 := by have := i.isLt; omega
      have hsucc_lt : (i.val + 1) % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
      by_cases hj1m : j₁.val = n - 1 <;> by_cases hj2m : j₂.val = n - 1
      · omega
      · by_cases hj2s : j₂.val = (i.val + 1) % (n - 1)
        · simp only [him, hj1m, hj2m, false_and, ↓reduceIte] at hval
          simp only [hj2s, ↓reduceIte] at hval
          exact absurd hval.symm (ne_of_gt (hlt_m _))
        · simp only [him, hj1m, hj2m, hj2s, false_and, ↓reduceIte] at hval
          have h1 : ((n / 2) * ((i.val + (i.val + 1) % (n - 1)) % (n - 1))) % (n - 1) =
              ((n / 2) * ((i.val + j₂.val) % (n - 1))) % (n - 1) := by
            simpa [Nat.mul_mod] using hval
          have h2 := odd_half_mul_eq hm_eq hq2 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
          have hlt2 : j₂.val < n - 1 := by have := j₂.isLt; omega
          exact absurd (nat_mod_add_cancel_left hlt2 hsucc_lt h2.symm) hj2s
      · by_cases hj1s : j₁.val = (i.val + 1) % (n - 1)
        · simp only [him, hj1m, hj2m, false_and, ↓reduceIte] at hval
          simp only [hj1s, ↓reduceIte] at hval
          exact absurd hval (ne_of_gt (hlt_m _))
        · simp only [him, hj1m, hj2m, hj1s, false_and, ↓reduceIte] at hval
          have h1 : ((n / 2) * ((i.val + j₁.val) % (n - 1))) % (n - 1) =
              ((n / 2) * ((i.val + (i.val + 1) % (n - 1)) % (n - 1))) % (n - 1) := by
            simpa [Nat.mul_mod] using hval
          have h2 := odd_half_mul_eq hm_eq hq2 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
          have hlt1 : j₁.val < n - 1 := by have := j₁.isLt; omega
          exact absurd (nat_mod_add_cancel_left hlt1 hsucc_lt h2) hj1s
      · by_cases hj1s : j₁.val = (i.val + 1) % (n - 1) <;> by_cases hj2s : j₂.val = (i.val + 1) % (n - 1)
        · omega
        · simp only [him, hj1m, hj2m, false_and, ↓reduceIte] at hval
          simp only [hj1s, hj2s, ↓reduceIte] at hval
          exact absurd hval (ne_of_gt (hlt_m _))
        · simp only [him, hj1m, hj2m, false_and, ↓reduceIte] at hval
          simp only [hj1s, hj2s, ↓reduceIte] at hval
          exact absurd hval.symm (ne_of_gt (hlt_m _))
        · simp only [him, hj1m, hj2m, hj1s, hj2s, false_and, ↓reduceIte] at hval
          have h1 : ((n / 2) * ((i.val + j₁.val) % (n - 1))) % (n - 1) =
              ((n / 2) * ((i.val + j₂.val) % (n - 1))) % (n - 1) := by
            simpa [Nat.mul_mod] using hval
          have h2 := odd_half_mul_eq hm_eq hq2 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
          have hlt1 : j₁.val < n - 1 := by have := j₁.isLt; omega
          have hlt2 : j₂.val < n - 1 := by have := j₂.isLt; omega
          exact nat_mod_add_cancel_left hlt1 hlt2 h2

theorem idempotentLatin_col_inj {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    Function.Injective (fun i => idempotentLatin n hn i j) := by
  intro i₁ i₂ heq
  have hval := congrArg Fin.val heq
  unfold idempotentLatin at hval
  dsimp only at hval
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte] at hval
    apply Fin.ext
    have hmod : (j.val + i₁.val) % n = (j.val + i₂.val) % n := by
      have h1 : (((n + 1) / 2) * ((i₁.val + j.val) % n)) % n =
          (((n + 1) / 2) * ((i₂.val + j.val) % n)) % n := by
        simpa [Nat.mul_mod] using hval
      have h2 := odd_half_mul_eq (q := (n + 1) / 2) (by omega) (by omega)
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
      simpa [add_comm] using h2
    exact nat_mod_add_cancel_left i₁.isLt i₂.isLt hmod
  · simp only [hodd, ↓reduceIte] at hval
    have hm_eq : n - 1 = 2 * (n / 2) - 1 := by omega
    have hq2 : 2 ≤ n / 2 := by omega
    have hm3 : 3 ≤ n - 1 := by omega
    have hm_odd : (n - 1) % 2 = 1 := by omega
    have hlt_m : ∀ x : ℕ, ((n / 2) * x) % (n - 1) < n - 1 := fun x => Nat.mod_lt _ (by omega)
    apply Fin.ext
    by_cases hjm : j.val = n - 1
    · by_cases hi1m : i₁.val = n - 1 <;> by_cases hi2m : i₂.val = n - 1
      · omega
      · simp only [hjm, hi1m, hi2m, and_self, false_and, ↓reduceIte] at hval
        exact absurd hval (ne_of_gt (hlt_m _))
      · simp only [hjm, hi1m, hi2m, and_self, false_and, ↓reduceIte] at hval
        exact absurd hval.symm (ne_of_gt (hlt_m _))
      · simp only [hjm, hi1m, hi2m, false_and, ↓reduceIte] at hval
        have h1 : ((n / 2) * ((i₁.val + (i₁.val + 1) % (n - 1)) % (n - 1))) % (n - 1) =
            ((n / 2) * ((i₂.val + (i₂.val + 1) % (n - 1)) % (n - 1))) % (n - 1) := by
          simpa [Nat.mul_mod] using hval
        have h2 := odd_half_mul_eq hm_eq hq2 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
        have hlt1 : i₁.val < n - 1 := by have := i₁.isLt; omega
        have hlt2 : i₂.val < n - 1 := by have := i₂.isLt; omega
        have hdoub : ∀ x < n - 1, (x + (x + 1) % (n - 1)) % (n - 1) = (1 + (2 * x) % (n - 1)) % (n - 1) := by
          intro x _
          rw [Nat.add_mod x, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod 1, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [hdoub _ hlt1, hdoub _ hlt2] at h2
        have h2mod := nat_mod_add_cancel_left (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h2
        exact nat_two_mul_mod_odd_inj hm_odd hlt1 hlt2 h2mod
    · have hj_lt : j.val < n - 1 := by have := j.isLt; omega
      have hpred_lt : (j.val + (n - 1) - 1) % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
      have hpred_succ : ((j.val + (n - 1) - 1) % (n - 1) + 1) % (n - 1) = j.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : j.val + (n - 1) - 1 + 1 = j.val + (n - 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
      by_cases hi1m : i₁.val = n - 1 <;> by_cases hi2m : i₂.val = n - 1
      · omega
      · by_cases hi2s : j.val = (i₂.val + 1) % (n - 1)
        · simp only [hjm, hi1m, hi2m, and_false, ↓reduceIte] at hval
          simp only [hi2s, ↓reduceIte] at hval
          exact absurd hval.symm (ne_of_gt (hlt_m _))
        · simp only [hjm, hi1m, hi2m, hi2s, and_false, ↓reduceIte] at hval
          have h1 : ((n / 2) * (((j.val + (n - 1) - 1) % (n - 1) + j.val) % (n - 1))) % (n - 1) =
              ((n / 2) * ((i₂.val + j.val) % (n - 1))) % (n - 1) := by
            simpa [Nat.mul_mod] using hval
          have h2 := odd_half_mul_eq hm_eq hq2 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
          have hlt2 : i₂.val < n - 1 := by have := i₂.isLt; omega
          have hi2_eq : i₂.val = (j.val + (n - 1) - 1) % (n - 1) :=
            nat_mod_add_cancel_left hlt2 hpred_lt (by simpa [add_comm] using h2.symm)
          exact absurd (by rw [hi2_eq, hpred_succ]) hi2s
      · by_cases hi1s : j.val = (i₁.val + 1) % (n - 1)
        · simp only [hjm, hi1m, hi2m, and_false, ↓reduceIte] at hval
          simp only [hi1s, ↓reduceIte] at hval
          exact absurd hval (ne_of_gt (hlt_m _))
        · simp only [hjm, hi1m, hi2m, hi1s, and_false, ↓reduceIte] at hval
          have h1 : ((n / 2) * ((i₁.val + j.val) % (n - 1))) % (n - 1) =
              ((n / 2) * (((j.val + (n - 1) - 1) % (n - 1) + j.val) % (n - 1))) % (n - 1) := by
            simpa [Nat.mul_mod] using hval
          have h2 := odd_half_mul_eq hm_eq hq2 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
          have hlt1 : i₁.val < n - 1 := by have := i₁.isLt; omega
          have hi1_eq : i₁.val = (j.val + (n - 1) - 1) % (n - 1) :=
            nat_mod_add_cancel_left hlt1 hpred_lt (by simpa [add_comm] using h2)
          exact absurd (by rw [hi1_eq, hpred_succ]) hi1s
      · by_cases hi1s : j.val = (i₁.val + 1) % (n - 1) <;> by_cases hi2s : j.val = (i₂.val + 1) % (n - 1)
        · have hlt1 : i₁.val < n - 1 := by have := i₁.isLt; omega
          have hlt2 : i₂.val < n - 1 := by have := i₂.isLt; omega
          have h12 : (1 + i₁.val) % (n - 1) = (1 + i₂.val) % (n - 1) := by
            rw [add_comm 1 i₁.val, add_comm 1 i₂.val]; exact hi1s.symm.trans hi2s
          exact nat_mod_add_cancel_left hlt1 hlt2 h12
        · simp only [hjm, hi1m, hi2m, and_false, ↓reduceIte] at hval
          simp only [hi2s, ↓reduceIte] at hval
          simp only [hi1s, ↓reduceIte] at hval
          exact absurd hval (ne_of_gt (hlt_m _))
        · simp only [hjm, hi1m, hi2m, and_false, ↓reduceIte] at hval
          simp only [hi1s, ↓reduceIte] at hval
          simp only [hi2s, ↓reduceIte] at hval
          exact absurd hval.symm (ne_of_gt (hlt_m _))
        · simp only [hjm, hi1m, hi2m, hi1s, hi2s, and_false, ↓reduceIte] at hval
          have h1 : ((n / 2) * ((i₁.val + j.val) % (n - 1))) % (n - 1) =
              ((n / 2) * ((i₂.val + j.val) % (n - 1))) % (n - 1) := by
            simpa [Nat.mul_mod] using hval
          have h2 := odd_half_mul_eq hm_eq hq2 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
          have hlt1 : i₁.val < n - 1 := by have := i₁.isLt; omega
          have hlt2 : i₂.val < n - 1 := by have := i₂.isLt; omega
          exact nat_mod_add_cancel_left hlt1 hlt2 (by simpa [add_comm] using h2)

/-- Theorem 1.2(b.2): For every $n \ge 3$, the crown graph $C\!r_n$ is Type 1
($\chi_f''(C\!r_n) = \chi''(C\!r_n) = n = \Delta(C\!r_n) + 1$). -/
theorem crownGraph_isType1 {n : ℕ} (hn : 3 ≤ n) : IsType1 (CrownGraph n) := by
  have hΔ : (CrownGraph n).maxDegree + 1 = n := by
    rw [crownGraph_maxDegree (by omega)]; omega
  rw [IsType1, hΔ]
  let edgeVal : (CrownGraph n).edgeSet → Fin n := fun ⟨es, _⟩ =>
    Sym2.lift ⟨fun x y => match x, y with
      | Sum.inl i, Sum.inr j => idempotentLatin n hn i j
      | Sum.inr j, Sum.inl i => idempotentLatin n hn i j
      | _, _ => ⟨0, by omega⟩,
      by rintro (i | j) (k | l) <;> rfl⟩ es
  refine ⟨fun x => match x with
    | Sum.inl (Sum.inl i) => i
    | Sum.inl (Sum.inr j) => j
    | Sum.inr e => edgeVal e, ?_⟩
  intro x y hadj
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      cases u <;> cases v <;> simp [TotalGraph, totalAdj, CrownGraph] at hadj ⊢
      · exact hadj
      · exact Ne.symm hadj
    | inr e =>
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        cases a with
        | inl p =>
          cases b with
          | inl _ => simp [CrownGraph] at hes
          | inr q =>
            rcases Sym2.mem_iff.mp hadj with rfl | rfl
            · intro h; exact hes (idempotentLatin_row_inj hn p ((idempotentLatin_diag hn p).trans h))
            · intro h; exact hes (idempotentLatin_col_inj hn q ((idempotentLatin_diag hn q).trans h)).symm
        | inr q =>
          cases b with
          | inr _ => simp [CrownGraph] at hes
          | inl p =>
            rcases Sym2.mem_iff.mp hadj with rfl | rfl
            · intro h; exact hes (idempotentLatin_col_inj hn q ((idempotentLatin_diag hn q).trans h)).symm
            · intro h; exact hes (idempotentLatin_row_inj hn p ((idempotentLatin_diag hn p).trans h))
  | inr e₁ =>
    cases y with
    | inl u =>
      rcases e₁ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        cases a with
        | inl p =>
          cases b with
          | inl _ => simp [CrownGraph] at hes
          | inr q =>
            rcases Sym2.mem_iff.mp hadj with rfl | rfl
            · intro h; exact hes (idempotentLatin_row_inj hn p (h.trans (idempotentLatin_diag hn p).symm)).symm
            · intro h; exact hes (idempotentLatin_col_inj hn q (h.trans (idempotentLatin_diag hn q).symm))
        | inr q =>
          cases b with
          | inr _ => simp [CrownGraph] at hes
          | inl p =>
            rcases Sym2.mem_iff.mp hadj with rfl | rfl
            · intro h; exact hes (idempotentLatin_col_inj hn q (h.trans (idempotentLatin_diag hn q).symm))
            · intro h; exact hes (idempotentLatin_row_inj hn p (h.trans (idempotentLatin_diag hn p).symm)).symm
    | inr e₂ =>
      obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
      rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
      induction es₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction es₂ using Sym2.ind with
        | _ a₂ b₂ =>
          cases a₁ with
          | inl p₁ =>
            cases b₁ with
            | inl _ => simp [CrownGraph] at hes₁
            | inr q₁ =>
              cases a₂ with
              | inl p₂ =>
                cases b₂ with
                | inl _ => simp [CrownGraph] at hes₂
                | inr q₂ =>
                  simp only [Sym2.mem_iff] at hv₁ hv₂
                  simp only [edgeVal, Sym2.lift_mk]
                  rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> try cases h
                  · intro hc; exact hne (by have := idempotentLatin_row_inj hn p₁ hc; subst this; rfl)
                  · intro hc; exact hne (by have := idempotentLatin_col_inj hn q₁ hc; subst this; rfl)
              | inr q₂ =>
                cases b₂ with
                | inr _ => simp [CrownGraph] at hes₂
                | inl p₂ =>
                  simp only [Sym2.mem_iff] at hv₁ hv₂
                  simp only [edgeVal, Sym2.lift_mk]
                  rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> try cases h
                  · intro hc; exact hne (by have := idempotentLatin_row_inj hn p₁ hc; subst this; exact Subtype.ext Sym2.eq_swap)
                  · intro hc; exact hne (by have := idempotentLatin_col_inj hn q₁ hc; subst this; exact Subtype.ext Sym2.eq_swap)
          | inr q₁ =>
            cases b₁ with
            | inr _ => simp [CrownGraph] at hes₁
            | inl p₁ =>
              cases a₂ with
              | inl p₂ =>
                cases b₂ with
                | inl _ => simp [CrownGraph] at hes₂
                | inr q₂ =>
                  simp only [Sym2.mem_iff] at hv₁ hv₂
                  simp only [edgeVal, Sym2.lift_mk]
                  rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> try cases h
                  · intro hc; exact hne (by have := idempotentLatin_col_inj hn q₁ hc; subst this; exact Subtype.ext Sym2.eq_swap)
                  · intro hc; exact hne (by have := idempotentLatin_row_inj hn p₁ hc; subst this; exact Subtype.ext Sym2.eq_swap)
              | inr q₂ =>
                cases b₂ with
                | inr _ => simp [CrownGraph] at hes₂
                | inl p₂ =>
                  simp only [Sym2.mem_iff] at hv₁ hv₂
                  simp only [edgeVal, Sym2.lift_mk]
                  rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> try cases h
                  · intro hc; exact hne (by have := idempotentLatin_col_inj hn q₁ hc; subst this; rfl)
                  · intro hc; exact hne (by have := idempotentLatin_row_inj hn p₁ hc; subst this; rfl)

/-- Odd complete graphs $K_{2r+1}$ are Type 1 ($\chi''(K_{2r+1}) = 2r + 1 = \Delta + 1$). -/
theorem completeGraph_odd_isType1 (r : ℕ) :
    IsType1 (⊤ : SimpleGraph (Fin (2 * r + 1))) := by
  have hreg : (⊤ : SimpleGraph (Fin (2 * r + 1))).IsRegularOfDegree (2 * r) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (⊤ : SimpleGraph (Fin (2 * r + 1))).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  have hΔ : (⊤ : SimpleGraph (Fin (2 * r + 1))).maxDegree = 2 * r := hreg.maxDegree_eq
  rw [IsType1, hΔ]
  let n := 2 * r + 1
  have hn_odd : n % 2 = 1 := by omega
  let edgeVal : (⊤ : SimpleGraph (Fin n)).edgeSet → Fin n := fun ⟨es, _⟩ =>
    Sym2.lift ⟨fun u v => ⟨(u.val + v.val) % n, Nat.mod_lt _ (by omega)⟩,
      fun u v => by simp [add_comm]⟩ es
  refine ⟨fun x => match x with
    | Sum.inl v => ⟨(2 * v.val) % n, Nat.mod_lt _ (by omega)⟩
    | Sum.inr e => edgeVal e, ?_⟩
  intro x y hadj
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      intro h
      have hv : (2 * u.val) % n = (2 * v.val) % n := congrArg Fin.val h
      exact hadj (Fin.ext (nat_two_mul_mod_odd_inj hn_odd u.isLt v.isLt hv))
    | inr e =>
      rcases e with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        intro h
        have hv : (2 * u.val) % n = (a.val + b.val) % n := congrArg Fin.val h
        have ha : a.val < n := a.isLt; have hb : b.val < n := b.isLt
        rcases Sym2.mem_iff.mp hadj with rfl | rfl
        · have hv' : (u.val + u.val) % n = (u.val + b.val) % n := by rwa [← two_mul]
          exact hes (Fin.ext (nat_mod_add_cancel_left ha hb hv'))
        · have hv' : (u.val + a.val) % n = (u.val + u.val) % n := by
            rw [add_comm u.val a.val, ← two_mul]; exact hv.symm
          exact hes (Fin.ext (nat_mod_add_cancel_left ha hb hv'))
  | inr e₁ =>
    cases y with
    | inl u =>
      rcases e₁ with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ a b =>
        intro h
        have hv : (a.val + b.val) % n = (2 * u.val) % n := congrArg Fin.val h
        have ha : a.val < n := a.isLt; have hb : b.val < n := b.isLt
        rcases Sym2.mem_iff.mp hadj with rfl | rfl
        · have hv' : (u.val + u.val) % n = (u.val + b.val) % n := by rwa [← two_mul, eq_comm]
          exact hes (Fin.ext (nat_mod_add_cancel_left ha hb hv'))
        · have hv' : (u.val + a.val) % n = (u.val + u.val) % n := by
            rw [add_comm u.val a.val, ← two_mul]; exact hv
          exact hes (Fin.ext (nat_mod_add_cancel_left ha hb hv'))
    | inr e₂ =>
      obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
      rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
      induction es₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction es₂ using Sym2.ind with
        | _ a₂ b₂ =>
          intro h
          have hv : (a₁.val + b₁.val) % n = (a₂.val + b₂.val) % n := congrArg Fin.val h
          have ha1 : a₁.val < n := a₁.isLt; have hb1 : b₁.val < n := b₁.isLt
          have ha2 : a₂.val < n := a₂.isLt; have hb2 : b₂.val < n := b₂.isLt
          rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
          · exact hne (by have : b₁ = b₂ := Fin.ext (nat_mod_add_cancel_left hb1 hb2 hv); subst this; rfl)
          · exact hne (by
              have hv' : (v.val + b₁.val) % n = (v.val + a₂.val) % n := by rwa [add_comm a₂.val v.val] at hv
              have : b₁ = a₂ := Fin.ext (nat_mod_add_cancel_left hb1 ha2 hv')
              subst this; exact Subtype.ext Sym2.eq_swap)
          · exact hne (by
              have hv' : (v.val + a₁.val) % n = (v.val + b₂.val) % n := by rwa [add_comm a₁.val v.val] at hv
              have : a₁ = b₂ := Fin.ext (nat_mod_add_cancel_left ha1 hb2 hv')
              subst this; exact Subtype.ext Sym2.eq_swap)
          · exact hne (by
              have hv' : (v.val + a₁.val) % n = (v.val + a₂.val) % n := by
                rw [add_comm v.val a₁.val, add_comm v.val a₂.val]; exact hv
              have : a₁ = a₂ := Fin.ext (nat_mod_add_cancel_left ha1 ha2 hv')
              subst this; rfl)

/-- Even complete graphs $K_{2r}$ ($r \ge 1$) have $\alpha(T(K_{2r})) \le r$,
$\chi_f''(K_{2r}) \ge 2r + 1$, and are Type 2 ($\chi''(K_{2r}) = 2r + 1 = \Delta + 2$). -/
theorem completeGraph_even_isType2 {r : ℕ} (hr : 1 ≤ r) :
    IsType2 (⊤ : SimpleGraph (Fin (2 * r))) := by
  have : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  have hreg : (⊤ : SimpleGraph (Fin (2 * r))).IsRegularOfDegree (2 * r - 1) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (⊤ : SimpleGraph (Fin (2 * r))).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hΔ : (⊤ : SimpleGraph (Fin (2 * r))).maxDegree = 2 * r - 1 := hreg.maxDegree_eq
  rw [IsType2, hΔ]
  have h1 : 2 * r - 1 + 1 = 2 * r := by omega
  have h2 : 2 * r - 1 + 2 = 2 * r + 1 := by omega
  rw [h1, h2]
  constructor
  · intro ⟨f, hf⟩
    have halpha : alphaTotal (⊤ : SimpleGraph (Fin (2 * r))) ≤ r := by
      refine alphaTotal_le_of_forall _ fun I hI => ?_
      have hS1 : (indepVerts (⊤ : SimpleGraph (Fin (2 * r))) I).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro u hu v hv
        by_contra hne
        exact hI _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2 hne
      have hsat := card_verts_add_two_mul_edges_le (⊤ : SimpleGraph (Fin (2 * r))) hI
      rw [Fintype.card_fin] at hsat
      rw [card_eq_indepVerts_add_indepEdges]
      omega
    have h2m : 2 * (⊤ : SimpleGraph (Fin (2 * r))).edgeFinset.card = 2 * (r * (2 * r - 1)) := by
      rw [← (⊤ : SimpleGraph (Fin (2 * r))).sum_degrees_eq_twice_card_edges]
      simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hE : (⊤ : SimpleGraph (Fin (2 * r))).edgeFinset.card = r * (2 * r - 1) := by omega
    have hlb := fractional_ge_card_div_alpha (⊤ : SimpleGraph (Fin (2 * r)))
      (FractionalTotalColoring.ofProperTotalColoring _ hf)
    rw [FractionalTotalColoring.totalWeight_ofProperTotalColoring, Fintype.card_fin, hE] at hlb
    have hpos : (0 : ℚ) < (alphaTotal (⊤ : SimpleGraph (Fin (2 * r))) : ℚ) :=
      Nat.cast_pos.mpr (alphaTotal_pos _)
    have hrpos : (0 : ℚ) < (r : ℚ) := by positivity
    have hstep : (((2 * r : ℕ) + (r * (2 * r - 1) : ℕ) : ℚ) / (r : ℚ)) ≤
        (((2 * r : ℕ) + (r * (2 * r - 1) : ℕ) : ℚ) / (alphaTotal (⊤ : SimpleGraph (Fin (2 * r))) : ℚ)) :=
      div_le_div_of_nonneg_left (by positivity) hpos (by exact_mod_cast halpha)
    have hnum : (2 * r : ℕ) + r * (2 * r - 1) = r * (2 * r + 1) := by
      cases r with
      | zero => omega
      | succ k =>
        have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [hsub]; ring
    have hval : (((2 * r : ℕ) + (r * (2 * r - 1) : ℕ) : ℚ) / (r : ℚ)) = (2 * r : ℚ) + 1 := by
      have : ((2 * r : ℕ) + (r * (2 * r - 1) : ℕ) : ℚ) = (r : ℚ) * ((2 * r : ℚ) + 1) := by
        exact_mod_cast hnum
      rw [this]
      field_simp
    have hfin : (2 * r : ℚ) + 1 ≤ ((2 * r : ℕ) : ℚ) := by linarith
    push_cast at hfin
    linarith
  · let n := 2 * r + 1
    have hn_odd : n % 2 = 1 := by omega
    let edgeVal : (⊤ : SimpleGraph (Fin (2 * r))).edgeSet → Fin n := fun ⟨es, _⟩ =>
      Sym2.lift ⟨fun u v => ⟨(u.val + v.val) % n, Nat.mod_lt _ (by omega)⟩,
        fun u v => by simp [add_comm]⟩ es
    refine ⟨fun x => match x with
      | Sum.inl v => ⟨(2 * v.val) % n, Nat.mod_lt _ (by omega)⟩
      | Sum.inr e => edgeVal e, ?_⟩
    intro x y hadj
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        intro h
        have hv : (2 * u.val) % n = (2 * v.val) % n := congrArg Fin.val h
        exact hadj (Fin.ext (nat_two_mul_mod_odd_inj hn_odd (by have := u.isLt; omega)
          (by have := v.isLt; omega) hv))
      | inr e =>
        rcases e with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ a b =>
          intro h
          have hv : (2 * u.val) % n = (a.val + b.val) % n := congrArg Fin.val h
          have ha : a.val < n := by have := a.isLt; omega
          have hb : b.val < n := by have := b.isLt; omega
          rcases Sym2.mem_iff.mp hadj with rfl | rfl
          · have hv' : (u.val + u.val) % n = (u.val + b.val) % n := by rwa [← two_mul]
            exact hes (Fin.ext (nat_mod_add_cancel_left ha hb hv'))
          · have hv' : (u.val + a.val) % n = (u.val + u.val) % n := by
              rw [add_comm u.val a.val, ← two_mul]; exact hv.symm
            exact hes (Fin.ext (nat_mod_add_cancel_left ha hb hv'))
    | inr e₁ =>
      cases y with
      | inl u =>
        rcases e₁ with ⟨es, hes⟩
        induction es using Sym2.ind with
        | _ a b =>
          intro h
          have hv : (a.val + b.val) % n = (2 * u.val) % n := congrArg Fin.val h
          have ha : a.val < n := by have := a.isLt; omega
          have hb : b.val < n := by have := b.isLt; omega
          rcases Sym2.mem_iff.mp hadj with rfl | rfl
          · have hv' : (u.val + u.val) % n = (u.val + b.val) % n := by rwa [← two_mul, eq_comm]
            exact hes (Fin.ext (nat_mod_add_cancel_left ha hb hv'))
          · have hv' : (u.val + a.val) % n = (u.val + u.val) % n := by
              rw [add_comm u.val a.val, ← two_mul]; exact hv
            exact hes (Fin.ext (nat_mod_add_cancel_left ha hb hv'))
      | inr e₂ =>
        obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
        rcases e₁ with ⟨es₁, hes₁⟩; rcases e₂ with ⟨es₂, hes₂⟩
        induction es₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction es₂ using Sym2.ind with
          | _ a₂ b₂ =>
            intro h
            have hv : (a₁.val + b₁.val) % n = (a₂.val + b₂.val) % n := congrArg Fin.val h
            have ha1 : a₁.val < n := by have := a₁.isLt; omega
            have hb1 : b₁.val < n := by have := b₁.isLt; omega
            have ha2 : a₂.val < n := by have := a₂.isLt; omega
            have hb2 : b₂.val < n := by have := b₂.isLt; omega
            rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
            · exact hne (by have : b₁ = b₂ := Fin.ext (nat_mod_add_cancel_left hb1 hb2 hv); subst this; rfl)
            · exact hne (by
                have hv' : (v.val + b₁.val) % n = (v.val + a₂.val) % n := by rwa [add_comm a₂.val v.val] at hv
                have : b₁ = a₂ := Fin.ext (nat_mod_add_cancel_left hb1 ha2 hv')
                subst this; exact Subtype.ext Sym2.eq_swap)
            · exact hne (by
                have hv' : (v.val + a₁.val) % n = (v.val + b₂.val) % n := by rwa [add_comm a₁.val v.val] at hv
                have : a₁ = b₂ := Fin.ext (nat_mod_add_cancel_left ha1 hb2 hv')
                subst this; exact Subtype.ext Sym2.eq_swap)
            · exact hne (by
                have hv' : (v.val + a₁.val) % n = (v.val + a₂.val) % n := by
                  rw [add_comm v.val a₁.val, add_comm v.val a₂.val]; exact hv
                have : a₁ = a₂ := Fin.ext (nat_mod_add_cancel_left ha1 ha2 hv')
                subst this; rfl)

end Theorem12

end VizingTotal
