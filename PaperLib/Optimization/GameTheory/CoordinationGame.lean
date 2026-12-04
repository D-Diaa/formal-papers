/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Topology.MetricSpace.Basic
public import PaperLib.Optimization.GameTheory.PotentialGame

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Setoid.Partition

/-!
# Graph Coordination Games, Reduced Quotient Metric, and Myopic Best-Response Dynamics

This module develops finite-graph coordination games, their exact potential and plurality Nash
equilibrium characterizations, strategy-permutation quotients (`ReducedProfile`), the induced
quotient Hamming metric, synchronous myopic best-response operators with tie inertia (`mbrStep`,
`mbrStepTwo`, `reducedMbrStepTwo`), and concrete witnesses on $K_4$ and $C_4$. All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `GameTheory.coordinationPayoff`, `GameTheory.coordinationPotential`: vertex coordination payoff
  and half-sum agreement potential on a finite simple graph.
- `GameTheory.partitionSetoid`, `GameTheory.ReducedProfile`, `GameTheory.reducedPotential`,
  `GameTheory.IsReducedNashEquilibrium`: partition-equivalence quotient of strategy profiles,
  reduced potential, and reduced Nash equilibrium predicate.
- `GameTheory.profileHammingDist`, `GameTheory.reducedProfileDist`,
  `GameTheory.instMetricSpaceReducedProfile`: Hamming distance on strategy profiles and the induced
  quotient metric space structure on `ReducedProfile`.
- `GameTheory.vertexMaxPayoff`, `GameTheory.mbrStep`, `GameTheory.mbrStepTwo`,
  `GameTheory.reducedMbrStepTwo`: synchronous myopic best-response operators with inertia on ties
  and the induced reduced binary operator.

## Main results

- `GameTheory.coordinationPotential_eq_card_edgeFinset`,
  `GameTheory.isExactPotential_coordinationPayoff`,
  `GameTheory.isNashEquilibrium_coordinationPayoff_iff`: monochromatic edge count formula, exact
  potentiality, and neighborhood plurality characterization of pure Nash equilibria.
- `GameTheory.partitionSetoid_iff_exists_perm`: characterization of kernel equivalence as
  color-permutation orbit equivalence over finite color sets.
- `GameTheory.isNashEquilibrium_coordinationPayoff_iff_isLocalMax`,
  `GameTheory.isReducedNashEquilibrium_iff_isLocalMax`: equivalence between pure Nash equilibria
  and unit-radius local maximizers of the potential on profile space and reduced quotient space.
- `GameTheory.mbrStep_eq_self_iff_isNashEquilibrium`,
  `GameTheory.mbrStepTwo_eq_self_iff_isNashEquilibrium`, `GameTheory.mbrStepTwo_comp_perm`,
  `GameTheory.IsReducedNashEquilibrium.reducedMbrStepTwo_eq_self`: fixed-point characterizations
  and binary color-permutation equivariance of myopic best response.
- `GameTheory.isNashEquilibrium_completeGraph_iff_const`,
  `GameTheory.isNashEquilibrium_k4_consensus`, `GameTheory.not_isNashEquilibrium_k4_balanced`,
  `GameTheory.isNashEquilibrium_c4_consensus`, `GameTheory.isNashEquilibrium_c4_nonconsensus`,
  `GameTheory.reducedMbrStepTwo_c4_alternating`: consensus and non-consensus equilibrium and
  best-response witnesses on $K_4$ and $C_4$.

## References

- H. P. Young, *The Evolution of Conventions*, Econometrica **61** (1993), no. 1, 57–84,
  doi:10.2307/2951778.
- O. Candogan, I. Menache, A. Ozdaglar, and P. A. Parrilo, *Flows and Decompositions of Games:
  Harmonic and Potential Games*, Math. Oper. Res. **36** (2011), no. 3, 474–503,
  doi:10.1287/moor.1110.0500.
- R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics, vol. 173, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.
-/

public section

namespace GameTheory

section CoordinationGame

variable {V C : Type*}

/-- Payoff to vertex $v$ choosing color $c$ under profile $u$ in the coordination game on a
finite simple graph $G$: the number of neighbors $w$ of $v$ with $u(w) = c$. -/
@[expose] noncomputable def coordinationPayoff [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (c : C) (u : V → C) : ℝ :=
  ∑ w ∈ G.neighborFinset v, if c = u w then (1 : ℝ) else 0

/-- Definitional equality for `coordinationPayoff`. -/
theorem coordinationPayoff_def [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (c : C) (u : V → C) :
    coordinationPayoff G v c u =
      ∑ w ∈ G.neighborFinset v, if c = u w then (1 : ℝ) else 0 :=
  rfl

/-- Pointwise evaluation of `coordinationPayoff`. -/
@[simp, grind =]
theorem coordinationPayoff_apply [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (c : C) (u : V → C) :
    coordinationPayoff G v c u =
      ∑ w ∈ G.neighborFinset v, if c = u w then (1 : ℝ) else 0 :=
  rfl

/-- Cardinality-of-filtered-neighbors formula for `coordinationPayoff`. -/
theorem coordinationPayoff_eq_card_filter [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (c : C) (u : V → C) :
    coordinationPayoff G v c u =
      ((G.neighborFinset v |>.filter (fun w ↦ u w = c)).card : ℝ) := by
  rw [coordinationPayoff_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h : c = u w
  · simp [h]
  · have h' : u w ≠ c := fun h' ↦ h h'.symm
    simp [h, h']

/-- Ambient vertex sum formula for `coordinationPayoff` with an indicator over adjacency and color
agreement. -/
theorem coordinationPayoff_eq_sum_ite [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (c : C) (u : V → C) :
    coordinationPayoff G v c u =
      ∑ w : V, if G.Adj v w ∧ c = u w then (1 : ℝ) else 0 := by
  rw [coordinationPayoff_apply, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hadj : G.Adj v w <;> by_cases hcol : c = u w <;> simp [hadj, hcol]

/-- Exact potential $\Phi_G(u) = \frac{1}{2} \sum_{v \in V} u_v(u)$ for the graph coordination game
on $G$. -/
@[expose] noncomputable def coordinationPotential [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → C) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : V, coordinationPayoff G v (u v) u

/-- Definitional equality for `coordinationPotential`. -/
theorem coordinationPotential_def [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → C) :
    coordinationPotential G u = (1 / 2 : ℝ) * ∑ v : V, coordinationPayoff G v (u v) u :=
  rfl

/-- Pointwise evaluation of `coordinationPotential`. -/
@[simp, grind =]
theorem coordinationPotential_apply [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → C) :
    coordinationPotential G u = (1 / 2 : ℝ) * ∑ v : V, coordinationPayoff G v (u v) u :=
  rfl

/-- Twice the coordination potential equals the sum of all players' payoffs. -/
theorem two_mul_coordinationPotential_eq_sum [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → C) :
    2 * coordinationPotential G u = ∑ v : V, coordinationPayoff G v (u v) u := by
  rw [coordinationPotential_apply]
  ring

/-- Decidability of symmetric predicates lifted along `Sym2.lift`. -/
scoped instance instDecidableSym2Lift {α : Type*}
    (f : { f : α → α → Prop // ∀ a b, f a b = f b a }) [DecidableRel f.1] (e : Sym2 α) :
    Decidable (Sym2.lift f e) :=
  e.recOnSubsingleton fun a b ↦ decidable_of_iff (f.1 a b) (Sym2.lift_mk f a b).symm.to_iff

/-- Monochromatic edge count formula: `coordinationPotential G u` equals the number of edges
$\{a, b\} \in E(G)$ satisfying $u(a) = u(b)$. -/
theorem coordinationPotential_eq_card_edgeFinset [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → C) :
    coordinationPotential G u =
      ((G.edgeFinset.filter
        (fun e ↦ Sym2.lift ⟨fun a b ↦ u a = u b, fun _ _ ↦ propext eq_comm⟩ e)).card : ℝ) := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun a b ↦ G.Adj a b ∧ u a = u b
      symm := ⟨fun _ _ h ↦ ⟨(G.adj_comm _ _).mp h.1, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  have hdeg : ∀ v : V, (H.degree v : ℝ) = coordinationPayoff G v (u v) u := by
    intro v
    rw [← H.card_neighborFinset_eq_degree, coordinationPayoff_eq_card_filter]
    congr 2
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, H, eq_comm]
  have hedge : H.edgeFinset.card =
      (G.edgeFinset.filter
        (fun e ↦ Sym2.lift ⟨fun a b ↦ u a = u b, fun _ _ ↦ propext eq_comm⟩ e)).card := by
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_filter,
        Sym2.lift_mk, H]
  have hhand : (∑ v : V, (H.degree v : ℝ)) = 2 * ((H.edgeFinset.card : ℕ) : ℝ) := by
    exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges H
  simp_rw [hdeg, hedge] at hhand
  rw [← two_mul_coordinationPotential_eq_sum] at hhand
  linarith

private lemma coordinationPayoff_update_self [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → C) (v : V) (c : C) :
    coordinationPayoff G v c (Function.update u v c) = coordinationPayoff G v c u := by
  rw [coordinationPayoff_eq_sum_ite, coordinationPayoff_eq_sum_ite]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hwv : w = v
  · subst hwv
    simp
  · simp [Function.update_of_ne hwv]

private lemma two_mul_coordinationPotential_update [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → C) (v : V) (c : C) :
    2 * coordinationPotential G (Function.update u v c) =
      2 * coordinationPayoff G v c u +
        ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v,
          if G.Adj x y ∧ u x = u y then (1 : ℝ) else 0 := by
  let u' := Function.update u v c
  have hsum_split : ∀ f : V → ℝ,
      (∑ x : V, f x) = f v + ∑ x ∈ Finset.univ.erase v, f x :=
    fun f ↦ (Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)).symm
  rw [two_mul_coordinationPotential_eq_sum]
  conv_lhs => simp only [coordinationPayoff_eq_sum_ite]
  conv_lhs =>
    rw [hsum_split (fun x ↦ ∑ y : V, if G.Adj x y ∧ u' x = u' y then (1 : ℝ) else 0)]
  have hrow_v :
      (∑ y : V, if G.Adj v y ∧ u' v = u' y then (1 : ℝ) else 0) =
        coordinationPayoff G v c u := by
    rw [← coordinationPayoff_eq_sum_ite, ← coordinationPayoff_update_self G u v c]
    simp [u']
  have hcol_v :
      (∑ x ∈ Finset.univ.erase v, if G.Adj x v ∧ u' x = u' v then (1 : ℝ) else 0) =
        coordinationPayoff G v c u := by
    rw [coordinationPayoff_eq_sum_ite, hsum_split (fun w ↦ if G.Adj v w ∧ c = u w then 1 else 0)]
    have hself : (if G.Adj v v ∧ c = u v then (1 : ℝ) else 0) = 0 := by simp
    rw [hself, zero_add]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx
    simp [u', Function.update_of_ne hxv, G.adj_comm, eq_comm]
  have hrest :
      (∑ x ∈ Finset.univ.erase v, ∑ y : V, if G.Adj x y ∧ u' x = u' y then (1 : ℝ) else 0) =
        (∑ x ∈ Finset.univ.erase v, if G.Adj x v ∧ u' x = u' v then (1 : ℝ) else 0) +
          ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v,
            if G.Adj x y ∧ u x = u y then (1 : ℝ) else 0 := by
    simp_rw [hsum_split (fun y ↦ if G.Adj _ y ∧ u' _ = u' y then (1 : ℝ) else 0),
      Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    simp [u', Function.update_of_ne (Finset.ne_of_mem_erase hx),
      Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  rw [hrest, hrow_v, hcol_v]
  ring

/-- `coordinationPotential G` is an exact potential for the graph coordination game on `G`. -/
theorem isExactPotential_coordinationPayoff [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsExactPotential (fun v (u : V → C) ↦ coordinationPayoff G v (u v) u)
      (coordinationPotential G) := by
  intro u v c
  dsimp only
  have h1 := two_mul_coordinationPotential_update G u v c
  have h2 := two_mul_coordinationPotential_update G u v (u v)
  rw [Function.update_eq_self] at h2
  have hself :
      coordinationPayoff G v (Function.update u v c v) (Function.update u v c) =
        coordinationPayoff G v c u := by
    rw [Function.update_self, coordinationPayoff_update_self]
  rw [hself]
  linarith

/-- Plurality characterization of Nash equilibria: `u` is a pure Nash equilibrium of the graph
coordination game on `G` if and only if every vertex $v$ chooses a color $u(v)$ maximizing the
number of agreeing neighbors in $N_G(v)$. -/
theorem isNashEquilibrium_coordinationPayoff_iff [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → C) :
    IsNashEquilibrium (fun v (u : V → C) ↦ coordinationPayoff G v (u v) u) u ↔
      ∀ (v : V) (c : C),
        (G.neighborFinset v |>.filter (fun w ↦ u w = c)).card ≤
          (G.neighborFinset v |>.filter (fun w ↦ u w = u v)).card := by
  rw [isNashEquilibrium_iff]
  refine forall₂_congr fun v c ↦ ?_
  rw [Function.update_self, coordinationPayoff_update_self,
    coordinationPayoff_eq_card_filter, coordinationPayoff_eq_card_filter, Nat.cast_le]

end CoordinationGame

section ReducedProfileQuotient

variable {V C : Type*}

/-- Color-permutation invariance of `coordinationPayoff`. -/
theorem coordinationPayoff_perm [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Equiv.Perm C) (v : V) (c : C) (u : V → C) :
    coordinationPayoff G v (σ c) (σ ∘ u) = coordinationPayoff G v c u := by
  simp only [coordinationPayoff_apply, Function.comp_apply, σ.apply_eq_iff_eq]

/-- Color-permutation invariance of `coordinationPotential`. -/
theorem coordinationPotential_perm [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Equiv.Perm C) (u : V → C) :
    coordinationPotential G (σ ∘ u) = coordinationPotential G u := by
  simp only [coordinationPotential_apply, Function.comp_apply, coordinationPayoff_perm]

/-- Equivalence relation on strategy profiles $V \to C$ identifying profiles with identical
co-coloring kernels `Setoid.ker u`. -/
@[expose] def partitionSetoid (V C : Type*) : Setoid (V → C) :=
  Setoid.ker (fun u : V → C ↦ Setoid.ker u)

/-- Elementwise characterization of `partitionSetoid`. -/
theorem partitionSetoid_iff {V C : Type*} (u u' : V → C) :
    partitionSetoid V C u u' ↔ ∀ v w : V, u v = u w ↔ u' v = u' w :=
  Setoid.ext_iff

/-- Over a finite color alphabet `C`, two strategy profiles have the same co-coloring partition if
and only if one is obtained from the other by post-composing with a permutation of `C`. -/
theorem partitionSetoid_iff_exists_perm {V C : Type*} [Finite C] (u u' : V → C) :
    partitionSetoid V C u u' ↔ ∃ σ : Equiv.Perm C, u' = σ ∘ u := by
  rw [partitionSetoid_iff]
  constructor
  · intro h
    classical
    let toFun : { c : C // c ∈ Set.range u } → { c : C // c ∈ Set.range u' } :=
      fun c ↦ ⟨u' c.2.choose, c.2.choose, rfl⟩
    let invFun : { c : C // c ∈ Set.range u' } → { c : C // c ∈ Set.range u } :=
      fun c' ↦ ⟨u c'.2.choose, c'.2.choose, rfl⟩
    have hleft : Function.LeftInverse invFun toFun := by
      rintro ⟨c, v, rfl⟩
      have hv : u v ∈ Set.range u := ⟨v, rfl⟩
      have h1 : u hv.choose = u v := hv.choose_spec
      have hv' : u' hv.choose ∈ Set.range u' := ⟨hv.choose, rfl⟩
      have h3 : u' hv'.choose = u' hv.choose := hv'.choose_spec
      have h4 : u hv'.choose = u hv.choose := (h hv'.choose hv.choose).mpr h3
      exact Subtype.ext (h4.trans h1)
    have hright : Function.RightInverse invFun toFun := by
      rintro ⟨c', v, rfl⟩
      have hv' : u' v ∈ Set.range u' := ⟨v, rfl⟩
      have h1 : u' hv'.choose = u' v := hv'.choose_spec
      have hv : u hv'.choose ∈ Set.range u := ⟨hv'.choose, rfl⟩
      have h3 : u hv.choose = u hv'.choose := hv.choose_spec
      have h4 : u' hv.choose = u' hv'.choose := (h hv.choose hv'.choose).mp h3
      exact Subtype.ext (h4.trans h1)
    let e : { c : C // c ∈ Set.range u } ≃ { c : C // c ∈ Set.range u' } :=
      ⟨toFun, invFun, hleft, hright⟩
    refine ⟨e.extendSubtype, funext fun v ↦ ?_⟩
    have hv : u v ∈ Set.range u := ⟨v, rfl⟩
    rw [Function.comp_apply, e.extendSubtype_apply_of_mem _ hv]
    exact ((h hv.choose v).mp hv.choose_spec).symm
  · rintro ⟨σ, rfl⟩ v w
    simp [σ.apply_eq_iff_eq]

/-- Reduced profile space: the quotient of $V \to C$ by strategy-partition equivalence. -/
abbrev ReducedProfile (V C : Type*) : Type _ :=
  Quotient (partitionSetoid V C)

/-- Scoped `Setoid` instance on `V → C` given by `partitionSetoid V C`. -/
scoped instance instSetoidProfile (V C : Type*) : Setoid (V → C) :=
  partitionSetoid V C

/-- Invariance of `coordinationPotential` across profiles with identical co-coloring kernels. -/
theorem coordinationPotential_eq_of_ker_eq [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u u' : V → C} (h : partitionSetoid V C u u') :
    coordinationPotential G u = coordinationPotential G u' := by
  rw [partitionSetoid_iff] at h
  simp only [coordinationPotential_apply, coordinationPayoff_apply]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases huv : u v = u w
  · have hu'v : u' v = u' w := (h v w).mp huv
    simp [huv, hu'v]
  · have hu'v : u' v ≠ u' w := mt (h v w).mpr huv
    simp [huv, hu'v]

/-- Well-defined potential on `ReducedProfile V C` induced by `coordinationPotential G`. -/
@[expose] noncomputable def reducedPotential [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ReducedProfile V C → ℝ :=
  Quotient.lift (coordinationPotential G) (fun _ _ h ↦ coordinationPotential_eq_of_ker_eq G h)

/-- Evaluation of `reducedPotential G` on a quotient class `⟦u⟧`. -/
@[simp]
theorem reducedPotential_mk [Fintype V] [DecidableEq C] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V → C) :
    reducedPotential G ⟦u⟧ = coordinationPotential G u :=
  rfl

/-- Transfer of the Nash equilibrium property across profiles with identical co-coloring
kernels. -/
theorem isNashEquilibrium_of_ker_eq [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u u' : V → C} (h : partitionSetoid V C u u')
    (hu : IsNashEquilibrium (fun v (w : V → C) ↦ coordinationPayoff G v (w v) w) u) :
    IsNashEquilibrium (fun v (w : V → C) ↦ coordinationPayoff G v (w v) w) u' := by
  rw [partitionSetoid_iff] at h
  rw [isNashEquilibrium_coordinationPayoff_iff] at hu ⊢
  intro v c
  by_cases hc : ∃ z : V, u' z = c
  · rcases hc with ⟨z, rfl⟩
    have h1 : (G.neighborFinset v).filter (fun w ↦ u' w = u' z) =
        (G.neighborFinset v).filter (fun w ↦ u w = u z) :=
      Finset.filter_congr fun w _ ↦ (h w z).symm
    have h2 : (G.neighborFinset v).filter (fun w ↦ u' w = u' v) =
        (G.neighborFinset v).filter (fun w ↦ u w = u v) :=
      Finset.filter_congr fun w _ ↦ (h w v).symm
    rw [h1, h2]
    exact hu v (u z)
  · have hempty : (G.neighborFinset v).filter (fun w ↦ u' w = c) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun w _ hw ↦ hc ⟨w, hw⟩
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Well-defined Nash equilibrium predicate on `ReducedProfile V C`. -/
@[expose] def IsReducedNashEquilibrium [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ReducedProfile V C → Prop :=
  Quotient.lift
    (fun u : V → C ↦ IsNashEquilibrium (fun v (w : V → C) ↦ coordinationPayoff G v (w v) w) u)
    (fun _ _ h ↦ propext ⟨isNashEquilibrium_of_ker_eq G h, isNashEquilibrium_of_ker_eq G h.symm⟩)

/-- Evaluation of `IsReducedNashEquilibrium G` on a quotient class `⟦u⟧`. -/
@[simp]
theorem isReducedNashEquilibrium_mk [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → C) :
    IsReducedNashEquilibrium G ⟦u⟧ ↔
      IsNashEquilibrium (fun v (w : V → C) ↦ coordinationPayoff G v (w v) w) u :=
  Iff.rfl

end ReducedProfileQuotient

section HammingAndQuotientMetric

variable {V C : Type*}

/-- Hamming distance between two strategy profiles $u, u' : V \to C$: the number of vertices
where $u(v) \ne u'(v)$. -/
@[expose] def profileHammingDist [Fintype V] [DecidableEq C] (u u' : V → C) : ℕ :=
  (Finset.univ.filter (fun v ↦ u v ≠ u' v)).card

/-- Definitional equality for `profileHammingDist`. -/
theorem profileHammingDist_def [Fintype V] [DecidableEq C] (u u' : V → C) :
    profileHammingDist u u' = (Finset.univ.filter (fun v ↦ u v ≠ u' v)).card :=
  rfl

/-- Reflexivity of `profileHammingDist`. -/
@[simp]
theorem profileHammingDist_self [Fintype V] [DecidableEq C] (u : V → C) :
    profileHammingDist u u = 0 := by
  simp [profileHammingDist_def]

/-- Symmetry of `profileHammingDist`. -/
theorem profileHammingDist_comm [Fintype V] [DecidableEq C] (u u' : V → C) :
    profileHammingDist u u' = profileHammingDist u' u := by
  simp only [profileHammingDist_def, ne_comm]

/-- Definiteness of `profileHammingDist`. -/
theorem profileHammingDist_eq_zero_iff [Fintype V] [DecidableEq C] (u u' : V → C) :
    profileHammingDist u u' = 0 ↔ u = u' := by
  simp [profileHammingDist_def, Finset.filter_eq_empty_iff, funext_iff]

/-- Triangle inequality for `profileHammingDist`. -/
theorem profileHammingDist_triangle [Fintype V] [DecidableEq C] (u u' u'' : V → C) :
    profileHammingDist u u'' ≤ profileHammingDist u u' + profileHammingDist u' u'' := by
  classical
  simp only [profileHammingDist_def]
  refine (Finset.card_le_card fun v hv ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
  by_cases huv : u v = u' v
  · exact Or.inr (huv ▸ hv)
  · exact Or.inl huv

/-- Permutation invariance of `profileHammingDist`. -/
theorem profileHammingDist_comp_perm [Fintype V] [DecidableEq C] (σ : Equiv.Perm C)
    (u u' : V → C) :
    profileHammingDist (σ ∘ u) (σ ∘ u') = profileHammingDist u u' := by
  simp only [profileHammingDist_def, Function.comp_apply, σ.injective.ne_iff]

/-- Updating a single coordinate changes `profileHammingDist` by at most $1$. -/
theorem profileHammingDist_update_le [Fintype V] [DecidableEq V] [DecidableEq C] (u : V → C)
    (v : V) (c : C) :
    profileHammingDist u (Function.update u v c) ≤ 1 := by
  rw [profileHammingDist_def]
  refine (Finset.card_le_card (t := {v}) fun w hw ↦ ?_).trans_eq (Finset.card_singleton v)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hw ⊢
  by_contra hwv
  exact hw (Function.update_of_ne hwv c u).symm

/-- Unit Hamming distance characterization: `profileHammingDist u u' = 1` if and only if `u'` is
obtained from `u` by changing a single coordinate `v` to a distinct strategy `c ≠ u v`. -/
theorem profileHammingDist_eq_one_iff [Fintype V] [DecidableEq V] [DecidableEq C] (u u' : V → C) :
    profileHammingDist u u' = 1 ↔ ∃ v : V, ∃ c : C, c ≠ u v ∧ u' = Function.update u v c := by
  rw [profileHammingDist_def, Finset.card_eq_one]
  constructor
  · rintro ⟨v, hv⟩
    have hv_mem : v ∈ Finset.univ.filter (fun w ↦ u w ≠ u' w) := hv ▸ Finset.mem_singleton_self v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
    refine ⟨v, u' v, hv_mem.symm, funext fun w ↦ ?_⟩
    by_cases hwv : w = v
    · subst hwv; simp
    · have hw_not : w ∉ Finset.univ.filter (fun z ↦ u z ≠ u' z) := by
        rw [hv, Finset.mem_singleton]; exact hwv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hw_not
      rw [Function.update_of_ne hwv, hw_not]
  · rintro ⟨v, c, hcv, rfl⟩
    refine ⟨v, Finset.ext fun w ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hwv : w = v
    · subst hwv; simp [hcv.symm]
    · simp [hwv]

/-- Quotient Hamming distance on `ReducedProfile V C`: the minimum Hamming distance
`profileHammingDist u u'` over representatives `u ∈ a` and `u' ∈ b`. -/
@[expose] noncomputable def reducedProfileDist [Fintype V] [DecidableEq C]
    (a b : ReducedProfile V C) : ℕ :=
  sInf { d : ℕ | ∃ u u' : V → C, ⟦u⟧ = a ∧ ⟦u'⟧ = b ∧ profileHammingDist u u' = d }

/-- Upper bound on `reducedProfileDist` from any pair of representatives. -/
theorem reducedProfileDist_mk_le [Fintype V] [DecidableEq C] (u u' : V → C) :
    reducedProfileDist ⟦u⟧ ⟦u'⟧ ≤ profileHammingDist u u' :=
  Nat.sInf_le ⟨u, u', rfl, rfl, rfl⟩

/-- Attainment of `reducedProfileDist a b` by a pair of representatives `u ∈ a` and `u' ∈ b`. -/
theorem exists_eq_reducedProfileDist [Fintype V] [DecidableEq C]
    (a b : ReducedProfile V C) :
    ∃ u u' : V → C, ⟦u⟧ = a ∧ ⟦u'⟧ = b ∧ profileHammingDist u u' = reducedProfileDist a b := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep a
  obtain ⟨u', rfl⟩ := Quotient.exists_rep b
  exact Nat.sInf_mem (s := { d : ℕ | ∃ v v' : V → C,
    ⟦v⟧ = ⟦u⟧ ∧ ⟦v'⟧ = ⟦u'⟧ ∧ profileHammingDist v v' = d }) ⟨_, u, u', rfl, rfl, rfl⟩

/-- Reflexivity of `reducedProfileDist`. -/
@[simp]
theorem reducedProfileDist_self [Fintype V] [DecidableEq C] (a : ReducedProfile V C) :
    reducedProfileDist a a = 0 := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep a
  exact Nat.eq_zero_of_le_zero
    ((reducedProfileDist_mk_le u u).trans_eq (profileHammingDist_self u))

/-- Symmetry of `reducedProfileDist`. -/
theorem reducedProfileDist_comm [Fintype V] [DecidableEq C]
    (a b : ReducedProfile V C) :
    reducedProfileDist a b = reducedProfileDist b a := by
  have hle : ∀ x y : ReducedProfile V C, reducedProfileDist x y ≤ reducedProfileDist y x := by
    intro x y
    obtain ⟨u, u', rfl, rfl, hdist⟩ := exists_eq_reducedProfileDist y x
    rw [← hdist, profileHammingDist_comm]
    exact reducedProfileDist_mk_le u' u
  exact le_antisymm (hle a b) (hle b a)

/-- Definiteness of `reducedProfileDist`. -/
theorem reducedProfileDist_eq_zero_iff [Fintype V] [DecidableEq C]
    (a b : ReducedProfile V C) :
    reducedProfileDist a b = 0 ↔ a = b := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ reducedProfileDist_self a⟩
  obtain ⟨u, u', rfl, rfl, hdist⟩ := exists_eq_reducedProfileDist a b
  rw [h0, profileHammingDist_eq_zero_iff] at hdist
  subst hdist
  rfl

/-- Triangle inequality for `reducedProfileDist`. -/
theorem reducedProfileDist_triangle [Fintype V] [DecidableEq C] [Finite C]
    (a b c : ReducedProfile V C) :
    reducedProfileDist a c ≤ reducedProfileDist a b + reducedProfileDist b c := by
  obtain ⟨u₁, u₂, rfl, hb, h12⟩ := exists_eq_reducedProfileDist a b
  obtain ⟨u₂', u₃, hb', rfl, h23⟩ := exists_eq_reducedProfileDist b c
  have hker : partitionSetoid V C u₂ u₂' := Quotient.exact (hb.trans hb'.symm)
  obtain ⟨σ, hσ⟩ := (partitionSetoid_iff_exists_perm u₂ u₂').mp hker
  have hmk : (⟦σ.symm ∘ u₃⟧ : ReducedProfile V C) = ⟦u₃⟧ :=
    Quotient.sound ((partitionSetoid_iff_exists_perm (σ.symm ∘ u₃) u₃).mpr
      ⟨σ, funext fun v ↦ by simp⟩)
  have hperm : profileHammingDist u₂ (σ.symm ∘ u₃) = profileHammingDist u₂' u₃ := by
    rw [← profileHammingDist_comp_perm σ u₂ (σ.symm ∘ u₃), ← hσ]
    have hcomp : σ ∘ (σ.symm ∘ u₃) = u₃ := by
      ext v
      simp
    rw [hcomp]
  calc
    reducedProfileDist ⟦u₁⟧ ⟦u₃⟧ = reducedProfileDist ⟦u₁⟧ ⟦σ.symm ∘ u₃⟧ := by rw [hmk]
    _ ≤ profileHammingDist u₁ (σ.symm ∘ u₃) := reducedProfileDist_mk_le u₁ (σ.symm ∘ u₃)
    _ ≤ profileHammingDist u₁ u₂ + profileHammingDist u₂ (σ.symm ∘ u₃) :=
        profileHammingDist_triangle u₁ u₂ (σ.symm ∘ u₃)
    _ = reducedProfileDist ⟦u₁⟧ b + reducedProfileDist b ⟦u₃⟧ := by rw [h12, hperm, h23]

/-- Unit-distance characterization for `reducedProfileDist`: `reducedProfileDist a b = 1` if and
only if `a ≠ b` and there exist representatives `u ∈ a` and `u' ∈ b` at Hamming distance `1`. -/
theorem reducedProfileDist_eq_one_iff [Fintype V] [DecidableEq C]
    (a b : ReducedProfile V C) :
    reducedProfileDist a b = 1 ↔
      a ≠ b ∧ ∃ u, ⟦u⟧ = a ∧ ∃ u', ⟦u'⟧ = b ∧ profileHammingDist u u' = 1 := by
  constructor
  · intro h1
    refine ⟨fun hab ↦ ?_, ?_⟩
    · subst hab; simp at h1
    · obtain ⟨u, u', hu, hu', hdist⟩ := exists_eq_reducedProfileDist a b
      exact ⟨u, hu, u', hu', hdist.trans h1⟩
  · rintro ⟨hab, u, rfl, u', rfl, hdist⟩
    have hle : reducedProfileDist ⟦u⟧ ⟦u'⟧ ≤ 1 :=
      (reducedProfileDist_mk_le u u').trans_eq hdist
    have hne : reducedProfileDist ⟦u⟧ ⟦u'⟧ ≠ 0 :=
      mt (reducedProfileDist_eq_zero_iff ⟦u⟧ ⟦u'⟧).mp hab
    omega

/-- Metric space structure on `ReducedProfile V C` induced by `reducedProfileDist`. -/
noncomputable instance instMetricSpaceReducedProfile [Fintype V] [DecidableEq C] [Finite C] :
    MetricSpace (ReducedProfile V C) where
  dist a b := (reducedProfileDist a b : ℝ)
  dist_self a := by simp
  dist_comm a b := by rw [reducedProfileDist_comm]
  dist_triangle a b c := by exact_mod_cast reducedProfileDist_triangle a b c
  eq_of_dist_eq_zero {a b} h :=
    (reducedProfileDist_eq_zero_iff a b).mp (Nat.cast_eq_zero.mp h)

/-- Definitional formula for `dist` on `ReducedProfile V C`. -/
@[simp]
theorem reducedProfile_dist_def [Fintype V] [DecidableEq C] [Finite C]
    (a b : ReducedProfile V C) :
    dist a b = (reducedProfileDist a b : ℝ) :=
  rfl

/-- Local maximizer characterization on profile space: `u` is a Nash equilibrium if and only if
`u` maximizes `coordinationPotential G` over all profiles within Hamming distance `1`. -/
theorem isNashEquilibrium_coordinationPayoff_iff_isLocalMax [Fintype V] [DecidableEq V]
    [DecidableEq C] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → C) :
    IsNashEquilibrium (fun v (w : V → C) ↦ coordinationPayoff G v (w v) w) u ↔
      ∀ u' : V → C, profileHammingDist u u' ≤ 1 →
        coordinationPotential G u' ≤ coordinationPotential G u := by
  rw [isNashEquilibrium_iff]
  have hpot := isExactPotential_coordinationPayoff G u
  constructor
  · intro hne u' hu'
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu' with h0 | h1
    · rw [(profileHammingDist_eq_zero_iff u u').mp h0]
    · obtain ⟨v, c, -, rfl⟩ := (profileHammingDist_eq_one_iff u u').mp h1
      have hdiff := hpot v c
      have hle := hne v c
      linarith
  · intro hmax v c
    have hdiff := hpot v c
    have hle := hmax (Function.update u v c) (profileHammingDist_update_le u v c)
    linarith

/-- Local maximizer characterization on `ReducedProfile V C`: `a` is a reduced Nash equilibrium if
and only if `a` maximizes `reducedPotential G` over all reduced profiles within `reducedProfileDist`
at most `1`. -/
theorem isReducedNashEquilibrium_iff_isLocalMax [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : ReducedProfile V C) :
    IsReducedNashEquilibrium G a ↔
      ∀ b : ReducedProfile V C, reducedProfileDist a b ≤ 1 →
        reducedPotential G b ≤ reducedPotential G a := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep a
  rw [isReducedNashEquilibrium_mk, isNashEquilibrium_coordinationPayoff_iff_isLocalMax]
  constructor
  · intro hmax b hb
    obtain ⟨u₁, u₂, hu₁, rfl, hdist⟩ := exists_eq_reducedProfileDist ⟦u⟧ b
    have hker : partitionSetoid V C u u₁ := Quotient.exact hu₁.symm
    have hmax₁ : ∀ u' : V → C, profileHammingDist u₁ u' ≤ 1 →
        coordinationPotential G u' ≤ coordinationPotential G u₁ := by
      rw [← isNashEquilibrium_coordinationPayoff_iff_isLocalMax]
      exact isNashEquilibrium_of_ker_eq G hker
        ((isNashEquilibrium_coordinationPayoff_iff_isLocalMax G u).mpr hmax)
    rw [reducedPotential_mk, reducedPotential_mk, coordinationPotential_eq_of_ker_eq G hker]
    exact hmax₁ u₂ (hdist.le.trans hb)
  · intro hmax u' hu'
    exact hmax ⟦u'⟧ ((reducedProfileDist_mk_le u u').trans hu')

end HammingAndQuotientMetric

section MyopicBestResponse

variable {V C : Type*}

/-- Maximum coordination payoff achievable by vertex `v` across all colors `c : C`. -/
@[expose] noncomputable def vertexMaxPayoff [Fintype V] [Fintype C] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (u : V → C) (c₀ : C) : ℝ := by
  classical
  exact (Finset.univ.image (fun c : C ↦ coordinationPayoff G v c u)).max'
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c₀)⟩

private lemma le_vertexMaxPayoff [Fintype V] [Fintype C] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (u : V → C) (c₀ c : C) :
    coordinationPayoff G v c u ≤ vertexMaxPayoff G v u c₀ := by
  classical
  exact Finset.le_max' (Finset.univ.image (fun d : C ↦ coordinationPayoff G v d u))
    (coordinationPayoff G v c u) (Finset.mem_image_of_mem _ (Finset.mem_univ c))

private lemma vertexMaxPayoff_le [Fintype V] [Fintype C] [DecidableEq C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (u : V → C) (c₀ : C) {M : ℝ}
    (hM : ∀ c : C, coordinationPayoff G v c u ≤ M) :
    vertexMaxPayoff G v u c₀ ≤ M := by
  classical
  refine Finset.max'_le (Finset.univ.image (fun d : C ↦ coordinationPayoff G v d u))
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c₀)⟩ M fun y hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨c, -, rfl⟩
  exact hM c

/-- Nonemptiness of the set of colors achieving `vertexMaxPayoff`. -/
theorem exists_eq_vertexMaxPayoff [Fintype V] [Fintype C] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (u : V → C) (c₀ : C) :
    (Finset.univ.filter (fun c : C ↦ coordinationPayoff G v c u =
      vertexMaxPayoff G v u c₀)).Nonempty := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp (Finset.max'_mem
    (Finset.univ.image (fun d : C ↦ coordinationPayoff G v d u))
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c₀)⟩)
  exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩

/-- Synchronous myopic best-response (MBR) operator with inertia on ties: each vertex $v$ retains
its current color $u(v)$ whenever $u(v)$ achieves the maximum coordination payoff against $u$, and
otherwise switches to the smallest color in the linear order achieving that maximum. -/
@[expose] noncomputable def mbrStep [Fintype V] [Fintype C] [LinearOrder C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → C) : V → C := fun v ↦
  let maxPay : ℝ := vertexMaxPayoff G v u (u v)
  let bestColors : Finset C :=
    Finset.univ.filter (fun c : C ↦ coordinationPayoff G v c u = maxPay)
  if coordinationPayoff G v (u v) u = maxPay then u v
  else bestColors.min' (exists_eq_vertexMaxPayoff G v u (u v))

/-- Pointwise evaluation of `mbrStep` showing payoff optimality at every vertex. -/
theorem le_coordinationPayoff_mbrStep [Fintype V] [Fintype C] [LinearOrder C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → C) (v : V) (c : C) :
    coordinationPayoff G v c u ≤ coordinationPayoff G v (mbrStep G u v) u := by
  dsimp only [mbrStep]
  have hle := le_vertexMaxPayoff G v u (u v) c
  split_ifs with huv
  · exact huv ▸ hle
  · have hmem := Finset.min'_mem
      (Finset.univ.filter (fun d : C ↦ coordinationPayoff G v d u = vertexMaxPayoff G v u (u v)))
      (exists_eq_vertexMaxPayoff G v u (u v))
    rw [Finset.mem_filter] at hmem
    rw [hmem.2]
    exact hle

/-- Fixed-point characterization of `mbrStep`: `mbrStep G u = u` if and only if `u` is a pure
Nash equilibrium of the coordination game on `G`. -/
theorem mbrStep_eq_self_iff_isNashEquilibrium [Fintype V] [DecidableEq V] [Fintype C]
    [LinearOrder C] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → C) :
    mbrStep G u = u ↔
      IsNashEquilibrium (fun v (w : V → C) ↦ coordinationPayoff G v (w v) w) u := by
  rw [funext_iff, isNashEquilibrium_coordinationPayoff_iff]
  refine forall_congr' fun v ↦ ⟨fun hv c ↦ ?_, fun hmax ↦ ?_⟩
  · have hle := le_coordinationPayoff_mbrStep G u v c
    rw [hv, coordinationPayoff_eq_card_filter, coordinationPayoff_eq_card_filter, Nat.cast_le]
      at hle
    exact hle
  · dsimp only [mbrStep]
    have huv_le := le_vertexMaxPayoff G v u (u v) (u v)
    have hmax_le : vertexMaxPayoff G v u (u v) ≤ coordinationPayoff G v (u v) u := by
      refine vertexMaxPayoff_le G v u (u v) fun c ↦ ?_
      rw [coordinationPayoff_eq_card_filter, coordinationPayoff_eq_card_filter, Nat.cast_le]
      exact hmax c
    exact ite_eq_left_iff.mpr fun hne ↦ absurd (le_antisymm huv_le hmax_le) hne

/-- Canonical synchronous myopic best-response operator with inertia on ties for binary color
spaces `Fin 2`: vertex $v$ flips to $1 - u(v)$ if and only if $1 - u(v)$ yields strictly higher
coordination payoff than $u(v)$. -/
@[expose] noncomputable def mbrStepTwo [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V → Fin 2) : V → Fin 2 :=
  fun v ↦ if coordinationPayoff G v (u v) u < coordinationPayoff G v (1 - u v) u
    then 1 - u v else u v

/-- Definitional equality for `mbrStepTwo`. -/
theorem mbrStepTwo_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → Fin 2) :
    mbrStepTwo G u = fun v ↦
      if coordinationPayoff G v (u v) u < coordinationPayoff G v (1 - u v) u
      then 1 - u v else u v :=
  rfl

/-- Pointwise evaluation of `mbrStepTwo`. -/
@[simp, grind =]
theorem mbrStepTwo_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → Fin 2)
    (v : V) :
    mbrStepTwo G u v =
      if coordinationPayoff G v (u v) u < coordinationPayoff G v (1 - u v) u
      then 1 - u v else u v :=
  rfl

private lemma fin_two_one_sub_ne (x : Fin 2) : (1 : Fin 2) - x ≠ x := by
  fin_cases x <;> decide

private lemma fin_two_eq_or_eq_one_sub (x c : Fin 2) : c = x ∨ c = 1 - x := by
  fin_cases x <;> fin_cases c <;> decide

private lemma fin_two_perm_one_sub (σ : Equiv.Perm (Fin 2)) (x : Fin 2) :
    σ (1 - x) = 1 - σ x := by
  have hne : σ (1 - x) ≠ σ x := σ.injective.ne (fin_two_one_sub_ne x)
  rcases fin_two_eq_or_eq_one_sub (σ x) (σ (1 - x)) with h | h
  · exact absurd h hne
  · exact h

/-- Over `Fin 2`, `mbrStep` coincides with `mbrStepTwo`. -/
theorem mbrStep_fin_two_eq_mbrStepTwo [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V → Fin 2) :
    mbrStep G u = mbrStepTwo G u := by
  funext v
  dsimp only [mbrStep, mbrStepTwo]
  have hle_self : coordinationPayoff G v (u v) u ≤ vertexMaxPayoff G v u (u v) :=
    le_vertexMaxPayoff G v u (u v) (u v)
  have hle_other : coordinationPayoff G v (1 - u v) u ≤ vertexMaxPayoff G v u (u v) :=
    le_vertexMaxPayoff G v u (u v) (1 - u v)
  split_ifs with h1 h2
  · linarith
  · rfl
  · have hmem := Finset.min'_mem
      (Finset.univ.filter (fun d : Fin 2 ↦ coordinationPayoff G v d u =
        vertexMaxPayoff G v u (u v)))
      (exists_eq_vertexMaxPayoff G v u (u v))
    rw [Finset.mem_filter] at hmem
    rcases fin_two_eq_or_eq_one_sub (u v) (Finset.min' _ _) with heq | heq
    · rw [heq] at hmem
      exact absurd hmem.2 h1
    · exact heq
  · have hle : vertexMaxPayoff G v u (u v) ≤ coordinationPayoff G v (u v) u := by
      refine vertexMaxPayoff_le G v u (u v) fun c ↦ ?_
      rcases fin_two_eq_or_eq_one_sub (u v) c with rfl | rfl <;> linarith
    exact absurd (le_antisymm hle_self hle) h1

/-- Fixed-point characterization of `mbrStepTwo`: `mbrStepTwo G u = u` if and only if `u` is a
pure Nash equilibrium of the binary coordination game on `G`. -/
theorem mbrStepTwo_eq_self_iff_isNashEquilibrium [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → Fin 2) :
    mbrStepTwo G u = u ↔
      IsNashEquilibrium (fun v (w : V → Fin 2) ↦ coordinationPayoff G v (w v) w) u := by
  rw [← mbrStep_fin_two_eq_mbrStepTwo]
  exact mbrStep_eq_self_iff_isNashEquilibrium G u

/-- Equivariance of `mbrStepTwo` under permutations of `Fin 2`. -/
theorem mbrStepTwo_comp_perm [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 2)) (u : V → Fin 2) :
    mbrStepTwo G (σ ∘ u) = σ ∘ mbrStepTwo G u := by
  ext v
  simp only [mbrStepTwo_apply, Function.comp_apply, ← fin_two_perm_one_sub σ (u v),
    coordinationPayoff_perm]
  split_ifs <;> rfl

/-- Induced synchronous myopic best-response operator on `ReducedProfile V (Fin 2)`. -/
@[expose] noncomputable def reducedMbrStepTwo [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ReducedProfile V (Fin 2) → ReducedProfile V (Fin 2) :=
  Quotient.lift (fun u : V → Fin 2 ↦ ⟦mbrStepTwo G u⟧) (by
    intro u u' h
    obtain ⟨σ, rfl⟩ := (partitionSetoid_iff_exists_perm u u').mp h
    rw [mbrStepTwo_comp_perm]
    exact Quotient.sound ((partitionSetoid_iff_exists_perm _ _).mpr ⟨σ, rfl⟩))

/-- Evaluation of `reducedMbrStepTwo G` on a quotient class `⟦u⟧`. -/
@[simp]
theorem reducedMbrStepTwo_mk [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V → Fin 2) :
    reducedMbrStepTwo G ⟦u⟧ = ⟦mbrStepTwo G u⟧ :=
  rfl

/-- Every reduced Nash equilibrium is a fixed point of `reducedMbrStepTwo G`. -/
theorem IsReducedNashEquilibrium.reducedMbrStepTwo_eq_self [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : ReducedProfile V (Fin 2)}
    (ha : IsReducedNashEquilibrium G a) :
    reducedMbrStepTwo G a = a := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep a
  rw [isReducedNashEquilibrium_mk, ← mbrStepTwo_eq_self_iff_isNashEquilibrium] at ha
  rw [reducedMbrStepTwo_mk, ha]

end MyopicBestResponse

section ConcreteWitnesses

/-- On any finite complete graph `⊤ : SimpleGraph V`, a profile `u : V → C` is a Nash equilibrium
of the coordination game if and only if `u` is constant (consensus). -/
theorem isNashEquilibrium_completeGraph_iff_const {V C : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq C] (u : V → C) :
    IsNashEquilibrium (fun v (w : V → C) ↦ coordinationPayoff (⊤ : SimpleGraph V) v (w v) w) u ↔
      ∀ v w : V, u v = u w := by
  rw [isNashEquilibrium_coordinationPayoff_iff]
  constructor
  · intro hne v w
    by_contra hvw
    let Av : Finset V := Finset.univ.filter (fun z ↦ u z = u v)
    let Aw : Finset V := Finset.univ.filter (fun z ↦ u z = u w)
    have hv_mem : v ∈ Av := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
    have hw_mem : w ∈ Aw := Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩
    have hnb_v : ((⊤ : SimpleGraph V).neighborFinset v).filter (fun z ↦ u z = u w) = Aw := by
      ext z
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj,
        Finset.mem_univ, true_and, Aw, and_iff_right_iff_imp]
      rintro hzw rfl
      exact hvw hzw
    have hnb_vv :
        ((⊤ : SimpleGraph V).neighborFinset v).filter (fun z ↦ u z = u v) = Av.erase v := by
      ext z
      simp [Av, and_comm]
    have hnb_w : ((⊤ : SimpleGraph V).neighborFinset w).filter (fun z ↦ u z = u v) = Av := by
      ext z
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj,
        Finset.mem_univ, true_and, Av, and_iff_right_iff_imp]
      rintro hzv rfl
      exact hvw hzv.symm
    have hnb_ww :
        ((⊤ : SimpleGraph V).neighborFinset w).filter (fun z ↦ u z = u w) = Aw.erase w := by
      ext z
      simp [Aw, and_comm]
    have h1 := hne v (u w)
    have h2 := hne w (u v)
    rw [hnb_v, hnb_vv, Finset.card_erase_of_mem hv_mem] at h1
    rw [hnb_w, hnb_ww, Finset.card_erase_of_mem hw_mem] at h2
    have hv_pos : 0 < Av.card := Finset.card_pos.mpr ⟨v, hv_mem⟩
    have hw_pos : 0 < Aw.card := Finset.card_pos.mpr ⟨w, hw_mem⟩
    omega
  · intro hconst v c
    refine Finset.card_le_card fun z hz ↦ ?_
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz ⊢
    exact ⟨hz.1, hconst z v⟩

/-- Consensus potential on $K_4$: the all-zero binary profile on `⊤ : SimpleGraph (Fin 4)` has
potential `6`. -/
theorem coordinationPotential_k4_consensus :
    coordinationPotential (⊤ : SimpleGraph (Fin 4)) (fun _ : Fin 4 ↦ (0 : Fin 2)) = 6 := by
  simp only [coordinationPotential_apply, coordinationPayoff_apply, Finset.sum_const, nsmul_eq_mul,
    mul_one, ↓reduceIte]
  have hsum : (∑ v : Fin 4, ((⊤ : SimpleGraph (Fin 4)).neighborFinset v).card) = 12 := by
    decide
  have hsumR :
      (∑ v : Fin 4, (((⊤ : SimpleGraph (Fin 4)).neighborFinset v).card : ℝ)) = 12 := by
    exact_mod_cast hsum
  linarith

/-- Consensus Nash equilibrium witness on $K_4$: the all-zero profile is a Nash equilibrium on
`⊤ : SimpleGraph (Fin 4)`. -/
theorem isNashEquilibrium_k4_consensus :
    IsNashEquilibrium
      (fun v (w : Fin 4 → Fin 2) ↦ coordinationPayoff (⊤ : SimpleGraph (Fin 4)) v (w v) w)
      (fun _ : Fin 4 ↦ (0 : Fin 2)) :=
  (isNashEquilibrium_completeGraph_iff_const _).mpr fun _ _ ↦ rfl

/-- Consensus MBR fixed-point witness on $K_4$. -/
theorem mbrStep_k4_consensus :
    mbrStep (⊤ : SimpleGraph (Fin 4)) (fun _ : Fin 4 ↦ (0 : Fin 2)) =
      (fun _ : Fin 4 ↦ (0 : Fin 2)) :=
  (mbrStep_eq_self_iff_isNashEquilibrium _ _).mpr isNashEquilibrium_k4_consensus

/-- Consensus binary MBR fixed-point witness on $K_4$. -/
theorem mbrStepTwo_k4_consensus :
    mbrStepTwo (⊤ : SimpleGraph (Fin 4)) (fun _ : Fin 4 ↦ (0 : Fin 2)) =
      (fun _ : Fin 4 ↦ (0 : Fin 2)) :=
  (mbrStepTwo_eq_self_iff_isNashEquilibrium _ _).mpr isNashEquilibrium_k4_consensus

/-- Every pure Nash equilibrium on $K_4$ is a consensus profile. -/
theorem isNashEquilibrium_k4_iff_const {C : Type*} [DecidableEq C] (u : Fin 4 → C) :
    IsNashEquilibrium
      (fun v (w : Fin 4 → C) ↦ coordinationPayoff (⊤ : SimpleGraph (Fin 4)) v (w v) w) u ↔
      ∀ v w : Fin 4, u v = u w :=
  isNashEquilibrium_completeGraph_iff_const u

/-- Non-consensus failure on $K_4$: the balanced two-cluster profile `![0, 0, 1, 1]` is not a
Nash equilibrium on `⊤ : SimpleGraph (Fin 4)`. -/
theorem not_isNashEquilibrium_k4_balanced :
    ¬ IsNashEquilibrium
      (fun v (w : Fin 4 → Fin 2) ↦ coordinationPayoff (⊤ : SimpleGraph (Fin 4)) v (w v) w)
      ![(0 : Fin 2), 0, 1, 1] := by
  rw [isNashEquilibrium_k4_iff_const]
  intro h
  have h02 : (![(0 : Fin 2), 0, 1, 1] 0) = (![(0 : Fin 2), 0, 1, 1] 2) := h 0 2
  simp at h02

/-- Consensus potential on $C_4$: the all-zero binary profile on `SimpleGraph.cycleGraph 4` has
potential `4`. -/
theorem coordinationPotential_c4_consensus :
    coordinationPotential (SimpleGraph.cycleGraph 4) (fun _ : Fin 4 ↦ (0 : Fin 2)) = 4 := by
  simp only [coordinationPotential_apply, coordinationPayoff_apply, ↓reduceIte, Finset.sum_const,
    nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  have hsum : (∑ v : Fin 4, (SimpleGraph.cycleGraph 4).degree v) = 8 := by decide
  have hsumR : (∑ v : Fin 4, ((SimpleGraph.cycleGraph 4).degree v : ℝ)) = 8 := by
    exact_mod_cast hsum
  linarith

/-- Consensus Nash equilibrium witness on $C_4$. -/
theorem isNashEquilibrium_c4_consensus :
    IsNashEquilibrium
      (fun v (w : Fin 4 → Fin 2) ↦ coordinationPayoff (SimpleGraph.cycleGraph 4) v (w v) w)
      (fun _ : Fin 4 ↦ (0 : Fin 2)) := by
  rw [isNashEquilibrium_coordinationPayoff_iff]
  intro v c
  fin_cases v <;> fin_cases c <;> decide

/-- Consensus MBR fixed-point witness on $C_4$. -/
theorem mbrStep_c4_consensus :
    mbrStep (SimpleGraph.cycleGraph 4) (fun _ : Fin 4 ↦ (0 : Fin 2)) =
      (fun _ : Fin 4 ↦ (0 : Fin 2)) :=
  (mbrStep_eq_self_iff_isNashEquilibrium _ _).mpr isNashEquilibrium_c4_consensus

/-- Consensus binary MBR fixed-point witness on $C_4$. -/
theorem mbrStepTwo_c4_consensus :
    mbrStepTwo (SimpleGraph.cycleGraph 4) (fun _ : Fin 4 ↦ (0 : Fin 2)) =
      (fun _ : Fin 4 ↦ (0 : Fin 2)) :=
  (mbrStepTwo_eq_self_iff_isNashEquilibrium _ _).mpr isNashEquilibrium_c4_consensus

/-- Non-consensus potential on $C_4$: the two-cluster profile `![0, 0, 1, 1]` on
`SimpleGraph.cycleGraph 4` has potential `2`. -/
theorem coordinationPotential_c4_nonconsensus :
    coordinationPotential (SimpleGraph.cycleGraph 4) ![(0 : Fin 2), 0, 1, 1] = 2 := by
  simp only [coordinationPotential_apply, coordinationPayoff_eq_card_filter]
  have hsum :
      (∑ v : Fin 4,
        ((SimpleGraph.cycleGraph 4).neighborFinset v |>.filter
          (fun w ↦ ![(0 : Fin 2), 0, 1, 1] w = ![(0 : Fin 2), 0, 1, 1] v)).card) = 4 := by
    decide
  have hsumR :
      (∑ v : Fin 4,
        (((SimpleGraph.cycleGraph 4).neighborFinset v |>.filter
          (fun w ↦ ![(0 : Fin 2), 0, 1, 1] w = ![(0 : Fin 2), 0, 1, 1] v)).card : ℝ)) = 4 := by
    exact_mod_cast hsum
  linarith

/-- Non-consensus Nash equilibrium witness on $C_4$: `![0, 0, 1, 1]` is a pure Nash equilibrium
on `SimpleGraph.cycleGraph 4`. -/
theorem isNashEquilibrium_c4_nonconsensus :
    IsNashEquilibrium
      (fun v (w : Fin 4 → Fin 2) ↦ coordinationPayoff (SimpleGraph.cycleGraph 4) v (w v) w)
      ![(0 : Fin 2), 0, 1, 1] := by
  rw [isNashEquilibrium_coordinationPayoff_iff]
  intro v c
  fin_cases v <;> fin_cases c <;> decide

/-- Non-consensus MBR fixed-point witness on $C_4$. -/
theorem mbrStep_c4_nonconsensus :
    mbrStep (SimpleGraph.cycleGraph 4) ![(0 : Fin 2), 0, 1, 1] = ![(0 : Fin 2), 0, 1, 1] :=
  (mbrStep_eq_self_iff_isNashEquilibrium _ _).mpr isNashEquilibrium_c4_nonconsensus

/-- Non-consensus binary MBR fixed-point witness on $C_4$. -/
theorem mbrStepTwo_c4_nonconsensus :
    mbrStepTwo (SimpleGraph.cycleGraph 4) ![(0 : Fin 2), 0, 1, 1] = ![(0 : Fin 2), 0, 1, 1] :=
  (mbrStepTwo_eq_self_iff_isNashEquilibrium _ _).mpr isNashEquilibrium_c4_nonconsensus

/-- The non-consensus Nash equilibrium `![0, 0, 1, 1]` on $C_4$ defines a reduced profile distinct
from the consensus class. -/
theorem reduced_c4_nonconsensus_ne_consensus :
    (⟦![(0 : Fin 2), 0, 1, 1]⟧ : ReducedProfile (Fin 4) (Fin 2)) ≠
      ⟦fun _ : Fin 4 ↦ (0 : Fin 2)⟧ := by
  intro h
  have hker := (partitionSetoid_iff _ _).mp (Quotient.exact h) 0 2
  simp at hker

/-- The alternating profile `![0, 1, 0, 1]` on $C_4$ is not a Nash equilibrium. -/
theorem not_isNashEquilibrium_c4_alternating :
    ¬ IsNashEquilibrium
      (fun v (w : Fin 4 → Fin 2) ↦ coordinationPayoff (SimpleGraph.cycleGraph 4) v (w v) w)
      ![(0 : Fin 2), 1, 0, 1] := by
  rw [isNashEquilibrium_coordinationPayoff_iff]
  intro h
  have h01 := h 0 1
  revert h01
  decide

/-- Under `mbrStepTwo` on $C_4$, the alternating profile `![0, 1, 0, 1]` flips to
`![1, 0, 1, 0]`. -/
theorem mbrStepTwo_c4_alternating :
    mbrStepTwo (SimpleGraph.cycleGraph 4) ![(0 : Fin 2), 1, 0, 1] = ![(1 : Fin 2), 0, 1, 0] := by
  ext v
  simp only [mbrStepTwo_apply, coordinationPayoff_eq_card_filter, Nat.cast_lt]
  fin_cases v <;> decide

/-- In the quotient `ReducedProfile (Fin 4) (Fin 2)`, the alternating cycle on $C_4$ collapses to a
fixed point of `reducedMbrStepTwo`. -/
theorem reducedMbrStepTwo_c4_alternating :
    reducedMbrStepTwo (SimpleGraph.cycleGraph 4) ⟦![(0 : Fin 2), 1, 0, 1]⟧ =
      ⟦![(0 : Fin 2), 1, 0, 1]⟧ := by
  rw [reducedMbrStepTwo_mk, mbrStepTwo_c4_alternating]
  refine Quotient.sound ((partitionSetoid_iff_exists_perm _ _).mpr ⟨Equiv.swap 0 1, ?_⟩)
  ext v
  fin_cases v <;> decide

end ConcreteWitnesses

end GameTheory

end
