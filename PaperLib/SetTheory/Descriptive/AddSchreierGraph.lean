module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.Grid.UnitCube
public import PaperLib.SetTheory.Descriptive.BernoulliFreePart
public import PaperLib.SetTheory.Descriptive.BorelChromatic
public import PaperLib.SetTheory.Descriptive.Defs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Topology.Baire.BaireMeasurable

import Mathlib.Data.Nat.Log
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Additive Schreier Graphs, Universal Borel Shift Maps, and Chromatic Lower Bounds

This module develops additive-action Schreier graphs `AddAction.schreierGraph` and their
specialization `AddAction.stdIntSchreierGraph` to the standard symmetric generating set
`Combinatorics.Grid.stdIntGenSet n` of $\mathbb{Z}^n$, together with two foundational theorems
in descriptive graph combinatorics for free Borel $\mathbb{Z}^n$-actions:

1. **Universal Borel equivariant embedding into $F(2^{\mathbb{Z}^n})$**: every free Borel
   $\mathbb{Z}^n$-action on a standard Borel space $X$ admits a Borel $\mathbb{Z}^n$-equivariant
   map into the free part $F(2^{\mathbb{Z}^n})$ of the Bernoulli shift, constructed via a
   hierarchical greedy maximal independent set scheme over dyadic scales. Consequently, the
   standard Schreier graph of $F(2^{\mathbb{Z}^n})$ has maximal Borel chromatic number among all
   free Borel $\mathbb{Z}^n$-actions.
2. **Baire-category lower bound**: for every $n \ge 1$, the free part $F(2^{\mathbb{Z}^n})$ is a
   dense $G_\delta$ subset of $2^{\mathbb{Z}^n}$, and any Borel $2$-coloring of its standard
   Schreier graph violates the property of Baire; hence
   $3 \le \chi_B(\Gamma_{\mathrm{std}}(F(2^{\mathbb{Z}^n})))$. In contrast, the discrete integer
   lattice graph $\mathbb{Z}^n$ has exact Borel chromatic number $2$ for $n \ge 1$.

All results are proved under standard Lean axioms.

## Main declarations

- `Combinatorics.Grid.stdIntGenFinset`, `Combinatorics.Grid.stdIntGenSet`: the symmetric standard
  generating set $\{\pm e_0, \dots, \pm e_{n-1}\}$ of $\mathbb{Z}^n$ of cardinality $2n$.
- `AddAction.IsFreeAction`, `AddAction.schreierGraph`, `AddAction.stdIntSchreierGraph`:
  freeness and Schreier graphs for additive group actions, bounded-degree and Borelness criteria,
  canonical identifications with `Descriptive.stdSchreierGraph` and `SimpleGraph.intLatticeGraph`,
  and equivariant graph-homomorphism pullbacks.
- `Descriptive.exists_measurable_equivariant_addFreePart_bool`,
  `Descriptive.borelChromaticNumber_stdIntSchreierGraph_le_addFreePart`: universal Borel
  equivariant map into $F(2^{\mathbb{Z}^n})$ and maximality of its Borel chromatic number.
- `Descriptive.dense_addFreePart_bool_intVec`,
  `Descriptive.three_le_borelChromaticNumber_stdSchreierGraph`: density of $F(2^{\mathbb{Z}^n})$
  and the lower bound $3 \le \chi_B(\Gamma_{\mathrm{std}}(F(2^{\mathbb{Z}^n})))$.
- `SimpleGraph.borelChromaticNumber_intLatticeGraph`: exact Borel chromatic number $2$ for the
  integer lattice graph on $\mathbb{Z}^n$ ($n \ge 1$).

## Source correspondence

- `\label{def:add-schreier-std-gen}`: `Combinatorics.Grid.stdIntGenFinset`,
  `Combinatorics.Grid.stdIntGenSet`, `Combinatorics.Grid.card_stdIntGenFinset`,
  `Combinatorics.Grid.neg_stdIntGenSet`, `Combinatorics.Grid.zero_notMem_stdIntGenSet`.
- `\label{def:add-schreier-graph}`: `AddAction.IsFreeAction`, `AddAction.schreierGraph`,
  `AddAction.stdIntSchreierGraph`, `AddAction.schreierGraphHomOfEquivariant`.
- `\label{thm:add-schreier-properties}`: `AddAction.schreierGraph_hasBoundedDegree`,
  `AddAction.schreierGraph_isBorelGraph`, `AddAction.schreierGraph_isLocallyFiniteBorelGraph`,
  `AddAction.stdIntSchreierGraph_hasBoundedDegree`, `AddAction.stdIntSchreierGraph_isBorelGraph`,
  `AddAction.stdIntSchreierGraph_addFreePart`, `AddAction.stdIntSchreierGraph_intVec`,
  `AddAction.borelChromaticNumber_schreierGraph_le_of_measurable_equivariant`.
- `\label{thm:add-schreier-universal-equivariant}`:
  `Descriptive.exists_measurable_equivariant_addFreePart_bool`,
  `Descriptive.borelChromaticNumber_stdIntSchreierGraph_le_addFreePart`.
- `\label{thm:add-schreier-baire-lower-bound}`:
  `Descriptive.dense_addFreePart_bool_intVec`,
  `Descriptive.three_le_borelChromaticNumber_stdSchreierGraph`,
  `SimpleGraph.borelChromaticNumber_intLatticeGraph`.
-/

public section

open scoped Pointwise Topology

/-! ### Standard symmetric generating set of `ℤⁿ` -/

namespace Combinatorics.Grid

/-- The finite symmetric generating set $\{\pm e_0, \dots, \pm e_{n-1}\}$ of $\mathbb{Z}^n$. -/
@[expose] def stdIntGenFinset (n : ℕ) : Finset (Fin n → ℤ) :=
  Finset.univ.biUnion fun k : Fin n ↦ {stdBasisVec n k, -stdBasisVec n k}

/-- Definitional expansion of `Combinatorics.Grid.stdIntGenFinset`. -/
lemma stdIntGenFinset_def (n : ℕ) :
    stdIntGenFinset n =
      Finset.univ.biUnion fun k : Fin n ↦ {stdBasisVec n k, -stdBasisVec n k} := rfl

@[simp, grind =]
lemma mem_stdIntGenFinset_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ stdIntGenFinset n ↔ ∃ k : Fin n, v = stdBasisVec n k ∨ v = -stdBasisVec n k := by
  simp [stdIntGenFinset_def]

/-- The standard generating finset `stdIntGenFinset n` is symmetric under negation. -/
lemma neg_stdIntGenFinset (n : ℕ) : -(stdIntGenFinset n) = stdIntGenFinset n := by
  ext v
  simp only [Finset.mem_neg, mem_stdIntGenFinset_iff]
  constructor
  · rintro ⟨w, ⟨k, rfl | rfl⟩, rfl⟩
    · exact ⟨k, Or.inr rfl⟩
    · exact ⟨k, Or.inl (neg_neg _)⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨-stdBasisVec n k, ⟨k, Or.inr rfl⟩, neg_neg _⟩
    · exact ⟨stdBasisVec n k, ⟨k, Or.inl rfl⟩, rfl⟩

/-- The cardinality of `Combinatorics.Grid.stdIntGenFinset n` is `2 * n`. -/
theorem card_stdIntGenFinset (n : ℕ) : (stdIntGenFinset n).card = 2 * n := by
  rw [stdIntGenFinset_def, Finset.card_biUnion]
  · have hpair : ∀ k : Fin n,
        ({stdBasisVec n k, -stdBasisVec n k} : Finset (Fin n → ℤ)).card = 2 := by
      intro k
      apply Finset.card_pair
      intro h
      have hk := congr_fun h k
      simp [stdBasisVec_self] at hk
    simp [hpair, mul_comm]
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
    have hv1 : (v k₁).natAbs = 1 := by
      rcases hv₁ with rfl | rfl <;> simp [stdBasisVec_self]
    have hv2 : v k₁ = 0 := by
      rcases hv₂ with rfl | rfl <;> simp [stdBasisVec_ne hne]
    simp [hv2] at hv1

/-- The standard symmetric generating set $\{\pm e_0, \dots, \pm e_{n-1}\} \subseteq \mathbb{Z}^n$
as a `Set`. -/
@[expose] def stdIntGenSet (n : ℕ) : Set (Fin n → ℤ) :=
  (stdIntGenFinset n : Set (Fin n → ℤ))

/-- Definitional expansion of `Combinatorics.Grid.stdIntGenSet`. -/
lemma stdIntGenSet_def (n : ℕ) :
    stdIntGenSet n = (stdIntGenFinset n : Set (Fin n → ℤ)) := rfl

@[simp, grind =]
lemma mem_stdIntGenSet_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ stdIntGenSet n ↔ ∃ k : Fin n, v = stdBasisVec n k ∨ v = -stdBasisVec n k := by
  simp [stdIntGenSet_def]

/-- The standard generating set `stdIntGenSet n` is symmetric under negation. -/
lemma neg_stdIntGenSet (n : ℕ) : -stdIntGenSet n = stdIntGenSet n := by
  ext v
  simp only [Set.mem_neg, mem_stdIntGenSet_iff]
  constructor
  · rintro ⟨k, h | h⟩
    · exact ⟨k, Or.inr (neg_eq_iff_eq_neg.mp h)⟩
    · exact ⟨k, Or.inl (neg_inj.mp h)⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨k, Or.inr rfl⟩
    · exact ⟨k, Or.inl (neg_neg _)⟩

/-- The zero vector does not belong to `Combinatorics.Grid.stdIntGenSet n`. -/
lemma zero_notMem_stdIntGenSet (n : ℕ) : (0 : Fin n → ℤ) ∉ stdIntGenSet n := by
  rw [mem_stdIntGenSet_iff]
  rintro ⟨k, hk | hk⟩
  · exact stdBasisVec_ne_zero k hk.symm
  · exact stdBasisVec_ne_zero k (neg_eq_zero.mp hk.symm)

/-- The standard generating set `stdIntGenSet n` is finite. -/
lemma finite_stdIntGenSet (n : ℕ) : (stdIntGenSet n).Finite := by
  rw [stdIntGenSet_def]
  exact Finset.finite_toSet _

/-- The standard generating set `stdIntGenSet n` is countable. -/
lemma countable_stdIntGenSet (n : ℕ) : (stdIntGenSet n).Countable :=
  (finite_stdIntGenSet n).countable

end Combinatorics.Grid

/-! ### Free additive actions and additive Schreier graphs -/

namespace AddAction

section FreeAction

/-- An additive group action of `G` on `X` is **free** if only `0 : G` has a fixed point. -/
@[expose] def IsFreeAction (G X : Type*) [AddGroup G] [AddAction G X] : Prop :=
  ∀ (g : G) (x : X), g +ᵥ x = x → g = 0

/-- Definitional expansion of `AddAction.IsFreeAction`. -/
lemma isFreeAction_def (G X : Type*) [AddGroup G] [AddAction G X] :
    IsFreeAction G X = ∀ (g : G) (x : X), g +ᵥ x = x → g = 0 := rfl

@[simp, grind =]
lemma isFreeAction_iff {G X : Type*} [AddGroup G] [AddAction G X] :
    IsFreeAction G X ↔ ∀ (g : G) (x : X), g +ᵥ x = x → g = 0 := Iff.rfl

/-- If `G` acts freely on `X` and `g +ᵥ x = x`, then `g = 0`. -/
lemma IsFreeAction.eq_zero_of_vadd_eq {G X : Type*} [AddGroup G] [AddAction G X]
    (hfree : IsFreeAction G X) {g : G} {x : X} (h : g +ᵥ x = x) : g = 0 :=
  hfree g x h

/-- For a free additive action of `G` on `X`, the orbit map `g ↦ g +ᵥ x` is injective. -/
lemma IsFreeAction.vadd_left_injective {G X : Type*} [AddGroup G] [AddAction G X]
    (hfree : IsFreeAction G X) (x : X) : Function.Injective fun g : G ↦ g +ᵥ x := by
  intro g₁ g₂ h
  dsimp only at h
  have h0 : (-g₂ + g₁) +ᵥ x = x := by
    rw [add_vadd, h, neg_vadd_vadd]
  have heq : -g₂ + g₁ = 0 := hfree.eq_zero_of_vadd_eq h0
  exact eq_of_neg_add_eq_zero heq |>.symm

/-- Left translation of an additive group on itself is a free action. -/
theorem isFreeAction_self (G : Type*) [AddGroup G] : IsFreeAction G G := by
  intro g x h
  simpa using h

/-- The Bernoulli shift action on `Descriptive.addFreePart A G` is free. -/
theorem isFreeAction_addFreePart (A G : Type*) [AddCommGroup G] :
    IsFreeAction G (Descriptive.addFreePart A G) := by
  intro g x h
  rw [Descriptive.vadd_addFreePart_eq_freeShift] at h
  exact Descriptive.eq_zero_of_freeShift_eq h

end FreeAction

section SchreierGraph

/-- The **Schreier graph** `AddAction.schreierGraph G S X` on `X` induced by a subset `S : Set G`
of generators for an additive group action: vertices `x ≠ y` are adjacent iff
`∃ s ∈ S, s +ᵥ x = y ∨ s +ᵥ y = x`. -/
@[expose] def schreierGraph (G : Type*) (S : Set G) (X : Type*) [AddGroup G] [AddAction G X] :
    SimpleGraph X :=
  SimpleGraph.fromRel fun x y ↦ ∃ s ∈ S, s +ᵥ x = y

/-- Definitional expansion of `AddAction.schreierGraph`. -/
lemma schreierGraph_def (G : Type*) (S : Set G) (X : Type*) [AddGroup G] [AddAction G X] :
    schreierGraph G S X = SimpleGraph.fromRel (fun x y ↦ ∃ s ∈ S, s +ᵥ x = y) := rfl

section SchreierGraphProps

variable {G X : Type*} [AddGroup G] [AddAction G X]

@[simp, grind =]
lemma schreierGraph_adj {S : Set G} {x y : X} :
    (schreierGraph G S X).Adj x y ↔ x ≠ y ∧ ∃ s ∈ S, s +ᵥ x = y ∨ s +ᵥ y = x := by
  simp only [schreierGraph_def, SimpleGraph.fromRel_adj]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact ⟨s, hs, Or.inl h⟩
    · exact ⟨s, hs, Or.inr h⟩
  · rintro ⟨s, hs, h | h⟩
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨s, hs, h⟩

/-- When `S` is symmetric under negation (`-S = S`), `x` and `y` are adjacent in
`AddAction.schreierGraph G S X` iff `x ≠ y` and `∃ s ∈ S, s +ᵥ x = y`. -/
lemma schreierGraph_adj_of_neg_eq {S : Set G} (hS : -S = S) {x y : X} :
    (schreierGraph G S X).Adj x y ↔ x ≠ y ∧ ∃ s ∈ S, s +ᵥ x = y := by
  rw [schreierGraph_adj]
  refine and_congr_right' ⟨?_, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, Or.inl h⟩⟩
  rintro ⟨s, hs, h | h⟩
  · exact ⟨s, hs, h⟩
  · refine ⟨-s, ?_, by rw [← h, neg_vadd_vadd]⟩
    have : -s ∈ -S := Set.neg_mem_neg.mpr hs
    rwa [hS] at this

/-- For a finite subset `S : Finset G`, `AddAction.schreierGraph G (S : Set G) X` has bounded
degree at most `(S ∪ -S).card`. -/
theorem schreierGraph_hasBoundedDegree [DecidableEq G] (S : Finset G) :
    (schreierGraph G (S : Set G) X).HasBoundedDegree ((S ∪ -S).card) := by
  classical
  rw [SimpleGraph.hasBoundedDegree_iff]
  intro x
  have hsub : (schreierGraph G (S : Set G) X).neighborSet x ⊆
      (((S ∪ -S).image (fun g : G ↦ g +ᵥ x) : Finset X) : Set X) := by
    intro y hy
    rw [SimpleGraph.mem_neighborSet, schreierGraph_adj] at hy
    obtain ⟨_, s, hs, h | h⟩ := hy
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, Finset.mem_union_left _ hs, h⟩)
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨-s, Finset.mem_union_right _ (Finset.mem_neg.mpr (by simpa using hs)),
          by rw [← h, neg_vadd_vadd]⟩)
  calc ((schreierGraph G (S : Set G) X).neighborSet x).encard
      ≤ (((S ∪ -S).image (fun g : G ↦ g +ᵥ x) : Finset X) : Set X).encard :=
        Set.encard_le_encard hsub
    _ = (((S ∪ -S).image (fun g : G ↦ g +ᵥ x)).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((S ∪ -S).card : ℕ∞) := by exact_mod_cast Finset.card_image_le

/-- When `S : Finset G` is symmetric under negation (`-S = S`),
`AddAction.schreierGraph G (S : Set G) X` has bounded degree `S.card`. -/
theorem schreierGraph_hasBoundedDegree_of_neg_eq [DecidableEq G] {S : Finset G} (hS : -S = S) :
    (schreierGraph G (S : Set G) X).HasBoundedDegree S.card := by
  simpa [hS] using schreierGraph_hasBoundedDegree (X := X) S

/-- When `S` is countable and `G` acts measurably by const-vadd on a standard Borel space `X`,
`AddAction.schreierGraph G S X` is a Borel graph (`SimpleGraph.IsBorelGraph`). -/
theorem schreierGraph_isBorelGraph [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstVAdd G X] {S : Set G} (hS : S.Countable) :
    (schreierGraph G S X).IsBorelGraph := by
  rw [SimpleGraph.isBorelGraph_iff]
  have : Countable S := hS.to_subtype
  have heq : {p : X × X | (schreierGraph G S X).Adj p.1 p.2} =
      {p : X × X | p.1 = p.2}ᶜ ∩
        ⋃ s : S, ({p : X × X | s.1 +ᵥ p.1 = p.2} ∪ {p : X × X | s.1 +ᵥ p.2 = p.1}) := by
    ext ⟨x, y⟩
    simp [schreierGraph_adj]
  rw [heq]
  refine (Measurable.measurableSet_eq_of_standardBorel measurable_fst measurable_snd).compl.inter ?_
  refine MeasurableSet.iUnion fun s ↦ MeasurableSet.union ?_ ?_
  · exact Measurable.measurableSet_eq_of_standardBorel
      ((measurable_const_vadd s.1).comp measurable_fst) measurable_snd
  · exact Measurable.measurableSet_eq_of_standardBorel
      ((measurable_const_vadd s.1).comp measurable_snd) measurable_fst

/-- When `S : Finset G` and `G` acts measurably by const-vadd on a standard Borel space `X`,
`AddAction.schreierGraph G (S : Set G) X` is a locally finite Borel graph. -/
theorem schreierGraph_isLocallyFiniteBorelGraph [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstVAdd G X] (S : Finset G) :
    (schreierGraph G (S : Set G) X).IsLocallyFiniteBorelGraph := by
  classical
  have hB := schreierGraph_isBorelGraph (G := G) (X := X) S.countable_toSet
  exact hB.isLocallyFiniteBorelGraph_of_hasBoundedDegree (schreierGraph_hasBoundedDegree S)

end SchreierGraphProps

section StdIntSchreierGraph

/-- The **standard $\mathbb{Z}^n$-Schreier graph** on a space `X` equipped with an additive action
of `Fin n → ℤ`, generated by the standard symmetric basis `Combinatorics.Grid.stdIntGenSet n`. -/
@[expose] def stdIntSchreierGraph (n : ℕ) (X : Type*) [AddAction (Fin n → ℤ) X] : SimpleGraph X :=
  schreierGraph (Fin n → ℤ) (Combinatorics.Grid.stdIntGenSet n) X

/-- Definitional expansion of `AddAction.stdIntSchreierGraph`. -/
lemma stdIntSchreierGraph_def (n : ℕ) (X : Type*) [AddAction (Fin n → ℤ) X] :
    stdIntSchreierGraph n X =
      schreierGraph (Fin n → ℤ) (Combinatorics.Grid.stdIntGenSet n) X := rfl

/-- Adjacency characterization for `AddAction.stdIntSchreierGraph`. -/
lemma stdIntSchreierGraph_adj_iff {n : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X] {x y : X} :
    (stdIntSchreierGraph n X).Adj x y ↔
      x ≠ y ∧ ∃ k : Fin n,
        Combinatorics.Grid.stdBasisVec n k +ᵥ x = y ∨
          (-Combinatorics.Grid.stdBasisVec n k) +ᵥ x = y := by
  rw [stdIntSchreierGraph_def,
    schreierGraph_adj_of_neg_eq (Combinatorics.Grid.neg_stdIntGenSet n)]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨s, hs, h⟩
    rw [Combinatorics.Grid.mem_stdIntGenSet_iff] at hs
    rcases hs with ⟨k, rfl | rfl⟩
    · exact ⟨k, Or.inl h⟩
    · exact ⟨k, Or.inr h⟩
  · rintro ⟨k, h | h⟩
    · exact ⟨Combinatorics.Grid.stdBasisVec n k,
        Combinatorics.Grid.mem_stdIntGenSet_iff.mpr ⟨k, Or.inl rfl⟩, h⟩
    · exact ⟨-Combinatorics.Grid.stdBasisVec n k,
        Combinatorics.Grid.mem_stdIntGenSet_iff.mpr ⟨k, Or.inr rfl⟩, h⟩

/-- The standard $\mathbb{Z}^n$-Schreier graph has bounded degree `2 * n`. -/
theorem stdIntSchreierGraph_hasBoundedDegree (n : ℕ) (X : Type*) [AddAction (Fin n → ℤ) X] :
    (stdIntSchreierGraph n X).HasBoundedDegree (2 * n) := by
  rw [stdIntSchreierGraph_def, Combinatorics.Grid.stdIntGenSet_def,
    ← Combinatorics.Grid.card_stdIntGenFinset n]
  exact schreierGraph_hasBoundedDegree_of_neg_eq (Combinatorics.Grid.neg_stdIntGenFinset n)

/-- For a measurable $\mathbb{Z}^n$-action on a standard Borel space `X`,
`AddAction.stdIntSchreierGraph n X` is a Borel graph. -/
theorem stdIntSchreierGraph_isBorelGraph (n : ℕ) (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X] :
    (stdIntSchreierGraph n X).IsBorelGraph :=
  schreierGraph_isBorelGraph (Combinatorics.Grid.countable_stdIntGenSet n)

/-- For a measurable $\mathbb{Z}^n$-action on a standard Borel space `X`,
`AddAction.stdIntSchreierGraph n X` is a locally finite Borel graph. -/
theorem stdIntSchreierGraph_isLocallyFiniteBorelGraph (n : ℕ) (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X] :
    (stdIntSchreierGraph n X).IsLocallyFiniteBorelGraph := by
  rw [stdIntSchreierGraph_def, Combinatorics.Grid.stdIntGenSet_def]
  exact schreierGraph_isLocallyFiniteBorelGraph (Combinatorics.Grid.stdIntGenFinset n)

/-- On the free part `Descriptive.addFreePart A (Fin n → ℤ)`, `AddAction.stdIntSchreierGraph`
coincides with `Descriptive.stdSchreierGraph A n`. -/
theorem stdIntSchreierGraph_addFreePart (A : Type*) (n : ℕ) :
    stdIntSchreierGraph n (Descriptive.addFreePart A (Fin n → ℤ)) =
      Descriptive.stdSchreierGraph A n := by
  ext x y
  rw [stdIntSchreierGraph_adj_iff, Descriptive.stdSchreierGraph_adj_iff]
  simp only [Descriptive.vadd_addFreePart_eq_freeShift]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨k, hk | hk⟩
  · exact Combinatorics.Grid.stdBasisVec_ne_zero k (Descriptive.eq_zero_of_freeShift_eq hk)
  · exact Combinatorics.Grid.stdBasisVec_ne_zero k
      (neg_eq_zero.mp (Descriptive.eq_zero_of_freeShift_eq hk))

/-- On `Fin n → ℤ` acting on itself by addition, `AddAction.stdIntSchreierGraph n (Fin n → ℤ)`
coincides with the integer lattice graph `SimpleGraph.intLatticeGraph n`. -/
theorem stdIntSchreierGraph_intVec (n : ℕ) :
    stdIntSchreierGraph n (Fin n → ℤ) = SimpleGraph.intLatticeGraph n := by
  ext x y
  rw [stdIntSchreierGraph_adj_iff, SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord]
  constructor
  · rintro ⟨_, k, hk | hk⟩
    · refine ⟨k, fun j hj ↦ ?_, ?_⟩
      · have hkj := congr_fun hk j
        simpa [Combinatorics.Grid.stdBasisVec_ne hj] using hkj
      · have hkk := congr_fun hk k
        simp only [vadd_eq_add, Pi.add_apply, Combinatorics.Grid.stdBasisVec_self] at hkk
        rw [show x k - y k = -1 by omega]
        norm_num
    · refine ⟨k, fun j hj ↦ ?_, ?_⟩
      · have hkj := congr_fun hk j
        simpa [Combinatorics.Grid.stdBasisVec_ne hj] using hkj
      · have hkk := congr_fun hk k
        simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply,
          Combinatorics.Grid.stdBasisVec_self] at hkk
        rw [show x k - y k = 1 by omega]
        norm_num
  · rintro ⟨k, hother, hdiff⟩
    have hne : x ≠ y := by
      intro hxy
      subst hxy
      simp at hdiff
    refine ⟨hne, k, ?_⟩
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdiff with h1 | h1
    · right
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp [Combinatorics.Grid.stdBasisVec_self]
        omega
      · simp [Combinatorics.Grid.stdBasisVec_ne hjk, hother j hjk]
    · left
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp [Combinatorics.Grid.stdBasisVec_self]
        omega
      · simp [Combinatorics.Grid.stdBasisVec_ne hjk, hother j hjk]

end StdIntSchreierGraph

section EquivariantHom

/-- An equivariant map into a free additive `G`-space is injective on every orbit. -/
theorem orbit_injective_of_equivariant {G X Y : Type*} [AddGroup G] [AddAction G X] [AddAction G Y]
    {φ : X → Y}
    (hφ : ∀ (g : G) (x : X), φ (g +ᵥ x) = g +ᵥ φ x)
    (hfree : IsFreeAction G Y) {x : X} {g₁ g₂ : G}
    (h : φ (g₁ +ᵥ x) = φ (g₂ +ᵥ x)) : g₁ = g₂ := by
  rw [hφ, hφ] at h
  exact hfree.vadd_left_injective (φ x) h

/-- A `G`-equivariant map `φ : X → Y` into a free `G`-space induces a graph homomorphism
from `AddAction.schreierGraph G S X` to `AddAction.schreierGraph G S Y`. -/
@[expose] def schreierGraphHomOfEquivariant (G : Type*) (S : Set G) [AddGroup G]
    {X Y : Type*} [AddAction G X] [AddAction G Y]
    (φ : X → Y) (hφ : ∀ (g : G) (x : X), φ (g +ᵥ x) = g +ᵥ φ x)
    (hfree : IsFreeAction G Y) :
    schreierGraph G S X →g schreierGraph G S Y where
  toFun := φ
  map_rel' := by
    intro x y hadj
    rw [schreierGraph_adj] at hadj ⊢
    obtain ⟨hne, s, hs, h | h⟩ := hadj
    · have hs0 : s ≠ 0 := by
        rintro rfl
        exact hne (by simpa using h)
      refine ⟨fun hEq ↦ hs0 (hfree.eq_zero_of_vadd_eq (x := φ x) ?_), s, hs, Or.inl ?_⟩
      · rw [← hφ, h, hEq]
      · rw [← hφ, h]
    · have hs0 : s ≠ 0 := by
        rintro rfl
        exact hne (by simpa using h.symm)
      refine ⟨fun hEq ↦ hs0 (hfree.eq_zero_of_vadd_eq (x := φ y) ?_), s, hs, Or.inr ?_⟩
      · rw [← hφ, h, ← hEq]
      · rw [← hφ, h]

/-- Definitional expansion of `AddAction.schreierGraphHomOfEquivariant`. -/
lemma schreierGraphHomOfEquivariant_def (G : Type*) (S : Set G) [AddGroup G]
    {X Y : Type*} [AddAction G X] [AddAction G Y]
    (φ : X → Y) (hφ : ∀ (g : G) (x : X), φ (g +ᵥ x) = g +ᵥ φ x)
    (hfree : IsFreeAction G Y) :
    (schreierGraphHomOfEquivariant G S φ hφ hfree : X → Y) = φ := rfl

@[simp, grind =]
lemma schreierGraphHomOfEquivariant_apply (G : Type*) (S : Set G) [AddGroup G]
    {X Y : Type*} [AddAction G X] [AddAction G Y]
    (φ : X → Y) (hφ : ∀ (g : G) (x : X), φ (g +ᵥ x) = g +ᵥ φ x)
    (hfree : IsFreeAction G Y) (x : X) :
    schreierGraphHomOfEquivariant G S φ hφ hfree x = φ x := rfl

/-- A measurable `G`-equivariant map into a free `G`-space yields a monotonicity inequality for
Borel chromatic numbers of Schreier graphs. -/
theorem borelChromaticNumber_schreierGraph_le_of_measurable_equivariant
    {G X Y : Type*} [AddGroup G] [AddAction G X] [AddAction G Y]
    [MeasurableSpace X] [MeasurableSpace Y] (S : Set G)
    {φ : X → Y} (hmeas : Measurable φ)
    (hφ : ∀ (g : G) (x : X), φ (g +ᵥ x) = g +ᵥ φ x)
    (hfree : IsFreeAction G Y) :
    (schreierGraph G S X).borelChromaticNumber ≤
      (schreierGraph G S Y).borelChromaticNumber :=
  SimpleGraph.borelChromaticNumber_le_of_hasBorelHom
    ⟨schreierGraphHomOfEquivariant G S φ hφ hfree, hmeas⟩

end EquivariantHom

end SchreierGraph

end AddAction

/-! ### Universal Borel equivariant embedding and Baire-category lower bound -/

namespace Descriptive

open Set SymbolicDynamics.FullShift

section UniversalEquivariant

/-- Finite greedy maximal independent set construction on a graph `H` equipped with a proper
coloring `c : X → Fin M`, restricted to a subset `E : Set X`. -/
private def greedyMaxIndepStage {X : Type*} {M : ℕ} (H : SimpleGraph X)
    (c : X → Fin M) (E : Set X) : ℕ → Set X
  | 0 => ∅
  | i + 1 =>
    greedyMaxIndepStage H c E i ∪
      {x ∈ E | (c x).val = i ∧ ∀ y, H.Adj x y → y ∉ greedyMaxIndepStage H c E i}

private lemma greedyMaxIndepStage_subset {X : Type*} {M : ℕ} (H : SimpleGraph X)
    (c : X → Fin M) (E : Set X) (i : ℕ) :
    greedyMaxIndepStage H c E i ⊆ E := by
  induction i with
  | zero => exact Set.empty_subset _
  | succ i ih =>
    intro x hx
    rcases hx with hx | ⟨hxE, _⟩
    · exact ih hx
    · exact hxE

private lemma greedyMaxIndepStage_mono {X : Type*} {M : ℕ} (H : SimpleGraph X)
    (c : X → Fin M) (E : Set X) {i j : ℕ} (hij : i ≤ j) :
    greedyMaxIndepStage H c E i ⊆ greedyMaxIndepStage H c E j := by
  induction hij with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

private lemma greedyMaxIndepStage_indep {X : Type*} {M : ℕ} {H : SimpleGraph X}
    {c : X → Fin M} (hc : ∀ ⦃x y : X⦄, H.Adj x y → c x ≠ c y) (E : Set X) (i : ℕ) :
    H.IsIndepSet (greedyMaxIndepStage H c E i) := by
  induction i with
  | zero =>
    intro x hx
    exact False.elim hx
  | succ i ih =>
    intro x hx y hy hne hadj
    rcases hx with hx | ⟨_, hcx, hxno⟩ <;> rcases hy with hy | ⟨_, hcy, hyno⟩
    · exact ih hx hy hne hadj
    · exact hyno x hadj.symm hx
    · exact hxno y hadj hy
    · exact hc hadj (Fin.ext (hcx.trans hcy.symm))

private lemma exists_mem_greedyMaxIndepStage_of_mem {X : Type*} {M : ℕ} (H : SimpleGraph X)
    (c : X → Fin M) (E : Set X) {x : X} (hx : x ∈ E) :
    x ∈ greedyMaxIndepStage H c E M ∨ ∃ y ∈ greedyMaxIndepStage H c E M, H.Adj x y := by
  by_cases h : ∃ y ∈ greedyMaxIndepStage H c E (c x).val, H.Adj x y
  · obtain ⟨y, hy, hadj⟩ := h
    exact Or.inr ⟨y, greedyMaxIndepStage_mono H c E (le_of_lt (c x).isLt) hy, hadj⟩
  · push Not at h
    left
    refine greedyMaxIndepStage_mono H c E (c x).isLt ?_
    exact Or.inr ⟨hx, rfl, fun y hadj hy ↦ h y hy hadj⟩

private lemma neg_supBallFinset (n N : ℕ) : -(supBallFinset n N) = supBallFinset n N := by
  ext v
  simp [mem_supBallFinset_iff, intVecSupNorm_neg]

private lemma measurableSet_greedyMaxIndepStage_schreier {n M : ℕ} {X : Type*}
    [MeasurableSpace X] [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    (hfree : AddAction.IsFreeAction (Fin n → ℤ) X) (R : ℕ)
    {c : X → Fin M} (hc : Measurable c) {E : Set X} (hE : MeasurableSet E) (i : ℕ) :
    MeasurableSet
      (greedyMaxIndepStage
        (AddAction.schreierGraph (Fin n → ℤ) (supBallFinset n R : Set (Fin n → ℤ)) X) c E i) := by
  let S := supBallFinset n R
  let H := AddAction.schreierGraph (Fin n → ℤ) (S : Set (Fin n → ℤ)) X
  have hSneg : -(S : Set (Fin n → ℤ)) = (S : Set (Fin n → ℤ)) := by
    ext v
    simp [S, intVecSupNorm_neg]
  induction i with
  | zero => exact MeasurableSet.empty
  | succ i ih =>
    refine ih.union ?_
    have heq : {x ∈ E | (c x).val = i ∧ ∀ y, H.Adj x y → y ∉ greedyMaxIndepStage H c E i} =
        E ∩ ((fun x ↦ (c x).val) ⁻¹' {i}) ∩
          ⋂ v ∈ S.erase 0, ((fun x : X ↦ v +ᵥ x) ⁻¹' greedyMaxIndepStage H c E i)ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iInter,
        mem_compl_iff, Finset.mem_erase]
      constructor
      · rintro ⟨hxE, hci, hno⟩
        refine ⟨⟨hxE, hci⟩, fun v ⟨hv0, hvS⟩ hvmem ↦ ?_⟩
        refine hno (v +ᵥ x) ?_ hvmem
        rw [AddAction.schreierGraph_adj_of_neg_eq hSneg]
        exact ⟨fun hEq ↦ hv0 (hfree.eq_zero_of_vadd_eq hEq.symm), v, hvS, rfl⟩
      · rintro ⟨⟨hxE, hci⟩, hno⟩
        refine ⟨hxE, hci, fun y hadj hy ↦ ?_⟩
        rw [AddAction.schreierGraph_adj_of_neg_eq hSneg] at hadj
        obtain ⟨hne, v, hvS, rfl⟩ := hadj
        have hv0 : v ≠ 0 := by
          rintro rfl
          exact hne (by simp)
        exact hno v ⟨hv0, hvS⟩ hy
    rw [heq]
    have hci : MeasurableSet ((fun x ↦ (c x).val) ⁻¹' {i}) :=
      ((measurable_of_countable Fin.val).comp hc) (MeasurableSet.singleton i)
    refine (hE.inter hci).inter ?_
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦ ?_
    exact ((measurable_const_vadd v) ih).compl

/-- Dyadic exponent sequence `p` giving radii `r k = 2 ^ (p k)` for an enumeration `g` of
`ℤⁿ \ {0}`. -/
private def dyadicExp {n : ℕ} (g : ℕ → Fin n → ℤ) : ℕ → ℕ
  | 0 => 4 + Nat.clog 2 (intVecSupNorm (g 0) + 2)
  | k + 1 => max (dyadicExp g k + 1) (4 + (k + 1) + Nat.clog 2 (intVecSupNorm (g (k + 1)) + 2))

private lemma dyadicExp_strictMono {n : ℕ} (g : ℕ → Fin n → ℤ) :
    StrictMono (dyadicExp g) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma dyadicExp_ge_add_four {n : ℕ} (g : ℕ → Fin n → ℤ) (k : ℕ) :
    k + 4 ≤ dyadicExp g k := by
  induction k with
  | zero =>
    simp [dyadicExp]
  | succ k ih =>
    have h1 : k + 4 + 1 ≤ dyadicExp g k + 1 := Nat.add_le_add_right ih 1
    exact le_trans (by omega) (le_trans h1 (le_max_left _ _))

private lemma intVecSupNorm_lt_two_pow_dyadicExp {n : ℕ} (g : ℕ → Fin n → ℤ) (k : ℕ) :
    intVecSupNorm (g k) < 2 ^ dyadicExp g k := by
  have hlog : intVecSupNorm (g k) + 2 ≤ 2 ^ Nat.clog 2 (intVecSupNorm (g k) + 2) :=
    Nat.le_pow_clog (by decide) _
  have hle : Nat.clog 2 (intVecSupNorm (g k) + 2) ≤ dyadicExp g k := by
    cases k with
    | zero => exact Nat.le_add_left _ _
    | succ k => exact le_trans (Nat.le_add_left _ _) (le_max_right _ _)
  have hpow : 2 ^ Nat.clog 2 (intVecSupNorm (g k) + 2) ≤ 2 ^ dyadicExp g k :=
    Nat.pow_le_pow_right (by decide) hle
  omega

private lemma sum_two_pow_lt (k : ℕ) : (∑ m ∈ Finset.range k, 2 ^ m) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma dyadic_bad_count_lt {n : ℕ} (hn : 1 ≤ n) (g : ℕ → Fin n → ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range k, 4 * (2 ^ dyadicExp g k / 2 ^ dyadicExp g j) ^ n <
      (2 ^ dyadicExp g k) ^ n := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ k)
  rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range k,
      2 ^ k * (4 * (2 ^ dyadicExp g k / 2 ^ dyadicExp g j) ^ n) ≤
        2 ^ (k - 1 - j) * (2 ^ dyadicExp g k) ^ n := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hle : dyadicExp g j ≤ dyadicExp g k := (dyadicExp_strictMono g).monotone (le_of_lt hj)
    have hdiv : 2 ^ dyadicExp g k / 2 ^ dyadicExp g j = 2 ^ (dyadicExp g k - dyadicExp g j) :=
      Nat.pow_div hle (by decide)
    rw [hdiv, ← pow_mul, ← pow_mul]
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hj4 : j + 4 ≤ dyadicExp g j := dyadicExp_ge_add_four g j
    have hnj : dyadicExp g j ≤ dyadicExp g j * n := Nat.le_mul_of_pos_right _ hn
    have hmul : (dyadicExp g k - dyadicExp g j) * n + dyadicExp g j * n =
        dyadicExp g k * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    omega
  calc ∑ j ∈ Finset.range k, 2 ^ k * (4 * (2 ^ dyadicExp g k / 2 ^ dyadicExp g j) ^ n)
      ≤ ∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) * (2 ^ dyadicExp g k) ^ n :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range k, 2 ^ (k - 1 - j)) * (2 ^ dyadicExp g k) ^ n := by
        rw [Finset.sum_mul]
    _ = (∑ m ∈ Finset.range k, 2 ^ m) * (2 ^ dyadicExp g k) ^ n := by
        congr 1
        exact Finset.sum_range_reflect (fun m ↦ 2 ^ m) k
    _ < 2 ^ k * (2 ^ dyadicExp g k) ^ n :=
        Nat.mul_lt_mul_of_pos_right (sum_two_pow_lt k) (pow_pos (pow_pos (by decide) _) _)

private lemma card_cube_Ico (n R : ℕ) :
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Ico (0 : ℤ) (R : ℤ)).card = R ^ n := by
  rw [Fintype.card_piFinset]
  simp

private lemma card_filter_subcube_le {n : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    (hfree : AddAction.IsFreeAction (Fin n → ℤ) X)
    {r R : ℕ} (hr : 0 < r) (hdvd : r ∣ R)
    {S : Set X}
    (hindep : ∀ ⦃u w : X⦄, u ∈ S → w ∈ S → u ≠ w →
      ∀ v : Fin n → ℤ, v +ᵥ u = w → r ≤ intVecSupNorm v)
    (x : X) (t : Fin n → ℤ) [DecidablePred fun v : Fin n → ℤ ↦ (t + v) +ᵥ x ∈ S] :
    ((Fintype.piFinset fun _ : Fin n ↦ Finset.Ico 0 (R : ℤ)).filter
      fun v ↦ (t + v) +ᵥ x ∈ S).card ≤ (R / r) ^ n := by
  let Q : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Ico 0 (R : ℤ)
  change (Q.filter fun v ↦ (t + v) +ᵥ x ∈ S).card ≤ (R / r) ^ n
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · calc (Q.filter fun v ↦ (t + v) +ᵥ x ∈ S).card
        ≤ Q.card := Finset.card_filter_le _ _
      _ = 0 ^ n := card_cube_Ico n 0
      _ = (0 / r) ^ n := by simp
  let q := R / r
  have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hRpos hdvd) hr
  have hRq : q * r = R := Nat.div_mul_cancel hdvd
  let block : (Fin n → ℤ) → (Fin n → Fin q) := fun v i ↦
    if h : (v i).toNat / r < q then ⟨(v i).toNat / r, h⟩ else ⟨0, hqpos⟩
  have hblock_val : ∀ v ∈ Q, ∀ i : Fin n, (block v i).val = (v i).toNat / r := by
    intro v hv i
    have hvi : v i ∈ Finset.Ico 0 (R : ℤ) := Fintype.mem_piFinset.mp hv i
    rw [Finset.mem_Ico] at hvi
    have hlt : (v i).toNat < R := by omega
    have hdiv : (v i).toNat / r < q := by
      rw [Nat.div_lt_iff_lt_mul hr, hRq]
      exact hlt
    simp [block, hdiv]
  have hinj : Set.InjOn block (Q.filter fun v ↦ (t + v) +ᵥ x ∈ S : Set (Fin n → ℤ)) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hv₁ hv₂
    by_contra hne
    have hu_ne : (t + v₁) +ᵥ x ≠ (t + v₂) +ᵥ x := by
      intro h
      have := hfree.vadd_left_injective x h
      exact hne (add_left_cancel this)
    have hvadd : (v₂ - v₁) +ᵥ ((t + v₁) +ᵥ x) = (t + v₂) +ᵥ x := by
      rw [vadd_vadd]
      congr 1
      abel
    have hge : r ≤ intVecSupNorm (v₂ - v₁) := hindep hv₁.2 hv₂.2 hu_ne (v₂ - v₁) hvadd
    have hlt : intVecSupNorm (v₂ - v₁) ≤ r - 1 := by
      rw [intVecSupNorm_le_iff]
      intro i
      have h1 : v₁ i ∈ Finset.Ico 0 (R : ℤ) := Fintype.mem_piFinset.mp hv₁.1 i
      have h2 : v₂ i ∈ Finset.Ico 0 (R : ℤ) := Fintype.mem_piFinset.mp hv₂.1 i
      rw [Finset.mem_Ico] at h1 h2
      have hb := congr_arg Fin.val (congr_fun hEq i)
      rw [hblock_val v₁ hv₁.1 i, hblock_val v₂ hv₂.1 i] at hb
      have hmod1 : (v₁ i).toNat = r * ((v₁ i).toNat / r) + (v₁ i).toNat % r :=
        (Nat.div_add_mod _ _).symm
      rw [hb] at hmod1
      have hmod2 : (v₂ i).toNat = r * ((v₂ i).toNat / r) + (v₂ i).toNat % r :=
        (Nat.div_add_mod _ _).symm
      have hm1 : (v₁ i).toNat % r < r := Nat.mod_lt _ hr
      have hm2 : (v₂ i).toNat % r < r := Nat.mod_lt _ hr
      have hv1 : ((v₁ i).toNat : ℤ) = v₁ i := Int.toNat_of_nonneg h1.1
      have hv2 : ((v₂ i).toNat : ℤ) = v₂ i := Int.toNat_of_nonneg h2.1
      have hdiff : ((v₂ - v₁) i).natAbs < r := by
        simp only [Pi.sub_apply]
        omega
      omega
    omega
  calc (Q.filter fun v ↦ (t + v) +ᵥ x ∈ S).card
      = ((Q.filter fun v ↦ (t + v) +ᵥ x ∈ S).image block).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin n → Fin q)).card := Finset.card_le_univ _
    _ = q ^ n := by simp

/-- Every free Borel action of $\mathbb{Z}^n$ on a standard Borel space $X$ admits a Borel
$\mathbb{Z}^n$-equivariant map into the free part $F(2^{\mathbb{Z}^n})$ of the Bernoulli shift. -/
theorem exists_measurable_equivariant_addFreePart_bool {n : ℕ} {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    (hfree : AddAction.IsFreeAction (Fin n → ℤ) X) :
    ∃ φ : X → addFreePart Bool (Fin n → ℤ),
      Measurable φ ∧ ∀ (g : Fin n → ℤ) (x : X), φ (g +ᵥ x) = freeShift g (φ x) := by
  by_cases hn : n = 0
  · subst hn
    have hmem : (fun _ : Fin 0 → ℤ ↦ false) ∈ addFreePart Bool (Fin 0 → ℤ) := by
      intro g hg
      exact absurd (Subsingleton.elim g 0) hg
    refine ⟨fun _ ↦ ⟨fun _ ↦ false, hmem⟩, measurable_const, fun g x ↦ ?_⟩
    apply Subtype.ext
    ext h
    simp [val_freeShift, shift_apply]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    -- Step 1: Enumerate `ℤⁿ \ {0}`.
    have hne_nonempty : ({v : Fin n → ℤ | v ≠ 0}).Nonempty :=
      ⟨Combinatorics.Grid.stdBasisVec n ⟨0, hn1⟩,
        Combinatorics.Grid.stdBasisVec_ne_zero ⟨0, hn1⟩⟩
    obtain ⟨g, hg_range⟩ := (Set.to_countable {v : Fin n → ℤ | v ≠ 0}).exists_eq_range hne_nonempty
    have hg_ne : ∀ k : ℕ, g k ≠ 0 := by
      intro k
      have hk : g k ∈ range g := mem_range_self k
      rw [← hg_range] at hk
      exact hk
    have hg_surj : ∀ v : Fin n → ℤ, v ≠ 0 → ∃ k : ℕ, g k = v := by
      intro v hv
      have : v ∈ range g := by
        rw [← hg_range]
        exact hv
      exact this
    -- Step 2: Dyadic radii `r k = 2 ^ (dyadicExp g k)` and Borel proper colorings of `H_k`.
    let r : ℕ → ℕ := fun k ↦ 2 ^ dyadicExp g k
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ pow_pos (by decide) _
    let H : ℕ → SimpleGraph X := fun k ↦
      AddAction.schreierGraph (Fin n → ℤ) (supBallFinset n (r k - 1) : Set (Fin n → ℤ)) X
    have hH_col : ∀ k : ℕ, ∃ (M : ℕ) (c : X → Fin M), (H k).IsBorelProperColoring c := by
      intro k
      have hB : (H k).IsBorelGraph :=
        AddAction.schreierGraph_isBorelGraph (Finset.countable_toSet _)
      have hdeg : (H k).HasBoundedDegree (supBallFinset n (r k - 1)).card :=
        AddAction.schreierGraph_hasBoundedDegree_of_neg_eq (neg_supBallFinset n (r k - 1))
      have hle : (H k).borelChromaticNumber ≤
          (((supBallFinset n (r k - 1)).card + 1 : ℕ) : Cardinal.{0}) := by
        simpa using hB.borelChromaticNumber_le_succ_of_hasBoundedDegree hdeg
      obtain ⟨c, hc⟩ := SimpleGraph.borelChromaticNumber_le_natCast_iff.mp hle
      exact ⟨(supBallFinset n (r k - 1)).card + 1, c, hc⟩
    choose M c hc using hH_col
    -- Step 3: Build `U k = ⋃ j < k, W j`, `E k`, `S k`, `W k` by plain recursion on `k`.
    let stepE : ℕ → Set X → Set X := fun k U ↦ Uᶜ ∩ ((fun x : X ↦ g k +ᵥ x) ⁻¹' Uᶜ)
    let stepS : ℕ → Set X → Set X := fun k U ↦ greedyMaxIndepStage (H k) (c k) (stepE k U) (M k)
    let stepW : ℕ → Set X → Set X := fun k U ↦
      stepS k U ∪ ((fun x : X ↦ (-g k) +ᵥ x) ⁻¹' stepS k U)
    let U : ℕ → Set X := Nat.rec ∅ fun k Uk ↦ Uk ∪ stepW k Uk
    let E : ℕ → Set X := fun k ↦ stepE k (U k)
    let S : ℕ → Set X := fun k ↦ stepS k (U k)
    let W : ℕ → Set X := fun k ↦ stepW k (U k)
    have hU_zero : U 0 = ∅ := rfl
    have hU_succ : ∀ k, U (k + 1) = U k ∪ W k := fun _ ↦ rfl
    have hU_eq : ∀ k, U k = ⋃ j ∈ Finset.range k, W j := by
      intro k
      induction k with
      | zero => simp [hU_zero]
      | succ k ih =>
        rw [hU_succ, ih, Finset.range_add_one]
        simp [union_comm]
    have hS_meas_and_U_meas : ∀ k, MeasurableSet (U k) ∧ MeasurableSet (S k) := by
      intro k
      induction k with
      | zero =>
        have hU0 : MeasurableSet (U 0) := MeasurableSet.empty
        have hE0 : MeasurableSet (E 0) :=
          hU0.compl.inter ((measurable_const_vadd (g 0)) hU0.compl)
        have hS0 : MeasurableSet (S 0) :=
          measurableSet_greedyMaxIndepStage_schreier hfree (r 0 - 1) (hc 0).1 hE0 (M 0)
        exact ⟨hU0, hS0⟩
      | succ k ih =>
        have hWk : MeasurableSet (W k) :=
          ih.2.union ((measurable_const_vadd (-g k)) ih.2)
        have hUk1 : MeasurableSet (U (k + 1)) := ih.1.union hWk
        have hEk1 : MeasurableSet (E (k + 1)) :=
          hUk1.compl.inter ((measurable_const_vadd (g (k + 1))) hUk1.compl)
        have hSk1 : MeasurableSet (S (k + 1)) :=
          measurableSet_greedyMaxIndepStage_schreier hfree (r (k + 1) - 1) (hc (k + 1)).1
            hEk1 (M (k + 1))
        exact ⟨hUk1, hSk1⟩
    have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦ (hS_meas_and_U_meas k).2
    have hS_sub_E : ∀ k, S k ⊆ E k := fun k ↦ greedyMaxIndepStage_subset (H k) (c k) (E k) (M k)
    have hS_indep : ∀ k, (H k).IsIndepSet (S k) := fun k ↦
      greedyMaxIndepStage_indep (fun _ _ hadj ↦ (hc k).2 hadj) (E k) (M k)
    have hS_sep : ∀ k ⦃u w : X⦄, u ∈ S k → w ∈ S k → u ≠ w →
        ∀ v : Fin n → ℤ, v +ᵥ u = w → r k ≤ intVecSupNorm v := by
      intro k u w hu hw hne v hv
      by_contra hlt
      have hle : intVecSupNorm v ≤ r k - 1 := by
        have := hr_pos k
        omega
      have hadj : (H k).Adj u w := by
        rw [AddAction.schreierGraph_adj]
        exact ⟨hne, v, mem_supBallFinset_iff.mpr hle, Or.inl hv⟩
      exact hS_indep k hu hw hne hadj
    -- Step 4: Every orbit meets `E k`, and hence meets `S k`.
    have horbit_S : ∀ (k : ℕ) (x : X), ∃ h : Fin n → ℤ, h +ᵥ x ∈ S k := by
      intro k x
      classical
      let Q : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Ico 0 (r k : ℤ)
      have : DecidablePred (fun v : Fin n → ℤ ↦ v +ᵥ x ∉ E k) := Classical.decPred _
      let bad : Finset (Fin n → ℤ) := Q.filter fun v ↦ v +ᵥ x ∉ E k
      have hbad_sub : bad ⊆ (Finset.range k).biUnion fun j ↦
          (Q.filter fun v ↦ ((0 : Fin n → ℤ) + v) +ᵥ x ∈ S j) ∪
          (Q.filter fun v ↦ (-g j + v) +ᵥ x ∈ S j) ∪
          (Q.filter fun v ↦ (g k + v) +ᵥ x ∈ S j) ∪
          (Q.filter fun v ↦ (-g j + g k + v) +ᵥ x ∈ S j) := by
        intro v hv
        rw [Finset.mem_filter] at hv
        obtain ⟨hvQ, hvnotE⟩ := hv
        rw [Finset.mem_biUnion]
        have hnot : v +ᵥ x ∈ U k ∨ g k +ᵥ (v +ᵥ x) ∈ U k := by
          by_contra h
          push Not at h
          exact hvnotE ⟨h.1, h.2⟩
        rw [hU_eq k] at hnot
        rcases hnot with h1 | h2
        · simp only [mem_iUnion, Finset.mem_range] at h1
          obtain ⟨j, hj, hWj⟩ := h1
          refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
          rcases hWj with hSj | hSj
          · apply Finset.mem_union_left
            apply Finset.mem_union_left
            apply Finset.mem_union_left
            exact Finset.mem_filter.mpr ⟨hvQ, by simpa using hSj⟩
          · apply Finset.mem_union_left
            apply Finset.mem_union_left
            apply Finset.mem_union_right
            refine Finset.mem_filter.mpr ⟨hvQ, ?_⟩
            simpa [add_vadd] using hSj
        · simp only [mem_iUnion, Finset.mem_range] at h2
          obtain ⟨j, hj, hWj⟩ := h2
          refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
          rcases hWj with hSj | hSj
          · apply Finset.mem_union_left
            apply Finset.mem_union_right
            refine Finset.mem_filter.mpr ⟨hvQ, ?_⟩
            simpa [add_vadd] using hSj
          · apply Finset.mem_union_right
            refine Finset.mem_filter.mpr ⟨hvQ, ?_⟩
            simpa [add_vadd] using hSj
      have hbad_card : bad.card < Q.card := by
        have hQcard : Q.card = (r k) ^ n := card_cube_Ico n (r k)
        have hle1 : bad.card ≤ ∑ j ∈ Finset.range k, 4 * (r k / r j) ^ n := by
          refine (Finset.card_le_card hbad_sub).trans ?_
          refine Finset.card_biUnion_le.trans ?_
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          have hdvd : r j ∣ r k :=
            Nat.pow_dvd_pow 2 ((dyadicExp_strictMono g).monotone (le_of_lt hj))
          have hc0 : (Q.filter fun v ↦ ((0 : Fin n → ℤ) + v) +ᵥ x ∈ S j).card ≤ (r k / r j) ^ n :=
            card_filter_subcube_le hfree (hr_pos j) hdvd (hS_sep j) x 0
          have hc1 : (Q.filter fun v ↦ (-g j + v) +ᵥ x ∈ S j).card ≤ (r k / r j) ^ n :=
            card_filter_subcube_le hfree (hr_pos j) hdvd (hS_sep j) x (-g j)
          have hc2 : (Q.filter fun v ↦ (g k + v) +ᵥ x ∈ S j).card ≤ (r k / r j) ^ n :=
            card_filter_subcube_le hfree (hr_pos j) hdvd (hS_sep j) x (g k)
          have hc3 : (Q.filter fun v ↦ (-g j + g k + v) +ᵥ x ∈ S j).card ≤ (r k / r j) ^ n :=
            card_filter_subcube_le hfree (hr_pos j) hdvd (hS_sep j) x (-g j + g k)
          have hu1 := Finset.card_union_le
            ((Q.filter fun v ↦ ((0 : Fin n → ℤ) + v) +ᵥ x ∈ S j) ∪
              (Q.filter fun v ↦ (-g j + v) +ᵥ x ∈ S j) ∪
              (Q.filter fun v ↦ (g k + v) +ᵥ x ∈ S j))
            (Q.filter fun v ↦ (-g j + g k + v) +ᵥ x ∈ S j)
          have hu2 := Finset.card_union_le
            ((Q.filter fun v ↦ ((0 : Fin n → ℤ) + v) +ᵥ x ∈ S j) ∪
              (Q.filter fun v ↦ (-g j + v) +ᵥ x ∈ S j))
            (Q.filter fun v ↦ (g k + v) +ᵥ x ∈ S j)
          have hu3 := Finset.card_union_le
            (Q.filter fun v ↦ ((0 : Fin n → ℤ) + v) +ᵥ x ∈ S j)
            (Q.filter fun v ↦ (-g j + v) +ᵥ x ∈ S j)
          omega
        rw [hQcard]
        exact lt_of_le_of_lt hle1 (dyadic_bad_count_lt hn1 g k)
      have hgood : (Q \ bad).Nonempty := by
        have hbad_le : bad ⊆ Q := Finset.filter_subset _ Q
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hbad_le]
        omega
      obtain ⟨v, hv⟩ := hgood
      rw [Finset.mem_sdiff] at hv
      have hvE : v +ᵥ x ∈ E k :=
        Classical.byContradiction fun hnotE ↦ hv.2 (Finset.mem_filter.mpr ⟨hv.1, hnotE⟩)
      rcases exists_mem_greedyMaxIndepStage_of_mem (H k) (c k) (E k) hvE with hvS | ⟨y, hyS, hadj⟩
      · exact ⟨v, hvS⟩
      · rw [AddAction.schreierGraph_adj] at hadj
        obtain ⟨_, w, _, hw | hw⟩ := hadj
        · exact ⟨w + v, by rwa [add_vadd, hw]⟩
        · exact ⟨-w + v, by rw [add_vadd, ← hw, neg_vadd_vadd]; exact hyS⟩
    -- Step 5: Define `A := ⋃ k, S k` and `φ x h := decide (h +ᵥ x ∈ A)`.
    let A : Set X := ⋃ k : ℕ, S k
    have hA_meas : MeasurableSet A := MeasurableSet.iUnion hS_meas
    have hg_notMem_A : ∀ k {y : X}, y ∈ S k → g k +ᵥ y ∉ A := by
      intro k y hyS hyA
      rw [mem_iUnion] at hyA
      obtain ⟨m, hym⟩ := hyA
      rcases lt_trichotomy m k with hmk | rfl | hkm
      · have hyE : y ∈ E k := hS_sub_E k hyS
        have hnotU : g k +ᵥ y ∉ U k := hyE.2
        apply hnotU
        rw [hU_eq k]
        exact mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hmk, Or.inl hym⟩
      · have hne : y ≠ g m +ᵥ y := fun hEq ↦ hg_ne m (hfree.eq_zero_of_vadd_eq hEq.symm)
        have hlt : intVecSupNorm (g m) < r m := intVecSupNorm_lt_two_pow_dyadicExp g m
        have hle : intVecSupNorm (g m) ≤ r m - 1 := by
          have := hr_pos m
          omega
        have hadj : (H m).Adj y (g m +ᵥ y) := by
          rw [AddAction.schreierGraph_adj]
          exact ⟨hne, g m, mem_supBallFinset_iff.mpr hle, Or.inl rfl⟩
        exact hS_indep m hyS hym hne hadj
      · have hmE : g k +ᵥ y ∈ E m := hS_sub_E m hym
        have hnotU : g k +ᵥ y ∉ U m := hmE.1
        apply hnotU
        rw [hU_eq m]
        refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkm, Or.inr ?_⟩
        simpa [neg_vadd_vadd] using hyS
    classical
    let φ₀ : X → (Fin n → ℤ) → Bool := fun x h ↦ decide (h +ᵥ x ∈ A)
    have hφ₀_free : ∀ x : X, φ₀ x ∈ addFreePart Bool (Fin n → ℤ) := by
      intro x v hv heq
      obtain ⟨k, hgk⟩ := hg_surj v hv
      obtain ⟨h, hhS⟩ := horbit_S k x
      have h1 : φ₀ x h = true := decide_eq_true (mem_iUnion.mpr ⟨k, hhS⟩)
      have h2 : shift v (φ₀ x) h = false := by
        rw [shift_apply]
        apply decide_eq_false
        rw [add_vadd, ← hgk]
        exact hg_notMem_A k hhS
      have hEqh := congr_fun heq h
      rw [h1, h2] at hEqh
      exact Bool.false_ne_true hEqh
    refine ⟨fun x ↦ ⟨φ₀ x, hφ₀_free x⟩, ?_, ?_⟩
    · apply Measurable.subtype_mk
      refine Measurable.of_eval fun h ↦ ?_
      have hpre : MeasurableSet ((fun x : X ↦ h +ᵥ x) ⁻¹' A) := (measurable_const_vadd h) hA_meas
      have hite : Measurable (fun x : X ↦ if h +ᵥ x ∈ A then true else false) :=
        Measurable.ite hpre measurable_const measurable_const
      convert hite using 1
      ext x
      by_cases hx : h +ᵥ x ∈ A <;> simp [φ₀, hx]
    · intro v x
      apply Subtype.ext
      ext h
      simp only [val_freeShift, shift_apply, φ₀]
      rw [vadd_vadd, add_comm h v]

/-- For every free Borel action of $\mathbb{Z}^n$ on a standard Borel space $X$, the Borel
chromatic number of its standard Schreier graph is bounded above by that of
`Descriptive.stdSchreierGraph Bool n`. -/
theorem borelChromaticNumber_stdIntSchreierGraph_le_addFreePart {n : ℕ} {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    (hfree : AddAction.IsFreeAction (Fin n → ℤ) X) :
    (AddAction.stdIntSchreierGraph n X).borelChromaticNumber ≤
      (stdSchreierGraph Bool n).borelChromaticNumber := by
  obtain ⟨φ, hmeas, hφ⟩ := exists_measurable_equivariant_addFreePart_bool hfree
  rw [← AddAction.stdIntSchreierGraph_addFreePart Bool n, AddAction.stdIntSchreierGraph_def,
    AddAction.stdIntSchreierGraph_def]
  exact AddAction.borelChromaticNumber_schreierGraph_le_of_measurable_equivariant
    (Combinatorics.Grid.stdIntGenSet n) hmeas
    (fun g x ↦ by simpa [vadd_addFreePart_eq_freeShift] using hφ g x)
    (AddAction.isFreeAction_addFreePart Bool (Fin n → ℤ))

end UniversalEquivariant

section BaireLowerBound

/-- For $n \ge 1$, the free part $F(2^{\mathbb{Z}^n})$ is dense in the full shift
$2^{\mathbb{Z}^n}$. -/
theorem dense_addFreePart_bool_intVec {n : ℕ} (hn : 1 ≤ n) :
    Dense (addFreePart Bool (Fin n → ℤ)) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hx⟩
  have hpi : ∃ F : Finset (Fin n → ℤ), cylinder F x ⊆ U := by
    have hnhds : U ∈ nhds x := hU.mem_nhds hx
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, t, ht, htU⟩ := hnhds
    refine ⟨I, fun y hy ↦ htU fun i hi ↦ ?_⟩
    have hyi : y i = x i := hy i hi
    rw [hyi]
    exact mem_of_mem_nhds (ht i)
  obtain ⟨F, hFU⟩ := hpi
  let i₀ : Fin n := ⟨0, hn⟩
  let M : ℤ := (F.sup fun u ↦ (u i₀).natAbs : ℕ) + 1
  let v₀ : Fin n → ℤ := fun i ↦ if i = i₀ then M else 0
  have hv₀_notMem : v₀ ∉ F := by
    intro hmem
    have hle : (v₀ i₀).natAbs ≤ F.sup fun u ↦ (u i₀).natAbs :=
      Finset.le_sup (f := fun u : Fin n → ℤ ↦ (u i₀).natAbs) hmem
    have hv0i : v₀ i₀ = M := by simp [v₀]
    rw [hv0i] at hle
    omega
  let y : (Fin n → ℤ) → Bool := fun v ↦ if v ∈ F then x v else decide (v = v₀)
  have hy_cyl : y ∈ cylinder F x := by
    intro v hv
    simp [y, hv]
  have hy_free : y ∈ addFreePart Bool (Fin n → ℤ) := by
    intro g hg heq
    have htrue : ∀ k : ℕ, y (k • g + v₀) = true := by
      intro k
      induction k with
      | zero =>
        simp [y, hv₀_notMem]
      | succ k ih =>
        have hstep : shift g y (k • g + v₀) = y (k • g + v₀) := congr_fun heq (k • g + v₀)
        rw [shift_apply] at hstep
        have hkey : (k + 1) • g + v₀ = g + (k • g + v₀) := by
          rw [add_nsmul, one_nsmul, add_comm (k • g) g, add_assoc]
        rw [hkey, hstep, ih]
    have hsub : range (fun k : ℕ ↦ k • g + v₀) ⊆
        ((insert v₀ F : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)) := by
      rintro _ ⟨k, rfl⟩
      have hk := htrue k
      rw [Finset.coe_insert]
      by_cases hmem : k • g + v₀ ∈ F
      · exact mem_insert_of_mem v₀ (Finset.mem_coe.mpr hmem)
      · simp only [y, hmem, ↓reduceIte, decide_eq_true_eq] at hk
        dsimp only
        rw [hk]
        exact mem_insert v₀ _
    have hinj : Function.Injective (fun k : ℕ ↦ k • g + v₀) := by
      have hex : ∃ j : Fin n, g j ≠ 0 := by
        by_contra h
        push Not at h
        exact hg (funext h)
      obtain ⟨j, hgj⟩ := hex
      intro k₁ k₂ hEq
      have hcoord := congr_fun hEq j
      simp only [Pi.add_apply, nsmul_eq_mul] at hcoord
      have hmul : (k₁ : ℤ) * g j = (k₂ : ℤ) * g j := add_right_cancel hcoord
      have hcast : (k₁ : ℤ) = (k₂ : ℤ) := mul_right_cancel₀ hgj hmul
      exact Int.ofNat.inj hcast
    exact (Set.infinite_range_of_injective hinj) ((Finset.finite_toSet (insert v₀ F)).subset hsub)
  exact ⟨y, hFU hy_cyl, hy_free⟩

private def shiftHomeomorph {G A : Type*} [AddCommGroup G] [TopologicalSpace A] (g : G) :
    (G → A) ≃ₜ (G → A) where
  toFun := shift g
  invFun := shift (-g)
  left_inv x := by
    ext h
    simp [shift_apply]
  right_inv x := by
    ext h
    simp [shift_apply]
  continuous_toFun := continuous_shift g
  continuous_invFun := continuous_shift (-g)

private lemma shift_nsmul_apply {G A : Type*} [AddCommGroup G] (g : G) (m : ℕ) (x : G → A) :
    shift ((m + 1) • g) x = shift g (shift (m • g) x) := by
  ext h
  simp only [shift_apply, add_nsmul, one_nsmul]
  congr 1
  abel

/-- For every $n \ge 1$, the standard Schreier graph of $F(2^{\mathbb{Z}^n})$ has Borel chromatic
number at least $3$. -/
theorem three_le_borelChromaticNumber_stdSchreierGraph {n : ℕ} (hn : 1 ≤ n) :
    (3 : Cardinal.{0}) ≤ (stdSchreierGraph Bool n).borelChromaticNumber := by
  by_contra hlt
  have hle2 : (stdSchreierGraph Bool n).borelChromaticNumber ≤ 2 := by
    have hlt3 : (stdSchreierGraph Bool n).borelChromaticNumber < (3 : ℕ) := by
      simpa using not_le.mp hlt
    have hltAleph : (stdSchreierGraph Bool n).borelChromaticNumber < Cardinal.aleph0 :=
      lt_trans hlt3 (Cardinal.lt_aleph0.mpr ⟨3, rfl⟩)
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hltAleph
    rw [hm] at hlt3 ⊢
    have hm3 : m < 3 := Nat.cast_lt.mp hlt3
    exact_mod_cast (by omega : m ≤ 2)
  obtain ⟨c, hc_meas, hc_prop⟩ := SimpleGraph.borelChromaticNumber_le_two_iff.mp hle2
  let Ω := (Fin n → ℤ) → Bool
  let F : Set Ω := addFreePart Bool (Fin n → ℤ)
  have hF_Gδ : IsGδ F := isGδ_addFreePart
  have hF_dense : Dense F := dense_addFreePart_bool_intVec hn
  have hF_res : F ∈ residual Ω := residual_of_dense_Gδ hF_Gδ hF_dense
  have hF_meas : MeasurableSet F := hF_Gδ.measurableSet
  let A₀ : Set Ω := Subtype.val '' (c ⁻¹' {0})
  have hA₀_meas : MeasurableSet A₀ :=
    (MeasurableEmbedding.subtype_coe hF_meas).measurableSet_image.mpr
      (hc_meas (MeasurableSet.singleton 0))
  obtain ⟨U, hU_open, hA₀U⟩ := hA₀_meas.residualEq_isOpen
  let i₀ : Fin n := ⟨0, hn⟩
  let e : Fin n → ℤ := Combinatorics.Grid.stdBasisVec n i₀
  have hflip : ∀ x (hx : x ∈ F), x ∈ A₀ ↔ shift e x ∉ A₀ := by
    intro x hx
    have hxe : shift e x ∈ F := addFreePart_shift_mem e hx
    have hadj : (stdSchreierGraph Bool n).Adj ⟨x, hx⟩ ⟨shift e x, hxe⟩ := by
      rw [stdSchreierGraph_adj_iff]
      exact ⟨i₀, Or.inl (Subtype.ext rfl)⟩
    have hne : c ⟨x, hx⟩ ≠ c ⟨shift e x, hxe⟩ := hc_prop hadj
    have hmem_iff : ∀ y (hy : y ∈ F), y ∈ A₀ ↔ c ⟨y, hy⟩ = 0 := by
      intro y hy
      constructor
      · rintro ⟨⟨z, hz⟩, hzc, hzy⟩
        have heqz : (⟨z, hz⟩ : addFreePart Bool (Fin n → ℤ)) = ⟨y, hy⟩ := Subtype.ext hzy
        rw [← heqz]
        exact hzc
      · intro hcy
        exact ⟨⟨y, hy⟩, hcy, rfl⟩
    rw [hmem_iff x hx, hmem_iff (shift e x) hxe]
    generalize h1 : c ⟨x, hx⟩ = a
    generalize h2 : c ⟨shift e x, hxe⟩ = b
    rw [h1, h2] at hne
    fin_cases a <;> fin_cases b <;> simp_all
  have hparity : ∀ (m : ℕ) (x : Ω), x ∈ F →
      (Even m → (x ∈ A₀ ↔ shift (m • e) x ∈ A₀)) ∧
      (Odd m → (x ∈ A₀ ↔ shift (m • e) x ∉ A₀)) := by
    intro m
    induction m with
    | zero =>
      intro x _
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      have h0 : shift ((0 : ℕ) • e) x = x := by
        ext h
        simp [shift_apply]
      rw [h0]
    | succ m ih =>
      intro x hx
      have hxm : shift (m • e) x ∈ F := addFreePart_shift_mem (m • e) hx
      have hstep := hflip (shift (m • e) x) hxm
      rw [← shift_nsmul_apply] at hstep
      constructor
      · intro heven
        have hodd : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
        have h1 := (ih x hx).2 hodd
        tauto
      · intro hodd
        have heven : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
        have h1 := (ih x hx).1 heven
        tauto
  have hU_nonempty : U.Nonempty := by
    by_contra hUempty
    rw [Set.not_nonempty_iff_eq_empty] at hUempty
    subst hUempty
    have h1 : ∀ᶠ x in residual Ω, x ∉ A₀ := by
      filter_upwards [hA₀U] with x hx
      simpa using hx
    have h2 : ∀ᶠ x in residual Ω, shift e x ∉ A₀ :=
      (tendsto_residual_of_isOpenMap (shiftHomeomorph e).continuous
        (shiftHomeomorph e).isOpenMap).eventually h1
    have h3 : ∀ᶠ x in residual Ω, False := by
      filter_upwards [hF_res, h1, h2] with x hxF hx1 hx2
      exact hx1 ((hflip x hxF).mpr hx2)
    have hdense := dense_of_mem_residual (s := {x : Ω | False}) h3
    obtain ⟨x, hx⟩ := hdense.nonempty
    exact hx
  obtain ⟨y₀, hy₀⟩ := hU_nonempty
  have hcyl : ∃ S : Finset (Fin n → ℤ), cylinder S y₀ ⊆ U := by
    have hnhds : U ∈ nhds y₀ := hU_open.mem_nhds hy₀
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, t, ht, htU⟩ := hnhds
    refine ⟨I, fun y hy ↦ htU fun i hi ↦ ?_⟩
    have hyi : y i = y₀ i := hy i hi
    rw [hyi]
    exact mem_of_mem_nhds (ht i)
  obtain ⟨S, hSU⟩ := hcyl
  let K : ℕ := (S.sup fun u ↦ (u i₀).natAbs) + 1
  let m : ℕ := 2 * K + 1
  have hm_odd : Odd m := ⟨K, rfl⟩
  have hdisj : ∀ u ∈ S, u + m • e ∉ S := by
    intro u hu hum
    have h1 : (u i₀).natAbs ≤ S.sup fun v ↦ (v i₀).natAbs :=
      Finset.le_sup (f := fun v : Fin n → ℤ ↦ (v i₀).natAbs) hu
    have h2 : ((u + m • e) i₀).natAbs ≤ S.sup fun v ↦ (v i₀).natAbs :=
      Finset.le_sup (f := fun v : Fin n → ℤ ↦ (v i₀).natAbs) hum
    have hval : (u + m • e) i₀ = u i₀ + (m : ℤ) := by
      simp [e, Combinatorics.Grid.stdBasisVec_self]
    rw [hval] at h2
    omega
  let C : Set Ω := cylinder S y₀
  let V : Set Ω := C ∩ (shift (m • e)) ⁻¹' C
  have hC_open : IsOpen C := isOpen_cylinder S y₀
  have hV_open : IsOpen V := hC_open.inter (hC_open.preimage (continuous_shift (m • e)))
  have hV_nonempty : V.Nonempty := by
    let z : Ω := fun v ↦
      if v ∈ S then y₀ v
      else if v - m • e ∈ S then y₀ (v - m • e)
      else false
    refine ⟨z, ?_, ?_⟩
    · intro v hv
      simp [z, hv]
    · intro v hv
      rw [shift_apply]
      have hnot : v + m • e ∉ S := hdisj v hv
      have hcomm : m • e + v = v + m • e := add_comm _ _
      rw [hcomm]
      have hsub : v + m • e - m • e = v := add_sub_cancel_right v (m • e)
      simp only [z, hnot, hsub, hv, ↓reduceIte]
  have hres_shift : ∀ᶠ x in residual Ω, shift (m • e) x ∈ A₀ ↔ shift (m • e) x ∈ U :=
    (tendsto_residual_of_isOpenMap (shiftHomeomorph (m • e)).continuous
      (shiftHomeomorph (m • e)).isOpenMap).eventually hA₀U
  have hR_res : {x : Ω | x ∈ F ∧ (x ∈ A₀ ↔ x ∈ U) ∧
      (shift (m • e) x ∈ A₀ ↔ shift (m • e) x ∈ U)} ∈ residual Ω := by
    filter_upwards [hF_res, hA₀U, hres_shift] with x hxF hx1 hx2
    exact ⟨hxF, hx1, hx2⟩
  obtain ⟨x, ⟨hxC, hxmC⟩, hxF, hx1, hx2⟩ :=
    (dense_of_mem_residual hR_res).inter_open_nonempty V hV_open hV_nonempty
  have hxA : x ∈ A₀ := hx1.mpr (hSU hxC)
  have hxmA : shift (m • e) x ∈ A₀ := hx2.mpr (hSU hxmC)
  exact ((hparity m x hxF).2 hm_odd).mp hxA hxmA

end BaireLowerBound

end Descriptive

/-! ### Exact Borel chromatic number of the integer lattice graph -/

namespace SimpleGraph

/-- For every $n \ge 1$, the discrete integer lattice graph `SimpleGraph.intLatticeGraph n` has
exact Borel chromatic number $2$. -/
theorem borelChromaticNumber_intLatticeGraph {n : ℕ} (hn : 1 ≤ n) :
    (intLatticeGraph n).borelChromaticNumber = 2 := by
  apply le_antisymm
  · rw [SimpleGraph.borelChromaticNumber_le_two_iff]
    let c : (Fin n → ℤ) → Fin 2 := fun x ↦ if Even (∑ i : Fin n, x i) then 0 else 1
    refine ⟨c, measurable_of_countable c, ?_⟩
    intro x y hadj
    rw [intLatticeGraph_adj_iff_exists_unique_coord] at hadj
    obtain ⟨k, hother, hdiff⟩ := hadj
    have hsum : (∑ i : Fin n, x i) - (∑ i : Fin n, y i) = x k - y k := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · intro j _ hjk
        simp [hother j hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have hparity : ¬ (Even (∑ i : Fin n, x i) ↔ Even (∑ i : Fin n, y i)) := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdiff with h1 | h1
      · have hx : ∑ i : Fin n, x i = (∑ i : Fin n, y i) + 1 := by omega
        rw [hx, Int.even_add_one]
        tauto
      · have hy : ∑ i : Fin n, y i = (∑ i : Fin n, x i) + 1 := by omega
        rw [hy, Int.even_add_one]
        tauto
    by_cases hx : Even (∑ i : Fin n, x i) <;> by_cases hy : Even (∑ i : Fin n, y i) <;>
      simp [c, hx, hy] at hparity ⊢
  · refine two_le_borelChromaticNumber_of_adj
      (x := (0 : Fin n → ℤ)) (y := Combinatorics.Grid.stdBasisVec n ⟨0, hn⟩) ?_
    rw [intLatticeGraph_adj_iff_exists_unique_coord]
    refine ⟨⟨0, hn⟩, fun j hj ↦ ?_, ?_⟩
    · simp [Combinatorics.Grid.stdBasisVec_ne hj]
    · simp [Combinatorics.Grid.stdBasisVec_self]

end SimpleGraph
