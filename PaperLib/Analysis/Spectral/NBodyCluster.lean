/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Order.Setoid.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Generalized $N$-Body Cluster Structures and Coulomb Multipole Bounds

This module formalizes the abstract generalized $N$-body cluster lattice framework of
Dereziński–Gérard on a finite-dimensional real inner product space, together with partition-lattice
cardinality lemmas for `Setoid` and an elementary second-order Coulomb multipole expansion bound.

## Main Definitions

* `PaperLib.NBodyCluster.GeneralizedNBodyStructure`: a finite bounded join-semilattice `A`
  indexing internal subspaces `internalSubspace a : Submodule ℝ X` of a finite-dimensional real
  inner product space `X`, together with orthogonal complements `externalSubspace`, orthogonal
  projections `internalProj` and `externalProj`, cluster rank `clusterCount`, and `IsNBodyType`.
* `PaperLib.NBodyCluster.clusterPairSetoid`: the partition merging a single pair `{i, j}` into
  one cluster while keeping all other elements as singletons.

## Main Results

* `PaperLib.NBodyCluster.GeneralizedNBodyStructure.injective_internalProj_on_externalSubspace`:
  if `S.clusterCount a = 2` and `¬ b ≤ a`, then `a ⊔ b = ⊤` and `S.internalProj b` is injective
  on `S.externalSubspace a`.
* `PaperLib.NBodyCluster.GeneralizedNBodyStructure.clusterCount_setoid_eq_natCard`: for any
  generalized $N$-body structure indexed by `Setoid α` on a nonempty finite type `α`,
  `S.clusterCount a` equals `Nat.card (Quotient a)`.
* `PaperLib.NBodyCluster.exists_pairSetoid_of_natCard_quotient_eq_sub_one`: every partition of a
  finite set with `Fintype.card α - 1` clusters is of the form `clusterPairSetoid i j` for some
  `i ≠ j`.
* `PaperLib.NBodyCluster.abs_inv_norm_add_sub_dipole_le`: the second-order multipole error
  bound `|(‖R + w‖)⁻¹ - ((‖R‖)⁻¹ - ⟪R, w⟫_ℝ / ‖R‖ ^ 3)| ≤ 12 * ‖w‖ ^ 2 / ‖R‖ ^ 3` for
  `‖w‖ ≤ ‖R‖ / 2`.

## References

* Jan Dereziński and Christian Gérard, *Scattering Theory of Classical and Quantum N-Particle
  Systems*, Springer, 1997. DOI `10.1007/978-3-662-03403-3`.
* P. Perry, I. M. Sigal, and B. Simon, *Spectral Analysis of N-Body Schrödinger Operators*,
  The Annals of Mathematics (1981). DOI `10.2307/1971301`.
* Barry Simon, *Resonances in n-Body Quantum Systems With Dilatation Analytic Potentials and the
  Foundations of Time-Dependent Perturbation Theory*, The Annals of Mathematics (1973).
  DOI `10.2307/1970847`.

All results are proved under standard Lean axioms.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.NBodyCluster

/-! ### Section 1: Abstract Generalized $N$-Body Cluster Structure -/

/-- An abstract generalized $N$-body structure on a finite-dimensional real inner product space
`X`, indexed by a finite bounded join-semilattice `A` of cluster decompositions. -/
structure GeneralizedNBodyStructure (X : Type*) (A : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [SemilatticeSup A] [BoundedOrder A] where
  /-- The cluster index lattice is finite. -/
  finite_index : Finite A
  /-- The internal subspace `X^a` associated with cluster decomposition `a`. -/
  internalSubspace : A → Submodule ℝ X
  /-- The lattice order matches inclusion of internal subspaces. -/
  le_iff_internalSubspace_le (a b : A) : a ≤ b ↔ internalSubspace a ≤ internalSubspace b
  /-- The bottom element has trivial internal subspace. -/
  internalSubspace_bot : internalSubspace ⊥ = ⊥
  /-- The top element has full internal subspace. -/
  internalSubspace_top : internalSubspace ⊤ = ⊤
  /-- Joins correspond to sums of internal subspaces. -/
  internalSubspace_sup (a b : A) :
    internalSubspace (a ⊔ b) = internalSubspace a ⊔ internalSubspace b

namespace GeneralizedNBodyStructure

variable {X A : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [SemilatticeSup A] [BoundedOrder A]

/-- The external (inter-cluster) subspace `X_a = (X^a)ᗮ`. -/
noncomputable def externalSubspace (S : GeneralizedNBodyStructure X A) (a : A) :
    Submodule ℝ X :=
  (S.internalSubspace a)ᗮ

theorem externalSubspace_def (S : GeneralizedNBodyStructure X A) (a : A) :
    S.externalSubspace a = (S.internalSubspace a)ᗮ := by
  unfold externalSubspace
  rfl

theorem mem_externalSubspace_iff (S : GeneralizedNBodyStructure X A) (a : A) (x : X) :
    x ∈ S.externalSubspace a ↔ ∀ y ∈ S.internalSubspace a, ⟪y, x⟫_ℝ = 0 := by
  rw [externalSubspace_def, Submodule.mem_orthogonal]

/-- The orthogonal projection `π^a` onto the internal subspace `X^a`. -/
noncomputable def internalProj (S : GeneralizedNBodyStructure X A) (a : A) : X →L[ℝ] X :=
  (S.internalSubspace a).starProjection

theorem internalProj_def (S : GeneralizedNBodyStructure X A) (a : A) :
    S.internalProj a = (S.internalSubspace a).starProjection := by
  unfold internalProj
  rfl

/-- The orthogonal projection `π_a` onto the external subspace `X_a`. -/
noncomputable def externalProj (S : GeneralizedNBodyStructure X A) (a : A) : X →L[ℝ] X :=
  (S.externalSubspace a).starProjection

theorem externalProj_def (S : GeneralizedNBodyStructure X A) (a : A) :
    S.externalProj a = (S.externalSubspace a).starProjection := by
  unfold externalProj
  rfl

@[simp]
theorem internalProj_mem (S : GeneralizedNBodyStructure X A) (a : A) (x : X) :
    S.internalProj a x ∈ S.internalSubspace a := by
  rw [internalProj_def]
  exact Submodule.starProjection_apply_mem (S.internalSubspace a) x

@[simp]
theorem externalProj_mem (S : GeneralizedNBodyStructure X A) (a : A) (x : X) :
    S.externalProj a x ∈ S.externalSubspace a := by
  rw [externalProj_def]
  exact Submodule.starProjection_apply_mem (S.externalSubspace a) x

@[simp]
theorem internalProj_eq_self_iff (S : GeneralizedNBodyStructure X A) (a : A) {x : X} :
    S.internalProj a x = x ↔ x ∈ S.internalSubspace a := by
  rw [internalProj_def, Submodule.starProjection_eq_self_iff]

@[simp]
theorem externalProj_eq_self_iff (S : GeneralizedNBodyStructure X A) (a : A) {x : X} :
    S.externalProj a x = x ↔ x ∈ S.externalSubspace a := by
  rw [externalProj_def, Submodule.starProjection_eq_self_iff]

@[simp]
theorem internalProj_add_externalProj (S : GeneralizedNBodyStructure X A) (a : A) (x : X) :
    S.internalProj a x + S.externalProj a x = x := by
  rw [internalProj_def, externalProj_def, externalSubspace_def]
  exact Submodule.starProjection_add_starProjection_orthogonal x

@[simp]
theorem inner_internalProj_externalProj (S : GeneralizedNBodyStructure X A) (a : A) (x : X) :
    ⟪S.internalProj a x, S.externalProj a x⟫_ℝ = 0 := by
  exact (S.mem_externalSubspace_iff a _).mp (S.externalProj_mem a x)
    (S.internalProj a x) (S.internalProj_mem a x)

theorem norm_sq_eq_internalProj_add_externalProj (S : GeneralizedNBodyStructure X A)
    (a : A) (x : X) :
    ‖x‖ ^ 2 = ‖S.internalProj a x‖ ^ 2 + ‖S.externalProj a x‖ ^ 2 := by
  have hsum : x = S.internalProj a x + S.externalProj a x :=
    (S.internalProj_add_externalProj a x).symm
  conv_lhs => rw [hsum]
  rw [norm_add_sq_real, S.inner_internalProj_externalProj a x]
  ring

@[simp]
theorem externalSubspace_bot (S : GeneralizedNBodyStructure X A) :
    S.externalSubspace ⊥ = ⊤ := by
  rw [externalSubspace_def, S.internalSubspace_bot, Submodule.bot_orthogonal_eq_top]

@[simp]
theorem externalSubspace_top (S : GeneralizedNBodyStructure X A) :
    S.externalSubspace ⊤ = ⊥ := by
  rw [externalSubspace_def, S.internalSubspace_top, Submodule.top_orthogonal_eq_bot]

@[simp]
theorem externalSubspace_sup (S : GeneralizedNBodyStructure X A) (a b : A) :
    S.externalSubspace (a ⊔ b) = S.externalSubspace a ⊓ S.externalSubspace b := by
  ext x
  simp only [mem_externalSubspace_iff, Submodule.mem_inf, S.internalSubspace_sup]
  constructor
  · intro hx
    exact ⟨fun y hy ↦ hx y (Submodule.mem_sup_left hy),
      fun y hy ↦ hx y (Submodule.mem_sup_right hy)⟩
  · rintro ⟨ha, hb⟩ y hy
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
    rw [inner_add_left, ha u hu, hb v hv, add_zero]

theorem le_iff_externalSubspace_ge (S : GeneralizedNBodyStructure X A) (a b : A) :
    a ≤ b ↔ S.externalSubspace b ≤ S.externalSubspace a := by
  rw [S.le_iff_internalSubspace_le, externalSubspace_def, externalSubspace_def]
  constructor
  · exact Submodule.orthogonal_le
  · intro h
    have h' := Submodule.orthogonal_le h
    simpa [Submodule.orthogonal_orthogonal] using h'

theorem internalSubspace_injective (S : GeneralizedNBodyStructure X A) :
    Function.Injective S.internalSubspace := by
  intro a b hab
  apply le_antisymm
  · exact (S.le_iff_internalSubspace_le a b).mpr hab.le
  · exact (S.le_iff_internalSubspace_le b a).mpr hab.ge

theorem externalSubspace_injective (S : GeneralizedNBodyStructure X A) :
    Function.Injective S.externalSubspace := by
  intro a b hab
  apply le_antisymm
  · exact (S.le_iff_externalSubspace_ge a b).mpr hab.ge
  · exact (S.le_iff_externalSubspace_ge b a).mpr hab.le

@[simp]
theorem range_internalProj (S : GeneralizedNBodyStructure X A) (a : A) :
    LinearMap.range (S.internalProj a : X →ₗ[ℝ] X) = S.internalSubspace a := by
  ext x
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨y, rfl⟩
    exact S.internalProj_mem a y
  · intro hx
    exact ⟨x, (S.internalProj_eq_self_iff a).mpr hx⟩

@[simp]
theorem range_externalProj (S : GeneralizedNBodyStructure X A) (a : A) :
    LinearMap.range (S.externalProj a : X →ₗ[ℝ] X) = S.externalSubspace a := by
  ext x
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨y, rfl⟩
    exact S.externalProj_mem a y
  · intro hx
    exact ⟨x, (S.externalProj_eq_self_iff a).mpr hx⟩

private lemma card_strictUpper_lt {B : Type*} [PartialOrder B] [Fintype B]
    [DecidableRel ((· < ·) : B → B → Prop)] {a b : B} (hab : a < b) :
    (Finset.univ.filter (fun c : B ↦ b < c)).card <
      (Finset.univ.filter (fun c : B ↦ a < c)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun c hc ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact lt_trans hab hc
  · have hb : b ∈ Finset.univ.filter (fun c : B ↦ a < c) := by
      simp [hab]
    rw [← heq] at hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact lt_irrefl b hb

/-- Auxiliary cluster count on any finite poset with a top element, equal to the maximal length
of a strictly increasing chain from `a` to `⊤`. -/
private def clusterCountAux {B : Type*} [PartialOrder B] [Fintype B]
    [DecidableRel ((· < ·) : B → B → Prop)] (a : B) : ℕ :=
  1 + (Finset.univ.filter (fun b : B ↦ a < b)).sup
    (fun b ↦ if _h : a < b then clusterCountAux b else 0)
termination_by
  (Finset.univ.filter (fun c : B ↦ a < c)).card
decreasing_by
  exact card_strictUpper_lt ‹a < b›

private theorem clusterCountAux_eq {B : Type*} [PartialOrder B] [Fintype B]
    [DecidableRel ((· < ·) : B → B → Prop)] (a : B) :
    clusterCountAux a =
      1 + (Finset.univ.filter (fun b : B ↦ a < b)).sup clusterCountAux := by
  rw [clusterCountAux]
  congr 1
  apply Finset.sup_congr rfl
  intro b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  simp [hb]

private theorem clusterCountAux_congr {B : Type*} [PartialOrder B]
    (h1 h2 : Fintype B) (d1 d2 : DecidableRel ((· < ·) : B → B → Prop)) (a : B) :
    @clusterCountAux B _ h1 d1 a = @clusterCountAux B _ h2 d2 a := by
  cases Subsingleton.elim h1 h2
  cases Subsingleton.elim d1 d2
  rfl

private theorem clusterCountAux_top {B : Type*} [PartialOrder B] [OrderTop B] [Fintype B]
    [DecidableRel ((· < ·) : B → B → Prop)] :
    clusterCountAux (⊤ : B) = 1 := by
  rw [clusterCountAux_eq]
  simp [not_top_lt]

private theorem clusterCountAux_pos {B : Type*} [PartialOrder B] [Fintype B]
    [DecidableRel ((· < ·) : B → B → Prop)] (a : B) :
    1 ≤ clusterCountAux a := by
  rw [clusterCountAux_eq]
  exact Nat.le_add_right 1 _

private theorem clusterCountAux_strictAnti {B : Type*} [PartialOrder B] [Fintype B]
    [DecidableRel ((· < ·) : B → B → Prop)] {a b : B} (hab : a < b) :
    clusterCountAux b < clusterCountAux a := by
  rw [clusterCountAux_eq a]
  have hmem : b ∈ Finset.univ.filter (fun c : B ↦ a < c) := by
    simp [hab]
  have hle : clusterCountAux b ≤
      (Finset.univ.filter (fun c : B ↦ a < c)).sup clusterCountAux :=
    Finset.le_sup (f := clusterCountAux) hmem
  omega

/-- The cluster count `#a`, equal to the maximal length `k` of a strictly increasing chain
`a = a₁ < a₂ < ⋯ < aₖ = ⊤` in the cluster lattice `A`. -/
noncomputable def clusterCount (S : GeneralizedNBodyStructure X A) (a : A) : ℕ :=
  have := S.finite_index
  @clusterCountAux A _ (Fintype.ofFinite A) (Classical.decRel (· < ·)) a

theorem clusterCount_eq_one_add_sup (S : GeneralizedNBodyStructure X A)
    [Fintype A] [DecidableRel ((· < ·) : A → A → Prop)] (a : A) :
    S.clusterCount a =
      1 + (Finset.univ.filter (fun b : A ↦ a < b)).sup (fun b ↦ S.clusterCount b) := by
  have hcongr : ∀ b : A,
      S.clusterCount b = @clusterCountAux A _ inferInstance inferInstance b := fun b ↦ by
    unfold clusterCount
    exact clusterCountAux_congr _ _ _ _ b
  simp_rw [hcongr]
  exact clusterCountAux_eq a

@[simp]
theorem clusterCount_top (S : GeneralizedNBodyStructure X A) :
    S.clusterCount ⊤ = 1 := by
  have := S.finite_index
  unfold clusterCount
  exact @clusterCountAux_top A _ _ (Fintype.ofFinite A) (Classical.decRel (· < ·))

theorem clusterCount_pos (S : GeneralizedNBodyStructure X A) (a : A) :
    1 ≤ S.clusterCount a := by
  have := S.finite_index
  unfold clusterCount
  exact @clusterCountAux_pos A _ (Fintype.ofFinite A) (Classical.decRel (· < ·)) a

theorem clusterCount_strictAnti (S : GeneralizedNBodyStructure X A) {a b : A} (hab : a < b) :
    S.clusterCount b < S.clusterCount a := by
  have := S.finite_index
  unfold clusterCount
  exact @clusterCountAux_strictAnti A _ (Fintype.ofFinite A) (Classical.decRel (· < ·)) a b hab

theorem clusterCount_anti (S : GeneralizedNBodyStructure X A) {a b : A} (hab : a ≤ b) :
    S.clusterCount b ≤ S.clusterCount a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (S.clusterCount_strictAnti hlt).le

theorem clusterCount_eq_one_iff (S : GeneralizedNBodyStructure X A) (a : A) :
    S.clusterCount a = 1 ↔ a = ⊤ := by
  constructor
  · intro h
    by_contra hne
    have hlt : a < ⊤ := lt_top_iff_ne_top.mpr hne
    have h1 := S.clusterCount_strictAnti hlt
    rw [S.clusterCount_top, h] at h1
    omega
  · rintro rfl
    exact S.clusterCount_top

theorem clusterCount_eq_two_iff (S : GeneralizedNBodyStructure X A) (a : A) :
    S.clusterCount a = 2 ↔ a ≠ ⊤ ∧ ∀ b : A, a < b → b = ⊤ := by
  have := S.finite_index
  have : Fintype A := Fintype.ofFinite A
  classical
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [S.clusterCount_top] at h
      omega
    · intro b hab
      have hlt := S.clusterCount_strictAnti hab
      have hpos := S.clusterCount_pos b
      have hb1 : S.clusterCount b = 1 := by omega
      exact (S.clusterCount_eq_one_iff b).mp hb1
  · rintro ⟨hne, hmax⟩
    rw [S.clusterCount_eq_one_add_sup]
    have hfilt : Finset.univ.filter (fun b : A ↦ a < b) = {⊤} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hmax b, fun h ↦ h ▸ lt_top_iff_ne_top.mpr hne⟩
    rw [hfilt, Finset.sup_singleton, S.clusterCount_top]

/-- A generalized $N$-body structure has `N`-body type if `#⊥ = N`. -/
def IsNBodyType (S : GeneralizedNBodyStructure X A) (N : ℕ) : Prop :=
  S.clusterCount ⊥ = N

@[simp]
theorem isNBodyType_iff (S : GeneralizedNBodyStructure X A) (N : ℕ) :
    S.IsNBodyType N ↔ S.clusterCount ⊥ = N := Iff.rfl

theorem sup_eq_top_of_clusterCount_eq_two (S : GeneralizedNBodyStructure X A) {a b : A}
    (ha : S.clusterCount a = 2) (hba : ¬ b ≤ a) : a ⊔ b = ⊤ := by
  have hmax := ((S.clusterCount_eq_two_iff a).mp ha).2
  apply hmax
  refine lt_of_le_of_ne le_sup_left ?_
  intro heq
  exact hba (heq ▸ le_sup_right)

/-- Abstract injectivity theorem: if `#a = 2` and `¬ b ≤ a`, then `a ⊔ b = ⊤` and the internal
projection `π^b` is injective on the external subspace `X_a`. -/
theorem injective_internalProj_on_externalSubspace (S : GeneralizedNBodyStructure X A) {a b : A}
    (ha : S.clusterCount a = 2) (hba : ¬ b ≤ a) :
    a ⊔ b = ⊤ ∧
      Function.Injective ((S.internalProj b) ∘ (Subtype.val : S.externalSubspace a → X)) := by
  have hsup : a ⊔ b = ⊤ := S.sup_eq_top_of_clusterCount_eq_two ha hba
  refine ⟨hsup, ?_⟩
  intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  ext
  simp only [Function.comp_apply] at hxy
  have hdiff : S.internalProj b (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hmem_a : x - y ∈ S.externalSubspace a := Submodule.sub_mem _ hx hy
  have hmem_b : x - y ∈ S.externalSubspace b := by
    have hsum := S.internalProj_add_externalProj b (x - y)
    rw [hdiff, zero_add] at hsum
    rw [← hsum]
    exact S.externalProj_mem b (x - y)
  have hmem_inf : x - y ∈ S.externalSubspace (a ⊔ b) := by
    rw [S.externalSubspace_sup]
    exact ⟨hmem_a, hmem_b⟩
  rw [hsup, S.externalSubspace_top, Submodule.mem_bot] at hmem_inf
  exact sub_eq_zero.mp hmem_inf

end GeneralizedNBodyStructure

/-! ### Section 2: Partition Lattice Lemmas (`Setoid`) -/

/-- The equivalence relation merging only `i` and `j` while leaving all other elements as
singletons. -/
def clusterPairSetoid {α : Type*} (i j : α) : Setoid α where
  r x y := x = y ∨ (x = i ∧ y = j) ∨ (x = j ∧ y = i)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      trans := by
        rintro x y z (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · subst h2; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · subst h2; exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · subst h2; exact Or.inl rfl
        · subst h2; exact Or.inr (Or.inr ⟨rfl, rfl⟩) }

@[simp]
theorem clusterPairSetoid_apply {α : Type*} (i j x y : α) :
    clusterPairSetoid i j x y ↔ x = y ∨ (x = i ∧ y = j) ∨ (x = j ∧ y = i) := Iff.rfl

theorem clusterPairSetoid_comm {α : Type*} (i j : α) :
    clusterPairSetoid i j = clusterPairSetoid j i := by
  ext x y
  simp only [clusterPairSetoid_apply]
  tauto

@[simp]
theorem clusterPairSetoid_le_iff {α : Type*} {i j : α} {a : Setoid α} :
    clusterPairSetoid i j ≤ a ↔ a i j := by
  rw [Setoid.le_def]
  constructor
  · intro h
    exact h (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · intro hij x y hxy
    rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact a.refl' x
    · exact hij
    · exact a.symm' hij

/-- The lattice of setoids on a finite type is finite. -/
theorem finite_setoid {α : Type*} [Finite α] : Finite (Setoid α) := by
  refine Finite.of_injective (fun s : Setoid α ↦ (s : α → α → Prop)) ?_
  intro s t h
  exact Setoid.eq_iff_rel_eq.mpr h

/-- Merging two equivalence classes `c₁` and `c₂` of a setoid `a`. -/
private def mergeClasses {α : Type*} (a : Setoid α) (c₁ c₂ : Quotient a) : Setoid α where
  r x y := a x y ∨
    ((Quotient.mk a x = c₁ ∨ Quotient.mk a x = c₂) ∧
      (Quotient.mk a y = c₁ ∨ Quotient.mk a y = c₂))
  iseqv :=
    { refl := fun x ↦ Or.inl (a.refl' x)
      symm := by
        rintro x y (h | ⟨hx, hy⟩)
        · exact Or.inl (a.symm' h)
        · exact Or.inr ⟨hy, hx⟩
      trans := by
        rintro x y z (hxy | ⟨hx, hy⟩) (hyz | ⟨hy', hz⟩)
        · exact Or.inl (a.trans' hxy hyz)
        · have hqx : Quotient.mk a x = Quotient.mk a y := Quotient.sound hxy
          exact Or.inr ⟨hqx ▸ hy', hz⟩
        · have hqz : Quotient.mk a z = Quotient.mk a y := Quotient.sound (a.symm' hyz)
          exact Or.inr ⟨hx, hqz ▸ hy⟩
        · exact Or.inr ⟨hx, hz⟩ }

private theorem natCard_quotient_lt_of_lt {α : Type*} [Finite α] {a b : Setoid α} (hab : a < b) :
    Nat.card (Quotient b) < Nat.card (Quotient a) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hle : a ≤ b := hab.le
  let f : Quotient a → Quotient b := Setoid.map_of_le hle
  have hsurj : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | h x => exact ⟨Quotient.mk a x, rfl⟩
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    apply hab.ne
    apply le_antisymm hle
    rw [Setoid.le_def]
    intro x y hbxy
    have hf : f (Quotient.mk a x) = f (Quotient.mk a y) := Quotient.sound hbxy
    exact Quotient.exact (hinj hf)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle_card : Fintype.card (Quotient b) ≤ Fintype.card (Quotient a) :=
    Fintype.card_le_of_surjective f hsurj
  rcases eq_or_lt_of_le hle_card with heq | hlt
  · exfalso
    exact hnotinj ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, heq.symm⟩).1
  · exact hlt

private theorem natCard_quotient_mergeClasses {α : Type*} [Finite α] (a : Setoid α)
    {c₁ c₂ : Quotient a} (hne : c₁ ≠ c₂) :
    Nat.card (Quotient (mergeClasses a c₁ c₂)) + 1 = Nat.card (Quotient a) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let b := mergeClasses a c₁ c₂
  have hle : a ≤ b := fun _ _ h ↦ Or.inl h
  let f : {c : Quotient a // c ≠ c₂} → Quotient b :=
    fun c ↦ Setoid.map_of_le hle c.1
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      ext
      induction x using Quotient.inductionOn with
      | h x₀ =>
        induction y using Quotient.inductionOn with
        | h y₀ =>
          have hrel : b x₀ y₀ := Quotient.exact hxy
          rcases hrel with ha | ⟨hx', hy'⟩
          · exact Quotient.sound ha
          · rcases hx' with hx1 | hx2
            · rcases hy' with hy1 | hy2
              · exact hx1.trans hy1.symm
              · exact (hy hy2).elim
            · exact (hx hx2).elim
    · intro q
      induction q using Quotient.inductionOn with
      | h x₀ =>
        by_cases hx : Quotient.mk a x₀ = c₂
        · refine ⟨⟨c₁, hne⟩, ?_⟩
          induction c₁ using Quotient.inductionOn with
          | h x₁ =>
            apply Quotient.sound
            exact Or.inr ⟨Or.inl rfl, Or.inr hx⟩
        · exact ⟨⟨Quotient.mk a x₀, hx⟩, rfl⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard : Fintype.card {c : Quotient a // c ≠ c₂} = Fintype.card (Quotient b) :=
    Fintype.card_of_bijective hbij
  have hcompl : Fintype.card {c : Quotient a // c ≠ c₂} =
      Fintype.card (Quotient a) - Fintype.card {c : Quotient a // c = c₂} :=
    Fintype.card_subtype_compl (fun c : Quotient a ↦ c = c₂)
  have h1 : Fintype.card {c : Quotient a // c = c₂} = 1 := Fintype.card_unique
  rw [h1] at hcompl
  have hpos : 1 ≤ Fintype.card (Quotient a) := by
    have : Nonempty (Quotient a) := ⟨c₁⟩
    exact Fintype.card_pos
  change Fintype.card (Quotient b) + 1 = Fintype.card (Quotient a)
  omega

/-- For any generalized $N$-body structure indexed by `Setoid α` on a nonempty finite type `α`,
the cluster count `#a` equals the number of equivalence classes of `a`. -/
theorem GeneralizedNBodyStructure.clusterCount_setoid_eq_natCard {X α : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [Finite α] [Nonempty α]
    (S : GeneralizedNBodyStructure X (Setoid α)) (a : Setoid α) :
    S.clusterCount a = Nat.card (Quotient a) := by
  have : Finite (Setoid α) := finite_setoid
  have : Fintype (Setoid α) := Fintype.ofFinite (Setoid α)
  suffices h : ∀ k : ℕ, ∀ s : Setoid α, Nat.card (Quotient s) = k →
      S.clusterCount s = k by
    exact h _ a rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hs
    have hpos : 1 ≤ k := by
      rw [← hs]
      have : Nonempty (Quotient s) := Nonempty.map (Quotient.mk s) inferInstance
      exact Nat.card_pos
    by_cases hk1 : k = 1
    · subst hk1
      have htop : s = ⊤ := by
        rw [Setoid.eq_top_iff]
        intro x y
        have hsub : Subsingleton (Quotient s) :=
          Finite.card_le_one_iff_subsingleton.mp (by rw [hs])
        exact Quotient.exact (Subsingleton.elim (Quotient.mk s x) (Quotient.mk s y))
      rw [htop, S.clusterCount_top]
    · have hk2 : 2 ≤ k := by omega
      classical
      rw [S.clusterCount_eq_one_add_sup]
      have hle_k : 1 + (Finset.univ.filter (fun b : Setoid α ↦ s < b)).sup
          (fun b ↦ S.clusterCount b) ≤ k := by
        have hsup_le : (Finset.univ.filter (fun b : Setoid α ↦ s < b)).sup
            (fun b ↦ S.clusterCount b) ≤ k - 1 := by
          apply Finset.sup_le
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hlt : Nat.card (Quotient b) < k := hs ▸ natCard_quotient_lt_of_lt hb
          rw [ih _ hlt b rfl]
          omega
        omega
      have hk_le : k ≤ 1 + (Finset.univ.filter (fun b : Setoid α ↦ s < b)).sup
          (fun b ↦ S.clusterCount b) := by
        have : Fintype α := Fintype.ofFinite α
        have hcard2 : 1 < Fintype.card (Quotient s) := by
          rw [← Nat.card_eq_fintype_card, hs]
          omega
        obtain ⟨c₁, c₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hcard2
        let b := mergeClasses s c₁ c₂
        have hsb : s < b := by
          refine lt_of_le_of_ne (fun _ _ h ↦ Or.inl h) ?_
          intro heq
          induction c₁ using Quotient.inductionOn with
          | h x₁ =>
            induction c₂ using Quotient.inductionOn with
            | h x₂ =>
              have hb12 : b x₁ x₂ := Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
              rw [← heq] at hb12
              exact hne (Quotient.sound hb12)
        have hbcard : Nat.card (Quotient b) = k - 1 := by
          have hmc : Nat.card (Quotient b) + 1 = k := (natCard_quotient_mergeClasses s hne).trans hs
          omega
        have hmem : b ∈ Finset.univ.filter (fun t : Setoid α ↦ s < t) := by
          simp [hsb]
        have hle_sup := Finset.le_sup (f := fun t ↦ S.clusterCount t) hmem
        have hlt_k : k - 1 < k := by omega
        rw [ih (k - 1) hlt_k b hbcard] at hle_sup
        omega
      omega

/-- Every partition of a finite type `α` having `Fintype.card α - 1` equivalence classes merges
exactly one pair of distinct elements. -/
theorem exists_pairSetoid_of_natCard_quotient_eq_sub_one {α : Type*} [Fintype α]
    {b : Setoid α} (hb : Nat.card (Quotient b) + 1 = Fintype.card α) :
    ∃ i j : α, i ≠ j ∧ b = clusterPairSetoid i j := by
  classical
  have hlt : Fintype.card (Quotient b) < Fintype.card α := by
    rw [← Nat.card_eq_fintype_card]
    omega
  have hnotinj : ¬ Function.Injective (Quotient.mk b) := by
    intro hinj
    exact absurd (Fintype.card_le_of_injective _ hinj) (not_le.mpr hlt)
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨i, j, hq, hij⟩ := hnotinj
  have hbij : b i j := Quotient.exact hq
  refine ⟨i, j, hij, ?_⟩
  have hle : clusterPairSetoid i j ≤ b := clusterPairSetoid_le_iff.mpr hbij
  have hcard_pair : Nat.card (Quotient (clusterPairSetoid i j)) + 1 = Fintype.card α := by
    have hmerge : clusterPairSetoid i j =
        mergeClasses (⊥ : Setoid α) (Quotient.mk ⊥ i) (Quotient.mk ⊥ j) := by
      ext x y
      simp only [clusterPairSetoid_apply]
      constructor
      · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
        · exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
      · rintro (h | ⟨hx, hy⟩)
        · exact Or.inl h
        · rcases hx with hx | hx <;> rcases hy with hy | hy
          · have hx' : x = i := Quotient.exact hx
            have hy' : y = i := Quotient.exact hy
            exact Or.inl (hx'.trans hy'.symm)
          · exact Or.inr (Or.inl ⟨Quotient.exact hx, Quotient.exact hy⟩)
          · exact Or.inr (Or.inr ⟨Quotient.exact hx, Quotient.exact hy⟩)
          · have hx' : x = j := Quotient.exact hx
            have hy' : y = j := Quotient.exact hy
            exact Or.inl (hx'.trans hy'.symm)
    rw [hmerge]
    have hne : Quotient.mk (⊥ : Setoid α) i ≠ Quotient.mk (⊥ : Setoid α) j := fun h ↦
      hij (Quotient.exact h)
    have hmc := natCard_quotient_mergeClasses (⊥ : Setoid α) hne
    rw [Nat.card_congr (Setoid.quotientBotEquiv (α := α))] at hmc
    rw [← Nat.card_eq_fintype_card]
    exact hmc
  rcases eq_or_lt_of_le hle with heq | hlt_s
  · exact heq.symm
  · exfalso
    have hlt_c := natCard_quotient_lt_of_lt hlt_s
    omega

/-! ### Section 3: Coulomb Multipole Expansion Bound -/

/-- Second-order Coulomb multipole expansion bound in any real inner product space:
for `R ≠ 0` and `‖w‖ ≤ ‖R‖ / 2`,
`|(‖R + w‖)⁻¹ - ((‖R‖)⁻¹ - ⟪R, w⟫_ℝ / ‖R‖ ^ 3)| ≤ 12 * ‖w‖ ^ 2 / ‖R‖ ^ 3`. -/
theorem abs_inv_norm_add_sub_dipole_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R w : E} (hR : R ≠ 0) (hw : ‖w‖ ≤ ‖R‖ / 2) :
    |(‖R + w‖)⁻¹ - ((‖R‖)⁻¹ - ⟪R, w⟫_ℝ / ‖R‖ ^ 3)| ≤ 12 * ‖w‖ ^ 2 / ‖R‖ ^ 3 := by
  set r : ℝ := ‖R‖
  have hr : 0 < r := norm_pos_iff.mpr hR
  set t : ℝ := ‖w‖ / r
  have ht0 : 0 ≤ t := div_nonneg (norm_nonneg w) hr.le
  have ht : t ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
  set u : ℝ := ⟪R, w⟫_ℝ / r ^ 2
  have hu_abs : |u| ≤ t := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hr)]
    have hcs : |⟪R, w⟫_ℝ| ≤ r * ‖w‖ := abs_real_inner_le_norm R w
    rw [div_le_iff₀ (sq_pos_of_pos hr)]
    have htr : t * r ^ 2 = r * ‖w‖ := by
      dsimp only [t]
      field_simp
    linarith
  have hu_ge : -t ≤ u := (abs_le.mp hu_abs).1
  have hu_le : u ≤ t := (abs_le.mp hu_abs).2
  set s : ℝ := 1 + 2 * u + t ^ 2
  have hs_ge : (1 / 4 : ℝ) ≤ s := by nlinarith
  have hs_pos : 0 < s := by linarith
  have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt s := by
    have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt hs_ge
  have hsqrt_pos : 0 < Real.sqrt s := by linarith
  have hnorm_rw : ‖R + w‖ = r * Real.sqrt s := by
    have hsq : ‖R + w‖ ^ 2 = (r * Real.sqrt s) ^ 2 := by
      rw [norm_add_sq_real, mul_pow, Real.sq_sqrt hs_pos.le]
      dsimp only [s, u, t, r]
      field_simp
    have h1 : 0 ≤ ‖R + w‖ := norm_nonneg _
    have h2 : 0 ≤ r * Real.sqrt s := mul_nonneg hr.le hsqrt_pos.le
    nlinarith
  have hden_ge : (5 / 8 : ℝ) ≤ Real.sqrt s * (1 + (1 - u) * Real.sqrt s) := by
    have h1u : (1 / 2 : ℝ) ≤ 1 - u := by linarith
    have hprod : (1 / 4 : ℝ) ≤ (1 - u) * Real.sqrt s := by nlinarith
    nlinarith
  have hden_pos : 0 < Real.sqrt s * (1 + (1 - u) * Real.sqrt s) := by linarith
  have hid : (‖R + w‖)⁻¹ - ((‖R‖)⁻¹ - ⟪R, w⟫_ℝ / ‖R‖ ^ 3) =
      (1 - (1 - u) ^ 2 * s) / (r * (Real.sqrt s * (1 + (1 - u) * Real.sqrt s))) := by
    rw [hnorm_rw]
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
    have h1u_pos : 0 < 1 + (1 - u) * Real.sqrt s := by nlinarith
    have hu_eq : ⟪R, w⟫_ℝ = u * r ^ 2 := by
      dsimp only [u]
      field_simp
    change (r * Real.sqrt s)⁻¹ - (r⁻¹ - ⟪R, w⟫_ℝ / r ^ 3) = _
    rw [hu_eq, eq_div_iff (mul_pos hr hden_pos).ne']
    have hne2 : Real.sqrt s ≠ 0 := hsqrt_pos.ne'
    have hne3 : r ≠ 0 := hr.ne'
    have h_lhs : ((r * Real.sqrt s)⁻¹ - (r⁻¹ - u * r ^ 2 / r ^ 3)) *
        (r * (Real.sqrt s * (1 + (1 - u) * Real.sqrt s))) =
        (1 - (1 - u) * Real.sqrt s) * (1 + (1 - u) * Real.sqrt s) := by
      field_simp [hne2, hne3]
    rw [h_lhs]
    nlinarith [hsq]
  have hnum_eq : 1 - (1 - u) ^ 2 * s = 3 * u ^ 2 - 2 * u ^ 3 - (1 - u) ^ 2 * t ^ 2 := by
    dsimp only [s]
    ring
  have hnum_abs : |1 - (1 - u) ^ 2 * s| ≤ (25 / 4 : ℝ) * t ^ 2 := by
    rw [hnum_eq]
    have hu2 : u ^ 2 ≤ t ^ 2 := by nlinarith
    have hu3 : |u ^ 3| ≤ (1 / 2) * t ^ 2 := by
      rw [abs_pow]
      have : |u| ^ 3 = |u| * |u| ^ 2 := by ring
      rw [this]
      have h1 : |u| ≤ 1 / 2 := le_trans hu_abs ht
      have h2 : |u| ^ 2 ≤ t ^ 2 := by nlinarith [abs_nonneg u]
      nlinarith [abs_nonneg u]
    have h1u2 : (1 - u) ^ 2 ≤ 9 / 4 := by nlinarith
    have htri1 := abs_sub (3 * u ^ 2 - 2 * u ^ 3) ((1 - u) ^ 2 * t ^ 2)
    have htri2 := abs_sub (3 * u ^ 2) (2 * u ^ 3)
    have hterm1 : |3 * u ^ 2| = 3 * u ^ 2 := abs_of_nonneg (by positivity)
    have hterm2 : |2 * u ^ 3| = 2 * |u ^ 3| := by rw [abs_mul, abs_of_pos (by norm_num)]
    have hterm3 : |(1 - u) ^ 2 * t ^ 2| = (1 - u) ^ 2 * t ^ 2 := abs_of_nonneg (by positivity)
    nlinarith
  rw [hid, abs_div, abs_of_pos (mul_pos hr hden_pos)]
  have hdiv_le : |1 - (1 - u) ^ 2 * s| / (r * (Real.sqrt s * (1 + (1 - u) * Real.sqrt s))) ≤
      (25 / 4 : ℝ) * t ^ 2 / (r * (5 / 8 : ℝ)) := by
    have hden_mul : r * (5 / 8 : ℝ) ≤ r * (Real.sqrt s * (1 + (1 - u) * Real.sqrt s)) :=
      mul_le_mul_of_nonneg_left hden_ge hr.le
    calc
      _ ≤ (25 / 4 : ℝ) * t ^ 2 / (r * (Real.sqrt s * (1 + (1 - u) * Real.sqrt s))) :=
        div_le_div_of_nonneg_right hnum_abs (mul_pos hr hden_pos).le
      _ ≤ (25 / 4 : ℝ) * t ^ 2 / (r * (5 / 8 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_mul
  refine le_trans hdiv_le ?_
  have hrhs : (25 / 4 : ℝ) * t ^ 2 / (r * (5 / 8 : ℝ)) = 10 * ‖w‖ ^ 2 / r ^ 3 := by
    dsimp only [t]
    field_simp
    ring
  rw [hrhs]
  have hnonneg : 0 ≤ ‖w‖ ^ 2 / r ^ 3 := by positivity
  have h10 : 10 * ‖w‖ ^ 2 / r ^ 3 = 10 * (‖w‖ ^ 2 / r ^ 3) := by ring
  have h12 : 12 * ‖w‖ ^ 2 / r ^ 3 = 12 * (‖w‖ ^ 2 / r ^ 3) := by ring
  change 10 * ‖w‖ ^ 2 / r ^ 3 ≤ 12 * ‖w‖ ^ 2 / r ^ 3
  linarith

end PaperLib.NBodyCluster
