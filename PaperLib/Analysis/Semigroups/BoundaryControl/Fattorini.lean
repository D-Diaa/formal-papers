module

public import PaperLib.Analysis.Semigroups.Duhamel
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Analysis.Semigroups.Group.Generator
public import TauCeti.Analysis.Semigroups.Group.InverseSemigroups

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.Neg
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Differentiable-Forcing Duhamel Regularity, Isometric Groups, and Boundary Control Operators

Classical regularity for Duhamel's variation-of-constants formula under continuously differentiable
right-hand forcing (Pazy), generation of isometric and inner-product-preserving strongly continuous
groups from bi-m-dissipative operators on real Banach and Hilbert spaces, and the Curtain–Zwart
abstract boundary control framework via Fattorini lifting.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.isInhomogeneousClassicalSolution_duhamel_of_deriv`
  gives classical solvability of `u'(t) = A u(t) + f(t)`, `u(0) = x` when `x ∈ D(A)` and `f`
  admits a continuous right derivative on `[0, ∞)`.
* `TauCeti.Semigroups.StronglyContinuousGroup.IsIsometric`: norm-preserving strongly continuous
  one-parameter groups on real normed spaces, preserving real inner products on Hilbert spaces.
* `OperatorSemigroup.exists_isIsometric_group_of_isMDissipative_and_neg`: generation of an
  isometric strongly continuous group when a densely defined operator `A` and its negation `-A` are
  both m-dissipative.
* `OperatorSemigroup.boundaryHomOp`: homogeneous restriction `𝒜|_{\ker ℬ}` of a maximal operator
  `𝒜 : X →ₗ.[ℝ] X` to the kernel of a boundary map `ℬ : 𝒜.domain →ₗ[ℝ] U`.
* `OperatorSemigroup.IsBoundaryControlOperator`: Curtain–Zwart abstract boundary control property
  combining semigroup generation on `\ker ℬ` with a bounded Fattorini right-inverse lifting `B`
  whose `𝒜`-image is bounded.
* `OperatorSemigroup.IsBoundaryClassicalSolution`: classical trajectories on `[0, ∞)` of the
  abstract boundary control problem `x'(t) = 𝒜 x(t)`, `ℬ x(t) = u(t)`, `x(0) = x₀`.
* `OperatorSemigroup.IsBoundaryControlOperator.fattoriniTrajectory`,
  `OperatorSemigroup.IsBoundaryControlOperator.isBoundaryClassicalSolution_fattoriniTrajectory`,
  `OperatorSemigroup.IsBoundaryClassicalSolution.unique`: Fattorini lifting formula, existence,
  and uniqueness of classical solutions for compatible initial data and twice continuously
  right-differentiable boundary inputs, plus necessity of compatibility at `t = 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace TauCeti.Semigroups

/-! ### 1. Differentiable-forcing Duhamel classical regularity -/

section DifferentiableForcing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- If `x ∈ S.domain` and `f : ℝ → X` admits a continuous right derivative `f'` within `[0, ∞)`,
then Duhamel's variation-of-constants trajectory `S.duhamel f x` is the classical solution of
`u'(t) = S.generator (u t) + f(t)`, `u(0) = x` on `[0, ∞)`. -/
theorem StronglyContinuousSemigroup.isInhomogeneousClassicalSolution_duhamel_of_deriv
    (S : StronglyContinuousSemigroup X) {f f' : ℝ → X} {x : X}
    (hx : x ∈ S.domain) (hf'_cont : ContinuousOn f' (Ici 0))
    (hf_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) :
    IsInhomogeneousClassicalSolution S.generator f x (S.duhamel f x) := by
  have hf_cont : ContinuousOn f (Ici 0) := fun t ht ↦ (hf_deriv t ht).continuousWithinAt
  have hf_ftc : ∀ t : ℝ, 0 ≤ t → ∫ s in Ioc 0 t, f' s = f t - f 0 := fun t ht ↦ by
    rw [← intervalIntegral.integral_of_le ht]
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (hf_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hf_deriv s hs.1.le).mono (Ioi_subset_Ici hs.1.le))
      (hf'_cont.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
  let y : ℝ → X := S.duhamel f' (f 0)
  have hy_cont : ContinuousOn y (Ici 0) := S.continuousOn_duhamel hf'_cont (f 0)
  have hmild_y : IsInhomogeneousMildSolution S.generator f' (f 0) y :=
    S.isInhomogeneousMildSolution_duhamel hf'_cont (f 0)
  let W : ℝ → X := fun t ↦ ∫ s in (0 : ℝ)..t, y s
  have hW_class : IsInhomogeneousClassicalSolution S.generator f 0 W := by
    rw [isInhomogeneousClassicalSolution_iff]
    refine ⟨intervalIntegral.integral_same, y, hy_cont, fun t ht ↦ ?_⟩
    have hW_eq : W t = ∫ s in Ioc 0 t, y s := intervalIntegral.integral_of_le ht
    have hWt : W t ∈ S.generator.domain := hW_eq ▸ hmild_y.integral_mem_domain ht
    have hprim_deriv : HasDerivWithinAt W (y t) (Ici 0) t := by
      have hiiv : IntervalIntegrable y volume 0 t :=
        (hy_cont.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
      rcases ht.eq_or_lt with rfl | ht_pos
      · exact intervalIntegral.integral_hasDerivWithinAt_right hiiv
          ((hy_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioi 0) ((hy_cont 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      · exact (intervalIntegral.integral_hasDerivAt_right hiiv
          ((hy_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
          ((hy_cont t ht_pos.le).continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt
    refine ⟨hWt, hprim_deriv, ?_⟩
    have hmap : S.generator ⟨W t, hWt⟩ = y t - f 0 - ∫ s in Ioc 0 t, f' s :=
      (congrArg S.generator (Subtype.ext hW_eq)).trans (hmild_y.map_integral_eq ht)
    rw [hmap, hf_ftc t ht, sub_sub_sub_cancel_right, sub_add_cancel]
  have hdu0 : IsInhomogeneousClassicalSolution S.generator f 0 (S.duhamel f 0) :=
    hW_class.congr (eqOn_refl f _) fun t ht ↦ hW_class.eq_duhamel hf_cont ht
  have hsum :=
    ((S.isClassicalSolution_realOperator ⟨x, hx⟩).isInhomogeneousClassicalSolution_zero).add hdu0
  rw [zero_add, add_zero] at hsum
  exact hsum.congr (eqOn_refl f _)
    fun t _ ↦ (S.duhamel_eq_realOperator_add_duhamel_zero f x t).symm

end DifferentiableForcing

/-! ### 2. Isometric strongly continuous groups on real normed and Hilbert spaces -/

section IsometricGroups

/-- A strongly continuous group `U` on a real normed space `X` is isometric if every operator `U t`
preserves norms. -/
def StronglyContinuousGroup.IsIsometric {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : StronglyContinuousGroup X) : Prop :=
  ∀ (t : ℝ) (x : X), ‖U t x‖ = ‖x‖

theorem StronglyContinuousGroup.isIsometric_def {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (U : StronglyContinuousGroup X) :
    U.IsIsometric = ∀ (t : ℝ) (x : X), ‖U t x‖ = ‖x‖ := by
  rw [IsIsometric]

@[grind =]
theorem StronglyContinuousGroup.isIsometric_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {U : StronglyContinuousGroup X} :
    U.IsIsometric ↔ ∀ (t : ℝ) (x : X), ‖U t x‖ = ‖x‖ := Iff.rfl

/-- Every operator of an isometric strongly continuous group preserves norms. -/
@[simp]
theorem StronglyContinuousGroup.IsIsometric.norm_map {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {U : StronglyContinuousGroup X} (hU : U.IsIsometric) (t : ℝ) (x : X) :
    ‖U t x‖ = ‖x‖ := hU t x

/-- On a real inner product space, every operator of an isometric strongly continuous group
preserves the real inner product (orthogonal / real-unitary group). -/
@[simp]
theorem StronglyContinuousGroup.IsIsometric.inner_map_map {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : StronglyContinuousGroup H} (hU : U.IsIsometric)
    (t : ℝ) (x y : H) : ⟪U t x, U t y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have h1 := norm_add_sq_real (U t x) (U t y)
  have h2 := norm_add_sq_real x y
  rw [← _root_.map_add (U t) x y, hU.norm_map, hU.norm_map, hU.norm_map] at h1
  linarith

/-- Gluing two mutually inverse contraction semigroups produces an isometric strongly continuous
group. -/
theorem StronglyContinuousGroup.isIsometric_toGroupOfInverse_of_contraction {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (S T : ContractionSemigroup X)
    (hST : ∀ t, (S.toStronglyContinuousSemigroup t).comp (T.toStronglyContinuousSemigroup t) =
      ContinuousLinearMap.id ℝ X)
    (hTS : ∀ t, (T.toStronglyContinuousSemigroup t).comp (S.toStronglyContinuousSemigroup t) =
      ContinuousLinearMap.id ℝ X) :
    (S.toStronglyContinuousSemigroup.toGroupOfInverse
      T.toStronglyContinuousSemigroup hST hTS).IsIsometric := by
  set U := S.toStronglyContinuousSemigroup.toGroupOfInverse
    T.toStronglyContinuousSemigroup hST hTS
  have hle : ∀ (t : ℝ) (x : X), ‖U t x‖ ≤ ‖x‖ := fun t x ↦ by
    by_cases ht : 0 ≤ t
    · have heq : U t x = S.toStronglyContinuousSemigroup.realOperator t x := by
        rw [← U.toSemigroup_realOperator_of_nonneg ht,
          StronglyContinuousSemigroup.toGroupOfInverse_toSemigroup]
      rw [heq]
      exact ((S.toStronglyContinuousSemigroup.realOperator t).le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg x) (S.contracting_real t))
    · have ht' : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
      have heq : U t x = T.toStronglyContinuousSemigroup.realOperator (-t) x := by
        have h1 : U.reflect (-t) = U.reflect.toSemigroup.realOperator (-t) :=
          (U.reflect.toSemigroup_realOperator_of_nonneg ht').symm
        simp only [StronglyContinuousGroup.reflect_apply, neg_neg] at h1
        rw [h1, StronglyContinuousSemigroup.toGroupOfInverse_reflect_toSemigroup]
      rw [heq]
      exact ((T.toStronglyContinuousSemigroup.realOperator (-t)).le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg x) (T.contracting_real (-t)))
  rw [isIsometric_iff]
  intro t x
  refine le_antisymm (hle t x) ?_
  calc ‖x‖ = ‖U (-t) (U t x)‖ := by rw [U.map_neg_apply_map_apply]
    _ ≤ ‖U t x‖ := hle (-t) (U t x)

end IsometricGroups

end TauCeti.Semigroups

namespace OperatorSemigroup

open TauCeti.Semigroups

section IsometricGroupGeneration

/-- If `A : X →ₗ.[ℝ] X` is densely defined on a real Banach space `X` and both `A` and `-A` are
m-dissipative, then `A` generates an isometric strongly continuous group `U`. -/
theorem exists_isIsometric_group_of_isMDissipative_and_neg {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {A : X →ₗ.[ℝ] X}
    (hdense : Dense (A.domain : Set X)) (hA : IsMDissipative A) (hnegA : IsMDissipative (-A)) :
    ∃ U : StronglyContinuousGroup X, U.generator = A ∧ U.IsIsometric := by
  have hdense_neg : Dense ((-A).domain : Set X) := by rwa [LinearPMap.neg_domain]
  let S : ContractionSemigroup X := hA.yosidaLimitSemigroup hdense
  let T : ContractionSemigroup X := hnegA.yosidaLimitSemigroup hdense_neg
  have hS_gen : S.toStronglyContinuousSemigroup.generator = A :=
    hA.yosidaLimitSemigroup_generator hdense
  have hT_gen : T.toStronglyContinuousSemigroup.generator =
      -S.toStronglyContinuousSemigroup.generator := by
    rw [hS_gen]
    exact hnegA.yosidaLimitSemigroup_generator hdense_neg
  have hST := StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg hT_gen
  have hTS := StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg' hT_gen
  refine ⟨S.toStronglyContinuousSemigroup.toGroupOfInverse
    T.toStronglyContinuousSemigroup hST hTS, ?_,
    StronglyContinuousGroup.isIsometric_toGroupOfInverse_of_contraction S T hST hTS⟩
  rw [StronglyContinuousGroup.generator_def,
    StronglyContinuousSemigroup.toGroupOfInverse_toSemigroup, hS_gen]

end IsometricGroupGeneration

/-! ### 3. Abstract Curtain–Zwart boundary control operators and Fattorini lifting -/

section BoundaryControl

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The homogeneous interior operator `𝒜|_{\ker ℬ}` associated with a maximal operator
`𝒜 : X →ₗ.[ℝ] X` and a boundary operator `ℬ : 𝒜.domain →ₗ[ℝ] U`. -/
def boundaryHomOp (𝒜 : X →ₗ.[ℝ] X) (ℬ : 𝒜.domain →ₗ[ℝ] U) : X →ₗ.[ℝ] X :=
  𝒜.domRestrict (Submodule.map 𝒜.domain.subtype (LinearMap.ker ℬ))

theorem boundaryHomOp_def (𝒜 : X →ₗ.[ℝ] X) (ℬ : 𝒜.domain →ₗ[ℝ] U) :
    boundaryHomOp 𝒜 ℬ = 𝒜.domRestrict (Submodule.map 𝒜.domain.subtype (LinearMap.ker ℬ)) := by
  rw [boundaryHomOp]

/-- Membership in the domain of `boundaryHomOp 𝒜 ℬ` holds iff `x ∈ 𝒜.domain` and `ℬ x = 0`. -/
@[simp, grind =]
theorem mem_domain_boundaryHomOp_iff {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U} {x : X} :
    x ∈ (boundaryHomOp 𝒜 ℬ).domain ↔ ∃ hx : x ∈ 𝒜.domain, ℬ ⟨x, hx⟩ = 0 := by
  rw [boundaryHomOp_def, LinearPMap.domRestrict_domain,
    inf_eq_left.mpr (Submodule.map_subtype_le _ _), Submodule.mem_map]
  exact ⟨fun ⟨⟨_, hy⟩, hker, rfl⟩ ↦ ⟨hy, LinearMap.mem_ker.mp hker⟩,
    fun ⟨hx, h0⟩ ↦ ⟨⟨x, hx⟩, LinearMap.mem_ker.mpr h0, rfl⟩⟩

/-- Every vector in `(boundaryHomOp 𝒜 ℬ).domain` belongs to the maximal domain `𝒜.domain`. -/
theorem mem_domain_of_mem_domain_boundaryHomOp {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    {x : X} (hx : x ∈ (boundaryHomOp 𝒜 ℬ).domain) : x ∈ 𝒜.domain :=
  (mem_domain_boundaryHomOp_iff.mp hx).1

/-- Every vector in `(boundaryHomOp 𝒜 ℬ).domain` satisfies the homogeneous boundary condition
`ℬ x = 0`. -/
theorem boundary_eq_zero_of_mem_domain_boundaryHomOp {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    {x : X} (hx : x ∈ (boundaryHomOp 𝒜 ℬ).domain) :
    ℬ ⟨x, mem_domain_of_mem_domain_boundaryHomOp hx⟩ = 0 :=
  (mem_domain_boundaryHomOp_iff.mp hx).2

/-- On `(boundaryHomOp 𝒜 ℬ).domain`, `boundaryHomOp 𝒜 ℬ` agrees with the maximal operator `𝒜`. -/
@[simp, grind =]
theorem boundaryHomOp_apply {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    (x : (boundaryHomOp 𝒜 ℬ).domain) :
    boundaryHomOp 𝒜 ℬ x = 𝒜 ⟨(x : X), mem_domain_of_mem_domain_boundaryHomOp x.2⟩ :=
  (show boundaryHomOp 𝒜 ℬ ≤ 𝒜 by rw [boundaryHomOp]; exact LinearPMap.domRestrict_le).2 rfl

/-- Curtain–Zwart abstract boundary control property for `(𝒜, ℬ)`:
1. the homogeneous restriction `boundaryHomOp 𝒜 ℬ` generates a strongly continuous semigroup on
   `X`, and
2. there exists a bounded right-inverse lifting `B : U →L[ℝ] X` taking values in `𝒜.domain` such
   that `u ↦ 𝒜 (B u)` defines a bounded linear operator `AB : U →L[ℝ] X` and `ℬ (B u) = u`. -/
def IsBoundaryControlOperator (𝒜 : X →ₗ.[ℝ] X) (ℬ : 𝒜.domain →ₗ[ℝ] U) : Prop :=
  (∃ S : StronglyContinuousSemigroup X, S.generator = boundaryHomOp 𝒜 ℬ) ∧
    ∃ (B : U →L[ℝ] X) (AB : U →L[ℝ] X),
      ∀ u : U, ∃ hBu : B u ∈ 𝒜.domain, 𝒜 ⟨B u, hBu⟩ = AB u ∧ ℬ ⟨B u, hBu⟩ = u

theorem isBoundaryControlOperator_def (𝒜 : X →ₗ.[ℝ] X) (ℬ : 𝒜.domain →ₗ[ℝ] U) :
    IsBoundaryControlOperator 𝒜 ℬ =
      ((∃ S : StronglyContinuousSemigroup X, S.generator = boundaryHomOp 𝒜 ℬ) ∧
        ∃ (B : U →L[ℝ] X) (AB : U →L[ℝ] X),
          ∀ u : U, ∃ hBu : B u ∈ 𝒜.domain, 𝒜 ⟨B u, hBu⟩ = AB u ∧ ℬ ⟨B u, hBu⟩ = u) := by
  rw [IsBoundaryControlOperator]

@[simp, grind =]
theorem isBoundaryControlOperator_iff {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U} :
    IsBoundaryControlOperator 𝒜 ℬ ↔
      (∃ S : StronglyContinuousSemigroup X, S.generator = boundaryHomOp 𝒜 ℬ) ∧
        ∃ (B : U →L[ℝ] X) (AB : U →L[ℝ] X),
          ∀ u : U, ∃ hBu : B u ∈ 𝒜.domain, 𝒜 ⟨B u, hBu⟩ = AB u ∧ ℬ ⟨B u, hBu⟩ = u := Iff.rfl

/-- Chosen homogeneous strongly continuous semigroup of an abstract boundary control operator. -/
def IsBoundaryControlOperator.semigroup {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    (h : IsBoundaryControlOperator 𝒜 ℬ) : StronglyContinuousSemigroup X :=
  h.1.choose

/-- The infinitesimal generator of `h.semigroup` equals `boundaryHomOp 𝒜 ℬ`. -/
@[simp]
theorem IsBoundaryControlOperator.semigroup_generator {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    (h : IsBoundaryControlOperator 𝒜 ℬ) : h.semigroup.generator = boundaryHomOp 𝒜 ℬ :=
  h.1.choose_spec

/-- Chosen bounded Fattorini lifting operator `B : U →L[ℝ] X`. -/
def IsBoundaryControlOperator.liftOp {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    (h : IsBoundaryControlOperator 𝒜 ℬ) : U →L[ℝ] X :=
  h.2.choose

/-- Chosen bounded operator `AB : U →L[ℝ] X` representing `𝒜 ∘ B`. -/
def IsBoundaryControlOperator.liftImageOp {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    (h : IsBoundaryControlOperator 𝒜 ℬ) : U →L[ℝ] X :=
  h.2.choose_spec.choose

/-- Every lifted input vector `h.liftOp u` belongs to the maximal domain `𝒜.domain`. -/
theorem IsBoundaryControlOperator.liftOp_mem_domain {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    (h : IsBoundaryControlOperator 𝒜 ℬ) (u : U) : h.liftOp u ∈ 𝒜.domain :=
  (h.2.choose_spec.choose_spec u).choose

/-- Applying `𝒜` to `h.liftOp u` yields the bounded image `h.liftImageOp u`. -/
@[simp]
theorem IsBoundaryControlOperator.map_liftOp {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    (h : IsBoundaryControlOperator 𝒜 ℬ) (u : U) :
    𝒜 ⟨h.liftOp u, h.liftOp_mem_domain u⟩ = h.liftImageOp u :=
  (h.2.choose_spec.choose_spec u).choose_spec.1

/-- The Fattorini lifting `h.liftOp` is a right inverse to the boundary map `ℬ`. -/
@[simp]
theorem IsBoundaryControlOperator.boundary_liftOp {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    (h : IsBoundaryControlOperator 𝒜 ℬ) (u : U) :
    ℬ ⟨h.liftOp u, h.liftOp_mem_domain u⟩ = u :=
  (h.2.choose_spec.choose_spec u).choose_spec.2

/-- A classical trajectory on `[0, ∞)` of the boundary control problem `x'(t) = 𝒜 x(t)`,
`ℬ x(t) = u(t)`, `x(0) = x₀`. -/
def IsBoundaryClassicalSolution (𝒜 : X →ₗ.[ℝ] X) (ℬ : 𝒜.domain →ₗ[ℝ] U)
    (x₀ : X) (u : ℝ → U) (x : ℝ → X) : Prop :=
  x 0 = x₀ ∧ ∃ x' : ℝ → X, ContinuousOn x' (Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t → ∃ hxt : x t ∈ 𝒜.domain,
      ℬ ⟨x t, hxt⟩ = u t ∧ HasDerivWithinAt x (x' t) (Ici 0) t ∧ x' t = 𝒜 ⟨x t, hxt⟩

theorem isBoundaryClassicalSolution_def (𝒜 : X →ₗ.[ℝ] X) (ℬ : 𝒜.domain →ₗ[ℝ] U)
    (x₀ : X) (u : ℝ → U) (x : ℝ → X) :
    IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x =
      (x 0 = x₀ ∧ ∃ x' : ℝ → X, ContinuousOn x' (Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → ∃ hxt : x t ∈ 𝒜.domain,
          ℬ ⟨x t, hxt⟩ = u t ∧ HasDerivWithinAt x (x' t) (Ici 0) t ∧ x' t = 𝒜 ⟨x t, hxt⟩) := by
  rw [IsBoundaryClassicalSolution]

@[simp, grind =]
theorem isBoundaryClassicalSolution_iff {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    {x₀ : X} {u : ℝ → U} {x : ℝ → X} :
    IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x ↔
      x 0 = x₀ ∧ ∃ x' : ℝ → X, ContinuousOn x' (Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → ∃ hxt : x t ∈ 𝒜.domain,
          ℬ ⟨x t, hxt⟩ = u t ∧ HasDerivWithinAt x (x' t) (Ici 0) t ∧ x' t = 𝒜 ⟨x t, hxt⟩ := Iff.rfl

/-- Initial-state evaluation for a classical boundary control trajectory. -/
theorem IsBoundaryClassicalSolution.apply_zero {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    {x₀ : X} {u : ℝ → U} {x : ℝ → X} (hx : IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x) :
    x 0 = x₀ := hx.1

/-- Domain membership at `t ≥ 0` for a classical boundary control trajectory. -/
theorem IsBoundaryClassicalSolution.mem_domain {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    {x₀ : X} {u : ℝ → U} {x : ℝ → X} (hx : IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ 𝒜.domain :=
  (hx.2.choose_spec.2 t ht).choose

/-- Boundary condition `ℬ (x t) = u t` at `t ≥ 0` for a classical boundary control trajectory. -/
theorem IsBoundaryClassicalSolution.boundary_eq {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    {x₀ : X} {u : ℝ → U} {x : ℝ → X} (hx : IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x)
    {t : ℝ} (ht : 0 ≤ t) : ℬ ⟨x t, hx.mem_domain ht⟩ = u t :=
  (hx.2.choose_spec.2 t ht).choose_spec.1

/-- Right derivative `x'(t) = 𝒜 (x t)` within `[0, ∞)` for a classical boundary control
trajectory. -/
theorem IsBoundaryClassicalSolution.hasDerivWithinAt {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    {x₀ : X} {u : ℝ → U} {x : ℝ → X} (hx : IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (𝒜 ⟨x t, hx.mem_domain ht⟩) (Ici 0) t := by
  obtain ⟨_, _, hd, heq⟩ := hx.2.choose_spec.2 t ht
  rwa [heq] at hd

/-- Existence of a continuous curve `x'` on `[0, ∞)` representing `𝒜 (x t)` along a classical
boundary control trajectory. -/
theorem IsBoundaryClassicalSolution.exists_continuousOn_map {𝒜 : X →ₗ.[ℝ] X}
    {ℬ : 𝒜.domain →ₗ[ℝ] U} {x₀ : X} {u : ℝ → U} {x : ℝ → X}
    (hx : IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x) :
    ∃ x' : ℝ → X, ContinuousOn x' (Ici 0) ∧
      ∀ (t : ℝ) (ht : 0 ≤ t), 𝒜 ⟨x t, hx.mem_domain ht⟩ = x' t :=
  ⟨hx.2.choose, hx.2.choose_spec.1, fun t ht ↦ (hx.2.choose_spec.2 t ht).choose_spec.2.2.symm⟩

/-- Continuity on `[0, ∞)` of a classical boundary control trajectory. -/
theorem IsBoundaryClassicalSolution.continuousOn {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    {x₀ : X} {u : ℝ → U} {x : ℝ → X} (hx : IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x) :
    ContinuousOn x (Ici 0) :=
  fun _ ht ↦ (hx.hasDerivWithinAt ht).continuousWithinAt

/-- Necessity of compatibility at `t = 0`: any classical boundary control trajectory requires
`x₀ ∈ 𝒜.domain` and `ℬ x₀ = u 0`. -/
theorem IsBoundaryClassicalSolution.boundary_zero_eq {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    {x₀ : X} {u : ℝ → U} {x : ℝ → X} (hx : IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x) :
    ∃ hx₀ : x₀ ∈ 𝒜.domain, ℬ ⟨x₀, hx₀⟩ = u 0 :=
  ⟨hx.apply_zero ▸ hx.mem_domain le_rfl,
    (congrArg ℬ (Subtype.ext hx.apply_zero.symm)).trans (hx.boundary_eq le_rfl)⟩

/-- Sharpness of compatibility at `t = 0`: if `x₀ ∈ 𝒜.domain` violates `ℬ x₀ = u 0`, no classical
boundary control trajectory exists. -/
theorem not_exists_isBoundaryClassicalSolution_of_boundary_ne {𝒜 : X →ₗ.[ℝ] X}
    {ℬ : 𝒜.domain →ₗ[ℝ] U} {x₀ : X} (hx₀ : x₀ ∈ 𝒜.domain) {u : ℝ → U}
    (hne : ℬ ⟨x₀, hx₀⟩ ≠ u 0) :
    ¬ ∃ x : ℝ → X, IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x := by
  rintro ⟨x, hx⟩
  obtain ⟨_, h0⟩ := hx.boundary_zero_eq
  exact hne h0

/-- Fattorini's lifted trajectory `x(t) = v(t) + B (u t)` where `v` is the Duhamel trajectory of
the homogeneous semigroup for forcing `t ↦ (𝒜 B)(u t) - B(u' t)` and initial state
`x₀ - B(u 0)`. -/
def IsBoundaryControlOperator.fattoriniTrajectory {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    (h : IsBoundaryControlOperator 𝒜 ℬ) (x₀ : X) (u u' : ℝ → U) (t : ℝ) : X :=
  h.semigroup.duhamel (fun s ↦ h.liftImageOp (u s) - h.liftOp (u' s)) (x₀ - h.liftOp (u 0)) t +
    h.liftOp (u t)

theorem IsBoundaryControlOperator.fattoriniTrajectory_def {𝒜 : X →ₗ.[ℝ] X}
    {ℬ : 𝒜.domain →ₗ[ℝ] U} (h : IsBoundaryControlOperator 𝒜 ℬ) (x₀ : X) (u u' : ℝ → U) (t : ℝ) :
    h.fattoriniTrajectory x₀ u u' t =
      h.semigroup.duhamel (fun s ↦ h.liftImageOp (u s) - h.liftOp (u' s)) (x₀ - h.liftOp (u 0)) t +
        h.liftOp (u t) := by
  rw [fattoriniTrajectory]

/-- Subtracting `B(u t)` from any classical boundary control trajectory under `C¹` boundary input
produces a classical inhomogeneous trajectory of the homogeneous generator `boundaryHomOp 𝒜 ℬ`. -/
theorem IsBoundaryClassicalSolution.isInhomogeneousClassicalSolution_sub_liftOp
    {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U} (h : IsBoundaryControlOperator 𝒜 ℬ)
    {x₀ : X} {u u' : ℝ → U} {x : ℝ → X} (hx : IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x)
    (hu'_cont : ContinuousOn u' (Ici 0))
    (hu_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (u' t) (Ici 0) t) :
    IsInhomogeneousClassicalSolution h.semigroup.generator
      (fun s ↦ h.liftImageOp (u s) - h.liftOp (u' s)) (x₀ - h.liftOp (u 0))
      (fun s ↦ x s - h.liftOp (u s)) := by
  obtain ⟨hx0, x', hx'_cont, hx_d⟩ := isBoundaryClassicalSolution_iff.mp hx
  rw [isInhomogeneousClassicalSolution_iff]
  refine ⟨by simp [hx0], fun s ↦ x' s - h.liftOp (u' s),
    hx'_cont.sub (h.liftOp.continuous.comp_continuousOn hu'_cont), fun t ht ↦ ?_⟩
  obtain ⟨hxt, hbt, hxd, hxeq⟩ := hx_d t ht
  have hsub_dom : x t - h.liftOp (u t) ∈ 𝒜.domain :=
    𝒜.domain.sub_mem hxt (h.liftOp_mem_domain (u t))
  have hsub_hom : x t - h.liftOp (u t) ∈ h.semigroup.generator.domain := by
    rw [h.semigroup_generator, mem_domain_boundaryHomOp_iff]
    refine ⟨hsub_dom, ?_⟩
    have hmk : (⟨x t - h.liftOp (u t), hsub_dom⟩ : 𝒜.domain) =
        ⟨x t, hxt⟩ - ⟨h.liftOp (u t), h.liftOp_mem_domain (u t)⟩ := Subtype.ext rfl
    rw [hmk, map_sub, hbt, h.boundary_liftOp, sub_self]
  refine ⟨hsub_hom, hxd.sub (h.liftOp.hasFDerivAt.comp_hasDerivWithinAt t (hu_deriv t ht)), ?_⟩
  have hhom_mem : x t - h.liftOp (u t) ∈ (boundaryHomOp 𝒜 ℬ).domain :=
    h.semigroup_generator ▸ hsub_hom
  have hgen_eq : h.semigroup.generator ⟨x t - h.liftOp (u t), hsub_hom⟩ =
      𝒜 ⟨x t - h.liftOp (u t), hsub_dom⟩ :=
    (LinearPMap.congr_fun h.semigroup_generator hsub_hom hhom_mem).trans
      (boundaryHomOp_apply ⟨x t - h.liftOp (u t), hhom_mem⟩)
  have hmk : (⟨x t - h.liftOp (u t), hsub_dom⟩ : 𝒜.domain) =
      ⟨x t, hxt⟩ - ⟨h.liftOp (u t), h.liftOp_mem_domain (u t)⟩ := Subtype.ext rfl
  dsimp only
  rw [hgen_eq, hmk, 𝒜.map_sub, h.map_liftOp, hxeq]
  abel

/-- Uniqueness of classical boundary control trajectories on `[0, ∞)` under continuously
right-differentiable inputs `u`. -/
theorem IsBoundaryClassicalSolution.unique [CompleteSpace X]
    {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U} (h : IsBoundaryControlOperator 𝒜 ℬ)
    {x₀ : X} {u u' : ℝ → U} {x₁ x₂ : ℝ → X}
    (hx₁ : IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x₁)
    (hx₂ : IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x₂)
    (hu'_cont : ContinuousOn u' (Ici 0))
    (hu_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (u' t) (Ici 0) t) :
    EqOn x₁ x₂ (Ici 0) := fun t ht ↦ by
  have hv := (hx₁.isInhomogeneousClassicalSolution_sub_liftOp h hu'_cont hu_deriv).unique
    (hx₂.isInhomogeneousClassicalSolution_sub_liftOp h hu'_cont hu_deriv) ht
  exact sub_left_inj.mp hv

/-- **Curtain–Zwart classical well-posedness via Fattorini lifting**: on a real Banach space `X`,
if `(𝒜, ℬ)` is an abstract boundary control operator, `x₀ ∈ 𝒜.domain`, `u` has first and second
right derivatives `u', u''` on `[0, ∞)` with `u''` continuous on `[0, ∞)`, and the compatibility
condition `ℬ x₀ = u 0` holds, then `h.fattoriniTrajectory x₀ u u'` is a classical trajectory of
`x'(t) = 𝒜 x(t)`, `ℬ x(t) = u(t)`, `x(0) = x₀`. -/
theorem IsBoundaryControlOperator.isBoundaryClassicalSolution_fattoriniTrajectory [CompleteSpace X]
    {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U} (h : IsBoundaryControlOperator 𝒜 ℬ)
    {x₀ : X} (hx₀ : x₀ ∈ 𝒜.domain) {u u' u'' : ℝ → U}
    (hu_compat : ℬ ⟨x₀, hx₀⟩ = u 0)
    (hu_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu'_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u' (u'' t) (Ici 0) t)
    (hu''_cont : ContinuousOn u'' (Ici 0)) :
    IsBoundaryClassicalSolution 𝒜 ℬ x₀ u (h.fattoriniTrajectory x₀ u u') := by
  let f : ℝ → X := fun s ↦ h.liftImageOp (u s) - h.liftOp (u' s)
  let f' : ℝ → X := fun s ↦ h.liftImageOp (u' s) - h.liftOp (u'' s)
  have hu'_cont : ContinuousOn u' (Ici 0) := fun t ht ↦ (hu'_deriv t ht).continuousWithinAt
  have hf'_cont : ContinuousOn f' (Ici 0) :=
    (h.liftImageOp.continuous.comp_continuousOn hu'_cont).sub
      (h.liftOp.continuous.comp_continuousOn hu''_cont)
  have hf_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t := fun t ht ↦
    (h.liftImageOp.hasFDerivAt.comp_hasDerivWithinAt t (hu_deriv t ht)).sub
      (h.liftOp.hasFDerivAt.comp_hasDerivWithinAt t (hu'_deriv t ht))
  have hv₀_dom : x₀ - h.liftOp (u 0) ∈ h.semigroup.domain := by
    rw [← h.semigroup.generator_domain, h.semigroup_generator, mem_domain_boundaryHomOp_iff]
    have hsub : x₀ - h.liftOp (u 0) ∈ 𝒜.domain :=
      𝒜.domain.sub_mem hx₀ (h.liftOp_mem_domain (u 0))
    refine ⟨hsub, ?_⟩
    have hmk : (⟨x₀ - h.liftOp (u 0), hsub⟩ : 𝒜.domain) =
        ⟨x₀, hx₀⟩ - ⟨h.liftOp (u 0), h.liftOp_mem_domain (u 0)⟩ := Subtype.ext rfl
    rw [hmk, map_sub, hu_compat, h.boundary_liftOp, sub_self]
  obtain ⟨hv0, v', hv'_cont, hv_d⟩ := isInhomogeneousClassicalSolution_iff.mp
    (h.semigroup.isInhomogeneousClassicalSolution_duhamel_of_deriv hv₀_dom hf'_cont hf_deriv)
  rw [isBoundaryClassicalSolution_iff]
  refine ⟨?_, fun s ↦ v' s + h.liftOp (u' s),
    hv'_cont.add (h.liftOp.continuous.comp_continuousOn hu'_cont), fun t ht ↦ ?_⟩
  · simp [fattoriniTrajectory_def]
  · obtain ⟨hvt, hvd, hveq⟩ := hv_d t ht
    have hvt_hom : h.semigroup.duhamel f (x₀ - h.liftOp (u 0)) t ∈ (boundaryHomOp 𝒜 ℬ).domain :=
      h.semigroup_generator ▸ hvt
    have hvt_dom : h.semigroup.duhamel f (x₀ - h.liftOp (u 0)) t ∈ 𝒜.domain :=
      mem_domain_of_mem_domain_boundaryHomOp hvt_hom
    have hxt_dom : h.fattoriniTrajectory x₀ u u' t ∈ 𝒜.domain :=
      𝒜.domain.add_mem hvt_dom (h.liftOp_mem_domain (u t))
    refine ⟨hxt_dom, ?_,
      hvd.add (h.liftOp.hasFDerivAt.comp_hasDerivWithinAt t (hu_deriv t ht)), ?_⟩
    · have hmk : (⟨h.fattoriniTrajectory x₀ u u' t, hxt_dom⟩ : 𝒜.domain) =
          ⟨_, hvt_dom⟩ + ⟨h.liftOp (u t), h.liftOp_mem_domain (u t)⟩ := Subtype.ext rfl
      rw [hmk, map_add, boundary_eq_zero_of_mem_domain_boundaryHomOp hvt_hom,
        h.boundary_liftOp, zero_add]
    · have hgen_eq : h.semigroup.generator ⟨_, hvt⟩ = 𝒜 ⟨_, hvt_dom⟩ :=
        (LinearPMap.congr_fun h.semigroup_generator hvt hvt_hom).trans
          (boundaryHomOp_apply ⟨_, hvt_hom⟩)
      have hmk : (⟨h.fattoriniTrajectory x₀ u u' t, hxt_dom⟩ : 𝒜.domain) =
          ⟨_, hvt_dom⟩ + ⟨h.liftOp (u t), h.liftOp_mem_domain (u t)⟩ := Subtype.ext rfl
      dsimp only
      rw [hveq, hgen_eq, hmk, 𝒜.map_add, h.map_liftOp]
      dsimp only [f]
      abel

/-- Existence and uniqueness of classical trajectories on `[0, ∞)` for an abstract boundary control
operator under compatible initial data and twice continuously right-differentiable inputs. -/
theorem IsBoundaryControlOperator.exists_isBoundaryClassicalSolution [CompleteSpace X]
    {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U} (h : IsBoundaryControlOperator 𝒜 ℬ)
    {x₀ : X} (hx₀ : x₀ ∈ 𝒜.domain) {u u' u'' : ℝ → U}
    (hu_compat : ℬ ⟨x₀, hx₀⟩ = u 0)
    (hu_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (u' t) (Ici 0) t)
    (hu'_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u' (u'' t) (Ici 0) t)
    (hu''_cont : ContinuousOn u'' (Ici 0)) :
    ∃ x : ℝ → X, IsBoundaryClassicalSolution 𝒜 ℬ x₀ u x ∧
      ∀ y : ℝ → X, IsBoundaryClassicalSolution 𝒜 ℬ x₀ u y → EqOn y x (Ici 0) :=
  ⟨h.fattoriniTrajectory x₀ u u',
    h.isBoundaryClassicalSolution_fattoriniTrajectory hx₀ hu_compat hu_deriv hu'_deriv hu''_cont,
    fun _ hy ↦ hy.unique h
      (h.isBoundaryClassicalSolution_fattoriniTrajectory hx₀ hu_compat hu_deriv hu'_deriv hu''_cont)
      (fun t ht ↦ (hu'_deriv t ht).continuousWithinAt) hu_deriv⟩

/-- Unboundedness of nontrivial boundary trace operators: on a Banach space `X`, if `(𝒜, ℬ)` is an
abstract boundary control operator with `Nontrivial U`, then `ℬ` admits no continuous linear
extension `L : X →L[ℝ] U` to all of `X`, since `\ker ℬ` is dense in `X` yet `ℬ` is surjective. -/
theorem not_exists_continuousLinearMap_ext_of_isBoundaryControlOperator [CompleteSpace X]
    [Nontrivial U] {𝒜 : X →ₗ.[ℝ] X} {ℬ : 𝒜.domain →ₗ[ℝ] U}
    (h : IsBoundaryControlOperator 𝒜 ℬ) :
    ¬ ∃ L : X →L[ℝ] U, ∀ x : 𝒜.domain, L (x : X) = ℬ x := by
  rintro ⟨L, hL⟩
  have hdense : Dense ((boundaryHomOp 𝒜 ℬ).domain : Set X) := by
    rw [← h.semigroup_generator, h.semigroup.generator_domain]
    exact h.semigroup.dense_domain
  have hzero_on : EqOn L 0 ((boundaryHomOp 𝒜 ℬ).domain : Set X) := fun x hx ↦ by
    have hx_dom := mem_domain_of_mem_domain_boundaryHomOp hx
    exact (hL ⟨x, hx_dom⟩).trans (boundary_eq_zero_of_mem_domain_boundaryHomOp hx)
  have hL0 : ∀ x : X, L x = 0 := fun x ↦ by
    have heq := Continuous.ext_on hdense L.continuous continuous_const hzero_on
    exact congrFun heq x
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  have h1 : L (h.liftOp u) = u :=
    (hL ⟨h.liftOp u, h.liftOp_mem_domain u⟩).trans (h.boundary_liftOp u)
  exact hu (h1.symm.trans (hL0 (h.liftOp u)))

/-- General rank-one Dirichlet boundary extension: for any strongly continuous semigroup `S₀` on a
real normed space `X` and any vector `d₀ ∉ S₀.domain`, extending `S₀.generator` by `0` along
`ℝ ∙ d₀` with scalar boundary coordinate `ℬ(x₀ + c • d₀) = c` yields a nontrivial abstract boundary
control operator `(𝒜, ℬ)` with lifting `B c = c • d₀`. -/
theorem exists_isBoundaryControlOperator_of_not_mem_domain
    (S₀ : StronglyContinuousSemigroup X) {d₀ : X} (hd₀ : d₀ ∉ S₀.domain) :
    ∃ (𝒜 : X →ₗ.[ℝ] X) (ℬ : 𝒜.domain →ₗ[ℝ] ℝ),
      IsBoundaryControlOperator 𝒜 ℬ ∧
      d₀ ∈ 𝒜.domain ∧ ∀ hd : d₀ ∈ 𝒜.domain, ℬ ⟨d₀, hd⟩ = 1 := by
  have hd₀_gen : d₀ ∉ S₀.generator.domain := by rwa [S₀.generator_domain]
  have hdisj : Disjoint S₀.generator.domain (Submodule.span ℝ {d₀}) := by
    rw [disjoint_iff_inf_le]
    intro x ⟨hxA, hxd⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxd
    by_cases hc : c = 0
    · simp [hc]
    · exact False.elim (hd₀_gen (by simpa [hc] using S₀.generator.domain.smul_mem c⁻¹ hxA))
  let eSpan : ℝ ≃ₗ[ℝ] Submodule.span ℝ {d₀} :=
    LinearEquiv.toSpanNonzeroSingleton ℝ X d₀ (fun h0 ↦ hd₀ (h0 ▸ S₀.domain.zero_mem))
  let D : Submodule ℝ X := S₀.generator.domain ⊔ Submodule.span ℝ {d₀}
  let cop : (S₀.generator.domain × Submodule.span ℝ {d₀}) →ₗ[ℝ] D :=
    (S₀.generator.domain.inclusion le_sup_left).coprod
      ((Submodule.span ℝ {d₀}).inclusion le_sup_right)
  have hcop_val : ∀ p : S₀.generator.domain × Submodule.span ℝ {d₀},
      (cop p : X) = (p.1 : X) + (p.2 : X) := fun _ ↦ rfl
  let pEquiv : (S₀.generator.domain × Submodule.span ℝ {d₀}) ≃ₗ[ℝ] D :=
    LinearEquiv.ofBijective cop
      ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ by
        have hsub : (x₁ - x₂ : X) = (y₂ - y₁ : X) := by
          have hv : (x₁ : X) + (y₁ : X) = (x₂ : X) + (y₂ : X) := congrArg Subtype.val h
          calc (x₁ : X) - (x₂ : X) = ((x₁ : X) + (y₁ : X)) - (x₂ : X) - (y₁ : X) := by abel
            _ = ((x₂ : X) + (y₂ : X)) - (x₂ : X) - (y₁ : X) := by rw [hv]
            _ = (y₂ : X) - (y₁ : X) := by abel
        have hmem : (x₁ - x₂ : X) ∈ S₀.generator.domain ⊓ Submodule.span ℝ {d₀} :=
          ⟨(x₁ - x₂).2, hsub ▸ (y₂ - y₁).2⟩
        have hx0 : (x₁ - x₂ : X) = 0 := (Submodule.mem_bot ℝ).mp (hdisj.le_bot hmem)
        have hy0 : (y₂ - y₁ : X) = 0 := hsub.symm.trans hx0
        exact Prod.ext (Subtype.ext (sub_eq_zero.mp hx0))
          (Subtype.ext (sub_eq_zero.mp hy0).symm),
       fun ⟨z, hz⟩ ↦ by
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext rfl⟩⟩
  let 𝒜 : X →ₗ.[ℝ] X := LinearPMap.mk D
    ((S₀.generator.toFun.comp (LinearMap.fst ℝ S₀.generator.domain (Submodule.span ℝ {d₀}))).comp
      pEquiv.symm.toLinearMap)
  let ℬ : 𝒜.domain →ₗ[ℝ] ℝ :=
    (eSpan.symm.toLinearMap.comp
      (LinearMap.snd ℝ S₀.generator.domain (Submodule.span ℝ {d₀}))).comp
      pEquiv.symm.toLinearMap
  have hp_inl : ∀ x : S₀.generator.domain,
      pEquiv.symm ⟨(x : X), Submodule.mem_sup_left x.2⟩ = (x, 0) := fun x ↦
    pEquiv.injective <| Subtype.ext <| by
      rw [pEquiv.apply_symm_apply]
      change (x : X) = (cop (x, 0) : X)
      simp [hcop_val]
  have hp_inr : ∀ c : ℝ,
      pEquiv.symm ⟨c • d₀, Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)⟩ =
        (0, eSpan c) := fun c ↦
    pEquiv.injective <| Subtype.ext <| by
      rw [pEquiv.apply_symm_apply]
      change c • d₀ = (cop (0, eSpan c) : X)
      simp [hcop_val, eSpan]
  have hhom : boundaryHomOp 𝒜 ℬ = S₀.generator := by
    refine LinearPMap.ext ?_ ?_
    · ext x
      rw [mem_domain_boundaryHomOp_iff]
      refine ⟨fun ⟨hxD, hBx⟩ ↦ ?_, fun hxA ↦ ?_⟩
      · set pair := pEquiv.symm ⟨x, hxD⟩
        have hc0 : eSpan.symm pair.2 = 0 := hBx
        have hp2 : pair.2 = 0 := eSpan.symm.injective (hc0.trans (map_zero _).symm)
        have hx_eq : (⟨x, hxD⟩ : D) = pEquiv (pair.1, 0) := by
          rw [← hp2, Prod.mk.eta, pEquiv.apply_symm_apply]
        have hval : x = (pair.1 : X) :=
          (congrArg Subtype.val hx_eq).trans <| by
            change (cop (pair.1, 0) : X) = (pair.1 : X)
            simp [hcop_val]
        exact hval ▸ pair.1.2
      · refine ⟨Submodule.mem_sup_left hxA, ?_⟩
        simp [ℬ, hp_inl ⟨x, hxA⟩]
    · intro x hx₁ hx₂
      rw [boundaryHomOp_apply]
      have hmk : (⟨x, mem_domain_of_mem_domain_boundaryHomOp hx₁⟩ : 𝒜.domain) =
          ⟨x, Submodule.mem_sup_left hx₂⟩ := Subtype.ext rfl
      rw [hmk]
      simp [𝒜, hp_inl ⟨x, hx₂⟩]
  let B : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight d₀
  have hB_dom : ∀ c : ℝ, B c ∈ 𝒜.domain := fun c ↦
    Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
  refine ⟨𝒜, ℬ, ⟨⟨S₀, hhom.symm⟩, B, 0, fun c ↦ ⟨hB_dom c, ?_, ?_⟩⟩,
    by simpa [B] using hB_dom 1, fun hd ↦ ?_⟩
  · simp [𝒜, B, hp_inr c]
  · simp [ℬ, B, hp_inr c]
  · have hmk : (⟨d₀, hd⟩ : 𝒜.domain) =
        ⟨(1 : ℝ) • d₀, Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)⟩ :=
      Subtype.ext (one_smul ℝ d₀).symm
    rw [congrArg ℬ hmk]
    change eSpan.symm (pEquiv.symm ⟨(1 : ℝ) • d₀, _⟩).2 = 1
    rw [hp_inr 1]
    simp

end BoundaryControl

end OperatorSemigroup

end
