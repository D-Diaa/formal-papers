/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SectorialCalculus.HyperbolicSplitting
public import TauCeti.Analysis.Semigroups.Group.Generator

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Exponential Dichotomy and Hyperbolic Semigroup Splitting for Real Sectorial Operators

Develops the semigroup invariance, backward group extension on the left spectral subspace,
sectoriality and spectral-gap decay of the complementary operator, and the exponential dichotomy
theorem for real sectorial operators (Henry [1981, §1.5]).

## Main declarations

* `LinearPMap.IsRealSectorial.semigroup_comm_realRieszProjection`,
  `LinearPMap.IsRealSectorial.semigroup_mapsTo_range_realRieszProjection`,
  `LinearPMap.IsRealSectorial.semigroup_mapsTo_ker_realRieszProjection`: commutation of the real
  analytic semigroup with real rectangle Riesz projections and invariance of the spectral range and
  kernel.
* `LinearPMap.completeSpace_range_realRieszProjection`,
  `LinearPMap.completeSpace_ker_realRieszProjection`, `LinearPMap.leftGroup`,
  `LinearPMap.leftGroup_hasDerivAt`, `LinearPMap.IsRealSectorial.coe_exp_neg_smul_realPartOnRange`,
  `LinearPMap.norm_exp_neg_smul_realPartOnRange_le_of_le_re`,
  `LinearPMap.norm_exp_neg_smul_realPartOnRange_le_of_lt_re`: completeness of the split subspaces,
  extension of the restricted semigroup to a strongly continuous group for all real times, and
  backward exponential bounds for `t ≤ 0`.
* `LinearPMap.isShiftedRealSectorial_partKer`, `LinearPMap.isRealSectorial_partKer`,
  `LinearPMap.IsRealSectorial.isShiftedRealSectorial_neg_of_le_re`,
  `LinearPMap.IsRealSectorial.norm_semigroup_realOperator_le_exp_neg_of_le_re`,
  `LinearPMap.IsRealSectorial.exists_le_re_of_lt_re`,
  `LinearPMap.IsRealSectorial.norm_semigroup_realOperator_le_exp_neg_of_lt_re`,
  `LinearPMap.IsRealSectorial.coe_partKer_semigroup_realOperator`: transfer of real sectoriality to
  the complementary kernel part, spectral-gap shifting, and forward exponential decay for `t ≥ 0`.
* `LinearPMap.IsRealSectorial.exponential_dichotomy_of_le_re`,
  `LinearPMap.IsRealSectorial.exponential_dichotomy_of_lt_re`: combined exponential dichotomy
  theorems for non-strict and strict spectral gaps.
* `LinearPMap.diagNegOneOneRealPMap`, `LinearPMap.isShiftedRealSectorial_diagNegOneOneRealPMap`,
  `LinearPMap.spectrum_complexify_diagNegOneOneRealPMap`,
  `LinearPMap.diagNegOneOneRealPMap_dichotomy_witness`: explicit two-dimensional hyperbolic
  witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* D. Henry, *Geometric Theory of Semilinear Parabolic Equations*, LNM 840, Springer, 1981, §1.5.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval NNReal Real

namespace LinearPMap

open TauCeti TauCeti.Complexification TauCeti.Semigroups

/-- Continuous real linear endomorphisms of any submodule `s` of a real normed space form a
topological ring. -/
theorem instIsTopologicalRingRealSubmoduleEnd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ E) :
    @IsTopologicalRing (s →L[ℝ] s) ContinuousLinearMap.topologicalSpace
      (@NonAssocRing.toNonUnitalNonAssocRing _
        (@Ring.toNonAssocRing _ ContinuousLinearMap.ring)) :=
  let _ : NormedSpace ℝ s := Submodule.normedSpace s
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (@SeminormedRing.toNonUnitalSeminormedRing _ ContinuousLinearMap.toSeminormedRing)

attribute [scoped instance] instIsTopologicalRingRealSubmoduleEnd

/-! ### 1. Semigroup invariance under the real Riesz projection -/

section SemigroupSplitting

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma semigroup_comm_realRieszProjection_nnreal {A : X →ₗ.[ℝ] X}
    (hA : A.IsRealSectorial) {r₁ r₂ h : ℝ} (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (t : ℝ≥0) (x : X) :
    hA.semigroup t (A.realRieszProjection r₁ r₂ h x) =
      A.realRieszProjection r₁ r₂ h (hA.semigroup t x) := by
  let P₁ := A.realRieszProjection r₁ r₂ h
  have hP := isInvariantIdempotent_realRieszProjection hr hh hfr
  let J : X →L[ℝ] X := (2 : ℝ) • P₁ - ContinuousLinearMap.id ℝ X
  have hJJ : ∀ u : X, J (J u) = u := fun u ↦ by
    change (2 : ℝ) • P₁ ((2 : ℝ) • P₁ u - u) - ((2 : ℝ) • P₁ u - u) = u
    rw [_root_.map_sub, _root_.map_smul, hP.apply_idempotent]
    module
  let e : X ≃L[ℝ] X := ContinuousLinearEquiv.equivOfInverse J J hJJ hJJ
  have he_apply : ∀ u : X, e u = (2 : ℝ) • P₁ u - u := fun _ ↦ rfl
  let S := hA.semigroup
  have hgen : S.generator = -A := hA.generator_semigroup
  have hdom_fwd : ∀ u : X, u ∈ S.domain → e u ∈ S.domain := fun u hu ↦ by
    rw [← S.generator_domain, hgen, neg_domain] at hu ⊢
    rw [he_apply]
    exact A.domain.sub_mem (A.domain.smul_mem 2 (hP.mem_domain ⟨u, hu⟩)) hu
  have hdom : ∀ u : X, e u ∈ S.domain ↔ u ∈ S.domain := fun u ↦
    ⟨fun heu ↦ by
      have hu := hdom_fwd (e u) heu
      rwa [show e (e u) = u from hJJ u] at hu,
    hdom_fwd u⟩
  have hcomm : ∀ (u : X) (hu : u ∈ S.generator.domain),
      S.generator ⟨e u, by rw [S.generator_domain, hdom, ← S.generator_domain]; exact hu⟩ =
        e (S.generator ⟨u, hu⟩) := fun u hu ↦ by
    have huA : u ∈ A.domain := by rwa [hgen, neg_domain] at hu
    have heuA : e u ∈ A.domain := by
      have heuS := (hdom u).mpr (by rwa [← S.generator_domain])
      rwa [← S.generator_domain, hgen, neg_domain] at heuS
    rw [LinearPMap.congr_fun hgen _ heuA, LinearPMap.congr_fun hgen hu huA]
    change -A ⟨e u, heuA⟩ = e (-A ⟨u, huA⟩)
    have hsub : (⟨e u, heuA⟩ : A.domain) =
        (2 : ℝ) • ⟨P₁ u, hP.mem_domain ⟨u, huA⟩⟩ - ⟨u, huA⟩ := by
      apply Subtype.ext; exact he_apply u
    rw [hsub, A.map_sub, A.map_smul, hP.apply_comm ⟨u, huA⟩, _root_.map_neg, he_apply]
  have hJ_comm := S.map_comm_of_generator_comm e hdom hcomm t x
  change S t (e x) = e (S t x) at hJ_comm
  rw [he_apply, he_apply, _root_.map_sub, _root_.map_smul] at hJ_comm
  have h2 : (2 : ℝ) • S t (P₁ x) = (2 : ℝ) • P₁ (S t x) := by
    calc (2 : ℝ) • S t (P₁ x) = ((2 : ℝ) • S t (P₁ x) - S t x) + S t x := by abel
      _ = ((2 : ℝ) • P₁ (S t x) - S t x) + S t x := by rw [hJ_comm]
      _ = (2 : ℝ) • P₁ (S t x) := by abel
  exact smul_right_injective X two_ne_zero h2

/-- The real analytic semigroup `hA.semigroup` commutes with `A.realRieszProjection r₁ r₂ h`. -/
theorem IsRealSectorial.semigroup_comm_realRieszProjection {A : X →ₗ.[ℝ] X}
    (hA : A.IsRealSectorial) {r₁ r₂ h : ℝ} (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (t : ℝ) :
    (hA.semigroup.realOperator t).comp (A.realRieszProjection r₁ r₂ h) =
      (A.realRieszProjection r₁ r₂ h).comp (hA.semigroup.realOperator t) := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    StronglyContinuousSemigroup.realOperator_def]
  exact semigroup_comm_realRieszProjection_nnreal hA hr hh hfr t.toNNReal x

/-- Pointwise commutation of `hA.semigroup.realOperator t` and `A.realRieszProjection r₁ r₂ h`. -/
theorem IsRealSectorial.semigroup_apply_comm_realRieszProjection {A : X →ₗ.[ℝ] X}
    (hA : A.IsRealSectorial) {r₁ r₂ h : ℝ} (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (t : ℝ) (x : X) :
    hA.semigroup.realOperator t (A.realRieszProjection r₁ r₂ h x) =
      A.realRieszProjection r₁ r₂ h (hA.semigroup.realOperator t x) :=
  DFunLike.congr_fun (hA.semigroup_comm_realRieszProjection hr hh hfr t) x

/-- The real spectral subspace `LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap` is
invariant under `hA.semigroup`. -/
theorem IsRealSectorial.semigroup_mapsTo_range_realRieszProjection {A : X →ₗ.[ℝ] X}
    (hA : A.IsRealSectorial) {r₁ r₂ h : ℝ} (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (t : ℝ) {y : X}
    (hy : y ∈ LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) :
    hA.semigroup.realOperator t y ∈
      LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap := by
  obtain ⟨u, rfl⟩ := hy
  exact ⟨hA.semigroup.realOperator t u,
    (hA.semigroup_apply_comm_realRieszProjection hr hh hfr t u).symm⟩

/-- The complementary subspace `LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap` is
invariant under `hA.semigroup`. -/
theorem IsRealSectorial.semigroup_mapsTo_ker_realRieszProjection {A : X →ₗ.[ℝ] X}
    (hA : A.IsRealSectorial) {r₁ r₂ h : ℝ} (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (t : ℝ) {y : X} (hy : y ∈ LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap) :
    hA.semigroup.realOperator t y ∈
      LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap := by
  change A.realRieszProjection r₁ r₂ h (hA.semigroup.realOperator t y) = 0
  rw [← hA.semigroup_apply_comm_realRieszProjection hr hh hfr t y]
  have hy0 : A.realRieszProjection r₁ r₂ h y = 0 := hy
  rw [hy0, _root_.map_zero]

end SemigroupSplitting

/-! ### 2. Completeness of split subspaces and the backward group on `range P₁` -/

section LeftSpectralGroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The spectral range `LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap` is complete. -/
theorem completeSpace_range_realRieszProjection {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    CompleteSpace (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) := by
  have hP := isInvariantIdempotent_realRieszProjection hr hh hfr
  have hcl : _root_.IsClosed
      (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap : Set X) := by
    have heq : (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap : Set X) =
        {x : X | A.realRieszProjection r₁ r₂ h x = x} := by
      ext x
      exact ⟨fun ⟨u, hu⟩ ↦ by
        have hu' : A.realRieszProjection r₁ r₂ h u = x := hu
        rw [← hu']
        exact hP.apply_idempotent u, fun hx ↦ ⟨x, hx⟩⟩
    rw [heq]
    exact isClosed_eq (A.realRieszProjection r₁ r₂ h).continuous continuous_id
  exact hcl.isComplete.completeSpace_coe

/-- The complementary kernel `LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap` is
complete. -/
theorem completeSpace_ker_realRieszProjection {A : X →ₗ.[ℝ] X} (r₁ r₂ h : ℝ) :
    CompleteSpace (LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap) :=
  (A.realRieszProjection r₁ r₂ h).isClosed_ker.isComplete.completeSpace_coe

/-- The strongly continuous group `t ↦ exp ((-t) • realPartOnRange hr hh hfr)` on the left
spectral subspace `LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap`. -/
def leftGroup {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ} (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    StronglyContinuousGroup (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) :=
  let _ : CompleteSpace (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) :=
    completeSpace_range_realRieszProjection hr hh hfr
  StronglyContinuousGroup.ofBounded (-realPartOnRange hr hh hfr)

/-- Evaluation of `LinearPMap.leftGroup` at `t : ℝ`. -/
@[simp]
theorem leftGroup_apply {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ} (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (t : ℝ) :
    leftGroup hr hh hfr t = NormedSpace.exp ((-t) • realPartOnRange hr hh hfr) := by
  let _ : CompleteSpace (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) :=
    completeSpace_range_realRieszProjection hr hh hfr
  rw [leftGroup, StronglyContinuousGroup.ofBounded_apply, _root_.smul_neg, ← _root_.neg_smul]

/-- The orbit `t ↦ NormedSpace.exp ((-t) • realPartOnRange hr hh hfr) y` solves the linear ODE
`u'(t) = -realPartOnRange hr hh hfr (u(t))` on `ℝ`. -/
theorem leftGroup_hasDerivAt {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ} (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (y : LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • realPartOnRange hr hh hfr) y)
      (-(realPartOnRange hr hh hfr (NormedSpace.exp ((-t) • realPartOnRange hr hh hfr) y))) t := by
  let _ : CompleteSpace (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) :=
    completeSpace_range_realRieszProjection hr hh hfr
  let A₁ := realPartOnRange hr hh hfr
  have hderiv : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-A₁)))
      ((-A₁) * NormedSpace.exp (t • (-A₁))) t :=
    _root_.hasDerivAt_exp_smul_const' (-A₁) t
  have hclm := hderiv.clm_apply (hasDerivAt_const t y)
  rw [ContinuousLinearMap.map_zero, add_zero] at hclm
  simpa only [_root_.smul_neg, ← _root_.neg_smul, _root_.mul_apply_eq_comp, _root_.neg_apply] using
    hclm

private lemma hasDerivWithinAt_subtype_val_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Submodule ℝ E) {f : ℝ → U} {f' : U} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' s t ↔ HasDerivWithinAt (fun u : ℝ ↦ (f u : E)) (f' : E) s t := by
  constructor
  · intro hf
    have h1 := U.subtypeL.hasFDerivAt.comp_hasDerivWithinAt t hf
    simpa only [Function.comp_def, Submodule.coe_subtypeL, Submodule.coe_subtype] using h1
  · intro hf
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hf ⊢
    intro c hc
    filter_upwards [hf hc] with u hu
    change ‖f u - f t - (u - t) • f'‖ ≤ c * ‖u - t‖
    rw [← Submodule.norm_coe (f u - f t - (u - t) • f'), Submodule.coe_sub, Submodule.coe_sub,
      SetLike.val_smul]
    exact hu

/-- For `t ≥ 0`, the bounded group `exp ((-t) • realPartOnRange hr hh hfr)` coincides on
`LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap` with `hA.semigroup.realOperator t`. -/
theorem IsRealSectorial.coe_exp_neg_smul_realPartOnRange {A : X →ₗ.[ℝ] X}
    (hA : A.IsRealSectorial) {r₁ r₂ h : ℝ} (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    {t : ℝ} (ht : 0 ≤ t) (y : LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) :
    ((NormedSpace.exp ((-t) • realPartOnRange hr hh hfr) y :
        LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) : X) =
      hA.semigroup.realOperator t (y : X) := by
  let _ : CompleteSpace (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) :=
    completeSpace_range_realRieszProjection hr hh hfr
  let z : ℝ → LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap := fun s ↦
    ⟨hA.semigroup.realOperator s (y : X),
      hA.semigroup_mapsTo_range_realRieszProjection hr hh hfr s y.2⟩
  have hz_cont : ContinuousOn z (Set.Ici 0) :=
    fun s hs ↦ tendsto_subtype_rng.mpr ((hA.semigroup.realOperator_continuousOn_Ici (y : X)) s hs)
  have hz_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z ((-realPartOnRange hr hh hfr) (z s)) (Set.Ici s) s := by
    intro s hs
    have hmemA : (z s : X) ∈ A.domain := range_realRieszProjection_le_domain hfr (z s).2
    have hmemS : hA.semigroup.realOperator s (y : X) ∈ hA.semigroup.domain := by
      rwa [← hA.semigroup.generator_domain, hA.generator_semigroup, neg_domain]
    have hdX := hA.semigroup.realOperator_hasDerivWithinAt hs hmemS
    have hgen_eq :
        hA.semigroup.generator
          ⟨hA.semigroup.realOperator s (y : X),
            by rw [hA.semigroup.generator_domain]; exact hmemS⟩ =
          (((-realPartOnRange hr hh hfr) (z s) :
            LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) : X) := by
      rw [LinearPMap.congr_fun hA.generator_semigroup _ hmemA]
      change -A ⟨(z s : X), hmemA⟩ = -(realPartOnRange hr hh hfr (z s) : X)
      rw [coe_realPartOnRange_apply]
    rw [hgen_eq] at hdX
    exact (hasDerivWithinAt_subtype_val_iff _).mpr hdX
  have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hz_cont hz_deriv ht
  have hz0 : z 0 = y := Subtype.ext (hA.semigroup.realOperator_zero_apply (y : X))
  rw [hz0, _root_.smul_neg, ← _root_.neg_smul] at heq
  exact congrArg Subtype.val heq.symm

/-- For `t ≥ 0`, `leftGroup hr hh hfr t` restricts `hA.semigroup.realOperator t` to the spectral
range `LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap`. -/
theorem IsRealSectorial.coe_leftGroup_of_nonneg {A : X →ₗ.[ℝ] X}
    (hA : A.IsRealSectorial) {r₁ r₂ h : ℝ} (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    {t : ℝ} (ht : 0 ≤ t) (y : LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) :
    ((leftGroup hr hh hfr t y :
        LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) : X) =
      hA.semigroup.realOperator t (y : X) := by
  rw [leftGroup_apply]
  exact hA.coe_exp_neg_smul_realPartOnRange hr hh hfr ht y

end LeftSpectralGroup

/-! ### 3. Right spectral sectoriality, spectral-gap shifting, and decay -/

section RightSpectralDecay

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The complementary part `partKer` inherits shifted real sectoriality with the same shift and
angle. -/
theorem isShiftedRealSectorial_partKer {A : X →ₗ.[ℝ] X} {a ω r₁ r₂ h : ℝ}
    (hA : A.IsShiftedRealSectorial a ω) (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    (isInvariantIdempotent_realRieszProjection hr hh hfr).partKer.IsShiftedRealSectorial a ω := by
  let P₁ := A.realRieszProjection r₁ r₂ h
  let hP := isInvariantIdempotent_realRieszProjection hr hh hfr
  let A₂ := hP.partKer
  have ha_res : -(a : ℂ) ∈ A.complexify.resolventSet := by
    simpa only [zero_add] using
      TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mp hA.zero_mem_resolventSet
  have ha_ker : -(a : ℂ) ∈ A₂.complexify.resolventSet := by
    by_contra hnot
    have hsp := (A₂.complexify.mem_spectrum_iff (-(a : ℂ))).mpr hnot
    rw [complexify_partKer_spectrum hr hh hfr] at hsp
    exact (A.complexify.mem_spectrum_iff (-(a : ℂ))).mp hsp.1 ha_res
  have h0_ker : (0 : ℂ) ∈ (A₂.complexify.subScalar (-(a : ℂ))).resolventSet :=
    TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mpr (by simpa only [zero_add] using ha_ker)
  have hdense_ker : Dense (A₂.domain : Set (LinearMap.ker P₁.toLinearMap)) := by
    let Q : X →L[ℝ] LinearMap.ker P₁.toLinearMap :=
      (ContinuousLinearMap.id ℝ X - P₁).codRestrict (LinearMap.ker P₁.toLinearMap) fun x ↦ by
        change P₁ (x - P₁ x) = 0
        rw [_root_.map_sub, hP.apply_idempotent, sub_self]
    intro y
    have hy_cl : (y : X) ∈ _root_.closure (A.domain : Set X) := hA.dense_domain (y : X)
    have hQy : Q (y : X) = y := by
      apply Subtype.ext
      change (y : X) - P₁ (y : X) = (y : X)
      have hy0 : P₁ (y : X) = 0 := y.2
      rw [hy0, sub_zero]
    have himg : Q (y : X) ∈ _root_.closure (Q '' (A.domain : Set X)) :=
      image_closure_subset_closure_image Q.continuous ⟨(y : X), hy_cl, rfl⟩
    rw [hQy] at himg
    refine closure_mono ?_ himg
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [A₂]
    rw [SetLike.mem_coe, hP.mem_domain_partKer]
    exact A.domain.sub_mem hx (hP.mem_domain ⟨x, hx⟩)
  have hdense_C : Dense ((A₂.complexify.subScalar (-(a : ℂ))).domain :
      Set (Complexification (LinearMap.ker P₁.toLinearMap))) := by
    rw [subScalar_domain, complexify_domain]
    intro w
    have hre := hdense_ker w.re
    have him := hdense_ker w.im
    have hp : (w.re, w.im) ∈ _root_.closure
        ((A₂.domain : Set (LinearMap.ker P₁.toLinearMap)) ×ˢ
          (A₂.domain : Set (LinearMap.ker P₁.toLinearMap))) := by
      rw [closure_prod_eq]; exact ⟨hre, him⟩
    have himg := image_closure_subset_closure_image (equivProd _).symm.continuous
      ⟨(w.re, w.im), hp, rfl⟩
    rw [equivProd_symm_apply] at himg
    refine closure_mono ?_ himg
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact (A₂.domain.mem_complexify_iff _).mpr
      ⟨by simpa [equivProd_symm_apply] using hu, by simpa [equivProd_symm_apply] using hv⟩
  refine (isShiftedRealSectorial_iff A₂ a ω).mpr ⟨hA.lt_pi_div_two, h0_ker, ?_⟩
  rw [isSectorialOfAngle_iff]
  refine ⟨hA.nonneg, hA.lt_pi_div_two.trans (by linarith [Real.pi_pos]),
    isClosed_of_mem_resolventSet h0_ker, hdense_C, fun z hz ↦ ?_, fun θ hωθ hθπ ↦ ?_⟩
  · have hz_not : z + -(a : ℂ) ∉ A₂.complexify.resolventSet := fun hres ↦
      (mem_spectrum_iff _ z).mp hz (TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mpr hres)
    have hz_sp : z + -(a : ℂ) ∈ A₂.complexify.spectrum :=
      (A₂.complexify.mem_spectrum_iff _).mpr hz_not
    rw [complexify_partKer_spectrum hr hh hfr] at hz_sp
    have hzA_not : z ∉ (A.complexify.subScalar (-(a : ℂ))).resolventSet := fun hres ↦
      (A.complexify.mem_spectrum_iff _).mp hz_sp.1
        (TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mp hres)
    exact hA.isSectorialOfAngle.spectrum_subset ((mem_spectrum_iff _ z).mpr hzA_not)
  · obtain ⟨K, hK, hbound⟩ := hA.isSectorialOfAngle.exists_resolvent_bound hωθ hθπ
    refine ⟨K, hK, fun z hz ↦ ?_⟩
    have hzA : z ∈ (A.complexify.subScalar (-(a : ℂ))).resolventSet :=
      (hA.isSectorialOfAngle.mono hωθ.le hθπ).mem_resolventSet hz
    have hzA' : z + -(a : ℂ) ∈ A.complexify.resolventSet :=
      TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mp hzA
    have hz_ker : z + -(a : ℂ) ∈ A₂.complexify.resolventSet := by
      by_contra hnot
      have hsp := (A₂.complexify.mem_spectrum_iff _).mpr hnot
      rw [complexify_partKer_spectrum hr hh hfr] at hsp
      exact (A.complexify.mem_spectrum_iff _).mp hsp.1 hzA'
    rw [TauCeti.LinearPMap.resolvent_subScalar hz_ker, norm_smul]
    calc ‖z‖ * ‖A₂.complexify.resolvent (z + -(a : ℂ))‖
        ≤ ‖z‖ * ‖A.complexify.resolvent (z + -(a : ℂ))‖ :=
          mul_le_mul_of_nonneg_left (norm_resolvent_complexify_partKer_le hr hh hfr hzA')
            (norm_nonneg z)
      _ = ‖z • (A.complexify.subScalar (-(a : ℂ))).resolvent z‖ := by
          rw [TauCeti.LinearPMap.resolvent_subScalar hzA', norm_smul]
      _ ≤ K := hbound z hz

/-- The complementary part `partKer` of a real sectorial operator is real sectorial. -/
theorem isRealSectorial_partKer {A : X →ₗ.[ℝ] X} (hA : A.IsRealSectorial) {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet) :
    (isInvariantIdempotent_realRieszProjection hr hh hfr).partKer.IsRealSectorial := by
  obtain ⟨a, ω, ha⟩ := (isRealSectorial_iff A).mp hA
  exact (isRealSectorial_iff _).mpr ⟨a, ω, isShiftedRealSectorial_partKer ha hr hh hfr⟩

private lemma norm_le_one_add_tan_mul_re_of_mem_closedSector {θ : ℝ} (hθ0 : 0 < θ)
    (hθπ : θ < Real.pi / 2) {w : ℂ} (hw : w ∈ Complex.closedSector θ) :
    ‖w‖ ≤ (1 + Real.tan θ) * max 0 w.re := by
  have htan_nn : 0 ≤ 1 + Real.tan θ := by
    have := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθπ
    linarith
  by_cases hw0 : w = 0
  · subst hw0
    simp only [norm_zero, Complex.zero_re, le_refl, max_self, mul_zero]
  · have harg : |w.arg| ≤ θ := (Complex.mem_closedSector_iff.mp hw).resolve_left hw0
    have harg_lt : |w.arg| < Real.pi / 2 := harg.trans_lt hθπ
    have hre : 0 < w.re := by
      rcases Complex.abs_arg_lt_pi_div_two_iff.mp harg_lt with h | h
      · exact h
      · exact absurd h hw0
    have hsin : |Real.sin w.arg| = Real.sin |w.arg| := by
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg w.arg) (Complex.abs_arg_le_pi w)
      rcases le_or_gt 0 w.arg with h | h
      · rw [abs_of_nonneg h] at hsn ⊢; exact abs_of_nonneg hsn
      · rw [abs_of_neg h, Real.sin_neg] at hsn ⊢; exact abs_of_nonpos (by linarith)
    have htan_eq : Real.tan |w.arg| = |w.im| / w.re := by
      rw [← Complex.norm_mul_sin_arg w, ← Complex.norm_mul_cos_arg w, abs_mul, abs_norm,
        mul_div_mul_left _ _ (norm_pos_iff.mpr hw0).ne', hsin, Real.tan_eq_sin_div_cos,
        Real.cos_abs]
    have him : |w.im| ≤ Real.tan θ * w.re := by
      rw [← div_le_iff₀ hre, ← htan_eq]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [abs_nonneg w.arg, Real.pi_pos], harg_lt⟩
        ⟨by linarith [Real.pi_pos], hθπ⟩ harg
    have htri := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos hre] at htri
    rw [max_eq_right hre.le]
    linarith

private lemma neg_subScalar_neg_eq_subScalar_neg {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (C : Y →ₗ.[ℂ] Y) (r : ℂ) :
    -LinearPMap.subScalar (-C) r = C.subScalar (-r) := by
  refine LinearPMap.ext (by simp [subScalar_domain]) fun x hx1 hx2 ↦ ?_
  have hxC : x ∈ C.domain := by simpa [subScalar_domain] using hx2
  rw [neg_apply, subScalar_apply, neg_apply, subScalar_apply]
  have h1 : (⟨x, (subScalar_domain (-C) r) ▸ hx1⟩ : (-C).domain) = ⟨x, hxC⟩ := Subtype.ext rfl
  have h2 : (⟨x, (subScalar_domain C (-r)) ▸ hx2⟩ : C.domain) = ⟨x, hxC⟩ := Subtype.ext rfl
  rw [h1, h2]
  module

/-- **Spectral-gap shifting lemma**: if `B` is real sectorial and `∀ z ∈ B.complexify.spectrum,
β ≤ z.re`, then for every `β' < β`, `B` is shifted real sectorial with shift `-β'` and some angle
`ω' < π / 2`. -/
theorem IsRealSectorial.isShiftedRealSectorial_neg_of_le_re {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {B : Y →ₗ.[ℝ] Y} (hB : B.IsRealSectorial) {β β' : ℝ}
    (hspec : ∀ z ∈ B.complexify.spectrum, β ≤ z.re) (hβ' : β' < β) :
    ∃ ω' : ℝ, ω' < Real.pi / 2 ∧ B.IsShiftedRealSectorial (-β') ω' := by
  obtain ⟨a₀, ω₀, hB₀⟩ := (isRealSectorial_iff B).mp hB
  let B₀ : Complexification Y →ₗ.[ℂ] Complexification Y := B.complexify.subScalar (-(a₀ : ℂ))
  let θ : ℝ := (ω₀ + Real.pi / 2) / 2
  have hω₀θ : ω₀ < θ := by dsimp only [θ]; linarith [hB₀.lt_pi_div_two]
  have hθ0 : 0 < θ := lt_of_le_of_lt hB₀.nonneg hω₀θ
  have hθπ : θ < Real.pi / 2 := by dsimp only [θ]; linarith [hB₀.lt_pi_div_two]
  obtain ⟨K, hK, hbound₀⟩ := hB₀.isSectorialOfAngle.exists_resolvent_bound hω₀θ
    (hθπ.trans (by linarith [Real.pi_pos]))
  let c : ℝ := (β + β') / 2
  have hcβ : c < β := by dsimp only [c]; linarith
  let S_cmp : Set ℂ :=
    {u : ℂ | u.re ≤ c ∧ (u + (a₀ : ℂ) ∈ Complex.closedSector θ ∨ ‖u + (a₀ : ℂ)‖ ≤ 1)}
  have hS_res : S_cmp ⊆ B.complexify.resolventSet := fun u hu ↦ by
    by_contra hnot
    have hsp := (B.complexify.mem_spectrum_iff u).mpr hnot
    linarith [hspec u hsp, hu.1]
  have hS_closed : _root_.IsClosed S_cmp := by
    have hS_eq : S_cmp = {u : ℂ | u.re ≤ c} ∩
        {u : ℂ | u + (a₀ : ℂ) ∈ Complex.closedSector θ ∨ ‖u + (a₀ : ℂ)‖ ≤ 1} := rfl
    rw [hS_eq]
    refine (isClosed_le Complex.continuous_re continuous_const).inter ?_
    exact ((Complex.isClosed_closedSector θ).preimage (continuous_id.add continuous_const)).union
      (isClosed_le (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const)
  let R₁ : ℝ := max 1 ((1 + Real.tan θ) * max 0 (c + a₀))
  have hS_cmp : IsCompact S_cmp := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (-(a₀ : ℂ)) R₁) hS_closed ?_
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    rcases hu.2 with hsec | hball
    · have hre : (u + (a₀ : ℂ)).re ≤ c + a₀ := by simpa using hu.1
      have htan := norm_le_one_add_tan_mul_re_of_mem_closedSector hθ0 hθπ hsec
      have hpos : 0 ≤ 1 + Real.tan θ := by
        have := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθπ; linarith
      exact (htan.trans (mul_le_mul_of_nonneg_left (max_le_max_left 0 hre) hpos)).trans
        (le_max_right _ _)
    · exact hball.trans (le_max_left _ _)
  let φ : ℂ → ℝ := fun u ↦ ‖((β' : ℂ) - u) • B.complexify.resolvent u‖
  have hφ_cont : ContinuousOn φ S_cmp := by
    have h1 : ContinuousOn (fun u : ℂ ↦ (β' : ℂ) - u) S_cmp :=
      (continuous_const.sub continuous_id).continuousOn
    have h2 : ContinuousOn B.complexify.resolvent S_cmp :=
      B.complexify.analyticOnNhd_resolvent.continuousOn.mono hS_res
    exact (h1.smul h2).norm
  have hM_cmp : ∃ M_cmp : ℝ, ∀ u ∈ S_cmp, φ u ≤ M_cmp := by
    rcases S_cmp.eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, fun u hu ↦ by simp [hemp] at hu⟩
    · obtain ⟨u₀, _, hmax⟩ := hS_cmp.exists_isMaxOn hne hφ_cont
      exact ⟨φ u₀, fun u hu ↦ hmax hu⟩
  obtain ⟨M_cmp, hM_cmp_le⟩ := hM_cmp
  let M : ℝ := max 1 (max ((|β'| + |a₀| + 1) * K) M_cmp)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_shift : Complexification Y →ₗ.[ℂ] Complexification Y :=
    B.complexify.subScalar (β' : ℂ)
  let G : Complexification Y →ₗ.[ℂ] Complexification Y := -C_shift
  let r₀ : ℝ := -((β - β') / 2)
  have hr₀ : r₀ < 0 := by dsimp only [r₀]; linarith
  have hG_res : {z : ℂ | r₀ < z.re} ⊆ G.resolventSet := fun z hz ↦ by
    let u : ℂ := -z + (β' : ℂ)
    have hz' : -((β - β') / 2) < z.re := hz
    have hu_re : u.re < c := by
      dsimp only [u, c]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
      linarith
    have hu_res : u ∈ B.complexify.resolventSet := by
      by_contra hnot
      have hsp := (B.complexify.mem_spectrum_iff u).mpr hnot
      linarith [hspec u hsp]
    have hz_shift : -z ∈ C_shift.resolventSet :=
      TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mpr hu_res
    rw [show z = -(-z) from (neg_neg z).symm]
    exact LinearPMap.mem_resolventSet_neg_iff.mpr hz_shift
  have hG_bound : ∀ z : ℂ, r₀ < z.re → ‖z • G.resolvent z‖ ≤ M := fun z hz ↦ by
    let u : ℂ := -z + (β' : ℂ)
    have hz' : -((β - β') / 2) < z.re := hz
    have hu_re : u.re ≤ c := by
      dsimp only [u, c]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
      linarith
    have hu_res : u ∈ B.complexify.resolventSet := by
      by_contra hnot
      have hsp := (B.complexify.mem_spectrum_iff u).mpr hnot
      linarith [hspec u hsp]
    have hGz : G.resolvent z = -B.complexify.resolvent u := by
      dsimp only [G, C_shift]
      rw [show z = -(-z) from (neg_neg z).symm,
        LinearPMap.resolvent_neg (TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mpr hu_res),
        TauCeti.LinearPMap.resolvent_subScalar hu_res]
    have hzu : z = (β' : ℂ) - u := by dsimp only [u]; ring
    have hnorm_eq : ‖z • G.resolvent z‖ = φ u := by
      rw [hGz, norm_smul, norm_neg, hzu]
      dsimp only [φ]
      rw [norm_smul]
    rw [hnorm_eq]
    by_cases hu_cmp : u ∈ S_cmp
    · exact (hM_cmp_le u hu_cmp).trans (le_max_right _ _ |>.trans (le_max_right _ _))
    · have hu_not : u + (a₀ : ℂ) ∉ Complex.closedSector θ ∧ 1 < ‖u + (a₀ : ℂ)‖ := by
        simpa [S_cmp, hu_re, not_or, not_le] using hu_cmp
      let v : ℂ := u + (a₀ : ℂ)
      have hv_pos : 0 < ‖v‖ := lt_trans zero_lt_one hu_not.2
      have hBv : B.complexify.resolvent u = B₀.resolvent v := by
        dsimp only [B₀]
        rw [TauCeti.LinearPMap.resolvent_subScalar (by simpa [v] using hu_res)]
        congr 1; dsimp only [v]; ring
      have hR_le : ‖B₀.resolvent v‖ ≤ K / ‖v‖ := by
        have hsm := hbound₀ v hu_not.1
        rw [norm_smul] at hsm
        exact (le_div_iff₀' hv_pos).mpr hsm
      have hnum : ‖(β' : ℂ) - u‖ ≤ (|β'| + |a₀| + 1) * ‖v‖ := by
        have htri : ‖(β' : ℂ) - u‖ = ‖((β' : ℂ) + (a₀ : ℂ)) - v‖ := by
          congr 1; dsimp only [v]; ring
        rw [htri]
        calc ‖((β' : ℂ) + (a₀ : ℂ)) - v‖
            ≤ ‖(β' : ℂ) + (a₀ : ℂ)‖ + ‖v‖ := norm_sub_le _ _
          _ ≤ (‖(β' : ℂ)‖ + ‖(a₀ : ℂ)‖) + ‖v‖ := add_le_add (norm_add_le _ _) le_rfl
          _ = |β'| + |a₀| + ‖v‖ := by rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs]
          _ ≤ (|β'| + |a₀|) * ‖v‖ + 1 * ‖v‖ := by
              refine add_le_add ?_ (by linarith)
              exact le_mul_of_one_le_right (by positivity) hu_not.2.le
          _ = (|β'| + |a₀| + 1) * ‖v‖ := by ring
      have hφ_le : φ u ≤ (|β'| + |a₀| + 1) * K := by
        dsimp only [φ]
        rw [norm_smul, hBv]
        calc ‖(β' : ℂ) - u‖ * ‖B₀.resolvent v‖
            ≤ ((|β'| + |a₀| + 1) * ‖v‖) * (K / ‖v‖) :=
              mul_le_mul hnum hR_le (norm_nonneg _) (by positivity)
          _ = (|β'| + |a₀| + 1) * K := by field_simp [hv_pos.ne']
      exact hφ_le.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hdense_G : Dense (G.domain : Set (Complexification Y)) := by
    simpa only [G, C_shift, LinearPMap.neg_domain, subScalar_domain] using
      hB₀.isSectorialOfAngle.dense_domain
  have hsec := LinearPMap.isSectorialOfAngle_neg_subScalar_of_re_gt (G := G)
    (r₀ := r₀) (r' := 0) (M := M) hdense_G hr₀ le_rfl hM hG_res hG_bound
  have hG_eq : -LinearPMap.subScalar G ((0 : ℝ) : ℂ) =
      B.complexify.subScalar (-((-β' : ℝ) : ℂ)) := by
    dsimp only [G, C_shift]
    rw [Complex.ofReal_zero, LinearPMap.subScalar_zero, neg_neg, Complex.ofReal_neg, neg_neg]
  rw [hG_eq] at hsec
  have h0_shift : (0 : ℂ) ∈ (B.complexify.subScalar (-((-β' : ℝ) : ℂ))).resolventSet := by
    have h0G := hG_res (show r₀ < (0 : ℂ).re from by simpa only [Complex.zero_re] using hr₀)
    have hz : (-0 : ℂ) ∈ C_shift.resolventSet :=
      LinearPMap.mem_resolventSet_neg_iff.mp (by simpa only [neg_neg] using h0G)
    simpa only [neg_zero, Complex.ofReal_neg, neg_neg, C_shift] using hz
  refine ⟨Real.pi / 2 - Real.arctan (1 / (2 * M)),
    by linarith [Real.arctan_pos.mpr (by positivity : 0 < 1 / (2 * M))], ?_⟩
  exact (isShiftedRealSectorial_iff B (-β') _).mpr
    ⟨by linarith [Real.arctan_pos.mpr (by positivity : 0 < 1 / (2 * M))], h0_shift, hsec⟩

/-- **Forward exponential decay from a spectral lower bound**: if `B` is real sectorial and
`∀ z ∈ B.complexify.spectrum, β ≤ z.re`, then for every `β' < β`, there exists `M ≥ 1` such that
`‖hB.semigroup.realOperator t‖ ≤ M * Real.exp (-β' * t)` for all `t ≥ 0`. -/
theorem IsRealSectorial.norm_semigroup_realOperator_le_exp_neg_of_le_re {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {B : Y →ₗ.[ℝ] Y}
    (hB : B.IsRealSectorial) {β β' : ℝ} (hspec : ∀ z ∈ B.complexify.spectrum, β ≤ z.re)
    (hβ' : β' < β) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖hB.semigroup.realOperator t‖ ≤ M * Real.exp (-β' * t) := by
  obtain ⟨ω', _, hB'⟩ := hB.isShiftedRealSectorial_neg_of_le_re hspec hβ'
  obtain ⟨M, hM1, hle⟩ := hB'.norm_semigroup_realOperator_le
  have hsem : hB'.semigroup = hB.semigroup :=
    hB.eq_semigroup_of_generator_eq hB'.generator_semigroup
  rw [hsem] at hle
  exact ⟨M, hM1, hle⟩

/-- **Strict-gap compactness upgrade**: if `B` is real sectorial and `∀ z ∈ B.complexify.spectrum,
β < z.re`, then there exists `β₁ > β` such that `∀ z ∈ B.complexify.spectrum, β₁ ≤ z.re`. -/
theorem IsRealSectorial.exists_le_re_of_lt_re {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {B : Y →ₗ.[ℝ] Y} (hB : B.IsRealSectorial) {β : ℝ}
    (hspec : ∀ z ∈ B.complexify.spectrum, β < z.re) :
    ∃ β₁ : ℝ, β < β₁ ∧ ∀ z ∈ B.complexify.spectrum, β₁ ≤ z.re := by
  obtain ⟨a₀, ω₀, hB₀⟩ := (isRealSectorial_iff B).mp hB
  let θ : ℝ := (ω₀ + Real.pi / 2) / 2
  have hω₀θ : ω₀ ≤ θ := by dsimp only [θ]; linarith [hB₀.lt_pi_div_two]
  have hθ0 : 0 < θ := lt_of_le_of_lt hB₀.nonneg (by dsimp only [θ]; linarith [hB₀.lt_pi_div_two])
  have hθπ : θ < Real.pi / 2 := by dsimp only [θ]; linarith [hB₀.lt_pi_div_two]
  let S : Set ℂ := B.complexify.spectrum ∩ {z : ℂ | z.re ≤ β + 1}
  have hS_closed : _root_.IsClosed S :=
    B.complexify.isClosed_spectrum.inter (isClosed_le Complex.continuous_re continuous_const)
  let R₀ : ℝ := (1 + Real.tan θ) * max 0 (β + 1 + a₀)
  have hS_cmp : IsCompact S := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (-(a₀ : ℂ)) R₀) hS_closed ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    have hz₀ : z + (a₀ : ℂ) ∈ (B.complexify.subScalar (-(a₀ : ℂ))).spectrum := by
      rw [mem_spectrum_iff]
      intro hres
      exact (B.complexify.mem_spectrum_iff z).mp hz.1 (by
        simpa using TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mp hres)
    have hsec : z + (a₀ : ℂ) ∈ Complex.closedSector θ :=
      Complex.closedSector_mono hω₀θ (hB₀.isSectorialOfAngle.spectrum_subset hz₀)
    have hre : (z + (a₀ : ℂ)).re ≤ β + 1 + a₀ := by simpa using hz.2
    have hpos : 0 ≤ 1 + Real.tan θ := by
      have := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθπ; linarith
    exact (norm_le_one_add_tan_mul_re_of_mem_closedSector hθ0 hθπ hsec).trans
      (mul_le_mul_of_nonneg_left (max_le_max_left 0 hre) hpos)
  rcases S.eq_empty_or_nonempty with hemp | hne
  · refine ⟨β + 1, lt_add_one β, fun z hz ↦ ?_⟩
    by_contra hnot
    have hmem : z ∈ S := ⟨hz, show z.re ≤ β + 1 from le_of_not_ge hnot⟩
    simp [hemp] at hmem
  · obtain ⟨z₀, hz₀, hmin⟩ := hS_cmp.exists_isMinOn hne Complex.continuous_re.continuousOn
    refine ⟨min (β + 1) z₀.re, lt_min (lt_add_one β) (hspec z₀ hz₀.1), fun z hz ↦ ?_⟩
    rcases le_or_gt z.re (β + 1) with hle | hgt
    · exact (min_le_right _ _).trans (hmin ⟨hz, hle⟩)
    · exact (min_le_left _ _).trans hgt.le

/-- **Exact-rate forward exponential decay under a strict spectral gap**: if `B` is real sectorial
and `∀ z ∈ B.complexify.spectrum, β < z.re`, then there exists `M ≥ 1` such that
`‖hB.semigroup.realOperator t‖ ≤ M * Real.exp (-β * t)` for all `t ≥ 0`. -/
theorem IsRealSectorial.norm_semigroup_realOperator_le_exp_neg_of_lt_re {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {B : Y →ₗ.[ℝ] Y}
    (hB : B.IsRealSectorial) {β : ℝ} (hspec : ∀ z ∈ B.complexify.spectrum, β < z.re) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖hB.semigroup.realOperator t‖ ≤ M * Real.exp (-β * t) := by
  obtain ⟨β₁, hβ₁, hspec₁⟩ := hB.exists_le_re_of_lt_re hspec
  exact hB.norm_semigroup_realOperator_le_exp_neg_of_le_re hspec₁ hβ₁

/-- Restricting `hA.semigroup.realOperator t` to
`LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap` agrees with the semigroup generated by
`-partKer`. -/
theorem IsRealSectorial.coe_partKer_semigroup_realOperator {A : X →ₗ.[ℝ] X}
    (hA : A.IsRealSectorial) {r₁ r₂ h : ℝ} (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    (t : ℝ) (y : LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap) :
    (((isRealSectorial_partKer hA hr hh hfr).semigroup.realOperator t y :
        LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap) : X) =
      hA.semigroup.realOperator t (y : X) := by
  let P₁ := A.realRieszProjection r₁ r₂ h
  let hP := isInvariantIdempotent_realRieszProjection hr hh hfr
  let hKer := isRealSectorial_partKer hA hr hh hfr
  let _ : CompleteSpace (LinearMap.ker P₁.toLinearMap) :=
    completeSpace_ker_realRieszProjection r₁ r₂ h
  let S := hA.semigroup
  let S_ker : StronglyContinuousSemigroup (LinearMap.ker P₁.toLinearMap) :=
    { toFun := fun s ↦
        { toFun := fun v ↦
            ⟨S s (v : X),
              show S s (v : X) ∈ LinearMap.ker P₁.toLinearMap from by
                dsimp only [S, P₁]
                rw [← StronglyContinuousSemigroup.realOperator_coe]
                exact hA.semigroup_mapsTo_ker_realRieszProjection hr hh hfr (s : ℝ) v.2⟩
          map_add' := fun u v ↦ Subtype.ext (_root_.map_add (S s) (u : X) (v : X))
          map_smul' := fun c u ↦ Subtype.ext (_root_.map_smul (S s) c (u : X))
          cont := ((S s).continuous.comp continuous_subtype_val).subtype_mk _ }
      map_zero' := by ext v : 1; apply Subtype.ext; exact S.map_zero_apply (v : X)
      map_add' := fun s u ↦ by ext v : 1; apply Subtype.ext; exact S.map_add_apply s u (v : X)
      continuousAt_zero' := fun v ↦
        tendsto_subtype_rng.mpr (S.continuousAt_zero (v : X)) }
  have hS_ker_le : -hP.partKer ≤ S_ker.generator := by
    refine S_ker.le_generator_of_forall_tendsto fun v ↦ ?_
    rw [tendsto_subtype_rng]
    have hvA : (v : X) ∈ A.domain := by
      have h1 : (v : LinearMap.ker P₁.toLinearMap) ∈ hP.partKer.domain := v.2
      exact hP.mem_domain_partKer.mp h1
    have hvS : (v : X) ∈ S.domain := by
      rwa [← S.generator_domain, hA.generator_semigroup, neg_domain]
    have htend := S.generator_tendsto ⟨(v : X), hvS⟩
    have hgen_v : S.generator ⟨(v : X), by rw [S.generator_domain]; exact hvS⟩ =
        ((((-hP.partKer) v : LinearMap.ker P₁.toLinearMap) : X)) := by
      rw [LinearPMap.congr_fun hA.generator_semigroup _ hvA]
      change -A ⟨(v : X), hvA⟩ = -((hP.partKer ⟨v.1, v.2⟩ : LinearMap.ker P₁.toLinearMap) : X)
      rw [hP.coe_partKer_apply]
    rw [hgen_v] at htend
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp only [StronglyContinuousSemigroup.realOperator_def]
    rfl
  obtain ⟨a, ω, hKer_sh⟩ := (isRealSectorial_iff hP.partKer).mp hKer
  obtain ⟨ω_S, M_S, hb_S⟩ := S_ker.existsGrowthBound
  let lam : ℝ := max a ω_S + 1
  have hlam_S : lam ∈ S_ker.generator.resolventSet :=
    S_ker.mem_resolventSet_generator hb_S (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
  have hlam_ker : lam ∈ (-hP.partKer).resolventSet := by
    have hgt : 0 < lam - a := by dsimp only [lam]; linarith [le_max_left a ω_S]
    have hC1 : -((lam - a : ℝ) : ℂ) ∉ Complex.closedSector ω :=
      Complex.neg_ofReal_notMem_closedSector hgt
        (hKer_sh.lt_pi_div_two.trans (by linarith [Real.pi_pos]))
    have hC2 : -((lam - a : ℝ) : ℂ) ∈
        (hP.partKer.complexify.subScalar (-(a : ℂ))).resolventSet :=
      hKer_sh.isSectorialOfAngle.mem_resolventSet hC1
    have hC3 : -(lam : ℂ) ∈ hP.partKer.complexify.resolventSet := by
      have h2 := TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mp hC2
      convert h2 using 1
      push_cast; ring
    have hR : -lam ∈ hP.partKer.resolventSet := ofReal_mem_resolventSet_complexify_iff.mp
      (by simpa only [Complex.ofReal_neg] using hC3)
    rw [show lam = -(-lam) from (neg_neg lam).symm]
    exact LinearPMap.mem_resolventSet_neg_iff.mpr hR
  have hgen_eq : S_ker.generator = -hP.partKer :=
    (LinearPMap.eq_of_le_of_mem_resolventSet hS_ker_le hlam_ker hlam_S).symm
  have hsem_eq : S_ker = hKer.semigroup := hKer.eq_semigroup_of_generator_eq hgen_eq
  rw [← hsem_eq, StronglyContinuousSemigroup.realOperator_def,
    StronglyContinuousSemigroup.realOperator_def]
  rfl

end RightSpectralDecay

/-! ### 4. Left exponential bounds (`t ≤ 0`) and combined exponential dichotomy -/

section ExponentialDichotomy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma complexify_toPMap_top {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : Y →L[ℝ] Y) :
    (T.toLinearMap.toPMap ⊤).complexify = T.complexify.toLinearMap.toPMap ⊤ := by
  refine LinearPMap.ext (by ext z; simp) fun z _ _ ↦ ?_
  apply Complexification.ext <;> simp

private lemma isRealSectorial_toPMap_top {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (T : Y →L[ℝ] Y) :
    (T.toLinearMap.toPMap ⊤).IsRealSectorial := by
  let B : Y →ₗ.[ℝ] Y := T.toLinearMap.toPMap ⊤
  let Z₀ : Complexification Y →ₗ.[ℂ] Complexification Y :=
    (0 : Complexification Y →L[ℂ] Complexification Y).toLinearMap.toPMap ⊤
  have hZ₀_res : ∀ {z : ℂ}, z ≠ 0 →
      IsResolventAt Z₀ z (z⁻¹ • ContinuousLinearMap.id ℂ (Complexification Y)) := fun {z} hz ↦
    ⟨fun _ ↦ Submodule.mem_top,
      fun y ↦ by
        change z • (z⁻¹ • y) - (0 : _ →L[ℂ] _) (z⁻¹ • y) = y
        simp [smul_smul, mul_inv_cancel₀ hz],
      fun x ↦ by
        change z⁻¹ • (z • (x : Complexification Y) - (0 : _ →L[ℂ] _) (x : Complexification Y)) =
          (x : Complexification Y)
        simp [smul_smul, inv_mul_cancel₀ hz]⟩
  have hBC_eq : T.complexify.toLinearMap +ᵥ Z₀ = B.complexify := by
    rw [complexify_toPMap_top]
    refine LinearPMap.ext (by ext z; simp [Z₀]) fun z _ _ ↦ ?_
    change T.complexify z + (0 : _ →L[ℂ] _) z = T.complexify z
    simp
  have houter : ∀ {z : ℂ}, 2 * (‖T‖ + 1) < ‖z‖ →
      z ∈ B.complexify.resolventSet ∧ ‖B.complexify.resolvent z‖ ≤ 2 * ‖z‖⁻¹ := fun {z} hz ↦ by
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (by positivity) hz)
    have hzZ : z ∈ Z₀.resolventSet := (hZ₀_res hz0).mem_resolventSet
    have hZ_norm : ‖Z₀.resolvent z‖ ≤ ‖z‖⁻¹ := by
      rw [resolvent_eq_of_isResolventAt (hZ₀_res hz0)]
      calc ‖z⁻¹ • ContinuousLinearMap.id ℂ (Complexification Y)‖
          ≤ ‖z⁻¹‖ * ‖ContinuousLinearMap.id ℂ (Complexification Y)‖ :=
            ContinuousLinearMap.opNorm_smul_le _ _
        _ ≤ ‖z‖⁻¹ * 1 := by
            rw [norm_inv]
            exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
        _ = ‖z‖⁻¹ := mul_one _
    have hT_half : ‖T.complexify‖ * ‖z‖⁻¹ ≤ 1 / 2 := by
      rw [ContinuousLinearMap.norm_complexify, ← div_eq_mul_inv,
        div_le_div_iff₀ (norm_pos_iff.mpr hz0) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hv := resolvent_vadd_half_bound T.complexify hzZ hZ_norm hT_half
    rwa [hBC_eq] at hv
  let G : Complexification Y →ₗ.[ℂ] Complexification Y := -B.complexify
  let r₀ : ℝ := 2 * (‖T‖ + 1)
  let r' : ℝ := 3 * (‖T‖ + 1)
  have hG_res : {z : ℂ | r₀ < z.re} ⊆ G.resolventSet := fun z hz ↦ by
    have hnorm : r₀ < ‖-z‖ := by
      rw [norm_neg]
      exact lt_of_lt_of_le hz (le_trans (le_abs_self z.re) (Complex.abs_re_le_norm z))
    rw [show z = -(-z) from (neg_neg z).symm]
    exact LinearPMap.mem_resolventSet_neg_iff.mpr (houter hnorm).1
  have hG_bound : ∀ z : ℂ, r₀ < z.re → ‖z • G.resolvent z‖ ≤ 2 := fun z hz ↦ by
    have hnorm : r₀ < ‖-z‖ := by
      rw [norm_neg]
      exact lt_of_lt_of_le hz (le_trans (le_abs_self z.re) (Complex.abs_re_le_norm z))
    obtain ⟨hres, hle⟩ := houter hnorm
    rw [show z = -(-z) from (neg_neg z).symm]
    rw [LinearPMap.resolvent_neg hres, norm_smul, norm_neg, norm_neg, norm_neg]
    rw [norm_neg] at hle hnorm
    have hz_pos : 0 < ‖z‖ := by
      have hr0 : 0 ≤ r₀ := by dsimp only [r₀]; positivity
      exact lt_of_le_of_lt hr0 hnorm
    calc ‖z‖ * ‖B.complexify.resolvent (-z)‖ ≤ ‖z‖ * (2 * ‖z‖⁻¹) :=
          mul_le_mul_of_nonneg_left hle hz_pos.le
      _ = 2 := by field_simp [hz_pos.ne']
  have hdense : Dense (G.domain : Set (Complexification Y)) := by
    have htop : (G.domain : Set (Complexification Y)) = Set.univ := by
      ext z; simp [G, B, complexify_toPMap_top]
    rw [htop]; exact dense_univ
  have hsec := LinearPMap.isSectorialOfAngle_neg_subScalar_of_re_gt (G := G)
    (r₀ := r₀) (r' := r') (M := 2) hdense (by dsimp only [r₀, r']; linarith [norm_nonneg T])
    (by dsimp only [r']; positivity) (by norm_num) hG_res hG_bound
  rw [show G = -B.complexify from rfl, neg_subScalar_neg_eq_subScalar_neg] at hsec
  have h0_res : (0 : ℂ) ∈ (B.complexify.subScalar (-(r' : ℂ))).resolventSet := by
    rw [TauCeti.LinearPMap.mem_resolventSet_subScalar_iff, zero_add]
    exact (houter (by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [r']; positivity)]
      dsimp only [r₀, r']; linarith [norm_nonneg T])).1
  exact (isRealSectorial_iff B).mpr ⟨r', Real.pi / 2 - Real.arctan (1 / (2 * 2)),
    (isShiftedRealSectorial_iff B r' _).mpr
      ⟨by linarith [Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 1 / (2 * 2))],
        h0_res, hsec⟩⟩

/-- **Non-strict backward exponential bound on the left spectral subspace**: if every spectral point
of `A.complexify` inside `Complex.Rectangle (r₁ - h * I) (r₂ + h * I)` has `z.re ≤ -β`, then for
every `β' < β`, `‖NormedSpace.exp ((-t) • realPartOnRange hr hh hfr)‖ ≤ M * Real.exp (β' * t)`
for all `t ≤ 0`. -/
theorem norm_exp_neg_smul_realPartOnRange_le_of_le_re {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    {β β' : ℝ}
    (hspec : ∀ z ∈ A.complexify.spectrum ∩
      Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I) ((r₂ : ℂ) + (h : ℂ) * Complex.I),
      z.re ≤ -β)
    (hβ' : β' < β) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, t ≤ 0 →
      ‖NormedSpace.exp ((-t) • realPartOnRange hr hh hfr)‖ ≤ M * Real.exp (β' * t) := by
  let _ : CompleteSpace (LinearMap.range (A.realRieszProjection r₁ r₂ h).toLinearMap) :=
    completeSpace_range_realRieszProjection hr hh hfr
  let A₁ := realPartOnRange hr hh hfr
  let B := (-A₁).toLinearMap.toPMap ⊤
  have hB : B.IsRealSectorial := isRealSectorial_toPMap_top (-A₁)
  have hBC : B.complexify = -(A₁.complexify.toLinearMap.toPMap ⊤) := by
    dsimp only [B]
    rw [complexify_toPMap_top, ContinuousLinearMap.complexify_neg]
    refine LinearPMap.ext (by simp) fun z _ _ ↦ by
      rw [neg_apply]
      rfl
  have hB_spec : ∀ z ∈ B.complexify.spectrum, β ≤ z.re := fun z hz ↦ by
    have hz_not : -z ∉ (A₁.complexify.toLinearMap.toPMap ⊤).resolventSet := fun hres ↦
      (B.complexify.mem_spectrum_iff z).mp hz
        (by rw [hBC, show z = -(-z) from (neg_neg z).symm]; exact mem_resolventSet_neg_iff.mpr hres)
    have hz_sp : -z ∈ _root_.spectrum ℂ A₁.complexify := by
      rw [← ContinuousLinearMap.spectrum_toPMap_top]
      exact (LinearPMap.mem_spectrum_iff _ (-z)).mpr hz_not
    rw [spectrum_complexify_realPartOnRange hr hh hfr] at hz_sp
    have hle := hspec (-z) hz_sp
    simp only [Complex.neg_re] at hle
    linarith
  obtain ⟨M, hM1, hbound⟩ := hB.norm_semigroup_realOperator_le_exp_neg_of_le_re hB_spec hβ'
  have hsem : StronglyContinuousSemigroup.ofBounded A₁ = hB.semigroup := by
    refine hB.eq_semigroup_of_generator_eq ?_
    rw [StronglyContinuousSemigroup.ofBounded_generator]
    dsimp only [B]
    refine LinearPMap.ext (by simp) fun y _ _ ↦ by
      rw [neg_apply]
      change A₁ y = -((-A₁) y)
      rw [_root_.neg_apply, neg_neg]
  refine ⟨M, hM1, fun t ht ↦ ?_⟩
  have ht' : 0 ≤ -t := neg_nonneg.mpr ht
  have h1 := hbound (-t) ht'
  rw [← hsem, StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A₁ ht'] at h1
  simpa only [neg_mul, mul_neg, neg_neg] using h1

/-- **Strict backward exponential bound on the left spectral subspace**: if every spectral point of
`A.complexify` inside `Complex.Rectangle (r₁ - h * I) (r₂ + h * I)` satisfies `z.re < -β`, then
`‖NormedSpace.exp ((-t) • realPartOnRange hr hh hfr)‖ ≤ M * Real.exp (β * t)` for all `t ≤ 0`. -/
theorem norm_exp_neg_smul_realPartOnRange_le_of_lt_re {A : X →ₗ.[ℝ] X} {r₁ r₂ h : ℝ}
    (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    {β : ℝ}
    (hspec : ∀ z ∈ A.complexify.spectrum ∩
      Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I) ((r₂ : ℂ) + (h : ℂ) * Complex.I),
      z.re < -β) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, t ≤ 0 →
      ‖NormedSpace.exp ((-t) • realPartOnRange hr hh hfr)‖ ≤ M * Real.exp (β * t) := by
  let S : Set ℂ := A.complexify.spectrum ∩
    Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I) ((r₂ : ℂ) + (h : ℂ) * Complex.I)
  have hS_cmp : IsCompact S :=
    (isCompact_uIcc.reProdIm isCompact_uIcc).inter_left A.complexify.isClosed_spectrum
  have hβ₁ : ∃ β₁ : ℝ, β < β₁ ∧ ∀ z ∈ S, z.re ≤ -β₁ := by
    rcases S.eq_empty_or_nonempty with hemp | hne
    · exact ⟨β + 1, lt_add_one β, fun z hz ↦ by simp [hemp] at hz⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hS_cmp.exists_isMaxOn hne Complex.continuous_re.continuousOn
      have hz₀_lt : z₀.re < -β := hspec z₀ hz₀
      refine ⟨-z₀.re, by linarith, fun z hz ↦ ?_⟩
      have hle : z.re ≤ z₀.re := hmax hz; linarith
  obtain ⟨β₁, hβ₁, hspec₁⟩ := hβ₁
  exact norm_exp_neg_smul_realPartOnRange_le_of_le_re hr hh hfr hspec₁ hβ₁

/-- **Exponential Dichotomy Theorem (non-strict spectral gap, Henry [1981, §1.5])**:
If `A` is real sectorial, the boundary of `[r₁, r₂] × [-h, h]` avoids `A.complexify.spectrum`,
and `σ(A_ℂ) ∩ [r₁, r₂] × [-h, h] ⊆ {Re z ≤ -β}` while `σ(A_ℂ) \ [r₁, r₂] × [-h, h] ⊆ {Re z ≥ β}`,
then for every `β' < β`, `hA.semigroup` commutes with `P₁ := A.realRieszProjection r₁ r₂ h`,
extends to the backward group `leftGroup hr hh hfr` on `range P₁`, and satisfies the exponential
dichotomy bounds with exponent `β'` on `t ≤ 0` (`range P₁`) and `t ≥ 0` (`ker P₁`). -/
theorem IsRealSectorial.exponential_dichotomy_of_le_re {A : X →ₗ.[ℝ] X}
    (hA : A.IsRealSectorial) {r₁ r₂ h : ℝ} (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    {β β' : ℝ}
    (hleft : ∀ z ∈ A.complexify.spectrum ∩
      Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I) ((r₂ : ℂ) + (h : ℂ) * Complex.I),
      z.re ≤ -β)
    (hright : ∀ z ∈ A.complexify.spectrum \
      Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I) ((r₂ : ℂ) + (h : ℂ) * Complex.I),
      β ≤ z.re)
    (hβ' : β' < β) :
    let P₁ := A.realRieszProjection r₁ r₂ h
    (∀ t : ℝ, (hA.semigroup.realOperator t).comp P₁ = P₁.comp (hA.semigroup.realOperator t)) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ y : LinearMap.range P₁.toLinearMap,
        ((leftGroup hr hh hfr t y : LinearMap.range P₁.toLinearMap) : X) =
          hA.semigroup.realOperator t (y : X)) ∧
      ∃ M₁ ≥ (1 : ℝ), ∃ M₂ ≥ (1 : ℝ),
        (∀ t : ℝ, t ≤ 0 → ∀ y : LinearMap.range P₁.toLinearMap,
          ‖leftGroup hr hh hfr t y‖ ≤ M₁ * Real.exp (β' * t) * ‖y‖) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ LinearMap.ker P₁.toLinearMap,
          ‖hA.semigroup.realOperator t x‖ ≤ M₂ * Real.exp (-β' * t) * ‖x‖) := by
  let hKer := isRealSectorial_partKer hA hr hh hfr
  have hker_spec : ∀ z ∈
      (isInvariantIdempotent_realRieszProjection hr hh hfr).partKer.complexify.spectrum,
      β ≤ z.re := fun z hz ↦ by
    rw [complexify_partKer_spectrum hr hh hfr] at hz
    exact hright z ⟨hz.1, fun hm ↦ hz.2 ⟨hz.1, hm⟩⟩
  obtain ⟨M₁, hM₁, hbound₁⟩ := norm_exp_neg_smul_realPartOnRange_le_of_le_re hr hh hfr hleft hβ'
  obtain ⟨M₂, hM₂, hbound₂⟩ := hKer.norm_semigroup_realOperator_le_exp_neg_of_le_re hker_spec hβ'
  refine ⟨fun t ↦ hA.semigroup_comm_realRieszProjection hr hh hfr t,
    fun _ ht y ↦ hA.coe_leftGroup_of_nonneg hr hh hfr ht y,
    M₁, hM₁, M₂, hM₂, fun t ht y ↦ ?_, fun t ht x hx ↦ ?_⟩
  · rw [leftGroup_apply]
    exact ((NormedSpace.exp ((-t) • realPartOnRange hr hh hfr)).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hbound₁ t ht) (norm_nonneg y))
  · let y : LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap := ⟨x, hx⟩
    have hcoe := hA.coe_partKer_semigroup_realOperator hr hh hfr t y
    change ‖hA.semigroup.realOperator t (y : X)‖ ≤ M₂ * Real.exp (-β' * t) * ‖(y : X)‖
    rw [← hcoe]
    have hny : ‖(hKer.semigroup.realOperator t y :
        LinearMap.ker (A.realRieszProjection r₁ r₂ h).toLinearMap)‖ ≤
        ‖hKer.semigroup.realOperator t‖ * ‖y‖ :=
      (hKer.semigroup.realOperator t).le_opNorm y
    exact hny.trans (mul_le_mul_of_nonneg_right (hbound₂ t ht) (norm_nonneg y))

/-- **Exact-rate Exponential Dichotomy Theorem (strict spectral gap, Henry [1981, §1.5])**:
If `A` is real sectorial, the boundary of `[r₁, r₂] × [-h, h]` avoids `A.complexify.spectrum`,
and `σ(A_ℂ) ∩ [r₁, r₂] × [-h, h] ⊆ {Re z < -β}` while `σ(A_ℂ) \ [r₁, r₂] × [-h, h] ⊆ {Re z > β}`,
then the exponential dichotomy holds with the exact exponent `β`. -/
theorem IsRealSectorial.exponential_dichotomy_of_lt_re {A : X →ₗ.[ℝ] X}
    (hA : A.IsRealSectorial) {r₁ r₂ h : ℝ} (hr : r₁ < r₂) (hh : 0 < h)
    (hfr : frontier (Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I)
      ((r₂ : ℂ) + (h : ℂ) * Complex.I)) ⊆ A.complexify.resolventSet)
    {β : ℝ}
    (hleft : ∀ z ∈ A.complexify.spectrum ∩
      Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I) ((r₂ : ℂ) + (h : ℂ) * Complex.I),
      z.re < -β)
    (hright : ∀ z ∈ A.complexify.spectrum \
      Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I) ((r₂ : ℂ) + (h : ℂ) * Complex.I),
      β < z.re) :
    let P₁ := A.realRieszProjection r₁ r₂ h
    (∀ t : ℝ, (hA.semigroup.realOperator t).comp P₁ = P₁.comp (hA.semigroup.realOperator t)) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ y : LinearMap.range P₁.toLinearMap,
        ((leftGroup hr hh hfr t y : LinearMap.range P₁.toLinearMap) : X) =
          hA.semigroup.realOperator t (y : X)) ∧
      ∃ M₁ ≥ (1 : ℝ), ∃ M₂ ≥ (1 : ℝ),
        (∀ t : ℝ, t ≤ 0 → ∀ y : LinearMap.range P₁.toLinearMap,
          ‖leftGroup hr hh hfr t y‖ ≤ M₁ * Real.exp (β * t) * ‖y‖) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ LinearMap.ker P₁.toLinearMap,
          ‖hA.semigroup.realOperator t x‖ ≤ M₂ * Real.exp (-β * t) * ‖x‖) := by
  let S : Set ℂ := A.complexify.spectrum ∩
    Complex.Rectangle ((r₁ : ℂ) - (h : ℂ) * Complex.I) ((r₂ : ℂ) + (h : ℂ) * Complex.I)
  have hS_cmp : IsCompact S :=
    (isCompact_uIcc.reProdIm isCompact_uIcc).inter_left A.complexify.isClosed_spectrum
  have hβ₁ : ∃ β₁ : ℝ, β < β₁ ∧ ∀ z ∈ S, z.re ≤ -β₁ := by
    rcases S.eq_empty_or_nonempty with hemp | hne
    · exact ⟨β + 1, lt_add_one β, fun z hz ↦ by simp [hemp] at hz⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hS_cmp.exists_isMaxOn hne Complex.continuous_re.continuousOn
      have hz₀_lt : z₀.re < -β := hleft z₀ hz₀
      refine ⟨-z₀.re, by linarith, fun z hz ↦ ?_⟩
      have hle : z.re ≤ z₀.re := hmax hz; linarith
  obtain ⟨β₁, hβ₁, hleft₁⟩ := hβ₁
  let hKer := isRealSectorial_partKer hA hr hh hfr
  have hker_spec : ∀ z ∈
      (isInvariantIdempotent_realRieszProjection hr hh hfr).partKer.complexify.spectrum,
      β < z.re := fun z hz ↦ by
    rw [complexify_partKer_spectrum hr hh hfr] at hz
    exact hright z ⟨hz.1, fun hm ↦ hz.2 ⟨hz.1, hm⟩⟩
  obtain ⟨β₂, hβ₂, hright₂⟩ := hKer.exists_le_re_of_lt_re hker_spec
  refine hA.exponential_dichotomy_of_le_re hr hh hfr
    (fun z hz ↦ (hleft₁ z hz).trans (neg_le_neg (min_le_left β₁ β₂)))
    (fun z hz ↦ (min_le_right β₁ β₂).trans (hright₂ z ?_))
    (lt_min hβ₁ hβ₂)
  rw [complexify_partKer_spectrum hr hh hfr]
  exact ⟨hz.1, fun hm ↦ hz.2 hm.2⟩

end ExponentialDichotomy

/-! ### 5. Concrete non-trivial two-dimensional hyperbolic witness -/

section Witness

private def coordProjFin2 (j : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ if i = j then x i else 0)
      map_add' := fun x y ↦ by
        ext i; dsimp only [PiLp.add_apply, WithLp.ofLp_toLp]; split_ifs <;> simp
      map_smul' := fun r x ↦ by
        ext i; dsimp only [PiLp.smul_apply, WithLp.ofLp_toLp, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp }
    1
    (fun x ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ if i = j then x i else 0)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        dsimp only [WithLp.ofLp_toLp]
        split_ifs <;> simp [sq_nonneg]
      change ‖WithLp.toLp 2 (fun i : Fin 2 ↦ if i = j then x i else 0)‖ ≤ ‖x‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = j then x i else 0)),
        norm_nonneg x])

private lemma coordProjFin2_apply (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    coordProjFin2 j x i = if i = j then x i else 0 := rfl

private lemma coordProjFin2_add :
    coordProjFin2 0 + coordProjFin2 1 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x i
  fin_cases i <;> simp [coordProjFin2_apply]

private lemma coordProjFin2_comp_self (j : Fin 2) :
    (coordProjFin2 j).comp (coordProjFin2 j) = coordProjFin2 j := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, coordProjFin2_apply]
  split_ifs <;> rfl

private lemma coordProjFin2_comp_ne {j k : Fin 2} (hjk : j ≠ k) :
    (coordProjFin2 j).comp (coordProjFin2 k) = 0 := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, coordProjFin2_apply]
  split_ifs with hij hik
  · exact absurd (hij.symm.trans hik) hjk
  · rfl
  · rfl

private lemma norm_coordProjFin2_le (j : Fin 2) : ‖coordProjFin2 j‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Concrete hyperbolic diagonal operator `diag (-1, 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
def diagNegOneOneRealPMap : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((-1 : ℝ) • coordProjFin2 0 + (1 : ℝ) • coordProjFin2 1).toLinearMap.toPMap ⊤

/-- The domain of `diagNegOneOneRealPMap` is `⊤`. -/
@[simp]
theorem diagNegOneOneRealPMap_domain : diagNegOneOneRealPMap.domain = ⊤ := by
  dsimp only [diagNegOneOneRealPMap]; rfl

/-- Coordinatewise evaluation of `diagNegOneOneRealPMap`. -/
@[simp]
theorem diagNegOneOneRealPMap_apply (x : diagNegOneOneRealPMap.domain) (i : Fin 2) :
    diagNegOneOneRealPMap x i = ![(-1 : ℝ), 1] i * (x : EuclideanSpace ℝ (Fin 2)) i := by
  dsimp only [diagNegOneOneRealPMap]
  change ((-1 : ℝ) • coordProjFin2 0 + (1 : ℝ) • coordProjFin2 1)
    (x : EuclideanSpace ℝ (Fin 2)) i = _
  fin_cases i <;> simp [coordProjFin2_apply]

private lemma isResolventAt_diagNegOneOne_of_ne {w : ℂ} (hw1 : w ≠ -1) (hw2 : w ≠ 1) :
    IsResolventAt diagNegOneOneRealPMap.complexify w
      ((w + 1)⁻¹ • (coordProjFin2 0).complexify + (w - 1)⁻¹ • (coordProjFin2 1).complexify) := by
  set P₀ := (coordProjFin2 0).complexify
  set P₁ := (coordProjFin2 1).complexify
  have hP₀₀ : ∀ z, P₀ (P₀ z) = P₀ z := fun z ↦ by
    change ((coordProjFin2 0).complexify.comp (coordProjFin2 0).complexify) z = P₀ z
    rw [← ContinuousLinearMap.complexify_comp, coordProjFin2_comp_self]
  have hP₁₁ : ∀ z, P₁ (P₁ z) = P₁ z := fun z ↦ by
    change ((coordProjFin2 1).complexify.comp (coordProjFin2 1).complexify) z = P₁ z
    rw [← ContinuousLinearMap.complexify_comp, coordProjFin2_comp_self]
  have hP₀₁ : ∀ z, P₀ (P₁ z) = 0 := fun z ↦ by
    change ((coordProjFin2 0).complexify.comp (coordProjFin2 1).complexify) z = 0
    rw [← ContinuousLinearMap.complexify_comp,
      coordProjFin2_comp_ne (by decide : (0 : Fin 2) ≠ 1),
      ContinuousLinearMap.complexify_zero, _root_.zero_apply]
  have hP₁₀ : ∀ z, P₁ (P₀ z) = 0 := fun z ↦ by
    change ((coordProjFin2 1).complexify.comp (coordProjFin2 0).complexify) z = 0
    rw [← ContinuousLinearMap.complexify_comp,
      coordProjFin2_comp_ne (by decide : (1 : Fin 2) ≠ 0),
      ContinuousLinearMap.complexify_zero, _root_.zero_apply]
  have hP_sum : ∀ z, P₀ z + P₁ z = z := fun z ↦ by
    change ((coordProjFin2 0).complexify + (coordProjFin2 1).complexify) z = z
    rw [← ContinuousLinearMap.complexify_add, coordProjFin2_add,
      ContinuousLinearMap.complexify_id, ContinuousLinearMap.id_apply]
  let T_C : Complexification (EuclideanSpace ℝ (Fin 2)) →L[ℂ]
      Complexification (EuclideanSpace ℝ (Fin 2)) := (-1 : ℂ) • P₀ + (1 : ℂ) • P₁
  have hA_eq : diagNegOneOneRealPMap.complexify = T_C.toLinearMap.toPMap ⊤ := by
    refine LinearPMap.ext (by ext z; simp [diagNegOneOneRealPMap_domain]) fun z _ _ ↦ ?_
    apply Complexification.ext
    · ext i; fin_cases i <;> simp [diagNegOneOneRealPMap_apply, T_C, P₀, P₁, coordProjFin2_apply]
    · ext i; fin_cases i <;> simp [diagNegOneOneRealPMap_apply, T_C, P₀, P₁, coordProjFin2_apply]
  let R : Complexification (EuclideanSpace ℝ (Fin 2)) →L[ℂ]
      Complexification (EuclideanSpace ℝ (Fin 2)) := (w + 1)⁻¹ • P₀ + (w - 1)⁻¹ • P₁
  rw [hA_eq]
  refine ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
  · have h1 : w + 1 ≠ 0 := by intro h; apply hw1; exact eq_neg_of_add_eq_zero_left h
    have h2 : w - 1 ≠ 0 := sub_ne_zero.mpr hw2
    have hPR₀ : P₀ (R y) = (w + 1)⁻¹ • P₀ y := by
      dsimp only [R]; rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        P₀.map_add, P₀.map_smul, P₀.map_smul, hP₀₀, hP₀₁, smul_zero, add_zero]
    have hPR₁ : P₁ (R y) = (w - 1)⁻¹ • P₁ y := by
      dsimp only [R]; rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        P₁.map_add, P₁.map_smul, P₁.map_smul, hP₁₀, hP₁₁, smul_zero, zero_add]
    have hTR : T_C (R y) = -(P₀ (R y)) + P₁ (R y) := by
      dsimp only [T_C]; rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, neg_one_smul,
        one_smul]
    change w • R y - T_C (R y) = y
    rw [hTR, hPR₀, hPR₁]
    change w • ((w + 1)⁻¹ • P₀ y + (w - 1)⁻¹ • P₁ y) -
      (-((w + 1)⁻¹ • P₀ y) + (w - 1)⁻¹ • P₁ y) = y
    rw [smul_add, smul_smul, smul_smul]
    calc (w * (w + 1)⁻¹) • P₀ y + (w * (w - 1)⁻¹) • P₁ y -
          (-((w + 1)⁻¹ • P₀ y) + (w - 1)⁻¹ • P₁ y)
        = ((w + 1) * (w + 1)⁻¹) • P₀ y + ((w - 1) * (w - 1)⁻¹) • P₁ y := by
            simp only [add_mul, sub_mul, one_mul, add_smul, sub_smul]; abel
      _ = P₀ y + P₁ y := by rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, one_smul, one_smul]
      _ = y := hP_sum y
  · have h1 : w + 1 ≠ 0 := by intro h; apply hw1; exact eq_neg_of_add_eq_zero_left h
    have h2 : w - 1 ≠ 0 := sub_ne_zero.mpr hw2
    set z : Complexification (EuclideanSpace ℝ (Fin 2)) :=
      (x : Complexification (EuclideanSpace ℝ (Fin 2)))
    change R (w • z - T_C z) = z
    have hTz : T_C z = -(P₀ z) + P₁ z := by
      dsimp only [T_C]; rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, neg_one_smul,
        one_smul]
    rw [hTz]
    have hP₀z : P₀ (w • z - (-(P₀ z) + P₁ z)) = (w + 1) • P₀ z := by
      rw [P₀.map_sub, P₀.map_add, P₀.map_neg, P₀.map_smul, hP₀₀, hP₀₁, add_zero, sub_neg_eq_add,
        add_smul, one_smul]
    have hP₁z : P₁ (w • z - (-(P₀ z) + P₁ z)) = (w - 1) • P₁ z := by
      rw [P₁.map_sub, P₁.map_add, P₁.map_neg, P₁.map_smul, hP₁₀, hP₁₁, neg_zero, zero_add,
        sub_smul, one_smul]
    dsimp only [R]
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, hP₀z, hP₁z,
      smul_smul, smul_smul, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, one_smul, one_smul]
    exact hP_sum z

/-- `diagNegOneOneRealPMap` is shifted real sectorial with shift `2` and angle `0`. -/
theorem isShiftedRealSectorial_diagNegOneOneRealPMap :
    diagNegOneOneRealPMap.IsShiftedRealSectorial 2 0 := by
  set P₀ := (coordProjFin2 0).complexify
  set P₁ := (coordProjFin2 1).complexify
  have hshift_res : ∀ {u : ℂ}, u ≠ 1 → u ≠ 3 →
      IsResolventAt (diagNegOneOneRealPMap.complexify.subScalar (-((2 : ℝ) : ℂ))) u
        ((u - 1)⁻¹ • P₀ + (u - 3)⁻¹ • P₁) := fun {u} hu1 hu3 ↦ by
    have heq1 : u + -((2 : ℝ) : ℂ) + 1 = u - 1 := by push_cast; ring
    have heq2 : u + -((2 : ℝ) : ℂ) - 1 = u - 3 := by push_cast; ring
    have hne1 : u + -((2 : ℝ) : ℂ) ≠ -1 := fun h ↦ hu1 (by push_cast at h; linear_combination h)
    have hne2 : u + -((2 : ℝ) : ℂ) ≠ 1 := fun h ↦ hu3 (by push_cast at h; linear_combination h)
    rw [TauCeti.LinearPMap.isResolventAt_subScalar_iff, ← heq1, ← heq2]
    exact isResolventAt_diagNegOneOne_of_ne hne1 hne2
  have hnot : ∀ {u : ℂ}, u ∉ Complex.closedSector 0 → u ≠ 1 ∧ u ≠ 3 := fun hu ↦
    ⟨fun h ↦ hu (by rw [h, Complex.closedSector_zero_eq]; norm_num),
     fun h ↦ hu (by rw [h, Complex.closedSector_zero_eq]; norm_num)⟩
  have h0_res : (0 : ℂ) ∈
      (diagNegOneOneRealPMap.complexify.subScalar (-((2 : ℝ) : ℂ))).resolventSet :=
    (hshift_res (by norm_num) (by norm_num)).mem_resolventSet
  refine (isShiftedRealSectorial_iff diagNegOneOneRealPMap 2 0).mpr ⟨by positivity, h0_res, ?_⟩
  rw [isSectorialOfAngle_iff]
  refine ⟨le_rfl, Real.pi_pos, isClosed_of_mem_resolventSet h0_res, ?_, fun w hw ↦ ?_,
    fun θ hθ0 _ ↦ ?_⟩
  · have htop : ((diagNegOneOneRealPMap.complexify.subScalar (-((2 : ℝ) : ℂ))).domain :
        Set (Complexification (EuclideanSpace ℝ (Fin 2)))) = Set.univ := by
      ext z; simp [diagNegOneOneRealPMap_domain]
    rw [htop]; exact dense_univ
  · by_contra hnot_mem
    obtain ⟨hw1, hw3⟩ := hnot hnot_mem
    exact (mem_spectrum_iff _ w).mp hw (hshift_res hw1 hw3).mem_resolventSet
  · set θ₀ : ℝ := min θ (Real.pi / 4)
    have hθ₀0 : 0 < θ₀ := lt_min hθ0 (by positivity)
    have hθ₀π : θ₀ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    have hsin_pos : 0 < Real.sin θ₀ :=
      Real.sin_pos_of_pos_of_lt_pi hθ₀0 (by linarith [Real.pi_pos])
    refine ⟨2 * (1 + (Real.sin θ₀)⁻¹), by positivity, fun w hw ↦ ?_⟩
    have hw₀ : w ∉ Complex.closedSector θ₀ :=
      fun hm ↦ hw (Complex.closedSector_mono (min_le_left _ _) hm)
    obtain ⟨hw1, hw3⟩ := hnot fun hm ↦ hw₀ (Complex.closedSector_mono hθ₀0.le hm)
    rw [resolvent_eq_of_isResolventAt (hshift_res hw1 hw3)]
    have hdiv : ∀ {r : ℝ} (hr : 0 < r),
        ‖w‖ / ‖w - (r : ℂ)‖ ≤ 1 + (Real.sin θ₀)⁻¹ := fun {r} hr ↦ by
      have hdist := norm_sub_ofReal_ge_sin_mul hθ₀0 hθ₀π hr hw₀
      have hne : 0 < ‖w - (r : ℂ)‖ := lt_of_lt_of_le (mul_pos hr hsin_pos) hdist
      rw [div_le_iff₀ hne]
      have htri : ‖w‖ ≤ ‖w - (r : ℂ)‖ + r := by
        simpa [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hr.le] using
          norm_add_le (w - (r : ℂ)) (r : ℂ)
      have hr_le : r ≤ (Real.sin θ₀)⁻¹ * ‖w - (r : ℂ)‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hsin_pos]; exact hdist
      linarith
    have hdiv1 : ‖w‖ / ‖w - 1‖ ≤ 1 + (Real.sin θ₀)⁻¹ := by
      simpa using hdiv (r := 1) one_pos
    have hdiv3 : ‖w‖ / ‖w - 3‖ ≤ 1 + (Real.sin θ₀)⁻¹ := by
      simpa using hdiv (r := 3) (by norm_num)
    have hnormP₀ : ‖P₀‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_complexify]; exact norm_coordProjFin2_le 0
    have hnormP₁ : ‖P₁‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_complexify]; exact norm_coordProjFin2_le 1
    calc ‖w • ((w - 1)⁻¹ • P₀ + (w - 3)⁻¹ • P₁)‖
        = ‖(w / (w - 1)) • P₀ + (w / (w - 3)) • P₁‖ := by
            congr 1; rw [smul_add, smul_smul, smul_smul]; rfl
      _ ≤ ‖(w / (w - 1)) • P₀‖ + ‖(w / (w - 3)) • P₁‖ := norm_add_le _ _
      _ = (‖w‖ / ‖w - 1‖) * ‖P₀‖ + (‖w‖ / ‖w - 3‖) * ‖P₁‖ := by simp only [norm_smul, norm_div]
      _ ≤ (1 + (Real.sin θ₀)⁻¹) * 1 + (1 + (Real.sin θ₀)⁻¹) * 1 := by
            refine add_le_add
              (mul_le_mul hdiv1 hnormP₀ (norm_nonneg _) (by positivity))
              (mul_le_mul hdiv3 hnormP₁ (norm_nonneg _) (by positivity))
      _ = 2 * (1 + (Real.sin θ₀)⁻¹) := by ring

/-- The complexified spectrum of `diagNegOneOneRealPMap` is `{-1, 1}`. -/
theorem spectrum_complexify_diagNegOneOneRealPMap :
    diagNegOneOneRealPMap.complexify.spectrum = {(-1 : ℂ), (1 : ℂ)} := by
  ext w
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact (diagNegOneOneRealPMap.complexify.mem_spectrum_iff w).mp hw
      (isResolventAt_diagNegOneOne_of_ne hnot.1 hnot.2).mem_resolventSet
  · rw [diagNegOneOneRealPMap.complexify.mem_spectrum_iff]
    intro hw_res
    obtain ⟨R, hR⟩ := mem_resolventSet_iff.mp hw_res
    have hdom : ∀ j : Fin 2, ofReal (WithLp.toLp 2 fun i : Fin 2 ↦ if i = j then (1 : ℝ) else 0) ∈
        diagNegOneOneRealPMap.complexify.domain := fun _ ↦ by
      simp [diagNegOneOneRealPMap_domain]
    rcases hw with rfl | rfl
    · let e₀ : Complexification (EuclideanSpace ℝ (Fin 2)) :=
        ofReal (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
      have he₀_ne : e₀ ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun v : Complexification (EuclideanSpace ℝ (Fin 2)) ↦ v.re 0) h
        simp [e₀] at h0
      have happ : diagNegOneOneRealPMap.complexify ⟨e₀, hdom 0⟩ = (-1 : ℂ) • e₀ := by
        apply Complexification.ext <;> ext i <;> fin_cases i <;>
          simp [e₀, diagNegOneOneRealPMap_apply]
      have h0 : (-1 : ℂ) • e₀ - diagNegOneOneRealPMap.complexify ⟨e₀, hdom 0⟩ = 0 := by
        rw [happ, sub_self]
      have hrec := hR.apply_smul_sub ⟨e₀, hdom 0⟩
      dsimp only at hrec
      rw [h0, _root_.map_zero] at hrec
      exact he₀_ne hrec.symm
    · let e₁ : Complexification (EuclideanSpace ℝ (Fin 2)) :=
        ofReal (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0)
      have he₁_ne : e₁ ≠ 0 := fun h ↦ by
        have h1 := congrArg (fun v : Complexification (EuclideanSpace ℝ (Fin 2)) ↦ v.re 1) h
        simp [e₁] at h1
      have happ : diagNegOneOneRealPMap.complexify ⟨e₁, hdom 1⟩ = (1 : ℂ) • e₁ := by
        apply Complexification.ext <;> ext i <;> fin_cases i <;>
          simp [e₁, diagNegOneOneRealPMap_apply]
      have h0 : (1 : ℂ) • e₁ - diagNegOneOneRealPMap.complexify ⟨e₁, hdom 1⟩ = 0 := by
        rw [happ, sub_self]
      have hrec := hR.apply_smul_sub ⟨e₁, hdom 1⟩
      dsimp only at hrec
      rw [h0, _root_.map_zero] at hrec
      exact he₁_ne hrec.symm

/-- **Concrete hyperbolic exponential dichotomy witness**: splitting `diag (-1, 1)` on
`EuclideanSpace ℝ (Fin 2)` along `[-2, -1/2] × [-1, 1]` yields a nontrivial real Riesz projection
`P₁` (`P₁ ≠ 0` and `P₁ ≠ id`), an exact `β = 1 / 2` backward exponential bound on `range P₁` for
`t ≤ 0` extending `hA.semigroup`, and an exact `β = 1 / 2` forward exponential bound on `ker P₁`
for `t ≥ 0`. -/
theorem diagNegOneOneRealPMap_dichotomy_witness :
    let A := diagNegOneOneRealPMap
    let hA := isShiftedRealSectorial_diagNegOneOneRealPMap.isRealSectorial
    let hr : (-2 : ℝ) < -(1 / 2 : ℝ) := by norm_num
    let hh : (0 : ℝ) < 1 := by norm_num
    have hfr : frontier (Complex.Rectangle (((-2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * Complex.I)
        (((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)) ⊆
        A.complexify.resolventSet := by
      intro w hw
      by_contra hnot
      have hsp : w ∈ A.complexify.spectrum := (A.complexify.mem_spectrum_iff w).mpr hnot
      rw [spectrum_complexify_diagNegOneOneRealPMap] at hsp
      rw [Complex.frontier_rectangle] at hw
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, Complex.sub_im, Complex.mul_im,
        zero_sub, Complex.add_re, Complex.add_im, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_one, Set.mem_union, Complex.mem_reProdIm,
        Set.mem_uIcc, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hsp with rfl | rfl <;> norm_num at hw
    let P₁ := A.realRieszProjection (-2) (-(1 / 2)) 1
    P₁ ≠ 0 ∧ P₁ ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ t : ℝ,
        (hA.semigroup.realOperator t).comp P₁ = P₁.comp (hA.semigroup.realOperator t)) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ y : LinearMap.range P₁.toLinearMap,
        ((leftGroup hr hh hfr t y : LinearMap.range P₁.toLinearMap) :
          EuclideanSpace ℝ (Fin 2)) =
          hA.semigroup.realOperator t (y : EuclideanSpace ℝ (Fin 2))) ∧
      ∃ M₁ ≥ (1 : ℝ), ∃ M₂ ≥ (1 : ℝ),
        (∀ t : ℝ, t ≤ 0 → ∀ y : LinearMap.range P₁.toLinearMap,
          ‖leftGroup hr hh hfr t y‖ ≤ M₁ * Real.exp ((1 / 2 : ℝ) * t) * ‖y‖) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ LinearMap.ker P₁.toLinearMap,
          ‖hA.semigroup.realOperator t x‖ ≤
            M₂ * Real.exp (-(1 / 2 : ℝ) * t) * ‖x‖) := by
  intro A hA hr hh hfr P₁
  have hm1 : (-1 : ℂ) ∈ A.complexify.spectrum ∩
      Complex.Rectangle (((-2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * Complex.I)
        (((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) := by
    refine ⟨by rw [spectrum_complexify_diagNegOneOneRealPMap]; simp, ?_⟩
    rw [Complex.Rectangle, Complex.mem_reProdIm]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, Complex.add_re, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.sub_im, Complex.mul_im,
      zero_sub, Complex.add_im, Complex.ofReal_one, Set.mem_uIcc]
    constructor <;> left <;> constructor <;> norm_num
  have hp1_not : (1 : ℂ) ∉ Complex.Rectangle (((-2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * Complex.I)
      (((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.Rectangle, Complex.mem_reProdIm]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.add_re, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat, Set.mem_uIcc]
    intro ⟨hre, _⟩
    rcases hre with h | h <;> norm_num at h
  have hP_ne0 : P₁ ≠ 0 := fun h0 ↦ by
    have hC0 : A.complexify.rieszProjection (Complex.rectPolygon
        (((-2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * Complex.I)
        (((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)).contourCycle = 0 := by
      rw [← complexify_realRieszProjection hfr]
      change P₁.complexify = 0
      rw [h0, ContinuousLinearMap.complexify_zero]
    have hsc := A.complexify.isSpectralCycle_rectPolygon_contourCycle (by norm_num)
      (by norm_num) hfr
    exact A.complexify.rieszProjection_ne_zero_of_nonempty hsc ⟨-1, hm1⟩ hC0
  have hP_ne1 : P₁ ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun hid ↦ by
    have hker_sp : (1 : ℂ) ∈
        (isInvariantIdempotent_realRieszProjection hr hh hfr).partKer.complexify.spectrum := by
      rw [complexify_partKer_spectrum hr hh hfr]
      refine ⟨by rw [spectrum_complexify_diagNegOneOneRealPMap]; simp, fun hm ↦ hp1_not hm.2⟩
    have hsub : Subsingleton (Complexification (LinearMap.ker P₁.toLinearMap)) :=
      ⟨fun u v ↦ Complexification.ext
        (Subtype.ext (by
          have hu : u.re.1 = 0 := by
            have := DFunLike.congr_fun hid u.re.1
            have hu0 : P₁ u.re.1 = 0 := u.re.2
            rw [ContinuousLinearMap.id_apply, hu0] at this; exact this.symm
          have hv : v.re.1 = 0 := by
            have := DFunLike.congr_fun hid v.re.1
            have hv0 : P₁ v.re.1 = 0 := v.re.2
            rw [ContinuousLinearMap.id_apply, hv0] at this; exact this.symm
          rw [hu, hv]))
        (Subtype.ext (by
          have hu : u.im.1 = 0 := by
            have := DFunLike.congr_fun hid u.im.1
            have hu0 : P₁ u.im.1 = 0 := u.im.2
            rw [ContinuousLinearMap.id_apply, hu0] at this; exact this.symm
          have hv : v.im.1 = 0 := by
            have := DFunLike.congr_fun hid v.im.1
            have hv0 : P₁ v.im.1 = 0 := v.im.2
            rw [ContinuousLinearMap.id_apply, hv0] at this; exact this.symm
          rw [hu, hv]))⟩
    have h1_res : (1 : ℂ) ∈
        (isInvariantIdempotent_realRieszProjection hr hh hfr).partKer.complexify.resolventSet := by
      rw [mem_resolventSet_iff]
      exact ⟨0, fun _ ↦ Submodule.zero_mem _, fun y ↦ Subsingleton.elim _ _,
        fun x ↦ Subsingleton.elim _ _⟩
    exact (mem_spectrum_iff _ (1 : ℂ)).mp hker_sp h1_res
  have hleft : ∀ z ∈ A.complexify.spectrum ∩
      Complex.Rectangle (((-2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * Complex.I)
        (((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I), z.re < -(1 / 2 : ℝ) :=
    fun z ⟨hz, hzR⟩ ↦ by
      rw [spectrum_complexify_diagNegOneOneRealPMap] at hz
      rcases hz with rfl | rfl
      · norm_num
      · exact absurd hzR hp1_not
  have hright : ∀ z ∈ A.complexify.spectrum \
      Complex.Rectangle (((-2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * Complex.I)
        (((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I), (1 / 2 : ℝ) < z.re :=
    fun z ⟨hz, hzR⟩ ↦ by
      rw [spectrum_complexify_diagNegOneOneRealPMap] at hz
      rcases hz with rfl | rfl
      · exact absurd hm1.2 hzR
      · norm_num
  obtain ⟨hcomm, hext, M₁, hM₁, M₂, hM₂, hbd₁, hbd₂⟩ :=
    hA.exponential_dichotomy_of_lt_re hr hh hfr hleft hright
  exact ⟨hP_ne0, hP_ne1, hcomm, hext, M₁, hM₁, M₂, hM₂, hbd₁, hbd₂⟩

end Witness

end LinearPMap

end
