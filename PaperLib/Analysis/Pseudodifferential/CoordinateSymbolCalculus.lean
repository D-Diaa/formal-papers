/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Classical

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol

/-!
# Normal-Coordinate Symbol Calculus on `CoordinateSpace n`

Reusable building blocks and derivative identities for homogeneous and classical symbols in
normal coordinates on `TauCeti.CoordinateSpace n`, supporting explicit Kohn–Nirenberg composition
and parametrix computations.
-/

public section

noncomputable section

open Finset Metric
open scoped BigOperators ContDiff Topology RealInnerProductSpace

namespace WodzickiResidue

open TauCeti

section BuildingBlocks

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private noncomputable def coordIdCLM (c : Fin n) :
    CoordinateSpace n →L[ℝ] (F →L[ℂ] F) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (x.ofLp c : ℂ) • ContinuousLinearMap.id ℂ F
      map_add' := fun x y ↦ by simp [add_smul]
      map_smul' := fun r x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        conv_rhs => rw [← smul_assoc, Complex.real_smul]
        rw [Complex.ofReal_mul] }

private theorem coordIdCLM_apply (c : Fin n) (x : CoordinateSpace n) :
    coordIdCLM (F := F) c x = (x.ofLp c : ℂ) • ContinuousLinearMap.id ℂ F :=
  rfl

private theorem coordIdCLM_single (c j : Fin n) :
    coordIdCLM (F := F) c (EuclideanSpace.single j (1 : ℝ)) =
      if c = j then ContinuousLinearMap.id ℂ F else 0 := by
  have hcoord : (EuclideanSpace.single j (1 : ℝ)).ofLp c = if c = j then (1 : ℝ) else 0 := by
    simp
  rw [coordIdCLM_apply, hcoord]
  split_ifs <;> simp

private theorem real_smul_eq_complex (r : ℝ) (w : F) : r • w = (r : ℂ) • w := by
  rw [← smul_one_smul ℂ r w, Complex.real_smul, mul_one]

/-- Constant fiber endomorphism lifted to an order-`0` `HomogeneousSymbol`. -/
def constEndo [FiniteDimensional ℂ F] (T : F →ₗ[ℂ] F) :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F 0 :=
  HomogeneousSymbol.mk' (fun _ ↦ T.toContinuousLinearMap) contDiffOn_const
    fun _ _ _ _ _ ↦ by simp

/-- Value of `constEndo T` at `(x, ξ)` for `ξ ≠ 0`. -/
theorem coefficient_constEndo [FiniteDimensional ℂ F] (T : F →ₗ[ℂ] F)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (constEndo (n := n) T).coefficient (x, ξ) = T.toContinuousLinearMap :=
  HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ

/-- Spatial derivatives of `constEndo T` vanish. -/
@[simp]
theorem constEndo_spatialDeriv [FiniteDimensional ℂ F] (T : F →ₗ[ℂ] F)
    (v : CoordinateSpace n) :
    (constEndo (n := n) T).spatialDeriv v = 0 := by
  refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [HomogeneousSymbol.coefficient_spatialDeriv _ _, HomogeneousSymbol.coefficient_zero,
    Pi.zero_apply]
  have hfun : (fun y ↦ (constEndo (n := n) T).coefficient (y, ξ)) =
      fun _ ↦ T.toContinuousLinearMap := by
    ext1 y; exact coefficient_constEndo T y hξ
  rw [hfun, fderiv_const_apply]; rfl

/-- Frequency derivatives of `constEndo T` vanish. -/
@[simp]
theorem constEndo_frequencyDeriv [FiniteDimensional ℂ F] (T : F →ₗ[ℂ] F)
    (w : CoordinateSpace n) :
    (constEndo (n := n) T).frequencyDeriv w = 0 := by
  refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [HomogeneousSymbol.coefficient_frequencyDeriv _ _ hξ, HomogeneousSymbol.coefficient_zero,
    Pi.zero_apply]
  have hev : (fun η ↦ (constEndo (n := n) T).coefficient (x, η)) =ᶠ[𝓝 ξ]
      fun _ ↦ T.toContinuousLinearMap := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with η hη
    exact coefficient_constEndo T x hη
  rw [hev.fderiv_eq, fderiv_const_apply]; rfl

/-- Spatial derivatives of the identity symbol vanish. -/
theorem id_spatialDeriv (v : CoordinateSpace n) :
    (HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F).spatialDeriv v = 0 := by
  refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [HomogeneousSymbol.coefficient_spatialDeriv _ _, HomogeneousSymbol.coefficient_zero,
    Pi.zero_apply]
  have hfun : (fun y ↦ (HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F).coefficient
      (y, ξ)) = fun _ ↦ ContinuousLinearMap.id ℂ F := by
    ext1 y; exact HomogeneousSymbol.coefficient_id (hξ := hξ)
  rw [hfun, fderiv_const_apply]; rfl

/-- Frequency derivatives of the identity symbol vanish. -/
theorem id_frequencyDeriv (w : CoordinateSpace n) :
    (HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F).frequencyDeriv w = 0 := by
  refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [HomogeneousSymbol.coefficient_frequencyDeriv _ _ hξ, HomogeneousSymbol.coefficient_zero,
    Pi.zero_apply]
  have hev : (fun η ↦ (HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F).coefficient
      (x, η)) =ᶠ[𝓝 ξ] fun _ ↦ ContinuousLinearMap.id ℂ F := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with η hη
    exact HomogeneousSymbol.coefficient_id (hξ := hη)
  rw [hev.fderiv_eq, fderiv_const_apply]; rfl

/-- Spatial coordinate function `x^c` viewed as an order-`0` `HomogeneousSymbol`. -/
def xCoord (c : Fin n) :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F 0 :=
  HomogeneousSymbol.mk' (fun p ↦ coordIdCLM (F := F) c p.1)
    ((coordIdCLM (F := F) c).contDiff.comp contDiff_fst).contDiffOn
    fun _ _ _ _ _ ↦ by simp

/-- Value of `xCoord c` at `(x, ξ)` for `ξ ≠ 0`. -/
theorem coefficient_xCoord (c : Fin n) (x : CoordinateSpace n)
    {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (xCoord (n := n) (F := F) c).coefficient (x, ξ) =
      (x.ofLp c : ℂ) • ContinuousLinearMap.id ℂ F :=
  HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ

/-- Evaluation of `xCoord c` at `x = 0`. -/
@[simp]
theorem coefficient_xCoord_zero (c : Fin n) (ξ : CoordinateSpace n) :
    (xCoord (n := n) (F := F) c).coefficient (0, ξ) = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ; exact (xCoord c).zero_covector 0
  · rw [coefficient_xCoord c 0 hξ]; simp

/-- Spatial derivative of `xCoord c` in the `j`-th coordinate direction. -/
theorem xCoord_spatialDeriv (c j : Fin n) :
    (xCoord (n := n) (F := F) c).spatialDeriv (EuclideanSpace.single j 1) =
      if c = j then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0 := by
  refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [HomogeneousSymbol.coefficient_spatialDeriv _ _]
  have hfun : (fun y ↦ (xCoord (n := n) (F := F) c).coefficient (y, ξ)) =
      coordIdCLM (F := F) c := by
    ext1 y; exact coefficient_xCoord c y hξ
  rw [hfun, ContinuousLinearMap.fderiv, coordIdCLM_single]
  split_ifs with h
  · simp [HomogeneousSymbol.coefficient_id (hξ := hξ)]
  · simp

/-- Frequency derivatives of `xCoord c` vanish. -/
@[simp]
theorem xCoord_frequencyDeriv (c : Fin n) (w : CoordinateSpace n) :
    (xCoord (n := n) (F := F) c).frequencyDeriv w = 0 := by
  refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [HomogeneousSymbol.coefficient_frequencyDeriv _ _ hξ, HomogeneousSymbol.coefficient_zero,
    Pi.zero_apply]
  have hev : (fun η ↦ (xCoord (n := n) (F := F) c).coefficient (x, η)) =ᶠ[𝓝 ξ]
      fun _ ↦ (x.ofLp c : ℂ) • ContinuousLinearMap.id ℂ F := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with η hη
    exact coefficient_xCoord c x hη
  rw [hev.fderiv_eq, fderiv_const_apply]; rfl

/-- Frequency coordinate function `ξ_a` viewed as an order-`1` `HomogeneousSymbol`. -/
def xiCoord (a : Fin n) :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F 1 :=
  HomogeneousSymbol.mk' (fun p ↦ coordIdCLM (F := F) a p.2)
    ((coordIdCLM (F := F) a).contDiff.comp contDiff_snd).contDiffOn
    fun _ _ _ _ _ ↦ by
      simp only [coordIdCLM_apply, PiLp.smul_apply, smul_eq_mul, Real.rpow_one]
      conv_rhs => rw [← smul_assoc, Complex.real_smul]
      rw [Complex.ofReal_mul]

/-- Value of `xiCoord a` at `(x, ξ)` for `ξ ≠ 0`. -/
theorem coefficient_xiCoord (a : Fin n) (x : CoordinateSpace n)
    {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (xiCoord (n := n) (F := F) a).coefficient (x, ξ) =
      (ξ.ofLp a : ℂ) • ContinuousLinearMap.id ℂ F :=
  HomogeneousSymbol.coefficient_mk'_of_ne_zero _ _ _ hξ

/-- Spatial derivatives of `xiCoord a` vanish. -/
@[simp]
theorem xiCoord_spatialDeriv (a : Fin n) (v : CoordinateSpace n) :
    (xiCoord (n := n) (F := F) a).spatialDeriv v = 0 := by
  refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [HomogeneousSymbol.coefficient_spatialDeriv _ _, HomogeneousSymbol.coefficient_zero,
    Pi.zero_apply]
  have hfun : (fun y ↦ (xiCoord (n := n) (F := F) a).coefficient (y, ξ)) =
      fun _ ↦ (ξ.ofLp a : ℂ) • ContinuousLinearMap.id ℂ F := by
    ext1 y; exact coefficient_xiCoord a y hξ
  rw [hfun, fderiv_const_apply]; rfl

/-- Frequency derivative of `xiCoord a` in the `j`-th coordinate direction. -/
theorem xiCoord_frequencyDeriv (a j : Fin n) :
    (xiCoord (n := n) (F := F) a).frequencyDeriv (EuclideanSpace.single j 1) =
      (if a = j then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0
        ).castDegree (by ring) := by
  refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [HomogeneousSymbol.coefficient_frequencyDeriv _ _ hξ, HomogeneousSymbol.coefficient_castDegree]
  have hev : (fun η ↦ (xiCoord (n := n) (F := F) a).coefficient (x, η)) =ᶠ[𝓝 ξ]
      coordIdCLM (F := F) a := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with η hη
    exact coefficient_xiCoord a x hη
  rw [hev.fderiv_eq, ContinuousLinearMap.fderiv, coordIdCLM_single]
  split_ifs with h
  · simp [HomogeneousSymbol.coefficient_id (hξ := hξ)]
  · simp

/-- Spatial derivatives of `‖ξ‖^r` vanish. -/
theorem normRpow_spatialDeriv (r : ℝ) (v : CoordinateSpace n) :
    (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F r).spatialDeriv v =
      0 := by
  refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [HomogeneousSymbol.coefficient_spatialDeriv _ _, HomogeneousSymbol.coefficient_zero,
    Pi.zero_apply]
  have hfun : (fun y ↦
      (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F r).coefficient
        (y, ξ)) = fun _ ↦ ‖ξ‖ ^ r • ContinuousLinearMap.id ℂ F := by
    ext1 y; exact HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F r hξ
  rw [hfun, fderiv_const_apply]; rfl

/-- Frequency derivative `∂_{ξ_j}(‖ξ‖^r) = r ξ_j ‖ξ‖^{r - 2}`. -/
theorem normRpow_frequencyDeriv (r : ℝ) (j : Fin n) :
    (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F r).frequencyDeriv
        (EuclideanSpace.single j 1) =
      ((r : ℂ) • ((xiCoord (n := n) (F := F) j).comp
        (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F (r - 2)))
      ).castDegree (by ring) := by
  refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [HomogeneousSymbol.coefficient_frequencyDeriv _ _ hξ,
    HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_smul,
    Pi.smul_apply, HomogeneousSymbol.coefficient_comp, coefficient_xiCoord j x hξ,
    HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F (r - 2) hξ]
  have hev : (fun η ↦
      (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F r).coefficient
        (x, η)) =ᶠ[𝓝 ξ]
      fun η ↦ ‖η‖ ^ r • ContinuousLinearMap.id ℂ F := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with η hη
    exact HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F r hη
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hsq : HasFDerivAt (fun η : CoordinateSpace n ↦ ‖η‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ ξ) ξ :=
    (hasFDerivAt_id ξ).norm_sq.congr_fderiv (by ext w; simp)
  have hrpow : HasFDerivAt (fun η : CoordinateSpace n ↦ (‖η‖ ^ 2) ^ (r / 2))
      ((r / 2 * (‖ξ‖ ^ 2) ^ (r / 2 - 1)) • ((2 : ℝ) • innerSL ℝ ξ)) ξ :=
    hsq.rpow_const (Or.inl (pow_pos hnorm_pos 2).ne')
  have heq_rpow : (fun η : CoordinateSpace n ↦ (‖η‖ ^ 2) ^ (r / 2)) =
      fun η ↦ ‖η‖ ^ r := by
    ext1 η
    rw [← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul (norm_nonneg η)]
    congr 1; ring
  rw [heq_rpow] at hrpow
  have hsmul : HasFDerivAt (fun η : CoordinateSpace n ↦ ‖η‖ ^ r • ContinuousLinearMap.id ℂ F)
      (((r / 2 * (‖ξ‖ ^ 2) ^ (r / 2 - 1)) • ((2 : ℝ) • innerSL ℝ ξ)).smulRight
        (ContinuousLinearMap.id ℂ F)) ξ :=
    hrpow.smul_const (ContinuousLinearMap.id ℂ F)
  rw [hev.fderiv_eq, hsmul.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply]
  rw [real_inner_comm, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
  simp only [smul_eq_mul]
  have hpow_eq : (‖ξ‖ ^ 2) ^ (r / 2 - 1) = ‖ξ‖ ^ (r - 2) := by
    rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ)]
    congr 1; ring
  rw [hpow_eq]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply]
  rw [real_smul_eq_complex _ v, real_smul_eq_complex (‖ξ‖ ^ (r - 2)) v, smul_smul, smul_smul]
  congr 1; push_cast; ring

/-- Spatial derivative distributes over finite sums of `HomogeneousSymbol`s. -/
theorem sum_spatialDeriv {ι : Type*} {d : ℝ} (s : Finset ι)
    (f : ι → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F d)
    (v : CoordinateSpace n) :
    (∑ i ∈ s, f i).spatialDeriv v = ∑ i ∈ s, (f i).spatialDeriv v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HomogeneousSymbol.zero_spatialDeriv]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, HomogeneousSymbol.add_spatialDeriv, ih, Finset.sum_insert hi]

/-- Frequency derivative distributes over finite sums of `HomogeneousSymbol`s. -/
theorem sum_frequencyDeriv {ι : Type*} {d : ℝ} (s : Finset ι)
    (f : ι → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F d)
    (w : CoordinateSpace n) :
    (∑ i ∈ s, f i).frequencyDeriv w = ∑ i ∈ s, (f i).frequencyDeriv w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HomogeneousSymbol.zero_frequencyDeriv]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, HomogeneousSymbol.add_frequencyDeriv, ih, Finset.sum_insert hi]

/-- First frequency derivatives at `x = 0` depend only on the slice `η ↦ p.coefficient (0, η)`. -/
theorem coefficient_frequencyDeriv_congr_zero {d : ℝ}
    (p q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F d)
    (hpq : ∀ η : CoordinateSpace n, η ≠ 0 → p.coefficient (0, η) = q.coefficient (0, η))
    (w : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (p.frequencyDeriv w).coefficient (0, ξ) = (q.frequencyDeriv w).coefficient (0, ξ) := by
  rw [HomogeneousSymbol.coefficient_frequencyDeriv _ _ hξ,
    HomogeneousSymbol.coefficient_frequencyDeriv _ _ hξ]
  have hev : (fun η ↦ p.coefficient (0, η)) =ᶠ[𝓝 ξ] fun η ↦ q.coefficient (0, η) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with η hη
    exact hpq η hη
  rw [hev.fderiv_eq]

/-- Second frequency derivatives at `x = 0` depend only on `η ↦ p.coefficient (0, η)`. -/
theorem coefficient_frequencyDeriv2_congr_zero {d : ℝ}
    (p q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F d)
    (hpq : ∀ η : CoordinateSpace n, η ≠ 0 → p.coefficient (0, η) = q.coefficient (0, η))
    (v w : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((p.frequencyDeriv v).frequencyDeriv w).coefficient (0, ξ) =
      ((q.frequencyDeriv v).frequencyDeriv w).coefficient (0, ξ) :=
  coefficient_frequencyDeriv_congr_zero (p.frequencyDeriv v) (q.frequencyDeriv v)
    (fun _ hη ↦ coefficient_frequencyDeriv_congr_zero p q hpq v hη) w hξ

/-- First spatial derivatives of `x^c x^d` vanish at `x = 0`. -/
theorem xCoordPair_spatialDeriv_zero (c d e : Fin n) (ξ : CoordinateSpace n) :
    (((xCoord (n := n) (F := F) c).comp (xCoord d)).spatialDeriv
      (EuclideanSpace.single e 1)).coefficient (0, ξ) = 0 := by
  rw [HomogeneousSymbol.spatialDeriv_comp, HomogeneousSymbol.coefficient_add, Pi.add_apply,
    HomogeneousSymbol.coefficient_comp, HomogeneousSymbol.coefficient_comp,
    xCoord_spatialDeriv, xCoord_spatialDeriv, coefficient_xCoord_zero, coefficient_xCoord_zero]
  simp

/-- Second spatial derivatives of `x^c x^d` at `x = 0` equal `δ_{cf} δ_{de} + δ_{ce} δ_{df}`. -/
theorem xCoordPair_spatialDeriv2_zero (c d f e : Fin n) {ξ : CoordinateSpace n}
    (hξ : ξ ≠ 0) :
    ((((xCoord (n := n) (F := F) c).comp (xCoord d)).spatialDeriv
      (EuclideanSpace.single f 1)).spatialDeriv
      (EuclideanSpace.single e 1)).coefficient (0, ξ) =
      ((if c = f ∧ d = e then (1 : ℂ) else 0) +
        if c = e ∧ d = f then (1 : ℂ) else 0) • ContinuousLinearMap.id ℂ F := by
  rw [HomogeneousSymbol.spatialDeriv_comp, HomogeneousSymbol.add_spatialDeriv,
    xCoord_spatialDeriv, xCoord_spatialDeriv]
  have hleft :
      (((if c = f then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0).comp
        (xCoord d)).spatialDeriv (EuclideanSpace.single e 1)).coefficient (0, ξ) =
      (if c = f ∧ d = e then (1 : ℂ) else 0) • ContinuousLinearMap.id ℂ F := by
    by_cases hcf : c = f
    · simp only [hcf, ite_true, HomogeneousSymbol.spatialDeriv_comp, id_spatialDeriv,
        HomogeneousSymbol.zero_comp, zero_add, HomogeneousSymbol.coefficient_comp,
        HomogeneousSymbol.coefficient_id (hξ := hξ), xCoord_spatialDeriv]
      by_cases hde : d = e
      · simp [hde, HomogeneousSymbol.coefficient_id (hξ := hξ)]
      · simp [hde]
    · simp [hcf, HomogeneousSymbol.zero_comp, HomogeneousSymbol.zero_spatialDeriv]
  have hright :
      (((xCoord (n := n) (F := F) c).comp
        (if d = f then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0)
      ).spatialDeriv (EuclideanSpace.single e 1)).coefficient (0, ξ) =
      (if c = e ∧ d = f then (1 : ℂ) else 0) • ContinuousLinearMap.id ℂ F := by
    by_cases hdf : d = f
    · simp only [hdf, ite_true, HomogeneousSymbol.spatialDeriv_comp, id_spatialDeriv,
        HomogeneousSymbol.comp_zero, add_zero, HomogeneousSymbol.coefficient_comp,
        HomogeneousSymbol.coefficient_id (hξ := hξ), xCoord_spatialDeriv]
      by_cases hce : c = e
      · simp [hce, HomogeneousSymbol.coefficient_id (hξ := hξ)]
      · simp [hce]
    · simp [hdf, HomogeneousSymbol.comp_zero, HomogeneousSymbol.zero_spatialDeriv]
  rw [HomogeneousSymbol.coefficient_add, Pi.add_apply, hleft, hright, ← add_smul]

end BuildingBlocks

section ThreeTermAndSharp

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Assemble a `ClassicalSymbol` of order `d` with top three homogeneous terms `t₀`, `t₁`, `t₂`. -/
def mkThreeTermSymbol {d : ℝ} (χ : FrequencyCutoff (CoordinateSpace n))
    (t₀ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F d)
    (t₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 1))
    (t₂ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 2)) :
    ClassicalSymbol n F F d :=
  ClassicalSymbol.ofHomogeneous χ t₀
    + ClassicalSymbol.inclusion 1 (by push_cast; ring) (ClassicalSymbol.ofHomogeneous χ t₁)
    + ClassicalSymbol.inclusion 2 (by push_cast; ring) (ClassicalSymbol.ofHomogeneous χ t₂)

/-- Coefficient of term `0` of `mkThreeTermSymbol`. -/
@[simp]
theorem mkThreeTermSymbol_term_zero {d : ℝ} (χ : FrequencyCutoff (CoordinateSpace n))
    (t₀ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F d)
    (t₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 1))
    (t₂ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 2)) :
    ((mkThreeTermSymbol χ t₀ t₁ t₂).term 0).coefficient = t₀.coefficient := by
  simp only [mkThreeTermSymbol, ClassicalSymbol.term_add, HomogeneousSymbol.coefficient_add]
  rw [ClassicalSymbol.term_inclusion_of_lt 1 (by push_cast; ring) _ (by omega),
    ClassicalSymbol.term_inclusion_of_lt 2 (by push_cast; ring) _ (by omega),
    HomogeneousSymbol.coefficient_zero, add_zero, add_zero,
    ← ClassicalSymbol.coefficient_principal, ClassicalSymbol.principal_ofHomogeneous]

/-- Coefficient of term `1` of `mkThreeTermSymbol`. -/
@[simp]
theorem mkThreeTermSymbol_term_one {d : ℝ} (χ : FrequencyCutoff (CoordinateSpace n))
    (t₀ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F d)
    (t₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 1))
    (t₂ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 2)) :
    ((mkThreeTermSymbol χ t₀ t₁ t₂).term 1).coefficient = t₁.coefficient := by
  simp only [mkThreeTermSymbol, ClassicalSymbol.term_add, HomogeneousSymbol.coefficient_add]
  rw [ClassicalSymbol.term_ofHomogeneous_succ χ t₀ 0,
    ClassicalSymbol.term_inclusion_of_lt 2 (by push_cast; ring) _ (by omega),
    HomogeneousSymbol.coefficient_zero, zero_add, add_zero]
  have h1 : ((ClassicalSymbol.inclusion 1 (by push_cast; ring : d - 1 = d - (1 : ℕ))
      (ClassicalSymbol.ofHomogeneous χ t₁)).term (1 + 0)).coefficient = t₁.coefficient := by
    rw [ClassicalSymbol.term_inclusion_add, HomogeneousSymbol.coefficient_castDegree,
      ← ClassicalSymbol.coefficient_principal, ClassicalSymbol.principal_ofHomogeneous]
  simpa using h1

/-- Coefficient of term `2` of `mkThreeTermSymbol`. -/
@[simp]
theorem mkThreeTermSymbol_term_two {d : ℝ} (χ : FrequencyCutoff (CoordinateSpace n))
    (t₀ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F d)
    (t₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 1))
    (t₂ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 2)) :
    ((mkThreeTermSymbol χ t₀ t₁ t₂).term 2).coefficient = t₂.coefficient := by
  simp only [mkThreeTermSymbol, ClassicalSymbol.term_add, HomogeneousSymbol.coefficient_add]
  rw [ClassicalSymbol.term_ofHomogeneous_succ χ t₀ 1, HomogeneousSymbol.coefficient_zero, zero_add]
  have h1 : ((ClassicalSymbol.inclusion 1 (by push_cast; ring : d - 1 = d - (1 : ℕ))
      (ClassicalSymbol.ofHomogeneous χ t₁)).term (1 + 1)).coefficient = 0 := by
    rw [ClassicalSymbol.term_inclusion_add, HomogeneousSymbol.coefficient_castDegree,
      ClassicalSymbol.term_ofHomogeneous_succ χ t₁ 0, HomogeneousSymbol.coefficient_zero]
  have h2 : ((ClassicalSymbol.inclusion 2 (by push_cast; ring : d - 2 = d - (2 : ℕ))
      (ClassicalSymbol.ofHomogeneous χ t₂)).term (2 + 0)).coefficient = t₂.coefficient := by
    rw [ClassicalSymbol.term_inclusion_add, HomogeneousSymbol.coefficient_castDegree,
      ← ClassicalSymbol.coefficient_principal, ClassicalSymbol.principal_ofHomogeneous]
  change (((ClassicalSymbol.inclusion 1 _ _).term (1 + 1)).coefficient +
    ((ClassicalSymbol.inclusion 2 _ _).term (2 + 0)).coefficient) = _
  rw [h1, h2, zero_add]

/-- Symbol equality for term `0` of `mkThreeTermSymbol`. -/
theorem mkThreeTermSymbol_term_zero_eq {d : ℝ} (χ : FrequencyCutoff (CoordinateSpace n))
    (t₀ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F d)
    (t₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 1))
    (t₂ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 2)) :
    (mkThreeTermSymbol χ t₀ t₁ t₂).term 0 = t₀.castDegree (by simp) :=
  HomogeneousSymbol.ext_of_ne_zero fun x ξ _ ↦ by
    rw [HomogeneousSymbol.coefficient_castDegree]
    exact congrFun (mkThreeTermSymbol_term_zero χ t₀ t₁ t₂) (x, ξ)

/-- Symbol equality for term `1` of `mkThreeTermSymbol`. -/
theorem mkThreeTermSymbol_term_one_eq {d : ℝ} (χ : FrequencyCutoff (CoordinateSpace n))
    (t₀ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F d)
    (t₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 1))
    (t₂ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 2)) :
    (mkThreeTermSymbol χ t₀ t₁ t₂).term 1 = t₁.castDegree (by push_cast; ring) :=
  HomogeneousSymbol.ext_of_ne_zero fun x ξ _ ↦ by
    rw [HomogeneousSymbol.coefficient_castDegree]
    exact congrFun (mkThreeTermSymbol_term_one χ t₀ t₁ t₂) (x, ξ)

/-- Symbol equality for term `2` of `mkThreeTermSymbol`. -/
theorem mkThreeTermSymbol_term_two_eq {d : ℝ} (χ : FrequencyCutoff (CoordinateSpace n))
    (t₀ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F d)
    (t₁ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 1))
    (t₂ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) F F (d - 2)) :
    (mkThreeTermSymbol χ t₀ t₁ t₂).term 2 = t₂.castDegree (by push_cast; ring) :=
  HomogeneousSymbol.ext_of_ne_zero fun x ξ _ ↦ by
    rw [HomogeneousSymbol.coefficient_castDegree]
    exact congrFun (mkThreeTermSymbol_term_two χ t₀ t₁ t₂) (x, ξ)

/-- Coefficient of the `k = 0` Kohn–Nirenberg composition term `a.sharpTerm b 0` at index `q`. -/
theorem coefficient_sharpTerm_zero {d d' : ℝ}
    (a : ClassicalSymbol n F F d') (b : ClassicalSymbol n F F d) (q : ℕ)
    (z : CoordinateSpace n × CoordinateSpace n) :
    ((a.sharpTerm b 0).term q).coefficient z =
      ∑ i ∈ range (q + 1), ((a.term i).coefficient z).comp ((b.term (q - i)).coefficient z) := by
  rw [ClassicalSymbol.sharpTerm_zero, ClassicalSymbol.term_inclusion_zero _ _ q,
    HomogeneousSymbol.coefficient_castDegree, ClassicalSymbol.term_comp,
    ClassicalSymbol.coefficient_compTerms]

/-- Coefficient of the `k = 1` Kohn–Nirenberg composition term `a.sharpTerm b 1` at index `q`. -/
theorem coefficient_sharpTerm_one {d d' : ℝ}
    (a : ClassicalSymbol n F F d') (b : ClassicalSymbol n F F d) (q : ℕ)
    (z : CoordinateSpace n × CoordinateSpace n) :
    ((a.sharpTerm b 1).term q).coefficient z =
      (-Complex.I) • ∑ e : Fin n, ∑ i ∈ range (q + 1),
        (((a.term i).frequencyDeriv (EuclideanSpace.single e 1)).coefficient z).comp
          (((b.term (q - i)).spatialDeriv (EuclideanSpace.single e 1)).coefficient z) := by
  rw [ClassicalSymbol.sharpTerm_succ a b 0, ClassicalSymbol.term_inclusion_zero _ _ q,
    HomogeneousSymbol.coefficient_castDegree, ClassicalSymbol.term_smul,
    HomogeneousSymbol.coefficient_smul, Pi.smul_apply, ClassicalSymbol.term_sum,
    HomogeneousSymbol.coefficient_sum, Finset.sum_apply]
  have hc : (-Complex.I / (((0 : ℕ) : ℂ) + 1)) = -Complex.I := by norm_num
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [coefficient_sharpTerm_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ClassicalSymbol.term_frequencyDeriv, ClassicalSymbol.term_spatialDeriv,
    HomogeneousSymbol.coefficient_castDegree]

/-- Coefficient of the `k = 2` Kohn–Nirenberg composition term `a.sharpTerm b 2` at index `0`. -/
theorem coefficient_sharpTerm_two_zero {d d' : ℝ}
    (a : ClassicalSymbol n F F d') (b : ClassicalSymbol n F F d)
    (z : CoordinateSpace n × CoordinateSpace n) :
    ((a.sharpTerm b 2).term 0).coefficient z =
      (-1 / 2 : ℂ) • ∑ f : Fin n, ∑ e : Fin n,
        ((((a.term 0).frequencyDeriv (EuclideanSpace.single f 1)).frequencyDeriv
          (EuclideanSpace.single e 1)).coefficient z).comp
          ((((b.term 0).spatialDeriv (EuclideanSpace.single f 1)).spatialDeriv
            (EuclideanSpace.single e 1)).coefficient z) := by
  rw [ClassicalSymbol.sharpTerm_succ a b 1, ClassicalSymbol.term_inclusion_zero _ _ 0,
    HomogeneousSymbol.coefficient_castDegree, ClassicalSymbol.term_smul,
    HomogeneousSymbol.coefficient_smul, Pi.smul_apply, ClassicalSymbol.term_sum,
    HomogeneousSymbol.coefficient_sum, Finset.sum_apply]
  have h1 : ∀ f : Fin n,
      (((ClassicalSymbol.frequencyDeriv f a).sharpTerm (ClassicalSymbol.spatialDeriv f b) 1).term
        0).coefficient z =
      (-Complex.I) • ∑ e : Fin n,
        ((((a.term 0).frequencyDeriv (EuclideanSpace.single f 1)).frequencyDeriv
          (EuclideanSpace.single e 1)).coefficient z).comp
          ((((b.term 0).spatialDeriv (EuclideanSpace.single f 1)).spatialDeriv
            (EuclideanSpace.single e 1)).coefficient z) := by
    intro f
    rw [coefficient_sharpTerm_one]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [zero_add, Finset.range_one, Finset.sum_singleton,
      ClassicalSymbol.term_frequencyDeriv, ClassicalSymbol.term_spatialDeriv,
      HomogeneousSymbol.frequencyDeriv_castDegree, HomogeneousSymbol.coefficient_castDegree]
  simp_rw [h1, ← Finset.smul_sum, smul_smul]
  congr 1
  push_cast
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc (-Complex.I / ((1 : ℂ) + 1)) * -Complex.I = (Complex.I * Complex.I) / 2 := by ring
    _ = -1 / 2 := by rw [hi]

end ThreeTermAndSharp

end WodzickiResidue

end

end
