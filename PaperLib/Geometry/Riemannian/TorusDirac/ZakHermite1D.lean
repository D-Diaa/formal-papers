/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.TorusDirac.ThetaBundle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.HilbertBasis

/-!
# One-dimensional Zak--Hermite basis and `L²` section embedding on the unit cube

This module defines the open unit cube `PaperLib.TorusDirac.unitCube`, the `L²` space
`PaperLib.TorusDirac.L2Cube`, the embedding `PaperLib.TorusDirac.sectionToL2` of smooth sections
of the Hermitian theta bundle `PaperLib.TorusDirac.ThetaFiber m γ` into
`PaperLib.TorusDirac.L2Cube m γ`, the `(2π)^{1/4}`-rescaled one-dimensional Hermite functions
`PaperLib.TorusDirac.rescaledHermite`, and the one-dimensional Zak--Hermite functions
`PaperLib.TorusDirac.zakHermite1D` together with their smoothness, lattice equivariance,
covariant derivative ladder identities, orthonormality, and `L²`-completeness on
`(0, 1) × (0, 1)`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.TorusDirac.unitCube`, `PaperLib.TorusDirac.L2Cube`,
  `PaperLib.TorusDirac.sectionToL2`: open unit cube and `L²` embedding of smooth sections of the
  theta bundle.
* `PaperLib.TorusDirac.rescaledHermite`, `PaperLib.TorusDirac.rescaledHermiteBasis`:
  `(2π)^{1/4}`-rescaled Hermite functions and their `L²(ℝ)` Hilbert basis.
* `PaperLib.TorusDirac.zakHermite1D`, `PaperLib.TorusDirac.zakHermite1DLp`: smooth equivariant
  one-dimensional Zak--Hermite functions and their `L²((0, 1) × (0, 1), ℂ)` classes.

## References

* J. Zak, *Finite translations in solid-state physics*, Phys. Rev. Lett. **19** (1967),
  1385–1387.
* G. B. Folland, *Harmonic Analysis in Phase Space*, Ann. of Math. Stud., vol. 122, Princeton
  Univ. Press, 1989.
-/

public section

noncomputable section

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal

namespace PaperLib.TorusDirac

/-! ### Section 1: Open unit cube and `L²` embedding of smooth sections -/

/-- The open unit cube `(0, 1)ⁿ ⊂ ℝⁿ`. -/
abbrev unitCube (n : ℕ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1

/-- Square-integrable `EuclideanSpace ℂ γ`-valued functions on the open unit cube `(0, 1)^{2m}`. -/
abbrev L2Cube (m : ℕ) (γ : Type*) [Fintype γ] :=
  MeasureTheory.Lp (EuclideanSpace ℂ γ) 2 (MeasureTheory.volume.restrict (unitCube (2 * m)))

theorem measurableSet_unitCube (n : ℕ) : MeasurableSet (unitCube n) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

theorem volume_unitCube (n : ℕ) : volume (unitCube n) = 1 := by
  rw [unitCube, volume_pi_pi]
  simp [Real.volume_Ioo]

theorem isFiniteMeasure_unitCube (n : ℕ) :
    IsFiniteMeasure (volume.restrict (unitCube n)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩

private local instance instIsFiniteMeasureUnitCube (n : ℕ) :
    IsFiniteMeasure (volume.restrict (unitCube n)) :=
  isFiniteMeasure_unitCube n

theorem memLp_two_of_continuous_unitCube {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin n → ℝ) → E} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (unitCube n)) := by
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube n)] with v hv
  exact hC v fun i _ ↦ Ioo_subset_Icc_self (hv i trivial)

/-- Embed a smooth section of `ThetaFiber m γ` into `L2Cube m γ` via its equivariant lift on the
open unit cube `(0, 1)^{2m}`. -/
def sectionToL2 (m : ℕ) {γ : Type*} [Fintype γ]
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ γ, ThetaFiber m γ⟯) : L2Cube m γ :=
  (memLp_two_of_continuous_unitCube (contDiff_liftSection s).continuous).toLp (liftSection s)

theorem sectionToL2_ae (m : ℕ) {γ : Type*} [Fintype γ]
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ γ, ThetaFiber m γ⟯) :
    (sectionToL2 m s : (Fin (2 * m) → ℝ) →
      EuclideanSpace ℂ γ) =ᵐ[volume.restrict (unitCube (2 * m))]
      liftSection s :=
  MemLp.coeFn_toLp _

theorem inner_sectionToL2 (m : ℕ) {γ : Type*} [Fintype γ]
    (s t : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ γ, ThetaFiber m γ⟯) :
    ⟪sectionToL2 m s, sectionToL2 m t⟫_ℂ =
      ∫ v in unitCube (2 * m), ⟪liftSection s v, liftSection t v⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sectionToL2_ae m s, sectionToL2_ae m t] with v hsv htv
  rw [hsv, htv]

theorem norm_sectionToL2_sq (m : ℕ) {γ : Type*} [Fintype γ]
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ γ, ThetaFiber m γ⟯) :
    ‖sectionToL2 m s‖ ^ 2 = ∫ v in unitCube (2 * m), ‖liftSection s v‖ ^ 2 := by
  have hre := congr_arg Complex.re (inner_sectionToL2 m s s)
  rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq (𝕜 := ℂ)] at hre
  rw [hre, ← integral_re]
  · refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (liftSection s v)
  · have hcont : Continuous fun v ↦ ⟪liftSection s v, liftSection s v⟫_ℂ :=
      (contDiff_liftSection s).continuous.inner (contDiff_liftSection s).continuous
    exact (memLp_two_of_continuous_unitCube hcont).integrable one_le_two

@[simp] theorem sectionToL2_zero (m : ℕ) {γ : Type*} [Fintype γ] :
    sectionToL2 m (0 : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ γ, ThetaFiber m γ⟯) = 0 := by
  refine Lp.ext ?_
  filter_upwards [sectionToL2_ae m (0 : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ γ,
    ThetaFiber m γ⟯), Lp.coeFn_zero (EuclideanSpace ℂ γ) 2
      (volume.restrict (unitCube (2 * m)))] with v h1 h2
  rw [h1, h2, liftSection_zero, Pi.zero_apply]

theorem sectionToL2_add (m : ℕ) {γ : Type*} [Fintype γ]
    (s t : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ γ, ThetaFiber m γ⟯) :
    sectionToL2 m (s + t) = sectionToL2 m s + sectionToL2 m t := by
  refine Lp.ext ?_
  filter_upwards [sectionToL2_ae m (s + t), sectionToL2_ae m s, sectionToL2_ae m t,
    Lp.coeFn_add (sectionToL2 m s) (sectionToL2 m t)] with v hst hs ht hadd
  rw [hst, hadd, Pi.add_apply, hs, ht, liftSection_add, Pi.add_apply]

theorem sectionToL2_sub (m : ℕ) {γ : Type*} [Fintype γ]
    (s t : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ γ, ThetaFiber m γ⟯) :
    sectionToL2 m (s - t) = sectionToL2 m s - sectionToL2 m t := by
  refine Lp.ext ?_
  filter_upwards [sectionToL2_ae m (s - t), sectionToL2_ae m s, sectionToL2_ae m t,
    Lp.coeFn_sub (sectionToL2 m s) (sectionToL2 m t)] with v hst hs ht hsub
  rw [hst, hsub, Pi.sub_apply, hs, ht, liftSection_sub, Pi.sub_apply]

theorem sectionToL2_smul_real (m : ℕ) {γ : Type*} [Fintype γ] (r : ℝ)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ γ, ThetaFiber m γ⟯) :
    sectionToL2 m (r • s) = r • sectionToL2 m s := by
  refine Lp.ext ?_
  filter_upwards [sectionToL2_ae m (r • s), sectionToL2_ae m s,
    Lp.coeFn_smul r (sectionToL2 m s)] with v hrs hs hsmul
  rw [hrs, hsmul, Pi.smul_apply, hs, liftSection_smul_real, Pi.smul_apply]

theorem sectionToL2_mapSectionCLM_smul (m : ℕ) {γ : Type*} [Fintype γ] (c : ℂ)
    (s : Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ γ, ThetaFiber m γ⟯) :
    sectionToL2 m (mapSectionCLM (c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ γ)) s) =
      c • sectionToL2 m s := by
  refine Lp.ext ?_
  filter_upwards [sectionToL2_ae m
      (mapSectionCLM (c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ γ)) s),
    sectionToL2_ae m s, Lp.coeFn_smul c (sectionToL2 m s)] with v hcs hs hsmul
  rw [hcs, hsmul, Pi.smul_apply, hs, liftSection_mapSectionCLM]
  rfl

/-! ### Section 2: Rescaled one-dimensional Hermite functions -/

/-- The `(2π)^{1/4}`-rescaled one-dimensional Hermite function
`h̃_k(t) = (2π)^{1/4} h_k(√(2π) t)`. -/
def rescaledHermite (k : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.pi) ^ (1 / 4 : ℝ) * TauCeti.hermiteFunction k (Real.sqrt (2 * Real.pi) * t)

theorem rescaledHermite_def (k : ℕ) :
    rescaledHermite k = fun t ↦
      (2 * Real.pi) ^ (1 / 4 : ℝ) * TauCeti.hermiteFunction k (Real.sqrt (2 * Real.pi) * t) :=
  (rfl)

theorem rescaledHermite_apply (k : ℕ) (t : ℝ) :
    rescaledHermite k t =
      (2 * Real.pi) ^ (1 / 4 : ℝ) * TauCeti.hermiteFunction k (Real.sqrt (2 * Real.pi) * t) :=
  (rfl)

private theorem rescaledHermite_eq_twoPiHermiteFunction (k : ℕ) (t : ℝ) :
    rescaledHermite k t = TauCeti.twoPiHermiteFunction k t := by
  rw [rescaledHermite_apply, TauCeti.twoPiHermiteFunction_def]
  congr 1
  have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos]
  norm_num

theorem contDiff_rescaledHermite (k : ℕ) : ContDiff ℝ ∞ (rescaledHermite k) := by
  have hfun : rescaledHermite k = fun t ↦ Complex.reCLM (TauCeti.twoPiHermiteSchwartzMap k t) := by
    funext t
    rw [rescaledHermite_eq_twoPiHermiteFunction, TauCeti.twoPiHermiteSchwartzMap_apply]
    simp
  rw [hfun]
  exact Complex.reCLM.contDiff.comp ((TauCeti.twoPiHermiteSchwartzMap k).smooth (⊤ : ℕ∞))

/-- Rapid decay of all iterated derivatives of `rescaledHermite k`. -/
theorem decay_iteratedDeriv_rescaledHermite (k d p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (1 + |t|) ^ p * ‖iteratedDeriv d (rescaledHermite k) t‖ ≤ C := by
  have hfun : (fun t : ℝ ↦ (rescaledHermite k t : ℂ)) = ⇑(TauCeti.twoPiHermiteSchwartzMap k) := by
    funext t
    rw [rescaledHermite_eq_twoPiHermiteFunction, TauCeti.twoPiHermiteSchwartzMap_apply]
  have hnorm : ∀ t : ℝ, ‖iteratedDeriv d (rescaledHermite k) t‖ =
      ‖iteratedFDeriv ℝ d (TauCeti.twoPiHermiteSchwartzMap k) t‖ := fun t ↦ by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← hfun]
    have hcomp : (fun x : ℝ ↦ (rescaledHermite k x : ℂ)) = Complex.ofRealCLM ∘ rescaledHermite k :=
      rfl
    rw [hcomp, Complex.ofRealCLM.iteratedFDeriv_comp_left (contDiff_rescaledHermite k).contDiffAt
      (by simp)]
    exact (Complex.ofRealLI.norm_compContinuousMultilinearMap _).symm
  have hpow : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      |t| ^ j * ‖iteratedDeriv d (rescaledHermite k) t‖ ≤ C := fun j ↦ by
    obtain ⟨C, hC⟩ := (TauCeti.twoPiHermiteSchwartzMap k).decay' j d
    refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
    rw [hnorm t]
    exact (hC t).trans (le_max_left _ _)
  choose C hC0 hC using hpow
  refine ⟨∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * C j,
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hC0 j), fun t ↦ ?_⟩
  rw [add_comm, add_pow, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [one_pow, mul_one]
  rw [mul_comm (|t| ^ j), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC j t) (Nat.cast_nonneg _)

/-- Multiplication ladder identity for `rescaledHermite`. -/
theorem mul_rescaledHermite (k : ℕ) (t : ℝ) :
    2 * Real.pi * t * rescaledHermite k t =
      Real.sqrt (Real.pi * ((k : ℝ) + 1)) * rescaledHermite (k + 1) t +
        Real.sqrt (Real.pi * (k : ℝ)) * rescaledHermite (k - 1) t := by
  simp only [rescaledHermite_eq_twoPiHermiteFunction]
  have h := congr_arg (fun z ↦ 2 * Real.pi * z) (TauCeti.mul_twoPiHermiteFunction k t)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcoeff : ∀ a : ℝ, 0 ≤ a →
      2 * Real.pi * (Real.sqrt (a / 2) / Real.sqrt (2 * Real.pi)) = Real.sqrt (Real.pi * a) := by
    intro a _
    have hsq : 2 * Real.pi = Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) :=
      (Real.mul_self_sqrt hpi.le).symm
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    calc 2 * Real.pi * (Real.sqrt (a / 2) / Real.sqrt (2 * Real.pi))
        = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
            (Real.sqrt (a / 2) / Real.sqrt (2 * Real.pi)) := by rw [← hsq]
      _ = Real.sqrt (2 * Real.pi) * Real.sqrt (a / 2) := by
            rw [mul_assoc, mul_div_cancel₀ _ hne]
      _ = Real.sqrt (2 * Real.pi * (a / 2)) := (Real.sqrt_mul hpi.le _).symm
      _ = Real.sqrt (Real.pi * a) := by ring_nf
  calc 2 * Real.pi * t * TauCeti.twoPiHermiteFunction k t
      = 2 * Real.pi * (t * TauCeti.twoPiHermiteFunction k t) := by ring
    _ = 2 * Real.pi * ((Real.sqrt (((k : ℝ) + 1) / 2) / Real.sqrt (2 * Real.pi)) *
          TauCeti.twoPiHermiteFunction (k + 1) t +
          (Real.sqrt ((k : ℝ) / 2) / Real.sqrt (2 * Real.pi)) *
          TauCeti.twoPiHermiteFunction (k - 1) t) := h
    _ = Real.sqrt (Real.pi * ((k : ℝ) + 1)) * TauCeti.twoPiHermiteFunction (k + 1) t +
          Real.sqrt (Real.pi * (k : ℝ)) * TauCeti.twoPiHermiteFunction (k - 1) t := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, hcoeff ((k : ℝ) + 1) (by positivity),
            hcoeff (k : ℝ) (by positivity)]

/-- Derivative ladder identity (`HasDerivAt`) for `rescaledHermite`. -/
theorem hasDerivAt_rescaledHermite (k : ℕ) (t : ℝ) :
    HasDerivAt (rescaledHermite k)
      (Real.sqrt (Real.pi * (k : ℝ)) * rescaledHermite (k - 1) t -
        Real.sqrt (Real.pi * ((k : ℝ) + 1)) * rescaledHermite (k + 1) t) t := by
  have hfun : rescaledHermite k = TauCeti.twoPiHermiteFunction k :=
    funext (rescaledHermite_eq_twoPiHermiteFunction k)
  rw [hfun]
  have h := TauCeti.hasDerivAt_twoPiHermiteFunction k t
  have hcoeff : ∀ a : ℝ, 0 ≤ a →
      Real.sqrt (2 * Real.pi) * Real.sqrt (a / 2) = Real.sqrt (Real.pi * a) := fun a _ ↦ by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  convert h using 1
  simp only [rescaledHermite_eq_twoPiHermiteFunction]
  rw [mul_sub, ← mul_assoc, ← mul_assoc, hcoeff (k : ℝ) (by positivity),
    hcoeff ((k : ℝ) + 1) (by positivity)]

/-- Derivative ladder identity for `rescaledHermite`. -/
theorem deriv_rescaledHermite (k : ℕ) (t : ℝ) :
    deriv (rescaledHermite k) t =
      Real.sqrt (Real.pi * (k : ℝ)) * rescaledHermite (k - 1) t -
        Real.sqrt (Real.pi * ((k : ℝ) + 1)) * rescaledHermite (k + 1) t :=
  (hasDerivAt_rescaledHermite k t).deriv

/-- Complete orthonormal `L²(ℝ)` Hilbert basis formed by the rescaled Hermite functions. -/
def rescaledHermiteBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  TauCeti.twoPiHermiteHilbertBasis ℂ

theorem rescaledHermiteBasis_ae (k : ℕ) :
    (rescaledHermiteBasis k : ℝ → ℂ) =ᵐ[volume] fun t ↦ (rescaledHermite k t : ℂ) := by
  change (TauCeti.twoPiHermiteHilbertBasis ℂ k : ℝ → ℂ) =ᵐ[volume] _
  rw [TauCeti.coe_twoPiHermiteHilbertBasis]
  filter_upwards [TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) k] with t ht
  rw [ht, rescaledHermite_eq_twoPiHermiteFunction]
  rfl

/-! ### Section 3: One-dimensional Zak--Hermite function -/

/-- The one-dimensional Zak--Hermite function
`Z_k(x, y) = ∑_{n ∈ ℤ} e^{2πi n x} h̃_k(y + n)`. -/
def zakHermite1D (k : ℕ) (x y : ℝ) : ℂ :=
  ∑' n : ℤ,
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) * (rescaledHermite k (y +
      (n : ℝ)) : ℂ)

theorem zakHermite1D_def (k : ℕ) :
    zakHermite1D k = fun (x y : ℝ) ↦
      ∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
        (rescaledHermite k (y + (n : ℝ)) : ℂ) :=
  (rfl)

theorem zakHermite1D_apply (k : ℕ) (x y : ℝ) :
    zakHermite1D k x y =
      ∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
        (rescaledHermite k (y + (n : ℝ)) : ℂ) :=
  (rfl)

private theorem summable_inv_one_add_abs_sq :
    Summable fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable fun k : ℕ ↦ ((1 + (k : ℝ)) ^ 2)⁻¹ := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    refine h.congr fun k ↦ ?_
    simp [add_comm]
  exact ⟨hnat.congr fun k ↦ by simp, hnat.congr fun k ↦ by simp⟩

private theorem decay_rescaledHermite_shift (k d p : ℕ) (y₀ r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (y : ℝ), y ∈ Metric.ball y₀ r →
      (1 + |(n : ℝ)|) ^ p * ‖iteratedDeriv d (rescaledHermite k) (y + (n : ℝ))‖ ≤ C := by
  obtain ⟨C₀, hC₀, hdec⟩ := decay_iteratedDeriv_rescaledHermite k d p
  refine ⟨(1 + |y₀| + r) ^ p * C₀, by positivity, fun n y hy ↦ ?_⟩
  have hyb : |y| ≤ |y₀| + r := by
    have hdist : |y - y₀| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy
    have htri : |y| ≤ |y - y₀| + |y₀| := by
      simpa [sub_add_cancel] using abs_add_le (y - y₀) y₀
    linarith
  have h1 : 1 + |(n : ℝ)| ≤ (1 + |y₀| + r) * (1 + |y + (n : ℝ)|) := by
    have htri : |(n : ℝ)| ≤ |y + (n : ℝ)| + |y| := by
      have hsum : |(y + (n : ℝ)) + (-y)| ≤ |y + (n : ℝ)| + |-y| := abs_add_le _ _
      rw [add_neg_cancel_comm, abs_neg] at hsum
      exact hsum
    have hnn : 0 ≤ (|y₀| + r) * |y + (n : ℝ)| := by positivity
    nlinarith
  have hpow : (1 + |(n : ℝ)|) ^ p ≤ (1 + |y₀| + r) ^ p * (1 + |y + (n : ℝ)|) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 p
  calc (1 + |(n : ℝ)|) ^ p * ‖iteratedDeriv d (rescaledHermite k) (y + (n : ℝ))‖
      ≤ ((1 + |y₀| + r) ^ p * (1 + |y + (n : ℝ)|) ^ p) *
          ‖iteratedDeriv d (rescaledHermite k) (y + (n : ℝ))‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (1 + |y₀| + r) ^ p *
          ((1 + |y + (n : ℝ)|) ^ p * ‖iteratedDeriv d (rescaledHermite k) (y + (n : ℝ))‖) := by
        ring
    _ ≤ (1 + |y₀| + r) ^ p * C₀ :=
        mul_le_mul_of_nonneg_left (hdec (y + (n : ℝ))) (by positivity)

private theorem norm_exp_two_pi_I_mul (n : ℤ) (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) =
      ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem summable_zakHermite1D_term (k : ℕ) (x y : ℝ) :
    Summable fun n : ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
        (rescaledHermite k (y + (n : ℝ)) : ℂ) := by
  obtain ⟨C, hC0, hC⟩ := decay_rescaledHermite_shift k 0 2 y 1 zero_le_one
  refine Summable.of_norm_bounded (g := fun n : ℤ ↦ C * ((1 + |(n : ℝ)|) ^ 2)⁻¹)
    (summable_inv_one_add_abs_sq.mul_left C) fun n ↦ ?_
  rw [norm_mul, norm_exp_two_pi_I_mul, one_mul, Complex.norm_real]
  have h := hC n y (Metric.mem_ball_self zero_lt_one)
  rw [iteratedDeriv_zero] at h
  have hpos : (0 : ℝ) < (1 + |(n : ℝ)|) ^ 2 := by positivity
  rw [mul_comm, ← div_eq_inv_mul]
  exact (le_div_iff₀' hpos).mpr h

private theorem iteratedDeriv_exp_pureImag (r : ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun u : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I * (u : ℂ))) x =
      ((r : ℂ) * Complex.I) ^ j * Complex.exp ((r : ℂ) * Complex.I * (x : ℂ)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun u : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I * (u : ℂ))) =
        fun u : ℝ ↦ ((r : ℂ) * Complex.I) ^ j * Complex.exp ((r : ℂ) * Complex.I * (u : ℂ)) :=
      funext ih
    rw [hfun]
    have hderiv : HasDerivAt (fun u : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I * (u : ℂ)))
        ((r : ℂ) * Complex.I * Complex.exp ((r : ℂ) * Complex.I * (x : ℂ))) x := by
      have hlin : HasDerivAt (fun u : ℝ ↦ (r : ℂ) * Complex.I * (u : ℂ))
          ((r : ℂ) * Complex.I) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ((r : ℂ) * Complex.I)
      simpa [mul_comm] using hlin.cexp
    rw [(hderiv.const_mul (((r : ℂ) * Complex.I) ^ j)).deriv]
    ring

private theorem norm_iteratedFDeriv_exp_fst (n : ℤ) (j : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ j
      (fun q : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (q.1 : ℂ))) p‖ ≤
      (2 * Real.pi * |(n : ℝ)|) ^ j := by
  let f : ℝ → ℂ := fun u ↦ Complex.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I * (u : ℂ))
  have hcomp : (fun q : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (q.1 : ℂ))) =
      f ∘ ContinuousLinearMap.fst ℝ ℝ ℝ := by
    funext q; change _ = f q.1; dsimp only [f]; congr 1; push_cast; ring
  have hf : ContDiff ℝ ∞ f :=
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)
  rw [hcomp, (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right hf p (by simp)]
  have h1 : ‖(iteratedFDeriv ℝ j f p.1).compContinuousLinearMap
      (fun _ : Fin j ↦ ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤
      ‖iteratedFDeriv ℝ j f p.1‖ * ∏ _i : Fin j, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ :=
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  have hprod : ∏ _i : Fin j, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
        rw [one_mul]; exact norm_fst_le q)
  have hf_norm : ‖iteratedFDeriv ℝ j f p.1‖ = (2 * Real.pi * |(n : ℝ)|) ^ j := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_pureImag, norm_mul, norm_pow,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
    have hre : ‖Complex.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I * (p.1 : ℂ))‖ = 1 := by
      have : ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I * (p.1 : ℂ) =
          ((2 * Real.pi * (n : ℝ) * p.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; exact Complex.norm_exp_ofReal_mul_I _
    rw [hre, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_nonneg Real.pi_pos.le]
  calc ‖(iteratedFDeriv ℝ j f p.1).compContinuousLinearMap
          (fun _ : Fin j ↦ ContinuousLinearMap.fst ℝ ℝ ℝ)‖
      ≤ ‖iteratedFDeriv ℝ j f p.1‖ * ∏ _i : Fin j, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ := h1
    _ ≤ ‖iteratedFDeriv ℝ j f p.1‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = (2 * Real.pi * |(n : ℝ)|) ^ j := by rw [mul_one, hf_norm]

private theorem norm_exp_neg_two_pi_I_mul (n : ℤ) (x : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ = 1 := by
  have h : -2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) =
      ((-2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

private theorem mem_ball_half_of_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    y ∈ Metric.ball (1 / 2 : ℝ) 1 := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

private theorem memLp_two_rescaledHermite_complex (k : ℕ) :
    MemLp (fun t : ℝ ↦ (rescaledHermite k t : ℂ)) 2 volume := by
  have h : (fun t : ℝ ↦ (rescaledHermite k t : ℂ)) =
      fun t : ℝ ↦ (algebraMap ℝ ℂ) (TauCeti.twoPiHermiteFunction k t) := by
    funext t; rw [rescaledHermite_eq_twoPiHermiteFunction]; rfl
  rw [h]; exact TauCeti.memLp_two_algebraMap_twoPiHermiteFunction (𝕜 := ℂ) k

private theorem conj_zakHermite1D (k : ℕ) (x y : ℝ) :
    starRingEnd ℂ (zakHermite1D k x y) =
      ∑' n : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
        (rescaledHermite k (y + (n : ℝ)) : ℂ) := by
  have hhs := ((summable_zakHermite1D_term k x y).hasSum.map (starRingEnd ℂ)
    Complex.continuous_conj).tsum_eq.symm
  rw [zakHermite1D_apply, hhs]
  congr 1; funext n
  simp only [Function.comp_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_ofNat, Complex.conj_I, map_intCast]; ring

private theorem rescaledHermite_shift_bound (k : ℕ) (y₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (y : ℝ), y ∈ Metric.ball y₀ 1 →
      ‖rescaledHermite k (y + (n : ℝ))‖ ≤ C * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := decay_rescaledHermite_shift k 0 2 y₀ 1 zero_le_one
  refine ⟨C, hC0, fun n y hy ↦ ?_⟩
  have h := hC n y hy; rw [iteratedDeriv_zero] at h
  rw [mul_comm C, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]; exact h

private theorem norm_iteratedFDeriv_rescaledHermite_snd (k : ℕ) (n : ℤ) (j : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ ↦ (rescaledHermite k (q.2 + (n : ℝ)) : ℂ)) p‖ ≤
      ‖iteratedDeriv j (rescaledHermite k) (p.2 + (n : ℝ))‖ := by
  let f : ℝ → ℂ := fun y ↦ (rescaledHermite k (y + (n : ℝ)) : ℂ)
  have hcomp : (fun q : ℝ × ℝ ↦ (rescaledHermite k (q.2 + (n : ℝ)) : ℂ)) =
      f ∘ ContinuousLinearMap.snd ℝ ℝ ℝ := rfl
  have hf : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_rescaledHermite k).comp (contDiff_id.add contDiff_const))
  rw [hcomp, (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right hf p (by simp)]
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j f p.2) (fun _ : Fin j ↦ ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hprod : ∏ _i : Fin j, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
        rw [one_mul]; exact norm_snd_le q)
  have hf_norm : ‖iteratedFDeriv ℝ j f p.2‖ =
    ‖iteratedDeriv j (rescaledHermite k) (p.2 + (n : ℝ))‖ := by
    have hcomp2 : f = Complex.ofRealCLM ∘ fun y : ℝ ↦ rescaledHermite k (y + (n : ℝ)) := rfl
    have hsub : ContDiffAt ℝ ∞ (fun y : ℝ ↦ rescaledHermite k (y + (n : ℝ))) p.2 :=
      ((contDiff_rescaledHermite k).comp (contDiff_id.add contDiff_const)).contDiffAt
    rw [hcomp2, Complex.ofRealCLM.iteratedFDeriv_comp_left hsub (by simp)]
    calc ‖Complex.ofRealLI.toContinuousLinearMap.compContinuousMultilinearMap
            (iteratedFDeriv ℝ j (fun y ↦ rescaledHermite k (y + (n : ℝ))) p.2)‖
        = ‖iteratedFDeriv ℝ j (fun y ↦ rescaledHermite k (y + (n : ℝ))) p.2‖ :=
          Complex.ofRealLI.norm_compContinuousMultilinearMap _
      _ = ‖iteratedDeriv j (rescaledHermite k) (p.2 + (n : ℝ))‖ := by
          rw [iteratedFDeriv_comp_add_right, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact h1.trans ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (by rw [mul_one,
    hf_norm]))

/-- Smoothness of the one-dimensional Zak--Hermite function `zakHermite1D k`. -/
theorem contDiff_zakHermite1D (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ zakHermite1D k p.1 p.2) := by
  let g : ℤ → ℝ × ℝ → ℂ := fun n p ↦
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (p.1 : ℂ)) *
      (rescaledHermite k (p.2 + (n : ℝ)) : ℂ)
  change ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ ∑' n : ℤ, g n p
  have hg_smooth : ∀ n : ℤ, ContDiff ℝ ∞ (g n) := fun n ↦
    (((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))).mul
      (Complex.ofRealCLM.contDiff.comp
        ((contDiff_rescaledHermite k).comp (contDiff_snd.add contDiff_const)))
  refine TauCeti.contDiff_tsum_of_locally_summable hg_smooth fun p₀ ↦ ⟨1, zero_lt_one, fun d _ ↦ ?_⟩
  have hdec : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (y : ℝ), y ∈ Metric.ball p₀.2 1 →
      (1 + |(n : ℝ)|) ^ (d + 2) * ‖iteratedDeriv j (rescaledHermite k) (y + (n : ℝ))‖ ≤ C :=
    fun j ↦ decay_rescaledHermite_shift k j (d + 2) p₀.2 1 zero_le_one
  choose C hC0 hC using hdec
  let M : ℝ := ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * (2 * Real.pi) ^ j * C (d - j)
  refine ⟨fun n : ℤ ↦ M * ((1 + |(n : ℝ)|) ^ 2)⁻¹, summable_inv_one_add_abs_sq.mul_left M,
    fun n p hp ↦ ?_⟩
  have ha : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (q.1 : ℂ))) :=
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  have hb : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (rescaledHermite k (q.2 + (n : ℝ)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_rescaledHermite k).comp (contDiff_snd.add contDiff_const))
  have hleib := norm_iteratedFDeriv_mul_le ha hb p (n := d) (by simp)
  have hp2 : p.2 ∈ Metric.ball p₀.2 1 :=
    Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2))
      (Metric.mem_ball.mp hp))
  calc ‖iteratedFDeriv ℝ d (g n) p‖
      ≤ ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (q.1 : ℂ))) p‖ *
          ‖iteratedFDeriv ℝ (d - j)
            (fun q : ℝ × ℝ ↦ (rescaledHermite k (q.2 + (n : ℝ)) : ℂ)) p‖ := hleib
    _ ≤ ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * (2 * Real.pi * |(n : ℝ)|) ^ j *
          ‖iteratedDeriv (d - j) (rescaledHermite k) (p.2 + (n : ℝ))‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_exp_fst n j p)
          (Nat.cast_nonneg _)) (norm_iteratedFDeriv_rescaledHermite_snd k n (d - j) p)
          (norm_nonneg _) (by positivity)
    _ ≤ ∑ j ∈ Finset.range (d + 1),
          ((d.choose j : ℝ) * (2 * Real.pi) ^ j * C (d - j)) * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have habs : |(n : ℝ)| ^ j ≤ (1 + |(n : ℝ)|) ^ d :=
          (pow_le_pow_left₀ (abs_nonneg _) (by linarith) j).trans
            (pow_le_pow_right₀ (by linarith [abs_nonneg (n : ℝ)]) hjd)
        have hstep : |(n : ℝ)| ^ j * ‖iteratedDeriv (d - j) (rescaledHermite k) (p.2 + (n : ℝ))‖ ≤
            C (d - j) * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
          rw [mul_comm (C (d - j)), ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
          calc (1 + |(n : ℝ)|) ^ 2 *
                (|(n : ℝ)| ^ j * ‖iteratedDeriv (d - j) (rescaledHermite k) (p.2 + (n : ℝ))‖)
              ≤ (1 + |(n : ℝ)|) ^ 2 *
                ((1 + |(n : ℝ)|) ^ d * ‖iteratedDeriv (d - j) (rescaledHermite k) (p.2 +
                  (n : ℝ))‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right habs (norm_nonneg _)) (by positivity)
            _ = (1 + |(n : ℝ)|) ^ (d + 2) *
                  ‖iteratedDeriv (d - j) (rescaledHermite k) (p.2 + (n : ℝ))‖ := by
                rw [pow_add]; ring
            _ ≤ C (d - j) := hC (d - j) n p.2 hp2
        rw [mul_pow]
        calc (d.choose j : ℝ) * ((2 * Real.pi) ^ j * |(n : ℝ)| ^ j) *
              ‖iteratedDeriv (d - j) (rescaledHermite k) (p.2 + (n : ℝ))‖
            = ((d.choose j : ℝ) * (2 * Real.pi) ^ j) *
              (|(n : ℝ)| ^ j * ‖iteratedDeriv (d - j) (rescaledHermite k) (p.2 + (n : ℝ))‖) := by
              ring
          _ ≤ ((d.choose j : ℝ) * (2 * Real.pi) ^ j) *
              (C (d - j) * ((1 + |(n : ℝ)|) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = ((d.choose j : ℝ) * (2 * Real.pi) ^ j * C (d - j)) * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
              ring
    _ = M * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by rw [← Finset.sum_mul]

/-- Lattice equivariance of the one-dimensional Zak--Hermite function. -/
theorem zakHermite1D_add_int (k : ℕ) (x y : ℝ) (a b : ℤ) :
    zakHermite1D k (x + (a : ℝ)) (y + (b : ℝ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ)) * zakHermite1D k x y := by
  simp only [zakHermite1D_apply]
  have h1 : (fun n : ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((x + (a : ℝ) : ℝ) : ℂ)) *
        (rescaledHermite k (y + (b : ℝ) + (n : ℝ)) : ℂ)) =
      fun n : ℤ ↦
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
          (rescaledHermite k (y + ((n + b : ℤ) : ℝ)) : ℂ) := by
    funext n
    have harg : 2 * Real.pi * Complex.I * (n : ℂ) * ((x + (a : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) +
          ((n * a : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    have hyarg : y + (b : ℝ) + (n : ℝ) = y + ((n + b : ℤ) : ℝ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hyarg]
  rw [h1, ← (Equiv.subRight b).tsum_eq, ← tsum_mul_left]
  congr 1; funext m
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Exact first-variable covariant ladder identity for `zakHermite1D`. -/
theorem deriv_fst_add_zakHermite1D (k : ℕ) (x y : ℝ) :
    deriv (fun u ↦ zakHermite1D k u y) x +
        2 * Real.pi * Complex.I * (y : ℂ) * zakHermite1D k x y =
      Complex.I * (Real.sqrt (Real.pi * ((k : ℝ) + 1)) : ℂ) * zakHermite1D (k + 1) x y +
        Complex.I * (Real.sqrt (Real.pi * (k : ℝ)) : ℂ) * zakHermite1D (k - 1) x y := by
  obtain ⟨C, hC0, hC⟩ := decay_rescaledHermite_shift k 0 3 y 1 zero_le_one
  have hu : Summable fun n : ℤ ↦ (2 * Real.pi * C) * ((1 + |(n : ℝ)|) ^ 2)⁻¹ :=
    summable_inv_one_add_abs_sq.mul_left _
  have hterm_bd : ∀ (n : ℤ) (u : ℝ),
      ‖(2 * Real.pi * Complex.I * (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (u : ℂ)) *
        (rescaledHermite k (y + (n : ℝ)) : ℂ)‖ ≤
      (2 * Real.pi * C) * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := fun n u ↦ by
    rw [norm_mul, norm_mul, norm_exp_two_pi_I_mul, mul_one, Complex.norm_real]
    have hc : ‖2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)‖ = 2 * Real.pi * |(n : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
    rw [hc]
    have hbound := hC n y (Metric.mem_ball_self zero_lt_one)
    rw [iteratedDeriv_zero] at hbound
    have hle : |(n : ℝ)| * ‖rescaledHermite k (y + (n : ℝ))‖ ≤ C * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
      rw [mul_comm C, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
      calc (1 + |(n : ℝ)|) ^ 2 * (|(n : ℝ)| * ‖rescaledHermite k (y + (n : ℝ))‖)
          ≤ (1 + |(n : ℝ)|) ^ 2 * ((1 + |(n : ℝ)|) * ‖rescaledHermite k (y + (n : ℝ))‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (by positivity)
        _ = (1 + |(n : ℝ)|) ^ 3 * ‖rescaledHermite k (y + (n : ℝ))‖ := by ring
        _ ≤ C := hbound
    calc 2 * Real.pi * |(n : ℝ)| * ‖rescaledHermite k (y + (n : ℝ))‖
        = 2 * Real.pi * (|(n : ℝ)| * ‖rescaledHermite k (y + (n : ℝ))‖) := by ring
      _ ≤ 2 * Real.pi * (C * ((1 + |(n : ℝ)|) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * Real.pi * C * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by ring
  let g : ℤ → ℝ → ℂ := fun n u ↦
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (u : ℂ)) *
      (rescaledHermite k (y + (n : ℝ)) : ℂ)
  have hderiv : HasDerivAt (fun u : ℝ ↦ ∑' n : ℤ, g n u)
      (∑' n : ℤ, (2 * Real.pi * Complex.I * (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
        (rescaledHermite k (y + (n : ℝ)) : ℂ)) x := by
    refine hasDerivAt_tsum (g := g) hu (fun n u ↦ ?_) hterm_bd (summable_zakHermite1D_term k x y) x
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))
        (2 * Real.pi * Complex.I * (n : ℂ)) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul
        (2 * Real.pi * Complex.I * (n : ℂ))
    simpa [g, mul_comm, mul_assoc] using
      (hlin.cexp.mul_const (rescaledHermite k (y + (n : ℝ)) : ℂ))
  have heq_fn : (fun u : ℝ ↦ zakHermite1D k u y) = fun u : ℝ ↦ ∑' n : ℤ, g n u := rfl
  rw [heq_fn, hderiv.deriv]
  have hs1 : Summable fun n : ℤ ↦
      (2 * Real.pi * Complex.I * (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
        (rescaledHermite k (y + (n : ℝ)) : ℂ) :=
    Summable.of_norm_bounded hu fun n ↦ hterm_bd n x
  have hs2 := (summable_zakHermite1D_term k x y).mul_left (2 * Real.pi * Complex.I * (y : ℂ))
  have hs_up := (summable_zakHermite1D_term (k + 1) x y).mul_left
    (Complex.I * (Real.sqrt (Real.pi * ((k : ℝ) + 1)) : ℂ))
  have hs_dn := (summable_zakHermite1D_term (k - 1) x y).mul_left
    (Complex.I * (Real.sqrt (Real.pi * (k : ℝ)) : ℂ))
  simp only [zakHermite1D_apply]
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2, ← hs_up.tsum_add hs_dn]
  congr 1; funext n
  have hmul : ((2 * Real.pi * (y + (n : ℝ)) * rescaledHermite k (y + (n : ℝ)) : ℝ) : ℂ) =
      ((Real.sqrt (Real.pi * ((k : ℝ) + 1)) * rescaledHermite (k + 1) (y + (n : ℝ)) +
        Real.sqrt (Real.pi * (k : ℝ)) * rescaledHermite (k - 1) (y + (n : ℝ)) : ℝ) : ℂ) :=
    congr_arg ((↑) : ℝ → ℂ) (mul_rescaledHermite k (y + (n : ℝ)))
  push_cast at hmul
  linear_combination Complex.I * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) * hmul

/-- Exact second-variable derivative ladder identity for `zakHermite1D`. -/
theorem deriv_snd_zakHermite1D (k : ℕ) (x y : ℝ) :
    deriv (fun u ↦ zakHermite1D k x u) y =
      (Real.sqrt (Real.pi * (k : ℝ)) : ℂ) * zakHermite1D (k - 1) x y -
        (Real.sqrt (Real.pi * ((k : ℝ) + 1)) : ℂ) * zakHermite1D (k + 1) x y := by
  obtain ⟨C, hC0, hC⟩ := decay_rescaledHermite_shift k 1 2 y 1 zero_le_one
  have hu : Summable fun n : ℤ ↦ C * ((1 + |(n : ℝ)|) ^ 2)⁻¹ :=
    summable_inv_one_add_abs_sq.mul_left C
  let g : ℤ → ℝ → ℂ := fun n u ↦
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
      (rescaledHermite k (u + (n : ℝ)) : ℂ)
  let g' : ℤ → ℝ → ℂ := fun n u ↦
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
      ((deriv (rescaledHermite k) (u + (n : ℝ)) : ℝ) : ℂ)
  have hderiv : HasDerivAt (fun u : ℝ ↦ ∑' n : ℤ, g n u) (∑' n : ℤ, g' n y) y := by
    refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu Metric.isOpen_ball
      (convex_ball y 1).isPreconnected (fun n u _ ↦ ?_) (fun n u hu_mem ↦ ?_)
      (Metric.mem_ball_self zero_lt_one) (summable_zakHermite1D_term k x y)
      (Metric.mem_ball_self zero_lt_one)
    · have h1 : HasDerivAt (fun t : ℝ ↦ rescaledHermite k (t + (n : ℝ)))
          (deriv (rescaledHermite k) (u + (n : ℝ))) u := by
        have hcomp := (hasDerivAt_rescaledHermite k (u + (n : ℝ))).comp u
          ((hasDerivAt_id u).add_const (n : ℝ))
        rw [mul_one, ← deriv_rescaledHermite] at hcomp
        exact hcomp
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u h1).const_mul _
    · dsimp only [g']
      rw [norm_mul, norm_exp_two_pi_I_mul, one_mul, Complex.norm_real]
      have hbound := hC n u hu_mem
      rw [iteratedDeriv_one] at hbound
      rw [mul_comm C, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
      exact hbound
  have heq_fn : (fun u : ℝ ↦ zakHermite1D k x u) = fun u : ℝ ↦ ∑' n : ℤ, g n u := rfl
  rw [heq_fn, hderiv.deriv]
  have hs_dn := (summable_zakHermite1D_term (k -
    1) x y).mul_left (Real.sqrt (Real.pi * (k : ℝ)) : ℂ)
  have hs_up := (summable_zakHermite1D_term (k + 1) x y).mul_left
    (Real.sqrt (Real.pi * ((k : ℝ) + 1)) : ℂ)
  simp only [zakHermite1D_apply, g']
  rw [← tsum_mul_left, ← tsum_mul_left, ← hs_dn.tsum_sub hs_up]
  congr 1; funext n
  rw [deriv_rescaledHermite]; push_cast; ring

private theorem integral_Ioo_exp_two_pi_I_int (m : ℤ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) =
      if m = 0 then 1 else 0 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hne : 2 * Real.pi * Complex.I * (m : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hm
    have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) hne
    have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (1 : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
    simpa [harg, Complex.exp_int_mul_two_pi_mul_I] using h

theorem isFiniteMeasure_unitSquare :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      simp [Real.volume_Ioo]⟩

private local instance instIsFiniteMeasureUnitSquare :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_unitSquare

/-- One-dimensional Zak--Hermite orthonormality on `(0, 1) × (0, 1)`. -/
theorem integral_conj_mul_zakHermite1D (j k : ℕ) :
    ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
      starRingEnd ℂ (zakHermite1D j p.1 p.2) * zakHermite1D k p.1 p.2 =
      if j = k then 1 else 0 := by
  have hcont : Continuous fun p : ℝ × ℝ ↦
      starRingEnd ℂ (zakHermite1D j p.1 p.2) * zakHermite1D k p.1 p.2 :=
    (Complex.continuous_conj.comp (contDiff_zakHermite1D j).continuous).mul
      (contDiff_zakHermite1D k).continuous
  have hres : (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) : Measure (ℝ × ℝ)) =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hint : Integrable (fun p : ℝ × ℝ ↦
      starRingEnd ℂ (zakHermite1D j p.1 p.2) * zakHermite1D k p.1 p.2)
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    rw [← hres]
    have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact hC p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  rw [hres, integral_prod_symm _ hint]
  have hinner : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      ∫ x in Set.Ioo (0 : ℝ) 1, starRingEnd ℂ (zakHermite1D j x y) * zakHermite1D k x y =
        ∑' n : ℤ, ((rescaledHermite j (y + (n : ℝ)) * rescaledHermite k (y +
          (n : ℝ)) : ℝ) : ℂ) := by
    intro y _
    obtain ⟨Cj, _, hCj⟩ := rescaledHermite_shift_bound j y
    obtain ⟨Ck, _, hCk⟩ := rescaledHermite_shift_bound k y
    have hsum_j : Summable fun n : ℤ ↦ ‖(rescaledHermite j (y + (n : ℝ)) : ℂ)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [Complex.norm_real] using hCj n y (Metric.mem_ball_self zero_lt_one))
        (summable_inv_one_add_abs_sq.mul_left Cj)
    have hsum_k : Summable fun m : ℤ ↦ ‖(rescaledHermite k (y + (m : ℝ)) : ℂ)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ by simpa [Complex.norm_real] using hCk m y (Metric.mem_ball_self zero_lt_one))
        (summable_inv_one_add_abs_sq.mul_left Ck)
    have hprod_eq : ∀ x : ℝ, starRingEnd ℂ (zakHermite1D j x y) * zakHermite1D k x y =
        ∑' n : ℤ, (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
          (rescaledHermite j (y + (n : ℝ)) : ℂ)) * zakHermite1D k x y := fun x ↦ by
      rw [conj_zakHermite1D, ← tsum_mul_right]
    simp_rw [hprod_eq]
    let M : ℝ := ∑' m : ℤ, ‖(rescaledHermite k (y + (m : ℝ)) : ℂ)‖
    have hM : ∀ x : ℝ, ‖zakHermite1D k x y‖ ≤ M := fun x ↦ by
      calc ‖zakHermite1D k x y‖
          ≤ ∑' m : ℤ, ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) *
              (rescaledHermite k (y + (m : ℝ)) : ℂ)‖ :=
            norm_tsum_le_tsum_norm (hsum_k.congr fun m ↦ by
              rw [norm_mul, norm_exp_two_pi_I_mul, one_mul])
        _ = M := by congr 1; funext m; rw [norm_mul, norm_exp_two_pi_I_mul, one_mul]
    have hmeas1 : ∀ n : ℤ, AEStronglyMeasurable (fun x : ℝ ↦
        (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
          (rescaledHermite j (y + (n : ℝ)) : ℂ)) * zakHermite1D k x y)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun n ↦
      (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        continuous_const).mul ((contDiff_zakHermite1D k).continuous.comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    rw [integral_tsum hmeas1]
    · congr 1; funext n
      have hinner2 : ∀ x : ℝ,
          (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
            (rescaledHermite j (y + (n : ℝ)) : ℂ)) * zakHermite1D k x y =
          ∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)) *
            ((rescaledHermite j (y + (n : ℝ)) * rescaledHermite k (y + (m : ℝ)) : ℝ) : ℂ) :=
              fun x ↦ by
        rw [zakHermite1D_apply, ← tsum_mul_left]
        congr 1; funext m
        have hexp : Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [Complex.ofReal_mul]
        calc _ = (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) *
            ((rescaledHermite j (y + (n : ℝ)) : ℂ) * (rescaledHermite k (y + (m : ℝ)) : ℂ)) := by
              ring
          _ = _ := by rw [hexp]
      simp_rw [hinner2]
      have hmeas2 : ∀ m : ℤ, AEStronglyMeasurable (fun x : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)) *
            ((rescaledHermite j (y + (n : ℝ)) * rescaledHermite k (y + (m : ℝ)) : ℝ) : ℂ))
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun m ↦
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          continuous_const).aestronglyMeasurable
      rw [integral_tsum hmeas2]
      · have heval : ∀ m : ℤ,
            ∫ x in Set.Ioo (0 : ℝ) 1,
              Complex.exp (2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)) *
                ((rescaledHermite j (y + (n : ℝ)) * rescaledHermite k (y + (m : ℝ)) : ℝ) : ℂ) =
            if m = n then ((rescaledHermite j (y + (n : ℝ)) * rescaledHermite k (y +
              (n : ℝ)) : ℝ) : ℂ)
            else 0 := fun m ↦ by
          rw [integral_mul_const, integral_Ioo_exp_two_pi_I_int (m - n)]
          by_cases hmn : m = n
          · subst hmn; simp
          · simp [hmn, sub_ne_zero.mpr hmn]
        simp_rw [heval]; rw [tsum_ite_eq]
      · refine ne_of_lt ?_
        calc ∑' m : ℤ, ∫⁻ x in Set.Ioo (0 : ℝ) 1,
              ‖Complex.exp (2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (x : ℂ)) *
                ((rescaledHermite j (y + (n : ℝ)) * rescaledHermite k (y + (m : ℝ)) : ℝ) : ℂ)‖ₑ
            ≤ ∑' m : ℤ, ENNReal.ofReal (‖(rescaledHermite j (y + (n : ℝ)) : ℂ)‖ *
                ‖(rescaledHermite k (y + (m : ℝ)) : ℂ)‖) := tsum_le_tsum fun m ↦ by
              calc _ ≤ ∫⁻ _x in Set.Ioo (0 : ℝ) 1,
                    ENNReal.ofReal (‖(rescaledHermite j (y + (n : ℝ)) : ℂ)‖ *
                      ‖(rescaledHermite k (y + (m : ℝ)) : ℂ)‖) := lintegral_mono fun x ↦ by
                      rw [← ofReal_norm, norm_mul, norm_exp_two_pi_I_mul, one_mul,
                        Complex.ofReal_mul, norm_mul]
                _ = _ := by simp [Real.volume_Ioo]
          _ < ⊤ := by
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_k.mul_left _)]
              exact ENNReal.ofReal_lt_top
    · refine ne_of_lt ?_
      calc ∑' n : ℤ, ∫⁻ x in Set.Ioo (0 : ℝ) 1,
            ‖(Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
              (rescaledHermite j (y + (n : ℝ)) : ℂ)) * zakHermite1D k x y‖ₑ
          ≤ ∑' n : ℤ, ENNReal.ofReal (‖(rescaledHermite j (y + (n : ℝ)) : ℂ)‖ * M) :=
            tsum_le_tsum fun n ↦ by
            calc _ ≤ ∫⁻ _x in Set.Ioo (0 : ℝ) 1,
                  ENNReal.ofReal (‖(rescaledHermite j (y + (n : ℝ)) : ℂ)‖ * M) :=
                  lintegral_mono fun x ↦ by
                    rw [← ofReal_norm, norm_mul, norm_mul, norm_exp_neg_two_pi_I_mul, one_mul]
                    exact ENNReal.ofReal_le_ofReal
                      (mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _))
              _ = _ := by simp [Real.volume_Ioo]
        _ < ⊤ := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _)
              (tsum_nonneg fun _ ↦ norm_nonneg _)) (hsum_j.mul_right M)]
            exact ENNReal.ofReal_lt_top
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  obtain ⟨Cj, hCj0, hCj⟩ := rescaledHermite_shift_bound j (1 / 2)
  obtain ⟨Ck, hCk0, hCk⟩ := rescaledHermite_shift_bound k (1 / 2)
  have hmeas3 : ∀ n : ℤ, AEStronglyMeasurable (fun y : ℝ ↦
      ((rescaledHermite j (y + (n : ℝ)) * rescaledHermite k (y + (n : ℝ)) : ℝ) : ℂ))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun n ↦
    (Complex.continuous_ofReal.comp
      (((contDiff_rescaledHermite j).continuous.comp (continuous_id.add continuous_const)).mul
        ((contDiff_rescaledHermite k).continuous.comp
          (continuous_id.add continuous_const)))).aestronglyMeasurable
  rw [integral_tsum hmeas3]
  · have hpiece : ∀ n : ℤ,
        ∫ y in Set.Ioo (0 : ℝ) 1,
          ((rescaledHermite j (y + (n : ℝ)) * rescaledHermite k (y + (n : ℝ)) : ℝ) : ℂ) =
        ∫ t in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
          ((rescaledHermite j t * rescaledHermite k t : ℝ) : ℂ) := fun n ↦ by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)]
      have htr := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1)
        (fun t ↦ ((rescaledHermite j t * rescaledHermite k t : ℝ) : ℂ)) (n : ℝ)
      rw [zero_add, add_comm (1 : ℝ) (n : ℝ)] at htr
      exact htr
    simp_rw [hpiece]
    have hint_real_r :
        Integrable (fun t : ℝ ↦ rescaledHermite j t * rescaledHermite k t) volume := by
      have h1 : MemLp (rescaledHermite j) 2 volume := by
        rw [show rescaledHermite j = TauCeti.twoPiHermiteFunction j from
          funext (rescaledHermite_eq_twoPiHermiteFunction j)]
        exact TauCeti.memLp_two_twoPiHermiteFunction j
      have h2 : MemLp (rescaledHermite k) 2 volume := by
        rw [show rescaledHermite k = TauCeti.twoPiHermiteFunction k from
          funext (rescaledHermite_eq_twoPiHermiteFunction k)]
        exact TauCeti.memLp_two_twoPiHermiteFunction k
      exact h1.integrable_mul h2
    have hint_real : Integrable (fun t : ℝ ↦
        ((rescaledHermite j t * rescaledHermite k t : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hint_real_r
    have hdisj : Pairwise (Disjoint on fun n : ℤ ↦ Set.Ioc (n : ℝ) ((n : ℝ) + 1)) := by
      intro a b hab
      refine Set.disjoint_left.mpr fun t hta htb ↦ hab ?_
      have h1' : a < b + 1 := by exact_mod_cast lt_of_lt_of_le hta.1 htb.2
      have h2' : b < a + 1 := by exact_mod_cast lt_of_lt_of_le htb.1 hta.2
      omega
    have hunion : (⋃ n : ℤ, Set.Ioc (n : ℝ) ((n : ℝ) + 1)) = Set.univ := by
      ext t
      simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
      exact ⟨⌈t⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one t],
        by push_cast; linarith [Int.le_ceil t]⟩
    rw [← integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj hint_real.integrableOn, hunion,
      Measure.restrict_univ]
    have hcoe : ∫ t : ℝ, ((rescaledHermite j t * rescaledHermite k t : ℝ) : ℂ) =
        ((∫ t : ℝ, rescaledHermite j t * rescaledHermite k t : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_real_r
    rw [hcoe]
    have hortho : ∫ t : ℝ, rescaledHermite j t * rescaledHermite k t = if j = k then 1 else 0 := by
      simp_rw [rescaledHermite_eq_twoPiHermiteFunction]
      exact TauCeti.integral_twoPiHermiteFunction_mul_twoPiHermiteFunction j k
    rw [hortho]; split_ifs <;> simp
  · refine ne_of_lt ?_
    calc ∑' n : ℤ, ∫⁻ y in Set.Ioo (0 : ℝ) 1,
          ‖((rescaledHermite j (y + (n : ℝ)) * rescaledHermite k (y + (n : ℝ)) : ℝ) : ℂ)‖ₑ
        ≤ ∑' n : ℤ, ENNReal.ofReal ((Cj * Ck) * ((1 + |(n : ℝ)|) ^ 2)⁻¹) := tsum_le_tsum fun n ↦ by
          calc _ ≤ ∫⁻ _y in Set.Ioo (0 : ℝ) 1,
                ENNReal.ofReal ((Cj * Ck) * ((1 + |(n : ℝ)|) ^ 2)⁻¹) :=
              setLIntegral_mono' measurableSet_Ioo fun y hy ↦ by
                have h1 := hCj n y (mem_ball_half_of_mem_Ioo hy)
                have h2 := hCk n y (mem_ball_half_of_mem_Ioo hy)
                have hinv : ((1 + |(n : ℝ)|) ^ 2)⁻¹ ≤ 1 := by
                  refine inv_le_one_of_one_le₀ ?_
                  have hge : (1 : ℝ) ≤ 1 + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
                  nlinarith
                have h2' : ‖rescaledHermite k (y + (n : ℝ))‖ ≤ Ck :=
                  h2.trans (mul_le_of_le_one_right hCk0 hinv)
                rw [← ofReal_norm, Complex.norm_real, norm_mul]
                refine ENNReal.ofReal_le_ofReal ?_
                calc ‖rescaledHermite j (y + (n : ℝ))‖ * ‖rescaledHermite k (y + (n : ℝ))‖
                    ≤ (Cj * ((1 + |(n : ℝ)|) ^ 2)⁻¹) * Ck :=
                      mul_le_mul h1 h2' (norm_nonneg _) (by positivity)
                  _ = (Cj * Ck) * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by ring
            _ = _ := by simp [Real.volume_Ioo]
      _ < ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_inv_one_add_abs_sq.mul_left (Cj * Ck))]
          exact ENNReal.ofReal_lt_top

private theorem memLp_two_zakHermite1D (k : ℕ) :
    MemLp (fun p : ℝ × ℝ ↦ zakHermite1D k p.1 p.2) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  have hcont : Continuous fun p : ℝ × ℝ ↦ zakHermite1D k p.1 p.2 :=
    (contDiff_zakHermite1D k).continuous
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  exact hC p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩

/-- One-dimensional Zak--Hermite function viewed in `L²((0, 1) × (0, 1), ℂ)`. -/
def zakHermite1DLp (k : ℕ) :
    Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
  (memLp_two_zakHermite1D k).toLp (fun p : ℝ × ℝ ↦ zakHermite1D k p.1 p.2)

theorem zakHermite1DLp_ae (k : ℕ) :
    (zakHermite1DLp k : ℝ × ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)]
      fun p : ℝ × ℝ ↦ zakHermite1D k p.1 p.2 :=
  (memLp_two_zakHermite1D k).coeFn_toLp

private theorem pairwise_disjoint_Ico_int :
    Pairwise (Disjoint on fun n : ℤ ↦ Set.Ico (n : ℝ) ((n : ℝ) + 1)) := by
  intro a b hab
  refine Set.disjoint_left.mpr fun t hta htb ↦ hab ?_
  have h1' : a < b + 1 := by exact_mod_cast lt_of_le_of_lt hta.1 htb.2
  have h2' : b < a + 1 := by exact_mod_cast lt_of_le_of_lt htb.1 hta.2
  omega

private theorem iUnion_Ico_int : (⋃ n : ℤ, Set.Ico (n : ℝ) ((n : ℝ) + 1)) = Set.univ := by
  ext t
  simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
  exact ⟨⌊t⌋, Int.floor_le t, Int.lt_floor_add_one t⟩

/-- Completeness of the one-dimensional Zak--Hermite system on `L²((0, 1) × (0, 1), ℂ)`. -/
theorem zakHermite1D_complete
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)))
    (hf : ∀ k : ℕ, ⟪zakHermite1DLp k, f⟫_ℂ = 0) : f = 0 := by
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hres : (volume.restrict S : Measure (ℝ × ℝ)) =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hF0_mem : MemLp (S.indicator (f : ℝ × ℝ → ℂ)) 2 volume :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr (Lp.memLp f)
  let F : ℝ × ℝ → ℂ := S.indicator (hF0_mem.aestronglyMeasurable.mk (S.indicator (f : ℝ × ℝ → ℂ)))
  have hF_sm : StronglyMeasurable F :=
    hF0_mem.aestronglyMeasurable.stronglyMeasurable_mk.indicator hS
  have hF_ae : S.indicator (f : ℝ × ℝ → ℂ) =ᵐ[volume] F := by
    filter_upwards [hF0_mem.aestronglyMeasurable.ae_eq_mk] with p hp
    by_cases h : p ∈ S
    · simp only [F, indicator_of_mem h] at hp ⊢; exact hp
    · simp [F, h]
  have hF_mem : MemLp F 2 volume := hF0_mem.ae_eq hF_ae
  have hF_ae_S : (f : ℝ × ℝ → ℂ) =ᵐ[volume.restrict S] F := by
    filter_upwards [ae_restrict_of_ae hF_ae, ae_restrict_mem hS] with p hp hmem
    simpa [hmem] using hp
  have hF_int : IntegrableOn F S volume := (hF_mem.restrict S).integrable one_le_two
  let c : ℤ → ℝ → ℂ := fun n y ↦
    ∫ x in Set.Ioc (0 : ℝ) 1,
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) * F (x, y)
  let G : ℝ → ℂ := fun t ↦ c ⌊t⌋ (t - (⌊t⌋ : ℝ))
  have hc_eq_fourier : ∀ (n : ℤ) (y : ℝ), c n y =
    fourierCoeffOn zero_lt_one (fun x ↦ F (x, y)) n := by
    intro n y
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le zero_le_one]
    simp only [sub_zero, div_one, one_smul, smul_eq_mul, c]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [fourier_coe_apply]
    have harg : -2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) =
        2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / ((1 - 0 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg]
  have hc_sm : ∀ n : ℤ, StronglyMeasurable (c n) := fun n ↦
    (((Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_fst))).stronglyMeasurable).mul
      hF_sm).integral_prod_left
  have hG_meas : Measurable G := by
    have hpair : Measurable fun p : ℤ × ℝ ↦ c p.1 p.2 :=
      measurable_from_prod_countable_right fun n ↦ (hc_sm n).measurable
    have harg : Measurable fun t : ℝ ↦ (⌊t⌋, t - (⌊t⌋ : ℝ)) :=
      Int.measurable_floor.prodMk
        (measurable_id.sub ((measurable_from_top (f :=
          fun n : ℤ ↦ (n : ℝ))).comp Int.measurable_floor))
    exact hpair.comp harg
  have hF_lint_lt : ∫⁻ p : ℝ × ℝ, ‖F p‖ₑ ^ 2 < ⊤ := by
    have h := hF_mem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hF_sm.aestronglyMeasurable] at h
    simpa [ENNReal.rpow_two] using
      (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp h
  have hslice_ae : ∀ᵐ y : ℝ, MemLp (fun x ↦ F (x, y)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hton : ∫⁻ y : ℝ, ∫⁻ x : ℝ, ‖F (x, y)‖ₑ ^ 2 < ⊤ := by
      have hm : AEMeasurable (fun p : ℝ × ℝ ↦ ‖F p‖ₑ ^ 2) (volume.prod volume) :=
        (hF_sm.measurable.eNorm.pow_const 2).aemeasurable
      rw [← lintegral_prod_symm (fun p : ℝ × ℝ ↦ ‖F p‖ₑ ^ 2) hm]
      simpa [Measure.volume_eq_prod] using hF_lint_lt
    filter_upwards [ae_lt_top (hF_sm.measurable.eNorm.pow_const 2).lintegral_prod_left hton.ne]
      with y hy
    have hsm_y : StronglyMeasurable fun x : ℝ ↦ F (x, y) :=
      hF_sm.comp_measurable (measurable_id.prodMk measurable_const)
    change eLpNorm (fun x ↦ F (x, y)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) < ⊤
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hsm_y.aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt (lt_of_le_of_lt ?_ hy))
    simpa [ENNReal.rpow_two] using
      setLIntegral_le_lintegral (Set.Ioc (0 : ℝ) 1) (fun x : ℝ ↦ ‖F (x, y)‖ₑ ^ 2)
  have hparseval_enorm : ∀ᵐ y : ℝ,
      ∑' n : ℤ, ‖c n y‖ₑ ^ 2 = ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖F (x, y)‖ₑ ^ 2 := by
    filter_upwards [hslice_ae] with y hy
    have hpar := tsum_sq_fourierCoeffOn zero_lt_one hy
    simp only [sub_zero, inv_one, one_smul, intervalIntegral.integral_of_le zero_le_one] at hpar
    have hsum_nn : Summable fun n : ℤ ↦ ‖c n y‖ ^ 2 :=
      (hasSum_sq_fourierCoeffOn zero_lt_one hy).summable.congr fun n ↦ by rw [hc_eq_fourier]
    have h1 : ENNReal.ofReal (∑' n : ℤ, ‖c n y‖ ^ 2) = ∑' n : ℤ, ‖c n y‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_nn]
      congr 1; funext n; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have h2 : ENNReal.ofReal (∫ x in Set.Ioc (0 : ℝ) 1, ‖F (x, y)‖ ^ 2) =
        ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖F (x, y)‖ₑ ^ 2 := by
      rw [ofReal_integral_eq_lintegral_ofReal (hy.norm.integrable_sq)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      congr 1; funext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [← h1, ← h2]; congr 1; simpa [hc_eq_fourier] using hpar
  have hG_norm_eq : ∫⁻ t : ℝ, ‖G t‖ₑ ^ 2 = ∫⁻ p in S, ‖F p‖ₑ ^ 2 := by
    have hsplit : ∫⁻ t : ℝ, ‖G t‖ₑ ^ 2 =
        ∑' n : ℤ, ∫⁻ t in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖G t‖ₑ ^ 2 := by
      rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ico) pairwise_disjoint_Ico_int,
        iUnion_Ico_int, Measure.restrict_univ]
    have hshift : ∀ n : ℤ,
        ∫⁻ t in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖G t‖ₑ ^ 2 =
          ∫⁻ y in Set.Ico (0 : ℝ) 1, ‖c n y‖ₑ ^ 2 := fun n ↦ by
      have hcongr : ∫⁻ t in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖G t‖ₑ ^ 2 =
          ∫⁻ t in Set.Ico (n : ℝ) ((n : ℝ) + 1), ‖c n (t - (n : ℝ))‖ₑ ^ 2 := by
        refine setLIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
        have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ht
        dsimp only [G]; rw [hfl]
      rw [hcongr]
      have hpre : (fun y : ℝ ↦ y + (n : ℝ)) ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1) =
        Set.Ico (0 : ℝ) 1 := by
        ext y; simp [Set.mem_Ico]
      have hmp := (measurePreserving_add_right volume (n : ℝ)).setLIntegral_comp_preimage_emb
        (measurableEmbedding_addRight (n : ℝ)) (fun t ↦ ‖c n (t - (n : ℝ))‖ₑ ^ 2)
        (Set.Ico (n : ℝ) ((n : ℝ) + 1))
      rw [hpre] at hmp; simpa using hmp.symm
    rw [hsplit]
    simp_rw [hshift]
    rw [← lintegral_tsum fun n ↦ ((hc_sm n).measurable.eNorm.pow_const 2).aemeasurable,
      lintegral_congr_ae (ae_restrict_of_ae hparseval_enorm),
      setLIntegral_congr Ioo_ae_eq_Ico.symm,
      setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ setLIntegral_congr Ioo_ae_eq_Ioc.symm,
      hres, lintegral_prod_symm _ (hF_sm.measurable.eNorm.pow_const 2).aemeasurable]
  have hG_mem : MemLp G 2 volume := by
    change eLpNorm G 2 volume < ⊤
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hG_meas.aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, hG_norm_eq]
    exact ne_of_lt (lt_of_le_of_lt (setLIntegral_le_lintegral S _) hF_lint_lt)
  have hG_orth : ∀ k : ℕ, ⟪rescaledHermiteBasis k, hG_mem.toLp G⟫_ℂ = 0 := fun k ↦ by
    rw [L2.inner_def]
    have hcongr : ∫ t : ℝ, ⟪(rescaledHermiteBasis k : ℝ → ℂ) t, (hG_mem.toLp G : ℝ → ℂ) t⟫_ℂ =
        ∫ t : ℝ, (rescaledHermite k t : ℂ) * G t := by
      refine integral_congr_ae ?_
      filter_upwards [rescaledHermiteBasis_ae k, hG_mem.coeFn_toLp] with t h1 h2
      rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [hcongr]
    have hint_hG : Integrable (fun t : ℝ ↦ (rescaledHermite k t : ℂ) * G t) volume :=
      (memLp_two_rescaledHermite_complex k).integrable_mul hG_mem
    have hsplit_int : ∫ t : ℝ, (rescaledHermite k t : ℂ) * G t =
        ∑' n : ℤ, ∫ t in Set.Ico (n : ℝ) ((n : ℝ) + 1), (rescaledHermite k t : ℂ) * G t := by
      rw [← integral_iUnion (fun _ ↦ measurableSet_Ico) pairwise_disjoint_Ico_int
        hint_hG.integrableOn, iUnion_Ico_int, Measure.restrict_univ]
    rw [hsplit_int]
    have hpiece : ∀ n : ℤ,
        ∫ t in Set.Ico (n : ℝ) ((n : ℝ) + 1), (rescaledHermite k t : ℂ) * G t =
          ∫ p in S, Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (p.1 : ℂ)) *
            (rescaledHermite k (p.2 + (n : ℝ)) : ℂ) * F p := fun n ↦ by
      have h1 : ∫ t in Set.Ico (n : ℝ) ((n : ℝ) + 1), (rescaledHermite k t : ℂ) * G t =
          ∫ t in Set.Ico (n : ℝ) ((n : ℝ) + 1),
            (rescaledHermite k t : ℂ) * c n (t - (n : ℝ)) := by
        refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
        have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ht
        dsimp only [G]; rw [hfl]
      rw [h1]
      have h2 : ∫ t in Set.Ico (n : ℝ) ((n : ℝ) + 1),
            (rescaledHermite k t : ℂ) * c n (t - (n : ℝ)) =
          ∫ y in Set.Ioo (0 : ℝ) 1, (rescaledHermite k (y + (n : ℝ)) : ℂ) * c n y := by
        rw [setIntegral_congr_set Ico_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1),
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        have htr := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1)
          (fun t ↦ (rescaledHermite k t : ℂ) * c n (t - (n : ℝ))) (n : ℝ)
        simp only [zero_add, add_sub_cancel_right] at htr
        rw [add_comm (1 : ℝ) (n : ℝ)] at htr
        exact htr.symm
      rw [h2]
      have hint_prod : Integrable (fun p : ℝ × ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (p.1 : ℂ)) *
            (rescaledHermite k (p.2 + (n : ℝ)) : ℂ) * F p)
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
        rw [← hres]
        obtain ⟨Ck, _, hCk⟩ := decay_rescaledHermite_shift k 0 0 (1 / 2) 1 zero_le_one
        refine (hF_int.integrable.norm.const_mul Ck).mono' ?_ ?_
        · exact (((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_fst))).mul
            (Complex.continuous_ofReal.comp ((contDiff_rescaledHermite k).continuous.comp
              (continuous_snd.add continuous_const)))).aestronglyMeasurable).mul
            hF_sm.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem hS] with p hp
          have hbd := hCk n p.2 (mem_ball_half_of_mem_Ioo hp.2)
          rw [pow_zero, one_mul, iteratedDeriv_zero] at hbd
          rw [norm_mul, norm_mul, norm_exp_neg_two_pi_I_mul, one_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
      rw [hres, integral_prod_symm _ hint_prod]
      refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
      simp only [c, ← integral_const_mul]
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      ring
    simp_rw [hpiece]
    obtain ⟨C, _, hC⟩ := rescaledHermite_shift_bound k (1 / 2)
    have hmeas_n : ∀ n : ℤ, AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (p.1 : ℂ)) *
          (rescaledHermite k (p.2 + (n : ℝ)) : ℂ) * F p) (volume.restrict S) := fun n ↦
      (((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_fst))).mul
        (Complex.continuous_ofReal.comp ((contDiff_rescaledHermite k).continuous.comp
          (continuous_snd.add continuous_const)))).aestronglyMeasurable).mul
        hF_sm.aestronglyMeasurable
    have hsum_ne_top : (∑' n : ℤ, ∫⁻ p in S,
        ‖Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (p.1 : ℂ)) *
          (rescaledHermite k (p.2 + (n : ℝ)) : ℂ) * F p‖ₑ) ≠ ⊤ := by
      have hF_lint1 : ∫⁻ p in S, ‖F p‖ₑ < ⊤ := hF_int.2
      refine ne_of_lt ?_
      calc ∑' n : ℤ, ∫⁻ p in S,
            ‖Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (p.1 : ℂ)) *
              (rescaledHermite k (p.2 + (n : ℝ)) : ℂ) * F p‖ₑ
          ≤ ∑' n : ℤ, ENNReal.ofReal (C * ((1 + |(n : ℝ)|) ^ 2)⁻¹) * ∫⁻ p in S, ‖F p‖ₑ :=
            tsum_le_tsum fun n ↦ by
            calc _ ≤ ∫⁻ p in S, ENNReal.ofReal (C * ((1 + |(n : ℝ)|) ^ 2)⁻¹) * ‖F p‖ₑ :=
                setLIntegral_mono' hS fun p hp ↦ by
                  have hbd := hC n p.2 (mem_ball_half_of_mem_Ioo hp.2)
                  rw [← ofReal_norm, norm_mul, norm_mul, norm_exp_neg_two_pi_I_mul, one_mul,
                    Complex.norm_real, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm (F p)]
                  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hbd) bot_le
              _ = _ := lintegral_const_mul _ hF_sm.measurable.eNorm
        _ < ⊤ := by
            rw [ENNReal.tsum_mul_right,
              ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
                (summable_inv_one_add_abs_sq.mul_left C)]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF_lint1
    rw [← integral_tsum hmeas_n hsum_ne_top]
    have hpoint : ∫ p in S,
        ∑' n : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (p.1 : ℂ)) *
          (rescaledHermite k (p.2 + (n : ℝ)) : ℂ) * F p =
        ∫ p in S, starRingEnd ℂ (zakHermite1D k p.1 p.2) * F p :=
      setIntegral_congr_fun hS fun p _ ↦ by rw [tsum_mul_right, conj_zakHermite1D]
    rw [hpoint]
    have hinner_eq : ∫ p in S, starRingEnd ℂ (zakHermite1D k p.1 p.2) * F p =
        ⟪zakHermite1DLp k, f⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [zakHermite1DLp_ae k, hF_ae_S] with p h1 h2
      rw [h1, ← h2, RCLike.inner_apply, mul_comm]
    rw [hinner_eq, hf k]
  have hG_lp_zero : hG_mem.toLp G = 0 := by
    apply rescaledHermiteBasis.repr.injective
    ext k
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, hG_orth k]
  have hG_ae_zero : G =ᵐ[volume] 0 := by
    filter_upwards [hG_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t h1 h2
    rw [← h1, hG_lp_zero, h2]
  have hF_lint_zero : ∫⁻ p in S, ‖F p‖ₑ ^ 2 = 0 := by
    rw [← hG_norm_eq]
    have h0 : (fun t : ℝ ↦ ‖G t‖ₑ ^ 2) =ᵐ[volume] fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [hG_ae_zero] with t ht; simp [ht]
    rw [lintegral_congr_ae h0, lintegral_zero]
  have hF_zero_S : F =ᵐ[volume.restrict S] 0 := by
    have hsq := (lintegral_eq_zero_iff (hF_sm.measurable.eNorm.pow_const 2)).mp hF_lint_zero
    filter_upwards [hsq] with p hp
    exact eNorm_eq_zero.mp (by simpa using hp)
  refine Lp.ext ?_
  filter_upwards [hF_ae_S, hF_zero_S, Lp.coeFn_zero ℂ 2 (volume.restrict S)] with p h1 h2 h3
  rw [h1, h2, h3]

end PaperLib.TorusDirac
