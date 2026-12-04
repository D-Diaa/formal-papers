module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.PDE.RectangleSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.Analysis.PDE.BoxSineBasis
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# $H^2$ Convergence of Dirichlet Sine Expansions on the Unit Cube

This module establishes $H^2((0, 1)^d)$ convergence of the Dirichlet sine Fourier partial sums
for smooth functions $w \in C^\infty((0, 1)^d) \cap H^1_0((0, 1)^d)$ with square-integrable
first and second partial derivatives on the open unit cube $Q = (0, 1)^d$.

## Main results

* `PaperLib.exists_unitCube_sine_h2_approx`: $H^2((0, 1)^d)$ convergence of finite Dirichlet sine
  Fourier partial sums for smooth functions in $H^2((0, 1)^d) \cap H^1_0((0, 1)^d)$.
-/

public section

noncomputable section

namespace PaperLib

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Real

/-! ### Section 1: 1D Trigonometric Orthogonality and Unit-Cube Sine Mode Derivatives -/

section SineDerivatives

variable {d : ℕ}

/-- Cosine orthogonality on `(0, 1)` for positive integer multiples of `π`. -/
private lemma two_mul_integral_cos_succ_mul_cos_succ (m n : ℕ) :
    2 * ∫ t in Set.Ioo (0 : ℝ) 1,
      Real.cos (((m + 1 : ℕ) : ℝ) * π * t) * Real.cos (((n + 1 : ℕ) : ℝ) * π * t) =
      if m = n then 1 else 0 := by
  have h1 : ∀ t : ℝ,
      2 * (Real.cos (((m + 1 : ℕ) : ℝ) * π * t) * Real.cos (((n + 1 : ℕ) : ℝ) * π * t)) =
      Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (π * t)) +
        Real.cos ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * (π * t)) := fun t ↦ by
    have hc := Real.two_mul_cos_mul_cos (((m + 1 : ℕ) : ℝ) * π * t) (((n + 1 : ℕ) : ℝ) * π * t)
    have hsub : ((m + 1 : ℕ) : ℝ) * π * t - ((n + 1 : ℕ) : ℝ) * π * t =
        (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (π * t) := by push_cast; ring
    have hadd : ((m + 1 : ℕ) : ℝ) * π * t + ((n + 1 : ℕ) : ℝ) * π * t =
        (((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * (π * t) := by push_cast; ring
    rw [← mul_assoc, hc, hsub, hadd, add_comm]
  rw [← integral_const_mul]
  have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1,
      2 * (Real.cos (((m + 1 : ℕ) : ℝ) * π * t) * Real.cos (((n + 1 : ℕ) : ℝ) * π * t)) =
      ∫ t in (0 : ℝ)..1,
        (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (π * t)) +
          Real.cos ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * (π * t))) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_of_all _ h1)
  rw [hcongr, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos _).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos _).intervalIntegrable _ _)]
  have hchg : ∀ k : ℤ,
      ∫ t in (0 : ℝ)..1, Real.cos ((k : ℝ) * (π * t)) = if k = 0 then 1 else 0 := fun k ↦ by
    have h0 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun θ ↦ Real.cos ((k : ℝ) * θ)) Real.pi_ne_zero
    simp only [mul_zero, mul_one, smul_eq_mul] at h0
    have hpi := TauCeti.integral_cos_int_mul k
    rw [h0, hpi]
    by_cases hk : k = 0
    · subst hk; simp [Real.pi_ne_zero]
    · simp [hk]
  rw [hchg ((m : ℤ) - (n : ℤ)), hchg ((m : ℤ) + (n : ℤ) + 2)]
  have hne : ((m : ℤ) + (n : ℤ) + 2) ≠ 0 := by omega
  simp only [hne, ↓reduceIte, add_zero]
  by_cases hmn : m = n
  · subst hmn; simp
  · have hsub_ne : ((m : ℤ) - (n : ℤ)) ≠ 0 := by omega
    simp [hmn, hsub_ne]

/-- Sine orthogonality on `(0, 1)` for positive integer multiples of `π`. -/
private lemma two_mul_integral_sin_succ_mul_sin_succ (m n : ℕ) :
    2 * ∫ t in Set.Ioo (0 : ℝ) 1,
      Real.sin (((m + 1 : ℕ) : ℝ) * π * t) * Real.sin (((n + 1 : ℕ) : ℝ) * π * t) =
      if m = n then 1 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h0 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun θ ↦ Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ))
    Real.pi_ne_zero
  simp only [mul_zero, mul_one, smul_eq_mul] at h0
  have hcongr : ∫ t in (0 : ℝ)..1,
      Real.sin (((m + 1 : ℕ) : ℝ) * π * t) * Real.sin (((n + 1 : ℕ) : ℝ) * π * t) =
      ∫ t in (0 : ℝ)..1,
        Real.sin (((m + 1 : ℕ) : ℝ) * (π * t)) * Real.sin (((n + 1 : ℕ) : ℝ) * (π * t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [mul_assoc]
  rw [hcongr, h0, ← mul_assoc, ← div_eq_mul_inv]
  simpa [Nat.cast_add, Nat.cast_one] using TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ m n

/-- Open unit cube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
private def unitCube (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)

/-- Normalized Dirichlet sine mode `s_α(y) = ∏_i √2 sin((α i + 1) π y_i)` on `(0, 1)^d`. -/
private def unitSine (α : Fin d → ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  normalizedBoxSineMode (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) (fun i ↦ α i + 1) y

private lemma unitSine_eq_prod (α : Fin d → ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    unitSine α y = ∏ i : Fin d, (Real.sqrt 2 * Real.sin (((α i + 1 : ℕ) : ℝ) * π * y i)) := by
  simp [unitSine, normalizedBoxSineMode_apply, boxSineMode_apply, Finset.prod_mul_distrib]

private lemma contDiff_unitSine (α : Fin d → ℕ) : ContDiff ℝ (⊤ : ℕ∞) (unitSine α) :=
  (contDiff_normalizedBoxSineMode _ _ _).of_le (by simp)

/-- Coordinate frequency `μ α i = (α i + 1) π`. -/
private def freq (α : Fin d → ℕ) (i : Fin d) : ℝ := ((α i + 1 : ℕ) : ℝ) * π

/-- First partial derivative `∂_a (unitSine α)` along `b a`. -/
private lemma fderiv_unitSine_basis (α : Fin d → ℕ) (a : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (unitSine α) y (EuclideanSpace.basisFun (Fin d) ℝ a) =
      freq α a * (Real.sqrt 2 * Real.cos (freq α a * y a)) *
        ∏ i ∈ Finset.univ.erase a, (Real.sqrt 2 * Real.sin (freq α i * y i)) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • e a) (e a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e a)).const_add y
  have hL : HasDerivAt (fun t : ℝ ↦ unitSine α (y + t • e a))
      (fderiv ℝ (unitSine α) y (e a)) 0 := by
    have hfd : HasFDerivAt (unitSine α) (fderiv ℝ (unitSine α) y) (y + (0 : ℝ) • e a) := by
      simpa using ((contDiff_unitSine α).differentiable (by simp) y).hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) hline
  have hfun : (fun t : ℝ ↦ unitSine α (y + t • e a)) =
      fun t ↦ (∏ i ∈ Finset.univ.erase a, (Real.sqrt 2 * Real.sin (freq α i * y i))) *
        (Real.sqrt 2 * Real.sin (freq α a * (y a + t))) := by
    ext t
    rw [unitSine_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := Finset.ne_of_mem_erase hi
      simp [e, EuclideanSpace.basisFun_apply, hne, freq]
    · simp [e, EuclideanSpace.basisFun_apply, freq]
  have hR : HasDerivAt (fun t : ℝ ↦ unitSine α (y + t • e a))
      ((∏ i ∈ Finset.univ.erase a, (Real.sqrt 2 * Real.sin (freq α i * y i))) *
        (Real.sqrt 2 * (Real.cos (freq α a * (y a + 0)) * freq α a))) 0 := by
    rw [hfun]
    have harg : HasDerivAt (fun t : ℝ ↦ freq α a * (y a + t)) (freq α a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y a)).const_mul (freq α a)
    exact ((Real.hasDerivAt_sin _).comp 0 harg).const_mul (Real.sqrt 2) |>.const_mul _
  have heq := hL.unique hR
  rw [heq]
  simp only [add_zero]
  ring

/-- Second partial derivative `∂_a ∂_c (unitSine α)` along `b a` and `b c`. -/
private lemma sndFDeriv_unitSine_basis (α : Fin d → ℕ) (a c : Fin d)
    (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (unitSine α)) y
        (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c) =
      if a = c then
        -(freq α a) ^ 2 * unitSine α y
      else
        freq α a * freq α c *
          (Real.sqrt 2 * Real.cos (freq α a * y a)) *
          (Real.sqrt 2 * Real.cos (freq α c * y c)) *
          ∏ i ∈ (Finset.univ.erase a).erase c, (Real.sqrt 2 * Real.sin (freq α i * y i)) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • e a) (e a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e a)).const_add y
  have hL : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (unitSine α) (y + t • e a) (e c))
      (fderiv ℝ (fderiv ℝ (unitSine α)) y (e a) (e c)) 0 := by
    have hfd_f : HasFDerivAt (fderiv ℝ (unitSine α))
        (fderiv ℝ (fderiv ℝ (unitSine α)) y) (y + (0 : ℝ) • e a) := by
      simpa using (((contDiff_unitSine α).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
        (by simp) y).hasFDerivAt
    have hfd := (ContinuousLinearMap.apply ℝ ℝ (e c)).hasFDerivAt.comp (y + (0 : ℝ) • e a) hfd_f
    convert hfd.comp_hasDerivAt (0 : ℝ) hline using 1
    · ext t; rfl
    · rfl
  by_cases hac : a = c
  · subst hac
    simp only [↓reduceIte]
    have hfun : (fun t : ℝ ↦ fderiv ℝ (unitSine α) (y + t • e a) (e a)) =
        fun t ↦ (freq α a * ∏ i ∈ Finset.univ.erase a,
            (Real.sqrt 2 * Real.sin (freq α i * y i))) *
          (Real.sqrt 2 * Real.cos (freq α a * (y a + t))) := by
      ext t
      rw [fderiv_unitSine_basis α a (y + t • e a)]
      have hprod : ∏ i ∈ Finset.univ.erase a,
          (Real.sqrt 2 * Real.sin (freq α i * (y + t • e a) i)) =
          ∏ i ∈ Finset.univ.erase a, (Real.sqrt 2 * Real.sin (freq α i * y i)) :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp [e, EuclideanSpace.basisFun_apply, Finset.ne_of_mem_erase hi]
      have hcoord : (y + t • e a) a = y a + t := by simp [e, EuclideanSpace.basisFun_apply]
      rw [hprod, hcoord]
      ring
    have hR : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (unitSine α) (y + t • e a) (e a))
        ((freq α a * ∏ i ∈ Finset.univ.erase a, (Real.sqrt 2 * Real.sin (freq α i * y i))) *
          (Real.sqrt 2 * (-Real.sin (freq α a * (y a + 0)) * freq α a))) 0 := by
      rw [hfun]
      have harg : HasDerivAt (fun t : ℝ ↦ freq α a * (y a + t)) (freq α a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y a)).const_mul (freq α a)
      exact ((Real.hasDerivAt_cos _).comp 0 harg).const_mul (Real.sqrt 2) |>.const_mul _
    rw [hL.unique hR, unitSine_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    simp only [add_zero, freq]
    ring
  · simp only [hac, ↓reduceIte]
    have ha_mem : a ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hac, Finset.mem_univ a⟩
    have hfun : (fun t : ℝ ↦ fderiv ℝ (unitSine α) (y + t • e a) (e c)) =
        fun t ↦ (freq α c * (Real.sqrt 2 * Real.cos (freq α c * y c)) *
            ∏ i ∈ (Finset.univ.erase a).erase c, (Real.sqrt 2 * Real.sin (freq α i * y i))) *
          (Real.sqrt 2 * Real.sin (freq α a * (y a + t))) := by
      ext t
      rw [fderiv_unitSine_basis α c (y + t • e a)]
      have hc_coord : (y + t • e a) c = y c := by
        simp [e, EuclideanSpace.basisFun_apply, Ne.symm hac]
      have ha_coord : (y + t • e a) a = y a + t := by
        simp [e, EuclideanSpace.basisFun_apply]
      rw [hc_coord, ← Finset.mul_prod_erase _ _ ha_mem, ha_coord]
      have hset : (Finset.univ.erase c).erase a = (Finset.univ.erase a).erase c :=
        Finset.erase_right_comm
      rw [hset]
      have hprod : ∏ i ∈ (Finset.univ.erase a).erase c,
            (Real.sqrt 2 * Real.sin (freq α i * (y + t • e a) i)) =
          ∏ i ∈ (Finset.univ.erase a).erase c, (Real.sqrt 2 * Real.sin (freq α i * y i)) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          simp [e, EuclideanSpace.basisFun_apply, hia]
      rw [hprod]
      ring
    have hR : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (unitSine α) (y + t • e a) (e c))
        ((freq α c * (Real.sqrt 2 * Real.cos (freq α c * y c)) *
            ∏ i ∈ (Finset.univ.erase a).erase c, (Real.sqrt 2 * Real.sin (freq α i * y i))) *
          (Real.sqrt 2 * (Real.cos (freq α a * (y a + 0)) * freq α a))) 0 := by
      rw [hfun]
      have harg : HasDerivAt (fun t : ℝ ↦ freq α a * (y a + t)) (freq α a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y a)).const_mul (freq α a)
      exact ((Real.hasDerivAt_sin _).comp 0 harg).const_mul (Real.sqrt 2) |>.const_mul _
    rw [hL.unique hR]
    simp only [add_zero]
    ring

/-- Fubini factorization for products of 1D functions over the unit cube `(0, 1)^d`. -/
private lemma setIntegral_unitCube_prod (f : Fin d → ℝ → ℝ) :
    ∫ y in (unitCube d : Set (EuclideanSpace ℝ (Fin d))), (∏ i : Fin d, f i (y i)) =
      ∏ i : Fin d, ∫ t in Set.Ioo (0 : ℝ) 1, f i t := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) =
      (unitCube d : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y; simp [unitCube]
  have hres : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      (volume.restrict (unitCube d : Set (EuclideanSpace ℝ (Fin d))))
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h1 := hmp.restrict_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    rw [hpre, show (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
      Measure.restrict_pi_pi] at h1
    exact h1
  have hint := hres.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun z : Fin d → ℝ ↦ ∏ i : Fin d, f i (z i))
  simpa [MeasureTheory.integral_fintype_prod_eq_prod] using hint

/-- Orthogonality of first partial derivatives of `unitSine` on `(0, 1)^d`. -/
private lemma setIntegral_fderiv_unitSine_mul (a : Fin d) (α β : Fin d → ℕ) :
    ∫ y in (unitCube d : Set (EuclideanSpace ℝ (Fin d))),
      fderiv ℝ (unitSine α) y (EuclideanSpace.basisFun (Fin d) ℝ a) *
        fderiv ℝ (unitSine β) y (EuclideanSpace.basisFun (Fin d) ℝ a) =
      if α = β then (freq α a) ^ 2 else 0 := by
  have hfun : ∀ y : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (unitSine α) y (EuclideanSpace.basisFun (Fin d) ℝ a) *
        fderiv ℝ (unitSine β) y (EuclideanSpace.basisFun (Fin d) ℝ a) =
      (freq α a * freq β a) * ∏ i : Fin d,
        if i = a then
          2 * (Real.cos (freq α i * y i) * Real.cos (freq β i * y i))
        else
          2 * (Real.sin (freq α i * y i) * Real.sin (freq β i * y i)) := fun y ↦ by
    rw [fderiv_unitSine_basis α a y, fderiv_unitSine_basis β a y,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    simp only [↓reduceIte]
    have h2sq : ∀ x₁ x₂ : ℝ, 2 * (x₁ * x₂) = (Real.sqrt 2 * x₁) * (Real.sqrt 2 * x₂) := by
      intro x₁ x₂
      calc 2 * (x₁ * x₂) = (Real.sqrt 2 * Real.sqrt 2) * (x₁ * x₂) := by
            rw [Real.mul_self_sqrt zero_le_two]
        _ = (Real.sqrt 2 * x₁) * (Real.sqrt 2 * x₂) := by ring
    have hprod : ∏ i ∈ Finset.univ.erase a,
          (if i = a then 2 * (Real.cos (freq α i * y i) * Real.cos (freq β i * y i))
           else 2 * (Real.sin (freq α i * y i) * Real.sin (freq β i * y i))) =
        (∏ i ∈ Finset.univ.erase a, (Real.sqrt 2 * Real.sin (freq α i * y i))) *
        (∏ i ∈ Finset.univ.erase a, (Real.sqrt 2 * Real.sin (freq β i * y i))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
      exact h2sq _ _
    rw [hprod, h2sq (Real.cos (freq α a * y a)) (Real.cos (freq β a * y a))]; ring
  simp_rw [hfun, integral_const_mul]
  rw [setIntegral_unitCube_prod (fun i t ↦
    if i = a then 2 * (Real.cos (freq α i * t) * Real.cos (freq β i * t))
    else 2 * (Real.sin (freq α i * t) * Real.sin (freq β i * t)))]
  have hfac : ∀ i : Fin d,
      (∫ t in Set.Ioo (0 : ℝ) 1,
        if i = a then 2 * (Real.cos (freq α i * t) * Real.cos (freq β i * t))
        else 2 * (Real.sin (freq α i * t) * Real.sin (freq β i * t))) =
      if α i = β i then 1 else 0 := fun i ↦ by
    by_cases hia : i = a
    · simp only [hia, ↓reduceIte, integral_const_mul, freq]
      exact two_mul_integral_cos_succ_mul_cos_succ (α a) (β a)
    · simp only [hia, ↓reduceIte, integral_const_mul, freq]
      exact two_mul_integral_sin_succ_mul_sin_succ (α i) (β i)
  simp_rw [hfac]
  by_cases hαβ : α = β
  · subst hαβ; simp [sq]
  · simp only [hαβ, ↓reduceIte]
    have ⟨i, hi⟩ : ∃ i, α i ≠ β i := Function.ne_iff.mp hαβ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

/-- Orthogonality of second partial derivatives of `unitSine` on `(0, 1)^d`. -/
private lemma setIntegral_sndFDeriv_unitSine_mul (a c : Fin d) (α β : Fin d → ℕ) :
    ∫ y in (unitCube d : Set (EuclideanSpace ℝ (Fin d))),
      fderiv ℝ (fderiv ℝ (unitSine α)) y
          (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c) *
        fderiv ℝ (fderiv ℝ (unitSine β)) y
          (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c) =
      if α = β then (freq α a) ^ 2 * (freq α c) ^ 2 else 0 := by
  have h2sq : ∀ x₁ x₂ : ℝ, 2 * (x₁ * x₂) = (Real.sqrt 2 * x₁) * (Real.sqrt 2 * x₂) := by
    intro x₁ x₂
    calc 2 * (x₁ * x₂) = (Real.sqrt 2 * Real.sqrt 2) * (x₁ * x₂) := by
          rw [Real.mul_self_sqrt zero_le_two]
      _ = (Real.sqrt 2 * x₁) * (Real.sqrt 2 * x₂) := by ring
  by_cases hac : a = c
  · subst hac
    have hfun : ∀ y : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (fderiv ℝ (unitSine α)) y
            (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ a) *
          fderiv ℝ (fderiv ℝ (unitSine β)) y
            (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ a) =
        ((freq α a) ^ 2 * (freq β a) ^ 2) *
          ∏ i : Fin d, 2 * (Real.sin (freq α i * y i) * Real.sin (freq β i * y i)) := fun y ↦ by
      rw [sndFDeriv_unitSine_basis α a a y, sndFDeriv_unitSine_basis β a a y]
      simp only [↓reduceIte, unitSine_eq_prod]
      have hprod : ∏ i : Fin d, 2 * (Real.sin (freq α i * y i) * Real.sin (freq β i * y i)) =
          (∏ i : Fin d, (Real.sqrt 2 * Real.sin (freq α i * y i))) *
          (∏ i : Fin d, (Real.sqrt 2 * Real.sin (freq β i * y i))) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ h2sq _ _
      rw [hprod]
      simp only [freq]
      ring
    simp_rw [hfun, integral_const_mul]
    rw [setIntegral_unitCube_prod (fun i t ↦
      2 * (Real.sin (freq α i * t) * Real.sin (freq β i * t)))]
    simp_rw [integral_const_mul]
    have hfac : ∀ i : Fin d,
        2 * ∫ t in Set.Ioo (0 : ℝ) 1, Real.sin (freq α i * t) * Real.sin (freq β i * t) =
          if α i = β i then 1 else 0 := fun i ↦
      two_mul_integral_sin_succ_mul_sin_succ (α i) (β i)
    simp_rw [hfac]
    by_cases hαβ : α = β
    · subst hαβ; simp
    · simp only [hαβ, ↓reduceIte]
      have ⟨i, hi⟩ : ∃ i, α i ≠ β i := Function.ne_iff.mp hαβ
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · have hfun : ∀ y : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (fderiv ℝ (unitSine α)) y
            (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c) *
          fderiv ℝ (fderiv ℝ (unitSine β)) y
            (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c) =
        (freq α a * freq α c * freq β a * freq β c) * ∏ i : Fin d,
          if i = a ∨ i = c then
            2 * (Real.cos (freq α i * y i) * Real.cos (freq β i * y i))
          else
            2 * (Real.sin (freq α i * y i) * Real.sin (freq β i * y i)) := fun y ↦ by
      rw [sndFDeriv_unitSine_basis α a c y, sndFDeriv_unitSine_basis β a c y]
      simp only [hac, ↓reduceIte]
      have hc_mem : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hac, Finset.mem_univ c⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ hc_mem]
      simp only [true_or, or_true, ↓reduceIte]
      have hprod : ∏ i ∈ (Finset.univ.erase a).erase c,
            (if i = a ∨ i = c then 2 * (Real.cos (freq α i * y i) * Real.cos (freq β i * y i))
             else 2 * (Real.sin (freq α i * y i) * Real.sin (freq β i * y i))) =
          (∏ i ∈ (Finset.univ.erase a).erase c, (Real.sqrt 2 * Real.sin (freq α i * y i))) *
          (∏ i ∈ (Finset.univ.erase a).erase c, (Real.sqrt 2 * Real.sin (freq β i * y i))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hic : i ≠ c := Finset.ne_of_mem_erase hi
        have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        simp only [hia, hic, or_self, ↓reduceIte]
        exact h2sq _ _
      rw [hprod, h2sq (Real.cos (freq α a * y a)) (Real.cos (freq β a * y a)),
        h2sq (Real.cos (freq α c * y c)) (Real.cos (freq β c * y c))]; ring
    simp_rw [hfun, integral_const_mul]
    rw [setIntegral_unitCube_prod (fun i t ↦
      if i = a ∨ i = c then 2 * (Real.cos (freq α i * t) * Real.cos (freq β i * t))
      else 2 * (Real.sin (freq α i * t) * Real.sin (freq β i * t)))]
    have hfac : ∀ i : Fin d,
        (∫ t in Set.Ioo (0 : ℝ) 1,
          if i = a ∨ i = c then 2 * (Real.cos (freq α i * t) * Real.cos (freq β i * t))
          else 2 * (Real.sin (freq α i * t) * Real.sin (freq β i * t))) =
        if α i = β i then 1 else 0 := fun i ↦ by
      by_cases hi : i = a ∨ i = c
      · simp only [hi, ↓reduceIte, integral_const_mul, freq]
        exact two_mul_integral_cos_succ_mul_cos_succ (α i) (β i)
      · simp only [hi, ↓reduceIte, integral_const_mul, freq]
        exact two_mul_integral_sin_succ_mul_sin_succ (α i) (β i)
    simp_rw [hfac]
    by_cases hαβ : α = β
    · subst hαβ; simp [sq]; ring
    · simp only [hαβ, ↓reduceIte]
      have ⟨i, hi⟩ : ∃ i, α i ≠ β i := Function.ne_iff.mp hαβ
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

end SineDerivatives

/-! ### Section 2: $H^2((0, 1)^d)$ Convergence of the Dirichlet Sine Expansion -/

section UnitCubeSineApprox

variable {d : ℕ}

/-- Two-fold integration by parts for `ContDiffOn ℝ ∞ f U` against a test function `η ∈ 𝓓(U, ℝ)`. -/
private lemma twofold_ibp_open {U : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (η : 𝓓(U, ℝ)) (e₁ e₂ : EuclideanSpace ℝ (Fin d)) :
    ∫ x, fderiv ℝ (fderiv ℝ f) x e₁ e₂ * (η : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ x, f x * fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) x e₁ e₂ := by
  have hη_cd : ContDiff ℝ ∞ (η : EuclideanSpace ℝ (Fin d) → ℝ) := η.contDiff
  have hη_cs : HasCompactSupport (η : EuclideanSpace ℝ (Fin d) → ℝ) := η.hasCompactSupport
  obtain ⟨L₁, hL₁⟩ :=
    (hη_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).lipschitzWith_of_hasCompactSupport
      hη_cs one_ne_zero
  have hdη_cd : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂) :=
    (hη_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hdη_sub_ts : tsupport (fun x ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂) ⊆
      tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
    by_contra hnot
    have h0 : fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      have hev : (η : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      rw [hev.fderiv_eq]
      exact (hasFDerivAt_const (0 : ℝ) x).fderiv
    exact hx (by simp [h0])
  have hdη_cs : HasCompactSupport (fun x ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂) :=
    hη_cs.of_isClosed_subset isClosed_closure hdη_sub_ts
  obtain ⟨L₂, hL₂⟩ :=
    (hdη_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).lipschitzWith_of_hasCompactSupport
      hdη_cs one_ne_zero
  have hibp_a := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume)
    U.isOpen (hf.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hL₂ hdη_cs
    (hdη_sub_ts.trans η.tsupport_subset) e₁
  have hfd1_f_cd : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ f x e₁) U :=
    ((hf.fderiv_of_isOpen U.isOpen (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const).of_le
      (by simp)
  have hibp_b := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume)
    U.isOpen hfd1_f_cd hL₁ hη_cs η.tsupport_subset e₂
  have hline_η : ∀ x, lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂ =
      fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂ := fun x ↦
    (hη_cd.differentiable (by simp) x).lineDeriv_eq_fderiv
  have hline_dη : ∀ x,
      lineDeriv ℝ (fun y ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y e₂) x e₁ =
        fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) x e₁ e₂ := fun x ↦ by
    rw [(hdη_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]
    have hL : HasFDerivAt (fun y ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y e₂)
        ((ContinuousLinearMap.apply ℝ ℝ e₂).comp
          (fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ e₂).hasFDerivAt.comp x
        ((hη_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt
    rw [hL.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hf_snd : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin d))),
      fderiv ℝ (fun y ↦ fderiv ℝ f y e₁) x e₂ = fderiv ℝ (fderiv ℝ f) x e₁ e₂ := fun x hx ↦ by
    have hf_at : ContDiffAt ℝ (⊤ : ℕ∞) f x := hf.contDiffAt (U.isOpen.mem_nhds hx)
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf_at.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
    have hL : HasFDerivAt (fun y ↦ fderiv ℝ f y e₁)
        ((ContinuousLinearMap.apply ℝ ℝ e₁).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp x hfd_at.hasFDerivAt
    rw [hL.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact (hf_at.isSymmSndFDerivAt (by simp)).eq e₂ e₁
  have h1 : ∫ x, fderiv ℝ (fderiv ℝ f) x e₁ e₂ * (η : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ x, (η : EuclideanSpace ℝ (Fin d) → ℝ) x * fderiv ℝ (fun y ↦ fderiv ℝ f y e₁) x e₂ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ)
    · rw [hf_snd x (η.tsupport_subset hx), mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have h2 : ∫ x, f x * fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) x e₁ e₂ =
      ∫ x, lineDeriv ℝ (fun y ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y e₂) x e₁ * f x :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hline_dη x, mul_comm])
  have h3 : ∫ x, lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂ * fderiv ℝ f x e₁ =
      ∫ x, fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x e₂ * fderiv ℝ f x e₁ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hline_η x])
  rw [h1, h2]
  linarith [hibp_a, hibp_b, h3]

/-- On a `C²` function, the Laplacian equals the trace of the iterated Fréchet derivative. -/
private lemma laplacian_eq_sum_sndFDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Laplacian.laplacian f x =
      ∑ a : Fin d, fderiv ℝ (fderiv ℝ f) x
        (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ a) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h := ((ContinuousLinearMap.apply ℝ ℝ (b a)).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  exact congrArg (fun L ↦ L (b a)) h

/-- Any globally continuous function is in `L²` on the bounded open unit cube `(0, 1)^d`. -/
private lemma memLp_of_continuous_openBox {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) :
    MemLp f 2 (volume.restrict (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _)) := by
  let Q := openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)
  have hfin : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr
      (by rw [volume_openBox fun _ ↦ zero_le_one]; exact ENNReal.ofReal_ne_top)
  have hcpt : IsCompact (closure (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isBounded_openBox _ _).isCompact_closure
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (by filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with y hy
        exact hC y (subset_closure hy))

/-- Cauchy criterion for partial sums `∑ α ∈ S N, c α • v α` of mutually orthogonal vectors in a
real inner product space whose squared norms `c α ^ 2 * w α` are dominated by a summable series. -/
private lemma cauchySeq_orthogonal_partial_sums {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [DecidableEq ι]
    {S : ℕ → Finset ι} (hS_mono : Monotone S) (hex_sub : ∀ T : Finset ι, ∃ N₀, T ⊆ S N₀)
    {c : ι → ℝ} {v : ι → E} {w : ι → ℝ}
    (hinner : ∀ α β, ⟪v α, v β⟫_ℝ = if α = β then w α else 0)
    {M : ι → ℝ} (hsum : Summable M) (hbound : ∀ α, c α ^ 2 * w α ≤ M α) :
    CauchySeq (fun N ↦ ∑ α ∈ S N, c α • v α) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hsum.hasSum (ε ^ 2 / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hex_sub T
  refine ⟨N₀, fun m hm n hn ↦ ?_⟩
  have hdiff : ∀ {P Q : ℕ}, P ≤ Q →
      ‖(∑ α ∈ S Q, c α • v α) - (∑ α ∈ S P, c α • v α)‖ ^ 2 ≤ ∑ α ∈ S Q \ S P, M α :=
    fun {P Q} hPQ ↦ by
      have hsub : (∑ α ∈ S Q, c α • v α) - (∑ α ∈ S P, c α • v α) =
          ∑ α ∈ S Q \ S P, c α • v α := by
        rw [← Finset.sum_sdiff (hS_mono hPQ), add_sub_cancel_right]
      rw [hsub, ← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hinner]
      have hdiag : (∑ α ∈ S Q \ S P, ∑ β ∈ S Q \ S P,
          c α * (c β * if α = β then w α else 0)) =
          ∑ α ∈ S Q \ S P, c α ^ 2 * w α := by
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [Finset.sum_eq_single α]
        · simp [sq]; ring
        · intro β _ hβα; simp [Ne.symm hβα]
        · intro hna; exact absurd hα hna
      rw [hdiag]
      exact Finset.sum_le_sum fun α _ ↦ hbound α
  have hle : ∀ {P Q : ℕ}, N₀ ≤ P → P ≤ Q →
      ‖(∑ α ∈ S Q, c α • v α) - (∑ α ∈ S P, c α • v α)‖ < ε := fun {P Q} hP hPQ ↦ by
    have h1 := hdiff hPQ
    have hP_dist := hT (S P) (hN₀.trans (hS_mono hP))
    have hQ_dist := hT (S Q) ((hN₀.trans (hS_mono hP)).trans (hS_mono hPQ))
    rw [Real.dist_eq] at hP_dist hQ_dist
    have hsdiff : (∑ α ∈ S Q \ S P, M α) = (∑ α ∈ S Q, M α) - (∑ α ∈ S P, M α) := by
      rw [← Finset.sum_sdiff (hS_mono hPQ), add_sub_cancel_right]
    have hlt : ‖(∑ α ∈ S Q, c α • v α) - (∑ α ∈ S P, c α • v α)‖ ^ 2 < ε ^ 2 := by
      have habs := abs_lt.mp hP_dist
      have habs2 := abs_lt.mp hQ_dist
      nlinarith [hsdiff, h1]
    nlinarith [norm_nonneg ((∑ α ∈ S Q, c α • v α) - (∑ α ∈ S P, c α • v α))]
  rcases le_total m n with hmn | hnm
  · rw [dist_comm, dist_eq_norm]; exact hle hm hmn
  · rw [dist_eq_norm]; exact hle hn hnm

/-- Convergence in `L²((0, 1)^d)` of first partial derivatives of Dirichlet sine partial sums. -/
private lemma tendsto_fderiv_unitSine_partial_sums
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)))
    (hw_mem : MemLp w 2 (volume.restrict (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _)))
    {S : ℕ → Finset (Fin d → ℕ)} (hS_mono : Monotone S)
    (hex_sub : ∀ T : Finset (Fin d → ℕ), ∃ N₀, T ⊆ S N₀)
    {c : (Fin d → ℕ) → ℝ} {M : (Fin d → ℕ) → ℝ} (hsum : Summable M)
    (hw_L2 : Tendsto (fun N ↦
      ∫ y in (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _),
        ((∑ α ∈ S N, c α * unitSine α y) - w y) ^ 2) atTop (𝓝 0))
    (a : Fin d)
    (hd1_mem : MemLp (fun y ↦ fderiv ℝ w y (EuclideanSpace.basisFun (Fin d) ℝ a))
      2 (volume.restrict (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _)))
    (hbound : ∀ α, c α ^ 2 * freq α a ^ 2 ≤ M α) :
    Tendsto (fun N ↦ ∫ y in (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _),
      (fderiv ℝ (fun z ↦ ∑ α ∈ S N, c α * unitSine α z) y
          (EuclideanSpace.basisFun (Fin d) ℝ a) -
        fderiv ℝ w y (EuclideanSpace.basisFun (Fin d) ℝ a)) ^ 2) atTop (𝓝 0) := by
  let Q := openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)
  let μ := volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let wSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun N y ↦ ∑ α ∈ S N, c α * unitSine α y
  have hwSeq_cd : ∀ N, ContDiff ℝ (⊤ : ℕ∞) (wSeq N) := fun N ↦
    ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_unitSine α)
  let d1Mode : (Fin d → ℕ) → Lp ℝ 2 μ := fun α ↦
    (memLp_of_continuous_openBox (((contDiff_unitSine α).fderiv_right (m := (⊤ : ℕ∞))
      (by simp)).continuous.clm_apply continuous_const)).toLp
        (fun y ↦ fderiv ℝ (unitSine α) y (b a))
  have hd1Mode_ae : ∀ α, (d1Mode α : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
      fun y ↦ fderiv ℝ (unitSine α) y (b a) := fun α ↦ MemLp.coeFn_toLp _
  have hd1_inner : ∀ α β, ⟪d1Mode α, d1Mode β⟫_ℝ = if α = β then (freq α a) ^ 2 else 0 := by
    intro α β
    rw [L2.inner_def]
    have hcongr : ∫ y in (Q : Set _), ⟪d1Mode α y, d1Mode β y⟫_ℝ =
        ∫ y in (Q : Set _), fderiv ℝ (unitSine α) y (b a) * fderiv ℝ (unitSine β) y (b a) := by
      refine integral_congr_ae ?_
      filter_upwards [hd1Mode_ae α, hd1Mode_ae β] with y h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hcongr]
    exact setIntegral_fderiv_unitSine_mul a α β
  let seq : ℕ → Lp ℝ 2 μ := fun N ↦ ∑ α ∈ S N, c α • d1Mode α
  have hseq_ae : ∀ N, (seq N : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
      fun y ↦ fderiv ℝ (wSeq N) y (b a) := fun N ↦ by
    have hfd_wN : ∀ y, fderiv ℝ (wSeq N) y (b a) =
        ∑ α ∈ S N, c α * fderiv ℝ (unitSine α) y (b a) := fun y ↦ by
      have h1 : HasFDerivAt (wSeq N) (∑ α ∈ S N, c α • fderiv ℝ (unitSine α) y) y := by
        convert HasFDerivAt.sum (u := S N) fun α _ ↦
          ((contDiff_unitSine α).differentiable (by simp) y).hasFDerivAt.const_mul (c α) using 1
        ext z; simp [wSeq]
      rw [h1.fderiv, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun α _ ↦ by simp [smul_eq_mul]
    have h1 := Lp.coeFn_finsetSum (S N) (fun α ↦ c α • d1Mode α)
    have h2 : ∀ᵐ y ∂μ, ∀ α ∈ S N, ((c α • d1Mode α : Lp ℝ 2 μ) : _ → ℝ) y =
        c α * fderiv ℝ (unitSine α) y (b a) :=
      (ae_ball_iff (S N).countable_toSet).mpr fun α _ ↦ by
        filter_upwards [Lp.coeFn_smul (c α) (d1Mode α), hd1Mode_ae α] with y hs hm
        rw [hs, Pi.smul_apply, smul_eq_mul, hm]
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, Finset.sum_apply, hfd_wN y]
    exact Finset.sum_congr rfl fun α hα ↦ hy2 α hα
  have hcauchy : CauchySeq seq :=
    cauchySeq_orthogonal_partial_sums hS_mono hex_sub hd1_inner hsum hbound
  obtain ⟨p_lim, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hQ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (by rw [volume_openBox fun _ ↦ zero_le_one]; exact ENNReal.ofReal_ne_top)
  have hp_eq : (p_lim : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] fun y ↦ fderiv ℝ w y (b a) := by
    refine ae_eq_of_forall_integral_inner_eq
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp p_lim).integrable one_le_two))
      (IntegrableOn.locallyIntegrableOn (hd1_mem.integrable one_le_two)) fun η ↦ ?_
    let ηLp : Lp ℝ 2 μ := testFunctionLp 2 η
    have hlim_L : Tendsto (fun N ↦ ⟪ηLp, seq N⟫_ℝ) atTop (𝓝 ⟪ηLp, p_lim⟫_ℝ) :=
      ((innerSL ℝ ηLp).continuous.tendsto p_lim).comp hp_lim
    have hLHS_lim : ⟪ηLp, p_lim⟫_ℝ =
        ∫ y, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) y, p_lim y⟫_ℝ := by
      rw [L2.inner_def]
      conv_rhs => rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Q : Set _))
        fun y hy ↦ by
          have h0 : (η : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hy (η.tsupport_subset h)
          simp [h0]]
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 η] with y hy
      rw [hy]
    obtain ⟨Lη, hLη⟩ :=
      (η.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).lipschitzWith_of_hasCompactSupport
        η.hasCompactSupport one_ne_zero
    have hseq_eval : ∀ N, ⟪ηLp, seq N⟫_ℝ =
        -(∫ y in (Q : Set _),
          lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a) * wSeq N y) := fun N ↦ by
      rw [L2.inner_def]
      have h1 : ∫ y in (Q : Set _), ⟪ηLp y, seq N y⟫_ℝ =
          ∫ y, (η : EuclideanSpace ℝ (Fin d) → ℝ) y * fderiv ℝ (wSeq N) y (b a) := by
        conv_rhs => rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Q : Set _))
          fun y hy ↦ by
            have h0 : (η : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦ hy (η.tsupport_subset h)
            simp [h0]]
        refine integral_congr_ae ?_
        filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 η, hseq_ae N] with y h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [h1]
      have hibp := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) Q.isOpen
        ((hwSeq_cd N).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn
        hLη η.hasCompactSupport η.tsupport_subset (b a)
      have hcomp0 : ∫ y in (Q : Set _),
          lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a) * wSeq N y =
          ∫ y, lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a) * wSeq N y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          have h0 : lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a) = 0 :=
            lineDeriv_of_notMem_tsupport (fun h ↦ hy (η.tsupport_subset h)) (b a)
          simp [h0]
      rw [hcomp0]
      linarith
    have hdη_cd : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a)) :=
      (η.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hdη_sub : tsupport (fun y ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a)) ⊆
        tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) := by
      refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport _)
      by_contra hnot
      have h0 : fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 := by
        have hev : (η : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
          notMem_tsupport_iff_eventuallyEq.mp hnot
        rw [hev.fderiv_eq]
        exact (hasFDerivAt_const (0 : ℝ) y).fderiv
      exact hy (by simp [h0])
    let dη_tf : 𝓓(Q, ℝ) := ⟨fun y ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a),
      hdη_cd, η.hasCompactSupport.of_isClosed_subset isClosed_closure hdη_sub,
      hdη_sub.trans η.tsupport_subset⟩
    let dηLp : Lp ℝ 2 μ := testFunctionLp 2 dη_tf
    have hlim_R : Tendsto (fun N ↦ ⟪ηLp, seq N⟫_ℝ) atTop
        (𝓝 (∫ y, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) y, fderiv ℝ w y (b a)⟫_ℝ)) := by
      have hibp_w := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) Q.isOpen
        (hw_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
        hLη η.hasCompactSupport η.tsupport_subset (b a)
      have htarget : ∫ y, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) y, fderiv ℝ w y (b a)⟫_ℝ =
          -(∫ y in (Q : Set _),
            lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a) * w y) := by
        have hcomp0 : ∫ y in (Q : Set _),
            lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a) * w y =
            ∫ y, lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a) * w y :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
            have h0 : lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a) = 0 :=
              lineDeriv_of_notMem_tsupport (fun h ↦ hy (η.tsupport_subset h)) (b a)
            simp [h0]
        rw [hcomp0]
        have h2 : ∫ y, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) y, fderiv ℝ w y (b a)⟫_ℝ =
            ∫ y, (η : EuclideanSpace ℝ (Fin d) → ℝ) y * fderiv ℝ w y (b a) :=
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only
            rw [RCLike.inner_apply, conj_trivial, mul_comm])
        rw [h2]; linarith
      rw [htarget]
      simp_rw [hseq_eval]
      refine Tendsto.neg ?_
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hsqrt : Tendsto (fun N ↦ ‖dηLp‖ * Real.sqrt (∫ y in (Q : Set _), (wSeq N y - w y) ^ 2))
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun N ↦ Real.sqrt (∫ y in (Q : Set _), (wSeq N y - w y) ^ 2))
            atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp hw_L2
        simpa only [Real.sqrt_zero, mul_zero] using (tendsto_const_nhds (x := ‖dηLp‖)).mul h0
      rw [Metric.tendsto_atTop] at hsqrt
      obtain ⟨N₀, hN₀⟩ := hsqrt δ hδ
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hbound_N : |(∫ y in (Q : Set _),
          lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a) * wSeq N y) -
          (∫ y in (Q : Set _),
            lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a) * w y)| ≤
          ‖dηLp‖ * Real.sqrt (∫ y in (Q : Set _), (wSeq N y - w y) ^ 2) := by
        have hwSeqN_mem : MemLp (wSeq N) 2 μ :=
          memLp_of_continuous_openBox (hwSeq_cd N).continuous
        have hsub_lp : ⟪dηLp, hwSeqN_mem.toLp (wSeq N) - hw_mem.toLp w⟫_ℝ =
            (∫ y in (Q : Set _),
              lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a) * wSeq N y) -
            (∫ y in (Q : Set _),
              lineDeriv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) y (b a) * w y) := by
          rw [inner_sub_right, L2.inner_def, L2.inner_def]
          congr 1 <;> refine integral_congr_ae ?_
          · filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 dη_tf, hwSeqN_mem.coeFn_toLp]
              with y h1 h2
            rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
            exact congrArg (· * wSeq N y)
              ((η.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv).symm
          · filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 dη_tf, hw_mem.coeFn_toLp]
              with y h1 h2
            rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
            exact congrArg (· * w y)
              ((η.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv).symm
        rw [← hsub_lp]
        have hcs := abs_real_inner_le_norm dηLp (hwSeqN_mem.toLp (wSeq N) - hw_mem.toLp w)
        have hnorm_eq : ‖hwSeqN_mem.toLp (wSeq N) - hw_mem.toLp w‖ =
            Real.sqrt (∫ y in (Q : Set _), (wSeq N y - w y) ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (hwSeqN_mem.toLp (wSeq N)) (hw_mem.toLp w),
            hwSeqN_mem.coeFn_toLp, hw_mem.coeFn_toLp] with y h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial, sq]
        rwa [hnorm_eq] at hcs
      have hN_lt := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
        at hN_lt
      rw [Real.dist_eq]
      exact hbound_N.trans_lt hN_lt
    rw [← hLHS_lim]
    exact tendsto_nhds_unique hlim_L hlim_R
  have hnorm_lim : Tendsto (fun N ↦ ‖seq N - p_lim‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((hp_lim.sub (tendsto_const_nhds (x := p_lim))).norm.pow 2)
  refine hnorm_lim.congr fun N ↦ ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (seq N) p_lim, hseq_ae N, hp_eq] with y hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2, RCLike.inner_apply, conj_trivial, sq]

/-- Convergence in `L²((0, 1)^d)` of second partial derivatives of Dirichlet sine partial sums. -/
private lemma tendsto_sndFDeriv_unitSine_partial_sums
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)))
    (hw_mem : MemLp w 2 (volume.restrict (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _)))
    {S : ℕ → Finset (Fin d → ℕ)} (hS_mono : Monotone S)
    (hex_sub : ∀ T : Finset (Fin d → ℕ), ∃ N₀, T ⊆ S N₀)
    {c : (Fin d → ℕ) → ℝ} {M : (Fin d → ℕ) → ℝ} (hsum : Summable M)
    (hw_L2 : Tendsto (fun N ↦
      ∫ y in (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _),
        ((∑ α ∈ S N, c α * unitSine α y) - w y) ^ 2) atTop (𝓝 0))
    (a c' : Fin d)
    (hd2_mem : MemLp (fun y ↦ fderiv ℝ (fderiv ℝ w) y
        (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c'))
      2 (volume.restrict (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _)))
    (hbound : ∀ α, c α ^ 2 * (freq α a ^ 2 * freq α c' ^ 2) ≤ M α) :
    Tendsto (fun N ↦ ∫ y in (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _),
      (fderiv ℝ (fderiv ℝ (fun z ↦ ∑ α ∈ S N, c α * unitSine α z)) y
          (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c') -
        fderiv ℝ (fderiv ℝ w) y
          (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c')) ^ 2)
      atTop (𝓝 0) := by
  let Q := openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)
  let μ := volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let wSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun N y ↦ ∑ α ∈ S N, c α * unitSine α y
  have hwSeq_cd : ∀ N, ContDiff ℝ (⊤ : ℕ∞) (wSeq N) := fun N ↦
    ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_unitSine α)
  let d2Mode : (Fin d → ℕ) → Lp ℝ 2 μ := fun α ↦
    (memLp_of_continuous_openBox ((((contDiff_unitSine α).fderiv_right (m := (⊤ : ℕ∞))
      (by simp)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply
      continuous_const |>.clm_apply continuous_const)).toLp
        (fun y ↦ fderiv ℝ (fderiv ℝ (unitSine α)) y (b a) (b c'))
  have hd2Mode_ae : ∀ α, (d2Mode α : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
      fun y ↦ fderiv ℝ (fderiv ℝ (unitSine α)) y (b a) (b c') := fun α ↦ MemLp.coeFn_toLp _
  have hd2_inner : ∀ α β, ⟪d2Mode α, d2Mode β⟫_ℝ =
      if α = β then (freq α a) ^ 2 * (freq α c') ^ 2 else 0 := by
    intro α β
    rw [L2.inner_def]
    have hcongr : ∫ y in (Q : Set _), ⟪d2Mode α y, d2Mode β y⟫_ℝ =
        ∫ y in (Q : Set _),
          fderiv ℝ (fderiv ℝ (unitSine α)) y (b a) (b c') *
          fderiv ℝ (fderiv ℝ (unitSine β)) y (b a) (b c') := by
      refine integral_congr_ae ?_
      filter_upwards [hd2Mode_ae α, hd2Mode_ae β] with y h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hcongr]
    exact setIntegral_sndFDeriv_unitSine_mul a c' α β
  let seq : ℕ → Lp ℝ 2 μ := fun N ↦ ∑ α ∈ S N, c α • d2Mode α
  have hseq_ae : ∀ N, (seq N : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
      fun y ↦ fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') := fun N ↦ by
    have hfd2_wN : ∀ y, fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') =
        ∑ α ∈ S N, c α * fderiv ℝ (fderiv ℝ (unitSine α)) y (b a) (b c') := fun y ↦ by
      have hfd1_eq : fderiv ℝ (wSeq N) = fun z ↦ ∑ α ∈ S N, c α • fderiv ℝ (unitSine α) z := by
        ext z v
        have h1 : HasFDerivAt (wSeq N) (∑ α ∈ S N, c α • fderiv ℝ (unitSine α) z) z := by
          convert HasFDerivAt.sum (u := S N) fun α _ ↦
            ((contDiff_unitSine α).differentiable (by simp) z).hasFDerivAt.const_mul (c α) using 1
          ext u; simp [wSeq]
        rw [h1.fderiv]
      have h2 : HasFDerivAt (fderiv ℝ (wSeq N))
          (∑ α ∈ S N, c α • fderiv ℝ (fderiv ℝ (unitSine α)) y) y := by
        rw [hfd1_eq]
        convert HasFDerivAt.sum (u := S N) fun α _ ↦
          (((contDiff_unitSine α).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
            (by simp) y).hasFDerivAt.const_smul (c α) using 1
        ext z v; simp
      rw [h2.fderiv, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun α _ ↦ by simp [smul_eq_mul]
    have h1 := Lp.coeFn_finsetSum (S N) (fun α ↦ c α • d2Mode α)
    have h2 : ∀ᵐ y ∂μ, ∀ α ∈ S N, ((c α • d2Mode α : Lp ℝ 2 μ) : _ → ℝ) y =
        c α * fderiv ℝ (fderiv ℝ (unitSine α)) y (b a) (b c') :=
      (ae_ball_iff (S N).countable_toSet).mpr fun α _ ↦ by
        filter_upwards [Lp.coeFn_smul (c α) (d2Mode α), hd2Mode_ae α] with y hs hm
        rw [hs, Pi.smul_apply, smul_eq_mul, hm]
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, Finset.sum_apply, hfd2_wN y]
    exact Finset.sum_congr rfl fun α hα ↦ hy2 α hα
  have hcauchy : CauchySeq seq :=
    cauchySeq_orthogonal_partial_sums hS_mono hex_sub hd2_inner hsum hbound
  obtain ⟨q_lim, hq_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hQ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (by rw [volume_openBox fun _ ↦ zero_le_one]; exact ENNReal.ofReal_ne_top)
  have hq_eq : (q_lim : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
      fun y ↦ fderiv ℝ (fderiv ℝ w) y (b a) (b c') := by
    refine ae_eq_of_forall_integral_inner_eq
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp q_lim).integrable one_le_two))
      (IntegrableOn.locallyIntegrableOn (hd2_mem.integrable one_le_two)) fun η ↦ ?_
    let ηLp : Lp ℝ 2 μ := testFunctionLp 2 η
    have hlim_L : Tendsto (fun N ↦ ⟪ηLp, seq N⟫_ℝ) atTop (𝓝 ⟪ηLp, q_lim⟫_ℝ) :=
      ((innerSL ℝ ηLp).continuous.tendsto q_lim).comp hq_lim
    have hLHS_lim : ⟪ηLp, q_lim⟫_ℝ =
        ∫ y, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) y, q_lim y⟫_ℝ := by
      rw [L2.inner_def]
      conv_rhs => rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Q : Set _))
        fun y hy ↦ by
          have h0 : (η : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hy (η.tsupport_subset h)
          simp [h0]]
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 η] with y hy
      rw [hy]
    have hd2η_cd : ContDiff ℝ ∞
        (fun y ↦ fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) y (b a) (b c')) :=
      (((η.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).clm_apply contDiff_const
    have hd2η_sub : tsupport (fun y ↦ fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ))
        y (b a) (b c')) ⊆ tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) := by
      refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport _)
      by_contra hnot
      have h0 : fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) y = 0 := by
        have hev : (η : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
          notMem_tsupport_iff_eventuallyEq.mp hnot
        have hev1 : fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 y] fun _ ↦ 0 :=
          hev.fderiv.mono fun z hz ↦ by rw [hz]; exact (hasFDerivAt_const (0 : ℝ) z).fderiv
        rw [hev1.fderiv_eq]
        exact (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y).fderiv
      exact hy (by simp [h0])
    let d2η_tf : 𝓓(Q, ℝ) := ⟨fun y ↦ fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ))
      y (b a) (b c'), hd2η_cd, η.hasCompactSupport.of_isClosed_subset isClosed_closure hd2η_sub,
      hd2η_sub.trans η.tsupport_subset⟩
    let d2ηLp : Lp ℝ 2 μ := testFunctionLp 2 d2η_tf
    have hseq_eval : ∀ N, ⟪ηLp, seq N⟫_ℝ =
        ∫ y in (Q : Set _), wSeq N y *
          fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) y (b a) (b c') := fun N ↦ by
      rw [L2.inner_def]
      have h1 : ∫ y in (Q : Set _), ⟪ηLp y, seq N y⟫_ℝ =
          ∫ y, fderiv ℝ (fderiv ℝ (wSeq N)) y (b a) (b c') *
            (η : EuclideanSpace ℝ (Fin d) → ℝ) y := by
        conv_rhs => rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Q : Set _))
          fun y hy ↦ by
            have h0 : (η : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦ hy (η.tsupport_subset h)
            simp [h0]]
        refine integral_congr_ae ?_
        filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 η, hseq_ae N] with y h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial]
      rw [h1, twofold_ibp_open (hwSeq_cd N).contDiffOn η (b a) (b c')]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        have : (d2η_tf : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hy (d2η_tf.tsupport_subset h)
        change wSeq N y * (d2η_tf : EuclideanSpace ℝ (Fin d) → ℝ) y = 0
        simp [this]).symm
    have hlim_R : Tendsto (fun N ↦ ⟪ηLp, seq N⟫_ℝ) atTop
        (𝓝 (∫ y, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) y,
          fderiv ℝ (fderiv ℝ w) y (b a) (b c')⟫_ℝ)) := by
      have htarget : ∫ y, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) y,
          fderiv ℝ (fderiv ℝ w) y (b a) (b c')⟫_ℝ =
          ∫ y in (Q : Set _), w y *
            fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) y (b a) (b c') := by
        have h1 : ∫ y, ⟪(η : EuclideanSpace ℝ (Fin d) → ℝ) y,
            fderiv ℝ (fderiv ℝ w) y (b a) (b c')⟫_ℝ =
            ∫ y, fderiv ℝ (fderiv ℝ w) y (b a) (b c') *
              (η : EuclideanSpace ℝ (Fin d) → ℝ) y :=
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only; rw [RCLike.inner_apply, conj_trivial])
        rw [h1, twofold_ibp_open hw_cd η (b a) (b c')]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          have : (d2η_tf : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hy (d2η_tf.tsupport_subset h)
          change w y * (d2η_tf : EuclideanSpace ℝ (Fin d) → ℝ) y = 0
          simp [this]).symm
      rw [htarget]
      simp_rw [hseq_eval]
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hsqrt : Tendsto
          (fun N ↦ ‖d2ηLp‖ * Real.sqrt (∫ y in (Q : Set _), (wSeq N y - w y) ^ 2))
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun N ↦ Real.sqrt (∫ y in (Q : Set _), (wSeq N y - w y) ^ 2))
            atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp hw_L2
        simpa only [Real.sqrt_zero, mul_zero] using (tendsto_const_nhds (x := ‖d2ηLp‖)).mul h0
      rw [Metric.tendsto_atTop] at hsqrt
      obtain ⟨N₀, hN₀⟩ := hsqrt δ hδ
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hwSeqN_mem : MemLp (wSeq N) 2 μ :=
        memLp_of_continuous_openBox (hwSeq_cd N).continuous
      have hsub_lp : ⟪d2ηLp, hwSeqN_mem.toLp (wSeq N) - hw_mem.toLp w⟫_ℝ =
          (∫ y in (Q : Set _), wSeq N y *
            fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) y (b a) (b c')) -
          (∫ y in (Q : Set _), w y *
            fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) y (b a) (b c')) := by
        rw [inner_sub_right, L2.inner_def, L2.inner_def]
        congr 1 <;> refine integral_congr_ae ?_
        · filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 d2η_tf, hwSeqN_mem.coeFn_toLp]
            with y h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial]; rfl
        · filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 d2η_tf, hw_mem.coeFn_toLp]
            with y h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial]; rfl
      have hbound_N : |(∫ y in (Q : Set _), wSeq N y *
          fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) y (b a) (b c')) -
          (∫ y in (Q : Set _), w y *
            fderiv ℝ (fderiv ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ)) y (b a) (b c'))| ≤
          ‖d2ηLp‖ * Real.sqrt (∫ y in (Q : Set _), (wSeq N y - w y) ^ 2) := by
        rw [← hsub_lp]
        have hcs := abs_real_inner_le_norm d2ηLp (hwSeqN_mem.toLp (wSeq N) - hw_mem.toLp w)
        have hnorm_eq : ‖hwSeqN_mem.toLp (wSeq N) - hw_mem.toLp w‖ =
            Real.sqrt (∫ y in (Q : Set _), (wSeq N y - w y) ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (hwSeqN_mem.toLp (wSeq N)) (hw_mem.toLp w),
            hwSeqN_mem.coeFn_toLp, hw_mem.coeFn_toLp] with y h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial, sq]
        rwa [hnorm_eq] at hcs
      have hN_lt := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
        at hN_lt
      rw [Real.dist_eq]
      exact hbound_N.trans_lt hN_lt
    rw [← hLHS_lim]
    exact tendsto_nhds_unique hlim_L hlim_R
  have hnorm_lim : Tendsto (fun N ↦ ‖seq N - q_lim‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((hq_lim.sub (tendsto_const_nhds (x := q_lim))).norm.pow 2)
  refine hnorm_lim.congr fun N ↦ ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (seq N) q_lim, hseq_ae N, hq_eq] with y hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2, RCLike.inner_apply, conj_trivial, sq]

/-- **Dirichlet sine partial sums converge in $H^2((0, 1)^d)$**: for any `w ∈ C^∞((0, 1)^d)` with
`ũ ∈ W^{1,2}_0((0, 1)^d)` (`ũ =ᵐ w`) and `∂_a w, ∂_a ∂_c w ∈ L²((0, 1)^d)`, there exists a
sequence `w_N ∈ C^∞(ℝ^d)` vanishing on `frontier (0, 1)^d` such that `w_N → w`,
`∂_a w_N → ∂_a w`, and `∂_a ∂_c w_N → ∂_a ∂_c w` in `L²((0, 1)^d)`. -/
theorem exists_unitCube_sine_h2_approx (hd : 1 ≤ d)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)))
    {utilde : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) 2}
    (huw : (W1p.value (utilde : W1p volume
        (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) 2) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _)] w)
    (hd1_mem : ∀ a : Fin d, MemLp (fun y ↦ fderiv ℝ w y (EuclideanSpace.basisFun (Fin d) ℝ a))
      2 (volume.restrict (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _)))
    (hd2_mem : ∀ a c : Fin d, MemLp (fun y ↦ fderiv ℝ (fderiv ℝ w) y
        (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c))
      2 (volume.restrict (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _))) :
    ∃ wSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ N, ContDiff ℝ (⊤ : ℕ∞) (wSeq N)) ∧
      (∀ N, ∀ y ∈ frontier (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) :
        Set (EuclideanSpace ℝ (Fin d))), wSeq N y = 0) ∧
      (Tendsto (fun N ↦ ∫ y in (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _),
        (wSeq N y - w y) ^ 2) atTop (𝓝 0)) ∧
      (∀ a : Fin d, Tendsto (fun N ↦ ∫ y in (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _),
        (fderiv ℝ (wSeq N) y (EuclideanSpace.basisFun (Fin d) ℝ a) -
          fderiv ℝ w y (EuclideanSpace.basisFun (Fin d) ℝ a)) ^ 2) atTop (𝓝 0)) ∧
      (∀ a c : Fin d, Tendsto (fun N ↦
        ∫ y in (openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) : Set _),
        (fderiv ℝ (fderiv ℝ (wSeq N)) y
            (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c) -
          fderiv ℝ (fderiv ℝ w) y
            (EuclideanSpace.basisFun (Fin d) ℝ a) (EuclideanSpace.basisFun (Fin d) ℝ c)) ^ 2)
        atTop (𝓝 0)) := by
  let Q := openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)
  let μ := volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h01 : ∀ _ : Fin d, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  let B := openBoxSineHilbertBasis h01
  have hQ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (by rw [volume_openBox fun _ ↦ zero_le_one]; exact ENNReal.ofReal_ne_top)
  have hw_mem : MemLp w 2 μ := (Lp.memLp (W1p.value (utilde : W1p volume Q 2))).ae_eq huw
  have hΔw_mem : MemLp (Laplacian.laplacian w) 2 μ := by
    have hsum : MemLp (fun y ↦ ∑ a : Fin d, fderiv ℝ (fderiv ℝ w) y (b a) (b a)) 2 μ := by
      convert memLp_finsetSum' Finset.univ (fun a _ ↦ hd2_mem a a) using 1
      ext y; simp [b]
    refine hsum.ae_eq ?_
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with y hy
    have hdf : DifferentiableAt ℝ (fderiv ℝ w) y :=
      ((hw_cd.contDiffAt (Q.isOpen.mem_nhds hy)).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
        |>.differentiableAt (by simp)
    exact (laplacian_eq_sum_sndFDeriv hdf).symm
  let c : (Fin d → ℕ) → ℝ := fun α ↦ B.repr (W1p.value (utilde : W1p volume Q 2)) α
  let d_coeff : (Fin d → ℕ) → ℝ := fun α ↦ B.repr (-(hΔw_mem.toLp (Laplacian.laplacian w))) α
  have hd_eq : ∀ α : Fin d → ℕ,
      d_coeff α = openBoxDirichletEigenvalue (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) α * c α := by
    intro α
    obtain ⟨uα, huα_val, huα_weak⟩ := exists_w1p0_openBoxSineHilbertBasis h01 α
    dsimp only [d_coeff, c]
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, ← huα_val, L2.inner_def]
    have h1 : ∫ y in (Q : Set _),
        ⟪W1p.value (uα : W1p volume Q 2) y, (-(hΔw_mem.toLp (Laplacian.laplacian w))) y⟫_ℝ =
        ∫ y in (Q : Set _), -Laplacian.laplacian w y * W1p.value (uα : W1p volume Q 2) y := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (hΔw_mem.toLp (Laplacian.laplacian w)), hΔw_mem.coeFn_toLp]
        with y hneg hΔ
      rw [hneg, Pi.neg_apply, hΔ, RCLike.inner_apply, conj_trivial]
    rw [h1, ← energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
      (hw_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) huw hΔw_mem uα,
      energyFormH1_one_zero_zero_eq_inner, real_inner_comm,
      ← energyFormH1_one_zero_zero_eq_inner, huα_weak utilde]
  have hsum_lam_sq : Summable (fun α : Fin d → ℕ ↦
      (openBoxDirichletEigenvalue (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) α * c α) ^ 2) := by
    have hmem := lp.memℓp (B.repr (-(hΔw_mem.toLp (Laplacian.laplacian w))))
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
    refine hmem.congr fun α ↦ ?_
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
    exact congrArg (· ^ 2) (hd_eq α)
  let S : ℕ → Finset (Fin d → ℕ) := fun N ↦ Fintype.piFinset fun _ : Fin d ↦ Finset.range N
  have hS_mono : Monotone S := fun M N hMN α hα ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.range_mono hMN (Fintype.mem_piFinset.mp hα i)
  have hS_exh : ∀ α : Fin d → ℕ, ∃ N : ℕ, α ∈ S N := fun α ↦
    ⟨(Finset.univ.sup α) + 1, Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))⟩
  have hex_sub : ∀ T : Finset (Fin d → ℕ), ∃ N₀ : ℕ, T ⊆ S N₀ := fun T ↦ by
    induction T using Finset.induction with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | insert α s _ ih =>
      obtain ⟨N₁, hN₁⟩ := ih
      obtain ⟨N₂, hN₂⟩ := hS_exh α
      refine ⟨max N₁ N₂, Finset.insert_subset_iff.mpr
        ⟨hS_mono (le_max_right N₁ N₂) hN₂, hN₁.trans (hS_mono (le_max_left N₁ N₂))⟩⟩
  let wSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun N y ↦ ∑ α ∈ S N, c α * unitSine α y
  have hwSeq_cd : ∀ N, ContDiff ℝ (⊤ : ℕ∞) (wSeq N) := fun N ↦
    ContDiff.sum fun α _ ↦ contDiff_const.mul (contDiff_unitSine α)
  have hwSeq_fr : ∀ N, ∀ y ∈ frontier (Q : Set (EuclideanSpace ℝ (Fin d))), wSeq N y = 0 :=
    fun N y hy ↦ Finset.sum_eq_zero fun α _ ↦ by
      rw [unitSine, normalizedBoxSineMode_eq_zero_on_frontier h01 _ hy, mul_zero]
  have hw_L2 : Tendsto (fun N ↦ ∫ y in (Q : Set _), (wSeq N y - w y) ^ 2) atTop (𝓝 0) := by
    let wLp : Lp ℝ 2 μ := W1p.value (utilde : W1p volume Q 2)
    let wSeqLp : ℕ → Lp ℝ 2 μ := fun N ↦ ∑ α ∈ S N, c α • B α
    have hhas : HasSum (fun α ↦ c α • B α) wLp := B.hasSum_repr wLp
    have hnorm_lim : Tendsto (fun N ↦ ‖wSeqLp N - wLp‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N ↦ wSeqLp N) atTop (𝓝 wLp) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hhas ε hε
        obtain ⟨N₀, hN₀⟩ := hex_sub T
        refine ⟨N₀, fun N hN ↦ hT (S N) (hN₀.trans (hS_mono hN))⟩
      simpa using ((h0.sub (tendsto_const_nhds (x := wLp))).norm.pow 2)
    refine hnorm_lim.congr fun N ↦ ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae_sum : (wSeqLp N : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] wSeq N := by
      have h1 := Lp.coeFn_finsetSum (S N) (fun α ↦ c α • B α)
      have h2 : ∀ α ∈ S N, ((c α • B α : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
          fun y ↦ c α * unitSine α y := fun α _ ↦ by
        filter_upwards [Lp.coeFn_smul (c α) (B α), coeFn_openBoxSineHilbertBasis h01 α] with y h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]; rfl
      have h3 : ∀ᵐ y ∂μ, ∀ α ∈ S N, ((c α • B α : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin d) → ℝ) y =
          c α * unitSine α y := (ae_ball_iff (S N).countable_toSet).mpr h2
      filter_upwards [h1, h3] with y hy1 hy3
      rw [hy1, Finset.sum_apply]
      exact Finset.sum_congr rfl fun α hα ↦ hy3 α hα
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (wSeqLp N) wLp, hae_sum, huw] with y hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, RCLike.inner_apply, conj_trivial, sq]
  have hlam_ge_one : ∀ α : Fin d → ℕ,
      1 ≤ openBoxDirichletEigenvalue (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) α := fun α ↦ by
    let i₀ : Fin d := ⟨0, by omega⟩
    have h1 : (freq α i₀) ^ 2 ≤
        openBoxDirichletEigenvalue (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) α := by
      rw [openBoxDirichletEigenvalue_def]
      refine Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀) |>.trans_eq' ?_
      simp [freq]
    have h2 : (1 : ℝ) ≤ freq α i₀ := by
      dsimp only [freq]
      have hpi : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
      have hk : (1 : ℝ) ≤ ((α i₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (α i₀)
      nlinarith
    nlinarith
  have hfreq_sq_le : ∀ (α : Fin d → ℕ) (a : Fin d),
      (freq α a) ^ 2 ≤ openBoxDirichletEigenvalue (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) α := by
    intro α a
    rw [openBoxDirichletEigenvalue_def]
    refine Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a) |>.trans_eq' ?_
    simp [freq]
  refine ⟨wSeq, hwSeq_cd, hwSeq_fr, hw_L2, fun a ↦ ?_, fun a c' ↦ ?_⟩
  · refine tendsto_fderiv_unitSine_partial_sums hw_cd hw_mem hS_mono hex_sub hsum_lam_sq hw_L2 a
      (hd1_mem a) fun α ↦ ?_
    have h1 : freq α a ^ 2 ≤
        (openBoxDirichletEigenvalue (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) α) ^ 2 := by
      have ha := hfreq_sq_le α a
      have hge := hlam_ge_one α
      nlinarith
    rw [mul_pow, mul_comm (c α ^ 2)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  · refine tendsto_sndFDeriv_unitSine_partial_sums hw_cd hw_mem hS_mono hex_sub hsum_lam_sq hw_L2
      a c' (hd2_mem a c') fun α ↦ ?_
    have h1 : freq α a ^ 2 * freq α c' ^ 2 ≤
        (openBoxDirichletEigenvalue (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) α) ^ 2 := by
      have ha := hfreq_sq_le α a
      have hc' := hfreq_sq_le α c'
      have hnn : 0 ≤ openBoxDirichletEigenvalue (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) α :=
        openBoxDirichletEigenvalue_nonneg _ _ _
      nlinarith [sq_nonneg (freq α a), sq_nonneg (freq α c')]
    rw [mul_pow, mul_comm (c α ^ 2)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

end UnitCubeSineApprox

end PaperLib

end
