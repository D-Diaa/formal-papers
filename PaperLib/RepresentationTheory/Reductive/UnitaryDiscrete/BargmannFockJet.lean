/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.PartialDeriv

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Weighted Bargmann–Fock Holomorphic Jet Norms and Stirling Asymptotic Bounds

Weighted Bargmann–Fock Hilbert-space calculus on `Fin d → ℂ` for the Gaussian weight
`exp (-∑ j, ‖z j‖ ^ 2)`: exact monomial orthogonality `⟪z^α, z^β⟫ = δ_{α,β} π^d α!`, finite
polynomial Parseval, polydisc Cauchy integral bounds for multi-index jets `∂^α f`, reproducing
kernel identities, Bessel's inequality, and two-sided Robbins–Stirling/Gamma asymptotic bounds.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform.
  Part I*, Comm. Pure Appl. Math. 14 (1961), 187–214, doi:10.1002/cpa.3160140303, MR0157250.
* G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies 122,
  Princeton University Press, 1989, ISBN 978-0-691-08528-9, MR0983366.
* H. Robbins, *A remark on Stirling's formula*, Amer. Math. Monthly 62 (1955), 26–29,
  doi:10.2307/2308012, MR0069328.
-/

public section

open MeasureTheory Filter Metric Set Topology
open scoped Real ENNReal ComplexConjugate Asymptotics

namespace PaperLib.BargmannFockJet

/-! ### 1. Gaussian Weight Measure and Multi-Index Monomials -/

/-- The unnormalized Bargmann–Fock Gaussian weight `exp (-∑ j, ‖z j‖ ^ 2)` on `Fin d → ℂ`. -/
@[expose] noncomputable def bargmannFockWeight (d : ℕ) (z : Fin d → ℂ) : ℝ :=
  Real.exp (-∑ j : Fin d, ‖z j‖ ^ 2)

/-- The Gaussian weight is strictly positive everywhere. -/
theorem bargmannFockWeight_pos (d : ℕ) (z : Fin d → ℂ) : 0 < bargmannFockWeight d z :=
  Real.exp_pos _

/-- The Gaussian weight is bounded above by `1`. -/
theorem bargmannFockWeight_le_one (d : ℕ) (z : Fin d → ℂ) : bargmannFockWeight d z ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- The Gaussian weight factors coordinatewise as `∏ j, exp (-‖z j‖ ^ 2)`. -/
theorem bargmannFockWeight_eq_prod (d : ℕ) (z : Fin d → ℂ) :
    bargmannFockWeight d z = ∏ j : Fin d, Real.exp (-‖z j‖ ^ 2) := by
  rw [bargmannFockWeight, ← Finset.sum_neg_distrib, Real.exp_sum]

@[fun_prop]
private theorem continuous_bargmannFockWeight (d : ℕ) : Continuous (bargmannFockWeight d) := by
  unfold bargmannFockWeight; fun_prop

/-- The unnormalized Bargmann–Fock measure `e^{-|z|^2} dV(z)` on `Fin d → ℂ`. -/
@[expose] noncomputable def bargmannFockMeasure (d : ℕ) : Measure (Fin d → ℂ) :=
  (volume : Measure (Fin d → ℂ)).withDensity fun z ↦ ENNReal.ofReal (bargmannFockWeight d z)

private noncomputable def bargmannFockMeasure1D : Measure ℂ :=
  (volume : Measure ℂ).withDensity fun z ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2))

private theorem bargmannFockMeasure1D_univ :
    bargmannFockMeasure1D Set.univ = ENNReal.ofReal Real.pi := by
  have hint_eq : ∫ z : ℂ, Real.exp (-‖z‖ ^ 2) = Real.pi := by
    simpa [Real.rpow_two, Real.Gamma_one] using
      Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := 0) (by norm_num) (by norm_num)
  rw [bargmannFockMeasure1D, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero
      (by rw [hint_eq]; exact Real.pi_pos.ne')) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), hint_eq]

private theorem isFiniteMeasure_bargmannFockMeasure1D : IsFiniteMeasure bargmannFockMeasure1D :=
  ⟨by rw [bargmannFockMeasure1D_univ]; exact ENNReal.ofReal_lt_top⟩

private theorem bargmannFockMeasure_eq_pi (d : ℕ) :
    bargmannFockMeasure d = Measure.pi fun _ : Fin d ↦ bargmannFockMeasure1D := by
  have : IsFiniteMeasure bargmannFockMeasure1D := isFiniteMeasure_bargmannFockMeasure1D
  have : ∀ _ : Fin d, SigmaFinite
      ((volume : Measure ℂ).withDensity fun w ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2))) :=
    fun _ ↦ by change SigmaFinite bargmannFockMeasure1D; infer_instance
  rw [bargmannFockMeasure, show (volume : Measure (Fin d → ℂ)) =
      Measure.pi fun _ : Fin d ↦ (volume : Measure ℂ) from volume_pi]
  refine ((TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℂ))
    (fun _ ↦ by fun_prop)).trans (withDensity_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [bargmannFockWeight_eq_prod,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]))).symm

/-- The total mass of the unnormalized Bargmann–Fock measure on `ℂᵈ` is `π ^ d`. -/
theorem bargmannFockMeasure_univ (d : ℕ) :
    bargmannFockMeasure d Set.univ = ENNReal.ofReal (Real.pi ^ d) := by
  have : IsFiniteMeasure bargmannFockMeasure1D := isFiniteMeasure_bargmannFockMeasure1D
  rw [bargmannFockMeasure_eq_pi, Measure.pi_univ]
  simp [bargmannFockMeasure1D_univ, ENNReal.ofReal_pow Real.pi_pos.le]

private theorem isFiniteMeasure_bargmannFockMeasure (d : ℕ) :
    IsFiniteMeasure (bargmannFockMeasure d) :=
  ⟨by rw [bargmannFockMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Bochner integration against `bargmannFockMeasure d` as a Gaussian-weighted Lebesgue integral. -/
theorem integral_bargmannFockMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (F : (Fin d → ℂ) → E) :
    (∫ z : Fin d → ℂ, F z ∂bargmannFockMeasure d) =
      ∫ z : Fin d → ℂ, bargmannFockWeight d z • F z := by
  rw [bargmannFockMeasure, integral_withDensity_eq_integral_toReal_smul
    ((continuous_bargmannFockWeight d).measurable.ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (bargmannFockWeight_pos d z).le])

/-- Integrability against `bargmannFockMeasure d` as Lebesgue integrability of the weighted map. -/
theorem integrable_bargmannFockMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (F : (Fin d → ℂ) → E) :
    Integrable F (bargmannFockMeasure d) ↔
      Integrable (fun z : Fin d → ℂ ↦ bargmannFockWeight d z • F z) volume := by
  rw [bargmannFockMeasure, integrable_withDensity_iff_integrable_smul'
    ((continuous_bargmannFockWeight d).measurable.ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (bargmannFockWeight_pos d _).le]

/-- The multi-index factorial `α! = ∏ j, (α j)!`. -/
@[expose] def multiFactorial {d : ℕ} (α : Fin d → ℕ) : ℕ := ∏ j : Fin d, (α j).factorial

/-- Every multi-index factorial is strictly positive. -/
theorem multiFactorial_pos {d : ℕ} (α : Fin d → ℕ) : 0 < multiFactorial α :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Multi-index factorial expressed as a product of Gamma values `∏ j, Γ(α j + 1)`. -/
theorem multiFactorial_eq_gamma {d : ℕ} (α : Fin d → ℕ) :
    (multiFactorial α : ℝ) = ∏ j : Fin d, Real.Gamma ((α j : ℝ) + 1) := by
  unfold multiFactorial; push_cast
  exact Finset.prod_congr rfl fun j _ ↦ (Real.Gamma_nat_eq_factorial (α j)).symm

/-- The multivariate complex monomial `z^α = ∏ j, z j ^ α j` on `Fin d → ℂ`. -/
@[expose] def complexMonomial {d : ℕ} (α : Fin d → ℕ) (z : Fin d → ℂ) : ℂ := ∏ j, z j ^ α j

/-- Every complex monomial `z^α` is entire on `Fin d → ℂ`. -/
@[fun_prop] theorem differentiable_complexMonomial {d : ℕ} (α : Fin d → ℕ) :
    Differentiable ℂ (complexMonomial α) := by unfold complexMonomial; fun_prop

/-- The weighted Bargmann–Fock sesquilinear inner product `∫ conj (f z) * g z e^{-|z|^2} dV(z)`. -/
@[expose] noncomputable def bargmannFockInner {d : ℕ} (f g : (Fin d → ℂ) → ℂ) : ℂ :=
  ∫ z : Fin d → ℂ, star (f z) * g z ∂bargmannFockMeasure d

/-- The weighted Bargmann–Fock squared norm `∫ ‖f z‖ ^ 2 e^{-|z|^2} dV(z)`. -/
@[expose] noncomputable def bargmannFockNormSq {d : ℕ} (f : (Fin d → ℂ) → ℂ) : ℝ :=
  ∫ z : Fin d → ℂ, ‖f z‖ ^ 2 ∂bargmannFockMeasure d

/-- The Bargmann–Fock squared norm is always nonnegative. -/
theorem bargmannFockNormSq_nonneg {d : ℕ} (f : (Fin d → ℂ) → ℂ) : 0 ≤ bargmannFockNormSq f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-! ### 2. Exact Monomial Orthogonality and Finite Polynomial Parseval Identity -/

private theorem integrable_norm_pow_mul_exp_neg_sq_complex (k : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ k * Real.exp (-‖z‖ ^ 2)) volume := by
  refine Integrable.of_integral_ne_zero ?_
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := (k : ℝ)) (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((k : ℝ) + 2) / 2 by positivity)
  rw [show (fun z : ℂ ↦ ‖z‖ ^ k * Real.exp (-‖z‖ ^ 2)) =
      fun z : ℂ ↦ ‖z‖ ^ (k : ℝ) * Real.exp (-‖z‖ ^ (2 : ℝ)) from
    funext fun z ↦ by rw [Real.rpow_natCast, Real.rpow_two], h]; positivity

private theorem integrable_norm_pow_bargmannFock1D (k : ℕ) :
    Integrable (fun w : ℂ ↦ ‖w‖ ^ k) bargmannFockMeasure1D := by
  rw [bargmannFockMeasure1D, integrable_withDensity_iff_integrable_smul'
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm (Real.exp _)]
  exact integrable_norm_pow_mul_exp_neg_sq_complex k

private theorem integrable_conj_pow_mul_pow_bargmannFock1D (m n : ℕ) :
    Integrable (fun z : ℂ ↦ star (z ^ m) * z ^ n) bargmannFockMeasure1D :=
  (integrable_norm_pow_bargmannFock1D (m + n)).mono'
    ((continuous_pow m).star.mul (continuous_pow n)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [norm_mul, norm_star, norm_pow, norm_pow, ← pow_add])

private theorem integral_Ioo_neg_pi_pi_exp_int_mul_I (k : ℤ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hk
  · subst hk; simp [Complex.real_smul]; ring
  · rw [show (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
        fun θ : ℝ ↦ Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) from
      funext fun θ ↦ by congr 1; ring,
      integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero),
      Complex.ofReal_neg, show Complex.exp (((k : ℂ) * Complex.I) * (Real.pi : ℂ)) =
        Complex.exp (((k : ℂ) * Complex.I) * (-Real.pi : ℂ)) by
        rw [show ((k : ℂ) * Complex.I) * (Real.pi : ℂ) =
          ((k : ℂ) * Complex.I) * (-Real.pi : ℂ) + k * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one], sub_self, zero_div]

private theorem integral_Ioi_pow_mul_exp_neg_sq (m : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * m + 1) * Real.exp (-r ^ 2) = (m.factorial : ℝ) / 2 := by
  have hg := _root_.integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * m + 1 : ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [show (fun r : ℝ ↦ r ^ (2 * m + 1) * Real.exp (-r ^ 2)) =
      fun r : ℝ ↦ r ^ (2 * m + 1 : ℝ) * Real.exp (-r ^ (2 : ℝ)) from
    funext fun r ↦ by rw [Real.rpow_two, ← Real.rpow_natCast]; push_cast; rfl, hg,
    show ((2 * (m : ℝ) + 1 + 1) / 2) = (m : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]; ring

private theorem integral_conj_pow_mul_pow_bargmannFock1D (m n : ℕ) :
    ∫ z : ℂ, star (z ^ m) * z ^ n ∂bargmannFockMeasure1D =
      if m = n then (Real.pi * (m.factorial : ℝ) : ℂ) else 0 := by
  rw [bargmannFockMeasure1D, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  rw [← Complex.integral_comp_polarCoord_symm]
  change (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, _) = _
  have hpol : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • ((Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2) : ℂ) *
        (star (Complex.polarCoord.symm p ^ m) * Complex.polarCoord.symm p ^ n)) =
      ((p.1 ^ (m + n + 1) * Real.exp (-p.1 ^ 2) : ℝ) : ℂ) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * p.2 * Complex.I) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hcs : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos,
        Complex.ofReal_sin]
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr, hcs, Complex.real_smul, Complex.star_def,
      map_pow, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    push_cast
    rw [mul_neg, ← show Complex.exp (-((m : ℂ) * ((θ : ℂ) * Complex.I))) *
        Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) =
        Complex.exp (((n : ℂ) - (m : ℂ)) * (θ : ℂ) * Complex.I) by
      rw [← Complex.exp_add]; congr 1; ring, pow_add, pow_succ]; ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpol,
    Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul (fun r : ℝ ↦ ((r ^ (m + n + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ))
      (fun θ : ℝ ↦ Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * θ * Complex.I)),
    integral_Ioo_neg_pi_pi_exp_int_mul_I]
  split_ifs with hmn hmn'
  · subst hmn'; simp_rw [← two_mul]
    rw [integral_complex_ofReal, integral_Ioi_pow_mul_exp_neg_sq]; push_cast; ring
  · exact absurd (by omega) hmn'
  · exact absurd (by omega) hmn
  · simp

/-- Every complex monomial `z^α` is square-integrable against `bargmannFockMeasure d`. -/
theorem integrable_complexMonomial_norm_sq {d : ℕ} (α : Fin d → ℕ) :
    Integrable (fun z : Fin d → ℂ ↦ ‖complexMonomial α z‖ ^ 2) (bargmannFockMeasure d) := by
  have : IsFiniteMeasure bargmannFockMeasure1D := isFiniteMeasure_bargmannFockMeasure1D
  rw [show (fun z : Fin d → ℂ ↦ ‖complexMonomial α z‖ ^ 2) =
      fun z : Fin d → ℂ ↦ ∏ j : Fin d, ‖z j‖ ^ (2 * α j) from funext fun z ↦ by
        simp only [complexMonomial, norm_prod, norm_pow, ← Finset.prod_pow, ← pow_mul,
          mul_comm (α _) 2], bargmannFockMeasure_eq_pi]
  exact Integrable.fintype_prod fun j ↦ integrable_norm_pow_bargmannFock1D (2 * α j)

/-- **Exact Bargmann–Fock monomial orthogonality**:
`∫ conj (z^α) * z^β e^{-|z|^2} dV(z) = δ_{α,β} π^d α!`. -/
theorem bargmannFockInner_complexMonomial {d : ℕ} (α β : Fin d → ℕ) :
    bargmannFockInner (complexMonomial α) (complexMonomial β) =
      if α = β then (Real.pi ^ d * (multiFactorial α : ℝ) : ℂ) else 0 := by
  have : IsFiniteMeasure bargmannFockMeasure1D := isFiniteMeasure_bargmannFockMeasure1D
  unfold bargmannFockInner complexMonomial
  rw [bargmannFockMeasure_eq_pi,
    show (fun z : Fin d → ℂ ↦ star (∏ j, z j ^ α j) * ∏ j, z j ^ β j) =
      fun z ↦ ∏ j : Fin d, (star (z j ^ α j) * z j ^ β j) from
      funext fun z ↦ by rw [star_prod, Finset.prod_mul_distrib],
    integral_fintype_prod_eq_prod (f := fun j (w : ℂ) ↦ star (w ^ α j) * w ^ β j)]
  simp_rw [integral_conj_pow_mul_pow_bargmannFock1D]
  by_cases h : α = β
  · subst h; simp only [↓reduceIte, multiFactorial, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]; push_cast; rfl
  · simp only [h, ↓reduceIte]; obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- **Exact Bargmann–Fock monomial squared norm**: `‖z^α‖² = π^d α!`. -/
theorem bargmannFockNormSq_complexMonomial {d : ℕ} (α : Fin d → ℕ) :
    bargmannFockNormSq (complexMonomial α) = Real.pi ^ d * (multiFactorial α : ℝ) := by
  have hinner := bargmannFockInner_complexMonomial α α; simp only [↓reduceIte] at hinner
  have hcast : (bargmannFockNormSq (complexMonomial α) : ℂ) =
      bargmannFockInner (complexMonomial α) (complexMonomial α) := by
    rw [bargmannFockNormSq, ← integral_complex_ofReal, bargmannFockInner]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl)
  exact Complex.ofReal_injective (by simpa [hcast] using hinner)

/-- Gamma-function form of the Bargmann–Fock monomial squared norm:
`‖z^α‖² = π^d ∏ j, Γ(α j + 1)`. -/
theorem bargmannFockNormSq_complexMonomial_eq_gamma {d : ℕ} (α : Fin d → ℕ) :
    bargmannFockNormSq (complexMonomial α) =
      Real.pi ^ d * ∏ j : Fin d, Real.Gamma ((α j : ℝ) + 1) := by
  rw [bargmannFockNormSq_complexMonomial, multiFactorial_eq_gamma]

private theorem integrable_conj_monomial_mul_monomial {d : ℕ} (α β : Fin d → ℕ) :
    Integrable (fun z : Fin d → ℂ ↦ star (complexMonomial α z) * complexMonomial β z)
      (bargmannFockMeasure d) := by
  have : IsFiniteMeasure bargmannFockMeasure1D := isFiniteMeasure_bargmannFockMeasure1D
  rw [bargmannFockMeasure_eq_pi,
    show (fun z : Fin d → ℂ ↦ star (complexMonomial α z) * complexMonomial β z) =
      fun z ↦ ∏ j : Fin d, (star (z j ^ α j) * z j ^ β j) from
      funext fun z ↦ by simp only [complexMonomial, star_prod, Finset.prod_mul_distrib]]
  exact Integrable.fintype_prod fun j ↦ integrable_conj_pow_mul_pow_bargmannFock1D (α j) (β j)

private theorem norm_sum_monomial_sq_eq {d : ℕ} (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ)
    (z : Fin d → ℂ) :
    ((‖∑ α ∈ S, c α * complexMonomial α z‖ ^ 2 : ℝ) : ℂ) =
      ∑ α ∈ S, ∑ β ∈ S, (star (c α) * c β) *
        (star (complexMonomial α z) * complexMonomial β z) := by
  rw [show ((‖∑ α ∈ S, c α * complexMonomial α z‖ ^ 2 : ℝ) : ℂ) =
      star (∑ α ∈ S, c α * complexMonomial α z) * ∑ α ∈ S, c α * complexMonomial α z by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl, star_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by rw [star_mul']; ring

/-- **Finite-polynomial Bargmann–Fock Parseval identity**:
`‖∑_{α ∈ S} c_α z^α‖² = π^d ∑_{α ∈ S} α! ‖c_α‖²`. -/
theorem bargmannFockNormSq_finset_sum_monomial {d : ℕ}
    (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) :
    bargmannFockNormSq (fun z ↦ ∑ α ∈ S, c α * complexMonomial α z) =
      Real.pi ^ d * ∑ α ∈ S, (multiFactorial α : ℝ) * ‖c α‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [bargmannFockNormSq, ← integral_complex_ofReal]; simp_rw [norm_sum_monomial_sq_eq]
  rw [integral_finsetSum S fun α _ ↦ integrable_finsetSum S fun β _ ↦
    (integrable_conj_monomial_mul_monomial α β).const_mul _]
  rw [Finset.sum_congr rfl (fun α hα ↦ by
    rw [integral_finsetSum S fun β _ ↦ (integrable_conj_monomial_mul_monomial α β).const_mul _]
    simp_rw [integral_const_mul, show ∀ β, ∫ z, star (complexMonomial α z) * complexMonomial β z
        ∂bargmannFockMeasure d = bargmannFockInner (complexMonomial α) (complexMonomial β) from
      fun _ ↦ rfl, bargmannFockInner_complexMonomial]
    rw [Finset.sum_eq_single α (fun β _ hβα ↦ by simp [hβα.symm]) (fun hnot ↦ absurd hα hnot)]
    simp only [↓reduceIte, Complex.star_def]
    rw [← mul_assoc, Complex.conj_mul']; push_cast; ring :
    ∀ α ∈ S, (∫ z, ∑ β ∈ S, (star (c α) * c β) * (star (complexMonomial α z) * complexMonomial β z)
      ∂bargmannFockMeasure d) = (Real.pi ^ d : ℂ) * ((multiFactorial α : ℝ) * (‖c α‖ ^ 2 : ℝ))),
    ← Finset.mul_sum]; push_cast; rfl

/-! ### 3. Holomorphic Multi-Index Jets and Polydisc Cauchy Integral Formula -/

/-- The mixed complex partial derivative operator `∂^α` on `(Fin d → ℂ) → ℂ`. -/
@[expose] noncomputable def holomorphicJet {d : ℕ} (α : Fin d → ℕ)
    (f : (Fin d → ℂ) → ℂ) : (Fin d → ℂ) → ℂ :=
  (List.finRange d).foldr (fun j F ↦ (TauCeti.partialDeriv j)^[α j] F) f

/-- The zeroth multi-index jet is the function itself. -/
@[simp] theorem holomorphicJet_zero {d : ℕ} (f : (Fin d → ℂ) → ℂ) :
    holomorphicJet (0 : Fin d → ℕ) f = f := by
  unfold holomorphicJet; generalize List.finRange d = l
  induction l with | nil => rfl | cons _ _ _ => simp_all

private theorem holomorphicJet_fold_prod {d : ℕ} (l : List (Fin d)) (hl : l.Nodup)
    (α : Fin d → ℕ) (g : Fin d → ℂ → ℂ) (hg : ∀ j, Differentiable ℂ (g j)) :
    l.foldr (fun j F ↦ (TauCeti.partialDeriv j)^[α j] F) (fun z : Fin d → ℂ ↦ ∏ j, g j (z j)) =
      fun z : Fin d → ℂ ↦ ∏ j, (if j ∈ l then iteratedDeriv (α j) (g j) else g j) (z j) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, ih hl.2, TauCeti.iterate_partialDeriv_prod
      (fun j ↦ by split_ifs; exacts [(hg j).iteratedDeriv _, hg j]) i (α i)]
    ext z; refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]

/-- Multi-index jet of a complex monomial at the origin: `∂^α (z^β)(0) = δ_{α,β} α!`. -/
theorem holomorphicJet_complexMonomial_zero {d : ℕ} (α β : Fin d → ℕ) :
    holomorphicJet α (complexMonomial β) 0 =
      if α = β then (multiFactorial α : ℂ) else 0 := by
  have h := congr_fun (holomorphicJet_fold_prod (List.finRange d) (List.nodup_finRange d) α
    (fun j w ↦ w ^ β j) (fun _ ↦ by fun_prop)) 0
  change holomorphicJet α (complexMonomial β) 0 = _ at h
  rw [h]; simp only [List.mem_finRange, ↓reduceIte, Pi.zero_apply, iteratedDeriv_fun_pow_zero]
  by_cases hab : α = β
  · subst hab; simp [multiFactorial]
  · simp only [hab, ↓reduceIte]; obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private theorem two_pi_I_ne_zero' : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    Complex.I_ne_zero

private noncomputable def cauchyJetKernel {d : ℕ} (f : (Fin d → ℂ) → ℂ)
    (c : Fin d → ℂ) (R : Fin d → ℝ) (β : Fin d → ℕ) (w : Fin d → ℂ) : ℂ :=
  (multiFactorial β : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ d •
    ∯ ζ in T(c, R), (∏ j, (ζ j - w j) ^ (β j + 1))⁻¹ • f ζ)

private theorem partialDeriv_cauchyJetKernel {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {c w : Fin d → ℂ} {R : Fin d → ℝ}
    (hc : ContinuousOn f (Set.univ.pi fun j ↦ Metric.closedBall (c j) (R j)))
    (hw : w ∈ Set.univ.pi fun j ↦ Metric.ball (c j) (R j)) (β : Fin d → ℕ) (k : Fin d) :
    TauCeti.partialDeriv k (cauchyJetKernel f c R β) w =
      cauchyJetKernel f c R (Function.update β k (β k + 1)) w := by
  have hR : ∀ j : Fin d, 0 < R j := fun j ↦ pos_of_mem_ball (hw j trivial)
  let K : Set (Fin d → ℂ) := Set.univ.pi fun j ↦ Metric.sphere (c j) (R j)
  have hφK : ∀ θ : Fin d → ℝ, torusMap c R θ ∈ K :=
    TauCeti.torusMap_mem_pi_sphere fun j ↦ (hR j).le
  have hne : ∀ y ∈ K, ∀ j : Fin d, y j - w j ≠ 0 := fun y hy j ↦ sub_ne_zero.mpr fun h ↦
    (Metric.mem_ball.mp (hw j trivial)).ne (by
      have hs : dist (y j) (c j) = R j := hy j trivial; rw [h] at hs; exact hs)
  let kern : (Fin d → ℂ) × (Fin d → ℂ) → ℂ := fun p ↦ (∏ j, (p.2 j - p.1 j) ^ (β j + 1))⁻¹
  have hkern_an : ∀ y ∈ K, AnalyticAt ℂ kern (w, y) := fun y hy ↦
    (Finset.analyticAt_fun_prod Finset.univ fun j _ ↦
      ((((ContinuousLinearMap.proj (R := ℂ) j).comp (.snd ℂ (Fin d → ℂ) (Fin d → ℂ)) -
        (ContinuousLinearMap.proj (R := ℂ) j).comp (.fst ℂ (Fin d → ℂ) (Fin d → ℂ))).analyticAt
          (w, y)).pow _)).inv (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hne y hy j))
  let g : (Fin d → ℝ) → ℂ := fun θ ↦
    (∏ i : Fin d, (R i : ℂ) * Complex.exp (θ i * Complex.I) * Complex.I) * f (torusMap c R θ)
  have hg_cont : Continuous g :=
    (by fun_prop : Continuous fun θ : Fin d → ℝ ↦
        ∏ i : Fin d, (R i : ℂ) * Complex.exp (θ i * Complex.I) * Complex.I).mul
      (hc.comp_continuous (TauCeti.continuous_torusMap c R) fun θ j _ ↦
        Metric.sphere_subset_closedBall (hφK θ j trivial))
  let μ : Measure (Fin d → ℝ) := volume.restrict (Set.Icc (0 : Fin d → ℝ) fun _ ↦ 2 * Real.pi)
  have hfd := (TauCeti.hasFDerivAt_integral_smul_of_analyticAt (μ := μ)
    (isCompact_univ_pi fun _ ↦ isCompact_sphere _ _) (TauCeti.continuous_torusMap c R) hφK
    hkern_an hg_cont.integrableOn_Icc).const_smul
    ((multiFactorial β : ℂ) * (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ d)
  rw [show ((multiFactorial β : ℂ) * (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ d) •
      (fun q ↦ ∫ θ, g θ • kern (q, torusMap c R θ) ∂μ) = cauchyJetKernel f c R β from by
    ext q; simp only [Pi.smul_apply, cauchyJetKernel, torusIntegral, g, kern, μ, smul_eq_mul,
      mul_assoc]
    congr 2; exact setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ by ring] at hfd
  have hG_int : Integrable (fun θ : Fin d → ℝ ↦ g θ •
      (fderiv ℂ kern (w, torusMap c R θ)).comp (.inl ℂ (Fin d → ℂ) (Fin d → ℂ))) μ :=
    (hg_cont.smul (continuous_iff_continuousAt.mpr fun θ ↦
      ((hkern_an _ (hφK θ)).fderiv.continuousAt.clm_comp continuousAt_const).comp_of_eq
        (f := fun θ' ↦ (w, torusMap c R θ'))
        (continuous_const.prodMk (TauCeti.continuous_torusMap c R)).continuousAt
          rfl)).integrableOn_Icc
  let β' : Fin d → ℕ := Function.update β k (β k + 1)
  have hk_deriv (y : Fin d → ℂ) (hy : y ∈ K) :
      fderiv ℂ kern (w, y) (Pi.single k 1, 0) =
        ((β k + 1 : ℕ) : ℂ) * (∏ j : Fin d, (y j - w j) ^ (β' j + 1))⁻¹ := by
    let γ : ℂ → (Fin d → ℂ) × (Fin d → ℂ) := fun s ↦ (Function.update w k s, y)
    have hγ : HasDerivAt γ (Pi.single k 1, 0) (w k) :=
      ((hasFDerivAt_update w (i := k) (w k)).hasDerivAt.congr_deriv (by
        ext j; by_cases hj : j = k <;> [subst hj; skip] <;> simp [*])).prodMk
        (hasDerivAt_const (w k) y)
    have hkf : HasFDerivAt kern (fderiv ℂ kern (w, y)) (Function.update w k (w k), y) := by
      rw [Function.update_eq_self]; exact (hkern_an y hy).differentiableAt.hasFDerivAt
    have h1 : HasDerivAt (kern ∘ γ) (fderiv ℂ kern (w, y) (Pi.single k 1, 0)) (w k) := by
      simpa [ContinuousLinearMap.comp_apply] using (hkf.comp (w k) hγ.hasFDerivAt).hasDerivAt
    have hpow : HasDerivAt (fun s : ℂ ↦ (y k - s) ^ (β k + 1))
        (-((β k + 1 : ℕ) : ℂ) * (y k - w k) ^ β k) (w k) := by
      have ht := (hasDerivAt_pow (β k + 1) (y k - w k)).comp (w k)
        ((hasDerivAt_const (w k) (y k)).sub (hasDerivAt_id (w k)))
      simp only [Nat.add_sub_cancel, zero_sub, mul_neg, mul_one] at ht
      exact ht.congr_deriv (by ring)
    have h2 := (hpow.inv (pow_ne_zero _ (hne y hy k))).mul_const
      (∏ j ∈ Finset.univ.erase k, (y j - w j) ^ (β j + 1))⁻¹
    have hfun : (kern ∘ γ) = fun s : ℂ ↦ ((y k - s) ^ (β k + 1))⁻¹ *
        (∏ j ∈ Finset.univ.erase k, (y j - w j) ^ (β j + 1))⁻¹ := funext fun s ↦ by
      simp only [Function.comp_apply, kern, γ]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ (y j - Function.update w k s j) ^ (β j + 1)) (Finset.mem_univ k),
        Function.update_self, Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)], mul_inv]
    rw [hfun] at h1
    have hpe2 : ∏ j ∈ Finset.univ.erase k, (y j - w j) ^ (β' j + 1) =
        ∏ j ∈ Finset.univ.erase k, (y j - w j) ^ (β j + 1) := Finset.prod_congr rfl fun j hj ↦ by
      simp [β', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h1.unique h2, ← Finset.mul_prod_erase Finset.univ
      (fun j ↦ (y j - w j) ^ (β' j + 1)) (Finset.mem_univ k), hpe2]
    simp only [β', Function.update_self, mul_inv, pow_succ]; field_simp [hne y hy k]
  have hmf : (multiFactorial β' : ℂ) = (multiFactorial β : ℂ) * ((β k + 1 : ℕ) : ℂ) := by
    exact_mod_cast (show multiFactorial β' = multiFactorial β * (β k + 1) by
      unfold multiFactorial
      have hpe3 : ∏ j ∈ Finset.univ.erase k, (β' j).factorial =
          ∏ j ∈ Finset.univ.erase k, (β j).factorial := Finset.prod_congr rfl fun j hj ↦ by
        simp [β', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ (β j).factorial) (Finset.mem_univ k), hpe3]
      simp only [β', Function.update_self, Nat.factorial_succ]; ring)
  change TauCeti.partialDeriv k (cauchyJetKernel f c R β) w = cauchyJetKernel f c R β' w
  rw [TauCeti.partialDeriv_apply, hfd.fderiv, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.integral_apply hG_int]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, cauchyJetKernel, torusIntegral, hmf, smul_eq_mul]
  have hi : ∫ θ, g θ * ((fderiv ℂ kern (w, torusMap c R θ)) (Pi.single k 1, 0)) ∂μ =
      ((β k + 1 : ℕ) : ℂ) * ∫ θ in Set.Icc (0 : Fin d → ℝ) fun _ ↦ 2 * Real.pi,
        (∏ i, (R i : ℂ) * Complex.exp (θ i * Complex.I) * Complex.I) *
          ((∏ j, (torusMap c R θ j - w j) ^ (β' j + 1))⁻¹ * f (torusMap c R θ)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ by
      rw [hk_deriv _ (hφK θ)]; simp only [g]; ring
  rw [hi]; ring

private theorem iterate_partialDeriv_congr_open {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {F G : (Fin d → ℂ) → ℂ} (hFG : Set.EqOn F G U) (k : Fin d) (m : ℕ) :
    Set.EqOn ((TauCeti.partialDeriv k)^[m] F) ((TauCeti.partialDeriv k)^[m] G) U := by
  induction m with
  | zero => exact hFG
  | succ m ih =>
    intro w hw; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hev : (TauCeti.partialDeriv k)^[m] F =ᶠ[𝓝 w] (TauCeti.partialDeriv k)^[m] G :=
      Filter.eventually_of_mem (hU.mem_nhds hw) ih
    simp only [TauCeti.partialDeriv_apply, hev.fderiv_eq]

private theorem iterate_partialDeriv_cauchyJetKernel {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {c : Fin d → ℂ} {R : Fin d → ℝ}
    (hc : ContinuousOn f (Set.univ.pi fun j ↦ Metric.closedBall (c j) (R j)))
    (β : Fin d → ℕ) (k : Fin d) (m : ℕ) :
    Set.EqOn ((TauCeti.partialDeriv k)^[m] (cauchyJetKernel f c R β))
      (cauchyJetKernel f c R (Function.update β k (β k + m)))
      (Set.univ.pi fun j ↦ Metric.ball (c j) (R j)) := by
  have hopen : IsOpen (Set.univ.pi fun j ↦ Metric.ball (c j) (R j)) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  induction m with
  | zero => intro w _; simp [Function.update_eq_self]
  | succ m ih =>
    intro w hw; have h1 := iterate_partialDeriv_congr_open hopen ih k 1 hw
    simp only [Function.iterate_one] at h1; rw [Function.iterate_succ_apply', h1,
      partialDeriv_cauchyJetKernel hc hw _ k, Function.update_idem, Function.update_self, add_assoc]

/-- **Polydisc Cauchy integral formula for holomorphic multi-index jets**:
`∂^α f(w) = α! (2πi)^{-d} ∯_{T(c, R)} (∏ j, (ζ j - w j)^{-(α j + 1)}) f(ζ) dζ`. -/
theorem holomorphicJet_eq_factorial_mul_torusIntegral {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {c w : Fin d → ℂ} {R : Fin d → ℝ}
    (hc : ContinuousOn f (Set.univ.pi fun j ↦ Metric.closedBall (c j) (R j)))
    (hd : ∀ z ∈ Set.univ.pi (fun j ↦ Metric.closedBall (c j) (R j)), ∀ j,
      z j ∈ Metric.ball (c j) (R j) →
        DifferentiableAt ℂ (fun x ↦ f (Function.update z j x)) (z j))
    (hw : w ∈ Set.univ.pi fun j ↦ Metric.ball (c j) (R j)) (α : Fin d → ℕ) :
    holomorphicJet α f w =
      (multiFactorial α : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ d •
        ∯ ζ in T(c, R), (∏ j, (ζ j - w j) ^ (α j + 1))⁻¹ • f ζ) := by
  have hopen : IsOpen (Set.univ.pi fun j ↦ Metric.ball (c j) (R j)) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hfold : ∀ (l : List (Fin d)), l.Nodup →
      Set.EqOn (l.foldr (fun j F ↦ (TauCeti.partialDeriv j)^[α j] F) f)
        (cauchyJetKernel f c R fun j ↦ if j ∈ l then α j else 0)
        (Set.univ.pi fun j ↦ Metric.ball (c j) (R j)) := fun l hl ↦ by
    induction l with
    | nil =>
      intro x hx
      simp only [List.foldr_nil, List.not_mem_nil, ↓reduceIte, cauchyJetKernel, multiFactorial,
        Nat.factorial_zero, Finset.prod_const_one, Nat.cast_one, one_mul, zero_add, pow_one]
      rw [hc.torusIntegral_prod_sub_inv_smul hd hx, smul_smul, ← mul_pow,
        inv_mul_cancel₀ two_pi_I_ne_zero', one_pow, one_smul]
    | cons k l ih =>
      rw [List.nodup_cons] at hl; intro x hx
      rw [List.foldr_cons, iterate_partialDeriv_congr_open hopen (ih hl.2) k (α k) hx,
        iterate_partialDeriv_cauchyJetKernel hc _ k (α k) hx]
      congr 1; ext j; by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [*]
  simpa only [holomorphicJet, cauchyJetKernel, List.mem_finRange, ↓reduceIte] using
    hfold (List.finRange d) (List.nodup_finRange d) hw

/-- **Polydisc Cauchy jet bound**: `‖∂^α f(c)‖ ≤ M * α! / ∏ j, R j ^ α j`. -/
theorem norm_holomorphicJet_le_polydisc {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {c : Fin d → ℂ} {R : Fin d → ℝ} {M : ℝ} (hR : ∀ j : Fin d, 0 < R j)
    (hc : ContinuousOn f (Set.univ.pi fun j ↦ Metric.closedBall (c j) (R j)))
    (hd : ∀ z ∈ Set.univ.pi (fun j ↦ Metric.closedBall (c j) (R j)), ∀ j,
      z j ∈ Metric.ball (c j) (R j) →
        DifferentiableAt ℂ (fun x ↦ f (Function.update z j x)) (z j))
    (hf : ∀ z ∈ Set.univ.pi (fun j ↦ Metric.sphere (c j) (R j)), ‖f z‖ ≤ M) (α : Fin d → ℕ) :
    ‖holomorphicJet α f c‖ ≤ M * (multiFactorial α : ℝ) / ∏ j : Fin d, R j ^ α j := by
  rw [holomorphicJet_eq_factorial_mul_torusIntegral hc hd
    (fun j _ ↦ Metric.mem_ball_self (hR j)) α, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (TauCeti.norm_torusIntegral_cauchyCoeff_le hR hf α)
    (Nat.cast_nonneg _)).trans_eq ?_
  simp_rw [inv_pow, Finset.prod_inv_distrib]; ring

/-! ### 4. Bargmann–Fock Reproducing Kernel, Jet Projection, and Cauchy–Schwarz Bounds -/

private theorem differentiableAt_update_slice {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (z : Fin d → ℂ) (j : Fin d) :
    DifferentiableAt ℂ (fun x ↦ f (Function.update z j x)) (z j) :=
  (hf _).comp (z j) (differentiableAt_pi.mpr fun i ↦ by
    by_cases hi : i = j <;> [subst hi; skip] <;> simp [*, differentiableAt_const])

private theorem iteratedDeriv_eq_circleIntegral_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    iteratedDeriv k g 0 = (k.factorial : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ ζ in C(0, r), (ζ ^ (k + 1))⁻¹ * g ζ) := by
  let K (m : ℕ) (w : ℂ) : ℂ := (m.factorial : ℂ) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ ζ in C(0, r), (ζ - w) ^ (-(m + 1 : ℤ)) • g ζ
  have hK : ∀ m : ℕ, Set.EqOn (iteratedDeriv m g) (K m) (Metric.ball 0 r) := fun m ↦ by
    induction m with
    | zero =>
      intro w hw; have h0 := hg.differentiableOn.circleIntegral_sub_inv_smul hw
      simp only [K, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero,
        zero_add, zpow_neg_one]; rw [h0, smul_eq_mul, inv_mul_cancel_left₀ two_pi_I_ne_zero']
    | succ m ih =>
      intro w hw
      have hhd := (Complex.hasDerivAt_circleIntegral_sub_zpow_smul (n := -(m + 1 : ℤ))
        (hg.continuous.continuousOn.circleIntegrable hr.le)
        (fun (h : w ∈ Metric.sphere 0 |r|) ↦ (mem_ball_zero_iff.mp hw).ne
          (by simpa [Metric.mem_sphere, abs_of_pos hr] using h))).const_mul
        ((m.factorial : ℂ) * (2 * Real.pi * Complex.I : ℂ)⁻¹)
      have hev : iteratedDeriv m g =ᶠ[𝓝 w] K m :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) ih
      rw [iteratedDeriv_succ, hev.deriv_eq, hhd.deriv]
      simp only [K, Nat.factorial_succ, Nat.cast_mul, smul_eq_mul]
      rw [show (-(m + 1 : ℤ) - 1) = -((m + 1) + 1 : ℤ) by omega]; push_cast; ring
  have hk := hK k (Metric.mem_ball_self hr)
  simp only [K, sub_zero, zpow_neg, smul_eq_mul] at hk
  rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega, mul_assoc] at hk
  simpa only [zpow_natCast] using hk

private theorem bargmannFockInner_pow_1D {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hL2 : Integrable (fun w : ℂ ↦ ‖g w‖ ^ 2) bargmannFockMeasure1D) (k : ℕ) :
    ∫ w : ℂ, star (w ^ k) * g w ∂bargmannFockMeasure1D = Real.pi * iteratedDeriv k g 0 := by
  have hint1 : Integrable (fun w : ℂ ↦ star (w ^ k) * g w) bargmannFockMeasure1D :=
    (((integrable_norm_pow_bargmannFock1D (2 * k)).add hL2).div_const 2).mono'
      ((continuous_pow k).star.mul hg.continuous).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        dsimp only [Pi.add_apply]; rw [norm_mul, norm_star, norm_pow, pow_mul']
        nlinarith [sq_nonneg (‖w‖ ^ k - ‖g w‖)])
  rw [bargmannFockMeasure1D, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hintV : Integrable (fun w : ℂ ↦ Real.exp (-‖w‖ ^ 2) • (star (w ^ k) * g w)) volume := by
    rw [bargmannFockMeasure1D, integrable_withDensity_iff_integrable_smul'
      (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint1
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using hint1
  rw [← Complex.integral_comp_polarCoord_symm]
  change (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, _) = _
  have hps : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    rw [funext Complex.polarCoord_symm_apply]; fun_prop
  have hpol_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • (Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2)
      • (star (Complex.polarCoord.symm p ^ k) * g (Complex.polarCoord.symm p))))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    refine ⟨(continuous_fst.smul ((Real.continuous_exp.comp (hps.norm.pow 2).neg).smul
      (((hps.pow k).star).mul (hg.continuous.comp hps)))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, show ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ‖p.1 • (Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2) •
          (star (Complex.polarCoord.symm p ^ k) * g (Complex.polarCoord.symm p)))‖ₑ =
        ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
          ‖Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2) •
            (star (Complex.polarCoord.symm p ^ k) * g (Complex.polarCoord.symm p))‖ₑ from
      setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ by
        rw [eNorm_smul, Real.eNorm_eq_ofReal hp.1.le, smul_eq_mul],
      Complex.lintegral_comp_polarCoord_symm
        (f := fun w ↦ ‖Real.exp (-‖w‖ ^ 2) • (star (w ^ k) * g w)‖ₑ)]; exact hintV.2
  rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ hpol_int]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, r • (Real.exp (-‖Complex.polarCoord.symm (r, θ)‖ ^ 2) •
          (star (Complex.polarCoord.symm (r, θ) ^ k) * g (Complex.polarCoord.symm (r, θ))))) =
      ((r ^ (2 * k + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ) *
        ((2 * Real.pi : ℂ) / (k.factorial : ℂ) * iteratedDeriv k g 0) := fun r hr ↦ by
    have hr0 : 0 < r := hr
    let φ : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 r) θ •
      ((circleMap 0 r θ ^ (k + 1))⁻¹ * g (circleMap 0 r θ))
    have hrew (θ : ℝ) :
        r • (Real.exp (-‖Complex.polarCoord.symm (r, θ)‖ ^ 2) •
          (star (Complex.polarCoord.symm (r, θ) ^ k) * g (Complex.polarCoord.symm (r, θ)))) =
        ((r ^ (2 * k + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ) * ((Complex.I : ℂ)⁻¹ * φ θ) := by
      have hcs : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
        simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos,
          Complex.ofReal_sin]
      have hstar : star (circleMap 0 r θ) = (r : ℂ) * Complex.exp (-(θ * Complex.I)) := by
        simp only [circleMap, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal,
          ← Complex.exp_conj, Complex.conj_I, mul_neg]
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr0, hcs, smul_smul, Complex.real_smul]
      simp only [φ, deriv_circleMap, smul_eq_mul]
      rw [Complex.star_def, map_pow, ← Complex.star_def, hstar, circleMap, zero_add, mul_pow,
        mul_pow, mul_inv, ← Complex.exp_nat_mul, mul_neg, Complex.exp_neg, ← Complex.exp_nat_mul,
        show 2 * k + 1 = k + k + 1 by omega]
      push_cast; rw [pow_succ, pow_add, pow_succ]
      have he : Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I * ((k : ℂ) + 1)) := by
        rw [← Complex.exp_add]; congr 1; ring
      field_simp [Complex.ofReal_ne_zero.mpr hr0.ne', Complex.exp_ne_zero _, Complex.I_ne_zero]
      rw [← he, pow_succ, pow_add]; ring
    simp_rw [hrew]; rw [integral_const_mul, integral_const_mul]
    have hper : Function.Periodic φ (2 * Real.pi) := fun θ ↦ by
      simp [φ, deriv_circleMap, circleMap, Complex.exp_add, add_mul, Complex.exp_two_pi_mul_I]
    rw [show ∫ θ in Set.Ioo (-Real.pi) Real.pi, φ θ = ∮ ζ in C(0, r), (ζ ^ (k + 1))⁻¹ * g ζ by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        simpa [circleIntegral, φ, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
          hper.intervalIntegral_add_eq (-Real.pi) 0,
      show (∮ ζ in C(0, r), (ζ ^ (k + 1))⁻¹ * g ζ) =
          (2 * Real.pi * Complex.I : ℂ) / (k.factorial : ℂ) * iteratedDeriv k g 0 by
        rw [iteratedDeriv_eq_circleIntegral_zero hg hr0 k]; field_simp [hfac, two_pi_I_ne_zero']]
    field_simp [Complex.I_ne_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const,
    integral_complex_ofReal, integral_Ioi_pow_mul_exp_neg_sq]; push_cast; field_simp [hfac]

private theorem holomorphicJet_fin_succ {d : ℕ} {f : (Fin (d + 1) → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (α : Fin (d + 1) → ℕ) :
    let g : ℂ → ℂ := fun w ↦ holomorphicJet (α ∘ Fin.succ) (fun y ↦ f (Fin.cons w y)) 0
    Differentiable ℂ g ∧ iteratedDeriv (α 0) g 0 = holomorphicJet α f 0 := by
  have hcomm (k : Fin d) (w : ℂ) : ∀ (m : ℕ) (H : (Fin (d + 1) → ℂ) → ℂ), Differentiable ℂ H →
      ∀ y : Fin d → ℂ, (TauCeti.partialDeriv k.succ)^[m] H (Fin.cons w y) =
        (TauCeti.partialDeriv k)^[m] (fun u ↦ H (Fin.cons w u)) y := fun m ↦ by
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ihm =>
      intro H hH y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hHm := TauCeti.differentiable_iterate_partialDeriv hH k.succ m
      have hslice : Differentiable ℂ fun u : Fin d → ℂ ↦
          (TauCeti.partialDeriv k.succ)^[m] H (Fin.cons w u) :=
        hHm.comp (differentiable_pi.mpr fun i ↦ Fin.cases (differentiable_const w)
          (fun j ↦ differentiable_apply j) i)
      rw [show (TauCeti.partialDeriv k)^[m] (fun u ↦ H (Fin.cons w u)) =
          fun u ↦ (TauCeti.partialDeriv k.succ)^[m] H (Fin.cons w u) from
          funext fun u ↦ (ihm H hH u).symm,
        TauCeti.partialDeriv_eq_deriv_update (hHm _) k.succ,
        TauCeti.partialDeriv_eq_deriv_update (hslice y) k, Fin.cons_succ]
      exact congrArg (deriv · (y k)) (funext fun s ↦ congrArg _ (funext fun i ↦
        Fin.cases (by simp [(Fin.succ_ne_zero k).symm])
          (fun j ↦ by by_cases hj : j = k <;> [subst hj; skip] <;> simp [*]) i))
  have hstep : ∀ (l : List (Fin d)) (F : (Fin (d + 1) → ℂ) → ℂ), Differentiable ℂ F →
      Differentiable ℂ ((l.map Fin.succ).foldr (fun j H ↦ (TauCeti.partialDeriv j)^[α j] H) F) ∧
      ∀ (w : ℂ) (y : Fin d → ℂ),
        (l.map Fin.succ).foldr (fun j H ↦ (TauCeti.partialDeriv j)^[α j] H) F (Fin.cons w y) =
        l.foldr (fun j H ↦ (TauCeti.partialDeriv j)^[α j.succ] H) (fun u ↦ F (Fin.cons w u)) y := by
    intro l; induction l with
    | nil => intro F hF; exact ⟨hF, fun _ _ ↦ rfl⟩
    | cons k l ih =>
      intro F hF; obtain ⟨hdiff, heq⟩ := ih F hF
      refine ⟨TauCeti.differentiable_iterate_partialDeriv hdiff k.succ (α k.succ), fun w y ↦ ?_⟩
      simp only [List.map_cons, List.foldr_cons]
      rw [hcomm k w (α k.succ) _ hdiff y, show (fun u ↦ (l.map Fin.succ).foldr
        (fun j H ↦ (TauCeti.partialDeriv j)^[α j] H) F (Fin.cons w u)) =
        l.foldr (fun j H ↦ (TauCeti.partialDeriv j)^[α j.succ] H) (fun u ↦ F (Fin.cons w u)) from
        funext (heq w)]
  obtain ⟨hF_diff, hF_eq⟩ := hstep (List.finRange d) f hf
  let F := ((List.finRange d).map Fin.succ).foldr (fun j H ↦ (TauCeti.partialDeriv j)^[α j] H) f
  have hg_eq : (fun w : ℂ ↦ holomorphicJet (α ∘ Fin.succ) (fun y ↦ f (Fin.cons w y)) 0) =
      fun w ↦ F (Fin.cons w 0) := funext fun w ↦ (hF_eq w 0).symm
  refine ⟨hg_eq ▸ hF_diff.comp (differentiable_pi.mpr fun i ↦
    Fin.cases differentiable_id (fun _ ↦ differentiable_const 0) i), ?_⟩
  have hit : ∀ (m : ℕ) (H : (Fin (d + 1) → ℂ) → ℂ), Differentiable ℂ H →
      ∀ w : ℂ, iteratedDeriv m (fun t ↦ H (Fin.cons t 0)) w =
        (TauCeti.partialDeriv 0)^[m] H (Fin.cons w 0) := fun m ↦ by
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ihm =>
      intro H hH w
      rw [iteratedDeriv_succ, Function.iterate_succ_apply',
        show (iteratedDeriv m fun t ↦ H (Fin.cons t 0)) =
          fun t ↦ (TauCeti.partialDeriv 0)^[m] H (Fin.cons t 0) from funext (ihm H hH),
        TauCeti.partialDeriv_eq_deriv_update
          (TauCeti.differentiable_iterate_partialDeriv hH 0 m _) 0, Fin.cons_zero]
      exact congrArg (deriv · w) (funext fun s ↦ congrArg _ (funext fun i ↦
        Fin.cases (by simp) (fun j ↦ by simp) i))
  rw [hg_eq, hit (α 0) F hF_diff 0,
    show (Fin.cons (0 : ℂ) (0 : Fin d → ℂ) : Fin (d + 1) → ℂ) = 0 from
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i,
    holomorphicJet, List.finRange_succ, List.foldr_cons]

private theorem integrable_conj_monomial_mul_of_norm_sq {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (hL2 : Integrable (fun z : Fin d → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure d))
    (α : Fin d → ℕ) :
    Integrable (fun z : Fin d → ℂ ↦ star (complexMonomial α z) * f z) (bargmannFockMeasure d) :=
  (((integrable_complexMonomial_norm_sq α).add hL2).div_const 2).mono'
    ((differentiable_complexMonomial α).continuous.star.mul hf.continuous).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      dsimp only [Pi.add_apply]; rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖complexMonomial α z‖ - ‖f z‖)])

private theorem bessel_of_reproducing {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (hL2 : Integrable (fun z : Fin d → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure d))
    (S : Finset (Fin d → ℕ))
    (hrep : ∀ α ∈ S, bargmannFockInner (complexMonomial α) f =
      (Real.pi ^ d : ℂ) * holomorphicJet α f 0) :
    Real.pi ^ d * ∑ α ∈ S, ‖holomorphicJet α f 0‖ ^ 2 / (multiFactorial α : ℝ) ≤
      bargmannFockNormSq f := by
  let c : (Fin d → ℕ) → ℂ := fun α ↦ holomorphicJet α f 0 / (multiFactorial α : ℂ)
  let p : (Fin d → ℂ) → ℂ := fun z ↦ ∑ α ∈ S, c α * complexMonomial α z
  have hcross_eq (z : Fin d → ℂ) : star (p z) * f z =
      ∑ α ∈ S, star (c α) * (star (complexMonomial α z) * f z) := by
    simp only [p, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [star_mul']; ring
  have hcross_int : Integrable (fun z ↦ star (p z) * f z) (bargmannFockMeasure d) := by
    simp_rw [hcross_eq]
    exact integrable_finsetSum S fun α _ ↦
      (integrable_conj_monomial_mul_of_norm_sq hf hL2 α).const_mul _
  have hp_int : Integrable (fun z ↦ ‖p z‖ ^ 2) (bargmannFockMeasure d) :=
    (Complex.reCLM.integrable_comp (by
      simp_rw [p, norm_sum_monomial_sq_eq]
      exact integrable_finsetSum S fun α _ ↦ integrable_finsetSum S fun β _ ↦
        (integrable_conj_monomial_mul_monomial α β).const_mul _ :
      Integrable (fun z ↦ ((‖p z‖ ^ 2 : ℝ) : ℂ)) (bargmannFockMeasure d))).congr
      (ae_of_all _ fun _ ↦ rfl)
  have hre_int : Integrable (fun z ↦ 2 * (star (p z) * f z).re) (bargmannFockMeasure d) :=
    (Complex.reCLM.integrable_comp hcross_int).const_mul 2
  have hexpand : bargmannFockNormSq (fun z ↦ f z - p z) =
      bargmannFockNormSq f - 2 * (∫ z, star (p z) * f z ∂bargmannFockMeasure d).re +
        bargmannFockNormSq p := by
    unfold bargmannFockNormSq
    simp_rw [show ∀ z : Fin d → ℂ, ‖f z - p z‖ ^ 2 =
        (‖f z‖ ^ 2 - 2 * (star (p z) * f z).re) + ‖p z‖ ^ 2 from fun z ↦ by
      simpa only [Complex.normSq_eq_norm_sq] using (show Complex.normSq (f z - p z) =
        (Complex.normSq (f z) - 2 * (star (p z) * f z).re) + Complex.normSq (p z) by
          simp [Complex.normSq_apply, Complex.mul_re]; ring)]
    rw [integral_add (show Integrable (fun z ↦ ‖f z‖ ^ 2 - 2 * (star (p z) * f z).re)
        (bargmannFockMeasure d) from hL2.sub hre_int) hp_int,
      integral_sub hL2 hre_int, integral_const_mul,
      show ∫ z, (star (p z) * f z).re ∂bargmannFockMeasure d =
        (∫ z, star (p z) * f z ∂bargmannFockMeasure d).re from integral_re hcross_int]
  have hp_norm : bargmannFockNormSq p =
      Real.pi ^ d * ∑ α ∈ S, ‖holomorphicJet α f 0‖ ^ 2 / (multiFactorial α : ℝ) := by
    rw [bargmannFockNormSq_finset_sum_monomial S c]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hmf : (0 : ℝ) < multiFactorial α := Nat.cast_pos.mpr (multiFactorial_pos α)
    simp only [c, norm_div, Complex.norm_natCast, div_pow]; field_simp [hmf.ne']
  have hcross_val : (∫ z, star (p z) * f z ∂bargmannFockMeasure d).re =
      Real.pi ^ d * ∑ α ∈ S, ‖holomorphicJet α f 0‖ ^ 2 / (multiFactorial α : ℝ) := by
    rw [show ∫ z, star (p z) * f z ∂bargmannFockMeasure d =
        ((Real.pi ^ d * ∑ α ∈ S, ‖holomorphicJet α f 0‖ ^ 2 / (multiFactorial α : ℝ) : ℝ) : ℂ) by
      simp_rw [hcross_eq]
      rw [integral_finsetSum S fun α _ ↦
        (integrable_conj_monomial_mul_of_norm_sq hf hL2 α).const_mul _]
      push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [integral_const_mul]; change star (c α) * bargmannFockInner (complexMonomial α) f = _
      rw [hrep α hα]; simp only [c, map_div₀, map_natCast, Complex.star_def]
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_comm (conj _), mul_assoc, Complex.conj_mul']; ring,
      Complex.ofReal_re]
  linarith [bargmannFockNormSq_nonneg (fun z ↦ f z - p z), hexpand, hp_norm, hcross_val]

private theorem jet_sq_le_of_bessel {d : ℕ} {f : (Fin d → ℂ) → ℂ} {α : Fin d → ℕ}
    (hb : Real.pi ^ d * (‖holomorphicJet α f 0‖ ^ 2 / (multiFactorial α : ℝ)) ≤
      bargmannFockNormSq f) :
    ‖holomorphicJet α f 0‖ ^ 2 ≤
      ((multiFactorial α : ℝ) / Real.pi ^ d) * bargmannFockNormSq f := by
  have hmf : (0 : ℝ) < multiFactorial α := Nat.cast_pos.mpr (multiFactorial_pos α)
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos Real.pi_pos d)]
  exact (show ‖holomorphicJet α f 0‖ ^ 2 * Real.pi ^ d = (multiFactorial α : ℝ) *
    (Real.pi ^ d * (‖holomorphicJet α f 0‖ ^ 2 / multiFactorial α)) by
      field_simp [hmf.ne']).trans_le (mul_le_mul_of_nonneg_left hb hmf.le)

/-- **Exact Bargmann–Fock reproducing identity for multi-index Taylor jets**:
`⟪z^α, f⟫ = ∫ conj (z^α) * f(z) e^{-|z|^2} dV(z) = π^d ∂^α f(0)`. -/
theorem bargmannFockInner_complexMonomial_eq_jet {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (hL2 : Integrable (fun z : Fin d → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure d))
    (α : Fin d → ℕ) :
    bargmannFockInner (complexMonomial α) f = (Real.pi ^ d : ℂ) * holomorphicJet α f 0 := by
  induction d with
  | zero =>
    rw [bargmannFockInner, show bargmannFockMeasure 0 = Measure.dirac (0 : Fin 0 → ℂ) from
      Measure.ext fun s _ ↦ by
        rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
        · simp
        · rw [Set.eq_univ_of_forall (s := s) fun y ↦ Subsingleton.elim x y ▸ hx]
          simp [bargmannFockMeasure_univ], integral_dirac]
    simp [complexMonomial, holomorphicJet]
  | succ d ih =>
    have : IsFiniteMeasure bargmannFockMeasure1D := isFiniteMeasure_bargmannFockMeasure1D
    have : IsFiniteMeasure (bargmannFockMeasure d) := isFiniteMeasure_bargmannFockMeasure d
    have : ∀ _ : Fin (d + 1), SigmaFinite bargmannFockMeasure1D := fun _ ↦ inferInstance
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0
    have he : MeasurePreserving e (bargmannFockMeasure (d + 1))
        (bargmannFockMeasure1D.prod (bargmannFockMeasure d)) := by
      rw [bargmannFockMeasure_eq_pi (d + 1), bargmannFockMeasure_eq_pi d]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ bargmannFockMeasure1D) 0
    have hL2_prod : Integrable (fun p : ℂ × (Fin d → ℂ) ↦ ‖f (Fin.cons p.1 p.2)‖ ^ 2)
        (bargmannFockMeasure1D.prod (bargmannFockMeasure d)) :=
      (he.integrable_comp_emb e.measurableEmbedding).mp (by simpa [Function.comp_def, e] using hL2)
    have hint_prod : Integrable (fun p : ℂ × (Fin d → ℂ) ↦
        star (complexMonomial α (Fin.cons p.1 p.2)) * f (Fin.cons p.1 p.2))
        (bargmannFockMeasure1D.prod (bargmannFockMeasure d)) :=
      (he.integrable_comp_emb e.measurableEmbedding).mp
        (by simpa [Function.comp_def, e] using integrable_conj_monomial_mul_of_norm_sq hf hL2 α)
    have hsplit : bargmannFockInner (complexMonomial α) f =
        ∫ w : ℂ, star (w ^ α 0) *
          (∫ y : Fin d → ℂ, star (complexMonomial (α ∘ Fin.succ) y) * f (Fin.cons w y)
            ∂bargmannFockMeasure d) ∂bargmannFockMeasure1D := by
      rw [show bargmannFockInner (complexMonomial α) f =
          ∫ p : ℂ × (Fin d → ℂ),
            star (complexMonomial α (Fin.cons p.1 p.2)) * f (Fin.cons p.1 p.2)
            ∂(bargmannFockMeasure1D.prod (bargmannFockMeasure d)) by
        rw [bargmannFockInner, ← he.integral_comp e.measurableEmbedding
          (fun p : ℂ × (Fin d → ℂ) ↦
            star (complexMonomial α (Fin.cons p.1 p.2)) * f (Fin.cons p.1 p.2))]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [e]), integral_prod _ hint_prod]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        simp only [complexMonomial, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Function.comp_apply, star_mul']; ring)
    let g : ℂ → ℂ := fun w ↦ holomorphicJet (α ∘ Fin.succ) (fun y ↦ f (Fin.cons w y)) 0
    obtain ⟨hg_diff, hg_jet⟩ := holomorphicJet_fin_succ hf α
    have hslice_diff (w : ℂ) : Differentiable ℂ (fun y : Fin d → ℂ ↦ f (Fin.cons w y)) :=
      hf.comp (differentiable_pi.mpr fun i ↦ Fin.cases (differentiable_const w)
        (fun j ↦ differentiable_apply j) i)
    have hae_L2 := hL2_prod.prod_right_ae
    have hg_L2 : Integrable (fun w : ℂ ↦ ‖g w‖ ^ 2) bargmannFockMeasure1D :=
      (hL2_prod.integral_prod_left.const_mul
        ((multiFactorial (α ∘ Fin.succ) : ℝ) / Real.pi ^ d)).mono'
        (hg_diff.continuous.norm.pow 2).aestronglyMeasurable
        (hae_L2.mono fun w hw ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hb := bessel_of_reproducing (hslice_diff w) hw {α ∘ Fin.succ} fun β hβ ↦ by
            rw [Finset.mem_singleton.mp hβ]; exact ih (hslice_diff w) hw _
          rw [Finset.sum_singleton] at hb; exact jet_sq_le_of_bessel hb)
    rw [hsplit, integral_congr_ae (hae_L2.mono fun w hw ↦ by
        change star (w ^ α 0) * bargmannFockInner (complexMonomial (α ∘ Fin.succ))
          (fun y ↦ f (Fin.cons w y)) = (Real.pi ^ d : ℂ) * (star (w ^ α 0) * g w)
        rw [ih (hslice_diff w) hw (α ∘ Fin.succ)]; ring),
      integral_const_mul, bargmannFockInner_pow_1D hg_diff hg_L2 (α 0), hg_jet, pow_succ]; ring

private theorem bargmannFock_translation_norm_sq {d : ℕ} {f : (Fin d → ℂ) → ℂ} (w : Fin d → ℂ) :
    (fun z : Fin d → ℂ ↦
      bargmannFockWeight d z * ‖Complex.exp (-∑ j, z j * star (w j)) * f (z + w)‖ ^ 2) =
    fun z : Fin d → ℂ ↦
      Real.exp (∑ j, ‖w j‖ ^ 2) * (bargmannFockWeight d (z + w) * ‖f (z + w)‖ ^ 2) := by
  ext z; rw [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat, Complex.neg_re, Complex.re_sum, mul_neg, bargmannFockWeight]
  rw [← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]; congr 2
  have hcoord (j : Fin d) :
      ‖z j + w j‖ ^ 2 = ‖z j‖ ^ 2 + 2 * (z j * star (w j)).re + ‖w j‖ ^ 2 := by
    simpa only [Complex.normSq_eq_norm_sq] using (show Complex.normSq (z j + w j) =
      Complex.normSq (z j) + 2 * (z j * star (w j)).re + Complex.normSq (w j) by
        simp [Complex.normSq_apply, Complex.mul_re]; ring)
  simp only [Pi.add_apply, hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private theorem bargmannFock_translate_L2 {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (hL2 : Integrable (fun z : Fin d → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure d)) (w : Fin d → ℂ) :
    let g : (Fin d → ℂ) → ℂ := fun z ↦ Complex.exp (-∑ j, z j * star (w j)) * f (z + w)
    Differentiable ℂ g ∧ Integrable (fun z : Fin d → ℂ ↦ ‖g z‖ ^ 2) (bargmannFockMeasure d) ∧
      bargmannFockNormSq g = Real.exp (∑ j, ‖w j‖ ^ 2) * bargmannFockNormSq f := by
  refine ⟨(Differentiable.cexp (Differentiable.neg (Differentiable.fun_sum fun j _ ↦
      (differentiable_apply j).mul (differentiable_const _)))).mul
      (hf.comp (differentiable_id.add (differentiable_const w))), ?_, ?_⟩
  · rw [integrable_bargmannFockMeasure_iff] at hL2 ⊢; simp only [smul_eq_mul] at hL2 ⊢
    rw [bargmannFock_translation_norm_sq w]; exact (hL2.comp_add_right w).const_mul _
  · simp only [bargmannFockNormSq, integral_bargmannFockMeasure, smul_eq_mul]
    rw [bargmannFock_translation_norm_sq w, integral_const_mul,
      integral_add_right_eq_self (fun z : Fin d → ℂ ↦ bargmannFockWeight d z * ‖f z‖ ^ 2) w]

/-- **Bargmann–Fock reproducing kernel formula**:
`f(w) = π^{-d} ∫ exp (∑ j, w j * conj (z j)) * f(z) e^{-|z|^2} dV(z)`. -/
theorem bargmannFock_reproducing_kernel {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (hL2 : Integrable (fun z : Fin d → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure d))
    (w : Fin d → ℂ) :
    f w = (Real.pi ^ d : ℂ)⁻¹ *
      ∫ z : Fin d → ℂ, Complex.exp (∑ j, w j * star (z j)) * f z ∂bargmannFockMeasure d := by
  obtain ⟨hg_diff, hg_L2, _⟩ := bargmannFock_translate_L2 hf hL2 w
  let g : (Fin d → ℂ) → ℂ := fun z ↦ Complex.exp (-∑ j, z j * star (w j)) * f (z + w)
  have hjet := bargmannFockInner_complexMonomial_eq_jet hg_diff hg_L2 0
  simp only [holomorphicJet_zero, bargmannFockInner, complexMonomial, Pi.zero_apply, pow_zero,
    Finset.prod_const_one, star_one, one_mul, zero_mul, Finset.sum_const_zero, neg_zero,
    Complex.exp_zero, zero_add] at hjet
  rw [integral_bargmannFockMeasure] at hjet ⊢
  rw [show ∫ z : Fin d → ℂ, bargmannFockWeight d z • g z =
      ∫ z : Fin d → ℂ, bargmannFockWeight d z • (Complex.exp (∑ j, w j * star (z j)) * f z) by
    rw [← integral_sub_right_eq_self (fun z ↦ bargmannFockWeight d z • g z) w]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [g, sub_add_cancel, Complex.real_smul, bargmannFockWeight]
    rw [← mul_assoc, ← mul_assoc, Complex.ofReal_exp, Complex.ofReal_exp,
      ← Complex.exp_add, ← Complex.exp_add]; congr 2
    have hns (u : ℂ) : (‖u‖ : ℂ) ^ 2 = u * star u := by rw [Complex.star_def, Complex.mul_conj']
    simp only [Pi.sub_apply, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_pow,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hns (z j - w j), hns (z j), star_sub]; ring] at hjet
  rw [hjet, ← mul_assoc, inv_mul_cancel₀
    (pow_ne_zero d (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')), one_mul]

/-- **Bessel's inequality for Bargmann–Fock multi-index Taylor jets**:
`π^d ∑_{α ∈ S} ‖∂^α f(0)‖² / α! ≤ ‖f‖²`. -/
theorem sum_holomorphicJet_norm_sq_le_bargmannFockNormSq {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (hL2 : Integrable (fun z : Fin d → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure d))
    (S : Finset (Fin d → ℕ)) :
    Real.pi ^ d * ∑ α ∈ S, ‖holomorphicJet α f 0‖ ^ 2 / (multiFactorial α : ℝ) ≤
      bargmannFockNormSq f :=
  bessel_of_reproducing hf hL2 S fun α _ ↦ bargmannFockInner_complexMonomial_eq_jet hf hL2 α

/-- **Reproducing-kernel squared bound for multi-index partial derivatives at the origin**:
`‖∂^α f(0)‖² ≤ (α! / π^d) ‖f‖²`. -/
theorem norm_holomorphicJet_zero_sq_le_bargmannFockNormSq {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (hL2 : Integrable (fun z : Fin d → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure d)) (α : Fin d → ℕ) :
    ‖holomorphicJet α f 0‖ ^ 2 ≤
      ((multiFactorial α : ℝ) / Real.pi ^ d) * bargmannFockNormSq f :=
  jet_sq_le_of_bessel (by
    simpa only [Finset.sum_singleton] using
      sum_holomorphicJet_norm_sq_le_bargmannFockNormSq hf hL2 {α})

/-- **Reproducing-kernel norm bound for multi-index partial derivatives at the origin**:
`‖∂^α f(0)‖ ≤ √(α! / π^d) * √(‖f‖²)`. -/
theorem norm_holomorphicJet_zero_le_bargmannFockNorm {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (hL2 : Integrable (fun z : Fin d → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure d)) (α : Fin d → ℕ) :
    ‖holomorphicJet α f 0‖ ≤
      Real.sqrt ((multiFactorial α : ℝ) / Real.pi ^ d) * Real.sqrt (bargmannFockNormSq f) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (norm_holomorphicJet_zero_sq_le_bargmannFockNormSq hf hL2 α))

/-- **Pointwise Bargmann–Fock reproducing-kernel bound**:
`‖f(w)‖² ≤ π^{-d} exp (∑ j, ‖w j‖²) ‖f‖²`. -/
theorem norm_apply_sq_le_bargmannFockNormSq {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (hL2 : Integrable (fun z : Fin d → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure d)) (w : Fin d → ℂ) :
    ‖f w‖ ^ 2 ≤ (Real.exp (∑ j, ‖w j‖ ^ 2) / Real.pi ^ d) * bargmannFockNormSq f := by
  obtain ⟨hg_diff, hg_L2, hgnorm⟩ := bargmannFock_translate_L2 hf hL2 w
  have h0 := norm_holomorphicJet_zero_sq_le_bargmannFockNormSq hg_diff hg_L2 0
  simp only [holomorphicJet_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero,
    Complex.exp_zero, one_mul, zero_add, show multiFactorial (0 : Fin d → ℕ) = 1 by
      simp [multiFactorial], Nat.cast_one] at h0
  rw [hgnorm] at h0; simpa only [div_mul_eq_mul_div, one_mul, mul_div_assoc] using h0

/-! ### 5. Explicit Robbins–Stirling / Gamma Bounds and Polydisc Jet Comparison -/

/-- Zero-safe Stirling leading factor: `1` for `n = 0`, and `√(2 π n) (n / e)^n` for `n ≥ 1`. -/
@[expose] noncomputable def stirlingFactor (n : ℕ) : ℝ :=
  if n = 0 then 1 else Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1) ^ n

/-- Zero-safe Robbins remainder exponent: `0` for `n = 0`, and `1 / (12 n)` for `n ≥ 1`. -/
@[expose] noncomputable def robbinsRem (n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 / (12 * (n : ℝ))

private theorem stirlingFactor_pos (n : ℕ) : 0 < stirlingFactor n := by
  unfold stirlingFactor; split_ifs with hn
  · exact one_pos
  · have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); positivity

/-- **Robbins' (1955) explicit upper Stirling bound**: for every `n ≥ 1`,
`n! ≤ √(2 π n) (n / e)^n exp (1 / (12 n))`. -/
theorem factorial_le_stirling_robbins {n : ℕ} (hn : n ≠ 0) :
    (n.factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have htele : ∀ N : ℕ,
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 1 + N)) ≤
        1 / (12 * ((m + 1 : ℕ) : ℝ)) - 1 / (12 * ((m + 1 + N : ℕ) : ℝ)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le (m + 1 + N)
      have hfrac : 1 / (12 * ((m + 1 + N : ℕ) : ℝ) * (((m + 1 + N : ℕ) : ℝ) + 1)) =
          1 / (12 * ((m + 1 + N : ℕ) : ℝ)) - 1 / (12 * (((m + 1 + N : ℕ) : ℝ) + 1)) := by
        field_simp [show ((m + 1 + N : ℕ) : ℝ) ≠ 0 by positivity,
          show ((m + 1 + N : ℕ) : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [show m + 1 + (N + 1) = m + 1 + N + 1 by omega]; push_cast at ih hstep hfrac ⊢; linarith
  have hshift : Tendsto (fun N : ℕ ↦ m + 1 + N) atTop atTop :=
    (tendsto_add_atTop_nat (m + 1)).congr fun N ↦ add_comm N (m + 1)
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      1 / (12 * ((m + 1 : ℕ) : ℝ)) - 1 / (12 * ((m + 1 + N : ℕ) : ℝ)))
      atTop (𝓝 (1 / (12 * ((m + 1 : ℕ) : ℝ)))) := by
    have hsub := (tendsto_const_nhds (x := 1 / (12 * ((m + 1 : ℕ) : ℝ)))).sub
      ((tendsto_one_div_atTop_nhds_zero_nat.comp hshift).div_const (12 : ℝ))
    rw [zero_div, sub_zero] at hsub; exact hsub.congr fun N ↦ by simp only [Function.comp_def]; ring
  have hlog_le := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := Real.log (Stirling.stirlingSeq (m + 1)))).sub
      ((Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
        (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hshift))) hlim_rhs (Eventually.of_forall htele)
  have hseq_pos := Stirling.stirlingSeq'_pos m
  have hseq_le := (div_le_iff₀' (Real.sqrt_pos.mpr Real.pi_pos)).mp (by
    rwa [← Real.log_le_iff_le_exp (div_pos hseq_pos (Real.sqrt_pos.mpr Real.pi_pos)),
      Real.log_div hseq_pos.ne' (Real.sqrt_pos.mpr Real.pi_pos).ne'] :
    Stirling.stirlingSeq (m + 1) / Real.sqrt Real.pi ≤ Real.exp (1 / (12 * ((m + 1 : ℕ) : ℝ))))
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hseq_le
  rw [Nat.succ_eq_add_one]; refine hseq_le.trans_eq ?_
  rw [show 2 * Real.pi * ((m + 1 : ℕ) : ℝ) = Real.pi * (2 * ((m + 1 : ℕ) : ℝ)) by ring,
    Real.sqrt_mul Real.pi_pos.le]; ring

/-- **Two-sided Gamma–Stirling sandwich for all `n : ℕ`**:
`stirlingFactor n ≤ Γ(n + 1) ≤ stirlingFactor n * exp (robbinsRem n)`. -/
theorem gamma_nat_add_one_stirling_bounds (n : ℕ) :
    stirlingFactor n ≤ Real.Gamma ((n : ℝ) + 1) ∧
      Real.Gamma ((n : ℝ) + 1) ≤ stirlingFactor n * Real.exp (robbinsRem n) := by
  rw [Real.Gamma_nat_eq_factorial]
  by_cases hn : n = 0
  · subst hn; simp [stirlingFactor, robbinsRem]
  · simp only [stirlingFactor, robbinsRem, hn, ↓reduceIte]
    exact ⟨Stirling.le_factorial_stirling n, factorial_le_stirling_robbins hn⟩

private theorem multiFactorial_le_stirling {d : ℕ} (α : Fin d → ℕ) :
    (multiFactorial α : ℝ) ≤
      (∏ j : Fin d, stirlingFactor (α j)) * Real.exp (∑ j : Fin d, robbinsRem (α j)) := by
  rw [multiFactorial_eq_gamma, Real.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀
    (fun j _ ↦ (Real.Gamma_pos_of_pos (show (0 : ℝ) < (α j : ℝ) + 1 by positivity)).le)
    fun j _ ↦ (gamma_nat_add_one_stirling_bounds (α j)).2

/-- **Two-sided Stirling/Gamma sandwich for Bargmann–Fock monomial squared norms**. -/
theorem bargmannFockNormSq_complexMonomial_stirling {d : ℕ} (α : Fin d → ℕ) :
    Real.pi ^ d * (∏ j : Fin d, stirlingFactor (α j)) ≤
        bargmannFockNormSq (complexMonomial α) ∧
      bargmannFockNormSq (complexMonomial α) ≤
        Real.pi ^ d * (∏ j : Fin d, stirlingFactor (α j)) *
          Real.exp (∑ j : Fin d, robbinsRem (α j)) :=
  ⟨by rw [bargmannFockNormSq_complexMonomial_eq_gamma]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun j _ ↦ (stirlingFactor_pos _).le)
          fun j _ ↦ (gamma_nat_add_one_stirling_bounds (α j)).1) (pow_nonneg Real.pi_pos.le d),
   by rw [bargmannFockNormSq_complexMonomial, mul_assoc]
      exact mul_le_mul_of_nonneg_left (multiFactorial_le_stirling α) (pow_nonneg Real.pi_pos.le d)⟩

/-- **Asymptotic Stirling equivalence for diagonal Bargmann–Fock monomial norms**. -/
theorem bargmannFockNormSq_diagMonomial_isEquivalent_stirling (d : ℕ) :
    (fun k : ℕ ↦ bargmannFockNormSq (complexMonomial (fun _ : Fin d ↦ k))) ~[atTop]
      fun k : ℕ ↦ Real.pi ^ d * (Real.sqrt (2 * k * Real.pi) * (k / Real.exp 1) ^ k) ^ d := by
  rw [show (fun k : ℕ ↦ bargmannFockNormSq (complexMonomial (fun _ : Fin d ↦ k))) =
      fun k : ℕ ↦ Real.pi ^ d * (k.factorial : ℝ) ^ d from funext fun k ↦ by
        rw [bargmannFockNormSq_complexMonomial, multiFactorial, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]; push_cast; rfl]
  exact Asymptotics.IsEquivalent.mul Asymptotics.IsEquivalent.refl
    (Stirling.factorial_isEquivalent_stirling.pow d)

/-- **Polydisc Cauchy–Stirling jet bound for local holomorphic functions**. -/
theorem norm_holomorphicJet_polydisc_stirling {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {c : Fin d → ℂ} {R : Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M) (hR : ∀ j : Fin d, 0 < R j)
    (hc : ContinuousOn f (Set.univ.pi fun j ↦ Metric.closedBall (c j) (R j)))
    (hd : ∀ z ∈ Set.univ.pi (fun j ↦ Metric.closedBall (c j) (R j)), ∀ j,
      z j ∈ Metric.ball (c j) (R j) →
        DifferentiableAt ℂ (fun x ↦ f (Function.update z j x)) (z j))
    (hf : ∀ z ∈ Set.univ.pi (fun j ↦ Metric.sphere (c j) (R j)), ‖f z‖ ≤ M) (α : Fin d → ℕ) :
    ‖holomorphicJet α f c‖ ≤
      M * (∏ j : Fin d, stirlingFactor (α j) / R j ^ α j) *
        Real.exp (∑ j : Fin d, robbinsRem (α j)) := by
  have hden_pos : 0 < ∏ j : Fin d, R j ^ α j := Finset.prod_pos fun j _ ↦ pow_pos (hR j) _
  refine (norm_holomorphicJet_le_polydisc hR hc hd hf α).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (multiFactorial_le_stirling α) hM)
      hden_pos.le).trans_eq ?_)
  rw [Finset.prod_div_distrib]; ring

/-- **Master Bargmann–Fock Taylor-jet norm and polydisc Stirling comparison theorem**:
combines the origin reproducing-kernel Stirling bound with the polydisc Cauchy–Stirling estimate
at an arbitrary center `c` and positive polyradius `R`. -/
theorem bargmannFock_taylorJet_norm_stirling {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (hL2 : Integrable (fun z : Fin d → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure d))
    (c : Fin d → ℂ) {R : Fin d → ℝ} (hR : ∀ j : Fin d, 0 < R j) (α : Fin d → ℕ) :
    ‖holomorphicJet α f 0‖ ≤
        (∏ j : Fin d, Real.sqrt (stirlingFactor (α j))) *
          Real.exp ((∑ j : Fin d, robbinsRem (α j)) / 2) / Real.sqrt (Real.pi ^ d) *
          Real.sqrt (bargmannFockNormSq f) ∧
      ‖holomorphicJet α f c‖ ≤
        (∏ j : Fin d, (stirlingFactor (α j) / R j ^ α j) *
            Real.exp ((‖c j‖ + R j) ^ 2 / 2 + robbinsRem (α j))) /
          Real.sqrt (Real.pi ^ d) * Real.sqrt (bargmannFockNormSq f) := by
  constructor
  · have hnn : 0 ≤ ∏ j : Fin d, stirlingFactor (α j) :=
      Finset.prod_nonneg fun _ _ ↦ (stirlingFactor_pos _).le
    have hexp : Real.sqrt (Real.exp (∑ j : Fin d, robbinsRem (α j))) =
        Real.exp ((∑ j : Fin d, robbinsRem (α j)) / 2) := by
      rw [show Real.exp (∑ j : Fin d, robbinsRem (α j)) =
          Real.exp ((∑ j : Fin d, robbinsRem (α j)) / 2) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring, Real.sqrt_sq (Real.exp_pos _).le]
    refine (norm_holomorphicJet_zero_le_bargmannFockNorm hf hL2 α).trans
      (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (multiFactorial_le_stirling α) (pow_nonneg Real.pi_pos.le d))).trans_eq (by
          rw [Real.sqrt_div (mul_nonneg hnn (Real.exp_pos _).le), Real.sqrt_mul hnn, hexp,
            Real.sqrt_prod Finset.univ fun _ _ ↦ (stirlingFactor_pos _).le])) (Real.sqrt_nonneg _))
  · let M : ℝ := Real.exp ((∑ j : Fin d, (‖c j‖ + R j) ^ 2) / 2) /
      Real.sqrt (Real.pi ^ d) * Real.sqrt (bargmannFockNormSq f)
    have hM_nn : 0 ≤ M := by positivity
    have hbd : ∀ ζ ∈ Set.univ.pi (fun j ↦ Metric.sphere (c j) (R j)), ‖f ζ‖ ≤ M := fun ζ hζ ↦ by
      have hsum_le : ∑ j : Fin d, ‖ζ j‖ ^ 2 ≤ ∑ j : Fin d, (‖c j‖ + R j) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (by
          have hd : ‖ζ j - c j‖ = R j := by simpa [dist_eq_norm] using hζ j trivial
          calc ‖ζ j‖ = ‖(ζ j - c j) + c j‖ := by congr 1; ring
            _ ≤ ‖ζ j - c j‖ + ‖c j‖ := norm_add_le _ _
            _ = ‖c j‖ + R j := by rw [hd, add_comm]) 2
      have hsq : ‖f ζ‖ ^ 2 ≤ M ^ 2 := (norm_apply_sq_le_bargmannFockNormSq hf hL2 ζ).trans
        ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hsum_le)
          (pow_nonneg Real.pi_pos.le d)) (bargmannFockNormSq_nonneg f)).trans_eq (by
          simp only [M, mul_pow, div_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
            Real.sq_sqrt (pow_nonneg Real.pi_pos.le d),
            Real.sq_sqrt (bargmannFockNormSq_nonneg f)]; ring_nf))
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hM_nn))
    refine (norm_holomorphicJet_polydisc_stirling hM_nn hR hf.continuous.continuousOn
      (fun z _ j _ ↦ differentiableAt_update_slice hf z j) hbd α).trans_eq ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.sum_div,
      Real.exp_add]; dsimp only [M]; ring

/-- **Optimal-radius polydisc specialization at the origin** (`R j = √(α j)`). -/
theorem bargmannFock_taylorJet_norm_stirling_opt_radius {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (hL2 : Integrable (fun z : Fin d → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure d))
    {α : Fin d → ℕ} (hα : ∀ j : Fin d, 0 < α j) :
    ‖holomorphicJet α f 0‖ ≤
      (∏ j : Fin d, Real.sqrt (Real.sqrt (2 * Real.pi * α j)) *
          Real.sqrt (stirlingFactor (α j)) * Real.exp (robbinsRem (α j))) /
        Real.sqrt (Real.pi ^ d) * Real.sqrt (bargmannFockNormSq f) := by
  refine (bargmannFock_taylorJet_norm_stirling hf hL2 0
    (fun j ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hα j))) α).2.trans_eq ?_
  congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hpos : (0 : ℝ) < α j := Nat.cast_pos.mpr (hα j)
  simp only [Pi.zero_apply, norm_zero, zero_add, Real.sq_sqrt hpos.le, Real.exp_add,
    stirlingFactor, (hα j).ne', ↓reduceIte]
  rw [← mul_assoc]; congr 1
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 * Real.pi * α j) *
      ((α j : ℝ) / Real.exp 1) ^ α j / Real.sqrt (α j) ^ α j * Real.exp ((α j : ℝ) / 2)),
    ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Real.sqrt (2 * Real.pi * α j)) *
      Real.sqrt (Real.sqrt (2 * Real.pi * α j) * ((α j : ℝ) / Real.exp 1) ^ α j))]
  congr 1
  rw [mul_pow, div_pow, mul_pow, show (Real.sqrt (α j) ^ α j) ^ 2 = (α j : ℝ) ^ α j by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hpos.le],
    ← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_pow, ← Real.exp_nat_mul, mul_one, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  field_simp [pow_ne_zero (α j) hpos.ne', (Real.exp_pos (α j : ℝ)).ne']

/-! ### 6. Concrete Ground Evaluations and Drop-One Sharpness Counterexamples -/

/-- Closed ground evaluation in dimension `1`: `‖z₀²‖² = 2 π`. -/
theorem bargmannFockNormSq_monomial_dimOne_two :
    bargmannFockNormSq (complexMonomial (![2] : Fin 1 → ℕ)) = 2 * Real.pi := by
  rw [bargmannFockNormSq_complexMonomial, multiFactorial]
  norm_num [Fin.prod_univ_one, Nat.factorial]; ring

/-- Closed ground evaluation in dimension `2`: `‖z₀ z₁²‖² = 2 π²`. -/
theorem bargmannFockNormSq_monomial_dimTwo_one_two :
    bargmannFockNormSq (complexMonomial (![1, 2] : Fin 2 → ℕ)) = 2 * Real.pi ^ 2 := by
  rw [bargmannFockNormSq_complexMonomial, multiFactorial]
  norm_num [Fin.prod_univ_two, Nat.factorial]; ring

/-- Closed ground evaluation of monomial orthogonality in dimension `2`: `⟪z₀, z₁⟫ = 0`. -/
theorem bargmannFockInner_monomial_dimTwo_ortho :
    bargmannFockInner (complexMonomial (![1, 0] : Fin 2 → ℕ))
      (complexMonomial (![0, 1] : Fin 2 → ℕ)) = 0 := by
  rw [bargmannFockInner_complexMonomial]; simp [show (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] by decide]

/-- Closed ground attainment of the reproducing-kernel jet bound in dimension `1` for `z₀²`. -/
theorem bargmannFock_jet_attainment_dimOne_two :
    ‖holomorphicJet (![2] : Fin 1 → ℕ) (complexMonomial (![2] : Fin 1 → ℕ)) 0‖ ^ 2 =
      ((multiFactorial (![2] : Fin 1 → ℕ) : ℝ) / Real.pi ^ 1) *
        bargmannFockNormSq (complexMonomial (![2] : Fin 1 → ℕ)) ∧
      ‖holomorphicJet (![2] : Fin 1 → ℕ) (complexMonomial (![2] : Fin 1 → ℕ)) 0‖ = 2 := by
  have hj := holomorphicJet_complexMonomial_zero (![2] : Fin 1 → ℕ) (![2] : Fin 1 → ℕ)
  simp only [↓reduceIte, multiFactorial, Fin.prod_univ_one, Matrix.cons_val_zero,
    Nat.factorial] at hj ⊢
  rw [hj, bargmannFockNormSq_monomial_dimOne_two]
  exact ⟨by field_simp [Real.pi_pos.ne']; norm_num, by norm_num⟩

/-- Closed numerical evaluation of the two-sided Robbins–Stirling sandwich at `n = 3`. -/
theorem robbins_stirling_bounds_three :
    Real.sqrt (6 * Real.pi) * (3 / Real.exp 1) ^ 3 ≤ 6 ∧
      (6 : ℝ) ≤ Real.sqrt (6 * Real.pi) * (3 / Real.exp 1) ^ 3 * Real.exp (1 / 36) := by
  have hb := gamma_nat_add_one_stirling_bounds 3; rw [Real.Gamma_nat_eq_factorial] at hb
  simp only [stirlingFactor, robbinsRem, OfNat.ofNat_ne_zero, ↓reduceIte] at hb
  rw [show (2 : ℝ) * Real.pi * (3 : ℕ) = 6 * Real.pi by push_cast; ring,
    show (12 : ℝ) * (3 : ℕ) = 36 by norm_num,
    show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at hb; simpa using hb

/-- **Drop-one sharpness (holomorphy is necessary)**: `f(z) = exp (-‖z₀‖²)` is `L²`-integrable
against `bargmannFockMeasure 1`, yet violates `‖f(0)‖² ≤ π⁻¹ ‖f‖²` (`1 > 1/3`). -/
theorem exists_nonholomorphic_violates_bargmannFock_jet_bound :
    ∃ f : (Fin 1 → ℂ) → ℂ,
      Integrable (fun z : Fin 1 → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure 1) ∧
      ((multiFactorial (0 : Fin 1 → ℕ) : ℝ) / Real.pi ^ 1) * bargmannFockNormSq f <
        ‖holomorphicJet (0 : Fin 1 → ℕ) f 0‖ ^ 2 := by
  let f : (Fin 1 → ℂ) → ℂ := fun z ↦ (Real.exp (-‖z 0‖ ^ 2) : ℂ)
  have h1d : ∫ w : ℂ, Real.exp (-3 * ‖w‖ ^ 2) = Real.pi / 3 := by
    have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 0) (b := 3)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [Real.rpow_zero, one_mul, Real.rpow_two, zero_add] at h
    rw [show (2 : ℝ) / 2 = 1 by norm_num, show (-(2 : ℝ) / 2) = -1 by norm_num,
      Real.Gamma_one, Real.rpow_neg_one] at h; rw [h]; ring
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ; have he := volume_preserving_funUnique (Fin 1) ℂ
  have hrew : (fun z : Fin 1 → ℂ ↦ bargmannFockWeight 1 z * ‖f z‖ ^ 2) =
      fun z ↦ Real.exp (-3 * ‖e z‖ ^ 2) := funext fun z ↦ by
    simp only [bargmannFockWeight, Fin.sum_univ_one, f, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, Nat.cast_ofNat,
      ← Real.exp_add, e, MeasurableEquiv.funUnique_apply]
    rw [show (default : Fin 1) = 0 from Subsingleton.elim _ _]; congr 1; ring
  refine ⟨f, by
    rw [integrable_bargmannFockMeasure_iff]; simp only [smul_eq_mul]; rw [hrew]
    exact (he.integrable_comp_emb e.measurableEmbedding).mpr
      (Integrable.of_integral_ne_zero (by rw [h1d]; positivity)), ?_⟩
  have hnorm : bargmannFockNormSq f = Real.pi / 3 := by
    rw [bargmannFockNormSq, integral_bargmannFockMeasure]; simp only [smul_eq_mul]; rw [hrew]
    exact (he.integral_comp' (g := fun w : ℂ ↦ Real.exp (-3 * ‖w‖ ^ 2))).trans h1d
  rw [holomorphicJet_zero, hnorm, show multiFactorial (0 : Fin 1 → ℕ) = 1 by simp [multiFactorial]]
  simp only [f, Pi.zero_apply, norm_zero, sq, mul_zero, neg_zero, Real.exp_zero,
    Complex.ofReal_one, norm_one, one_mul, pow_one, Nat.cast_one]
  rw [show (1 : ℝ) / Real.pi * (Real.pi / 3) = 1 / 3 by field_simp [Real.pi_pos.ne']]; norm_num

/-- **Drop-one sharpness (`L²` integrability is necessary)**: `f(z) = exp (z₀²)` is entire, fails
`L²` integrability against `bargmannFockMeasure 1`, and violates the totalized jet bound. -/
theorem exists_entire_not_integrable_violates_bargmannFock_bound :
    ∃ f : (Fin 1 → ℂ) → ℂ, Differentiable ℂ f ∧
      ¬ Integrable (fun z : Fin 1 → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure 1) ∧
      ((multiFactorial (0 : Fin 1 → ℕ) : ℝ) / Real.pi ^ 1) * bargmannFockNormSq f <
        ‖holomorphicJet (0 : Fin 1 → ℕ) f 0‖ ^ 2 := by
  let f : (Fin 1 → ℂ) → ℂ := fun z ↦ Complex.exp (z 0 ^ 2)
  have hnot_int : ¬ Integrable (fun z : Fin 1 → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure 1) := by
    intro hint; rw [integrable_bargmannFockMeasure_iff] at hint; simp only [smul_eq_mul] at hint
    have h1d : Integrable (fun w : ℂ ↦ Real.exp (-‖w‖ ^ 2) * ‖Complex.exp (w ^ 2)‖ ^ 2) volume := by
      have hcomp := ((volume_preserving_funUnique (Fin 1) ℂ).symm.integrable_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurableEmbedding).mpr hint
      convert hcomp using 1; ext w; simp [bargmannFockWeight, f]
    let B : Set (ℝ × ℝ) := Set.Ici (2 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1
    have hB : MeasurableSet B := measurableSet_Ici.prod measurableSet_Icc
    have hS_vol : volume (Complex.equivRealProdCLM ⁻¹' B) = ⊤ := by
      rw [show Complex.equivRealProdCLM ⁻¹' B = Complex.measurableEquivRealProd ⁻¹' B from rfl,
        Complex.volume_preserving_equiv_real_prod.measure_preimage hB.nullMeasurableSet,
        Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ici, Real.volume_Icc]; norm_num
    have h1_int : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) (Complex.equivRealProdCLM ⁻¹' B) volume :=
      h1d.integrableOn.mono' aestronglyMeasurable_const (ae_restrict_of_forall_mem
        (hB.preimage Complex.equivRealProdCLM.continuous.measurable) fun w ⟨hx, hy⟩ ↦ by
          simp only [Complex.equivRealProdCLM_apply, Set.mem_Ici, Set.mem_Icc] at hx hy
          rw [Real.norm_of_nonneg zero_le_one, Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat,
            ← Real.exp_add, Real.one_le_exp_iff]
          nlinarith [show ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
            show (w ^ 2).re = w.re ^ 2 - w.im ^ 2 by rw [sq, Complex.mul_re]; ring, hy.1, hy.2])
    have hfin : IsFiniteMeasure (volume.restrict (Complex.equivRealProdCLM ⁻¹' B)) := by
      simpa [IntegrableOn] using integrable_const_iff.mp h1_int
    exact hfin.measure_univ_lt_top.ne (by simpa using hS_vol)
  refine ⟨f, by unfold f; fun_prop, hnot_int, ?_⟩
  rw [bargmannFockNormSq, integral_undef hnot_int, mul_zero, holomorphicJet_zero]; simp [f]

/-- **Sharpness of the Bargmann–Fock reproducing-kernel jet constant**: no constant `< √(α!/π^d)`
bounds `‖∂^α f(0)‖ / √(‖f‖²)` over all entire `f ∈ L²(bargmannFockMeasure d)`. -/
theorem not_exists_smaller_bargmannFock_jet_const {d : ℕ} (α : Fin d → ℕ) {C : ℝ}
    (hC : C < Real.sqrt ((multiFactorial α : ℝ) / Real.pi ^ d)) :
    ∃ f : (Fin d → ℂ) → ℂ, Differentiable ℂ f ∧
      Integrable (fun z : Fin d → ℂ ↦ ‖f z‖ ^ 2) (bargmannFockMeasure d) ∧
      C * Real.sqrt (bargmannFockNormSq f) < ‖holomorphicJet α f 0‖ := by
  refine ⟨complexMonomial α, differentiable_complexMonomial α,
    integrable_complexMonomial_norm_sq α, ?_⟩
  rw [holomorphicJet_complexMonomial_zero, ite_eq_left rfl, Complex.norm_natCast,
    bargmannFockNormSq_complexMonomial]
  have hmf : (0 : ℝ) < multiFactorial α := Nat.cast_pos.mpr (multiFactorial_pos α)
  have hpi : (0 : ℝ) < Real.pi ^ d := pow_pos Real.pi_pos d
  refine (mul_lt_mul_of_pos_right hC (Real.sqrt_pos.mpr (mul_pos hpi hmf))).trans_eq ?_
  rw [← Real.sqrt_mul (by positivity),
    show ((multiFactorial α : ℝ) / Real.pi ^ d) * (Real.pi ^ d * (multiFactorial α : ℝ)) =
      (multiFactorial α : ℝ) ^ 2 by field_simp [hpi.ne'], Real.sqrt_sq hmf.le]

/-- **Sharpness of the polydisc Cauchy jet constant**: no constant `< α! / ∏ j, R j ^ α j`
bounds `‖∂^α f(c)‖` over all entire functions with `‖f‖ ≤ 1` on `T(c, R)`. -/
theorem not_exists_smaller_polydisc_jet_const {d : ℕ} (c : Fin d → ℂ) {R : Fin d → ℝ}
    (hR : ∀ j : Fin d, 0 < R j) (α : Fin d → ℕ) {C : ℝ}
    (hC : C < (multiFactorial α : ℝ) / ∏ j : Fin d, R j ^ α j) :
    ∃ f : (Fin d → ℂ) → ℂ, Differentiable ℂ f ∧
      (∀ z ∈ Set.univ.pi (fun j ↦ Metric.sphere (c j) (R j)), ‖f z‖ ≤ 1) ∧
      C < ‖holomorphicJet α f c‖ := by
  let f : (Fin d → ℂ) → ℂ := fun z ↦ ∏ j : Fin d, ((z j - c j) / (R j : ℂ)) ^ α j
  refine ⟨f, by unfold f; fun_prop, fun z hz ↦ ?_, ?_⟩
  · simp only [f, norm_prod, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (hR _).le]
    have h1 (j : Fin d) : (‖z j - c j‖ / R j) ^ α j = 1 := by
      rw [show ‖z j - c j‖ = R j by simpa [dist_eq_norm] using hz j trivial,
        div_self (hR j).ne', one_pow]
    simp [h1]
  · have hfold := congr_fun (holomorphicJet_fold_prod (List.finRange d) (List.nodup_finRange d) α
      (fun j w ↦ ((w - c j) / (R j : ℂ)) ^ α j) (fun _ ↦ by fun_prop)) c
    change holomorphicJet α f c = _ at hfold
    have hit (j : Fin d) :
        iteratedDeriv (α j) (fun w : ℂ ↦ ((w - c j) / (R j : ℂ)) ^ α j) (c j) =
          ((α j).factorial : ℂ) / (R j : ℂ) ^ α j := by
      rw [show (fun w : ℂ ↦ ((w - c j) / (R j : ℂ)) ^ α j) =
          fun w ↦ ((R j : ℂ) ^ α j)⁻¹ * (w - c j) ^ α j from
        funext fun w ↦ by rw [div_pow, div_eq_inv_mul], iteratedDeriv_const_mul_field]
      have hcomp := congr_fun (iteratedDeriv_comp_sub_const (α j) (fun w : ℂ ↦ w ^ α j) (c j)) (c j)
      simp only [sub_self, iteratedDeriv_fun_pow_zero, ↓reduceIte] at hcomp
      rw [hcomp, inv_mul_eq_div]
    rw [hfold]
    simp only [List.mem_finRange, ↓reduceIte, hit, norm_prod, norm_div, Complex.norm_natCast,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg (hR _).le, Finset.prod_div_distrib]
    simpa [multiFactorial] using hC

/-- **Sharpness of Robbins' upper exponential factor**: for every `n ≥ 1`, `stirlingFactor n < n!`
strictly, so `exp (1 / (12 n))` cannot be replaced by `1`. -/
theorem stirlingFactor_lt_factorial {n : ℕ} (hn : n ≠ 0) :
    stirlingFactor n < (n.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hlt : Real.sqrt Real.pi < Stirling.stirlingSeq (m + 1) :=
    (Stirling.sqrt_pi_le_stirlingSeq (Nat.succ_ne_zero (m + 1))).trans_lt
      ((Real.log_lt_log_iff (Stirling.stirlingSeq'_pos (m + 1)) (Stirling.stirlingSeq'_pos m)).mp
        (sub_pos.mp ((by positivity : (0 : ℝ) < (1 : ℝ) / (2 * ↑(0 + 1 : ℕ) + 1) *
          ((1 / (2 * ↑(m + 1 : ℕ) + 1)) ^ 2) ^ (0 + 1 : ℕ)).trans_le
          (le_hasSum (Stirling.log_stirlingSeq_sdiff_hasSum m) 0 fun _ _ ↦ by positivity))))
  rw [Stirling.stirlingSeq, lt_div_iff₀ (by positivity)] at hlt
  simp only [stirlingFactor, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one]
  refine (Eq.trans_lt ?_ hlt)
  rw [show 2 * Real.pi * ((m + 1 : ℕ) : ℝ) = Real.pi * (2 * ((m + 1 : ℕ) : ℝ)) by ring,
    Real.sqrt_mul Real.pi_pos.le]; ring

end PaperLib.BargmannFockJet

end
