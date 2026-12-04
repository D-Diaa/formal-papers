/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import TauCeti.NumberTheory.ArithmeticFunction.TwistedDivisorSum
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.NumberTheory.LSeries.Twist

/-!
# Rankin–Selberg Strip Unfolding and Twisted Eisenstein Convolution

This file develops the analytic core of the Rankin–Selberg unfolding method on the vertical cusp
strip `(0, 1] × (0, ∞) ⊂ ℍ` together with Kato's twisted Eisenstein Dirichlet-series convolution
and `(c, d)`-stabilization linearity for Beilinson–Kato zeta elements.

## Mathematical overview

1. **Horizontal Fourier mode orthogonality**: The additive characters
   `rankinFourierMode n x = exp(2πi n x)` satisfy unit norm, `1`-periodicity, complex conjugation
   symmetry, and exact `L²([0, 1])` orthogonality, extracting diagonal exponential sums
   `∑ ā_n b_n exp(-4π n y)` from paired finite Fourier expansions on `ℍ`.
2. **Vertical Gamma–Mellin mode evaluation and cuspidality sharpness**: For every positive mode
   `n ≥ 1` and `Re(s) > 0`, the Mellin integral of `exp(-4π n y)` over `(0, ∞)` evaluates to
   `(4π)^{-s} Γ(s) n^{-s}`. By contrast, the constant-term mode `n = 0` fails `IntegrableOn` on
   `(0, ∞)` for every `s ∈ ℂ` whenever `a 0 ≠ 0` and `b 0 ≠ 0`.
3. **Strip Rankin–Selberg unfolding**: Combining horizontal orthogonality with vertical Gamma
   integration yields both the finite-support strip unfolding identity and, via dominated Bochner
   summation on `(0, ∞)`, the infinite Dirichlet-series identity
   `∫_{y > 0} K_{a,b}(y) y^{s-1} dy = (4π)^{-s} Γ(s) L(ā · b, s)`.
4. **Twisted Eisenstein convolution, `(c, d)`-stabilization, and Petersson strip Fubini**:
   Specializing to character twists and `DirichletCharacter.twistedDivisorSum` yields the
   Shimura–Kato–Scholl `L`-series factorizations, pulls Kato's `(c, d)`-stabilization factor
   `(c² - c^{k+2-2r} ψ₁(c))(d² - d^{2r'} ψ₂(d))` out linearly, and bridges directly to
   `UpperHalfPlane.peterssonInner` over the fundamental strip of `Γ_∞`.

## Main declarations and source correspondence

* `rankinFourierMode`, `rankinFourierModePartial`, `stripHorizontalIntegral`
  (`\label{def:ru-fourier-mode}`).
* `rankinFourierMode_norm`, `rankinFourierMode_conj`, `rankinFourierMode_periodic`
  (`\label{lem:ru-fourier-mode-basic}`).
* `rankinFourierMode_integral_unit`, `rankinFourierMode_orthogonality`
  (`\label{thm:ru-horizontal-orthogonality}`).
* `stripHorizontalIntegral_fourierPartial`, `stripHorizontalIntegral_fourierPartial_cuspidal`
  (`\label{prop:ru-horizontal-coeff-extraction}`).
* `rankinMellinMode`, `rankinMellinMode_eq_integral` (`\label{def:ru-mellin-mode}`).
* `rankinMellinMode_mellinConvergent`, `rankinMellinMode_integrableOn`,
  `rankinMellinMode_integral_eq`, `rankinMellinMode_eq` (`\label{thm:ru-vertical-gamma-mellin}`).
* `rankinMellinMode_not_integrableOn_zero`, `rankinUnfold_sharp_const_mode`,
  `rankinUnfold_sharp_cuspidality` (`\label{thm:ru-cuspidality-sharpness}`).
* `rankinUnfoldKernel`, `rankinUnfoldStrip` (`\label{def:ru-unfold-kernel}`).
* `rankinUnfold_strip_partial` (`\label{thm:ru-strip-unfold-finite}`).
* `rankinUnfold_summable_iff_lseriesSummable`, `rankinUnfold_summed_modes`,
  `rankinUnfold_dirichlet` (`\label{thm:ru-rankin-mellin-unfold}`).
* `rankinUnfold_witness_single_mode_one`, `rankinUnfold_witness_single_mode_two`,
  `rankinUnfold_witness_single_mode_three` (`\label{cor:ru-single-mode-witnesses}`).
* `rankinEisensteinConvStabilizer` (`\label{def:ru-stabilizer-prefactor}`).
* `rankinEisensteinConv_character_unfold`, `rankinEisensteinConv_twistedDivisorSum_lseries`,
  `rankinEisensteinConv_hecke_twistedDivisorSum`,
  `rankinEisensteinConv_multiplicative_twistedDivisorSum`
  (`\label{thm:ru-eisenstein-convolution}`).
* `rankinEisensteinConv_stabilizer_unfold`, `rankinUnfold_peterssonInner_strip_Icc`,
  `rankinUnfold_peterssonInner_stabilizer`, `rankinUnfold_peterssonInner_strip_partial`
  (`\label{thm:ru-cd-stabilization-petersson}`).

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function τ(n) and similar
  arithmetical functions. II*, Proc. Cambridge Philos. Soc. **35** (1939), 357–372.
* A. Selberg, *Bemerkungen über eine Dirichletsche Reihe, die mit der Theorie der Modulformen
  nahe verbunden ist*, Arch. Math. Naturvid. **43** (1940), 47–50.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of
  the Mathematical Society of Japan **11**, Princeton University Press (1971).
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290, §5.2–5.3.
* A. J. Scholl, *An introduction to Kato's Euler systems*, in *Galois Representations in
  Arithmetic Algebraic Geometry*, LMS Lecture Note Series **254** (1998), 379–460, §4.3.
-/

public section

open Complex MeasureTheory Set UpperHalfPlane
open scoped Real LSeries.notation NNReal ENNReal

namespace PaperLib.ModularForm.BeilinsonZeta

/-! ### 1. Horizontal Strip Fourier Mode Orthogonality -/

/-- The `n`-th horizontal additive Fourier character `x ↦ exp(2πi n x)` on `ℝ`
(`\label{def:ru-fourier-mode}`). -/
@[expose] noncomputable def rankinFourierMode (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))

/-- Explicit unfolding formula for `rankinFourierMode` (`\label{def:ru-fourier-mode}`). -/
theorem rankinFourierMode_def (n : ℤ) (x : ℝ) :
    rankinFourierMode n x = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) :=
  rfl

@[simp]
theorem rankinFourierMode_zero_left (x : ℝ) : rankinFourierMode 0 x = 1 := by
  simp [rankinFourierMode]

@[simp]
theorem rankinFourierMode_zero_right (n : ℤ) : rankinFourierMode n 0 = 1 := by
  simp [rankinFourierMode]

/-- Finite `q`-expansion partial sum `∑_{n ∈ S} a_n exp(2πi n (x + i y))` in strip coordinates
`(x, y)` (`\label{def:ru-fourier-mode}`). -/
@[expose] noncomputable def rankinFourierModePartial (S : Finset ℕ) (a : ℕ → ℂ) (x y : ℝ) : ℂ :=
  ∑ n ∈ S, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)))

/-- Explicit unfolding formula for `rankinFourierModePartial` (`\label{def:ru-fourier-mode}`). -/
theorem rankinFourierModePartial_def (S : Finset ℕ) (a : ℕ → ℂ) (x y : ℝ) :
    rankinFourierModePartial S a x y =
      ∑ n ∈ S,
        a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))) :=
  rfl

@[simp]
theorem rankinFourierModePartial_empty (a : ℕ → ℂ) (x y : ℝ) :
    rankinFourierModePartial ∅ a x y = 0 := by
  simp [rankinFourierModePartial]

/-- Single-mode evaluation of `rankinFourierModePartial` (`\label{def:ru-fourier-mode}`). -/
theorem rankinFourierModePartial_singleton (n : ℕ) (a : ℕ → ℂ) (x y : ℝ) :
    rankinFourierModePartial {n} a x y =
      a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))) := by
  simp [rankinFourierModePartial]

/-- Horizontal Hermitian pairing over `[0, 1]` at fixed height `y`
(`\label{def:ru-fourier-mode}`). -/
@[expose] noncomputable def stripHorizontalIntegral (F G : ℝ → ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, starRingEnd ℂ (F x y) * G x y

/-- Explicit unfolding formula for `stripHorizontalIntegral` (`\label{def:ru-fourier-mode}`). -/
theorem stripHorizontalIntegral_def (F G : ℝ → ℝ → ℂ) (y : ℝ) :
    stripHorizontalIntegral F G y = ∫ x in (0 : ℝ)..1, starRingEnd ℂ (F x y) * G x y :=
  rfl

/-- Multiplicativity of horizontal Fourier modes in the mode index
(`\label{lem:ru-fourier-mode-basic}`). -/
theorem rankinFourierMode_add_mode (m n : ℤ) (x : ℝ) :
    rankinFourierMode (m + n) x = rankinFourierMode m x * rankinFourierMode n x := by
  simp only [rankinFourierMode, Int.cast_add, ← Complex.exp_add]
  congr 1
  ring

/-- Complex conjugation negates the horizontal Fourier mode index
(`\label{lem:ru-fourier-mode-basic}`). -/
@[simp]
theorem rankinFourierMode_conj (n : ℤ) (x : ℝ) :
    starRingEnd ℂ (rankinFourierMode n x) = rankinFourierMode (-n) x := by
  simp only [rankinFourierMode, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, map_intCast, Int.cast_neg]
  congr 1
  ring

/-- Every horizontal Fourier mode has unit norm (`\label{lem:ru-fourier-mode-basic}`). -/
@[simp]
theorem rankinFourierMode_norm (n : ℤ) (x : ℝ) : ‖rankinFourierMode n x‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) =
      ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [rankinFourierMode, h]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Unit translation invariance of `rankinFourierMode` (`\label{lem:ru-fourier-mode-basic}`). -/
@[simp]
theorem rankinFourierMode_add_one (n : ℤ) (x : ℝ) :
    rankinFourierMode n (x + 1) = rankinFourierMode n x := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((x + 1 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (x : ℂ) + (n : ℂ)) := by
    push_cast
    ring
  rw [rankinFourierMode, rankinFourierMode, h, Complex.exp_two_pi_mul_I_mul_add_intCast]
  congr 1
  ring

/-- `1`-periodicity of `rankinFourierMode n` (`\label{lem:ru-fourier-mode-basic}`). -/
theorem rankinFourierMode_periodic (n : ℤ) : Function.Periodic (rankinFourierMode n) 1 :=
  rankinFourierMode_add_one n

/-- Continuity of `rankinFourierMode n` on `ℝ` (`\label{lem:ru-fourier-mode-basic}`). -/
theorem rankinFourierMode_continuous (n : ℤ) : Continuous (rankinFourierMode n) := by
  unfold rankinFourierMode
  fun_prop

/-- Integral of a single horizontal Fourier mode over `[0, 1]`
(`\label{thm:ru-horizontal-orthogonality}`). -/
theorem rankinFourierMode_integral_unit (n : ℤ) :
    ∫ x in (0 : ℝ)..1, rankinFourierMode n x = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [hn, ↓reduceIte]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hn]
    have hfun : (fun x : ℝ ↦ rankinFourierMode n x) = fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) := by
      ext x
      simp [rankinFourierMode, c]
    rw [hfun, integral_exp_mul_complex hc]
    have hexp1 : Complex.exp c = 1 := by
      rw [show c = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by simp only [c]; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    simp [hexp1]

/-- Exact `L²([0, 1])` orthogonality of horizontal Fourier modes
(`\label{thm:ru-horizontal-orthogonality}`). -/
theorem rankinFourierMode_orthogonality (n m : ℤ) :
    ∫ x in (0 : ℝ)..1, starRingEnd ℂ (rankinFourierMode n x) * rankinFourierMode m x =
      if n = m then 1 else 0 := by
  have hprod : ∀ x : ℝ,
      starRingEnd ℂ (rankinFourierMode n x) * rankinFourierMode m x =
        rankinFourierMode (m - n) x := fun x ↦ by
    rw [rankinFourierMode_conj, ← rankinFourierMode_add_mode]
    congr 1
    omega
  simp_rw [hprod, rankinFourierMode_integral_unit, sub_eq_zero]
  by_cases h : m = n
  · subst h
    simp
  · simp [h, Ne.symm h]

private lemma mode_upper_split (n : ℕ) (x y : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))) =
      rankinFourierMode (n : ℤ) x * (Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℂ) := by
  rw [rankinFourierMode, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  calc
    2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))
      = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) +
          2 * (Real.pi : ℂ) * (n : ℂ) * (y : ℂ) * (Complex.I * Complex.I) := by ring
    _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) +
          (-2 * (Real.pi : ℂ) * (n : ℂ) * (y : ℂ)) := by
        rw [Complex.I_mul_I]
        ring

private lemma mode_pair_continuous (n m : ℤ) (c : ℂ) :
    Continuous (fun x : ℝ ↦ c * (starRingEnd ℂ (rankinFourierMode n x) * rankinFourierMode m x)) :=
  continuous_const.mul
    ((Complex.continuous_conj.comp (rankinFourierMode_continuous n)).mul
      (rankinFourierMode_continuous m))

/-- Horizontal Fourier coefficient extraction on paired finite Fourier sums
(`\label{prop:ru-horizontal-coeff-extraction}`). -/
theorem stripHorizontalIntegral_fourierPartial (S T : Finset ℕ) (a b : ℕ → ℂ) (y : ℝ) :
    stripHorizontalIntegral (rankinFourierModePartial S a) (rankinFourierModePartial T b) y =
      ∑ n ∈ S ∩ T, starRingEnd ℂ (a n) * b n * (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) := by
  classical
  rw [stripHorizontalIntegral]
  have hexpand : ∀ x : ℝ,
      starRingEnd ℂ (rankinFourierModePartial S a x y) * rankinFourierModePartial T b x y =
        ∑ n ∈ S, ∑ m ∈ T,
          (starRingEnd ℂ (a n) * b m *
            (Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℂ) *
            (Real.exp (-2 * Real.pi * (m : ℝ) * y) : ℂ)) *
            (starRingEnd ℂ (rankinFourierMode (n : ℤ) x) * rankinFourierMode (m : ℤ) x) := by
    intro x
    simp only [rankinFourierModePartial, mode_upper_split, map_sum, map_mul, Complex.conj_ofReal]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · trans ∑ n ∈ S, ∑ m ∈ T,
        if n = m then
          starRingEnd ℂ (a n) * b m *
            (Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℂ) *
            (Real.exp (-2 * Real.pi * (m : ℝ) * y) : ℂ)
        else 0
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, rankinFourierMode_orthogonality]
        simp only [Nat.cast_inj, mul_ite, mul_one, mul_zero]
      · intro m _
        exact (mode_pair_continuous _ _ _).intervalIntegrable _ _
    · simp only [Finset.sum_ite_eq, ← Finset.sum_filter]
      have hfilt : S.filter (fun x ↦ x ∈ T) = S ∩ T := by
        ext x
        simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_assoc (starRingEnd ℂ (a n) * b n), ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3
      ring
  · intro n _
    have hcont : ∀ m : ℕ, Continuous (fun x : ℝ ↦
        (starRingEnd ℂ (a n) * b m *
          (Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℂ) *
          (Real.exp (-2 * Real.pi * (m : ℝ) * y) : ℂ)) *
          (starRingEnd ℂ (rankinFourierMode (n : ℤ) x) * rankinFourierMode (m : ℤ) x)) :=
      fun m ↦ mode_pair_continuous _ _ _
    exact (Continuous.intervalIntegrable (by fun_prop) 0 1)

/-- Cuspidal horizontal Fourier coefficient extraction (`a 0 = 0`) drops the `n = 0` mode
(`\label{prop:ru-horizontal-coeff-extraction}`). -/
theorem stripHorizontalIntegral_fourierPartial_cuspidal (S T : Finset ℕ) (a b : ℕ → ℂ)
    (ha0 : a 0 = 0) (y : ℝ) :
    stripHorizontalIntegral (rankinFourierModePartial S a) (rankinFourierModePartial T b) y =
      ∑ n ∈ (S ∩ T).filter (· ≠ 0),
        starRingEnd ℂ (a n) * b n * (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) := by
  classical
  rw [stripHorizontalIntegral_fourierPartial, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp [ha0]
  · simp [hn]

/-! ### 2. Exact Vertical Gamma–Mellin Mode Integral and Cuspidality Sharpness -/

/-- Vertical Mellin transform of the `n`-th Rankin exponential decay mode `y ↦ exp(-4π n y)`
(`\label{def:ru-mellin-mode}`). -/
@[expose] noncomputable def rankinMellinMode (n : ℕ) (s : ℂ) : ℂ :=
  mellin (fun y : ℝ ↦ (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ)) s

/-- Explicit unfolding formula for `rankinMellinMode` (`\label{def:ru-mellin-mode}`). -/
theorem rankinMellinMode_def (n : ℕ) (s : ℂ) :
    rankinMellinMode n s = mellin (fun y : ℝ ↦ (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ)) s :=
  rfl

/-- Integral representation of `rankinMellinMode` on `(0, ∞)` (`\label{def:ru-mellin-mode}`). -/
theorem rankinMellinMode_eq_integral (n : ℕ) (s : ℂ) :
    rankinMellinMode n s =
      ∫ y in Set.Ioi (0 : ℝ), (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1) := by
  rw [rankinMellinMode, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  simp [mul_comm]

private lemma mellinConvergent_exp_neg_mul {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun y : ℝ ↦ (Real.exp (-r * y) : ℂ)) s := by
  have hbase : MellinConvergent (fun y : ℝ ↦ (Real.exp (-y) : ℂ)) s := by
    rw [MellinConvergent]
    refine (Complex.GammaIntegral_convergent hs).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [mul_comm]
  have hcomp := (MellinConvergent.comp_mul_left (f := fun y : ℝ ↦ (Real.exp (-y) : ℂ))
    (s := s) hr).mpr hbase
  refine hcomp.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  dsimp only
  simp only [smul_eq_mul]
  congr 3
  ring

/-- Mellin convergence of `y ↦ exp(-4π n y)` for `0 < n` and `0 < Re(s)`
(`\label{thm:ru-vertical-gamma-mellin}`). -/
theorem rankinMellinMode_mellinConvergent {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun y : ℝ ↦ (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ)) s := by
  have hr : 0 < 4 * Real.pi * (n : ℝ) := by positivity
  refine (mellinConvergent_exp_neg_mul hr hs).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  dsimp only
  congr 3
  ring

/-- Integrability of `(y : ℝ) ↦ exp(-4π n y) * y^{s-1}` on `(0, ∞)` for `0 < n` and `0 < Re(s)`
(`\label{thm:ru-vertical-gamma-mellin}`). -/
theorem rankinMellinMode_integrableOn {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun y : ℝ ↦ (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1))
      (Set.Ioi (0 : ℝ)) := by
  refine (rankinMellinMode_mellinConvergent hn hs).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  simp [mul_comm]

/-- Exact Gamma evaluation of the vertical Rankin–Mellin integral on `(0, ∞)`
(`\label{thm:ru-vertical-gamma-mellin}`). -/
theorem rankinMellinMode_integral_eq {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : 0 < s.re) :
    ∫ y in Set.Ioi (0 : ℝ), (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1) =
      ((4 * Real.pi * (n : ℝ) : ℝ) : ℂ) ^ (-s) * Complex.Gamma s := by
  rw [← rankinMellinMode_eq_integral, rankinMellinMode]
  have ha : 0 < 4 * Real.pi * (n : ℝ) := by positivity
  let g : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  have hfun : (fun y : ℝ ↦ (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ)) =
      fun y : ℝ ↦ g (4 * Real.pi * (n : ℝ) * y) := by
    ext y
    simp only [g]
    congr 2
    ring
  rw [hfun, mellin_comp_mul_left g s ha, smul_eq_mul]
  congr 1
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  simp [g, mul_comm]

/-- Factored Dirichlet-term form `(4π)^{-s} Γ(s) n^{-s}` of `rankinMellinMode n s`
(`\label{thm:ru-vertical-gamma-mellin}`). -/
theorem rankinMellinMode_eq {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : 0 < s.re) :
    rankinMellinMode n s =
      ((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * (n : ℂ) ^ (-s) := by
  rw [rankinMellinMode_eq_integral, rankinMellinMode_integral_eq hn hs]
  have h4pi : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Complex.ofReal_mul (4 * Real.pi) (n : ℝ), Complex.mul_cpow_ofReal_nonneg h4pi hn0,
    Complex.ofReal_natCast]
  ring

/-- Non-integrability of the `n = 0` power kernel `y ↦ y^{s-1}` on `(0, ∞)` for every `s ∈ ℂ`
(`\label{thm:ru-cuspidality-sharpness}`). -/
theorem rankinMellinMode_not_integrableOn_zero (s : ℂ) :
    ¬ IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1)) (Set.Ioi (0 : ℝ)) :=
  not_integrableOn_Ioi_cpow (s - 1)

/-- Non-integrability of the constant-term Rankin mode `ā₀ b₀ y^{s-1}` when `a 0 ≠ 0` and
`b 0 ≠ 0` (`\label{thm:ru-cuspidality-sharpness}`). -/
theorem rankinUnfold_sharp_const_mode {a b : ℕ → ℂ} (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) (s : ℂ) :
    ¬ IntegrableOn (fun y : ℝ ↦ starRingEnd ℂ (a 0) * b 0 * (y : ℂ) ^ (s - 1))
      (Set.Ioi (0 : ℝ)) := by
  intro hint
  have hc : starRingEnd ℂ (a 0) * b 0 ≠ 0 := mul_ne_zero (star_ne_zero.mpr ha) hb
  have h1 : IntegrableOn
      (fun y : ℝ ↦ (starRingEnd ℂ (a 0) * b 0)⁻¹ * (starRingEnd ℂ (a 0) * b 0 * (y : ℂ) ^ (s - 1)))
      (Set.Ioi (0 : ℝ)) := hint.const_mul _
  refine rankinMellinMode_not_integrableOn_zero s (h1.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi)
  dsimp only
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Cuspidality sharpness: when `a 0 ≠ 0` and `b 0 ≠ 0`, the `{0}`-mode strip integrand fails
`IntegrableOn` on `(0, ∞)` for every `s ∈ ℂ` (`\label{thm:ru-cuspidality-sharpness}`). -/
theorem rankinUnfold_sharp_cuspidality {a b : ℕ → ℂ} (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) (s : ℂ) :
    ¬ IntegrableOn
      (fun y : ℝ ↦
        stripHorizontalIntegral (rankinFourierModePartial {0} a)
          (rankinFourierModePartial {0} b) y * (y : ℂ) ^ (s - 1))
      (Set.Ioi (0 : ℝ)) := by
  intro hint
  refine rankinUnfold_sharp_const_mode ha hb s (hint.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi)
  dsimp only
  rw [stripHorizontalIntegral_fourierPartial]
  simp

/-! ### 3. Full Strip Rankin–Selberg Unfolding Identity -/

/-- Infinite diagonal exponential Rankin kernel `∑'_{n=0}^∞ ā_n b_n exp(-4π n y)` on `(0, ∞)`
(`\label{def:ru-unfold-kernel}`). -/
@[expose] noncomputable def rankinUnfoldKernel (a b : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑' n : ℕ, starRingEnd ℂ (a n) * b n * (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ)

/-- Explicit unfolding formula for `rankinUnfoldKernel` (`\label{def:ru-unfold-kernel}`). -/
theorem rankinUnfoldKernel_def (a b : ℕ → ℂ) (y : ℝ) :
    rankinUnfoldKernel a b y =
      ∑' n : ℕ, starRingEnd ℂ (a n) * b n * (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) :=
  rfl

@[simp]
theorem rankinUnfoldKernel_zero_left (b : ℕ → ℂ) (y : ℝ) : rankinUnfoldKernel 0 b y = 0 := by
  simp [rankinUnfoldKernel]

/-- The fundamental vertical strip `{τ ∈ ℍ | 0 < Re(τ) ≤ 1}` of the cusp stabilizer `Γ_∞`
(`\label{def:ru-unfold-kernel}`). -/
@[expose] def rankinUnfoldStrip : Set ℍ :=
  {τ : ℍ | τ.re ∈ Set.Ioc (0 : ℝ) 1}

/-- Explicit unfolding formula for `rankinUnfoldStrip` (`\label{def:ru-unfold-kernel}`). -/
theorem rankinUnfoldStrip_def : rankinUnfoldStrip = {τ : ℍ | τ.re ∈ Set.Ioc (0 : ℝ) 1} :=
  rfl

@[simp]
theorem rankinUnfoldStrip_mem_iff (τ : ℍ) :
    τ ∈ rankinUnfoldStrip ↔ 0 < τ.re ∧ τ.re ≤ 1 :=
  Iff.rfl

/-- Exact finite-support Rankin–Selberg strip unfolding identity under cuspidality `a 0 = 0`
(`\label{thm:ru-strip-unfold-finite}`). -/
theorem rankinUnfold_strip_partial (S T : Finset ℕ) (a b : ℕ → ℂ) (ha0 : a 0 = 0)
    {s : ℂ} (hs : 0 < s.re) :
    ∫ y in Set.Ioi (0 : ℝ),
      stripHorizontalIntegral (rankinFourierModePartial S a)
        (rankinFourierModePartial T b) y * (y : ℂ) ^ (s - 1) =
      ((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        ∑ n ∈ (S ∩ T).filter (· ≠ 0), starRingEnd ℂ (a n) * b n * (n : ℂ) ^ (-s) := by
  classical
  have hfun : ∀ y : ℝ,
      stripHorizontalIntegral (rankinFourierModePartial S a)
        (rankinFourierModePartial T b) y * (y : ℂ) ^ (s - 1) =
        ∑ n ∈ (S ∩ T).filter (· ≠ 0),
          (starRingEnd ℂ (a n) * b n) *
            ((Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1)) := by
    intro y
    rw [stripHorizontalIntegral_fourierPartial_cuspidal S T a b ha0 y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  simp_rw [hfun]
  rw [MeasureTheory.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (Finset.mem_filter.mp hn).2
    rw [integral_const_mul, ← rankinMellinMode_eq_integral, rankinMellinMode_eq hn_pos hs]
    ring
  · intro n hn
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (Finset.mem_filter.mp hn).2
    exact (rankinMellinMode_integrableOn hn_pos hs).const_mul _

/-- Equivalence between absolute Dirichlet-norm summability and `LSeriesSummable` under `a 0 = 0`
(`\label{thm:ru-rankin-mellin-unfold}`). -/
theorem rankinUnfold_summable_iff_lseriesSummable {a b : ℕ → ℂ} (ha0 : a 0 = 0) (s : ℂ) :
    Summable (fun n : ℕ ↦ ‖starRingEnd ℂ (a n) * b n‖ * (n : ℝ) ^ (-s.re)) ↔
      LSeriesSummable (fun n ↦ starRingEnd ℂ (a n) * b n) s := by
  rw [LSeriesSummable,
    ← summable_norm_iff (f := LSeries.term (fun n ↦ starRingEnd ℂ (a n) * b n) s)]
  refine summable_congr fun n ↦ ?_
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst hn
    simp [ha0]
  · simp only [hn, ↓reduceIte]
    rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

private lemma norm_mode_integral_eq {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : 0 < s.re) :
    ∫ y in Set.Ioi (0 : ℝ),
      ‖(Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1)‖ =
      (4 * Real.pi) ^ (-s.re) * Real.Gamma s.re * (n : ℝ) ^ (-s.re) := by
  have hr : 0 < 4 * Real.pi * (n : ℝ) := by positivity
  have hcongr : EqOn
      (fun y : ℝ ↦ ‖(Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1)‖)
      (fun y : ℝ ↦ y ^ (s.re - 1) * Real.exp (-(4 * Real.pi * (n : ℝ) * y)))
      (Set.Ioi (0 : ℝ)) := by
    intro y hy
    dsimp only
    rw [mem_Ioi] at hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hy, sub_re, one_re, mul_comm]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr]
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [one_div, mul_inv, Real.mul_rpow (inv_nonneg.mpr h4pi.le) (inv_nonneg.mpr hn0.le),
    Real.inv_rpow h4pi.le, Real.inv_rpow hn0.le, ← Real.rpow_neg h4pi.le, ← Real.rpow_neg hn0.le]
  ring

/-- Summed vertical Mellin mode identity for `LSeries (fun n ↦ ā_n * b_n) s` under summability
(`\label{thm:ru-rankin-mellin-unfold}`). -/
theorem rankinUnfold_summed_modes {a b : ℕ → ℂ} (ha0 : a 0 = 0) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable (fun n : ℕ ↦ ‖starRingEnd ℂ (a n) * b n‖ * (n : ℝ) ^ (-s.re))) :
    ∑' n : ℕ,
      (∫ y in Set.Ioi (0 : ℝ),
        starRingEnd ℂ (a n) * b n *
          (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1)) =
      ((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        LSeries (fun n ↦ starRingEnd ℂ (a n) * b n) s := by
  have hls : LSeriesSummable (fun n ↦ starRingEnd ℂ (a n) * b n) s :=
    (rankinUnfold_summable_iff_lseriesSummable ha0 s).mp hsum
  have hterm : ∀ n : ℕ,
      (((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s) *
          LSeries.term (fun k ↦ starRingEnd ℂ (a k) * b k) s n =
      (∫ y in Set.Ioi (0 : ℝ),
        starRingEnd ℂ (a n) * b n *
          (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1)) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [ha0]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hmul : (fun y : ℝ ↦ starRingEnd ℂ (a n) * b n *
          (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1)) =
          fun y : ℝ ↦ (starRingEnd ℂ (a n) * b n) *
            ((Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1)) := by
        ext y
        ring
      rw [hmul, integral_const_mul, ← rankinMellinMode_eq_integral,
        rankinMellinMode_eq hn_pos hs, LSeries.term_of_ne_zero hn,
        Complex.cpow_neg (n : ℂ) s, div_eq_mul_inv]
      ring
  exact ((hls.LSeriesHasSum.mul_left _).congr_fun fun n ↦ (hterm n).symm).tsum_eq

/-- Full infinite Dirichlet-series Rankin–Selberg unfolding identity via dominated Bochner
interchange (`\label{thm:ru-rankin-mellin-unfold}`). -/
theorem rankinUnfold_dirichlet {a b : ℕ → ℂ} (ha0 : a 0 = 0) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable (fun n : ℕ ↦ ‖starRingEnd ℂ (a n) * b n‖ * (n : ℝ) ^ (-s.re))) :
    ∫ y in Set.Ioi (0 : ℝ), rankinUnfoldKernel a b y * (y : ℂ) ^ (s - 1) =
      ((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        LSeries (fun n ↦ starRingEnd ℂ (a n) * b n) s := by
  let F : ℕ → ℝ → ℂ := fun n y ↦
    starRingEnd ℂ (a n) * b n * (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1)
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [show F 0 = 0 by ext y; simp [F, ha0]]
      exact integrable_zero _ _ _
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      rw [show F n = fun y : ℝ ↦ (starRingEnd ℂ (a n) * b n) *
          ((Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1)) by
        ext y; simp only [F]; ring]
      exact (rankinMellinMode_integrableOn hn_pos hs).const_mul _
  have hF_sum : Summable (fun n : ℕ ↦ ∫ y in Set.Ioi (0 : ℝ), ‖F n y‖) := by
    have heq : (fun n : ℕ ↦ ∫ y in Set.Ioi (0 : ℝ), ‖F n y‖) =
        fun n : ℕ ↦ ((4 * Real.pi) ^ (-s.re) * Real.Gamma s.re) *
          (‖starRingEnd ℂ (a n) * b n‖ * (n : ℝ) ^ (-s.re)) := by
      ext n
      by_cases hn : n = 0
      · subst hn
        simp [F, ha0]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        have hnorm : ∀ y : ℝ, ‖F n y‖ =
            ‖starRingEnd ℂ (a n) * b n‖ *
              ‖(Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1)‖ :=
          fun y ↦ by simp only [F, mul_assoc, norm_mul]
        simp_rw [hnorm]
        rw [integral_const_mul, norm_mode_integral_eq hn_pos hs]
        ring
    rw [heq]
    exact hsum.mul_left _
  have hpoint : ∀ y : ℝ, rankinUnfoldKernel a b y * (y : ℂ) ^ (s - 1) = ∑' n : ℕ, F n y :=
    fun y ↦ by simp only [rankinUnfoldKernel, F, ← tsum_mul_right]
  simp_rw [hpoint]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact rankinUnfold_summed_modes ha0 hs hsum

/-- Single-mode cusp form witness `q = exp(2πi τ)` (`n = 1`) at `s = 1`, evaluating to `(4π)⁻¹`
(`\label{cor:ru-single-mode-witnesses}`). -/
theorem rankinUnfold_witness_single_mode_one :
    ∫ y in Set.Ioi (0 : ℝ),
      stripHorizontalIntegral
        (rankinFourierModePartial {1} (fun n ↦ if n = 1 then 1 else 0))
        (rankinFourierModePartial {1} (fun n ↦ if n = 1 then 1 else 0)) y *
        (y : ℂ) ^ ((1 : ℂ) - 1) =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ := by
  rw [rankinUnfold_strip_partial {1} {1} _ _ (by simp) (by norm_num : 0 < (1 : ℂ).re)]
  simp [Complex.Gamma_one, Complex.cpow_neg_one]

/-- Single-mode cusp form witness `q = exp(2πi τ)` (`n = 1`) at `s = 2`, evaluating to
`((4π)²)⁻¹` (`\label{cor:ru-single-mode-witnesses}`). -/
theorem rankinUnfold_witness_single_mode_two :
    ∫ y in Set.Ioi (0 : ℝ),
      stripHorizontalIntegral
        (rankinFourierModePartial {1} (fun n ↦ if n = 1 then 1 else 0))
        (rankinFourierModePartial {1} (fun n ↦ if n = 1 then 1 else 0)) y *
        (y : ℂ) ^ ((2 : ℂ) - 1) =
      (((4 * Real.pi : ℝ) : ℂ) ^ (2 : ℕ))⁻¹ := by
  rw [rankinUnfold_strip_partial {1} {1} _ _ (by simp) (by norm_num : 0 < (2 : ℂ).re)]
  have hG2 : Complex.Gamma 2 = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero,
      Complex.Gamma_one, mul_one]
  have hsum : (∑ n ∈ ({1} ∩ {1} : Finset ℕ).filter (· ≠ 0),
      starRingEnd ℂ (if n = 1 then (1 : ℂ) else 0) *
        (if n = 1 then (1 : ℂ) else 0) * (n : ℂ) ^ (-2 : ℂ)) = 1 := by simp
  rw [hsum, hG2, mul_one, mul_one,
    show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]

/-- Single-mode cusp form witness `q = exp(2πi τ)` (`n = 1`) at `s = 3`, evaluating to
`2 * ((4π)³)⁻¹` (`\label{cor:ru-single-mode-witnesses}`). -/
theorem rankinUnfold_witness_single_mode_three :
    ∫ y in Set.Ioi (0 : ℝ),
      stripHorizontalIntegral
        (rankinFourierModePartial {1} (fun n ↦ if n = 1 then 1 else 0))
        (rankinFourierModePartial {1} (fun n ↦ if n = 1 then 1 else 0)) y *
        (y : ℂ) ^ ((3 : ℂ) - 1) =
      2 * (((4 * Real.pi : ℝ) : ℂ) ^ (3 : ℕ))⁻¹ := by
  rw [rankinUnfold_strip_partial {1} {1} _ _ (by simp) (by norm_num : 0 < (3 : ℂ).re)]
  have hG3 : Complex.Gamma 3 = 2 := by
    rw [show (3 : ℂ) = 2 + 1 by norm_num, Complex.Gamma_add_one 2 two_ne_zero,
      show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero,
      Complex.Gamma_one]
    norm_num
  have hsum : (∑ n ∈ ({1} ∩ {1} : Finset ℕ).filter (· ≠ 0),
      starRingEnd ℂ (if n = 1 then (1 : ℂ) else 0) *
        (if n = 1 then (1 : ℂ) else 0) * (n : ℂ) ^ (-3 : ℂ)) = 1 := by simp
  rw [hsum, hG3, mul_one,
    show (-3 : ℂ) = -((3 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast, mul_comm]

/-! ### 4. Kato–Beilinson Twisted Eisenstein Convolution, `(c, d)`-Stabilization, and Petersson -/

/-- Kato's `(c, d)`-stabilization prefactor
`(c² - c^{k+2-2r} ψ₁(c)) * (d² - d^{2r'} ψ₂(d))` attached to auxiliary integers `(c, d)` and
Dirichlet characters `(ψ₁, ψ₂)` (`\label{def:ru-stabilizer-prefactor}`). -/
@[expose] noncomputable def rankinEisensteinConvStabilizer {u v : ℕ} (k r r' : ℤ)
    (ψ₁ : DirichletCharacter ℂ u) (ψ₂ : DirichletCharacter ℂ v) (c d : ℕ) : ℂ :=
  ((c : ℂ) ^ (2 : ℕ) - (c : ℂ) ^ (k + 2 - 2 * r) * ψ₁ c) *
    ((d : ℂ) ^ (2 : ℕ) - (d : ℂ) ^ (2 * r') * ψ₂ d)

/-- Explicit unfolding formula for `rankinEisensteinConvStabilizer`
(`\label{def:ru-stabilizer-prefactor}`). -/
theorem rankinEisensteinConvStabilizer_def {u v : ℕ} (k r r' : ℤ)
    (ψ₁ : DirichletCharacter ℂ u) (ψ₂ : DirichletCharacter ℂ v) (c d : ℕ) :
    rankinEisensteinConvStabilizer k r r' ψ₁ ψ₂ c d =
      ((c : ℂ) ^ (2 : ℕ) - (c : ℂ) ^ (k + 2 - 2 * r) * ψ₁ c) *
        ((d : ℂ) ^ (2 : ℕ) - (d : ℂ) ^ (2 * r') * ψ₂ d) :=
  rfl

@[simp]
theorem rankinEisensteinConvStabilizer_one_left {u v : ℕ} (k r r' : ℤ)
    (ψ₁ : DirichletCharacter ℂ u) (ψ₂ : DirichletCharacter ℂ v) (d : ℕ) :
    rankinEisensteinConvStabilizer k r r' ψ₁ ψ₂ 1 d = 0 := by
  simp [rankinEisensteinConvStabilizer]

@[simp]
theorem rankinEisensteinConvStabilizer_one_right {u v : ℕ} (k r r' : ℤ)
    (ψ₁ : DirichletCharacter ℂ u) (ψ₂ : DirichletCharacter ℂ v) (c : ℕ) :
    rankinEisensteinConvStabilizer k r r' ψ₁ ψ₂ c 1 = 0 := by
  simp [rankinEisensteinConvStabilizer]

/-- Unfolding a cuspidal sequence `a` against a Dirichlet character `χ` yields the twisted
`L`-series `L(χ · ā, s)` (`\label{thm:ru-eisenstein-convolution}`). -/
theorem rankinEisensteinConv_character_unfold {N : ℕ} (χ : DirichletCharacter ℂ N)
    {a : ℕ → ℂ} (ha0 : a 0 = 0) {s : ℂ} (hs : 0 < s.re)
    (ha_sum : LSeriesSummable (fun n ↦ starRingEnd ℂ (a n)) s) :
    ∫ y in Set.Ioi (0 : ℝ), rankinUnfoldKernel a ↗χ y * (y : ℂ) ^ (s - 1) =
      ((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        LSeries (↗χ * fun n ↦ starRingEnd ℂ (a n)) s := by
  have hmul_sum : LSeriesSummable (fun n ↦ starRingEnd ℂ (a n) * χ n) s := by
    refine (LSeriesSummable_congr s fun {n} _ ↦ ?_).mp (χ.LSeriesSummable_mul ha_sum)
    simp [Pi.mul_apply, mul_comm]
  have hnorm_sum := (rankinUnfold_summable_iff_lseriesSummable ha0 s).mpr hmul_sum
  rw [rankinUnfold_dirichlet ha0 hs hnorm_sum]
  congr 1
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  simp [Pi.mul_apply, mul_comm]

private lemma lseries_mul_natCast_pow_eq (f : ℕ → ℂ) (e : ℕ) (s : ℂ) :
    LSeries (fun n ↦ f n * (n : ℂ) ^ e) s = LSeries f (s - (e : ℂ)) := by
  have h := TauCeti.LSeries.LSeries_mul_natCast_cpow_neg (f := f) (z := -(e : ℂ)) (s := s)
  rw [sub_eq_add_neg, ← h]
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  rw [neg_neg, Complex.cpow_natCast]

private lemma lseriesSummable_mul_natCast_pow_iff (f : ℕ → ℂ) (e : ℕ) (s : ℂ) :
    LSeriesSummable (fun n ↦ f n * (n : ℂ) ^ e) s ↔ LSeriesSummable f (s - (e : ℂ)) := by
  simp only [LSeriesSummable]
  refine summable_congr fun n ↦ ?_
  have h := TauCeti.LSeries.term_mul_natCast_cpow_neg (f := f) (z := -(e : ℂ)) (s := s) n
  rw [sub_eq_add_neg, ← h]
  by_cases hn : n = 0
  · subst hn
    simp
  · simp [LSeries.term_of_ne_zero hn, Complex.cpow_natCast]

/-- Exact `L`-series factorization of `DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂` into
`L(ψ₁, s) * L(ψ₂, s - e)` for `1 + e < Re(s)` (`\label{thm:ru-eisenstein-convolution}`). -/
theorem rankinEisensteinConv_twistedDivisorSum_lseries {u v : ℕ} (e : ℕ)
    (ψ₁ : DirichletCharacter ℂ u) (ψ₂ : DirichletCharacter ℂ v) {s : ℂ}
    (hs : 1 + (e : ℝ) < s.re) :
    LSeries ↗(DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂) s =
      LSeries ↗ψ₁ s * LSeries ↗ψ₂ (s - (e : ℂ)) := by
  have hs1 : 1 < s.re := by
    have : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
    linarith
  have hs2 : 1 < (s - (e : ℂ)).re := by
    simp only [sub_re, natCast_re]
    linarith
  have hsum1 : LSeriesSummable ↗(toArithmeticFunction ↗ψ₁) s := by
    refine (LSeriesSummable_congr s fun {n} hn ↦ ?_).mp (ψ₁.LSeriesSummable_of_one_lt_re hs1)
    exact ψ₁.apply_eq_toArithmeticFunction_apply hn
  let g2 : ArithmeticFunction ℂ :=
    (toArithmeticFunction ↗ψ₂).pmul (ArithmeticFunction.pow e : ArithmeticFunction ℂ)
  have hg2_apply : ∀ {n : ℕ}, n ≠ 0 → g2 n = ψ₂ n * (n : ℂ) ^ e := by
    intro n hn
    simp [g2, ArithmeticFunction.pmul_apply, ArithmeticFunction.pow_apply, hn,
      ← ψ₂.apply_eq_toArithmeticFunction_apply hn]
  have hsum2 : LSeriesSummable ↗g2 s := by
    refine (LSeriesSummable_congr s fun {n} hn ↦ (hg2_apply hn).symm).mp ?_
    exact (lseriesSummable_mul_natCast_pow_iff ↗ψ₂ e s).mpr
      (ψ₂.LSeriesSummable_of_one_lt_re hs2)
  have hdef : DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ =
      toArithmeticFunction ↗ψ₁ * g2 := by
    ext n
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [DirichletCharacter.twistedDivisorSum_apply, ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal' (fun x y ↦ toArithmeticFunction ↗ψ₁ x * g2 y)]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hd_pos
      rw [← ψ₁.apply_eq_toArithmeticFunction_apply hq_pos.ne', hg2_apply hd_pos.ne', mul_assoc]
  rw [hdef, ArithmeticFunction.LSeries_mul' hsum1 hsum2]
  have hl1 : LSeries ↗(toArithmeticFunction ↗ψ₁) s = LSeries ↗ψ₁ s :=
    LSeries_congr (fun {n} hn ↦ (ψ₁.apply_eq_toArithmeticFunction_apply hn).symm) s
  have hl2 : LSeries ↗g2 s = LSeries ↗ψ₂ (s - (e : ℂ)) := by
    rw [LSeries_congr (fun {n} hn ↦ hg2_apply hn) s]
    exact lseries_mul_natCast_pow_eq ↗ψ₂ e s
  rw [hl1, hl2]

private noncomputable def sqPush (h : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k ≠ 0 ∧ (Nat.sqrt k) ^ 2 = k then h (Nat.sqrt k) else 0

private lemma sqPush_sq {d : ℕ} (hd : d ≠ 0) (h : ℕ → ℂ) : sqPush h (d ^ 2) = h d := by
  have hsqrt : Nat.sqrt (d ^ 2) = d := by simp [sq]
  simp [sqPush, hd, hsqrt]

private lemma lseries_term_sqPush (h : ℕ → ℂ) (s : ℂ) (d : ℕ) :
    LSeries.term (sqPush h) s (d ^ 2) = LSeries.term h (2 * s) d := by
  by_cases hd : d = 0
  · subst hd
    simp
  · have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
    rw [LSeries.term_of_ne_zero hd2, LSeries.term_of_ne_zero hd, sqPush_sq hd]
    congr 1
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hcast : ((d ^ 2 : ℕ) : ℂ) = ((d : ℝ) : ℂ) * ((d : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.mul_cpow_ofReal_nonneg hd_nn hd_nn, Complex.ofReal_natCast,
      ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hd), ← two_mul]

private lemma sq_injective : Function.Injective (fun d : ℕ ↦ d ^ 2) := by
  intro a b hab
  dsimp only at hab
  have ha : Nat.sqrt (a ^ 2) = a := by simp [sq]
  have hb : Nat.sqrt (b ^ 2) = b := by simp [sq]
  rw [← ha, ← hb, hab]

private lemma lseriesSummable_sqPush_iff (h : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable (sqPush h) s ↔ LSeriesSummable h (2 * s) := by
  simp only [LSeriesSummable]
  have hsupp : ∀ k ∉ Set.range (fun d : ℕ ↦ d ^ 2), LSeries.term (sqPush h) s k = 0 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · rw [LSeries.term_of_ne_zero hk0]
      have hnsq : (Nat.sqrt k) ^ 2 ≠ k := fun heq ↦ hk ⟨Nat.sqrt k, heq⟩
      simp [sqPush, hnsq]
  rw [← sq_injective.summable_iff hsupp]
  exact summable_congr (lseries_term_sqPush h s)

private lemma lseries_sqPush (h : ℕ → ℂ) (s : ℂ) :
    LSeries (sqPush h) s = LSeries h (2 * s) := by
  simp only [LSeries]
  have hsupp : Function.support (LSeries.term (sqPush h) s) ⊆ Set.range (fun d : ℕ ↦ d ^ 2) := by
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hnr
    apply hk
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · rw [LSeries.term_of_ne_zero hk0]
      have hnsq : (Nat.sqrt k) ^ 2 ≠ k := fun heq ↦ hnr ⟨Nat.sqrt k, heq⟩
      simp [sqPush, hnsq]
  rw [← sq_injective.tsum_eq hsupp]
  exact tsum_congr (lseries_term_sqPush h s)

private lemma hecke_convolution_identity {a η u v : ℕ → ℂ}
    (hHecke : ∀ m₁ m₂ : ℕ, m₁ ≠ 0 → m₂ ≠ 0 →
      a m₁ * a m₂ = ∑ d ∈ (Nat.gcd m₁ m₂).divisors, η d * a (m₁ * m₂ / d ^ 2))
    (hu : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → u (x * y) = u x * u y)
    (hv : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → v (x * y) = v x * v y) :
    (a * u) ⍟ (a * v) = sqPush (η * u * v) ⍟ (a * (u ⍟ v)) := by
  classical
  ext N
  by_cases hN : N = 0
  · subst hN
    simp
  · simp only [LSeries.convolution_def, Pi.mul_apply]
    have hlhs : (∑ m ∈ N.divisorsAntidiagonal, a m.1 * u m.1 * (a m.2 * v m.2)) =
        ∑ x ∈ N.divisorsAntidiagonal.sigma (fun m ↦ (Nat.gcd m.1 m.2).divisors),
          η x.2 * a (N / x.2 ^ 2) * u x.1.1 * v x.1.2 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_prod : m.1 * m.2 = N := (Nat.mem_divisorsAntidiagonal.mp hm).1
      have hm1 : m.1 ≠ 0 := left_ne_zero_of_mul (hm_prod ▸ hN)
      have hm2 : m.2 ≠ 0 := right_ne_zero_of_mul (hm_prod ▸ hN)
      rw [show a m.1 * u m.1 * (a m.2 * v m.2) = (a m.1 * a m.2) * u m.1 * v m.2 by ring,
        hHecke m.1 m.2 hm1 hm2, hm_prod, Finset.sum_mul, Finset.sum_mul]
    have hrhs : (∑ p ∈ N.divisorsAntidiagonal,
          sqPush (η * u * v) p.1 *
            (a p.2 * ∑ j ∈ p.2.divisorsAntidiagonal, u j.1 * v j.2)) =
        ∑ y ∈ (N.divisorsAntidiagonal.filter (fun p ↦ (Nat.sqrt p.1) ^ 2 = p.1)).sigma
          (fun p ↦ p.2.divisorsAntidiagonal),
          (η (Nat.sqrt y.1.1) * u (Nat.sqrt y.1.1) * v (Nat.sqrt y.1.1)) *
            a y.1.2 * (u y.2.1 * v y.2.2) := by
      rw [Finset.sum_sigma, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_prod : p.1 * p.2 = N := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hp1 : p.1 ≠ 0 := left_ne_zero_of_mul (hp_prod ▸ hN)
      by_cases hsq : (Nat.sqrt p.1) ^ 2 = p.1
      · simp only [sqPush, ne_eq, hp1, not_false_eq_true, hsq, and_self, ↓reduceIte, Pi.mul_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · simp [sqPush, hsq]
    rw [hlhs, hrhs]
    refine Finset.sum_bij'
      (fun x _ ↦ ⟨(x.2 ^ 2, N / x.2 ^ 2), (x.1.1 / x.2, x.1.2 / x.2)⟩)
      (fun y _ ↦ ⟨(Nat.sqrt y.1.1 * y.2.1, Nat.sqrt y.1.1 * y.2.2), Nat.sqrt y.1.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hm, hd⟩
      have hm_prod : x.1.1 * x.1.2 = N := (Nat.mem_divisorsAntidiagonal.mp hm).1
      have hd_dvd_gcd : x.2 ∣ Nat.gcd x.1.1 x.1.2 := (Nat.mem_divisors.mp hd).1
      have hd0 : x.2 ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hd1 : x.2 ∣ x.1.1 := dvd_trans hd_dvd_gcd (Nat.gcd_dvd_left _ _)
      have hd2 : x.2 ∣ x.1.2 := dvd_trans hd_dvd_gcd (Nat.gcd_dvd_right _ _)
      have hN_eq : x.2 ^ 2 * ((x.1.1 / x.2) * (x.1.2 / x.2)) = N := by
        calc
          x.2 ^ 2 * ((x.1.1 / x.2) * (x.1.2 / x.2))
            = (x.2 * (x.1.1 / x.2)) * (x.2 * (x.1.2 / x.2)) := by ring
          _ = x.1.1 * x.1.2 := by rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
          _ = N := hm_prod
      have hquot : N / x.2 ^ 2 = (x.1.1 / x.2) * (x.1.2 / x.2) := by
        rw [← hN_eq, Nat.mul_div_right _ (pow_pos (Nat.pos_of_ne_zero hd0) 2)]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨?_, by simp [sq]⟩, ?_⟩
      · exact Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [hquot, hN_eq], hN⟩
      · refine Nat.mem_divisorsAntidiagonal.mpr ⟨hquot.symm, fun hq0 ↦ ?_⟩
        dsimp only at hq0
        rw [hquot] at hq0
        rw [hq0, mul_zero] at hN_eq
        exact hN hN_eq.symm
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hp_filt, hj⟩
      rcases Finset.mem_filter.mp hp_filt with ⟨hp, hsq⟩
      have hp_prod : y.1.1 * y.1.2 = N := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hj_prod : y.2.1 * y.2.2 = y.1.2 := (Nat.mem_divisorsAntidiagonal.mp hj).1
      have hprod : (Nat.sqrt y.1.1 * y.2.1) * (Nat.sqrt y.1.1 * y.2.2) = N := by
        calc
          (Nat.sqrt y.1.1 * y.2.1) * (Nat.sqrt y.1.1 * y.2.2)
            = (Nat.sqrt y.1.1) ^ 2 * (y.2.1 * y.2.2) := by ring
          _ = y.1.1 * y.1.2 := by rw [hsq, hj_prod]
          _ = N := hp_prod
      refine Finset.mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hprod, hN⟩, ?_⟩
      refine Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _), ?_⟩
      intro hgcd
      dsimp only at hgcd
      rw [(Nat.gcd_eq_zero_iff.mp hgcd).1, zero_mul] at hprod
      exact hN hprod.symm
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hd⟩
      have hd_dvd_gcd : x.2 ∣ Nat.gcd x.1.1 x.1.2 := (Nat.mem_divisors.mp hd).1
      have hd1 : x.2 ∣ x.1.1 := dvd_trans hd_dvd_gcd (Nat.gcd_dvd_left _ _)
      have hd2 : x.2 ∣ x.1.2 := dvd_trans hd_dvd_gcd (Nat.gcd_dvd_right _ _)
      have hsqrt : Nat.sqrt (x.2 ^ 2) = x.2 := by simp [sq]
      ext <;> simp [hsqrt, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hp_filt, _⟩
      rcases Finset.mem_filter.mp hp_filt with ⟨hp, hsq⟩
      have hp_prod : y.1.1 * y.1.2 = N := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hp1_ne : y.1.1 ≠ 0 := left_ne_zero_of_mul (hp_prod ▸ hN)
      have hd_pos : 0 < Nat.sqrt y.1.1 := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero] at hsq
        exact hp1_ne hsq.symm
      have hquot : N / y.1.1 = y.1.2 := by
        rw [← hp_prod, Nat.mul_div_right _ (Nat.pos_of_ne_zero hp1_ne)]
      ext <;> simp [hsq, hquot, Nat.mul_div_right _ hd_pos]
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hm, hd⟩
      have hm_prod : x.1.1 * x.1.2 = N := (Nat.mem_divisorsAntidiagonal.mp hm).1
      have hd_dvd_gcd : x.2 ∣ Nat.gcd x.1.1 x.1.2 := (Nat.mem_divisors.mp hd).1
      have hd0 : x.2 ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hd1 : x.2 ∣ x.1.1 := dvd_trans hd_dvd_gcd (Nat.gcd_dvd_left _ _)
      have hd2 : x.2 ∣ x.1.2 := dvd_trans hd_dvd_gcd (Nat.gcd_dvd_right _ _)
      have hj1 : x.1.1 / x.2 ≠ 0 := fun h0 ↦ by
        rw [← Nat.mul_div_cancel' hd1, h0, mul_zero, zero_mul] at hm_prod
        exact hN hm_prod.symm
      have hj2 : x.1.2 / x.2 ≠ 0 := fun h0 ↦ by
        rw [← Nat.mul_div_cancel' hd2, h0, mul_zero, mul_zero] at hm_prod
        exact hN hm_prod.symm
      have hsqrt : Nat.sqrt (x.2 ^ 2) = x.2 := by simp [sq]
      have hu_eq : u x.1.1 = u x.2 * u (x.1.1 / x.2) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hd1]
        exact hu x.2 (x.1.1 / x.2) hd0 hj1
      have hv_eq : v x.1.2 = v x.2 * v (x.1.2 / x.2) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hd2]
        exact hv x.2 (x.1.2 / x.2) hd0 hj2
      simp only [hsqrt, hu_eq, hv_eq]
      ring

/-- Shimura–Kato–Scholl Hecke-multiplicative twisted divisor convolution identity
(`Kato 2004 Lemma 5.3`, `Scholl 1998 §4.3`, `\label{thm:ru-eisenstein-convolution}`). -/
theorem rankinEisensteinConv_hecke_twistedDivisorSum {u v : ℕ} (e : ℕ)
    (ψ₁ : DirichletCharacter ℂ u) (ψ₂ : DirichletCharacter ℂ v) {a η : ℕ → ℂ}
    (hHecke : ∀ m₁ m₂ : ℕ, m₁ ≠ 0 → m₂ ≠ 0 →
      a m₁ * a m₂ = ∑ d ∈ (Nat.gcd m₁ m₂).divisors, η d * a (m₁ * m₂ / d ^ 2))
    {s : ℂ}
    (hsum1 : LSeriesSummable (a * ↗ψ₁) s)
    (hsum2 : LSeriesSummable (a * ↗ψ₂) (s - (e : ℂ)))
    (hsum_eta : LSeriesSummable (η * ↗ψ₁ * ↗ψ₂) (2 * s - (e : ℂ)))
    (hsum_div : LSeriesSummable (fun n ↦ a n * DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n) s) :
    LSeries (η * ↗ψ₁ * ↗ψ₂) (2 * s - (e : ℂ)) *
        LSeries (fun n ↦ a n * DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n) s =
      LSeries (a * ↗ψ₁) s * LSeries (a * ↗ψ₂) (s - (e : ℂ)) := by
  let u_fn : ℕ → ℂ := ↗ψ₁
  let v_e : ℕ → ℂ := fun n ↦ ψ₂ n * (n : ℂ) ^ e
  have hu_mult : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → u_fn (x * y) = u_fn x * u_fn y :=
    fun x y _ _ ↦ by simp [u_fn, map_mul]
  have hv_mult : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → v_e (x * y) = v_e x * v_e y := by
    intro x y _ _
    simp only [v_e, Nat.cast_mul, map_mul, mul_pow]
    ring
  have hconv := hecke_convolution_identity hHecke hu_mult hv_mult
  have hdiv_eq : ∀ {n : ℕ}, n ≠ 0 →
      (a * (u_fn ⍟ v_e)) n = a n * DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n := by
    intro n _
    simp only [Pi.mul_apply]
    congr 1
    rw [DirichletCharacter.twistedDivisorSum_apply, LSeries.convolution_def]
    dsimp only
    rw [Nat.sum_divisorsAntidiagonal' (fun x y ↦ u_fn x * v_e y)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [u_fn, v_e]
    ring
  have hsum_ve : LSeriesSummable (a * v_e) s := by
    have hcongr : a * v_e = fun n ↦ (a * ↗ψ₂) n * (n : ℂ) ^ e := by
      ext n
      simp only [Pi.mul_apply, v_e]
      ring
    rw [hcongr]
    exact (lseriesSummable_mul_natCast_pow_iff (a * ↗ψ₂) e s).mpr hsum2
  have hsum_sq : LSeriesSummable (sqPush (η * u_fn * v_e)) s := by
    rw [lseriesSummable_sqPush_iff]
    have hcongr : η * u_fn * v_e = fun n ↦ (η * ↗ψ₁ * ↗ψ₂) n * (n : ℂ) ^ e := by
      ext n
      simp only [Pi.mul_apply, u_fn, v_e]
      ring
    rw [hcongr]
    exact (lseriesSummable_mul_natCast_pow_iff (η * ↗ψ₁ * ↗ψ₂) e (2 * s)).mpr hsum_eta
  have hsum_rhs : LSeriesSummable (a * (u_fn ⍟ v_e)) s :=
    (LSeriesSummable_congr s fun {n} hn ↦ hdiv_eq hn).mpr hsum_div
  have hlhs := LSeries_convolution' hsum1 hsum_ve
  have hrhs := LSeries_convolution' hsum_sq hsum_rhs
  rw [hconv, hrhs] at hlhs
  symm
  calc
    LSeries (a * ↗ψ₁) s * LSeries (a * ↗ψ₂) (s - (e : ℂ))
      = LSeries (a * u_fn) s * LSeries (a * v_e) s := by
          congr 1
          rw [← lseries_mul_natCast_pow_eq (a * ↗ψ₂) e s]
          refine LSeries_congr (fun {n} _ ↦ ?_) s
          simp only [Pi.mul_apply, v_e]
          ring
    _ = LSeries (sqPush (η * u_fn * v_e)) s * LSeries (a * (u_fn ⍟ v_e)) s := hlhs.symm
    _ = LSeries (η * ↗ψ₁ * ↗ψ₂) (2 * s - (e : ℂ)) *
          LSeries (fun n ↦ a n * DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n) s := by
          congr 1
          · rw [lseries_sqPush, ← lseries_mul_natCast_pow_eq (η * ↗ψ₁ * ↗ψ₂) e (2 * s)]
            refine LSeries_congr (fun {n} _ ↦ ?_) (2 * s)
            simp only [Pi.mul_apply, u_fn, v_e]
            ring
          · exact LSeries_congr (fun {n} hn ↦ hdiv_eq hn) s

/-- Completely multiplicative specialization (`a (m * d) = a m * a d` on `ℕ+`, e.g. a character
twist): pairing against `DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂` factors directly into
`L(ā · ψ₁, s) * L(ā · ψ₂, s - e)` (`\label{thm:ru-eisenstein-convolution}`). -/
theorem rankinEisensteinConv_multiplicative_twistedDivisorSum {u v : ℕ} (e : ℕ)
    (ψ₁ : DirichletCharacter ℂ u) (ψ₂ : DirichletCharacter ℂ v) {a : ℕ → ℂ}
    (ha_mult : ∀ m d : ℕ, m ≠ 0 → d ≠ 0 → a (m * d) = a m * a d)
    {s : ℂ}
    (hsum1 : LSeriesSummable (fun n ↦ starRingEnd ℂ (a n) * ψ₁ n) s)
    (hsum2 : LSeriesSummable (fun n ↦ starRingEnd ℂ (a n) * ψ₂ n) (s - (e : ℂ))) :
    LSeries (fun n ↦ starRingEnd ℂ (a n) * DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n) s =
      LSeries (fun n ↦ starRingEnd ℂ (a n) * ψ₁ n) s *
        LSeries (fun n ↦ starRingEnd ℂ (a n) * ψ₂ n) (s - (e : ℂ)) := by
  let g : ℕ → ℂ := fun n ↦ starRingEnd ℂ (a n)
  let u_fn : ℕ → ℂ := ↗ψ₁
  let v_e : ℕ → ℂ := fun n ↦ ψ₂ n * (n : ℂ) ^ e
  have hconv_eq : ∀ {n : ℕ}, n ≠ 0 →
      g n * DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n = ((g * u_fn) ⍟ (g * v_e)) n := by
    intro n hn
    rw [DirichletCharacter.twistedDivisorSum_apply, LSeries.convolution_def]
    dsimp only
    rw [Nat.sum_divisorsAntidiagonal' (fun x y ↦ (g * u_fn) x * (g * v_e) y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hd_pos
    have hg_split : g n = g (n / d) * g d := by
      conv_lhs => rw [← Nat.div_mul_cancel hdvd]
      simp only [g, ha_mult (n / d) d hq_pos.ne' hd_pos.ne', map_mul]
    simp only [Pi.mul_apply, u_fn, v_e, hg_split]
    ring
  have hsum_ve : LSeriesSummable (g * v_e) s := by
    have hcongr : g * v_e = fun n ↦ (g * ↗ψ₂) n * (n : ℂ) ^ e := by
      ext n
      simp only [Pi.mul_apply, v_e]
      ring
    rw [hcongr]
    exact (lseriesSummable_mul_natCast_pow_iff (g * ↗ψ₂) e s).mpr hsum2
  have hl_eq : LSeries (fun n ↦ starRingEnd ℂ (a n) *
      DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n) s = LSeries ((g * u_fn) ⍟ (g * v_e)) s :=
    LSeries_congr (fun {n} hn ↦ hconv_eq hn) s
  have hsum1' : LSeriesSummable (g * u_fn) s := hsum1
  rw [hl_eq, LSeries_convolution' hsum1' hsum_ve]
  congr 1
  rw [← lseries_mul_natCast_pow_eq (fun n ↦ starRingEnd ℂ (a n) * ψ₂ n) e s]
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  simp only [Pi.mul_apply, v_e, g]
  ring

/-- Kato's `(c, d)`-stabilization prefactor pulls linearly out of the infinite Rankin–Selberg
strip integral (`Kato 2004 Lemma 5.3`, `\label{thm:ru-cd-stabilization-petersson}`). -/
theorem rankinEisensteinConv_stabilizer_unfold {u v : ℕ} (k r r' : ℤ)
    (ψ₁ : DirichletCharacter ℂ u) (ψ₂ : DirichletCharacter ℂ v) (c d : ℕ)
    {a b : ℕ → ℂ} (ha0 : a 0 = 0) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable (fun n : ℕ ↦ ‖starRingEnd ℂ (a n) * b n‖ * (n : ℝ) ^ (-s.re))) :
    ∫ y in Set.Ioi (0 : ℝ),
      rankinUnfoldKernel a (rankinEisensteinConvStabilizer k r r' ψ₁ ψ₂ c d • b) y *
        (y : ℂ) ^ (s - 1) =
      ((c : ℂ) ^ (2 : ℕ) - (c : ℂ) ^ (k + 2 - 2 * r) * ψ₁ c) *
        ((d : ℂ) ^ (2 : ℕ) - (d : ℂ) ^ (2 * r') * ψ₂ d) *
        (((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
          LSeries (fun n ↦ starRingEnd ℂ (a n) * b n) s) := by
  set α := rankinEisensteinConvStabilizer k r r' ψ₁ ψ₂ c d
  have hsum_smul :
      Summable (fun n : ℕ ↦ ‖starRingEnd ℂ (a n) * (α • b) n‖ * (n : ℝ) ^ (-s.re)) := by
    have heq : (fun n : ℕ ↦ ‖starRingEnd ℂ (a n) * (α • b) n‖ * (n : ℝ) ^ (-s.re)) =
        fun n : ℕ ↦ ‖α‖ * (‖starRingEnd ℂ (a n) * b n‖ * (n : ℝ) ^ (-s.re)) := by
      ext n
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      ring
    rw [heq]
    exact hsum.mul_left _
  rw [rankinUnfold_dirichlet ha0 hs hsum_smul]
  have hl : LSeries (fun n ↦ starRingEnd ℂ (a n) * (α • b) n) s =
      α * LSeries (fun n ↦ starRingEnd ℂ (a n) * b n) s := by
    rw [← LSeries_smul]
    refine LSeries_congr (fun {n} _ ↦ ?_) s
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hl]
  dsimp only [α]
  rw [rankinEisensteinConvStabilizer_def]
  ring

/-- Nullity of a vertical line `{τ ∈ ℍ | Re(τ) = x₀}` allows replacing the closed strip
`{τ ∈ ℍ | Re(τ) ∈ [0, 1]}` with `rankinUnfoldStrip` inside `UpperHalfPlane.peterssonInner`
(`\label{thm:ru-cd-stabilization-petersson}`). -/
theorem rankinUnfold_peterssonInner_strip_Icc (w : ℤ) (f g : ℍ → ℂ) :
    UpperHalfPlane.peterssonInner w {τ : ℍ | τ.re ∈ Set.Icc (0 : ℝ) 1} f g =
      UpperHalfPlane.peterssonInner w rankinUnfoldStrip f g := by
  refine UpperHalfPlane.peterssonInner_congr_set ?_ f g
  have hline : (volume : Measure ℍ) {τ : ℍ | τ.re = 0} = 0 := by
    have hcomplex : (volume : Measure ℂ) {z : ℂ | z.re = 0} = 0 := by
      have hpre : {z : ℂ | z.re = 0} =
          Complex.measurableEquivRealProd ⁻¹' (({(0 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) := by
        ext z
        simp [Complex.measurableEquivRealProd_apply]
      rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
        (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    exact UpperHalfPlane.volume_preimage_coe_null hcomplex
  rw [ae_eq_set]
  refine ⟨?_, measure_mono_null (fun τ hτ ↦ hτ.2 ⟨hτ.1.1.le, hτ.1.2⟩)
    (measure_empty (μ := (volume : Measure ℍ)))⟩
  refine measure_mono_null (fun τ hτ ↦ ?_) hline
  rcases hτ with ⟨⟨h0, h1⟩, hnot⟩
  simp only [rankinUnfoldStrip, Set.mem_ofPred_eq, mem_Ioc, not_and] at hnot
  exact le_antisymm (not_lt.mp fun hlt ↦ hnot hlt h1) h0

/-- Sesquilinear extraction of Kato's `(c, d)`-stabilization prefactor from
`UpperHalfPlane.peterssonInner` on `ℍ` (`\label{thm:ru-cd-stabilization-petersson}`). -/
theorem rankinUnfold_peterssonInner_stabilizer {u v : ℕ} (w k r r' : ℤ) (D : Set ℍ)
    (ψ₁ : DirichletCharacter ℂ u) (ψ₂ : DirichletCharacter ℂ v) (c d : ℕ)
    (f E₁ E₂ : ℍ → ℂ) :
    UpperHalfPlane.peterssonInner w D f
      (fun τ : ℍ ↦
        (((c : ℂ) ^ (2 : ℕ) - (c : ℂ) ^ (k + 2 - 2 * r) * ψ₁ c) * E₁ τ) *
          (((d : ℂ) ^ (2 : ℕ) - (d : ℂ) ^ (2 * r') * ψ₂ d) * E₂ τ)) =
      rankinEisensteinConvStabilizer k r r' ψ₁ ψ₂ c d *
        UpperHalfPlane.peterssonInner w D f (fun τ : ℍ ↦ E₁ τ * E₂ τ) := by
  have hfun : (fun τ : ℍ ↦
        (((c : ℂ) ^ (2 : ℕ) - (c : ℂ) ^ (k + 2 - 2 * r) * ψ₁ c) * E₁ τ) *
          (((d : ℂ) ^ (2 : ℕ) - (d : ℂ) ^ (2 * r') * ψ₂ d) * E₂ τ)) =
      rankinEisensteinConvStabilizer k r r' ψ₁ ψ₂ c d • (fun τ : ℍ ↦ E₁ τ * E₂ τ) := by
    ext τ
    simp only [Pi.smul_apply, smul_eq_mul, rankinEisensteinConvStabilizer]
    ring
  rw [hfun, UpperHalfPlane.peterssonInner_smul_right]

private lemma setIntegral_strip_eq_prod_integral (G : ℝ → ℝ → ℂ) :
    ∫ τ in rankinUnfoldStrip, G τ.re τ.im ∂(volume : Measure ℍ) =
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ),
        ((p.2 ^ 2)⁻¹ : ℝ) • G p.1 p.2 ∂(volume : Measure (ℝ × ℝ)) := by
  have hmeas_strip : MeasurableSet rankinUnfoldStrip :=
    (Complex.continuous_re.comp continuous_coe).measurable measurableSet_Ioc
  have hmeas_dens : Measurable (fun z : ℍ ↦ ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2)) := by
    refine Continuous.measurable (Continuous.pow (Continuous.div₀ continuous_const ?_ ?_) 2)
    · exact (Complex.continuous_im.comp continuous_coe).subtype_mk _
    · exact fun z ↦ NNReal.ne_iff.mp z.im_ne_zero
  rw [UpperHalfPlane.volume_def,
    setIntegral_withDensity_eq_setIntegral_smul hmeas_dens _ hmeas_strip]
  let hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  let Φ : ℂ → ℂ := fun z ↦ ((z.im ^ 2)⁻¹ : ℝ) • G z.re z.im
  have hcoe_eq : ∀ τ : ℍ,
      ((1 / NNReal.mk τ.im τ.im_pos.le : ℝ≥0) ^ 2) • G τ.re τ.im = Φ (τ : ℂ) := by
    intro τ
    dsimp only [Φ]
    rw [NNReal.smul_def]
    congr 1
    rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk, one_div, inv_pow]
    rfl
  simp_rw [hcoe_eq]
  rw [← hmp.setIntegral_image_emb UpperHalfPlane.measurableEmbedding_coe Φ rankinUnfoldStrip,
    Measure.restrict_restrict (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr
      hmeas_strip),
    Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _)]
  have himg : UpperHalfPlane.coe '' rankinUnfoldStrip =
      Complex.measurableEquivRealProd ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨⟨z, hz.2⟩, hz.1, rfl⟩⟩
    rintro ⟨τ, hτ, rfl⟩
    exact ⟨hτ, τ.im_pos⟩
  rw [himg]
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ ((p.2 ^ 2)⁻¹ : ℝ) • G p.1 p.2
  have hΦ : ∀ z : ℂ, Φ z = Ψ (Complex.measurableEquivRealProd z) := fun _ ↦ rfl
  simp_rw [hΦ]
  rw [Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding Ψ _]

private lemma prod_mode_integrable {n m : ℕ} (hn : 0 < n) {s : ℂ} (hs : 0 < s.re) (c : ℂ) :
    Integrable
      (fun p : ℝ × ℝ ↦
        (c * (starRingEnd ℂ (rankinFourierMode (n : ℤ) p.1) * rankinFourierMode (m : ℤ) p.1)) •
          ((Real.exp (-2 * Real.pi * (n : ℝ) * p.2) : ℂ) *
            (Real.exp (-2 * Real.pi * (m : ℝ) * p.2) : ℂ) * (p.2 : ℂ) ^ (s - 1)))
      ((volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))) := by
  have hx_int : IntegrableOn
      (fun x : ℝ ↦
        c * (starRingEnd ℂ (rankinFourierMode (n : ℤ) x) * rankinFourierMode (m : ℤ) x))
      (Set.Ioc (0 : ℝ) 1) :=
    (mode_pair_continuous _ _ _).integrableOn_Ioc
  have hr : 0 < 2 * Real.pi * ((n : ℝ) + (m : ℝ)) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    positivity
  have hy_int : IntegrableOn
      (fun y : ℝ ↦ (Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℂ) *
        (Real.exp (-2 * Real.pi * (m : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1))
      (Set.Ioi (0 : ℝ)) := by
    refine (mellinConvergent_exp_neg_mul hr hs).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [smul_eq_mul, mul_comm ((y : ℂ) ^ (s - 1)), ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  rw [← Measure.prod_restrict]
  exact hx_int.smul_prod hy_int

/-- Exact Petersson strip Fubini and Rankin–Selberg unfolding identity over `rankinUnfoldStrip`
for lifted finite Fourier expansions with `a 0 = 0` and `0 < Re(s)`
(`\label{thm:ru-cd-stabilization-petersson}`). -/
theorem rankinUnfold_peterssonInner_strip_partial (w : ℤ) (S T : Finset ℕ) (a b : ℕ → ℂ)
    (ha0 : a 0 = 0) {s : ℂ} (hs : 0 < s.re) :
    UpperHalfPlane.peterssonInner w rankinUnfoldStrip
      (fun τ : ℍ ↦ rankinFourierModePartial S a τ.re τ.im)
      (fun τ : ℍ ↦ rankinFourierModePartial T b τ.re τ.im * (τ.im : ℂ) ^ (s + 1 - (w : ℂ))) =
      ((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        ∑ n ∈ (S ∩ T).filter (· ≠ 0), starRingEnd ℂ (a n) * b n * (n : ℂ) ^ (-s) := by
  classical
  rw [UpperHalfPlane.peterssonInner_def]
  let G : ℝ → ℝ → ℂ := fun x y ↦
    starRingEnd ℂ (rankinFourierModePartial S a x y) *
      (rankinFourierModePartial T b x y * (y : ℂ) ^ (s + 1 - (w : ℂ))) * (y : ℂ) ^ w
  have hp : (fun τ : ℍ ↦ UpperHalfPlane.petersson w
      (fun τ : ℍ ↦ rankinFourierModePartial S a τ.re τ.im)
      (fun τ : ℍ ↦ rankinFourierModePartial T b τ.re τ.im * (τ.im : ℂ) ^ (s + 1 - (w : ℂ))) τ) =
      fun τ : ℍ ↦ G τ.re τ.im := by
    ext τ
    simp [UpperHalfPlane.petersson, G]
  rw [hp, setIntegral_strip_eq_prod_integral G]
  have hcongr_zero : EqOn
      (fun p : ℝ × ℝ ↦ ((p.2 ^ 2)⁻¹ : ℝ) • G p.1 p.2)
      (fun p : ℝ × ℝ ↦
        ∑ n ∈ S.filter (· ≠ 0), ∑ m ∈ T,
          (starRingEnd ℂ (a n) * b m *
            (starRingEnd ℂ (rankinFourierMode (n : ℤ) p.1) * rankinFourierMode (m : ℤ) p.1)) •
            ((Real.exp (-2 * Real.pi * (n : ℝ) * p.2) : ℂ) *
              (Real.exp (-2 * Real.pi * (m : ℝ) * p.2) : ℂ) * (p.2 : ℂ) ^ (s - 1)))
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) := by
    intro p hp_mem
    dsimp only [G]
    have hy : 0 < p.2 := hp_mem.2
    have hy_ne : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hpow : ((p.2 ^ 2)⁻¹ : ℝ) • ((p.2 : ℂ) ^ (s + 1 - (w : ℂ)) * (p.2 : ℂ) ^ w) =
        (p.2 : ℂ) ^ (s - 1) := by
      rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
        ← Complex.cpow_intCast (p.2 : ℂ) w, ← Complex.cpow_add _ _ hy_ne,
        ← Complex.cpow_natCast (p.2 : ℂ) 2, ← Complex.cpow_neg (p.2 : ℂ) ((2 : ℕ) : ℂ),
        ← mul_comm ((p.2 : ℂ) ^ (s + 1 - (w : ℂ) + (w : ℂ))), ← Complex.cpow_add _ _ hy_ne]
      congr 1
      push_cast
      ring
    have h1 : ((p.2 ^ 2)⁻¹ : ℝ) • (starRingEnd ℂ (rankinFourierModePartial S a p.1 p.2) *
          (rankinFourierModePartial T b p.1 p.2 * (p.2 : ℂ) ^ (s + 1 - (w : ℂ))) * (p.2 : ℂ) ^ w) =
        (starRingEnd ℂ (rankinFourierModePartial S a p.1 p.2) *
          rankinFourierModePartial T b p.1 p.2) * (p.2 : ℂ) ^ (s - 1) := by
      rw [← hpow]
      simp only [Complex.real_smul]
      ring
    rw [h1]
    simp only [rankinFourierModePartial, mode_upper_split, map_sum, map_mul, Complex.conj_ofReal,
      smul_eq_mul]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n = 0
    · subst hn
      simp [ha0]
    · simp only [ne_eq, hn, not_false_eq_true, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
  rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioi) hcongr_zero,
    Measure.volume_eq_prod, MeasureTheory.integral_finsetSum]
  · trans ∑ n ∈ S.filter (· ≠ 0), ∑ m ∈ T,
        (∫ x in Set.Ioc (0 : ℝ) 1,
          starRingEnd ℂ (a n) * b m *
            (starRingEnd ℂ (rankinFourierMode (n : ℤ) x) * rankinFourierMode (m : ℤ) x)) *
          (∫ y in Set.Ioi (0 : ℝ),
            (Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℂ) *
              (Real.exp (-2 * Real.pi * (m : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1))
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (Finset.mem_filter.mp hn).2
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Measure.prod_restrict]
        exact (MeasureTheory.integral_prod_smul
          (fun x : ℝ ↦ starRingEnd ℂ (a n) * b m *
            (starRingEnd ℂ (rankinFourierMode (n : ℤ) x) * rankinFourierMode (m : ℤ) x))
          (fun y : ℝ ↦ (Real.exp (-2 * Real.pi * (n : ℝ) * y) : ℂ) *
            (Real.exp (-2 * Real.pi * (m : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1))).trans
          (smul_eq_mul _ _)
      · intro m _
        exact prod_mode_integrable hn_pos hs _
    · trans ∑ n ∈ S.filter (· ≠ 0), ∑ m ∈ T,
          if n = m then (starRingEnd ℂ (a n) * b n) * rankinMellinMode n s else 0
      · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_const_mul, rankinFourierMode_orthogonality]
        by_cases hnm : n = m
        · subst hnm
          simp only [↓reduceIte, mul_one]
          congr 1
          rw [rankinMellinMode_eq_integral]
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          congr 3
          ring
        · simp [hnm]
      · simp only [Finset.sum_ite_eq, ← Finset.sum_filter]
        have hset : (S.filter (· ≠ 0)).filter (fun n ↦ n ∈ T) = (S ∩ T).filter (· ≠ 0) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_inter]
          tauto
        rw [hset, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_pos : 0 < n := Nat.pos_of_ne_zero (Finset.mem_filter.mp hn).2
        rw [rankinMellinMode_eq hn_pos hs]
        ring
  · intro n hn
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (Finset.mem_filter.mp hn).2
    exact MeasureTheory.integrable_finsetSum T fun m _ ↦ prod_mode_integrable hn_pos hs _

end PaperLib.ModularForm.BeilinsonZeta
