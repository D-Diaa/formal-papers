module

public import PaperLib.Probability.RandomMatrixUniversality.BulkPoissonLimit
public import PaperLib.Probability.RandomMatrixUniversality.GreenComparison

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.Resolvent.Derivative
import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Auxiliary Lemmas for GOE Resolvent Moment Bounds via Gaussian Integration by Parts

This module collects analytic, algebraic, and probabilistic ingredients for GOE resolvent
estimates via Gaussian integration by parts:

- **Smooth cutoff functions**: `C¹` smoothstep `smoothStepOneTwo` and cutoff powers
  `cutoffPow m x = φ(x) * x^m`, together with explicit derivatives and polynomial bounds.
- **GOE coordinate decomposition and trace identities**: expansion of `gaussianEnsemble 1 N`
  in the `Matrix.symmElementary` basis (`goeScale1`) and exact quadratic trace sums
  `sum_goeScale1_sq_trace_symmElementary_mul_mul` and
  `sum_goeScale1_sq_trace_symmElementary_mul_mul_trace`.
- **Gaussian integration by parts and spectral trace bounds**: coordinate-wise Stein
  integration by parts on `gaussianMatrixMeasure N` (real and complex) and deterministic
  Hermitian resolvent bounds `‖Tr(G^2)‖ ≤ Im Tr(G) / Im z`, `‖Tr(G^3)‖ ≤ Im Tr(G) / (Im z)^2`,
  and `‖Tr(G (Gᴴ)^2)‖ ≤ Im Tr(G) / (Im z)^2`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Matrix.Norms.L2Operator

/-- Local `NormedAlgebra ℝ (Matrix n n ℂ)` instance via `L2Operator` norm. -/
local instance instNormedAlgebraRealMatrixComplexOUMoment (n : Type*)
    [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Smooth cutoff functions for moment induction -/

/-- `C¹` smoothstep `0` on `(-∞, 1]` and `1` on `[2, ∞)`. -/
@[expose] def smoothStepOneTwo (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else if x < 2 then 3 * (x - 1) ^ 2 - 2 * (x - 1) ^ 3 else 1

/-- Explicit derivative formula for `smoothStepOneTwo`. -/
@[expose] def smoothStepOneTwoDeriv (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else if x < 2 then 6 * (x - 1) * (2 - x) else 0

/-- Definitional expansion of `ProbabilityTheory.smoothStepOneTwoDeriv`. -/
theorem smoothStepOneTwoDeriv_def (x : ℝ) :
    smoothStepOneTwoDeriv x =
      if x ≤ 1 then 0 else if x < 2 then 6 * (x - 1) * (2 - x) else 0 := rfl

@[simp] theorem smoothStepOneTwo_zero : smoothStepOneTwo 0 = 0 := by
  simp [smoothStepOneTwo]

@[simp] theorem smoothStepOneTwoDeriv_zero : smoothStepOneTwoDeriv 0 = 0 := by
  simp [smoothStepOneTwoDeriv]

theorem smoothStepOneTwo_nonneg (x : ℝ) : 0 ≤ smoothStepOneTwo x := by
  unfold smoothStepOneTwo
  split_ifs with h1 h2
  · exact le_rfl
  · have hx1 : 0 < x - 1 := by linarith
    have hx2 : 0 ≤ 3 - 2 * (x - 1) := by linarith
    calc 0 ≤ (x - 1) ^ 2 * (3 - 2 * (x - 1)) := mul_nonneg (sq_nonneg _) hx2
      _ = 3 * (x - 1) ^ 2 - 2 * (x - 1) ^ 3 := by ring
  · exact zero_le_one

theorem smoothStepOneTwo_le_one (x : ℝ) : smoothStepOneTwo x ≤ 1 := by
  unfold smoothStepOneTwo
  split_ifs with h1 h2
  · exact zero_le_one
  · have hx1 : 0 ≤ 2 - x := by linarith
    have hx2 : 0 ≤ 1 + 2 * (x - 1) := by linarith
    have hdiff : 1 - (3 * (x - 1) ^ 2 - 2 * (x - 1) ^ 3) = (2 - x) ^ 2 * (1 + 2 * (x - 1)) := by
      ring
    linarith [mul_nonneg (sq_nonneg (2 - x)) hx2]
  · exact le_rfl

theorem smoothStepOneTwo_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) :
    smoothStepOneTwo x = 0 := by
  simp [smoothStepOneTwo, hx]

theorem smoothStepOneTwo_eq_one_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    smoothStepOneTwo x = 1 := by
  have h1 : ¬ x ≤ 1 := by linarith
  have h2 : ¬ x < 2 := not_lt.mpr hx
  simp [smoothStepOneTwo, h1, h2]

theorem smoothStepOneTwoDeriv_nonneg (x : ℝ) : 0 ≤ smoothStepOneTwoDeriv x := by
  unfold smoothStepOneTwoDeriv
  split_ifs with h1 h2
  · exact le_rfl
  · have : 0 < x - 1 := by linarith
    have : 0 < 2 - x := by linarith
    positivity
  · exact le_rfl

theorem smoothStepOneTwoDeriv_le_two (x : ℝ) : smoothStepOneTwoDeriv x ≤ 2 := by
  unfold smoothStepOneTwoDeriv
  split_ifs with h1 h2
  · norm_num
  · have : 6 * (x - 1) * (2 - x) = 3 / 2 - 6 * (x - 3 / 2) ^ 2 := by ring
    linarith [sq_nonneg (x - 3 / 2)]
  · norm_num

theorem smoothStepOneTwoDeriv_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) :
    smoothStepOneTwoDeriv x = 0 := by
  simp [smoothStepOneTwoDeriv, hx]

theorem smoothStepOneTwoDeriv_eq_zero_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    smoothStepOneTwoDeriv x = 0 := by
  have h1 : ¬ x ≤ 1 := by linarith
  have h2 : ¬ x < 2 := not_lt.mpr hx
  simp [smoothStepOneTwoDeriv, h1, h2]

theorem hasDerivAt_smoothStepOneTwo (x : ℝ) :
    HasDerivAt smoothStepOneTwo (smoothStepOneTwoDeriv x) x := by
  let poly : ℝ → ℝ := fun y ↦ 3 * (y - 1) ^ 2 - 2 * (y - 1) ^ 3
  let poly' : ℝ → ℝ := fun y ↦ 6 * (y - 1) * (2 - y)
  have hpoly : ∀ y, HasDerivAt poly (poly' y) y := fun y ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 y := (hasDerivAt_id y).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ 3 * (t - 1) ^ 2) (3 * (2 * (y - 1) ^ 1 * 1)) y :=
      (h1.pow 2).const_mul 3
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1) ^ 3) (2 * (3 * (y - 1) ^ 2 * 1)) y :=
      (h1.pow 3).const_mul 2
    convert h2.sub h3 using 1
    ring
  have hIic1 : ∀ y ∈ Iic (1 : ℝ), smoothStepOneTwo y = 0 := fun y hy ↦
    smoothStepOneTwo_eq_zero_of_le_one hy
  have hIcc12 : ∀ y ∈ Icc (1 : ℝ) 2, smoothStepOneTwo y = poly y := fun y ⟨h1, h2⟩ ↦ by
    unfold smoothStepOneTwo
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · simp [poly]
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · simp [poly]; norm_num
      · simp [not_le.mpr hgt, hlt, poly]
  have hIci2 : ∀ y ∈ Ici (2 : ℝ), smoothStepOneTwo y = 1 := fun y hy ↦
    smoothStepOneTwo_eq_one_of_two_le hy
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have hderiv := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [eventually_le_nhds hx1] with y hy; exact hIic1 y hy)
    simpa [smoothStepOneTwoDeriv_eq_zero_of_le_one hx1.le] using hderiv
  · have hleft : HasDerivWithinAt smoothStepOneTwo 0 (Iic 1) 1 :=
      (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr hIic1 (hIic1 1 le_rfl)
    have hright : HasDerivWithinAt smoothStepOneTwo 0 (Icc 1 2) 1 := by
      have hp1 := (hpoly 1).hasDerivWithinAt (s := Icc 1 2)
      rw [show poly' 1 = 0 by simp [poly']] at hp1
      exact hp1.congr hIcc12 (hIcc12 1 ⟨le_rfl, by norm_num⟩)
    have hunion := hleft.union hright
    have hnhds : Iic (1 : ℝ) ∪ Icc 1 2 ∈ nhds (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)] with y hy
      rcases le_or_gt y 1 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.le, hy.le⟩
    rw [smoothStepOneTwoDeriv_eq_zero_of_le_one le_rfl]
    exact hunion.hasDerivAt hnhds
  · rcases lt_trichotomy x 2 with hx2 | rfl | hx2
    · have hmem : Ioo (1 : ℝ) 2 ∈ nhds x := Ioo_mem_nhds hx1 hx2
      have hderiv := (hpoly x).congr_of_eventuallyEq
        (by filter_upwards [hmem] with y hy; exact hIcc12 y ⟨hy.1.le, hy.2.le⟩)
      simpa [smoothStepOneTwoDeriv, not_le.mpr hx1, hx2, poly'] using hderiv
    · have hleft : HasDerivWithinAt smoothStepOneTwo 0 (Icc 1 2) 2 := by
        have hp2 := (hpoly 2).hasDerivWithinAt (s := Icc 1 2)
        rw [show poly' 2 = 0 by simp [poly']] at hp2
        exact hp2.congr hIcc12 (hIcc12 2 ⟨by norm_num, le_rfl⟩)
      have hright : HasDerivWithinAt smoothStepOneTwo 0 (Ici 2) 2 :=
        (hasDerivAt_const (2 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr hIci2 (hIci2 2 le_rfl)
      have hnhds : Icc (1 : ℝ) 2 ∪ Ici (2 : ℝ) ∈ nhds (2 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)] with y hy
        rcases le_or_gt y 2 with h | h
        · exact Or.inl ⟨hy.le, h⟩
        · exact Or.inr h.le
      have hderiv := (hleft.union hright).hasDerivAt hnhds
      simpa [smoothStepOneTwoDeriv_eq_zero_of_two_le le_rfl] using hderiv
    · have hderiv := (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [eventually_ge_nhds hx2] with y hy; exact hIci2 y hy)
      simpa [smoothStepOneTwoDeriv_eq_zero_of_two_le hx2.le] using hderiv

/-- Cutoff power `φ(x) * x^m` supported on `(1, ∞)`. -/
@[expose] def cutoffPow (m : ℕ) (x : ℝ) : ℝ := smoothStepOneTwo x * x ^ m

/-- Definitional expansion of `ProbabilityTheory.cutoffPow`. -/
theorem cutoffPow_def (m : ℕ) (x : ℝ) :
    cutoffPow m x = smoothStepOneTwo x * x ^ m := rfl

@[simp] theorem cutoffPow_zero (m : ℕ) : cutoffPow m 0 = 0 := by
  simp [cutoffPow]

/-- Derivative of `cutoffPow m`. -/
@[expose] def cutoffPowDeriv (m : ℕ) (x : ℝ) : ℝ :=
  smoothStepOneTwoDeriv x * x ^ m +
    if m = 0 then 0 else smoothStepOneTwo x * ((m : ℝ) * x ^ (m - 1))

/-- Definitional expansion of `ProbabilityTheory.cutoffPowDeriv`. -/
theorem cutoffPowDeriv_def (m : ℕ) (x : ℝ) :
    cutoffPowDeriv m x = smoothStepOneTwoDeriv x * x ^ m +
      if m = 0 then 0 else smoothStepOneTwo x * ((m : ℝ) * x ^ (m - 1)) := rfl

@[simp] theorem cutoffPowDeriv_zero (m : ℕ) : cutoffPowDeriv m 0 = 0 := by
  simp [cutoffPowDeriv]

theorem hasDerivAt_cutoffPow (m : ℕ) (x : ℝ) :
    HasDerivAt (cutoffPow m) (cutoffPowDeriv m x) x := by
  have h1 := hasDerivAt_smoothStepOneTwo x
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ m) ((m : ℝ) * x ^ (m - 1)) x := by
    cases m with
    | zero => simpa using hasDerivAt_const x (1 : ℝ)
    | succ k => simpa using hasDerivAt_pow (k + 1) x
  have hmul := h1.mul h2
  refine hmul.congr_deriv ?_
  dsimp only [cutoffPowDeriv]
  cases m with
  | zero => simp
  | succ k => simp

theorem cutoffPow_nonneg {m : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cutoffPow m x :=
  mul_nonneg (smoothStepOneTwo_nonneg x) (pow_nonneg hx m)

theorem cutoffPow_eq_zero_of_le_one {m : ℕ} {x : ℝ} (hx : x ≤ 1) : cutoffPow m x = 0 := by
  simp [cutoffPow, smoothStepOneTwo_eq_zero_of_le_one hx]

theorem cutoffPowDeriv_eq_zero_of_le_one {m : ℕ} {x : ℝ} (hx : x ≤ 1) :
    cutoffPowDeriv m x = 0 := by
  simp [cutoffPowDeriv, smoothStepOneTwo_eq_zero_of_le_one hx,
    smoothStepOneTwoDeriv_eq_zero_of_le_one hx]

theorem cutoffPow_le_pow {m : ℕ} {x : ℝ} (hx : 0 ≤ x) : cutoffPow m x ≤ x ^ m := by
  calc cutoffPow m x = smoothStepOneTwo x * x ^ m := rfl
    _ ≤ 1 * x ^ m := mul_le_mul_of_nonneg_right (smoothStepOneTwo_le_one x) (pow_nonneg hx m)
    _ = x ^ m := one_mul _

theorem pow_succ_le_two_pow_add_mul_cutoffPow {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    x ^ (m + 1) ≤ 2 ^ (m + 1) + x * cutoffPow m x := by
  rcases le_or_gt 2 x with h2 | h2
  · rw [cutoffPow, smoothStepOneTwo_eq_one_of_two_le h2, one_mul, pow_succ']
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m + 1)]
  · have hpow : x ^ (m + 1) ≤ 2 ^ (m + 1) := pow_le_pow_left₀ hx h2.le (m + 1)
    linarith [mul_nonneg hx (cutoffPow_nonneg (m := m) hx)]

theorem abs_cutoffPowDeriv_le {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    |cutoffPowDeriv m x| ≤ 2 ^ (m + 1) + (m : ℝ) * x ^ (m - 1) := by
  have hd_nn : 0 ≤ smoothStepOneTwoDeriv x * x ^ m :=
    mul_nonneg (smoothStepOneTwoDeriv_nonneg x) (pow_nonneg hx m)
  have hterm1 : smoothStepOneTwoDeriv x * x ^ m ≤ 2 ^ (m + 1) := by
    rcases le_or_gt 2 x with h2 | h2
    · rw [smoothStepOneTwoDeriv_eq_zero_of_two_le h2, zero_mul]
      positivity
    · calc smoothStepOneTwoDeriv x * x ^ m
          ≤ 2 * 2 ^ m := mul_le_mul (smoothStepOneTwoDeriv_le_two x)
            (pow_le_pow_left₀ hx h2.le m) (pow_nonneg hx m) (by norm_num)
        _ = 2 ^ (m + 1) := by rw [pow_succ']
  cases m with
  | zero =>
    simp only [cutoffPowDeriv, Nat.cast_zero, zero_mul, add_zero, ↓reduceIte, pow_zero]
    rw [abs_of_nonneg (by linarith [smoothStepOneTwoDeriv_nonneg x])]
    simpa [pow_zero] using hterm1
  | succ k =>
    simp only [cutoffPowDeriv, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hterm2_nn : 0 ≤ smoothStepOneTwo x * (((k + 1 : ℕ) : ℝ) * x ^ k) :=
      mul_nonneg (smoothStepOneTwo_nonneg x) (mul_nonneg (by positivity) (pow_nonneg hx k))
    have hterm2 : smoothStepOneTwo x * (((k + 1 : ℕ) : ℝ) * x ^ k) ≤
        ((k + 1 : ℕ) : ℝ) * x ^ k := by
      calc _ ≤ 1 * (((k + 1 : ℕ) : ℝ) * x ^ k) :=
          mul_le_mul_of_nonneg_right (smoothStepOneTwo_le_one x) (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) * x ^ k := one_mul _
    rw [abs_of_nonneg (add_nonneg hd_nn hterm2_nn)]
    exact add_le_add hterm1 hterm2

/-! ### GOE coordinate decomposition and exact trace identities -/

/-- Scale factors of GOE (`β = 1`) in the `Matrix.symmElementary` basis over `Fin N × Fin N`
(zero below the diagonal). -/
def goeScale1 (N : ℕ) (p : Fin N × Fin N) : ℝ :=
  if p.1 = p.2 then Real.sqrt 2 / Real.sqrt N
  else if p.1 < p.2 then (Real.sqrt N)⁻¹
  else 0

theorem goeScale1_eq_zero_of_gt {N : ℕ} {p : Fin N × Fin N} (hp : p.2 < p.1) :
    goeScale1 N p = 0 := by
  simp [goeScale1, hp.ne', hp.not_gt]

theorem goeScale1_sq_self {N : ℕ} (i : Fin N) :
    goeScale1 N (i, i) ^ 2 = 2 / (N : ℝ) := by
  simp [goeScale1, div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg N)]

theorem goeScale1_sq_of_lt {N : ℕ} {i j : Fin N} (hij : i < j) :
    goeScale1 N (i, j) ^ 2 = 1 / (N : ℝ) := by
  simp [goeScale1, hij.ne, hij, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), one_div]

private lemma goeScale1_symmElementary_apply {N : ℕ} (g : Fin N × Fin N → ℝ)
    (a b u v : Fin N) :
    ((goeScale1 N (u, v) * g (u, v)) • Matrix.symmElementary u v) a b =
      if u = v then
        if a = u ∧ b = u then (((Real.sqrt 2 / Real.sqrt N * g (a, a) : ℝ) : ℂ)) else 0
      else if u < v then
        if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then
          (((Real.sqrt N)⁻¹ * g (u, v) : ℝ) : ℂ)
        else 0
      else 0 := by
  dsimp only [goeScale1]
  split_ifs with h1 h2 h3 h4
  · subst h1; rcases h2 with ⟨rfl, rfl⟩
    simp [Matrix.symmElementary_self, Complex.real_smul]
  · subst h1
    rw [Matrix.smul_apply, Matrix.symmElementary_self, Matrix.single_apply, Complex.real_smul]
    split_ifs with hab
    · exfalso; exact h2 ⟨hab.1.symm, hab.2.symm⟩
    · simp
  · rw [Matrix.smul_apply, Matrix.symmElementary_of_ne h1, Matrix.add_apply,
      Matrix.single_apply, Matrix.single_apply, Complex.real_smul]
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1]
  · rw [Matrix.smul_apply, Matrix.symmElementary_of_ne h1, Matrix.add_apply,
      Matrix.single_apply, Matrix.single_apply, Complex.real_smul]
    by_cases h5 : u = a ∧ v = b
    · exfalso; exact h4 (Or.inl ⟨h5.1.symm, h5.2.symm⟩)
    · by_cases h6 : v = a ∧ u = b
      · exfalso; exact h4 (Or.inr ⟨h6.1.symm, h6.2.symm⟩)
      · simp [h5, h6]
  · simp

theorem gaussianEnsemble_one_eq_sum_symmElementary {N : ℕ} (g : Fin N × Fin N → ℝ) :
    gaussianEnsemble 1 N g =
      ∑ p : Fin N × Fin N, (goeScale1 N p * g p) • Matrix.symmElementary p.1 p.2 := by
  ext a b
  rw [TauCeti.Probability.gaussianEnsemble_apply]
  simp only [Matrix.sum_apply, ↓reduceIte]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [ite_eq_right (fun h ↦ hab.ne h), ite_eq_left hab]
    rw [Finset.sum_eq_single (a, b)]
    · rw [goeScale1_symmElementary_apply]
      split_ifs with h1 h2 h3
      · exfalso; exact hab.ne h1
      · exfalso; exact hab.ne h1
      · simp
      · exfalso; exact h3 (Or.inl ⟨rfl, rfl⟩)
    · rintro ⟨u, v⟩ _ huv
      rw [goeScale1_symmElementary_apply]
      split_ifs with h1 h2 h3 h4
      · exact (hab.ne (h2.1.trans h2.2.symm)).elim
      · rfl
      · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (huv rfl).elim
        · exact (hab.asymm h3).elim
      · rfl
      · rfl
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single (a, a)]
    · rw [goeScale1_symmElementary_apply]
      split_ifs with h1 h2
      · simp [div_eq_mul_inv]; ring
      · exfalso; exact h2 ⟨rfl, rfl⟩
      · exfalso; exact h1 rfl
      · exfalso; exact h1 rfl
      · exfalso; exact h1 rfl
    · rintro ⟨u, v⟩ _ huv
      rw [goeScale1_symmElementary_apply]
      split_ifs with h1 h2 h3 h4
      · subst h1; exact (huv (Prod.ext h2.1.symm h2.2.symm)).elim
      · rfl
      · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (h1 rfl).elim
      · rfl
      · rfl
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right (fun h ↦ hba.ne' h), ite_eq_right (fun h ↦ hba.not_gt h)]
    rw [Finset.sum_eq_single (b, a)]
    · rw [goeScale1_symmElementary_apply]
      split_ifs with h1 h2 h3
      · exfalso; exact hba.ne h1
      · exfalso; exact hba.ne h1
      · simp
      · exfalso; exact h3 (Or.inr ⟨rfl, rfl⟩)
    · rintro ⟨u, v⟩ _ huv
      rw [goeScale1_symmElementary_apply]
      split_ifs with h1 h2 h3 h4
      · exact (hba.ne' (h2.1.trans h2.2.symm)).elim
      · rfl
      · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hba.asymm h3).elim
        · exact (huv rfl).elim
      · rfl
      · rfl
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

theorem gaussianEnsemble_one_transpose {N : ℕ} (g : Fin N × Fin N → ℝ) :
    (gaussianEnsemble 1 N g)ᵀ = gaussianEnsemble 1 N g := by
  ext i j
  rw [Matrix.transpose_apply, TauCeti.Probability.gaussianEnsemble_apply,
    TauCeti.Probability.gaussianEnsemble_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne, hij.ne', hij, hij.not_gt]
  · simp
  · simp [hji.ne, hji.ne', hji, hji.not_gt]

theorem transpose_inv_gaussianEnsemble_one {N : ℕ} (g : Fin N × Fin N → ℝ) (z : ℂ) :
    ((gaussianEnsemble 1 N g - z • 1)⁻¹)ᵀ = (gaussianEnsemble 1 N g - z • 1)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, gaussianEnsemble_one_transpose]

theorem trace_single_mul {N : ℕ} (i j : Fin N) (A : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.single i j (1 : ℂ) * A).trace = A j i := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem mul_single_apply_right {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k l j b : Fin N) :
    (A * Matrix.single k l (1 : ℂ)) j b = if b = l then A j k else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.single_apply]
  split_ifs with hb
  · subst hb
    rw [Finset.sum_eq_single k]
    · simp
    · intro c _ hc; simp [hc.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hb]

theorem trace_single_mul_single_mul {N : ℕ} (i j k l : Fin N)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.single i j (1 : ℂ) * A * Matrix.single k l (1 : ℂ) * A).trace = A j k * A l i := by
  rw [mul_assoc (Matrix.single i j (1 : ℂ)) A (Matrix.single k l (1 : ℂ)),
    mul_assoc (Matrix.single i j (1 : ℂ)) _ A, trace_single_mul, Matrix.mul_apply]
  simp_rw [mul_single_apply_right]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem trace_symmElementary_self_mul {N : ℕ} (i : Fin N) (A : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.symmElementary i i * A).trace = A i i := by
  rw [Matrix.symmElementary_self, trace_single_mul]

theorem trace_symmElementary_mul {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.symmElementary i j * A).trace = A j i + A i j := by
  rw [Matrix.symmElementary_of_ne hij, Matrix.add_mul, Matrix.trace_add,
    trace_single_mul, trace_single_mul]

theorem trace_symmElementary_self_mul_mul_self_mul {N : ℕ} (i : Fin N)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.symmElementary i i * A * Matrix.symmElementary i i * A).trace = A i i * A i i := by
  rw [Matrix.symmElementary_self, trace_single_mul_single_mul]

theorem trace_symmElementary_mul_mul_mul {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.symmElementary i j * A * Matrix.symmElementary i j * A).trace =
      A j i * A j i + A j j * A i i + A i i * A j j + A i j * A i j := by
  simp only [Matrix.symmElementary_of_ne hij, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
    trace_single_mul_single_mul]
  ring

private lemma sum_fin_prod_split_symm {N : ℕ} (f : Fin N → Fin N → ℂ)
    (hf : ∀ i j, f j i = f i j) :
    ∑ p : Fin N × Fin N, f p.1 p.2 =
      ∑ i : Fin N, f i i +
        2 * ∑ p : Fin N × Fin N, if p.1 < p.2 then f p.1 p.2 else 0 := by
  have h1 : ∑ p : Fin N × Fin N, f p.1 p.2 =
      ∑ p : Fin N × Fin N, (if p.1 = p.2 then f p.1 p.2 else 0) +
      ∑ p : Fin N × Fin N, (if p.1 < p.2 then f p.1 p.2 else 0) +
      ∑ p : Fin N × Fin N, (if p.2 < p.1 then f p.1 p.2 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.ne, hij, hij.not_gt]
    · simp
    · simp [hji.ne', hji.not_gt, hji]
  have hdiag : ∑ p : Fin N × Fin N, (if p.1 = p.2 then f p.1 p.2 else 0) = ∑ i : Fin N, f i i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hswap : ∑ p : Fin N × Fin N, (if p.2 < p.1 then f p.1 p.2 else 0) =
      ∑ p : Fin N × Fin N, (if p.1 < p.2 then f p.1 p.2 else 0) := by
    refine Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ fun ⟨i, j⟩ ↦ ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    by_cases h : j < i
    · simp [h, hf]
    · simp [h]
  rw [h1, hdiag, hswap]
  ring

theorem sum_goeScale1_sq_trace_symmElementary_mul_mul {N : ℕ} (_hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : Aᵀ = A) :
    ∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) *
        (Matrix.symmElementary p.1 p.2 * A * Matrix.symmElementary p.1 p.2 * A).trace =
      ((N : ℂ)⁻¹) * (A.trace ^ 2 + (A * A).trace) := by
  have hAt (i j : Fin N) : A j i = A i j := congr_fun (congr_fun hA i) j
  have hsplit : ∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) *
        (Matrix.symmElementary p.1 p.2 * A * Matrix.symmElementary p.1 p.2 * A).trace =
      ∑ i : Fin N, ((N : ℂ)⁻¹ * (2 * A i i ^ 2)) +
      ∑ p : Fin N × Fin N, (if p.1 < p.2 then
        ((N : ℂ)⁻¹ * (2 * (A p.1 p.2 ^ 2 + A p.1 p.1 * A p.2 p.2))) else 0) := by
    have hd : ∑ i : Fin N, ((N : ℂ)⁻¹ * (2 * A i i ^ 2)) =
        ∑ p : Fin N × Fin N, if p.1 = p.2 then
          ((goeScale1 N p ^ 2 : ℝ) : ℂ) *
            (Matrix.symmElementary p.1 p.2 * A * Matrix.symmElementary p.1 p.2 * A).trace
        else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl, goeScale1_sq_self, trace_symmElementary_self_mul_mul_self_mul]
        push_cast; ring
      · intro j _ hj; rw [ite_eq_right (fun h ↦ hj h.symm)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases lt_trichotomy p.1 p.2 with hij | heq | hji
    · rw [ite_eq_right (fun h ↦ hij.ne h), zero_add, ite_eq_left hij,
        goeScale1_sq_of_lt hij, trace_symmElementary_mul_mul_mul hij.ne, hAt p.2 p.1]
      push_cast; ring
    · simp [heq]
    · rw [ite_eq_right (fun h ↦ hji.ne' h), ite_eq_right (fun h ↦ hji.not_gt h),
        add_zero, goeScale1_eq_zero_of_gt hji]
      simp
  have hLHS : ∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) *
        (Matrix.symmElementary p.1 p.2 * A * Matrix.symmElementary p.1 p.2 * A).trace =
      ((N : ℂ)⁻¹) * (∑ i : Fin N, (2 * A i i ^ 2) +
        2 * ∑ p : Fin N × Fin N, if p.1 < p.2 then
          (A p.1 p.2 ^ 2 + A p.1 p.1 * A p.2 p.2) else 0) := by
    rw [hsplit, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  have hRHS : A.trace ^ 2 + (A * A).trace =
      ∑ i : Fin N, (2 * A i i ^ 2) +
        2 * ∑ p : Fin N × Fin N, if p.1 < p.2 then
          (A p.1 p.2 ^ 2 + A p.1 p.1 * A p.2 p.2) else 0 := by
    let f : Fin N → Fin N → ℂ := fun i j ↦ A i j * A j i + A i i * A j j
    have hf : ∀ i j, f j i = f i j := fun i j ↦ by simp only [f]; ring
    have hsum : ∑ p : Fin N × Fin N, f p.1 p.2 = A.trace ^ 2 + (A * A).trace := by
      simp only [f, Finset.sum_add_distrib, Fintype.sum_prod_type, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, sq]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [add_comm]
    rw [← hsum, sum_fin_prod_split_symm f hf]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [f]; ring
    · congr 1; refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
      split_ifs <;> simp [f, hAt, sq]
  rw [hLHS, hRHS]

theorem sum_goeScale1_sq_trace_symmElementary_mul_mul_trace {N : ℕ} (_hN : 0 < N)
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    ∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) *
        (Matrix.symmElementary p.1 p.2 * A).trace *
        (Matrix.symmElementary p.1 p.2 * B).trace =
      (2 * (N : ℂ)⁻¹) * (A * B).trace := by
  have hAt (i j : Fin N) : A j i = A i j := congr_fun (congr_fun hA i) j
  have hBt (i j : Fin N) : B j i = B i j := congr_fun (congr_fun hB i) j
  have hsplit : ∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) *
        (Matrix.symmElementary p.1 p.2 * A).trace *
        (Matrix.symmElementary p.1 p.2 * B).trace =
      ∑ i : Fin N, ((N : ℂ)⁻¹ * (2 * (A i i * B i i))) +
      ∑ p : Fin N × Fin N, if p.1 < p.2 then
        ((N : ℂ)⁻¹ * (2 * (2 * (A p.1 p.2 * B p.1 p.2)))) else 0 := by
    have hd : ∑ i : Fin N, ((N : ℂ)⁻¹ * (2 * (A i i * B i i))) =
        ∑ p : Fin N × Fin N, if p.1 = p.2 then
          ((goeScale1 N p ^ 2 : ℝ) : ℂ) *
            (Matrix.symmElementary p.1 p.2 * A).trace *
            (Matrix.symmElementary p.1 p.2 * B).trace
        else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl, goeScale1_sq_self, trace_symmElementary_self_mul,
          trace_symmElementary_self_mul]
        push_cast; ring
      · intro j _ hj; rw [ite_eq_right (fun h ↦ hj h.symm)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases lt_trichotomy p.1 p.2 with hij | heq | hji
    · rw [ite_eq_right (fun h ↦ hij.ne h), zero_add, ite_eq_left hij,
        goeScale1_sq_of_lt hij, trace_symmElementary_mul hij.ne,
        trace_symmElementary_mul hij.ne, hAt p.2 p.1, hBt p.2 p.1]
      push_cast; ring
    · simp [heq]
    · rw [ite_eq_right (fun h ↦ hji.ne' h), ite_eq_right (fun h ↦ hji.not_gt h),
        add_zero, goeScale1_eq_zero_of_gt hji]
      simp
  have hLHS : ∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) *
        (Matrix.symmElementary p.1 p.2 * A).trace *
        (Matrix.symmElementary p.1 p.2 * B).trace =
      ((N : ℂ)⁻¹) * (∑ i : Fin N, (2 * (A i i * B i i)) +
        2 * ∑ p : Fin N × Fin N, if p.1 < p.2 then 2 * (A p.1 p.2 * B p.1 p.2) else 0) := by
    rw [hsplit, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  have hRHS : 2 * (A * B).trace =
      ∑ i : Fin N, (2 * (A i i * B i i)) +
        2 * ∑ p : Fin N × Fin N, if p.1 < p.2 then 2 * (A p.1 p.2 * B p.1 p.2) else 0 := by
    let f : Fin N → Fin N → ℂ := fun i j ↦ 2 * (A i j * B j i)
    have hf : ∀ i j, f j i = f i j := fun i j ↦ by simp only [f, hAt, hBt]
    have hsum : ∑ p : Fin N × Fin N, f p.1 p.2 = 2 * (A * B).trace := by
      simp only [f, ← Finset.mul_sum, Fintype.sum_prod_type, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply]
    rw [← hsum, sum_fin_prod_split_symm f hf]
    congr 2
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    split_ifs <;> simp [f, hBt]
  rw [hLHS, ← hRHS]
  ring

/-! ### Matrix Gaussian integration by parts and spectral trace bounds -/

section GaussianIBP

/-- Coordinate-wise Gaussian integration by parts on `(gaussianMatrixMeasure N)` for real
functions. -/
theorem integral_coord_mul_eq_integral_deriv_gaussianMatrixMeasure {N : ℕ} (p : Fin N × Fin N)
    {F F' : (Fin N × Fin N → ℝ) → ℝ}
    (hderiv : ∀ g y, HasDerivAt (fun s : ℝ ↦ F (Function.update g p s))
      (F' (Function.update g p y)) y)
    (hxf : Integrable (fun g ↦ g p * F g) (gaussianMatrixMeasure N))
    (hF' : Integrable F' (gaussianMatrixMeasure N)) :
    ∫ g, g p * F g ∂(gaussianMatrixMeasure N) = ∫ g, F' g ∂(gaussianMatrixMeasure N) := by
  let μ : (Fin N × Fin N) → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hmp := TauCeti.measurePreserving_update_prod_pi μ p
  have hxf' : Integrable (fun g ↦ g p * F g) (Measure.pi μ) := by
    rwa [← gaussianMatrixMeasure_def N]
  have hF'' : Integrable F' (Measure.pi μ) := by
    rwa [← gaussianMatrixMeasure_def N]
  have hxf_prod : Integrable (fun q : (Fin N × Fin N → ℝ) × ℝ ↦
      Function.update q.1 p q.2 p * F (Function.update q.1 p q.2))
      ((Measure.pi μ).prod (gaussianReal 0 1)) :=
    hmp.integrable_comp_of_integrable hxf'
  have hF'_prod : Integrable (fun q : (Fin N × Fin N → ℝ) × ℝ ↦
      F' (Function.update q.1 p q.2))
      ((Measure.pi μ).prod (gaussianReal 0 1)) :=
    hmp.integrable_comp_of_integrable hF''
  have hae_xf : ∀ᵐ g ∂(Measure.pi μ),
      Integrable (fun y : ℝ ↦ y * F (Function.update g p y)) (gaussianReal 0 1) := by
    filter_upwards [hxf_prod.prod_right_ae] with g hg
    simpa only [Function.update_self] using hg
  have hae_F' : ∀ᵐ g ∂(Measure.pi μ),
      Integrable (fun y : ℝ ↦ F' (Function.update g p y)) (gaussianReal 0 1) :=
    hF'_prod.prod_right_ae
  rw [gaussianMatrixMeasure_def N, ← TauCeti.integral_integral_update_pi μ p hxf',
    ← TauCeti.integral_integral_update_pi μ p hF'']
  refine integral_congr_ae ?_
  filter_upwards [hae_xf, hae_F'] with g hg1 hg2
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ F (Function.update g p s)) :=
    fun y ↦ (hderiv g y).differentiableAt
  have hder : deriv (fun s : ℝ ↦ F (update g p s)) =
      fun y ↦ F' (Function.update g p y) :=
    funext fun y ↦ (hderiv g y).deriv
  simpa only [Function.update_self, hder] using
    integral_mul_eq_integral_deriv_gaussianReal (fun s ↦ F (Function.update g p s)) hdiff hg1
      (by simpa only [hder] using hg2)

/-- Complex-valued coordinate-wise Gaussian integration by parts on `(gaussianMatrixMeasure N)`. -/
theorem integral_coord_mul_eq_integral_deriv_gaussianMatrixMeasure_complex {N : ℕ}
    (p : Fin N × Fin N) {F F' : (Fin N × Fin N → ℝ) → ℂ}
    (hderiv : ∀ g y, HasDerivAt (fun s : ℝ ↦ F (Function.update g p s))
      (F' (Function.update g p y)) y)
    (hxf : Integrable (fun g ↦ (g p : ℂ) * F g) (gaussianMatrixMeasure N))
    (hF' : Integrable F' (gaussianMatrixMeasure N)) :
    ∫ g, (g p : ℂ) * F g ∂(gaussianMatrixMeasure N) =
      ∫ g, F' g ∂(gaussianMatrixMeasure N) := by
  have hre_int : Integrable (fun g ↦ g p * (F g).re) (gaussianMatrixMeasure N) := by
    refine (Complex.reCLM.integrable_comp hxf).congr (ae_of_all _ fun g ↦ ?_)
    simp [Complex.reCLM_apply]
  have him_int : Integrable (fun g ↦ g p * (F g).im) (gaussianMatrixMeasure N) := by
    refine (Complex.imCLM.integrable_comp hxf).congr (ae_of_all _ fun g ↦ ?_)
    simp [Complex.imCLM_apply]
  have hF're_int : Integrable (fun g ↦ (F' g).re) (gaussianMatrixMeasure N) :=
    Complex.reCLM.integrable_comp hF'
  have hF'im_int : Integrable (fun g ↦ (F' g).im) (gaussianMatrixMeasure N) :=
    Complex.imCLM.integrable_comp hF'
  have hre : ∫ g, g p * (F g).re ∂(gaussianMatrixMeasure N) =
      ∫ g, (F' g).re ∂(gaussianMatrixMeasure N) :=
    integral_coord_mul_eq_integral_deriv_gaussianMatrixMeasure p
      (fun g y ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hderiv g y)) hre_int hF're_int
  have him : ∫ g, g p * (F g).im ∂(gaussianMatrixMeasure N) =
      ∫ g, (F' g).im ∂(gaussianMatrixMeasure N) :=
    integral_coord_mul_eq_integral_deriv_gaussianMatrixMeasure p
      (fun g y ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hderiv g y)) him_int hF'im_int
  have hLHS : ∫ g, (g p : ℂ) * F g ∂(gaussianMatrixMeasure N) =
      ((∫ g, g p * (F g).re ∂(gaussianMatrixMeasure N) : ℝ) : ℂ) +
        ((∫ g, g p * (F g).im ∂(gaussianMatrixMeasure N) : ℝ) : ℂ) * Complex.I := by
    have hsplit : (fun g ↦ (g p : ℂ) * F g) =
        fun g ↦ ((g p * (F g).re : ℝ) : ℂ) + ((g p * (F g).im : ℝ) : ℂ) * Complex.I := by
      ext g; apply Complex.ext <;> simp
    conv_lhs => rw [hsplit]
    have h1 : Integrable (fun g ↦ ((g p * (F g).re : ℝ) : ℂ)) (gaussianMatrixMeasure N) :=
      Complex.ofRealCLM.integrable_comp hre_int
    have h2 : Integrable (fun g ↦ ((g p * (F g).im : ℝ) : ℂ) * Complex.I)
        (gaussianMatrixMeasure N) :=
      (Complex.ofRealCLM.integrable_comp him_int).mul_const Complex.I
    rw [integral_add h1 h2, integral_mul_const]
    have hc1 : ∫ g, ((g p * (F g).re : ℝ) : ℂ) ∂(gaussianMatrixMeasure N) =
        ((∫ g, g p * (F g).re ∂(gaussianMatrixMeasure N) : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hre_int
    have hc2 : ∫ g, ((g p * (F g).im : ℝ) : ℂ) ∂(gaussianMatrixMeasure N) =
        ((∫ g, g p * (F g).im ∂(gaussianMatrixMeasure N) : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm him_int
    rw [hc1, hc2]
  have hRHS : ∫ g, F' g ∂(gaussianMatrixMeasure N) =
      ((∫ g, (F' g).re ∂(gaussianMatrixMeasure N) : ℝ) : ℂ) +
        ((∫ g, (F' g).im ∂(gaussianMatrixMeasure N) : ℝ) : ℂ) * Complex.I := by
    have hsplit : F' = fun g ↦ (((F' g).re : ℝ) : ℂ) + (((F' g).im : ℝ) : ℂ) * Complex.I := by
      ext g; apply Complex.ext <;> simp
    conv_lhs => rw [hsplit]
    have h1 : Integrable (fun g ↦ (((F' g).re : ℝ) : ℂ)) (gaussianMatrixMeasure N) :=
      Complex.ofRealCLM.integrable_comp hF're_int
    have h2 : Integrable (fun g ↦ (((F' g).im : ℝ) : ℂ) * Complex.I)
        (gaussianMatrixMeasure N) :=
      (Complex.ofRealCLM.integrable_comp hF'im_int).mul_const Complex.I
    rw [integral_add h1 h2, integral_mul_const]
    have hc1 : ∫ g, (((F' g).re : ℝ) : ℂ) ∂(gaussianMatrixMeasure N) =
        ((∫ g, (F' g).re ∂(gaussianMatrixMeasure N) : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hF're_int
    have hc2 : ∫ g, (((F' g).im : ℝ) : ℂ) ∂(gaussianMatrixMeasure N) =
        ((∫ g, (F' g).im ∂(gaussianMatrixMeasure N) : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hF'im_int
    rw [hc1, hc2]
  rw [hLHS, hRHS, hre, him]

end GaussianIBP

section SpectralTraces

private lemma im_inv_ofReal_sub {r : ℝ} {z : ℂ} :
    (((r : ℂ) - z)⁻¹).im = z.im * (‖(r : ℂ) - z‖ ^ 2)⁻¹ := by
  rw [Complex.inv_im, Complex.normSq_eq_norm_sq]
  simp [div_eq_mul_inv]

theorem im_trace_inv_sub_smul_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    ((A - z • 1)⁻¹).trace.im =
      z.im * ∑ j : Fin N, (‖(hA.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹ := by
  rw [hA.trace_inv_sub_smul_one (hA.notMem_spectrum_of_im_ne_zero hz), Complex.im_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact im_inv_ofReal_sub

theorem norm_trace_inv_sq_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) :
    ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹).trace‖ ≤ ((A - z • 1)⁻¹).trace.im / z.im := by
  have hspec := hA.notMem_spectrum_of_im_ne_zero hz.ne'
  conv_lhs =>
    rw [hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hspec, ← map_mul,
      Matrix.diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, one_mul, Matrix.trace_diagonal]
  rw [im_trace_inv_sub_smul_one hA hz.ne', mul_div_cancel_left₀ _ hz.ne']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_inv, ← mul_inv, sq]
  exact le_rfl

theorem norm_trace_inv_cube_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) :
    ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹ * (A - z • 1)⁻¹).trace‖ ≤
      ((A - z • 1)⁻¹).trace.im / z.im ^ 2 := by
  have hspec := hA.notMem_spectrum_of_im_ne_zero hz.ne'
  conv_lhs =>
    rw [hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hspec, ← map_mul, ← map_mul,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, one_mul,
      Matrix.trace_diagonal]
  rw [im_trace_inv_sub_smul_one hA hz.ne']
  have hsum : (z.im * ∑ j : Fin N, (‖(hA.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹) / z.im ^ 2 =
      ∑ j : Fin N, z.im⁻¹ * (‖(hA.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹ := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hz.ne']
  rw [hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hnorm_ge : z.im ≤ ‖(hA.eigenvalues j : ℂ) - z‖ := by
    have h1 : z.im = |((hA.eigenvalues j : ℂ) - z).im| := by
      simp [abs_of_pos hz]
    rw [h1]
    exact Complex.abs_im_le_norm _
  have hinv_le : ‖(hA.eigenvalues j : ℂ) - z‖⁻¹ ≤ z.im⁻¹ := inv_anti₀ hz hnorm_ge
  rw [norm_mul, norm_mul, norm_inv, sq]
  calc ‖((hA.eigenvalues j : ℂ) - z)‖⁻¹ * ‖((hA.eigenvalues j : ℂ) - z)‖⁻¹ *
        ‖((hA.eigenvalues j : ℂ) - z)‖⁻¹
      = ‖((hA.eigenvalues j : ℂ) - z)‖⁻¹ *
          (‖((hA.eigenvalues j : ℂ) - z)‖ * ‖((hA.eigenvalues j : ℂ) - z)‖)⁻¹ := by
          rw [mul_inv, mul_assoc]
    _ ≤ z.im⁻¹ * (‖((hA.eigenvalues j : ℂ) - z)‖ * ‖((hA.eigenvalues j : ℂ) - z)‖)⁻¹ :=
        mul_le_mul_of_nonneg_right hinv_le (by positivity)

theorem norm_trace_inv_mul_conj_sq_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) :
    ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹ᴴ * (A - z • 1)⁻¹ᴴ).trace‖ ≤
      ((A - z • 1)⁻¹).trace.im / z.im ^ 2 := by
  have hspec := hA.notMem_spectrum_of_im_ne_zero hz.ne'
  have hspecc : starRingEnd ℂ z ∉ spectrum ℂ A := by
    refine hA.notMem_spectrum_of_im_ne_zero ?_
    simp [hz.ne']
  conv_lhs =>
    rw [hA.conjTranspose_inv_sub_smul_one,
      hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hspec,
      hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hspecc,
      ← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, one_mul, Matrix.trace_diagonal]
  rw [im_trace_inv_sub_smul_one hA hz.ne']
  have hsum : (z.im * ∑ j : Fin N, (‖(hA.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹) / z.im ^ 2 =
      ∑ j : Fin N, z.im⁻¹ * (‖(hA.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹ := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hz.ne']
  rw [hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hconj : ‖(hA.eigenvalues j : ℂ) - starRingEnd ℂ z‖ = ‖(hA.eigenvalues j : ℂ) - z‖ := by
    have heq : (hA.eigenvalues j : ℂ) - starRingEnd ℂ z =
        starRingEnd ℂ ((hA.eigenvalues j : ℂ) - z) := by simp
    rw [heq, Complex.norm_conj]
  have hnorm_ge : z.im ≤ ‖(hA.eigenvalues j : ℂ) - z‖ := by
    have h1 : z.im = |((hA.eigenvalues j : ℂ) - z).im| := by simp [abs_of_pos hz]
    rw [h1]; exact Complex.abs_im_le_norm _
  have hinv_le : ‖(hA.eigenvalues j : ℂ) - z‖⁻¹ ≤ z.im⁻¹ := inv_anti₀ hz hnorm_ge
  rw [norm_mul, norm_mul, norm_inv, norm_inv, sq]
  have hinv_conj : ‖(hA.eigenvalues j : ℂ) - starRingEnd ℂ z‖⁻¹ =
      ‖(hA.eigenvalues j : ℂ) - z‖⁻¹ := by
    congr 1
  erw [hinv_conj]
  calc ‖((hA.eigenvalues j : ℂ) - z)‖⁻¹ * ‖((hA.eigenvalues j : ℂ) - z)‖⁻¹ *
        ‖((hA.eigenvalues j : ℂ) - z)‖⁻¹
      = ‖((hA.eigenvalues j : ℂ) - z)‖⁻¹ *
          (‖((hA.eigenvalues j : ℂ) - z)‖ * ‖((hA.eigenvalues j : ℂ) - z)‖)⁻¹ := by
          rw [mul_inv, mul_assoc]
    _ ≤ z.im⁻¹ * (‖((hA.eigenvalues j : ℂ) - z)‖ * ‖((hA.eigenvalues j : ℂ) - z)‖)⁻¹ :=
        mul_le_mul_of_nonneg_right hinv_le (by positivity)

end SpectralTraces

end ProbabilityTheory

end
