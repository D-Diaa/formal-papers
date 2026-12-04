module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHuntCorollaries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Periodic Demeaned Analytic Signal and Hilbert Phase on the Circle

This module develops, under standard Lean axioms, the demeaned $L^2(\mathrm{AddCircle}\ T)$
analytic signal `analyticSignalL2 f = (f - f̂(0) e_0) + i H̃ f` associated with the periodic
Hilbert transform `circleHilbertTransformL2`, together with its spectral characterization,
relation to the $L^2$ Riesz projection `circleRieszProjL2`, $L^2$-norm bound, and exact action on
pure real harmonics `a₀ + A cos (n θ - φ)` on `AddCircle (2 * π)`.

## Main declarations

* `AddCircle.analyticSignalL2`: the demeaned $L^2$ periodic analytic signal operator.
* `AddCircle.analyticSignalL2_def`: definitional unfolding lemma for `analyticSignalL2`.
* `AddCircle.fourierCoeff_analyticSignalL2`: Fourier coefficients `(2 * f̂(k))` for `k > 0` and
  `0` for `k ≤ 0`.
* `AddCircle.analyticSignalL2_eq_two_smul_rieszProj_sub`: `A f = 2 • (P_+ f - f̂(0) e_0)`.
* `AddCircle.norm_analyticSignalL2_le`: `‖analyticSignalL2 f‖ ≤ 2 * ‖f‖`.
* `AddCircle.analyticSignalL2_fourierLp`: action on `fourierLp 2 k`.
* `AddCircle.fourier_two_pi_coe`, `AddCircle.harmonicCircleMap`,
  `AddCircle.harmonicCircleMap_apply`, `AddCircle.harmonicCircleMap_coe_eq`,
  `AddCircle.harmonicL2`, `AddCircle.harmonicL2_def`, `AddCircle.coeFn_harmonicL2`: pure
  harmonics on `AddCircle (2 * π)`.
* `AddCircle.circleHilbertTransformL2_harmonicL2`, `AddCircle.hilbertTransform_harmonic_coe_eq`:
  action of the periodic Hilbert transform on `harmonicL2 a₀ A n φ` (`n ≥ 1`), yielding
  `A sin (n θ - φ)`.
* `AddCircle.analyticSignalL2_harmonicL2`, `AddCircle.analyticSignal_harmonic_coe_eq`,
  `AddCircle.hilbertPhase_harmonic`: analytic signal `A exp (i (n θ - φ))` and exact Hilbert
  phase recovery via `Complex.arg`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

namespace AddCircle

private lemma eq_of_fourierCoeff_eq_L2 {T : ℝ} [hT : Fact (0 < T)]
    {f g : Lp ℂ 2 (haarAddCircle (T := T))}
    (h : ∀ k : ℤ, fourierCoeff f k = fourierCoeff g k) : f = g :=
  (@fourierBasis T hT).repr.injective <| by ext k; rw [fourierBasis_repr, fourierBasis_repr, h k]

private lemma fourierCoeff_lp_add {T : ℝ} [Fact (0 < T)] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (f g : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (f + g) k = fourierCoeff f k + fourierCoeff g k := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_add f g),
    fourierCoeff.add ((Lp.memLp f).integrable hp.out) ((Lp.memLp g).integrable hp.out),
    Pi.add_apply]

private lemma fourierCoeff_lp_sub {T : ℝ} [Fact (0 < T)] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (f g : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (f - g) k = fourierCoeff f k - fourierCoeff g k := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_sub f g),
    show ⇑f - ⇑g = ⇑f + (-1 : ℂ) • ⇑g by ext; simp [sub_eq_add_neg],
    fourierCoeff.add ((Lp.memLp f).integrable hp.out)
      (((Lp.memLp g).integrable hp.out).smul (-1 : ℂ)),
    Pi.add_apply, fourierCoeff.const_smul, smul_eq_mul]
  ring

private lemma fourierCoeff_lp_smul {T : ℝ} [Fact (0 < T)] {p : ℝ≥0∞}
    (c : ℂ) (f : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (c • f) k = c * fourierCoeff f k := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_smul c f), fourierCoeff.const_smul, smul_eq_mul]

private lemma fourierCoeff_fourierLp_eq {T : ℝ} [Fact (0 < T)] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k j : ℤ) :
    fourierCoeff (fourierLp (T := T) p k) j = Pi.single (M := fun _ : ℤ ↦ ℂ) k 1 j := by
  rw [fourierCoeff_congr_ae (coeFn_fourierLp p k), fourierCoeff_fourier]

private lemma fourierCoeff_lp_zero {T : ℝ} [Fact (0 < T)] {p : ℝ≥0∞} (k : ℤ) :
    fourierCoeff (0 : Lp ℂ p (haarAddCircle (T := T))) k = 0 := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_zero ℂ p (haarAddCircle (T := T)))]
  simp [fourierCoeff]

/-- The demeaned $L^2(\mathrm{AddCircle}\ T)$ **periodic analytic signal**, defined as
`(f - f̂(0) e_0) + i H̃ f`, which doubles strictly positive Fourier modes and annihilates
nonpositive modes. -/
def analyticSignalL2 {T : ℝ} [Fact (0 < T)]
    (f : Lp ℂ 2 (haarAddCircle (T := T))) : Lp ℂ 2 (haarAddCircle (T := T)) :=
  (f - fourierCoeff f 0 • fourierLp 2 0) + Complex.I • circleHilbertTransformL2 f

/-- Definitional unfolding of `analyticSignalL2`. -/
theorem analyticSignalL2_def {T : ℝ} [Fact (0 < T)]
    (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    analyticSignalL2 f =
      (f - fourierCoeff f 0 • fourierLp 2 0) + Complex.I • circleHilbertTransformL2 f := by
  rfl

/-- Fourier coefficients of `analyticSignalL2 f`: `2 * fourierCoeff f k` for `0 < k` and `0` for
`k ≤ 0`. -/
@[simp]
theorem fourierCoeff_analyticSignalL2 {T : ℝ} [Fact (0 < T)]
    (f : Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (analyticSignalL2 f) k = if 0 < k then 2 * fourierCoeff f k else 0 := by
  rw [analyticSignalL2_def, fourierCoeff_lp_add, fourierCoeff_lp_sub, fourierCoeff_lp_smul,
    fourierCoeff_fourierLp_eq, fourierCoeff_lp_smul, fourierCoeff_circleHilbertTransformL2]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk0 : k ≠ 0 := hk.ne
    simp only [not_lt.mpr hk.le, ↓reduceIte, Pi.single_eq_of_ne hk0, mul_zero, sub_zero,
      Int.sign_eq_neg_one_of_neg hk, Int.cast_neg, Int.cast_one]
    have hI : Complex.I * (-Complex.I * -1 * fourierCoeff f k) = -fourierCoeff f k := by
      calc Complex.I * (-Complex.I * -1 * fourierCoeff f k)
          = (Complex.I * Complex.I) * fourierCoeff f k := by ring
        _ = (-1) * fourierCoeff f k := by rw [Complex.I_mul_I]
        _ = -fourierCoeff f k := by ring
    rw [hI, add_neg_cancel]
  · simp
  · have hk0 : k ≠ 0 := hk.ne'
    simp only [hk, ↓reduceIte, Pi.single_eq_of_ne hk0, mul_zero, sub_zero,
      Int.sign_eq_one_of_pos hk, Int.cast_one]
    have hI : Complex.I * (-Complex.I * 1 * fourierCoeff f k) = fourierCoeff f k := by
      calc Complex.I * (-Complex.I * 1 * fourierCoeff f k)
          = -(Complex.I * Complex.I) * fourierCoeff f k := by ring
        _ = -(-1) * fourierCoeff f k := by rw [Complex.I_mul_I]
        _ = fourierCoeff f k := by ring
    rw [hI, two_mul]

/-- Relation between the demeaned analytic signal and the $L^2$ Riesz projection:
`analyticSignalL2 f = 2 • (circleRieszProjL2 f - f̂(0) • fourierLp 2 0)`. -/
theorem analyticSignalL2_eq_two_smul_rieszProj_sub {T : ℝ} [Fact (0 < T)]
    (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    analyticSignalL2 f = (2 : ℂ) • (circleRieszProjL2 f - fourierCoeff f 0 • fourierLp 2 0) :=
  eq_of_fourierCoeff_eq_L2 fun k ↦ by
    rw [fourierCoeff_analyticSignalL2, fourierCoeff_lp_smul, fourierCoeff_lp_sub,
      fourierCoeff_circleRieszProjL2, fourierCoeff_lp_smul, fourierCoeff_fourierLp_eq]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp [not_lt.mpr hk.le, not_le.mpr hk, hk.ne]
    · simp
    · simp [hk, hk.le, hk.ne']

/-- Operator-norm bound `‖analyticSignalL2 f‖ ≤ 2 * ‖f‖`. -/
theorem norm_analyticSignalL2_le {T : ℝ} [Fact (0 < T)]
    (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    ‖analyticSignalL2 f‖ ≤ 2 * ‖f‖ := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [← (@fourierBasis T _).repr.norm_map (analyticSignalL2 f),
    ← (@fourierBasis T _).repr.norm_map f]
  refine lp.norm_le_of_tsum_le h2pos (by positivity) ?_
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _),
    lp.norm_rpow_eq_tsum h2pos ((@fourierBasis T _).repr f), ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_)
    (((@fourierBasis T _).repr (analyticSignalL2 f)).2.summable h2pos)
    ((((@fourierBasis T _).repr f).2.summable h2pos).mul_left _)
  change ‖(@fourierBasis T _).repr (analyticSignalL2 f) k‖ ^ (2 : ℝ≥0∞).toReal ≤
    (2 : ℝ) ^ (2 : ℝ≥0∞).toReal * ‖(@fourierBasis T _).repr f k‖ ^ (2 : ℝ≥0∞).toReal
  rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_analyticSignalL2, ← Real.mul_rpow
    (by norm_num) (norm_nonneg _)]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ h2pos.le
  split_ifs
  · rw [norm_mul, Complex.norm_ofNat]
  · rw [norm_zero]; positivity

/-- Exact action of `analyticSignalL2` on Fourier basis monomials `fourierLp 2 k`. -/
@[simp]
theorem analyticSignalL2_fourierLp {T : ℝ} [Fact (0 < T)] (k : ℤ) :
    analyticSignalL2 (fourierLp (T := T) 2 k) = if 0 < k then (2 : ℂ) • fourierLp 2 k else 0 :=
  eq_of_fourierCoeff_eq_L2 fun j ↦ by
    rw [fourierCoeff_analyticSignalL2]
    by_cases hk : 0 < k
    · simp only [hk, ↓reduceIte, fourierCoeff_lp_smul, fourierCoeff_fourierLp_eq]
      by_cases hjk : j = k
      · subst hjk; simp [hk]
      · simp [hjk]
    · simp only [hk, ↓reduceIte, fourierCoeff_lp_zero, fourierCoeff_fourierLp_eq]
      split_ifs with hj
      · simp [show j ≠ k by omega]
      · rfl

/-- Explicit complex-exponential evaluation of the `k`-th Fourier monomial at
`(θ : AddCircle (2 * π))`. -/
theorem fourier_two_pi_coe (k : ℤ) (θ : ℝ) :
    @fourier (2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Continuous real harmonic `a₀ + A cos (n θ - φ)` packaged on `AddCircle (2 * π)`. -/
def harmonicCircleMap (a₀ A : ℝ) (n : ℕ) (φ : ℝ) : C(AddCircle (2 * Real.pi), ℂ) where
  toFun x := (a₀ : ℂ) +
    ((A : ℂ) / 2 * Complex.exp (-Complex.I * (φ : ℂ))) * @fourier (2 * Real.pi) (n : ℤ) x +
    ((A : ℂ) / 2 * Complex.exp (Complex.I * (φ : ℂ))) * @fourier (2 * Real.pi) (-(n : ℤ)) x
  continuous_toFun := by fun_prop

/-- Pointwise evaluation of `harmonicCircleMap` at any `x : AddCircle (2 * π)`. -/
theorem harmonicCircleMap_apply (a₀ A : ℝ) (n : ℕ) (φ : ℝ) (x : AddCircle (2 * Real.pi)) :
    harmonicCircleMap a₀ A n φ x =
      (a₀ : ℂ) +
        ((A : ℂ) / 2 * Complex.exp (-Complex.I * (φ : ℂ))) *
          @fourier (2 * Real.pi) (n : ℤ) x +
        ((A : ℂ) / 2 * Complex.exp (Complex.I * (φ : ℂ))) *
          @fourier (2 * Real.pi) (-(n : ℤ)) x := by
  rfl

/-- Pointwise evaluation of `harmonicCircleMap` at `(θ : AddCircle (2 * π))`. -/
@[simp, grind =]
theorem harmonicCircleMap_coe_eq (a₀ A : ℝ) (n : ℕ) (φ θ : ℝ) :
    harmonicCircleMap a₀ A n φ (θ : AddCircle (2 * Real.pi)) =
      ((a₀ + A * Real.cos (n * θ - φ) : ℝ) : ℂ) := by
  rw [harmonicCircleMap_apply, fourier_two_pi_coe, fourier_two_pi_coe, Int.cast_neg,
    Int.cast_natCast, mul_assoc ((A : ℂ) / 2), ← Complex.exp_add,
    mul_assoc ((A : ℂ) / 2), ← Complex.exp_add]
  have h1 : -Complex.I * (φ : ℂ) + Complex.I * (n : ℂ) * (θ : ℂ) =
      (((n : ℝ) * θ - φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : Complex.I * (φ : ℂ) + Complex.I * -(n : ℂ) * (θ : ℂ) =
      (-((n : ℝ) * θ - φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- The $L^2(\mathrm{AddCircle}\ (2 * \pi))$ element represented by `harmonicCircleMap a₀ A n φ`. -/
def harmonicL2 (a₀ A : ℝ) (n : ℕ) (φ : ℝ) :
    Lp ℂ 2 (@haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) :=
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  ContinuousMap.toLp 2 (@haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ℂ
    (harmonicCircleMap a₀ A n φ)

/-- Definitional unfolding of `harmonicL2`. -/
theorem harmonicL2_def (a₀ A : ℝ) (n : ℕ) (φ : ℝ) :
    let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    harmonicL2 a₀ A n φ =
      ContinuousMap.toLp 2 (@haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ℂ
        (harmonicCircleMap a₀ A n φ) := by
  rfl

/-- Almost-everywhere evaluation of `harmonicL2`. -/
theorem coeFn_harmonicL2 (a₀ A : ℝ) (n : ℕ) (φ : ℝ) :
    ⇑(harmonicL2 a₀ A n φ) =ᵐ[@haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩]
      harmonicCircleMap a₀ A n φ := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [harmonicL2_def]
  exact ContinuousMap.coeFn_toLp (@haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)
    (harmonicCircleMap a₀ A n φ)

private lemma harmonicL2_eq_linComb (a₀ A : ℝ) (n : ℕ) (φ : ℝ) :
    let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    harmonicL2 a₀ A n φ =
      (a₀ : ℂ) • fourierLp 2 (0 : ℤ) +
        ((A : ℂ) / 2 * Complex.exp (-Complex.I * (φ : ℂ))) • fourierLp 2 (n : ℤ) +
        ((A : ℂ) / 2 * Complex.exp (Complex.I * (φ : ℂ))) • fourierLp 2 (-(n : ℤ)) := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  apply Lp.ext
  filter_upwards [coeFn_harmonicL2 a₀ A n φ,
    Lp.coeFn_add ((a₀ : ℂ) • fourierLp (T := 2 * Real.pi) 2 0 +
      ((A : ℂ) / 2 * Complex.exp (-Complex.I * (φ : ℂ))) • fourierLp 2 (n : ℤ))
      (((A : ℂ) / 2 * Complex.exp (Complex.I * (φ : ℂ))) • fourierLp 2 (-(n : ℤ))),
    Lp.coeFn_add ((a₀ : ℂ) • fourierLp (T := 2 * Real.pi) 2 0)
      (((A : ℂ) / 2 * Complex.exp (-Complex.I * (φ : ℂ))) • fourierLp 2 (n : ℤ)),
    Lp.coeFn_smul (a₀ : ℂ) (fourierLp (T := 2 * Real.pi) 2 0),
    Lp.coeFn_smul ((A : ℂ) / 2 * Complex.exp (-Complex.I * (φ : ℂ)))
      (fourierLp (T := 2 * Real.pi) 2 (n : ℤ)),
    Lp.coeFn_smul ((A : ℂ) / 2 * Complex.exp (Complex.I * (φ : ℂ)))
      (fourierLp (T := 2 * Real.pi) 2 (-(n : ℤ))),
    coeFn_fourierLp (T := 2 * Real.pi) 2 0,
    coeFn_fourierLp (T := 2 * Real.pi) 2 (n : ℤ),
    coeFn_fourierLp (T := 2 * Real.pi) 2 (-(n : ℤ))] with x hx hadd1 hadd2 hs0 hsn hsn' h0 hn hn'
  rw [hx, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hs0, Pi.smul_apply, hsn, Pi.smul_apply,
    hsn', Pi.smul_apply, h0, hn, hn', harmonicCircleMap_apply]
  simp only [smul_eq_mul, fourier_zero, mul_one]

/-- Almost-everywhere evaluation of `circleHilbertTransformL2 (harmonicL2 a₀ A n φ)` (`n ≥ 1`). -/
theorem circleHilbertTransformL2_harmonicL2 (a₀ A : ℝ) {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    ∀ᵐ x ∂(@haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩),
      ⇑(@circleHilbertTransformL2 (2 * Real.pi) ⟨Real.two_pi_pos⟩ (harmonicL2 a₀ A n φ)) x =
        ((A : ℂ) / 2 * (-Complex.I) * Complex.exp (-Complex.I * (φ : ℂ))) *
          @fourier (2 * Real.pi) (n : ℤ) x +
        ((A : ℂ) / 2 * Complex.I * Complex.exp (Complex.I * (φ : ℂ))) *
          @fourier (2 * Real.pi) (-(n : ℤ)) x := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hH : circleHilbertTransformL2 (harmonicL2 a₀ A n φ) =
      ((A : ℂ) / 2 * (-Complex.I) * Complex.exp (-Complex.I * (φ : ℂ))) •
        fourierLp (T := 2 * Real.pi) 2 (n : ℤ) +
      ((A : ℂ) / 2 * Complex.I * Complex.exp (Complex.I * (φ : ℂ))) •
        fourierLp (T := 2 * Real.pi) 2 (-(n : ℤ)) := by
    rw [harmonicL2_eq_linComb, map_add, map_add, map_smul, map_smul, map_smul,
      circleHilbertTransformL2_fourierLp, circleHilbertTransformL2_fourierLp,
      circleHilbertTransformL2_fourierLp]
    have hnpos : (0 : ℤ) < n := by exact_mod_cast hn
    have hnneg : -(n : ℤ) < 0 := by omega
    simp only [Int.sign_zero, Int.cast_zero, mul_zero, zero_smul, smul_zero, zero_add,
      Int.sign_eq_one_of_pos hnpos, Int.cast_one, mul_one,
      Int.sign_eq_neg_one_of_neg hnneg, Int.cast_neg, mul_neg, neg_neg, smul_smul]
    congr 2 <;> ring
  filter_upwards [Lp.coeFn_add
    (((A : ℂ) / 2 * (-Complex.I) * Complex.exp (-Complex.I * (φ : ℂ))) •
      fourierLp (T := 2 * Real.pi) 2 (n : ℤ))
    (((A : ℂ) / 2 * Complex.I * Complex.exp (Complex.I * (φ : ℂ))) •
      fourierLp (T := 2 * Real.pi) 2 (-(n : ℤ))),
    Lp.coeFn_smul ((A : ℂ) / 2 * (-Complex.I) * Complex.exp (-Complex.I * (φ : ℂ)))
      (fourierLp (T := 2 * Real.pi) 2 (n : ℤ)),
    Lp.coeFn_smul ((A : ℂ) / 2 * Complex.I * Complex.exp (Complex.I * (φ : ℂ)))
      (fourierLp (T := 2 * Real.pi) 2 (-(n : ℤ))),
    coeFn_fourierLp (T := 2 * Real.pi) 2 (n : ℤ),
    coeFn_fourierLp (T := 2 * Real.pi) 2 (-(n : ℤ))] with x hadd hs1 hs2 hf1 hf2
  rw [hH, hadd, Pi.add_apply, hs1, Pi.smul_apply, hs2, Pi.smul_apply, hf1, hf2, smul_eq_mul,
    smul_eq_mul]

/-- Pointwise evaluation of the Hilbert-transformed harmonic at `(θ : AddCircle (2 * π))`:
it equals `A sin (n θ - φ)`. -/
theorem hilbertTransform_harmonic_coe_eq (A : ℝ) (n : ℕ) (φ θ : ℝ) :
    ((A : ℂ) / 2 * (-Complex.I) * Complex.exp (-Complex.I * (φ : ℂ))) *
        @fourier (2 * Real.pi) (n : ℤ) (θ : AddCircle (2 * Real.pi)) +
      ((A : ℂ) / 2 * Complex.I * Complex.exp (Complex.I * (φ : ℂ))) *
        @fourier (2 * Real.pi) (-(n : ℤ)) (θ : AddCircle (2 * Real.pi)) =
      ((A * Real.sin (n * θ - φ) : ℝ) : ℂ) := by
  rw [fourier_two_pi_coe, fourier_two_pi_coe, Int.cast_neg, Int.cast_natCast,
    mul_assoc ((A : ℂ) / 2 * (-Complex.I)), ← Complex.exp_add,
    mul_assoc ((A : ℂ) / 2 * Complex.I), ← Complex.exp_add]
  have h1 : -Complex.I * (φ : ℂ) + Complex.I * (n : ℂ) * (θ : ℂ) =
      (((n : ℝ) * θ - φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : Complex.I * (φ : ℂ) + Complex.I * -(n : ℂ) * (θ : ℂ) =
      (-((n : ℝ) * θ - φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  calc (A : ℂ) / 2 * (-Complex.I) *
        (Complex.cos ((n : ℂ) * (θ : ℂ) - (φ : ℂ)) +
          Complex.sin ((n : ℂ) * (θ : ℂ) - (φ : ℂ)) * Complex.I) +
      (A : ℂ) / 2 * Complex.I *
        (Complex.cos ((n : ℂ) * (θ : ℂ) - (φ : ℂ)) +
          -Complex.sin ((n : ℂ) * (θ : ℂ) - (φ : ℂ)) * Complex.I)
      = (A : ℂ) * Complex.sin ((n : ℂ) * (θ : ℂ) - (φ : ℂ)) * (-(Complex.I * Complex.I)) := by
        ring
    _ = (A : ℂ) * Complex.sin ((n : ℂ) * (θ : ℂ) - (φ : ℂ)) := by
        rw [Complex.I_mul_I]; ring

/-- Analytic signal of a pure harmonic `harmonicL2 a₀ A n φ` (`n ≥ 1`):
`analyticSignalL2 (harmonicL2 a₀ A n φ) = (A * exp (-i φ)) • fourierLp 2 n`. -/
theorem analyticSignalL2_harmonicL2 (a₀ A : ℝ) {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    analyticSignalL2 (harmonicL2 a₀ A n φ) =
      ((A : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) •
        fourierLp (T := 2 * Real.pi) 2 (n : ℤ) := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hnpos : (0 : ℤ) < n := by exact_mod_cast hn
  have hnneg : ¬(0 : ℤ) < -(n : ℤ) := by omega
  have hA : analyticSignalL2 (harmonicL2 a₀ A n φ) =
      (a₀ : ℂ) • analyticSignalL2 (fourierLp (T := 2 * Real.pi) 2 0) +
        ((A : ℂ) / 2 * Complex.exp (-Complex.I * (φ : ℂ))) •
          analyticSignalL2 (fourierLp (T := 2 * Real.pi) 2 (n : ℤ)) +
        ((A : ℂ) / 2 * Complex.exp (Complex.I * (φ : ℂ))) •
          analyticSignalL2 (fourierLp (T := 2 * Real.pi) 2 (-(n : ℤ))) := by
    rw [harmonicL2_eq_linComb]
    refine eq_of_fourierCoeff_eq_L2 fun k ↦ ?_
    simp only [fourierCoeff_analyticSignalL2, fourierCoeff_lp_add, fourierCoeff_lp_smul,
      fourierCoeff_fourierLp_eq]
    split_ifs <;> ring
  rw [hA, analyticSignalL2_fourierLp, analyticSignalL2_fourierLp, analyticSignalL2_fourierLp]
  simp only [lt_irrefl, ↓reduceIte, smul_zero, hnpos, hnneg, zero_add, add_zero, smul_smul]
  congr 1; ring

/-- Pointwise evaluation of the harmonic analytic signal at `(θ : AddCircle (2 * π))`:
it equals `A exp (i (n θ - φ))`. -/
theorem analyticSignal_harmonic_coe_eq (A : ℝ) (n : ℕ) (φ θ : ℝ) :
    ((A : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) *
        @fourier (2 * Real.pi) (n : ℤ) (θ : AddCircle (2 * Real.pi)) =
      (A : ℂ) * Complex.exp (Complex.I * ((n * θ - φ : ℝ) : ℂ)) := by
  rw [fourier_two_pi_coe, Int.cast_natCast, mul_assoc, ← Complex.exp_add]
  push_cast
  congr 2; ring

/-- **Hilbert phase recovery** for a pure harmonic of positive amplitude `A > 0` when the
instantaneous phase `θ - θ₀` lies in the principal branch `(-π, π]`. -/
theorem hilbertPhase_harmonic {A : ℝ} (hA : 0 < A) {θ θ₀ : ℝ}
    (hmem : θ - θ₀ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg ((A : ℂ) * Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ))) = θ - θ₀ := by
  rw [mul_comm Complex.I ((θ - θ₀ : ℝ) : ℂ), Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hA hmem

end AddCircle
