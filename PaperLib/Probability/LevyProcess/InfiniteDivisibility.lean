/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.LevyProcess.LevyExponent1D
public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
public import PaperLib.Probability.LevyProcess.RealExponentialMoments

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Hilbert-Space Non-Vanishing and Smooth-Kernel 1D Lévy–Khintchine Bridge

Extends the canonical infinite-divisibility theory (`ProbabilityTheory.IsInfinitelyDivisible` from
`PaperLib.Probability.LevyProcess.InfinitelyDivisible`,
`existsUnique_levyTriplet_of_isInfinitelyDivisible` from
`PaperLib.Probability.LevyProcess.LevyKhintchineDecomp`, `ProbabilityTheory.RealLevyTriplet`
from `PaperLib.Probability.LevyProcess.RealExponentialMoments`, and
`ProbabilityTheory.levyExponentReal` from `PaperLib.Probability.LevyProcess.LevyExponent1D`)
in two directions, proved under standard Lean axioms:

1. **Hilbert-space non-vanishing**: `charFun μ t ≠ 0` for any infinitely divisible probability
   measure `μ` on an arbitrary second-countable Borel real inner product space `E` (including
   separable real Hilbert spaces), proved via the doubling bound `1 - ‖φ(2t)‖² ≤ 4(1 - ‖φ(t)‖²)`.
2. **Smooth-kernel 1D bridge**: embedding real 1D smooth-kernel triplets `(γ, σSq, ν)` into
   `LevyTriplet 1` (`levyTripletOfReal`), identifying the resulting 1D pushforward semigroup
   characteristic function (`charFun_map_finOne_levyKhintchineSemigroup`), and deriving the
   existence, characterization, uniqueness, and Gaussian non-triviality witness for
   `levyExponentReal` (`exists_levyTriplet_real_of_isInfinitelyDivisible`,
   `isInfinitelyDivisible_iff_levyExponentReal`,
   `existsUnique_levyTriplet_of_isInfinitelyDivisible_real`).

## Main declarations

* `ProbabilityTheory.charFun_ne_zero_of_isInfinitelyDivisible_hilbert`.
* `ProbabilityTheory.levyTripletOfReal`, `ProbabilityTheory.levyTripletOfReal_drift`,
  `ProbabilityTheory.levyTripletOfReal_cov`, `ProbabilityTheory.levyTripletOfReal_levyMeasure`,
  `ProbabilityTheory.levyKhintchineExponent_levyTripletOfReal`,
  `ProbabilityTheory.charFun_map_finOne_levyKhintchineSemigroup`.
* `ProbabilityTheory.exists_levyTriplet_real_of_isInfinitelyDivisible`,
  `ProbabilityTheory.isInfinitelyDivisible_iff_levyExponentReal`,
  `ProbabilityTheory.existsUnique_levyTriplet_of_isInfinitelyDivisible_real`.
* `ProbabilityTheory.charFun_gaussianReal_eq_levyExponentReal`,
  `ProbabilityTheory.exists_isInfinitelyDivisible_levyExponentReal_nontrivial`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Non-vanishing of infinitely divisible characteristic functions on Hilbert spaces -/

section CharFunNonZero

private lemma integrable_of_norm_le {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℂ} (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

private lemma integrable_real_of_abs_le {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

private lemma one_sub_norm_sq_charFun_eq (ν : Measure E) [IsProbabilityMeasure ν] (t : E) :
    1 - ‖charFun ν t‖ ^ 2 = ∫ p : E × E, (1 - Real.cos ⟪p.1 - p.2, t⟫) ∂(ν.prod ν) := by
  have hintp : Integrable
      (fun p : E × E ↦ Complex.exp (((⟪p.1 - p.2, t⟫ : ℝ) : ℂ) * Complex.I)) (ν.prod ν) :=
    integrable_of_norm_le (by fun_prop) 1 fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le
  have hprod : charFun ν t * starRingEnd ℂ (charFun ν t) =
      ∫ p : E × E, Complex.exp (((⟪p.1 - p.2, t⟫ : ℝ) : ℂ) * Complex.I) ∂(ν.prod ν) := by
    rw [← charFun_neg, charFun_apply, charFun_apply, ← MeasureTheory.integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only; rw [← Complex.exp_add, inner_neg_right, inner_sub_left]; push_cast; ring_nf
  have hnorm_sq : ‖charFun ν t‖ ^ 2 = ∫ p : E × E, Real.cos ⟪p.1 - p.2, t⟫ ∂(ν.prod ν) := by
    rw [← (by rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] :
      (charFun ν t * starRingEnd ℂ (charFun ν t)).re = ‖charFun ν t‖ ^ 2), hprod,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintp]
    exact integral_congr_ae (ae_of_all _ fun p ↦ Complex.exp_ofReal_mul_I_re _)
  rw [integral_sub (integrable_const (1 : ℝ)) (integrable_real_of_abs_le (by fun_prop) 1
    fun _ ↦ Real.abs_cos_le_one _), integral_const, probReal_univ, one_smul, hnorm_sq]

private lemma one_sub_norm_sq_charFun_double_le (ν : Measure E) [IsProbabilityMeasure ν] (t : E) :
    1 - ‖charFun ν ((2 : ℝ) • t)‖ ^ 2 ≤ 4 * (1 - ‖charFun ν t‖ ^ 2) := by
  rw [one_sub_norm_sq_charFun_eq, one_sub_norm_sq_charFun_eq, ← integral_const_mul]
  have hint (s : E) : Integrable (fun p : E × E ↦ 1 - Real.cos ⟪p.1 - p.2, s⟫) (ν.prod ν) :=
    integrable_real_of_abs_le (by fun_prop) 2 fun p ↦ abs_le.mpr
      ⟨by linarith [Real.cos_le_one ⟪p.1 - p.2, s⟫],
       by linarith [Real.neg_one_le_cos ⟪p.1 - p.2, s⟫]⟩
  refine integral_mono (hint ((2 : ℝ) • t)) ((hint t).const_mul 4) (fun p ↦ ?_)
  rw [real_inner_smul_right, Real.cos_two_mul]
  nlinarith [sub_nonneg.mpr (Real.cos_le_one ⟪p.1 - p.2, t⟫), Real.cos_le_one ⟪p.1 - p.2, t⟫]

private lemma exp_neg_two_mul_le_one_sub {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    Real.exp (-2 * ε) ≤ 1 - ε := by
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (2 * ε))
  rw [← Real.exp_add, show 2 * ε + -2 * ε = 0 by ring, Real.exp_zero]
  exact (by nlinarith : (1 : ℝ) ≤ (1 + 2 * ε) * (1 - ε)).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * ε)]) (by linarith))

/-- **Non-vanishing of infinitely divisible characteristic functions** on an arbitrary
second-countable Borel real inner product (or Hilbert) space. -/
theorem charFun_ne_zero_of_isInfinitelyDivisible_hilbert {μ : Measure E}
    (hμ : IsInfinitelyDivisible μ) (t : E) : charFun μ t ≠ 0 := by
  let := hμ.isProbabilityMeasure
  have hdouble : ∀ s : E, charFun μ s ≠ 0 → charFun μ ((2 : ℝ) • s) ≠ 0 := fun s hs ↦ by
    let B : ℝ := 4 * (-Real.log (‖charFun μ s‖ ^ 2))
    have hnorm_pos : 0 < ‖charFun μ s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
    have hB0 : 0 ≤ B := by
      have hlog := Real.log_nonpos hnorm_pos.le
        (by simpa using pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one s) (n := 2))
      dsimp only [B]; linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * B)
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hn; linarith
    obtain ⟨ν, _, hr⟩ := hμ.exists_root hn_pos
    have hpow (u : E) : ‖charFun ν u‖ ^ (2 * n) = ‖charFun μ u‖ ^ 2 := by
      rw [← hr, Measure.charFun_convolutionPower, norm_pow, mul_comm, pow_mul]
    let εs : ℝ := 1 - ‖charFun ν s‖ ^ 2; let ε2 : ℝ := 1 - ‖charFun ν ((2 : ℝ) • s)‖ ^ 2
    have hle_exp : ‖charFun μ s‖ ^ 2 ≤ Real.exp (-(n : ℝ) * εs) := by
      have hp := pow_le_pow_left₀ (by simp only [εs, sub_sub_cancel]; positivity)
        (by linarith [Real.add_one_le_exp (-εs)] : 1 - εs ≤ Real.exp (-εs)) n
      rw [← Real.exp_nat_mul, show (1 - εs) ^ n = ‖charFun μ s‖ ^ 2 by
        simp only [εs, sub_sub_cancel, ← pow_mul, hpow s]] at hp
      exact hp.trans_eq (congrArg Real.exp (by ring))
    have hnε2 : (n : ℝ) * ε2 ≤ B := by
      have hnεs : (n : ℝ) * εs ≤ -Real.log (‖charFun μ s‖ ^ 2) := by
        linarith [(Real.log_le_log hnorm_pos hle_exp).trans_eq (Real.log_exp _)]
      have h2 := one_sub_norm_sq_charFun_double_le ν s; dsimp only [εs, ε2, B] at h2 hnεs ⊢
      linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]
    have hlb : Real.exp (-2 * B) ≤ ‖charFun μ ((2 : ℝ) • s)‖ ^ 2 := by
      have hε20 : 0 ≤ ε2 := sub_nonneg.mpr (by
        simpa using pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one ((2 : ℝ) • s)) (n := 2))
      have hε2_half : ε2 ≤ 1 / 2 := by
        rw [← mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn_pos : (0 : ℝ) < n)]; nlinarith
      have hp := pow_le_pow_left₀ (Real.exp_nonneg _) (exp_neg_two_mul_le_one_sub hε20 hε2_half) n
      rw [← Real.exp_nat_mul] at hp
      exact (Real.exp_le_exp.mpr (by linarith)).trans (hp.trans_eq (by
        simp only [ε2, sub_sub_cancel, ← pow_mul, hpow ((2 : ℝ) • s)]))
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hlb
    exact (Real.exp_pos (-2 * B)).not_ge hlb
  have hpow2 : ∀ (k : ℕ) (s : E), charFun μ s ≠ 0 → charFun μ (((2 : ℝ) ^ k) • s) ≠ 0 := by
    intro k s hs; induction k generalizing s with
    | zero => simpa using hs
    | succ k ih => rw [pow_succ', mul_smul]; exact hdouble _ (ih s hs)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    ((continuous_charFun (μ := μ)).continuousAt (x := 0)) (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖t‖ / δ) (one_lt_two : (1 : ℝ) < 2)
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let s : E := (((2 : ℝ) ^ k)⁻¹) • t
  have hs_ne : charFun μ s ≠ 0 := fun h0 ↦ by
    have hlt := hball (by
      rw [dist_zero_right, show ‖s‖ = ((2 : ℝ) ^ k)⁻¹ * ‖t‖ by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2k.le)],
        inv_mul_lt_iff₀ h2k, ← div_lt_iff₀ hδ]; exact hk)
    rw [h0, dist_zero_left, charFun_zero, probReal_univ, Complex.ofReal_one, norm_one] at hlt
    norm_num at hlt
  simpa [s, smul_smul] using hpow2 k s hs_ne

end CharFunNonZero

/-! ### 2. Smooth-kernel 1D Lévy–Khintchine bridge via `RealLevyTriplet` and `LevyExponent1D` -/

section LevyKhintchine1D

private def fin1ToRealAdd : EuclideanSpace ℝ (Fin 1) →+ ℝ where
  toFun v := v 0
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma measurable_single0 :
    Measurable (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) := by
  rw [show (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) =
      fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x) by ext x i; fin_cases i; simp]
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)).measurable

private lemma measurable_fin1ToReal :
    Measurable (fin1ToRealAdd : EuclideanSpace ℝ (Fin 1) → ℝ) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable

private lemma single0_eq_realEquivEuc1 :
    (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) = realEquivEuc1 := by
  ext x i; fin_cases i; simp

private lemma isLevyMeasure_map_single0 {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsLevyMeasure (ν.map (EuclideanSpace.single (0 : Fin 1))) :=
  ⟨by rw [Measure.map_apply measurable_single0 (measurableSet_singleton 0),
    show (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) ⁻¹' {0} = {0} by
      ext x; exact ⟨fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h,
        fun hx ↦ by subst hx; simp⟩, hν.measure_singleton_zero],
   by rw [lintegral_map (by fun_prop) measurable_single0]
      simpa [PiLp.norm_single, Real.norm_eq_abs, sq_abs] using hν.2⟩

/-- Construct a `LevyTriplet 1` from real 1D smooth-kernel parameters `(γ, σSq, ν)`. -/
def levyTripletOfReal (γ σSq : ℝ) (hσ : 0 ≤ σSq) (ν : Measure ℝ) (hν : IsLevyMeasure ν) :
    LevyTriplet 1 where
  drift := EuclideanSpace.single (0 : Fin 1) γ
  cov := Matrix.of fun _ _ ↦ σSq
  cov_posSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨by ext i j; rfl, fun v ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial]
    nlinarith [sq_nonneg (v 0)]
  levyMeasure := ν.map (EuclideanSpace.single (0 : Fin 1))
  isLevyMeasure := isLevyMeasure_map_single0 hν

/-- Drift coordinate of `levyTripletOfReal`. -/
@[simp] theorem levyTripletOfReal_drift (γ σSq : ℝ) (hσ : 0 ≤ σSq) (ν : Measure ℝ)
    (hν : IsLevyMeasure ν) : (levyTripletOfReal γ σSq hσ ν hν).drift =
    EuclideanSpace.single (0 : Fin 1) γ := by dsimp [levyTripletOfReal]

/-- Covariance matrix of `levyTripletOfReal`. -/
@[simp] theorem levyTripletOfReal_cov (γ σSq : ℝ) (hσ : 0 ≤ σSq) (ν : Measure ℝ)
    (hν : IsLevyMeasure ν) : (levyTripletOfReal γ σSq hσ ν hν).cov =
    Matrix.of fun _ _ ↦ σSq := by dsimp [levyTripletOfReal]

/-- Lévy jump measure of `levyTripletOfReal`. -/
@[simp] theorem levyTripletOfReal_levyMeasure (γ σSq : ℝ) (hσ : 0 ≤ σSq) (ν : Measure ℝ)
    (hν : IsLevyMeasure ν) : (levyTripletOfReal γ σSq hσ ν hν).levyMeasure =
    ν.map (EuclideanSpace.single (0 : Fin 1)) := by dsimp [levyTripletOfReal]

/-- `levyKhintchineExponent (levyTripletOfReal γ σSq hσ ν hν)` at `single 0 t` agrees with
`levyExponentReal γ σSq ν t`. -/
theorem levyKhintchineExponent_levyTripletOfReal (γ σSq : ℝ) (hσ : 0 ≤ σSq) (ν : Measure ℝ)
    (hν : IsLevyMeasure ν) (t : ℝ) : levyKhintchineExponent (levyTripletOfReal γ σSq hσ ν hν)
    (EuclideanSpace.single (0 : Fin 1) t) = levyExponentReal γ σSq ν t := by
  rw [levyKhintchineExponent_def, levyExponentReal_def, levyTripletOfReal_drift,
    levyTripletOfReal_cov, levyTripletOfReal_levyMeasure]
  have hdrift : ⟪EuclideanSpace.single (0 : Fin 1) γ, EuclideanSpace.single (0 : Fin 1) t⟫ =
      γ * t := by rw [EuclideanSpace.inner_single_left, PiLp.single_apply]; simp
  have hcov : (EuclideanSpace.single (0 : Fin 1) t).ofLp ⬝ᵥ
      (Matrix.of fun _ _ : Fin 1 ↦ σSq).mulVec (EuclideanSpace.single (0 : Fin 1) t).ofLp =
      σSq * t ^ 2 := by simp [dotProduct, Matrix.mulVec]; ring
  have hint : ∫ z, levyKhintchineKernel (EuclideanSpace.single (0 : Fin 1) t) z
          ∂(ν.map (EuclideanSpace.single (0 : Fin 1))) = ∫ x, levyKernel1D t x ∂ν := by
    have hcont : Continuous (levyKhintchineKernel (EuclideanSpace.single (0 : Fin 1) t)) := by
      rw [show levyKhintchineKernel (EuclideanSpace.single (0 : Fin 1) t) = fun z ↦
        Complex.exp (((⟪z, EuclideanSpace.single (0 : Fin 1) t⟫ : ℝ) : ℂ) * Complex.I) - 1 -
          (((⟪z, EuclideanSpace.single (0 : Fin 1) t⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I)
        from funext fun z ↦ levyKhintchineKernel_def _ z]
      fun_prop (disch := intro _; positivity)
    rw [integral_map measurable_single0.aemeasurable hcont.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (levyKernel1D_eq_levyKhintchineKernel t x).symm)
  rw [hdrift, hcov, hint]; push_cast; ring

/-- Characteristic function of the coordinate pushforward of `levyKhintchineSemigroup`. -/
theorem charFun_map_finOne_levyKhintchineSemigroup (γ σSq : ℝ) (hσ : 0 ≤ σSq) (ν : Measure ℝ)
    (hν : IsLevyMeasure ν) (s : ℝ≥0) (t : ℝ) :
    charFun ((levyKhintchineSemigroup (levyTripletOfReal γ σSq hσ ν hν) s).map
        (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)) t =
      Complex.exp ((s : ℂ) * levyExponentReal γ σSq ν t) := by
  change charFun ((levyKhintchineSemigroup (levyTripletOfReal γ σSq hσ ν hν) s).map
      fin1ToRealAdd) t = _
  rw [charFun_apply_real, integral_map measurable_fin1ToReal.aemeasurable (by fun_prop)]
  have hcf := charFun_levyKhintchineSemigroup (levyTripletOfReal γ σSq hσ ν hν) s
    (EuclideanSpace.single (0 : Fin 1) t)
  rw [levyKhintchineExponent_levyTripletOfReal] at hcf; rw [← hcf, charFun_apply]
  refine integral_congr_ae (ae_of_all _ fun v ↦ congrArg Complex.exp ?_)
  change (t : ℂ) * (v 0 : ℂ) * Complex.I = _
  rw [EuclideanSpace.inner_single_right]; simp [mul_comm]

/-- **Smooth-kernel 1D Lévy–Khintchine representation**: every infinitely divisible probability
measure `μ` on `ℝ` has characteristic function `exp (levyExponentReal γ σSq ν t)` for some
`γ : ℝ`, `σSq ≥ 0`, and real Lévy measure `ν`. -/
theorem exists_levyTriplet_real_of_isInfinitelyDivisible {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) :
    ∃ (γ σSq : ℝ), 0 ≤ σSq ∧ ∃ ν : Measure ℝ, IsLevyMeasure ν ∧
      ∀ t : ℝ, charFun μ t = Complex.exp (levyExponentReal γ σSq ν t) := by
  let τ : RealLevyTriplet := RealLevyTriplet.ofInfinitelyDivisible hμ
  let γ : ℝ :=
    τ.drift + ∫ x, (x / (1 + x ^ 2) - Set.indicator {y : ℝ | |y| ≤ 1} id x) ∂τ.levyMeasure
  have htri : τ.toLevyTriplet =
      levyTripletOfReal γ τ.var τ.var_nonneg τ.levyMeasure τ.isLevyMeasure := by
    ext1
    · rw [RealLevyTriplet.toLevyTriplet_drift, levyTripletOfReal_drift, single0_eq_realEquivEuc1]
    · simp [RealLevyTriplet.toLevyTriplet_cov, levyTripletOfReal_cov]
    · rw [RealLevyTriplet.toLevyTriplet_levyMeasure, levyTripletOfReal_levyMeasure,
        single0_eq_realEquivEuc1]
  refine ⟨γ, τ.var, τ.var_nonneg, τ.levyMeasure, τ.isLevyMeasure, fun t ↦ ?_⟩
  conv_lhs => rw [RealLevyTriplet.ofInfinitelyDivisible_spec hμ]
  rw [charFun_realLevyMeasure, realLevyExponent_eq_levyKhintchineExponent, htri,
    ← single0_eq_realEquivEuc1, levyKhintchineExponent_levyTripletOfReal]

/-- **Smooth-kernel 1D Lévy–Khintchine characterization**: `μ : Measure ℝ` is infinitely divisible
iff `charFun μ t = Complex.exp (levyExponentReal γ σSq ν t)` for some `γ`, `σSq ≥ 0`, and real
Lévy measure `ν`. -/
theorem isInfinitelyDivisible_iff_levyExponentReal (μ : Measure ℝ) :
    IsInfinitelyDivisible μ ↔ ∃ (γ σSq : ℝ), 0 ≤ σSq ∧ ∃ ν : Measure ℝ, IsLevyMeasure ν ∧
      ∀ t : ℝ, charFun μ t = Complex.exp (levyExponentReal γ σSq ν t) := by
  refine ⟨exists_levyTriplet_real_of_isInfinitelyDivisible, ?_⟩
  rintro ⟨γ, σSq, hσ, ν, hν, hcf⟩
  have hreal1 : μ.real Set.univ = 1 := by
    have h0 : charFun μ 0 = 1 := by simpa using hcf 0
    rw [charFun_zero] at h0; exact_mod_cast h0
  have hne_top : μ Set.univ ≠ ⊤ := fun htop ↦ by
    rw [measureReal_def, htop, ENNReal.toReal_top] at hreal1; norm_num at hreal1
  have _ : IsProbabilityMeasure μ :=
    ⟨by rw [← MeasureTheory.ofReal_measureReal (μ := μ) (s := Set.univ) hne_top, hreal1,
      ENNReal.ofReal_one]⟩
  have heq : μ = (levyKhintchineSemigroup (levyTripletOfReal γ σSq hσ ν hν) 1).map
      fin1ToRealAdd := Measure.ext_of_charFun (funext fun t ↦ by
    have hcoe : (fin1ToRealAdd : EuclideanSpace ℝ (Fin 1) → ℝ) = fun v ↦ v 0 := rfl
    rw [hcf t, hcoe]
    simpa using (charFun_map_finOne_levyKhintchineSemigroup γ σSq hσ ν hν 1 t).symm)
  rw [heq]
  exact (isInfinitelyDivisible_levyKhintchineSemigroup (levyTripletOfReal γ σSq hσ ν hν) 1).map
    fin1ToRealAdd measurable_fin1ToReal

/-- **Uniqueness of the smooth-kernel 1D Lévy–Khintchine triplet** `(γ, σSq, ν)`. -/
theorem existsUnique_levyTriplet_of_isInfinitelyDivisible_real {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) :
    ∃! p : ℝ × ℝ≥0 × Measure ℝ, IsLevyMeasure p.2.2 ∧
      ∀ t : ℝ, charFun μ t = Complex.exp (levyExponentReal p.1 p.2.1 p.2.2 t) := by
  obtain ⟨γ, σSq, hσ, ν, hν, hcf⟩ := exists_levyTriplet_real_of_isInfinitelyDivisible hμ
  refine ⟨⟨γ, ⟨σSq, hσ⟩, ν⟩, ⟨hν, hcf⟩, ?_⟩
  rintro ⟨γ', σ', ν'⟩ ⟨hν', hcf'⟩
  let := hμ.isProbabilityMeasure
  have hlog₁ : PaperLib.Complex.continuousLog (charFun μ) = levyExponentReal γ σSq ν :=
    Complex.continuousLog_eq_of_exp_eq (continuous_levyExponentReal γ σSq hν)
      (fun s ↦ (hcf s).symm) (by simp)
  have hlog₂ : PaperLib.Complex.continuousLog (charFun μ) = levyExponentReal γ' σ' ν' :=
    Complex.continuousLog_eq_of_exp_eq (continuous_levyExponentReal γ' σ' hν')
      (fun s ↦ (hcf' s).symm) (by simp)
  obtain ⟨rfl, hσ_eq, rfl⟩ := eq_of_levyExponentReal_eq hν hν' (hlog₁.symm.trans hlog₂)
  have hσ_nn : (⟨σSq, hσ⟩ : ℝ≥0) = σ' := NNReal.coe_injective hσ_eq
  subst hσ_nn; rfl

end LevyKhintchine1D

/-! ### 3. Smooth-kernel Gaussian non-triviality witness -/

section Witnesses

/-- The characteristic function of `gaussianReal m v` expressed via the smooth-kernel exponent
`levyExponentReal m v 0`. -/
theorem charFun_gaussianReal_eq_levyExponentReal (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    charFun (gaussianReal m v) t = Complex.exp (levyExponentReal m v 0 t) := by
  rw [charFun_gaussianReal, levyExponentReal_def]
  simp only [integral_zero_measure, add_zero]
  congr 1; ring

/-- Non-trivial smooth-kernel witness: `gaussianReal 0 1` is an infinitely divisible probability
measure on `ℝ` distinct from `Measure.dirac 0` and represented by `levyExponentReal 0 1 0`. -/
theorem exists_isInfinitelyDivisible_levyExponentReal_nontrivial :
    ∃ (μ : Measure ℝ) (γ σSq : ℝ), 0 ≤ σSq ∧ ∃ ν : Measure ℝ, IsLevyMeasure ν ∧
      IsInfinitelyDivisible μ ∧ μ ≠ Measure.dirac 0 ∧
      ∀ t : ℝ, charFun μ t = Complex.exp (levyExponentReal γ σSq ν t) := by
  refine ⟨gaussianReal 0 1, 0, 1, zero_le_one, 0, isLevyMeasure_zero, ?_, ?_,
    charFun_gaussianReal_eq_levyExponentReal 0 1⟩
  · exact (isInfinitelyDivisible_iff_levyExponentReal (gaussianReal 0 1)).mpr
      ⟨0, 1, zero_le_one, 0, isLevyMeasure_zero,
        charFun_gaussianReal_eq_levyExponentReal 0 1⟩
  · intro h
    have hre := congrArg (fun m : Measure ℝ ↦ (charFun m 1).re) h
    rw [charFun_gaussianReal, charFun_dirac] at hre
    simp only [Complex.ofReal_one, Complex.ofReal_zero, NNReal.coe_one, mul_zero, zero_mul,
      one_pow, mul_one, zero_sub, inner_zero_left, Complex.exp_zero, Complex.one_re] at hre
    rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num, Complex.exp_ofReal_re] at hre
    exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne hre

end Witnesses

end ProbabilityTheory
