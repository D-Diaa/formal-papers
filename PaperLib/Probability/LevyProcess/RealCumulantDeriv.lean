module

public import PaperLib.Probability.LevyProcess.RealExponentialMoments
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Cumulant Derivatives and Exponential-Moment Transfer for 1D Infinitely Divisible Laws

Develops real-variable cumulant differentiation, convolution-based weight transfer, and quadratic
and weighted exponential Lévy-measure integrability for one-dimensional infinitely divisible
probability distributions on $\mathbb{R}$ relative to `ProbabilityTheory.RealLevyTriplet`:

1. **Characteristic-exponent bound and canonical triplet evaluations**: proves the second-order
   Fourier remainder bound `norm_cexp_mul_I_sub_one_sub_le_half_sq`, the direct characteristic
   function representation `charFun_eq_exp_realLevyExponent`, infinite divisibility of
   `gaussianReal` and `compoundPoissonSemigroup` on $\mathbb{R}$, and exact evaluations of
   `RealLevyTriplet.ofInfinitelyDivisible`.
2. **Convolution weight transfer and weighted Lévy integrability**: establishes the general
   submultiplicative/subadditive weight-transfer theorem
   `lintegral_levyMeasure_restrict_lt_top_of_conv` and deduces
   `integrable_exp_abs_levyMeasure_restrict`, `integrable_sq_levyMeasure`,
   `integrable_sq_levyMeasure_Iic`, `integrable_sq_mul_exp_levyMeasure_Ioi`,
   `integrable_abs_mul_exp_levyMeasure_restrict`, and `integrable_realLevyExpKernel` from a
   two-sided exponential moment $\int e^{B|x|}\,\mathrm{d}\nu$.
3. **Closed-interval CGF identity and cumulant derivatives**: derives `cgf_eq_realLevyExp` on
   $[-B, B]$ from `RealExponentialMoments` and differentiates under the integral sign over
   $\mathbb{R}$ to obtain `deriv_cgf_eq_realLevy` on $(-B, B)$ and
   `iteratedDeriv_two_cgf_zero_eq_realLevy` at $0$.

All results hold under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.norm_cexp_mul_I_sub_one_sub_le_half_sq`,
  `ProbabilityTheory.charFun_eq_exp_realLevyExponent`,
  `ProbabilityTheory.IsInfinitelyDivisible.gaussianReal`,
  `ProbabilityTheory.realLevyTriplet_ofInfinitelyDivisible_gaussianReal`,
  `ProbabilityTheory.IsInfinitelyDivisible.compoundPoissonSemigroup`,
  `ProbabilityTheory.realLevyTriplet_ofInfinitelyDivisible_compoundPoisson`.
* `ProbabilityTheory.lintegral_levyMeasure_restrict_lt_top_of_conv`,
  `ProbabilityTheory.integrable_exp_abs_levyMeasure_restrict`,
  `ProbabilityTheory.integrable_sq_levyMeasure`,
  `ProbabilityTheory.integrable_sq_levyMeasure_Iic`,
  `ProbabilityTheory.integrable_sq_mul_exp_levyMeasure_Ioi`,
  `ProbabilityTheory.integrable_abs_mul_exp_levyMeasure_restrict`,
  `ProbabilityTheory.integrable_realLevyExpKernel`.
* `ProbabilityTheory.cgf_eq_realLevyExp`,
  `ProbabilityTheory.deriv_cgf_eq_realLevy`,
  `ProbabilityTheory.iteratedDeriv_two_cgf_zero_eq_realLevy`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Elementary exponential bounds and canonical triplet evaluations -/

section TripletEvaluations

private lemma one_lt_abs_of_notMem_Icc {u : ℝ} (hu : u ∉ Set.Icc (-1 : ℝ) 1) : 1 < |u| :=
  not_le.mp fun h ↦ hu (abs_le.mp h)

private lemma set_abs_le_one_eq_Icc : {y : ℝ | |y| ≤ (1 : ℝ)} = Set.Icc (-1 : ℝ) 1 := by
  ext y; exact abs_le (a := y) (b := 1)

private lemma integral_cexp_mul_const (w : ℂ) (a b : ℝ) :
    ∫ t in a..b, w * Complex.exp ((t : ℂ) * w) =
      Complex.exp ((b : ℂ) * w) - Complex.exp ((a : ℂ) * w) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ Complex.exp ((t : ℂ) * w))
    (fun t _ ↦ by
      have hd := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).cexp
      exact hd.congr_deriv (by simp [mul_comm]))
    ((by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable _ _)]

private lemma abs_exp_sub_one_le (x : ℝ) {R : ℝ} (hx : |x| ≤ R) :
    |Real.exp x - 1| ≤ Real.exp R * |x| := by
  have hftc : ∫ t in (0 : ℝ)..1, x * Real.exp (t * x) = Real.exp x - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Real.exp (t * x))
      (fun t _ ↦ (((hasDerivAt_id t).mul_const x).exp).congr_deriv (by simp [mul_comm]))
      ((by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable _ _)]
    simp
  rw [← Real.norm_eq_abs, ← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := Real.exp R * |x|) fun t ht ↦ ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm |x|]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg x)
  exact (le_abs_self (t * x)).trans <| by
    rw [abs_mul, abs_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (abs_nonneg x) ht.2).trans hx

private lemma abs_exp_sub_one_sub_id_le_bound (x : ℝ) {R : ℝ} (hx : |x| ≤ R) :
    |Real.exp x - 1 - x| ≤ Real.exp R * x ^ 2 := by
  have hftc : ∫ t in (0 : ℝ)..1, x * (Real.exp (t * x) - 1) = Real.exp x - 1 - x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Real.exp (t * x) - t * x)
      (fun t _ ↦ by
        have h1 := ((hasDerivAt_id t).mul_const x).exp
        have h2 := (hasDerivAt_id t).mul_const x
        exact (h1.sub h2).congr_deriv (by simp [mul_comm, mul_sub]))
      ((by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable _ _)]
    simp; ring
  rw [← Real.norm_eq_abs, ← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := Real.exp R * x ^ 2) fun t ht ↦ ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at ht
  have htx : |t * x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (abs_nonneg x) ht.2
  rw [Real.norm_eq_abs, abs_mul]
  calc |x| * |Real.exp (t * x) - 1|
      ≤ |x| * (Real.exp R * |t * x|) :=
        mul_le_mul_of_nonneg_left (abs_exp_sub_one_le _ (htx.trans hx)) (abs_nonneg x)
    _ ≤ |x| * (Real.exp R * |x|) := by gcongr
    _ = Real.exp R * x ^ 2 := by rw [← mul_assoc, mul_comm |x|, mul_assoc, ← sq, sq_abs]

/-- Second-order Taylor remainder bound $|e^{i\theta} - 1 - i\theta| \le \theta^2 / 2$ for
$\theta \in \mathbb{R}$. -/
theorem norm_cexp_mul_I_sub_one_sub_le_half_sq (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ θ ^ 2 / 2 := by
  have h1 : ∀ s : ℝ, ‖Complex.exp ((s : ℂ) * Complex.I) - 1‖ ≤ |s| := fun s ↦ by
    have hftc := integral_cexp_mul_const Complex.I 0 s
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
    rw [← hftc]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := 0) (b := s)
      fun t _ ↦ ?_).trans_eq (by simp)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hftc2 : ∫ s in (0 : ℝ)..θ, Complex.I * (Complex.exp ((s : ℂ) * Complex.I) - 1) =
      Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I) - (s : ℂ) * Complex.I)
      (fun s _ ↦ by
        have hd1 := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).cexp
        have hd2 := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
        exact (hd1.sub hd2).congr_deriv (by simp [mul_comm, mul_sub]))
      ((by fun_prop : Continuous fun s : ℝ ↦ _).intervalIntegrable _ _)]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero]; ring
  rw [← hftc2]
  have hint_norm : ‖∫ s in (0 : ℝ)..θ, Complex.I * (Complex.exp ((s : ℂ) * Complex.I) - 1)‖ ≤
      |∫ s in (0 : ℝ)..θ, (|s|)| :=
    (intervalIntegral.norm_integral_le_abs_integral_norm).trans <| by
      rcases le_total 0 θ with hθ | hθ
      · have hpos1 :
            0 ≤ ∫ s in (0 : ℝ)..θ, ‖Complex.I * (Complex.exp ((s : ℂ) * Complex.I) - 1)‖ :=
          intervalIntegral.integral_nonneg hθ fun s _ ↦ norm_nonneg _
        have hpos2 : 0 ≤ ∫ s in (0 : ℝ)..θ, |s| :=
          intervalIntegral.integral_nonneg hθ fun s _ ↦ abs_nonneg _
        rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]
        exact intervalIntegral.integral_mono_on hθ
          ((by fun_prop : Continuous fun s : ℝ ↦ _).intervalIntegrable _ _)
          (Continuous.intervalIntegrable continuous_abs _ _)
          fun s _ ↦ by rw [norm_mul, Complex.norm_I, one_mul]; exact h1 s
      · rw [intervalIntegral.integral_symm θ 0, intervalIntegral.integral_symm θ 0,
          abs_neg, abs_neg]
        have hpos1 :
            0 ≤ ∫ s in θ..(0 : ℝ), ‖Complex.I * (Complex.exp ((s : ℂ) * Complex.I) - 1)‖ :=
          intervalIntegral.integral_nonneg hθ fun s _ ↦ norm_nonneg _
        have hpos2 : 0 ≤ ∫ s in θ..(0 : ℝ), |s| :=
          intervalIntegral.integral_nonneg hθ fun s _ ↦ abs_nonneg _
        rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]
        exact intervalIntegral.integral_mono_on hθ
          ((by fun_prop : Continuous fun s : ℝ ↦ _).intervalIntegrable _ _)
          (Continuous.intervalIntegrable continuous_abs _ _)
          fun s _ ↦ by rw [norm_mul, Complex.norm_I, one_mul]; exact h1 s
  have hint_abs : |∫ s in (0 : ℝ)..θ, (|s|)| = θ ^ 2 / 2 := by
    rcases le_total 0 θ with hθ | hθ
    · rw [intervalIntegral.integral_congr fun s hs ↦
          abs_of_nonneg (by rw [Set.uIcc_of_le hθ] at hs; exact hs.1)]
      simp [integral_id, abs_of_nonneg (by positivity : 0 ≤ θ ^ 2 / 2)]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr fun s hs ↦
          abs_of_nonpos (by rw [Set.uIcc_of_le hθ] at hs; exact hs.2),
        intervalIntegral.integral_neg, abs_neg, abs_neg]
      have hval : ∫ x in θ..(0 : ℝ), x = -(θ ^ 2 / 2) := by
        rw [integral_id]; ring
      rw [hval, abs_neg, abs_of_nonneg (by positivity : 0 ≤ θ ^ 2 / 2)]
  exact hint_norm.trans_eq hint_abs

/-- Characteristic function formula for an infinitely divisible measure on $\mathbb{R}$ in terms
of `realLevyExponent` and `RealLevyTriplet.ofInfinitelyDivisible`. -/
theorem charFun_eq_exp_realLevyExponent {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν) (t : ℝ) :
    charFun ν t = Complex.exp (realLevyExponent (RealLevyTriplet.ofInfinitelyDivisible hν) t) := by
  conv_lhs => rw [RealLevyTriplet.ofInfinitelyDivisible_spec hν]
  exact charFun_realLevyMeasure _ t

/-- Every real Gaussian measure `gaussianReal m v` is infinitely divisible. -/
theorem IsInfinitelyDivisible.gaussianReal (m : ℝ) (v : ℝ≥0) :
    IsInfinitelyDivisible (ProbabilityTheory.gaussianReal m v) := by
  have h := realLevyMeasure_gaussian ⟨m, v, v.coe_nonneg, 0, isLevyMeasure_zero⟩ rfl
  simpa [h] using
    isInfinitelyDivisible_realLevyMeasure ⟨m, v, v.coe_nonneg, 0, isLevyMeasure_zero⟩

/-- Exact evaluation of `RealLevyTriplet.ofInfinitelyDivisible` on a real Gaussian measure
`gaussianReal m v`. -/
theorem realLevyTriplet_ofInfinitelyDivisible_gaussianReal (m : ℝ) (v : ℝ≥0) :
    RealLevyTriplet.ofInfinitelyDivisible (IsInfinitelyDivisible.gaussianReal m v) =
      ⟨m, v, v.coe_nonneg, 0, isLevyMeasure_zero⟩ := by
  refine RealLevyTriplet.ofInfinitelyDivisible_eq _ ?_
  simpa using (realLevyMeasure_gaussian ⟨m, v, v.coe_nonneg, 0, isLevyMeasure_zero⟩ rfl).symm

/-- Every finite-intensity compound Poisson marginal `compoundPoissonSemigroup πf t` on
$\mathbb{R}$ is infinitely divisible. -/
theorem IsInfinitelyDivisible.compoundPoissonSemigroup (πf : Measure ℝ) [IsFiniteMeasure πf]
    (t : ℝ≥0) : IsInfinitelyDivisible (ProbabilityTheory.compoundPoissonSemigroup πf t) :=
  (isConvSemigroup_compoundPoissonSemigroup πf).isInfinitelyDivisible t

/-- Exact evaluation of `RealLevyTriplet.ofInfinitelyDivisible` on a unit-time compound Poisson
law `compoundPoissonSemigroup πf 1` whose jump intensity has no atom at zero. -/
theorem realLevyTriplet_ofInfinitelyDivisible_compoundPoisson (πf : Measure ℝ)
    [IsFiniteMeasure πf] (h0 : πf {0} = 0) :
    RealLevyTriplet.ofInfinitelyDivisible
        (IsInfinitelyDivisible.compoundPoissonSemigroup πf 1) =
      ⟨∫ u in Set.Icc (-1 : ℝ) 1, u ∂πf, 0, le_rfl, πf,
        isLevyMeasure_of_isFiniteMeasure h0⟩ := by
  let τ : RealLevyTriplet :=
    ⟨∫ u in Set.Icc (-1 : ℝ) 1, u ∂πf, 0, le_rfl, πf, isLevyMeasure_of_isFiniteMeasure h0⟩
  refine RealLevyTriplet.ofInfinitelyDivisible_eq _ ?_
  have hshift := realLevyMeasure_compoundPoisson_shift τ h0 0 rfl rfl
    (by simp [τ, set_abs_le_one_eq_Icc])
  have hid : (fun x : ℝ ↦ (0 : ℝ) + x) = id := funext zero_add
  rw [hid, Measure.map_id] at hshift
  exact hshift.symm

end TripletEvaluations

/-! ### Convolution weight transfer and weighted Lévy-measure integrability -/

section ExponentialMoments

/-- Convolution-decomposition transfer: any measurable weight $w : \mathbb{R} \to [0, \infty]$
with $\int w\,\mathrm{d}\nu < \infty$ satisfying $w(x) \le C_1(M) w(x + y) + C_0(M)$ whenever
$|y| \le M$ satisfies $\int_{\{|u| \ge 1\}} w(u)\,\mathrm{d}\pi(u) < \infty$. -/
theorem lintegral_levyMeasure_restrict_lt_top_of_conv
    {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν) {w : ℝ → ℝ≥0∞} (hwm : Measurable w)
    (hw_int : ∫⁻ z, w z ∂ν < ⊤)
    (hw_bound : ∀ M : ℝ, 0 ≤ M → ∃ C₁ C₀ : ℝ≥0∞, C₁ ≠ ⊤ ∧ C₀ ≠ ⊤ ∧
      ∀ x y : ℝ, |y| ≤ M → w x ≤ C₁ * w (x + y) + C₀) :
    ∫⁻ u in {u : ℝ | 1 ≤ |u|}, w u ∂(RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure < ⊤ := by
  have hν_prob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  set τ := RealLevyTriplet.ofInfinitelyDivisible hν
  set σ₁ := τ.toLevyTriplet
  let fHom : EuclideanSpace ℝ (Fin 1) →+ ℝ := realEquivEuc1.symm.toLinearEquiv.toAddMonoidHom
  have hfm : Measurable fHom := realEquivEuc1.symm.continuous.measurable
  have hfin_big₁ : IsFiniteMeasure (bigJumpMeasure σ₁.levyMeasure 1) :=
    isFiniteMeasure_bigJumpMeasure σ₁.isLevyMeasure zero_lt_one
  set π_big : Measure ℝ := (bigJumpMeasure σ₁.levyMeasure 1).map fHom
  set μ_big : Measure ℝ := (compoundPoissonSemigroup (bigJumpMeasure σ₁.levyMeasure 1) 1).map fHom
  set μ_small : Measure ℝ := (levyKhintchineSemigroup (σ₁.smallJump 1) 1).map fHom
  have hν_eq : ν = μ_big ∗ μ_small := by
    have h1 : ν = (levyKhintchineSemigroup σ₁ 1).map fHom :=
      (RealLevyTriplet.ofInfinitelyDivisible_spec hν).trans (realLevyMeasure_def τ)
    rw [h1, levyKhintchineSemigroup_eq_conv_bigJump σ₁ zero_lt_one 1]
    exact Measure.map_conv_addMonoidHom fHom hfm
  have hfin_πbig : IsFiniteMeasure π_big := Measure.isFiniteMeasure_map _ _
  have hprob_μbig : IsProbabilityMeasure μ_big :=
    (Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).mpr inferInstance
  have hprob_μsmall : IsProbabilityMeasure μ_small :=
    (Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).mpr inferInstance
  have hμbig_cp : μ_big = compoundPoissonSemigroup π_big 1 := by
    dsimp only [μ_big, π_big]
    rw [compoundPoissonSemigroup_def, compoundPoissonSemigroup_def]
    have hcond : (ProbabilityTheory.cond (bigJumpMeasure σ₁.levyMeasure 1) Set.univ).map fHom =
        ProbabilityTheory.cond π_big Set.univ := by
      ext s hs
      rw [Measure.map_apply hfm hs,
        ProbabilityTheory.cond_apply MeasurableSet.univ π_big s,
        ProbabilityTheory.cond_apply MeasurableSet.univ (bigJumpMeasure σ₁.levyMeasure 1)
          (fHom ⁻¹' s), Set.univ_inter, Set.univ_inter]
      dsimp only [π_big]
      rw [Measure.map_apply hfm hs, Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ]
    rw [← hcond, TauCeti.Probability.map_compoundPoissonMeasure _ _ fHom hfm]
    congr 2
    rw [Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ]
  obtain ⟨N, hN_pos⟩ : ∃ N : ℕ, 0 < μ_small (Set.Icc (-(N : ℝ)) N) := by
    by_contra hall; push Not at hall
    have huniv : (Set.univ : Set ℝ) = ⋃ N : ℕ, Set.Icc (-(N : ℝ)) N := by
      ext y; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Icc, true_iff]
      obtain ⟨N, hN⟩ := exists_nat_ge |y|
      exact ⟨N, by linarith [neg_le_abs y], by linarith [le_abs_self y]⟩
    have h1 : (1 : ℝ≥0∞) = 0 := by
      rw [← measure_univ (μ := μ_small), huniv]
      exact measure_iUnion_null fun N ↦ le_antisymm (hall N) bot_le
    norm_num at h1
  set s : Set ℝ := Set.Icc (-(N : ℝ)) N
  obtain ⟨C₁, C₀, hC₁, hC₀, hbd⟩ := hw_bound (N : ℝ) (Nat.cast_nonneg N)
  have hstep : ∀ x : ℝ, μ_small s * w x ≤
      C₁ * (∫⁻ y, w (x + y) ∂μ_small) + C₀ * μ_small s := fun x ↦ by
    calc μ_small s * w x = ∫⁻ _ in s, w x ∂μ_small := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in s, (C₁ * w (x + y) + C₀) ∂μ_small :=
          setLIntegral_mono_ae
            ((hwm.comp (measurable_const_add x)).const_mul C₁ |>.add_const C₀ |>.aemeasurable)
            (ae_of_all _ fun y hy ↦ hbd x y (abs_le.mpr hy))
      _ ≤ (∫⁻ y, C₁ * w (x + y) ∂μ_small) + ∫⁻ _ in s, C₀ ∂μ_small := by
          rw [lintegral_add_right _ measurable_const]
          exact add_le_add (setLIntegral_le_lintegral _ _) le_rfl
      _ = C₁ * (∫⁻ y, w (x + y) ∂μ_small) + C₀ * μ_small s := by
          rw [lintegral_const_mul C₁ (f := fun y ↦ w (x + y)) (by fun_prop), setLIntegral_const,
            mul_comm C₀]
  have hμbig_lt : ∫⁻ x, w x ∂μ_big < ⊤ := by
    have h1 : μ_small s * ∫⁻ x, w x ∂μ_big ≤ C₁ * (∫⁻ z, w z ∂ν) + C₀ * μ_small s := by
      rw [← lintegral_const_mul _ hwm, hν_eq, Measure.lintegral_conv hwm]
      calc ∫⁻ x, μ_small s * w x ∂μ_big
          ≤ ∫⁻ x, (C₁ * (∫⁻ y, w (x + y) ∂μ_small) + C₀ * μ_small s) ∂μ_big := lintegral_mono hstep
        _ = ∫⁻ x, (C₁ * ∫⁻ y, w (x + y) ∂μ_small) ∂μ_big + C₀ * μ_small s := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        _ = C₁ * (∫⁻ x, ∫⁻ y, w (x + y) ∂μ_small ∂μ_big) + C₀ * μ_small s := by
            have hm : Measurable (fun x : ℝ ↦ ∫⁻ y, w (x + y) ∂μ_small) :=
              (hwm.comp measurable_add).lintegral_prod_right'
            rw [lintegral_const_mul C₁ hm]
    have hmul : μ_small s * ∫⁻ x, w x ∂μ_big < ⊤ := h1.trans_lt <| ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top hC₁.lt_top hw_int, ENNReal.mul_lt_top hC₀.lt_top (measure_lt_top _ _)⟩
    exact lt_top_iff_ne_top.mpr fun htop ↦ by
      rw [htop, ENNReal.mul_top hN_pos.ne'] at hmul; exact lt_irrefl ⊤ hmul
  have hπbig_lt : ∫⁻ u, w u ∂π_big < ⊤ := by
    by_cases hπ0 : π_big Set.univ = 0
    · rw [Measure.measure_univ_eq_zero.mp hπ0, lintegral_zero_measure]; exact ENNReal.zero_lt_top
    · set r : ℝ := π_big.real Set.univ
      have hle : ENNReal.ofReal (Real.exp (-r)) • π_big ≤ μ_big := by
        rw [hμbig_cp, compoundPoissonSemigroup_eq_sum]
        have hsum1 := Measure.le_sum (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(π_big.real Set.univ *
          1)) * (π_big.real Set.univ * 1) ^ n / (n.factorial : ℝ)) •
            (ProbabilityTheory.cond π_big Set.univ).convolutionPower n) 1
        simp only [NNReal.coe_one, mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
          Measure.convolutionPower_one] at hsum1 ⊢
        refine le_trans (le_of_eq ?_) hsum1
        simp only [ProbabilityTheory.cond, Measure.restrict_univ, smul_smul, r, measureReal_def]
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc,
          ENNReal.ofReal_toReal (measure_ne_top _ _),
          ENNReal.mul_inv_cancel hπ0 (measure_ne_top _ _), mul_one]
      have hsmul : ENNReal.ofReal (Real.exp (-r)) * ∫⁻ u, w u ∂π_big < ⊤ := by
        rw [← smul_eq_mul, ← lintegral_smul_measure]
        exact (lintegral_mono' hle le_rfl).trans_lt hμbig_lt
      exact lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at hsmul
        exact lt_irrefl ⊤ hsmul
  have hτ_le : τ.levyMeasure.restrict {u : ℝ | 1 ≤ |u|} ≤ π_big := by
    have hlevy_eq : τ.levyMeasure = σ₁.levyMeasure.map fHom := by
      conv_lhs => rw [← RealLevyTriplet.ofLevyTriplet_toLevyTriplet τ]
      exact RealLevyTriplet.ofLevyTriplet_levyMeasure σ₁
    rw [hlevy_eq]
    by_cases hfin : σ₁.levyMeasure Set.univ < ⊤
    · dsimp only [π_big]; rw [bigJumpMeasure_of_lt_top hfin]; exact Measure.restrict_le_self
    · dsimp only [π_big]; rw [bigJumpMeasure_of_eq_top (top_unique (not_lt.mp hfin))]
      refine Measure.le_iff.mpr fun t ht ↦ ?_
      rw [Measure.restrict_apply ht,
        Measure.map_apply hfm
          (ht.inter (measurableSet_le measurable_const continuous_abs.measurable)),
        Measure.map_apply hfm ht,
        Measure.restrict_apply (ht.preimage hfm)]
      refine le_of_eq (congrArg _ ?_)
      ext z
      have hnorm : ‖z‖ = |fHom z| := by
        rw [← realEquivEuc1.symm.norm_map z, Real.norm_eq_abs]; rfl
      simp only [Set.preimage_inter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hnorm]
  exact (lintegral_mono' hτ_le le_rfl).trans_lt hπbig_lt

/-- Two-sided exponential-moment transfer to the Lévy measure: if an infinitely divisible law
$\nu$ on $\mathbb{R}$ satisfies $\int e^{B|x|}\,\mathrm{d}\nu(x) < \infty$ for $B > 0$, then
$\int_{\{|u| \ge 1\}} e^{B|u|}\,\mathrm{d}\pi(u) < \infty$. -/
theorem integrable_exp_abs_levyMeasure_restrict {ν : Measure ℝ}
    (hν : IsInfinitelyDivisible ν) {B : ℝ} (hB : 0 < B)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (B * |x|)) ν) :
    Integrable (fun u : ℝ ↦ Real.exp (B * |u|))
      ((RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure.restrict {u : ℝ | 1 ≤ |u|}) := by
  refine ⟨(by fun_prop : Continuous fun u : ℝ ↦ Real.exp (B * |u|)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hlt : ∫⁻ u in {u : ℝ | 1 ≤ |u|}, ENNReal.ofReal (Real.exp (B * |u|))
      ∂(RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure < ⊤ := by
    refine lintegral_levyMeasure_restrict_lt_top_of_conv hν (by fun_prop) ?_ fun M hM ↦ ?_
    · have hf := hexp.2; rw [HasFiniteIntegral] at hf
      simpa only [Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hf
    · refine ⟨ENNReal.ofReal (Real.exp (B * M)), 0, ENNReal.ofReal_ne_top, by simp,
        fun x y hy ↦ ?_⟩
      rw [add_zero, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have htri : |x| ≤ |x + y| + |-y| := by
        simpa [add_neg_cancel_right] using abs_add_le (x + y) (-y)
      rw [abs_neg] at htri
      nlinarith [abs_le.mp hy]
  simpa only [Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hlt

/-- If an infinitely divisible law $\nu$ has a finite exponential moment $e^{B |x|}$ ($B > 0$),
then $u \mapsto u^2$ is globally integrable under its Lévy measure $\pi$. -/
theorem integrable_sq_levyMeasure {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν) {B : ℝ}
    (hB : 0 < B) (hexp : Integrable (fun x : ℝ ↦ Real.exp (B * |x|)) ν) :
    Integrable (fun u : ℝ ↦ u ^ 2) (RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure := by
  set τ := RealLevyTriplet.ofInfinitelyDivisible hν
  set S : Set ℝ := {u : ℝ | 1 ≤ |u|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  rw [← Measure.restrict_add_restrict_compl hS (μ := τ.levyMeasure)]
  refine Integrable.add_measure ?_ ?_
  · refine ((integrable_exp_abs_levyMeasure_restrict hν hB hexp).const_mul ((2 / B) ^ 2)).mono'
      (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    simpa [abs_of_pos hB] using rpow_abs_le_mul_exp_abs u (p := 2) zero_le_two hB.ne'
  · refine τ.isLevyMeasure.integrable_min_one_norm_sq.restrict.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hS.compl] with u hu
    have hlt : |u| < 1 := not_le.mp hu
    rw [Real.norm_eq_abs, abs_sq, Real.norm_eq_abs,
      min_eq_right (by nlinarith [abs_nonneg u, sq_abs u]), sq_abs]

/-- Quadratic integrability on $(-\infty, 0]$ under a two-sided exponential moment. -/
theorem integrable_sq_levyMeasure_Iic {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν) {B : ℝ}
    (hB : 0 < B) (hexp : Integrable (fun x : ℝ ↦ Real.exp (B * |x|)) ν) :
    Integrable (fun u : ℝ ↦ u ^ 2)
      ((RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure.restrict (Set.Iic 0)) :=
  (integrable_sq_levyMeasure hν hB hexp).restrict

/-- For every $B_1 < B / 2$, $u \mapsto u^2 e^{2 B_1 u}$ is integrable on $(0, \infty)$ under the
Lévy measure $\pi$ whenever $\int e^{B|x|}\,\mathrm{d}\nu(x) < \infty$. -/
theorem integrable_sq_mul_exp_levyMeasure_Ioi {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν)
    {B B₁ : ℝ} (hB : 0 < B) (hB₁ : B₁ < B / 2)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (B * |x|)) ν) :
    Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (2 * B₁ * u))
      ((RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure.restrict (Set.Ioi 0)) := by
  set τ := RealLevyTriplet.ofInfinitelyDivisible hν
  set S : Set ℝ := {u : ℝ | 1 ≤ |u|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hδ : 0 < B - 2 * B₁ := by linarith
  have hdom : Integrable (fun u : ℝ ↦
      max 1 (Real.exp (2 * B₁)) * min (1 : ℝ) (‖u‖ ^ 2) +
        (2 / (B - 2 * B₁)) ^ 2 * S.indicator (fun u ↦ Real.exp (B * |u|)) u)
      (τ.levyMeasure.restrict (Set.Ioi 0)) :=
    ((τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul _).add
      (((integrable_indicator_iff hS).mpr
        (integrable_exp_abs_levyMeasure_restrict hν hB hexp)).const_mul _)).restrict
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le)]
  by_cases hu1 : 1 ≤ u
  · have huS : u ∈ S := by simpa [S, abs_of_pos hu] using hu1
    have hbd := rpow_abs_le_mul_exp_abs u (p := 2) zero_le_two hδ.ne'
    simp only [Real.rpow_two, abs_of_pos hδ, abs_of_pos hu] at hbd
    rw [Set.indicator_of_mem huS, abs_of_pos hu]
    calc u ^ 2 * Real.exp (2 * B₁ * u)
        ≤ ((2 / (B - 2 * B₁)) ^ 2 * Real.exp ((B - 2 * B₁) * u)) * Real.exp (2 * B₁ * u) :=
          mul_le_mul_of_nonneg_right (by simpa [sq_abs] using hbd) (Real.exp_pos _).le
      _ = (2 / (B - 2 * B₁)) ^ 2 * Real.exp (B * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
          (le_min zero_le_one (sq_nonneg _)))
  · have hu_lt : u < 1 := not_le.mp hu1
    have hexp_le : Real.exp (2 * B₁ * u) ≤ max 1 (Real.exp (2 * B₁)) := by
      rcases le_total 0 B₁ with hB₁0 | hB₁0
      · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)
      · exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (le_max_left _ _)
    have hmin : min (1 : ℝ) (‖u‖ ^ 2) = u ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_pos hu]; exact min_eq_right (by nlinarith)
    calc u ^ 2 * Real.exp (2 * B₁ * u) ≤ max 1 (Real.exp (2 * B₁)) * min (1 : ℝ) (‖u‖ ^ 2) := by
          rw [hmin, mul_comm]; exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg u)
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u))

/-- For every $\beta$ with $|\beta| < B$, $u \mapsto |u| e^{\beta u}$ is integrable on
$\{|u| \ge 1\}$ under the Lévy measure $\pi$. -/
theorem integrable_abs_mul_exp_levyMeasure_restrict {ν : Measure ℝ}
    (hν : IsInfinitelyDivisible ν) {B β : ℝ} (hB : 0 < B) (hβ : |β| < B)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (B * |x|)) ν) :
    Integrable (fun u : ℝ ↦ |u| * Real.exp (β * u))
      ((RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure.restrict {u : ℝ | 1 ≤ |u|}) := by
  have hδ : 0 < B - |β| := sub_pos.mpr hβ
  refine ((integrable_exp_abs_levyMeasure_restrict hν hB hexp).const_mul (1 / (B - |β|))).mono'
    (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg u) (Real.exp_pos _).le)]
  have hbd := rpow_abs_le_mul_exp_abs u (p := 1) zero_le_one hδ.ne'
  simp only [Real.rpow_one, abs_of_pos hδ] at hbd
  have hexp_le : Real.exp (β * u) ≤ Real.exp (|β| * |u|) :=
    Real.exp_le_exp.mpr ((le_abs_self (β * u)).trans_eq (abs_mul β u))
  calc |u| * Real.exp (β * u)
      ≤ ((1 / (B - |β|)) * Real.exp ((B - |β|) * |u|)) * Real.exp (|β| * |u|) :=
        mul_le_mul hbd hexp_le (Real.exp_pos _).le (by positivity)
    _ = (1 / (B - |β|)) * Real.exp (B * |u|) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma norm_realLevyExpKernel_le {B β : ℝ} (hB : 0 < B) (hβ : |β| ≤ B) (u : ℝ) :
    ‖Real.exp (β * u) - 1 - (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ β * u) u‖ ≤
      (Real.exp B * B ^ 2) * min (1 : ℝ) (‖u‖ ^ 2) +
        2 * {u : ℝ | 1 ≤ |u|}.indicator (fun u ↦ Real.exp (B * |u|)) u := by
  by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
  · have hnorm : |β * u| ≤ B := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg β) (abs_le.mpr hu)).trans hβ
    have hc := abs_exp_sub_one_sub_id_le_bound (β * u) hnorm
    simp only [Set.indicator_of_mem hu, Real.norm_eq_abs]
    rw [min_eq_right (by nlinarith [abs_nonneg u, sq_abs u, abs_le.mpr hu]), sq_abs]
    refine (hc.trans ?_).trans (le_add_of_nonneg_right (mul_nonneg zero_le_two
      (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u)))
    rw [mul_pow]
    have hbn : β ^ 2 ≤ B ^ 2 := by rw [← sq_abs β]; exact pow_le_pow_left₀ (abs_nonneg _) hβ 2
    calc Real.exp B * (β ^ 2 * u ^ 2) ≤ Real.exp B * (B ^ 2 * u ^ 2) := by gcongr
      _ = Real.exp B * B ^ 2 * u ^ 2 := by ring
  · have huS : u ∈ ({u : ℝ | 1 ≤ |u|} : Set ℝ) := (one_lt_abs_of_notMem_Icc hu).le
    rw [Set.indicator_of_notMem hu, sub_zero, Real.norm_eq_abs]
    have h1 : Real.exp (β * u) ≤ Real.exp (B * |u|) :=
      Real.exp_le_exp.mpr ((le_abs_self (β * u)).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hβ (abs_nonneg u)))
    have h2 : (1 : ℝ) ≤ Real.exp (B * |u|) := Real.one_le_exp (mul_nonneg hB.le (abs_nonneg u))
    have hbd : |Real.exp (β * u) - 1| ≤ 2 * Real.exp (B * |u|) :=
      (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one]; linarith)
    exact (hbd.trans_eq (by rw [Set.indicator_of_mem huS])).trans
      (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        (le_min zero_le_one (sq_nonneg _))))

/-- Integrability of the real exponential Lévy–Khintchine kernel
$u \mapsto e^{\beta u} - 1 - \beta u \mathbf{1}_{[-1, 1]}(u)$ for every $|\beta| \le B$. -/
theorem integrable_realLevyExpKernel {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν) {B β : ℝ}
    (hB : 0 < B) (hβ : |β| ≤ B) (hexp : Integrable (fun x : ℝ ↦ Real.exp (B * |x|)) ν) :
    Integrable (fun u : ℝ ↦
      Real.exp (β * u) - 1 - (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ β * u) u)
      (RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure := by
  set τ := RealLevyTriplet.ofInfinitelyDivisible hν
  have hS : MeasurableSet {u : ℝ | 1 ≤ |u|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hmeas : Measurable fun u : ℝ ↦
      Real.exp (β * u) - 1 - (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ β * u) u :=
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (β * u) - 1).measurable).sub
      ((measurable_const.mul measurable_id).indicator isClosed_Icc.measurableSet)
  have hdom : Integrable (fun u : ℝ ↦ (Real.exp B * B ^ 2) * min (1 : ℝ) (‖u‖ ^ 2) +
      2 * {u : ℝ | 1 ≤ |u|}.indicator (fun u ↦ Real.exp (B * |u|)) u) τ.levyMeasure :=
    (τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul _).add
      (((integrable_indicator_iff hS).mpr
        (integrable_exp_abs_levyMeasure_restrict hν hB hexp)).const_mul 2)
  exact hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ (norm_realLevyExpKernel_le hB hβ))

/-- Closed-interval exponential Lévy–Khintchine formula: if an infinitely divisible law $\nu$
satisfies $\int e^{B |x|}\,\mathrm{d}\nu(x) < \infty$ ($B > 0$), then for every
$\beta \in [-B, B]$,
$$\log \mathbb{E}_\nu[e^{\beta X}] = \gamma \beta + \frac{1}{2}\sigma^2 \beta^2
  + \int_{\mathbb{R}} \bigl(e^{\beta u} - 1 - \beta u \mathbf{1}_{[-1,1]}(u)\bigr)
    \,\mathrm{d}\pi(u).$$ -/
theorem cgf_eq_realLevyExp {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν) {B β : ℝ} (hB : 0 < B)
    (hβ : |β| ≤ B) (hexp : Integrable (fun x : ℝ ↦ Real.exp (B * |x|)) ν) :
    cgf id ν β = (RealLevyTriplet.ofInfinitelyDivisible hν).drift * β +
        ((RealLevyTriplet.ofInfinitelyDivisible hν).var / 2) * β ^ 2 +
        ∫ u, (Real.exp (β * u) - 1 -
          (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ β * u) u)
          ∂(RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure := by
  set τ := RealLevyTriplet.ofInfinitelyDivisible hν
  have hν_eq : ν = realLevyMeasure τ := RealLevyTriplet.ofInfinitelyDivisible_spec hν
  have hpos : Integrable (fun x : ℝ ↦ Real.exp (B * x)) ν :=
    hexp.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) hB.le))
  have hneg : Integrable (fun x : ℝ ↦ Real.exp (-B * x)) ν :=
    hexp.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith [neg_le_abs x, hB.le]))
  have hint_β : Integrable (fun x : ℝ ↦ Real.exp (β * x)) (realLevyMeasure τ) := by
    rw [← hν_eq]
    exact integrable_exp_mul_of_abs_le hpos hneg (by simpa [abs_of_pos hB] using hβ)
  have hp := (integrable_exp_mul_realLevyMeasure_iff τ β).mp hint_β
  rw [hν_eq, cgf_id_realLevyMeasure τ hp, realLevyCumulant_def,
    show τ.var * β ^ 2 / 2 = (τ.var / 2) * β ^ 2 by ring]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [set_abs_le_one_eq_Icc]
  by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu]

/-- First derivative of the cumulant-generating function on $(-B, B)$ in terms of the 1D real
Lévy triplet. -/
theorem deriv_cgf_eq_realLevy {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν) {B β : ℝ}
    (hB : 0 < B) (hβ : |β| < B) (hexp : Integrable (fun x : ℝ ↦ Real.exp (B * |x|)) ν) :
    deriv (cgf id ν) β = (RealLevyTriplet.ofInfinitelyDivisible hν).drift +
        (RealLevyTriplet.ofInfinitelyDivisible hν).var * β +
        ∫ u, (Real.exp (β * u) - (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) u) * u
          ∂(RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure := by
  set τ := RealLevyTriplet.ofInfinitelyDivisible hν
  set S : Set ℝ := {u : ℝ | 1 ≤ |u|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  set ε : ℝ := (B - |β|) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  set r : ℝ := (|β| + B) / 2
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hδ : 0 < B - r := by dsimp [r]; linarith
  set F : ℝ → ℝ → ℝ := fun x u ↦
    Real.exp (x * u) - 1 - (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ x * u) u
  set F' : ℝ → ℝ → ℝ := fun x u ↦
    (Real.exp (x * u) - (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) u) * u
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) τ.levyMeasure := fun x ↦
    (((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (x * u) - 1).measurable).sub
      ((measurable_const.mul measurable_id).indicator isClosed_Icc.measurableSet)
    ).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' β) τ.levyMeasure :=
    ((((measurable_const.mul measurable_id).exp.sub
      (measurable_const.indicator isClosed_Icc.measurableSet)).mul measurable_id)
    ).aestronglyMeasurable
  have hF_int : Integrable (F β) τ.levyMeasure :=
    integrable_realLevyExpKernel hν hB hβ.le hexp
  have hdom_F' : Integrable (fun u : ℝ ↦ (Real.exp r * r) * min (1 : ℝ) (‖u‖ ^ 2) +
      (1 / (B - r)) * S.indicator (fun u ↦ Real.exp (B * |u|)) u) τ.levyMeasure :=
    (τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul _).add
      (((integrable_indicator_iff hS).mpr
        (integrable_exp_abs_levyMeasure_restrict hν hB hexp)).const_mul _)
  have hbound : ∀ᵐ u ∂τ.levyMeasure, ∀ x ∈ Metric.ball β ε,
      ‖F' x u‖ ≤ (Real.exp r * r) * min (1 : ℝ) (‖u‖ ^ 2) +
        (1 / (B - r)) * S.indicator (fun u ↦ Real.exp (B * |u|)) u := by
    refine ae_of_all _ fun u x hx ↦ ?_
    have hx_dist : |x - β| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have hxr : |x| ≤ r := by
      have htri := abs_sub_abs_le_abs_sub x β
      dsimp [r, ε] at *; linarith
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · have hxu : |x * u| ≤ r := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg x) (abs_le.mpr hu)).trans hxr
      have hmin : min (1 : ℝ) (‖u‖ ^ 2) = |u| ^ 2 := by
        rw [Real.norm_eq_abs]
        exact min_eq_right (by nlinarith [abs_nonneg u, sq_abs u, abs_le.mpr hu])
      dsimp only [F']
      rw [hmin, Set.indicator_of_mem hu, Real.norm_eq_abs, abs_mul]
      refine ((mul_le_mul_of_nonneg_right (abs_exp_sub_one_le _ hxu) (abs_nonneg u)).trans
        ?_).trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
          (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u)))
      rw [abs_mul]
      calc Real.exp r * (|x| * |u|) * |u| = Real.exp r * |x| * |u| ^ 2 := by ring
        _ ≤ Real.exp r * r * |u| ^ 2 := by gcongr
    · have huS : u ∈ S := (one_lt_abs_of_notMem_Icc hu).le
      dsimp only [F']
      rw [Set.indicator_of_notMem hu, sub_zero, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _), mul_comm _ |u|]
      have hbd := rpow_abs_le_mul_exp_abs u (p := 1) zero_le_one hδ.ne'
      simp only [Real.rpow_one, abs_of_pos hδ] at hbd
      have hexp_le : Real.exp (x * u) ≤ Real.exp (r * |u|) :=
        Real.exp_le_exp.mpr ((le_abs_self (x * u)).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxr (abs_nonneg u)))
      have hterm : |u| * Real.exp (x * u) ≤
          (1 / (B - r)) * S.indicator (fun u ↦ Real.exp (B * |u|)) u := by
        rw [Set.indicator_of_mem huS]
        calc |u| * Real.exp (x * u)
            ≤ ((1 / (B - r)) * Real.exp ((B - r) * |u|)) * Real.exp (r * |u|) :=
              mul_le_mul hbd hexp_le (Real.exp_pos _).le (by positivity)
          _ = (1 / (B - r)) * Real.exp (B * |u|) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      exact hterm.trans (le_add_of_nonneg_left (mul_nonneg
        (mul_nonneg (Real.exp_pos _).le hr_nn) (le_min zero_le_one (sq_nonneg _))))
  have hdiff_pt : ∀ᵐ u ∂τ.levyMeasure, ∀ x ∈ Metric.ball β ε, HasDerivAt (F · u) (F' x u) x :=
    ae_of_all _ fun u x _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (x * u) - 1) (Real.exp (x * u) * u) x :=
        (((hasDerivAt_id x).mul_const u).exp.sub_const 1).congr_deriv (by simp)
      have hind_eq : (fun x : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ x * u) u) =
          fun x : ℝ ↦ ((Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) u * u) * x := by
        ext y; by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu, mul_comm]
      have h2 : HasDerivAt (fun x : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ x * u) u)
          ((Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) u * u) x := by
        rw [hind_eq]
        exact ((hasDerivAt_id x).const_mul _).congr_deriv (mul_one _)
      exact (h1.sub h2).congr_deriv (by dsimp only [F']; ring)
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds β hε) (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound
    hdom_F' hdiff_pt
  have hd_lin : HasDerivAt (fun x : ℝ ↦ τ.drift * x + (τ.var / 2) * x ^ 2)
      (τ.drift + τ.var * β) β := by
    have h1 := (hasDerivAt_id β).const_mul τ.drift
    have h2 := (hasDerivAt_pow 2 β).const_mul (τ.var / 2)
    exact (h1.add h2).congr_deriv (by simp; ring)
  have hev : cgf id ν =ᶠ[𝓝 β] fun x : ℝ ↦ τ.drift * x + (τ.var / 2) * x ^ 2 +
      ∫ u, F x u ∂τ.levyMeasure := by
    filter_upwards [isOpen_Ioo.eventually_mem (abs_lt.mp hβ)] with x hx
    exact cgf_eq_realLevyExp hν hB (abs_lt.mpr hx).le hexp
  exact (hev.hasDerivAt_iff.mpr (hd_lin.add hderiv_int)).deriv

/-- Second derivative of the cumulant-generating function at $0$ under an exponential moment:
$(\log \mathbb{E}_\nu[e^{\beta X}])''\big|_{\beta = 0} = \sigma^2 + \int u^2\,\mathrm{d}\pi(u)$. -/
theorem iteratedDeriv_two_cgf_zero_eq_realLevy {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν)
    {B : ℝ} (hB : 0 < B) (hexp : Integrable (fun x : ℝ ↦ Real.exp (B * |x|)) ν) :
    iteratedDeriv 2 (cgf id ν) 0 = (RealLevyTriplet.ofInfinitelyDivisible hν).var +
        ∫ u, u ^ 2 ∂(RealLevyTriplet.ofInfinitelyDivisible hν).levyMeasure := by
  set τ := RealLevyTriplet.ofInfinitelyDivisible hν
  set S : Set ℝ := {u : ℝ | 1 ≤ |u|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  set F : ℝ → ℝ → ℝ := fun β u ↦
    (Real.exp (β * u) - (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) u) * u
  set F' : ℝ → ℝ → ℝ := fun β u ↦ u ^ 2 * Real.exp (β * u)
  have hF_meas : ∀ β : ℝ, AEStronglyMeasurable (F β) τ.levyMeasure := fun β ↦
    (((measurable_const.mul measurable_id).exp.sub
      (measurable_const.indicator isClosed_Icc.measurableSet)).mul
      measurable_id).aestronglyMeasurable
  have hdom : Integrable (fun u : ℝ ↦ Real.exp (B / 2) * min (1 : ℝ) (‖u‖ ^ 2) +
      (4 / B) ^ 2 * S.indicator (fun u ↦ Real.exp (B * |u|)) u) τ.levyMeasure :=
    (τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul _).add
      (((integrable_indicator_iff hS).mpr
        (integrable_exp_abs_levyMeasure_restrict hν hB hexp)).const_mul _)
  have hF0_int : Integrable (F 0) τ.levyMeasure := by
    refine (((integrable_indicator_iff hS).mpr
      (integrable_exp_abs_levyMeasure_restrict hν hB hexp)).const_mul (1 / B)).mono'
      (hF_meas 0) (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · simp only [F, zero_mul, Real.exp_zero, Set.indicator_of_mem hu, sub_self, norm_zero]
      exact mul_nonneg (by positivity)
        (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u)
    · have huS : u ∈ S := (one_lt_abs_of_notMem_Icc hu).le
      simp only [F, zero_mul, Real.exp_zero, Set.indicator_of_notMem hu, sub_zero, one_mul,
        Real.norm_eq_abs, Set.indicator_of_mem huS]
      simpa [abs_of_pos hB] using rpow_abs_le_mul_exp_abs u (p := 1) zero_le_one hB.ne'
  have hbound : ∀ᵐ u ∂τ.levyMeasure, ∀ β ∈ Metric.ball (0 : ℝ) (B / 2),
      ‖F' β u‖ ≤ Real.exp (B / 2) * min (1 : ℝ) (‖u‖ ^ 2) +
        (4 / B) ^ 2 * S.indicator (fun u ↦ Real.exp (B * |u|)) u := by
    refine ae_of_all _ fun u β hβ ↦ ?_
    have hβ_abs : |β| < B / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hβ
    dsimp only [F']
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le)]
    by_cases hu : |u| ≤ 1
    · have hexp_le : Real.exp (β * u) ≤ Real.exp (B / 2) := Real.exp_le_exp.mpr <|
        (le_abs_self _).trans (by
          rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg β) hu).trans hβ_abs.le)
      rw [Real.norm_eq_abs, min_eq_right (by nlinarith [abs_nonneg u, sq_abs u]), sq_abs]
      exact ((mul_le_mul_of_nonneg_left hexp_le (sq_nonneg u)).trans_eq (mul_comm _ _)).trans
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u)))
    · have huS : u ∈ S := (not_le.mp hu).le
      have hB2 : 0 < B / 2 := half_pos hB
      have hbd := rpow_abs_le_mul_exp_abs u (p := 2) zero_le_two hB2.ne'
      simp only [Real.rpow_two, sq_abs, abs_of_pos hB2, show 2 / (B / 2) = 4 / B by ring] at hbd
      have hexp_le : Real.exp (β * u) ≤ Real.exp ((B / 2) * |u|) := Real.exp_le_exp.mpr <|
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hβ_abs.le (abs_nonneg u))
      rw [Set.indicator_of_mem huS]
      calc u ^ 2 * Real.exp (β * u)
          ≤ ((4 / B) ^ 2 * Real.exp ((B / 2) * |u|)) * Real.exp ((B / 2) * |u|) :=
            mul_le_mul hbd hexp_le (Real.exp_pos _).le (by positivity)
        _ = (4 / B) ^ 2 * Real.exp (B * |u|) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le
            (le_min zero_le_one (sq_nonneg _)))
  have hdiff_pt : ∀ᵐ u ∂τ.levyMeasure, ∀ β ∈ Metric.ball (0 : ℝ) (B / 2),
      HasDerivAt (F · u) (F' β u) β := ae_of_all _ fun u β _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (x * u) -
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) u) (u * Real.exp (β * u)) β :=
      (((hasDerivAt_id β).mul_const u).exp.sub_const
        ((Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) u)).congr_deriv (by simp [mul_comm])
    exact (hd1.mul_const u).congr_deriv (by dsimp only [F']; ring)
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 (half_pos hB)) (Filter.Eventually.of_forall hF_meas) hF0_int
    (by fun_prop) hbound hdom hdiff_pt
  have hd_lin : HasDerivAt (fun β : ℝ ↦ τ.drift + τ.var * β) τ.var 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul τ.var).const_add τ.drift
  have hderiv_all := hd_lin.add hderiv_int
  simp only [F', zero_mul, Real.exp_zero, mul_one] at hderiv_all
  have hev : deriv (cgf id ν) =ᶠ[𝓝 (0 : ℝ)] fun β ↦ τ.drift + τ.var * β +
      ∫ u, F β u ∂τ.levyMeasure := by
    filter_upwards [isOpen_Ioo.eventually_mem (show (0 : ℝ) ∈ Set.Ioo (-B) B by simp [hB])]
      with β hβ
    exact deriv_cgf_eq_realLevy hν hB (abs_lt.mpr hβ) hexp
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hev.hasDerivAt_iff.mpr hderiv_all).deriv

end ExponentialMoments

end ProbabilityTheory
