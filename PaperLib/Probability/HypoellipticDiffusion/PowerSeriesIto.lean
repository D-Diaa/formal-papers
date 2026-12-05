module

public import PaperLib.Probability.HypoellipticDiffusion.MatrixFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Power-Series Itô Formula for Multi-Brownian Itô Processes

This module establishes combinators and the 1D power-series Itô formula for locally bounded
multi-Brownian Itô processes, instantiated to `Real.exp`, `Real.cos`, and `Real.sin`.

## Main declarations

- `ProbabilityTheory.ae_fst_mem_Ioc_timeMeasure_prod`: almost-everywhere support of
  `(timeMeasure t).prod P` on `Set.Ioc 0 t`.
- `ProbabilityTheory.isBoundedMultiItoProcess_const`,
  `ProbabilityTheory.isBoundedMultiItoProcess_integral_Ioc`,
  `ProbabilityTheory.isBoundedMultiItoProcess_congr_ae_drift_diff`: combinators for locally bounded
  multi-Brownian Itô processes.
- `ProbabilityTheory.IsBoundedMultiItoProcess.pow`,
  `ProbabilityTheory.IsBoundedMultiItoProcess.comp_powerSeries`,
  `ProbabilityTheory.IsBoundedMultiItoProcess.comp_exp`,
  `ProbabilityTheory.IsBoundedMultiItoProcess.comp_cos`,
  `ProbabilityTheory.IsBoundedMultiItoProcess.comp_sin`: polynomial and analytic 1D Itô formulas.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti TauCeti.Probability
open PaperLib.ProbabilityTheory
  (isBoundedMultiItoProcess_congr_drift_diff isBoundedMultiItoProcess_finsetSum)
open scoped NNReal ENNReal BigOperators Matrix

namespace ProbabilityTheory

/-- Almost every pair `(s, ω)` under `(timeMeasure t).prod P` satisfies `s ∈ Set.Ioc 0 t`. -/
lemma ae_fst_mem_Ioc_timeMeasure_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (t : ℝ≥0) :
    ∀ᵐ p ∂((timeMeasure t).prod P), p.1 ∈ Set.Ioc 0 t := by
  have hnull : ((timeMeasure t).prod P) ((Set.Ioc 0 t)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
  simpa using hp

section PowerSeriesIto

variable {κ : Type*} [Fintype κ]

/-- A constant process is a locally bounded multi-Brownian Itô process with zero drift and
diffusion. -/
lemma isBoundedMultiItoProcess_const (c : ℝ) :
    IsBoundedMultiItoProcess (κ := κ) (fun _ _ ↦ c) (fun _ ↦ c)
      (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) :=
  isBoundedMultiItoProcess_deterministic (fun _ ↦ c) (fun _ ↦ 0)
    (fun _ ↦ hasDerivAt_const _ _) continuous_const

/-- The time integral `t ω ↦ ∫ s in Set.Ioc 0 t, f s ω ∂nnvolume` of a locally bounded strongly
predictable process `f` is an `IsBoundedMultiItoProcess` with initial value `0`, drift `f`, and
zero diffusion. -/
lemma isBoundedMultiItoProcess_integral_Ioc {f : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hf_pred : IsStronglyPredictable (multiWienerFiltration κ) f)
    (hf_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |f t ω| ≤ M) :
    IsBoundedMultiItoProcess (fun t ω ↦ ∫ s in Set.Ioc 0 t, f s ω ∂nnvolume) (fun _ ↦ 0)
      f (fun _ _ _ ↦ 0) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  have hbi : BrownianIntegrable ℱ P f := brownianIntegrable_of_local_bound hf_pred hf_bdd
  refine ⟨isStronglyPredictable_integral_Ioc hf_pred,
    (ae_integrableOn_and_continuous_integral_Ioc hbi).mono fun _ h ↦ h.2,
    fun T ↦ ?_, hf_pred, hf_bdd, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩, fun t ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hf_bdd T
    refine ⟨max 0 M * (T : ℝ), fun t ht ω ↦ ?_⟩
    have hM0 : 0 ≤ max 0 M := le_max_left 0 M
    have hbound := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Set.Ioc 0 t)
      (C := max 0 M) (by simp [nnvolume_Ioc])
      (f := fun s ↦ f s ω) (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (hM s (hs.2.trans ht) ω).trans (le_max_right 0 M))
    rw [Real.norm_eq_abs, Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hM0)
  · have hzero (k : κ) : (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).itoIntegral 0 t
        =ᵐ[P] 0 :=
      ((isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral_zero_indist
        (.of_forall (continuous_multiWienerCoord k))).ae_eq_eval t
    filter_upwards [ae_all_iff.mpr hzero] with ω hω
    have hmi : multiItoIntegral (fun (_ : κ) _ _ ↦ (0 : ℝ)) t ω = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hω k
    simp [hmi]

/-- Replacing drift and diffusion of an `IsBoundedMultiItoProcess` by locally bounded strongly
predictable processes that agree almost surely simultaneously for all `t` preserves
`IsBoundedMultiItoProcess`. -/
lemma isBoundedMultiItoProcess_congr_ae_drift_diff
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a a' : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b b' : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b)
    (ha'_pred : IsStronglyPredictable (multiWienerFiltration κ) a')
    (ha'_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |a' t ω| ≤ M)
    (hb'_pred : ∀ k : κ, IsStronglyPredictable (multiWienerFiltration κ) (b' k))
    (hb'_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ k : κ, ∀ t ≤ T, ∀ ω, |b' k t ω| ≤ M)
    (ha_ae : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0, a t ω = a' t ω)
    (hb_ae : ∀ k : κ, ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0, b k t ω = b' k t ω) :
    IsBoundedMultiItoProcess X X₀ a' b' := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  refine ⟨hX.isStronglyPredictable_X, hX.ae_continuous_X, hX.local_bound_X,
    ha'_pred, ha'_bdd, hb'_pred, hb'_bdd, fun t ↦ ?_⟩
  have hito_eq (k : κ) : (hW k).itoIntegral (b k) t =ᵐ[P] (hW k).itoIntegral (b' k) t := by
    have hbi1 := hX.brownianIntegrable_diff k
    have hbi2 : BrownianIntegrable ℱ P (b' k) :=
      brownianIntegrable_of_local_bound (hb'_pred k) fun T ↦ by
        obtain ⟨M, hM⟩ := hb'_bdd T; exact ⟨M, hM k⟩
    have hbi_sub : BrownianIntegrable ℱ P (fun s ω ↦ b k s ω - b' k s ω) := by
      refine brownianIntegrable_of_local_bound
        ((hX.isStronglyPredictable_diff k).sub (hb'_pred k)) fun T ↦ ?_
      obtain ⟨M1, hM1⟩ := hX.local_bound_diff T
      obtain ⟨M2, hM2⟩ := hb'_bdd T
      exact ⟨M1 + M2, fun s hs ω ↦
        (abs_sub _ _).trans (add_le_add (hM1 k s hs ω) (hM2 k s hs ω))⟩
    have hsq := (hW k).integral_sq_itoIntegral (hc k) hbi_sub t
    have hprod_int : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        (b k p.1 p.2 - b' k p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
      (hbi_sub.memLp_timeMeasure t).integrable_sq
    have hprod_zero : ∫ p, (b k p.1 p.2 - b' k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) = 0 := by
      rw [integral_prod_symm _ hprod_int]
      have hae0 : (fun ω ↦ ∫ s, (b k s ω - b' k s ω) ^ 2 ∂(timeMeasure t)) =ᵐ[P] fun _ ↦ 0 := by
        filter_upwards [hb_ae k] with ω hω
        simp [hω]
      rw [integral_congr_ae hae0, integral_zero]
    rw [hprod_zero] at hsq
    have hsub0 : (hW k).itoIntegral (fun s ω ↦ b k s ω - b' k s ω) t =ᵐ[P] 0 := by
      have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        ((hW k).memLp_itoIntegral (hc k) hbi_sub t).integrable_sq).mp hsq
      filter_upwards [hae_sq] with ω hω
      exact sq_eq_zero_iff.mp hω
    filter_upwards [((hW k).itoIntegral_sub_indist (hc k) hbi1 hbi2).ae_eq_eval t,
      hsub0] with ω h1 h2
    have hdiff0 : (hW k).itoIntegral (b k) t ω - (hW k).itoIntegral (b' k) t ω = 0 :=
      h1.symm.trans h2
    linarith
  filter_upwards [hX.ae_eq t, ha_ae, ae_all_iff.mpr hito_eq] with ω h1 h2 h3
  have hint : ∫ s in Set.Ioc 0 t, a s ω ∂nnvolume = ∫ s in Set.Ioc 0 t, a' s ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ h2 s
  have hmi : multiItoIntegral b t ω = multiItoIntegral b' t ω :=
    Finset.sum_congr rfl fun k _ ↦ h3 k
  rw [h1, hint, hmi]

/-- Formal first derivative of the monomial $x^n$: `powDeriv 0 x = 0`,
`powDeriv (m + 1) x = (m + 1) * x ^ m`. -/
def powDeriv (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => 0
  | m + 1 => ((m + 1 : ℕ) : ℝ) * x ^ m

/-- Formal second derivative of the monomial $x^n$: `powDeriv2 0 x = powDeriv2 1 x = 0`,
`powDeriv2 (m + 2) x = (m + 2) * (m + 1) * x ^ m`. -/
def powDeriv2 (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => 0
  | 1 => 0
  | m + 2 => ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * x ^ m

@[simp] lemma powDeriv_zero (x : ℝ) : powDeriv 0 x = 0 := rfl

@[simp] lemma powDeriv_succ (m : ℕ) (x : ℝ) : powDeriv (m + 1) x = ((m + 1 : ℕ) : ℝ) * x ^ m := rfl

@[simp] lemma powDeriv2_zero (x : ℝ) : powDeriv2 0 x = 0 := rfl

@[simp] lemma powDeriv2_one (x : ℝ) : powDeriv2 1 x = 0 := rfl

@[simp] lemma powDeriv2_add_two (m : ℕ) (x : ℝ) :
    powDeriv2 (m + 2) x = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * x ^ m := rfl

private lemma pow_add_mul_powDeriv (n : ℕ) (x : ℝ) :
    x ^ n + x * powDeriv n x = powDeriv (n + 1) x := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [powDeriv_succ, Nat.cast_add, Nat.cast_one]
    ring

private lemma half_mul_powDeriv2_add_powDeriv (n : ℕ) (x : ℝ) :
    (1 / 2 : ℝ) * x * powDeriv2 n x + powDeriv n x = (1 / 2 : ℝ) * powDeriv2 (n + 1) x := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ k =>
      simp only [powDeriv_succ, powDeriv2_add_two, Nat.cast_add, Nat.cast_one]
      ring

/-- Integer power $X^n$ of a locally bounded multi-Brownian Itô process. -/
theorem IsBoundedMultiItoProcess.pow
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b) (n : ℕ) :
    IsBoundedMultiItoProcess (fun t ω ↦ (X t ω) ^ n) (fun ω ↦ (X₀ ω) ^ n)
      (fun t ω ↦ powDeriv n (X t ω) * a t ω +
        (1 / 2 : ℝ) * powDeriv2 n (X t ω) * ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ powDeriv n (X t ω) * b k t ω) := by
  induction n with
  | zero =>
    simpa only [pow_zero, powDeriv_zero, powDeriv2_zero, zero_mul, mul_zero, add_zero] using
      isBoundedMultiItoProcess_const (κ := κ) 1
  | succ m ih =>
    have hmul := ih.mul hX
    have hX_eq : (fun t ω ↦ (X t ω) ^ m * X t ω) = fun t ω ↦ (X t ω) ^ (m + 1) := by
      ext t ω; rw [pow_succ]
    have hX0_eq : (fun ω ↦ (X₀ ω) ^ m * X₀ ω) = fun ω ↦ (X₀ ω) ^ (m + 1) := by
      ext ω; rw [pow_succ]
    rw [hX_eq, hX0_eq] at hmul
    refine isBoundedMultiItoProcess_congr_drift_diff hmul (fun t ω ↦ ?_) (fun k t ω ↦ ?_)
    · have hsum : ∑ k : κ, powDeriv m (X t ω) * b k t ω * b k t ω =
          powDeriv m (X t ω) * ∑ k : κ, (b k t ω) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have h1 := pow_add_mul_powDeriv m (X t ω)
      have h2 := half_mul_powDeriv2_add_powDeriv m (X t ω)
      rw [hsum]
      calc (X t ω) ^ m * a t ω +
            X t ω * (powDeriv m (X t ω) * a t ω +
              (1 / 2 : ℝ) * powDeriv2 m (X t ω) * ∑ k : κ, (b k t ω) ^ 2) +
            powDeriv m (X t ω) * ∑ k : κ, (b k t ω) ^ 2
          = ((X t ω) ^ m + X t ω * powDeriv m (X t ω)) * a t ω +
            ((1 / 2 : ℝ) * X t ω * powDeriv2 m (X t ω) + powDeriv m (X t ω)) *
              ∑ k : κ, (b k t ω) ^ 2 := by ring
        _ = powDeriv (m + 1) (X t ω) * a t ω +
            (1 / 2 : ℝ) * powDeriv2 (m + 1) (X t ω) * ∑ k : κ, (b k t ω) ^ 2 := by
            rw [h1, h2]
    · have h1 := pow_add_mul_powDeriv m (X t ω)
      calc (X t ω) ^ m * b k t ω + X t ω * (powDeriv m (X t ω) * b k t ω)
          = ((X t ω) ^ m + X t ω * powDeriv m (X t ω)) * b k t ω := by ring
        _ = powDeriv (m + 1) (X t ω) * b k t ω := by rw [h1]

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private lemma abs_powDeriv_le {R x : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ R) (n : ℕ) :
    |powDeriv n x| ≤ (2 : ℝ) ^ n * R ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [powDeriv_succ, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := nat_le_two_pow (m + 1)
    have hxm : |x| ^ m ≤ R ^ (m + 1) :=
      (pow_le_pow_left₀ (abs_nonneg _) hx m).trans (by
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) m) hR)
    exact mul_le_mul hm1 hxm (pow_nonneg (abs_nonneg _) m) (by positivity)

private lemma abs_powDeriv2_le {R x : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ R) (n : ℕ) :
    |powDeriv2 n x| ≤ (4 : ℝ) ^ n * R ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp; linarith
    | succ k =>
      rw [powDeriv2_add_two, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      have h1 : ((k + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 2) := nat_le_two_pow (k + 2)
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 2) :=
        (by exact_mod_cast Nat.le_succ (k + 1) : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ)).trans h1
      have h12 : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (k + 2) := by
        calc ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
          _ = (4 : ℝ) ^ (k + 2) := by rw [← mul_pow]; norm_num
      have hxk : |x| ^ k ≤ R ^ (k + 2) :=
        (pow_le_pow_left₀ (abs_nonneg _) hx k).trans (by
          have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
          calc R ^ k = R ^ k * 1 := (mul_one _).symm
            _ ≤ R ^ k * R ^ 2 := mul_le_mul_of_nonneg_left hR2 (pow_nonneg (by linarith) k)
            _ = R ^ (k + 2) := (pow_add R k 2).symm)
      exact mul_le_mul h12 hxk (pow_nonneg (abs_nonneg _) k) (by positivity)

private lemma abs_sub_partialSum_le_tail {f : ℕ → ℝ} {val R : ℝ}
    (hf : HasSum f val) (hbdd : ∀ n : ℕ, |f n| ≤ (4 * R) ^ n / (Nat.factorial n : ℝ))
    (N : ℕ) :
    |val - ∑ n ∈ Finset.range N, f n| ≤
      ∑' m : ℕ, (4 * R) ^ (m + N) / (Nat.factorial (m + N) : ℝ) := by
  have hsum_maj : Summable (fun n : ℕ ↦ (4 * R) ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial (4 * R)
  have hshift_f : HasSum (fun m : ℕ ↦ f (m + N)) (val - ∑ n ∈ Finset.range N, f n) := by
    rw [hasSum_nat_add_iff' N]
    simpa only [sub_add_cancel] using hf
  have hshift_maj : Summable (fun m : ℕ ↦ (4 * R) ^ (m + N) / (Nat.factorial (m + N) : ℝ)) :=
    (summable_nat_add_iff N).mpr hsum_maj
  rw [← hshift_f.tsum_eq]
  have hnorm := norm_tsum_le_tsum_norm hshift_f.summable.norm
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans (hshift_f.summable.norm.tsum_le_tsum (fun m ↦ ?_) hshift_maj)
  rw [Real.norm_eq_abs]
  exact hbdd (m + N)

/-- Cauchy–Schwarz on a probability space: `∫ |Z| ∂P ≤ √(∫ Z² ∂P)`. -/
private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, |Z ω| ∂P ≤ Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P) := by
  have h1 : Integrable (fun ω ↦ |Z ω|) P := (hZ.integrable one_le_two).abs
  have h2 : Integrable (fun ω ↦ (Z ω) ^ 2) P := hZ.integrable_sq
  let c : ℝ := ∫ ω, |Z ω| ∂P
  have h12 : Integrable (fun ω ↦ (Z ω) ^ 2 - (2 * c) * |Z ω|) P := h2.sub (h1.const_mul (2 * c))
  have hnn : 0 ≤ ∫ ω, (|Z ω| - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hrew : (fun ω ↦ (|Z ω| - c) ^ 2) = fun ω ↦ ((Z ω) ^ 2 - (2 * c) * |Z ω|) + c ^ 2 :=
    funext fun ω ↦ by rw [sub_sq, sq_abs]; ring
  rw [hrew, integral_add h12 (integrable_const _),
    integral_sub h2 (h1.const_mul (2 * c)), integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hnn
  have hsq : c ^ 2 ≤ ∫ ω, (Z ω) ^ 2 ∂P := by dsimp only [c] at hnn ⊢; linarith
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ abs_nonneg _
  change c ≤ _
  rw [← Real.sqrt_sq hc_nn]
  exact Real.sqrt_le_sqrt hsq

/-- **Power-series 1D Itô formula**: if $g(x) = \sum_{n=0}^\infty c_n x^n$ with $|c_n| \le 1 / n!$
and continuous termwise derivatives $g', g''$, then for any locally bounded multi-Brownian Itô
process $X$, $g(X_t)$ is a locally bounded multi-Brownian Itô process with drift
$g'(X_t) a_t + \frac{1}{2} g''(X_t) \sum_k (b_t^{(k)})^2$ and diffusion $g'(X_t) b_t^{(k)}$. -/
theorem IsBoundedMultiItoProcess.comp_powerSeries
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b)
    (c : ℕ → ℝ) (hc_le : ∀ n : ℕ, |c n| ≤ 1 / (Nat.factorial n : ℝ))
    (g g' g'' : ℝ → ℝ)
    (hg_cont : Continuous g) (hg'_cont : Continuous g') (hg''_cont : Continuous g'')
    (hg : ∀ x : ℝ, HasSum (fun n ↦ c n * x ^ n) (g x))
    (hg' : ∀ x : ℝ, HasSum (fun n ↦ c n * powDeriv n x) (g' x))
    (hg'' : ∀ x : ℝ, HasSum (fun n ↦ c n * powDeriv2 n x) (g'' x)) :
    IsBoundedMultiItoProcess (fun t ω ↦ g (X t ω)) (fun ω ↦ g (X₀ ω))
      (fun t ω ↦ g' (X t ω) * a t ω +
        (1 / 2 : ℝ) * g'' (X t ω) * ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ g' (X t ω) * b k t ω) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hcW (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  let aG : ℝ≥0 → MultiWienerSpace κ → ℝ := fun t ω ↦
    g' (X t ω) * a t ω + (1 / 2 : ℝ) * g'' (X t ω) * ∑ k : κ, (b k t ω) ^ 2
  let bG : κ → ℝ≥0 → MultiWienerSpace κ → ℝ := fun k t ω ↦ g' (X t ω) * b k t ω
  have hcomp_pred {φ : ℝ → ℝ} (hφ : Continuous φ) :
      IsStronglyPredictable ℱ (fun t ω ↦ φ (X t ω)) :=
    hφ.comp_stronglyMeasurable hX.isStronglyPredictable_X
  have hcomp_bdd {φ : ℝ → ℝ} (hφ : Continuous φ) (T : ℝ≥0) :
      ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |φ (X t ω)| ≤ M := by
    obtain ⟨MX, hMX⟩ := hX.local_bound_X T
    let R : ℝ := max 0 MX
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hφ.continuousOn
    refine ⟨M, fun t ht ω ↦ ?_⟩
    have hmem : X t ω ∈ Set.Icc (-R) R := abs_le.mp ((hMX t ht ω).trans (le_max_right 0 MX))
    simpa only [Real.norm_eq_abs] using hM (X t ω) hmem
  have hpred_aG : IsStronglyPredictable ℱ aG := by
    have h1 := (hcomp_pred hg'_cont).mul hX.isStronglyPredictable_drift
    have hsum : IsStronglyPredictable ℱ (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) := by
      have hrew : Function.uncurry (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) =
          ∑ k : κ, Function.uncurry (fun t ω ↦ (b k t ω) ^ 2) := by
        ext ⟨t, ω⟩; simp
      change StronglyMeasurable[ℱ.predictable] _
      rw [hrew]
      exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
        (continuous_pow 2).comp_stronglyMeasurable (hX.isStronglyPredictable_diff k)
    exact h1.add (((hcomp_pred hg''_cont).const_mul (1 / 2 : ℝ)).mul hsum)
  have hbdd_aG (T : ℝ≥0) : ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |aG t ω| ≤ M := by
    obtain ⟨Mg', hMg'⟩ := hcomp_bdd hg'_cont T
    obtain ⟨Mg'', hMg''⟩ := hcomp_bdd hg''_cont T
    obtain ⟨Ma, hMa⟩ := hX.local_bound_drift T
    obtain ⟨Mb, hMb⟩ := hX.local_bound_diff T
    let M1 := max 0 Mg'; let M2 := max 0 Mg''; let M3 := max 0 Ma; let M4 := max 0 Mb
    refine ⟨M1 * M3 + (1 / 2 : ℝ) * M2 * ((Fintype.card κ : ℝ) * M4 ^ 2), fun t ht ω ↦ ?_⟩
    have h1 : |g' (X t ω) * a t ω| ≤ M1 * M3 := by
      rw [abs_mul]
      exact mul_le_mul ((hMg' t ht ω).trans (le_max_right _ _))
        ((hMa t ht ω).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
    have hsum : |∑ k : κ, (b k t ω) ^ 2| ≤ (Fintype.card κ : ℝ) * M4 ^ 2 := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      calc ∑ k : κ, (b k t ω) ^ 2
          ≤ ∑ _k : κ, M4 ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hMb k t ht ω).trans (le_max_right _ _)) 2
        _ = (Fintype.card κ : ℝ) * M4 ^ 2 := by simp
    have h2 : |(1 / 2 : ℝ) * g'' (X t ω) * ∑ k : κ, (b k t ω) ^ 2| ≤
        (1 / 2 : ℝ) * M2 * ((Fintype.card κ : ℝ) * M4 ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((hMg'' t ht ω).trans (le_max_right _ _))
        (by positivity)) hsum (abs_nonneg _) (mul_nonneg (by positivity) (le_max_left _ _))
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hpred_bG (k : κ) : IsStronglyPredictable ℱ (bG k) :=
    (hcomp_pred hg'_cont).mul (hX.isStronglyPredictable_diff k)
  have hbdd_bG (T : ℝ≥0) : ∃ M : ℝ, ∀ k : κ, ∀ t ≤ T, ∀ ω, |bG k t ω| ≤ M := by
    obtain ⟨Mg', hMg'⟩ := hcomp_bdd hg'_cont T
    obtain ⟨Mb, hMb⟩ := hX.local_bound_diff T
    refine ⟨max 0 Mg' * max 0 Mb, fun k t ht ω ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hMg' t ht ω).trans (le_max_right _ _))
      ((hMb k t ht ω).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
  have hbi_bG (k : κ) : BrownianIntegrable ℱ P (bG k) :=
    brownianIntegrable_of_local_bound (hpred_bG k) fun T ↦ by
      obtain ⟨M, hM⟩ := hbdd_bG T; exact ⟨M, hM k⟩
  refine ⟨hcomp_pred hg_cont, hX.ae_continuous_X.mono fun _ h ↦ hg_cont.comp h,
    hcomp_bdd hg_cont, hpred_aG, hbdd_aG, hpred_bG, hbdd_bG, fun t ↦ ?_⟩
  obtain ⟨MX, hMX⟩ := hX.local_bound_X t
  obtain ⟨Ma, hMa⟩ := hX.local_bound_drift t
  obtain ⟨Mb, hMb⟩ := hX.local_bound_diff t
  let R : ℝ := max 1 MX
  have hR1 : 1 ≤ R := le_max_left 1 MX
  have hR_nn : 0 ≤ R := by linarith
  have hX_R : ∀ s ≤ t, ∀ ω, |X s ω| ≤ R := fun s hs ω ↦ (hMX s hs ω).trans (le_max_right 1 MX)
  let Ma' := max 0 Ma; let Mb' := max 0 Mb
  let gN (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.range N, c n * x ^ n
  let gN' (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.range N, c n * powDeriv n x
  let gN'' (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.range N, c n * powDeriv2 n x
  let tail (N : ℕ) : ℝ := ∑' m : ℕ, (4 * R) ^ (m + N) / (Nat.factorial (m + N) : ℝ)
  have htail_nn (N : ℕ) : 0 ≤ tail N := tsum_nonneg fun _ ↦ by positivity
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have hsum := Real.summable_pow_div_factorial (4 * R)
    have hlim := hsum.hasSum.tendsto_sum_nat
    have heq (N : ℕ) : tail N = (∑' n : ℕ, (4 * R) ^ n / (Nat.factorial n : ℝ)) -
        ∑ n ∈ Finset.range N, (4 * R) ^ n / (Nat.factorial n : ℝ) := by
      have hsplit := hsum.sum_add_tsum_nat_add N
      dsimp only [tail]; linarith
    have hrew : tail = fun N ↦ (∑' n : ℕ, (4 * R) ^ n / (Nat.factorial n : ℝ)) -
        ∑ n ∈ Finset.range N, (4 * R) ^ n / (Nat.factorial n : ℝ) := funext heq
    rw [hrew]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' n : ℕ, (4 * R) ^ n / (Nat.factorial n : ℝ))).sub hlim
  have hdiff_g (N : ℕ) {x : ℝ} (hx : |x| ≤ R) : |g x - gN N x| ≤ tail N := by
    refine abs_sub_partialSum_le_tail (hg x) (fun n ↦ ?_) N
    rw [abs_mul, abs_pow]
    have h1 := hc_le n
    have h2 : |x| ^ n ≤ (4 * R) ^ n := by
      rw [mul_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hx n).trans
        (le_mul_of_one_le_left (pow_nonneg hR_nn n) (one_le_pow₀ (by norm_num)))
    calc |c n| * |x| ^ n
        ≤ (1 / (Nat.factorial n : ℝ)) * (4 * R) ^ n :=
          mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) n) (by positivity)
      _ = (4 * R) ^ n / (Nat.factorial n : ℝ) := by ring
  have hdiff_g' (N : ℕ) {x : ℝ} (hx : |x| ≤ R) : |g' x - gN' N x| ≤ tail N := by
    refine abs_sub_partialSum_le_tail (hg' x) (fun n ↦ ?_) N
    rw [abs_mul]
    have h1 := hc_le n
    have h2 : |powDeriv n x| ≤ (4 * R) ^ n := by
      rw [mul_pow]
      exact (abs_powDeriv_le hR1 hx n).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by norm_num : (2 : ℝ) ≤ 4) n) (pow_nonneg hR_nn n))
    calc |c n| * |powDeriv n x|
        ≤ (1 / (Nat.factorial n : ℝ)) * (4 * R) ^ n :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (4 * R) ^ n / (Nat.factorial n : ℝ) := by ring
  have hdiff_g'' (N : ℕ) {x : ℝ} (hx : |x| ≤ R) : |g'' x - gN'' N x| ≤ tail N := by
    refine abs_sub_partialSum_le_tail (hg'' x) (fun n ↦ ?_) N
    rw [abs_mul]
    have h1 := hc_le n
    have h2 : |powDeriv2 n x| ≤ (4 * R) ^ n := by
      rw [mul_pow]; exact abs_powDeriv2_le hR1 hx n
    calc |c n| * |powDeriv2 n x|
        ≤ (1 / (Nat.factorial n : ℝ)) * (4 * R) ^ n :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (4 * R) ^ n / (Nat.factorial n : ℝ) := by ring
  let aN (N : ℕ) : ℝ≥0 → MultiWienerSpace κ → ℝ := fun s ω ↦
    gN' N (X s ω) * a s ω + (1 / 2 : ℝ) * gN'' N (X s ω) * ∑ k : κ, (b k s ω) ^ 2
  let bN (N : ℕ) : κ → ℝ≥0 → MultiWienerSpace κ → ℝ := fun k s ω ↦ gN' N (X s ω) * b k s ω
  have hN_ito (N : ℕ) :
      IsBoundedMultiItoProcess (fun s ω ↦ gN N (X s ω)) (fun ω ↦ gN N (X₀ ω)) (aN N) (bN N) := by
    have hsum := isBoundedMultiItoProcess_finsetSum (Finset.range N)
      fun n _ ↦ (hX.pow n).const_mul (c n)
    refine isBoundedMultiItoProcess_congr_drift_diff hsum (fun s ω ↦ ?_) (fun k s ω ↦ ?_)
    · simp only [aN, gN', gN'', Finset.sum_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun n _ ↦ by ring
      · calc ∑ x ∈ Finset.range N,
              c x * ((1 / 2 : ℝ) * powDeriv2 x (X s ω) * ∑ k : κ, (b k s ω) ^ 2)
            = ∑ x ∈ Finset.range N,
                ((1 / 2 : ℝ) * (c x * powDeriv2 x (X s ω))) * ∑ k : κ, (b k s ω) ^ 2 :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (∑ x ∈ Finset.range N, (1 / 2 : ℝ) * (c x * powDeriv2 x (X s ω))) *
                ∑ k : κ, (b k s ω) ^ 2 := (Finset.sum_mul _ _ _).symm
          _ = (1 / 2 : ℝ) * (∑ n ∈ Finset.range N, c n * powDeriv2 n (X s ω)) *
                ∑ k : κ, (b k s ω) ^ 2 := by rw [← Finset.mul_sum]
    · simp only [bN, gN', Finset.sum_mul, mul_assoc]
  let LHS : MultiWienerSpace κ → ℝ := fun ω ↦
    g (X t ω) - (g (X₀ ω) + (∫ s in Set.Ioc 0 t, aG s ω ∂nnvolume) + multiItoIntegral bG t ω)
  have hLHS_int : Integrable LHS P := by
    obtain ⟨Mg, hMg⟩ := hcomp_bdd hg_cont t
    obtain ⟨MaG, hMaG⟩ := hbdd_aG t
    have hgXt : Integrable (fun ω ↦ g (X t ω)) P :=
      (integrable_const (max 0 Mg)).mono'
        (((hcomp_pred hg_cont).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact (hMg t le_rfl ω).trans (le_max_right _ _))
    have hgX0 : Integrable (fun ω ↦ g (X₀ ω)) P :=
      ((integrable_const (max 0 Mg)).mono'
        (((hcomp_pred hg_cont).stronglyAdapted 0).mono (ℱ.le 0)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact (hMg 0 zero_le ω).trans (le_max_right _ _))).congr
        (hX.zero_ae_eq.mono fun ω hω ↦ by simp [hω])
    have haG_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, aG s ω ∂nnvolume) P := by
      have hprod : Integrable (Function.uncurry aG) ((timeMeasure t).prod P) :=
        (integrable_const (max 0 MaG)).mono'
          (hpred_aG.mono ℱ.predictable_le_prod).aestronglyMeasurable
          (by
            filter_upwards [ae_fst_mem_Ioc_timeMeasure_prod (P := P) t] with p hp
            rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
            exact (hMaG p.1 hp.2 p.2).trans (le_max_right _ _))
      simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
        hprod.integral_prod_right
    have hbG_int : Integrable (multiItoIntegral bG t) P :=
      integrable_finsetSum Finset.univ fun k _ ↦
        ((hW k).memLp_itoIntegral (hcW k) (hbi_bG k) t).integrable one_le_two
    exact hgXt.sub ((hgX0.add haG_int).add hbG_int)
  let Ctot : ℝ := 2 + (t : ℝ) * (Ma' + (1 / 2 : ℝ) * (Fintype.card κ : ℝ) * Mb' ^ 2) +
    (Fintype.card κ : ℝ) * Real.sqrt (t : ℝ) * Mb'
  have hbound_N (N : ℕ) : ∫ ω, |LHS ω| ∂P ≤ Ctot * tail N := by
    let Δb (k : κ) : ℝ≥0 → MultiWienerSpace κ → ℝ := fun s ω ↦ bG k s ω - bN N k s ω
    have hbi_Δb (k : κ) : BrownianIntegrable ℱ P (Δb k) := by
      refine brownianIntegrable_of_local_bound
        ((hpred_bG k).sub ((hN_ito N).isStronglyPredictable_diff k)) fun T ↦ ?_
      obtain ⟨M1, hM1⟩ := hbdd_bG T
      obtain ⟨M2, hM2⟩ := (hN_ito N).local_bound_diff T
      exact ⟨M1 + M2, fun s hs ω ↦
        (abs_sub _ _).trans (add_le_add (hM1 k s hs ω) (hM2 k s hs ω))⟩
    have hito_sub (k : κ) : (hW k).itoIntegral (Δb k) t =ᵐ[P]
        fun ω ↦ (hW k).itoIntegral (bG k) t ω - (hW k).itoIntegral (bN N k) t ω :=
      ((hW k).itoIntegral_sub_indist (hcW k) (hbi_bG k)
        ((hN_ito N).brownianIntegrable_diff k)).ae_eq_eval t
    have hito_L1 (k : κ) :
        ∫ ω, |(hW k).itoIntegral (Δb k) t ω| ∂P ≤ Real.sqrt (t : ℝ) * Mb' * tail N := by
      have hmem := (hW k).memLp_itoIntegral (hcW k) (hbi_Δb k) t
      have hiso := (hW k).integral_sq_itoIntegral (hcW k) (hbi_Δb k) t
      have hsq_le : ∫ p, (Δb k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤
          (t : ℝ) * (Mb' * tail N) ^ 2 := by
        have hvol : ((timeMeasure t).prod P).real Set.univ = (t : ℝ) := by
          rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := P), mul_one,
            timeMeasure_eq_nnvolume_restrict, Measure.restrict_apply_univ,
            nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
        calc ∫ p, (Δb k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)
            ≤ ∫ _p, (Mb' * tail N) ^ 2 ∂((timeMeasure t).prod P) := by
              refine integral_mono_ae ((hbi_Δb k).memLp_timeMeasure t).integrable_sq
                (integrable_const _) ?_
              filter_upwards [ae_fst_mem_Ioc_timeMeasure_prod (P := P) t] with p hp
              have hfac : Δb k p.1 p.2 = (g' (X p.1 p.2) - gN' N (X p.1 p.2)) * b k p.1 p.2 := by
                dsimp only [Δb, bG, bN]; ring
              rw [hfac, ← sq_abs, abs_mul]
              have hle : |g' (X p.1 p.2) - gN' N (X p.1 p.2)| * |b k p.1 p.2| ≤
                  Mb' * tail N := by
                rw [mul_comm Mb']
                exact mul_le_mul (hdiff_g' N (hX_R p.1 hp.2 p.2))
                  ((hMb k p.1 hp.2 p.2).trans (le_max_right _ _)) (abs_nonneg _) (htail_nn N)
              exact pow_le_pow_left₀ (by positivity) hle 2
          _ = (t : ℝ) * (Mb' * tail N) ^ 2 := by
              rw [integral_const, hvol, smul_eq_mul]
      calc ∫ ω, |(hW k).itoIntegral (Δb k) t ω| ∂P
          ≤ Real.sqrt (∫ ω, ((hW k).itoIntegral (Δb k) t ω) ^ 2 ∂P) :=
            integral_abs_le_sqrt_integral_sq hmem
        _ = Real.sqrt (∫ p, (Δb k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)) := by rw [hiso]
        _ ≤ Real.sqrt ((t : ℝ) * (Mb' * tail N) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (t : ℝ) * Mb' * tail N := by
            rw [Real.sqrt_mul t.coe_nonneg,
              Real.sqrt_sq (mul_nonneg (le_max_left _ _) (htail_nn N)), mul_assoc]
    let cDet : ℝ := (2 + (t : ℝ) * (Ma' + (1 / 2 : ℝ) * (Fintype.card κ : ℝ) * Mb' ^ 2)) * tail N
    have hpt : (fun ω ↦ |LHS ω|) ≤ᵐ[P]
        fun ω ↦ cDet + ∑ k : κ, |(hW k).itoIntegral (Δb k) t ω| := by
      have hae_aG := ae_integrableOn_and_continuous_integral_Ioc
        (brownianIntegrable_of_local_bound hpred_aG hbdd_aG)
      have hae_aN := ae_integrableOn_and_continuous_integral_Ioc
        (brownianIntegrable_of_local_bound (hN_ito N).isStronglyPredictable_drift
          (hN_ito N).local_bound_drift)
      filter_upwards [(hN_ito N).ae_eq t, hX.zero_ae_eq, hae_aG, hae_aN,
        ae_all_iff.mpr hito_sub] with ω hNeq hX0 haG_i haN_i hsub
      have hX0_R : |X₀ ω| ≤ R := by rw [← hX0]; exact hX_R 0 zero_le ω
      have hLHS_rew : LHS ω = (g (X t ω) - gN N (X t ω)) - (g (X₀ ω) - gN N (X₀ ω)) -
          (∫ s in Set.Ioc 0 t, (aG s ω - aN N s ω) ∂nnvolume) -
          ∑ k : κ, (hW k).itoIntegral (Δb k) t ω := by
        have hmi_sub : multiItoIntegral bG t ω - multiItoIntegral (bN N) t ω =
            ∑ k : κ, (hW k).itoIntegral (Δb k) t ω := by
          simp only [multiItoIntegral_apply, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ (hsub k).symm
        have hint_sub : (∫ s in Set.Ioc 0 t, aG s ω ∂nnvolume) -
            (∫ s in Set.Ioc 0 t, aN N s ω ∂nnvolume) =
            ∫ s in Set.Ioc 0 t, (aG s ω - aN N s ω) ∂nnvolume :=
          (integral_sub (haG_i.1 t) (haN_i.1 t)).symm
        dsimp only [LHS]; linarith
      have hdrift_bd : |∫ s in Set.Ioc 0 t, (aG s ω - aN N s ω) ∂nnvolume| ≤
          (t : ℝ) * ((Ma' + (1 / 2 : ℝ) * (Fintype.card κ : ℝ) * Mb' ^ 2) * tail N) := by
        have hbd := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Set.Ioc 0 t)
          (C := (Ma' + (1 / 2 : ℝ) * (Fintype.card κ : ℝ) * Mb' ^ 2) * tail N)
          (by simp [nnvolume_Ioc]) (f := fun s ↦ aG s ω - aN N s ω) fun s hs ↦ by
          rw [Real.norm_eq_abs]
          have hfac : aG s ω - aN N s ω = (g' (X s ω) - gN' N (X s ω)) * a s ω +
              (1 / 2 : ℝ) * (g'' (X s ω) - gN'' N (X s ω)) * ∑ k : κ, (b k s ω) ^ 2 := by
            dsimp only [aG, aN]; ring
          rw [hfac]
          have ht1 : |(g' (X s ω) - gN' N (X s ω)) * a s ω| ≤ tail N * Ma' := by
            rw [abs_mul]
            exact mul_le_mul (hdiff_g' N (hX_R s hs.2 ω))
              ((hMa s hs.2 ω).trans (le_max_right _ _)) (abs_nonneg _) (htail_nn N)
          have hsum_b : ∑ k : κ, (b k s ω) ^ 2 ≤ (Fintype.card κ : ℝ) * Mb' ^ 2 := by
            calc ∑ k : κ, (b k s ω) ^ 2
                ≤ ∑ _k : κ, Mb' ^ 2 := Finset.sum_le_sum fun k _ ↦ by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _)
                    ((hMb k s hs.2 ω).trans (le_max_right _ _)) 2
              _ = (Fintype.card κ : ℝ) * Mb' ^ 2 := by simp
          have hsum_nn : 0 ≤ ∑ k : κ, (b k s ω) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have ht2 : |(1 / 2 : ℝ) * (g'' (X s ω) - gN'' N (X s ω)) * ∑ k : κ, (b k s ω) ^ 2| ≤
              (1 / 2 : ℝ) * tail N * ((Fintype.card κ : ℝ) * Mb' ^ 2) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg hsum_nn]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hdiff_g'' N (hX_R s hs.2 ω))
              (by positivity)) hsum_b hsum_nn (mul_nonneg (by positivity) (htail_nn N))
          exact (abs_add_le _ _).trans (by linarith)
        rw [Real.norm_eq_abs, Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal] at hbd
        exact hbd.trans_eq (mul_comm _ _)
      have h1 := hdiff_g N (hX_R t le_rfl ω)
      have h2 := hdiff_g N hX0_R
      have h4 : |∑ k : κ, (hW k).itoIntegral (Δb k) t ω| ≤
          ∑ k : κ, |(hW k).itoIntegral (Δb k) t ω| := Finset.abs_sum_le_sum_abs _ _
      rw [hLHS_rew]
      have htri : |(g (X t ω) - gN N (X t ω)) - (g (X₀ ω) - gN N (X₀ ω)) -
            (∫ s in Set.Ioc 0 t, (aG s ω - aN N s ω) ∂nnvolume) -
            ∑ k : κ, (hW k).itoIntegral (Δb k) t ω| ≤
          |g (X t ω) - gN N (X t ω)| + |g (X₀ ω) - gN N (X₀ ω)| +
            |∫ s in Set.Ioc 0 t, (aG s ω - aN N s ω) ∂nnvolume| +
            |∑ k : κ, (hW k).itoIntegral (Δb k) t ω| := by
        exact (abs_sub _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      have hcDet : 2 * tail N +
          (t : ℝ) * ((Ma' + (1 / 2 : ℝ) * (Fintype.card κ : ℝ) * Mb' ^ 2) * tail N) = cDet := by
        dsimp only [cDet]; ring
      linarith
    have hrhs_int : Integrable (fun ω ↦ cDet + ∑ k : κ, |(hW k).itoIntegral (Δb k) t ω|) P :=
      (integrable_const cDet).add (integrable_finsetSum Finset.univ fun k _ ↦
        (((hW k).memLp_itoIntegral (hcW k) (hbi_Δb k) t).integrable one_le_two).abs)
    calc ∫ ω, |LHS ω| ∂P
        ≤ ∫ ω, (cDet + ∑ k : κ, |(hW k).itoIntegral (Δb k) t ω|) ∂P :=
          integral_mono_ae hLHS_int.abs hrhs_int hpt
      _ = cDet + ∑ k : κ, ∫ ω, |(hW k).itoIntegral (Δb k) t ω| ∂P := by
          rw [integral_add (integrable_const cDet) (integrable_finsetSum Finset.univ fun k _ ↦
              (((hW k).memLp_itoIntegral (hcW k) (hbi_Δb k) t).integrable one_le_two).abs),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_finsetSum Finset.univ fun k _ ↦
              (((hW k).memLp_itoIntegral (hcW k) (hbi_Δb k) t).integrable one_le_two).abs]
      _ ≤ cDet + ∑ _k : κ, (Real.sqrt (t : ℝ) * Mb' * tail N) :=
          add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ hito_L1 k)
      _ = Ctot * tail N := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cDet, Ctot]; ring
  have hlim0 : Tendsto (fun N ↦ Ctot * tail N) atTop (𝓝 0) := by
    simpa only [mul_zero] using htail_lim.const_mul Ctot
  have hint_zero : ∫ ω, |LHS ω| ∂P = 0 :=
    le_antisymm (ge_of_tendsto hlim0 (.of_forall hbound_N))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hLHS_int.abs).mp hint_zero
  filter_upwards [hae0] with ω hω
  have h0 : LHS ω = 0 := abs_eq_zero.mp hω
  dsimp only [LHS] at h0; linarith

/-- **1D Exponential Itô formula**: `exp(X_t)` for a locally bounded multi-Brownian Itô process. -/
theorem IsBoundedMultiItoProcess.comp_exp
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b) :
    IsBoundedMultiItoProcess (fun t ω ↦ Real.exp (X t ω)) (fun ω ↦ Real.exp (X₀ ω))
      (fun t ω ↦ Real.exp (X t ω) * a t ω +
        (1 / 2 : ℝ) * Real.exp (X t ω) * ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ Real.exp (X t ω) * b k t ω) := by
  have hexp (x : ℝ) : HasSum (fun n : ℕ ↦ (1 / (Nat.factorial n : ℝ)) * x ^ n) (Real.exp x) := by
    have h := NormedSpace.expSeries_div_hasSum_exp x
    rw [← Real.exp_eq_exp_ℝ] at h
    refine h.congr_fun fun n ↦ by ring
  refine hX.comp_powerSeries (fun n ↦ 1 / (Nat.factorial n : ℝ))
    (fun n ↦ by rw [abs_of_nonneg (by positivity)]) Real.exp Real.exp Real.exp
    Real.continuous_exp Real.continuous_exp Real.continuous_exp hexp (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, powDeriv_zero, mul_zero, sub_zero]
    refine (hexp x).congr_fun fun m ↦ ?_
    simp only [powDeriv_succ, Nat.factorial_succ, Nat.cast_mul]
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [← hasSum_nat_add_iff' 2]
    have hsum2 : ∑ i ∈ Finset.range 2, (1 / (Nat.factorial i : ℝ)) * powDeriv2 i x = 0 := by
      simp [Finset.sum_range_succ]
    rw [hsum2, sub_zero]
    refine (hexp x).congr_fun fun m ↦ ?_
    simp only [powDeriv2_add_two, Nat.factorial_succ, Nat.cast_mul]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp

private noncomputable def cosCoeff (n : ℕ) : ℝ :=
  if Even n then (-1 : ℝ) ^ (n / 2) / (Nat.factorial n : ℝ) else 0

private noncomputable def sinCoeff (n : ℕ) : ℝ :=
  if Odd n then (-1 : ℝ) ^ (n / 2) / (Nat.factorial n : ℝ) else 0

private lemma abs_cosCoeff_le (n : ℕ) : |cosCoeff n| ≤ 1 / (Nat.factorial n : ℝ) := by
  unfold cosCoeff
  split_ifs
  · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
  · rw [abs_zero]; positivity

private lemma abs_sinCoeff_le (n : ℕ) : |sinCoeff n| ≤ 1 / (Nat.factorial n : ℝ) := by
  unfold sinCoeff
  split_ifs
  · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
  · rw [abs_zero]; positivity

private lemma cosCoeff_succ_mul (n : ℕ) :
    cosCoeff (n + 1) * ((n + 1 : ℕ) : ℝ) = -sinCoeff n := by
  unfold cosCoeff sinCoeff
  by_cases h : Even n
  · have h1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using h
    have h2 : ¬ Odd n := Nat.not_odd_iff_even.mpr h
    simp [h1, h2]
  · have h2 : Odd n := Nat.not_even_iff_odd.mp h
    have h1 : Even (n + 1) := Nat.even_add_one.mpr h
    simp only [h1, h2, ↓reduceIte]
    obtain ⟨m, rfl⟩ := h2
    have hdiv1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hdiv2 : (2 * m + 1) / 2 = m := by omega
    rw [hdiv1, hdiv2, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hne : ((2 * m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp

private lemma sinCoeff_succ_mul (n : ℕ) :
    sinCoeff (n + 1) * ((n + 1 : ℕ) : ℝ) = cosCoeff n := by
  unfold cosCoeff sinCoeff
  by_cases h : Even n
  · have h1 : Odd (n + 1) := h.add_one
    simp only [h, h1, ↓reduceIte]
    obtain ⟨m, rfl⟩ := h
    have hdiv1 : (m + m + 1) / 2 = m := by omega
    have hdiv2 : (m + m) / 2 = m := by omega
    rw [hdiv1, hdiv2, Nat.factorial_succ, Nat.cast_mul]
    have hne : ((m + m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · have h1 : ¬ Odd (n + 1) := by
      rw [Nat.odd_add_one, not_not]; exact Nat.not_even_iff_odd.mp h
    simp [h, h1]

private lemma hasSum_cosCoeff (x : ℝ) : HasSum (fun n : ℕ ↦ cosCoeff n * x ^ n) (Real.cos x) := by
  have hsum_abs : Summable (fun n : ℕ ↦ |cosCoeff n * x ^ n|) := by
    refine (Real.summable_pow_div_factorial |x|).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
    rw [abs_mul, abs_pow]
    calc |cosCoeff n| * |x| ^ n
        ≤ (1 / (Nat.factorial n : ℝ)) * |x| ^ n :=
          mul_le_mul_of_nonneg_right (abs_cosCoeff_le n) (pow_nonneg (abs_nonneg _) n)
      _ = |x| ^ n / (Nat.factorial n : ℝ) := by ring
  have hsum : Summable (fun n : ℕ ↦ cosCoeff n * x ^ n) := hsum_abs.of_abs
  have hlim_all := hsum.hasSum.tendsto_sum_nat
  have hlim_sub := hlim_all.comp (tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n two_pos)
    tendsto_id)
  have hlim_cos := (Real.hasSum_cos x).tendsto_sum_nat
  have heq_part (N : ℕ) :
      ∑ n ∈ Finset.range (2 * N), cosCoeff n * x ^ n =
        ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, by omega⟩
      have heven : Even (2 * k) := ⟨k, by omega⟩
      simp only [cosCoeff, hodd, heven, ↓reduceIte, zero_mul, add_zero]
      have hdiv : (2 * k) / 2 = k := by omega
      rw [hdiv]; ring
  have htsum_eq : ∑' n : ℕ, cosCoeff n * x ^ n = Real.cos x :=
    tendsto_nhds_unique (hlim_sub.congr heq_part) hlim_cos
  rw [← htsum_eq]
  exact hsum.hasSum

private lemma hasSum_sinCoeff (x : ℝ) : HasSum (fun n : ℕ ↦ sinCoeff n * x ^ n) (Real.sin x) := by
  have hsum_abs : Summable (fun n : ℕ ↦ |sinCoeff n * x ^ n|) := by
    refine (Real.summable_pow_div_factorial |x|).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
    rw [abs_mul, abs_pow]
    calc |sinCoeff n| * |x| ^ n
        ≤ (1 / (Nat.factorial n : ℝ)) * |x| ^ n :=
          mul_le_mul_of_nonneg_right (abs_sinCoeff_le n) (pow_nonneg (abs_nonneg _) n)
      _ = |x| ^ n / (Nat.factorial n : ℝ) := by ring
  have hsum : Summable (fun n : ℕ ↦ sinCoeff n * x ^ n) := hsum_abs.of_abs
  have hlim_all := hsum.hasSum.tendsto_sum_nat
  have hlim_sub := hlim_all.comp (tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n two_pos)
    tendsto_id)
  have hlim_sin := (Real.hasSum_sin x).tendsto_sum_nat
  have heq_part (N : ℕ) :
      ∑ n ∈ Finset.range (2 * N), sinCoeff n * x ^ n =
        ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * x ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have hodd : Odd (2 * k + 1) := ⟨k, by omega⟩
      have heven : ¬ Odd (2 * k) := by rw [Nat.not_odd_iff_even]; exact ⟨k, by omega⟩
      simp only [sinCoeff, hodd, heven, ↓reduceIte, zero_mul, add_zero]
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv]; ring
  have htsum_eq : ∑' n : ℕ, sinCoeff n * x ^ n = Real.sin x :=
    tendsto_nhds_unique (hlim_sub.congr heq_part) hlim_sin
  rw [← htsum_eq]
  exact hsum.hasSum

/-- **1D Cosine Itô formula**: `cos(X_t)` for a locally bounded multi-Brownian Itô process. -/
theorem IsBoundedMultiItoProcess.comp_cos
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b) :
    IsBoundedMultiItoProcess (fun t ω ↦ Real.cos (X t ω)) (fun ω ↦ Real.cos (X₀ ω))
      (fun t ω ↦ (-Real.sin (X t ω)) * a t ω +
        (1 / 2 : ℝ) * (-Real.cos (X t ω)) * ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ (-Real.sin (X t ω)) * b k t ω) := by
  refine hX.comp_powerSeries cosCoeff abs_cosCoeff_le Real.cos (fun x ↦ -Real.sin x)
    (fun x ↦ -Real.cos x) Real.continuous_cos Real.continuous_sin.neg Real.continuous_cos.neg
    hasSum_cosCoeff (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, powDeriv_zero, mul_zero, sub_zero]
    refine (hasSum_sinCoeff x).neg.congr_fun fun m ↦ ?_
    rw [powDeriv_succ, ← mul_assoc, cosCoeff_succ_mul]; ring
  · rw [← hasSum_nat_add_iff' 2]
    have h0 : ∑ i ∈ Finset.range 2, cosCoeff i * powDeriv2 i x = 0 := by
      simp [Finset.sum_range_succ]
    rw [h0, sub_zero]
    refine (hasSum_cosCoeff x).neg.congr_fun fun m ↦ ?_
    have hstep : cosCoeff (m + 2) * powDeriv2 (m + 2) x = -cosCoeff m * x ^ m := by
      calc cosCoeff (m + 2) * powDeriv2 (m + 2) x
          = (cosCoeff (m + 2) * ((m + 2 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) * x ^ m := by
            simp only [powDeriv2_add_two]; ring
        _ = (-sinCoeff (m + 1)) * ((m + 1 : ℕ) : ℝ) * x ^ m := by rw [cosCoeff_succ_mul (m + 1)]
        _ = -(sinCoeff (m + 1) * ((m + 1 : ℕ) : ℝ)) * x ^ m := by ring
        _ = -cosCoeff m * x ^ m := by rw [sinCoeff_succ_mul m]
    rw [hstep]; ring

/-- **1D Sine Itô formula**: `sin(X_t)` for a locally bounded multi-Brownian Itô process. -/
theorem IsBoundedMultiItoProcess.comp_sin
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b) :
    IsBoundedMultiItoProcess (fun t ω ↦ Real.sin (X t ω)) (fun ω ↦ Real.sin (X₀ ω))
      (fun t ω ↦ Real.cos (X t ω) * a t ω +
        (1 / 2 : ℝ) * (-Real.sin (X t ω)) * ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ Real.cos (X t ω) * b k t ω) := by
  refine hX.comp_powerSeries sinCoeff abs_sinCoeff_le Real.sin Real.cos (fun x ↦ -Real.sin x)
    Real.continuous_sin Real.continuous_cos Real.continuous_sin.neg
    hasSum_sinCoeff (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, powDeriv_zero, mul_zero, sub_zero]
    refine (hasSum_cosCoeff x).congr_fun fun m ↦ ?_
    rw [powDeriv_succ, ← mul_assoc, sinCoeff_succ_mul]
  · rw [← hasSum_nat_add_iff' 2]
    have h0 : ∑ i ∈ Finset.range 2, sinCoeff i * powDeriv2 i x = 0 := by
      simp [Finset.sum_range_succ]
    rw [h0, sub_zero]
    refine (hasSum_sinCoeff x).neg.congr_fun fun m ↦ ?_
    have hstep : sinCoeff (m + 2) * powDeriv2 (m + 2) x = -sinCoeff m * x ^ m := by
      calc sinCoeff (m + 2) * powDeriv2 (m + 2) x
          = (sinCoeff (m + 2) * ((m + 2 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) * x ^ m := by
            simp only [powDeriv2_add_two]; ring
        _ = (cosCoeff (m + 1)) * ((m + 1 : ℕ) : ℝ) * x ^ m := by rw [sinCoeff_succ_mul (m + 1)]
        _ = (-sinCoeff m) * x ^ m := by rw [cosCoeff_succ_mul m]
        _ = -sinCoeff m * x ^ m := by ring
    rw [hstep]; ring

end PowerSeriesIto

end ProbabilityTheory
