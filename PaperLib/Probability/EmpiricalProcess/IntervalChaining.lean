module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Topology.Instances.Real.DyadicGrid

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Normalized Interval $L^p$ Norms, Majorizing Measures, and Dyadic Chaining

Normalized interval Lebesgue measure $m_J$, normalized $L^p(m_J)$ norms on `[NormedAddCommGroup E]`,
Minkowski and finite-supremum inequalities, Chebyshev/Markov level-set bounds, majorizing measure
integrals on $[u, v]$, and multiscale dyadic chaining $L^p(m_J)$-supremum inequalities.

## Main declarations

- `ProbabilityTheory.normalizedIntervalMeasure`, `ProbabilityTheory.intervalLpNorm`,
  `ProbabilityTheory.intervalLpNorm_add_le`, `ProbabilityTheory.intervalLpNorm_sum_le`,
  `ProbabilityTheory.intervalLpNorm_sup'_le`,
  `ProbabilityTheory.intervalLpNorm_sup'_le_card_mul_sup'`,
  `ProbabilityTheory.volume_real_Icc_gt_le_of_intervalLpNorm_le`,
  `ProbabilityTheory.volume_real_Icc_le_ge_of_intervalLpNorm_le`,
  `ProbabilityTheory.HasLpIncrementBound`, `ProbabilityTheory.majorizingMeasureIntegral`,
  `ProbabilityTheory.majorizingMeasureSup`, `ProbabilityTheory.majorizingMeasureSup_le`,
  `ProbabilityTheory.talagrandIntervalConst`,
  `ProbabilityTheory.biSup_Icc_eq_sSup_image_of_continuousOn`,
  `ProbabilityTheory.sSup_image_Icc_eq_iSup_dyadicPoint`,
  `ProbabilityTheory.intervalLpNorm_sup_sub_le`, `ProbabilityTheory.intervalLpNorm_sup_le`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Normalized Interval Measure and $L^p(m_J)$ Norms -/

section NormalizedMeasure

/-- Normalized interval Lebesgue measure $m_{[a, b]}$ on $\mathbb{R}$ (zero when $b \le a$). -/
noncomputable def normalizedIntervalMeasure (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)

/-- Definitional expansion of `normalizedIntervalMeasure`. -/
lemma normalizedIntervalMeasure_def (a b : ℝ) : normalizedIntervalMeasure a b =
    (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b) := rfl

/-- On $b \le a$, `normalizedIntervalMeasure a b` is the zero measure. -/
@[simp, grind =] theorem normalizedIntervalMeasure_of_le {a b : ℝ} (hba : b ≤ a) :
    normalizedIntervalMeasure a b = 0 := by
  rw [normalizedIntervalMeasure_def, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    Set.Ioc_eq_empty (not_lt.mpr hba), Measure.restrict_empty, smul_zero]

/-- On $a < b$, `normalizedIntervalMeasure a b` is a probability measure. -/
theorem isProbabilityMeasure_normalizedIntervalMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (normalizedIntervalMeasure a b) :=
  ⟨by rw [normalizedIntervalMeasure_def, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    smul_eq_mul, ENNReal.inv_mul_cancel (by simpa [sub_pos] using hab) ENNReal.ofReal_ne_top]⟩

/-- For all $a, b \in \mathbb{R}$, `normalizedIntervalMeasure a b` is a finite measure. -/
instance instIsFiniteMeasureNormalizedIntervalMeasure (a b : ℝ) :
    IsFiniteMeasure (normalizedIntervalMeasure a b) := by
  rcases lt_or_ge a b with hab | hba
  · refine ⟨?_⟩
    rw [(isProbabilityMeasure_normalizedIntervalMeasure hab).measure_univ]
    exact ENNReal.one_lt_top
  · rw [normalizedIntervalMeasure_of_le hba]; infer_instance

/-- Evaluation of `normalizedIntervalMeasure a b` on a set $s$. -/
theorem normalizedIntervalMeasure_apply (a b : ℝ) (s : Set ℝ) :
    normalizedIntervalMeasure a b s =
      (ENNReal.ofReal (b - a))⁻¹ * volume (s ∩ Set.Icc a b) := by
  rw [normalizedIntervalMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc]

/-- Real-valued evaluation of `normalizedIntervalMeasure a b` on an arbitrary set $s$. -/
theorem normalizedIntervalMeasure_real_apply (a b : ℝ) (s : Set ℝ) :
    (normalizedIntervalMeasure a b).real s = volume.real (s ∩ Set.Icc a b) / (b - a) := by
  rw [measureReal_def, normalizedIntervalMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rcases lt_or_ge a b with hab | hba
  · rw [ENNReal.toReal_ofReal (sub_pos.mpr hab).le, ← measureReal_def, inv_mul_eq_div]
  · have hvol : volume (s ∩ Set.Icc a b) = 0 := measure_mono_null Set.inter_subset_right
      (by rw [Real.volume_Icc, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hba)])
    simp [measureReal_def, hvol]

/-- Almost every point under `normalizedIntervalMeasure a b` lies in $[a, b]$. -/
theorem ae_mem_Icc_normalizedIntervalMeasure (a b : ℝ) :
    ∀ᵐ θ ∂normalizedIntervalMeasure a b, θ ∈ Set.Icc a b := by
  have h : {x | x ∉ Set.Icc a b} ∩ Set.Icc a b = ∅ := by ext; simp
  rw [ae_iff, normalizedIntervalMeasure_apply, h, measure_empty, mul_zero]

/-- Bochner integral formula against `normalizedIntervalMeasure a b` for $a \le b$. -/
theorem integral_normalizedIntervalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ θ, f θ ∂normalizedIntervalMeasure a b = (b - a)⁻¹ • ∫ θ in a..b, f θ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · rw [normalizedIntervalMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (sub_pos.mpr hlt).le, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab]

/-- Every `[a, b]`-continuous function lies in $L^q(m_{[a, b]})$ for all $q \in [0, \infty]$. -/
theorem memLp_normalizedIntervalMeasure {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    (q : ℝ≥0∞) {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b)) :
    MemLp f q (normalizedIntervalMeasure a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove
  exact MemLp.of_bound (by rw [normalizedIntervalMeasure_def]; exact
    (hf.aestronglyMeasurable measurableSet_Icc).smul_measure _) C
    ((ae_mem_Icc_normalizedIntervalMeasure a b).mono fun _ hθ ↦ hC ⟨_, hθ, rfl⟩)

end NormalizedMeasure

section IntervalLpNorm
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Normalized $L^p(m_{[a, b]})$ norm $(\int \|f(\theta)\|^p\,dm_{[a, b]}(\theta))^{1/p}$. -/
noncomputable def intervalLpNorm (a b p : ℝ) (f : ℝ → E) : ℝ :=
  (∫ θ, ‖f θ‖ ^ p ∂normalizedIntervalMeasure a b) ^ p⁻¹

/-- Definitional expansion of `intervalLpNorm`. -/
lemma intervalLpNorm_def (a b p : ℝ) (f : ℝ → E) : intervalLpNorm a b p f =
    (∫ θ, ‖f θ‖ ^ p ∂normalizedIntervalMeasure a b) ^ p⁻¹ := rfl

/-- For $a \le b$, `intervalLpNorm` agrees with the normalized interval integral formula. -/
theorem intervalLpNorm_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (p : ℝ) (f : ℝ → E) :
    intervalLpNorm a b p f = ((b - a)⁻¹ * ∫ θ in a..b, ‖f θ‖ ^ p) ^ p⁻¹ := by
  rw [intervalLpNorm_def, integral_normalizedIntervalMeasure hab, smul_eq_mul]

/-- Unconditional nonnegativity of `intervalLpNorm`. -/
theorem intervalLpNorm_nonneg (a b p : ℝ) (f : ℝ → E) : 0 ≤ intervalLpNorm a b p f :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Raising `intervalLpNorm a b p f` to the $p$-th power recovers the $L^p$ moment ($p > 0$). -/
theorem intervalLpNorm_rpow_eq_integral {a b p : ℝ} (hp : 0 < p) (f : ℝ → E) :
    intervalLpNorm a b p f ^ p = ∫ θ, ‖f θ‖ ^ p ∂normalizedIntervalMeasure a b :=
  Real.rpow_inv_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hp.ne'

/-- On a degenerate interval $b \le a$, `intervalLpNorm` vanishes for $p > 0$. -/
@[simp, grind =] theorem intervalLpNorm_of_le {a b p : ℝ} (hba : b ≤ a) (hp : 0 < p)
    (f : ℝ → E) : intervalLpNorm a b p f = 0 := by
  rw [intervalLpNorm_def, normalizedIntervalMeasure_of_le hba, integral_zero_measure,
    Real.zero_rpow (inv_ne_zero hp.ne')]

/-- The normalized $L^p$ norm of a constant function on $a < b$ equals `‖c‖` for $p > 0$. -/
@[simp] theorem intervalLpNorm_const {a b p : ℝ} (hab : a < b) (hp : 0 < p) (c : E) :
    intervalLpNorm a b p (fun _ ↦ c) = ‖c‖ := by
  have hprob := isProbabilityMeasure_normalizedIntervalMeasure hab
  rw [intervalLpNorm_def, integral_const, @probReal_univ _ _ _ hprob, one_smul,
    Real.rpow_rpow_inv (norm_nonneg c) hp.ne']

/-- Negation invariance of `intervalLpNorm`. -/
theorem intervalLpNorm_neg (a b p : ℝ) (f : ℝ → E) :
    intervalLpNorm a b p (-f) = intervalLpNorm a b p f := by simp [intervalLpNorm_def]

/-- Positive homogeneity of `intervalLpNorm` under scalar multiplication for $p > 0$. -/
theorem intervalLpNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] {a b p : ℝ} (hp : 0 < p) (c : 𝕜) (f : ℝ → E) :
    intervalLpNorm a b p (c • f) = ‖c‖ * intervalLpNorm a b p f := by
  rw [intervalLpNorm_def, intervalLpNorm_def]; simp_rw [Pi.smul_apply, norm_smul,
    Real.mul_rpow (norm_nonneg c) (norm_nonneg _), integral_const_mul]
  rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_rpow_inv (norm_nonneg c) hp.ne']

private lemma intervalLpNorm_eq_toReal_eLpNorm_of_ae {a b p : ℝ} (hp : 0 < p) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (normalizedIntervalMeasure a b)) : intervalLpNorm a b p f =
      (MeasureTheory.eLpNorm f (ENNReal.ofReal p) (normalizedIntervalMeasure a b)).toReal := by
  rw [intervalLpNorm_def, MeasureTheory.toReal_eLpNorm,
    MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le]

/-- Bridge between `intervalLpNorm` and `eLpNorm` for `[a, b]`-continuous functions ($p > 0$). -/
theorem intervalLpNorm_eq_toReal_eLpNorm {a b p : ℝ} (hp : 0 < p) {f : ℝ → E}
    (hf : ContinuousOn f (Set.Icc a b)) : intervalLpNorm a b p f =
      (MeasureTheory.eLpNorm f (ENNReal.ofReal p) (normalizedIntervalMeasure a b)).toReal :=
  intervalLpNorm_eq_toReal_eLpNorm_of_ae hp
    (memLp_normalizedIntervalMeasure (ENNReal.ofReal p) hf).aestronglyMeasurable

private lemma intervalLpNorm_mono_norm_of_memLp {a b p : ℝ} (hp : 0 < p) {f : ℝ → E}
    {g : ℝ → F} (hf : AEStronglyMeasurable f (normalizedIntervalMeasure a b))
    (hg : MemLp g (ENNReal.ofReal p) (normalizedIntervalMeasure a b))
    (hle : ∀ᵐ θ ∂normalizedIntervalMeasure a b, ‖f θ‖ ≤ ‖g θ‖) :
    intervalLpNorm a b p f ≤ intervalLpNorm a b p g := by
  rw [intervalLpNorm_eq_toReal_eLpNorm_of_ae hp hf,
    intervalLpNorm_eq_toReal_eLpNorm_of_ae hp hg.aestronglyMeasurable]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf hle)

/-- Monotonicity of `intervalLpNorm` under pointwise norm domination on `[a, b]` ($p > 0$). -/
theorem intervalLpNorm_mono_norm {a b p : ℝ} (hp : 0 < p) {f : ℝ → E} {g : ℝ → F}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hle : ∀ θ ∈ Set.Icc a b, ‖f θ‖ ≤ ‖g θ‖) :
    intervalLpNorm a b p f ≤ intervalLpNorm a b p g :=
  intervalLpNorm_mono_norm_of_memLp hp
    (memLp_normalizedIntervalMeasure (ENNReal.ofReal p) hf).aestronglyMeasurable
    (memLp_normalizedIntervalMeasure (ENNReal.ofReal p) hg)
    ((ae_mem_Icc_normalizedIntervalMeasure a b).mono fun _ hθ ↦ hle _ hθ)

end IntervalLpNorm

/-! ### 2. Minkowski, Finite-Supremum, and Markov Bounds -/

section MinkowskiAndMarkov
variable {E : Type*} [NormedAddCommGroup E]

private lemma intervalLpNorm_add_le_of_memLp {a b p : ℝ} (hp : 1 ≤ p) {f g : ℝ → E}
    (hf : MemLp f (ENNReal.ofReal p) (normalizedIntervalMeasure a b))
    (hg : MemLp g (ENNReal.ofReal p) (normalizedIntervalMeasure a b)) :
    intervalLpNorm a b p (f + g) ≤ intervalLpNorm a b p f + intervalLpNorm a b p g := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [intervalLpNorm_eq_toReal_eLpNorm_of_ae hp0 (hf.add hg).aestronglyMeasurable,
    intervalLpNorm_eq_toReal_eLpNorm_of_ae hp0 hf.aestronglyMeasurable,
    intervalLpNorm_eq_toReal_eLpNorm_of_ae hp0 hg.aestronglyMeasurable]
  exact MeasureTheory.lpNorm_add_le hf (ENNReal.one_le_ofReal.mpr hp)

/-- Minkowski triangle inequality for `intervalLpNorm` on `[a, b]`-continuous functions ($p \ge 1$).
-/
theorem intervalLpNorm_add_le {a b p : ℝ} (hp : 1 ≤ p) {f g : ℝ → E}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    intervalLpNorm a b p (f + g) ≤ intervalLpNorm a b p f + intervalLpNorm a b p g :=
  intervalLpNorm_add_le_of_memLp hp (memLp_normalizedIntervalMeasure (ENNReal.ofReal p) hf)
    (memLp_normalizedIntervalMeasure (ENNReal.ofReal p) hg)

/-- Finite-sum Minkowski inequality for `intervalLpNorm` on `[a, b]`-continuous families
($p \ge 1$). -/
theorem intervalLpNorm_sum_le {ι : Type*} {a b p : ℝ} (hp : 1 ≤ p) {s : Finset ι}
    {f : ι → ℝ → E} (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc a b)) :
    intervalLpNorm a b p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, intervalLpNorm a b p (f i) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hm : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal p) (normalizedIntervalMeasure a b) :=
    fun i hi ↦ memLp_normalizedIntervalMeasure (ENNReal.ofReal p) (hf i hi)
  rw [intervalLpNorm_eq_toReal_eLpNorm_of_ae hp0 (memLp_finsetSum' s hm).aestronglyMeasurable]
  exact (MeasureTheory.lpNorm_sum_le hm (ENNReal.one_le_ofReal.mpr hp)).trans_eq
    (Finset.sum_congr rfl fun i hi ↦
      (intervalLpNorm_eq_toReal_eLpNorm_of_ae hp0 (hm i hi).aestronglyMeasurable).symm)

/-- Finite-supremum $L^p$ bound via the $p$-th power sum for $p > 0$. -/
theorem intervalLpNorm_sup'_le {ι : Type*} {a b p : ℝ} (hp : 0 < p) {s : Finset ι}
    (hs : s.Nonempty) {f : ι → ℝ → E} (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc a b)) :
    intervalLpNorm a b p (fun θ ↦ s.sup' hs (fun i ↦ ‖f i θ‖)) ≤
      (∑ i ∈ s, intervalLpNorm a b p (f i) ^ p) ^ p⁻¹ := by
  let μ := normalizedIntervalMeasure a b
  have hint : ∀ i ∈ s, Integrable (fun θ ↦ ‖f i θ‖ ^ p) μ := fun i hi ↦
    (memLp_normalizedIntervalMeasure 1
      ((hf i hi).norm.rpow_const fun _ _ ↦ Or.inr hp.le)).integrable le_rfl
  have hsup : Integrable (fun θ ↦ ‖s.sup' hs (fun i ↦ ‖f i θ‖)‖ ^ p) μ :=
    (memLp_normalizedIntervalMeasure 1 ((ContinuousOn.finset_sup'_apply hs
      fun i hi ↦ (hf i hi).norm).norm.rpow_const fun _ _ ↦ Or.inr hp.le)).integrable le_rfl
  have hle : ∫ θ, ‖s.sup' hs (fun i ↦ ‖f i θ‖)‖ ^ p ∂μ ≤
      ∑ i ∈ s, intervalLpNorm a b p (f i) ^ p := by
    refine (integral_mono hsup (integrable_finsetSum s hint) fun θ ↦ ?_).trans_eq ?_
    · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ ‖f i θ‖)
      rw [Real.norm_of_nonneg (heq ▸ norm_nonneg _), heq]
      exact Finset.single_le_sum (f := fun i ↦ ‖f i θ‖ ^ p) (fun _ _ ↦ by positivity) hi₀
    · rw [integral_finsetSum s hint]
      exact Finset.sum_congr rfl fun i _ ↦ (intervalLpNorm_rpow_eq_integral hp (f i)).symm
  exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hle
    (inv_nonneg.mpr hp.le)

/-- Finite-supremum $L^p$ bound via `#s ^ p⁻¹` times the maximal $L^p$ norm for $p > 0$. -/
theorem intervalLpNorm_sup'_le_card_mul_sup' {ι : Type*} {a b p : ℝ} (hp : 0 < p) {s : Finset ι}
    (hs : s.Nonempty) {f : ι → ℝ → E} (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc a b)) :
    intervalLpNorm a b p (fun θ ↦ s.sup' hs (fun i ↦ ‖f i θ‖)) ≤
      (s.card : ℝ) ^ p⁻¹ * s.sup' hs (fun i ↦ intervalLpNorm a b p (f i)) := by
  let M : ℝ := s.sup' hs (fun i ↦ intervalLpNorm a b p (f i))
  have hM_nn : 0 ≤ M := (intervalLpNorm_nonneg a b p (f hs.choose)).trans
    (Finset.le_sup' (fun i ↦ intervalLpNorm a b p (f i)) hs.choose_spec)
  have hsum_le : ∑ i ∈ s, intervalLpNorm a b p (f i) ^ p ≤ ∑ _i ∈ s, M ^ p :=
    Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow (intervalLpNorm_nonneg _ _ _ _)
      (Finset.le_sup' (fun j ↦ intervalLpNorm a b p (f j)) hi) hp.le
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  refine (intervalLpNorm_sup'_le hp hs hf).trans ((Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (intervalLpNorm_nonneg _ _ _ _) _)
    hsum_le (inv_nonneg.mpr hp.le)).trans_eq ?_)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM_nn _),
    Real.rpow_rpow_inv hM_nn hp.ne']

/-- Markov level-set upper bound on $[a, b]$ for functions continuous on `[a, b]`. -/
theorem volume_real_Icc_gt_le_of_intervalLpNorm_le {a b p M μ : ℝ} (hab : a ≤ b) (hp : 0 < p)
    (hM : 0 < M) (hμ : 0 < μ) {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b))
    (hle : intervalLpNorm a b p f ≤ M) :
    volume.real {θ ∈ Set.Icc a b | μ * M < ‖f θ‖} ≤ μ ^ (-p) * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · have h0 : volume {θ ∈ Set.Icc a a | μ * M < ‖f θ‖} = 0 := measure_mono_null
      (fun _ hθ ↦ by simpa using hθ.1.2.antisymm hθ.1.1) Real.volume_singleton
    rw [measureReal_def, h0]; simp
  let m := normalizedIntervalMeasure a b; have hε : 0 < μ * M := mul_pos hμ hM
  have hmk := mul_meas_ge_le_pow_eLpNorm' m (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top (f := f) (ENNReal.ofReal (μ * M))
  rw [ENNReal.toReal_ofReal hp.le, ENNReal.ofReal_rpow_of_nonneg hε.le hp.le] at hmk
  have heLp : eLpNorm f (ENNReal.ofReal p) m ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal
      (memLp_normalizedIntervalMeasure (ENNReal.ofReal p) hf).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal ((intervalLpNorm_eq_toReal_eLpNorm hp hf).symm.trans_le hle)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmk.trans
    ((ENNReal.rpow_le_rpow heLp hp.le).trans_eq (ENNReal.ofReal_rpow_of_nonneg hM.le hp.le)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at htoReal
  have hm_real : m.real {θ | ENNReal.ofReal (μ * M) ≤ ‖f θ‖ₑ} ≤ μ ^ (-p) := by
    refine ((le_div_iff₀' (Real.rpow_pos_of_pos hε p)).mpr htoReal).trans_eq ?_
    rw [Real.mul_rpow hμ.le hM.le, Real.rpow_neg hμ.le, div_mul_eq_div_div, div_right_comm,
      div_self (Real.rpow_pos_of_pos hM p).ne', one_div]
  have hsub : {θ ∈ Set.Icc a b | μ * M < ‖f θ‖} ⊆
      {θ | ENNReal.ofReal (μ * M) ≤ ‖f θ‖ₑ} ∩ Set.Icc a b := fun _ hθ ↦
    ⟨by dsimp; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hθ.2.le, hθ.1⟩
  calc volume.real {θ ∈ Set.Icc a b | μ * M < ‖f θ‖}
      ≤ (b - a) * m.real {θ | ENNReal.ofReal (μ * M) ≤ ‖f θ‖ₑ} := by
        rw [normalizedIntervalMeasure_real_apply, mul_div_cancel₀ _ (sub_pos.mpr hlt).ne']
        exact measureReal_mono hsub (measure_ne_top_of_subset Set.inter_subset_right
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    _ ≤ μ ^ (-p) * (b - a) := (mul_le_mul_of_nonneg_left hm_real (sub_pos.mpr hlt).le).trans_eq
        (mul_comm _ _)

/-- Complementary Markov level-set lower bound on $[a, b]$ for continuous functions. -/
theorem volume_real_Icc_le_ge_of_intervalLpNorm_le {a b p M μ : ℝ} (hab : a ≤ b) (hp : 0 < p)
    (hM : 0 < M) (hμ : 0 < μ) {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b))
    (hle : intervalLpNorm a b p f ≤ M) :
    (1 - μ ^ (-p)) * (b - a) ≤ volume.real {θ ∈ Set.Icc a b | ‖f θ‖ ≤ μ * M} := by
  have hcover : Set.Icc a b ⊆ {θ ∈ Set.Icc a b | ‖f θ‖ ≤ μ * M} ∪
      {θ ∈ Set.Icc a b | μ * M < ‖f θ‖} := fun _ hθ ↦
    (le_or_gt _ (μ * M)).elim (fun h ↦ Or.inl ⟨hθ, h⟩) (fun h ↦ Or.inr ⟨hθ, h⟩)
  have hsub : {θ ∈ Set.Icc a b | ‖f θ‖ ≤ μ * M} ∪
      {θ ∈ Set.Icc a b | μ * M < ‖f θ‖} ⊆ Set.Icc a b :=
    Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hunion : b - a ≤ volume.real {θ ∈ Set.Icc a b | ‖f θ‖ ≤ μ * M} +
      volume.real {θ ∈ Set.Icc a b | μ * M < ‖f θ‖} := by
    rw [← Real.volume_real_Icc_of_le hab]
    exact (measureReal_mono hcover (measure_ne_top_of_subset hsub
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))).trans (measureReal_union_le _ _)
  linarith [volume_real_Icc_gt_le_of_intervalLpNorm_le hab hp hM hμ hf hle]

end MinkowskiAndMarkov

/-! ### 3. Majorizing Measure and Interval Dyadic Chaining -/

section IncrementBound

/-- Separate interval continuity and uniform $L^p(m_{[a, b]})$-Lipschitz increment bound on
$[u, v]$ with constant $K \ge 0$. -/
def HasLpIncrementBound {E : Type*} [NormedAddCommGroup E] (a b p K u v : ℝ)
    (X : ℝ → ℝ → E) : Prop :=
  0 ≤ K ∧ (∀ θ ∈ Set.Icc a b, ContinuousOn (fun t ↦ X t θ) (Set.Icc u v)) ∧
    (∀ t ∈ Set.Icc u v, ContinuousOn (X t) (Set.Icc a b)) ∧
    ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v,
      intervalLpNorm a b p (fun θ ↦ X t θ - X s θ) ≤ K * |t - s|

/-- Definitional expansion of `HasLpIncrementBound`. -/
lemma hasLpIncrementBound_def {E : Type*} [NormedAddCommGroup E] (a b p K u v : ℝ)
    (X : ℝ → ℝ → E) : HasLpIncrementBound a b p K u v X =
      (0 ≤ K ∧ (∀ θ ∈ Set.Icc a b, ContinuousOn (fun t ↦ X t θ) (Set.Icc u v)) ∧
        (∀ t ∈ Set.Icc u v, ContinuousOn (X t) (Set.Icc a b)) ∧
        ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v,
          intervalLpNorm a b p (fun θ ↦ X t θ - X s θ) ≤ K * |t - s|) := rfl

/-- Characterization of `HasLpIncrementBound`. -/
theorem hasLpIncrementBound_iff {E : Type*} [NormedAddCommGroup E]
    {a b p K u v : ℝ} {X : ℝ → ℝ → E} : HasLpIncrementBound a b p K u v X ↔
      0 ≤ K ∧ (∀ θ ∈ Set.Icc a b, ContinuousOn (fun t ↦ X t θ) (Set.Icc u v)) ∧
        (∀ t ∈ Set.Icc u v, ContinuousOn (X t) (Set.Icc a b)) ∧
        ∀ s ∈ Set.Icc u v, ∀ t ∈ Set.Icc u v,
          intervalLpNorm a b p (fun θ ↦ X t θ - X s θ) ≤ K * |t - s| := Iff.rfl

end IncrementBound

section MajorizingMeasure

/-- Majorizing measure integral $\int_0^{v-u} m_{[u,v]}(B(x,\varepsilon))^{-1/p}\,d\varepsilon$
on $[u, v]$. -/
noncomputable def majorizingMeasureIntegral (u v p x : ℝ) : ℝ :=
  ∫ ε in (0 : ℝ)..(v - u),
    ((normalizedIntervalMeasure u v).real (Metric.ball x ε)) ^ (-p⁻¹)

/-- Definitional expansion of `majorizingMeasureIntegral`. -/
lemma majorizingMeasureIntegral_def (u v p x : ℝ) : majorizingMeasureIntegral u v p x =
    ∫ ε in (0 : ℝ)..(v - u),
      ((normalizedIntervalMeasure u v).real (Metric.ball x ε)) ^ (-p⁻¹) := rfl

/-- Supremum of `majorizingMeasureIntegral u v p x` over $x \in [u, v]$. -/
noncomputable def majorizingMeasureSup (u v p : ℝ) : ℝ :=
  sSup (majorizingMeasureIntegral u v p '' Set.Icc u v)

/-- Definitional expansion of `majorizingMeasureSup`. -/
lemma majorizingMeasureSup_def (u v p : ℝ) :
    majorizingMeasureSup u v p = sSup (majorizingMeasureIntegral u v p '' Set.Icc u v) := rfl

private lemma volume_ball_inter_Icc_ge {u v x ε : ℝ} (hx : x ∈ Set.Icc u v) (hε0 : 0 ≤ ε)
    (hε : ε ≤ v - u) : ε ≤ volume.real (Metric.ball x ε ∩ Set.Icc u v) := by
  let a' := max u (x - ε); let b' := min v (x + ε)
  have hle : ε ≤ b' - a' := by simp only [a', b']; grind
  have hsub : Set.Ioo a' b' ⊆ Metric.ball x ε ∩ Set.Icc u v := fun y hy ↦
    ⟨Metric.mem_ball.mpr (abs_lt.mpr ⟨by linarith [le_max_right u (x - ε), hy.1],
        by linarith [min_le_right v (x + ε), hy.2]⟩),
     ⟨(le_max_left u (x - ε)).trans hy.1.le, hy.2.le.trans (min_le_left v (x + ε))⟩⟩
  exact hle.trans ((Real.volume_real_Ioo_of_le (by linarith)).symm.trans_le
    (measureReal_mono hsub (measure_ne_top_of_subset Set.inter_subset_right
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))))

/-- Pointwise bound for `majorizingMeasureIntegral u v p x` on $x \in [u, v]$ ($u < v$, $p > 1$). -/
theorem majorizingMeasureIntegral_le {u v p x : ℝ} (huv : u < v) (hp : 1 < p)
    (hx : x ∈ Set.Icc u v) : majorizingMeasureIntegral u v p x ≤ (p / (p - 1)) * (v - u) := by
  have hvu : 0 < v - u := sub_pos.mpr huv; have hp0 : 0 < p := zero_lt_one.trans hp
  let g : ℝ → ℝ :=
    fun ε ↦ ((normalizedIntervalMeasure u v).real (Metric.ball x ε)) ^ (-p⁻¹)
  let h : ℝ → ℝ := fun ε ↦ (v - u) ^ p⁻¹ * ε ^ (-p⁻¹)
  have h_int : IntervalIntegrable h volume 0 (v - u) := (intervalIntegral.intervalIntegrable_rpow'
    (by linarith [inv_lt_one_of_one_lt₀ hp])).const_mul _
  have hg_le : ∀ ε ∈ Set.Ioc 0 (v - u), g ε ≤ h ε := fun ε hε ↦ by
    have hmeas_ge : ε / (v - u) ≤ (normalizedIntervalMeasure u v).real (Metric.ball x ε) := by
      rw [normalizedIntervalMeasure_real_apply]
      exact div_le_div_of_nonneg_right (volume_ball_inter_Icc_ge hx hε.1.le hε.2) hvu.le
    exact (Real.rpow_le_rpow_of_nonpos (div_pos hε.1 hvu) hmeas_ge
      (neg_nonpos.mpr (inv_nonneg.mpr hp0.le))).trans_eq (by
        rw [Real.div_rpow hε.1.le hvu.le, Real.rpow_neg hvu.le, div_inv_eq_mul, mul_comm])
  have hg_int : IntervalIntegrable g volume 0 (v - u) :=
    h_int.mono_fun' ((Monotone.measurable (fun _ _ hε ↦ measureReal_mono
      (Metric.ball_subset_ball hε))).pow_const (-p⁻¹)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun ε hε ↦ by
        rw [Set.uIoc_of_le hvu.le] at hε
        simpa [g, abs_of_nonneg (Real.rpow_nonneg measureReal_nonneg _)] using hg_le ε hε))
  refine (intervalIntegral.integral_mono_on hvu.le hg_int h_int fun ε hε ↦
    (eq_or_lt_of_le hε.1).elim (fun h0 ↦ by simp [g, h, ← h0,
      Real.zero_rpow (neg_ne_zero.mpr (inv_ne_zero hp0.ne'))])
      (fun hpos ↦ hg_le ε ⟨hpos, hε.2⟩)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith [inv_lt_one_of_one_lt₀ hp])),
    Real.zero_rpow (by linarith [inv_lt_one_of_one_lt₀ hp]), sub_zero,
    show (-p⁻¹ + 1 : ℝ) = (p - 1) / p by field_simp [hp0.ne']; ring, mul_div_assoc',
    ← Real.rpow_add hvu, show p⁻¹ + (p - 1) / p = 1 by field_simp [hp0.ne']; ring,
    Real.rpow_one]
  field_simp [hp0.ne', sub_ne_zero.mpr hp.ne']

/-- Majorizing measure supremum bound on $[u, v]$ for $u \le v$ and $p > 1$. -/
theorem majorizingMeasureSup_le {u v p : ℝ} (huv : u ≤ v) (hp : 1 < p) :
    majorizingMeasureSup u v p ≤ (p / (p - 1)) * (v - u) := by
  rcases huv.eq_or_lt with rfl | hlt
  · simp [majorizingMeasureSup_def, majorizingMeasureIntegral_def]
  · exact csSup_le ⟨_, ⟨u, Set.left_mem_Icc.mpr huv, rfl⟩⟩ fun _ ⟨x, hx, heq⟩ ↦
      heq ▸ majorizingMeasureIntegral_le hlt hp hx

end MajorizingMeasure

section DyadicChaining
variable {E : Type*} [NormedAddCommGroup E]

/-- Talagrand interval dyadic chaining constant $(2 (1 - 2^{-(1 - p^{-1})}))^{-1}$. -/
noncomputable def talagrandIntervalConst (p : ℝ) : ℝ :=
  (2 * (1 - (2 : ℝ) ^ (-(1 - p⁻¹))))⁻¹

/-- Definitional expansion of `talagrandIntervalConst`. -/
lemma talagrandIntervalConst_def (p : ℝ) :
    talagrandIntervalConst p = (2 * (1 - (2 : ℝ) ^ (-(1 - p⁻¹))))⁻¹ := rfl

/-- Positivity of `talagrandIntervalConst p` for $p > 1$. -/
theorem talagrandIntervalConst_pos {p : ℝ} (hp : 1 < p) : 0 < talagrandIntervalConst p := by
  have hlt : (2 : ℝ) ^ (-(1 - p⁻¹)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [inv_lt_one_of_one_lt₀ hp])
  rw [talagrandIntervalConst_def]; positivity

/-- Identification between `⨆ t ∈ Set.Icc u v, g t` and `sSup (g '' Set.Icc u v)` for
nonnegative continuous functions on $[u, v]$. -/
theorem biSup_Icc_eq_sSup_image_of_continuousOn {u v : ℝ} (huv : u ≤ v) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc u v)) (hg0 : ∀ t ∈ Set.Icc u v, 0 ≤ g t) :
    (⨆ t ∈ Set.Icc u v, g t) = sSup (g '' Set.Icc u v) := by
  have hbdd := isCompact_Icc.bddAbove_image hg
  have hs_nn : 0 ≤ sSup (g '' Set.Icc u v) :=
    (hg0 u (Set.left_mem_Icc.mpr huv)).trans (le_csSup hbdd ⟨u, Set.left_mem_Icc.mpr huv, rfl⟩)
  have hbd : ∀ t, (⨆ (_ : t ∈ Set.Icc u v), g t) ≤ sSup (g '' Set.Icc u v) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc u v
    · simpa [ht] using le_csSup hbdd ⟨t, ht, rfl⟩
    · simpa [ht] using hs_nn
  refine le_antisymm (ciSup_le hbd)
    (csSup_le (Set.Nonempty.image g ⟨u, Set.left_mem_Icc.mpr huv⟩) ?_)
  rintro _ ⟨t, ht, rfl⟩
  simpa [ht] using le_ciSup ⟨sSup (g '' Set.Icc u v), Set.forall_mem_range.mpr hbd⟩ t

/-- Countable dyadic skeleton representation of `sSup (g '' Set.Icc u v)` via `TauCeti.dyadicPoint`
for functions continuous on $[u, v]$. -/
theorem sSup_image_Icc_eq_iSup_dyadicPoint {u v : ℝ} (huv : u ≤ v) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc u v)) : sSup (g '' Set.Icc u v) =
      ⨆ n : ℕ, ⨆ k : Fin (2 ^ n + 1), g (TauCeti.dyadicPoint huv n k : ℝ) := by
  have hbdd := isCompact_Icc.bddAbove_image hg
  have hpt (n : ℕ) (k : Fin (2 ^ n + 1)) :
      g (TauCeti.dyadicPoint huv n k : ℝ) ≤ sSup (g '' Set.Icc u v) :=
    le_csSup hbdd ⟨_, (TauCeti.dyadicPoint huv n k).2, rfl⟩
  have hbd_top : BddAbove (Set.range fun n : ℕ ↦ ⨆ k : Fin (2 ^ n + 1),
      g (TauCeti.dyadicPoint huv n k : ℝ)) :=
    ⟨sSup (g '' Set.Icc u v), by rintro - ⟨m, rfl⟩; exact ciSup_le (hpt m)⟩
  refine le_antisymm (csSup_le (Set.Nonempty.image g ⟨u, Set.left_mem_Icc.mpr huv⟩) ?_)
    (ciSup₂_le hpt)
  rintro _ ⟨t, ht, rfl⟩
  have hclosed : IsClosed {x : Set.Icc u v |
      g x ≤ ⨆ n : ℕ, ⨆ k : Fin (2 ^ n + 1), g (TauCeti.dyadicPoint huv n k : ℝ)} :=
    isClosed_le (continuousOn_iff_continuous_domRestrict.mp hg) continuous_const
  have hsub : (⋃ n, Set.range (TauCeti.dyadicPoint huv n)) ⊆ {x : Set.Icc u v |
      g x ≤ ⨆ n : ℕ, ⨆ k : Fin (2 ^ n + 1), g (TauCeti.dyadicPoint huv n k : ℝ)} := by
    rintro _ ⟨_, ⟨n, rfl⟩, k, rfl⟩
    exact (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) k).trans (le_ciSup hbd_top n)
  exact (Set.eq_univ_of_univ_subset (((TauCeti.dense_iUnion_range_dyadicPoint huv).closure_eq ▸
    closure_mono hsub).trans hclosed.closure_eq.subset)).ge
    (Set.mem_univ (⟨t, ht⟩ : Set.Icc u v))

private noncomputable def dyadicMid {u v : ℝ} (huv : u ≤ v) (n : ℕ) (j : Fin (2 ^ n)) :
    Set.Icc u v :=
  TauCeti.dyadicPoint huv (n + 1) ⟨2 * j.1 + 1, by have := j.isLt; rw [pow_succ']; omega⟩

private noncomputable def dyadicPar {m : ℕ} (j : Fin (2 ^ (m + 1))) : Fin (2 ^ m) :=
  ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using j.isLt)⟩

private noncomputable def dyadicGridMax {u v : ℝ} (huv : u ≤ v) (f : ℝ → ℝ → E)
    (n : ℕ) (θ : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (2 ^ n + 1))).sup' Finset.univ_nonempty fun k ↦
    ‖f (TauCeti.dyadicPoint huv n k : ℝ) θ‖

private noncomputable def dyadicStep {u v : ℝ} (huv : u ≤ v) (X : ℝ → ℝ → E)
    (m : ℕ) (θ : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (2 ^ (m + 1)))).sup' Finset.univ_nonempty fun j ↦
    ‖X (dyadicMid huv (m + 1) j : ℝ) θ - X (dyadicMid huv m (dyadicPar j) : ℝ) θ‖

private noncomputable def dyadicEnd {u v : ℝ} (huv : u ≤ v) (X : ℝ → ℝ → E)
    (n : ℕ) (θ : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (2 ^ n + 1))).sup' Finset.univ_nonempty fun k ↦
    ‖X (TauCeti.dyadicPoint huv n k : ℝ) θ -
      X (dyadicMid huv n ⟨min (2 ^ n - 1) k.1,
        min_lt_of_left_lt (Nat.sub_lt (pow_pos zero_lt_two n) zero_lt_one)⟩ : ℝ) θ‖

private lemma dyadicGridMax_nonneg {u v : ℝ} (huv : u ≤ v) (f : ℝ → ℝ → E) (n : ℕ) (θ : ℝ) :
    0 ≤ dyadicGridMax huv f n θ :=
  (norm_nonneg _).trans (Finset.le_sup' (fun k : Fin (2 ^ n + 1) ↦
    ‖f (TauCeti.dyadicPoint huv n k : ℝ) θ‖) (Finset.mem_univ ⟨0, by simp⟩))

private lemma dyadicGridMax_mono {u v : ℝ} (huv : u ≤ v) (f : ℝ → ℝ → E) (θ : ℝ) :
    Monotone (fun n ↦ dyadicGridMax huv f n θ) :=
  monotone_nat_of_le_succ fun n ↦ Finset.sup'_le _ _ fun k _ ↦ by
    obtain ⟨j, hj⟩ := TauCeti.exists_dyadicPoint_eq_of_le huv k (Nat.le_succ n)
    exact hj ▸ Finset.le_sup' (fun i : Fin (2 ^ (n + 1) + 1) ↦
      ‖f (TauCeti.dyadicPoint huv (n + 1) i : ℝ) θ‖) (Finset.mem_univ j)

private lemma dyadicGridMax_continuousOn {a b u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ → E}
    (hf : ∀ t ∈ Set.Icc u v, ContinuousOn (f t) (Set.Icc a b)) (n : ℕ) :
    ContinuousOn (dyadicGridMax huv f n) (Set.Icc a b) :=
  ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
    (hf _ (TauCeti.dyadicPoint huv n k).2).norm

private lemma dyadicGridMax_bddAbove {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ → E} {θ : ℝ}
    (hc : ContinuousOn (fun t ↦ f t θ) (Set.Icc u v)) :
    BddAbove (Set.range fun n ↦ dyadicGridMax huv f n θ) :=
  ⟨sSup ((fun t ↦ ‖f t θ‖) '' Set.Icc u v), (by
    rintro - ⟨n, rfl⟩; exact Finset.sup'_le _ _ fun k _ ↦
      le_csSup (isCompact_Icc.bddAbove_image hc.norm)
        ⟨_, (TauCeti.dyadicPoint huv n k).2, rfl⟩)⟩

private lemma iSup_dyadicGridMax_eq_biSup {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ → E} {θ : ℝ}
    (hc : ContinuousOn (fun t ↦ f t θ) (Set.Icc u v)) :
    (⨆ n : ℕ, dyadicGridMax huv f n θ) = ⨆ t ∈ Set.Icc u v, ‖f t θ‖ := by
  rw [biSup_Icc_eq_sSup_image_of_continuousOn huv hc.norm (fun _ _ ↦ norm_nonneg _),
    sSup_image_Icc_eq_iSup_dyadicPoint huv hc.norm]
  congr 1; ext n
  exact le_antisymm (Finset.sup'_le _ _ fun k _ ↦
    le_ciSup (f := fun i : Fin (2 ^ n + 1) ↦ ‖f (TauCeti.dyadicPoint huv n i : ℝ) θ‖)
      (Set.Finite.bddAbove (Set.finite_range _)) k)
    (ciSup_le fun k ↦ Finset.le_sup' (fun i : Fin (2 ^ n + 1) ↦
      ‖f (TauCeti.dyadicPoint huv n i : ℝ) θ‖) (Finset.mem_univ k))

/-- Measurability (`AEStronglyMeasurable`) of `θ ↦ ⨆ t ∈ Set.Icc u v, ‖X t θ‖` with
respect to `normalizedIntervalMeasure a b`. -/
theorem aestronglyMeasurable_biSup_Icc_norm {a b u v : ℝ} (huv : u ≤ v) {X : ℝ → ℝ → E}
    (ht : ∀ θ ∈ Set.Icc a b, ContinuousOn (fun t ↦ X t θ) (Set.Icc u v))
    (hθ : ∀ t ∈ Set.Icc u v, ContinuousOn (X t) (Set.Icc a b)) :
    AEStronglyMeasurable (fun θ ↦ ⨆ t ∈ Set.Icc u v, ‖X t θ‖)
      (normalizedIntervalMeasure a b) :=
  (AEMeasurable.iSup fun n ↦ ((dyadicGridMax_continuousOn huv hθ n).aestronglyMeasurable
    measurableSet_Icc |>.smul_measure _).aemeasurable).aestronglyMeasurable.congr
    ((ae_mem_Icc_normalizedIntervalMeasure a b).mono fun θ hmem ↦
      iSup_dyadicGridMax_eq_biSup huv (ht θ hmem))

private lemma dist_dyadicMid_par {u v : ℝ} (huv : u ≤ v) (m : ℕ) (j : Fin (2 ^ (m + 1))) :
    |(dyadicMid huv (m + 1) j : ℝ) - (dyadicMid huv m (dyadicPar j) : ℝ)| =
      (v - u) / (2 : ℝ) ^ (m + 2) := by
  have h2 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have hmod : |(2 * ((j : ℕ) : ℝ) + 1) - 2 * (2 * ((j.1 / 2 : ℕ) : ℝ) + 1)| = 1 := by
    rcases Nat.mod_two_eq_zero_or_one j.1 with hm | hm
    · rw [show ((j : ℕ) : ℝ) = 2 * ((j.1 / 2 : ℕ) : ℝ) from by exact_mod_cast (by omega :
        j.1 = 2 * (j.1 / 2))]; ring_nf; norm_num
    · rw [show ((j : ℕ) : ℝ) = 2 * ((j.1 / 2 : ℕ) : ℝ) + 1 from by
        exact_mod_cast (by omega : j.1 = 2 * (j.1 / 2) + 1)]; ring_nf; norm_num
  have hdiff : (dyadicMid huv (m + 1) j : ℝ) - (dyadicMid huv m (dyadicPar j) : ℝ) =
      ((2 * ((j : ℕ) : ℝ) + 1) - 2 * (2 * ((j.1 / 2 : ℕ) : ℝ) + 1)) *
        ((v - u) / (2 : ℝ) ^ (m + 2)) := by
    simp only [dyadicMid, dyadicPar, TauCeti.coe_dyadicPoint, Fin.val_mk, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ (2 : ℝ) (m + 1)]
    field_simp [h2]; ring
  rw [hdiff, abs_mul, hmod, one_mul,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr huv) (by positivity))]

private lemma dist_dyadicPoint_mid {u v : ℝ} (huv : u ≤ v) (n : ℕ) (k : Fin (2 ^ n + 1)) :
    |(TauCeti.dyadicPoint huv n k : ℝ) -
      (dyadicMid huv n ⟨min (2 ^ n - 1) k.1,
        min_lt_of_left_lt (Nat.sub_lt (pow_pos zero_lt_two n) zero_lt_one)⟩ : ℝ)| =
      (v - u) / (2 : ℝ) ^ (n + 1) := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 zero_lt_two
  have hmod : |2 * ((k : ℕ) : ℝ) - (2 * ((min (2 ^ n - 1) k.1 : ℕ) : ℝ) + 1)| = 1 := by
    rcases lt_or_ge k.1 (2 ^ n) with hk | hk
    · rw [min_eq_right (by omega : k.1 ≤ 2 ^ n - 1)]; ring_nf; norm_num
    · have hk_eq : k.1 = 2 ^ n := by have := k.isLt; omega
      rw [min_eq_left (by omega : 2 ^ n - 1 ≤ k.1), hk_eq, Nat.cast_sub hpow]
      push_cast; ring_nf; norm_num
  have hdiff : (TauCeti.dyadicPoint huv n k : ℝ) - (dyadicMid huv n ⟨min (2 ^ n - 1) k.1,
      min_lt_of_left_lt (Nat.sub_lt (pow_pos zero_lt_two n) zero_lt_one)⟩ : ℝ) =
      (2 * ((k : ℕ) : ℝ) - (2 * ((min (2 ^ n - 1) k.1 : ℕ) : ℝ) + 1)) *
        ((v - u) / (2 : ℝ) ^ (n + 1)) := by
    simp only [dyadicMid, TauCeti.coe_dyadicPoint, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, pow_succ (2 : ℝ) n]
    field_simp [h2]; ring
  rw [hdiff, abs_mul, hmod, one_mul,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr huv) (by positivity))]

private lemma dyadicGridMax_le_sum {u v : ℝ} (huv : u ≤ v) (X : ℝ → ℝ → E) (N : ℕ) (θ : ℝ) :
    dyadicGridMax huv (fun t θ ↦ X t θ - X u θ) N θ ≤
      ‖X (dyadicMid huv 0 ⟨0, by simp⟩ : ℝ) θ - X u θ‖ +
        (∑ m ∈ Finset.range N, dyadicStep huv X m θ) + dyadicEnd huv X N θ := by
  let Y : ℝ → ℝ → E := fun t θ ↦ X t θ - X u θ
  have hmid : ∀ n (j : Fin (2 ^ n)), ‖Y (dyadicMid huv n j : ℝ) θ‖ ≤
      ‖Y (dyadicMid huv 0 ⟨0, by simp⟩ : ℝ) θ‖ +
        ∑ m ∈ Finset.range n, dyadicStep huv X m θ := by
    intro n; induction n with
    | zero => intro j; simp [show j = ⟨0, by simp⟩ from Fin.ext (by omega)]
    | succ m ih =>
      intro j
      have htri1 : ‖Y (dyadicMid huv (m + 1) j : ℝ) θ‖ ≤
          ‖Y (dyadicMid huv m (dyadicPar j) : ℝ) θ‖ +
            ‖X (dyadicMid huv (m + 1) j : ℝ) θ -
              X (dyadicMid huv m (dyadicPar j) : ℝ) θ‖ := by
        simpa [Y] using norm_add_le (Y (dyadicMid huv m (dyadicPar j) : ℝ) θ)
          (X (dyadicMid huv (m + 1) j : ℝ) θ - X (dyadicMid huv m (dyadicPar j) : ℝ) θ)
      have hle_step : ‖X (dyadicMid huv (m + 1) j : ℝ) θ -
          X (dyadicMid huv m (dyadicPar j) : ℝ) θ‖ ≤ dyadicStep huv X m θ :=
        Finset.le_sup' (f := fun i : Fin (2 ^ (m + 1)) ↦
          ‖X (dyadicMid huv (m + 1) i : ℝ) θ - X (dyadicMid huv m (dyadicPar i) : ℝ) θ‖)
          (Finset.mem_univ j)
      refine (htri1.trans (add_le_add le_rfl hle_step)).trans
        ((add_le_add (ih (dyadicPar j)) le_rfl).trans_eq ?_)
      rw [add_assoc, ← Finset.sum_range_succ]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  let j : Fin (2 ^ N) := ⟨min (2 ^ N - 1) k.1,
    min_lt_of_left_lt (Nat.sub_lt (pow_pos zero_lt_two N) zero_lt_one)⟩
  have htri1 : ‖Y (TauCeti.dyadicPoint huv N k : ℝ) θ‖ ≤
      ‖Y (dyadicMid huv N j : ℝ) θ‖ +
        ‖X (TauCeti.dyadicPoint huv N k : ℝ) θ - X (dyadicMid huv N j : ℝ) θ‖ := by
    simpa [Y] using norm_add_le (Y (dyadicMid huv N j : ℝ) θ)
      (X (TauCeti.dyadicPoint huv N k : ℝ) θ - X (dyadicMid huv N j : ℝ) θ)
  have hle_end : ‖X (TauCeti.dyadicPoint huv N k : ℝ) θ - X (dyadicMid huv N j : ℝ) θ‖ ≤
      dyadicEnd huv X N θ :=
    Finset.le_sup' (f := fun i : Fin (2 ^ N + 1) ↦
      ‖X (TauCeti.dyadicPoint huv N i : ℝ) θ - X (dyadicMid huv N ⟨min (2 ^ N - 1) i.1,
        min_lt_of_left_lt (Nat.sub_lt (pow_pos zero_lt_two N) zero_lt_one)⟩ : ℝ) θ‖)
      (Finset.mem_univ k)
  exact (htri1.trans (add_le_add le_rfl hle_end)).trans (add_le_add (hmid N j) le_rfl)

private lemma dyadicGridMax_intervalLpNorm_le {a b p K u v : ℝ} (hp : 1 < p) (huv : u ≤ v)
    {X : ℝ → ℝ → E} (hX : HasLpIncrementBound a b p K u v X) (N : ℕ) :
    intervalLpNorm a b p (dyadicGridMax huv (fun t θ ↦ X t θ - X u θ) N) ≤
      talagrandIntervalConst p * K * (v - u) +
        ((2 ^ N + 1 : ℕ) : ℝ) ^ p⁻¹ * (K * ((v - u) / (2 : ℝ) ^ (N + 1))) := by
  let Y0 : ℝ → ℝ := fun θ ↦ ‖X (dyadicMid huv 0 ⟨0, by simp⟩ : ℝ) θ - X u θ‖
  have hY0_c : ContinuousOn Y0 (Set.Icc a b) :=
    ((hX.2.2.1 _ (dyadicMid huv 0 ⟨0, by simp⟩).2).sub
      (hX.2.2.1 u (Set.left_mem_Icc.mpr huv))).norm
  have hΔ_c : ∀ m, ContinuousOn (dyadicStep huv X m) (Set.Icc a b) := fun m ↦
    ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
      ((hX.2.2.1 _ (dyadicMid huv (m + 1) j).2).sub (hX.2.2.1 _ (dyadicMid huv m _).2)).norm
  have hE_c : ContinuousOn (dyadicEnd huv X N) (Set.Icc a b) :=
    ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
      ((hX.2.2.1 _ (TauCeti.dyadicPoint huv N k).2).sub (hX.2.2.1 _ (dyadicMid huv N _).2)).norm
  have hS_c : ContinuousOn (fun θ ↦ ∑ m ∈ Finset.range N, dyadicStep huv X m θ)
      (Set.Icc a b) := continuousOn_finsetSum _ fun m _ ↦ hΔ_c m
  have hmono : intervalLpNorm a b p (dyadicGridMax huv (fun t θ ↦ X t θ - X u θ) N) ≤
      intervalLpNorm a b p
        ((Y0 + fun θ ↦ ∑ m ∈ Finset.range N, dyadicStep huv X m θ) + dyadicEnd huv X N) :=
    intervalLpNorm_mono_norm (zero_lt_one.trans hp) (dyadicGridMax_continuousOn huv
      (fun t ht ↦ (hX.2.2.1 t ht).sub (hX.2.2.1 u (Set.left_mem_Icc.mpr huv))) N)
      ((hY0_c.add hS_c).add hE_c) fun θ _ ↦ by
        rw [Real.norm_of_nonneg (dyadicGridMax_nonneg huv _ N θ)]
        exact (dyadicGridMax_le_sum huv X N θ).trans (Real.le_norm_self _)
  have hY0_lp : intervalLpNorm a b p Y0 ≤ 2⁻¹ * K * (v - u) := by
    rw [show intervalLpNorm a b p Y0 = intervalLpNorm a b p
      (fun θ ↦ X (dyadicMid huv 0 ⟨0, by simp⟩ : ℝ) θ - X u θ) by
      simp [intervalLpNorm_def, Y0]]
    refine (hX.2.2.2 u (Set.left_mem_Icc.mpr huv) _
      (dyadicMid huv 0 ⟨0, by simp⟩).2).trans_eq ?_
    simp only [dyadicMid, TauCeti.coe_dyadicPoint, mul_zero, zero_add, Nat.cast_one,
      one_mul, pow_one, add_sub_cancel_left]
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr huv) zero_le_two)]; ring
  let r : ℝ := (2 : ℝ) ^ (-(1 - p⁻¹))
  have hΔ_lp (m : ℕ) : intervalLpNorm a b p (dyadicStep huv X m) ≤
      2⁻¹ * K * (v - u) * r ^ (m + 1) := by
    have hsup := intervalLpNorm_sup'_le_card_mul_sup' (zero_lt_one.trans hp) (a := a) (b := b)
      (s := (Finset.univ : Finset (Fin (2 ^ (m + 1))))) Finset.univ_nonempty
      (f := fun j θ ↦ X (dyadicMid huv (m + 1) j : ℝ) θ -
        X (dyadicMid huv m (dyadicPar j) : ℝ) θ)
      (fun j _ ↦ (hX.2.2.1 _ (dyadicMid huv (m + 1) j).2).sub (hX.2.2.1 _ (dyadicMid huv m _).2))
    have htm : (Finset.univ : Finset (Fin (2 ^ (m + 1)))).sup' Finset.univ_nonempty
        (fun j ↦ intervalLpNorm a b p (fun θ ↦ X (dyadicMid huv (m + 1) j : ℝ) θ -
          X (dyadicMid huv m (dyadicPar j) : ℝ) θ)) ≤ K * ((v - u) / (2 : ℝ) ^ (m + 2)) :=
      Finset.sup'_le _ _ fun j _ ↦ (hX.2.2.2 _ (dyadicMid huv m (dyadicPar j)).2 _
        (dyadicMid huv (m + 1) j).2).trans_eq (by rw [dist_dyadicMid_par huv m j])
    have hfac : ((2 : ℝ) ^ (m + 1)) ^ p⁻¹ / (2 : ℝ) ^ (m + 2) = 2⁻¹ * r ^ (m + 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) (m + 2), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_natCast r (m + 1),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_neg_one (2 : ℝ),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    refine (hsup.trans (by simpa [Finset.card_univ, Fintype.card_fin] using
      mul_le_mul_of_nonneg_left htm (by positivity))).trans_eq ?_
    calc ((2 : ℝ) ^ (m + 1)) ^ p⁻¹ * (K * ((v - u) / (2 : ℝ) ^ (m + 2)))
        = K * (v - u) * (((2 : ℝ) ^ (m + 1)) ^ p⁻¹ / (2 : ℝ) ^ (m + 2)) := by ring
      _ = 2⁻¹ * K * (v - u) * r ^ (m + 1) := by rw [hfac]; ring
  have hE_lp : intervalLpNorm a b p (dyadicEnd huv X N) ≤
      ((2 ^ N + 1 : ℕ) : ℝ) ^ p⁻¹ * (K * ((v - u) / (2 : ℝ) ^ (N + 1))) := by
    have hsup := intervalLpNorm_sup'_le_card_mul_sup' (zero_lt_one.trans hp) (a := a) (b := b)
      (s := (Finset.univ : Finset (Fin (2 ^ N + 1)))) Finset.univ_nonempty
      (f := fun k θ ↦ X (TauCeti.dyadicPoint huv N k : ℝ) θ -
        X (dyadicMid huv N ⟨min (2 ^ N - 1) k.1,
          min_lt_of_left_lt (Nat.sub_lt (pow_pos zero_lt_two N) zero_lt_one)⟩ : ℝ) θ)
      (fun k _ ↦ (hX.2.2.1 _ (TauCeti.dyadicPoint huv N k).2).sub
        (hX.2.2.1 _ (dyadicMid huv N _).2))
    have htm : (Finset.univ : Finset (Fin (2 ^ N + 1))).sup' Finset.univ_nonempty (fun k ↦
        intervalLpNorm a b p (fun θ ↦ X (TauCeti.dyadicPoint huv N k : ℝ) θ -
          X (dyadicMid huv N ⟨min (2 ^ N - 1) k.1,
            min_lt_of_left_lt (Nat.sub_lt (pow_pos zero_lt_two N) zero_lt_one)⟩ : ℝ) θ)) ≤
        K * ((v - u) / (2 : ℝ) ^ (N + 1)) :=
      Finset.sup'_le _ _ fun k _ ↦ (hX.2.2.2 _ (dyadicMid huv N _).2 _
        (TauCeti.dyadicPoint huv N k).2).trans_eq (by rw [dist_dyadicPoint_mid huv N k])
    exact hsup.trans (by simpa [Finset.card_univ, Fintype.card_fin] using
      mul_le_mul_of_nonneg_left htm (by positivity))
  have hr_lt : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [inv_lt_one_of_one_lt₀ hp])
  have hpow_nn : 0 ≤ r ^ (N + 1) := pow_nonneg (Real.rpow_nonneg (by norm_num) _) _
  have hgeom : (∑ k ∈ Finset.range (N + 1), r ^ k) ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hr_lt).le
  have hsum_fn : (fun θ ↦ ∑ m ∈ Finset.range N, dyadicStep huv X m θ) =
      ∑ m ∈ Finset.range N, dyadicStep huv X m := by ext; simp
  have hmain : intervalLpNorm a b p Y0 + ∑ m ∈ Finset.range N,
      intervalLpNorm a b p (dyadicStep huv X m) ≤ talagrandIntervalConst p * K * (v - u) := calc
    _ ≤ 2⁻¹ * K * (v - u) + ∑ m ∈ Finset.range N, 2⁻¹ * K * (v - u) * r ^ (m + 1) :=
        add_le_add hY0_lp (Finset.sum_le_sum fun m _ ↦ hΔ_lp m)
    _ = 2⁻¹ * K * (v - u) * ∑ k ∈ Finset.range (N + 1), r ^ k := by
        rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, Finset.mul_sum]; ring
    _ ≤ 2⁻¹ * K * (v - u) * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom
        (mul_nonneg (mul_nonneg (by norm_num) hX.1) (sub_nonneg.mpr huv))
    _ = talagrandIntervalConst p * K * (v - u) := by rw [talagrandIntervalConst_def, mul_inv]; ring
  refine hmono.trans ((intervalLpNorm_add_le hp.le (hY0_c.add hS_c) hE_c).trans
    (add_le_add ((intervalLpNorm_add_le hp.le hY0_c hS_c).trans ?_) hE_lp))
  exact (add_le_add le_rfl
    (hsum_fn ▸ intervalLpNorm_sum_le hp.le fun m _ ↦ hΔ_c m)).trans hmain

private lemma lintegral_enorm_rpow_biSup_sub_le {a b p K u v : ℝ} (hp : 1 < p) (huv : u ≤ v)
    {X : ℝ → ℝ → E} (hX : HasLpIncrementBound a b p K u v X) :
    ∫⁻ θ, ‖⨆ t ∈ Set.Icc u v, ‖X t θ - X u θ‖‖ₑ ^ p
        ∂normalizedIntervalMeasure a b ≤
      ENNReal.ofReal ((talagrandIntervalConst p * K * (v - u)) ^ p) := by
  let μ := normalizedIntervalMeasure a b; have hp0 : 0 < p := zero_lt_one.trans hp
  let Y : ℝ → ℝ → E := fun t θ ↦ X t θ - X u θ
  have hY_t : ∀ θ ∈ Set.Icc a b, ContinuousOn (fun t ↦ Y t θ) (Set.Icc u v) :=
    fun θ hθ ↦ (hX.2.1 θ hθ).sub continuousOn_const
  have hY_θ : ∀ t ∈ Set.Icc u v, ContinuousOn (Y t) (Set.Icc a b) :=
    fun t ht ↦ (hX.2.2.1 t ht).sub (hX.2.2.1 u (Set.left_mem_Icc.mpr huv))
  let g : ℕ → ℝ → ℝ≥0∞ := fun N θ ↦ ENNReal.ofReal (dyadicGridMax huv Y N θ ^ p)
  have hae_enorm : (fun θ ↦ ‖⨆ t ∈ Set.Icc u v, ‖Y t θ‖‖ₑ ^ p) =ᵐ[μ]
      fun θ ↦ ⨆ N, g N θ := by
    filter_upwards [ae_mem_Icc_normalizedIntervalMeasure a b] with θ hθ
    have hSθ : 0 ≤ ⨆ N, dyadicGridMax huv Y N θ := (dyadicGridMax_nonneg huv Y 0 θ).trans
      (le_ciSup (dyadicGridMax_bddAbove huv (hY_t θ hθ)) 0)
    rw [← iSup_dyadicGridMax_eq_biSup huv (hY_t θ hθ), ← ofReal_norm,
      Real.norm_of_nonneg hSθ, ENNReal.ofReal_rpow_of_nonneg hSθ hp0.le]
    exact tendsto_nhds_unique ((ENNReal.continuous_ofReal.comp (continuous_id.rpow_const fun _ ↦
      Or.inr hp0.le)).tendsto _ |>.comp (tendsto_atTop_ciSup (dyadicGridMax_mono huv Y θ)
        (dyadicGridMax_bddAbove huv (hY_t θ hθ)))) (tendsto_atTop_iSup fun m n hmn ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (dyadicGridMax_nonneg huv Y m θ)
        (dyadicGridMax_mono huv Y θ hmn) hp0.le))
  have hg_meas : ∀ N, AEMeasurable (g N) μ := fun N ↦
    (((dyadicGridMax_continuousOn huv hY_θ N).aestronglyMeasurable
      measurableSet_Icc |>.smul_measure _).aemeasurable.pow_const p).ennreal_ofReal
  have hg_mono : ∀ᵐ θ ∂μ, Monotone (fun N ↦ g N θ) := ae_of_all _ fun θ m n hmn ↦
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (dyadicGridMax_nonneg huv Y m θ)
      (dyadicGridMax_mono huv Y θ hmn) hp0.le)
  rw [lintegral_congr_ae hae_enorm, lintegral_iSup' hg_meas hg_mono]
  let err : ℕ → ℝ := fun N ↦
    ((2 ^ N + 1 : ℕ) : ℝ) ^ p⁻¹ * (K * ((v - u) / (2 : ℝ) ^ (N + 1)))
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    let r : ℝ := (2 : ℝ) ^ (-(1 - p⁻¹))
    have hr_lt : r < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [inv_lt_one_of_one_lt₀ hp])
    have hr_nn : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hbd : ∀ N, err N ≤ 2 ^ p⁻¹ * (K * (v - u)) * r ^ N := fun N ↦ by
      have hle : ((2 ^ N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ]
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N)]
      have hfac : ((2 : ℝ) ^ (N + 1)) ^ p⁻¹ / (2 : ℝ) ^ (N + 1) =
          2 ^ (p⁻¹ - 1) * r ^ N := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) (N + 1),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_natCast r N,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      have h2le : (2 : ℝ) ^ (p⁻¹ - 1) ≤ (2 : ℝ) ^ p⁻¹ :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc err N ≤ ((2 : ℝ) ^ (N + 1)) ^ p⁻¹ * (K * ((v - u) / (2 : ℝ) ^ (N + 1))) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hle
              (inv_nonneg.mpr hp0.le))
              (mul_nonneg hX.1 (div_nonneg (sub_nonneg.mpr huv) (by positivity)))
        _ = K * (v - u) * (((2 : ℝ) ^ (N + 1)) ^ p⁻¹ / (2 : ℝ) ^ (N + 1)) := by ring
        _ = K * (v - u) * ((2 : ℝ) ^ (p⁻¹ - 1) * r ^ N) := by rw [hfac]
        _ ≤ K * (v - u) * ((2 : ℝ) ^ p⁻¹ * r ^ N) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2le (pow_nonneg hr_nn N))
            (mul_nonneg hX.1 (sub_nonneg.mpr huv))
        _ = 2 ^ p⁻¹ * (K * (v - u)) * r ^ N := by ring
    have h0 : Tendsto (fun N ↦ 2 ^ p⁻¹ * (K * (v - u)) * r ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul
        (2 ^ p⁻¹ * (K * (v - u)))
    exact squeeze_zero (fun N ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg hX.1 (div_nonneg (sub_nonneg.mpr huv) (by positivity)))) hbd h0
  have hlim : Tendsto (fun N ↦ ∫⁻ θ, g N θ ∂μ) atTop (𝓝 (⨆ N, ∫⁻ θ, g N θ ∂μ)) :=
    tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono fun θ ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (dyadicGridMax_nonneg huv Y m θ)
        (dyadicGridMax_mono huv Y θ hmn) hp0.le)
  have hcont : Continuous fun x : ℝ ↦ ENNReal.ofReal (x ^ p) :=
    ENNReal.continuous_ofReal.comp (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le)
  have hlim_rhs : Tendsto (fun N ↦ ENNReal.ofReal ((talagrandIntervalConst p * K * (v - u) +
      err N) ^ p)) atTop
      (𝓝 (ENNReal.ofReal ((talagrandIntervalConst p * K * (v - u)) ^ p))) := by
    have hsum : Tendsto (fun N ↦ talagrandIntervalConst p * K * (v - u) + err N) atTop
        (𝓝 (talagrandIntervalConst p * K * (v - u))) := by
      simpa using (tendsto_const_nhds.add herr_tendsto)
    exact (hcont.tendsto _).comp hsum
  refine le_of_tendsto_of_tendsto hlim hlim_rhs (Eventually.of_forall fun N ↦ ?_)
  dsimp only [g]
  have hintN : Integrable (fun θ ↦ dyadicGridMax huv Y N θ ^ p) μ :=
    (memLp_normalizedIntervalMeasure 1 ((dyadicGridMax_continuousOn huv hY_θ N).rpow_const
      fun _ _ ↦ Or.inr hp0.le)).integrable le_rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hintN
    (ae_of_all _ fun θ ↦ Real.rpow_nonneg (dyadicGridMax_nonneg huv Y N θ) p)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnorm_eq : intervalLpNorm a b p (dyadicGridMax huv Y N) ^ p =
      ∫ θ, dyadicGridMax huv Y N θ ^ p ∂μ := by
    rw [intervalLpNorm_rpow_eq_integral hp0]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ by
      dsimp; rw [abs_of_nonneg (dyadicGridMax_nonneg huv Y N θ)])
  exact hnorm_eq ▸ Real.rpow_le_rpow (intervalLpNorm_nonneg _ _ _ _)
    (dyadicGridMax_intervalLpNorm_le hp huv hX N) hp0.le

/-- `MemLp` membership for the centered process supremum over $[u, v]$. -/
theorem memLp_biSup_Icc_norm_sub {a b p K u v : ℝ} (hp : 1 < p) (huv : u ≤ v)
    {X : ℝ → ℝ → E} (hX : HasLpIncrementBound a b p K u v X) :
    MemLp (fun θ ↦ ⨆ t ∈ Set.Icc u v, ‖X t θ - X u θ‖) (ENNReal.ofReal p)
      (normalizedIntervalMeasure a b) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS_ae : AEStronglyMeasurable (fun θ ↦ ⨆ t ∈ Set.Icc u v, ‖X t θ - X u θ‖)
      (normalizedIntervalMeasure a b) := aestronglyMeasurable_biSup_Icc_norm huv
    (fun θ hθ ↦ (hX.2.1 θ hθ).sub continuousOn_const)
    (fun t ht ↦ (hX.2.2.1 t ht).sub (hX.2.2.1 u (Set.left_mem_Icc.mpr huv)))
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hS_ae, ENNReal.toReal_ofReal hp0.le]
  exact (lintegral_enorm_rpow_biSup_sub_le hp huv hX).trans_lt ENNReal.ofReal_lt_top

/-- Talagrand interval dyadic chaining bound for the centered supremum over $[u, v]$. -/
theorem intervalLpNorm_sup_sub_le {a b p K u v : ℝ} (hp : 1 < p) (huv : u ≤ v)
    {X : ℝ → ℝ → E} (hX : HasLpIncrementBound a b p K u v X) :
    intervalLpNorm a b p (fun θ ↦ ⨆ t ∈ Set.Icc u v, ‖X t θ - X u θ‖) ≤
      talagrandIntervalConst p * K * (v - u) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hC_nn : 0 ≤ talagrandIntervalConst p * K * (v - u) :=
    mul_nonneg (mul_nonneg (talagrandIntervalConst_pos hp).le hX.1) (sub_nonneg.mpr huv)
  have hS_ae := (memLp_biSup_Icc_norm_sub hp huv hX).aestronglyMeasurable
  rw [intervalLpNorm_eq_toReal_eLpNorm_of_ae hp0 hS_ae,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hS_ae, ENNReal.toReal_ofReal hp0.le, one_div]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hC_nn)
  refine (ENNReal.rpow_le_rpow (lintegral_enorm_rpow_biSup_sub_le hp huv hX)
    (inv_nonneg.mpr hp0.le)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC_nn p) (inv_nonneg.mpr hp0.le),
    Real.rpow_rpow_inv hC_nn hp0.ne']

private lemma norm_biSup_Icc_le_norm_add_sub {a b u v : ℝ} (huv : u ≤ v) {X : ℝ → ℝ → E}
    (ht : ∀ θ ∈ Set.Icc a b, ContinuousOn (fun t ↦ X t θ) (Set.Icc u v)) :
    ∀ᵐ θ ∂normalizedIntervalMeasure a b, ‖⨆ t ∈ Set.Icc u v, ‖X t θ‖‖ ≤
      ‖((fun θ ↦ ‖X u θ‖) +
        fun θ ↦ ⨆ t ∈ Set.Icc u v, ‖X t θ - X u θ‖) θ‖ := by
  filter_upwards [ae_mem_Icc_normalizedIntervalMeasure a b] with θ hθ
  have hY_t : ContinuousOn (fun t ↦ ‖X t θ - X u θ‖) (Set.Icc u v) :=
    ((ht θ hθ).sub continuousOn_const).norm
  have hX_t : ContinuousOn (fun t ↦ ‖X t θ‖) (Set.Icc u v) := (ht θ hθ).norm
  have hsup_nn : 0 ≤ ⨆ t ∈ Set.Icc u v, ‖X t θ‖ := by
    rw [biSup_Icc_eq_sSup_image_of_continuousOn huv hX_t fun _ _ ↦ norm_nonneg _]
    exact (norm_nonneg _).trans
      (le_csSup (isCompact_Icc.bddAbove_image hX_t) ⟨u, Set.left_mem_Icc.mpr huv, rfl⟩)
  rw [Pi.add_apply, Real.norm_of_nonneg hsup_nn,
    biSup_Icc_eq_sSup_image_of_continuousOn huv hX_t fun _ _ ↦ norm_nonneg _,
    biSup_Icc_eq_sSup_image_of_continuousOn huv hY_t fun _ _ ↦ norm_nonneg _]
  refine le_trans ?_ (Real.le_norm_self _)
  refine csSup_le ⟨_, ⟨u, Set.left_mem_Icc.mpr huv, rfl⟩⟩ ?_
  rintro - ⟨t, ht, rfl⟩
  have htri : ‖X t θ‖ ≤ ‖X u θ‖ + ‖X t θ - X u θ‖ := by
    simpa [add_sub_cancel] using norm_add_le (X u θ) (X t θ - X u θ)
  exact htri.trans
    (add_le_add le_rfl (le_csSup (isCompact_Icc.bddAbove_image hY_t) ⟨t, ht, rfl⟩))

/-- `MemLp` membership for the uncentered process supremum over $[u, v]$. -/
theorem memLp_biSup_Icc_norm {a b p K u v : ℝ} (hp : 1 < p) (huv : u ≤ v)
    {X : ℝ → ℝ → E} (hX : HasLpIncrementBound a b p K u v X) :
    MemLp (fun θ ↦ ⨆ t ∈ Set.Icc u v, ‖X t θ‖) (ENNReal.ofReal p)
      (normalizedIntervalMeasure a b) :=
  ((memLp_normalizedIntervalMeasure (ENNReal.ofReal p)
    (hX.2.2.1 u (Set.left_mem_Icc.mpr huv)).norm).add
    (memLp_biSup_Icc_norm_sub hp huv hX)).mono
    (aestronglyMeasurable_biSup_Icc_norm huv hX.2.1 hX.2.2.1)
    (norm_biSup_Icc_le_norm_add_sub huv hX.2.1)

/-- Talagrand interval dyadic chaining bound for the uncentered supremum over $[u, v]$. -/
theorem intervalLpNorm_sup_le {a b p K u v M : ℝ} (hp : 1 < p) (huv : u ≤ v)
    {X : ℝ → ℝ → E} (hX : HasLpIncrementBound a b p K u v X)
    (hM : intervalLpNorm a b p (X u) ≤ M) :
    intervalLpNorm a b p (fun θ ↦ ⨆ t ∈ Set.Icc u v, ‖X t θ‖) ≤
      M + talagrandIntervalConst p * K * (v - u) := by
  have hmem_u := memLp_normalizedIntervalMeasure (ENNReal.ofReal p)
    (hX.2.2.1 u (Set.left_mem_Icc.mpr huv)).norm
  have hmem_sub := memLp_biSup_Icc_norm_sub hp huv hX
  have hmono := intervalLpNorm_mono_norm_of_memLp (zero_lt_one.trans hp)
    (memLp_biSup_Icc_norm hp huv hX).aestronglyMeasurable (hmem_u.add hmem_sub)
    (norm_biSup_Icc_le_norm_add_sub huv hX.2.1)
  refine hmono.trans ((intervalLpNorm_add_le_of_memLp hp.le hmem_u hmem_sub).trans ?_)
  rw [show intervalLpNorm a b p (fun θ ↦ ‖X u θ‖) = intervalLpNorm a b p (X u) by
    simp [intervalLpNorm_def]]
  exact add_le_add hM (intervalLpNorm_sup_sub_le hp huv hX)

end DyadicChaining

end ProbabilityTheory
