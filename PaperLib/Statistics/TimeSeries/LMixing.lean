module

public import PaperLib.Statistics.TimeSeries.BeveridgeNelson
public import PaperLib.Statistics.TimeSeries.Mixing

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Probability.Independence.Integration

/-!
# $M$-Boundedness, $O_M$ Stochastic Order Calculus, and Gerencsér $L$-Mixing Processes

Develops Gerencsér's $L$-mixing framework relative to a past/future $\sigma$-algebra pair
$(\mathcal{F}_n, \mathcal{G}_n)_{n \in \mathbb{Z}}$: $M$-boundedness, full $O_M$ calculus,
(uniform) $L$-mixing, independent-sequence and causal linear-filter closure, $L^2$ covariance decay
and $O(N^{-1/2})$ partial-sum bounds, exact $O_M(c_N)$ uniform empirical supremum bounds via dyadic
chaining on compact Euclidean sets, a diagonal-indicator counterexample without sample-path
regularity, an abstract $O_M(N^{-1})$ adaptive Taylor linearization lemma, and Rademacher / AR(1)
witnesses.

## Main declarations

- `ProbabilityTheory.IsMBoundedOn`, `ProbabilityTheory.IsMBounded`,
  `ProbabilityTheory.IsOMBounded`, `ProbabilityTheory.IsOMBounded.add`,
  `ProbabilityTheory.IsOMBounded.bilin`, `ProbabilityTheory.IsOMBounded.tendsto_measure_gt`:
  $M$-boundedness and $O_M$ stochastic order calculus.
- `ProbabilityTheory.IsPastFuturePair`, `ProbabilityTheory.lMixingCoeff`,
  `ProbabilityTheory.IsLMixing`, `ProbabilityTheory.IsUniformlyLMixingOn`,
  `ProbabilityTheory.isLMixing_of_indep_pastFuture`,
  `ProbabilityTheory.isLMixing_causalLinearProcess`:
  Gerencsér $L$-mixing processes and closure under causal exponentially stable filters.
- `ProbabilityTheory.abs_integral_mul_le_of_isLMixing`,
  `ProbabilityTheory.eLpNorm_avg_two_le_of_isLMixing`:
  covariance decay and $O(N^{-1/2})$ $L^2$ empirical average bounds.
- `ProbabilityTheory.isOMBounded_sup_of_dyadic_chaining`,
  `ProbabilityTheory.exists_counterexample_sup_without_regularity`,
  `ProbabilityTheory.isOMBounded_taylor_linearization`,
  `ProbabilityTheory.isOMBounded_const_mulVec`,
  `ProbabilityTheory.isOMBounded_inv_sub_of_perturbation`:
  dyadic-chaining $O_M(c_N)$ uniform empirical supremum bound, sharpness counterexample,
  adaptive $O_M(N^{-1})$ Taylor linearization, and matrix-inverse $O_M$ perturbation.
- `ProbabilityTheory.isLMixing_rademacherSeq`, `ProbabilityTheory.isLMixing_ar1Rademacher`,
  `ProbabilityTheory.not_isLMixing_natCast`:
  positive Rademacher / AR(1) and negative unbounded witnesses.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Internal $L^p$ and measurability helpers -/

private lemma stronglyMeasurable_tsum_real {Ω : Type*} {m : MeasurableSpace Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ j, StronglyMeasurable[m] (f j)) :
    StronglyMeasurable[m] (fun ω ↦ ∑' j : ℕ, f j ω) := by
  have hnorm : Measurable[m] (fun ω ↦ ∑' j : ℕ, ‖f j ω‖ₑ) := by
    simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup (f := fun (s : Finset ℕ) ω ↦ ∑ j ∈ s, ‖f j ω‖ₑ) fun s ↦
      s.measurable_fun_sum fun j _ ↦ (hf j).measurable.eNorm
  set S : Set Ω := (fun ω ↦ ∑' j : ℕ, ‖f j ω‖ₑ) ⁻¹' Iio (⊤ : ℝ≥0∞)
  have hS : MeasurableSet[m] S := hnorm (measurableSet_Iio (a := (⊤ : ℝ≥0∞)))
  refine stronglyMeasurable_of_tendsto atTop
    (fun N ↦ (Finset.stronglyMeasurable_fun_sum (Finset.range N) fun j _ ↦ hf j).indicator hS)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ S
  · have hsum : Summable (fun j : ℕ ↦ f j ω) :=
      (tsum_eNorm_ne_top_iff_summable_norm.mp (Set.mem_Iio.mp hω).ne).of_norm
    simp_rw [Set.indicator_of_mem hω]
    exact hsum.hasSum.tendsto_sum_nat
  · have hns : ¬ Summable (fun j : ℕ ↦ f j ω) := fun hs ↦
      hω (Set.mem_Iio.mpr (lt_top_iff_ne_top.mpr (tsum_eNorm_ne_top_iff_summable_norm.mpr hs.abs)))
    simp_rw [Set.indicator_of_notMem hω, tsum_eq_zero_of_not_summable hns]
    exact tendsto_const_nhds

private lemma eLpNorm_tsum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {q : ℝ≥0} (hq : 1 ≤ q) (hf : ∑' j : ℕ, eLpNorm (f j) q μ ≠ ⊤) :
    eLpNorm (fun ω ↦ ∑' j : ℕ, f j ω) q μ ≤ ∑' j : ℕ, eLpNorm (f j) q μ := by
  have : Fact ((1 : ℝ≥0∞) ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq⟩
  have hmem : ∀ j, MemLp (f j) q μ := fun j ↦
    (le_tsum (fun i ↦ eLpNorm (f i) q μ) j).trans_lt hf.lt_top
  let g : ℕ → Lp ℝ q μ := fun j ↦ (hmem j).toLp (f j)
  have hg : ∀ j, ‖g j‖ₑ = eLpNorm (f j) q μ := fun j ↦
    (MeasureTheory.Lp.eNorm_def _).trans (eLpNorm_congr_ae (hmem j).coeFn_toLp)
  have hcoe : (⇑(∑' j : ℕ, g j) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑' j : ℕ, f j ω := by
    filter_upwards [Lp.coeFn_tsum (f := g) (by simpa only [hg] using hf),
      ae_all_iff.mpr fun j ↦ (hmem j).coeFn_toLp] with ω h1 h2; rw [h1]; exact tsum_congr h2
  rw [eLpNorm_congr_ae hcoe.symm, ← MeasureTheory.Lp.eNorm_def]
  exact eNorm_tsum_le_tsum_eNorm.trans_eq (by simp only [hg])

/-! ### Section 1: $M$-boundedness and $O_M$ stochastic order calculus -/

section MBoundedAndOM
variable {Ω Θ E F G : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

/-- `X : Θ → ℤ → Ω → E` is $M$-bounded on `D ⊆ Θ`: uniform $L^q(\mu)$ bounds for all `q ≥ 1`. -/
def IsMBoundedOn (μ : Measure Ω) (X : Θ → ℤ → Ω → E) (D : Set Θ) : Prop :=
  ∀ q : ℝ≥0, 1 ≤ q → ∃ C : ℝ≥0, ∀ θ ∈ D, ∀ n : ℤ, eLpNorm (X θ n) q μ ≤ C

lemma isMBoundedOn_def (μ : Measure Ω) (X : Θ → ℤ → Ω → E) (D : Set Θ) : IsMBoundedOn μ X D ↔
    ∀ q : ℝ≥0, 1 ≤ q → ∃ C : ℝ≥0, ∀ θ ∈ D, ∀ n : ℤ, eLpNorm (X θ n) q μ ≤ C := Iff.rfl

/-- `X : ℤ → Ω → E` is $M$-bounded: uniform $L^q(\mu)$ bounds over `n : ℤ` for all `q ≥ 1`. -/
def IsMBounded (μ : Measure Ω) (X : ℤ → Ω → E) : Prop :=
  ∀ q : ℝ≥0, 1 ≤ q → ∃ C : ℝ≥0, ∀ n : ℤ, eLpNorm (X n) q μ ≤ C

lemma isMBounded_def (μ : Measure Ω) (X : ℤ → Ω → E) :
    IsMBounded μ X ↔ ∀ q : ℝ≥0, 1 ≤ q → ∃ C : ℝ≥0, ∀ n : ℤ, eLpNorm (X n) q μ ≤ C := Iff.rfl

/-- `X : ℕ → Ω → E` is $O_M(c_N)$: `‖X N‖_{L^q(μ)} ≤ C_q |c N|` for all `q ≥ 1` and `N ≥ 1`. -/
def IsOMBounded (μ : Measure Ω) (X : ℕ → Ω → E) (c : ℕ → ℝ) : Prop :=
  ∀ q : ℝ≥0, 1 ≤ q → ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N → eLpNorm (X N) q μ ≤ C * ENNReal.ofReal |c N|

lemma isOMBounded_def (μ : Measure Ω) (X : ℕ → Ω → E) (c : ℕ → ℝ) : IsOMBounded μ X c ↔
    ∀ q : ℝ≥0, 1 ≤ q → ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      eLpNorm (X N) q μ ≤ C * ENNReal.ofReal |c N| := Iff.rfl

lemma IsMBoundedOn.mono {μ : Measure Ω} {X : Θ → ℤ → Ω → E} {D₁ D₂ : Set Θ}
    (hX : IsMBoundedOn μ X D₂) (hD : D₁ ⊆ D₂) : IsMBoundedOn μ X D₁ := fun q hq ↦
  let ⟨C, hC⟩ := hX q hq; ⟨C, fun θ hθ n ↦ hC θ (hD hθ) n⟩

lemma IsMBoundedOn.eval {μ : Measure Ω} {X : Θ → ℤ → Ω → E} {D : Set Θ}
    (hX : IsMBoundedOn μ X D) {θ : Θ} (hθ : θ ∈ D) : IsMBounded μ (X θ) := fun q hq ↦
  let ⟨C, hC⟩ := hX q hq; ⟨C, fun n ↦ hC θ hθ n⟩

lemma isMBounded_zero (μ : Measure Ω) : IsMBounded μ (fun (_ : ℤ) (_ : Ω) ↦ (0 : E)) :=
  fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩

lemma isOMBounded_zero (μ : Measure Ω) (c : ℕ → ℝ) :
    IsOMBounded μ (fun (_ : ℕ) (_ : Ω) ↦ (0 : E)) c := fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩

/-- A uniformly a.e.-bounded measurable process on a probability space is $M$-bounded. -/
lemma isMBounded_of_ae_norm_le {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → E}
    (hmeas : ∀ n, AEStronglyMeasurable (X n) μ) {M : ℝ≥0}
    (hb : ∀ n, ∀ᵐ ω ∂μ, ‖X n ω‖ ≤ M) : IsMBounded μ X := fun q hq ↦
  ⟨M, fun n ↦ (eLpNorm_mono_ae_real (hmeas n) (hb n)).trans <| by
    rw [eLpNorm_const (c := (M : ℝ)) (by exact_mod_cast (zero_lt_one.trans_le hq).ne')
      (IsProbabilityMeasure.ne_zero μ)]; simp⟩

/-- Sum of two $O_M(c_N)$ sequences is $O_M(c_N)$. -/
theorem IsOMBounded.add {μ : Measure Ω} {X Y : ℕ → Ω → E} {c : ℕ → ℝ}
    (hX : IsOMBounded μ X c) (hY : IsOMBounded μ Y c) :
    IsOMBounded μ (fun N ω ↦ X N ω + Y N ω) c := fun q hq ↦ by
  obtain ⟨CX, hCX⟩ := hX q hq; obtain ⟨CY, hCY⟩ := hY q hq
  refine ⟨CX + CY, fun N hN ↦ (eLpNorm_add_le (by exact_mod_cast hq)).trans ?_⟩
  rw [ENNReal.coe_add, add_mul]; exact add_le_add (hCX N hN) (hCY N hN)

/-- Negation preserves $O_M(c_N)$. -/
theorem IsOMBounded.neg {μ : Measure Ω} {X : ℕ → Ω → E} {c : ℕ → ℝ} (hX : IsOMBounded μ X c) :
    IsOMBounded μ (fun N ω ↦ -X N ω) c := fun q hq ↦
  let ⟨C, hC⟩ := hX q hq; ⟨C, fun N hN ↦ (eLpNorm_neg (X N) q μ).le.trans (hC N hN)⟩

/-- Difference of two $O_M(c_N)$ sequences is $O_M(c_N)$. -/
theorem IsOMBounded.sub {μ : Measure Ω} {X Y : ℕ → Ω → E} {c : ℕ → ℝ}
    (hX : IsOMBounded μ X c) (hY : IsOMBounded μ Y c) :
    IsOMBounded μ (fun N ω ↦ X N ω - Y N ω) c := by simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Constant scalar multiplication preserves $O_M(c_N)$. -/
theorem IsOMBounded.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {μ : Measure Ω} {X : ℕ → Ω → E} {c : ℕ → ℝ} (a : 𝕜) (hX : IsOMBounded μ X c) :
    IsOMBounded μ (fun N ω ↦ a • X N ω) c := fun q hq ↦ by
  obtain ⟨C, hC⟩ := hX q hq; refine ⟨‖a‖₊ * C, fun N hN ↦ ?_⟩
  change eLpNorm (a • X N) q μ ≤ _
  rw [eLpNorm_const_smul, eNorm_eq_nnNorm, ENNReal.coe_mul, mul_assoc]; gcongr; exact hC N hN

/-- Scale domination: `|c N| ≤ K * |d N|` transfers `O_M(c)` to `O_M(d)`. -/
theorem IsOMBounded.of_le {μ : Measure Ω} {X : ℕ → Ω → E} {c d : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hcd : ∀ N : ℕ, 1 ≤ N → |c N| ≤ K * |d N|) (hX : IsOMBounded μ X c) : IsOMBounded μ X d :=
  fun q hq ↦ by
    obtain ⟨C, hC⟩ := hX q hq; refine ⟨C * K.toNNReal, fun N hN ↦ (hC N hN).trans ?_⟩
    rw [ENNReal.coe_mul, mul_assoc, show (K.toNNReal : ℝ≥0∞) = ENNReal.ofReal K from rfl,
      ← ENNReal.ofReal_mul hK]; gcongr; exact hcd N hN

/-- Pointwise norm preserves $O_M(c_N)$. -/
theorem IsOMBounded.norm {μ : Measure Ω} {X : ℕ → Ω → E} {c : ℕ → ℝ} (hX : IsOMBounded μ X c) :
    IsOMBounded μ (fun N ω ↦ ‖X N ω‖) c := fun q hq ↦
  let ⟨C, hC⟩ := hX q hq
  ⟨C, fun N hN ↦ (eLpNorm_norm (X N) (aestronglyMeasurable_of_eLpNorm_ne_top
    ((hC N hN).trans_lt (by finiteness)).ne)).le.trans (hC N hN)⟩

/-- Almost-everywhere norm domination transfers $O_M(c_N)$ to any measurable sequence. -/
theorem IsOMBounded.of_ae_norm_le [NormedAddCommGroup F] {μ : Measure Ω}
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {c : ℕ → ℝ}
    (hmeas : ∀ N : ℕ, 1 ≤ N → AEStronglyMeasurable (X N) μ)
    (hle : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂μ, ‖X N ω‖ ≤ ‖Y N ω‖) (hY : IsOMBounded μ Y c) :
    IsOMBounded μ X c := fun q hq ↦
  let ⟨C, hC⟩ := hY q hq; ⟨C, fun N hN ↦ (eLpNorm_mono_ae (hmeas N hN) (hle N hN)).trans (hC N hN)⟩

/-- Continuous bilinear combination of $O_M(c_N)$ and $O_M(d_N)$ is $O_M(c_N d_N)$ via $L^{2q}$. -/
theorem IsOMBounded.bilin [NormedAddCommGroup F] [NormedAddCommGroup G]
    {μ : Measure Ω} {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {c d : ℕ → ℝ}
    (b : E → F → G) (K : ℝ≥0) (hb : Continuous b.uncurry)
    (hbound : ∀ x y, ‖b x y‖ ≤ K * ‖x‖ * ‖y‖)
    (hX : IsOMBounded μ X c) (hY : IsOMBounded μ Y d) :
    IsOMBounded μ (fun N ω ↦ b (X N ω) (Y N ω)) (fun N ↦ c N * d N) := fun q hq ↦ by
  have h2q : 1 ≤ 2 * q := one_le_mul_of_one_le_of_one_le (by norm_num) hq
  obtain ⟨CX, hCX⟩ := hX (2 * q) h2q; obtain ⟨CY, hCY⟩ := hY (2 * q) h2q
  have : ENNReal.HolderTriple ((2 * q : ℝ≥0) : ℝ≥0∞) ((2 * q : ℝ≥0) : ℝ≥0∞) (q : ℝ≥0∞) := ⟨by
    rw [show ((2 * q : ℝ≥0) : ℝ≥0∞) = 2 * (q : ℝ≥0∞) by push_cast; rfl,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]⟩
  refine ⟨K * CX * CY, fun N hN ↦ (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (μ := μ)
    (p := ((2 * q : ℝ≥0) : ℝ≥0∞)) (q := ((2 * q : ℝ≥0) : ℝ≥0∞)) (r := (q : ℝ≥0∞))
    b K hb (Eventually.of_forall fun ω ↦ hbound (X N ω) (Y N ω))
    (by exact_mod_cast (zero_lt_one.trans_le hq))).trans
      ((mul_le_mul' (mul_le_mul_right (hCX N hN) _) (hCY N hN)).trans_eq ?_)⟩
  rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.coe_mul, ENNReal.coe_mul]; ring

/-- Product rule for $O_M$ in any normed ring: $O_M(c_N) \cdot O_M(d_N) = O_M(c_N d_N)$. -/
theorem IsOMBounded.mul {R : Type*} [NormedRing R] {μ : Measure Ω}
    {X Y : ℕ → Ω → R} {c d : ℕ → ℝ} (hX : IsOMBounded μ X c) (hY : IsOMBounded μ Y d) :
    IsOMBounded μ (fun N ω ↦ X N ω * Y N ω) (fun N ↦ c N * d N) :=
  hX.bilin (· * ·) 1 continuous_mul (fun x y ↦ by simpa using norm_mul_le x y) hY

/-- Markov tail bound for $O_M(c_N)$ sequences at any order $q \ge 1$. -/
theorem IsOMBounded.measure_ge_le {μ : Measure Ω} {X : ℕ → Ω → E} {c : ℕ → ℝ}
    (hX : IsOMBounded μ X c) {q : ℝ≥0} (hq : 1 ≤ q) :
    ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε →
      μ {ω | ε ≤ ‖X N ω‖} ≤ (C * ENNReal.ofReal |c N| / ENNReal.ofReal ε) ^ (q : ℝ) := by
  obtain ⟨C, hC⟩ := hX q hq; refine ⟨C, fun N hN ε hε ↦ ?_⟩
  rw [show {ω | ε ≤ ‖X N ω‖} = {ω | ENNReal.ofReal ε ≤ ‖X N ω‖ₑ} by
      ext ω; simp [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)],
    ENNReal.div_rpow_of_nonneg _ _ q.coe_nonneg, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε) ENNReal.ofReal_ne_top).ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg q.coe_nonneg ENNReal.ofReal_ne_top)), mul_comm]
  exact (mul_meas_ge_le_pow_eLpNorm' μ (by exact_mod_cast (zero_lt_one.trans_le hq).ne')
    ENNReal.coe_ne_top (f := X N) (ENNReal.ofReal ε)).trans
    (ENNReal.rpow_le_rpow (hC N hN) q.coe_nonneg)

/-- Convergence in probability: if `X = O_M(c)` and `c N → 0`, then `μ {ω | ε < ‖X N ω‖} → 0`. -/
theorem IsOMBounded.tendsto_measure_gt {μ : Measure Ω} {X : ℕ → Ω → E} {c : ℕ → ℝ}
    (hX : IsOMBounded μ X c) (hc : Tendsto c atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ μ {ω | ε < ‖X N ω‖}) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hX.measure_ge_le (q := 1) le_rfl
  have h1 : Tendsto (fun N ↦ ENNReal.ofReal |c N|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (continuous_abs.continuousAt.tendsto.comp hc)
  have h2 : Tendsto (fun N ↦ (C : ℝ≥0∞) * ENNReal.ofReal |c N|) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.coe_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun N ↦ (C * ENNReal.ofReal |c N|) / ENNReal.ofReal ε)
    (by simpa only [ENNReal.zero_div] using
      ENNReal.Tendsto.div_const h2 (Or.inr (ENNReal.ofReal_pos.mpr hε).ne'))
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans
    (by simpa only [NNReal.coe_one, ENNReal.rpow_one] using hC N hN ε hε)

end MBoundedAndOM

/-! ### Section 2: Past/future $\sigma$-algebra pairs and $L$-mixing processes -/

section LMixingDefs
variable {Ω Θ : Type*} [mΩ : MeasurableSpace Ω]

/-- Past/future $\sigma$-algebra pair: increasing `ℱ`, decreasing `𝒢`, and `Indep (ℱ n) (𝒢 n) μ`. -/
def IsPastFuturePair (μ : Measure Ω) (ℱ 𝒢 : ℤ → MeasurableSpace Ω) : Prop :=
  (∀ n, ℱ n ≤ mΩ) ∧ (∀ n, 𝒢 n ≤ mΩ) ∧ Monotone ℱ ∧ Antitone 𝒢 ∧ (∀ n, Indep (ℱ n) (𝒢 n) μ)

lemma isPastFuturePair_def (μ : Measure Ω) (ℱ 𝒢 : ℤ → MeasurableSpace Ω) :
    IsPastFuturePair μ ℱ 𝒢 ↔ (∀ n, ℱ n ≤ mΩ) ∧ (∀ n, 𝒢 n ≤ mΩ) ∧ Monotone ℱ ∧ Antitone 𝒢 ∧
      (∀ n, Indep (ℱ n) (𝒢 n) μ) := Iff.rfl

lemma IsPastFuturePair.indep_of_le {μ : Measure Ω} {ℱ 𝒢 : ℤ → MeasurableSpace Ω}
    (hpf : IsPastFuturePair μ ℱ 𝒢) {m n : ℤ} (hmn : m ≤ n) : Indep (ℱ m) (𝒢 n) μ :=
  indep_of_indep_of_le_left (hpf.2.2.2.2 n) (hpf.2.2.1 hmn)

/-- Lag-$\tau$ $L^q$-mixing coefficient
$\gamma_q(\tau, X) = \sup_n \|X_n - \mathbb{E}[X_n \mid \mathcal{G}_{n - \tau}]\|_{L^q(\mu)}$. -/
noncomputable def lMixingCoeff (μ : Measure Ω) (𝒢 : ℤ → MeasurableSpace Ω)
    (X : ℤ → Ω → ℝ) (q : ℝ≥0) (τ : ℕ) : ℝ≥0∞ :=
  ⨆ n : ℤ, eLpNorm (fun ω ↦ X n ω - (μ[X n | 𝒢 (n - τ)]) ω) q μ

lemma lMixingCoeff_def (μ : Measure Ω) (𝒢 : ℤ → MeasurableSpace Ω) (X : ℤ → Ω → ℝ) (q : ℝ≥0)
    (τ : ℕ) : lMixingCoeff μ 𝒢 X q τ =
      ⨆ n : ℤ, eLpNorm (fun ω ↦ X n ω - (μ[X n | 𝒢 (n - τ)]) ω) q μ := rfl

lemma eLpNorm_sub_condExp_le_lMixingCoeff (μ : Measure Ω) (𝒢 : ℤ → MeasurableSpace Ω)
    (X : ℤ → Ω → ℝ) (q : ℝ≥0) (τ : ℕ) (n : ℤ) :
    eLpNorm (fun ω ↦ X n ω - (μ[X n | 𝒢 (n - τ)]) ω) q μ ≤ lMixingCoeff μ 𝒢 X q τ :=
  le_iSup (fun n : ℤ ↦ eLpNorm (fun ω ↦ X n ω - (μ[X n | 𝒢 (n - τ)]) ω) q μ) n

/-- Real-valued $L$-mixing process with respect to `(ℱ, 𝒢)`. -/
def IsLMixing (μ : Measure Ω) (ℱ 𝒢 : ℤ → MeasurableSpace Ω) (X : ℤ → Ω → ℝ) : Prop :=
  IsPastFuturePair μ ℱ 𝒢 ∧ (∀ n, StronglyMeasurable[ℱ n] (X n)) ∧ IsMBounded μ X ∧
    ∀ q : ℝ≥0, 1 ≤ q → ∑' τ : ℕ, lMixingCoeff μ 𝒢 X q τ < ⊤

lemma isLMixing_def (μ : Measure Ω) (ℱ 𝒢 : ℤ → MeasurableSpace Ω) (X : ℤ → Ω → ℝ) :
    IsLMixing μ ℱ 𝒢 X ↔ IsPastFuturePair μ ℱ 𝒢 ∧ (∀ n, StronglyMeasurable[ℱ n] (X n)) ∧
      IsMBounded μ X ∧ ∀ q : ℝ≥0, 1 ≤ q → ∑' τ : ℕ, lMixingCoeff μ 𝒢 X q τ < ⊤ := Iff.rfl

/-- Parameter-dependent process uniformly $L$-mixing on `D ⊆ Θ` with respect to `(ℱ, 𝒢)`. -/
def IsUniformlyLMixingOn (μ : Measure Ω) (ℱ 𝒢 : ℤ → MeasurableSpace Ω)
    (X : Θ → ℤ → Ω → ℝ) (D : Set Θ) : Prop :=
  IsPastFuturePair μ ℱ 𝒢 ∧ (∀ θ ∈ D, ∀ n, StronglyMeasurable[ℱ n] (X θ n)) ∧
    IsMBoundedOn μ X D ∧ ∀ q : ℝ≥0, 1 ≤ q → ∑' τ : ℕ, (⨆ θ ∈ D, lMixingCoeff μ 𝒢 (X θ) q τ) < ⊤

lemma isUniformlyLMixingOn_def (μ : Measure Ω) (ℱ 𝒢 : ℤ → MeasurableSpace Ω)
    (X : Θ → ℤ → Ω → ℝ) (D : Set Θ) : IsUniformlyLMixingOn μ ℱ 𝒢 X D ↔
      IsPastFuturePair μ ℱ 𝒢 ∧ (∀ θ ∈ D, ∀ n, StronglyMeasurable[ℱ n] (X θ n)) ∧
        IsMBoundedOn μ X D ∧
        ∀ q : ℝ≥0, 1 ≤ q → ∑' τ : ℕ, (⨆ θ ∈ D, lMixingCoeff μ 𝒢 (X θ) q τ) < ⊤ := Iff.rfl

lemma IsUniformlyLMixingOn.eval {μ : Measure Ω} {ℱ 𝒢 : ℤ → MeasurableSpace Ω}
    {X : Θ → ℤ → Ω → ℝ} {D : Set Θ} (hX : IsUniformlyLMixingOn μ ℱ 𝒢 X D)
    {θ : Θ} (hθ : θ ∈ D) : IsLMixing μ ℱ 𝒢 (X θ) :=
  ⟨hX.1, hX.2.1 θ hθ, hX.2.2.1.eval hθ, fun q hq ↦ lt_of_le_of_lt (tsum_le_tsum fun τ ↦
    le_iSup₂ (f := fun θ (_ : θ ∈ D) ↦ lMixingCoeff μ 𝒢 (X θ) q τ) θ hθ) (hX.2.2.2 q hq)⟩

/-- Every mutually independent sequence generates `(pastSigma ε, fun n ↦ futureSigma ε (n + 1))`. -/
theorem isPastFuturePair_pastSigma_futureSigma {μ : Measure Ω}
    {ε : ℤ → Ω → ℝ} (hmeas : ∀ i, Measurable (ε i)) (hindep : iIndepFun ε μ) :
    IsPastFuturePair μ (pastSigma ε) (fun n ↦ futureSigma ε (n + 1)) := by
  refine ⟨fun n ↦ pastSigma_le hmeas n, fun n ↦ futureSigma_le hmeas (n + 1),
    pastSigma_mono ε, fun a b hab ↦ futureSigma_anti ε (by omega), fun n ↦ ?_⟩
  dsimp only; rw [pastSigma_def, futureSigma_def]
  have hsSup : ∀ P : ℤ → Prop, sSup {m | ∃ s, P s ∧ m = MeasurableSpace.comap (ε s) inferInstance} =
      ⨆ k ∈ {k : ℤ | P k}, MeasurableSpace.comap (ε k) inferInstance := fun P ↦
    le_antisymm (sSup_le fun _ ⟨k, hk, h⟩ ↦ h ▸ le_iSup₂
      (f := fun k (_ : k ∈ {k : ℤ | P k}) ↦ MeasurableSpace.comap (ε k) inferInstance) k hk)
      (iSup₂_le fun k hk ↦ le_sSup ⟨k, hk, rfl⟩)
  rw [hsSup (· ≤ n), hsSup (n + 1 ≤ ·)]
  exact indep_iSup_of_disjoint (fun i ↦ (hmeas i).comap_le) hindep
    (Set.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega)

/-- First-order difference-quotient process `(X θ₁ n ω - X θ₂ n ω) / dist θ₁ θ₂`. -/
noncomputable def diffQuotProcess {Θ' Ω' : Type*} [PseudoMetricSpace Θ']
    (X : Θ' → ℤ → Ω' → ℝ) (θ₁ θ₂ : Θ') (n : ℤ) (ω : Ω') : ℝ :=
  (X θ₁ n ω - X θ₂ n ω) / dist θ₁ θ₂

lemma diffQuotProcess_def {Θ' Ω' : Type*} [PseudoMetricSpace Θ'] (X : Θ' → ℤ → Ω' → ℝ) :
    diffQuotProcess X = fun θ₁ θ₂ n ω ↦ (X θ₁ n ω - X θ₂ n ω) / dist θ₁ θ₂ := rfl

@[simp, grind =] lemma diffQuotProcess_apply {Θ' Ω' : Type*} [PseudoMetricSpace Θ']
    (X : Θ' → ℤ → Ω' → ℝ) (θ₁ θ₂ : Θ') (n : ℤ) (ω : Ω') :
    diffQuotProcess X θ₁ θ₂ n ω = (X θ₁ n ω - X θ₂ n ω) / dist θ₁ θ₂ := rfl

end LMixingDefs

/-! ### Section 3: Independent-sequence $L$-mixing and linear-filter closure -/

section LMixingClosure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ 𝒢 : ℤ → MeasurableSpace Ω}

private lemma eLpNorm_sub_condExp_le_two_mul {f : Ω → ℝ} {m : MeasurableSpace Ω}
    {q : ℝ≥0} (hq : 1 ≤ q) : eLpNorm (fun ω ↦ f ω - (μ[f | m]) ω) q μ ≤ 2 * eLpNorm f q μ := by
  have hq' : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hq
  rw [show (fun ω ↦ f ω - (μ[f | m]) ω) = f + -μ[f | m] from funext fun _ ↦ sub_eq_add_neg _ _,
    two_mul]
  exact ((eLpNorm_add_le (μ := μ) (f := f) (g := -μ[f | m]) hq').trans_eq
    (by rw [eLpNorm_neg])).trans (add_le_add le_rfl (eLpNorm_condExp_le_eLpNorm f hq'))

/-- An $M$-bounded adapted process that is `𝒢 (n - 1)`-measurable at each `n` is $L$-mixing. -/
theorem isLMixing_of_indep_pastFuture [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hpf : IsPastFuturePair μ ℱ 𝒢) (hε_past : ∀ n, StronglyMeasurable[ℱ n] (ε n))
    (hε_fut : ∀ n, StronglyMeasurable[𝒢 (n - 1)] (ε n)) (hε_mb : IsMBounded μ ε) :
    IsLMixing μ ℱ 𝒢 ε := by
  refine ⟨hpf, hε_past, hε_mb, fun q hq ↦ ?_⟩
  obtain ⟨Cq, hCq⟩ := hε_mb q hq; obtain ⟨C₁, hC₁⟩ := hε_mb 1 le_rfl
  rw [tsum_eq_single 0 fun τ hτ ↦ by
    rw [lMixingCoeff_def, ENNReal.iSup_eq_zero]; intro n
    rw [condExp_of_stronglyMeasurable (hpf.2.1 _)
      ((hε_fut n).mono (hpf.2.2.2.1 (show n - (τ : ℤ) ≤ n - 1 by omega)))
      (memLp_one_iff_integrable.mp ((hC₁ n).trans_lt ENNReal.coe_lt_top))]; simp]
  exact (iSup_le fun n ↦ (eLpNorm_sub_condExp_le_two_mul hq).trans
    (mul_le_mul_right (hCq n) 2)).trans_lt (by finiteness)

/-- Exponentially decaying causal linear filters preserve $L$-mixing. -/
theorem isLMixing_causalLinearProcess [IsProbabilityMeasure μ] {h : ℕ → ℝ} {ε : ℤ → Ω → ℝ}
    {M ρ : ℝ} (hM : 0 ≤ M) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hh : ∀ k : ℕ, |h k| ≤ M * ρ ^ k)
    (hpf : IsPastFuturePair μ ℱ 𝒢) (hε_past : ∀ n, StronglyMeasurable[ℱ n] (ε n))
    (hε_fut : ∀ n, StronglyMeasurable[𝒢 (n - 1)] (ε n)) (hε_mb : IsMBounded μ ε) :
    IsLMixing μ ℱ 𝒢 (causalLinearProcess h ε) := by
  have hgeom : Summable (fun k : ℕ ↦ ρ ^ k) := summable_geometric_of_lt_one hρ0 hρ1
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hterm : ∀ (q Cq : ℝ≥0), (∀ k : ℤ, eLpNorm (ε k) q μ ≤ Cq) → ∀ (n : ℤ) (k : ℕ),
      eLpNorm (fun ω ↦ h k * ε (n - (k : ℤ)) ω) q μ ≤ ENNReal.ofReal (M * ρ ^ k) * Cq :=
    fun q Cq hCq n k ↦ by
      change eLpNorm (h k • ε (n - (k : ℤ))) q μ ≤ _
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]; gcongr; exacts [hh k, hCq _]
  have htail : ∀ (q Cq : ℝ≥0), (∀ k : ℤ, eLpNorm (ε k) q μ ≤ Cq) → ∀ (n : ℤ) (τ : ℕ),
      ∑' j : ℕ, eLpNorm (fun ω ↦ h (j + τ) * ε (n - ((j + τ : ℕ) : ℤ)) ω) q μ ≤
        ENNReal.ofReal (M * ρ ^ τ / (1 - ρ)) * Cq := fun q Cq hCq n τ ↦ by
    have hcalc : (fun j : ℕ ↦ M * ρ ^ (j + τ)) = fun j ↦ (M * ρ ^ τ) * ρ ^ j := by
      ext j; rw [pow_add]; ring
    refine (tsum_le_tsum fun j ↦ hterm q Cq hCq n (j + τ)).trans_eq ?_
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (by rw [hcalc]; exact hgeom.mul_left _),
      hcalc, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  refine ⟨hpf, fun n ↦ stronglyMeasurable_tsum_real fun j ↦
      stronglyMeasurable_const.mul ((hε_past (n - j)).mono (hpf.2.2.1 (by omega))),
    fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨Cq, hCq⟩ := hε_mb q hq; refine ⟨(M / (1 - ρ)).toNNReal * Cq, fun n ↦ ?_⟩
    have hts := htail q Cq hCq n 0; simp only [add_zero, pow_zero, mul_one] at hts
    exact (eLpNorm_tsum_le hq (hts.trans_lt (by finiteness)).ne).trans
      (hts.trans_eq (by rw [ENNReal.coe_mul]; rfl))
  · obtain ⟨Cq, hCq⟩ := hε_mb q hq; obtain ⟨C₁, hC₁⟩ := hε_mb 1 le_rfl
    refine lt_of_le_of_lt (tsum_le_tsum fun τ ↦ iSup_le fun n ↦ ?_) (by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun τ ↦ pow_nonneg hρ0 τ) hgeom]
      finiteness : ∑' τ : ℕ, ENNReal.ofReal (2 * M / (1 - ρ)) * Cq * ENNReal.ofReal (ρ ^ τ) < ⊤)
    let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range τ, h j * ε (n - (j : ℤ)) ω
    let R : Ω → ℝ := fun ω ↦ ∑' j : ℕ, h (j + τ) * ε (n - ((j + τ : ℕ) : ℤ)) ω
    have hsplit : causalLinearProcess h ε n =ᵐ[μ] S + R := by
      have hts := htail 1 C₁ hC₁ n 0; simp only [add_zero, pow_zero, mul_one] at hts
      filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl
        (hts.trans_lt (by finiteness)).ne] with ω hω; exact (hω.of_norm.sum_add_tsum_nat_add τ).symm
    have hSi : Integrable S μ := integrable_finsetSum _ fun j _ ↦
      memLp_one_iff_integrable.mp ((hterm 1 C₁ hC₁ n j).trans_lt (by finiteness))
    have hRi : Integrable R μ := memLp_one_iff_integrable.mp <|
      (eLpNorm_tsum_le le_rfl ((htail 1 C₁ hC₁ n τ).trans_lt (by finiteness)).ne).trans_lt
        ((htail 1 C₁ hC₁ n τ).trans_lt (by finiteness))
    have hce : μ[S | 𝒢 (n - (τ : ℤ))] = S := condExp_of_stronglyMeasurable (hpf.2.1 _)
      (Finset.stronglyMeasurable_fun_sum (Finset.range τ) fun j hj ↦ stronglyMeasurable_const.mul
        ((hε_fut (n - j)).mono (hpf.2.2.2.1 (by have := Finset.mem_range.mp hj; omega)))) hSi
    rw [eLpNorm_congr_ae (show (fun ω ↦ causalLinearProcess h ε n ω -
        (μ[causalLinearProcess h ε n | 𝒢 (n - (τ : ℤ))]) ω) =ᵐ[μ]
        fun ω ↦ R ω - (μ[R | 𝒢 (n - (τ : ℤ))]) ω by
      filter_upwards [hsplit, condExp_congr_ae (m := 𝒢 (n - (τ : ℤ))) hsplit,
        condExp_add hSi hRi (𝒢 (n - (τ : ℤ)))] with ω h1 h2 h3
      rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, hce]; ring)]
    refine (eLpNorm_sub_condExp_le_two_mul hq).trans ((mul_le_mul_right
      ((eLpNorm_tsum_le hq ((htail q Cq hCq n τ).trans_lt (by finiteness)).ne).trans
        (htail q Cq hCq n τ)) 2).trans_eq ?_)
    rw [← mul_assoc, show (2 : ℝ≥0∞) * ENNReal.ofReal (M * ρ ^ τ / (1 - ρ)) =
        ENNReal.ofReal (2 * M / (1 - ρ)) * ENNReal.ofReal (ρ ^ τ) by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring]; ring

end LMixingClosure

/-! ### Section 4: Gerencsér $L^2$ covariance decay and $O(N^{-1/2})$ partial-sum bound -/

section L2PartialSums
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ 𝒢 : ℤ → MeasurableSpace Ω}

/-- Gerencsér $L^2$ covariance decay: `|\mathbb{E}[X_m X_n]| ≤ ‖X_m‖_{L^2} γ_2(n - m, X)`. -/
theorem abs_integral_mul_le_of_isLMixing {X : ℤ → Ω → ℝ}
    (hX : IsLMixing μ ℱ 𝒢 X) (hzero : ∀ k, ∫ ω, X k ω ∂μ = 0) {m n : ℤ} (hmn : m ≤ n) :
    |∫ ω, X m ω * X n ω ∂μ| ≤
      (eLpNorm (X m) 2 μ).toReal * (lMixingCoeff μ 𝒢 X 2 (n - m).toNat).toReal := by
  obtain ⟨C2, hC2⟩ := hX.2.2.1 2 (by norm_num)
  have hmem : ∀ k, MemLp (X k) 2 μ := fun k ↦ (hC2 k).trans_lt ENNReal.coe_lt_top
  let g : Ω → ℝ := μ[X n | 𝒢 m]; have hgm : MemLp g 2 μ := (hmem n).condExp (by norm_num)
  have hind : IndepFun (X m) g μ := indep_of_indep_of_le_left
    (indep_of_indep_of_le_right (hX.1.2.2.2.2 m) stronglyMeasurable_condExp.measurable.comap_le)
    (hX.2.1 m).measurable.comap_le
  have hi1 : Integrable (fun ω ↦ X m ω * (X n ω - g ω)) μ :=
    (hmem m).integrable_mul ((hmem n).sub hgm)
  have hi2 : Integrable (fun ω ↦ X m ω * g ω) μ := (hmem m).integrable_mul hgm
  rw [show (∫ ω, X m ω * X n ω ∂μ) = ∫ ω, X m ω * (X n ω - g ω) ∂μ by
    rw [show (fun ω ↦ X m ω * X n ω) = fun ω ↦ X m ω * (X n ω - g ω) + X m ω * g ω by ext; ring,
      integral_add hi1 hi2, hind.integral_fun_mul_eq_mul_integral
        (hmem m).aestronglyMeasurable hgm.aestronglyMeasurable, hzero m, zero_mul, add_zero]]
  have hcs : eLpNorm (fun ω ↦ X m ω * (X n ω - g ω)) 1 μ ≤
      eLpNorm (X m) 2 μ * eLpNorm (fun ω ↦ X n ω - g ω) 2 μ := by
    have : ENNReal.HolderTriple 2 2 1 := ⟨by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, inv_one]⟩
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (μ := μ) (p := 2) (q := 2) (r := 1)
        (f := X m) (g := fun ω ↦ X n ω - g ω) (· * ·) 1 continuous_mul
        (Eventually.of_forall fun ω ↦ by simp) zero_lt_one
  have hsub : eLpNorm (fun ω ↦ X n ω - g ω) 2 μ ≤ lMixingCoeff μ 𝒢 X 2 (n - m).toNat := by
    have h1 := eLpNorm_sub_condExp_le_lMixingCoeff μ 𝒢 X 2 (n - m).toNat n
    rwa [show n - ((n - m).toNat : ℤ) = m by omega, ENNReal.coe_ofNat] at h1
  refine abs_integral_le_integral_abs.trans <| (show ∫ ω, |X m ω * (X n ω - g ω)| ∂μ =
      (eLpNorm (fun ω ↦ X m ω * (X n ω - g ω)) 1 μ).toReal by
    rw [eLpNorm_one_eq_lintegral_eNorm hi1.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hi1.aestronglyMeasurable]; rfl).trans_le ?_
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hmem m).eLpNorm_ne_top
    ((le_tsum (fun τ ↦ lMixingCoeff μ 𝒢 X 2 τ) (n - m).toNat).trans_lt
      (hX.2.2.2 2 (by norm_num))).ne) (hcs.trans (mul_le_mul_right hsub _))

/-- Explicit $L^2$ partial-sum bound for a zero-mean $L$-mixing process with `‖X k‖_{L^2} ≤ M`. -/
theorem eLpNorm_avg_two_le_of_isLMixing_of_bound {X : ℤ → Ω → ℝ}
    (hX : IsLMixing μ ℱ 𝒢 X) (hzero : ∀ k, ∫ ω, X k ω ∂μ = 0) {M : ℝ≥0}
    (hM : ∀ k : ℤ, eLpNorm (X k) 2 μ ≤ M) {N : ℕ} (hN : 1 ≤ N) :
    eLpNorm (fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X n ω) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (2 * (M : ℝ) *
        (∑' τ : ℕ, lMixingCoeff μ 𝒢 X 2 τ).toReal) / Real.sqrt N) := by
  have hΓ : (∑' τ : ℕ, lMixingCoeff μ 𝒢 X 2 τ) ≠ ⊤ := (hX.2.2.2 2 (by norm_num)).ne
  have hmem : ∀ k : ℤ, MemLp (X k) 2 μ := fun k ↦ (hM k).trans_lt ENNReal.coe_lt_top
  let S : Ω → ℝ := fun ω ↦ ∑ n ∈ Finset.range N, X n ω
  have hSm : MemLp S 2 μ := memLp_finsetSum _ fun n _ ↦ hmem n
  let f : ℕ → ℝ := fun τ ↦ (lMixingCoeff μ 𝒢 X 2 τ).toReal
  have hcov : ∀ {a b : ℕ}, (a : ℤ) ≤ b → |∫ ω, X a ω * X b ω ∂μ| ≤ (M : ℝ) * f (b - a) := by
    intro a b hab; have h1 := abs_integral_mul_le_of_isLMixing hX hzero hab
    rw [show ((b : ℤ) - a).toNat = b - a by omega] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((ENNReal.toReal_mono ENNReal.coe_ne_top (hM a)).trans_eq (ENNReal.coe_toReal M))
      ENNReal.toReal_nonneg)
  have hpart : ∀ (s : Finset ℕ) (g : ℕ → ℕ) (i : ℕ), Set.InjOn g s →
      (∀ j ∈ s, ∫ ω, X i ω * X j ω ∂μ ≤ (M : ℝ) * f (g j)) →
      ∑ j ∈ s, ∫ ω, X i ω * X j ω ∂μ ≤ (M : ℝ) * ∑' τ, f τ := fun s g i hinj hle ↦
    ((Finset.sum_le_sum hle).trans_eq (Finset.mul_sum ..).symm).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_image (f := f) hinj ▸
        (ENNReal.summable_toReal hΓ).sum_le_tsum _ fun _ _ ↦ ENNReal.toReal_nonneg) M.coe_nonneg)
  have hsq : ∫ ω, S ω ^ 2 ∂μ ≤ (N : ℝ) * (2 * (M : ℝ) * ∑' τ, f τ) := by
    have hint : ∀ i j : ℕ, Integrable (fun ω ↦ X i ω * X j ω) μ := fun i j ↦
      (hmem i).integrable_mul (hmem j)
    rw [show (fun ω ↦ S ω ^ 2) = fun ω ↦ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          X i ω * X j ω by
        ext ω; simp only [S, sq, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_comm,
      integral_finsetSum (f := fun (i : ℕ) ω ↦ ∑ j ∈ Finset.range N, X i ω * X j ω) _
        fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    refine (Finset.sum_le_sum (g := fun _ : ℕ ↦ 2 * (M : ℝ) * ∑' τ, f τ) fun i _ ↦ ?_).trans_eq
      (by simp)
    rw [integral_finsetSum (f := fun (j : ℕ) ω ↦ X i ω * X j ω) _ fun j _ ↦ hint i j,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range N) (i ≤ ·),
      show 2 * (M : ℝ) * ∑' τ, f τ = (M : ℝ) * ∑' τ, f τ + (M : ℝ) * ∑' τ, f τ by ring]
    exact add_le_add
      (hpart _ (· - i) i (fun a ha b hb hab ↦ by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
          dsimp only at hab; omega)
        fun j hj ↦ (le_abs_self _).trans (hcov (by exact_mod_cast (Finset.mem_filter.mp hj).2)))
      (hpart _ (i - ·) i (fun a ha b hb hab ↦ by
          have := Nat.lt_of_not_le (Finset.mem_filter.mp ha).2
          have := Nat.lt_of_not_le (Finset.mem_filter.mp hb).2; dsimp only at hab; omega)
        fun j hj ↦ (le_abs_self _).trans (by
          rw [integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm (X i ω) (X j ω))]
          exact hcov (by have := Nat.lt_of_not_le (Finset.mem_filter.mp hj).2; omega)))
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  change eLpNorm ((N : ℝ)⁻¹ • S) 2 μ ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr hNp.le),
    ENNReal.tsum_toReal_eq fun τ ↦
      ((le_tsum (fun k ↦ lMixingCoeff μ 𝒢 X 2 k) τ).trans_lt hΓ.lt_top).ne,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hSm.aestronglyMeasurable, ENNReal.toReal_ofNat,
    show ∫⁻ ω, ‖S ω‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ ω, S ω ^ 2 ∂μ) by
      rw [ofReal_integral_eq_lintegral_ofReal hSm.integrable_sq (Eventually.of_forall fun _ ↦
        sq_nonneg _)]
      exact lintegral_congr fun ω ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        simp [Real.norm_eq_abs],
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
    ← Real.sqrt_eq_rpow]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hsq)) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hNp.le), Real.sqrt_mul hNp.le]; congr 1
  field_simp [(Real.sqrt_pos.mpr hNp).ne']; rw [Real.sq_sqrt hNp.le]

/-- $L^2$ partial-sum bound for any zero-mean $L$-mixing process: `‖N⁻¹ ∑ X_n‖_{L^2} ≤ C / √N`. -/
theorem eLpNorm_avg_two_le_of_isLMixing {X : ℤ → Ω → ℝ}
    (hX : IsLMixing μ ℱ 𝒢 X) (hzero : ∀ k, ∫ ω, X k ω ∂μ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      eLpNorm (fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, X n ω) 2 μ ≤
        ENNReal.ofReal (C / Real.sqrt N) :=
  let ⟨M, hM⟩ := hX.2.2.1 2 (by norm_num)
  ⟨Real.sqrt (2 * (M : ℝ) * (∑' τ : ℕ, lMixingCoeff μ 𝒢 X 2 τ).toReal),
    Real.sqrt_nonneg _, fun _ hN ↦ eLpNorm_avg_two_le_of_isLMixing_of_bound hX hzero hM hN⟩

end L2PartialSums

/-! ### Section 5: Uniform empirical supremum $O_M(c_N)$ theorem via dyadic chaining -/

section DyadicChaining
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exists_dyadic_nets_euclidean {p : ℕ} {D : Set (EuclideanSpace ℝ (Fin p))}
    (hD : IsCompact D) {θ₀ : EuclideanSpace ℝ (Fin p)} (hθ₀ : θ₀ ∈ D) :
    ∃ (B : ℝ) (T : ℕ → Finset (EuclideanSpace ℝ (Fin p))),
      0 ≤ B ∧ T 0 = {θ₀} ∧ (∀ k, (T k : Set (EuclideanSpace ℝ (Fin p))) ⊆ D) ∧
      (∀ k, (T k).Nonempty) ∧ (∀ k, (T k).card ≤ (2 ^ p) ^ k) ∧
      (∀ k, ∀ θ ∈ D, ∃ t ∈ T k, dist θ t ≤ B * (1 / 2 : ℝ) ^ k) := by
  classical
  obtain ⟨R, hR⟩ := hD.isBounded.subset_closedBall θ₀
  let R₀ : ℝ := max R 1 + 1; have hR₀ : 0 < R₀ := by positivity
  have hDb : ∀ θ ∈ D, dist θ θ₀ < R₀ := fun θ hθ ↦ (hR hθ).trans_lt (by linarith [le_max_left R 1])
  let δ : ℕ → ℝ := fun k ↦ 2 * R₀ / (2 : ℝ) ^ k
  let cell : (k : ℕ) → (Fin p → Fin (2 ^ k)) → Set (EuclideanSpace ℝ (Fin p)) := fun k g ↦
    {x | ∀ i, θ₀ i - R₀ + (g i : ℝ) * δ k ≤ x i ∧ x i ≤ θ₀ i - R₀ + ((g i : ℕ) + 1 : ℝ) * δ k}
  let rep : (k : ℕ) → (Fin p → Fin (2 ^ k)) → EuclideanSpace ℝ (Fin p) := fun k g ↦
    match k, g with
    | 0, _ => θ₀
    | k + 1, g => if h : (cell (k + 1) g ∩ D).Nonempty then h.choose else θ₀
  let T : ℕ → Finset (EuclideanSpace ℝ (Fin p)) := fun k ↦ Finset.univ.image (rep k)
  have hneF : ∀ k, (Finset.univ : Finset (Fin p → Fin (2 ^ k))).Nonempty := fun k ↦
    have : Nonempty (Fin p → Fin (2 ^ k)) := ⟨fun _ ↦ ⟨0, by positivity⟩⟩; Finset.univ_nonempty
  refine ⟨2 * Real.sqrt p * R₀ + R₀, T, by positivity, Finset.image_const (hneF 0) θ₀, ?_,
    fun k ↦ (hneF k).image (rep k), fun k ↦ Finset.card_image_le.trans_eq (by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ← pow_mul, mul_comm, pow_mul]), ?_⟩
  · rintro k x hx; rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
    rcases k with _ | k
    · exact hθ₀
    · dsimp only [rep]; split_ifs with hg; exacts [hg.choose_spec.2, hθ₀]
  · intro k θ hθ; rcases k with _ | k
    · have hsqrt : 0 ≤ 2 * Real.sqrt p * R₀ := by positivity
      exact ⟨θ₀, Finset.mem_image.mpr ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _, rfl⟩,
        by simp only [pow_zero, mul_one]; linarith [hDb θ hθ, hsqrt]⟩
    · have ⟨h2k, hstep⟩ : (0 : ℝ) < (2 : ℝ) ^ (k + 1) ∧ 0 < δ (k + 1) :=
        ⟨by positivity, by positivity⟩
      have hco : ∀ i : Fin p, |θ i - θ₀ i| < R₀ := fun i ↦ by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          (PiLp.norm_apply_le (θ - θ₀) i).trans_lt (show ‖θ - θ₀‖ < R₀ from hDb θ hθ)
      let qf : Fin p → ℝ := fun i ↦ (θ i - (θ₀ i - R₀)) / δ (k + 1)
      have hqnn : ∀ i, 0 ≤ qf i := fun i ↦ div_nonneg (by linarith [(abs_lt.mp (hco i)).1]) hstep.le
      let g : Fin p → Fin (2 ^ (k + 1)) := fun i ↦ ⟨Nat.floor (qf i),
        (Nat.floor_lt (hqnn i)).mpr <| by
          have hlt : qf i < (2 : ℝ) ^ (k + 1) := (div_lt_iff₀ hstep).mpr <|
            (show θ i - (θ₀ i - R₀) < 2 * R₀ by linarith [(abs_lt.mp (hco i)).2]).trans_eq
              (by dsimp only [δ]; field_simp [h2k.ne'])
          exact_mod_cast hlt⟩
      have hθc : θ ∈ cell (k + 1) g := fun i ↦
        ⟨by linarith [(le_div_iff₀ hstep).mp (Nat.floor_le (hqnn i))],
         by linarith [(div_le_iff₀ hstep).mp (Nat.lt_floor_add_one (qf i)).le]⟩
      have hne : (cell (k + 1) g ∩ D).Nonempty := ⟨θ, hθc, hθ⟩
      have hrc : rep (k + 1) g ∈ cell (k + 1) g := by
        simp only [rep, hne, ↓reduceDIte]; exact hne.choose_spec.1
      refine ⟨rep (k + 1) g, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have hd := Real.sqrt_le_sqrt (show dist θ (rep (k + 1) g) ^ 2 ≤ (p : ℝ) * δ (k + 1) ^ 2 by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine (Finset.sum_le_sum (g := fun _ : Fin p ↦ δ (k + 1) ^ 2) fun i _ ↦ ?_).trans_eq
          (by simp)
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [(hθc i).1, (hrc i).2],
          by linarith [(hθc i).2, (hrc i).1]⟩) 2)
      rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_sq hstep.le] at hd
      refine hd.trans (by
        rw [one_div, inv_pow, ← div_eq_mul_inv, show Real.sqrt p * δ (k + 1) =
          (2 * Real.sqrt p * R₀) / (2 : ℝ) ^ (k + 1) by dsimp only [δ]; ring]
        exact div_le_div_of_nonneg_right (by linarith) h2k.le)

private lemma aestronglyMeasurable_finset_sup' {ι : Type*} {μ : Measure Ω} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) μ := by
  rw [show (fun ω ↦ s.sup' hs fun i ↦ f i ω) = s.sup' hs f by ext; simp [Finset.sup'_apply]]
  exact Finset.sup'_induction hs f (p := fun g : Ω → ℝ ↦ AEStronglyMeasurable g μ)
    (fun _ ha _ hb ↦ ha.sup hb) hf

private lemma eLpNorm_finset_sup'_le {ι : Type*} {μ : Measure Ω} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} {q : ℝ≥0} (hq : 1 ≤ q)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) {B : ℝ≥0∞}
    (hB : ∀ i ∈ s, eLpNorm (f i) q μ ≤ B) :
    eLpNorm (fun ω ↦ s.sup' hs fun i ↦ |f i ω|) q μ ≤ (s.card : ℝ≥0∞) ^ (1 / (q : ℝ)) * B := by
  have hq0 : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hq)
  have hq_ne : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq0.ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.coe_ne_top
    (aestronglyMeasurable_finset_sup' hs fun i hi ↦ by
      simpa only [Real.norm_eq_abs] using (hf i hi).norm), ENNReal.coe_toReal]
  refine (ENNReal.rpow_le_rpow (calc
      ∫⁻ ω, ‖s.sup' hs (fun i ↦ |f i ω|)‖ₑ ^ (q : ℝ) ∂μ
          ≤ ∫⁻ ω, ∑ i ∈ s, ‖f i ω‖ₑ ^ (q : ℝ) ∂μ := lintegral_mono fun ω ↦ by
            obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ |f i ω|)
            rw [hmax, show ‖|f i ω|‖ₑ = ‖f i ω‖ₑ by simp [eNorm_eq_nnNorm]]
            exact Finset.single_le_sum (f := fun j ↦ ‖f j ω‖ₑ ^ (q : ℝ)) (fun _ _ ↦ bot_le) hi
      _ = ∑ i ∈ s, ∫⁻ ω, ‖f i ω‖ₑ ^ (q : ℝ) ∂μ :=
          lintegral_finsetSum' _ fun i hi ↦ (hf i hi).eNorm.pow_const (q : ℝ)
      _ ≤ ∑ _i ∈ s, B ^ (q : ℝ) := Finset.sum_le_sum fun i hi ↦ by
          have h1 := hB i hi
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.coe_ne_top (hf i hi),
            ENNReal.coe_toReal] at h1
          have hpow := ENNReal.rpow_le_rpow h1 hq0.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hpow
      _ = (s.card : ℝ≥0∞) * B ^ (q : ℝ) := by simp) (by positivity)).trans_eq (by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one])

private lemma iSup_eq_iSup_dyadic_nets {Θ : Type*} [PseudoMetricSpace Θ] {D : Set Θ}
    (hD : IsCompact D) {θ₀ : Θ} {B : ℝ} (hB0 : 0 ≤ B) {T : ℕ → Finset Θ}
    (hT0 : T 0 = {θ₀}) (hTD : ∀ k, (T k : Set Θ) ⊆ D) (hTne : ∀ k, (T k).Nonempty)
    (hTcov : ∀ k, ∀ θ ∈ D, ∃ t ∈ T k, dist θ t ≤ B * (1 / 2 : ℝ) ^ k)
    {f : Θ → ℝ} (hf : ContinuousOn f D) :
    BddAbove (Set.range fun k ↦ (T k).sup' (hTne k) (fun t ↦ |f t|)) ∧
      (⨆ θ ∈ D, |f θ|) = ⨆ k : ℕ, (T k).sup' (hTne k) (fun t ↦ |f t|) := by
  classical
  have : Nonempty Θ := ⟨θ₀⟩
  obtain ⟨U, hU⟩ := (hD.image_of_continuousOn (continuous_abs.comp_continuousOn hf)).bddAbove
  have hbn : BddAbove (Set.range fun k ↦ (T k).sup' (hTne k) (fun t ↦ |f t|)) :=
    ⟨U, by rintro _ ⟨k, rfl⟩; exact Finset.sup'_le (hTne k) _ fun t ht ↦ hU ⟨t, hTD k ht, rfl⟩⟩
  have hbD : BddAbove (Set.range fun θ ↦ ⨆ (_ : θ ∈ D), |f θ|) :=
    ⟨max U 0, by rintro _ ⟨θ, rfl⟩; by_cases hθ : θ ∈ D
                 · simp only [ciSup_unique, hθ, le_max_iff]; exact Or.inl (hU ⟨θ, hθ, rfl⟩)
                 · simp [hθ]⟩
  refine ⟨hbn, le_antisymm (ciSup_le fun θ ↦ ?_) (ciSup_le fun k ↦ Finset.sup'_le (hTne k) _
    fun t ht ↦ (show |f t| = ⨆ (_ : t ∈ D), |f t| by simp [hTD k ht]) ▸ le_ciSup hbD t)⟩
  by_cases hθ : θ ∈ D
  · simp only [ciSup_unique, hθ]
    have hseq : Tendsto (fun k ↦ (hTcov k θ hθ).choose) atTop (𝓝 θ) := Metric.tendsto_atTop.mpr
      fun ε hε ↦ by
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (show Tendsto (fun k : ℕ ↦ B * (1 / 2 : ℝ) ^ k)
          atTop (𝓝 0) by simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul B)) ε hε
        refine ⟨K, fun k hk ↦ (dist_comm _ θ ▸ (hTcov k θ hθ).choose_spec.2).trans_lt ?_⟩
        have hlt := hK k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact le_of_tendsto (((continuous_abs.comp_continuousOn hf).continuousWithinAt hθ).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
        (Eventually.of_forall fun k ↦ hTD k (hTcov k θ hθ).choose_spec.1)))
      (Eventually.of_forall fun k ↦
        (Finset.le_sup' (f := fun t ↦ |f t|) (hTcov k θ hθ).choose_spec.1).trans (le_ciSup hbn k))
  · rw [show (⨆ (_ : θ ∈ D), |f θ|) = 0 by simp [hθ]]
    exact (abs_nonneg (f θ₀)).trans ((Finset.le_sup' (f := fun t ↦ |f t|)
      (by simp [hT0] : θ₀ ∈ T 0)).trans (le_ciSup hbn 0))

private lemma aestronglyMeasurable_iSup_nat {μ : Measure Ω} {g : ℕ → Ω → ℝ}
    (hg : ∀ k, AEStronglyMeasurable (g k) μ) (hbdd : ∀ ω, BddAbove (Set.range fun k ↦ g k ω)) :
    AEStronglyMeasurable (fun ω ↦ ⨆ k : ℕ, g k ω) μ := by
  have hne : ∀ K, (Finset.range (K + 1)).Nonempty := fun K ↦
    Finset.nonempty_range_iff.mpr (by omega)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun K ↦ aestronglyMeasurable_finset_sup' (hne K) fun k _ ↦ hg k)
    (Eventually.of_forall fun ω ↦ ?_)
  have hle : ∀ K, (Finset.range (K + 1)).sup' (hne K) (fun k ↦ g k ω) ≤ ⨆ k, g k ω := fun K ↦
    Finset.sup'_le _ _ fun k _ ↦ le_ciSup (hbdd ω) k
  rw [← show (⨆ K, (Finset.range (K + 1)).sup' (hne K) (fun k ↦ g k ω)) = ⨆ k, g k ω from
    le_antisymm (ciSup_le hle) (ciSup_le fun k ↦ (Finset.le_sup' (f := fun j ↦ g j ω)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
        (le_ciSup ⟨_, Set.forall_mem_range.mpr hle⟩ k))]
  exact tendsto_atTop_ciSup (fun _ _ _ ↦ Finset.sup'_le _ _ fun k hk ↦ Finset.le_sup'
    (f := fun j ↦ g j ω) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)))
    ⟨_, Set.forall_mem_range.mpr hle⟩

/-- Exact $O_M(c_N)$ uniform empirical supremum bound via dyadic chaining on a compact subset
`D ⊆ EuclideanSpace ℝ (Fin p)` with zero loss of convergence rate. -/
theorem isOMBounded_sup_of_dyadic_chaining {p : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Set (EuclideanSpace ℝ (Fin p))} (hD : IsCompact D)
    {θ₀ : EuclideanSpace ℝ (Fin p)} (hθ₀ : θ₀ ∈ D)
    {S : ℕ → EuclideanSpace ℝ (Fin p) → Ω → ℝ} {c : ℕ → ℝ}
    (hcont : ∀ N : ℕ, 1 ≤ N → ∀ ω, ContinuousOn (fun θ ↦ S N θ ω) D)
    (hpt : IsOMBounded μ (fun N ↦ S N θ₀) c)
    (hdiff : ∀ q : ℝ≥0, 1 ≤ q → ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N → ∀ θ₁ ∈ D, ∀ θ₂ ∈ D,
      eLpNorm (fun ω ↦ S N θ₁ ω - S N θ₂ ω) q μ ≤
        C * ENNReal.ofReal |c N| * ENNReal.ofReal (dist θ₁ θ₂)) :
    IsOMBounded μ (fun N ω ↦ ⨆ θ ∈ D, |S N θ ω|) c := by
  classical
  obtain ⟨B, T, hB0, hT0, hTD, hTne, hTcard, hTcov⟩ := exists_dyadic_nets_euclidean hD hθ₀
  let proj : ∀ k, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun k u ↦
    if hu : u ∈ T (k + 1) then (hTcov k u (hTD (k + 1) hu)).choose else θ₀
  have hp : ∀ k u, u ∈ T (k + 1) → proj k u ∈ T k ∧ dist u (proj k u) ≤ B * (1 / 2 : ℝ) ^ k :=
    fun k u hu ↦ by
      simp only [proj, hu, ↓reduceDIte]; exact (hTcov k u (hTD (k + 1) hu)).choose_spec
  have hchain : ∀ N ω (K : ℕ), ∀ t ∈ T K, |S N t ω| ≤ |S N θ₀ ω| + ∑ k ∈ Finset.range K,
      (T (k + 1)).sup' (hTne (k + 1)) (fun u ↦ |S N u ω - S N (proj k u) ω|) := fun N ω K ↦ by
    induction K with
    | zero => intro t ht; rw [hT0, Finset.mem_singleton] at ht; simp [ht]
    | succ K ih =>
      intro t ht; rw [Finset.sum_range_succ]
      have htri : |S N t ω| ≤ |S N t ω - S N (proj K t) ω| + |S N (proj K t) ω| := by
        simpa only [sub_zero] using abs_sub_le (S N t ω) (S N (proj K t) ω) 0
      linarith [ih (proj K t) (hp K t ht).1,
        Finset.le_sup' (f := fun u ↦ |S N u ω - S N (proj K u) ω|) ht]
  intro q hq
  let s : ℝ≥0 := max q ((p + 1 : ℕ) : ℝ≥0)
  have ⟨hqs, hs1⟩ : q ≤ s ∧ 1 ≤ s := ⟨le_max_left _ _, hq.trans (le_max_left _ _)⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hs1)
  have hs_gt_p : (p : ℝ) < (s : ℝ) :=
    lt_of_lt_of_le (lt_add_one (p : ℝ)) (by exact_mod_cast le_max_right q ((p + 1 : ℕ) : ℝ≥0))
  obtain ⟨C₀, hC₀⟩ := hpt s hs1; obtain ⟨Cd, hCd⟩ := hdiff s hs1
  let α : ℝ := ((2 : ℝ) ^ p) ^ (1 / (s : ℝ)); let η : ℝ := α / 2
  have ⟨hα0, hη0⟩ : 0 ≤ α ∧ 0 ≤ η := ⟨by positivity, by positivity⟩
  have hη1 : η < 1 := by
    rw [div_lt_one (by norm_num), show α = (2 : ℝ) ^ ((p : ℝ) * (1 / (s : ℝ))) by
      simp only [α, ← Real.rpow_natCast (2 : ℝ) p, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]]
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by rw [mul_one_div, div_lt_one hs_pos]; exact hs_gt_p)).trans_eq (Real.rpow_one 2)
  let Kconst : ℝ≥0 := (α * B / (1 - η)).toNNReal * Cd
  refine ⟨C₀ + Kconst, fun N hN ↦ ?_⟩
  let A : ℕ → Ω → ℝ := fun k ω ↦ (T k).sup' (hTne k) (fun t ↦ |S N t ω|)
  have hnet : ∀ ω, BddAbove (Set.range fun k ↦ A k ω) ∧ (⨆ θ ∈ D, |S N θ ω|) = ⨆ k, A k ω :=
    fun ω ↦ iSup_eq_iSup_dyadic_nets hD hB0 hT0 hTD hTne hTcov (hcont N hN ω)
  have hSm : ∀ θ ∈ D, AEStronglyMeasurable (S N θ) μ := fun θ hθ ↦ by
    rw [show S N θ = fun ω ↦ (S N θ ω - S N θ₀ ω) + S N θ₀ ω by ext ω; ring]
    exact (aestronglyMeasurable_of_eLpNorm_ne_top
      ((hCd N hN θ hθ θ₀ hθ₀).trans_lt (by finiteness)).ne).add
      (aestronglyMeasurable_of_eLpNorm_ne_top ((hC₀ N hN).trans_lt (by finiteness)).ne)
  have hsupm : AEStronglyMeasurable (fun ω ↦ ⨆ θ ∈ D, |S N θ ω|) μ := by
    rw [show (fun ω ↦ ⨆ θ ∈ D, |S N θ ω|) = fun ω ↦ ⨆ k, A k ω from funext fun ω ↦ (hnet ω).2]
    exact aestronglyMeasurable_iSup_nat (fun k ↦ aestronglyMeasurable_finset_sup' (hTne k)
      fun t ht ↦ (hSm t (hTD k ht)).norm) (fun ω ↦ (hnet ω).1)
  let M : ℕ → Ω → ℝ := fun k ω ↦
    (T (k + 1)).sup' (hTne (k + 1)) (fun u ↦ |S N u ω - S N (proj k u) ω|)
  have hM_tsum : ∑' k : ℕ, eLpNorm (M k) s μ ≤ Kconst * ENNReal.ofReal |c N| := by
    refine (tsum_le_tsum (g := fun k ↦ ENNReal.ofReal (α * B) * Cd * ENNReal.ofReal |c N| *
        ENNReal.ofReal (η ^ k)) fun k ↦ ?_).trans_eq ?_
    · have h1 := eLpNorm_finset_sup'_le (μ := μ) (hTne (k + 1)) hs1
        (f := fun u ω ↦ S N u ω - S N (proj k u) ω)
        (fun u hu ↦ (hSm u (hTD (k + 1) hu)).sub (hSm _ (hTD k (hp k u hu).1)))
        (B := Cd * ENNReal.ofReal |c N| * ENNReal.ofReal (B * (1 / 2 : ℝ) ^ k))
        (fun u hu ↦ (hCd N hN u (hTD (k + 1) hu) (proj k u) (hTD k (hp k u hu).1)).trans
          (by gcongr; exact (hp k u hu).2))
      have hc : ((T (k + 1)).card : ℝ≥0∞) ^ (1 / (s : ℝ)) ≤
          ENNReal.ofReal α * ENNReal.ofReal (α ^ k) := by
        have hcard : ((T (k + 1)).card : ℝ≥0∞) ≤ ENNReal.ofReal (((2 : ℝ) ^ p) ^ (k + 1)) := by
          simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal
            (show ((T (k + 1)).card : ℝ) ≤ ((2 : ℝ) ^ p) ^ (k + 1) by exact_mod_cast hTcard (k + 1))
        refine (ENNReal.rpow_le_rpow hcard (by positivity)).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul hα0,
          pow_succ', Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast ((2 : ℝ) ^ p) k, ← Real.rpow_mul (by positivity), mul_comm (k : ℝ),
          Real.rpow_mul (by positivity), Real.rpow_natCast]
      refine h1.trans ((mul_le_mul_left hc _).trans_eq ?_)
      have hηk : ENNReal.ofReal (η ^ k) =
          ENNReal.ofReal (α ^ k) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]; congr 1
        simp [η, div_eq_mul_inv]
      change ENNReal.ofReal α * ENNReal.ofReal (α ^ k) *
          (↑Cd * ENNReal.ofReal |c N| * ENNReal.ofReal (B * (1 / 2 : ℝ) ^ k)) =
        ENNReal.ofReal (α * B) * ↑Cd * ENNReal.ofReal |c N| * ENNReal.ofReal (η ^ k)
      rw [ENNReal.ofReal_mul hB0, ENNReal.ofReal_mul hα0, hηk]; ring
    · rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hη0 k)
        (summable_geometric_of_lt_one hη0 hη1), tsum_geometric_of_lt_one hη0 hη1]
      have h1mη : 0 < 1 - η := sub_pos.mpr hη1
      rw [ENNReal.coe_mul, ← show ENNReal.ofReal (α * B) * ENNReal.ofReal (1 - η)⁻¹ =
        ((α * B / (1 - η)).toNNReal : ℝ≥0∞) by
          rw [← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv]; rfl]; ring
  have hM_ne : ∑' k : ℕ, eLpNorm (M k) s μ ≠ ⊤ := (hM_tsum.trans_lt (by finiteness)).ne
  have hs_le : (1 : ℝ≥0∞) ≤ (s : ℝ≥0∞) := by exact_mod_cast hs1
  have hae : ∀ᵐ ω ∂μ, ‖⨆ θ ∈ D, |S N θ ω|‖ ≤ |S N θ₀ ω| + ∑' k : ℕ, M k ω := by
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top hs_le hM_ne] with ω hω
    have hsn : 0 ≤ ⨆ θ ∈ D, |S N θ ω| := by
      rw [(hnet ω).2]; exact (abs_nonneg _).trans ((Finset.le_sup' (f := fun t ↦ |S N t ω|)
        (by simp [hT0] : θ₀ ∈ T 0)).trans (le_ciSup (hnet ω).1 0))
    rw [Real.norm_of_nonneg hsn, (hnet ω).2]
    refine ciSup_le fun K ↦ Finset.sup'_le (hTne K) _ fun t ht ↦ (hchain N ω K t ht).trans ?_
    gcongr; exact hω.of_norm.sum_le_tsum (Finset.range K) fun k _ ↦ (abs_nonneg _).trans
      (Finset.le_sup' (f := fun u ↦ |S N u ω - S N (proj k u) ω|) (hTne (k + 1)).choose_spec)
  have hqs_le : eLpNorm (fun ω ↦ ⨆ θ ∈ D, |S N θ ω|) q μ ≤
      eLpNorm (fun ω ↦ ⨆ θ ∈ D, |S N θ ω|) s μ := by
    simpa only [measure_univ, ENNReal.one_rpow, mul_one] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by exact_mod_cast hqs) hsupm
  refine hqs_le.trans
    ((eLpNorm_mono_ae_real hsupm hae).trans ((eLpNorm_add_le hs_le).trans ?_))
  rw [ENNReal.coe_add, add_mul]
  refine add_le_add ?_ ((eLpNorm_tsum_le hs1 hM_ne).trans hM_tsum)
  rw [show (fun ω ↦ |S N θ₀ ω|) = fun ω ↦ ‖S N θ₀ ω‖ from rfl, eLpNorm_norm (S N θ₀) (hSm θ₀ hθ₀)]
  exact hC₀ N hN

end DyadicChaining

/-! ### Section 6: Counterexample without sample-path regularity & Taylor linearization -/

section CounterexampleAndLinearization

/-- The diagonal indicator process `u θ n ω = 1_{ω = θ}` on `ℝ`. -/
noncomputable def diagIndicatorProcess (θ : ℝ) (_ : ℤ) (ω : ℝ) : ℝ := if ω = θ then 1 else 0

lemma diagIndicatorProcess_def :
    diagIndicatorProcess = fun (θ : ℝ) (_ : ℤ) (ω : ℝ) ↦ if ω = θ then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma diagIndicatorProcess_apply (θ : ℝ) (n : ℤ) (ω : ℝ) :
    diagIndicatorProcess θ n ω = if ω = θ then 1 else 0 := rfl

/-- On `[0, 1]` with restricted Lebesgue measure, the empirical average supremum of
`diagIndicatorProcess` equals `1` on `[0, 1]` and fails to be $O_M(N^{-1/2})$. -/
theorem not_isOMBounded_diagIndicator_avgSup :
    ¬ IsOMBounded (volume.restrict (Icc (0 : ℝ) 1))
        (fun N ω ↦ ⨆ θ ∈ Icc (0 : ℝ) 1,
          |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, diagIndicatorProcess θ n ω|)
        (fun N ↦ (Real.sqrt N)⁻¹) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  intro hOM; obtain ⟨C, hC⟩ := hOM 1 le_rfl; obtain ⟨N, hN⟩ := exists_nat_gt (((C : ℝ) + 1) ^ 2)
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hN; nlinarith [sq_nonneg ((C : ℝ) + 1)]
  have hae : (fun ω ↦ ⨆ θ ∈ Icc (0 : ℝ) 1,
      |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, diagIndicatorProcess θ n ω|) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    simp_rw [show ∀ θ, |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, diagIndicatorProcess θ n ω| =
        if ω = θ then 1 else 0 from fun θ ↦ by
          by_cases h : ω = θ <;> simp [h, inv_mul_cancel₀ hNp.ne']]
    have hle1 : ∀ θ, (⨆ (_ : θ ∈ Icc (0 : ℝ) 1), if ω = θ then (1 : ℝ) else 0) ≤ 1 := fun θ ↦ by
      by_cases hθ : θ ∈ Icc (0 : ℝ) 1 <;> [simp only [ciSup_unique, hθ]; simp [hθ]]
      split_ifs <;> norm_num
    exact le_antisymm (ciSup_le hle1) <| (show (1 : ℝ) = ⨆ (_ : ω ∈ Icc (0 : ℝ) 1),
      if ω = ω then (1 : ℝ) else 0 by simp [hω]).trans_le
        (le_ciSup ⟨1, Set.forall_mem_range.mpr hle1⟩ ω)
  have hle := hC N hN1
  rw [eLpNorm_congr_ae hae, eLpNorm_const (1 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero μ)]
    at hle
  simp only [eNorm_one, one_mul, measure_univ, ENNReal.one_rpow, ENNReal.coe_one,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at hle
  have hsqrt : (C : ℝ) + 1 < Real.sqrt N := by
    nlinarith [Real.sqrt_nonneg N, Real.sq_sqrt (Nat.cast_nonneg N), sq_nonneg ((C : ℝ) + 1)]
  refine not_le_of_gt (show (C : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt N)⁻¹ < 1 by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (by rw [← div_eq_mul_inv, div_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1))]
          linarith)) hle

/-- Counterexample without sample-path regularity: `diagIndicatorProcess` is zero-mean and
uniformly $L$-mixing together with its difference quotients on `[0, 1]`, yet its empirical supremum
is not $O_M(N^{-1/2})$. -/
theorem exists_counterexample_sup_without_regularity :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let ℱ : ℤ → MeasurableSpace ℝ := fun _ ↦ inferInstance
    let 𝒢 : ℤ → MeasurableSpace ℝ := fun _ ↦ ⊥
    IsProbabilityMeasure μ ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, ∫ ω, diagIndicatorProcess θ n ω ∂μ = 0) ∧
      IsUniformlyLMixingOn μ ℱ 𝒢 diagIndicatorProcess (Icc (0 : ℝ) 1) ∧
      IsUniformlyLMixingOn μ ℱ 𝒢
        (fun p : ℝ × ℝ ↦ diffQuotProcess diagIndicatorProcess p.1 p.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ¬ IsOMBounded μ (fun N ω ↦ ⨆ θ ∈ Icc (0 : ℝ) 1,
          |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, diagIndicatorProcess θ n ω|)
        (fun N ↦ (Real.sqrt N)⁻¹) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let ℱ : ℤ → MeasurableSpace ℝ := fun _ ↦ inferInstance
  let 𝒢 : ℤ → MeasurableSpace ℝ := fun _ ↦ ⊥
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hpf : IsPastFuturePair μ ℱ 𝒢 :=
    ⟨fun _ ↦ le_rfl, fun _ ↦ bot_le, monotone_const, antitone_const, fun _ ↦ indep_bot_right _⟩
  have hae : ∀ θ n, diagIndicatorProcess θ n =ᵐ[μ] 0 := fun θ n ↦
    ae_iff.mpr (measure_mono_null (t := {θ}) (fun ω hω ↦ by
      by_contra hne; exact hω (by simp [Set.mem_singleton_iff.not.mp hne])) (by simp [μ]))
  have hsm : ∀ θ n, StronglyMeasurable[ℱ n] (diagIndicatorProcess θ n) := fun θ n ↦ by
    rw [show diagIndicatorProcess θ n = Set.indicator {θ} (fun _ ↦ (1 : ℝ)) by
      ext ω; simp [Set.indicator]]
    exact stronglyMeasurable_const.indicator (measurableSet_singleton θ)
  have hmix : ∀ {α : Type} (Y : α → ℤ → ℝ → ℝ) (S : Set α),
      (∀ a ∈ S, ∀ n, StronglyMeasurable[ℱ n] (Y a n)) → (∀ a ∈ S, ∀ n, Y a n =ᵐ[μ] 0) →
      IsUniformlyLMixingOn μ ℱ 𝒢 Y S := fun Y S hS hZ ↦
    ⟨hpf, hS, fun _ _ ↦ ⟨0, fun a ha n ↦ by
        rw [eLpNorm_congr_ae (hZ a ha n), eLpNorm_zero]; exact bot_le⟩, fun q _ ↦ by
      have h0 : ∀ τ : ℕ, (⨆ a ∈ S, lMixingCoeff μ 𝒢 (Y a) q τ) = 0 := fun τ ↦ by
        simp only [ENNReal.iSup_eq_zero, lMixingCoeff_def]; intro a ha n
        have hce : μ[Y a n | 𝒢 (n - τ)] =ᵐ[μ] 0 :=
          (condExp_congr_ae (hZ a ha n)).trans (by rw [condExp_zero])
        have hsub : (fun ω ↦ Y a n ω - (μ[Y a n | 𝒢 (n - τ)]) ω) =ᵐ[μ] 0 := by
          filter_upwards [hZ a ha n, hce] with ω h1 h2; simp [h1, h2]
        rw [eLpNorm_congr_ae hsub, eLpNorm_zero]
      simp [h0]⟩
  refine ⟨hprob, fun θ _ n ↦ (integral_congr_ae (hae θ n)).trans (integral_zero _ _),
    hmix diagIndicatorProcess _ (fun θ _ n ↦ hsm θ n) (fun θ _ n ↦ hae θ n),
    hmix (α := ℝ × ℝ) (fun p ↦ diffQuotProcess diagIndicatorProcess p.1 p.2) _
      (fun p _ n ↦ by
        rw [show diffQuotProcess diagIndicatorProcess p.1 p.2 n = fun ω ↦
          (diagIndicatorProcess p.1 n ω - diagIndicatorProcess p.2 n ω) * (dist p.1 p.2)⁻¹ by
            ext; simp [diffQuotProcess_apply, div_eq_mul_inv]]
        exact ((hsm p.1 n).sub (hsm p.2 n)).mul_const _)
      (fun p _ n ↦ by
        filter_upwards [hae p.1 n, hae p.2 n] with ω h1 h2
        simp only [Pi.zero_apply] at h1 h2
        simp only [diffQuotProcess_apply, Pi.zero_apply, h1, h2, sub_self, zero_div]),
    not_isOMBounded_diagIndicator_avgSup⟩

open scoped Matrix.Norms.Operator in
/-- Abstract $O_M(N^{-1})$ adaptive Taylor linearization lemma: if `θhat N - θ* = O_M(N^{-1/2})`,
`H N - H* = O_M(N^{-1/2})`, `H N *ᵥ (θhat N - θ*) + s N = O_M(N^{-1})`, and `IsUnit H*.det`, then
`(θhat N - θ*) + H*⁻¹ *ᵥ s N = O_M(N^{-1})`. -/
theorem isOMBounded_taylor_linearization {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {θhat s : ℕ → Ω → Fin p → ℝ} {θstar : Fin p → ℝ}
    {H : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} {Hstar : Matrix (Fin p) (Fin p) ℝ}
    (hdet : IsUnit Hstar.det)
    (hθ : IsOMBounded μ (fun N ω ↦ θhat N ω - θstar) (fun N ↦ (Real.sqrt N)⁻¹))
    (hH : IsOMBounded μ (fun N ω ↦ H N ω - Hstar) (fun N ↦ (Real.sqrt N)⁻¹))
    (hres : IsOMBounded μ (fun N ω ↦ (H N ω).mulVec (θhat N ω - θstar) + s N ω)
      (fun N ↦ (N : ℝ)⁻¹)) :
    IsOMBounded μ (fun N ω ↦ (θhat N ω - θstar) + Hstar⁻¹.mulVec (s N ω))
      (fun N ↦ (N : ℝ)⁻¹) := by
  have hcmv : Continuous (Function.uncurry fun (A : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) ↦
      A.mulVec v) := continuous_pi_iff.mpr fun i ↦ by
    change Continuous fun x : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦ ∑ j : Fin p, x.1 i j * x.2 j
    fun_prop
  have hlin : IsOMBounded μ (fun N ω ↦ Hstar.mulVec (θhat N ω - θstar) + s N ω)
      (fun N ↦ (N : ℝ)⁻¹) := by
    have hsub := hres.sub <| (hH.bilin Matrix.mulVec 1 hcmv
      (fun A v ↦ by simpa using Matrix.linfty_opNorm_mulVec A v) hθ).of_le zero_le_one fun N _ ↦ by
        rw [one_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    rwa [show (fun N ω ↦ (H N ω).mulVec (θhat N ω - θstar) + s N ω -
        (H N ω - Hstar).mulVec (θhat N ω - θstar)) =
        fun N ω ↦ Hstar.mulVec (θhat N ω - θstar) + s N ω by
      ext N ω i; simp only [Pi.sub_apply, Pi.add_apply, Matrix.sub_mulVec]; ring] at hsub
  rw [show (fun N ω ↦ (θhat N ω - θstar) + Hstar⁻¹.mulVec (s N ω)) =
      fun N ω ↦ Hstar⁻¹.mulVec (Hstar.mulVec (θhat N ω - θstar) + s N ω) by
    ext N ω i; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Hstar hdet,
      Matrix.one_mulVec]]
  refine (hlin.norm.smul ‖Hstar⁻¹‖).of_ae_norm_le (fun N hN ↦ ?_) (fun N _ ↦
    Eventually.of_forall fun ω ↦ (Matrix.linfty_opNorm_mulVec Hstar⁻¹ _).trans_eq (by
      rw [Real.norm_eq_abs, smul_eq_mul,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]))
  obtain ⟨C, hC⟩ := hlin 1 le_rfl
  exact (hcmv.comp (continuous_const.prodMk continuous_id) :
    Continuous fun v : Fin p → ℝ ↦ Hstar⁻¹.mulVec v).comp_aestronglyMeasurable
    (aestronglyMeasurable_of_eLpNorm_ne_top ((hC N hN).trans_lt (by finiteness)).ne)

open scoped Matrix.Norms.Operator in
/-- Multiplication by a constant square matrix preserves `IsOMBounded` rates. -/
theorem isOMBounded_const_mulVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) {X : ℕ → Ω → Fin p → ℝ} {c : ℕ → ℝ}
    (hX : IsOMBounded μ X c) : IsOMBounded μ (fun N ω ↦ A.mulVec (X N ω)) c := by
  have hcmv : Continuous (fun v : Fin p → ℝ ↦ A.mulVec v) :=
    continuous_pi_iff.mpr fun i ↦ by
      change Continuous fun v : Fin p → ℝ ↦ ∑ j : Fin p, A i j * v j; fun_prop
  refine (hX.norm.smul ‖A‖).of_ae_norm_le (fun N hN ↦ ?_) (fun _ _ ↦
    Eventually.of_forall fun ω ↦ (Matrix.linfty_opNorm_mulVec A _).trans_eq (by
      rw [Real.norm_eq_abs, smul_eq_mul,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]))
  obtain ⟨C, hC⟩ := hX 1 le_rfl
  exact hcmv.comp_aestronglyMeasurable
    (aestronglyMeasurable_of_eLpNorm_ne_top ((hC N hN).trans_lt (by finiteness)).ne)

open scoped Matrix.Norms.Operator in
/-- Inverse-matrix $O_M$ perturbation bound: if `H N - H* = O_M(c)`, `IsUnit H*.det`, and
`H N` is a.e. invertible with uniformly bounded inverse operator norm `‖(H N)⁻¹‖ ≤ B`, then
`(H N)⁻¹ - H*⁻¹ = O_M(c)`. -/
theorem isOMBounded_inv_sub_of_perturbation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {H : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} {Hstar : Matrix (Fin p) (Fin p) ℝ}
    {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hHstar : IsUnit Hstar.det)
    (hH_det : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂μ, IsUnit (H N ω).det)
    (hH_inv_bdd : ∀ N : ℕ, 1 ≤ N → ∀ᵐ ω ∂μ, ‖(H N ω)⁻¹‖ ≤ B)
    (hH_meas : ∀ N : ℕ, 1 ≤ N → AEStronglyMeasurable (fun ω ↦ (H N ω)⁻¹ - Hstar⁻¹) μ)
    (hH_rate : IsOMBounded μ (fun N ω ↦ H N ω - Hstar) c) :
    IsOMBounded μ (fun N ω ↦ (H N ω)⁻¹ - Hstar⁻¹) c := by
  refine (hH_rate.norm.smul (B * ‖Hstar⁻¹‖)).of_ae_norm_le hH_meas fun N hN ↦ ?_
  filter_upwards [hH_det N hN, hH_inv_bdd N hN] with ω hdet hbdd
  have hmul : (H N ω)⁻¹ * (H N ω - Hstar) * Hstar⁻¹ = Hstar⁻¹ - (H N ω)⁻¹ := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHstar, Matrix.mul_one]
  rw [show (H N ω)⁻¹ - Hstar⁻¹ = -((H N ω)⁻¹ * (H N ω - Hstar) * Hstar⁻¹) by
    rw [hmul, neg_sub], norm_neg]
  have h1 : ‖(H N ω)⁻¹ * (H N ω - Hstar) * Hstar⁻¹‖ ≤
      ‖(H N ω)⁻¹‖ * ‖H N ω - Hstar‖ * ‖Hstar⁻¹‖ :=
    (Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
  have h2 : ‖(H N ω)⁻¹‖ * ‖H N ω - Hstar‖ * ‖Hstar⁻¹‖ ≤
      (B * ‖Hstar⁻¹‖) * ‖H N ω - Hstar‖ := by
    have := mul_le_mul_of_nonneg_right hbdd
      (mul_nonneg (norm_nonneg (H N ω - Hstar)) (norm_nonneg Hstar⁻¹))
    linarith
  exact h1.trans (h2.trans_eq (by
    rw [Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hB (norm_nonneg _))
      (norm_nonneg _))]))

end CounterexampleAndLinearization

/-! ### Section 7: Nontrivial i.i.d. Rademacher, AR(1), and negative witnesses -/

section Witnesses

local instance : IsProbabilityMeasure
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
  isProbabilityMeasure_fairCoinBool

/-- Infinite product of fair-coin Bernoulli measures on `ℤ → Bool`. -/
noncomputable def fairCoinProduct : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

lemma fairCoinProduct_def : fairCoinProduct = Measure.infinitePi fun _ : ℤ ↦
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := rfl

lemma isProbabilityMeasure_fairCoinProduct : IsProbabilityMeasure fairCoinProduct := by
  rw [fairCoinProduct_def]; infer_instance

/-- Concrete i.i.d. Rademacher innovation sequence `ε_n(ω) = ±1` on `ℤ → Bool`. -/
def rademacherSeq (n : ℤ) (ω : ℤ → Bool) : ℝ := if ω n then 1 else -1

lemma rademacherSeq_def :
    rademacherSeq = fun (n : ℤ) (ω : ℤ → Bool) ↦ if ω n then (1 : ℝ) else -1 := rfl

@[simp, grind =] lemma rademacherSeq_apply (n : ℤ) (ω : ℤ → Bool) :
    rademacherSeq n ω = if ω n then 1 else -1 := rfl

private lemma measurable_rademacherSeq (n : ℤ) : Measurable (rademacherSeq n) :=
  (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp (measurable_pi_apply n)

private lemma integral_rademacherSeq (n : ℤ) : ∫ ω, rademacherSeq n ω ∂fairCoinProduct = 0 := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have : ∀ b : Bool, IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
  change ∫ ω, f (ω n) ∂fairCoinProduct = 0
  rw [← integral_map (measurable_pi_apply n).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable, fairCoinProduct_def,
    Measure.infinitePi_map_eval,
    integral_add_measure (.of_finite) (.of_finite), integral_smul_measure, integral_smul_measure]
  simp [f]

/-- The i.i.d. Rademacher sequence is $L$-mixing on `fairCoinProduct`. -/
theorem isLMixing_rademacherSeq :
    IsLMixing fairCoinProduct (pastSigma rademacherSeq)
      (fun n ↦ futureSigma rademacherSeq (n + 1)) rademacherSeq := by
  have := isProbabilityMeasure_fairCoinProduct
  have hindep : iIndepFun rademacherSeq fairCoinProduct := by
    simpa only [rademacherSeq_def, fairCoinProduct_def] using iIndepFun_infinitePi
      (P := fun _ : ℤ ↦ ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false))
      (X := fun (_ : ℤ) (b : Bool) ↦ if b then (1 : ℝ) else -1) (fun _ ↦ measurable_of_finite _)
  exact isLMixing_of_indep_pastFuture
    (isPastFuturePair_pastSigma_futureSigma measurable_rademacherSeq hindep)
    (fun n ↦ (measurable_pastSigma_self rademacherSeq n).stronglyMeasurable)
    (fun n ↦ by rw [show n - 1 + 1 = n by omega]
                exact (measurable_futureSigma_self rademacherSeq n).stronglyMeasurable)
    (isMBounded_of_ae_norm_le (M := 1) (fun n ↦ (measurable_rademacherSeq n).aestronglyMeasurable)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        simp only [rademacherSeq_apply, NNReal.coe_one, Real.norm_eq_abs]; split_ifs <;> norm_num))

/-- The causal AR(1) process `k ↦ (1 / 2) ^ k` driven by Rademacher innovations is $L$-mixing. -/
theorem isLMixing_ar1Rademacher :
    IsLMixing fairCoinProduct (pastSigma rademacherSeq)
      (fun n ↦ futureSigma rademacherSeq (n + 1))
      (causalLinearProcess (fun k ↦ (1 / 2 : ℝ) ^ k) rademacherSeq) := by
  have := isProbabilityMeasure_fairCoinProduct
  exact isLMixing_causalLinearProcess (M := 1) (ρ := 1 / 2) zero_le_one (by norm_num) (by norm_num)
    (fun k ↦ by rw [one_mul, abs_of_nonneg (pow_nonneg (by norm_num) k)])
    isLMixing_rademacherSeq.1 isLMixing_rademacherSeq.2.1
    (fun n ↦ by rw [show n - 1 + 1 = n by omega]
                exact (measurable_futureSigma_self rademacherSeq n).stronglyMeasurable)
    isLMixing_rademacherSeq.2.2.1

/-- The causal AR(1) Rademacher process satisfies the $O(N^{-1/2})$ $L^2$ partial-sum bound. -/
theorem eLpNorm_avg_two_le_ar1Rademacher :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      eLpNorm (fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        causalLinearProcess (fun k ↦ (1 / 2 : ℝ) ^ k) rademacherSeq n ω) 2 fairCoinProduct ≤
        ENNReal.ofReal (C / Real.sqrt N) := by
  have := isProbabilityMeasure_fairCoinProduct
  refine eLpNorm_avg_two_le_of_isLMixing isLMixing_ar1Rademacher fun n ↦ ?_
  have hsum : ∑' j : ℕ,
      ∫⁻ ω, ‖((1 / 2 : ℝ) ^ j) * rademacherSeq (n - (j : ℤ)) ω‖ₑ ∂fairCoinProduct ≠ ⊤ := by
    refine ((tsum_le_tsum (g := fun j : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ j)) fun j ↦
      (lintegral_mono fun ω ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) j),
          show |rademacherSeq (n - (j : ℤ)) ω| = 1 by
            simp only [rademacherSeq_apply]; split_ifs <;> norm_num, mul_one]).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one])).trans_lt ?_).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  simp_rw [causalLinearProcess_apply]
  rw [integral_tsum (f := fun (j : ℕ) ω ↦ ((1 / 2 : ℝ) ^ j) * rademacherSeq (n - (j : ℤ)) ω)
    (fun j ↦ (measurable_const.mul (measurable_rademacherSeq (n - (j : ℤ)))).aestronglyMeasurable)
    hsum]
  simp_rw [integral_const_mul, integral_rademacherSeq, mul_zero, tsum_zero]

/-- Negative witness: deterministic linear drift `(n : ℝ)` is not $M$-bounded. -/
theorem not_isMBounded_natCast :
    ¬ IsMBounded fairCoinProduct (fun (n : ℤ) (_ : ℤ → Bool) ↦ (n : ℝ)) := by
  have := isProbabilityMeasure_fairCoinProduct
  intro hmb; obtain ⟨C, hC⟩ := hmb 1 le_rfl; obtain ⟨k, hk⟩ := exists_nat_gt (C : ℝ)
  have h1 : eLpNorm (fun _ : ℤ → Bool ↦ ((k : ℤ) : ℝ)) (1 : ℝ≥0) fairCoinProduct ≤ C := hC k
  rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero fairCoinProduct)] at h1
  simp only [measure_univ, ENNReal.one_rpow, mul_one, ENNReal.coe_one, Int.cast_natCast,
    ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at h1
  rw [← ENNReal.ofReal_coe_nnreal] at h1
  linarith [(ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).mp h1]

/-- Negative witness: deterministic linear drift `(n : ℝ)` is not $L$-mixing. -/
theorem not_isLMixing_natCast :
    ¬ IsLMixing fairCoinProduct (pastSigma rademacherSeq)
        (fun n ↦ futureSigma rademacherSeq (n + 1)) (fun (n : ℤ) (_ : ℤ → Bool) ↦ (n : ℝ)) :=
  fun h ↦ not_isMBounded_natCast h.2.2.1

/-- Negative witness: pairing the ambient $\sigma$-algebra with itself on `fairCoinProduct` fails
`IsPastFuturePair` because `{ω | ω 0 = true}` has measure `1/2` and is not self-independent. -/
theorem not_isPastFuturePair_top :
    ¬ IsPastFuturePair fairCoinProduct (fun _ ↦ (inferInstance : MeasurableSpace (ℤ → Bool)))
        (fun _ ↦ (inferInstance : MeasurableSpace (ℤ → Bool))) := by
  intro hpf
  have h := hpf.2.2.2.2 0
  let s : Set (ℤ → Bool) := (fun ω : ℤ → Bool ↦ ω 0) ⁻¹' {true}
  have hs : MeasurableSet s := by
    dsimp only [s]; exact (measurable_pi_apply (0 : ℤ)) (measurableSet_singleton true)
  have hind : fairCoinProduct (s ∩ s) = fairCoinProduct s * fairCoinProduct s :=
    (h.indepSet_of_measurableSet hs hs).measure_inter_eq_mul
  rw [Set.inter_self] at hind
  have hμs : fairCoinProduct s = 2⁻¹ := by
    have hmap : fairCoinProduct s =
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) {true} := by
      have := Measure.map_apply (μ := fairCoinProduct) (measurable_pi_apply (0 : ℤ))
        (measurableSet_singleton true)
      rw [fairCoinProduct_def, Measure.infinitePi_map_eval] at this
      exact this.symm
    simpa using hmap
  rw [hμs] at hind
  have hreal := congrArg ENNReal.toReal hind
  norm_num at hreal

end Witnesses

end ProbabilityTheory
