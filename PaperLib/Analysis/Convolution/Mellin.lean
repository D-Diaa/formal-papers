module

public import Mathlib.Analysis.Convolution
public import Mathlib.Probability.Distributions.Beta

import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Logarithmic Weight Spaces and Unit-Interval Mellin Convolutions

This module develops logarithmic Gamma integrals and super-exponential factorial-type decay of
`Real.Gamma`, the family of logarithmically weighted function spaces $\Phi_p$ (`MemLogWeightSpace`
and `logWeightNorm`) on $(0, 1)$, and the multiplicative unit-interval Mellin convolution
(`mellinUnitConv`) together with its iterated convolution powers (`mellinUnitConvPow`).

## Main declarations

- `MeasureTheory.integrableOn_Ioo_neg_log_rpow`, `MeasureTheory.integral_Ioo_neg_log_rpow`:
  logarithmic Gamma integrability and $\int_{(0, 1)} (-\log t)^{p - 1}\,\mathrm{d}t = \Gamma(p)$
  for $p > 0$.
- `MeasureTheory.summable_abs_pow_succ_div_Gamma_mul`,
  `MeasureTheory.tendstoUniformlyOn_pow_div_Gamma_mul`, `MeasureTheory.tendsto_pow_div_Gamma_mul`:
  super-exponential convergence of $\sum_{n=0}^\infty |x|^{n+1} / \Gamma((n+1)p)$ and
  compact-uniform decay $x^n / \Gamma(n p) \to 0$ for $p > 0$.
- `MeasureTheory.MemLogWeightSpace`, `MeasureTheory.logWeightNorm`,
  `MeasureTheory.integrableOn_Ioo_of_memLogWeightSpace`,
  `MeasureTheory.integral_Ioo_abs_le_Gamma_mul_logWeightNorm`,
  `MeasureTheory.tendsto_abs_log_rpow_mul_inv_atTop`,
  `MeasureTheory.not_memLogWeightSpace_inv`: logarithmic weight space $\Phi_p$, seminorm
  $\|\varphi\|_{\Phi_p}$, positive/negative witnesses, and $L^1(0, 1)$ embedding.
- `MeasureTheory.mellinUnitConv`, `MeasureTheory.mellinUnitConvPow`,
  `MeasureTheory.continuousOn_mellinUnitConv`, `MeasureTheory.memLogWeightSpace_mellinUnitConv`,
  `MeasureTheory.logWeightNorm_mellinUnitConv_le`, `MeasureTheory.integral_Ioo_mellinUnitConv`,
  `MeasureTheory.tendstoUniformlyOn_Ico_mellinUnitConvPow`,
  `MeasureTheory.tendstoUniformlyOn_Icc_mellinUnitConvPow`: unit-interval Mellin convolution,
  continuity on $(0, 1)$, Euler Beta submultiplicativity, Fubini product rule, and uniform decay of
  iterated powers away from $0$.
-/

public section

namespace MeasureTheory

open Set Filter Topology ContinuousLinearMap ProbabilityTheory
open scoped ENNReal Convolution

/-! ### 1. Logarithmic Gamma integral and super-exponential factorial decay -/

section LogGammaAndDecay

private lemma image_exp_neg_Ioi_zero : (fun s : ℝ ↦ Real.exp (-s)) '' Ioi (0 : ℝ) = Ioo 0 1 := by
  ext t; simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨s, hs, ht⟩ ↦ ht ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩,
    fun ⟨ht0, ht1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg ht0 ht1),
      by rw [neg_neg, Real.exp_log ht0]⟩⟩

private lemma injOn_exp_neg (S : Set ℝ) : InjOn (fun s : ℝ ↦ Real.exp (-s)) S :=
  fun _ _ _ _ hab ↦ neg_injective (Real.exp_injective hab)

private lemma hasDerivWithinAt_exp_neg (S : Set ℝ) (s : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) S s := by
  simpa using (((hasDerivAt_id s).neg).exp).hasDerivWithinAt

/-- For $p > 0$, $t \mapsto (-\log t)^{p - 1}$ is Lebesgue integrable on $(0, 1)$. -/
theorem integrableOn_Ioo_neg_log_rpow {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ (-Real.log t) ^ (p - 1)) (Ioo 0 1) volume := by
  rw [← image_exp_neg_Ioi_zero, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun s _ ↦ hasDerivWithinAt_exp_neg (Ioi 0) s) (injOn_exp_neg (Ioi 0)) _]
  exact (Real.GammaIntegral_convergent hp).congr_fun
    (fun s _ ↦ by simp [Real.log_exp, abs_of_pos (Real.exp_pos (-s))]) measurableSet_Ioi

/-- For $p > 0$, $t \mapsto (-\log t)^{p - 1}$ is Lebesgue integrable on $[0, 1]$. -/
theorem integrableOn_Icc_neg_log_rpow {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ (-Real.log t) ^ (p - 1)) (Icc 0 1) volume := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact integrableOn_Ioo_neg_log_rpow hp

/-- Logarithmic Gamma integral on $(0, 1)$: $\int_{(0, 1)} (-\log t)^{p - 1}\,dt = \Gamma(p)$. -/
theorem integral_Ioo_neg_log_rpow {p : ℝ} (hp : 0 < p) :
    (∫ t in Ioo (0 : ℝ) 1, (-Real.log t) ^ (p - 1)) = Real.Gamma p := by
  rw [← image_exp_neg_Ioi_zero, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun s _ ↦ hasDerivWithinAt_exp_neg (Ioi 0) s) (injOn_exp_neg (Ioi 0)) _,
    Real.Gamma_eq_integral hp]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    simp [Real.log_exp, abs_of_pos (Real.exp_pos (-s))]

/-- Logarithmic Gamma integral on $[0, 1]$: $\int_{[0, 1]} (-\log t)^{p - 1}\,dt = \Gamma(p)$. -/
theorem integral_Icc_neg_log_rpow {p : ℝ} (hp : 0 < p) :
    (∫ t in Icc (0 : ℝ) 1, (-Real.log t) ^ (p - 1)) = Real.Gamma p := by
  rw [integral_Icc_eq_integral_Ioo, integral_Ioo_neg_log_rpow hp]

/-- Super-exponential factorial-type convergence: for $p > 0$ and $x \in \mathbb{R}$,
$\sum_{n = 0}^\infty |x|^{n + 1} / \Gamma((n + 1) p)$ is summable, with $\Gamma((n + 1) p) > 0$. -/
theorem summable_abs_pow_succ_div_Gamma_mul {p : ℝ} (hp : 0 < p) (x : ℝ) :
    Summable fun n : ℕ ↦ |x| ^ (n + 1) / Real.Gamma (((n : ℝ) + 1) * p) := by
  let B : ℝ := 2 * (|x| + 1)
  have hB1 : 1 < B := by dsimp [B]; linarith [abs_nonneg x]
  let C : ℝ := B ^ (1 / p)
  have hC1 : 1 < C := Real.one_lt_rpow hB1 (one_div_pos.mpr hp)
  have hC0 : 0 < C := zero_lt_one.trans hC1
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp (Real.summable_pow_div_factorial C).tendsto_atTop_zero).2 1 zero_lt_one)
  obtain ⟨N₀, hN₀_lt⟩ := exists_nat_gt (((K₀ + 2 : ℕ) : ℝ) / p)
  rw [← summable_nat_add_iff N₀]
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (pow_nonneg (abs_nonneg x) _) (Real.Gamma_pos_of_pos (by positivity)).le)
    (fun k ↦ ?_) (summable_geometric_two.mul_left (C ^ 2))
  let n : ℕ := k + N₀ + 1
  have hn_gt : ((K₀ + 2 : ℕ) : ℝ) < (n : ℝ) * p :=
    ((div_lt_iff₀ hp).mp hN₀_lt).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N₀ ≤ n)) hp.le)
  let m : ℕ := ⌊(n : ℝ) * p⌋₊
  have hm_ge : K₀ + 2 ≤ m := Nat.le_floor hn_gt.le
  have hm_le : (m : ℝ) ≤ (n : ℝ) * p := Nat.floor_le (by positivity)
  have hm_real2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hGamma_ge : C ^ (m - 1) ≤ Real.Gamma ((n : ℝ) * p) :=
    (((div_lt_one hfac_pos).mp (hK₀ (m - 1) (by omega))).le.trans_eq
      ((Real.Gamma_nat_eq_factorial (m - 1)).symm.trans
        (by congr 1; exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)))).trans
      (Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr hm_real2)
        (mem_Ici.mpr (hm_real2.trans hm_le)) hm_le)
  have hnp_le : (n : ℝ) * p ≤ ((m - 1 : ℕ) : ℝ) + 2 := by
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) :=
      by exact_mod_cast Nat.sub_add_cancel (by omega : 0 < m)
    linarith [Nat.lt_floor_add_one ((n : ℝ) * p)]
  have hC_rpow_le : B ^ n ≤ C ^ 2 * Real.Gamma ((n : ℝ) * p) := by
    have hC_eq : C ^ ((n : ℝ) * p) = B ^ n := by
      dsimp [C]; rw [← Real.rpow_mul (zero_lt_one.trans hB1).le, one_div_mul_eq_div,
        mul_div_cancel_right₀ _ hp.ne', Real.rpow_natCast]
    exact hC_eq ▸ (Real.rpow_le_rpow_of_exponent_le hC1.le hnp_le).trans
      (by rw [Real.rpow_add hC0, Real.rpow_natCast, Real.rpow_two, mul_comm]
          exact mul_le_mul_of_nonneg_left hGamma_ge (by positivity))
  have hcast : ((k + N₀ : ℕ) : ℝ) + 1 = (n : ℝ) := by dsimp [n]; push_cast; ring
  change |x| ^ n / Real.Gamma ((((k + N₀ : ℕ) : ℝ) + 1) * p) ≤ _
  rw [hcast, div_le_iff₀ (Real.Gamma_pos_of_pos (by positivity))]
  have h2x_le : (2 : ℝ) ^ n * |x| ^ n ≤ C ^ 2 * Real.Gamma ((n : ℝ) * p) :=
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by dsimp [B]; linarith) n :
      (2 : ℝ) ^ n * |x| ^ n ≤ B ^ n).trans hC_rpow_le
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two (by omega)
  calc
    |x| ^ n = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * |x| ^ n) := by field_simp
    _ ≤ ((2 : ℝ) ^ k)⁻¹ * (C ^ 2 * Real.Gamma ((n : ℝ) * p)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h2k_le (by positivity)).trans h2x_le)
        (by positivity)
    _ = C ^ 2 * (1 / 2) ^ k * Real.Gamma ((n : ℝ) * p) := by rw [one_div, inv_pow]; ring

/-- For $p > 0$ and compact $K \subseteq \mathbb{R}$, $x^n / \Gamma(n p) \to 0$ uniformly on $K$. -/
theorem tendstoUniformlyOn_pow_div_Gamma_mul {p : ℝ} (hp : 0 < p) {K : Set ℝ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ x ^ n / Real.Gamma ((n : ℝ) * p)) 0 atTop K := by
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max M 0
  have hR0 : 0 ≤ R := le_max_right M 0
  have hsum : Summable fun m : ℕ ↦ R ^ (m + 1) / Real.Gamma (((m : ℝ) + 1) * p) := by
    simpa only [abs_of_nonneg hR0] using summable_abs_pow_succ_div_Gamma_mul hp R
  have hlim : Tendsto (fun n : ℕ ↦ R ^ n / Real.Gamma ((n : ℝ) * p)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [Nat.cast_add, Nat.cast_one] using hsum.tendsto_atTop_zero
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hlim).2 ε hε] with n hn1 hn x hx
  have hxR : |x| ≤ R := by
    have hball := hM hx; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    exact hball.trans (le_max_left M 0)
  have hGp : 0 < Real.Gamma ((n : ℝ) * p) :=
    Real.Gamma_pos_of_pos (mul_pos (Nat.cast_pos.mpr hn1) hp)
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_div, abs_pow, abs_of_pos hGp]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hxR n) hGp.le).trans_lt hn

/-- Pointwise super-exponential Gamma decay: $\lim_{n \to \infty} x^n / \Gamma(n p) = 0$. -/
theorem tendsto_pow_div_Gamma_mul {p : ℝ} (hp : 0 < p) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ x ^ n / Real.Gamma ((n : ℝ) * p)) atTop (𝓝 0) :=
  (tendstoUniformlyOn_pow_div_Gamma_mul hp (isCompact_singleton (x := x))).tendsto_at rfl

end LogGammaAndDecay

/-! ### 2. Logarithmic weight space $\Phi_p$ -/

section LogWeightSpace

/-- Membership predicate for the logarithmically weighted space $\Phi_p$ on $(0, 1)$:
$\varphi$ is Lebesgue a.e. strongly measurable on $(0, 1)$ and
$\{|\log t|^{1 - p} |\varphi(t)| : t \in (0, 1)\}$ is bounded above. -/
def MemLogWeightSpace (p : ℝ) (φ : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable φ (volume.restrict (Ioo 0 1)) ∧
    BddAbove ((fun t : ℝ ↦ |Real.log t| ^ (1 - p) * |φ t|) '' Ioo 0 1)

/-- Definitional characterization of `MeasureTheory.MemLogWeightSpace`. -/
@[simp, grind =]
theorem memLogWeightSpace_iff {p : ℝ} {φ : ℝ → ℝ} :
    MemLogWeightSpace p φ ↔
      AEStronglyMeasurable φ (volume.restrict (Ioo 0 1)) ∧
        BddAbove ((fun t : ℝ ↦ |Real.log t| ^ (1 - p) * |φ t|) '' Ioo 0 1) :=
  Iff.rfl

/-- Logarithmic weight seminorm $\|\varphi\|_{\Phi_p} :=
\sup_{t \in (0, 1)} |\log t|^{1 - p} |\varphi(t)|$. -/
noncomputable def logWeightNorm (p : ℝ) (φ : ℝ → ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ |Real.log t| ^ (1 - p) * |φ t|) '' Ioo 0 1)

/-- Definitional formula for `MeasureTheory.logWeightNorm`. -/
theorem logWeightNorm_def (p : ℝ) (φ : ℝ → ℝ) :
    logWeightNorm p φ = sSup ((fun t : ℝ ↦ |Real.log t| ^ (1 - p) * |φ t|) '' Ioo 0 1) := by
  rfl

/-- Pointwise weighted bound $|\log t|^{1 - p} |\varphi(t)| \le \|\varphi\|_{\Phi_p}$ on
$(0, 1)$. -/
theorem MemLogWeightSpace.abs_mul_le {p : ℝ} {φ : ℝ → ℝ} (hφ : MemLogWeightSpace p φ) {t : ℝ}
    (ht : t ∈ Ioo 0 1) :
    |Real.log t| ^ (1 - p) * |φ t| ≤ logWeightNorm p φ :=
  le_csSup hφ.2 ⟨t, ht, rfl⟩

/-- Pointwise growth bound $|\varphi(t)| \le \|\varphi\|_{\Phi_p} (-\log t)^{p - 1}$ on $(0, 1)$. -/
theorem MemLogWeightSpace.abs_le {p : ℝ} {φ : ℝ → ℝ} (hφ : MemLogWeightSpace p φ) {t : ℝ}
    (ht : t ∈ Ioo 0 1) :
    |φ t| ≤ logWeightNorm p φ * (-Real.log t) ^ (p - 1) := by
  have hlog : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  have h1 := hφ.abs_mul_le ht; rw [abs_of_neg (Real.log_neg ht.1 ht.2)] at h1
  calc
    |φ t| = ((-Real.log t) ^ (1 - p) * |φ t|) * (-Real.log t) ^ (p - 1) := by
      rw [mul_comm, ← mul_assoc, ← Real.rpow_add hlog, show p - 1 + (1 - p) = 0 by ring,
        Real.rpow_zero, one_mul]
    _ ≤ logWeightNorm p φ * (-Real.log t) ^ (p - 1) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlog.le _)

private lemma mem_upperBounds_logWeight_of_abs_le {p C : ℝ} {φ : ℝ → ℝ}
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |φ t| ≤ C * (-Real.log t) ^ (p - 1)) :
    C ∈ upperBounds ((fun t : ℝ ↦ |Real.log t| ^ (1 - p) * |φ t|) '' Ioo 0 1) := by
  rintro _ ⟨t, ht, rfl⟩
  have hlog : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  dsimp only; rw [abs_of_neg (Real.log_neg ht.1 ht.2)]
  exact (mul_le_mul_of_nonneg_left (hbound t ht) (Real.rpow_nonneg hlog.le _)).trans_eq
    (by rw [mul_left_comm, ← Real.rpow_add hlog, show 1 - p + (p - 1) = 0 by ring,
      Real.rpow_zero, mul_one])

/-- Sufficient pointwise bound criterion for membership in $\Phi_p$. -/
theorem memLogWeightSpace_of_abs_le {p C : ℝ} {φ : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable φ (volume.restrict (Ioo 0 1)))
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |φ t| ≤ C * (-Real.log t) ^ (p - 1)) :
    MemLogWeightSpace p φ :=
  ⟨hmeas, ⟨C, mem_upperBounds_logWeight_of_abs_le hbound⟩⟩

/-- Norm bound from a pointwise logarithmic bound on $(0, 1)$. -/
theorem logWeightNorm_le_of_abs_le {p C : ℝ} {φ : ℝ → ℝ}
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |φ t| ≤ C * (-Real.log t) ^ (p - 1)) :
    logWeightNorm p φ ≤ C :=
  csSup_le ⟨_, ⟨1 / 2, by norm_num, rfl⟩⟩ (mem_upperBounds_logWeight_of_abs_le hbound)

/-- For $\varphi \in \Phi_p$, `logWeightNorm p φ` is nonnegative. -/
theorem logWeightNorm_nonneg {p : ℝ} {φ : ℝ → ℝ} (hφ : MemLogWeightSpace p φ) :
    0 ≤ logWeightNorm p φ :=
  (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)).trans
    (hφ.abs_mul_le (t := 1 / 2) (by norm_num))

/-- The logarithmic weight seminorm of the zero function is $0$. -/
@[simp, grind =]
theorem logWeightNorm_zero (p : ℝ) : logWeightNorm p 0 = 0 := by
  have himg : ((fun t : ℝ ↦ |Real.log t| ^ (1 - p) * |(0 : ℝ → ℝ) t|) '' Ioo 0 1) = {0} := by
    ext y; simp only [Pi.zero_apply, abs_zero, mul_zero, mem_image, mem_Ioo, exists_and_right,
      mem_singleton_iff]
    exact ⟨fun ⟨_, rfl⟩ ↦ rfl, fun hy ↦ ⟨⟨1 / 2, by norm_num⟩, hy.symm⟩⟩
  rw [logWeightNorm_def, himg, csSup_singleton]

/-- Negation preserves `MeasureTheory.logWeightNorm`. -/
@[simp, grind =]
theorem logWeightNorm_neg (p : ℝ) (φ : ℝ → ℝ) : logWeightNorm p (-φ) = logWeightNorm p φ := by
  simp [logWeightNorm_def]

/-- Scalar homogeneity $\|c \cdot \varphi\|_{\Phi_p} = |c|\,\|\varphi\|_{\Phi_p}$. -/
theorem logWeightNorm_smul (p c : ℝ) (φ : ℝ → ℝ) :
    logWeightNorm p (c • φ) = |c| * logWeightNorm p φ := by
  rw [logWeightNorm_def, logWeightNorm_def, ← smul_eq_mul,
    ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
  congr 1; ext z; simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mem_image]
  exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨_, ⟨t, ht, rfl⟩, hz ▸ by ring⟩,
    fun ⟨_, ⟨t, ht, rfl⟩, hz⟩ ↦ ⟨t, ht, hz ▸ by ring⟩⟩

/-- The zero function belongs to $\Phi_p$ for every $p \in \mathbb{R}$. -/
theorem memLogWeightSpace_zero (p : ℝ) : MemLogWeightSpace p 0 :=
  memLogWeightSpace_of_abs_le (C := 0) aestronglyMeasurable_zero fun _ _ ↦ by simp

/-- Negation preserves membership in $\Phi_p$. -/
theorem MemLogWeightSpace.neg {p : ℝ} {φ : ℝ → ℝ} (hφ : MemLogWeightSpace p φ) :
    MemLogWeightSpace p (-φ) :=
  ⟨hφ.1.neg, by simpa using hφ.2⟩

/-- Scalar multiplication preserves membership in $\Phi_p$. -/
theorem MemLogWeightSpace.smul {p : ℝ} (c : ℝ) {φ : ℝ → ℝ} (hφ : MemLogWeightSpace p φ) :
    MemLogWeightSpace p (c • φ) :=
  memLogWeightSpace_of_abs_le (hφ.1.const_smul c) fun t ht ↦ by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hφ.abs_le ht) (abs_nonneg c)

/-- Addition preserves membership in $\Phi_p$. -/
theorem MemLogWeightSpace.add {p : ℝ} {φ ψ : ℝ → ℝ} (hφ : MemLogWeightSpace p φ)
    (hψ : MemLogWeightSpace p ψ) :
    MemLogWeightSpace p (φ + ψ) :=
  memLogWeightSpace_of_abs_le (C := logWeightNorm p φ + logWeightNorm p ψ) (hφ.1.add hψ.1)
    fun t ht ↦ (abs_add_le _ _).trans (by linarith [hφ.abs_le ht, hψ.abs_le ht])

/-- Triangle inequality for `logWeightNorm` on $\Phi_p$. -/
theorem logWeightNorm_add_le {p : ℝ} {φ ψ : ℝ → ℝ} (hφ : MemLogWeightSpace p φ)
    (hψ : MemLogWeightSpace p ψ) :
    logWeightNorm p (φ + ψ) ≤ logWeightNorm p φ + logWeightNorm p ψ :=
  logWeightNorm_le_of_abs_le fun t ht ↦
    (abs_add_le _ _).trans (by linarith [hφ.abs_le ht, hψ.abs_le ht])

/-- Non-vacuous positive witness: the constant function $1$ belongs to $\Phi_1$. -/
theorem memLogWeightSpace_const_one : MemLogWeightSpace 1 (fun _ : ℝ ↦ (1 : ℝ)) :=
  memLogWeightSpace_of_abs_le (C := 1) aestronglyMeasurable_const fun _ _ ↦ by simp

/-- The $\Phi_1$-norm of the constant function $1$ is $1$. -/
@[simp, grind =]
theorem logWeightNorm_const_one : logWeightNorm 1 (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by
  have himg : ((fun t : ℝ ↦ |Real.log t| ^ (1 - (1 : ℝ)) * |(1 : ℝ)|) '' Ioo 0 1) = {1} := by
    ext y; simp only [sub_self, Real.rpow_zero, abs_one, mul_one, mem_image, mem_Ioo,
      exists_and_right, mem_singleton_iff]
    exact ⟨fun ⟨_, rfl⟩ ↦ rfl, fun hy ↦ ⟨⟨1 / 2, by norm_num⟩, hy.symm⟩⟩
  rw [logWeightNorm_def, himg, csSup_singleton]

/-- Divergence $\lim_{t \to 0^+} |\log t|^{1 - p} t^{-1} = +\infty$ for every $p \in \mathbb{R}$. -/
theorem tendsto_abs_log_rpow_mul_inv_atTop (p : ℝ) :
    Tendsto (fun t : ℝ ↦ |Real.log t| ^ (1 - p) * t⁻¹) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let k : ℕ := ⌈max (p - 1) 0⌉₊ + 1
  let X : ℝ := max (max B 0 * (Nat.factorial k : ℝ)) 1
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-X))] with t ht
  have hx1 : 1 ≤ -Real.log t := by
    have hlt : Real.log t < -X := by
      simpa using Real.log_lt_log ht.1 ht.2
    have hX1 : (1 : ℝ) ≤ X := le_max_right _ _
    linarith
  have hx_pos : 0 < -Real.log t := zero_lt_one.trans_le hx1
  have ht_eq : t⁻¹ = Real.exp (-Real.log t) := by
    rw [Real.exp_neg, Real.exp_log ht.1]
  have hk_ge : 1 - (k : ℝ) ≤ 1 - p := by
    have h3 : (k : ℝ) = (⌈max (p - 1) 0⌉₊ : ℝ) + 1 := by dsimp [k]; push_cast; rfl
    linarith [le_max_left (p - 1) 0, Nat.le_ceil (max (p - 1) 0)]
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hX_le : X ≤ -Real.log t := by
    have hlt := Real.log_lt_log ht.1 ht.2
    rw [Real.log_exp] at hlt; linarith
  calc
    B ≤ max B 0 := le_max_left B 0
    _ ≤ X / (Nat.factorial k : ℝ) := (le_div_iff₀ hfac_pos).mpr (le_max_left _ _)
    _ ≤ (-Real.log t) / (Nat.factorial k : ℝ) :=
      div_le_div_of_nonneg_right hX_le hfac_pos.le
    _ = (-Real.log t) ^ (1 - (k : ℝ)) * ((-Real.log t) ^ k / (Nat.factorial k : ℝ)) := by
      rw [← mul_div_assoc, ← Real.rpow_natCast (-Real.log t) k, ← Real.rpow_add hx_pos,
        show 1 - (k : ℝ) + (k : ℝ) = 1 by ring, Real.rpow_one]
    _ ≤ (-Real.log t) ^ (1 - p) * Real.exp (-Real.log t) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx1 hk_ge)
        (Real.pow_div_factorial_le_exp (-Real.log t) hx_pos.le k) (by positivity) (by positivity)
    _ = |Real.log t| ^ (1 - p) * t⁻¹ := by
      rw [ht_eq, ← abs_neg, abs_of_pos hx_pos]

/-- Negative witness: for every $p \in \mathbb{R}$ (in particular $p > 0$), the multiplicative
Haar singularity $t \mapsto t^{-1}$ does not belong to $\Phi_p$. -/
theorem not_memLogWeightSpace_inv (p : ℝ) :
    ¬ MemLogWeightSpace p (fun t : ℝ ↦ t⁻¹) := by
  rintro ⟨_, M, hM⟩
  let k : ℕ := ⌈max (p - 1) 0⌉₊ + 1
  let x : ℝ := max ((max M 0 + 1) * (Nat.factorial k : ℝ)) 1
  have hx1 : 1 ≤ x := le_max_right _ _
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hle := hM ⟨Real.exp (-x),
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)⟩, rfl⟩
  dsimp only at hle
  rw [Real.log_exp, abs_neg, abs_of_pos hx_pos, ← Real.exp_neg, neg_neg,
    abs_of_pos (Real.exp_pos x)] at hle
  have hk_ge : 1 - (k : ℝ) ≤ 1 - p := by
    have h3 : (k : ℝ) = (⌈max (p - 1) 0⌉₊ : ℝ) + 1 := by dsimp [k]; push_cast; rfl
    linarith [le_max_left (p - 1) 0, Nat.le_ceil (max (p - 1) 0)]
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hprod : max M 0 + 1 ≤ x ^ (1 - p) * Real.exp x := by
    calc
      max M 0 + 1 ≤ x / (Nat.factorial k : ℝ) := (le_div_iff₀ hfac_pos).mpr (le_max_left _ _)
      _ = x ^ (1 - (k : ℝ)) * (x ^ k / (Nat.factorial k : ℝ)) := by
        rw [← mul_div_assoc, ← Real.rpow_natCast x k, ← Real.rpow_add hx_pos,
          show 1 - (k : ℝ) + (k : ℝ) = 1 by ring, Real.rpow_one]
      _ ≤ x ^ (1 - p) * Real.exp x :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx1 hk_ge)
          (Real.pow_div_factorial_le_exp x hx_pos.le k) (by positivity) (by positivity)
  linarith [le_max_left M 0]

/-- $L^1(0, 1)$ embedding of $\Phi_p$: for $p > 0$, every $\varphi \in \Phi_p$ is integrable on
$(0, 1)$. -/
theorem integrableOn_Ioo_of_memLogWeightSpace {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) :
    IntegrableOn φ (Ioo 0 1) volume := by
  refine Integrable.mono' ((integrableOn_Ioo_neg_log_rpow hp).const_mul (logWeightNorm p φ))
    hφ.1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa [Real.norm_eq_abs] using hφ.abs_le ht

/-- Quantitative $L^1(0, 1)$ bound:
$\int_{(0, 1)} |\varphi(t)|\,dt \le \Gamma(p)\,\|\varphi\|_{\Phi_p}$. -/
theorem integral_Ioo_abs_le_Gamma_mul_logWeightNorm {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) :
    (∫ t in Ioo (0 : ℝ) 1, |φ t|) ≤ Real.Gamma p * logWeightNorm p φ :=
  (setIntegral_mono_on (integrableOn_Ioo_of_memLogWeightSpace hp hφ).abs
    ((integrableOn_Ioo_neg_log_rpow hp).const_mul (logWeightNorm p φ)) measurableSet_Ioo
    fun _ ht ↦ hφ.abs_le ht).trans_eq
    (by rw [integral_const_mul, integral_Ioo_neg_log_rpow hp, mul_comm])

end LogWeightSpace

/-! ### 3. Multiplicative unit-interval Mellin convolution and iterated powers -/

section MellinUnitConvolution

/-- Multiplicative Mellin convolution on $(0, 1)$ of $\varphi, \psi : \mathbb{R} \to \mathbb{R}$:
$(\varphi *_{\mathrm{M}} \psi)(t) :=
\int_{\tau \in (t, 1)} \tau^{-1} \varphi(t / \tau) \psi(\tau)\,d\tau$. -/
noncomputable def mellinUnitConv (φ ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioo t 1, τ⁻¹ * φ (t / τ) * ψ τ

/-- Definitional formula for `MeasureTheory.mellinUnitConv`. -/
theorem mellinUnitConv_def (φ ψ : ℝ → ℝ) :
    mellinUnitConv φ ψ = fun t ↦ ∫ τ in Ioo t 1, τ⁻¹ * φ (t / τ) * ψ τ := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.mellinUnitConv`. -/
@[simp, grind =]
theorem mellinUnitConv_apply (φ ψ : ℝ → ℝ) (t : ℝ) :
    mellinUnitConv φ ψ t = ∫ τ in Ioo t 1, τ⁻¹ * φ (t / τ) * ψ τ := by
  rfl

/-- For $t \ge 1$, the integration interval $(t, 1)$ is empty so `mellinUnitConv φ ψ t = 0`. -/
theorem mellinUnitConv_of_one_le (φ ψ : ℝ → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    mellinUnitConv φ ψ t = 0 := by
  rw [mellinUnitConv_apply, Ioo_eq_empty (not_lt.mpr ht), setIntegral_empty]

private noncomputable def logPullback (φ : ℝ → ℝ) : ℝ → ℝ :=
  indicator (Ioi (0 : ℝ)) fun u ↦ Real.exp (-u) * φ (Real.exp (-u))

private lemma integrable_logPullback {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioo 0 1) volume) :
    Integrable (logPullback φ) volume := by
  rw [logPullback, integrable_indicator_iff measurableSet_Ioi]
  rw [← image_exp_neg_Ioi_zero, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun s _ ↦ hasDerivWithinAt_exp_neg (Ioi 0) s) (injOn_exp_neg (Ioi 0)) φ] at hφ
  exact hφ.congr_fun (fun u _ ↦ by simp [abs_of_pos (Real.exp_pos (-u))]) measurableSet_Ioi

private lemma integral_logPullback (φ : ℝ → ℝ) :
    (∫ u : ℝ, logPullback φ u) = ∫ t in Ioo (0 : ℝ) 1, φ t := by
  rw [logPullback, integral_indicator measurableSet_Ioi, ← image_exp_neg_Ioi_zero,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s _ ↦ hasDerivWithinAt_exp_neg (Ioi 0) s) (injOn_exp_neg (Ioi 0)) φ]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [abs_of_pos (Real.exp_pos (-u))]

/-- Logarithmic-coordinate bridge from unit-interval Mellin convolution to additive convolution on
$\mathbb{R}$: for $t \in (0, 1)$, $(\varphi *_{\mathrm{M}} \psi)(t)$ equals
$e^{-\log t} (\widetilde{\varphi} \star \widetilde{\psi})(-\log t)$ where
$\widetilde{\varphi}(u) = \mathbf{1}_{(0, \infty)}(u) e^{-u} \varphi(e^{-u})$. -/
theorem mellinUnitConv_eq_exp_mul_convolution (φ ψ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    mellinUnitConv φ ψ t =
      Real.exp (-Real.log t) *
        ((indicator (Ioi (0 : ℝ)) fun u ↦ Real.exp (-u) * φ (Real.exp (-u))) ⋆[mul ℝ ℝ, volume]
          (indicator (Ioi (0 : ℝ)) fun u ↦ Real.exp (-u) * ψ (Real.exp (-u)))) (-Real.log t) := by
  let x : ℝ := -Real.log t
  have hx : 0 < x := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  have htx : Real.exp (-x) = t := by dsimp [x]; rw [neg_neg, Real.exp_log ht.1]
  have himg : (fun u : ℝ ↦ Real.exp (-u)) '' Ioo 0 x = Ioo t 1 := by
    ext τ; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨u, ⟨hu0, hux⟩, hτ⟩ ↦ hτ ▸ ⟨htx ▸ Real.exp_lt_exp.mpr (neg_lt_neg hux),
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu0)⟩,
      fun ⟨hτt, hτ1⟩ ↦ ⟨-Real.log τ, ⟨neg_pos.mpr (Real.log_neg (ht.1.trans hτt) hτ1),
        neg_lt_neg (Real.log_lt_log ht.1 hτt)⟩, by rw [neg_neg, Real.exp_log (ht.1.trans hτt)]⟩⟩
  rw [mellinUnitConv_apply, ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ hasDerivWithinAt_exp_neg (Ioo 0 x) u) (injOn_exp_neg (Ioo 0 x))
    (fun τ : ℝ ↦ τ⁻¹ * φ (t / τ) * ψ τ)]
  change (∫ u in Ioo 0 x, |-Real.exp (-u)| •
      ((Real.exp (-u))⁻¹ * φ (t / Real.exp (-u)) * ψ (Real.exp (-u)))) = Real.exp x * _
  rw [convolution_symm (mul ℝ ℝ) flip_mul,
    ← congr_fun (posConvolution_eq_convolution_indicator
      (fun u : ℝ ↦ Real.exp (-u) * ψ (Real.exp (-u)))
      (fun u : ℝ ↦ Real.exp (-u) * φ (Real.exp (-u))) (mul ℝ ℝ) volume) x,
    posConvolution, indicator_of_mem (mem_Ioi.mpr hx),
    intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  have hdiv : t / Real.exp (-u) = Real.exp (-(x - u)) := by
    rw [← htx, ← Real.exp_sub]; congr 1; ring
  have hexp_split : Real.exp x * Real.exp (-u) * Real.exp (-(x - u)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show x + -u + -(x - u) = 0 by ring, Real.exp_zero]
  rw [abs_neg, abs_of_pos (Real.exp_pos (-u)), smul_eq_mul, hdiv, mul_apply']
  calc
    Real.exp (-u) * ((Real.exp (-u))⁻¹ * φ (Real.exp (-(x - u))) * ψ (Real.exp (-u)))
      = (Real.exp x * Real.exp (-u) * Real.exp (-(x - u))) *
          (φ (Real.exp (-(x - u))) * ψ (Real.exp (-u))) := by
      rw [hexp_split, one_mul]; field_simp [(Real.exp_pos (-u)).ne']
    _ = Real.exp x * (Real.exp (-u) * ψ (Real.exp (-u)) *
          (Real.exp (-(x - u)) * φ (Real.exp (-(x - u))))) := by ring

/-- Multiplicative Mellin convolution is commutative on $(0, 1)$. -/
theorem mellinUnitConv_comm (φ ψ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    mellinUnitConv φ ψ t = mellinUnitConv ψ φ t := by
  rw [mellinUnitConv_eq_exp_mul_convolution φ ψ ht, mellinUnitConv_eq_exp_mul_convolution ψ φ ht,
    convolution_symm (mul ℝ ℝ) flip_mul]

private lemma continuous_convolution_of_integrable_of_abs_le {f g : ℝ → ℝ} {M : ℝ}
    (hf_int : Integrable f volume) (hf_bdd : ∀ w : ℝ, |f w| ≤ M)
    (hg_int : Integrable g volume) :
    Continuous (f ⋆[mul ℝ ℝ, volume] g) := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (by
    simpa only [mul_zero] using
      (hg_int.comp_neg.tendsto_integral_norm_translate_sub tendsto_id (b := x₀)).const_mul M)
  have hex (y : ℝ) : ConvolutionExistsAt f g y (mul ℝ ℝ) volume :=
    convolutionExists_of_ae_norm_le_of_integrable (mul ℝ ℝ) hf_int.aestronglyMeasurable
      (.of_forall fun w ↦ by simpa only [Real.norm_eq_abs] using hf_bdd w) hg_int y
  rw [convolution_def, convolution_def, ← integral_sub (hex x) (hex x₀), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((hg_int.comp_neg.comp_sub_right x).sub
    (hg_int.comp_neg.comp_sub_right x₀)).norm.const_mul M) (.of_forall fun w ↦ ?_)
  simpa only [mul_apply', Function.comp_apply, id_eq, neg_sub, ← mul_sub, norm_mul,
    Real.norm_eq_abs (f w)] using mul_le_mul_of_nonneg_right (hf_bdd w) (norm_nonneg _)

private lemma exists_bound_logPullback_on_Icc {p : ℝ} {φ : ℝ → ℝ} (hφ : MemLogWeightSpace p φ)
    {a b : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ Icc a b, |logPullback φ w| ≤ M := by
  have hcont : ContinuousOn (fun w : ℝ ↦ logWeightNorm p φ * Real.exp (-w) * w ^ (p - 1))
      (Icc a (max a b)) :=
    (continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn).mul
      (ContinuousOn.rpow_const continuousOn_id fun w hw ↦ Or.inl (ha.trans_le hw.1).ne')
  obtain ⟨w₀, _, hw₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_max_left a b)) hcont
  let M : ℝ := max (logWeightNorm p φ * Real.exp (-w₀) * w₀ ^ (p - 1)) 0
  refine ⟨M, le_max_right _ _, fun w hw ↦ ?_⟩
  have hw_pos : 0 < w := ha.trans_le hw.1
  rw [logPullback, indicator_of_mem (mem_Ioi.mpr hw_pos), abs_mul, abs_of_pos (Real.exp_pos (-w))]
  have hbound := hφ.abs_le ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw_pos)⟩
  rw [Real.log_exp, neg_neg] at hbound
  exact (by linarith [mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-w)).le] :
    Real.exp (-w) * |φ (Real.exp (-w))| ≤ logWeightNorm p φ * Real.exp (-w) * w ^ (p - 1)).trans
    ((hw₀_max ⟨hw.1, hw.2.trans (le_max_right a b)⟩).trans (le_max_left _ _))

/-- For $p, q > 0$, $\varphi \in \Phi_p$, and $\psi \in \Phi_q$, the multiplicative Mellin
convolution $\varphi *_{\mathrm{M}} \psi$ is continuous on $(0, 1)$. -/
theorem continuousOn_mellinUnitConv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {φ ψ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) (hψ : MemLogWeightSpace q ψ) :
    ContinuousOn (mellinUnitConv φ ψ) (Ioo 0 1) := by
  have hφ_int := integrable_logPullback (integrableOn_Ioo_of_memLogWeightSpace hp hφ)
  have hψ_int := integrable_logPullback (integrableOn_Ioo_of_memLogWeightSpace hq hψ)
  suffices hconv_cont : ContinuousOn (logPullback φ ⋆[mul ℝ ℝ, volume] logPullback ψ) (Ioi 0) by
    have hlog_cont : ContinuousOn (fun t : ℝ ↦ -Real.log t) (Ioo 0 1) :=
      (Real.continuousOn_log.mono fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ ht.1.ne').neg
    have hmaps : MapsTo (fun t : ℝ ↦ -Real.log t) (Ioo 0 1) (Ioi 0) :=
      fun _ ht ↦ neg_pos.mpr (Real.log_neg ht.1 ht.2)
    exact ((Real.continuous_exp.continuousOn.comp hlog_cont (mapsTo_univ _ _)).mul
      (hconv_cont.comp hlog_cont hmaps)).congr
      fun _ ht ↦ mellinUnitConv_eq_exp_mul_convolution φ ψ ht
  intro x₀ hx₀; rw [mem_Ioi] at hx₀
  let χ₁ : ℝ → ℝ := indicator (Ioo 0 (x₀ / 4)) (logPullback φ)
  let χ₂ : ℝ → ℝ := indicator (Icc (x₀ / 4) (2 * x₀)) (logPullback φ)
  let θ₂ : ℝ → ℝ := indicator (Ioo (x₀ / 4) (2 * x₀)) (logPullback ψ)
  have hχ₁_int : Integrable χ₁ volume := hφ_int.indicator measurableSet_Ioo
  have hχ₂_int : Integrable χ₂ volume := hφ_int.indicator measurableSet_Icc
  have hθ₂_int : Integrable θ₂ volume := hψ_int.indicator measurableSet_Ioo
  obtain ⟨M₂, hM₂_nn, hM₂⟩ :=
    exists_bound_logPullback_on_Icc hφ (a := x₀ / 4) (b := 2 * x₀) (by linarith)
  obtain ⟨N₂, hN₂_nn, hN₂⟩ :=
    exists_bound_logPullback_on_Icc hψ (a := x₀ / 4) (b := 2 * x₀) (by linarith)
  have hχ₂_bdd : ∀ w : ℝ, |χ₂ w| ≤ M₂ := fun w ↦ by
    by_cases hw : w ∈ Icc (x₀ / 4) (2 * x₀)
    · simpa [χ₂, indicator_of_mem hw] using hM₂ w hw
    · simp [χ₂, indicator_of_notMem hw, hM₂_nn]
  have hθ₂_bdd : ∀ w : ℝ, |θ₂ w| ≤ N₂ := fun w ↦ by
    by_cases hw : w ∈ Ioo (x₀ / 4) (2 * x₀)
    · simpa [θ₂, indicator_of_mem hw] using hN₂ w ⟨hw.1.le, hw.2.le⟩
    · simp [θ₂, indicator_of_notMem hw, hN₂_nn]
  have hcont₂ := continuous_convolution_of_integrable_of_abs_le hχ₂_int hχ₂_bdd hψ_int
  have hcont₁ : Continuous (χ₁ ⋆[mul ℝ ℝ, volume] θ₂) := by
    rw [convolution_symm (mul ℝ ℝ) (by ext; simp)]
    exact continuous_convolution_of_integrable_of_abs_le hθ₂_int hθ₂_bdd hχ₁_int
  have heq_nhds : EqOn (logPullback φ ⋆[mul ℝ ℝ, volume] logPullback ψ)
      (fun x : ℝ ↦ (χ₁ ⋆[mul ℝ ℝ, volume] θ₂) x + (χ₂ ⋆[mul ℝ ℝ, volume] logPullback ψ) x)
      (Ioo (x₀ / 2) (2 * x₀)) := fun x hx ↦ by
    have hint1 : Integrable (fun w : ℝ ↦ χ₁ w * θ₂ (x - w)) volume :=
      Integrable.mono' (hχ₁_int.norm.const_mul N₂)
        (hχ₁_int.aestronglyMeasurable.mul (hθ₂_int.comp_sub_left x).aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hθ₂_bdd (x - w)) (abs_nonneg _))
    have hint2 : Integrable (fun w : ℝ ↦ χ₂ w * logPullback ψ (x - w)) volume :=
      Integrable.mono' ((hψ_int.comp_sub_left x).norm.const_mul M₂)
        (hχ₂_int.aestronglyMeasurable.mul (hψ_int.comp_sub_left x).aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hχ₂_bdd w) (abs_nonneg _))
    simp only [convolution_def, mul_apply']; rw [← integral_add hint1 hint2]; congr 1 with w
    rcases le_or_gt w 0 with hw0 | hw0
    · simp [logPullback, χ₁, χ₂, indicator_of_notMem (notMem_Ioi.mpr hw0),
        indicator_of_notMem (fun h : w ∈ Ioo 0 (x₀ / 4) ↦ hw0.not_gt h.1),
        indicator_of_notMem (fun h : w ∈ Icc (x₀ / 4) (2 * x₀) ↦ by linarith [h.1])]
    · rcases lt_or_ge w (x₀ / 4) with hw1 | hw1
      · simp [χ₁, χ₂, θ₂, indicator_of_mem (show w ∈ Ioo 0 (x₀ / 4) from ⟨hw0, hw1⟩),
          indicator_of_notMem (fun h : w ∈ Icc (x₀ / 4) (2 * x₀) ↦ hw1.not_ge h.1),
          indicator_of_mem (show x - w ∈ Ioo (x₀ / 4) (2 * x₀) from
            ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
      · rcases le_or_gt w (2 * x₀) with hw2 | hw2
        · simp [χ₁, χ₂, indicator_of_notMem (fun h : w ∈ Ioo 0 (x₀ / 4) ↦ hw1.not_gt h.2),
            indicator_of_mem (show w ∈ Icc (x₀ / 4) (2 * x₀) from ⟨hw1, hw2⟩)]
        · have hψ0 : logPullback ψ (x - w) = 0 :=
            indicator_of_notMem (notMem_Ioi.mpr (by linarith [hx.2])) _
          dsimp only [χ₁, χ₂]
          rw [indicator_of_notMem (show w ∉ Ioo 0 (x₀ / 4) from fun h ↦ hw1.not_gt h.2),
            indicator_of_notMem (show w ∉ Icc (x₀ / 4) (2 * x₀) from fun h ↦ hw2.not_ge h.2), hψ0]
          ring
  exact ((hcont₁.add hcont₂).continuousAt.congr_of_eventuallyEq
    (eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) heq_nhds)).continuousWithinAt

private lemma abs_mellinUnitConv_le_beta {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {φ ψ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) (hψ : MemLogWeightSpace q ψ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    |mellinUnitConv φ ψ t| ≤
      beta p q * logWeightNorm p φ * logWeightNorm q ψ * (-Real.log t) ^ (p + q - 1) := by
  let x : ℝ := -Real.log t
  have hx : 0 < x := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  have hconv_eq : mellinUnitConv φ ψ t = Real.exp x * ∫ u in Ioo 0 x,
      (Real.exp (-u) * ψ (Real.exp (-u))) * (Real.exp (-(x - u)) * φ (Real.exp (-(x - u)))) := by
    rw [mellinUnitConv_eq_exp_mul_convolution φ ψ ht, convolution_symm (mul ℝ ℝ) (by ext; simp),
      ← congr_fun (posConvolution_eq_convolution_indicator
        (fun u : ℝ ↦ Real.exp (-u) * ψ (Real.exp (-u)))
        (fun u : ℝ ↦ Real.exp (-u) * φ (Real.exp (-u))) (mul ℝ ℝ) volume) x,
      posConvolution, indicator_of_mem (mem_Ioi.mpr hx),
      intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]; rfl
  have himg_lin : (fun σ : ℝ ↦ x * σ) '' Ioo (0 : ℝ) 1 = Ioo 0 x := by
    ext u; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨σ, ⟨hσ0, hσ1⟩, hu⟩ ↦ hu ▸ ⟨mul_pos hx hσ0, by nlinarith⟩,
      fun ⟨hu0, hux⟩ ↦ ⟨u / x, ⟨div_pos hu0 hx, (div_lt_one hx).mpr hux⟩, mul_div_cancel₀ u hx.ne'⟩⟩
  have hderiv_lin : ∀ σ ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ ↦ x * s) x (Ioo 0 1) σ :=
    fun σ _ ↦ by simpa using ((hasDerivAt_id σ).const_mul x).hasDerivWithinAt
  have hinj_lin : InjOn (fun σ : ℝ ↦ x * σ) (Ioo 0 1) := fun _ _ _ _ h ↦ mul_left_cancel₀ hx.ne' h
  have hbeta_Ioo := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hq, hp⟩
  have hbeta_val : (∫ σ in Ioo (0 : ℝ) 1, σ ^ (q - 1) * (1 - σ) ^ (p - 1)) = beta p q := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow hq hp, beta_comm]
  have hbeta_scaled : IntegrableOn (fun u : ℝ ↦ (x - u) ^ (p - 1) * u ^ (q - 1)) (Ioo 0 x)
      volume ∧
      (∫ u in Ioo 0 x, (x - u) ^ (p - 1) * u ^ (q - 1)) = x ^ (p + q - 1) * beta p q := by
    rw [← himg_lin,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv_lin hinj_lin,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv_lin hinj_lin]
    have hcongr : EqOn (fun σ : ℝ ↦ |x| • ((x - x * σ) ^ (p - 1) * (x * σ) ^ (q - 1)))
        (fun σ : ℝ ↦ x ^ (p + q - 1) * (σ ^ (q - 1) * (1 - σ) ^ (p - 1))) (Ioo 0 1) := fun σ hσ ↦ by
      dsimp only; rw [abs_of_pos hx, smul_eq_mul, show x - x * σ = x * (1 - σ) by ring,
        Real.mul_rpow hx.le (sub_pos.mpr hσ.2).le, Real.mul_rpow hx.le hσ.1.le]
      calc
        x * (x ^ (p - 1) * (1 - σ) ^ (p - 1) * (x ^ (q - 1) * σ ^ (q - 1)))
          = (x ^ (1 : ℝ) * x ^ (p - 1) * x ^ (q - 1)) * (σ ^ (q - 1) * (1 - σ) ^ (p - 1)) := by
          rw [Real.rpow_one]; ring
        _ = x ^ (p + q - 1) * (σ ^ (q - 1) * (1 - σ) ^ (p - 1)) := by
          rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 2; ring
    refine ⟨IntegrableOn.congr_fun (hbeta_Ioo.const_mul _) hcongr.symm measurableSet_Ioo, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hbeta_val]
  rw [hconv_eq, abs_mul, abs_of_pos (Real.exp_pos x)]
  calc
    Real.exp x * |∫ u in Ioo 0 x,
        (Real.exp (-u) * ψ (Real.exp (-u))) * (Real.exp (-(x - u)) * φ (Real.exp (-(x - u))))|
      ≤ Real.exp x * ∫ u in Ioo 0 x,
          Real.exp (-x) * logWeightNorm p φ * logWeightNorm q ψ *
            ((x - u) ^ (p - 1) * u ^ (q - 1)) := by
      refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
        (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hbeta_scaled.1.const_mul _) ?_)) (Real.exp_pos x).le
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hbψ := hψ.abs_le ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu.1)⟩
      have hbφ := hφ.abs_le
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sub_pos.mpr hu.2))⟩
      rw [Real.log_exp, neg_neg] at hbψ hbφ
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-u)),
        abs_of_pos (Real.exp_pos (-(x - u)))]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hbψ (Real.exp_pos (-u)).le)
        (mul_le_mul_of_nonneg_left hbφ (Real.exp_pos (-(x - u))).le) (by positivity)
        (mul_nonneg (Real.exp_pos (-u)).le
          (mul_nonneg (logWeightNorm_nonneg hψ) (Real.rpow_nonneg hu.1.le _)))).trans_eq
        (by rw [show Real.exp (-x) = Real.exp (-u) * Real.exp (-(x - u)) by
          rw [← Real.exp_add]; congr 1; ring]; ring)
    _ = beta p q * logWeightNorm p φ * logWeightNorm q ψ * x ^ (p + q - 1) := by
      rw [integral_const_mul, hbeta_scaled.2]
      have hexp_cancel : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination
        (beta p q * logWeightNorm p φ * logWeightNorm q ψ * x ^ (p + q - 1)) * hexp_cancel

/-- Closure of logarithmic weight spaces under unit-interval Mellin convolution:
$\varphi \in \Phi_p, \psi \in \Phi_q \implies \varphi *_{\mathrm{M}} \psi \in \Phi_{p + q}$. -/
theorem memLogWeightSpace_mellinUnitConv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {φ ψ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) (hψ : MemLogWeightSpace q ψ) :
    MemLogWeightSpace (p + q) (mellinUnitConv φ ψ) :=
  memLogWeightSpace_of_abs_le
    ((continuousOn_mellinUnitConv hp hq hφ hψ).aestronglyMeasurable measurableSet_Ioo)
    fun _ ht ↦ abs_mellinUnitConv_le_beta hp hq hφ hψ ht

/-- Euler Beta submultiplicativity of `logWeightNorm` under `mellinUnitConv`:
$\|\varphi *_{\mathrm{M}} \psi\|_{\Phi_{p + q}} \le
\mathrm{B}(p, q)\,\|\varphi\|_{\Phi_p}\,\|\psi\|_{\Phi_q}$. -/
theorem logWeightNorm_mellinUnitConv_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {φ ψ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) (hψ : MemLogWeightSpace q ψ) :
    logWeightNorm (p + q) (mellinUnitConv φ ψ) ≤
      beta p q * logWeightNorm p φ * logWeightNorm q ψ :=
  logWeightNorm_le_of_abs_le fun _ ht ↦ abs_mellinUnitConv_le_beta hp hq hφ hψ ht

/-- Nonnegativity preservation of `mellinUnitConv` on $(0, \infty)$. -/
theorem mellinUnitConv_nonneg {φ ψ : ℝ → ℝ} (hφ : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ φ s)
    (hψ : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ ψ s) {t : ℝ} (ht : 0 < t) :
    0 ≤ mellinUnitConv φ ψ t := by
  rw [mellinUnitConv_apply]; refine setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦ ?_
  have hτ_pos : 0 < τ := ht.trans hτ.1
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hτ_pos.le)
    (hφ _ ⟨div_pos ht hτ_pos, (div_lt_one hτ_pos).mpr hτ.1⟩)) (hψ _ ⟨hτ_pos, hτ.2⟩)

/-- Fubini multiplicativity of the integral over $(0, 1)$ for `mellinUnitConv`:
$\int_{(0, 1)} (\varphi *_{\mathrm{M}} \psi)(t)\,dt =
(\int_{(0, 1)} \varphi(t)\,dt) (\int_{(0, 1)} \psi(t)\,dt)$. -/
theorem integral_Ioo_mellinUnitConv {φ ψ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioo 0 1) volume)
    (hψ : IntegrableOn ψ (Ioo 0 1) volume) :
    (∫ t in Ioo (0 : ℝ) 1, mellinUnitConv φ ψ t) =
      (∫ t in Ioo (0 : ℝ) 1, φ t) * (∫ t in Ioo (0 : ℝ) 1, ψ t) := by
  rw [← image_exp_neg_Ioi_zero, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ hasDerivWithinAt_exp_neg (Ioi 0) x) (injOn_exp_neg (Ioi 0)) (mellinUnitConv φ ψ)]
  have hcongr : EqOn (fun x : ℝ ↦ |-Real.exp (-x)| • mellinUnitConv φ ψ (Real.exp (-x)))
      (logPullback φ ⋆[mul ℝ ℝ, volume] logPullback ψ) (Ioi 0) := fun x hx ↦ by
    have ht : Real.exp (-x) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
    dsimp only; rw [abs_neg, abs_of_pos (Real.exp_pos (-x)), smul_eq_mul,
      mellinUnitConv_eq_exp_mul_convolution φ ψ ht, Real.log_exp, neg_neg]
    change Real.exp (-x) * (Real.exp x * (logPullback φ ⋆[mul ℝ ℝ, volume] logPullback ψ) x) = _
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, ← integral_indicator measurableSet_Ioi]
  have hind_eq : indicator (Ioi (0 : ℝ)) (logPullback φ ⋆[mul ℝ ℝ, volume] logPullback ψ) =
      (logPullback φ ⋆[mul ℝ ℝ, volume] logPullback ψ) := by
    ext x; by_cases hx : x ∈ Ioi (0 : ℝ)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have hpos := congr_fun (posConvolution_eq_convolution_indicator
        (fun u : ℝ ↦ Real.exp (-u) * φ (Real.exp (-u)))
        (fun u : ℝ ↦ Real.exp (-u) * ψ (Real.exp (-u))) (mul ℝ ℝ) volume) x
      change _ = (logPullback φ ⋆[mul ℝ ℝ, volume] logPullback ψ) x at hpos
      rw [← hpos, posConvolution, indicator_of_notMem hx]
  rw [hind_eq, integral_convolution (mul ℝ ℝ) (integrable_logPullback hφ)
    (integrable_logPullback hψ), mul_apply', integral_logPullback φ, integral_logPullback ψ,
    image_exp_neg_Ioi_zero]

/-- $1$-indexed iterated Mellin convolution power $\varphi^{* n}$, with $\varphi^{* 0} = 0$,
$\varphi^{* 1} = \varphi$, and $\varphi^{*(n + 2)} = \varphi *_{\mathrm{M}} \varphi^{*(n + 1)}$. -/
noncomputable def mellinUnitConvPow (φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => 0
  | 1 => φ
  | n + 2 => mellinUnitConv φ (mellinUnitConvPow φ (n + 1))

/-- Definitional formula for `MeasureTheory.mellinUnitConvPow`. -/
theorem mellinUnitConvPow_def (φ : ℝ → ℝ) (n : ℕ) :
    mellinUnitConvPow φ n =
      match n with
      | 0 => 0
      | 1 => φ
      | m + 2 => mellinUnitConv φ (mellinUnitConvPow φ (m + 1)) := by
  cases n with | zero => rfl | succ k => cases k <;> rfl

/-- The $0$-th Mellin convolution power vanishes identically. -/
@[simp, grind =]
theorem mellinUnitConvPow_zero (φ : ℝ → ℝ) : mellinUnitConvPow φ 0 = 0 := by rfl

/-- The $1$-st Mellin convolution power equals $\varphi$. -/
@[simp, grind =]
theorem mellinUnitConvPow_one (φ : ℝ → ℝ) : mellinUnitConvPow φ 1 = φ := by rfl

/-- Inductive step $\varphi^{*(n + 2)} = \varphi *_{\mathrm{M}} \varphi^{*(n + 1)}$. -/
@[simp, grind =]
theorem mellinUnitConvPow_succ_succ (φ : ℝ → ℝ) (n : ℕ) :
    mellinUnitConvPow φ (n + 2) = mellinUnitConv φ (mellinUnitConvPow φ (n + 1)) := by rfl

/-- Recursion formula $\varphi^{*(n + 1)} = \varphi *_{\mathrm{M}} \varphi^{* n}$ for $n \ge 1$. -/
theorem mellinUnitConvPow_succ (φ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    mellinUnitConvPow φ (n + 1) = mellinUnitConv φ (mellinUnitConvPow φ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- For $p > 0$, $\varphi \in \Phi_p$, and $n \ge 1$, $\varphi^{* n} \in \Phi_{n p}$. -/
theorem memLogWeightSpace_mellinUnitConvPow {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) {n : ℕ} (hn : 1 ≤ n) :
    MemLogWeightSpace ((n : ℝ) * p) (mellinUnitConvPow φ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simpa using hφ
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hstep := memLogWeightSpace_mellinUnitConv hp (mul_pos (Nat.cast_pos.mpr hm1) hp)
      hφ (ih hm1)
    rwa [show p + ((m + 1 : ℕ) : ℝ) * p = ((m + 2 : ℕ) : ℝ) * p by push_cast; ring] at hstep

/-- Quantitative weighted norm bound for $\varphi^{* n}$ ($n \ge 1$):
$\|\varphi^{* n}\|_{\Phi_{n p}} \le (\Gamma(p)^n / \Gamma(n p)) \|\varphi\|_{\Phi_p}^n$. -/
theorem logWeightNorm_mellinUnitConvPow_le {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) {n : ℕ} (hn : 1 ≤ n) :
    logWeightNorm ((n : ℝ) * p) (mellinUnitConvPow φ n) ≤
      Real.Gamma p ^ n / Real.Gamma ((n : ℝ) * p) * logWeightNorm p φ ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    simp only [zero_add, Nat.cast_one, one_mul, pow_one, mellinUnitConvPow_one]
    rw [div_self (Real.Gamma_pos_of_pos hp).ne', one_mul]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hmp : 0 < ((m + 1 : ℕ) : ℝ) * p := mul_pos (Nat.cast_pos.mpr hm1) hp
    have hstep := logWeightNorm_mellinUnitConv_le hp hmp hφ
      (memLogWeightSpace_mellinUnitConvPow hp hφ hm1)
    rw [ProbabilityTheory.beta,
      show p + ((m + 1 : ℕ) : ℝ) * p = ((m + 2 : ℕ) : ℝ) * p by push_cast; ring] at hstep
    have hG_mp : 0 < Real.Gamma (((m + 1 : ℕ) : ℝ) * p) := Real.Gamma_pos_of_pos hmp
    have hG_m2p : 0 < Real.Gamma (((m + 2 : ℕ) : ℝ) * p) :=
      Real.Gamma_pos_of_pos (mul_pos (by positivity) hp)
    exact (hstep.trans (mul_le_mul_of_nonneg_left (ih hm1)
      (mul_nonneg (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hp).le hG_mp.le) hG_m2p.le)
        (logWeightNorm_nonneg hφ)))).trans_eq (by field_simp [hG_mp.ne', hG_m2p.ne']; ring)

/-- For $p > 0$, $\varphi \in \Phi_p$, and $n \in \mathbb{N}$, $\varphi^{* n}$ is integrable on
$(0, 1)$. -/
theorem integrableOn_Ioo_mellinUnitConvPow {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) (n : ℕ) :
    IntegrableOn (mellinUnitConvPow φ n) (Ioo 0 1) volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mellinUnitConvPow_zero]; exact integrableOn_zero
  · exact integrableOn_Ioo_of_memLogWeightSpace (mul_pos (Nat.cast_pos.mpr hn) hp)
      (memLogWeightSpace_mellinUnitConvPow hp hφ hn)

/-- Integral power identity on $(0, 1)$:
$\int_{(0, 1)} \varphi^{* n}(t)\,dt = (\int_{(0, 1)} \varphi(t)\,dt)^n$ for $n \ge 1$. -/
theorem integral_Ioo_mellinUnitConvPow {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in Ioo (0 : ℝ) 1, mellinUnitConvPow φ n t) = (∫ t in Ioo (0 : ℝ) 1, φ t) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ m ih =>
    rw [mellinUnitConvPow_succ_succ,
      integral_Ioo_mellinUnitConv (integrableOn_Ioo_of_memLogWeightSpace hp hφ)
        (integrableOn_Ioo_mellinUnitConvPow hp hφ (m + 1)), ih (Nat.succ_pos m)]; ring

/-- Nonnegativity preservation of `mellinUnitConvPow` on $(0, 1)$ for all $n \in \mathbb{N}$. -/
theorem mellinUnitConvPow_nonneg {φ : ℝ → ℝ} (hφ : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ φ s)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 ≤ mellinUnitConvPow φ n t := by
  induction n generalizing t with
  | zero => simp
  | succ k ih => cases k with
    | zero => exact hφ t ht
    | succ m => exact mellinUnitConv_nonneg hφ (fun _ hs ↦ ih hs) ht.1

/-- Unconditional uniform decay of `mellinUnitConvPow` on $[\delta, 1)$ for every $\delta > 0$. -/
theorem tendstoUniformlyOn_Ico_mellinUnitConvPow {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) {δ : ℝ} (hδ : 0 < δ) :
    TendstoUniformlyOn (mellinUnitConvPow φ) 0 atTop (Ico δ 1) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact Eventually.of_forall fun _ _ hs ↦ False.elim ((hδ1.trans hs.1).not_gt hs.2)
  · obtain ⟨n₀, hn₀_gt⟩ := exists_nat_gt (2 / p)
    have hn₀_p : 2 < (n₀ : ℝ) * p := (div_lt_iff₀ hp).mp hn₀_gt
    let L : ℝ := -Real.log δ
    have hL_pos : 0 < L := neg_pos.mpr (Real.log_neg hδ hδ1)
    let C₀ : ℝ := L ^ ((n₀ : ℝ) * p - 1) * Real.Gamma p ^ n₀ * logWeightNorm p φ ^ n₀
    let X : ℝ := Real.Gamma p * logWeightNorm p φ * L ^ p
    have hlim : Tendsto (fun k : ℕ ↦ C₀ * (X ^ k / Real.Gamma ((k : ℝ) * p))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_div_Gamma_mul hp X).const_mul C₀
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
    filter_upwards [eventually_ge_atTop (max K₁ n₀ + n₀ + 2)] with n hn s hs
    rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
    let k : ℕ := n - n₀
    have hn_eq : n = k + n₀ := (Nat.sub_add_cancel (by omega : n₀ ≤ n)).symm
    have hs_pos : 0 < s := hδ.trans_le hs.1
    have hlogs_pos : 0 < -Real.log s := neg_pos.mpr (Real.log_neg hs_pos hs.2)
    have hn1 : 1 ≤ n := by omega
    have habs_s : |mellinUnitConvPow φ n s| ≤
        Real.Gamma p ^ n / Real.Gamma ((n : ℝ) * p) * logWeightNorm p φ ^ n *
          (-Real.log s) ^ ((n : ℝ) * p - 1) :=
      ((memLogWeightSpace_mellinUnitConvPow hp hφ hn1).abs_le ⟨hs_pos, hs.2⟩).trans
        (mul_le_mul_of_nonneg_right (logWeightNorm_mellinUnitConvPow_le hp hφ hn1)
          (Real.rpow_nonneg hlogs_pos.le _))
    have hkp_ge2 : 2 ≤ (k : ℝ) * p :=
      hn₀_p.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n₀ ≤ k)) hp.le)
    have hle_np : (k : ℝ) * p ≤ (n : ℝ) * p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ n)) hp.le
    have hGamma_mono : Real.Gamma ((k : ℝ) * p) ≤ Real.Gamma ((n : ℝ) * p) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr hkp_ge2)
        (mem_Ici.mpr (hkp_ge2.trans hle_np)) hle_np
    have hGk_pos : 0 < Real.Gamma ((k : ℝ) * p) := Real.Gamma_pos_of_pos (by linarith)
    have hrpow_le : (-Real.log s) ^ ((n : ℝ) * p - 1) ≤ L ^ ((n : ℝ) * p - 1) :=
      Real.rpow_le_rpow hlogs_pos.le (neg_le_neg (Real.log_le_log hδ hs.1)) (by linarith)
    have hL_split : L ^ ((n : ℝ) * p - 1) = L ^ ((n₀ : ℝ) * p - 1) * (L ^ p) ^ k := by
      rw [← Real.rpow_natCast (L ^ p) k, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]
      congr 1; rw [hn_eq]; push_cast; ring
    have hnn_norm : 0 ≤ logWeightNorm p φ := logWeightNorm_nonneg hφ
    have hbound_k : |mellinUnitConvPow φ n s| ≤ C₀ * (X ^ k / Real.Gamma ((k : ℝ) * p)) := by
      calc
        |mellinUnitConvPow φ n s|
          ≤ Real.Gamma p ^ n / Real.Gamma ((n : ℝ) * p) * logWeightNorm p φ ^ n *
              L ^ ((n : ℝ) * p - 1) :=
          habs_s.trans (mul_le_mul_of_nonneg_left hrpow_le
            (mul_nonneg (div_nonneg (pow_nonneg (Real.Gamma_pos_of_pos hp).le _)
              (Real.Gamma_pos_of_pos (by linarith)).le) (pow_nonneg hnn_norm _)))
        _ ≤ Real.Gamma p ^ n / Real.Gamma ((k : ℝ) * p) * logWeightNorm p φ ^ n *
              L ^ ((n : ℝ) * p - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (pow_nonneg (Real.Gamma_pos_of_pos hp).le _)
              hGk_pos hGamma_mono) (pow_nonneg hnn_norm _)) (Real.rpow_nonneg hL_pos.le _)
        _ = C₀ * (X ^ k / Real.Gamma ((k : ℝ) * p)) := by
          rw [hL_split, hn_eq, pow_add, pow_add]; dsimp [C₀, X]; rw [mul_pow, mul_pow]; ring
    exact hbound_k.trans_lt (hK₁ k (by omega))

/-- Compact-uniform decay of `mellinUnitConvPow` on $[\delta, 1]$ for $\delta \in (0, 1)$ when
$\varphi(1) = 0$. -/
theorem tendstoUniformlyOn_Icc_mellinUnitConvPow {p : ℝ} (hp : 0 < p) {φ : ℝ → ℝ}
    (hφ : MemLogWeightSpace p φ) {δ : ℝ} (hδ : δ ∈ Ioo 0 1) (hφ1 : φ 1 = 0) :
    TendstoUniformlyOn (mellinUnitConvPow φ) 0 atTop (Icc δ 1) := by
  have hunif := tendstoUniformlyOn_Ico_mellinUnitConvPow hp hφ hδ.1
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢; intro ε hε
  filter_upwards [hunif ε hε] with n hn s hs
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · rcases n with _ | _ | m <;> simp [hφ1, hε]
  · exact hn s ⟨hs.1, hs1⟩

end MellinUnitConvolution

end MeasureTheory
