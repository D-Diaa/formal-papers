module

public import PaperLib.Analysis.QCalculus.DiscreteHermiteOrthogonality

/-!
# Shift Laws, Continuous Summability, and Cauchy Transforms of Jackson Integrals

Foundational Layer 3 development of shift identities, uniform norm-bounded and continuous-function
summability, geometric moment-remainder asymptotics, holomorphy, and Jackson $q$-differentiation
for `QCalculus.jacksonIntegral` and `QCalculus.symmetricJacksonIntegral`:

1. **Finite-sum linearity and shift laws**: `jacksonIntegral_finset_sum`,
   `symmetricJacksonIntegral_finset_sum`, forward shift laws `mul_jacksonIntegral_comp_mul` and
   `mul_symmetricJacksonIntegral_comp_mul`, backward shift law
   `symmetricJacksonIntegral_comp_div_sub`, and the sharpness witness
   `not_mul_symmetricJacksonIntegral_comp_mul_without_factor` showing the $(1 - q)$ boundary factor
   cannot be dropped.
2. **Norm-bounded and continuous-function summability**: `norm_jacksonIntegral_le`,
   `norm_symmetricJacksonIntegral_le`, `summable_pow_mul_of_norm_le`,
   `summable_pow_mul_of_continuousOn`, `symmetricJacksonIntegral_summable_of_continuousOn`,
   and `_of_continuousOn` corollaries for addition, subtraction, finite sums, and forward scaling
   shifts on `Metric.closedBall 0 ‖a‖` over `[NontriviallyNormedField 𝕜] [ProperSpace 𝕜]`.
3. **Geometric series with remainder and symmetric Jackson Cauchy transforms**:
   `inv_sub_eq_sum_range_add`, `symmetricJacksonCauchyTransform` with `_def`, `_apply`,
   `_zero_right`, `_one_left`, bilateral series evaluations
   `symmetricJacksonCauchyTransform_eq_tsum` and `symmetricJacksonCauchyTransform_eq_tsum_add`,
   holomorphy (`differentiableOn_symmetricJacksonCauchyTransform` and
   `analyticOnNhd_symmetricJacksonCauchyTransform`) on
   $\mathbb{C} \setminus (\{0\} \cup \{\pm a q^k\})$, moment-remainder expansion
   `symmetricJacksonCauchyTransform_eq_sum_moments_add`, and cobounded asymptotic
   `isBigO_symmetricJacksonCauchyTransform_sub_moments`.
4. **Jackson $q$-derivatives of Cauchy kernels and transforms**: `qDeriv_inv_sub_left`,
   `qDeriv_inv_sub_left_split`, `qDeriv_symmetricJacksonCauchyTransform_neg`, and
   `qDeriv_symmetricJacksonCauchyTransform`.
5. **Non-vacuity and separation witnesses**: concrete witnesses at $q = 1 / 2$, $a = 1$ over
   $\mathbb{R}$ and $\mathbb{C}$.

## Main declarations

* `QCalculus.jacksonIntegral_finset_sum`, `QCalculus.symmetricJacksonIntegral_finset_sum`,
  `QCalculus.mul_jacksonIntegral_comp_mul`, `QCalculus.mul_symmetricJacksonIntegral_comp_mul`,
  `QCalculus.symmetricJacksonIntegral_comp_div_sub`,
  `QCalculus.not_mul_symmetricJacksonIntegral_comp_mul_without_factor`.
* `QCalculus.norm_jacksonIntegral_le`, `QCalculus.norm_symmetricJacksonIntegral_le`,
  `QCalculus.summable_pow_mul_of_norm_le`, `QCalculus.summable_pow_mul_of_continuousOn`,
  `QCalculus.symmetricJacksonIntegral_summable_of_continuousOn`,
  `QCalculus.symmetricJacksonIntegral_add_of_continuousOn`,
  `QCalculus.symmetricJacksonIntegral_sub_of_continuousOn`,
  `QCalculus.symmetricJacksonIntegral_finset_sum_of_continuousOn`,
  `QCalculus.mul_symmetricJacksonIntegral_comp_mul_of_continuousOn`.
* `QCalculus.inv_sub_eq_sum_range_add`, `QCalculus.symmetricJacksonCauchyTransform`,
  `QCalculus.symmetricJacksonCauchyTransform_eq_tsum`,
  `QCalculus.symmetricJacksonCauchyTransform_eq_tsum_add`,
  `QCalculus.differentiableOn_symmetricJacksonCauchyTransform`,
  `QCalculus.analyticOnNhd_symmetricJacksonCauchyTransform`,
  `QCalculus.symmetricJacksonCauchyTransform_eq_sum_moments_add`,
  `QCalculus.isBigO_symmetricJacksonCauchyTransform_sub_moments`.
* `QCalculus.qDeriv_inv_sub_left`, `QCalculus.qDeriv_inv_sub_left_split`,
  `QCalculus.qDeriv_symmetricJacksonCauchyTransform_neg`,
  `QCalculus.qDeriv_symmetricJacksonCauchyTransform`.
* `QCalculus.symmetricJacksonIntegral_sq_shift_witness`,
  `QCalculus.symmetricJacksonCauchyTransform_witness`,
  `QCalculus.qDeriv_inv_sub_left_witness`.
-/

@[expose] public section

namespace QCalculus

/-! ### Finite-sum linearity and shift laws for Jackson integrals -/

section LinearityAndShift

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Additivity of `QCalculus.jacksonIntegral` under summability of both defining series. -/
theorem jacksonIntegral_add (q : 𝕜) {f g : 𝕜 → 𝕜} (a : 𝕜)
    (hf : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hg : Summable fun n : ℕ ↦ q ^ n * g (a * q ^ n)) :
    jacksonIntegral q (fun x ↦ f x + g x) a =
      jacksonIntegral q f a + jacksonIntegral q g a := by
  simp only [jacksonIntegral_def, mul_add]
  rw [hf.tsum_add hg]
  ring

/-- Finite-sum linearity of `QCalculus.jacksonIntegral` under termwise summability. -/
theorem jacksonIntegral_finset_sum {ι : Type*} (s : Finset ι) (q : 𝕜) (f : ι → 𝕜 → 𝕜)
    (a : 𝕜) (hf : ∀ i ∈ s, Summable fun n : ℕ ↦ q ^ n * f i (a * q ^ n)) :
    jacksonIntegral q (fun x ↦ ∑ i ∈ s, f i x) a =
      ∑ i ∈ s, jacksonIntegral q (f i) a := by
  simp only [jacksonIntegral_def, Finset.mul_sum]
  rw [Summable.tsum_finsetSum hf, Finset.mul_sum]

/-- Finite-sum linearity of `QCalculus.symmetricJacksonIntegral` under bilateral summability of
each summand. -/
theorem symmetricJacksonIntegral_finset_sum {ι : Type*} (s : Finset ι) (q : 𝕜)
    (f : ι → 𝕜 → 𝕜) (a : 𝕜)
    (hf1 : ∀ i ∈ s, Summable fun n : ℕ ↦ q ^ n * f i (a * q ^ n))
    (hf2 : ∀ i ∈ s, Summable fun n : ℕ ↦ q ^ n * f i (-(a * q ^ n))) :
    symmetricJacksonIntegral q (fun x ↦ ∑ i ∈ s, f i x) a =
      ∑ i ∈ s, symmetricJacksonIntegral q (f i) a := by
  simp only [symmetricJacksonIntegral_def]
  rw [jacksonIntegral_finset_sum s q f a hf1,
    jacksonIntegral_finset_sum s q (fun i x ↦ f i (-x)) a hf2, Finset.sum_add_distrib]

/-- Forward $q$-shift law for `QCalculus.jacksonIntegral`:
$q \int_0^a f(q x)\,d_q x = \int_0^a f(x)\,d_q x - (1 - q) a f(a)$. -/
theorem mul_jacksonIntegral_comp_mul (q : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜)
    (hs : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n)) :
    q * jacksonIntegral q (fun x ↦ f (q * x)) a =
      jacksonIntegral q f a - (1 - q) * a * f a := by
  have hshift : q * jacksonIntegral q (fun x ↦ f (q * x)) a =
      (1 - q) * a * ∑' n : ℕ, q ^ (n + 1) * f (a * q ^ (n + 1)) := by
    rw [jacksonIntegral_def, mul_left_comm q ((1 - q) * a), ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ', show q * (a * q ^ n) = a * (q * q ^ n) by ring]; ring
  rw [hshift, jacksonIntegral_def, hs.tsum_eq_zero_add, pow_zero, one_mul, mul_one]
  ring

/-- Forward $q$-shift law for `QCalculus.symmetricJacksonIntegral`:
$q \int_{-a}^a f(q x)\,d_q x = \int_{-a}^a f(x)\,d_q x - (1 - q) a (f(a) + f(-a))$. -/
theorem mul_symmetricJacksonIntegral_comp_mul (q : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜)
    (hs1 : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hs2 : Summable fun n : ℕ ↦ q ^ n * f (-(a * q ^ n))) :
    q * symmetricJacksonIntegral q (fun x ↦ f (q * x)) a =
      symmetricJacksonIntegral q f a - (1 - q) * a * (f a + f (-a)) := by
  have hpos := mul_jacksonIntegral_comp_mul q f a hs1
  have hneg := mul_jacksonIntegral_comp_mul q (fun x ↦ f (-x)) a hs2
  have hneg' : q * jacksonIntegral q (fun x ↦ f (q * -x)) a =
      jacksonIntegral q (fun x ↦ f (-x)) a - (1 - q) * a * f (-a) := by
    simpa only [mul_neg] using hneg
  rw [symmetricJacksonIntegral_def, mul_add, hpos, hneg', symmetricJacksonIntegral_def]
  ring

/-- Backward ($q^{-1}$) shift law for `QCalculus.symmetricJacksonIntegral` when `q ≠ 0`:
$\int_{-a}^a f(x / q)\,d_q x - (1 - q) a (f(a / q) + f(-a / q)) =
q \int_{-a}^a f(x)\,d_q x$. -/
theorem symmetricJacksonIntegral_comp_div_sub {q : 𝕜} (hq : q ≠ 0) (f : 𝕜 → 𝕜) (a : 𝕜)
    (hs1 : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hs2 : Summable fun n : ℕ ↦ q ^ n * f (-(a * q ^ n))) :
    symmetricJacksonIntegral q (fun x ↦ f (x / q)) a -
        (1 - q) * a * (f (a / q) + f (-a / q)) =
      q * symmetricJacksonIntegral q f a := by
  have hs1_div : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n / q) := by
    rw [← summable_nat_add_iff 1]
    refine (hs1.mul_left q).congr fun n ↦ ?_
    rw [pow_succ', show a * (q * q ^ n) / q = a * q ^ n from by
      rw [← mul_assoc, mul_comm a q, mul_assoc, mul_div_cancel_left₀ _ hq]]
    ring
  have hs2_div : Summable fun n : ℕ ↦ q ^ n * f (-(a * q ^ n) / q) := by
    rw [← summable_nat_add_iff 1]
    refine (hs2.mul_left q).congr fun n ↦ ?_
    rw [pow_succ', neg_div, show a * (q * q ^ n) / q = a * q ^ n from by
      rw [← mul_assoc, mul_comm a q, mul_assoc, mul_div_cancel_left₀ _ hq]]
    ring
  have h := mul_symmetricJacksonIntegral_comp_mul q (fun x ↦ f (x / q)) a hs1_div hs2_div
  have hcomp : (fun x ↦ f (q * x / q)) = f := funext fun x ↦ by rw [mul_div_cancel_left₀ _ hq]
  rw [hcomp] at h
  exact h.symm

end LinearityAndShift

/-! ### Uniform norm-bounded and continuous-function summability -/

section SummabilityAndBounds

section NormBounded

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Uniform norm bound for `QCalculus.jacksonIntegral` when $\lVert q \rVert < 1$ and
$\lVert f(a q^k) \rVert \le M$ for all $k \in \mathbb{N}$. -/
theorem norm_jacksonIntegral_le {q : 𝕜} (hq : ‖q‖ < 1) {f : 𝕜 → 𝕜} {a : 𝕜} {M : ℝ}
    (hf : ∀ k : ℕ, ‖f (a * q ^ k)‖ ≤ M) :
    ‖jacksonIntegral q f a‖ ≤ ‖1 - q‖ * ‖a‖ * M / (1 - ‖q‖) := by
  have hsum : HasSum (fun n : ℕ ↦ M * ‖q‖ ^ n) (M * (1 - ‖q‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg q) hq).mul_left M
  have hbound : ‖∑' n : ℕ, q ^ n * f (a * q ^ n)‖ ≤ M * (1 - ‖q‖)⁻¹ := by
    refine tsum_of_norm_bounded hsum fun n ↦ ?_
    rw [norm_mul, norm_pow, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hf n) (pow_nonneg (norm_nonneg q) n)
  rw [jacksonIntegral_def, norm_mul, norm_mul]
  calc ‖1 - q‖ * ‖a‖ * ‖∑' n : ℕ, q ^ n * f (a * q ^ n)‖
      ≤ ‖1 - q‖ * ‖a‖ * (M * (1 - ‖q‖)⁻¹) :=
        mul_le_mul_of_nonneg_left hbound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖1 - q‖ * ‖a‖ * M / (1 - ‖q‖) := by rw [div_eq_mul_inv]; ring

/-- Uniform norm bound for `QCalculus.symmetricJacksonIntegral` when $\lVert q \rVert < 1$ and
$\lVert f(\pm a q^k) \rVert \le M$ for all $k \in \mathbb{N}$. -/
theorem norm_symmetricJacksonIntegral_le {q : 𝕜} (hq : ‖q‖ < 1) {f : 𝕜 → 𝕜} {a : 𝕜} {M : ℝ}
    (hf : ∀ k : ℕ, ‖f (a * q ^ k)‖ ≤ M ∧ ‖f (-(a * q ^ k))‖ ≤ M) :
    ‖symmetricJacksonIntegral q f a‖ ≤ 2 * ‖1 - q‖ * ‖a‖ * M / (1 - ‖q‖) := by
  have hpos := norm_jacksonIntegral_le hq fun k ↦ (hf k).1
  have hneg := norm_jacksonIntegral_le (f := fun x ↦ f (-x)) hq fun k ↦ (hf k).2
  rw [symmetricJacksonIntegral_def]
  calc ‖jacksonIntegral q f a + jacksonIntegral q (fun x ↦ f (-x)) a‖
      ≤ ‖jacksonIntegral q f a‖ + ‖jacksonIntegral q (fun x ↦ f (-x)) a‖ := norm_add_le _ _
    _ ≤ ‖1 - q‖ * ‖a‖ * M / (1 - ‖q‖) + ‖1 - q‖ * ‖a‖ * M / (1 - ‖q‖) := add_le_add hpos hneg
    _ = 2 * ‖1 - q‖ * ‖a‖ * M / (1 - ‖q‖) := by ring

/-- Summability of the Jackson series $\sum_{n=0}^\infty q^n f(a q^n)$ over a complete normed
field when $\lVert q \rVert < 1$ and $\lVert f(a q^k) \rVert \le M$ for all $k \in \mathbb{N}$. -/
theorem summable_pow_mul_of_norm_le [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {f : 𝕜 → 𝕜} {a : 𝕜} {M : ℝ} (hf : ∀ k : ℕ, ‖f (a * q ^ k)‖ ≤ M) :
    Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left M) fun n ↦ ?_
  rw [norm_mul, norm_pow, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hf n) (pow_nonneg (norm_nonneg q) n)

private lemma summable_pow_mul_neg_of_norm_le [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {f : 𝕜 → 𝕜} {a : 𝕜} {M : ℝ} (hf : ∀ k : ℕ, ‖f (-(a * q ^ k))‖ ≤ M) :
    Summable fun n : ℕ ↦ q ^ n * f (-(a * q ^ n)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left M) fun n ↦ ?_
  rw [norm_mul, norm_pow, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hf n) (pow_nonneg (norm_nonneg q) n)

end NormBounded

section ContinuousOn

private lemma mul_pow_mem_closedBall {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q a : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    a * q ^ k ∈ Metric.closedBall (0 : 𝕜) ‖a‖ := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)

private lemma neg_mul_pow_mem_closedBall {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {q a : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    -(a * q ^ k) ∈ Metric.closedBall (0 : 𝕜) ‖a‖ := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
  simpa only [Metric.mem_closedBall, dist_zero_right] using mul_pow_mem_closedBall hq k

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]

/-- Summability of the Jackson series when $\lVert q \rVert < 1$ and `f` is continuous on the
closed ball `Metric.closedBall 0 ‖a‖` over a proper nontrivially normed field `𝕜`. -/
theorem summable_pow_mul_of_continuousOn {q : 𝕜} (hq : ‖q‖ < 1)
    {f : 𝕜 → 𝕜} {a : 𝕜} (hf : ContinuousOn f (Metric.closedBall 0 ‖a‖)) :
    Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : 𝕜) ‖a‖).exists_bound_of_continuousOn hf
  exact summable_pow_mul_of_norm_le (f := f) hq fun k ↦ hM _ (mul_pow_mem_closedBall hq k)

/-- Bilateral summability of the symmetric Jackson integral when $\lVert q \rVert < 1$ and `f` is
continuous on `Metric.closedBall 0 ‖a‖` over a proper nontrivially normed field `𝕜`. -/
theorem symmetricJacksonIntegral_summable_of_continuousOn {q : 𝕜} (hq : ‖q‖ < 1)
    {f : 𝕜 → 𝕜} {a : 𝕜} (hf : ContinuousOn f (Metric.closedBall 0 ‖a‖)) :
    Summable (fun n : ℕ ↦ q ^ n * f (a * q ^ n)) ∧
      Summable (fun n : ℕ ↦ q ^ n * f (-(a * q ^ n))) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : 𝕜) ‖a‖).exists_bound_of_continuousOn hf
  refine ⟨summable_pow_mul_of_norm_le (f := f) hq fun k ↦ hM _ (mul_pow_mem_closedBall hq k),
    summable_pow_mul_neg_of_norm_le (f := f) hq fun k ↦
      hM _ (neg_mul_pow_mem_closedBall hq k)⟩

/-- Additivity of `QCalculus.symmetricJacksonIntegral` for functions continuous on
`Metric.closedBall 0 ‖a‖` when $\lVert q \rVert < 1$. -/
theorem symmetricJacksonIntegral_add_of_continuousOn {q : 𝕜} (hq : ‖q‖ < 1)
    {f g : 𝕜 → 𝕜} {a : 𝕜} (hf : ContinuousOn f (Metric.closedBall 0 ‖a‖))
    (hg : ContinuousOn g (Metric.closedBall 0 ‖a‖)) :
    symmetricJacksonIntegral q (fun x ↦ f x + g x) a =
      symmetricJacksonIntegral q f a + symmetricJacksonIntegral q g a := by
  obtain ⟨hf1, hf2⟩ := symmetricJacksonIntegral_summable_of_continuousOn hq hf
  obtain ⟨hg1, hg2⟩ := symmetricJacksonIntegral_summable_of_continuousOn hq hg
  exact symmetricJacksonIntegral_add q a hf1 hf2 hg1 hg2

/-- Subtractivity of `QCalculus.symmetricJacksonIntegral` for functions continuous on
`Metric.closedBall 0 ‖a‖` when $\lVert q \rVert < 1$. -/
theorem symmetricJacksonIntegral_sub_of_continuousOn {q : 𝕜} (hq : ‖q‖ < 1)
    {f g : 𝕜 → 𝕜} {a : 𝕜} (hf : ContinuousOn f (Metric.closedBall 0 ‖a‖))
    (hg : ContinuousOn g (Metric.closedBall 0 ‖a‖)) :
    symmetricJacksonIntegral q (fun x ↦ f x - g x) a =
      symmetricJacksonIntegral q f a - symmetricJacksonIntegral q g a := by
  obtain ⟨hf1, hf2⟩ := symmetricJacksonIntegral_summable_of_continuousOn hq hf
  obtain ⟨hg1, hg2⟩ := symmetricJacksonIntegral_summable_of_continuousOn hq hg
  exact symmetricJacksonIntegral_sub q a hf1 hf2 hg1 hg2

/-- Finite-sum linearity of `QCalculus.symmetricJacksonIntegral` for functions continuous on
`Metric.closedBall 0 ‖a‖` when $\lVert q \rVert < 1$. -/
theorem symmetricJacksonIntegral_finset_sum_of_continuousOn {ι : Type*} (s : Finset ι)
    {q : 𝕜} (hq : ‖q‖ < 1) (f : ι → 𝕜 → 𝕜) {a : 𝕜}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Metric.closedBall 0 ‖a‖)) :
    symmetricJacksonIntegral q (fun x ↦ ∑ i ∈ s, f i x) a =
      ∑ i ∈ s, symmetricJacksonIntegral q (f i) a :=
  symmetricJacksonIntegral_finset_sum s q f a
    (fun i hi ↦ (symmetricJacksonIntegral_summable_of_continuousOn hq (hf i hi)).1)
    (fun i hi ↦ (symmetricJacksonIntegral_summable_of_continuousOn hq (hf i hi)).2)

/-- Forward $q$-shift law for `QCalculus.symmetricJacksonIntegral` when $\lVert q \rVert < 1$ and
`f` is continuous on `Metric.closedBall 0 ‖a‖`. -/
theorem mul_symmetricJacksonIntegral_comp_mul_of_continuousOn {q : 𝕜} (hq : ‖q‖ < 1)
    {f : 𝕜 → 𝕜} {a : 𝕜} (hf : ContinuousOn f (Metric.closedBall 0 ‖a‖)) :
    q * symmetricJacksonIntegral q (fun x ↦ f (q * x)) a =
      symmetricJacksonIntegral q f a - (1 - q) * a * (f a + f (-a)) := by
  obtain ⟨hs1, hs2⟩ := symmetricJacksonIntegral_summable_of_continuousOn hq hf
  exact mul_symmetricJacksonIntegral_comp_mul q f a hs1 hs2

end ContinuousOn

end SummabilityAndBounds

/-! ### Geometric series with remainder and symmetric Jackson Cauchy transforms -/

section CauchyTransform

/-- Finite geometric series expansion with remainder for $(z - x)^{-1}$ in any field `K`:
$(z - x)^{-1} = \sum_{k=0}^{l} \frac{x^k}{z^{k+1}} + \frac{x^{l+1}}{z^{l+1}(z - x)}$. -/
theorem inv_sub_eq_sum_range_add {K : Type*} [Field K] {x z : K} (hz : z ≠ 0)
    (hzx : z ≠ x) (l : ℕ) :
    (z - x)⁻¹ =
      (∑ k ∈ Finset.range (l + 1), x ^ k / z ^ (k + 1)) +
        x ^ (l + 1) / (z ^ (l + 1) * (z - x)) := by
  have hzx' : z - x ≠ 0 := sub_ne_zero.mpr hzx
  induction l with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one]
    field_simp [hz, hzx']
    ring
  | succ l ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : x ^ (l + 1) / z ^ (l + 1 + 1) +
          x ^ (l + 1 + 1) / (z ^ (l + 1 + 1) * (z - x)) =
        x ^ (l + 1) / (z ^ (l + 1) * (z - x)) := by
      have hzpow : z ^ (l + 1) ≠ 0 := pow_ne_zero (l + 1) hz
      rw [pow_succ x (l + 1), pow_succ z (l + 1)]
      field_simp [hz, hzpow, hzx']
      ring
    rw [hstep, ih]

section BasicCauchy

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The symmetric Jackson Cauchy transform
$\mathcal{C}_q[w; a](z) = \int_{-a}^a \frac{w(x)}{z - x}\,d_q x$. -/
noncomputable def symmetricJacksonCauchyTransform (q : 𝕜) (w : 𝕜 → 𝕜) (a z : 𝕜) : 𝕜 :=
  symmetricJacksonIntegral q (fun x ↦ w x / (z - x)) a

/-- Function-level defining formula for `QCalculus.symmetricJacksonCauchyTransform`. -/
theorem symmetricJacksonCauchyTransform_def (q : 𝕜) (w : 𝕜 → 𝕜) (a : 𝕜) :
    symmetricJacksonCauchyTransform q w a =
      fun z ↦ symmetricJacksonIntegral q (fun x ↦ w x / (z - x)) a := rfl

@[simp, grind =] theorem symmetricJacksonCauchyTransform_apply (q : 𝕜) (w : 𝕜 → 𝕜)
    (a z : 𝕜) :
    symmetricJacksonCauchyTransform q w a z =
      symmetricJacksonIntegral q (fun x ↦ w x / (z - x)) a := rfl

/-- Vanishing of `QCalculus.symmetricJacksonCauchyTransform` at `a = 0`. -/
theorem symmetricJacksonCauchyTransform_zero_right (q : 𝕜) (w : 𝕜 → 𝕜) (z : 𝕜) :
    symmetricJacksonCauchyTransform q w 0 z = 0 := by
  simp [symmetricJacksonIntegral_zero_right]

/-- Vanishing of `QCalculus.symmetricJacksonCauchyTransform` at `q = 1`. -/
theorem symmetricJacksonCauchyTransform_one_left (w : 𝕜 → 𝕜) (a z : 𝕜) :
    symmetricJacksonCauchyTransform 1 w a z = 0 := by
  simp [symmetricJacksonIntegral_one_left]

/-- Split bilateral series representation of `QCalculus.symmetricJacksonCauchyTransform` as the
sum of its positive-lattice and negative-lattice series. -/
theorem symmetricJacksonCauchyTransform_eq_tsum_add (q : 𝕜) (w : 𝕜 → 𝕜) (a z : 𝕜) :
    symmetricJacksonCauchyTransform q w a z =
      (1 - q) * a * ∑' k : ℕ, q ^ k * (w (a * q ^ k) / (z - a * q ^ k)) +
        (1 - q) * a * ∑' k : ℕ, q ^ k * (w (-(a * q ^ k)) / (z + a * q ^ k)) := by
  rw [symmetricJacksonCauchyTransform_apply, symmetricJacksonIntegral_def, jacksonIntegral_def,
    jacksonIntegral_def]
  simp only [sub_neg_eq_add]

/-- Combined bilateral series evaluation of `QCalculus.symmetricJacksonCauchyTransform` under
bilateral summability. -/
theorem symmetricJacksonCauchyTransform_eq_tsum (q : 𝕜) (w : 𝕜 → 𝕜) (a z : 𝕜)
    (hs1 : Summable fun k : ℕ ↦ q ^ k * (w (a * q ^ k) / (z - a * q ^ k)))
    (hs2 : Summable fun k : ℕ ↦ q ^ k * (w (-(a * q ^ k)) / (z + a * q ^ k))) :
    symmetricJacksonCauchyTransform q w a z =
      (1 - q) * a * ∑' k : ℕ,
        q ^ k * (w (a * q ^ k) / (z - a * q ^ k) + w (-(a * q ^ k)) / (z + a * q ^ k)) := by
  rw [symmetricJacksonCauchyTransform_eq_tsum_add, ← mul_add, ← hs1.tsum_add hs2]
  refine congrArg ((1 - q) * a * ·) (tsum_congr fun k ↦ by ring)

end BasicCauchy

section HolomorphyAndMoments

private lemma exists_ball_dist_nodes_ge {𝕜 : Type*} [NormedField 𝕜]
    {q a z₀ : 𝕜} (hq : ‖q‖ < 1) (hz₀ : z₀ ≠ 0)
    (hz_nodes : ∀ k : ℕ, z₀ ≠ a * q ^ k ∧ z₀ ≠ -(a * q ^ k)) :
    ∃ δ > 0, δ ≤ ‖z₀‖ / 4 ∧
      ∀ z ∈ Metric.ball z₀ δ, ∀ k : ℕ,
        δ ≤ ‖z - a * q ^ k‖ ∧ δ ≤ ‖z + a * q ^ k‖ := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ a * q ^ k) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨K, hK⟩ := hlim (‖z₀‖ / 4) (by positivity)
  have hfin : ∀ m : ℕ, ∃ δ > 0, δ ≤ ‖z₀‖ / 4 ∧
      ∀ k < m, δ ≤ ‖z₀ - a * q ^ k‖ / 2 ∧ δ ≤ ‖z₀ + a * q ^ k‖ / 2 := by
    intro m
    induction m with
    | zero => exact ⟨‖z₀‖ / 4, by positivity, le_rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    | succ m ih =>
      obtain ⟨δm, hδm_pos, hδm_le, hm⟩ := ih
      have hm1 : 0 < ‖z₀ - a * q ^ m‖ / 2 :=
        half_pos (norm_sub_pos_iff.mpr (hz_nodes m).1)
      have hm2 : 0 < ‖z₀ + a * q ^ m‖ / 2 :=
        half_pos (norm_pos_iff.mpr (by
          rw [← sub_neg_eq_add]
          exact sub_ne_zero.mpr (hz_nodes m).2))
      refine ⟨min δm (min (‖z₀ - a * q ^ m‖ / 2) (‖z₀ + a * q ^ m‖ / 2)),
        lt_min hδm_pos (lt_min hm1 hm2), (min_le_left _ _).trans hδm_le, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ⟨(min_le_left _ _).trans (hm k hlt).1, (min_le_left _ _).trans (hm k hlt).2⟩
      · exact ⟨(min_le_right _ _).trans (min_le_left _ _),
          (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨δ, hδ_pos, hδ_le, hδ_fin⟩ := hfin K
  refine ⟨δ, hδ_pos, hδ_le, fun z hz k ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  by_cases hk : k < K
  · obtain ⟨h1, h2⟩ := hδ_fin k hk
    have htri1 : ‖z₀ - a * q ^ k‖ ≤ ‖z - a * q ^ k‖ + ‖z - z₀‖ := by
      calc ‖z₀ - a * q ^ k‖ = ‖(z - a * q ^ k) - (z - z₀)‖ := by ring_nf
        _ ≤ ‖z - a * q ^ k‖ + ‖z - z₀‖ := norm_sub_le _ _
    have htri2 : ‖z₀ + a * q ^ k‖ ≤ ‖z + a * q ^ k‖ + ‖z - z₀‖ := by
      calc ‖z₀ + a * q ^ k‖ = ‖(z + a * q ^ k) - (z - z₀)‖ := by ring_nf
        _ ≤ ‖z + a * q ^ k‖ + ‖z - z₀‖ := norm_sub_le _ _
    exact ⟨by linarith, by linarith⟩
  · have hKk : K ≤ k := Nat.le_of_not_lt hk
    have haqk : ‖a * q ^ k‖ < ‖z₀‖ / 4 := by
      simpa only [dist_zero_right] using hK k hKk
    have htri1 : ‖z₀‖ ≤ ‖z - a * q ^ k‖ + ‖z - z₀‖ + ‖a * q ^ k‖ := by
      have hsub : ‖z₀ - a * q ^ k‖ ≤ ‖z - a * q ^ k‖ + ‖z - z₀‖ := by
        calc ‖z₀ - a * q ^ k‖ = ‖(z - a * q ^ k) - (z - z₀)‖ := by ring_nf
          _ ≤ ‖z - a * q ^ k‖ + ‖z - z₀‖ := norm_sub_le _ _
      have h0 : ‖z₀‖ ≤ ‖z₀ - a * q ^ k‖ + ‖a * q ^ k‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z₀ - a * q ^ k) (a * q ^ k)
      linarith
    have htri2 : ‖z₀‖ ≤ ‖z + a * q ^ k‖ + ‖z - z₀‖ + ‖a * q ^ k‖ := by
      have hadd : ‖z₀ + a * q ^ k‖ ≤ ‖z + a * q ^ k‖ + ‖z - z₀‖ := by
        calc ‖z₀ + a * q ^ k‖ = ‖(z + a * q ^ k) - (z - z₀)‖ := by ring_nf
          _ ≤ ‖z + a * q ^ k‖ + ‖z - z₀‖ := norm_sub_le _ _
      have h0 : ‖z₀‖ ≤ ‖z₀ + a * q ^ k‖ + ‖a * q ^ k‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (z₀ + a * q ^ k) (a * q ^ k)
      linarith
    exact ⟨by linarith, by linarith⟩

private lemma exists_dist_nodes_ge {𝕜 : Type*} [NormedField 𝕜]
    {q a z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0)
    (hz_nodes : ∀ k : ℕ, z ≠ a * q ^ k ∧ z ≠ -(a * q ^ k)) :
    ∃ δ > 0, ∀ k : ℕ, δ ≤ ‖z - a * q ^ k‖ ∧ δ ≤ ‖z + a * q ^ k‖ := by
  obtain ⟨δ, hδ_pos, _, hδ_bound⟩ := exists_ball_dist_nodes_ge hq hz hz_nodes
  exact ⟨δ, hδ_pos, hδ_bound z (Metric.mem_ball_self hδ_pos)⟩

private lemma isOpen_compl_qNodes (q a : ℂ) (hq : ‖q‖ < 1) :
    IsOpen {z : ℂ | z ≠ 0 ∧ ∀ k : ℕ, z ≠ a * q ^ k ∧ z ≠ -(a * q ^ k)} := by
  rw [Metric.isOpen_iff]
  intro z₀ hz₀
  obtain ⟨δ, hδ_pos, hδ_le, hδ_bound⟩ := exists_ball_dist_nodes_ge hq hz₀.1 hz₀.2
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  have hzn := hδ_bound z hz
  have hz_norm : 0 < ‖z‖ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz0 : ‖z₀‖ ≤ ‖z‖ + ‖z - z₀‖ := by
      simpa only [add_sub_cancel, norm_sub_rev] using norm_add_le z (z₀ - z)
    linarith [norm_pos_iff.mpr hz₀.1]
  refine ⟨norm_pos_iff.mp hz_norm, fun k ↦ ⟨?_, ?_⟩⟩
  · exact sub_ne_zero.mp (norm_pos_iff.mp (hδ_pos.trans_le (hzn k).1))
  · exact sub_ne_zero.mp (by
      rw [sub_neg_eq_add]
      exact norm_pos_iff.mp (hδ_pos.trans_le (hzn k).2))

private lemma differentiableOn_qCauchyBranch {q : ℂ} (hq : ‖q‖ < 1) {B : Set ℂ}
    (hB : IsOpen B) {s : ℕ → ℂ} {c : ℕ → ℂ} {M δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ M) (hs : ∀ z ∈ B, ∀ k : ℕ, δ ≤ ‖z - s k‖) :
    DifferentiableOn ℂ (fun z ↦ ∑' k : ℕ, q ^ k * (c k / (z - s k))) B := by
  let u : ℕ → ℝ := fun k ↦ (M / δ) * ‖q‖ ^ k
  have hu : Summable u := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (M / δ)
  refine Complex.differentiableOn_tsum_of_summable_norm hu (fun k z hz ↦ ?_) hB fun k z hz ↦ ?_
  · have hne : z - s k ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hs z hz k))
    exact ((differentiableAt_const (c k)).div
      (differentiableAt_id.sub (differentiableAt_const _)) hne).const_mul _
        |>.differentiableWithinAt
  · rw [norm_mul, norm_pow, norm_div]
    have hdiv : ‖c k‖ / ‖z - s k‖ ≤ M / δ :=
      div_le_div₀ ((norm_nonneg _).trans (hc k)) (hc k) hδ (hs z hz k)
    calc ‖q‖ ^ k * (‖c k‖ / ‖z - s k‖)
        ≤ ‖q‖ ^ k * (M / δ) := mul_le_mul_of_nonneg_left hdiv (pow_nonneg (norm_nonneg q) k)
      _ = u k := by dsimp only [u]; ring

/-- Holomorphy of `QCalculus.symmetricJacksonCauchyTransform` on
$\mathbb{C} \setminus (\{0\} \cup \{\pm a q^k : k \in \mathbb{N}\})$ when $\lVert q \rVert < 1$
and `w` is uniformly bounded on $\{\pm a q^k : k \in \mathbb{N}\}$. -/
theorem differentiableOn_symmetricJacksonCauchyTransform {q a : ℂ} (hq : ‖q‖ < 1)
    {w : ℂ → ℂ} {M : ℝ} (hw : ∀ k : ℕ, ‖w (a * q ^ k)‖ ≤ M ∧ ‖w (-(a * q ^ k))‖ ≤ M) :
    DifferentiableOn ℂ (symmetricJacksonCauchyTransform q w a)
      {z : ℂ | z ≠ 0 ∧ ∀ k : ℕ, z ≠ a * q ^ k ∧ z ≠ -(a * q ^ k)} := by
  intro z₀ hz₀
  obtain ⟨δ, hδ_pos, _, hδ_bound⟩ := exists_ball_dist_nodes_ge hq hz₀.1 hz₀.2
  have hpos_diff := differentiableOn_qCauchyBranch hq Metric.isOpen_ball hδ_pos
    (fun k ↦ (hw k).1) (fun z hz k ↦ (hδ_bound z hz k).1)
  have hneg_diff : DifferentiableOn ℂ
      (fun z ↦ ∑' k : ℕ, q ^ k * (w (-(a * q ^ k)) / (z + a * q ^ k))) (Metric.ball z₀ δ) := by
    have h := differentiableOn_qCauchyBranch hq Metric.isOpen_ball hδ_pos
      (s := fun k ↦ -(a * q ^ k)) (c := fun k ↦ w (-(a * q ^ k)))
      (fun k ↦ (hw k).2) (fun z hz k ↦ by simpa only [sub_neg_eq_add] using (hδ_bound z hz k).2)
    simpa only [sub_neg_eq_add] using h
  have hsum_diff :
      DifferentiableOn ℂ (symmetricJacksonCauchyTransform q w a) (Metric.ball z₀ δ) := by
    have heq : symmetricJacksonCauchyTransform q w a =
        fun z ↦ (1 - q) * a * ∑' k : ℕ, q ^ k * (w (a * q ^ k) / (z - a * q ^ k)) +
          (1 - q) * a * ∑' k : ℕ, q ^ k * (w (-(a * q ^ k)) / (z + a * q ^ k)) :=
      funext fun z ↦ symmetricJacksonCauchyTransform_eq_tsum_add q w a z
    rw [heq]
    exact (hpos_diff.const_mul _).add (hneg_diff.const_mul _)
  exact (hsum_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hδ_pos))).differentiableWithinAt

/-- Complex analyticity of `QCalculus.symmetricJacksonCauchyTransform` on every neighborhood in
$\mathbb{C} \setminus (\{0\} \cup \{\pm a q^k : k \in \mathbb{N}\})$ when $\lVert q \rVert < 1$
and `w` is uniformly bounded on $\{\pm a q^k : k \in \mathbb{N}\}$. -/
theorem analyticOnNhd_symmetricJacksonCauchyTransform {q a : ℂ} (hq : ‖q‖ < 1)
    {w : ℂ → ℂ} {M : ℝ} (hw : ∀ k : ℕ, ‖w (a * q ^ k)‖ ≤ M ∧ ‖w (-(a * q ^ k))‖ ≤ M) :
    AnalyticOnNhd ℂ (symmetricJacksonCauchyTransform q w a)
      {z : ℂ | z ≠ 0 ∧ ∀ k : ℕ, z ≠ a * q ^ k ∧ z ≠ -(a * q ^ k)} :=
  (differentiableOn_symmetricJacksonCauchyTransform hq hw).analyticOnNhd
    (isOpen_compl_qNodes q a hq)

private lemma norm_pow_mul_le_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜]
    {q a : 𝕜} (hq : ‖q‖ < 1) (k m : ℕ) :
    ‖a * q ^ k‖ ^ m ≤ ‖a‖ ^ m := by
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)

private lemma norm_rem_term_le {𝕜 : Type*} [NormedField 𝕜] {x z c a : 𝕜} {M δ : ℝ}
    {l : ℕ} (hM : 0 ≤ M) (hδ : 0 < δ) (hx : ‖x‖ ≤ ‖a‖) (hc : ‖c‖ ≤ M) (hzx : δ ≤ ‖z - x‖) :
    ‖x ^ (l + 1) * c / (z - x)‖ ≤ ‖a‖ ^ (l + 1) * M / δ := by
  rw [norm_div, norm_mul, norm_pow]
  have hnum : ‖x‖ ^ (l + 1) * ‖c‖ ≤ ‖a‖ ^ (l + 1) * M :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx (l + 1)) hc (norm_nonneg _)
      (pow_nonneg (norm_nonneg a) (l + 1))
  exact div_le_div₀ (by positivity) hnum hδ hzx

/-- Moment-remainder asymptotic decomposition for `QCalculus.symmetricJacksonCauchyTransform` over
any complete normed field `𝕜`:
$\mathcal{C}_q[w; a](z) = \sum_{k=0}^{l} \frac{\int_{-a}^a x^k w(x)\,d_q x}{z^{k+1}} +
z^{-(l+1)} \mathcal{C}_q[x^{l+1} w(x); a](z)$. -/
theorem symmetricJacksonCauchyTransform_eq_sum_moments_add {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q a z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0)
    (hz_nodes : ∀ k : ℕ, z ≠ a * q ^ k ∧ z ≠ -(a * q ^ k))
    {w : 𝕜 → 𝕜} {M : ℝ} (hw : ∀ k : ℕ, ‖w (a * q ^ k)‖ ≤ M ∧ ‖w (-(a * q ^ k))‖ ≤ M)
    (l : ℕ) :
    symmetricJacksonCauchyTransform q w a z =
      (∑ k ∈ Finset.range (l + 1),
        symmetricJacksonIntegral q (fun x ↦ x ^ k * w x) a / z ^ (k + 1)) +
      symmetricJacksonCauchyTransform q (fun x ↦ x ^ (l + 1) * w x) a z / z ^ (l + 1) := by
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := exists_dist_nodes_ge hq hz hz_nodes
  have hM : 0 ≤ M := (norm_nonneg _).trans (hw 0).1
  have ha_le : ∀ k : ℕ, ‖a * q ^ k‖ ≤ ‖a‖ := fun k ↦ by
    simpa only [pow_one] using norm_pow_mul_le_of_norm_lt_one hq k 1
  have hpow_sum1 : ∀ k : ℕ, Summable fun n : ℕ ↦ q ^ n * ((a * q ^ n) ^ k * w (a * q ^ n)) :=
    fun k ↦ summable_pow_mul_of_norm_le (f := fun x ↦ x ^ k * w x) hq (M := ‖a‖ ^ k * M)
      fun n ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul (norm_pow_mul_le_of_norm_lt_one hq n k) (hw n).1 (norm_nonneg _)
          (pow_nonneg (norm_nonneg a) k)
  have hpow_sum2 : ∀ k : ℕ,
      Summable fun n : ℕ ↦ q ^ n * ((-(a * q ^ n)) ^ k * w (-(a * q ^ n))) :=
    fun k ↦ summable_pow_mul_neg_of_norm_le (f := fun x ↦ x ^ k * w x) hq (M := ‖a‖ ^ k * M)
      fun n ↦ by
        rw [norm_mul, norm_pow, norm_neg]
        exact mul_le_mul (norm_pow_mul_le_of_norm_lt_one hq n k) (hw n).2 (norm_nonneg _)
          (pow_nonneg (norm_nonneg a) k)
  have hdiv_sum1 : ∀ k : ℕ,
      Summable fun n : ℕ ↦ q ^ n * ((a * q ^ n) ^ k * w (a * q ^ n) / z ^ (k + 1)) :=
    fun k ↦ ((hpow_sum1 k).div_const (z ^ (k + 1))).congr fun n ↦ by ring
  have hdiv_sum2 : ∀ k : ℕ,
      Summable fun n : ℕ ↦ q ^ n * ((-(a * q ^ n)) ^ k * w (-(a * q ^ n)) / z ^ (k + 1)) :=
    fun k ↦ ((hpow_sum2 k).div_const (z ^ (k + 1))).congr fun n ↦ by ring
  have hrem_sum1 :
      Summable fun n : ℕ ↦
        q ^ n * ((a * q ^ n) ^ (l + 1) * w (a * q ^ n) / (z ^ (l + 1) * (z - a * q ^ n))) := by
    refine summable_pow_mul_of_norm_le
        (f := fun x ↦ x ^ (l + 1) * w x / (z ^ (l + 1) * (z - x))) hq
        (M := ‖a‖ ^ (l + 1) * M / (‖z‖ ^ (l + 1) * δ)) fun n ↦ ?_
    rw [← div_div, div_right_comm, norm_div, norm_pow, mul_comm (‖z‖ ^ (l + 1)) δ, ← div_div]
    exact div_le_div_of_nonneg_right
      (norm_rem_term_le hM hδ_pos (ha_le n) (hw n).1 (hδ_bound n).1)
      (pow_nonneg (norm_nonneg z) (l + 1))
  have hrem_sum2 :
      Summable fun n : ℕ ↦
        q ^ n *
          ((-(a * q ^ n)) ^ (l + 1) * w (-(a * q ^ n)) / (z ^ (l + 1) * (z - -(a * q ^ n)))) := by
    refine summable_pow_mul_neg_of_norm_le
        (f := fun x ↦ x ^ (l + 1) * w x / (z ^ (l + 1) * (z - x))) hq
        (M := ‖a‖ ^ (l + 1) * M / (‖z‖ ^ (l + 1) * δ)) fun n ↦ ?_
    rw [← div_div, div_right_comm, norm_div, norm_pow, mul_comm (‖z‖ ^ (l + 1)) δ, ← div_div]
    exact div_le_div_of_nonneg_right
      (norm_rem_term_le hM hδ_pos (by rw [norm_neg]; exact ha_le n) (hw n).2
        (by rw [sub_neg_eq_add]; exact (hδ_bound n).2))
      (pow_nonneg (norm_nonneg z) (l + 1))
  have hfin_sum1 : Summable fun n : ℕ ↦
      q ^ n * ∑ k ∈ Finset.range (l + 1), (a * q ^ n) ^ k * w (a * q ^ n) / z ^ (k + 1) := by
    simp_rw [Finset.mul_sum]; exact summable_sum fun k _ ↦ hdiv_sum1 k
  have hfin_sum2 : Summable fun n : ℕ ↦
      q ^ n * ∑ k ∈ Finset.range (l + 1), (-(a * q ^ n)) ^ k * w (-(a * q ^ n)) / z ^ (k + 1) := by
    simp_rw [Finset.mul_sum]; exact summable_sum fun k _ ↦ hdiv_sum2 k
  have hcongr : symmetricJacksonCauchyTransform q w a z =
      symmetricJacksonIntegral q
        (fun x ↦ (∑ k ∈ Finset.range (l + 1), x ^ k * w x / z ^ (k + 1)) +
          x ^ (l + 1) * w x / (z ^ (l + 1) * (z - x))) a := by
    rw [symmetricJacksonCauchyTransform_apply]
    refine symmetricJacksonIntegral_congr q a (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [div_eq_mul_inv, inv_sub_eq_sum_range_add hz (hz_nodes n).1 l, mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
    · rw [div_eq_mul_inv, inv_sub_eq_sum_range_add hz (hz_nodes n).2 l, mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
  rw [hcongr,
    symmetricJacksonIntegral_add q
      (f := fun x ↦ ∑ k ∈ Finset.range (l + 1), x ^ k * w x / z ^ (k + 1))
      (g := fun x ↦ x ^ (l + 1) * w x / (z ^ (l + 1) * (z - x)))
      a hfin_sum1 hfin_sum2 hrem_sum1 hrem_sum2,
    symmetricJacksonIntegral_finset_sum (Finset.range (l + 1)) q
      (fun k x ↦ x ^ k * w x / z ^ (k + 1)) a (fun k _ ↦ hdiv_sum1 k) (fun k _ ↦ hdiv_sum2 k)]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun x ↦ x ^ k * w x / z ^ (k + 1)) = fun x ↦ (z ^ (k + 1))⁻¹ * (x ^ k * w x) from
      funext fun x ↦ by ring, symmetricJacksonIntegral_const_mul, div_eq_inv_mul]
  · rw [symmetricJacksonCauchyTransform_apply,
      show (fun x ↦ x ^ (l + 1) * w x / (z ^ (l + 1) * (z - x))) =
        fun x ↦ (z ^ (l + 1))⁻¹ * (x ^ (l + 1) * w x / (z - x)) from
      funext fun x ↦ by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring,
      symmetricJacksonIntegral_const_mul, div_eq_inv_mul]

/-- Cobounded asymptotic remainder bound at infinity:
$\mathcal{C}_q[w; a](z) - \sum_{k=0}^{l} \frac{\int_{-a}^a x^k w(x)\,d_q x}{z^{k+1}} =
O(\lVert z \rVert^{-(l+2)})$ as $\lVert z \rVert \to \infty$. -/
theorem isBigO_symmetricJacksonCauchyTransform_sub_moments {q a : ℂ} (hq : ‖q‖ < 1)
    {w : ℂ → ℂ} {M : ℝ} (hw : ∀ k : ℕ, ‖w (a * q ^ k)‖ ≤ M ∧ ‖w (-(a * q ^ k))‖ ≤ M)
    (l : ℕ) :
    (fun z : ℂ ↦ symmetricJacksonCauchyTransform q w a z -
        ∑ k ∈ Finset.range (l + 1),
          symmetricJacksonIntegral q (fun x ↦ x ^ k * w x) a / z ^ (k + 1))
      =O[Bornology.cobounded ℂ] fun z ↦ ‖z‖⁻¹ ^ (l + 2) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hw 0).1
  let R : ℝ := max (2 * ‖a‖) 1
  let C : ℝ := 2 * ‖1 - q‖ * ‖a‖ * (2 * ‖a‖ ^ (l + 1) * M) / (1 - ‖q‖)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop R] with z hzR
  have hz_ge1 : 1 ≤ ‖z‖ := (le_max_right (2 * ‖a‖) 1).trans hzR
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz_ge1
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hz_ge2a : 2 * ‖a‖ ≤ ‖z‖ := (le_max_left (2 * ‖a‖) 1).trans hzR
  have ha_le : ∀ k : ℕ, ‖a * q ^ k‖ ≤ ‖a‖ := fun k ↦ by
    simpa only [pow_one] using norm_pow_mul_le_of_norm_lt_one hq k 1
  have ha_lt_z : ∀ k : ℕ, ‖a * q ^ k‖ < ‖z‖ := fun k ↦ by
    by_cases ha : a = 0
    · subst ha; simpa using hz_pos
    · exact (ha_le k).trans_lt (by linarith [norm_pos_iff.mpr ha])
  have hz_nodes : ∀ k : ℕ, z ≠ a * q ^ k ∧ z ≠ -(a * q ^ k) := fun k ↦
    ⟨fun h ↦ (ha_lt_z k).ne (by rw [h]), fun h ↦ by
      have h1 := ha_lt_z k; rw [h, norm_neg] at h1; exact lt_irrefl _ h1⟩
  rw [symmetricJacksonCauchyTransform_eq_sum_moments_add hq hz0 hz_nodes hw l,
    add_sub_cancel_left]
  have hrem_bound : ∀ k : ℕ,
      ‖(a * q ^ k) ^ (l + 1) * w (a * q ^ k) / (z - a * q ^ k)‖ ≤
        (2 * ‖a‖ ^ (l + 1) * M) * ‖z‖⁻¹ ∧
      ‖(-(a * q ^ k)) ^ (l + 1) * w (-(a * q ^ k)) / (z - -(a * q ^ k))‖ ≤
        (2 * ‖a‖ ^ (l + 1) * M) * ‖z‖⁻¹ := fun k ↦ by
    have hden_pos : ‖z‖ / 2 ≤ ‖z - a * q ^ k‖ := by
      have h1 := norm_sub_norm_le z (a * q ^ k); linarith [ha_le k]
    have hden_neg : ‖z‖ / 2 ≤ ‖z - -(a * q ^ k)‖ := by
      have h1 := norm_sub_norm_le z (-(a * q ^ k)); rw [norm_neg] at h1; linarith [ha_le k]
    have hrewrite : ‖a‖ ^ (l + 1) * M / (‖z‖ / 2) = (2 * ‖a‖ ^ (l + 1) * M) * ‖z‖⁻¹ := by
      rw [div_eq_mul_inv, inv_div]; ring
    refine ⟨(norm_rem_term_le hM (half_pos hz_pos) (ha_le k) (hw k).1 hden_pos).trans_eq hrewrite,
      (norm_rem_term_le hM (half_pos hz_pos) (by rw [norm_neg]; exact ha_le k)
        (hw k).2 hden_neg).trans_eq hrewrite⟩
  have hint_bound := norm_symmetricJacksonIntegral_le hq
    (f := fun x ↦ x ^ (l + 1) * w x / (z - x)) (a := a) hrem_bound
  rw [symmetricJacksonCauchyTransform_apply, norm_div, norm_pow,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹ ^ (l + 2))]
  calc ‖symmetricJacksonIntegral q (fun x ↦ x ^ (l + 1) * w x / (z - x)) a‖ / ‖z‖ ^ (l + 1)
      ≤ (2 * ‖1 - q‖ * ‖a‖ * ((2 * ‖a‖ ^ (l + 1) * M) * ‖z‖⁻¹) / (1 - ‖q‖)) /
          ‖z‖ ^ (l + 1) :=
        div_le_div_of_nonneg_right hint_bound (pow_nonneg (norm_nonneg z) (l + 1))
    _ = C * ‖z‖⁻¹ ^ (l + 2) := by
        dsimp only [C]
        rw [show l + 2 = (l + 1) + 1 by omega, pow_succ, inv_pow, div_eq_mul_inv]
        ring

end HolomorphyAndMoments

end CauchyTransform

/-! ### Jackson $q$-derivatives of Cauchy kernels and symmetric Jackson Cauchy transforms -/

section QDerivCauchy

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Jackson $q$-derivative of the Cauchy kernel $w \mapsto (y - w)^{-1}$:
$D_q\big(w \mapsto (y - w)^{-1}\big)(z) = \frac{1}{(y - z)(y - q z)}$. -/
theorem qDeriv_inv_sub_left {q : 𝕜} (hq : q ≠ 1) (y : 𝕜) {z : 𝕜} (hz : z ≠ 0)
    (hyz : y ≠ z) (hyqz : y ≠ q * z) :
    qDeriv q (fun w ↦ (y - w)⁻¹) z = ((y - z) * (y - q * z))⁻¹ := by
  have h1q : (1 - q) * z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq.symm) hz
  have hyz' : y - z ≠ 0 := sub_ne_zero.mpr hyz
  have hyqz' : y - q * z ≠ 0 := sub_ne_zero.mpr hyqz
  rw [qDeriv_of_ne_zero hz, inv_eq_one_div ((y - z) * (y - q * z)),
    div_eq_div_iff h1q (mul_ne_zero hyz' hyqz'), sub_mul, inv_mul_cancel_left₀ hyz',
    mul_left_comm _ (y - z), inv_mul_cancel₀ hyqz']
  ring

/-- Partial-fraction split form of the Jackson $q$-derivative of $(y - w)^{-1}$ for $y \ne 0$:
$D_q\big(w \mapsto (y - w)^{-1}\big)(z) =
\frac{q}{y (q - 1)(y - q z)} - \frac{1}{y (q - 1)(y - z)}$. -/
theorem qDeriv_inv_sub_left_split {q : 𝕜} (hq : q ≠ 1) {y z : 𝕜} (hy : y ≠ 0)
    (hz : z ≠ 0) (hyz : y ≠ z) (hyqz : y ≠ q * z) :
    qDeriv q (fun w ↦ (y - w)⁻¹) z =
      q / (y * (q - 1) * (y - q * z)) - 1 / (y * (q - 1) * (y - z)) := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have hyz' : y - z ≠ 0 := sub_ne_zero.mpr hyz
  have hyqz' : y - q * z ≠ 0 := sub_ne_zero.mpr hyqz
  have hden1 : y * (q - 1) * (y - q * z) ≠ 0 := mul_ne_zero (mul_ne_zero hy hq1) hyqz'
  have hden2 : y * (q - 1) * (y - z) ≠ 0 := mul_ne_zero (mul_ne_zero hy hq1) hyz'
  rw [qDeriv_inv_sub_left hq y hz hyz hyqz, inv_eq_one_div, div_sub_div _ _ hden1 hden2,
    div_eq_div_iff (mul_ne_zero hyz' hyqz') (mul_ne_zero hden1 hden2)]
  ring

private lemma qDeriv_cauchy_term_congr {q z y c : 𝕜} (hq₁ : q ≠ 1) (hz : z ≠ 0)
    (hyz : y ≠ z) (hyqz : y ≠ q * z) :
    ((1 - q) * z)⁻¹ * (c / (y - z) - c / (y - q * z)) = c / ((y - z) * (y - q * z)) := by
  have hk1 : y - z ≠ 0 := sub_ne_zero.mpr hyz
  have hk2 : y - q * z ≠ 0 := sub_ne_zero.mpr hyqz
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.symm
  rw [div_sub_div _ _ hk1 hk2, ← div_eq_inv_mul, div_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hk1 hk2) (mul_ne_zero h1q hz))
      (mul_ne_zero hk1 hk2)]
  ring

/-- Jackson $q$-derivative of the negated symmetric Jackson Cauchy transform
$S_q[g; a](z) = \int_{-a}^a \frac{g(y)}{y - z}\,d_q y$ for $\lVert q \rVert < 1$,
$q \ne 0, 1$, $z \ne 0$, $z, q z \notin \{\pm a q^k\}$, and uniformly bounded `g` on the nodes:
$(D_q S_q[g; a])(z) = \int_{-a}^a \frac{g(y)}{(y - z)(y - q z)}\,d_q y$. -/
theorem qDeriv_symmetricJacksonCauchyTransform_neg [CompleteSpace 𝕜]
    {q a z : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (hz : z ≠ 0)
    (hz_nodes : ∀ k : ℕ, z ≠ a * q ^ k ∧ z ≠ -(a * q ^ k))
    (hqz_nodes : ∀ k : ℕ, q * z ≠ a * q ^ k ∧ q * z ≠ -(a * q ^ k))
    {g : 𝕜 → 𝕜} {M : ℝ} (hg : ∀ k : ℕ, ‖g (a * q ^ k)‖ ≤ M ∧ ‖g (-(a * q ^ k))‖ ≤ M) :
    qDeriv q (fun w ↦ symmetricJacksonIntegral q (fun y ↦ g y / (y - w)) a) z =
      symmetricJacksonIntegral q (fun y ↦ g y / ((y - z) * (y - q * z))) a := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_dist_nodes_ge hq hz hz_nodes
  have hqz : q * z ≠ 0 := mul_ne_zero hq₀ hz
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_dist_nodes_ge hq hqz hqz_nodes
  have hs_z1 : Summable fun k : ℕ ↦ q ^ k * (g (a * q ^ k) / (a * q ^ k - z)) := by
    refine summable_pow_mul_of_norm_le (f := fun y ↦ g y / (y - z)) hq (M := M / δ₁) fun k ↦ ?_
    rw [norm_div, norm_sub_rev]
    exact div_le_div₀ ((norm_nonneg _).trans (hg k).1) (hg k).1 hδ₁_pos (hδ₁ k).1
  have hs_z2 : Summable fun k : ℕ ↦ q ^ k * (g (-(a * q ^ k)) / (-(a * q ^ k) - z)) := by
    refine summable_pow_mul_neg_of_norm_le (f := fun y ↦ g y / (y - z)) hq (M := M / δ₁)
      fun k ↦ ?_
    rw [norm_div, norm_sub_rev, sub_neg_eq_add]
    exact div_le_div₀ ((norm_nonneg _).trans (hg k).2) (hg k).2 hδ₁_pos (hδ₁ k).2
  have hs_qz1 : Summable fun k : ℕ ↦ q ^ k * (g (a * q ^ k) / (a * q ^ k - q * z)) := by
    refine summable_pow_mul_of_norm_le (f := fun y ↦ g y / (y - q * z)) hq
      (M := M / δ₂) fun k ↦ ?_
    rw [norm_div, norm_sub_rev]
    exact div_le_div₀ ((norm_nonneg _).trans (hg k).1) (hg k).1 hδ₂_pos (hδ₂ k).1
  have hs_qz2 :
      Summable fun k : ℕ ↦ q ^ k * (g (-(a * q ^ k)) / (-(a * q ^ k) - q * z)) := by
    refine summable_pow_mul_neg_of_norm_le (f := fun y ↦ g y / (y - q * z)) hq
      (M := M / δ₂) fun k ↦ ?_
    rw [norm_div, norm_sub_rev, sub_neg_eq_add]
    exact div_le_div₀ ((norm_nonneg _).trans (hg k).2) (hg k).2 hδ₂_pos (hδ₂ k).2
  rw [qDeriv_of_ne_zero hz, div_eq_inv_mul,
    ← symmetricJacksonIntegral_sub q (f := fun y ↦ g y / (y - z))
      (g := fun y ↦ g y / (y - q * z)) a hs_z1 hs_z2 hs_qz1 hs_qz2,
    ← symmetricJacksonIntegral_const_mul]
  exact symmetricJacksonIntegral_congr q a
    (fun k ↦ qDeriv_cauchy_term_congr hq₁ hz (hz_nodes k).1.symm (hqz_nodes k).1.symm)
    (fun k ↦ qDeriv_cauchy_term_congr hq₁ hz (hz_nodes k).2.symm (hqz_nodes k).2.symm)

/-- Jackson $q$-derivative of `QCalculus.symmetricJacksonCauchyTransform`:
$D_q\big(\mathcal{C}_q[g; a]\big)(z) = -\int_{-a}^a \frac{g(y)}{(y - z)(y - q z)}\,d_q y$. -/
theorem qDeriv_symmetricJacksonCauchyTransform [CompleteSpace 𝕜]
    {q a z : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (hz : z ≠ 0)
    (hz_nodes : ∀ k : ℕ, z ≠ a * q ^ k ∧ z ≠ -(a * q ^ k))
    (hqz_nodes : ∀ k : ℕ, q * z ≠ a * q ^ k ∧ q * z ≠ -(a * q ^ k))
    {g : 𝕜 → 𝕜} {M : ℝ} (hg : ∀ k : ℕ, ‖g (a * q ^ k)‖ ≤ M ∧ ‖g (-(a * q ^ k))‖ ≤ M) :
    qDeriv q (symmetricJacksonCauchyTransform q g a) z =
      -symmetricJacksonIntegral q (fun y ↦ g y / ((y - z) * (y - q * z))) a := by
  have heq : symmetricJacksonCauchyTransform q g a =
      fun w ↦ -symmetricJacksonIntegral q (fun y ↦ g y / (y - w)) a := by
    ext w
    rw [symmetricJacksonCauchyTransform_apply, ← symmetricJacksonIntegral_neg]
    refine symmetricJacksonIntegral_congr q a (fun k ↦ ?_) (fun k ↦ ?_) <;>
      · rw [← div_neg, neg_sub]
  rw [heq, qDeriv_neg q _ hz,
    qDeriv_symmetricJacksonCauchyTransform_neg hq hq₀ hq₁ hz hz_nodes hqz_nodes hg]

end QDerivCauchy

/-! ### Concrete non-vacuity and separation witnesses at $q = 1 / 2$, $a = 1$ -/

section Witnesses

private lemma one_half_pow_lt_two (k : ℕ) : (1 / 2 : ℝ) ^ k < 2 := by
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma complex_one_half_nodes_ne {z : ℂ} (hz : 1 < ‖z‖) (k : ℕ) :
    z ≠ 1 * (1 / 2 : ℂ) ^ k ∧ z ≠ -(1 * (1 / 2 : ℂ) ^ k) := by
  have hnorm : ‖(1 : ℂ) * (1 / 2 : ℂ) ^ k‖ < ‖z‖ := by
    rw [one_mul, norm_pow]
    have h1 : ‖(1 / 2 : ℂ)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) (by norm_num)
    linarith
  exact ⟨fun h ↦ hnorm.ne (h ▸ rfl), fun h ↦ hnorm.ne (by rw [← norm_neg, ← h])⟩

/-- Sharpness witness showing the `(1 - q)` factor before `f a + f (-a)` in
`QCalculus.mul_symmetricJacksonIntegral_comp_mul` cannot be dropped: at `q = 1 / 2`, `f = 1`,
`a = 1`, `(1 / 2) * ∫_{-1}^1 1 d_{1/2} x = 1 ≠ 2 - 1 * (1 + 1) = 0`. -/
theorem not_mul_symmetricJacksonIntegral_comp_mul_without_factor :
    (1 / 2 : ℝ) *
        symmetricJacksonIntegral (1 / 2) (fun x ↦ (fun _ : ℝ ↦ (1 : ℝ)) ((1 / 2) * x)) 1 ≠
      symmetricJacksonIntegral (1 / 2) (fun _ : ℝ ↦ (1 : ℝ)) 1 -
        (1 : ℝ) * ((fun _ : ℝ ↦ (1 : ℝ)) 1 + (fun _ : ℝ ↦ (1 : ℝ)) (-1)) := by
  have hgeom : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hval : symmetricJacksonIntegral (1 / 2 : ℝ) (fun _ ↦ (1 : ℝ)) 1 = 2 := by
    rw [symmetricJacksonIntegral_even (1 / 2 : ℝ) (fun _ ↦ rfl) 1, jacksonIntegral_def]
    simp only [mul_one, hgeom]
    norm_num
  rw [show (fun x : ℝ ↦ (fun _ : ℝ ↦ (1 : ℝ)) ((1 / 2) * x)) = fun _ ↦ (1 : ℝ) from rfl, hval]
  norm_num

/-- Concrete non-vacuity witness for `QCalculus.mul_symmetricJacksonIntegral_comp_mul` and
`QCalculus.symmetricJacksonIntegral_comp_div_sub` on $f(x) = x^2$ at $q = 1 / 2$, $a = 1$:
$\int_{-1}^1 x^2\,d_{1/2} x = 8 / 7$ and $(1 / 2)\int_{-1}^1 (x / 2)^2\,d_{1/2} x = 1 / 7 =
8 / 7 - (1 / 2) \cdot 1 \cdot (1^2 + (-1)^2)$. -/
theorem symmetricJacksonIntegral_sq_shift_witness :
    symmetricJacksonIntegral (1 / 2 : ℝ) (fun x ↦ x ^ 2) 1 = 8 / 7 ∧
      (1 / 2 : ℝ) * symmetricJacksonIntegral (1 / 2) (fun x ↦ ((1 / 2 : ℝ) * x) ^ 2) 1 =
        1 / 7 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Metric.closedBall 0 ‖(1 : ℝ)‖) := by fun_prop
  have hval : symmetricJacksonIntegral (1 / 2 : ℝ) (fun x ↦ x ^ 2) 1 = 8 / 7 := by
    rw [symmetricJacksonIntegral_even (1 / 2 : ℝ) (fun x ↦ by ring) 1, jacksonIntegral_def]
    have hsum : (∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 * (1 / 2 : ℝ) ^ n) ^ 2) = 8 / 7 := by
      have hterm : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (1 * (1 / 2 : ℝ) ^ n) ^ 2) =
          fun n : ℕ ↦ (1 / 8 : ℝ) ^ n := funext fun n ↦ by
        rw [one_mul, sq, ← mul_assoc, ← mul_pow, ← mul_pow]
        norm_num
      rw [hterm, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [hsum]
    norm_num
  have hshift := mul_symmetricJacksonIntegral_comp_mul_of_continuousOn hq hcont
  rw [hval] at hshift
  norm_num at hshift
  exact ⟨hval, hshift⟩

private lemma three_sub_ne_zero_on_ball {x : ℝ} (hx : x ∈ Metric.closedBall (0 : ℝ) ‖(1 : ℝ)‖) :
    3 - x ≠ 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, norm_one] at hx
  linarith [(abs_le.mp hx).2]

private lemma three_add_ne_zero_on_ball {x : ℝ} (hx : x ∈ Metric.closedBall (0 : ℝ) ‖(1 : ℝ)‖) :
    3 + x ≠ 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, norm_one] at hx
  linarith [(abs_le.mp hx).1]

/-- Concrete non-vacuity and separation witness for `QCalculus.symmetricJacksonCauchyTransform`
at $q = 1 / 2$, $a = 1$, $w \equiv 1$: analyticity at $z = 2 \in \mathbb{C}$, strict positivity
and nonvanishing at $z = 3$, separation from the $l = 0$ moment approximation $2 / 3$, and
non-vacuity of `QCalculus.qDeriv_symmetricJacksonCauchyTransform_neg` at $z = 3$. -/
theorem symmetricJacksonCauchyTransform_witness :
    AnalyticAt ℂ (symmetricJacksonCauchyTransform (1 / 2 : ℂ) (fun _ ↦ 1) 1) 2 ∧
      0 < symmetricJacksonCauchyTransform (1 / 2 : ℝ) (fun _ ↦ 1) 1 3 ∧
      symmetricJacksonCauchyTransform (1 / 2 : ℝ) (fun _ ↦ 1) 1 3 ≠ 2 / 3 ∧
      qDeriv (1 / 2 : ℂ)
          (fun z ↦ symmetricJacksonIntegral (1 / 2 : ℂ) (fun y ↦ (1 : ℂ) / (y - z)) 1) 3 =
        symmetricJacksonIntegral (1 / 2 : ℂ)
          (fun y ↦ (1 : ℂ) / ((y - 3) * (y - (1 / 2 : ℂ) * 3))) 1 := by
  have hqC : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hwC : ∀ k : ℕ, ‖(fun _ : ℂ ↦ (1 : ℂ)) (1 * (1 / 2 : ℂ) ^ k)‖ ≤ 1 ∧
      ‖(fun _ : ℂ ↦ (1 : ℂ)) (-(1 * (1 / 2 : ℂ) ^ k))‖ ≤ 1 := fun _ ↦ by simp
  have hAna : AnalyticAt ℂ (symmetricJacksonCauchyTransform (1 / 2 : ℂ) (fun _ ↦ 1) 1) 2 :=
    analyticOnNhd_symmetricJacksonCauchyTransform hqC hwC 2
      ⟨by norm_num, complex_one_half_nodes_ne (z := 2) (by norm_num)⟩
  have h3_nodes : ∀ k : ℕ, (3 : ℝ) ≠ 1 * (1 / 2 : ℝ) ^ k ∧ (3 : ℝ) ≠ -(1 * (1 / 2 : ℝ) ^ k) :=
    fun k ↦ by
      have hk := one_half_pow_lt_two k
      have hk_nn : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
      exact ⟨by linarith, by linarith⟩
  have hpos_sum : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / (3 - 1 * (1 / 2 : ℝ) ^ k)) :=
    summable_pow_mul_of_continuousOn (q := (1 / 2 : ℝ)) (by norm_num)
      (f := fun x : ℝ ↦ 1 / (3 - x)) (a := 1)
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun _ hx ↦ three_sub_ne_zero_on_ball hx)
  have hneg_sum : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / (3 + 1 * (1 / 2 : ℝ) ^ k)) :=
    summable_pow_mul_of_continuousOn (q := (1 / 2 : ℝ)) (by norm_num)
      (f := fun x : ℝ ↦ 1 / (3 + x)) (a := 1)
      (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun _ hx ↦ three_add_ne_zero_on_ball hx)
  have hpos : 0 < symmetricJacksonCauchyTransform (1 / 2 : ℝ) (fun _ ↦ 1) 1 3 := by
    have hsplit := symmetricJacksonCauchyTransform_eq_tsum (1 / 2 : ℝ) (fun _ ↦ 1) 1 3
      hpos_sum (by simpa using hneg_sum)
    have hterm_nn : ∀ k : ℕ, 0 ≤ (1 / 2 : ℝ) ^ k *
        (1 / (3 - 1 * (1 / 2 : ℝ) ^ k) + 1 / (3 + 1 * (1 / 2 : ℝ) ^ k)) := fun k ↦ by
      have hk := one_half_pow_lt_two k
      have hk_nn : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
      have h1 : 0 < 3 - 1 * (1 / 2 : ℝ) ^ k := by linarith
      have h2 : 0 < 3 + 1 * (1 / 2 : ℝ) ^ k := by linarith
      positivity
    have hsumm : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k *
        (1 / (3 - 1 * (1 / 2 : ℝ) ^ k) + 1 / (3 + 1 * (1 / 2 : ℝ) ^ k)) :=
      (hpos_sum.add hneg_sum).congr fun k ↦ by ring
    have h0le : (3 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ 0 *
        (1 / (3 - 1 * (1 / 2 : ℝ) ^ 0) + 1 / (3 + 1 * (1 / 2 : ℝ) ^ 0)) := by norm_num
    rw [hsplit]; linarith [h0le.trans (hsumm.le_tsum 0 fun k _ ↦ hterm_nn k)]
  have hsep : symmetricJacksonCauchyTransform (1 / 2 : ℝ) (fun _ ↦ 1) 1 3 ≠ 2 / 3 := by
    have hmom := symmetricJacksonCauchyTransform_eq_sum_moments_add (q := (1 / 2 : ℝ))
      (a := 1) (z := 3) (by norm_num) (by norm_num) h3_nodes
      (w := fun _ ↦ 1) (M := 1) (fun _ ↦ ⟨by norm_num, by norm_num⟩) 0
    have h0 : symmetricJacksonIntegral (1 / 2 : ℝ) (fun x ↦ x ^ 0 * 1) 1 = 2 := by
      rw [symmetricJacksonIntegral_even (1 / 2 : ℝ) (fun _ ↦ rfl) 1, jacksonIntegral_def]
      simp only [pow_zero, mul_one]
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    rw [zero_add, Finset.range_one, Finset.sum_singleton, h0] at hmom
    simp_rw [pow_one] at hmom
    have hrem_pos : 0 < symmetricJacksonCauchyTransform (1 / 2 : ℝ) (fun x ↦ x * 1) 1 3 := by
      have hr1 : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ((1 * (1 / 2 : ℝ) ^ k) * 1 /
          (3 - 1 * (1 / 2 : ℝ) ^ k)) :=
        summable_pow_mul_of_continuousOn (q := (1 / 2 : ℝ)) (by norm_num)
          (f := fun x : ℝ ↦ x * 1 / (3 - x)) (a := 1)
          ((continuousOn_id.mul continuousOn_const).div (continuousOn_const.sub continuousOn_id)
            fun _ hx ↦ three_sub_ne_zero_on_ball hx)
      have hr2 : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ((-(1 * (1 / 2 : ℝ) ^ k)) * 1 /
          (3 + 1 * (1 / 2 : ℝ) ^ k)) :=
        summable_pow_mul_of_continuousOn (q := (1 / 2 : ℝ)) (by norm_num)
          (f := fun x : ℝ ↦ (-x) * 1 / (3 + x)) (a := 1)
          ((continuousOn_id.neg.mul continuousOn_const).div (continuousOn_const.add continuousOn_id)
            fun _ hx ↦ three_add_ne_zero_on_ball hx)
      have hts := symmetricJacksonCauchyTransform_eq_tsum (1 / 2 : ℝ) (fun x ↦ x * 1) 1 3 hr1 hr2
      have hterm_nn : ∀ k : ℕ, 0 ≤ (1 / 2 : ℝ) ^ k *
          (1 * (1 / 2 : ℝ) ^ k * 1 / (3 - 1 * (1 / 2 : ℝ) ^ k) +
            -(1 * (1 / 2 : ℝ) ^ k) * 1 / (3 + 1 * (1 / 2 : ℝ) ^ k)) := fun k ↦ by
        have hk := one_half_pow_lt_two k
        have hk2 : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
        have h1 : 0 < (3 : ℝ) - (1 / 2 : ℝ) ^ k := by linarith
        have h2 : 0 < (3 : ℝ) + (1 / 2 : ℝ) ^ k := by linarith
        have hdiff : 1 * (1 / 2 : ℝ) ^ k * 1 / (3 - 1 * (1 / 2 : ℝ) ^ k) +
            -(1 * (1 / 2 : ℝ) ^ k) * 1 / (3 + 1 * (1 / 2 : ℝ) ^ k) =
            2 * ((1 / 2 : ℝ) ^ k) ^ 2 / ((3 - (1 / 2 : ℝ) ^ k) * (3 + (1 / 2 : ℝ) ^ k)) := by
          rw [one_mul, mul_one, mul_one, div_add_div _ _ h1.ne' h2.ne']; ring
        rw [hdiff]; positivity
      have hsumm : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k *
          (1 * (1 / 2 : ℝ) ^ k * 1 / (3 - 1 * (1 / 2 : ℝ) ^ k) +
            -(1 * (1 / 2 : ℝ) ^ k) * 1 / (3 + 1 * (1 / 2 : ℝ) ^ k)) :=
        (hr1.add hr2).congr fun k ↦ by ring
      have h0le : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ 0 *
          (1 * (1 / 2 : ℝ) ^ 0 * 1 / (3 - 1 * (1 / 2 : ℝ) ^ 0) +
            -(1 * (1 / 2 : ℝ) ^ 0) * 1 / (3 + 1 * (1 / 2 : ℝ) ^ 0)) := by norm_num
      rw [hts]; linarith [h0le.trans (hsumm.le_tsum 0 fun k _ ↦ hterm_nn k)]
    rw [hmom]; linarith
  have hqd := qDeriv_symmetricJacksonCauchyTransform_neg (g := fun _ ↦ (1 : ℂ)) hqC
    (by norm_num) (by norm_num) (by norm_num)
    (complex_one_half_nodes_ne (z := 3) (by norm_num))
    (complex_one_half_nodes_ne (z := (1 / 2 : ℂ) * 3) (by norm_num)) hwC
  exact ⟨hAna, hpos, hsep, hqd⟩

/-- Separation witness for `QCalculus.qDeriv_inv_sub_left`: at $q = 1 / 2$, $y = 3$, $z = 2$,
$D_{1/2}(w \mapsto (3 - w)^{-1})(2) = 1 / 2 \ne 1 =
\frac{\mathrm{d}}{\mathrm{d}w}(3 - w)^{-1}\big|_{w = 2}$. -/
theorem qDeriv_inv_sub_left_witness :
    qDeriv (1 / 2 : ℝ) (fun w ↦ (3 - w)⁻¹) 2 = 1 / 2 ∧
      qDeriv (1 / 2 : ℝ) (fun w ↦ (3 - w)⁻¹) 2 ≠ deriv (fun w : ℝ ↦ (3 - w)⁻¹) 2 := by
  have hq : qDeriv (1 / 2 : ℝ) (fun w ↦ (3 - w)⁻¹) 2 = 1 / 2 := by
    rw [qDeriv_inv_sub_left (by norm_num) 3 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hd : deriv (fun w : ℝ ↦ (3 - w)⁻¹) 2 = 1 := by
    have hsub : HasDerivAt (fun w : ℝ ↦ 3 - w) (-1) 2 := by
      simpa using (hasDerivAt_id (2 : ℝ)).const_sub 3
    have hinv : HasDerivAt (fun w : ℝ ↦ (3 - w)⁻¹) (-(-1) / (3 - 2) ^ 2) 2 :=
      hsub.inv (by norm_num)
    rw [hinv.deriv]
    norm_num
  rw [hq, hd]
  exact ⟨rfl, by norm_num⟩

end Witnesses

end QCalculus
