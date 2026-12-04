module

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.QBinomial

/-!
# Bilateral Jackson Integrals and $q$-Convolution Kernels

Foundational development of bilateral Jackson sums and integrals over $\mathbb{Z}$, tail
summability criteria, the $q$-convolution kernel functional equation, asymptotic ratio and growth
estimates, and explicit power and Jacobi-theta $q$-convolution kernels on top of
`TauCeti.qPochhammerInf` and `TauCeti.qTheta`:

1. **Bilateral Jackson sums and integrals**: `bilateralJacksonSum` over `Finset.Icc K L` and
   `bilateralJacksonIntegral` over $\mathbb{Z}$, linearity, lattice invariance, convergence along
   `Filter.atBot ×ˢ Filter.atTop`, and exponential/power-law tail summability on $\mathbb{Z}$.
2. **$q$-Convolution kernels and asymptotics**: `IsQConvKernelAt`, quotient-difference and
   kernel-splitting identities, forward/backward lattice ratio limits and growth bounds, and
   bilateral Jackson summability (`IsQConvKernelAt.summable_bilateralJackson`).
3. **Explicit power and theta convolution kernels**: `convKernel1`, `convKernel2`,
   `thetaConvKernel1`, and `thetaConvKernel2` for positive real bases $0 < r < 1$ and arbitrary
   complex bases $0 < \lVert q \rVert < 1$, plus summability on non-resonant geometric lattices.
4. **Non-vacuity and sharpness witnesses**: exact bilateral integral evaluation at $q = 1 / 2$,
   kernel nonvanishing witnesses, and sharpness counterexamples at $q = 1$ and $\alpha = 1$.

## Main declarations

* `QCalculus.bilateralJacksonSum`, `QCalculus.bilateralJacksonIntegral`,
  `QCalculus.bilateralJacksonIntegral_mul_zpow`, `QCalculus.bilateralJacksonIntegral_comp_mul`,
  `QCalculus.tendsto_bilateralJacksonSum_atBot_atTop`,
  `QCalculus.tendsto_bilateralJacksonSum_neg_self`.
* `QCalculus.summable_norm_int_of_eventually_le`, `QCalculus.summable_int_of_eventually_le`,
  `QCalculus.summable_norm_bilateralJackson_of_le`, `QCalculus.summable_bilateralJackson_of_le`,
  `QCalculus.summable_norm_bilateralJackson_of_rpow`, `QCalculus.summable_bilateralJackson_of_rpow`.
* `QCalculus.IsQConvKernelAt`, `QCalculus.IsQConvKernelAt.sub_mul_q_div`,
  `QCalculus.IsQConvKernelAt.sub_div_q_div`, `QCalculus.IsQConvKernelAt.kernel_split_eq`,
  `QCalculus.IsQConvKernelAt.forward_ratio_eq`, `QCalculus.IsQConvKernelAt.tendsto_forward_ratio`,
  `QCalculus.IsQConvKernelAt.norm_forward_le`, `QCalculus.IsQConvKernelAt.backward_ratio_eq`,
  `QCalculus.IsQConvKernelAt.tendsto_backward_ratio`, `QCalculus.IsQConvKernelAt.norm_backward_le`,
  `QCalculus.IsQConvKernelAt.summable_norm_bilateralJackson`,
  `QCalculus.IsQConvKernelAt.summable_bilateralJackson`.
* `QCalculus.convKernel1`, `QCalculus.convKernel2`, `QCalculus.thetaConvKernel1`,
  `QCalculus.thetaConvKernel2`, `QCalculus.isQConvKernelAt_convKernel1`,
  `QCalculus.isQConvKernelAt_convKernel1_of_pos`, `QCalculus.isQConvKernelAt_convKernel2`,
  `QCalculus.isQConvKernelAt_convKernel2_of_pos`, `QCalculus.isQConvKernelAt_thetaConvKernel1`,
  `QCalculus.isQConvKernelAt_thetaConvKernel2`,
  `QCalculus.summable_bilateralJackson_thetaConvKernel1`,
  `QCalculus.summable_bilateralJackson_convKernel1_of_pos`.
* `QCalculus.summable_bilateralJackson_witness`, `QCalculus.bilateralJacksonIntegral_witness`,
  `QCalculus.isQConvKernelAt_convKernel1_witness`,
  `QCalculus.isQConvKernelAt_thetaConvKernel1_witness`,
  `QCalculus.summable_bilateralJackson_thetaConvKernel1_witness`,
  `QCalculus.not_isQConvKernelAt_const_witness`,
  `QCalculus.not_summable_bilateralJackson_one_witness`,
  `QCalculus.not_summable_bilateralJackson_inv_witness`.
-/

@[expose] public section

namespace QCalculus

/-! ### Bilateral Jackson sums, integrals, convergence, and tail summability -/

section BilateralJackson

section Core

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Finite bilateral Jackson $q$-sum $(1 - q) \sum_{n=K}^L q^n \xi f(q^n \xi)$ over a normed
field `𝕜`. -/
def bilateralJacksonSum (q ξ : 𝕜) (K L : ℤ) (f : 𝕜 → 𝕜) : 𝕜 :=
  (1 - q) * ∑ n ∈ Finset.Icc K L, q ^ n * ξ * f (q ^ n * ξ)

/-- Explicit finite-sum formula for `QCalculus.bilateralJacksonSum`. -/
theorem bilateralJacksonSum_def (q ξ : 𝕜) (K L : ℤ) (f : 𝕜 → 𝕜) :
    bilateralJacksonSum q ξ K L f =
      (1 - q) * ∑ n ∈ Finset.Icc K L, q ^ n * ξ * f (q ^ n * ξ) := rfl

/-- Bilateral Jackson $q$-integral $(1 - q) \sum_{n \in \mathbb{Z}} q^n \xi f(q^n \xi)$ over a
normed field `𝕜`. -/
noncomputable def bilateralJacksonIntegral (q ξ : 𝕜) (f : 𝕜 → 𝕜) : 𝕜 :=
  (1 - q) * ∑' n : ℤ, q ^ n * ξ * f (q ^ n * ξ)

/-- Explicit bilateral-series formula for `QCalculus.bilateralJacksonIntegral`. -/
theorem bilateralJacksonIntegral_def (q ξ : 𝕜) (f : 𝕜 → 𝕜) :
    bilateralJacksonIntegral q ξ f =
      (1 - q) * ∑' n : ℤ, q ^ n * ξ * f (q ^ n * ξ) := rfl

@[simp, grind =]
theorem bilateralJacksonSum_one_left (ξ : 𝕜) (K L : ℤ) (f : 𝕜 → 𝕜) :
    bilateralJacksonSum 1 ξ K L f = 0 := by simp [bilateralJacksonSum_def]

@[simp, grind =]
theorem bilateralJacksonSum_zero_mid (q : 𝕜) (K L : ℤ) (f : 𝕜 → 𝕜) :
    bilateralJacksonSum q 0 K L f = 0 := by simp [bilateralJacksonSum_def]

@[simp, grind =]
theorem bilateralJacksonSum_const_zero (q ξ : 𝕜) (K L : ℤ) :
    bilateralJacksonSum q ξ K L (fun _ ↦ 0) = 0 := by simp [bilateralJacksonSum_def]

/-- Vanishing of `QCalculus.bilateralJacksonSum` when the upper bound is below the lower bound. -/
theorem bilateralJacksonSum_of_lt (q ξ : 𝕜) {K L : ℤ} (h : L < K) (f : 𝕜 → 𝕜) :
    bilateralJacksonSum q ξ K L f = 0 := by
  simp [bilateralJacksonSum_def, Finset.Icc_eq_empty_of_lt h]

@[simp, grind =]
theorem bilateralJacksonIntegral_one_left (ξ : 𝕜) (f : 𝕜 → 𝕜) :
    bilateralJacksonIntegral 1 ξ f = 0 := by simp [bilateralJacksonIntegral_def]

@[simp, grind =]
theorem bilateralJacksonIntegral_zero_mid (q : 𝕜) (f : 𝕜 → 𝕜) :
    bilateralJacksonIntegral q 0 f = 0 := by simp [bilateralJacksonIntegral_def]

@[simp, grind =]
theorem bilateralJacksonIntegral_const_zero (q ξ : 𝕜) :
    bilateralJacksonIntegral q ξ (fun _ ↦ 0) = 0 := by simp [bilateralJacksonIntegral_def]

/-- Congruence on `Finset.Icc K L` for `QCalculus.bilateralJacksonSum`. -/
theorem bilateralJacksonSum_congr (q ξ : 𝕜) (K L : ℤ) {f g : 𝕜 → 𝕜}
    (h : ∀ n ∈ Finset.Icc K L, f (q ^ n * ξ) = g (q ^ n * ξ)) :
    bilateralJacksonSum q ξ K L f = bilateralJacksonSum q ξ K L g := by
  simp only [bilateralJacksonSum_def]
  congr 1
  exact Finset.sum_congr rfl fun n hn ↦ by rw [h n hn]

/-- Left scalar linearity of `QCalculus.bilateralJacksonSum`. -/
theorem bilateralJacksonSum_const_mul (q ξ c : 𝕜) (K L : ℤ) (f : 𝕜 → 𝕜) :
    bilateralJacksonSum q ξ K L (fun t ↦ c * f t) = c * bilateralJacksonSum q ξ K L f := by
  simp only [bilateralJacksonSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Right scalar linearity of `QCalculus.bilateralJacksonSum`. -/
theorem bilateralJacksonSum_mul_const (q ξ c : 𝕜) (K L : ℤ) (f : 𝕜 → 𝕜) :
    bilateralJacksonSum q ξ K L (fun t ↦ f t * c) = bilateralJacksonSum q ξ K L f * c := by
  simp only [mul_comm _ c]
  rw [bilateralJacksonSum_const_mul, mul_comm]

/-- Negation rule for `QCalculus.bilateralJacksonSum`. -/
theorem bilateralJacksonSum_neg (q ξ : 𝕜) (K L : ℤ) (f : 𝕜 → 𝕜) :
    bilateralJacksonSum q ξ K L (fun t ↦ -f t) = -bilateralJacksonSum q ξ K L f := by
  simpa using bilateralJacksonSum_const_mul q ξ (-1) K L f

/-- Additivity of `QCalculus.bilateralJacksonSum`. -/
theorem bilateralJacksonSum_add (q ξ : 𝕜) (K L : ℤ) (f g : 𝕜 → 𝕜) :
    bilateralJacksonSum q ξ K L (fun t ↦ f t + g t) =
      bilateralJacksonSum q ξ K L f + bilateralJacksonSum q ξ K L g := by
  simp only [bilateralJacksonSum_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `QCalculus.bilateralJacksonSum`. -/
theorem bilateralJacksonSum_sub (q ξ : 𝕜) (K L : ℤ) (f g : 𝕜 → 𝕜) :
    bilateralJacksonSum q ξ K L (fun t ↦ f t - g t) =
      bilateralJacksonSum q ξ K L f - bilateralJacksonSum q ξ K L g := by
  simp only [bilateralJacksonSum_def, mul_sub, Finset.sum_sub_distrib]

/-- Lattice-pointwise congruence for `QCalculus.bilateralJacksonIntegral`. -/
theorem bilateralJacksonIntegral_congr (q ξ : 𝕜) {f g : 𝕜 → 𝕜}
    (h : ∀ n : ℤ, f (q ^ n * ξ) = g (q ^ n * ξ)) :
    bilateralJacksonIntegral q ξ f = bilateralJacksonIntegral q ξ g := by
  simp only [bilateralJacksonIntegral_def]
  congr 1
  exact tsum_congr fun n ↦ by rw [h n]

/-- Left scalar linearity of `QCalculus.bilateralJacksonIntegral`. -/
theorem bilateralJacksonIntegral_const_mul (q ξ c : 𝕜) (f : 𝕜 → 𝕜) :
    bilateralJacksonIntegral q ξ (fun t ↦ c * f t) = c * bilateralJacksonIntegral q ξ f := by
  simp only [bilateralJacksonIntegral_def]
  rw [show (fun n : ℤ ↦ q ^ n * ξ * (c * f (q ^ n * ξ))) =
      fun n : ℤ ↦ c * (q ^ n * ξ * f (q ^ n * ξ)) from funext fun n ↦ by ring,
    tsum_mul_left, mul_left_comm]

/-- Right scalar linearity of `QCalculus.bilateralJacksonIntegral`. -/
theorem bilateralJacksonIntegral_mul_const (q ξ c : 𝕜) (f : 𝕜 → 𝕜) :
    bilateralJacksonIntegral q ξ (fun t ↦ f t * c) = bilateralJacksonIntegral q ξ f * c := by
  simp only [mul_comm _ c]
  rw [bilateralJacksonIntegral_const_mul, mul_comm]

/-- Negation rule for `QCalculus.bilateralJacksonIntegral`. -/
theorem bilateralJacksonIntegral_neg (q ξ : 𝕜) (f : 𝕜 → 𝕜) :
    bilateralJacksonIntegral q ξ (fun t ↦ -f t) = -bilateralJacksonIntegral q ξ f := by
  simpa using bilateralJacksonIntegral_const_mul q ξ (-1) f

/-- Additivity of `QCalculus.bilateralJacksonIntegral` for bilaterally summable integrands. -/
theorem bilateralJacksonIntegral_add (q ξ : 𝕜) {f g : 𝕜 → 𝕜}
    (hf : Summable fun n : ℤ ↦ q ^ n * ξ * f (q ^ n * ξ))
    (hg : Summable fun n : ℤ ↦ q ^ n * ξ * g (q ^ n * ξ)) :
    bilateralJacksonIntegral q ξ (fun t ↦ f t + g t) =
      bilateralJacksonIntegral q ξ f + bilateralJacksonIntegral q ξ g := by
  simp only [bilateralJacksonIntegral_def, mul_add]
  rw [hf.tsum_add hg, mul_add]

/-- Subtractivity of `QCalculus.bilateralJacksonIntegral` for bilaterally summable integrands. -/
theorem bilateralJacksonIntegral_sub (q ξ : 𝕜) {f g : 𝕜 → 𝕜}
    (hf : Summable fun n : ℤ ↦ q ^ n * ξ * f (q ^ n * ξ))
    (hg : Summable fun n : ℤ ↦ q ^ n * ξ * g (q ^ n * ξ)) :
    bilateralJacksonIntegral q ξ (fun t ↦ f t - g t) =
      bilateralJacksonIntegral q ξ f - bilateralJacksonIntegral q ξ g := by
  simp only [bilateralJacksonIntegral_def, mul_sub]
  rw [hf.tsum_sub hg, mul_sub]

/-- Lattice-shift invariance of `QCalculus.bilateralJacksonIntegral` under `ξ ↦ q ^ k * ξ` for
$q \ne 0$. -/
theorem bilateralJacksonIntegral_mul_zpow {q : 𝕜} (hq : q ≠ 0) (ξ : 𝕜) (k : ℤ) (f : 𝕜 → 𝕜) :
    bilateralJacksonIntegral q (q ^ k * ξ) f = bilateralJacksonIntegral q ξ f := by
  simp only [bilateralJacksonIntegral_def]
  congr 1
  have h : (fun n : ℤ ↦ q ^ n * (q ^ k * ξ) * f (q ^ n * (q ^ k * ξ))) =
      fun n : ℤ ↦ q ^ (n + k) * ξ * f (q ^ (n + k) * ξ) :=
    funext fun n ↦ by simp only [zpow_add₀ hq, mul_assoc]
  rw [h]
  exact (Equiv.addRight k).tsum_eq (fun n : ℤ ↦ q ^ n * ξ * f (q ^ n * ξ))

/-- Scaling rule $\int f(c t)\,d_q t = c^{-1} \int f(t)\,d_q t$ for $c \ne 0$. -/
theorem bilateralJacksonIntegral_comp_mul (q ξ : 𝕜) {c : 𝕜} (hc : c ≠ 0) (f : 𝕜 → 𝕜) :
    bilateralJacksonIntegral q ξ (fun t ↦ f (c * t)) =
      c⁻¹ * bilateralJacksonIntegral q (c * ξ) f := by
  simp only [bilateralJacksonIntegral_def]
  rw [mul_left_comm c⁻¹ (1 - q), ← tsum_mul_left (a := c⁻¹)]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [mul_left_comm c (q ^ n) ξ, mul_left_comm c⁻¹ (q ^ n * (c * ξ))]
  field_simp [hc]

/-- Convergence of finite bilateral Jackson sums `bilateralJacksonSum q ξ K L f` to
`bilateralJacksonIntegral q ξ f` along `(Filter.atBot ×ˢ Filter.atTop)` whenever the bilateral
series is summable. -/
theorem tendsto_bilateralJacksonSum_atBot_atTop (q ξ : 𝕜) (f : 𝕜 → 𝕜)
    (hs : Summable fun n : ℤ ↦ q ^ n * ξ * f (q ^ n * ξ)) :
    Filter.Tendsto (fun p : ℤ × ℤ ↦ bilateralJacksonSum q ξ p.1 p.2 f)
      (Filter.atBot ×ˢ Filter.atTop) (nhds (bilateralJacksonIntegral q ξ f)) := by
  have hcond := hs.hasSum.mono_left (SummationFilter.conditional ℤ).le_atTop
  dsimp only [HasSum] at hcond
  rw [SummationFilter.conditional_filter, Filter.tendsto_map'_iff] at hcond
  simpa only [Function.comp_def, bilateralJacksonSum_def, bilateralJacksonIntegral_def] using
    (tendsto_const_nhds (x := 1 - q)).mul hcond

/-- Convergence of symmetric partial sums `bilateralJacksonSum q ξ (-N) N f` to
`bilateralJacksonIntegral q ξ f` as $N \to \infty$ whenever the bilateral series is summable. -/
theorem tendsto_bilateralJacksonSum_neg_self (q ξ : 𝕜) (f : 𝕜 → 𝕜)
    (hs : Summable fun n : ℤ ↦ q ^ n * ξ * f (q ^ n * ξ)) :
    Filter.Tendsto (fun N : ℕ ↦ bilateralJacksonSum q ξ (-N) N f)
      Filter.atTop (nhds (bilateralJacksonIntegral q ξ f)) := by
  have hnat : Filter.Tendsto (fun N : ℕ ↦ (N : ℤ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b.toNat, fun n hn ↦ by omega⟩
  have hneg : Filter.Tendsto (fun N : ℕ ↦ -(N : ℤ)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hnat
  simpa only [Function.comp_def] using
    (tendsto_bilateralJacksonSum_atBot_atTop q ξ f hs).comp (hneg.prodMk hnat)

end Core

section TailSummability

/-- Two-sided geometric tail criterion for absolute summability on $\mathbb{Z}$: if
$\lVert h(n) \rVert \le A r^n$ for $n \ge M_1$ with $0 \le r < 1$ and
$\lVert h(-n) \rVert \le B (r')^n$ for $n \ge M_2$ with $0 \le r' < 1$, then
`fun n : ℤ ↦ ‖h n‖` is summable. -/
theorem summable_norm_int_of_eventually_le {E : Type*} [NormedAddCommGroup E] {h : ℤ → E}
    {A B r r' : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hr'0 : 0 ≤ r') (hr' : r' < 1) (M₁ M₂ : ℕ)
    (hpos : ∀ n : ℕ, M₁ ≤ n → ‖h (n : ℤ)‖ ≤ A * r ^ n)
    (hneg : ∀ n : ℕ, M₂ ≤ n → ‖h (-(n : ℤ))‖ ≤ B * r' ^ n) :
    Summable fun n : ℤ ↦ ‖h n‖ := by
  have h1 : Summable fun n : ℕ ↦ ‖h (n : ℤ)‖ := by
    rw [← summable_nat_add_iff M₁]
    exact (((summable_geometric_of_lt_one hr0 hr).mul_left A).comp_injective
      (add_left_injective M₁)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun k ↦ hpos (k + M₁) (Nat.le_add_left M₁ k)
  have h2 : Summable fun n : ℕ ↦ ‖h (-(n : ℤ))‖ := by
    rw [← summable_nat_add_iff M₂]
    exact (((summable_geometric_of_lt_one hr'0 hr').mul_left B).comp_injective
      (add_left_injective M₂)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun k ↦ hneg (k + M₂) (Nat.le_add_left M₂ k)
  exact Summable.of_nat_of_neg h1 h2

/-- Two-sided geometric tail criterion for summability on $\mathbb{Z}$ into a complete normed
additive group `E`. -/
theorem summable_int_of_eventually_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {h : ℤ → E} {A B r r' : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hr'0 : 0 ≤ r') (hr' : r' < 1)
    (M₁ M₂ : ℕ)
    (hpos : ∀ n : ℕ, M₁ ≤ n → ‖h (n : ℤ)‖ ≤ A * r ^ n)
    (hneg : ∀ n : ℕ, M₂ ≤ n → ‖h (-(n : ℤ))‖ ≤ B * r' ^ n) :
    Summable h :=
  (summable_norm_int_of_eventually_le hr0 hr hr'0 hr' M₁ M₂ hpos hneg).of_norm

/-- Geometric tail criterion for absolute summability of the bilateral Jackson integrand
`n ↦ q ^ n * ξ * f (q ^ n * ξ)`: when `‖f (q ^ n * ξ)‖ ≤ C₁ * r₁ ^ n` with `‖q‖ * r₁ < 1`
and `‖f (q ^ (-n : ℤ) * ξ)‖ ≤ C₂ * r₂ ^ n` with `r₂ < ‖q‖`. -/
theorem summable_norm_bilateralJackson_of_le {𝕜 : Type*} [NormedField 𝕜] {q ξ : 𝕜}
    {f : 𝕜 → 𝕜} {C₁ C₂ r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁ : ‖q‖ * r₁ < 1) (hr₂0 : 0 ≤ r₂)
    (hr₂ : r₂ < ‖q‖) (M₁ M₂ : ℕ)
    (hpos : ∀ n : ℕ, M₁ ≤ n → ‖f (q ^ (n : ℤ) * ξ)‖ ≤ C₁ * r₁ ^ n)
    (hneg : ∀ n : ℕ, M₂ ≤ n → ‖f (q ^ (-(n : ℤ)) * ξ)‖ ≤ C₂ * r₂ ^ n) :
    Summable fun n : ℤ ↦ ‖q ^ n * ξ * f (q ^ n * ξ)‖ := by
  have hq0_pos : 0 < ‖q‖ := hr₂0.trans_lt hr₂
  have hq_r₁_nn : 0 ≤ ‖q‖ * r₁ := mul_nonneg (norm_nonneg q) hr₁0
  have hr₂_q_nn : 0 ≤ r₂ / ‖q‖ := div_nonneg hr₂0 hq0_pos.le
  have hr₂_q_lt : r₂ / ‖q‖ < 1 := (div_lt_one hq0_pos).mpr hr₂
  refine summable_norm_int_of_eventually_le hq_r₁_nn hr₁ hr₂_q_nn hr₂_q_lt M₁ M₂
    (A := C₁ * ‖ξ‖) (B := C₂ * ‖ξ‖) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · rw [norm_mul, norm_mul, norm_zpow, zpow_natCast, mul_pow]
    calc
      ‖q‖ ^ n * ‖ξ‖ * ‖f (q ^ (n : ℤ) * ξ)‖
          ≤ ‖q‖ ^ n * ‖ξ‖ * (C₁ * r₁ ^ n) :=
            mul_le_mul_of_nonneg_left (hpos n hn) (by positivity)
      _ = C₁ * ‖ξ‖ * (‖q‖ ^ n * r₁ ^ n) := by ring
  · rw [norm_mul, norm_mul, norm_zpow, zpow_neg, zpow_natCast, div_pow, ← inv_pow]
    calc
      ‖q‖⁻¹ ^ n * ‖ξ‖ * ‖f (q ^ (-(n : ℤ)) * ξ)‖
          ≤ ‖q‖⁻¹ ^ n * ‖ξ‖ * (C₂ * r₂ ^ n) :=
            mul_le_mul_of_nonneg_left (hneg n hn) (by positivity)
      _ = C₂ * ‖ξ‖ * (r₂ ^ n / ‖q‖ ^ n) := by rw [inv_pow]; ring

/-- Geometric tail criterion for summability of the bilateral Jackson integrand over a complete
normed field `𝕜`. -/
theorem summable_bilateralJackson_of_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q ξ : 𝕜} {f : 𝕜 → 𝕜} {C₁ C₂ r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁ : ‖q‖ * r₁ < 1)
    (hr₂0 : 0 ≤ r₂) (hr₂ : r₂ < ‖q‖) (M₁ M₂ : ℕ)
    (hpos : ∀ n : ℕ, M₁ ≤ n → ‖f (q ^ (n : ℤ) * ξ)‖ ≤ C₁ * r₁ ^ n)
    (hneg : ∀ n : ℕ, M₂ ≤ n → ‖f (q ^ (-(n : ℤ)) * ξ)‖ ≤ C₂ * r₂ ^ n) :
    Summable fun n : ℤ ↦ q ^ n * ξ * f (q ^ n * ξ) :=
  (summable_norm_bilateralJackson_of_le hr₁0 hr₁ hr₂0 hr₂ M₁ M₂ hpos hneg).of_norm

/-- Real-power (`rpow`) tail criterion for absolute summability of the bilateral Jackson integrand:
when $0 < \lVert q \rVert < 1$, $\xi \ne 0$, $\lVert f(q^n \xi) \rVert \le C_1 \lVert q^n \xi
\rVert^{-\alpha}$ for $n \ge M_1$ ($\alpha < 1$), and $\lVert f(q^{-n} \xi) \rVert \le C_2
\lVert q^{-n} \xi \rVert^{-\beta}$ for $n \ge M_2$ ($\beta > 1$), the bilateral series is
absolutely summable. -/
theorem summable_norm_bilateralJackson_of_rpow {𝕜 : Type*} [NormedField 𝕜] {q ξ : 𝕜}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hξ : ξ ≠ 0) {f : 𝕜 → 𝕜} {C₁ C₂ α β : ℝ}
    (hα : α < 1) (hβ : 1 < β) (M₁ M₂ : ℕ)
    (hpos : ∀ n : ℕ, M₁ ≤ n → ‖f (q ^ (n : ℤ) * ξ)‖ ≤ C₁ * ‖q ^ (n : ℤ) * ξ‖ ^ (-α))
    (hneg : ∀ n : ℕ, M₂ ≤ n →
      ‖f (q ^ (-(n : ℤ)) * ξ)‖ ≤ C₂ * ‖q ^ (-(n : ℤ)) * ξ‖ ^ (-β)) :
    Summable fun n : ℤ ↦ ‖q ^ n * ξ * f (q ^ n * ξ)‖ := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hr₁ : ‖q‖ * ‖q‖ ^ (-α) < 1 := by
    conv_lhs => lhs; rw [← Real.rpow_one ‖q‖]
    rw [← Real.rpow_add hqn]
    exact Real.rpow_lt_one hqn.le hq (by linarith)
  have hr₂ : ‖q‖ ^ β < ‖q‖ := by
    conv_rhs => rw [← Real.rpow_one ‖q‖]
    exact Real.rpow_lt_rpow_of_exponent_gt hqn hq hβ
  refine summable_norm_bilateralJackson_of_le (Real.rpow_nonneg hqn.le _) hr₁
    (Real.rpow_nonneg hqn.le _) hr₂ M₁ M₂ (C₁ := C₁ * ‖ξ‖ ^ (-α)) (C₂ := C₂ * ‖ξ‖ ^ (-β))
    (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · refine (hpos n hn).trans_eq ?_
    rw [norm_mul, norm_zpow, zpow_natCast, Real.mul_rpow (pow_nonneg hqn.le n) hξn.le,
      ← Real.rpow_natCast ‖q‖ n, ← Real.rpow_mul hqn.le, mul_comm (n : ℝ) (-α),
      Real.rpow_mul hqn.le, Real.rpow_natCast]
    ring
  · refine (hneg n hn).trans_eq ?_
    rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast,
      Real.mul_rpow (inv_nonneg.mpr (pow_nonneg hqn.le n)) hξn.le,
      Real.inv_rpow (pow_nonneg hqn.le n), ← Real.rpow_neg (pow_nonneg hqn.le n), neg_neg,
      ← Real.rpow_natCast ‖q‖ n, ← Real.rpow_mul hqn.le, mul_comm (n : ℝ) β,
      Real.rpow_mul hqn.le, Real.rpow_natCast]
    ring

/-- Real-power (`rpow`) tail criterion for summability of the bilateral Jackson integrand over a
complete normed field `𝕜`. -/
theorem summable_bilateralJackson_of_rpow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q ξ : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hξ : ξ ≠ 0) {f : 𝕜 → 𝕜} {C₁ C₂ α β : ℝ}
    (hα : α < 1) (hβ : 1 < β) (M₁ M₂ : ℕ)
    (hpos : ∀ n : ℕ, M₁ ≤ n → ‖f (q ^ (n : ℤ) * ξ)‖ ≤ C₁ * ‖q ^ (n : ℤ) * ξ‖ ^ (-α))
    (hneg : ∀ n : ℕ, M₂ ≤ n →
      ‖f (q ^ (-(n : ℤ)) * ξ)‖ ≤ C₂ * ‖q ^ (-(n : ℤ)) * ξ‖ ^ (-β)) :
    Summable fun n : ℤ ↦ q ^ n * ξ * f (q ^ n * ξ) :=
  (summable_norm_bilateralJackson_of_rpow hq0 hq hξ hα hβ M₁ M₂ hpos hneg).of_norm

end TailSummability

end BilateralJackson

/-! ### Convolution kernel functional equation, asymptotics, and explicit kernels -/

section QConvKernel

/-- Pointwise $q$-convolution kernel functional equation at $(x, s)$:
$q_\lambda K(q x, s) = K(x, s / q) = \frac{x - q_\lambda s}{x - s} K(x, s)$. -/
def IsQConvKernelAt (q qLam : ℂ) (K : ℂ → ℂ → ℂ) (x s : ℂ) : Prop :=
  qLam * K (q * x) s = K x (s / q) ∧ K x (s / q) = ((x - qLam * s) / (x - s)) * K x s

/-- Defining equivalence for `QCalculus.IsQConvKernelAt`. -/
theorem isQConvKernelAt_def (q qLam : ℂ) (K : ℂ → ℂ → ℂ) (x s : ℂ) :
    IsQConvKernelAt q qLam K x s ↔
      qLam * K (q * x) s = K x (s / q) ∧ K x (s / q) = ((x - qLam * s) / (x - s)) * K x s :=
  Iff.rfl

@[simp, grind =]
theorem isQConvKernelAt_iff (q qLam : ℂ) (K : ℂ → ℂ → ℂ) (x s : ℂ) :
    IsQConvKernelAt q qLam K x s ↔
      qLam * K (q * x) s = K x (s / q) ∧ K x (s / q) = ((x - qLam * s) / (x - s)) * K x s :=
  Iff.rfl

/-- First quotient-difference identity for `QCalculus.IsQConvKernelAt`:
$(K(q x, s) - K(x, s)) / (-x) = \frac{1 - q_\lambda^{-1}}{x - s} K(x, s)$. -/
theorem IsQConvKernelAt.sub_mul_q_div {q qLam : ℂ} {K : ℂ → ℂ → ℂ} {x s : ℂ}
    (h : IsQConvKernelAt q qLam K x s) (hqLam : qLam ≠ 0) (hx : x ≠ 0) (hxs : x ≠ s) :
    (K (q * x) s - K x s) / (-x) = ((1 - qLam⁻¹) / (x - s)) * K x s := by
  have h1 : K (q * x) s = qLam⁻¹ * (((x - qLam * s) / (x - s)) * K x s) := by
    rw [← h.2, ← h.1, inv_mul_cancel_left₀ hqLam]
  have hxs' : x - s ≠ 0 := sub_ne_zero.mpr hxs
  rw [h1]
  field_simp [hqLam, hx, hxs']
  ring

/-- Second quotient-difference identity for `QCalculus.IsQConvKernelAt`:
$(K(x, s / q) - K(x, s)) / s = \frac{1 - q_\lambda}{x - s} K(x, s)$. -/
theorem IsQConvKernelAt.sub_div_q_div {q qLam : ℂ} {K : ℂ → ℂ → ℂ} {x s : ℂ}
    (h : IsQConvKernelAt q qLam K x s) (hs : s ≠ 0) (hxs : x ≠ s) :
    (K x (s / q) - K x s) / s = ((1 - qLam) / (x - s)) * K x s := by
  have hxs' : x - s ≠ 0 := sub_ne_zero.mpr hxs
  rw [h.2]
  field_simp [hs, hxs']
  ring

/-- Kernel-splitting identity for `QCalculus.IsQConvKernelAt` isolating the pole at `s = b`. -/
theorem IsQConvKernelAt.kernel_split_eq {q qLam : ℂ} {K : ℂ → ℂ → ℂ} {x s b : ℂ}
    (h : IsQConvKernelAt q qLam K x s) (hqLam : qLam ≠ 0) (hx : x ≠ 0) (hxs : x ≠ s)
    (hxb : x ≠ b) (hsb : s ≠ b) (hs : s ≠ 0) :
    (K (q * x) s - K x s) / (-x * (s - b)) =
      ((1 - qLam⁻¹) / ((s - b) * (x - b))) * K x s -
        (qLam⁻¹ / (x - b)) * ((K x (s / q) - K x s) / s) := by
  have h1 := h.sub_mul_q_div hqLam hx hxs
  have h2 := h.sub_div_q_div hs hxs
  have hxs' : x - s ≠ 0 := sub_ne_zero.mpr hxs
  have hxb' : x - b ≠ 0 := sub_ne_zero.mpr hxb
  have hsb' : s - b ≠ 0 := sub_ne_zero.mpr hsb
  rw [show (K (q * x) s - K x s) / (-x * (s - b)) =
      ((K (q * x) s - K x s) / (-x)) / (s - b) by rw [div_div],
    h1, h2]
  field_simp [hqLam, hxs', hxb', hsb']
  ring

private lemma eventually_le_mul_pow_of_step {f : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ)
    (hstep : ∀ n : ℕ, N ≤ n → f (n + 1) ≤ ρ * f n) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, N ≤ n → f n ≤ B * ρ ^ n := by
  have hind : ∀ k : ℕ, f (N + k) ≤ f N * ρ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc]
      calc
        f (N + k + 1) ≤ ρ * f (N + k) := hstep (N + k) (Nat.le_add_right N k)
        _ ≤ ρ * (f N * ρ ^ k) := mul_le_mul_of_nonneg_left ih hρ.le
        _ = f N * ρ ^ (k + 1) := by rw [pow_succ']; ring
  refine ⟨(max (f N) 0 + 1) / ρ ^ N, div_pos (by positivity) (pow_pos hρ N), fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hfm : f N ≤ max (f N) 0 + 1 := (le_max_left _ _).trans (by linarith)
  calc
    f (N + k) ≤ f N * ρ ^ k := hind k
    _ ≤ (max (f N) 0 + 1) * ρ ^ k := mul_le_mul_of_nonneg_right hfm (pow_nonneg hρ.le k)
    _ = ((max (f N) 0 + 1) / ρ ^ N) * ρ ^ (N + k) := by
        rw [pow_add]; field_simp [(pow_pos hρ N).ne']

/-- Forward lattice ratio identity for `QCalculus.IsQConvKernelAt`. -/
theorem IsQConvKernelAt.forward_ratio_eq {q qLam : ℂ} {K : ℂ → ℂ → ℂ} {x ξ : ℂ} {n : ℕ}
    (hq : q ≠ 0) (hx : x ≠ 0) (hK : IsQConvKernelAt q qLam K x (q ^ (n + 1) * ξ))
    (hne : K x (q ^ n * ξ) ≠ 0) :
    K x (q ^ (n + 1) * ξ) / K x (q ^ n * ξ) =
      (1 - q ^ (n + 1) * ξ / x) / (1 - qLam * q ^ (n + 1) * ξ / x) := by
  have hstep := hK.2
  have hdiv : (q ^ (n + 1) * ξ) / q = q ^ n * ξ := by
    rw [pow_succ', mul_assoc, mul_div_cancel_left₀ _ hq]
  rw [hdiv] at hstep
  have hden : x - q ^ (n + 1) * ξ ≠ 0 := fun hz ↦ by
    rw [hz, div_zero, zero_mul] at hstep; exact hne hstep
  have hnum : x - qLam * (q ^ (n + 1) * ξ) ≠ 0 := fun hz ↦ by
    rw [hz, zero_div, zero_mul] at hstep; exact hne hstep
  have h2 : 1 - qLam * q ^ (n + 1) * ξ / x ≠ 0 := fun hz ↦ hnum <| by
    have heq : (1 - qLam * q ^ (n + 1) * ξ / x) * x = x - qLam * (q ^ (n + 1) * ξ) := by
      field_simp [hx]
    rw [hz, zero_mul] at heq; exact heq.symm
  have heq : K x (q ^ (n + 1) * ξ) =
      ((x - q ^ (n + 1) * ξ) / (x - qLam * (q ^ (n + 1) * ξ))) * K x (q ^ n * ξ) := by
    rw [hstep, ← mul_assoc, div_mul_div_cancel₀ hnum, div_self hden, one_mul]
  rw [heq, mul_div_cancel_right₀ _ hne]
  field_simp [hx, hnum, h2]

private lemma tendsto_sub_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) (c a x y : ℂ) :
    Filter.Tendsto (fun n : ℕ ↦ c - a * q ^ (n + k) * x / y) Filter.atTop (nhds c) := by
  have hqpow : Filter.Tendsto (fun n : ℕ ↦ q ^ (n + k)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (Filter.tendsto_add_atTop_nat k)
  simpa only [mul_zero, zero_mul, zero_div, sub_zero] using
    tendsto_const_nhds.sub (((tendsto_const_nhds.mul hqpow).mul_const x).div_const y)

private lemma tendsto_forward_ratio_target {q qLam x ξ : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun n : ℕ ↦ (1 - q ^ (n + 1) * ξ / x) / (1 - qLam * q ^ (n + 1) * ξ / x))
      Filter.atTop (nhds 1) := by
  have hnum : Filter.Tendsto (fun n : ℕ ↦ 1 - q ^ (n + 1) * ξ / x) Filter.atTop (nhds 1) := by
    simpa only [one_mul] using tendsto_sub_mul_pow hq 1 1 1 ξ x
  simpa only [Pi.div_def, div_one] using
    hnum.div (tendsto_sub_mul_pow hq 1 1 qLam ξ x) one_ne_zero

/-- Forward lattice ratio limit: $K(x, q^{n+1}\xi) / K(x, q^n\xi) \to 1$ as $n \to \infty$. -/
theorem IsQConvKernelAt.tendsto_forward_ratio {q qLam : ℂ} {K : ℂ → ℂ → ℂ} {x ξ : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (N₀ : ℕ)
    (hK : ∀ n : ℕ, N₀ ≤ n → IsQConvKernelAt q qLam K x (q ^ (n + 1) * ξ))
    (hne : ∀ n : ℕ, N₀ ≤ n → K x (q ^ n * ξ) ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ K x (q ^ (n + 1) * ξ) / K x (q ^ n * ξ))
      Filter.atTop (nhds 1) := by
  refine (tendsto_forward_ratio_target (q := q) (qLam := qLam) (x := x) (ξ := ξ) hq).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  exact (IsQConvKernelAt.forward_ratio_eq hq0 hx (hK n hn) (hne n hn)).symm

/-- Forward geometric growth bound: for every $r > 1$, there exist $N_1$ and $B_1 > 0$ such that
$\lVert K(x, q^n \xi) \rVert \le B_1 r^n$ for all $n \ge N_1$. -/
theorem IsQConvKernelAt.norm_forward_le {q qLam : ℂ} {K : ℂ → ℂ → ℂ} {x ξ : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (N₀ : ℕ)
    (hK : ∀ n : ℕ, N₀ ≤ n → IsQConvKernelAt q qLam K x (q ^ (n + 1) * ξ)) :
    ∀ r : ℝ, 1 < r → ∃ N₁ : ℕ, ∃ B₁ : ℝ, 0 < B₁ ∧
      ∀ n : ℕ, N₁ ≤ n → ‖K x (q ^ n * ξ)‖ ≤ B₁ * r ^ n := by
  intro r hr
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, 1 - q ^ (n + 1) * ξ / x ≠ 0 := by
    simpa only [one_mul] using (tendsto_sub_mul_pow hq 1 1 1 ξ x).eventually_ne one_ne_zero
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 1 - qLam * q ^ (n + 1) * ξ / x ≠ 0 :=
    (tendsto_sub_mul_pow hq 1 1 qLam ξ x).eventually_ne one_ne_zero
  have hnorm : ∀ᶠ n : ℕ in Filter.atTop,
      ‖(1 - q ^ (n + 1) * ξ / x) / (1 - qLam * q ^ (n + 1) * ξ / x)‖ ≤ r := by
    have ht : Filter.Tendsto
        (fun n : ℕ ↦ ‖(1 - q ^ (n + 1) * ξ / x) / (1 - qLam * q ^ (n + 1) * ξ / x)‖)
        Filter.atTop (nhds 1) := by
      simpa only [norm_one] using
        (tendsto_forward_ratio_target (q := q) (qLam := qLam) (x := x) (ξ := ξ) hq).norm
    exact (ht.eventually (gt_mem_nhds hr)).mono fun _ h ↦ h.le
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop N₀).and (h1.and (h2.and hnorm)))
  have hstep : ∀ n : ℕ, N₁ ≤ n → ‖K x (q ^ (n + 1) * ξ)‖ ≤ r * ‖K x (q ^ n * ξ)‖ := by
    intro n hn
    obtain ⟨hn0, h1n, h2n, hbn⟩ := hN₁ n hn
    have hKstep := (hK n hn0).2
    have hdiv : (q ^ (n + 1) * ξ) / q = q ^ n * ξ := by
      rw [pow_succ', mul_assoc, mul_div_cancel_left₀ _ hq0]
    rw [hdiv] at hKstep
    have hfac : ((x - qLam * (q ^ (n + 1) * ξ)) / (x - q ^ (n + 1) * ξ)) =
        (1 - qLam * q ^ (n + 1) * ξ / x) / (1 - q ^ (n + 1) * ξ / x) := by field_simp [hx]
    have hmul : K x (q ^ (n + 1) * ξ) =
        ((1 - q ^ (n + 1) * ξ / x) / (1 - qLam * q ^ (n + 1) * ξ / x)) * K x (q ^ n * ξ) := by
      rw [hKstep, hfac, ← mul_assoc, div_mul_div_cancel₀ h2n, div_self h1n, one_mul]
    rw [hmul, norm_mul]
    exact mul_le_mul_of_nonneg_right hbn (norm_nonneg _)
  obtain ⟨B₁, hB₁_pos, hB₁⟩ := eventually_le_mul_pow_of_step
    (f := fun n ↦ ‖K x (q ^ n * ξ)‖) (zero_lt_one.trans hr) N₁ hstep
  exact ⟨N₁, B₁, hB₁_pos, hB₁⟩

/-- Backward lattice ratio identity for `QCalculus.IsQConvKernelAt`. -/
theorem IsQConvKernelAt.backward_ratio_eq {q qLam : ℂ} {K : ℂ → ℂ → ℂ} {x ξ : ℂ} {n : ℕ}
    (hq : q ≠ 0) (hξ : ξ ≠ 0) (hK : IsQConvKernelAt q qLam K x (q ^ (-n : ℤ) * ξ))
    (hne : K x (q ^ (-n : ℤ) * ξ) ≠ 0) :
    K x (q ^ (-n - 1 : ℤ) * ξ) / K x (q ^ (-n : ℤ) * ξ) =
      (qLam - q ^ n * x / ξ) / (1 - q ^ n * x / ξ) := by
  have hstep := hK.2
  rw [mul_div_right_comm, div_eq_mul_inv, ← zpow_sub_one₀ hq] at hstep
  rw [hstep, mul_div_cancel_right₀ _ hne, zpow_neg, zpow_natCast]
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq
  by_cases hden : x - (q ^ n)⁻¹ * ξ = 0
  · have hden' : 1 - q ^ n * x / ξ = 0 := by
      rw [sub_eq_zero.mp hden, ← mul_assoc, mul_inv_cancel₀ hqn, one_mul, div_self hξ, sub_self]
    rw [hden, hden', div_zero, div_zero]
  · have hden' : 1 - q ^ n * x / ξ ≠ 0 := fun hz ↦ hden <| by
      have hx_eq : q ^ n * x / ξ = 1 := (sub_eq_zero.mp hz).symm
      have h1 : x = (q ^ n)⁻¹ * ξ := by
        calc
          x = (q ^ n)⁻¹ * ((q ^ n * x / ξ) * ξ) := by
                rw [div_mul_cancel₀ _ hξ, ← mul_assoc, inv_mul_cancel₀ hqn, one_mul]
          _ = (q ^ n)⁻¹ * (1 * ξ) := by rw [hx_eq]
          _ = (q ^ n)⁻¹ * ξ := by rw [one_mul]
      exact sub_eq_zero.mpr h1
    rw [div_eq_div_iff hden hden']
    field_simp [hqn, hξ]; ring

private lemma tendsto_backward_ratio_target {q qLam x ξ : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun n : ℕ ↦ (qLam - q ^ n * x / ξ) / (1 - q ^ n * x / ξ))
      Filter.atTop (nhds qLam) := by
  have hnum : Filter.Tendsto (fun n : ℕ ↦ qLam - q ^ n * x / ξ) Filter.atTop (nhds qLam) := by
    simpa only [add_zero, one_mul] using tendsto_sub_mul_pow hq 0 qLam 1 x ξ
  have hden : Filter.Tendsto (fun n : ℕ ↦ 1 - q ^ n * x / ξ) Filter.atTop (nhds 1) := by
    simpa only [add_zero, one_mul] using tendsto_sub_mul_pow hq 0 1 1 x ξ
  simpa only [Pi.div_def, div_one] using hnum.div hden one_ne_zero

/-- Backward lattice ratio limit: $K(x, q^{-n-1}\xi) / K(x, q^{-n}\xi) \to q_\lambda$ as
$n \to \infty$. -/
theorem IsQConvKernelAt.tendsto_backward_ratio {q qLam : ℂ} {K : ℂ → ℂ → ℂ} {x ξ : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hξ : ξ ≠ 0) (N₀ : ℕ)
    (hK : ∀ n : ℕ, N₀ ≤ n → IsQConvKernelAt q qLam K x (q ^ (-n : ℤ) * ξ))
    (hne : ∀ n : ℕ, N₀ ≤ n → K x (q ^ (-n : ℤ) * ξ) ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ K x (q ^ (-n - 1 : ℤ) * ξ) / K x (q ^ (-n : ℤ) * ξ))
      Filter.atTop (nhds qLam) := by
  refine (tendsto_backward_ratio_target (q := q) (qLam := qLam) (x := x) (ξ := ξ) hq).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  exact (IsQConvKernelAt.backward_ratio_eq hq0 hξ (hK n hn) (hne n hn)).symm

/-- Backward geometric growth bound: for every $r > 1$, there exist $N_2$ and $B_2 > 0$ such that
$\lVert K(x, q^{-n} \xi) \rVert \le B_2 r^n \lVert q_\lambda \rVert^n$ for all $n \ge N_2$. -/
theorem IsQConvKernelAt.norm_backward_le {q qLam : ℂ} {K : ℂ → ℂ → ℂ} {x ξ : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hξ : ξ ≠ 0) (N₀ : ℕ)
    (hK : ∀ n : ℕ, N₀ ≤ n → IsQConvKernelAt q qLam K x (q ^ (-n : ℤ) * ξ)) :
    ∀ r : ℝ, 1 < r → ∃ N₂ : ℕ, ∃ B₂ : ℝ, 0 < B₂ ∧
      ∀ n : ℕ, N₂ ≤ n → ‖K x (q ^ (-n : ℤ) * ξ)‖ ≤ B₂ * r ^ n * ‖qLam‖ ^ n := by
  intro r hr
  by_cases hqLam : qLam = 0
  · subst hqLam
    refine ⟨N₀ + 1, 1, one_pos, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hstep := (hK (N₀ + m) (Nat.le_add_right N₀ m)).1
    rw [zero_mul, mul_div_right_comm, div_eq_mul_inv, ← zpow_sub_one₀ hq0,
      show -((N₀ + m : ℕ) : ℤ) - 1 = -((N₀ + 1 + m : ℕ) : ℤ) by push_cast; ring] at hstep
    rw [← hstep, norm_zero]; positivity
  · have hqLam_pos : 0 < ‖qLam‖ := norm_pos_iff.mpr hqLam
    have hden_ne : ∀ᶠ n : ℕ in Filter.atTop, 1 - q ^ n * x / ξ ≠ 0 := by
      simpa only [add_zero, one_mul] using
        (tendsto_sub_mul_pow hq 0 1 1 x ξ).eventually_ne one_ne_zero
    have hnorm : ∀ᶠ n : ℕ in Filter.atTop,
        ‖(qLam - q ^ n * x / ξ) / (1 - q ^ n * x / ξ)‖ ≤ r * ‖qLam‖ := by
      have ht := (tendsto_backward_ratio_target (q := q) (qLam := qLam) (x := x) (ξ := ξ) hq).norm
      exact (ht.eventually (gt_mem_nhds (lt_mul_of_one_lt_left hqLam_pos hr))).mono fun _ h ↦ h.le
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop N₀).and (hden_ne.and hnorm))
    have hstep : ∀ n : ℕ, N₂ ≤ n →
        ‖K x (q ^ (-(n + 1 : ℕ) : ℤ) * ξ)‖ ≤ (r * ‖qLam‖) * ‖K x (q ^ (-n : ℤ) * ξ)‖ := by
      intro n hn
      obtain ⟨hn0, h1n, hbn⟩ := hN₂ n hn
      have hKstep := (hK n hn0).2
      rw [mul_div_right_comm, div_eq_mul_inv, ← zpow_sub_one₀ hq0,
        show (-n - 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by omega] at hKstep
      have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
      have hfrac : (x - qLam * (q ^ (-n : ℤ) * ξ)) / (x - q ^ (-n : ℤ) * ξ) =
          (qLam - q ^ n * x / ξ) / (1 - q ^ n * x / ξ) := by
        rw [zpow_neg, zpow_natCast]
        have hxd : x - (q ^ n)⁻¹ * ξ ≠ 0 := fun hz ↦ h1n <| by
          rw [sub_eq_zero.mp hz, ← mul_assoc, mul_inv_cancel₀ hqn, one_mul, div_self hξ, sub_self]
        rw [div_eq_div_iff hxd h1n]; field_simp [hqn, hξ]; ring
      rw [hKstep, hfrac, norm_mul]
      exact mul_le_mul_of_nonneg_right hbn (norm_nonneg _)
    obtain ⟨B₂, hB₂_pos, hB₂⟩ := eventually_le_mul_pow_of_step
      (f := fun n ↦ ‖K x (q ^ (-n : ℤ) * ξ)‖) (mul_pos (zero_lt_one.trans hr) hqLam_pos) N₂ hstep
    refine ⟨N₂, B₂, hB₂_pos, fun n hn ↦ ?_⟩
    simpa only [mul_pow, mul_assoc] using hB₂ n hn

/-- Bilateral Jackson absolute summability of a $q$-convolution kernel along $\{q^n \xi\}$ when
$0 < \lVert q \rVert < 1$ and $\lVert q_\lambda \rVert < \lVert q \rVert$. -/
theorem IsQConvKernelAt.summable_norm_bilateralJackson {q qLam : ℂ} {K : ℂ → ℂ → ℂ} {x ξ : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (hξ : ξ ≠ 0) (hqLam : ‖qLam‖ < ‖q‖) (N₀ : ℕ)
    (hpos : ∀ n : ℕ, N₀ ≤ n → IsQConvKernelAt q qLam K x (q ^ (n + 1) * ξ))
    (hneg : ∀ n : ℕ, N₀ ≤ n → IsQConvKernelAt q qLam K x (q ^ (-n : ℤ) * ξ)) :
    Summable fun n : ℤ ↦ ‖q ^ n * ξ * K x (q ^ n * ξ)‖ := by
  have hqn_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  set r₁ : ℝ := (1 + ‖q‖⁻¹) / 2
  have hr₁_gt : 1 < r₁ := by
    have : 1 < ‖q‖⁻¹ := (one_lt_inv₀ hqn_pos).mpr hq
    dsimp [r₁]; linarith
  have hqr₁ : ‖q‖ * r₁ < 1 := by
    dsimp [r₁]
    rw [mul_div_assoc', mul_add, mul_one, mul_inv_cancel₀ hqn_pos.ne']
    linarith
  obtain ⟨N₁, B₁, hB₁_pos, hB₁⟩ := IsQConvKernelAt.norm_forward_le hq0 hq hx N₀ hpos r₁ hr₁_gt
  obtain ⟨N₂, B₂, hB₂_pos, r₂, hr₂0, hr₂lt, hB₂⟩ : ∃ N₂ : ℕ, ∃ B₂ : ℝ, 0 < B₂ ∧
      ∃ r₂ : ℝ, 0 ≤ r₂ ∧ r₂ < ‖q‖ ∧
        ∀ n : ℕ, N₂ ≤ n → ‖K x (q ^ (-(n : ℤ)) * ξ)‖ ≤ B₂ * r₂ ^ n := by
    by_cases hqL0 : qLam = 0
    · obtain ⟨N₂, B₂, hB₂_pos, hB₂⟩ :=
        IsQConvKernelAt.norm_backward_le hq0 hq hξ N₀ hneg 2 one_lt_two
      refine ⟨N₂, B₂, hB₂_pos, 0, le_rfl, hqn_pos, fun n hn ↦ ?_⟩
      have h20 : (2 : ℝ) ^ n * ‖(0 : ℂ)‖ ^ n = (0 : ℝ) ^ n := by cases n <;> simp
      calc
        ‖K x (q ^ (-(n : ℤ)) * ξ)‖ ≤ B₂ * 2 ^ n * ‖qLam‖ ^ n := hB₂ n hn
        _ = B₂ * (0 : ℝ) ^ n := by rw [hqL0, mul_assoc, h20]
    · have hqL_pos : 0 < ‖qLam‖ := norm_pos_iff.mpr hqL0
      set r' : ℝ := (1 + ‖q‖ / ‖qLam‖) / 2
      have hr'_gt : 1 < r' := by
        have : 1 < ‖q‖ / ‖qLam‖ := (one_lt_div hqL_pos).mpr hqLam
        dsimp [r']; linarith
      obtain ⟨N₂, B₂, hB₂_pos, hB₂⟩ :=
        IsQConvKernelAt.norm_backward_le hq0 hq hξ N₀ hneg r' hr'_gt
      refine ⟨N₂, B₂, hB₂_pos, r' * ‖qLam‖, by positivity, ?_, fun n hn ↦ ?_⟩
      · dsimp [r']
        rw [div_mul_eq_mul_div, add_mul, one_mul, div_mul_cancel₀ _ hqL_pos.ne']
        linarith
      · simpa only [mul_pow, mul_assoc] using hB₂ n hn
  refine summable_norm_bilateralJackson_of_le (zero_le_one.trans hr₁_gt.le) hqr₁ hr₂0 hr₂lt
    N₁ N₂ (C₁ := B₁) (fun n hn ↦ ?_) hB₂
  simpa only [zpow_natCast] using hB₁ n hn

/-- Bilateral Jackson summability of a $q$-convolution kernel along $\{q^n \xi\}$ when
$0 < \lVert q \rVert < 1$ and $\lVert q_\lambda \rVert < \lVert q \rVert$. -/
theorem IsQConvKernelAt.summable_bilateralJackson {q qLam : ℂ} {K : ℂ → ℂ → ℂ} {x ξ : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (hξ : ξ ≠ 0) (hqLam : ‖qLam‖ < ‖q‖) (N₀ : ℕ)
    (hpos : ∀ n : ℕ, N₀ ≤ n → IsQConvKernelAt q qLam K x (q ^ (n + 1) * ξ))
    (hneg : ∀ n : ℕ, N₀ ≤ n → IsQConvKernelAt q qLam K x (q ^ (-n : ℤ) * ξ)) :
    Summable fun n : ℤ ↦ q ^ n * ξ * K x (q ^ n * ξ) :=
  (IsQConvKernelAt.summable_norm_bilateralJackson hq0 hq hx hξ hqLam N₀ hpos hneg).of_norm

/-! ### Explicit power and Jacobi-theta $q$-convolution kernels -/

/-- First power-type $q$-convolution kernel
$K_1(x, s; q, \lambda) = x^{-\lambda} (q^{\lambda + 1} s / x; q)_\infty / (q s / x; q)_\infty$. -/
noncomputable def convKernel1 (q lam x s : ℂ) : ℂ :=
  x ^ (-lam) *
    (TauCeti.qPochhammerInf (q ^ (lam + 1) * s / x) q / TauCeti.qPochhammerInf (q * s / x) q)

/-- Explicit formula for `QCalculus.convKernel1`. -/
theorem convKernel1_def (q lam x s : ℂ) :
    convKernel1 q lam x s =
      x ^ (-lam) *
        (TauCeti.qPochhammerInf (q ^ (lam + 1) * s / x) q /
          TauCeti.qPochhammerInf (q * s / x) q) := rfl

@[simp, grind =]
theorem convKernel1_zero_right (q lam x : ℂ) : convKernel1 q lam x 0 = x ^ (-lam) := by
  simp [convKernel1_def]

/-- Second power-type $q$-convolution kernel
$K_2(x, s; q, \lambda) = s^{-\lambda} (x / s; q)_\infty / (q^{-\lambda} x / s; q)_\infty$. -/
noncomputable def convKernel2 (q lam x s : ℂ) : ℂ :=
  s ^ (-lam) *
    (TauCeti.qPochhammerInf (x / s) q / TauCeti.qPochhammerInf (q ^ (-lam) * x / s) q)

/-- Explicit formula for `QCalculus.convKernel2`. -/
theorem convKernel2_def (q lam x s : ℂ) :
    convKernel2 q lam x s =
      s ^ (-lam) *
        (TauCeti.qPochhammerInf (x / s) q / TauCeti.qPochhammerInf (q ^ (-lam) * x / s) q) :=
  rfl

@[simp, grind =]
theorem convKernel2_zero_x (q lam s : ℂ) : convKernel2 q lam 0 s = s ^ (-lam) := by
  simp [convKernel2_def]

/-- First Jacobi-theta $q$-convolution kernel $K_1^{(\theta)}(x, s; q, \lambda, b)$. -/
noncomputable def thetaConvKernel1 (q lam b x s : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf (q ^ (lam + 1) * s / x) q * TauCeti.qPochhammerInf (b * x) q *
      TauCeti.qPochhammerInf (q / (b * x)) q) /
    (TauCeti.qPochhammerInf (q * s / x) q * TauCeti.qPochhammerInf (q ^ (-lam) * b * x) q *
      TauCeti.qPochhammerInf (q ^ (lam + 1) / (b * x)) q)

/-- Explicit formula for `QCalculus.thetaConvKernel1`. -/
theorem thetaConvKernel1_def (q lam b x s : ℂ) :
    thetaConvKernel1 q lam b x s =
      (TauCeti.qPochhammerInf (q ^ (lam + 1) * s / x) q * TauCeti.qPochhammerInf (b * x) q *
          TauCeti.qPochhammerInf (q / (b * x)) q) /
        (TauCeti.qPochhammerInf (q * s / x) q * TauCeti.qPochhammerInf (q ^ (-lam) * b * x) q *
          TauCeti.qPochhammerInf (q ^ (lam + 1) / (b * x)) q) := rfl

/-- Second Jacobi-theta $q$-convolution kernel $K_2^{(\theta)}(x, s; q, \lambda, b)$. -/
noncomputable def thetaConvKernel2 (q lam b x s : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf (x / s) q * TauCeti.qPochhammerInf (b * s) q *
      TauCeti.qPochhammerInf (q / (b * s)) q) /
    (TauCeti.qPochhammerInf (q ^ (-lam) * x / s) q * TauCeti.qPochhammerInf (q ^ (-lam) * b * s) q *
      TauCeti.qPochhammerInf (q ^ (lam + 1) / (b * s)) q)

/-- Explicit formula for `QCalculus.thetaConvKernel2`. -/
theorem thetaConvKernel2_def (q lam b x s : ℂ) :
    thetaConvKernel2 q lam b x s =
      (TauCeti.qPochhammerInf (x / s) q * TauCeti.qPochhammerInf (b * s) q *
          TauCeti.qPochhammerInf (q / (b * s)) q) /
        (TauCeti.qPochhammerInf (q ^ (-lam) * x / s) q *
          TauCeti.qPochhammerInf (q ^ (-lam) * b * s) q *
          TauCeti.qPochhammerInf (q ^ (lam + 1) / (b * s)) q) := rfl

private lemma cpow_add_one_mul_div {q lam s x : ℂ} (hq0 : q ≠ 0) :
    q ^ (lam + 1) * (s / q) / x = q ^ lam * s / x := by
  rw [Complex.cpow_add lam 1 hq0, Complex.cpow_one]
  field_simp [hq0]

private lemma cpow_add_one_div_mul {q lam s x : ℂ} (hq0 : q ≠ 0) :
    q ^ (lam + 1) * s / (q * x) = q ^ lam * s / x := by
  rw [Complex.cpow_add lam 1 hq0, Complex.cpow_one]
  field_simp [hq0]

private lemma convKernel1_ratio_shift {q lam x s : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hx : x ≠ 0) (hxs : x ≠ s) (hden : TauCeti.qPochhammerInf (q * s / x) q ≠ 0) :
    TauCeti.qPochhammerInf (q ^ (lam + 1) * (s / q) / x) q /
        TauCeti.qPochhammerInf (q * (s / q) / x) q =
      ((x - q ^ lam * s) / (x - s)) *
        (TauCeti.qPochhammerInf (q ^ (lam + 1) * s / x) q /
          TauCeti.qPochhammerInf (q * s / x) q) := by
  rw [cpow_add_one_mul_div hq0, mul_div_cancel₀ s hq0]
  have hs1 := TauCeti.qPochhammerInf_eq_mul_shift hq (q ^ lam * s / x)
  have hs2 := TauCeti.qPochhammerInf_eq_mul_shift hq (s / x)
  have h1 : q ^ lam * s / x * q = q ^ (lam + 1) * s / x := by
    rw [Complex.cpow_add lam 1 hq0, Complex.cpow_one]; ring
  have h2 : s / x * q = q * s / x := by ring
  rw [h1] at hs1
  rw [h2] at hs2
  have h1sx : 1 - s / x ≠ 0 := fun hz ↦ hxs <| by
    have h : (1 - s / x) * x = x - s := by field_simp [hx]
    rw [hz, zero_mul] at h; exact sub_eq_zero.mp h.symm
  rw [hs1, hs2]
  set P1 := TauCeti.qPochhammerInf (q ^ (lam + 1) * s / x) q
  set P2 := TauCeti.qPochhammerInf (q * s / x) q
  field_simp [hx, sub_ne_zero.mpr hxs, h1sx, hden]

/-- Verification that `QCalculus.convKernel1` satisfies `IsQConvKernelAt q (q ^ lam)` under
branch compatibility `q ^ lam * (q * x) ^ (-lam) = x ^ (-lam)`. -/
theorem isQConvKernelAt_convKernel1 {q lam x s : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0)
    (hxs : x ≠ s) (hbranch : q ^ lam * (q * x) ^ (-lam) = x ^ (-lam))
    (hden : TauCeti.qPochhammerInf (q * s / x) q ≠ 0) :
    IsQConvKernelAt q (q ^ lam) (convKernel1 q lam) x s := by
  refine ⟨?_, ?_⟩
  · simp only [convKernel1_def]
    rw [← mul_assoc, hbranch, cpow_add_one_div_mul hq0, cpow_add_one_mul_div hq0,
      mul_div_mul_left s x hq0, mul_div_cancel₀ s hq0]
  · simp only [convKernel1_def]
    rw [convKernel1_ratio_shift hq0 hq hx hxs hden]
    ring

/-- Positive-base specialization of `QCalculus.isQConvKernelAt_convKernel1` for `q = (r : ℂ)` with
`0 < r < 1` and arbitrary `x ≠ 0`. -/
theorem isQConvKernelAt_convKernel1_of_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (lam x s : ℂ)
    (hx : x ≠ 0) (hxs : x ≠ s)
    (hden : TauCeti.qPochhammerInf ((r : ℂ) * s / x) (r : ℂ) ≠ 0) :
    IsQConvKernelAt (r : ℂ) ((r : ℂ) ^ lam) (convKernel1 (r : ℂ) lam) x s := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have hbranch : (r : ℂ) ^ lam * ((r : ℂ) * x) ^ (-lam) = x ^ (-lam) := by
    rw [Complex.cpow_def_of_ne_zero hr_ne, Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hx),
      Complex.cpow_def_of_ne_zero hx, Complex.log_ofReal_mul hr0 hx,
      ← Complex.ofReal_log hr0.le, ← Complex.exp_add]
    congr 1; ring
  exact isQConvKernelAt_convKernel1 hr_ne hr_norm hx hxs hbranch hden

private lemma convKernel2_ratio_shift {q lam x s : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hs : s ≠ 0) (hxs : x ≠ s)
    (hden : TauCeti.qPochhammerInf (q ^ (-lam) * x / s) q ≠ 0) :
    q ^ lam *
        (TauCeti.qPochhammerInf (x / (s / q)) q /
          TauCeti.qPochhammerInf (q ^ (-lam) * x / (s / q)) q) =
      ((x - q ^ lam * s) / (x - s)) *
        (TauCeti.qPochhammerInf (x / s) q /
          TauCeti.qPochhammerInf (q ^ (-lam) * x / s) q) := by
  have hdiv : ∀ u : ℂ, u / (s / q) = q * u / s := fun u ↦ by field_simp [hq0, hs]
  rw [hdiv x, hdiv (q ^ (-lam) * x)]
  have hs1 := TauCeti.qPochhammerInf_eq_mul_shift hq (x / s)
  have hs2 := TauCeti.qPochhammerInf_eq_mul_shift hq (q ^ (-lam) * x / s)
  have h1 : x / s * q = q * x / s := by ring
  have h2 : q ^ (-lam) * x / s * q = q * (q ^ (-lam) * x) / s := by ring
  rw [h1] at hs1
  rw [h2] at hs2
  have hden_q : TauCeti.qPochhammerInf (q * (q ^ (-lam) * x) / s) q ≠ 0 := by
    rw [hs2] at hden; exact right_ne_zero_of_mul hden
  have h1lam : 1 - q ^ (-lam) * x / s ≠ 0 := by
    rw [hs2] at hden; exact left_ne_zero_of_mul hden
  have h1xs : 1 - x / s ≠ 0 := fun hz ↦ hxs <| by
    have hss : (1 - x / s) * s = s - x := by field_simp [hs]
    rw [hz, zero_mul] at hss; exact (sub_eq_zero.mp hss.symm).symm
  have hqL : q ^ lam * q ^ (-lam) = 1 := by
    rw [← Complex.cpow_add lam (-lam) hq0, add_neg_cancel, Complex.cpow_zero]
  have hfac : (x - q ^ lam * s) / (x - s) =
      q ^ lam * ((1 - q ^ (-lam) * x / s) / (1 - x / s)) := by
    rw [mul_div_assoc', div_eq_div_iff (sub_ne_zero.mpr hxs) h1xs]
    have hq_exp : q ^ lam * (1 - q ^ (-lam) * x / s) = q ^ lam - x / s := by
      calc
        q ^ lam * (1 - q ^ (-lam) * x / s)
            = q ^ lam - (q ^ lam * q ^ (-lam)) * x / s := by ring
        _ = q ^ lam - x / s := by rw [hqL, one_mul]
    rw [hq_exp]
    field_simp [hs]
    ring
  rw [hs1, hs2, hfac]
  set P1 := TauCeti.qPochhammerInf (q * x / s) q
  set P2 := TauCeti.qPochhammerInf (q * (q ^ (-lam) * x) / s) q
  rw [mul_assoc (q ^ lam), div_mul_div_comm,
    show (1 - q ^ (-lam) * x / s) * ((1 - x / s) * P1) =
        ((1 - x / s) * (1 - q ^ (-lam) * x / s)) * P1 by ring,
    show (1 - x / s) * ((1 - q ^ (-lam) * x / s) * P2) =
        ((1 - x / s) * (1 - q ^ (-lam) * x / s)) * P2 by ring,
    mul_div_mul_left _ _ (mul_ne_zero h1xs h1lam)]

/-- Verification that `QCalculus.convKernel2` satisfies `IsQConvKernelAt q (q ^ lam)` under
branch compatibility `(s / q) ^ (-lam) = q ^ lam * s ^ (-lam)`. -/
theorem isQConvKernelAt_convKernel2 {q lam x s : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hs : s ≠ 0)
    (hxs : x ≠ s) (hbranch : (s / q) ^ (-lam) = q ^ lam * s ^ (-lam))
    (hden : TauCeti.qPochhammerInf (q ^ (-lam) * x / s) q ≠ 0) :
    IsQConvKernelAt q (q ^ lam) (convKernel2 q lam) x s := by
  have hdiv : ∀ u : ℂ, u / (s / q) = q * u / s := fun u ↦ by field_simp [hq0, hs]
  refine ⟨?_, ?_⟩
  · simp only [convKernel2_def, hbranch, hdiv]
    rw [show q * (q ^ (-lam) * x) / s = q ^ (-lam) * (q * x) / s by ring, mul_assoc]
  · simp only [convKernel2_def, hbranch]
    rw [mul_comm (q ^ lam) (s ^ (-lam)), mul_assoc (s ^ (-lam)),
      convKernel2_ratio_shift hq0 hq hs hxs hden]
    ring

/-- Positive-base specialization of `QCalculus.isQConvKernelAt_convKernel2` for `q = (r : ℂ)` with
`0 < r < 1` and arbitrary `s ≠ 0`. -/
theorem isQConvKernelAt_convKernel2_of_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (lam x s : ℂ)
    (hs : s ≠ 0) (hxs : x ≠ s)
    (hden : TauCeti.qPochhammerInf ((r : ℂ) ^ (-lam) * x / s) (r : ℂ) ≠ 0) :
    IsQConvKernelAt (r : ℂ) ((r : ℂ) ^ lam) (convKernel2 (r : ℂ) lam) x s := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hr_inv_pos : 0 < r⁻¹ := inv_pos.mpr hr0
  have hr_inv_ne : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_inv_pos.ne'
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have hbranch : (s / (r : ℂ)) ^ (-lam) = (r : ℂ) ^ lam * s ^ (-lam) := by
    rw [show s / (r : ℂ) = ((r⁻¹ : ℝ) : ℂ) * s by rw [div_eq_mul_inv, Complex.ofReal_inv, mul_comm],
      Complex.cpow_def_of_ne_zero (mul_ne_zero hr_inv_ne hs),
      Complex.cpow_def_of_ne_zero hr_ne, Complex.cpow_def_of_ne_zero hs,
      Complex.log_ofReal_mul hr_inv_pos hs, Real.log_inv,
      ← Complex.ofReal_log hr0.le, ← Complex.exp_add]
    push_cast
    congr 1; ring
  exact isQConvKernelAt_convKernel2 hr_ne hr_norm hs hxs hbranch hden

private lemma qPochhammerInf_mul_cpow_div {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {lam w : ℂ}
    (hw : w ≠ 0) :
    TauCeti.qPochhammerInf (q ^ (-lam) * w) q * TauCeti.qPochhammerInf (q ^ (lam + 1) / w) q =
      TauCeti.qTheta q (q ^ (-lam) * w) := by
  rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq, show q * (q ^ (-lam) * w)⁻¹ = q ^ (lam + 1) / w by
    rw [Complex.cpow_add lam 1 hq0, Complex.cpow_one, Complex.cpow_neg]; field_simp [hq0, hw]]

private lemma qTheta_mul_div_qTheta {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (lam w : ℂ)
    (hw : w ≠ 0) (hd1 : TauCeti.qPochhammerInf (q ^ (-lam) * w) q ≠ 0)
    (hd2 : TauCeti.qPochhammerInf (q ^ (lam + 1) / w) q ≠ 0) :
    q ^ lam * ((TauCeti.qPochhammerInf (q * w) q * TauCeti.qPochhammerInf (q / (q * w)) q) /
        (TauCeti.qPochhammerInf (q ^ (-lam) * (q * w)) q *
          TauCeti.qPochhammerInf (q ^ (lam + 1) / (q * w)) q)) =
      (TauCeti.qPochhammerInf w q * TauCeti.qPochhammerInf (q / w) q) /
        (TauCeti.qPochhammerInf (q ^ (-lam) * w) q *
          TauCeti.qPochhammerInf (q ^ (lam + 1) / w) q) := by
  have hqL_ne : q ^ lam ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hqNL_ne : q ^ (-lam) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hth1 : TauCeti.qPochhammerInf w q * TauCeti.qPochhammerInf (q / w) q =
      TauCeti.qTheta q w := by
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq w, div_eq_mul_inv]
  have hth2 : TauCeti.qPochhammerInf (q * w) q * TauCeti.qPochhammerInf (q / (q * w)) q =
      TauCeti.qTheta q (q * w) := by
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq (q * w), div_eq_mul_inv]
  have hth3 := qPochhammerInf_mul_cpow_div (lam := lam) hq0 hq hw
  have hth4 := qPochhammerInf_mul_cpow_div (lam := lam) hq0 hq (mul_ne_zero hq0 hw)
  rw [hth1, hth2, hth3, hth4, show q ^ (-lam) * (q * w) = q * (q ^ (-lam) * w) by ring,
    TauCeti.qTheta_mul_left hq hq0 hw, TauCeti.qTheta_mul_left hq hq0 (mul_ne_zero hqNL_ne hw)]
  have hth3_ne : TauCeti.qTheta q (q ^ (-lam) * w) ≠ 0 := by rw [← hth3]; exact mul_ne_zero hd1 hd2
  have hqL : q ^ lam * q ^ (-lam) = 1 := by
    rw [← Complex.cpow_add lam (-lam) hq0, add_neg_cancel, Complex.cpow_zero]
  set T1 := TauCeti.qTheta q w
  set T2 := TauCeti.qTheta q (q ^ (-lam) * w)
  field_simp [hw, hqL_ne, hqNL_ne, hth3_ne]
  linear_combination T1 * hqL

private lemma thetaConvKernel1_factor (q lam b x s : ℂ) :
    thetaConvKernel1 q lam b x s =
      (TauCeti.qPochhammerInf (q ^ (lam + 1) * s / x) q / TauCeti.qPochhammerInf (q * s / x) q) *
        ((TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (q / (b * x)) q) /
          (TauCeti.qPochhammerInf (q ^ (-lam) * (b * x)) q *
            TauCeti.qPochhammerInf (q ^ (lam + 1) / (b * x)) q)) := by
  rw [thetaConvKernel1_def, mul_assoc (q ^ (-lam)) b x]; ring

/-- Verification that `QCalculus.thetaConvKernel1` satisfies `IsQConvKernelAt q (q ^ lam)` for all
complex bases $0 < \lVert q \rVert < 1$ without branch-cut restrictions. -/
theorem isQConvKernelAt_thetaConvKernel1 {q lam b x s : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hb : b ≠ 0) (hx : x ≠ 0) (hxs : x ≠ s)
    (hden1 : TauCeti.qPochhammerInf (q * s / x) q ≠ 0)
    (hden2 : TauCeti.qPochhammerInf (q ^ (-lam) * b * x) q ≠ 0)
    (hden3 : TauCeti.qPochhammerInf (q ^ (lam + 1) / (b * x)) q ≠ 0) :
    IsQConvKernelAt q (q ^ lam) (thetaConvKernel1 q lam b) x s := by
  have hden2' : TauCeti.qPochhammerInf (q ^ (-lam) * (b * x)) q ≠ 0 := by
    simpa only [mul_assoc] using hden2
  have hqth := qTheta_mul_div_qTheta hq0 hq lam (b * x) (mul_ne_zero hb hx) hden2' hden3
  refine ⟨?_, ?_⟩
  · simp only [thetaConvKernel1_factor]
    rw [show b * (q * x) = q * (b * x) by ring, mul_left_comm (q ^ lam), hqth,
      cpow_add_one_div_mul hq0, cpow_add_one_mul_div hq0, mul_div_mul_left s x hq0,
      mul_div_cancel₀ s hq0]
  · simp only [thetaConvKernel1_factor]
    rw [← mul_assoc, convKernel1_ratio_shift (lam := lam) hq0 hq hx hxs hden1, mul_assoc]

private lemma thetaConvKernel2_factor (q lam b x s : ℂ) :
    thetaConvKernel2 q lam b x s =
      (TauCeti.qPochhammerInf (x / s) q / TauCeti.qPochhammerInf (q ^ (-lam) * x / s) q) *
        ((TauCeti.qPochhammerInf (b * s) q * TauCeti.qPochhammerInf (q / (b * s)) q) /
          (TauCeti.qPochhammerInf (q ^ (-lam) * (b * s)) q *
            TauCeti.qPochhammerInf (q ^ (lam + 1) / (b * s)) q)) := by
  rw [thetaConvKernel2_def, mul_assoc (q ^ (-lam)) b s]; ring

/-- Verification that `QCalculus.thetaConvKernel2` satisfies `IsQConvKernelAt q (q ^ lam)` for all
complex bases $0 < \lVert q \rVert < 1$ without branch-cut restrictions. -/
theorem isQConvKernelAt_thetaConvKernel2 {q lam b x s : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hb : b ≠ 0) (hs : s ≠ 0) (hxs : x ≠ s)
    (hden1 : TauCeti.qPochhammerInf (q ^ (-lam) * x / s) q ≠ 0)
    (hden2 : TauCeti.qPochhammerInf (q ^ (-lam) * b * s) q ≠ 0)
    (hden3 : TauCeti.qPochhammerInf (q ^ (lam + 1) / (b * s)) q ≠ 0) :
    IsQConvKernelAt q (q ^ lam) (thetaConvKernel2 q lam b) x s := by
  have hbw : b * (s / q) ≠ 0 := mul_ne_zero hb (div_ne_zero hs hq0)
  have hqNL_ne : q ^ (-lam) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hth_q : TauCeti.qTheta q (q * (q ^ (-lam) * (b * (s / q)))) ≠ 0 := by
    rw [show q * (q ^ (-lam) * (b * (s / q))) = q ^ (-lam) * (b * s) by field_simp [hq0],
      ← qPochhammerInf_mul_cpow_div (lam := lam) hq0 hq (mul_ne_zero hb hs), ← mul_assoc]
    exact mul_ne_zero hden2 hden3
  have hth_base : TauCeti.qTheta q (q ^ (-lam) * (b * (s / q))) ≠ 0 := fun hz ↦ hth_q <| by
    simpa [hz] using TauCeti.qTheta_mul_left hq hq0 (mul_ne_zero hqNL_ne hbw)
  rw [← qPochhammerInf_mul_cpow_div (lam := lam) hq0 hq hbw] at hth_base
  have hqth := qTheta_mul_div_qTheta hq0 hq lam (b * (s / q)) hbw
    (left_ne_zero_of_mul hth_base) (right_ne_zero_of_mul hth_base)
  rw [show q * (b * (s / q)) = b * s by field_simp [hq0]] at hqth
  have hdiv : ∀ u : ℂ, u / (s / q) = q * u / s := fun u ↦ by field_simp [hq0, hs]
  refine ⟨?_, ?_⟩
  · simp only [thetaConvKernel2_factor, hdiv]
    rw [show q * (q ^ (-lam) * x) / s = q ^ (-lam) * (q * x) / s by ring,
      mul_left_comm (q ^ lam), hqth]
  · simp only [thetaConvKernel2_factor]
    rw [← hqth, mul_comm _ (q ^ lam * _), mul_comm (q ^ lam), mul_assoc,
      convKernel2_ratio_shift hq0 hq hs hxs hden1]
    ring

private lemma nonresonant_lattice_guards {q x ξ : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hξ : ξ ≠ 0) (hnonres : ∀ k : ℤ, q * ξ / x ≠ q ^ k) (m : ℤ) :
    x ≠ q ^ m * ξ ∧ TauCeti.qPochhammerInf (q * (q ^ m * ξ) / x) q ≠ 0 := by
  refine ⟨fun h ↦ hnonres (1 - m) ?_, TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_⟩
  · rw [h, mul_div_mul_right _ _ hξ, zpow_sub₀ hq0, zpow_one]
  · refine hnonres (-(m + k : ℤ)) ?_
    rw [zpow_neg, zpow_add₀ hq0, zpow_natCast, ← one_div,
      eq_div_iff (mul_ne_zero (zpow_ne_zero m hq0) (pow_ne_zero k hq0))]
    rw [← hk]; ring

/-- Bilateral Jackson summability of `QCalculus.thetaConvKernel1` along a non-resonant lattice
$\{q^n \xi\}$ when $0 < \lVert q \rVert < 1$ and $\lVert q^\lambda \rVert < \lVert q \rVert$. -/
theorem summable_bilateralJackson_thetaConvKernel1 {q lam b x ξ : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hb : b ≠ 0) (hx : x ≠ 0) (hξ : ξ ≠ 0)
    (hqLam : ‖q ^ lam‖ < ‖q‖) (hnonres : ∀ k : ℤ, q * ξ / x ≠ q ^ k)
    (hden2 : TauCeti.qPochhammerInf (q ^ (-lam) * b * x) q ≠ 0)
    (hden3 : TauCeti.qPochhammerInf (q ^ (lam + 1) / (b * x)) q ≠ 0) :
    Summable fun n : ℤ ↦ q ^ n * ξ * thetaConvKernel1 q lam b x (q ^ n * ξ) := by
  refine IsQConvKernelAt.summable_bilateralJackson hq0 hq hx hξ hqLam 0
    (fun n _ ↦ ?_) (fun n _ ↦ ?_)
  · obtain ⟨hxs, hden1⟩ := nonresonant_lattice_guards hq0 hq hξ hnonres (n + 1 : ℕ)
    rw [zpow_natCast] at hxs hden1
    exact isQConvKernelAt_thetaConvKernel1 hq0 hq hb hx hxs hden1 hden2 hden3
  · obtain ⟨hxs, hden1⟩ := nonresonant_lattice_guards hq0 hq hξ hnonres (-n : ℤ)
    exact isQConvKernelAt_thetaConvKernel1 hq0 hq hb hx hxs hden1 hden2 hden3

/-- Bilateral Jackson summability of `QCalculus.convKernel1` along a non-resonant lattice
$\{r^n \xi\}$ for $0 < r < 1$ and $\mathrm{Re}(\lambda) > 1$. -/
theorem summable_bilateralJackson_convKernel1_of_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {lam x ξ : ℂ} (hx : x ≠ 0) (hξ : ξ ≠ 0) (hre : 1 < lam.re)
    (hnonres : ∀ k : ℤ, (r : ℂ) * ξ / x ≠ (r : ℂ) ^ k) :
    Summable fun n : ℤ ↦ (r : ℂ) ^ n * ξ * convKernel1 (r : ℂ) lam x ((r : ℂ) ^ n * ξ) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have hqLam : ‖(r : ℂ) ^ lam‖ < ‖(r : ℂ)‖ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0]
    conv_rhs => rw [← Real.rpow_one r]
    exact Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 hre
  refine IsQConvKernelAt.summable_bilateralJackson hr_ne hr_norm hx hξ hqLam 0
    (fun n _ ↦ ?_) (fun n _ ↦ ?_)
  · obtain ⟨hxs, hden1⟩ := nonresonant_lattice_guards hr_ne hr_norm hξ hnonres (n + 1 : ℕ)
    rw [zpow_natCast] at hxs hden1
    exact isQConvKernelAt_convKernel1_of_pos hr0 hr1 lam x _ hx hxs hden1
  · obtain ⟨hxs, hden1⟩ := nonresonant_lattice_guards hr_ne hr_norm hξ hnonres (-n : ℤ)
    exact isQConvKernelAt_convKernel1_of_pos hr0 hr1 lam x _ hx hxs hden1

end QConvKernel

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Summability witness over `ℝ` at $q = 1 / 2$, $\xi = 1$ for the two-sided piecewise geometric
integrand `fun t : ℝ ↦ if |t| ≤ 1 then 1 else t ^ (-2 : ℤ)`. -/
theorem summable_bilateralJackson_witness :
    Summable fun n : ℤ ↦ (1 / 2 : ℝ) ^ n * 1 *
      (fun t : ℝ ↦ if |t| ≤ 1 then 1 else t ^ (-2 : ℤ)) ((1 / 2 : ℝ) ^ n * 1) := by
  refine summable_bilateralJackson_of_rpow (q := (1 / 2 : ℝ)) (ξ := 1)
    (f := fun t : ℝ ↦ if |t| ≤ 1 then 1 else t ^ (-2 : ℤ))
    (by norm_num) (by norm_num) one_ne_zero (C₁ := 1) (C₂ := 1) (α := 0) (β := 2)
    (by norm_num) (by norm_num) 0 1 (fun n _ ↦ ?_) (fun n hn ↦ ?_)
  · have hle : |(1 / 2 : ℝ) ^ (n : ℤ)| ≤ 1 := by
      rw [zpow_natCast, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    simp only [neg_zero, Real.rpow_zero, mul_one]
    split_ifs with h
    · rw [norm_one]
    · exact (h hle).elim
  · have hgt : ¬ |(1 / 2 : ℝ) ^ (-(n : ℤ)) * 1| ≤ 1 := by
      rw [mul_one, zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv,
        abs_of_nonneg (by positivity)]
      have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      linarith
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ (-(n : ℤ)) * 1 := by positivity
    split_ifs with h
    · exact (hgt h).elim
    · rw [Real.norm_of_nonneg (zpow_nonneg hpos _), Real.norm_of_nonneg hpos, one_mul,
        ← Real.rpow_intCast]
      norm_num

/-- Exact evaluation witness: at $q = 1 / 2$, $\xi = 1$, the two-sided bilateral Jackson integral
of `fun t : ℝ ↦ if |t| ≤ 1 then 1 else t ^ (-2 : ℤ)` equals `3 / 2`. -/
theorem bilateralJacksonIntegral_witness :
    bilateralJacksonIntegral (1 / 2 : ℝ) 1
      (fun t : ℝ ↦ if |t| ≤ 1 then 1 else t ^ (-2 : ℤ)) = 3 / 2 := by
  have h1 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n : ℤ) * 1 *
      (if |(1 / 2 : ℝ) ^ (n : ℤ) * 1| ≤ 1 then 1 else ((1 / 2 : ℝ) ^ (n : ℤ) * 1) ^ (-2 : ℤ)))
      2 := by
    have hg := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hg
    refine hg.congr_fun fun n ↦ ?_
    have hle : |(1 / 2 : ℝ) ^ (n : ℤ) * 1| ≤ 1 := by
      rw [mul_one, zpow_natCast, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    split_ifs
    rw [mul_one, mul_one, zpow_natCast]
  have h2 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (-(n + 1 : ℕ) : ℤ) * 1 *
      (if |(1 / 2 : ℝ) ^ (-(n + 1 : ℕ) : ℤ) * 1| ≤ 1 then 1
        else ((1 / 2 : ℝ) ^ (-(n + 1 : ℕ) : ℤ) * 1) ^ (-2 : ℤ))) 1 := by
    have hg := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ = 1 by norm_num] at hg
    refine hg.congr_fun fun n ↦ ?_
    have hgt : ¬ |(1 / 2 : ℝ) ^ (-(n + 1 : ℕ) : ℤ) * 1| ≤ 1 := by
      rw [mul_one, zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv,
        abs_of_nonneg (by positivity)]
      have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_pos n)
      linarith
    split_ifs
    rw [mul_one, zpow_neg, zpow_natCast, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      zpow_natCast, one_div, inv_pow, inv_inv, sq, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul, ← inv_pow, pow_succ', mul_comm]
  rw [bilateralJacksonIntegral_def, (h1.of_nat_of_neg_add_one h2).tsum_eq]
  norm_num

/-- Concrete positive witness for `QCalculus.isQConvKernelAt_convKernel1_of_pos` at $q = 1 / 2$,
$\lambda = 2$, $x = 1$, $s = 1 / 2$, together with nonvanishing of the kernel value. -/
theorem isQConvKernelAt_convKernel1_witness :
    IsQConvKernelAt (1 / 2 : ℂ) ((1 / 2 : ℂ) ^ (2 : ℂ)) (convKernel1 (1 / 2) 2) 1 (1 / 2) ∧
      convKernel1 (1 / 2) 2 1 (1 / 2) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hden : TauCeti.qPochhammerInf ((1 / 2 : ℂ) * (1 / 2) / 1) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hnum : TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ (2 + 1 : ℂ) * (1 / 2) / 1) (1 / 2) ≠ 0 := by
    rw [show (2 + 1 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  refine ⟨?_, ?_⟩
  · simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      isQConvKernelAt_convKernel1_of_pos (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (2 : ℂ) 1 (1 / 2) one_ne_zero (by norm_num) (by simpa using hden)
  · rw [convKernel1_def]
    exact mul_ne_zero (by simp) (div_ne_zero hnum hden)

/-- Concrete positive witness for `QCalculus.isQConvKernelAt_thetaConvKernel1` at $q = 1 / 2$,
$\lambda = 2$, $b = 1 / 5$, $x = 1$, $s = 1 / 2$, together with nonvanishing of the kernel value. -/
theorem isQConvKernelAt_thetaConvKernel1_witness :
    IsQConvKernelAt (1 / 2 : ℂ) ((1 / 2 : ℂ) ^ (2 : ℂ))
        (thetaConvKernel1 (1 / 2) 2 (1 / 5)) 1 (1 / 2) ∧
      thetaConvKernel1 (1 / 2) 2 (1 / 5) 1 (1 / 2) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hden1 : TauCeti.qPochhammerInf ((1 / 2 : ℂ) * (1 / 2) / 1) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hden2 : TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ (-(2 : ℂ)) * (1 / 5) * 1) (1 / 2) ≠ 0 := by
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by rfl, Complex.cpow_natCast]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hden3 : TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ (2 + 1 : ℂ) / ((1 / 5) * 1)) (1 / 2) ≠ 0 := by
    rw [show (2 + 1 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  refine ⟨isQConvKernelAt_thetaConvKernel1 (by norm_num) hq (by norm_num) one_ne_zero (by norm_num)
    hden1 hden2 hden3, ?_⟩
  rw [thetaConvKernel1_def]
  have hn1 : TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ (2 + 1 : ℂ) * (1 / 2) / 1) (1 / 2) ≠ 0 := by
    rw [show (2 + 1 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hn2 : TauCeti.qPochhammerInf ((1 / 5 : ℂ) * 1) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hn3 : TauCeti.qPochhammerInf ((1 / 2 : ℂ) / ((1 / 5) * 1)) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ by
      have hnorm : ‖((1 / 2 : ℂ) / ((1 / 5 : ℂ) * 1)) * (1 / 2) ^ k‖ = 1 := by
        rw [hk, norm_one]
      rw [norm_mul, norm_div, norm_mul, norm_one, mul_one, norm_pow] at hnorm
      have h12 : ‖(1 / 2 : ℂ)‖ = 2⁻¹ := by norm_num
      have h15 : ‖(1 / 5 : ℂ)‖ = 5⁻¹ := by norm_num
      rw [h12, h15, inv_pow] at hnorm
      have hk_eq : (2 : ℝ) ^ k = 5 / 2 := by field_simp at hnorm ⊢; linarith
      rcases k with _ | _ | k
      · norm_num at hk_eq
      · norm_num at hk_eq
      · have hge : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ k + 2)
          norm_num at this; exact this
        linarith
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hn1 hn2) hn3)
    (mul_ne_zero (mul_ne_zero hden1 hden2) hden3)

/-- Concrete bilateral Jackson summability witness for `QCalculus.thetaConvKernel1` on the
non-resonant lattice $\{(1 / 2)^n \cdot (1 / 3)\}$ at $\lambda = 2$, $b = 1 / 5$, $x = 1$. -/
theorem summable_bilateralJackson_thetaConvKernel1_witness :
    Summable fun n : ℤ ↦ (1 / 2 : ℂ) ^ n * (1 / 3) *
      thetaConvKernel1 (1 / 2) 2 (1 / 5) 1 ((1 / 2 : ℂ) ^ n * (1 / 3)) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hqLam : ‖(1 / 2 : ℂ) ^ (2 : ℂ)‖ < ‖(1 / 2 : ℂ)‖ := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by rfl, Complex.cpow_natCast]; norm_num
  have hnonres : ∀ k : ℤ, (1 / 2 : ℂ) * (1 / 3) / 1 ≠ (1 / 2 : ℂ) ^ k := fun k hk ↦ by
    have hnorm := congrArg norm hk
    rw [norm_div, norm_mul, norm_zpow, norm_one, div_one] at hnorm
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
    rw [h12, h13, one_div, one_div, inv_zpow] at hnorm
    have hk_eq : (2 : ℝ) ^ k = 6 := by field_simp at hnorm ⊢; linarith
    rcases le_or_gt k 2 with hk2 | hk3
    · have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
      norm_num at this; linarith
    · have : (2 : ℝ) ^ (3 : ℤ) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this; linarith
  have hden2 : TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ (-(2 : ℂ)) * (1 / 5) * 1) (1 / 2) ≠ 0 := by
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by rfl, Complex.cpow_natCast]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hden3 : TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ (2 + 1 : ℂ) / ((1 / 5) * 1)) (1 / 2) ≠ 0 := by
    rw [show (2 + 1 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  exact summable_bilateralJackson_thetaConvKernel1 (by norm_num) hq (by norm_num) one_ne_zero
    (by norm_num) hqLam hnonres hden2 hden3

/-- Non-tautology witness: the constant kernel `1` does not satisfy `IsQConvKernelAt` with
`qLam = 1 / 4`. -/
theorem not_isQConvKernelAt_const_witness :
    ¬ IsQConvKernelAt (1 / 2 : ℂ) (1 / 4) (fun _ _ ↦ 1) 1 (1 / 2) := by
  intro h
  have h1 := h.1
  norm_num at h1

/-- Sharpness non-summability witness at $q = 1$: the bilateral series fails to be summable
when $q = 1$. -/
theorem not_summable_bilateralJackson_one_witness :
    ¬ Summable fun n : ℤ ↦ (1 : ℝ) ^ n * 1 *
      (fun t : ℝ ↦ if |t| ≤ 1 then 1 else t ^ (-2 : ℤ)) ((1 : ℝ) ^ n * 1) := by
  intro hs
  have hlim := hs.tendsto_cofinite_zero
  have hconst : (fun n : ℤ ↦ (1 : ℝ) ^ n * 1 *
      (fun t : ℝ ↦ if |t| ≤ 1 then 1 else t ^ (-2 : ℤ)) ((1 : ℝ) ^ n * 1)) =
      fun _ ↦ (1 : ℝ) := funext fun n ↦ by simp
  rw [hconst] at hlim
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim
  norm_num at h1

/-- Sharpness non-summability witness at the critical exponent $\alpha = 1$ ($f(t) = t^{-1}$) for
$q = 1 / 2$. -/
theorem not_summable_bilateralJackson_inv_witness :
    ¬ Summable fun n : ℤ ↦ (1 / 2 : ℝ) ^ n * 1 * ((1 / 2 : ℝ) ^ n * 1)⁻¹ := by
  intro hs
  have hlim := hs.tendsto_cofinite_zero
  have hconst : (fun n : ℤ ↦ (1 / 2 : ℝ) ^ n * 1 * ((1 / 2 : ℝ) ^ n * 1)⁻¹) =
      fun _ ↦ (1 : ℝ) := funext fun n ↦ mul_inv_cancel₀ (by positivity)
  rw [hconst] at hlim
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim
  norm_num at h1

end Witnesses

end QCalculus
