module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.DuhamelBounds
public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.IntervalBounds

/-!
# Stochastic Duhamel Increment Helpers for Microscopic SHE Solutions

Provides positive-time moment reductions from narrow-wedge parabolic bounds, pathwise
kernel-integral identities, measurable jump-envelope bounds, and stochastic analysis helpers
for the Duhamel noise term of `IsUpgradedMicroscopicHeat` processes.

## Main definitions

- `duhamelNoiseTerm`: the Duhamel stochastic noise integral term on `[a, τ]`.

## Main results

- `hasMicroscopicMomentBoundsOn_of_narrowWedge`: uniform positive-time $L^{2p}$ bounds on
  `[a, T]` (`0 < a`) from narrow-wedge parabolic moment bounds.
- `pathwiseKernelIntegral_split_sub`, `pathwiseKernelIntegral_sub_kernel`: splitting and
  kernel-difference identities for `DiscreteHeat.pathwiseKernelIntegral`.
- `exists_jump_envelope_of_upgraded`, `exists_jump_envelope_exp_bound`: measurable jump
  envelopes dominating weighted martingale jump sums over an interval.
- `integral_V_pow16_le_of_weighted_kernel_bound`: $L^{16}$ bound under a weighted kernel
  hypothesis for `IsUpgradedMicroscopicHeat` processes.
- `lintegral_rpow32_le_of_tendsto_ae`,
  `measurable_integrable_and_integral_intervalIntegral_le`: $L^{32}$ a.e.-limit and càdlàg
  interval-integral measurability and integrability helpers.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section NarrowWedgeReduction

/-- A process satisfying `HasMicroscopicNarrowWedgeMomentBounds T P Z` satisfies uniform
sub-exponential $L^{2p}$ bounds `HasMicroscopicMomentBoundsOn a T P Z` on every `[a, T]` with
`0 < a`. -/
theorem hasMicroscopicMomentBoundsOn_of_narrowWedge {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {T a : ℝ} (ha : 0 < a) {P : ∀ N : ℕ, Measure (Ω N)}
    {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    (hNW : HasMicroscopicNarrowWedgeMomentBounds T P Z) :
    HasMicroscopicMomentBoundsOn a T P Z := by
  intro p hp
  obtain ⟨κ, hκ, C, hC, hev⟩ := hNW p hp
  refine ⟨κ, hκ, C * (a ^ p)⁻¹, by positivity, hev.mono fun N hN t ht x ↦ ?_⟩
  obtain ⟨hint, hbd⟩ := hN t ⟨ha.le.trans ht.1, ht.2⟩ x
  refine ⟨hint, hbd.trans ?_⟩
  have hden_pos : 0 < a ^ p := pow_pos ha p
  have hle_base : a ≤ t + ((N : ℝ) ^ 2)⁻¹ := by
    have hinv : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
    linarith [ht.1]
  have hpow_le : a ^ p ≤ (t + ((N : ℝ) ^ 2)⁻¹) ^ p := pow_le_pow_left₀ ha.le hle_base p
  have hinv_le : ((t + ((N : ℝ) ^ 2)⁻¹) ^ p)⁻¹ ≤ (a ^ p)⁻¹ :=
    inv_anti₀ hden_pos hpow_le
  have hexp_nn : 0 ≤ Real.exp (2 * (p : ℝ) * κ * |(x : ℝ)| / (N : ℝ)) :=
    (Real.exp_pos _).le
  calc C * ((t + ((N : ℝ) ^ 2)⁻¹) ^ p)⁻¹ *
        Real.exp (2 * (p : ℝ) * κ * |(x : ℝ)| / (N : ℝ))
      ≤ C * (a ^ p)⁻¹ * Real.exp (2 * (p : ℝ) * κ * |(x : ℝ)| / (N : ℝ)) := by
          gcongr

end NarrowWedgeReduction

section DuhamelSubAndJumpHelpers

/-- Splitting identity for `pathwiseKernelIntegral` across `[a, τ₁]` and `[τ₁, τ₂]` when
comparing two kernels `K₁` (on `[a, τ₁]`) and `K₂` (on `[a, τ₂]`). -/
lemma pathwiseKernelIntegral_split_sub {a τ₁ τ₂ : ℝ} (_haτ : a ≤ τ₁)
    (_hτ₁₂ : τ₁ ≤ τ₂) (S : Finset ℤ) (K₁ K'₁ K₂ K'₂ m : ℝ → ℤ → ℝ)
    (hInt1 : ∀ y ∈ S, IntervalIntegrable (fun u ↦ K'₁ u y * (m u y - m a y)) volume a τ₁)
    (hInt2a : ∀ y ∈ S,
      IntervalIntegrable (fun u ↦ K'₂ u y * (m u y - m a y)) volume a τ₁)
    (hInt2b : ∀ y ∈ S,
      IntervalIntegrable (fun u ↦ K'₂ u y * (m u y - m τ₁ y)) volume τ₁ τ₂)
    (hIntK2 : ∀ y ∈ S, IntervalIntegrable (fun u ↦ K'₂ u y) volume τ₁ τ₂)
    (hFTC2 : ∀ y ∈ S, ∫ u in τ₁..τ₂, K'₂ u y = K₂ τ₂ y - K₂ τ₁ y) :
    DiscreteHeat.pathwiseKernelIntegral a τ₂ S K₂ K'₂ m -
        DiscreteHeat.pathwiseKernelIntegral a τ₁ S K₁ K'₁ m =
      DiscreteHeat.pathwiseKernelIntegral a τ₁ S (fun u y ↦ K₂ u y - K₁ u y)
        (fun u y ↦ K'₂ u y - K'₁ u y) m +
        DiscreteHeat.pathwiseKernelIntegral τ₁ τ₂ S K₂ K'₂ m := by
  simp only [DiscreteHeat.pathwiseKernelIntegral_def, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have h2b_full :
      IntervalIntegrable (fun u ↦ K'₂ u y * (m u y - m a y)) volume τ₁ τ₂ := by
    have heq : (fun u ↦ K'₂ u y * (m u y - m a y)) = fun u ↦
        K'₂ u y * (m u y - m τ₁ y) + (m τ₁ y - m a y) * K'₂ u y := by ext u; ring
    rw [heq]
    exact (hInt2b y hy).add ((hIntK2 y hy).const_mul _)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hInt2a y hy) h2b_full
  have hint_2b_split : ∫ u in τ₁..τ₂, K'₂ u y * (m u y - m a y) =
      (∫ u in τ₁..τ₂, K'₂ u y * (m u y - m τ₁ y)) +
        (m τ₁ y - m a y) * (K₂ τ₂ y - K₂ τ₁ y) := by
    have heq : (fun u ↦ K'₂ u y * (m u y - m a y)) = fun u ↦
        K'₂ u y * (m u y - m τ₁ y) + (m τ₁ y - m a y) * K'₂ u y := by ext u; ring
    rw [heq, intervalIntegral.integral_add (hInt2b y hy) ((hIntK2 y hy).const_mul _),
      intervalIntegral.integral_const_mul, hFTC2 y hy]
  have hint_diff : ∫ u in a..τ₁, (K'₂ u y - K'₁ u y) * (m u y - m a y) =
      (∫ u in a..τ₁, K'₂ u y * (m u y - m a y)) -
        ∫ u in a..τ₁, K'₁ u y * (m u y - m a y) := by
    have heq : (fun u ↦ (K'₂ u y - K'₁ u y) * (m u y - m a y)) = fun u ↦
        K'₂ u y * (m u y - m a y) - K'₁ u y * (m u y - m a y) := by ext u; ring
    rw [heq, intervalIntegral.integral_sub (hInt2a y hy) (hInt1 y hy)]
  rw [← hsplit, hint_2b_split, hint_diff]
  ring

/-- Constructs a measurable jump envelope `J : Ω → ℝ` dominating the Rosenthal jump sum
`|∑ y ∈ S, K τ y * (M' τ y - mLeft y)|` simultaneously for all `τ ∈ Ioc a b` (without
requiring `b - a ≤ 1`), by partitioning `[a, b]` into `⌈b - a⌉` unit-length subintervals and
applying `IntervalBounds.exists_interval_sup_bound_of_upgraded` with weighted discrete Hölder. -/
lemma exists_jump_envelope_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCxi : 0 ≤ C_xi)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ (N : ℝ) ^ 2 * T)
    (S : Finset ℤ) (K : ℝ → ℤ → ℝ) {Ksum : ℝ} (hKsum_nn : 0 ≤ Ksum)
    (hKsum : ∀ u ∈ Ioc a b, ∑ y ∈ S, |K u y| ≤ Ksum)
    {W : ℤ → ℝ} (hW_nn : ∀ y ∈ S, 0 ≤ W y)
    (hW_bd : ∀ u ∈ Ioc a b, ∀ y ∈ S, |K u y| ≤ W y)
    (r : ℕ) {B : ℤ → ℝ} (hB_nn : ∀ y ∈ S, 0 ≤ B y)
    (hZ_int : ∀ u ∈ Icc a b, ∀ y ∈ S, ∀ z ∈ ({y - 1, y, y + 1} : Finset ℤ),
      Integrable (fun om ↦ |Z' u z om| ^ (2 * 2 ^ r)) μ)
    (hZ_bd : ∀ u ∈ Icc a b, ∀ y ∈ S, ∀ z ∈ ({y - 1, y, y + 1} : Finset ℤ),
      ∫ om, |Z' u z om| ^ (2 * 2 ^ r) ∂μ ≤ B y) :
    let q : ℕ := 2 * 2 ^ r
    let C_d : ℝ := (3 : ℝ) ^ q * ((|α| / 2) ^ q + (|α| / 2) ^ q + (|α| + C_D) ^ q)
    let C_M : ℝ := (3 : ℝ) ^ q * (2 + C_d)
    let C_sup : ℝ := (3 : ℝ) ^ q * (1 + C_d + ((q : ℝ) / ((q : ℝ) - 1)) ^ q * C_M)
    ∃ J : Ω → ℝ, Measurable J ∧ 0 ≤ J ∧ Integrable (fun om ↦ J om ^ q) μ ∧
      (∀ᵐ om ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
        (∀ y ∈ S, Tendsto (fun u ↦ microscopicHeatMartingale α Z' D' u y om)
          (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
        |∑ y ∈ S, K τ y * (microscopicHeatMartingale α Z' D' τ y om - mLeft y)| ≤ J om) ∧
      ∫ om, J om ^ q ∂μ ≤
        C_xi ^ q * ((N : ℝ) ^ (2 ^ r))⁻¹ * Ksum ^ (q - 1) * C_sup *
          ((Nat.ceil (b - a) : ℝ) * ∑ y ∈ S, W y * B y) := by
  intro q C_d C_M C_sup
  let M' := microscopicHeatMartingale α Z' D'
  let T_N : ℝ := (N : ℝ) ^ 2 * T
  have hq2 : 2 ≤ q := by
    have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ⟨0, measurable_const, le_rfl,
      (integrable_zero _ _ μ).congr (.of_forall fun _ ↦ by
        simp [zero_pow (by omega : q ≠ 0)]),
      Eventually.of_forall fun _ _ hτ ↦ by simp at hτ, ?_⟩
    simp only [Pi.zero_apply, zero_pow (by omega : q ≠ 0), integral_zero, sub_self,
      Nat.ceil_zero, Nat.cast_zero, zero_mul, mul_zero, le_refl]
  · let M : ℕ := Nat.ceil (b - a)
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
      intro hM0
      have hle : b - a ≤ 0 := by simpa [M, hM0] using Nat.le_ceil (b - a)
      linarith)
    have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hba_le_M : b - a ≤ (M : ℝ) := Nat.le_ceil (b - a)
    let ak : Fin M → ℝ := fun k ↦ a + (k.1 : ℝ) * ((b - a) / (M : ℝ))
    let bk : Fin M → ℝ := fun k ↦ a + ((k.1 : ℝ) + 1) * ((b - a) / (M : ℝ))
    have hak_bk : ∀ k : Fin M, ak k ≤ bk k := fun k ↦ by
      dsimp only [ak, bk]
      have hdiv : 0 ≤ (b - a) / (M : ℝ) := div_nonneg hba_pos.le hM_real.le
      nlinarith
    have hlen_le : ∀ k : Fin M, bk k - ak k ≤ 1 := fun k ↦ by
      have heq : bk k - ak k = (b - a) / (M : ℝ) := by dsimp only [ak, bk]; ring
      rw [heq, div_le_one hM_real]; exact hba_le_M
    have hak_ge : ∀ k : Fin M, a ≤ ak k := fun k ↦ by
      dsimp only [ak]
      have : 0 ≤ (k.1 : ℝ) * ((b - a) / (M : ℝ)) := by positivity
      linarith
    have hbk_le : ∀ k : Fin M, bk k ≤ b := fun k ↦ by
      dsimp only [bk]
      have hk1 : (k.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast k.2
      have hmul : ((k.1 : ℝ) + 1) * ((b - a) / (M : ℝ)) ≤
          (M : ℝ) * ((b - a) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hk1 (div_nonneg hba_pos.le hM_real.le)
      rw [mul_div_cancel₀ _ hM_real.ne'] at hmul
      linarith
    have hIcc_sub : ∀ k : Fin M, Icc (ak k) (bk k) ⊆ Icc a b := fun k u hu ↦
      ⟨(hak_ge k).trans hu.1, hu.2.trans (hbk_le k)⟩
    have hcover : ∀ τ ∈ Ioc a b, ∃ k : Fin M, τ ∈ Ioc (ak k) (bk k) := fun τ hτ ↦ by
      let idx : ℕ := min (M - 1) (Nat.ceil ((τ - a) / ((b - a) / (M : ℝ))) - 1)
      have hidx_lt : idx < M := lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hM_pos zero_lt_one)
      let step : ℝ := (b - a) / (M : ℝ)
      have hstep_pos : 0 < step := div_pos hba_pos hM_real
      let j : ℕ := Nat.ceil ((τ - a) / step) - 1
      have hceil_pos : 1 ≤ Nat.ceil ((τ - a) / step) := by
        rw [Nat.succ_le_iff, Nat.ceil_pos]
        exact div_pos (sub_pos.mpr hτ.1) hstep_pos
      have hratio_pos : 0 < (τ - a) / step := div_pos (sub_pos.mpr hτ.1) hstep_pos
      have hratio_le_M : (τ - a) / step ≤ (M : ℝ) := by
        dsimp only [step]
        rw [div_div_eq_mul_div, div_le_iff₀ hba_pos]
        have h1 : τ - a ≤ b - a := sub_le_sub_right hτ.2 a
        nlinarith
      have hceil_le_M : Nat.ceil ((τ - a) / step) ≤ M := Nat.ceil_le.mpr hratio_le_M
      have hj_lt : j < M := by dsimp only [j]; omega
      refine ⟨⟨j, hj_lt⟩, ?_, ?_⟩
      · have hj_lt_ratio : (j : ℝ) < (τ - a) / step := by
          by_contra! hle
          have hceil_le_j : Nat.ceil ((τ - a) / step) ≤ j := Nat.ceil_le.mpr hle
          dsimp only [j] at hceil_le_j; omega
        have hmul := (lt_div_iff₀ hstep_pos).mp hj_lt_ratio
        dsimp only [ak]
        linarith
      · have hj1_eq : j + 1 = Nat.ceil ((τ - a) / step) := by dsimp only [j]; omega
        have hratio_le_j1 : (τ - a) / step ≤ ((j : ℝ) + 1) := by
          have : ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [this, hj1_eq]
          exact Nat.le_ceil _
        have hmul := (div_le_iff₀ hstep_pos).mp hratio_le_j1
        dsimp only [bk]
        linarith
    have hsup_exists : ∀ (k : Fin M) (y : S),
        ∃ supZ : Ω → ℝ, Measurable supZ ∧ 0 ≤ supZ ∧
          (∀ᵐ om ∂μ, ∀ u ∈ Icc (ak k) (bk k), |Z' u y.1 om| ≤ supZ om) ∧
          Integrable (fun om ↦ supZ om ^ q) μ ∧
          ∫ om, supZ om ^ q ∂μ ≤ C_sup * B y.1 := fun k y ↦ by
      refine exists_interval_sup_bound_of_upgraded hN hCD hU (hak_bk k)
        (ha.trans (hak_ge k)) ((hbk_le k).trans hb) (hlen_le k) y.1 r
        (fun u hu z hz ↦ hZ_int u (hIcc_sub k hu) y.1 y.2 z hz)
        (hB_nn y.1 y.2) (fun u hu z hz ↦ hZ_bd u (hIcc_sub k hu) y.1 y.2 z hz)
    choose supZ hsup_m hsup_nn hsup_ae hsup_int hsup_bd using hsup_exists
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let cN : ℝ := C_xi * (N : ℝ) ^ (-(1 / 2 : ℝ))
    have hcN_nn : 0 ≤ cN := mul_nonneg hCxi (by positivity)
    let sumPow : Ω → ℝ := fun om ↦
      ∑ y ∈ S.attach, W y.1 * ∑ k : Fin M, supZ k y om ^ q
    have hsumPow_m : Measurable sumPow :=
      Finset.measurable_sum S.attach fun y _ ↦
        (Finset.measurable_sum Finset.univ fun k _ ↦
          (hsup_m k y).pow_const q).const_mul _
    have hsumPow_nn : ∀ om, 0 ≤ sumPow om := fun om ↦
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (hW_nn y.1 y.2)
        (Finset.sum_nonneg fun k _ ↦ pow_nonneg (hsup_nn k y om) q)
    let coeff : ℝ := cN * Ksum ^ (((q : ℝ) - 1) / (q : ℝ))
    have hcoeff_nn : 0 ≤ coeff := by
      dsimp only [coeff]
      exact mul_nonneg hcN_nn (Real.rpow_nonneg hKsum_nn _)
    let J : Ω → ℝ := fun om ↦ coeff * sumPow om ^ (1 / (q : ℝ))
    have hJ_m : Measurable J := (hsumPow_m.pow_const _).const_mul _
    have hJ_nn : 0 ≤ J := fun om ↦ mul_nonneg hcoeff_nn (Real.rpow_nonneg (hsumPow_nn om) _)
    have hJ_pow_eq : (fun om ↦ J om ^ q) = fun om ↦
        (C_xi ^ q * ((N : ℝ) ^ (2 ^ r))⁻¹ * Ksum ^ (q - 1)) * sumPow om := by
      ext om
      dsimp only [J, coeff]
      rw [mul_pow, mul_pow]
      have hcN_q : cN ^ q = C_xi ^ q * ((N : ℝ) ^ (2 ^ r))⁻¹ := by
        dsimp only [cN]
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 2 : ℝ))) q,
          ← Real.rpow_mul hN_pos.le]
        have hexp : -(1 / 2 : ℝ) * (q : ℝ) = -(2 ^ r : ℕ) := by
          have : (q : ℝ) = 2 * ((2 ^ r : ℕ) : ℝ) := by dsimp only [q]; push_cast; ring
          rw [this]; ring
        rw [hexp, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
      have hK_q : (Ksum ^ (((q : ℝ) - 1) / (q : ℝ))) ^ q = Ksum ^ (q - 1) := by
        rw [← Real.rpow_natCast _ q, ← Real.rpow_mul hKsum_nn]
        have hexp : (((q : ℝ) - 1) / (q : ℝ)) * (q : ℝ) = ((q - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          field_simp [hq_pos.ne']
        rw [hexp, Real.rpow_natCast]
      have hs_q : (sumPow om ^ (1 / (q : ℝ))) ^ q = sumPow om := by
        rw [← Real.rpow_natCast _ q, ← Real.rpow_mul (hsumPow_nn om)]
        have hexp : (1 / (q : ℝ)) * (q : ℝ) = 1 := by field_simp [hq_pos.ne']
        rw [hexp, Real.rpow_one]
      rw [hcN_q, hK_q, hs_q]
    have hsumPow_int : Integrable sumPow μ :=
      integrable_finsetSum S.attach fun y _ ↦
        (integrable_finsetSum Finset.univ fun k _ ↦ hsup_int k y).const_mul _
    have hJ_int : Integrable (fun om ↦ J om ^ q) μ := by
      rw [hJ_pow_eq]; exact hsumPow_int.const_mul _
    have hae_Z : ∀ᵐ om ∂μ, ∀ (k : Fin M) (y : S) (u : ℝ),
        u ∈ Icc (ak k) (bk k) → |Z' u y.1 om| ≤ supZ k y om := by
      rw [ae_all_iff]
      intro k
      rw [ae_all_iff]
      intro y
      exact hsup_ae k y
    have hJ_jump : ∀ᵐ om ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
        (∀ y ∈ S,
          Tendsto (fun u ↦ M' u y om) (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
        |∑ y ∈ S, K τ y * (M' τ y om - mLeft y)| ≤ J om := by
      filter_upwards [hae_Z] with om hZ_om τ hτ mLeft hmLeft
      obtain ⟨k, hk_Ioc⟩ := hcover τ hτ
      have hτ_TN : τ ∈ Ioc 0 T_N := ⟨ha.trans_lt hτ.1, hτ.2.trans hb⟩
      have hmem_filt : Icc a b ∈ 𝓝[Iio τ ∩ Icc 0 T_N] τ :=
        mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hτ.1,
          fun u ⟨hua, huτ, _⟩ ↦ ⟨hua.le, huτ.le.trans hτ.2⟩⟩
      have hle_filt : 𝓝[Iio τ ∩ Icc 0 T_N] τ ≤ 𝓝[Iio τ ∩ Icc a b] τ :=
        nhdsWithin_le_iff.mpr (inter_mem
          (mem_of_superset self_mem_nhdsWithin fun _ hu ↦ hu.1) hmem_filt)
      have hmem_k : Icc (ak k) (bk k) ∈ 𝓝[Iio τ ∩ Icc 0 T_N] τ :=
        mem_nhdsWithin.mpr ⟨Ioi (ak k), isOpen_Ioi, hk_Ioc.1,
          fun u ⟨hua, huτ, _⟩ ↦ ⟨hua.le, huτ.le.trans hk_Ioc.2⟩⟩
      have hsite : ∀ y : S, |M' τ y.1 om - mLeft y.1| ≤ cN * supZ k y om := fun y ↦ by
        have hm_y :
            Tendsto (fun u ↦ M' u y.1 om) (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 (mLeft y.1)) :=
          (hmLeft y.1 y.2).mono_left hle_filt
        obtain ⟨zLeft, hzLeft_tend⟩ :=
          (hU.Z'_cad om y.1).2 ⟨τ, ⟨hτ_TN.1.le, hτ_TN.2⟩⟩
        have hz_tend :
            Tendsto (fun u ↦ Z' u y.1 om) (𝓝[Iio τ ∩ Icc 0 T_N] τ) (𝓝 zLeft) := by
          rw [Metric.tendsto_nhdsWithin_nhds] at hzLeft_tend ⊢
          intro δ hδ
          obtain ⟨ε, hε, h_ball⟩ := hzLeft_tend δ hδ
          refine ⟨ε, hε, fun u hu hdist ↦ ?_⟩
          exact h_ball (x := ⟨u, hu.2⟩) (Subtype.coe_lt_coe.mp hu.1) hdist
        have hne : (𝓝[Iio τ ∩ Icc 0 T_N] τ).NeBot :=
          DiscreteHeat.nhdsWithin_Iio_inter_Icc_neBot hτ_TN
        have hz_abs : |zLeft| ≤ supZ k y om :=
          le_of_tendsto hz_tend.abs (mem_of_superset hmem_k fun u hu ↦ hZ_om k y u hu)
        have hjm := hU.jump_bd om y.1 τ hτ_TN (mLeft y.1) zLeft hm_y hz_tend
        exact hjm.trans (mul_le_mul_of_nonneg_left hz_abs hcN_nn)
      have hsum_le : |∑ y ∈ S, K τ y * (M' τ y om - mLeft y)| ≤
          cN * ∑ y ∈ S, |K τ y| *
            (fun z ↦ if hz : z ∈ S then supZ k ⟨z, hz⟩ om else 0) y := by
        calc |∑ y ∈ S, K τ y * (M' τ y om - mLeft y)|
            ≤ ∑ y ∈ S, |K τ y * (M' τ y om - mLeft y)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ y ∈ S, |K τ y| * |M' τ y om - mLeft y| :=
              Finset.sum_congr rfl fun y _ ↦ abs_mul _ _
          _ ≤ ∑ y ∈ S, |K τ y| * (cN * if hz : y ∈ S then supZ k ⟨y, hz⟩ om else 0) :=
              Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
                (by simpa [hy] using hsite ⟨y, hy⟩) (abs_nonneg _)
          _ = cN * ∑ y ∈ S, |K τ y| * (if hz : y ∈ S then supZ k ⟨y, hz⟩ om else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
      let g : ℤ → ℝ := fun z ↦ if hz : z ∈ S then supZ k ⟨z, hz⟩ om else 0
      have hg_nn : ∀ y ∈ S, 0 ≤ g y := fun y hy ↦ by
        simp only [g, hy, ↓reduceDIte]; exact hsup_nn k ⟨y, hy⟩ om
      have hholder := finset_sum_pow_le_of_weighted S (w := fun y ↦ |K τ y|)
        (fun y _ ↦ abs_nonneg _) hg_nn (by omega : 1 ≤ q)
      have hpow_le : (∑ y ∈ S, |K τ y| * g y) ^ q ≤
          Ksum ^ (q - 1) * sumPow om := by
        refine hholder.trans ?_
        have h1 : (∑ y ∈ S, |K τ y|) ^ (q - 1) ≤ Ksum ^ (q - 1) :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hKsum τ hτ) _
        have h2 : ∑ y ∈ S, |K τ y| * g y ^ q ≤ sumPow om := by
          have heq_attach : ∑ y ∈ S.attach, |K τ y.1| * supZ k y om ^ q =
              ∑ y ∈ S, |K τ y| * g y ^ q := by
            rw [← Finset.sum_attach S fun y ↦ |K τ y| * g y ^ q]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp only [g, y.2, ↓reduceDIte]
          rw [← heq_attach]
          dsimp only [sumPow]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          exact mul_le_mul (hW_bd τ hτ y.1 y.2)
            (Finset.single_le_sum (f := fun j ↦ supZ j y om ^ q)
              (fun j _ ↦ pow_nonneg (hsup_nn j y om) q) (Finset.mem_univ k))
            (pow_nonneg (hsup_nn k y om) q) (hW_nn y.1 y.2)
        exact mul_le_mul h1 h2 (Finset.sum_nonneg fun y hy ↦
          mul_nonneg (abs_nonneg _) (pow_nonneg (hg_nn y hy) q)) (pow_nonneg hKsum_nn _)
      have hroot : ∑ y ∈ S, |K τ y| * g y ≤
          Ksum ^ (((q : ℝ) - 1) / (q : ℝ)) * sumPow om ^ (1 / (q : ℝ)) := by
        have hpow_lhs : (∑ y ∈ S, |K τ y| * g y) ^ q ≤
            (Ksum ^ (((q : ℝ) - 1) / (q : ℝ)) * sumPow om ^ (1 / (q : ℝ))) ^ q := by
          refine hpow_le.trans_eq ?_
          rw [mul_pow]
          congr 1
          · rw [← Real.rpow_natCast _ q, ← Real.rpow_mul hKsum_nn]
            have hexp : (((q : ℝ) - 1) / (q : ℝ)) * (q : ℝ) = ((q - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
              field_simp [hq_pos.ne']
            rw [hexp, Real.rpow_natCast]
          · rw [← Real.rpow_natCast _ q, ← Real.rpow_mul (hsumPow_nn om)]
            have hexp : (1 / (q : ℝ)) * (q : ℝ) = 1 := by field_simp [hq_pos.ne']
            rw [hexp, Real.rpow_one]
        exact (pow_le_pow_iff_left₀
          (Finset.sum_nonneg fun y hy ↦ mul_nonneg (abs_nonneg _) (hg_nn y hy))
          (mul_nonneg (Real.rpow_nonneg hKsum_nn _) (Real.rpow_nonneg (hsumPow_nn om) _))
          (by omega : q ≠ 0)).mp hpow_lhs
      refine hsum_le.trans ?_
      calc cN * ∑ y ∈ S, |K τ y| * g y
          ≤ cN * (Ksum ^ (((q : ℝ) - 1) / (q : ℝ)) * sumPow om ^ (1 / (q : ℝ))) :=
              mul_le_mul_of_nonneg_left hroot hcN_nn
        _ = J om := by dsimp only [J, coeff]; ring
    refine ⟨J, hJ_m, hJ_nn, hJ_int, hJ_jump, ?_⟩
    rw [hJ_pow_eq, integral_const_mul]
    have hsum_int_bd :
        ∫ om, sumPow om ∂μ ≤ C_sup * ((M : ℝ) * ∑ y ∈ S, W y * B y) := by
      dsimp only [sumPow]
      rw [integral_finsetSum S.attach fun y _ ↦
        (integrable_finsetSum Finset.univ fun k _ ↦ hsup_int k y).const_mul _]
      calc ∑ y ∈ S.attach, ∫ om, W y.1 * ∑ k : Fin M, supZ k y om ^ q ∂μ
          = ∑ y ∈ S.attach, W y.1 * ∑ k : Fin M, ∫ om, supZ k y om ^ q ∂μ := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hsup_int k y]
        _ ≤ ∑ y ∈ S.attach, W y.1 * ∑ _k : Fin M, (C_sup * B y.1) := by
              refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun k _ ↦ hsup_bd k y) (hW_nn y.1 y.2)
        _ = C_sup * ((M : ℝ) * ∑ y ∈ S.attach, W y.1 * B y.1) := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              simp_rw [show ∀ y : S, W y.1 * ((M : ℝ) * (C_sup * B y.1)) =
                C_sup * ((M : ℝ) * (W y.1 * B y.1)) from fun _ ↦ by ring]
              rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = C_sup * ((M : ℝ) * ∑ y ∈ S, W y * B y) := by
              rw [Finset.sum_attach S fun y ↦ W y * B y]
    calc (C_xi ^ q * ((N : ℝ) ^ (2 ^ r))⁻¹ * Ksum ^ (q - 1)) * ∫ om, sumPow om ∂μ
        ≤ (C_xi ^ q * ((N : ℝ) ^ (2 ^ r))⁻¹ * Ksum ^ (q - 1)) *
            (C_sup * ((M : ℝ) * ∑ y ∈ S, W y * B y)) :=
            mul_le_mul_of_nonneg_left hsum_int_bd (by positivity)
      _ = _ := by ring

end DuhamelSubAndJumpHelpers

section NoiseAnalyticHelpers

/-- Geometric series bound `∑' w : ℤ, exp(-|w| / N) ≤ 4 * N` for `1 ≤ N`. -/
lemma tsum_exp_neg_abs_div_le {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun w : ℤ ↦ Real.exp (-|(w : ℝ)| / (N : ℝ))) ∧
      (∑' w : ℤ, Real.exp (-|(w : ℝ)| / (N : ℝ))) ≤ 4 * (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let r : ℝ := Real.exp (-((N : ℝ)⁻¹))
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hN_pos))
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hexp_ge : 1 + (N : ℝ)⁻¹ ≤ Real.exp ((N : ℝ)⁻¹) := by
    linarith [Real.add_one_le_exp ((N : ℝ)⁻¹)]
  have hr_le : r ≤ (1 + (N : ℝ)⁻¹)⁻¹ := by
    have hr_eq : r = (Real.exp ((N : ℝ)⁻¹))⁻¹ := by simp only [r, Real.exp_neg]
    rw [hr_eq]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hexp_ge
  have h1mr_ge : (2 * (N : ℝ))⁻¹ ≤ 1 - r := by
    have hdiff : (1 + (N : ℝ)⁻¹)⁻¹ = (N : ℝ) / ((N : ℝ) + 1) := by field_simp
    have hlow : (2 * (N : ℝ))⁻¹ ≤ 1 - (N : ℝ) / ((N : ℝ) + 1) := by
      have h1 : 1 - (N : ℝ) / ((N : ℝ) + 1) = ((N : ℝ) + 1)⁻¹ := by field_simp; ring
      rw [h1]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
    linarith
  have hinv_le : (1 - r)⁻¹ ≤ 2 * (N : ℝ) := by
    have h := (inv_le_inv₀ h1mr_pos (by positivity)).mpr h1mr_ge
    simpa only [inv_inv] using h
  have hfin : ∀ s : Finset ℤ,
      (∑ w ∈ s, Real.exp (-|(w : ℝ)| / (N : ℝ))) ≤ 4 * (N : ℝ) := fun s ↦ by
    let M : ℕ := s.sup Int.natAbs
    let sPos : Finset ℤ := (Finset.range (M + 1)).image Int.ofNat
    let sNeg : Finset ℤ := (Finset.range (M + 1)).image (fun n : ℕ ↦ -(n : ℤ))
    have hsub : s ⊆ sPos ∪ sNeg := fun w hw ↦ by
      have hnat : w.natAbs ≤ M := Finset.le_sup hw
      have hmem : w.natAbs ∈ Finset.range (M + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hnat)
      rcases Int.natAbs_eq w with hpos | hneg
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w.natAbs, hmem, hpos.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w.natAbs, hmem, hneg.symm⟩)
    have hle1 : (∑ w ∈ s, Real.exp (-|(w : ℝ)| / (N : ℝ))) ≤
        ∑ w ∈ sPos ∪ sNeg, Real.exp (-|(w : ℝ)| / (N : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (Real.exp_pos _).le
    have hle2 : (∑ w ∈ sPos ∪ sNeg, Real.exp (-|(w : ℝ)| / (N : ℝ))) ≤
        (∑ w ∈ sPos, Real.exp (-|(w : ℝ)| / (N : ℝ))) +
          ∑ w ∈ sNeg, Real.exp (-|(w : ℝ)| / (N : ℝ)) := by
      have hun := Finset.sum_union_inter (s₁ := sPos) (s₂ := sNeg)
        (f := fun w : ℤ ↦ Real.exp (-|(w : ℝ)| / (N : ℝ)))
      have hinter_nn : 0 ≤ ∑ w ∈ sPos ∩ sNeg, Real.exp (-|(w : ℝ)| / (N : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
      linarith
    have hrew : ∀ n : ℕ, Real.exp (-(n : ℝ) / (N : ℝ)) = r ^ n := fun n ↦ by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hsPos : (∑ w ∈ sPos, Real.exp (-|(w : ℝ)| / (N : ℝ))) =
        ∑ n ∈ Finset.range (M + 1), r ^ n := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Int.ofNat.inj h)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Int.ofNat_eq_natCast, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), hrew n]
    have hsNeg : (∑ w ∈ sNeg, Real.exp (-|(w : ℝ)| / (N : ℝ))) =
        ∑ n ∈ Finset.range (M + 1), r ^ n := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective (neg_inj.mp h))]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), hrew n]
    have hgeom : (∑ n ∈ Finset.range (M + 1), r ^ n) ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq hr_lt1.ne (M + 1)]
      have hrew_eq : (r ^ (M + 1) - 1) / (r - 1) = (1 - r ^ (M + 1)) / (1 - r) := by
        have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt1.ne
        have hne2 : 1 - r ≠ 0 := h1mr_pos.ne'
        field_simp; ring
      rw [hrew_eq, div_eq_mul_inv]
      refine mul_le_of_le_one_left (inv_nonneg.mpr h1mr_pos.le) ?_
      linarith [pow_nonneg hr_nn (M + 1)]
    linarith
  have hsum_int : Summable (fun w : ℤ ↦ Real.exp (-|(w : ℝ)| / (N : ℝ))) :=
    summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hfin
  exact ⟨hsum_int, Real.tsum_le_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hfin⟩

end NoiseAnalyticHelpers

section DuhamelNoiseCore

/-- Duhamel stochastic noise integral term at microscopic time `τ` starting from `a ≤ τ`:
`(m τ x - m a x) + ∫ u in a..τ, ∑' y : ℤ, (α / 2) * Δ(p_{τ - u})(x - y) *`
`(m u y - m a y)`.
-/
noncomputable def duhamelNoiseTerm (α a τ : ℝ) (x : ℤ) (m : ℝ → ℤ → ℝ) : ℝ :=
  (m τ x - m a x) + ∫ u in a..τ, ∑' y : ℤ,
    (α / 2) * DiscreteHeat.discreteLaplacian (DiscreteHeat.discreteHeatKernel α (τ - u))
      (x - y) * (m u y - m a y)

lemma duhamelNoiseTerm_def (α a τ : ℝ) (x : ℤ) (m : ℝ → ℤ → ℝ) :
    duhamelNoiseTerm α a τ x m =
      (m τ x - m a x) + ∫ u in a..τ, ∑' y : ℤ,
        (α / 2) * DiscreteHeat.discreteLaplacian (DiscreteHeat.discreteHeatKernel α (τ - u))
          (x - y) * (m u y - m a y) := rfl

/-- `duhamelNoiseTerm` vanishes identically when the martingale field is zero. -/
@[simp] lemma duhamelNoiseTerm_zero (α a τ : ℝ) (x : ℤ) :
    duhamelNoiseTerm α a τ x 0 = 0 := by
  simp [duhamelNoiseTerm_def]

/-- `duhamelNoiseTerm` vanishes on the diagonal $\tau = a$. -/
@[simp] lemma duhamelNoiseTerm_self (α a : ℝ) (x : ℤ) (m : ℝ → ℤ → ℝ) :
    duhamelNoiseTerm α a a x m = 0 := by
  simp [duhamelNoiseTerm_def]

lemma pathwiseKernelIntegral_sub_kernel {a b : ℝ} (S : Finset ℤ)
    (K₁ K'₁ K₂ K'₂ m : ℝ → ℤ → ℝ)
    (hInt1 : ∀ y ∈ S, IntervalIntegrable (fun u ↦ K'₁ u y * (m u y - m a y)) volume a b)
    (hInt2 : ∀ y ∈ S, IntervalIntegrable (fun u ↦ K'₂ u y * (m u y - m a y)) volume a b) :
    DiscreteHeat.pathwiseKernelIntegral a b S (fun u y ↦ K₂ u y - K₁ u y)
        (fun u y ↦ K'₂ u y - K'₁ u y) m =
      DiscreteHeat.pathwiseKernelIntegral a b S K₂ K'₂ m -
        DiscreteHeat.pathwiseKernelIntegral a b S K₁ K'₁ m := by
  simp only [DiscreteHeat.pathwiseKernelIntegral_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have heq : (fun u ↦ (K'₂ u y - K'₁ u y) * (m u y - m a y)) = fun u ↦
      K'₂ u y * (m u y - m a y) - K'₁ u y * (m u y - m a y) := by ext u; ring
  rw [heq, intervalIntegral.integral_sub (hInt2 y hy) (hInt1 y hy)]
  ring

lemma backwardHeatKernel_hasDeriv {α a τ : ℝ} (hα : 0 < α) (x y : ℤ) :
    (∀ u ∈ Icc a τ, HasDerivWithinAt
      (fun s ↦ DiscreteHeat.discreteHeatKernel α (τ - s) (x - y))
      (-((α / 2) * DiscreteHeat.discreteLaplacian
        (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y))) (Icc a τ) u) ∧
    ContinuousOn (fun u ↦ -((α / 2) * DiscreteHeat.discreteLaplacian
      (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y))) (Icc a τ) := by
  refine ⟨fun u hu ↦ DiscreteHeat.hasDerivWithinAt_discreteHeatKernel_sub hα hu (x - y), ?_⟩
  refine ContinuousOn.neg (ContinuousOn.const_mul ?_ (α / 2))
  refine (((DiscreteHeat.continuous_discreteLaplacian_discreteHeatFourier α (x - y)).comp
    ((continuous_const (y := τ)).sub continuous_id)).continuousOn).congr fun u hu ↦ ?_
  simp only [Function.comp_apply, Pi.sub_apply, id_eq]
  rw [show DiscreteHeat.discreteHeatKernel α (τ - u) =
      DiscreteHeat.discreteHeatFourier α (τ - u) from
    funext (DiscreteHeat.discreteHeatKernel_eq_discreteHeatFourier hα (sub_nonneg.mpr hu.2))]

lemma lintegral_rpow32_le_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hf_int : ∀ L : ℕ, Integrable (fun om ↦ |f L om| ^ 32) μ)
    (hf_bd : ∀ L : ℕ, ∫ om, |f L om| ^ 32 ∂μ ≤ B)
    (hlim : ∀ᵐ om ∂μ, Tendsto (fun L : ℕ ↦ f L om) atTop (𝓝 (g om))) :
    ∫⁻ om, ENNReal.ofReal (|g om| ^ 32) ∂μ ≤ ENNReal.ofReal B := by
  let F : ℕ → Ω → ℝ≥0∞ := fun L om ↦ ENNReal.ofReal (|f L om| ^ 32)
  let G : Ω → ℝ≥0∞ := fun om ↦ ENNReal.ofReal (|g om| ^ 32)
  have hF_meas : ∀ L : ℕ, AEMeasurable (F L) μ := fun L ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (hf_int L).aestronglyMeasurable.aemeasurable
  have hG_ae : G =ᵐ[μ] fun om ↦ liminf (fun L ↦ F L om) atTop := hlim.mono fun om hω ↦ by
    have hpow : Tendsto (fun L ↦ ENNReal.ofReal (|f L om| ^ 32)) atTop (𝓝 (G om)) :=
      ((ENNReal.continuous_ofReal.continuousAt.tendsto).comp
        ((continuous_abs.pow 32).continuousAt.tendsto)).comp hω
    exact hpow.liminf_eq.symm
  have hfatou : ∫⁻ om, G om ∂μ ≤ liminf (fun L ↦ ∫⁻ om, F L om ∂μ) atTop :=
    (lintegral_congr_ae hG_ae).trans_le (lintegral_liminf_le' hF_meas)
  have hterm_le : ∀ L : ℕ, ∫⁻ om, F L om ∂μ ≤ ENNReal.ofReal B := fun L ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int L) (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (hf_bd L)
  exact hfatou.trans (liminf_le_of_frequently_le (Eventually.of_forall hterm_le).frequently)

lemma measurable_integrable_and_integral_intervalIntegral_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → Ω → ℝ} (hF_jm : Measurable (fun p : Icc a b × Ω ↦ F p.1.1 p.2))
    (hF_nn : ∀ u ∈ Icc a b, ∀ om, 0 ≤ F u om)
    (hF_cad : ∀ om, IsCadlag (fun u : Icc a b ↦ F u.1 om))
    (hF_int : ∀ u ∈ Icc a b, Integrable (fun om ↦ F u om) μ)
    {M : ℝ → ℝ} (hM_cont : ContinuousOn M (Icc a b))
    (hF_bd : ∀ u ∈ Icc a b, ∫ om, F u om ∂μ ≤ M u) :
    Measurable (fun om ↦ ∫ u in a..b, F u om) ∧
      Integrable (fun om ↦ ∫ u in a..b, F u om) μ ∧
      ∫ om, (∫ u in a..b, F u om) ∂μ ≤ ∫ u in a..b, M u := by
  let clamp : ℝ × Ω → Icc a b × Ω := fun p ↦
    (⟨min b (max a p.1), le_min hab (le_max_left a p.1), min_le_left b _⟩, p.2)
  have hclamp : Measurable clamp := by
    have hg : Continuous (fun x : ℝ ↦ (⟨min b (max a x),
        le_min hab (le_max_left a x), min_le_left b _⟩ : Icc a b)) :=
      ((continuous_const (y := b)).min ((continuous_const (y := a)).max continuous_id)).subtype_mk
        _
    exact (hg.measurable.comp measurable_fst).prodMk measurable_snd
  let G : Ω → ℝ → ℝ≥0∞ := fun om u ↦
    if u ∈ Icc a b then ENNReal.ofReal (F u om) else 0
  have hG_m : Measurable (Function.uncurry G) := by
    have heq : Function.uncurry G = fun p : Ω × ℝ ↦
        if p.2 ∈ Icc a b then ENNReal.ofReal (F (clamp (p.2, p.1)).1.1 (clamp (p.2, p.1)).2)
        else 0 := by
      ext ⟨om, u⟩
      dsimp only [Function.uncurry, G]
      by_cases hu : u ∈ Icc a b
      · simp [hu, clamp, max_eq_right hu.1, min_eq_right hu.2]
      · simp [hu]
    rw [heq]
    have h1 : Measurable (fun p : Ω × ℝ ↦
        ENNReal.ofReal (F (clamp (p.2, p.1)).1.1 (clamp (p.2, p.1)).2)) :=
      ENNReal.measurable_ofReal.comp ((hF_jm.comp hclamp).comp measurable_swap)
    exact h1.ite (measurableSet_Icc.preimage measurable_snd) measurable_const
  let μIoc : Measure ℝ := volume.restrict (Ioc a b)
  have hμIoc_fin : IsFiniteMeasure μIoc :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hpath_eq :
      ∀ om, (∫ u in a..b, F u om) = (∫⁻ u, G om u ∂μIoc).toReal := fun om ↦ by
    have hii : IntervalIntegrable (fun u ↦ F u om) volume a b :=
      DiscreteHeat.intervalIntegrable_of_isCadlag (hF_cad om) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [intervalIntegral.integral_of_le hab]
    have hnn_ae : (0 : ℝ → ℝ) ≤ᵐ[μIoc] fun u ↦ F u om :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ hF_nn u (Ioc_subset_Icc_self hu) om
    rw [integral_eq_lintegral_of_nonneg_ae hnn_ae hii.1.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    dsimp only [G]
    simp [Ioc_subset_Icc_self hu]
  have hm_lint : Measurable (fun om ↦ ∫⁻ u, G om u ∂μIoc) :=
    hG_m.lintegral_prod_right'
  have hm_int : Measurable (fun om ↦ ∫ u in a..b, F u om) := by
    have heq : (fun om ↦ ∫ u in a..b, F u om) = fun om ↦ (∫⁻ u, G om u ∂μIoc).toReal :=
      funext hpath_eq
    rw [heq]
    exact hm_lint.ennreal_toReal
  have hM_ii : IntervalIntegrable M volume a b :=
    (hM_cont.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hM_nn : ∀ u ∈ Icc a b, 0 ≤ M u := fun u hu ↦
    (integral_nonneg fun om ↦ hF_nn u hu om).trans (hF_bd u hu)
  have hswap : ∫⁻ om, (∫⁻ u, G om u ∂μIoc) ∂μ =
      ∫⁻ u, (∫⁻ om, G om u ∂μ) ∂μIoc :=
    lintegral_lintegral_swap hG_m.aemeasurable
  have hinner_le :
      ∀ u ∈ Ioc a b, ∫⁻ om, G om u ∂μ ≤ ENNReal.ofReal (M u) := fun u hu ↦ by
    have hu_cc := Ioc_subset_Icc_self hu
    have heq : (fun om ↦ G om u) = fun om ↦ ENNReal.ofReal (F u om) := by
      ext om; dsimp only [G]; simp [hu_cc]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hF_int u hu_cc)
      (.of_forall fun om ↦ hF_nn u hu_cc om)]
    exact ENNReal.ofReal_le_ofReal (hF_bd u hu_cc)
  have hM_eq : ∫⁻ u, ENNReal.ofReal (M u) ∂μIoc = ENNReal.ofReal (∫ u in a..b, M u) := by
    rw [intervalIntegral.integral_of_le hab,
      ← ofReal_integral_eq_lintegral_ofReal hM_ii.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ hM_nn u (Ioc_subset_Icc_self hu))]
  have hlint_le :
      ∫⁻ om, (∫⁻ u, G om u ∂μIoc) ∂μ ≤ ENNReal.ofReal (∫ u in a..b, M u) := by
    rw [hswap, ← hM_eq]
    exact lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hinner_le)
  have hI_nn : ∀ om, 0 ≤ ∫ u in a..b, F u om := fun om ↦
    intervalIntegral.integral_nonneg hab fun u hu ↦ hF_nn u hu om
  have hI_enorm :
      ∫⁻ om, ENNReal.ofReal (∫ u in a..b, F u om) ∂μ ≤
        ENNReal.ofReal (∫ u in a..b, M u) := by
    calc ∫⁻ om, ENNReal.ofReal (∫ u in a..b, F u om) ∂μ
        = ∫⁻ om, ENNReal.ofReal ((∫⁻ u, G om u ∂μIoc).toReal) ∂μ := by
          refine lintegral_congr_ae (.of_forall fun om ↦ congrArg ENNReal.ofReal (hpath_eq om))
      _ ≤ ∫⁻ om, (∫⁻ u, G om u ∂μIoc) ∂μ :=
          lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
      _ ≤ ENNReal.ofReal (∫ u in a..b, M u) := hlint_le
  have hI_int : Integrable (fun om ↦ ∫ u in a..b, F u om) μ := by
    refine ⟨hm_int.aestronglyMeasurable, ?_⟩
    have heq_norm : (fun om ↦ ‖∫ u in a..b, F u om‖ₑ) =
        fun om ↦ ENNReal.ofReal (∫ u in a..b, F u om) := by
      ext om; exact Real.eNorm_of_nonneg (hI_nn om)
    change ∫⁻ om, ‖∫ u in a..b, F u om‖ₑ ∂μ < ⊤
    rw [heq_norm]
    exact hI_enorm.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm_int, hI_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hI_nn) hm_int.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal
    (intervalIntegral.integral_nonneg hab fun u hu ↦ hM_nn u hu) hI_enorm

private lemma isCadlag_of_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    IsCadlag (fun t : Icc a b ↦ f t.1) := by
  have hc : Continuous (fun t : Icc a b ↦ f t.1) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  refine ⟨fun t ↦ hc.continuousAt.continuousWithinAt, fun t ↦ ⟨f t.1, ?_⟩⟩
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma continuousOn_sum_mem {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    {s : Set ℝ} (hf : ∀ i ∈ S, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i S' hi ih =>
      have heq : (fun x ↦ ∑ j ∈ insert i S', f j x) =
          fun x ↦ f i x + ∑ j ∈ S', f j x := by
        ext x; rw [Finset.sum_insert hi]
      rw [heq]
      exact (hf i (Finset.mem_insert_self i S')).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma isCadlag_restrict_Icc {c d a b : ℝ} (hsub : Icc a b ⊆ Icc c d) (f : ℝ → ℝ)
    (hf : IsCadlag (fun t : Icc c d ↦ f t.1)) :
    IsCadlag (fun t : Icc a b ↦ f t.1) := by
  let incl : Icc a b → Icc c d := fun t ↦ ⟨t.1, hsub t.2⟩
  have h_incl : Continuous incl := continuous_subtype_val.subtype_mk _
  exact
    { isRightContinuous := fun u ↦
        (hf.isRightContinuous (incl u)).comp h_incl.continuousWithinAt fun _ hv ↦ hv
      tendsto_nhdsLT := fun u ↦ by
        obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (incl u)
        exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
          ⟨h_incl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hv ↦ hv⟩)⟩ }

lemma integral_V_pow16_le_of_weighted_kernel_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a₀ b₀ : ℝ} (hab₀ : a₀ ≤ b₀) (ha₀ : 0 ≤ a₀) (hb₀ : b₀ ≤ T)
    (S : Finset ℤ) (K : ℝ → ℤ → ℝ)
    (hK_cont : ∀ y ∈ S,
      ContinuousOn (K · y) (Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * b₀)))
    {κ C_32 C_cov C_K I_H : ℝ} (hC32 : 0 ≤ C_32) (hCcov : 0 ≤ C_cov) (hCK : 0 ≤ C_K)
    (hIH : 0 ≤ I_H) {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Icc a₀ b₀))
    (_hH_nn : ∀ r ∈ Icc a₀ b₀, 0 ≤ H r) (hH_int : ∫ r in a₀..b₀, H r ≤ I_H)
    (hK_bd : ∀ r ∈ Icc a₀ b₀,
      ∑ y ∈ S, (N : ℝ) * (K ((N : ℝ) ^ 2 * r) y) ^ 2 *
        Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) ≤ C_K * H r)
    (hZ_32 : ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * b₀), ∀ y ∈ S,
      Integrable (fun om ↦ |Z' u y om| ^ 32) μ ∧
      ∫ om, |Z' u y om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ))) :
    let a : ℝ := (N : ℝ) ^ 2 * a₀
    let b : ℝ := (N : ℝ) ^ 2 * b₀
    let V : ℝ → Ω → ℝ :=
      fun u om ↦ C_cov * (N : ℝ)⁻¹ * ∑ y ∈ S, (K u y * Z' u y om) ^ 2
    ∫ om, (∫ u in a..b, V u om) ^ 16 ∂μ ≤ (C_cov * C_K * I_H) ^ 16 * C_32 := by
  intro a b V
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hab : a ≤ b := mul_le_mul_of_nonneg_left hab₀ hN2_pos.le
  have ha : 0 ≤ a := mul_nonneg hN2_pos.le ha₀
  have hb : b ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hb₀ hN2_pos.le
  have hIcc : Icc a b ⊆ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := Icc_subset_Icc ha hb
  let w : ℝ → ℤ → ℝ := fun u y ↦
    C_cov * (N : ℝ)⁻¹ * (K u y) ^ 2 * Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ))
  let g : ℝ → ℤ → Ω → ℝ := fun u y om ↦
    Real.exp (-(2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) * (Z' u y om) ^ 2
  have hw_nn : ∀ u y, 0 ≤ w u y := fun u y ↦ by dsimp only [w]; positivity
  have hg_nn : ∀ u y om, 0 ≤ g u y om := fun u y om ↦ by dsimp only [g]; positivity
  have hw_cont : ∀ y ∈ S, ContinuousOn (fun u ↦ w u y) (Icc a b) := fun y hy ↦
    ((ContinuousOn.const_mul ((hK_cont y hy).pow 2) (C_cov * (N : ℝ)⁻¹)).mul
      continuousOn_const)
  have hg_jm : ∀ y ∈ S, Measurable (fun p : Icc a b × Ω ↦ g p.1.1 y p.2) := fun y _ ↦
    measurable_const.mul ((jointMeasurable_Z'_of_upgraded hU hab ha hb y).pow_const 2)
  have hg_cad : ∀ om, ∀ y ∈ S, IsCadlag (fun u : Icc a b ↦ g u.1 y om) := fun om y _ ↦
    (isCadlag_restrict_Icc hIcc (fun u ↦ Z' u y om) (hU.Z'_cad om y)).continuous_comp
      (continuous_const.mul (continuous_pow 2))
  have hg_int16 : ∀ u ∈ Icc a b, ∀ y ∈ S, Integrable (fun om ↦ (g u y om) ^ 16) μ :=
    fun u hu y hy ↦ by
      have heq : (fun om ↦ (g u y om) ^ 16) = fun om ↦
          Real.exp (-16 * (2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) * |Z' u y om| ^ 32 := by
        ext om; dsimp only [g]
        rw [mul_pow, ← Real.exp_nat_mul, ← sq_abs (Z' u y om), ← pow_mul]
        congr 2; push_cast; ring
      rw [heq]
      exact (hZ_32 u hu y hy).1.const_mul _
  have hV_eq : ∀ u om, V u om = ∑ y ∈ S, w u y * g u y om := fun u om ↦ by
    dsimp only [V, w, g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc C_cov * (N : ℝ)⁻¹ * (K u y * Z' u y om) ^ 2
        = C_cov * (N : ℝ)⁻¹ * ((K u y) ^ 2 * (Z' u y om) ^ 2) *
            Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ) +
              -(2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := by
            rw [mul_pow, show (2 * κ + 1) * |(y : ℝ)| / (N : ℝ) +
              -(2 * κ + 1) * |(y : ℝ)| / (N : ℝ) = 0 by ring, Real.exp_zero, mul_one]
      _ = _ := by
            have hexp : Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ) +
                -(2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) =
                Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) *
                Real.exp (-(2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := by
              rw [Real.exp_add]
            rw [hexp]; ring
  have hg_bd16 : ∀ u ∈ Icc a b, ∀ y ∈ S,
      ∫ om, (g u y om) ^ 16 ∂μ ≤ C_32 := fun u hu y hy ↦ by
    have heq : (fun om ↦ (g u y om) ^ 16) = fun om ↦
        Real.exp (-(32 * κ + 16) * |(y : ℝ)| / (N : ℝ)) * |Z' u y om| ^ 32 := by
      ext om; dsimp only [g]
      rw [mul_pow, ← Real.exp_nat_mul, ← sq_abs (Z' u y om), ← pow_mul]
      congr 2; push_cast; ring
    rw [heq, integral_const_mul]
    calc Real.exp (-(32 * κ + 16) * |(y : ℝ)| / (N : ℝ)) * ∫ om, |Z' u y om| ^ 32 ∂μ
        ≤ Real.exp (-(32 * κ + 16) * |(y : ℝ)| / (N : ℝ)) *
            (C_32 * Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (hZ_32 u hu y hy).2 (Real.exp_pos _).le
      _ = C_32 * Real.exp (-16 * |(y : ℝ)| / (N : ℝ)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ C_32 * 1 := by
          gcongr
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (by norm_num) (abs_nonneg _)) hN_pos.le
      _ = C_32 := mul_one _
  have hV_jm : Measurable (fun p : Icc a b × Ω ↦ V p.1.1 p.2) := by
    have heq : (fun p : Icc a b × Ω ↦ V p.1.1 p.2) =
        fun p ↦ C_cov * (N : ℝ)⁻¹ * ∑ y ∈ S, (K p.1.1 y * Z' p.1.1 y p.2) ^ 2 := rfl
    rw [heq]
    refine measurable_const.mul (Finset.measurable_sum S fun y hy ↦ ?_)
    have hK_m : Measurable (fun p : Icc a b × Ω ↦ K p.1.1 y) :=
      ((continuousOn_iff_continuous_domRestrict.mp (hK_cont y hy)).measurable).comp measurable_fst
    exact (hK_m.mul (jointMeasurable_Z'_of_upgraded hU hab ha hb y)).pow_const 2
  have hV_cad : ∀ om, IsCadlag (fun u : Icc a b ↦ V u.1 om) := fun om ↦ by
    have hcad_sum : ∀ T : Finset ℤ, T ⊆ S →
        IsCadlag (fun u : Icc a b ↦ ∑ y ∈ T, (K u.1 y * Z' u.1 y om) ^ 2) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp [IsCadlag.const]
      | @insert y T' hyT ih =>
          intro hsub
          have hyS : y ∈ S := hsub (Finset.mem_insert_self y T')
          have hT' : T' ⊆ S := (Finset.subset_insert y T').trans hsub
          have hterm : IsCadlag (fun u : Icc a b ↦ (K u.1 y * Z' u.1 y om) ^ 2) :=
            ((isCadlag_of_continuousOn (hK_cont y hyS)).mul
              (isCadlag_restrict_Icc hIcc (fun u ↦ Z' u y om)
                (hU.Z'_cad om y))).continuous_comp (continuous_pow 2)
          convert hterm.add (ih hT') using 1
          ext u; simp [Finset.sum_insert hyT]
    exact IsCadlag.const.mul (hcad_sum S Subset.rfl)
  have hg_int1 : ∀ u ∈ Icc a b, ∀ y ∈ S, Integrable (fun om ↦ g u y om) μ ∧
      ∫ om, g u y om ∂μ ≤ 1 + C_32 := fun u hu y hy ↦ by
    have hle1 : ∀ om, g u y om ≤ 1 + (g u y om) ^ 16 := fun om ↦ by
      have hn := hg_nn u y om
      rcases le_or_gt (g u y om) 1 with h | h
      · linarith [pow_nonneg hn 16]
      · have hp : g u y om ≤ (g u y om) ^ 16 := by
          simpa using pow_le_pow_right₀ h.le (by omega : 1 ≤ 16)
        linarith
    have hint : Integrable (fun om ↦ g u y om) μ := by
      refine ((integrable_const (1 : ℝ)).add (hg_int16 u hu y hy)).mono ?_
        (.of_forall fun om ↦ by
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (hg_nn u y om),
            Real.norm_of_nonneg (add_nonneg zero_le_one (pow_nonneg (hg_nn u y om) 16))]
          exact hle1 om)
      have hm := ((jointMeasurable_Z'_of_upgraded hU hab ha hb y).comp
        (measurable_const.prodMk measurable_id :
          Measurable (fun om : Ω ↦ ((⟨u, hu⟩ : Icc a b), om))))
      exact (measurable_const.mul (hm.pow_const 2)).aestronglyMeasurable
    refine ⟨hint, ?_⟩
    calc ∫ om, g u y om ∂μ
        ≤ ∫ om, (1 + (g u y om) ^ 16) ∂μ :=
          integral_mono hint ((integrable_const 1).add (hg_int16 u hu y hy)) hle1
      _ = 1 + ∫ om, (g u y om) ^ 16 ∂μ := by
          rw [integral_add (integrable_const 1) (hg_int16 u hu y hy)]
          simp [measureReal_def]
      _ ≤ 1 + C_32 := by linarith [hg_bd16 u hu y hy]
  have hV_m : Measurable (fun om ↦ ∫ u in a..b, V u om) := by
    have hV_int_u : ∀ u ∈ Icc a b, Integrable (fun om ↦ V u om) μ := fun u hu ↦ by
      have heq : (fun om ↦ V u om) = fun om ↦ ∑ y ∈ S, w u y * g u y om :=
        funext (hV_eq u)
      rw [heq]
      exact integrable_finsetSum S fun y hy ↦ (hg_int1 u hu y hy).1.const_mul _
    have hV_bd_u : ∀ u ∈ Icc a b, ∫ om, V u om ∂μ ≤ (1 + C_32) * ∑ y ∈ S, w u y :=
      fun u hu ↦ by
        have heq : (fun om ↦ V u om) = fun om ↦ ∑ y ∈ S, w u y * g u y om :=
          funext (hV_eq u)
        rw [heq, integral_finsetSum S fun y hy ↦ (hg_int1 u hu y hy).1.const_mul _]
        calc ∑ y ∈ S, ∫ om, w u y * g u y om ∂μ
            = ∑ y ∈ S, w u y * ∫ om, g u y om ∂μ := by
              refine Finset.sum_congr rfl fun y _ ↦ integral_const_mul _ _
          _ ≤ ∑ y ∈ S, w u y * (1 + C_32) := Finset.sum_le_sum fun y hy ↦
              mul_le_mul_of_nonneg_left (hg_int1 u hu y hy).2 (hw_nn u y)
          _ = (1 + C_32) * ∑ y ∈ S, w u y := by rw [← Finset.sum_mul, mul_comm]
    have hM_cont : ContinuousOn (fun u ↦ (1 + C_32) * ∑ y ∈ S, w u y) (Icc a b) :=
      ContinuousOn.const_mul (continuousOn_sum_mem S fun y hy ↦ hw_cont y hy) _
    exact (measurable_integrable_and_integral_intervalIntegral_le hab hV_jm
      (fun u _ om ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      hV_cad hV_int_u hM_cont hV_bd_u).1
  have hterm_res : ∀ y ∈ S,
      Integrable (fun om ↦ ∫ u in a..b, w u y * (g u y om) ^ 16) μ ∧
      ∫ om, (∫ u in a..b, w u y * (g u y om) ^ 16) ∂μ ≤ ∫ u in a..b, w u y * C_32 :=
    fun y hy ↦ by
      have hF_jm : Measurable (fun p : Icc a b × Ω ↦ w p.1.1 y * (g p.1.1 y p.2) ^ 16) :=
        (((continuousOn_iff_continuous_domRestrict.mp (hw_cont y hy)).measurable).comp
          measurable_fst).mul ((hg_jm y hy).pow_const 16)
      have hF_cad : ∀ om, IsCadlag (fun u : Icc a b ↦ w u.1 y * (g u.1 y om) ^ 16) :=
        fun om ↦ (isCadlag_of_continuousOn (hw_cont y hy)).mul
          ((hg_cad om y hy).continuous_comp (continuous_pow 16))
      have hres := measurable_integrable_and_integral_intervalIntegral_le hab hF_jm
        (fun u _ om ↦ mul_nonneg (hw_nn u y) (pow_nonneg (hg_nn u y om) 16)) hF_cad
        (fun u hu ↦ Integrable.const_mul (hg_int16 u hu y hy) (w u y))
        ((hw_cont y hy).mul continuousOn_const)
        (fun u hu ↦ by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hg_bd16 u hu y hy) (hw_nn u y))
      exact ⟨hres.2.1, hres.2.2⟩
  have hV_path : ∀ om, (∫ u in a..b, V u om) ^ 16 ≤
      (∫ u in a..b, ∑ y ∈ S, w u y) ^ 15 *
        ∑ y ∈ S, ∫ u in a..b, w u y * (g u y om) ^ 16 := fun om ↦ by
    have hw_ii : ∀ y ∈ S, IntervalIntegrable (fun u ↦ w u y) volume a b := fun y hy ↦
      (hw_cont y hy).mono (by rw [uIcc_of_le hab]) |>.intervalIntegrable
    have hwg_ii : ∀ y ∈ S, IntervalIntegrable (fun u ↦ w u y * g u y om) volume a b :=
      fun y hy ↦ by
        have h1 := DiscreteHeat.intervalIntegrable_of_isCadlag (f := fun u ↦ g u y om)
          (hg_cad om y hy) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
        exact h1.continuousOn_mul ((hw_cont y hy).mono (by rw [uIcc_of_le hab]))
    have hwg16_ii :
        ∀ y ∈ S, IntervalIntegrable (fun u ↦ w u y * (g u y om) ^ 16) volume a b :=
      fun y hy ↦ by
        have h1 := DiscreteHeat.intervalIntegrable_of_isCadlag (f := fun u ↦ (g u y om) ^ 16)
          ((hg_cad om y hy).continuous_comp (continuous_pow 16)) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
        exact h1.continuousOn_mul ((hw_cont y hy).mono (by rw [uIcc_of_le hab]))
    have h1 := integral_sum_pow_le_of_weighted hab S (w := w) (g := fun u y ↦ g u y om)
      (fun u _ y _ ↦ hw_nn u y) (fun u _ y _ ↦ hg_nn u y om) (q := 16) (by norm_num)
      hw_ii hwg_ii hwg16_ii
    simp_rw [← hV_eq] at h1
    have heq_sum : ∫ u in a..b, ∑ y ∈ S, w u y * (g u y om) ^ 16 =
        ∑ y ∈ S, ∫ u in a..b, w u y * (g u y om) ^ 16 :=
      intervalIntegral.integral_finsetSum hwg16_ii
    rw [heq_sum] at h1
    exact h1
  have hsum_w_eq : ∀ r : ℝ, ∑ y ∈ S, w ((N : ℝ) ^ 2 * r) y =
      C_cov * ((N : ℝ) ^ 2)⁻¹ * ∑ y ∈ S, (N : ℝ) * (K ((N : ℝ) ^ 2 * r) y) ^ 2 *
        Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := fun r ↦ by
    dsimp only [w]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    field_simp
  have hw_int_le : ∫ u in a..b, ∑ y ∈ S, w u y ≤ C_cov * C_K * I_H := by
    have hcomp : ∫ u in a..b, ∑ y ∈ S, w u y =
        ((N : ℝ) ^ 2) * ∫ r in a₀..b₀, ∑ y ∈ S, w ((N : ℝ) ^ 2 * r) y := by
      have hsub := intervalIntegral.integral_comp_mul_left
        (fun u ↦ ∑ y ∈ S, w u y) (c := (N : ℝ) ^ 2) (a := a₀) (b := b₀) hN2_pos.ne'
      simpa only [smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hN2_pos.ne'] using hsub.symm
    rw [hcomp]
    have hle_pt : ∀ r ∈ Icc a₀ b₀,
        (N : ℝ) ^ 2 * ∑ y ∈ S, w ((N : ℝ) ^ 2 * r) y ≤
          C_cov * C_K * H r := fun r hr ↦ by
      rw [hsum_w_eq r]
      calc (N : ℝ) ^ 2 * (C_cov * ((N : ℝ) ^ 2)⁻¹ * ∑ y ∈ S, (N : ℝ) *
              (K ((N : ℝ) ^ 2 * r) y) ^ 2 * Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)))
          = C_cov * (((N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹) * ∑ y ∈ S, (N : ℝ) *
              (K ((N : ℝ) ^ 2 * r) y) ^ 2 *
                Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ))) := by
              ring
        _ = C_cov * ∑ y ∈ S, (N : ℝ) * (K ((N : ℝ) ^ 2 * r) y) ^ 2 *
              Real.exp ((2 * κ + 1) * |(y : ℝ)| / (N : ℝ)) := by
              rw [mul_inv_cancel₀ hN2_pos.ne', one_mul]
        _ ≤ C_cov * (C_K * H r) := mul_le_mul_of_nonneg_left (hK_bd r hr) hCcov
        _ = C_cov * C_K * H r := by ring
    have hint1 : IntervalIntegrable (fun r ↦ (N : ℝ) ^ 2 * ∑ y ∈ S, w ((N : ℝ) ^ 2 * r) y)
        volume a₀ b₀ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab₀]
      refine ContinuousOn.const_mul (continuousOn_sum_mem S fun y hy ↦ ?_) _
      exact (hw_cont y hy).comp (continuous_const.mul continuous_id).continuousOn
        fun r hr ↦ ⟨mul_le_mul_of_nonneg_left hr.1 hN2_pos.le,
          mul_le_mul_of_nonneg_left hr.2 hN2_pos.le⟩
    have hint2 : IntervalIntegrable (fun r ↦ C_cov * C_K * H r) volume a₀ b₀ :=
      (hH_cont.mono (by rw [uIcc_of_le hab₀])).intervalIntegrable.const_mul _
    rw [← intervalIntegral.integral_const_mul]
    calc ∫ r in a₀..b₀, (N : ℝ) ^ 2 * ∑ y ∈ S, w ((N : ℝ) ^ 2 * r) y
        ≤ ∫ r in a₀..b₀, C_cov * C_K * H r :=
          intervalIntegral.integral_mono_on hab₀ hint1 hint2 hle_pt
      _ = C_cov * C_K * ∫ r in a₀..b₀, H r := intervalIntegral.integral_const_mul _ _
      _ ≤ C_cov * C_K * I_H := mul_le_mul_of_nonneg_left hH_int (mul_nonneg hCcov hCK)
  have hW_nn : 0 ≤ ∫ u in a..b, ∑ y ∈ S, w u y :=
    intervalIntegral.integral_nonneg hab fun u _ ↦ Finset.sum_nonneg fun y _ ↦ hw_nn u y
  have hrhs_int : Integrable (fun om ↦ (∫ u in a..b, ∑ y ∈ S, w u y) ^ 15 *
      ∑ y ∈ S, ∫ u in a..b, w u y * (g u y om) ^ 16) μ :=
    (integrable_finsetSum S fun y hy ↦ (hterm_res y hy).1).const_mul _
  have hlhs_int : Integrable (fun om ↦ (∫ u in a..b, V u om) ^ 16) μ := by
    refine hrhs_int.mono (hV_m.pow_const 16).aestronglyMeasurable (.of_forall fun om ↦ ?_)
    have hnn1 : 0 ≤ (∫ u in a..b, V u om) ^ 16 := pow_nonneg
      (intervalIntegral.integral_nonneg hab fun _ _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) 16
    have hnn2 : 0 ≤ (∫ u in a..b, ∑ y ∈ S, w u y) ^ 15 *
        ∑ y ∈ S, ∫ u in a..b, w u y * (g u y om) ^ 16 :=
      mul_nonneg (pow_nonneg hW_nn 15) (Finset.sum_nonneg fun y _ ↦
        intervalIntegral.integral_nonneg hab fun u _ ↦ mul_nonneg (hw_nn u y)
          (pow_nonneg (hg_nn u y om) 16))
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
    exact hV_path om
  have hRHS_bd : ∫ om, ((∫ u in a..b, ∑ y ∈ S, w u y) ^ 15 *
      ∑ y ∈ S, ∫ u in a..b, w u y * (g u y om) ^ 16) ∂μ ≤
      (C_cov * C_K * I_H) ^ 16 * C_32 := by
    rw [integral_const_mul, integral_finsetSum S fun y hy ↦ (hterm_res y hy).1]
    have hsum_bd : ∑ y ∈ S, ∫ om, (∫ u in a..b, w u y * (g u y om) ^ 16) ∂μ ≤
        (C_cov * C_K * I_H) * C_32 := by
      have h1 : ∑ y ∈ S, ∫ om, (∫ u in a..b, w u y * (g u y om) ^ 16) ∂μ ≤
          ∑ y ∈ S, ∫ u in a..b, w u y * C_32 :=
        Finset.sum_le_sum fun y hy ↦ (hterm_res y hy).2
      have h2 : ∑ y ∈ S, ∫ u in a..b, w u y * C_32 =
          (∫ u in a..b, ∑ y ∈ S, w u y) * C_32 := by
        simp_rw [intervalIntegral.integral_mul_const]
        rw [← Finset.sum_mul, ← intervalIntegral.integral_finsetSum fun y hy ↦
          (hw_cont y hy).mono (by rw [uIcc_of_le hab]) |>.intervalIntegrable]
      refine h1.trans (h2.le.trans ?_)
      exact mul_le_mul_of_nonneg_right hw_int_le hC32
    calc (∫ u in a..b, ∑ y ∈ S, w u y) ^ 15 *
          ∑ y ∈ S, ∫ om, (∫ u in a..b, w u y * (g u y om) ^ 16) ∂μ
        ≤ (C_cov * C_K * I_H) ^ 15 * ((C_cov * C_K * I_H) * C_32) :=
          mul_le_mul (pow_le_pow_left₀ hW_nn hw_int_le 15) hsum_bd
            (Finset.sum_nonneg fun y _ ↦ integral_nonneg fun om ↦
              intervalIntegral.integral_nonneg hab fun u _ ↦
                mul_nonneg (hw_nn u y) (pow_nonneg (hg_nn u y om) 16))
            (by positivity)
      _ = (C_cov * C_K * I_H) ^ 16 * C_32 := by ring
  exact (integral_mono hlhs_int hrhs_int hV_path).trans hRHS_bd

lemma exists_jump_envelope_exp_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) (hT : 0 ≤ T)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCxi : 0 ≤ C_xi)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {a₀ b₀ : ℝ} (hab₀ : a₀ ≤ b₀) (ha₀ : 0 ≤ a₀) (hb₀ : b₀ ≤ T)
    (S : Finset ℤ) (K : ℝ → ℤ → ℝ)
    {κ C_32 C_W Ksum : ℝ} (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32) (hCW : 0 ≤ C_W)
    (hKsum_nn : 0 ≤ Ksum) (x₁ x₂ : ℤ)
    (hKsum : ∀ u ∈ Ioc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * b₀),
      ∑ y ∈ S, |K u y| ≤ Ksum)
    (hW_bd : ∀ u ∈ Ioc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * b₀), ∀ y ∈ S,
      |K u y| ≤ C_W * (Real.exp (-(32 * κ + 1) * |((x₁ - y : ℤ) : ℝ)| / (N : ℝ)) +
        Real.exp (-(32 * κ + 1) * |((x₂ - y : ℤ) : ℝ)| / (N : ℝ))))
    (hZ_32 : ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * b₀), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ))) :
    let a : ℝ := (N : ℝ) ^ 2 * a₀
    let b : ℝ := (N : ℝ) ^ 2 * b₀
    let C_d : ℝ := (3 : ℝ) ^ 32 * ((|α| / 2) ^ 32 + (|α| / 2) ^ 32 + (|α| + C_D) ^ 32)
    let C_M : ℝ := (3 : ℝ) ^ 32 * (2 + C_d)
    let C_sup : ℝ := (3 : ℝ) ^ 32 * (1 + C_d + ((32 : ℝ) / 31) ^ 32 * C_M)
    ∃ J : Ω → ℝ, Measurable J ∧ 0 ≤ J ∧ Integrable (fun om ↦ J om ^ 32) μ ∧
      (∀ᵐ om ∂μ, ∀ τ ∈ Ioc a b, ∀ mLeft : ℤ → ℝ,
        (∀ y ∈ S, Tendsto (fun u ↦ microscopicHeatMartingale α Z' D' u y om)
          (𝓝[Iio τ ∩ Icc a b] τ) (𝓝 (mLeft y))) →
        |∑ y ∈ S, K τ y * (microscopicHeatMartingale α Z' D' τ y om - mLeft y)| ≤ J om) ∧
      ∫ om, J om ^ 32 ∂μ ≤
        C_xi ^ 32 * Ksum ^ 31 * C_sup * (4 * (T + 1) * C_W * C_32 * Real.exp (32 * κ)) *
          ((N : ℝ) ^ 13)⁻¹ *
          (Real.exp (32 * κ * |(x₁ : ℝ)| / (N : ℝ)) +
            Real.exp (32 * κ * |(x₂ : ℝ)| / (N : ℝ))) := by
  intro a b C_d C_M C_sup
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hab : a ≤ b := mul_le_mul_of_nonneg_left hab₀ hN2_pos.le
  have ha : 0 ≤ a := mul_nonneg hN2_pos.le ha₀
  have hb : b ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hb₀ hN2_pos.le
  let W : ℤ → ℝ := fun y ↦ C_W *
    (Real.exp (-(32 * κ + 1) * |((x₁ - y : ℤ) : ℝ)| / (N : ℝ)) +
      Real.exp (-(32 * κ + 1) * |((x₂ - y : ℤ) : ℝ)| / (N : ℝ)))
  let B : ℤ → ℝ := fun y ↦ C_32 * Real.exp (32 * κ) *
    Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ))
  have hW_nn : ∀ y ∈ S, 0 ≤ W y := fun _ _ ↦ by dsimp only [W]; positivity
  have hB_nn : ∀ y ∈ S, 0 ≤ B y := fun _ _ ↦ by dsimp only [B]; positivity
  have hZ_int' : ∀ u ∈ Icc a b, ∀ y ∈ S, ∀ z ∈ ({y - 1, y, y + 1} : Finset ℤ),
      Integrable (fun om ↦ |Z' u z om| ^ (2 * 2 ^ 4)) μ := by
    intro u hu y _ z _
    simpa only [show 2 * 2 ^ 4 = 32 by norm_num] using (hZ_32 u hu z).1
  have hZ_bd' : ∀ u ∈ Icc a b, ∀ y ∈ S, ∀ z ∈ ({y - 1, y, y + 1} : Finset ℤ),
      ∫ om, |Z' u z om| ^ (2 * 2 ^ 4) ∂μ ≤ B y := by
    intro u hu y _ z hz
    rw [show 2 * 2 ^ 4 = 32 by norm_num]
    refine (hZ_32 u hu z).2.trans ?_
    have hz_abs : |(z : ℝ)| ≤ |(y : ℝ)| + 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · push_cast; linarith [abs_sub (y : ℝ) 1, (abs_one : |(1 : ℝ)| = 1)]
      · linarith
      · push_cast; linarith [abs_add_le (y : ℝ) 1, (abs_one : |(1 : ℝ)| = 1)]
    have hmul_exp : 32 * κ * |(z : ℝ)| / (N : ℝ) ≤
        32 * κ + 32 * κ * |(y : ℝ)| / (N : ℝ) := by
      have h1 : 32 * κ * |(z : ℝ)| / (N : ℝ) ≤ 32 * κ * (|(y : ℝ)| + 1) / (N : ℝ) := by
        gcongr
      have h2 : 32 * κ / (N : ℝ) ≤ 32 * κ := div_le_self (by positivity) hN_ge1
      linarith [show 32 * κ * (|(y : ℝ)| + 1) / (N : ℝ) =
        32 * κ / (N : ℝ) + 32 * κ * |(y : ℝ)| / (N : ℝ) by ring]
    calc C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ))
        ≤ C_32 * Real.exp (32 * κ + 32 * κ * |(y : ℝ)| / (N : ℝ)) := by gcongr
      _ = B y := by dsimp only [B]; rw [Real.exp_add]; ring
  obtain ⟨J, hJ_m, hJ_nn, hJ_int, hJ_jump, hJ_bd⟩ :=
    exists_jump_envelope_of_upgraded hN hCD hCxi hU hab ha hb S K hKsum_nn hKsum hW_nn hW_bd
      4 hB_nn hZ_int' hZ_bd'
  refine ⟨J, hJ_m, hJ_nn, hJ_int, hJ_jump, ?_⟩
  have hceil_le : (Nat.ceil (b - a) : ℝ) ≤ (N : ℝ) ^ 2 * (T + 1) := by
    have hba : b - a ≤ (N : ℝ) ^ 2 * T := by
      dsimp only [a, b]
      have : (N : ℝ) ^ 2 * (b₀ - a₀) ≤ (N : ℝ) ^ 2 * T :=
        mul_le_mul_of_nonneg_left (by linarith) hN2_pos.le
      linarith
    have h1 : (Nat.ceil (b - a) : ℝ) < (b - a) + 1 := by
      rcases le_or_gt (b - a) 0 with hle | hpos
      · rw [Nat.ceil_eq_zero.mpr hle, Nat.cast_zero]
        nlinarith [mul_nonneg hN2_pos.le hT, show b - a = (N : ℝ) ^ 2 * (b₀ - a₀) by
          dsimp only [a, b]; ring, mul_nonneg hN2_pos.le (sub_nonneg.mpr hab₀)]
      · exact Nat.ceil_lt_add_one hpos.le
    have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsum_term : ∀ z₀ : ℤ,
      ∑ y ∈ S, Real.exp (-(32 * κ + 1) * |((z₀ - y : ℤ) : ℝ)| / (N : ℝ)) *
          Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ)) ≤
        4 * (N : ℝ) * Real.exp (32 * κ * |(z₀ : ℝ)| / (N : ℝ)) := fun z₀ ↦ by
    have hpt : ∀ y ∈ S,
        Real.exp (-(32 * κ + 1) * |((z₀ - y : ℤ) : ℝ)| / (N : ℝ)) *
            Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ)) ≤
          Real.exp (32 * κ * |(z₀ : ℝ)| / (N : ℝ)) *
            Real.exp (-|((z₀ - y : ℤ) : ℝ)| / (N : ℝ)) := fun y _ ↦ by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have htri : |(y : ℝ)| ≤ |(z₀ : ℝ)| + |((z₀ - y : ℤ) : ℝ)| := by
        have h1 : (y : ℝ) = (z₀ : ℝ) - ((z₀ - y : ℤ) : ℝ) := by push_cast; ring
        rw [h1]; exact abs_sub _ _
      have h32 : 32 * κ * |(y : ℝ)| / (N : ℝ) ≤
          32 * κ * |(z₀ : ℝ)| / (N : ℝ) +
            32 * κ * |((z₀ - y : ℤ) : ℝ)| / (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left htri
          (div_nonneg (by positivity : 0 ≤ 32 * κ) hN_pos.le)
        have hl1 : (32 * κ / (N : ℝ)) * |(y : ℝ)| =
            32 * κ * |(y : ℝ)| / (N : ℝ) := by ring
        have hl2 : (32 * κ / (N : ℝ)) * (|(z₀ : ℝ)| + |((z₀ - y : ℤ) : ℝ)|) =
            32 * κ * |(z₀ : ℝ)| / (N : ℝ) +
              32 * κ * |((z₀ - y : ℤ) : ℝ)| / (N : ℝ) := by ring
        linarith
      have hsplit : -(32 * κ + 1) * |((z₀ - y : ℤ) : ℝ)| / (N : ℝ) =
          -(32 * κ * |((z₀ - y : ℤ) : ℝ)| / (N : ℝ)) +
            -|((z₀ - y : ℤ) : ℝ)| / (N : ℝ) := by ring
      linarith
    have hs := (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum S _ _).symm
    have hts := tsum_exp_neg_abs_div_le hN
    have hinj : Function.Injective (fun y : ℤ ↦ z₀ - y) := by
      intro y₁ y₂ h; dsimp only at h; omega
    have hfin_le : ∑ y ∈ S, Real.exp (-|((z₀ - y : ℤ) : ℝ)| / (N : ℝ)) ≤
        ∑' w : ℤ, Real.exp (-|(w : ℝ)| / (N : ℝ)) := by
      have hmap : ∑ y ∈ S, Real.exp (-|((z₀ - y : ℤ) : ℝ)| / (N : ℝ)) =
          ∑ w ∈ S.image (fun y ↦ z₀ - y), Real.exp (-|(w : ℝ)| / (N : ℝ)) :=
        (Finset.sum_image (f := fun w : ℤ ↦ Real.exp (-|(w : ℝ)| / (N : ℝ)))
          fun _ _ _ _ h ↦ hinj h).symm
      rw [hmap]
      exact hts.1.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le
    have hfin4 := hfin_le.trans hts.2
    calc ∑ y ∈ S, Real.exp (-(32 * κ + 1) * |((z₀ - y : ℤ) : ℝ)| / (N : ℝ)) *
            Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ))
        ≤ Real.exp (32 * κ * |(z₀ : ℝ)| / (N : ℝ)) *
            ∑ y ∈ S, Real.exp (-|((z₀ - y : ℤ) : ℝ)| / (N : ℝ)) := hs
      _ ≤ Real.exp (32 * κ * |(z₀ : ℝ)| / (N : ℝ)) * (4 * (N : ℝ)) := by gcongr
      _ = _ := by ring
  have hsum_WB : ∑ y ∈ S, W y * B y ≤
      C_W * C_32 * Real.exp (32 * κ) * (4 * (N : ℝ)) *
        (Real.exp (32 * κ * |(x₁ : ℝ)| / (N : ℝ)) +
          Real.exp (32 * κ * |(x₂ : ℝ)| / (N : ℝ))) := by
    have heq : ∑ y ∈ S, W y * B y = C_W * (C_32 * Real.exp (32 * κ)) *
        ((∑ y ∈ S, Real.exp (-(32 * κ + 1) * |((x₁ - y : ℤ) : ℝ)| / (N : ℝ)) *
            Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ))) +
          ∑ y ∈ S, Real.exp (-(32 * κ + 1) * |((x₂ - y : ℤ) : ℝ)| / (N : ℝ)) *
            Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ))) := by
      dsimp only [W, B]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [heq]
    have hadd := add_le_add (hsum_term x₁) (hsum_term x₂)
    calc C_W * (C_32 * Real.exp (32 * κ)) *
          ((∑ y ∈ S, Real.exp (-(32 * κ + 1) * |((x₁ - y : ℤ) : ℝ)| / (N : ℝ)) *
              Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ))) +
            ∑ y ∈ S, Real.exp (-(32 * κ + 1) * |((x₂ - y : ℤ) : ℝ)| / (N : ℝ)) *
              Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ)))
        ≤ C_W * (C_32 * Real.exp (32 * κ)) *
            (4 * (N : ℝ) * Real.exp (32 * κ * |(x₁ : ℝ)| / (N : ℝ)) +
              4 * (N : ℝ) * Real.exp (32 * κ * |(x₂ : ℝ)| / (N : ℝ))) := by gcongr
      _ = _ := by ring
  have hq32 : (2 * 2 ^ 4 : ℕ) = 32 := by norm_num
  have h16 : (2 ^ 4 : ℕ) = 16 := by norm_num
  have h31_nat : (32 - 1 : ℕ) = 31 := by norm_num
  have h32_cast : ((32 : ℕ) : ℝ) = 32 := by norm_num
  have h31_real : (32 : ℝ) - 1 = 31 := by norm_num
  rw [hq32, h16, h31_nat, h32_cast, h31_real] at hJ_bd
  refine hJ_bd.trans ?_
  have hN_pow : ((N : ℝ) ^ 16)⁻¹ * ((N : ℝ) ^ 2 * (N : ℝ)) = ((N : ℝ) ^ 13)⁻¹ := by
    field_simp
  calc C_xi ^ 32 * ((N : ℝ) ^ 16)⁻¹ * Ksum ^ 31 * C_sup *
        ((Nat.ceil (b - a) : ℝ) * ∑ y ∈ S, W y * B y)
      ≤ C_xi ^ 32 * ((N : ℝ) ^ 16)⁻¹ * Ksum ^ 31 * C_sup *
          (((N : ℝ) ^ 2 * (T + 1)) * (C_W * C_32 * Real.exp (32 * κ) * (4 * (N : ℝ)) *
            (Real.exp (32 * κ * |(x₁ : ℝ)| / (N : ℝ)) +
              Real.exp (32 * κ * |(x₂ : ℝ)| / (N : ℝ))))) := by
        gcongr
    _ = C_xi ^ 32 * Ksum ^ 31 * C_sup * (4 * (T + 1) * C_W * C_32 * Real.exp (32 * κ)) *
          (((N : ℝ) ^ 16)⁻¹ * ((N : ℝ) ^ 2 * (N : ℝ))) *
          (Real.exp (32 * κ * |(x₁ : ℝ)| / (N : ℝ)) +
            Real.exp (32 * κ * |(x₂ : ℝ)| / (N : ℝ))) := by ring
    _ = _ := by rw [hN_pow]

end DuhamelNoiseCore

end ProbabilityTheory.MicroscopicLimit
