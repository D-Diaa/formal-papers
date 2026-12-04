/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.HardyAtom

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PaperLib.Analysis.SemigroupMultiplier.GrandMaximal
import PaperLib.Analysis.SemigroupMultiplier.WhitneyAtomic

/-!
# Atomic Decomposition of Semigroup Hardy Spaces `H¹(A)`

This module establishes the full atomic characterization of the semigroup Hardy space `H¹(A)`
associated with a symmetric heat semigroup `(P_t)_{t > 0}` on a polynomial doubling metric measure
space `(Y, dist, μ)` satisfying upper and lower Gaussian bounds `(D)`, `(UG)`, `(LG)` and
admitting a strictly positive bounded `A`-harmonic weight `ω` (`IsHarmonicWeight μ P ω`).

Via the Doob `h`-transform `dμ̃ = ω² dμ`, `P̃_t(x, y) = P_t(x, y) / (ω(x) ω(y))`, and `g = f / ω`,
the semigroup `(μ̃, P̃)` is Markov and preserves `(D)`, `(UG)`, `(LG)`, symmetry, measurability,
Chapman–Kolmogorov, Borel regularity, and infinite total mass. Combining the grand-maximal `L¹`
and `L²` bounds (`lintegral_grandMaximalOp_le_of_markov`) with Stein's constructive Whitney
atomic decomposition (`exists_atomicDecomp_of_grandMaximal`) and the uniform forward bound on
`(μ, ω)`-atoms (`eSemigroupHardyNorm_le_of_isWeightedHardyAtom`) yields the complete two-sided
atomic characterization (Dziubański–Preisner 2017, Theorem 1).

## Main Declarations

* `MeasureTheory.exists_weightedAtomicDecomp_of_memSemigroupHardy`: **Theorem 2.4**
  (Dziubański–Preisner 2017, Theorem 1) — atomic decomposition of `H¹(A)` into `(μ, ω)`-atoms
  with simultaneous `μ`-a.e., `L¹(μ)`, and (for `f ∈ H¹(A) ∩ L²(μ)`) `L²(μ)` convergence and
  two-sided norm equivalence `C⁻¹ * ‖f‖_{H¹(A)} ≤ ∑' n, ‖λ_n‖ₑ ≤ C * ‖f‖_{H¹(A)}`.
* `MeasureTheory.exists_weightedAtomicDecomp_of_bijectiveBallVolume`: convenience form under the
  bijective-ball-volume condition `(Y)` (`HasBijectiveBallVolume μ`).
* `MeasureTheory.eLpNorm_one_le_mul_eSemigroupHardyNorm`: continuous embedding `H¹(A) ↪ L¹(μ)`.
* `MeasureTheory.MemSemigroupHardy.integral_mul_eq_zero`: weighted cancellation
  `∫ x, f x * (ω x : ℂ) ∂μ = 0` for every `f ∈ H¹(A)`.
* `MeasureTheory.eSemigroupHardyNorm_map_le_of_atoms` and
  `MeasureTheory.eSemigroupHardyNorm_map_le_of_atoms_integrable`: uniform-atom-bound criterion
  extending a bounded `L²(μ)` linear operator with uniform `H¹(A)` control on `(μ, ω)`-atoms to
  all of `H¹(A) ∩ L²(μ)`.
* `MeasureTheory.haarAtom`, `MeasureTheory.isWeightedHardyAtom_haarAtom`,
  `MeasureTheory.memSemigroupHardy_realGaussianKernel_haarAtom`,
  `MeasureTheory.not_memSemigroupHardy_realGaussianKernel_unitIndicator`: concrete positive and
  negative witnesses on `(ℝ, volume)` with `realGaussianKernel` and `ω ≡ 1`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology PaperLib.MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Atomic Decomposition of `H¹(A)` -/

section AtomicDecomposition

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable {μ : Measure Y}

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] in
/-- Auxiliary `L²` isometry between `μ` and `doobMeasure μ ω`:
`∫⁻ x, ‖(ω x : ℂ) * h x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂(doobMeasure μ ω)`. -/
private theorem lintegral_sq_mul_omega_eq_doob {ω : Y → ℝ}
    (hω_m : Measurable ω) (hω_pos : ∀ x, 0 < ω x) (h : Y → ℂ) :
    ∫⁻ x, ‖(ω x : ℂ) * h x‖ₑ ^ (2 : ℝ) ∂μ =
      ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂(doobMeasure μ ω) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (ω x ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hω_m.pow_const 2)
  rw [doobMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable μ hm
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply]
  rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hω_pos x),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (hω_pos x).le]

/-- Atomic decomposition of the semigroup Hardy space `H¹(A)` on a Borel-regular polynomial
doubling metric measure space `(Y, dist, μ)` of infinite total measure `μ univ = ⊤`, under `(D)`,
`(UG)`, `(LG)`, symmetry, measurability, Chapman–Kolmogorov, and an `A`-harmonic weight `ω`.

There exists a constant `C > 0` (independent of `f`) such that every `f ∈ H¹(A)` admits a
decomposition `f = ∑' n, lam n • a n` into `(μ, ω)`-atoms `a n` converging simultaneously:
1. pointwise `μ`-a.e. (`HasSum`),
2. in `L¹(μ)`,
3. in `L²(μ)` whenever `MemLp f 2 μ`,
with two-sided norm equivalence
`ENNReal.ofReal C⁻¹ * eSemigroupHardyNorm μ P f ≤ ∑' n, ‖lam n‖ₑ` and
`∑' n, ‖lam n‖ₑ ≤ ENNReal.ofReal C * eSemigroupHardyNorm μ P f`. -/
theorem exists_weightedAtomicDecomp_of_memSemigroupHardy [IsBorelRegularMetricMeasure μ]
    {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hω : IsHarmonicWeight μ P ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hInf : μ (univ : Set Y) = ⊤) :
    ∃ C > 0, ∀ {f : Y → ℂ}, MemSemigroupHardy μ P f →
      ∃ (lam : ℕ → ℂ) (a : ℕ → Y → ℂ),
        (∀ n, IsWeightedHardyAtom μ ω (a n)) ∧
        (∀ᵐ x ∂μ, HasSum (fun n ↦ lam n • a n x) (f x)) ∧
        Tendsto (fun N ↦ eLpNorm (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) 1 μ)
          atTop (𝓝 0) ∧
        (MemLp f 2 μ →
          Tendsto (fun N ↦ eLpNorm (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) 2 μ)
            atTop (𝓝 0)) ∧
        ENNReal.ofReal C⁻¹ * eSemigroupHardyNorm μ P f ≤ ∑' n, ‖lam n‖ₑ ∧
        ∑' n, ‖lam n‖ₑ ≤ ENNReal.ofReal C * eSemigroupHardyNorm μ P f := by
  obtain ⟨c_ω, C_ω, hc_ω, hle_ω, hωb⟩ := hω.bounds
  have hC_ω : 0 < C_ω := hc_ω.trans_le hle_ω
  have hm_sq : Measurable (fun x ↦ ENNReal.ofReal (ω x ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hω.measurable.pow_const 2)
  -- Uniform forward bound on `(μ, ω)`-atoms
  obtain ⟨C_atom, hC_atom, hatom_bound⟩ :=
    eSemigroupHardyNorm_le_of_isWeightedHardyAtom hω hD hUG hLG hSymm hMeas hCK hBall
  -- Doob `h`-transformed Markov semigroup `(μ̃, P̃)`
  set μ_tilde : Measure Y := doobMeasure μ ω
  set P_tilde : ℝ → Y → Y → ℝ := doobKernel P ω
  have hBR' : IsBorelRegularMetricMeasure μ_tilde :=
    isBorelRegularMetricMeasure_doobMeasure hc_ω hle_ω hω.measurable hωb
  have hD' := isPolyDoublingMeasure_doobMeasure hD hc_ω hle_ω hωb
  have hUG' := hasUpperGaussianBound_doobKernel hUG hc_ω hle_ω hωb
  have hLG' := hasLowerGaussianBound_doobKernel hLG hc_ω hle_ω hωb
  have hSymm' : ∀ t > 0, ∀ x y, P_tilde t x y = P_tilde t y x :=
    fun _ ht x y ↦ doobKernel_symm hSymm ht x y
  have hMeas' : ∀ t > 0, Measurable (Function.uncurry (P_tilde t)) :=
    fun t ht ↦ measurable_doobKernel (hMeas t ht) hω.measurable
  have hCK' := hω.hasChapmanKolmogorov_doobKernel hCK
  have hBall' : ∀ x : Y, ∀ r > 0,
      0 < μ_tilde (ball x r) ∧ μ_tilde (ball x r) < ⊤ := fun x r hr ↦ by
    have hb := doobMeasure_bounds μ hc_ω hωb (A := ball x r) measurableSet_ball
    exact ⟨lt_of_lt_of_le
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc_ω)).ne' (hBall x r hr).1.ne')
        hb.1,
      hb.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hBall x r hr).2)⟩
  have hMarkov' : ∀ t > 0, ∀ x, ∫ y, P_tilde t x y ∂μ_tilde = 1 :=
    fun _ ht x ↦ hω.integral_doobKernel_eq_one ht x
  have hInf' : μ_tilde (univ : Set Y) = ⊤ := by
    have hb := (doobMeasure_bounds μ hc_ω hωb MeasurableSet.univ).1
    rw [hInf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc_ω)).ne'] at hb
    exact top_unique hb
  -- Grand-maximal bounds + Stein atomic decomposition on `(μ̃, P̃)`
  obtain ⟨α, C₁', C₂', hα_pos, hα_le1, hC₁', hC₂', hG1, hG2⟩ :=
    lintegral_grandMaximalOp_le_of_markov hD' hUG' hLG' hSymm' hMeas' hCK' hBall' hMarkov'
  obtain ⟨C_at, _, hC_at, _, hdecomp⟩ :=
    @exists_atomicDecomp_of_grandMaximal _ _ _ _ μ_tilde hBR' _ _ _ hD' hBall' hInf' hα_pos hα_le1
  -- Final equivalence constant
  set C_up : ℝ := (C_ω / c_ω ^ 2) * C_at * C₁' * C_ω
  have hC_up_pos : 0 < C_up := by positivity
  set C : ℝ := max C_up C_atom
  have hC_pos : 0 < C := lt_of_lt_of_le hC_up_pos (le_max_left _ _)
  have hac : μ ≪ μ_tilde := absolutelyContinuous_doobMeasure hc_ω hωb
  refine ⟨C, hC_pos, fun {f} hf ↦ ?_⟩
  have hf_int : Integrable f μ := hf.integrable
  have hf_fin : eSemigroupHardyNorm μ P f < ⊤ := hf.eSemigroupHardyNorm_lt_top
  set g : Y → ℂ := fun y ↦ (ω y : ℂ)⁻¹ * f y
  have hg_int : Integrable g μ_tilde :=
    integrable_div_omega_doobMeasure hc_ω hω.measurable hωb hf_int
  have hdoob_bounds := eSemigroupHardyNorm_doob_bounds hω hωb f
  have hG_le : ∫⁻ x, grandMaximalOp μ_tilde α g x ∂μ_tilde ≤
      ENNReal.ofReal (C₁' * C_ω) * eSemigroupHardyNorm μ P f := by
    calc ∫⁻ x, grandMaximalOp μ_tilde α g x ∂μ_tilde
      _ ≤ ENNReal.ofReal C₁' * eSemigroupHardyNorm μ_tilde P_tilde g := hG1 hg_int
      _ ≤ ENNReal.ofReal C₁' * (ENNReal.ofReal C_ω * eSemigroupHardyNorm μ P f) :=
        mul_le_mul le_rfl hdoob_bounds.2 zero_le zero_le
      _ = ENNReal.ofReal (C₁' * C_ω) * eSemigroupHardyNorm μ P f := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁'.le]
  have hG_fin : ∫⁻ x, grandMaximalOp μ_tilde α g x ∂μ_tilde < ⊤ :=
    hG_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_fin)
  obtain ⟨lam_tilde, a_tilde, z, R, hR, ha_int, ha_supp, ha_inf, ha_zero,
      hlam_sum, _, hae_sum, hL1_g, hL2_g⟩ := hdecomp hg_int hG_fin
  -- Rescale back to `(μ, ω)`-atoms
  set lam : ℕ → ℂ := fun n ↦ Complex.ofReal (C_ω / c_ω ^ 2) * lam_tilde n
  set a : ℕ → Y → ℂ := fun n x ↦ Complex.ofReal (c_ω ^ 2 / C_ω * ω x) * a_tilde n x
  have hterm_eq : ∀ n x, lam n • a n x = (ω x : ℂ) * (lam_tilde n • a_tilde n x) := fun n x ↦ by
    dsimp only [lam, a]
    rw [smul_eq_mul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div,
      Complex.ofReal_pow]
    have hc0 : (c_ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ω.ne'
    have hC0 : (C_ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_ω.ne'
    field_simp [hc0, hC0]
  have hdiff_eq : ∀ N x,
      f x - ∑ n ∈ Finset.range N, lam n • a n x =
        (ω x : ℂ) * (g x - ∑ n ∈ Finset.range N, lam_tilde n • a_tilde n x) := fun N x ↦ by
    have hωx : (ω x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hω.ne_zero x)
    have hsum : ∑ n ∈ Finset.range N, lam n • a n x =
        (ω x : ℂ) * ∑ n ∈ Finset.range N, lam_tilde n • a_tilde n x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ hterm_eq n x
    rw [hsum, mul_sub]
    dsimp only [g]
    rw [← mul_assoc, mul_inv_cancel₀ hωx, one_mul]
  have ha_atom : ∀ n, IsWeightedHardyAtom μ ω (a n) := fun n ↦
    isWeightedHardyAtom_of_doobAtom hc_ω hle_ω hω.measurable hωb (hR n)
      (hBall (z n) (R n) (hR n)).1 (hBall (z n) (R n) (hR n)).2
      (ha_int n) (ha_supp n) (ha_inf n) (ha_zero n)
  -- (1) Pointwise `μ`-a.e. `HasSum`
  have hae_f : ∀ᵐ x ∂μ, HasSum (fun n ↦ lam n • a n x) (f x) := by
    filter_upwards [hac.ae_le hae_sum] with x hx
    have hmul := hx.mul_left (ω x : ℂ)
    have hωx : (ω x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hω.ne_zero x)
    have hfg : (ω x : ℂ) * g x = f x := by
      dsimp only [g]; rw [← mul_assoc, mul_inv_cancel₀ hωx, one_mul]
    rw [hfg] at hmul
    exact hmul.congr_fun fun n ↦ hterm_eq n x
  -- (2) `L¹(μ)` convergence
  have hL1_f : Tendsto (fun N ↦ eLpNorm (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) 1 μ)
      atTop (𝓝 0) := by
    have hle_L1 : ∀ N : ℕ,
        eLpNorm (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) 1 μ ≤
          ENNReal.ofReal c_ω⁻¹ *
            eLpNorm (fun x ↦ g x - ∑ n ∈ Finset.range N, lam_tilde n • a_tilde n x) 1 μ_tilde := by
      intro N
      have hS_f : Integrable (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) μ :=
        hf_int.sub (integrable_finsetSum _ fun n _ ↦ (ha_atom n).integrable.smul (lam n))
      have hS_g : Integrable (fun x ↦ g x - ∑ n ∈ Finset.range N, lam_tilde n • a_tilde n x)
          μ_tilde :=
        hg_int.sub (integrable_finsetSum _ fun n _ ↦ (ha_int n).smul (lam_tilde n))
      rw [eLpNorm_one_eq_lintegral_eNorm hS_f.aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm hS_g.aestronglyMeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [show μ_tilde = μ.withDensity (fun x ↦ ENNReal.ofReal (ω x ^ 2)) from doobMeasure_def _ _,
        lintegral_withDensity_eq_lintegral_mul_non_measurable μ hm_sq
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine lintegral_mono fun x ↦ ?_
      rw [hdiff_eq N x, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hω.pos x)]
      simp only [Pi.mul_apply]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg (ω x))]
      refine mul_le_mul (ENNReal.ofReal_le_ofReal ?_) le_rfl zero_le zero_le
      rw [← div_eq_mul_inv, le_div_iff₀ hc_ω]
      nlinarith [(hωb x).1]
    have hlim : Tendsto (fun N ↦ ENNReal.ofReal c_ω⁻¹ *
          eLpNorm (fun x ↦ g x - ∑ n ∈ Finset.range N, lam_tilde n • a_tilde n x) 1 μ_tilde)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hL1_g (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) hle_L1
  -- (3) `L²(μ)` convergence whenever `MemLp f 2 μ`
  have hL2_f : MemLp f 2 μ →
      Tendsto (fun N ↦ eLpNorm (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) 2 μ)
        atTop (𝓝 0) := by
    intro hf2
    have hL2_g_fin : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ_tilde < ⊤ := by
      have heq : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ_tilde = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [← lintegral_sq_mul_omega_eq_doob hω.measurable hω.pos g]
        refine lintegral_congr fun x ↦ ?_
        have hωx : (ω x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hω.ne_zero x)
        dsimp only [g]
        rw [← mul_assoc, mul_inv_cancel₀ hωx, one_mul]
      rw [heq]
      have h2 := hf2.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hf_int.aestronglyMeasurable] at h2
      simp only [ENNReal.toReal_ofNat] at h2
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h2
      exact lt_irrefl ⊤ h2
    have hG2_fin : ∫⁻ x, grandMaximalOp μ_tilde α g x ^ (2 : ℝ) ∂μ_tilde < ⊤ :=
      (hG2 hg_int).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL2_g_fin)
    have hL2_conv := hL2_g hG2_fin
    refine hL2_conv.congr fun N ↦ ?_
    have hS_f : Integrable (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) μ :=
      hf_int.sub (integrable_finsetSum _ fun n _ ↦ (ha_atom n).integrable.smul (lam n))
    have hS_g : Integrable (fun x ↦ g x - ∑ n ∈ Finset.range N, lam_tilde n • a_tilde n x)
        μ_tilde :=
      hg_int.sub (integrable_finsetSum _ fun n _ ↦ (ha_int n).smul (lam_tilde n))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hS_g.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hS_f.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    rw [← lintegral_sq_mul_omega_eq_doob hω.measurable hω.pos]
    exact lintegral_congr fun x ↦ by rw [hdiff_eq N x]
  -- (4) Upper `ℓ¹` bound on `lam`
  have hlam_upper : ∑' n, ‖lam n‖ₑ ≤ ENNReal.ofReal C * eSemigroupHardyNorm μ P f := by
    have hlam_eq : ∑' n, ‖lam n‖ₑ = ENNReal.ofReal (C_ω / c_ω ^ 2) * ∑' n, ‖lam_tilde n‖ₑ := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [lam]
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    calc ∑' n, ‖lam n‖ₑ
      _ = ENNReal.ofReal (C_ω / c_ω ^ 2) * ∑' n, ‖lam_tilde n‖ₑ := hlam_eq
      _ ≤ ENNReal.ofReal (C_ω / c_ω ^ 2) *
            (ENNReal.ofReal C_at * ∫⁻ x, grandMaximalOp μ_tilde α g x ∂μ_tilde) :=
        mul_le_mul le_rfl hlam_sum zero_le zero_le
      _ ≤ ENNReal.ofReal (C_ω / c_ω ^ 2) *
            (ENNReal.ofReal C_at * (ENNReal.ofReal (C₁' * C_ω) * eSemigroupHardyNorm μ P f)) :=
        mul_le_mul le_rfl (mul_le_mul le_rfl hG_le zero_le zero_le) zero_le zero_le
      _ = ENNReal.ofReal C_up * eSemigroupHardyNorm μ P f := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp only [C_up]; ring
      _ ≤ ENNReal.ofReal C * eSemigroupHardyNorm μ P f :=
        mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl zero_le zero_le
  -- (5) Lower `ℓ¹` bound on `lam` via the uniform forward atomic bound
  have hlam_lower : ENNReal.ofReal C⁻¹ * eSemigroupHardyNorm μ P f ≤ ∑' n, ‖lam n‖ₑ := by
    have hH1_le : eSemigroupHardyNorm μ P f ≤ ENNReal.ofReal C * ∑' n, ‖lam n‖ₑ := by
      calc eSemigroupHardyNorm μ P f
        _ ≤ ∑' n, ‖lam n‖ₑ * eSemigroupHardyNorm μ P (a n) :=
          eSemigroupHardyNorm_le_tsum_of_tendsto_L1 hUG hSymm hMeas hBall hf_int
            (fun n ↦ (ha_atom n).integrable) hL1_f
            (fun n ↦ aemeasurable_heatMaximalOp_of_harmonicWeight hω hD hUG hLG hSymm hMeas
              hCK hBall (ha_atom n).integrable)
        _ ≤ ∑' n, ‖lam n‖ₑ * ENNReal.ofReal C_atom :=
          tsum_le_tsum fun n ↦ mul_le_mul le_rfl (hatom_bound (ha_atom n)) zero_le zero_le
        _ = ENNReal.ofReal C_atom * ∑' n, ‖lam n‖ₑ := by
          rw [ENNReal.tsum_mul_right, mul_comm]
        _ ≤ ENNReal.ofReal C * ∑' n, ‖lam n‖ₑ :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl zero_le zero_le
    calc ENNReal.ofReal C⁻¹ * eSemigroupHardyNorm μ P f
      _ ≤ ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C * ∑' n, ‖lam n‖ₑ) :=
        mul_le_mul le_rfl hH1_le zero_le zero_le
      _ = ∑' n, ‖lam n‖ₑ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le),
          inv_mul_cancel₀ hC_pos.ne', ENNReal.ofReal_one, one_mul]
  exact ⟨lam, a, ha_atom, hae_f, hL1_f, hL2_f, hlam_lower, hlam_upper⟩

/-- Atomic decomposition of `H¹(A)` under the bijective-ball-volume condition `(Y)`:
convenience form of `exists_weightedAtomicDecomp_of_memSemigroupHardy` when `Y` is a nonempty
Borel space with `HasBijectiveBallVolume μ`. -/
theorem exists_weightedAtomicDecomp_of_bijectiveBallVolume [Nonempty Y] [BorelSpace Y]
    {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hω : IsHarmonicWeight μ P ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hY : HasBijectiveBallVolume μ) :
    ∃ C > 0, ∀ {f : Y → ℂ}, MemSemigroupHardy μ P f →
      ∃ (lam : ℕ → ℂ) (a : ℕ → Y → ℂ),
        (∀ n, IsWeightedHardyAtom μ ω (a n)) ∧
        (∀ᵐ x ∂μ, HasSum (fun n ↦ lam n • a n x) (f x)) ∧
        Tendsto (fun N ↦ eLpNorm (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) 1 μ)
          atTop (𝓝 0) ∧
        (MemLp f 2 μ →
          Tendsto (fun N ↦ eLpNorm (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) 2 μ)
            atTop (𝓝 0)) ∧
        ENNReal.ofReal C⁻¹ * eSemigroupHardyNorm μ P f ≤ ∑' n, ‖lam n‖ₑ ∧
        ∑' n, ‖lam n‖ₑ ≤ ENNReal.ofReal C * eSemigroupHardyNorm μ P f := by
  have hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤ :=
    fun x r hr ↦ ⟨hY.measure_ball_pos x hr, hY.measure_ball_lt_top x hr⟩
  have hBR : IsBorelRegularMetricMeasure μ :=
    ⟨fun s ↦ ⟨toMeasurable μ s,
      (BorelSpace.measurable_eq (α := Y)) ▸ measurableSet_toMeasurable μ s,
      subset_toMeasurable μ s, measure_toMeasurable s⟩, fun x {_} hr ↦ hBall x _ hr⟩
  exact @exists_weightedAtomicDecomp_of_memSemigroupHardy _ _ _ _ μ hBR P ω d C_d C₁ c₁ C₂ c₂
    hω hD hUG hLG hSymm hMeas hCK hBall hY.measure_univ_eq_top

/-- Continuous embedding `H¹(A) ↪ L¹(μ)`: under `(D)`, `(UG)`, `(LG)`, Borel regularity,
Chapman–Kolmogorov, infinite total measure, and an `A`-harmonic weight `ω`, there exists `C > 0`
such that `eLpNorm f 1 μ ≤ ENNReal.ofReal C * eSemigroupHardyNorm μ P f` for every `f ∈ H¹(A)`. -/
theorem eLpNorm_one_le_mul_eSemigroupHardyNorm [IsBorelRegularMetricMeasure μ]
    {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hω : IsHarmonicWeight μ P ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hInf : μ (univ : Set Y) = ⊤) :
    ∃ C > 0, ∀ {f : Y → ℂ}, MemSemigroupHardy μ P f →
      eLpNorm f 1 μ ≤ ENNReal.ofReal C * eSemigroupHardyNorm μ P f := by
  obtain ⟨C, hC, hdecomp⟩ :=
    exists_weightedAtomicDecomp_of_memSemigroupHardy hω hD hUG hLG hSymm hMeas hCK hBall hInf
  refine ⟨C, hC, fun {f} hf ↦ ?_⟩
  obtain ⟨lam, a, ha_atom, _, hL1, _, _, hlam_up⟩ := hdecomp hf
  have hle_N : ∀ N : ℕ, eLpNorm f 1 μ ≤
      eLpNorm (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) 1 μ + ∑' n, ‖lam n‖ₑ := by
    intro N
    set S : Y → ℂ := fun x ↦ ∑ n ∈ Finset.range N, lam n • a n x
    have hS_int : Integrable S μ :=
      integrable_finsetSum (Finset.range N) fun n _ ↦ (ha_atom n).integrable.smul (lam n)
    have hdiff_int : Integrable (fun x ↦ f x - S x) μ := hf.integrable.sub hS_int
    rw [eLpNorm_one_eq_lintegral_eNorm hf.integrable.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable]
    have hS_le : ∫⁻ x, ‖S x‖ₑ ∂μ ≤ ∑' n, ‖lam n‖ₑ := by
      calc ∫⁻ x, ‖S x‖ₑ ∂μ
        _ ≤ ∫⁻ x, ∑ n ∈ Finset.range N, ‖lam n‖ₑ * ‖a n x‖ₑ ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          calc ‖∑ n ∈ Finset.range N, lam n • a n x‖ₑ
            _ ≤ ∑ n ∈ Finset.range N, ‖lam n • a n x‖ₑ := eNorm_sum_le _ _
            _ = ∑ n ∈ Finset.range N, ‖lam n‖ₑ * ‖a n x‖ₑ :=
              Finset.sum_congr rfl fun n _ ↦ by rw [smul_eq_mul, eNorm_mul]
        _ = ∑ n ∈ Finset.range N, ‖lam n‖ₑ * ∫⁻ x, ‖a n x‖ₑ ∂μ := by
          rw [lintegral_finsetSum' _ fun n _ ↦
            ((ha_atom n).integrable.aestronglyMeasurable.eNorm).const_mul _]
          exact Finset.sum_congr rfl fun n _ ↦ lintegral_const_mul' _ _ eNorm_ne_top
        _ ≤ ∑ n ∈ Finset.range N, ‖lam n‖ₑ :=
          Finset.sum_le_sum fun n _ ↦ by
            simpa only [mul_one] using
              mul_le_mul le_rfl (ha_atom n).lintegral_enorm_le_one zero_le zero_le
        _ ≤ ∑' n, ‖lam n‖ₑ := sum_le_tsum _
    calc ∫⁻ x, ‖f x‖ₑ ∂μ
      _ ≤ ∫⁻ x, (‖f x - S x‖ₑ + ‖S x‖ₑ) ∂μ := lintegral_mono fun x ↦ by
        calc ‖f x‖ₑ = ‖(f x - S x) + S x‖ₑ := by congr 1; ring
          _ ≤ ‖f x - S x‖ₑ + ‖S x‖ₑ := eNorm_add_le _ _
      _ = (∫⁻ x, ‖f x - S x‖ₑ ∂μ) + ∫⁻ x, ‖S x‖ₑ ∂μ :=
        lintegral_add_left' hdiff_int.aestronglyMeasurable.eNorm _
      _ ≤ (∫⁻ x, ‖f x - S x‖ₑ ∂μ) + ∑' n, ‖lam n‖ₑ := add_le_add le_rfl hS_le
  have hlim : Tendsto (fun N ↦
        eLpNorm (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) 1 μ + ∑' n, ‖lam n‖ₑ)
      atTop (𝓝 (∑' n, ‖lam n‖ₑ)) := by
    simpa only [zero_add] using hL1.add tendsto_const_nhds
  exact (ge_of_tendsto' hlim hle_N).trans hlam_up

/-- Weighted cancellation for `H¹(A)`: under `(D)`, `(UG)`, `(LG)`, Borel regularity,
Chapman–Kolmogorov, infinite total measure, and an `A`-harmonic weight `ω`, every `f ∈ H¹(A)`
satisfies `∫ x, f x * (ω x : ℂ) ∂μ = 0`. -/
theorem MemSemigroupHardy.integral_mul_eq_zero [IsBorelRegularMetricMeasure μ]
    {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hω : IsHarmonicWeight μ P ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hInf : μ (univ : Set Y) = ⊤)
    {f : Y → ℂ} (hf : MemSemigroupHardy μ P f) :
    ∫ x, f x * (ω x : ℂ) ∂μ = 0 := by
  obtain ⟨c_ω, C_ω, _, _, hωb⟩ := hω.bounds
  obtain ⟨_, _, hdecomp⟩ :=
    exists_weightedAtomicDecomp_of_memSemigroupHardy hω hD hUG hLG hSymm hMeas hCK hBall hInf
  obtain ⟨lam, a, ha_atom, _, hL1, _, _, _⟩ := hdecomp hf
  have hmul_int : ∀ {h : Y → ℂ}, Integrable h μ → Integrable (fun x ↦ h x * (ω x : ℂ)) μ := by
    intro h hh
    exact (hh.bdd_mul (c := C_ω)
      (Complex.continuous_ofReal.measurable.comp hω.measurable).aestronglyMeasurable
      (.of_forall fun x ↦ by
        dsimp only [Function.comp_apply]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hω.pos x)]
        exact (hωb x).2)).congr (.of_forall fun x ↦ mul_comm _ _)
  have hbound : ∀ N : ℕ, ‖∫ x, f x * (ω x : ℂ) ∂μ‖ₑ ≤
      ENNReal.ofReal C_ω *
        eLpNorm (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) 1 μ := by
    intro N
    set S : Y → ℂ := fun x ↦ ∑ n ∈ Finset.range N, lam n • a n x
    have hS_int : Integrable S μ :=
      integrable_finsetSum (Finset.range N) fun n _ ↦ (ha_atom n).integrable.smul (lam n)
    have hS_zero : ∫ x, S x * (ω x : ℂ) ∂μ = 0 := by
      have hrew : (fun x ↦ S x * (ω x : ℂ)) =
          fun x ↦ ∑ n ∈ Finset.range N, lam n * (a n x * (ω x : ℂ)) := by
        ext x; dsimp only [S]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_eq_mul]; ring
      rw [hrew, integral_finsetSum (Finset.range N) fun n _ ↦
        (hmul_int (ha_atom n).integrable).const_mul (lam n)]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [integral_const_mul, (ha_atom n).integral_mul_eq_zero, mul_zero]
    have hdiff_eq : ∫ x, f x * (ω x : ℂ) ∂μ = ∫ x, (f x - S x) * (ω x : ℂ) ∂μ := by
      have : (fun x ↦ (f x - S x) * (ω x : ℂ)) = fun x ↦ f x * (ω x : ℂ) - S x * (ω x : ℂ) := by
        ext x; ring
      rw [this, integral_sub (hmul_int hf.integrable) (hmul_int hS_int), hS_zero, sub_zero]
    change ‖∫ x, f x * (ω x : ℂ) ∂μ‖ₑ ≤ ENNReal.ofReal C_ω * eLpNorm (fun x ↦ f x - S x) 1 μ
    have hdiff_int : Integrable (fun x ↦ f x - S x) μ := hf.integrable.sub hS_int
    rw [hdiff_eq, eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    rw [eNorm_mul, mul_comm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hω.pos x)]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (hωb x).2) le_rfl zero_le zero_le
  have hlim : Tendsto (fun N ↦ ENNReal.ofReal C_ω *
        eLpNorm (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) 1 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hL1 (Or.inr ENNReal.ofReal_ne_top)
  have hzero_enorm : ‖∫ x, f x * (ω x : ℂ) ∂μ‖ₑ = 0 :=
    le_antisymm (ge_of_tendsto' hlim hbound) zero_le
  exact eNorm_eq_zero.mp hzero_enorm

end AtomicDecomposition

/-! ### 2. Uniform-Atom-Bound Criterion for `L²`-Bounded Operators on `H¹(A)` -/

section OperatorBoundednessOnHardy

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable {μ : Measure Y}

omit [PseudoMetricSpace Y] [OpensMeasurableSpace Y] in
/-- Pointwise a.e. evaluation of a finite sum in `Lp ℂ 2 μ`. -/
private theorem lp_coeFn_finsetSum {ι : Type*} (s : Finset ι) (g : ι → Lp ℂ 2 μ) :
    (↑(∑ i ∈ s, g i) : Y → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (g i : Y → ℂ) x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    simp only [Finset.sum_empty, hx, Pi.zero_apply]
  · intro i s hi ih
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (g i) (∑ j ∈ s, g j), ih] with x hadd hih
    simp only [Pi.add_apply, Finset.sum_insert hi] at hadd ⊢
    rw [hadd, hih]

/-- Uniform-atom-bound criterion for `H¹(A)`-boundedness: under `(D)`, `(UG)`, `(LG)`, Borel
regularity, Chapman–Kolmogorov, infinite total measure, and an `A`-harmonic weight `ω`, there
exists `C > 0` (depending only on `(μ, P, ω)`) such that for any bounded linear operator
`T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` and `C_T > 0` satisfying
`eSemigroupHardyNorm μ P (T a) ≤ ENNReal.ofReal C_T` and `AEMeasurable (heatMaximalOp μ P (T a)) μ`
for every `(μ, ω)`-atom `a`, we have
`eSemigroupHardyNorm μ P (T f) ≤ ENNReal.ofReal (C * C_T) * eSemigroupHardyNorm μ P f`
for every `f ∈ H¹(A) ∩ L²(μ)`. -/
theorem eSemigroupHardyNorm_map_le_of_atoms [IsBorelRegularMetricMeasure μ]
    {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hω : IsHarmonicWeight μ P ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hInf : μ (univ : Set Y) = ⊤) :
    ∃ C > 0, ∀ (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {C_T : ℝ}, 0 < C_T →
      (∀ (a : Y → ℂ) (ha : IsWeightedHardyAtom μ ω a),
        eSemigroupHardyNorm μ P (T (ha.memLp_two.toLp a)) ≤ ENNReal.ofReal C_T) →
      (∀ (a : Y → ℂ) (ha : IsWeightedHardyAtom μ ω a),
        AEMeasurable (heatMaximalOp μ P (T (ha.memLp_two.toLp a))) μ) →
      ∀ {f : Y → ℂ}, MemSemigroupHardy μ P f → (hf2 : MemLp f 2 μ) →
        eSemigroupHardyNorm μ P (T (hf2.toLp f)) ≤
          ENNReal.ofReal (C * C_T) * eSemigroupHardyNorm μ P f := by
  obtain ⟨C, hC, hdecomp⟩ :=
    exists_weightedAtomicDecomp_of_memSemigroupHardy hω hD hUG hLG hSymm hMeas hCK hBall hInf
  refine ⟨C, hC, fun T {C_T} hCT hT_atom hT_meas {f} hf hf2 ↦ ?_⟩
  obtain ⟨lam, a, ha_atom, _, _, hL2_f, _, hlam_up⟩ := hdecomp hf
  have hL2_conv := hL2_f hf2
  -- Partial sums in `Lp ℂ 2 μ`
  set aLp : ℕ → Lp ℂ 2 μ := fun n ↦ (ha_atom n).memLp_two.toLp (a n)
  set SLp : ℕ → Lp ℂ 2 μ := fun N ↦ ∑ n ∈ Finset.range N, lam n • aLp n
  -- `SLp N → hf2.toLp f` in `Lp ℂ 2 μ`
  have hSLp_ae : ∀ N : ℕ,
      (↑(hf2.toLp f - SLp N) : Y → ℂ) =ᵐ[μ]
        fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x := fun N ↦ by
    have hsum_ae : (↑(SLp N) : Y → ℂ) =ᵐ[μ] fun x ↦ ∑ n ∈ Finset.range N, lam n • a n x := by
      have h1 := lp_coeFn_finsetSum (Finset.range N) (fun n ↦ lam n • aLp n)
      have h2 : ∀ n : ℕ, (↑(lam n • aLp n) : Y → ℂ) =ᵐ[μ] fun x ↦ lam n • a n x := fun n ↦ by
        filter_upwards [Lp.coeFn_smul (lam n) (aLp n),
          (ha_atom n).memLp_two.coeFn_toLp] with x h1 h2
        rw [h1, Pi.smul_apply, h2]
      have h3 : ∀ᵐ x ∂μ, ∀ n ∈ Finset.range N, (↑(lam n • aLp n) : Y → ℂ) x = lam n • a n x :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun n _ ↦ h2 n
      filter_upwards [h1, h3] with x hx1 hx3
      rw [hx1]
      exact Finset.sum_congr rfl fun n hn ↦ hx3 n hn
    filter_upwards [Lp.coeFn_sub (hf2.toLp f) (SLp N), hf2.coeFn_toLp, hsum_ae] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hSLp_tendsto : Tendsto SLp atTop (𝓝 (hf2.toLp f)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ N in atTop,
        eLpNorm (fun x ↦ f x - ∑ n ∈ Finset.range N, lam n • a n x) 2 μ < ENNReal.ofReal ε :=
      hL2_conv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_comm, dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae (hSLp_ae N)]
    exact ENNReal.toReal_lt_of_lt_ofReal (hN₀ N hN)
  -- By continuity of `T`, `T (SLp N) → T (hf2.toLp f)` in `Lp ℂ 2 μ`
  have hTS_tendsto : Tendsto (fun N ↦ T (SLp N)) atTop (𝓝 (T (hf2.toLp f))) :=
    T.continuous.continuousAt.tendsto.comp hSLp_tendsto
  have hTS_eLp : Tendsto (fun N ↦ eLpNorm (↑(T (hf2.toLp f) - T (SLp N)) : Y → ℂ) 2 μ)
      atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun N ↦ ‖T (hf2.toLp f) - T (SLp N)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N ↦ dist (T (SLp N)) (T (hf2.toLp f))) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hTS_tendsto
      exact h1.congr fun N ↦ by rw [dist_comm, dist_eq_norm]
    have hofReal0 : Tendsto (fun N ↦ ENNReal.ofReal ‖T (hf2.toLp f) - T (SLp N)‖)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm0
    refine hofReal0.congr fun N ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  -- Pointwise domination of `heatMaximalOp μ P (T (hf2.toLp f))`
  have hpt : ∀ x : Y, heatMaximalOp μ P (T (hf2.toLp f)) x ≤
      ∑' n : ℕ, ‖lam n‖ₑ * heatMaximalOp μ P (T (aLp n)) x := by
    intro x
    refine heatMaximalOp_le fun t ht ↦ ?_
    have hK_meas_real : Measurable (fun y ↦ P t y x) :=
      (hMeas t ht).comp (measurable_id.prodMk measurable_const)
    have hK_symm : (fun y ↦ (P t x y : ℂ)) = fun y ↦ (P t y x : ℂ) := by
      ext y; rw [hSymm t ht x y]
    have hK_L2 : MemLp (fun y ↦ (P t x y : ℂ)) 2 μ := by
      rw [hK_symm]; exact hUG.memLp_two_kernel hD ht x hK_meas_real
    have hK_int_mul : ∀ g : Lp ℂ 2 μ, Integrable (fun y ↦ (P t x y : ℂ) * g y) μ := fun g ↦
      hK_L2.integrable_mul (Lp.memLp g)
    have hCS : ∀ g : Lp ℂ 2 μ,
        ‖∫ y, (P t x y : ℂ) * g y ∂μ‖ₑ ≤ eLpNorm (fun y ↦ (P t x y : ℂ)) 2 μ * eLpNorm g 2 μ := by
      intro g
      have h1 : ‖∫ y, (P t x y : ℂ) * g y ∂μ‖ₑ ≤ ∫⁻ y, ‖(P t x y : ℂ)‖ₑ * ‖g y‖ₑ ∂μ := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
        exact lintegral_congr fun y ↦ eNorm_mul _ _
      refine h1.trans ?_
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        hK_L2.aestronglyMeasurable.eNorm (Lp.aestronglyMeasurable g).eNorm
      refine hholder.trans_eq ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
          hK_L2.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable g)]
      simp only [ENNReal.toReal_ofNat]
    have hTS_eq : ∀ N : ℕ,
        ∫ y, (P t x y : ℂ) * (T (SLp N)) y ∂μ =
          ∑ n ∈ Finset.range N, lam n * ∫ y, (P t x y : ℂ) * (T (aLp n)) y ∂μ := fun N ↦ by
      have hlin : T (SLp N) = ∑ n ∈ Finset.range N, lam n • T (aLp n) := by
        dsimp only [SLp]; rw [map_sum]
        exact Finset.sum_congr rfl fun n _ ↦ map_smul T (lam n) (aLp n)
      have hae_TS : (↑(T (SLp N)) : Y → ℂ) =ᵐ[μ]
          fun y ↦ ∑ n ∈ Finset.range N, lam n • (T (aLp n)) y := by
        rw [hlin]
        have h1 := lp_coeFn_finsetSum (Finset.range N) (fun n ↦ lam n • T (aLp n))
        have h2 : ∀ n : ℕ, (↑(lam n • T (aLp n)) : Y → ℂ) =ᵐ[μ] fun y ↦ lam n • (T (aLp n)) y :=
          fun n ↦ Lp.coeFn_smul (lam n) (T (aLp n))
        have h3 : ∀ᵐ y ∂μ, ∀ n ∈ Finset.range N,
            (↑(lam n • T (aLp n)) : Y → ℂ) y = lam n • (T (aLp n)) y :=
          (ae_ball_iff (Finset.countable_toSet _)).mpr fun n _ ↦ h2 n
        filter_upwards [h1, h3] with y hy1 hy3
        rw [hy1]
        exact Finset.sum_congr rfl fun n hn ↦ hy3 n hn
      have hint_congr : ∫ y, (P t x y : ℂ) * (T (SLp N)) y ∂μ =
          ∫ y, ∑ n ∈ Finset.range N, lam n * ((P t x y : ℂ) * (T (aLp n)) y) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hae_TS] with y hy
        rw [hy, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_eq_mul]; ring
      rw [hint_congr, integral_finsetSum (Finset.range N) fun n _ ↦
        (hK_int_mul (T (aLp n))).const_mul (lam n)]
      exact Finset.sum_congr rfl fun n _ ↦ integral_const_mul _ _
    have hbound_N : ∀ N : ℕ, ‖∫ y, (P t x y : ℂ) * (T (hf2.toLp f)) y ∂μ‖ₑ ≤
        (∑' n : ℕ, ‖lam n‖ₑ * heatMaximalOp μ P (T (aLp n)) x) +
          eLpNorm (fun y ↦ (P t x y : ℂ)) 2 μ *
            eLpNorm (↑(T (hf2.toLp f) - T (SLp N)) : Y → ℂ) 2 μ := fun N ↦ by
      have hsplit_int : ∫ y, (P t x y : ℂ) * (T (hf2.toLp f)) y ∂μ =
          (∫ y, (P t x y : ℂ) * (T (SLp N)) y ∂μ) +
            ∫ y, (P t x y : ℂ) * (T (hf2.toLp f) - T (SLp N)) y ∂μ := by
        rw [← integral_add (hK_int_mul (T (SLp N))) (hK_int_mul (T (hf2.toLp f) - T (SLp N)))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (T (hf2.toLp f)) (T (SLp N))] with y hy
        rw [hy, Pi.sub_apply]; ring
      rw [hsplit_int]
      refine (eNorm_add_le _ _).trans (add_le_add ?_ (hCS (T (hf2.toLp f) - T (SLp N))))
      rw [hTS_eq N]
      calc ‖∑ n ∈ Finset.range N, lam n * ∫ y, (P t x y : ℂ) * (T (aLp n)) y ∂μ‖ₑ
        _ ≤ ∑ n ∈ Finset.range N, ‖lam n * ∫ y, (P t x y : ℂ) * (T (aLp n)) y ∂μ‖ₑ :=
          eNorm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range N, ‖lam n‖ₑ * heatMaximalOp μ P (T (aLp n)) x := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [eNorm_mul]
          exact mul_le_mul le_rfl (le_heatMaximalOp μ P (T (aLp n)) x ht) zero_le zero_le
        _ ≤ ∑' n : ℕ, ‖lam n‖ₑ * heatMaximalOp μ P (T (aLp n)) x := sum_le_tsum _
    have hlim : Tendsto (fun N : ℕ ↦
          (∑' n : ℕ, ‖lam n‖ₑ * heatMaximalOp μ P (T (aLp n)) x) +
            eLpNorm (fun y ↦ (P t x y : ℂ)) 2 μ *
              eLpNorm (↑(T (hf2.toLp f) - T (SLp N)) : Y → ℂ) 2 μ)
        atTop (𝓝 (∑' n : ℕ, ‖lam n‖ₑ * heatMaximalOp μ P (T (aLp n)) x)) := by
      have hmul : Tendsto (fun N : ℕ ↦
            eLpNorm (fun y ↦ (P t x y : ℂ)) 2 μ *
              eLpNorm (↑(T (hf2.toLp f) - T (SLp N)) : Y → ℂ) 2 μ) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hTS_eLp (Or.inr hK_L2.eLpNorm_lt_top.ne)
      simpa only [add_zero] using tendsto_const_nhds.add hmul
    exact ge_of_tendsto' hlim hbound_N
  calc eSemigroupHardyNorm μ P (T (hf2.toLp f))
    _ ≤ ∫⁻ x, ∑' n : ℕ, ‖lam n‖ₑ * heatMaximalOp μ P (T (aLp n)) x ∂μ := lintegral_mono hpt
    _ = ∑' n : ℕ, ∫⁻ x, ‖lam n‖ₑ * heatMaximalOp μ P (T (aLp n)) x ∂μ :=
      lintegral_tsum fun n ↦ (hT_meas (a n) (ha_atom n)).const_mul _
    _ = ∑' n : ℕ, ‖lam n‖ₑ * eSemigroupHardyNorm μ P (T (aLp n)) :=
      tsum_congr fun n ↦ lintegral_const_mul' _ _ eNorm_ne_top
    _ ≤ ∑' n : ℕ, ‖lam n‖ₑ * ENNReal.ofReal C_T :=
      tsum_le_tsum fun n ↦ mul_le_mul le_rfl (hT_atom (a n) (ha_atom n)) zero_le zero_le
    _ = ENNReal.ofReal C_T * ∑' n : ℕ, ‖lam n‖ₑ := by rw [ENNReal.tsum_mul_right, mul_comm]
    _ ≤ ENNReal.ofReal C_T * (ENNReal.ofReal C * eSemigroupHardyNorm μ P f) :=
      mul_le_mul le_rfl hlam_up zero_le zero_le
    _ = ENNReal.ofReal (C * C_T) * eSemigroupHardyNorm μ P f := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hCT.le, mul_comm C_T C]

/-- Convenience corollary of `eSemigroupHardyNorm_map_le_of_atoms` when `T` maps every `(μ, ω)`-atom
into `H¹(A)` (so `Integrable (T a) μ` automatically supplies
`AEMeasurable (heatMaximalOp μ P (T a)) μ` via `aemeasurable_heatMaximalOp_of_harmonicWeight`). -/
theorem eSemigroupHardyNorm_map_le_of_atoms_integrable [IsBorelRegularMetricMeasure μ]
    {P : ℝ → Y → Y → ℝ} {ω : Y → ℝ} {d C_d C₁ c₁ C₂ c₂ : ℝ}
    (hω : IsHarmonicWeight μ P ω)
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C₂ c₂)
    (hLG : HasLowerGaussianBound μ P C₁ c₁)
    (hSymm : ∀ t : ℝ, 0 < t → ∀ x y : Y, P t x y = P t y x)
    (hMeas : ∀ t : ℝ, 0 < t → Measurable (Function.uncurry (P t)))
    (hCK : HasChapmanKolmogorov μ P)
    (hBall : ∀ x : Y, ∀ r > 0, 0 < μ (ball x r) ∧ μ (ball x r) < ⊤)
    (hInf : μ (univ : Set Y) = ⊤) :
    ∃ C > 0, ∀ (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {C_T : ℝ}, 0 < C_T →
      (∀ (a : Y → ℂ) (ha : IsWeightedHardyAtom μ ω a),
        Integrable (T (ha.memLp_two.toLp a)) μ ∧
        eSemigroupHardyNorm μ P (T (ha.memLp_two.toLp a)) ≤ ENNReal.ofReal C_T) →
      ∀ {f : Y → ℂ}, MemSemigroupHardy μ P f → (hf2 : MemLp f 2 μ) →
        eSemigroupHardyNorm μ P (T (hf2.toLp f)) ≤
          ENNReal.ofReal (C * C_T) * eSemigroupHardyNorm μ P f := by
  obtain ⟨C, hC, hmap⟩ :=
    eSemigroupHardyNorm_map_le_of_atoms hω hD hUG hLG hSymm hMeas hCK hBall hInf
  exact ⟨C, hC, fun T {C_T} hCT hT {f} hf hf2 ↦
    hmap T hCT (fun a ha ↦ (hT a ha).2)
      (fun a ha ↦ aemeasurable_heatMaximalOp_of_harmonicWeight hω hD hUG hLG hSymm hMeas hCK hBall
        (hT a ha).1) hf hf2⟩

end OperatorBoundednessOnHardy

/-! ### 3. Concrete `[Nontrivial]` Positive and Negative Witnesses on `(ℝ, volume)` -/

section Examples

/-- The canonical Haar step function on `(-1, 1)`, serving as a concrete `(volume, 1)`-atom on
`(ℝ, volume)`: `1 / 2` on `(0, 1)`, `-1 / 2` on `(-1, 0)`, and `0` elsewhere. -/
noncomputable def haarAtom (x : ℝ) : ℂ :=
  (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℂ)) x +
    (Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (-1 / 2 : ℂ)) x

/-- Definitional unfolding of `MeasureTheory.haarAtom`. -/
theorem haarAtom_def (x : ℝ) :
    haarAtom x =
      (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℂ)) x +
        (Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (-1 / 2 : ℂ)) x := rfl

/-- Positive witness: `haarAtom` is a `(volume, 1)`-atom supported in `ball (0 : ℝ) 1`. -/
theorem isWeightedHardyAtom_haarAtom :
    IsWeightedHardyAtom (volume : Measure ℝ) (fun _ ↦ (1 : ℝ)) haarAtom := by
  have hint1 : Integrable ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℂ))) volume :=
    integrable_indicator_iff measurableSet_Ioo |>.mpr
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
  have hint2 : Integrable ((Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (-1 / 2 : ℂ))) volume :=
    integrable_indicator_iff measurableSet_Ioo |>.mpr
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
  have hint : Integrable haarAtom volume := hint1.add hint2
  have hvol : (volume : Measure ℝ) (ball (0 : ℝ) 1) = 2 := by
    rw [Real.volume_ball]; norm_num
  refine ⟨hint, 0, 1, zero_lt_one, by rw [hvol]; positivity,
    by rw [hvol]; exact ENNReal.ofNat_lt_top, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt, not_and_or, not_lt, not_lt] at hx
    have h1 : x ∉ Ioo (0 : ℝ) 1 := by
      intro hmem; rcases hx with h | h <;> linarith [hmem.1, hmem.2]
    have h2 : x ∉ Ioo (-1 : ℝ) 0 := by
      intro hmem; rcases hx with h | h <;> linarith [hmem.1, hmem.2]
    rw [haarAtom_def, indicator_of_notMem h1, indicator_of_notMem h2, add_zero]
  · rw [eLpNorm_exponent_top hint.aestronglyMeasurable, hvol]
    refine essSup_le_of_ae_le _ (.of_forall fun x ↦ ?_)
    have hbound : ‖haarAtom x‖ ≤ (1 / 2 : ℝ) := by
      rw [haarAtom_def]
      by_cases h1 : x ∈ Ioo (0 : ℝ) 1
      · have h2 : x ∉ Ioo (-1 : ℝ) 0 := fun h ↦ by linarith [h1.1, h.2]
        rw [indicator_of_mem h1, indicator_of_notMem h2, add_zero]; norm_num
      · by_cases h2 : x ∈ Ioo (-1 : ℝ) 0
        · rw [indicator_of_notMem h1, indicator_of_mem h2, zero_add]; norm_num
        · rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero, norm_zero]; norm_num
    dsimp only
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖haarAtom x‖
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.ofReal_le_ofReal hbound
      _ = (2 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  · simp only [Complex.ofReal_one, mul_one]
    change ∫ x, ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℂ)) x +
        (Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (-1 / 2 : ℂ)) x) ∂volume = 0
    rw [integral_add hint1 hint2, integral_indicator measurableSet_Ioo,
      integral_indicator measurableSet_Ioo, setIntegral_const, setIntegral_const,
      Real.volume_real_Ioo_of_le (by norm_num), Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num [Complex.real_smul]

/-- Measurability of the 1D Euclidean Gaussian heat kernel. -/
private theorem measurable_realGaussianKernel {t : ℝ} :
    Measurable (Function.uncurry (realGaussianKernel t)) := by
  have hcont : Continuous (Function.uncurry (realGaussianKernel t)) := by
    have heq : Function.uncurry (realGaussianKernel t) = fun p : ℝ × ℝ ↦
        (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(p.1 - p.2) ^ 2 / (4 * t)) := by
      ext ⟨x, y⟩; exact realGaussianKernel_def t x y
    rw [heq]; fun_prop
  exact hcont.measurable

private lemma hasChapmanKolmogorov_realGaussianKernel_aux :
    HasChapmanKolmogorov (volume : Measure ℝ) realGaussianKernel := fun s hs t ht y ↦ by
  refine ⟨.of_forall fun x ↦ ?_, Filter.Eventually.of_forall fun x ↦
    hasPointwiseChapmanKolmogorov_realGaussianKernel s hs t ht x y⟩
  set a : ℝ := (4 * s)⁻¹ + (4 * t)⁻¹
  have ha : 0 < a := by positivity
  set m : ℝ := (t * x + s * y) / (s + t)
  have hsq : ∀ w : ℝ, -(x - w) ^ 2 / (4 * s) + -(w - y) ^ 2 / (4 * t) =
      -(x - y) ^ 2 / (4 * (s + t)) + (-a * (w - m) ^ 2) := fun w ↦ by
    dsimp [a, m]; field_simp [hs.ne', ht.ne', (add_pos hs ht).ne']; ring
  have hint_eq : (fun w : ℝ ↦ realGaussianKernel s x w * realGaussianKernel t w y) =
      fun w : ℝ ↦ ((Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-(x - y) ^ 2 / (4 * (s + t)))) * Real.exp (-a * (w - m) ^ 2) := by
    ext w
    rw [realGaussianKernel_def, realGaussianKernel_def,
      show (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(x - w) ^ 2 / (4 * s)) *
          ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(w - y) ^ 2 / (4 * t))) =
        (Real.sqrt (4 * Real.pi * s))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
          (Real.exp (-(x - w) ^ 2 / (4 * s)) * Real.exp (-(w - y) ^ 2 / (4 * t))) by ring,
      ← Real.exp_add, hsq w, Real.exp_add]
    ring
  rw [hint_eq]
  exact ((integrable_exp_neg_mul_sq ha).comp_sub_right m).const_mul _

/-- Positive witness: `haarAtom` lies in the Gaussian semigroup Hardy space `H¹(-Δ)` on
`(ℝ, volume)`. -/
theorem memSemigroupHardy_realGaussianKernel_haarAtom :
    MemSemigroupHardy (volume : Measure ℝ) realGaussianKernel haarAtom := by
  have hBall : ∀ x : ℝ, ∀ r > 0,
      0 < (volume : Measure ℝ) (ball x r) ∧ (volume : Measure ℝ) (ball x r) < ⊤ :=
    fun x r hr ↦ ⟨hasBijectiveBallVolume_volume_real.measure_ball_pos x hr,
      hasBijectiveBallVolume_volume_real.measure_ball_lt_top x hr⟩
  obtain ⟨C_atom, _, hbound⟩ := eSemigroupHardyNorm_le_of_isWeightedHardyAtom
    (isHarmonicWeight_realGaussianKernel_const zero_lt_one)
    isPolyDoublingMeasure_volume_real hasUpperGaussianBound_realGaussianKernel
    hasLowerGaussianBound_realGaussianKernel (fun t _ x y ↦ realGaussianKernel_symm t x y)
    (fun _ _ ↦ measurable_realGaussianKernel) hasChapmanKolmogorov_realGaussianKernel_aux hBall
  exact ⟨isWeightedHardyAtom_haarAtom.integrable,
    (hbound isWeightedHardyAtom_haarAtom).trans_lt ENNReal.ofReal_lt_top⟩

/-- Negative witness: the integrable indicator `1_{(0, 1)}` fails to belong to the Gaussian
semigroup Hardy space `H¹(-Δ)` on `(ℝ, volume)` (since its integral against `ω ≡ 1` is `1 ≠ 0`,
violating `MemSemigroupHardy.integral_mul_eq_zero`). -/
theorem not_memSemigroupHardy_realGaussianKernel_unitIndicator :
    ¬ MemSemigroupHardy (volume : Measure ℝ) realGaussianKernel
        ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) := by
  intro hmem
  have hBall : ∀ x : ℝ, ∀ r > 0,
      0 < (volume : Measure ℝ) (ball x r) ∧ (volume : Measure ℝ) (ball x r) < ⊤ :=
    fun x r hr ↦ ⟨hasBijectiveBallVolume_volume_real.measure_ball_pos x hr,
      hasBijectiveBallVolume_volume_real.measure_ball_lt_top x hr⟩
  have hBR : IsBorelRegularMetricMeasure (volume : Measure ℝ) :=
    isBorelRegularMetricMeasure_of_borelSpace volume fun x {_} hr ↦ (hBall x _ hr).2
  have hzero : ∫ x : ℝ, (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x * ((1 : ℝ) : ℂ) ∂volume =
      0 :=
    @MemSemigroupHardy.integral_mul_eq_zero _ _ _ _ (volume : Measure ℝ) hBR
      realGaussianKernel (fun _ ↦ 1) _ _ _ _ _ _
      (isHarmonicWeight_realGaussianKernel_const zero_lt_one)
      isPolyDoublingMeasure_volume_real hasUpperGaussianBound_realGaussianKernel
      hasLowerGaussianBound_realGaussianKernel (fun t _ x y ↦ realGaussianKernel_symm t x y)
      (fun _ _ ↦ measurable_realGaussianKernel) hasChapmanKolmogorov_realGaussianKernel_aux hBall
      hasBijectiveBallVolume_volume_real.measure_univ_eq_top _ hmem
  have hone : ∫ x : ℝ, (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x * ((1 : ℝ) : ℂ) ∂volume =
      1 := by
    simp only [Complex.ofReal_one, mul_one, integral_indicator measurableSet_Ioo,
      setIntegral_const]
    rw [Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num [Complex.real_smul]
  exact one_ne_zero (hone.symm.trans hzero)

end Examples

end MeasureTheory
