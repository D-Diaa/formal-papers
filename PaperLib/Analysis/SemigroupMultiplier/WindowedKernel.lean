/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.PlancherelCondition

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Windowed Dyadic Spectral Multiplier Kernels

Provides the smooth wide dyadic window `wideDyadicWindow`, Carathéodory joint measurability,
super-exponential decay domination, the Fourier convolution formula for products, and the `L²`
maximal bound for `windowedSymbol R w hw g` via three-scale dyadic splitting under `(P_q)`.

## Main definitions and results

* `MeasureTheory.wideDyadicWindow`: smooth compactly supported window `ψ ∈ C_c^∞((1/4, 4))`
  equal to `1` on `[1/2, 2]`.
* `MeasureTheory.windowedSymbol`: bounded Borel symbol
  `λ ↦ 1_{0 < R ∧ λ ∈ [R/4, 4R]} · exp(λ/R) · w(λ/R) · ψ(λ/R) · g(λ/R)`.
* `MeasureTheory.exists_lintegral_sq_iSup_enorm_windowed_le`: `L²` maximal kernel bound for
  `windowedSymbol R w hw g` under `(D)`, `(UG)`, `IsSemigroupKernel`, `HasChapmanKolmogorov`,
  and `(P_q)`.
* `MeasureTheory.fourier_mul_eq_integral`: Fourier transform of a product as convolution.
* `MeasureTheory.measurable_uncurry_of_measurable_of_continuous`: Carathéodory joint measurability.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology Real ContDiff
open Filter Metric Set TauCeti FourierTransform TemperedDistribution
open PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

/-- Smooth window `ψ(u) = η(2u) + η(u) + η(u/2)` equal to `1` on `[1/2, 2]` and supported in
`(1/4, 4)`. -/
def wideDyadicWindow (u : ℝ) : ℝ :=
  dyadicPartitionCutoff (2 * u) + dyadicPartitionCutoff u + dyadicPartitionCutoff (u / 2)

/-- Definitional unfolding of `MeasureTheory.wideDyadicWindow`. -/
theorem wideDyadicWindow_def (u : ℝ) :
    wideDyadicWindow u =
      dyadicPartitionCutoff (2 * u) + dyadicPartitionCutoff u + dyadicPartitionCutoff (u / 2) :=
  rfl

theorem wideDyadicWindow_contDiff : ContDiff ℝ ∞ wideDyadicWindow := by
  unfold wideDyadicWindow
  exact ((dyadicPartitionCutoff_contDiff.comp (contDiff_const.mul contDiff_id)).add
    dyadicPartitionCutoff_contDiff).add
    (dyadicPartitionCutoff_contDiff.comp (contDiff_id.div_const 2))

theorem tsupport_wideDyadicWindow_subset :
    tsupport wideDyadicWindow ⊆ Ioo (1 / 4 : ℝ) 4 := by
  refine (closure_minimal (t := Icc (11 / 40 : ℝ) (39 / 10)) (fun u hu ↦ ?_) isClosed_Icc).trans
    (fun _ h ↦ ?_)
  · by_contra hnot
    apply Function.mem_support.mp hu
    have h1 : dyadicPartitionCutoff (2 * u) = 0 := by
      by_contra hne
      have := tsupport_dyadicPartitionCutoff_subset_Icc (subset_tsupport _ hne)
      exact hnot ⟨by linarith [this.1], by linarith [this.2]⟩
    have h2 : dyadicPartitionCutoff u = 0 := by
      by_contra hne
      have := tsupport_dyadicPartitionCutoff_subset_Icc (subset_tsupport _ hne)
      exact hnot ⟨by linarith [this.1], by linarith [this.2]⟩
    have h3 : dyadicPartitionCutoff (u / 2) = 0 := by
      by_contra hne
      have := tsupport_dyadicPartitionCutoff_subset_Icc (subset_tsupport _ hne)
      exact hnot ⟨by linarith [this.1], by linarith [this.2]⟩
    simp [wideDyadicWindow, h1, h2, h3]
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem wideDyadicWindow_hasCompactSupport : HasCompactSupport wideDyadicWindow :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (((subset_tsupport _).trans tsupport_wideDyadicWindow_subset).trans Ioo_subset_Icc_self)

theorem wideDyadicWindow_eq_one_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (1 / 2 : ℝ) 2) :
    wideDyadicWindow u = 1 := by
  have hu_pos : 0 < u := by linarith [hu.1]
  have hsum := hasSum_dyadicPartitionCutoff hu_pos
  have hzero : ∀ j : ℤ, j ∉ ({-1, 0, 1} : Finset ℤ) →
      dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * u) = 0 := fun j hj ↦ by
    by_contra hne
    have hmem := support_dyadicPartitionCutoff_subset (Function.mem_support.mpr hne)
    have hj_cases : j ≤ -2 ∨ 2 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; omega
    rcases hj_cases with hle | hge
    · have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (-j) := by
        have : (2 : ℤ) ≤ -j := by omega
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
          _ ≤ (2 : ℝ) ^ (-j) := zpow_le_zpow_right₀ one_le_two this
      have : 2 ≤ (2 : ℝ) ^ (-j) * u := by nlinarith [hu.1]
      linarith [hmem.2]
    · have h2 : (2 : ℝ) ^ (-j) ≤ 1 / 4 := by
        have : -j ≤ (-2 : ℤ) := by omega
        calc (2 : ℝ) ^ (-j) ≤ (2 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ one_le_two this
          _ = 1 / 4 := by norm_num
      have : (2 : ℝ) ^ (-j) * u ≤ 1 / 2 := by nlinarith [hu.2]
      linarith [hmem.1]
  have hfin := hsum.unique (hasSum_sum_of_ne_finset_zero hzero)
  rw [hfin]
  simp [wideDyadicWindow, add_assoc, div_eq_inv_mul]

/-- Carathéodory joint measurability on `Y × ℝ`. -/
theorem measurable_uncurry_of_measurable_of_continuous {Y : Type*} [MeasurableSpace Y]
    {F : Y → ℝ → ℂ} (hm : ∀ ξ : ℝ, Measurable fun x : Y ↦ F x ξ)
    (hc : ∀ x : Y, Continuous fun ξ : ℝ ↦ F x ξ) :
    Measurable (Function.uncurry F) := by
  let approx : ℕ → Y × ℝ → ℂ := fun n p ↦
    F p.1 ((⌊p.2 * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n)
  have hmeas : ∀ n : ℕ, Measurable (approx n) := fun n ↦ by
    intro s hs
    have heq : approx n ⁻¹' s =
        ⋃ k : ℤ, ((fun x : Y ↦ F x ((k : ℝ) / (2 : ℝ) ^ n)) ⁻¹' s) ×ˢ
          {ξ : ℝ | ⌊ξ * (2 : ℝ) ^ n⌋ = k} := by
      ext ⟨x, ξ⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
      constructor
      · intro hx; exact ⟨⌊ξ * (2 : ℝ) ^ n⌋, hx, rfl⟩
      · rintro ⟨k, hx, rfl⟩; exact hx
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ (hm _ hs).prod ?_
    exact ((Int.floor_mono.measurable).comp (measurable_id.mul measurable_const))
      (measurableSet_singleton k)
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr fun ⟨x, ξ⟩ ↦ ?_)
  refine (hc x).continuousAt.tendsto.comp ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hle1 : (⌊ξ * (2 : ℝ) ^ n⌋ : ℝ) ≤ ξ * (2 : ℝ) ^ n := Int.floor_le _
  have hlt2 : ξ * (2 : ℝ) ^ n < (⌊ξ * (2 : ℝ) ^ n⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hdist : |(⌊ξ * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n - ξ| < 1 / (2 : ℝ) ^ n := by
    rw [abs_lt]; constructor
    · have h1 : ξ * (2 : ℝ) ^ n - 1 < (⌊ξ * (2 : ℝ) ^ n⌋ : ℝ) := by linarith
      have h2 := (div_lt_div_iff_of_pos_right hpow).mpr h1
      rw [sub_div, mul_div_cancel_right₀ _ hpow.ne'] at h2
      linarith
    · have : (⌊ξ * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n ≤ ξ := (div_le_iff₀ hpow).mpr hle1
      linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ n by positivity]
  rw [Real.dist_eq]
  have h2n : (N : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    have h1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
    have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hdiv : 1 / (2 : ℝ) ^ n ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) h2n
  linarith

/-- Super-exponential decay beats arbitrary exponential growth: for `c₀ > 0`, `γ > 0`, `A : ℝ`,
`2^{l A} · exp(-c₀ · 2^{l γ})` is uniformly bounded in `l : ℕ`. -/
theorem exists_two_rpow_mul_exp_neg_le {c₀ γ : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ) (A : ℝ) :
    ∃ C > 0, ∀ l : ℕ,
      (2 : ℝ) ^ ((l : ℝ) * A) * Real.exp (-(c₀ * (2 : ℝ) ^ ((l : ℝ) * γ))) ≤ C := by
  let M : ℕ := ⌈max A 0 / γ⌉₊ + 1
  refine ⟨(M.factorial : ℝ) / c₀ ^ M, by positivity, fun l ↦ ?_⟩
  set x : ℝ := c₀ * (2 : ℝ) ^ ((l : ℝ) * γ)
  have hx : 0 < x := by positivity
  have hexp : x ^ M / (M.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le M
  have hinv : Real.exp (-x) ≤ (M.factorial : ℝ) / x ^ M := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx M), one_mul]
    simpa [mul_comm] using (div_le_iff₀ (Nat.cast_pos.mpr M.factorial_pos)).mp hexp
  have hMγ : A ≤ (M : ℝ) * γ := by
    have h1 : max A 0 / γ ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 := (div_le_iff₀ hγ).mp h1
    linarith [le_max_left A 0]
  have hpow : (2 : ℝ) ^ ((l : ℝ) * A) ≤ (2 : ℝ) ^ ((l : ℝ) * ((M : ℝ) * γ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left hMγ (Nat.cast_nonneg l))
  have hxM : x ^ M = c₀ ^ M * (2 : ℝ) ^ ((l : ℝ) * ((M : ℝ) * γ)) := by
    dsimp [x]; rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) M, ← Real.rpow_mul two_pos.le]
    congr 2; ring
  calc (2 : ℝ) ^ ((l : ℝ) * A) * Real.exp (-x)
      ≤ (2 : ℝ) ^ ((l : ℝ) * A) * ((M.factorial : ℝ) / x ^ M) := by gcongr
    _ = (M.factorial : ℝ) / c₀ ^ M *
          ((2 : ℝ) ^ ((l : ℝ) * A) / (2 : ℝ) ^ ((l : ℝ) * ((M : ℝ) * γ))) := by
        rw [hxM]; field_simp [hc₀.ne', (Real.rpow_pos_of_pos two_pos _).ne']
    _ ≤ (M.factorial : ℝ) / c₀ ^ M * 1 := by
        gcongr; exact (div_le_one (Real.rpow_pos_of_pos two_pos _)).mpr hpow
    _ = (M.factorial : ℝ) / c₀ ^ M := mul_one _

/-- Fourier transform of a product `λ · g` when `λ, g, 𝓕 g ∈ L¹(ℝ)` and `g` is continuous:
`𝓕 (λ · g) ξ = ∫ η, 𝓕 λ (ξ - η) * 𝓕 g η dη`. -/
theorem fourier_mul_eq_integral {lam g : ℝ → ℂ} (hlam : Integrable lam volume)
    (hg_cont : Continuous g) (hg_int : Integrable g volume) (hFg_int : Integrable (𝓕 g) volume)
    (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ lam u * g u) ξ = ∫ η : ℝ, 𝓕 lam (ξ - η) * 𝓕 g η := by
  have hg_inv : ∀ u : ℝ, g u = ∫ η : ℝ,
      Complex.exp (((2 * π * ⟪u, η⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 g η := fun u ↦ by
    have := hg_int.fourierInv_fourier_eq hFg_int hg_cont.continuousAt (v := u)
    rw [← this, Real.fourierInv_eq']
    exact integral_congr_ae (.of_forall fun η ↦ by dsimp only; rw [real_inner_comm])
  rw [Real.fourier_eq']
  have hprod : Integrable (Function.uncurry fun u η : ℝ ↦
      Complex.exp (((-2 * π * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (lam u * (Complex.exp (((2 * π * ⟪u, η⟫_ℝ : ℝ) : ℂ) * Complex.I) * 𝓕 g η)))
      (volume.prod volume) := by
    have hsm : AEStronglyMeasurable (Function.uncurry fun u η : ℝ ↦
        Complex.exp (((-2 * π * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          (lam u * (Complex.exp (((2 * π * ⟪u, η⟫_ℝ : ℝ) : ℂ) * Complex.I) * 𝓕 g η)))
        (volume.prod volume) := by
      have hc1 : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (((-2 * π * ⟪p.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by fun_prop
      have hc2 : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (((2 * π * ⟪p.1, p.2⟫_ℝ : ℝ) : ℂ) * Complex.I) := by fun_prop
      exact hc1.aestronglyMeasurable.mul
        ((hlam.aestronglyMeasurable.comp_fst).mul
          (hc2.aestronglyMeasurable.mul hFg_int.aestronglyMeasurable.comp_snd))
    refine ⟨hsm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hsm.eNorm]
    have hinner : ∀ u : ℝ, ∫⁻ η : ℝ, ‖Complex.exp (((-2 * π * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (lam u * (Complex.exp (((2 * π * ⟪u, η⟫_ℝ : ℝ) : ℂ) * Complex.I) * 𝓕 g η))‖ₑ =
        ‖lam u‖ₑ * ∫⁻ η : ℝ, ‖𝓕 g η‖ₑ := fun u ↦ by
      have heq : (fun η : ℝ ↦ ‖Complex.exp (((-2 * π * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          (lam u * (Complex.exp (((2 * π * ⟪u, η⟫_ℝ : ℝ) : ℂ) * Complex.I) * 𝓕 g η))‖ₑ) =
          fun η : ℝ ↦ ‖lam u‖ₑ * ‖𝓕 g η‖ₑ := funext fun η ↦ by
        have h1 : ‖Complex.exp (((-2 * π * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ₑ = 1 := by
          rw [eNorm_eq_nnNorm, Complex.nnNorm_exp_ofReal_mul_I, ENNReal.coe_one]
        have h2 : ‖Complex.exp (((2 * π * ⟪u, η⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ₑ = 1 := by
          rw [eNorm_eq_nnNorm, Complex.nnNorm_exp_ofReal_mul_I, ENNReal.coe_one]
        rw [eNorm_mul, eNorm_mul, eNorm_mul, h1, h2, one_mul, one_mul]
      rw [heq, lintegral_const_mul' _ _ eNorm_ne_top]
    simp_rw [Function.uncurry_apply_pair, hinner]
    rw [lintegral_mul_const'' _ hlam.aestronglyMeasurable.eNorm]
    exact ENNReal.mul_lt_top hlam.2 hFg_int.2
  calc ∫ u : ℝ, Complex.exp (((-2 * π * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (lam u * g u)
      = ∫ u : ℝ, ∫ η : ℝ, Complex.exp (((-2 * π * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          (lam u * (Complex.exp (((2 * π * ⟪u, η⟫_ℝ : ℝ) : ℂ) * Complex.I) * 𝓕 g η)) := by
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp only
        rw [hg_inv u, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun η ↦ by simp [smul_eq_mul])
    _ = ∫ η : ℝ, ∫ u : ℝ, Complex.exp (((-2 * π * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          (lam u * (Complex.exp (((2 * π * ⟪u, η⟫_ℝ : ℝ) : ℂ) * Complex.I) * 𝓕 g η)) :=
        integral_integral_swap hprod
    _ = ∫ η : ℝ, 𝓕 lam (ξ - η) * 𝓕 g η := by
        refine integral_congr_ae (.of_forall fun η ↦ ?_)
        dsimp only
        rw [Real.fourier_eq' lam (ξ - η), ← integral_mul_const]
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        have hexp : Complex.exp (((-2 * π * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * π * ⟪u, η⟫_ℝ : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((-2 * π * ⟪u, ξ - η⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1
          simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
        simp only [smul_eq_mul]
        calc Complex.exp (((-2 * π * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              (lam u * (Complex.exp (((2 * π * ⟪u, η⟫_ℝ : ℝ) : ℂ) * Complex.I) * 𝓕 g η))
            = (Complex.exp (((-2 * π * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((2 * π * ⟪u, η⟫_ℝ : ℝ) : ℂ) * Complex.I)) * lam u * 𝓕 g η := by ring
          _ = Complex.exp (((-2 * π * ⟪u, ξ - η⟫_ℝ : ℝ) : ℂ) * Complex.I) * lam u * 𝓕 g η := by
              rw [hexp]

/-- Windowed bounded Borel symbol
`λ ↦ 1_{0 < R ∧ λ ∈ [R/4, 4R]} · exp(λ/R) · w(λ/R) · ψ(λ/R) · g(λ/R)`. -/
def windowedSymbol (R : ℝ) (w : ℝ → ℝ) (hw : Continuous w) (g : BoundedBorelFunction ℝ) :
    BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun lam ↦ if 0 < R ∧ lam ∈ Icc (R / 4) (4 * R) then
      ((Real.exp (lam / R) * w (lam / R) * wideDyadicWindow (lam / R) : ℝ) : ℂ) * g (lam / R)
    else 0)
    (Measurable.ite
      (show MeasurableSet {lam : ℝ | 0 < R ∧ lam ∈ Icc (R / 4) (4 * R)} by
        by_cases hR : 0 < R
        · convert (measurableSet_Icc : MeasurableSet (Icc (R / 4) (4 * R))) using 1
          ext lam; simp [hR]
        · convert MeasurableSet.empty using 1
          ext lam; simp [hR])
      ((Complex.continuous_ofReal.measurable.comp
        (((Real.continuous_exp.measurable.comp (measurable_id.div_const R)).mul
          (hw.measurable.comp (measurable_id.div_const R))).mul
          (wideDyadicWindow_contDiff.continuous.measurable.comp
            (measurable_id.div_const R)))).mul
        (g.measurable.comp (measurable_id.div_const R)))
      measurable_const)
    (by
      obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (1 / 4 : ℝ) 4) (f := fun u : ℝ ↦ Real.exp u * w u * wideDyadicWindow u)
        ((Real.continuous_exp.mul hw).mul wideDyadicWindow_contDiff.continuous).continuousOn
      refine ⟨max Mw 0 * ‖g‖, by positivity, fun lam ↦ ?_⟩
      split_ifs with h
      · have hu : lam / R ∈ Icc (1 / 4 : ℝ) 4 :=
          ⟨(le_div_iff₀ h.1).mpr (by linarith [h.2.1]), (div_le_iff₀ h.1).mpr (by linarith [h.2.2])⟩
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul ((hMw _ hu).trans (le_max_left _ _)) (g.norm_coe_le_norm _)
          (norm_nonneg _) (le_max_right _ _)
      · rw [norm_zero]; positivity)

/-- Definitional evaluation of `MeasureTheory.windowedSymbol`. -/
theorem windowedSymbol_apply (R : ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    (g : BoundedBorelFunction ℝ) (lam : ℝ) :
    windowedSymbol R w hw g lam =
      if 0 < R ∧ lam ∈ Icc (R / 4) (4 * R) then
        ((Real.exp (lam / R) * w (lam / R) * wideDyadicWindow (lam / R) : ℝ) : ℂ) * g (lam / R)
      else 0 :=
  BoundedBorelFunction.ofFunction_apply _ _ _ lam

/-- Elementary `ℝ≥0∞` inequality `(a + b + c)^2 ≤ 3 (a^2 + b^2 + c^2)`. -/
private lemma add_add_sq_le_three_mul (a b c : ℝ≥0∞) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  by_cases ha : a = ⊤
  · subst ha; simp
  by_cases hb : b = ⊤
  · subst hb; simp
  by_cases hc : c = ⊤
  · subst hc; simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift c to ℝ≥0 using hc
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg ((b : ℝ) - c), sq_nonneg ((c : ℝ) - a)]

/-- `L²` maximal bound for `windowedSymbol R w hw g` via splitting `ψ = ψ_{-1} + ψ_0 + ψ_1` into
three dyadic scales `R/2`, `R`, `2R` and applying `(P_q)` at each scale. -/
theorem exists_lintegral_sq_iSup_enorm_windowed_le
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P)
    {w : ℝ → ℝ} (hw : Continuous w) :
    ∃ C_w > 0, ∀ {R : ℝ}, 0 < R → ∀ (g : BoundedBorelFunction ℝ) (y : Y),
      ∫⁻ x, (⨆ t : Ioi (0 : ℝ),
          ‖scaledHeatKernel E P R (windowedSymbol R w hw g) t.1 x y‖ₑ) ^ 2 ∂μ ≤
        ENNReal.ofReal (C_w * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
          (eLpNorm (g : ℝ → ℂ) q volume) ^ 2 := by
  obtain ⟨C_M, hCM, hL2⟩ := hP.lintegral_sq_iSup_enorm_heatMultiplierKernel_le hD hUG hK hCK
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (1 / 4 : ℝ) 4)
    (f := fun u : ℝ ↦ |w u| * (|dyadicPartitionCutoff (2 * u)| + |dyadicPartitionCutoff u| +
      |dyadicPartitionCutoff (u / 2)|))
    (by have hη := dyadicPartitionCutoff_contDiff.continuous; fun_prop)
  set Bw : ℝ := max Mw 0
  have h2sq : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
  set C_w : ℝ := 9 * C_M * (C_d * (Real.sqrt 2) ^ d) * (Bw ^ 2 * 4) + 1
  have hCw : 0 < C_w := by
    have := hD.const_pos; have := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr two_pos) d; positivity
  refine ⟨C_w, hCw, fun {R} hR g y ↦ ?_⟩
  let piece : ℤ → BoundedBorelFunction ℝ := fun j ↦
    let Rj : ℝ := (2 : ℝ) ^ j * R
    BoundedBorelFunction.ofFunction
      (fun lam ↦ if lam ∈ Icc (Rj / 2) (2 * Rj) then
        ((w (lam / R) * dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * (lam / R)) : ℝ) : ℂ) * g (lam / R)
      else 0)
      (Measurable.ite measurableSet_Icc
        ((Complex.continuous_ofReal.measurable.comp
          ((hw.measurable.comp (measurable_id.div_const R)).mul
            (dyadicPartitionCutoff_contDiff.continuous.measurable.comp
              (measurable_const.mul (measurable_id.div_const R))))).mul
          (g.measurable.comp (measurable_id.div_const R)))
        measurable_const)
      (by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (s := Icc ((2 : ℝ) ^ j / 2) (2 * (2 : ℝ) ^ j))
          (f := fun u : ℝ ↦ w u * dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * u))
          (hw.mul (dyadicPartitionCutoff_contDiff.continuous.comp
            (continuous_const.mul continuous_id))).continuousOn
        refine ⟨max M 0 * ‖g‖, by positivity, fun lam ↦ ?_⟩
        split_ifs with h
        · have hu : lam / R ∈ Icc ((2 : ℝ) ^ j / 2) (2 * (2 : ℝ) ^ j) :=
            ⟨(le_div_iff₀ hR).mpr (by dsimp [Rj] at h; linarith [h.1]),
             (div_le_iff₀ hR).mpr (by dsimp [Rj] at h; linarith [h.2])⟩
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul ((hM _ hu).trans (le_max_left _ _)) (g.norm_coe_le_norm _)
            (norm_nonneg _) (le_max_right _ _)
        · rw [norm_zero]; positivity)
  have hpiece_bound : ∀ j : ℤ, j ∈ ({-1, 0, 1} : Finset ℤ) →
      let Rj : ℝ := (2 : ℝ) ^ j * R
      let G_j : BoundedBorelFunction ℝ :=
        weightedMultiplierSymbol Rj (fun u ↦ Real.exp (((2 : ℝ) ^ j - 1) * u))
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)) (piece j)
      (∀ lam : ℝ, G_j lam = if lam ∈ Icc (Rj / 2) (2 * Rj) then
        ((Real.exp (lam / R) * w (lam / R) *
          dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * (lam / R)) : ℝ) : ℂ) * g (lam / R) else 0) ∧
      ∫⁻ x, (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_j t.1 x y‖ₑ) ^ 2 ∂μ ≤
        ENNReal.ofReal (C_M * (C_d * (Real.sqrt 2) ^ d) * (Bw ^ 2 * 4) *
          (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) * (eLpNorm (g : ℝ → ℂ) q volume) ^ 2 := by
    intro j hj Rj G_j
    have hRj : 0 < Rj := mul_pos (zpow_pos two_pos j) hR
    have h2j_lo : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> norm_num
    have h2j_hi : (2 : ℝ) ^ j ≤ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> norm_num
    have hGj_eval : ∀ lam : ℝ, G_j lam = if lam ∈ Icc (Rj / 2) (2 * Rj) then
        ((Real.exp (lam / R) * w (lam / R) *
          dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * (lam / R)) : ℝ) : ℂ) * g (lam / R) else 0 := by
      intro lam
      simp only [G_j, weightedMultiplierSymbol_apply, hRj, true_and, piece]
      split_ifs with h
      · have h' : lam ∈ Icc ((2 : ℝ) ^ j * R / 2) (2 * ((2 : ℝ) ^ j * R)) := h
        simp only [BoundedBorelFunction.ofFunction_apply, h', ↓reduceIte]
        rw [← mul_assoc]; congr 1
        rw [← Complex.ofReal_mul]; congr 1
        rw [← Real.exp_add, ← mul_assoc]; congr 2; congr 1
        dsimp [Rj]; field_simp [hR.ne', (zpow_pos (two_pos : (0 : ℝ) < 2) j).ne']; ring
      · rfl
    refine ⟨hGj_eval, ?_⟩
    have hker_eq : ∀ (t : ℝ) (x : Y), 0 < t →
        scaledHeatKernel E P R G_j t x y = heatMultiplierKernel E P Rj (piece j) t x y := by
      intro t x ht
      have hsR : 0 < 1 / (2 * R) := by positivity
      have hsRj : 0 < 1 / (2 * Rj) := by positivity
      set s₀ : ℝ := min (1 / (4 * R)) (1 / (4 * Rj))
      have hs₀ : 0 < s₀ := lt_min (by positivity) (by positivity)
      have ha : 0 < 1 / (2 * R) - s₀ := by
        have : s₀ ≤ 1 / (4 * R) := min_le_left _ _
        have : 1 / (4 * R) < 1 / (2 * R) := by
          rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
        linarith
      have hb : 0 < 1 / (2 * Rj) - s₀ := by
        have : s₀ ≤ 1 / (4 * Rj) := min_le_right _ _
        have : 1 / (4 * Rj) < 1 / (2 * Rj) := by
          rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
        linarith
      have hsplit_R : kernelSliceLp μ P (1 / (2 * R)) y =
          semigroupOp E ((1 / (2 * R) - s₀ : ℝ) : ℂ) (kernelSliceLp μ P s₀ y) := by
        rw [kernelSliceLp_eq_realKernelLp hD hUG hsR y (hK.measurable_left hsR y),
          kernelSliceLp_eq_realKernelLp hD hUG hs₀ y (hK.measurable_left hs₀ y),
          hCK.semigroupOp_realKernelLp_eq hD hUG hK ha hs₀ y]
        have heq : 1 / (2 * R) - s₀ + s₀ = 1 / (2 * R) := sub_add_cancel _ _
        simp_rw [heq]
      have hsplit_Rj : kernelSliceLp μ P (1 / (2 * Rj)) y =
          semigroupOp E ((1 / (2 * Rj) - s₀ : ℝ) : ℂ) (kernelSliceLp μ P s₀ y) := by
        rw [kernelSliceLp_eq_realKernelLp hD hUG hsRj y (hK.measurable_left hsRj y),
          kernelSliceLp_eq_realKernelLp hD hUG hs₀ y (hK.measurable_left hs₀ y),
          hCK.semigroupOp_realKernelLp_eq hD hUG hK hb hs₀ y]
        have heq : 1 / (2 * Rj) - s₀ + s₀ = 1 / (2 * Rj) := sub_add_cancel _ _
        simp_rw [heq]
      have hLp_eq : semigroupOp E ((1 / (2 * R) : ℝ) : ℂ)
            (E.integral G_j (kernelSliceLp μ P (1 / (2 * R)) y)) =
          semigroupOp E ((1 / (2 * Rj) : ℝ) : ℂ)
            (E.integral (multiplierDampSymbol Rj 1 (piece j))
              (kernelSliceLp μ P (1 / (2 * Rj)) y)) := by
        rw [hsplit_R, hsplit_Rj]
        have hLHS_mul : semigroupOp E ((1 / (2 * R) : ℝ) : ℂ)
            (E.integral G_j (semigroupOp E ((1 / (2 * R) - s₀ : ℝ) : ℂ)
              (kernelSliceLp μ P s₀ y))) =
            E.integral (semigroupSymbol ((1 / (2 * R) : ℝ) : ℂ) *
              (G_j * semigroupSymbol ((1 / (2 * R) - s₀ : ℝ) : ℂ)))
              (kernelSliceLp μ P s₀ y) := by
          simp only [semigroupOp_def, map_mul]; rfl
        have hRHS_mul : semigroupOp E ((1 / (2 * Rj) : ℝ) : ℂ)
            (E.integral (multiplierDampSymbol Rj 1 (piece j))
              (semigroupOp E ((1 / (2 * Rj) - s₀ : ℝ) : ℂ) (kernelSliceLp μ P s₀ y))) =
            E.integral (semigroupSymbol ((1 / (2 * Rj) : ℝ) : ℂ) *
              (multiplierDampSymbol Rj 1 (piece j) *
                semigroupSymbol ((1 / (2 * Rj) - s₀ : ℝ) : ℂ)))
              (kernelSliceLp μ P s₀ y) := by
          simp only [semigroupOp_def, map_mul]; rfl
        rw [hLHS_mul, hRHS_mul]
        congr 2
        ext lam
        have hre1 : (0 : ℝ) ≤ ((1 / (2 * R) : ℝ) : ℂ).re := by
          rw [Complex.ofReal_re]; exact hsR.le
        have hre2 : (0 : ℝ) ≤ ((1 / (2 * R) - s₀ : ℝ) : ℂ).re := by
          rw [Complex.ofReal_re]; exact ha.le
        have hre3 : (0 : ℝ) ≤ ((1 / (2 * Rj) : ℝ) : ℂ).re := by
          rw [Complex.ofReal_re]; exact hsRj.le
        have hre4 : (0 : ℝ) ≤ ((1 / (2 * Rj) - s₀ : ℝ) : ℂ).re := by
          rw [Complex.ofReal_re]; exact hb.le
        simp only [BoundedBorelFunction.mul_apply, hGj_eval, multiplierDampSymbol_apply,
          hRj, true_and, piece, BoundedBorelFunction.ofFunction_apply,
          semigroupSymbol_apply_of_re_nonneg hre1, semigroupSymbol_apply_of_re_nonneg hre2,
          semigroupSymbol_apply_of_re_nonneg hre3, semigroupSymbol_apply_of_re_nonneg hre4]
        by_cases hmem : lam ∈ Icc (Rj / 2) (2 * Rj)
        · have hlam : 0 ≤ lam := by linarith [hRj, hmem.1]
          have hmem' : lam ∈ Icc ((2 : ℝ) ^ j * R / 2) (2 * ((2 : ℝ) ^ j * R)) := hmem
          simp only [hmem, hmem', hlam, ↓reduceIte]
          have hL : Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) *
              ((((Real.exp (lam / R) * w (lam / R) *
                dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * (lam / R)) : ℝ) : ℂ) * g (lam / R)) *
                Complex.exp (-((1 / (2 * R) - s₀ : ℝ) : ℂ) * (lam : ℂ))) =
              Complex.exp (((s₀ * lam : ℝ) : ℂ)) *
                (((w (lam / R) * dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * (lam / R)) : ℝ) : ℂ) *
                  g (lam / R)) := by
            have h1 : ((Real.exp (lam / R) * w (lam / R) *
                dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * (lam / R)) : ℝ) : ℂ) =
                Complex.exp (((lam / R : ℝ) : ℂ)) *
                  ((w (lam / R) * dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * (lam / R)) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]; congr 1; ring
            rw [h1]
            have h2 : Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) *
                Complex.exp (((lam / R : ℝ) : ℂ)) *
                Complex.exp (-((1 / (2 * R) - s₀ : ℝ) : ℂ) * (lam : ℂ)) =
                Complex.exp (((s₀ * lam : ℝ) : ℂ)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
              have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
              push_cast; field_simp [hRne]; ring
            calc _ = (Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) *
                  Complex.exp (((lam / R : ℝ) : ℂ)) *
                  Complex.exp (-((1 / (2 * R) - s₀ : ℝ) : ℂ) * (lam : ℂ))) *
                  (((w (lam / R) * dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * (lam / R)) : ℝ) : ℂ) *
                    g (lam / R)) := by ring
              _ = _ := by rw [h2]
          have hR_eq : Complex.exp (-((1 / (2 * Rj) : ℝ) : ℂ) * (lam : ℂ)) *
              ((((Real.exp (1 * lam / Rj) : ℝ) : ℂ) *
                (((w (lam / R) * dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * (lam / R)) : ℝ) : ℂ) *
                  g (lam / R))) *
                Complex.exp (-((1 / (2 * Rj) - s₀ : ℝ) : ℂ) * (lam : ℂ))) =
              Complex.exp (((s₀ * lam : ℝ) : ℂ)) *
                (((w (lam / R) * dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * (lam / R)) : ℝ) : ℂ) *
                  g (lam / R)) := by
            rw [Complex.ofReal_exp]
            have h2 : Complex.exp (-((1 / (2 * Rj) : ℝ) : ℂ) * (lam : ℂ)) *
                Complex.exp (((1 * lam / Rj : ℝ) : ℂ)) *
                Complex.exp (-((1 / (2 * Rj) - s₀ : ℝ) : ℂ) * (lam : ℂ)) =
                Complex.exp (((s₀ * lam : ℝ) : ℂ)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
              have hRjne : (Rj : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRj.ne'
              push_cast; field_simp [hRjne]; ring
            calc _ = (Complex.exp (-((1 / (2 * Rj) : ℝ) : ℂ) * (lam : ℂ)) *
                  Complex.exp (((1 * lam / Rj : ℝ) : ℂ)) *
                  Complex.exp (-((1 / (2 * Rj) - s₀ : ℝ) : ℂ) * (lam : ℂ))) *
                  (((w (lam / R) * dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * (lam / R)) : ℝ) : ℂ) *
                    g (lam / R)) := by ring
              _ = _ := by rw [h2]
          exact hL.trans hR_eq.symm
        · simp [hmem]
      change scaledHeatKernel E P R G_j t x y =
        scaledHeatKernel E P Rj (multiplierDampSymbol Rj 1 (piece j)) t x y
      rw [scaledHeatKernel_eq_integral_of_pos hD hUG hK hCK hR ht G_j x y,
        scaledHeatKernel_eq_integral_of_pos hD hUG hK hCK hRj ht
          (multiplierDampSymbol Rj 1 (piece j)) x y, hLp_eq]
    have hsup_eq : ∀ x : Y, (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_j t.1 x y‖ₑ) =
        ⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P Rj (piece j) t.1 x y‖ₑ := fun x ↦
      iSup_congr fun ⟨t, ht⟩ ↦ by rw [hker_eq t x ht]
    simp_rw [hsup_eq]
    have hsupp : ∀ lam : ℝ, lam ∉ Icc (Rj / 2) (2 * Rj) → piece j lam = 0 := fun lam hlam ↦ by
      have hlam' : lam ∉ Icc ((2 : ℝ) ^ j * R / 2) (2 * ((2 : ℝ) ^ j * R)) := hlam
      simp only [piece, BoundedBorelFunction.ofFunction_apply, hlam', ↓reduceIte]
    have hball_le : (μ (ball y (1 / Real.sqrt Rj))).toReal⁻¹ ≤
        C_d * (Real.sqrt 2) ^ d * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ := by
      have hsr_pos : 0 < 1 / Real.sqrt R := by positivity
      have hsrj_pos : 0 < 1 / Real.sqrt Rj := by positivity
      rcases eq_or_ne (μ (ball y (1 / Real.sqrt R))) ⊤ with htop | hfin
      · have htopj := (hD.measure_ball_eq_top_iff y y hsr_pos hsrj_pos).mp htop
        rw [htop, htopj, ENNReal.toReal_top, inv_zero, mul_zero]
      · rcases eq_or_ne (μ (ball y (1 / Real.sqrt R))) 0 with hzero | hpos
        · have hzeroj := (hD.measure_ball_eq_zero_iff y y hsr_pos hsrj_pos).mp hzero
          rw [hzero, hzeroj, ENNReal.toReal_zero, inv_zero, mul_zero]
        · have hfinj : μ (ball y (1 / Real.sqrt Rj)) ≠ ⊤ := fun h ↦
            hfin ((hD.measure_ball_eq_top_iff y y hsr_pos hsrj_pos).mpr h)
          have hposj : μ (ball y (1 / Real.sqrt Rj)) ≠ 0 := fun h ↦
            hpos ((hD.measure_ball_eq_zero_iff y y hsr_pos hsrj_pos).mpr h)
          have hrad : 1 / Real.sqrt R ≤ Real.sqrt 2 * (1 / Real.sqrt Rj) := by
            dsimp [Rj]; rw [Real.sqrt_mul (zpow_pos two_pos j).le]
            have h1 : Real.sqrt ((2 : ℝ) ^ j) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt h2j_hi
            have hsrR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
            have hsr2j : 0 < Real.sqrt ((2 : ℝ) ^ j) := Real.sqrt_pos.mpr (zpow_pos two_pos j)
            rw [mul_one_div, div_le_div_iff₀ hsrR (mul_pos hsr2j hsrR), one_mul]
            nlinarith
          have hdb : μ (ball y (1 / Real.sqrt R)) ≤
              ENNReal.ofReal (C_d * (Real.sqrt 2) ^ d) * μ (ball y (1 / Real.sqrt Rj)) :=
            (measure_mono (ball_subset_ball hrad)).trans
              (hD.measure_ball_mul_le y hsrj_pos h2sq)
          have hdbR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinj) hdb
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
            have := hD.const_pos; have := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr two_pos) d
            positivity)] at hdbR
          have hv_pos : 0 < (μ (ball y (1 / Real.sqrt R))).toReal :=
            ENNReal.toReal_pos hpos hfin
          have hvj_pos : 0 < (μ (ball y (1 / Real.sqrt Rj))).toReal :=
            ENNReal.toReal_pos hposj hfinj
          rw [inv_le_iff_one_le_mul₀ hvj_pos, mul_assoc, ← div_eq_inv_mul,
            ← mul_div_assoc, one_le_div hv_pos]
          linarith
    have heLp_le : eLpNorm (fun u : ℝ ↦ piece j (Rj * u)) q volume ≤
        ENNReal.ofReal (Bw * 2) * eLpNorm (g : ℝ → ℂ) q volume := by
      have hpt : ∀ u : ℝ, ‖piece j (Rj * u)‖ ≤ Bw * ‖g ((2 : ℝ) ^ j * u)‖ := fun u ↦ by
        simp only [piece, BoundedBorelFunction.ofFunction_apply]
        split_ifs with h
        · have hu : Rj * u / R = (2 : ℝ) ^ j * u := by dsimp [Rj]; field_simp [hR.ne']
          rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hmem_Icc : (2 : ℝ) ^ j * u ∈ Icc (1 / 4 : ℝ) 4 := by
            have h1 : Rj / 2 ≤ Rj * u := h.1
            have h2 : Rj * u ≤ 2 * Rj := h.2
            have hu_lo : 1 / 2 ≤ u := by nlinarith
            have hu_hi : u ≤ 2 := by nlinarith
            exact ⟨by nlinarith, by nlinarith⟩
          have hbw : |w ((2 : ℝ) ^ j * u)| *
              |dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * ((2 : ℝ) ^ j * u))| ≤ Bw := by
            have hbm := hMw ((2 : ℝ) ^ j * u) hmem_Icc
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbm
            have hterm : |dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * ((2 : ℝ) ^ j * u))| ≤
                |dyadicPartitionCutoff (2 * ((2 : ℝ) ^ j * u))| +
                |dyadicPartitionCutoff ((2 : ℝ) ^ j * u)| +
                |dyadicPartitionCutoff (((2 : ℝ) ^ j * u) / 2)| := by
              set v : ℝ := (2 : ℝ) ^ j * u
              have hnn1 : 0 ≤ |dyadicPartitionCutoff (2 * v)| := abs_nonneg _
              have hnn2 : 0 ≤ |dyadicPartitionCutoff v| := abs_nonneg _
              have hnn3 : 0 ≤ |dyadicPartitionCutoff (v / 2)| := abs_nonneg _
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl | rfl
              · have : (2 : ℝ) ^ (-(-1 : ℤ)) * v = 2 * v := by norm_num
                rw [this]; linarith
              · have : (2 : ℝ) ^ (-(0 : ℤ)) * v = v := by norm_num
                rw [this]; linarith
              · have : (2 : ℝ) ^ (-(1 : ℤ)) * v = v / 2 := by norm_num; ring
                rw [this]; linarith
            calc |w ((2 : ℝ) ^ j * u)| *
                  |dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * ((2 : ℝ) ^ j * u))|
                ≤ |w ((2 : ℝ) ^ j * u)| * (|dyadicPartitionCutoff (2 * ((2 : ℝ) ^ j * u))| +
                  |dyadicPartitionCutoff ((2 : ℝ) ^ j * u)| +
                  |dyadicPartitionCutoff (((2 : ℝ) ^ j * u) / 2)|) :=
                  mul_le_mul_of_nonneg_left hterm (abs_nonneg _)
              _ ≤ Mw := hbm
              _ ≤ Bw := le_max_left _ _
          exact mul_le_mul_of_nonneg_right hbw (norm_nonneg _)
        · rw [norm_zero]; positivity
      have hscale : eLpNorm (fun u : ℝ ↦ g ((2 : ℝ) ^ j * u)) q volume ≤
          ENNReal.ofReal 2 * eLpNorm (g : ℝ → ℂ) q volume := by
        have hmap : Measure.map (fun u : ℝ ↦ (2 : ℝ) ^ j * u) volume =
            ENNReal.ofReal |(2 : ℝ) ^ j|⁻¹ • (volume : Measure ℝ) := by
          refine Measure.ext fun s hs ↦ ?_
          rw [Measure.map_apply (measurable_const_mul _) hs, smul_apply, smul_eq_mul,
            Real.volume_preimage_mul_left (zpow_pos two_pos j).ne', abs_inv]
        have hc_ne : ENNReal.ofReal |(2 : ℝ) ^ j|⁻¹ ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr (zpow_pos two_pos j).ne'))).ne'
        have hcomp : eLpNorm (fun u : ℝ ↦ g ((2 : ℝ) ^ j * u)) q volume =
            (ENNReal.ofReal |(2 : ℝ) ^ j|⁻¹) ^ (1 / q).toReal * eLpNorm (g : ℝ → ℂ) q volume := by
          have h1 := eLpNorm_map_measure (g := (g : ℝ → ℂ)) (f := fun u : ℝ ↦ (2 : ℝ) ^ j * u)
            (p := q) (μ := volume) g.measurable.aestronglyMeasurable
            (measurable_const_mul _).aemeasurable
          rw [hmap, eLpNorm_smul_measure_of_ne_zero hc_ne, smul_eq_mul] at h1
          exact h1.symm
        rw [hcomp]
        have hfac : (ENNReal.ofReal |(2 : ℝ) ^ j|⁻¹) ^ (1 / q).toReal ≤ ENNReal.ofReal 2 := by
          have hinv : |(2 : ℝ) ^ j|⁻¹ ≤ 2 := by
            rw [abs_of_pos (zpow_pos two_pos j)]
            exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
          by_cases hq_top : q = ⊤
          · simp [hq_top]
          · have hq_inv : (1 / q).toReal ≤ 1 := by
              rw [one_div, ENNReal.toReal_inv]
              exact inv_le_one_of_one_le₀ (by
                have : (2 : ℝ) ≤ q.toReal := by
                  have := ENNReal.toReal_mono hq_top hP.1; simpa using this
                linarith)
            rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc (|(2 : ℝ) ^ j|⁻¹) ^ (1 / q).toReal ≤ (2 : ℝ) ^ (1 / q).toReal :=
                  Real.rpow_le_rpow (by positivity) hinv ENNReal.toReal_nonneg
              _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hq_inv
              _ = 2 := Real.rpow_one 2
        gcongr
      calc eLpNorm (fun u : ℝ ↦ piece j (Rj * u)) q volume
          ≤ eLpNorm (fun u : ℝ ↦ (Bw : ℂ) * g ((2 : ℝ) ^ j * u)) q volume := by
            refine eLpNorm_mono
              ((piece j).measurable.comp (measurable_const_mul Rj)).aestronglyMeasurable fun u ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
            exact hpt u
        _ = ENNReal.ofReal Bw * eLpNorm (fun u : ℝ ↦ g ((2 : ℝ) ^ j * u)) q volume := by
            rw [show (fun u : ℝ ↦ (Bw : ℂ) * g ((2 : ℝ) ^ j * u)) =
                (Bw : ℂ) • fun u : ℝ ↦ g ((2 : ℝ) ^ j * u) from rfl, eLpNorm_const_smul,
              ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
        _ ≤ ENNReal.ofReal Bw * (ENNReal.ofReal 2 * eLpNorm (g : ℝ → ℂ) q volume) :=
            mul_le_mul_right hscale _
        _ = ENNReal.ofReal (Bw * 2) * eLpNorm (g : ℝ → ℂ) q volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (le_max_right _ _)]
    calc ∫⁻ x, (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P Rj (piece j) t.1 x y‖ₑ) ^ 2 ∂μ
        ≤ ENNReal.ofReal (C_M * (μ (ball y (1 / Real.sqrt Rj))).toReal⁻¹) *
            (eLpNorm (fun u : ℝ ↦ piece j (Rj * u)) q volume) ^ 2 := hL2 hRj (piece j) hsupp y
      _ ≤ ENNReal.ofReal (C_M * (C_d * (Real.sqrt 2) ^ d *
            (μ (ball y (1 / Real.sqrt R))).toReal⁻¹)) *
            (ENNReal.ofReal (Bw * 2) * eLpNorm (g : ℝ → ℂ) q volume) ^ 2 := by
          gcongr
      _ = ENNReal.ofReal (C_M * (C_d * (Real.sqrt 2) ^ d) * (Bw ^ 2 * 4) *
            (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) * (eLpNorm (g : ℝ → ℂ) q volume) ^ 2 := by
          rw [mul_pow, ← mul_assoc, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by
              have := hD.const_pos; have := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr two_pos) d
              positivity)]
          congr 2; ring
  let G_m1 := weightedMultiplierSymbol ((2 : ℝ) ^ (-1 : ℤ) * R)
    (fun u ↦ Real.exp (((2 : ℝ) ^ (-1 : ℤ) - 1) * u))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)) (piece (-1))
  let G_0 := weightedMultiplierSymbol ((2 : ℝ) ^ (0 : ℤ) * R)
    (fun u ↦ Real.exp (((2 : ℝ) ^ (0 : ℤ) - 1) * u))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)) (piece 0)
  let G_1 := weightedMultiplierSymbol ((2 : ℝ) ^ (1 : ℤ) * R)
    (fun u ↦ Real.exp (((2 : ℝ) ^ (1 : ℤ) - 1) * u))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)) (piece 1)
  obtain ⟨hm1_eval, hm1_bd⟩ := hpiece_bound (-1) (by simp)
  obtain ⟨h0_eval, h0_bd⟩ := hpiece_bound 0 (by simp)
  obtain ⟨h1_eval, h1_bd⟩ := hpiece_bound 1 (by simp)
  have hsum_sym : windowedSymbol R w hw g = G_m1 + G_0 + G_1 := by
    ext lam
    rw [BoundedBorelFunction.add_apply, BoundedBorelFunction.add_apply, windowedSymbol_apply,
      hm1_eval lam, h0_eval lam, h1_eval lam]
    have hη_zero : ∀ j : ℤ, lam ∉ Icc (((2 : ℝ) ^ j * R) / 2) (2 * ((2 : ℝ) ^ j * R)) →
        dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * (lam / R)) = 0 := fun j hlam ↦ by
      by_contra hne
      have hm := support_dyadicPartitionCutoff_subset (Function.mem_support.mpr hne)
      apply hlam
      have h2j : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
      have h2nj : (2 : ℝ) ^ (-j) = ((2 : ℝ) ^ j)⁻¹ := zpow_neg 2 j
      rw [h2nj, ← div_eq_inv_mul, div_div, mul_comm R ((2 : ℝ) ^ j)] at hm
      exact ⟨by linarith [(lt_div_iff₀ (mul_pos h2j hR)).mp hm.1],
             by linarith [(div_lt_iff₀ (mul_pos h2j hR)).mp hm.2]⟩
    have ht1 : (if lam ∈ Icc (((2 : ℝ) ^ (-1 : ℤ) * R) / 2) (2 * ((2 : ℝ) ^ (-1 : ℤ) * R)) then
        ((Real.exp (lam / R) * w (lam / R) *
          dyadicPartitionCutoff ((2 : ℝ) ^ (-(-1 : ℤ)) * (lam / R)) : ℝ) : ℂ) * g (lam / R)
        else 0) =
        ((Real.exp (lam / R) * w (lam / R) * dyadicPartitionCutoff (2 * (lam / R)) : ℝ) : ℂ) *
          g (lam / R) := by
      split_ifs with h
      · norm_num
      · have h0 := hη_zero (-1) h
        norm_num at h0
        rw [h0]; simp
    have ht2 : (if lam ∈ Icc (((2 : ℝ) ^ (0 : ℤ) * R) / 2) (2 * ((2 : ℝ) ^ (0 : ℤ) * R)) then
        ((Real.exp (lam / R) * w (lam / R) *
          dyadicPartitionCutoff ((2 : ℝ) ^ (-(0 : ℤ)) * (lam / R)) : ℝ) : ℂ) * g (lam / R)
        else 0) =
        ((Real.exp (lam / R) * w (lam / R) * dyadicPartitionCutoff (lam / R) : ℝ) : ℂ) *
          g (lam / R) := by
      split_ifs with h
      · norm_num
      · have h0 := hη_zero 0 h
        norm_num at h0
        rw [h0]; simp
    have ht3 : (if lam ∈ Icc (((2 : ℝ) ^ (1 : ℤ) * R) / 2) (2 * ((2 : ℝ) ^ (1 : ℤ) * R)) then
        ((Real.exp (lam / R) * w (lam / R) *
          dyadicPartitionCutoff ((2 : ℝ) ^ (-(1 : ℤ)) * (lam / R)) : ℝ) : ℂ) * g (lam / R)
        else 0) =
        ((Real.exp (lam / R) * w (lam / R) * dyadicPartitionCutoff (lam / R / 2) : ℝ) : ℂ) *
          g (lam / R) := by
      have harg : (2 : ℝ) ^ (-(1 : ℤ)) * (lam / R) = lam / R / 2 := by
        rw [show (2 : ℝ) ^ (-(1 : ℤ)) = (1 / 2 : ℝ) by norm_num]; ring
      split_ifs with h
      · rw [harg]
      · have h0 := hη_zero 1 h
        rw [harg] at h0
        rw [h0]; simp
    rw [ht1, ht2, ht3]
    by_cases hmem : lam ∈ Icc (R / 4) (4 * R)
    · simp only [hR, hmem, and_self, ↓reduceIte, wideDyadicWindow]
      push_cast; ring
    · simp only [hR, hmem, and_false, ↓reduceIte]
      have hnot : wideDyadicWindow (lam / R) = 0 := by
        by_contra hne
        have hm := tsupport_wideDyadicWindow_subset (subset_tsupport _ hne)
        apply hmem
        exact ⟨by linarith [(lt_div_iff₀ hR).mp hm.1], by linarith [(div_lt_iff₀ hR).mp hm.2]⟩
      have hsum0 :
          ((Real.exp (lam / R) * w (lam / R) * dyadicPartitionCutoff (2 * (lam / R)) : ℝ) : ℂ) *
            g (lam / R) +
          ((Real.exp (lam / R) * w (lam / R) * dyadicPartitionCutoff (lam / R) : ℝ) : ℂ) *
            g (lam / R) +
          ((Real.exp (lam / R) * w (lam / R) * dyadicPartitionCutoff (lam / R / 2) : ℝ) : ℂ) *
            g (lam / R) =
          ((Real.exp (lam / R) * w (lam / R) * wideDyadicWindow (lam / R) : ℝ) : ℂ) *
            g (lam / R) := by
        simp only [wideDyadicWindow]; push_cast; ring
      rw [hsum0, hnot]; simp
  have hpt_sq : ∀ x : Y,
      (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R (windowedSymbol R w hw g) t.1 x y‖ₑ) ^ 2 ≤
      3 * (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_m1 t.1 x y‖ₑ) ^ 2 +
      3 * (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_0 t.1 x y‖ₑ) ^ 2 +
      3 * (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_1 t.1 x y‖ₑ) ^ 2 := fun x ↦ by
    have htri : (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R (windowedSymbol R w hw g) t.1 x y‖ₑ) ≤
        (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_m1 t.1 x y‖ₑ) +
        (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_0 t.1 x y‖ₑ) +
        (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_1 t.1 x y‖ₑ) := by
      refine iSup_le fun t ↦ ?_
      have hadd : scaledHeatKernel E P R (windowedSymbol R w hw g) t.1 x y =
          scaledHeatKernel E P R G_m1 t.1 x y + scaledHeatKernel E P R G_0 t.1 x y +
          scaledHeatKernel E P R G_1 t.1 x y := by
        simp only [scaledHeatKernel_def, hsum_sym, map_add, add_apply, inner_add_right]
      rw [hadd]
      calc ‖scaledHeatKernel E P R G_m1 t.1 x y + scaledHeatKernel E P R G_0 t.1 x y +
              scaledHeatKernel E P R G_1 t.1 x y‖ₑ
          ≤ ‖scaledHeatKernel E P R G_m1 t.1 x y + scaledHeatKernel E P R G_0 t.1 x y‖ₑ +
              ‖scaledHeatKernel E P R G_1 t.1 x y‖ₑ := eNorm_add_le _ _
        _ ≤ ‖scaledHeatKernel E P R G_m1 t.1 x y‖ₑ + ‖scaledHeatKernel E P R G_0 t.1 x y‖ₑ +
              ‖scaledHeatKernel E P R G_1 t.1 x y‖ₑ := add_le_add_left (eNorm_add_le _ _) _
        _ ≤ _ := add_le_add (add_le_add
            (le_iSup (fun s : Ioi (0 : ℝ) ↦ ‖scaledHeatKernel E P R G_m1 s.1 x y‖ₑ) t)
            (le_iSup (fun s : Ioi (0 : ℝ) ↦ ‖scaledHeatKernel E P R G_0 s.1 x y‖ₑ) t))
            (le_iSup (fun s : Ioi (0 : ℝ) ↦ ‖scaledHeatKernel E P R G_1 s.1 x y‖ₑ) t)
    exact (pow_le_pow_left' htri 2).trans (add_add_sq_le_three_mul _ _ _)
  have hmeas_G : ∀ G : BoundedBorelFunction ℝ,
      Measurable fun x : Y ↦ (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G t.1 x y‖ₑ) ^ 2 :=
    fun G ↦ ((measurable_iSup_enorm_scaledHeatKernel hD hUG hK hR G).comp
      (measurable_id.prodMk measurable_const)).pow_const 2
  set A : ℝ≥0∞ := ENNReal.ofReal (C_M * (C_d * (Real.sqrt 2) ^ d) * (Bw ^ 2 * 4) *
    (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) * (eLpNorm (g : ℝ → ℂ) q volume) ^ 2
  have hsplit_int : ∫⁻ x, (3 * (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_m1 t.1 x y‖ₑ) ^ 2 +
        3 * (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_0 t.1 x y‖ₑ) ^ 2 +
        3 * (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_1 t.1 x y‖ₑ) ^ 2) ∂μ =
      3 * ∫⁻ x, (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_m1 t.1 x y‖ₑ) ^ 2 ∂μ +
      3 * ∫⁻ x, (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_0 t.1 x y‖ₑ) ^ 2 ∂μ +
      3 * ∫⁻ x, (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_1 t.1 x y‖ₑ) ^ 2 ∂μ := by
    rw [lintegral_add_left (f := fun x ↦
          3 * (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_m1 t.1 x y‖ₑ) ^ 2 +
          3 * (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_0 t.1 x y‖ₑ) ^ 2)
        (((hmeas_G G_m1).const_mul 3).add ((hmeas_G G_0).const_mul 3)),
      lintegral_add_left (f := fun x ↦
          3 * (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_m1 t.1 x y‖ₑ) ^ 2)
        ((hmeas_G G_m1).const_mul 3),
      lintegral_const_mul _ (hmeas_G G_m1), lintegral_const_mul _ (hmeas_G G_0),
      lintegral_const_mul _ (hmeas_G G_1)]
  calc ∫⁻ x, (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R (windowedSymbol R w hw g) t.1 x y‖ₑ) ^ 2 ∂μ
      ≤ ∫⁻ x, (3 * (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_m1 t.1 x y‖ₑ) ^ 2 +
          3 * (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_0 t.1 x y‖ₑ) ^ 2 +
          3 * (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_1 t.1 x y‖ₑ) ^ 2) ∂μ :=
        lintegral_mono hpt_sq
    _ = 3 * ∫⁻ x, (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_m1 t.1 x y‖ₑ) ^ 2 ∂μ +
        3 * ∫⁻ x, (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_0 t.1 x y‖ₑ) ^ 2 ∂μ +
        3 * ∫⁻ x, (⨆ t : Ioi (0 : ℝ), ‖scaledHeatKernel E P R G_1 t.1 x y‖ₑ) ^ 2 ∂μ := hsplit_int
    _ ≤ 3 * A + 3 * A + 3 * A := by gcongr
    _ = ENNReal.ofReal (9 * C_M * (C_d * (Real.sqrt 2) ^ d) * (Bw ^ 2 * 4) *
          (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) * (eLpNorm (g : ℝ → ℂ) q volume) ^ 2 := by
        have h9 : (3 : ℝ≥0∞) * A + 3 * A + 3 * A = ENNReal.ofReal 9 * A := by
          rw [show ENNReal.ofReal 9 = (9 : ℝ≥0∞) by norm_num]; ring
        rw [h9, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2; ring
    _ ≤ ENNReal.ofReal (C_w * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
          (eLpNorm (g : ℝ → ℂ) q volume) ^ 2 := by
        gcongr; dsimp [C_w]; linarith

/-- `ℝ≥0∞`-valued Cauchy–Schwarz inequality for `tsum`. -/
theorem tsum_mul_sq_le_tsum_sq_mul_tsum_sq {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (u v : α → ℝ≥0∞) :
    (∑' a, u a * v a) ^ 2 ≤ (∑' a, u a ^ 2) * (∑' a, v a ^ 2) := by
  have hpq : Real.HolderConjugate (2 : ℝ) 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure α) hpq
    (Measurable.of_discrete (f := u)).aemeasurable
    (Measurable.of_discrete (f := v)).aemeasurable
  simp only [lintegral_count, ENNReal.rpow_two] at h
  have hsq : (∑' a, u a * v a) ^ (2 : ℝ) ≤
      (((∑' a, u a ^ 2) ^ (1 / (2 : ℝ))) * ((∑' a, v a ^ 2) ^ (1 / (2 : ℝ)))) ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow h (by norm_num)
  rw [ENNReal.rpow_two, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq
  simpa using hsq

/-- `ℝ≥0∞`-valued Cauchy–Schwarz inequality for a restricted `lintegral`. -/
theorem setLIntegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {u v : α → ℝ≥0∞} (hu : AEMeasurable u (μ.restrict s)) (hv : AEMeasurable v (μ.restrict s)) :
    (∫⁻ a in s, u a * v a ∂μ) ^ 2 ≤ (∫⁻ a in s, u a ^ 2 ∂μ) * (∫⁻ a in s, v a ^ 2 ∂μ) := by
  have hpq : Real.HolderConjugate (2 : ℝ) 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict s) hpq hu hv
  simp only [ENNReal.rpow_two] at h
  have hsq : (∫⁻ a in s, u a * v a ∂μ) ^ (2 : ℝ) ≤
      (((∫⁻ a in s, u a ^ 2 ∂μ) ^ (1 / (2 : ℝ))) *
        ((∫⁻ a in s, v a ^ 2 ∂μ) ^ (1 / (2 : ℝ)))) ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow h (by norm_num)
  rw [ENNReal.rpow_two, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq
  simpa using hsq

private theorem setLIntegral_Ioi_rpow_neg {p a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (x ^ (-p)) = ENNReal.ofReal (a ^ (1 - p) / (p - 1)) := by
  have hlt : -p < -1 := by linarith
  have hint := integrableOn_Ioi_rpow_of_lt hlt ha
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi a)] fun x : ℝ ↦ x ^ (-p) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
      Real.rpow_nonneg (ha.trans hx).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_rpow_of_lt hlt ha]
  congr 1
  have hsub : -p + 1 = -(p - 1) := by ring
  have hsub2 : 1 - p = -p + 1 := by ring
  rw [hsub2, hsub, neg_div_neg_eq]

/-- Tail integral of `(1 + |ξ|)^{-p}` over `{|ξ| > Λ}` for `p > 1` and `Λ > 0`. -/
theorem setLIntegral_rpow_one_add_abs_neg_compl_le {p Λ : ℝ} (hp : 1 < p) (hΛ : 0 < Λ) :
    ∫⁻ ξ in {ξ : ℝ | Λ < |ξ|}, ENNReal.ofReal ((1 + |ξ|) ^ (-p)) ≤
      ENNReal.ofReal (2 / (p - 1) * Λ ^ (1 - p)) := by
  have hsplit : {ξ : ℝ | Λ < |ξ|} = Ioi Λ ∪ Iio (-Λ) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hneg : ∫⁻ ξ in Iio (-Λ), ENNReal.ofReal ((1 + |ξ|) ^ (-p)) =
      ∫⁻ ξ in Ioi Λ, ENNReal.ofReal ((1 + |ξ|) ^ (-p)) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Ioi Λ = Iio (-Λ) := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    calc ∫⁻ ξ in Iio (-Λ), ENNReal.ofReal ((1 + |ξ|) ^ (-p))
        = ∫⁻ ξ in Neg.neg ⁻¹' Ioi Λ, ENNReal.ofReal ((1 + |-ξ|) ^ (-p)) := by
          rw [hpre]; simp only [abs_neg]
      _ = ∫⁻ ξ in Ioi Λ, ENNReal.ofReal ((1 + |ξ|) ^ (-p)) :=
          hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
            (fun ξ ↦ ENNReal.ofReal ((1 + |ξ|) ^ (-p))) (Ioi Λ)
  have hpos : ∫⁻ ξ in Ioi Λ, ENNReal.ofReal ((1 + |ξ|) ^ (-p)) ≤
      ENNReal.ofReal (Λ ^ (1 - p) / (p - 1)) := by
    rw [← setLIntegral_Ioi_rpow_neg hp hΛ]
    refine setLIntegral_mono' measurableSet_Ioi fun ξ hξ ↦ ENNReal.ofReal_le_ofReal ?_
    have hξpos : 0 < ξ := hΛ.trans hξ
    rw [abs_of_pos hξpos]
    exact Real.rpow_le_rpow_of_nonpos hξpos (by linarith) (by linarith)
  calc ∫⁻ ξ in {ξ : ℝ | Λ < |ξ|}, ENNReal.ofReal ((1 + |ξ|) ^ (-p))
      ≤ (∫⁻ ξ in Ioi Λ, ENNReal.ofReal ((1 + |ξ|) ^ (-p))) +
          (∫⁻ ξ in Iio (-Λ), ENNReal.ofReal ((1 + |ξ|) ^ (-p))) := by
        rw [hsplit]; exact lintegral_union_le _ _ _
    _ = (∫⁻ ξ in Ioi Λ, ENNReal.ofReal ((1 + |ξ|) ^ (-p))) +
          (∫⁻ ξ in Ioi Λ, ENNReal.ofReal ((1 + |ξ|) ^ (-p))) := by rw [hneg]
    _ ≤ ENNReal.ofReal (Λ ^ (1 - p) / (p - 1)) + ENNReal.ofReal (Λ ^ (1 - p) / (p - 1)) :=
        add_le_add hpos hpos
    _ = ENNReal.ofReal (2 / (p - 1) * Λ ^ (1 - p)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Full-line integral of `(1 + |ξ|)^{-p}` for `p > 1`. -/
theorem lintegral_rpow_one_add_abs_neg_le {p : ℝ} (hp : 1 < p) :
    ∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-p)) ≤ ENNReal.ofReal (2 / (p - 1)) := by
  have huniv : (univ : Set ℝ) = Ioi 0 ∪ Iic 0 := by
    ext ξ; simp only [mem_univ, mem_union, mem_Ioi, mem_Iic, true_iff]; exact lt_or_ge 0 ξ
  have hshift : ∫⁻ ξ in Ioi (0 : ℝ), ENNReal.ofReal ((1 + |ξ|) ^ (-p)) =
      ENNReal.ofReal (1 / (p - 1)) := by
    have heq : ∫⁻ ξ in Ioi (0 : ℝ), ENNReal.ofReal ((1 + |ξ|) ^ (-p)) =
        ∫⁻ ξ in Ioi (0 : ℝ), ENNReal.ofReal ((1 + ξ) ^ (-p)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ by rw [abs_of_pos hξ]
    rw [heq]
    have hmp := measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)
    have hpre : (fun ξ : ℝ ↦ 1 + ξ) ⁻¹' Ioi 1 = Ioi 0 := by
      ext ξ; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
    have h1 : ∫⁻ ξ in (fun ξ : ℝ ↦ 1 + ξ) ⁻¹' Ioi 1, ENNReal.ofReal ((1 + ξ) ^ (-p)) =
        ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p)) :=
      hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addLeft (1 : ℝ)).measurableEmbedding
        (fun u ↦ ENNReal.ofReal (u ^ (-p))) (Ioi 1)
    rw [← hpre, h1, setLIntegral_Ioi_rpow_neg hp one_pos, Real.one_rpow]
  have hneg : ∫⁻ ξ in Iic (0 : ℝ), ENNReal.ofReal ((1 + |ξ|) ^ (-p)) =
      ENNReal.ofReal (1 / (p - 1)) := by
    have hIic : ∫⁻ ξ in Iic (0 : ℝ), ENNReal.ofReal ((1 + |ξ|) ^ (-p)) =
        ∫⁻ ξ in Iio (0 : ℝ), ENNReal.ofReal ((1 + |ξ|) ^ (-p)) :=
      setLIntegral_congr Iio_ae_eq_Iic.symm
    rw [hIic]
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    calc ∫⁻ ξ in Iio (0 : ℝ), ENNReal.ofReal ((1 + |ξ|) ^ (-p))
        = ∫⁻ ξ in Neg.neg ⁻¹' Ioi (0 : ℝ), ENNReal.ofReal ((1 + |-ξ|) ^ (-p)) := by
          rw [hpre]; simp only [abs_neg]
      _ = ∫⁻ ξ in Ioi (0 : ℝ), ENNReal.ofReal ((1 + |ξ|) ^ (-p)) :=
          hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
            (fun ξ ↦ ENNReal.ofReal ((1 + |ξ|) ^ (-p))) (Ioi 0)
      _ = ENNReal.ofReal (1 / (p - 1)) := hshift
  calc ∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + |ξ|) ^ (-p))
      = ∫⁻ ξ in Ioi (0 : ℝ) ∪ Iic 0, ENNReal.ofReal ((1 + |ξ|) ^ (-p)) := by
        rw [← huniv, Measure.restrict_univ]
    _ ≤ (∫⁻ ξ in Ioi (0 : ℝ), ENNReal.ofReal ((1 + |ξ|) ^ (-p))) +
          (∫⁻ ξ in Iic (0 : ℝ), ENNReal.ofReal ((1 + |ξ|) ^ (-p))) := lintegral_union_le _ _ _
    _ = ENNReal.ofReal (1 / (p - 1)) + ENNReal.ofReal (1 / (p - 1)) := by rw [hshift, hneg]
    _ = ENNReal.ofReal (2 / (p - 1)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end MeasureTheory
