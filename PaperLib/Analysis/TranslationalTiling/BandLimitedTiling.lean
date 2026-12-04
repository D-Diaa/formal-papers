module

public import PaperLib.Analysis.TranslationalTiling.LocalWienerTiling
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Band-Limited Neumann Inversion and Laplace-Jump Convergence for FLC Tilings

This module develops two analytic pillars for one-dimensional translational tilings along sets
`S ⊆ ℝ` of finite local complexity (FLC), following the Iosevich--Kolountzakis and
Kolountzakis--Lagarias framework without requiring nonnegativity of the tiling function `ψ`:

1. **Band-limited tiling identity via Neumann iteration**: If `ψ ∈ L¹(ℝ)` tiles `ℝ` a.e. at level
   `1` along an FLC set `S`, then there is a bandwidth radius `a > 0` such that every Schwartz
   function `f ∈ 𝓢(ℝ, ℂ)` whose Fourier transform is supported in `(-a, a)` tiles `ℝ` everywhere
   along `S` with constant sum `((∫ u, ψ u) : ℂ)⁻¹ * ∫ u, f u`.
2. **Laplace-jump functions, boundary convergence, and half-line uniqueness**: For a sequence
   `s : ℤ → ℝ` with uniform lower step bound `δ₀ > 0`, the half-plane Laplace--Dirichlet
   functions `laplaceTilingPlus` and `laplaceTilingMinus` are holomorphic on the upper and lower
   half-planes, obey `O(1 + |Im z|⁻¹)` growth near `ℝ`, have vanishing distributional jump across
   `(-a, a)` whenever `s` satisfies the band-limited tiling identity, and uniquely determine the
   positive and negative halves of `s` from their values on `± i (0, ∞)`.

## Main declarations

* `MeasureTheory.exists_bandRadius_tsum_eq_inv_integral_mul_integral`
* `MeasureTheory.laplaceTilingPlus`, `MeasureTheory.laplaceTilingPlus_def`
* `MeasureTheory.laplaceTilingMinus`, `MeasureTheory.laplaceTilingMinus_def`
* `MeasureTheory.differentiableOn_laplaceTilingPlus`,
  `MeasureTheory.differentiableOn_laplaceTilingMinus`
* `MeasureTheory.norm_laplaceTilingPlus_le`, `MeasureTheory.norm_laplaceTilingMinus_le`
* `MeasureTheory.tendsto_integral_laplaceTiling_jump`
* `MeasureTheory.eq_on_nat_of_laplaceTilingPlus_eq`,
  `MeasureTheory.eq_on_negSucc_of_laplaceTilingMinus_eq`
-/

@[expose] public section
noncomputable section

open Complex Filter Metric Set
open scoped ContDiff Convolution ENNReal FourierTransform SchwartzMap Topology

namespace MeasureTheory

/-! ### 1. Step-Bound Helpers and Rapid-Decay Summation -/

section StepHelpers

private lemma step_lower_nat {s : ℤ → ℝ} {δ₀ : ℝ}
    (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) (n : ℤ) (k : ℕ) :
    s n + (k : ℝ) * δ₀ ≤ s (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hg := hlo (n + k)
    rw [show n + ((k + 1 : ℕ) : ℤ) = n + k + 1 by omega]; push_cast; linarith

private lemma step_lower_neg_nat {s : ℤ → ℝ} {δ₀ : ℝ}
    (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) (n : ℤ) (k : ℕ) :
    s (n - k) + (k : ℝ) * δ₀ ≤ s n := by
  have h := step_lower_nat hlo (n - k) k
  rwa [sub_add_cancel] at h

private def reflectSeq (s : ℤ → ℝ) (n : ℤ) : ℝ := -s (-n - 1)

private lemma step_lower_reflect {s : ℤ → ℝ} {δ₀ : ℝ}
    (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) (n : ℤ) :
    δ₀ ≤ reflectSeq s (n + 1) - reflectSeq s n := by
  dsimp only [reflectSeq]
  have hg := hlo (-n - 2)
  rw [show -n - 2 + 1 = -n - 1 by omega] at hg
  rw [show -(n + 1) - 1 = -n - 2 by omega]
  linarith

private lemma exists_gap_pos_of_strictMono_finite {s : ℤ → ℝ}
    (hs_mono : StrictMono s)
    (hs_fin : (Set.range (fun n : ℤ ↦ s (n + 1) - s n)).Finite) :
    ∃ δ₀ > 0, ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n := by
  classical
  let G : Finset ℝ := hs_fin.toFinset
  have hG_ne : G.Nonempty := ⟨s 1 - s 0, hs_fin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  refine ⟨G.min' hG_ne, ?_, fun n ↦ G.min'_le _ (hs_fin.mem_toFinset.mpr ⟨n, rfl⟩)⟩
  obtain ⟨n, hn⟩ := hs_fin.mem_toFinset.mp (G.min'_mem hG_ne)
  rw [← hn]; exact sub_pos.mpr (hs_mono (lt_add_one n))

private lemma exists_int_bracket {s : ℤ → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) (w : ℝ) :
    ∃ n : ℤ, s n ≤ w ∧ w < s (n + 1) := by
  set M : ℕ := ⌈|w - s 0| / δ₀⌉₊ + 1
  have hM : |w - s 0| < (M : ℝ) * δ₀ := by
    dsimp only [M]; push_cast
    linarith [(div_le_iff₀ hδ₀).mp (Nat.le_ceil (|w - s 0| / δ₀))]
  have hw_lt : w < s M := by
    have h1 := step_lower_nat hlo 0 M; simp only [zero_add] at h1
    linarith [le_abs_self (w - s 0)]
  have hle_w : s (-(M : ℤ)) ≤ w := by
    have h1 := step_lower_nat hlo (-(M : ℤ)) M; simp only [neg_add_cancel] at h1
    linarith [neg_abs_le (w - s 0)]
  let I : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun n ↦ s n ≤ w
  have hI_ne : I.Nonempty :=
    ⟨-(M : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hle_w⟩⟩
  let n₀ : ℤ := I.max' hI_ne
  obtain ⟨hn₀_I, hsn₀⟩ := Finset.mem_filter.mp (Finset.max'_mem I hI_ne)
  obtain ⟨hn₀_lo, hn₀_hi⟩ := Finset.mem_Icc.mp hn₀_I
  have hn₀_lt : n₀ < (M : ℤ) :=
    lt_of_le_of_ne hn₀_hi fun heq ↦ absurd (heq ▸ hsn₀) (not_le.mpr hw_lt)
  refine ⟨n₀, hsn₀, ?_⟩
  by_contra! hle
  have := Finset.le_max' I (n₀ + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)
  omega

private lemma schwartz_inv_one_add_sq_bound (f : 𝓢(ℝ, ℂ)) :
    ∃ C ≥ 0, ∀ u : ℝ, ‖f u‖ ≤ C / (1 + u ^ 2) := by
  let C₀ := SchwartzMap.seminorm ℝ 0 0 f
  let C₂ := SchwartzMap.seminorm ℝ 2 0 f
  refine ⟨C₀ + C₂, add_nonneg (apply_nonneg _ _) (apply_nonneg _ _), fun u ↦ ?_⟩
  have h0 : ‖f u‖ ≤ C₀ := by simpa [C₀] using SchwartzMap.le_seminorm ℝ 0 0 f u
  have h2 : |u| ^ 2 * ‖f u‖ ≤ C₂ := by
    simpa [C₂, Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ 2 0 f u
  rw [sq_abs] at h2
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2)]
  linarith

private lemma summable_inv_one_add_sq_mul {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (C : ℝ) :
    Summable fun k : ℕ ↦ C / (1 + ((k : ℝ) * δ₀) ^ 2) := by
  have h1 : Summable fun k : ℕ ↦ |C| / δ₀ ^ 2 * (1 / ((k : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (|C| / δ₀ ^ 2)
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun k : ℕ ↦ |C| / δ₀ ^ 2 * (1 / ((k : ℝ) ^ 2))) h1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : (0 : ℝ) < 1 + ((k : ℝ) * δ₀) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
  calc |C| / (1 + ((k : ℝ) * δ₀) ^ 2)
      ≤ |C| / ((k : ℝ) * δ₀) ^ 2 :=
        div_le_div_of_nonneg_left (abs_nonneg C) (by positivity) (by linarith)
    _ = |C| / δ₀ ^ 2 * (1 / ((k : ℝ) ^ 2)) := by field_simp [hk_pos.ne', hδ₀.ne']

private lemma schwartz_tsum_enorm_le_uniform {s : ℤ → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) (f : 𝓢(ℝ, ℂ)) :
    ∃ M ≥ 0, ∀ w : ℝ, (∑' n : ℤ, ‖f (w - s n)‖ₑ) ≤ ENNReal.ofReal M := by
  obtain ⟨C, hC, hfb⟩ := schwartz_inv_one_add_sq_bound f
  have hsum : Summable fun k : ℕ ↦ C / (1 + ((k : ℝ) * δ₀) ^ 2) :=
    summable_inv_one_add_sq_mul hδ₀ C
  have hnn (k : ℕ) : 0 ≤ C / (1 + ((k : ℝ) * δ₀) ^ 2) := by positivity
  refine ⟨2 * ∑' k : ℕ, C / (1 + ((k : ℝ) * δ₀) ^ 2),
    mul_nonneg two_pos.le (tsum_nonneg hnn), fun w ↦ ?_⟩
  obtain ⟨n₀, hsn₀, hw_lt⟩ := exists_int_bracket hδ₀ hlo w
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun k ↦ n₀ + 1 + k) (fun k ↦ n₀ - k)
      invFun := fun n ↦ if n₀ < n then Sum.inl (n - (n₀ + 1)).toNat else Sum.inr (n₀ - n).toNat
      left_inv := by
        rintro (k | k)
        · simp; omega
        · simp
      right_inv := by intro n; dsimp only; split_ifs with h <;> (simp; omega) }
  rw [← e.tsum_eq, CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  have hpos (k : ℕ) :
      ‖f (w - s (n₀ + 1 + k))‖ₑ ≤ ENNReal.ofReal (C / (1 + ((k : ℝ) * δ₀) ^ 2)) := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((hfb _).trans ?_)
    have hstep := step_lower_nat hlo (n₀ + 1) k
    have hsq : ((k : ℝ) * δ₀) ^ 2 ≤ (w - s (n₀ + 1 + k)) ^ 2 := by
      have h1 : (k : ℝ) * δ₀ ≤ s (n₀ + 1 + k) - w := by linarith
      nlinarith [mul_nonneg (Nat.cast_nonneg k) hδ₀.le]
    exact div_le_div_of_nonneg_left hC (by positivity) (by linarith)
  have hneg (k : ℕ) :
      ‖f (w - s (n₀ - k))‖ₑ ≤ ENNReal.ofReal (C / (1 + ((k : ℝ) * δ₀) ^ 2)) := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((hfb _).trans ?_)
    have hstep := step_lower_neg_nat hlo n₀ k
    have hsq : ((k : ℝ) * δ₀) ^ 2 ≤ (w - s (n₀ - k)) ^ 2 := by
      have h1 : (k : ℝ) * δ₀ ≤ w - s (n₀ - k) := by linarith
      nlinarith [mul_nonneg (Nat.cast_nonneg k) hδ₀.le]
    exact div_le_div_of_nonneg_left hC (by positivity) (by linarith)
  have hsum_eq : (∑' k : ℕ, ENNReal.ofReal (C / (1 + ((k : ℝ) * δ₀) ^ 2))) =
      ENNReal.ofReal (∑' k : ℕ, C / (1 + ((k : ℝ) * δ₀) ^ 2)) :=
    (ENNReal.ofReal_tsum_of_nonneg hnn hsum).symm
  calc (∑' k : ℕ, ‖f (w - s (e (Sum.inl k)))‖ₑ) + (∑' k : ℕ, ‖f (w - s (e (Sum.inr k)))‖ₑ)
      ≤ (∑' k : ℕ, ENNReal.ofReal (C / (1 + ((k : ℝ) * δ₀) ^ 2))) +
          (∑' k : ℕ, ENNReal.ofReal (C / (1 + ((k : ℝ) * δ₀) ^ 2))) :=
        add_le_add (tsum_le_tsum hpos) (tsum_le_tsum hneg)
    _ = ENNReal.ofReal (2 * ∑' k : ℕ, C / (1 + ((k : ℝ) * δ₀) ^ 2)) := by
        rw [hsum_eq, ← ENNReal.ofReal_add (tsum_nonneg hnn) (tsum_nonneg hnn), two_mul]

private lemma inv_one_sub_exp_neg_le {u : ℝ} (hu : 0 < u) :
    (1 - Real.exp (-u))⁻¹ ≤ 1 + u⁻¹ := by
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hle : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp u])
  have hge : u / (1 + u) ≤ 1 - Real.exp (-u) := by
    have h1 : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      field_simp [(by positivity : (1 + u) ≠ 0)]; ring
    linarith
  calc (1 - Real.exp (-u))⁻¹ ≤ (u / (1 + u))⁻¹ := inv_anti₀ (by positivity) hge
    _ = 1 + u⁻¹ := by field_simp [hu.ne']; ring

end StepHelpers

/-! ### 2. Neumann-Series Band-Limited Tiling Identity -/

section BandLimitedTiling

private def bandBumpSchwartz : 𝓢(ℝ, ℂ) :=
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp χ.contDiff)

private lemma bandBumpSchwartz_eq_one {ξ : ℝ} (hξ : |ξ| ≤ 1 / 2) :
    bandBumpSchwartz ξ = 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  change (χ ξ : ℂ) = 1
  have hmem : ξ ∈ Metric.closedBall (0 : ℝ) χ.rIn := by
    simpa [χ, Metric.mem_closedBall, Real.dist_eq] using hξ
  rw [χ.one_of_mem_closedBall hmem, Complex.ofReal_one]

private def bandKernel : 𝓢(ℝ, ℂ) := 𝓕⁻ bandBumpSchwartz

private def bandKernelDil (r : ℝ) (x : ℝ) : ℂ := (r : ℂ) * bandKernel (r * x)

private lemma integrable_bandKernelDil {r : ℝ} (hr : 0 < r) :
    Integrable (bandKernelDil r) volume :=
  (bandKernel.integrable.comp_mul_left' hr.ne').const_mul (r : ℂ)

private lemma fourier_bandKernelDil {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    𝓕 (bandKernelDil r) ξ = bandBumpSchwartz (ξ / r) := by
  rw [Real.fourier_eq']
  have hfun : (fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) •
        bandKernelDil r x) =
      fun x : ℝ ↦ (r : ℂ) *
        (Complex.exp (↑(-2 * Real.pi * inner ℝ (r * x) (ξ / r)) * Complex.I) •
          bandKernel (r * x)) := by
    ext x
    simp only [bandKernelDil, smul_eq_mul, Real.inner_apply]
    have harg : (r * x) * (ξ / r) = x * ξ := by field_simp [hr.ne']
    rw [harg]; ring
  rw [hfun, integral_const_mul, Measure.integral_comp_mul_left
    (g := fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ u (ξ / r)) * Complex.I) •
      bandKernel u) r]
  rw [abs_inv, abs_of_pos hr, real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
  rw [← Real.fourier_eq' (bandKernel : ℝ → ℂ) (ξ / r), ← SchwartzMap.fourier_coe]
  change (𝓕 (𝓕⁻ bandBumpSchwartz)) (ξ / r) = bandBumpSchwartz (ξ / r)
  rw [FourierTransform.fourier_fourierInv_eq]

private lemma norm_bandKernelDil_sub_conv_le {ψ₀ : ℝ → ℂ} (hψ₀ : Integrable ψ₀ volume)
    (hψ₀_int : ∫ y : ℝ, ψ₀ y = 1) {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, ‖bandKernelDil r x - (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] bandKernelDil r) x‖) ≤
      ∫ y : ℝ, ‖ψ₀ y‖ * ∫ u : ℝ, ‖bandKernel u - bandKernel (u - r * y)‖ := by
  have hΦ : Integrable (bandKernelDil r) volume := integrable_bandKernelDil hr
  have hΦc : Continuous (bandKernelDil r) :=
    continuous_const.mul (bandKernel.continuous.comp (continuous_const.mul continuous_id))
  have hpt (x : ℝ) :
      bandKernelDil r x - (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] bandKernelDil r) x =
        ∫ y : ℝ, ψ₀ y * (bandKernelDil r x - bandKernelDil r (x - y)) := by
    have h1 : bandKernelDil r x = ∫ y : ℝ, ψ₀ y * bandKernelDil r x := by
      rw [integral_mul_const, hψ₀_int, one_mul]
    have hbdd : ∀ u : ℝ, ‖bandKernelDil r u‖ ≤ r * SchwartzMap.seminorm ℝ 0 0 bandKernel := by
      intro u
      simp only [bandKernelDil, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left
        (by simpa using SchwartzMap.le_seminorm ℝ 0 0 bandKernel (r * u)) hr.le
    have hint2 : Integrable (fun y : ℝ ↦ ψ₀ y * bandKernelDil r (x - y)) volume := by
      refine (hψ₀.norm.const_mul (r * SchwartzMap.seminorm ℝ 0 0 bandKernel)).mono'
        (hψ₀.aestronglyMeasurable.mul
          (hΦc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hbdd _) (norm_nonneg _)
    calc bandKernelDil r x - (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] bandKernelDil r) x
        = (∫ y : ℝ, ψ₀ y * bandKernelDil r x) - ∫ y : ℝ, ψ₀ y * bandKernelDil r (x - y) := by
            rw [← h1]; rfl
      _ = ∫ y : ℝ, (ψ₀ y * bandKernelDil r x - ψ₀ y * bandKernelDil r (x - y)) :=
            (integral_sub (hψ₀.mul_const _) hint2).symm
      _ = ∫ y : ℝ, ψ₀ y * (bandKernelDil r x - bandKernelDil r (x - y)) := by
            congr 1; ext y; ring
  have hprod1 : Integrable (fun p : ℝ × ℝ ↦ ‖ψ₀ p.2‖ * ‖bandKernelDil r p.1‖)
      (volume.prod volume) := (hΦ.norm.mul_prod hψ₀.norm).congr (ae_of_all _ fun p ↦ mul_comm _ _)
  have hprod2 : Integrable (fun p : ℝ × ℝ ↦ ‖ψ₀ p.2‖ * ‖bandKernelDil r (p.1 - p.2)‖)
      (volume.prod volume) :=
    (hψ₀.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hΦ.norm).congr
      (ae_of_all _ fun p ↦ by simp [ContinuousLinearMap.mul_apply'])
  have hprod : Integrable
      (fun p : ℝ × ℝ ↦ ‖ψ₀ p.2‖ * ‖bandKernelDil r p.1 - bandKernelDil r (p.1 - p.2)‖)
      (volume.prod volume) := by
    refine (hprod1.add hprod2).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have hc : Continuous fun p : ℝ × ℝ ↦ ‖bandKernelDil r p.1 - bandKernelDil r (p.1 - p.2)‖ :=
        ((hΦc.comp continuous_fst).sub (hΦc.comp (continuous_fst.sub continuous_snd))).norm
      exact (hψ₀.norm.aestronglyMeasurable.comp_snd).mul hc.aestronglyMeasurable
    · simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
  have hdiff_int : Integrable
      (fun x : ℝ ↦ ‖bandKernelDil r x - (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] bandKernelDil r) x‖)
      volume := (hΦ.sub (hψ₀.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hΦ)).norm
  calc (∫ x : ℝ, ‖bandKernelDil r x - (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] bandKernelDil r) x‖)
      ≤ ∫ x : ℝ, ∫ y : ℝ, ‖ψ₀ y‖ * ‖bandKernelDil r x - bandKernelDil r (x - y)‖ := by
        refine integral_mono hdiff_int hprod.integral_prod_left fun x ↦ ?_
        rw [hpt x]
        exact (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (ae_of_all _ fun y ↦ norm_mul _ _))
    _ = ∫ y : ℝ, ∫ x : ℝ, ‖ψ₀ y‖ * ‖bandKernelDil r x - bandKernelDil r (x - y)‖ :=
        integral_integral_swap hprod
    _ = ∫ y : ℝ, ‖ψ₀ y‖ * ∫ u : ℝ, ‖bandKernel u - bandKernel (u - r * y)‖ := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only; rw [integral_const_mul]; congr 1
        have hscale : (fun x : ℝ ↦ ‖bandKernelDil r x - bandKernelDil r (x - y)‖) =
            fun x : ℝ ↦ r * ‖bandKernel (r * x) - bandKernel (r * x - r * y)‖ := by
          ext x
          dsimp only [bandKernelDil]
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_sub]
        rw [hscale, integral_const_mul, Measure.integral_comp_mul_left
          (g := fun u : ℝ ↦ ‖bandKernel u - bandKernel (u - r * y)‖) r,
          abs_inv, abs_of_pos hr, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

private lemma exists_bandKernelDil_norm_sub_conv_le_half {ψ₀ : ℝ → ℂ} (hψ₀ : Integrable ψ₀ volume)
    (hψ₀_int : ∫ y : ℝ, ψ₀ y = 1) :
    ∃ r₀ > 0, (∫ x : ℝ, ‖bandKernelDil r₀ x -
      (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] bandKernelDil r₀) x‖) ≤ 1 / 2 := by
  have htend_inner (y : ℝ) :
      Tendsto (fun r : ℝ ↦ ∫ u : ℝ, ‖bandKernel u - bandKernel (u - r * y)‖) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ r * y) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun r : ℝ ↦ r * y := continuous_id.mul continuous_const
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have ht := Integrable.tendsto_integral_norm_translate_sub (μ := volume)
      bandKernel.integrable (b := (0 : ℝ)) h0
    refine ht.congr fun r ↦ integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only; rw [sub_zero, norm_sub_rev]
  have htend :
      Tendsto (fun r : ℝ ↦ ∫ y : ℝ, ‖ψ₀ y‖ * ∫ u : ℝ, ‖bandKernel u - bandKernel (u - r * y)‖)
        (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y : ℝ ↦ ‖ψ₀ y‖ * (2 * ∫ u : ℝ, ‖bandKernel u‖)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun r ↦ hψ₀.norm.aestronglyMeasurable.mul ?_
      have hc : Continuous fun y : ℝ ↦ ∫ u : ℝ, ‖bandKernel (u - r * y) - bandKernel (u - 0)‖ :=
        (bandKernel.integrable.continuous_integral_norm_translate_sub 0).comp
          (continuous_const.mul continuous_id)
      exact (hc.congr fun y ↦ integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp only; rw [sub_zero, norm_sub_rev])).aestronglyMeasurable
    · refine Eventually.of_forall fun r ↦ ae_of_all _ fun y ↦ ?_
      have hnn : 0 ≤ ∫ u : ℝ, ‖bandKernel u - bandKernel (u - r * y)‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hnn)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc (∫ u : ℝ, ‖bandKernel u - bandKernel (u - r * y)‖)
          ≤ ∫ u : ℝ, (‖bandKernel u‖ + ‖bandKernel (u - r * y)‖) :=
            integral_mono (bandKernel.integrable.sub (bandKernel.integrable.comp_sub_right _)).norm
              (bandKernel.integrable.norm.add (bandKernel.integrable.comp_sub_right _).norm)
              fun u ↦ norm_sub_le _ _
        _ = (∫ u : ℝ, ‖bandKernel u‖) + (∫ u : ℝ, ‖bandKernel (u - r * y)‖) :=
            integral_add bandKernel.integrable.norm (bandKernel.integrable.comp_sub_right _).norm
        _ = 2 * ∫ u : ℝ, ‖bandKernel u‖ := by
            rw [integral_sub_right_eq_self (fun u : ℝ ↦ ‖bandKernel u‖) (r * y), two_mul]
    · exact hψ₀.norm.mul_const _
    · refine ae_of_all _ fun y ↦ ?_
      simpa using (htend_inner y).const_mul ‖ψ₀ y‖
  rw [integral_zero] at htend
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∫ y : ℝ, ‖ψ₀ y‖ * ∫ u : ℝ, ‖bandKernel u - bandKernel (u - r * y)‖) < 1 / 2 :=
    htend.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨r₀, hr₀_lt, hr₀_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨r₀, hr₀_pos, (norm_bandKernelDil_sub_conv_le hψ₀ hψ₀_int hr₀_pos).trans hr₀_lt.le⟩

private lemma continuous_and_bounded_convolution_mul {a b : ℝ → ℂ}
    (ha : Integrable a volume) (hb_cont : Continuous b) (hb_bdd : ∃ C ≥ 0, ∀ x : ℝ, ‖b x‖ ≤ C) :
    Continuous (a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) ∧
      ∃ C' ≥ 0, ∀ x : ℝ, ‖(a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) x‖ ≤ C' := by
  obtain ⟨C, hC, hbC⟩ := hb_bdd
  refine ⟨BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ)
      ⟨C, by rintro _ ⟨x, rfl⟩; exact hbC x⟩ ha hb_cont,
    (∫ t : ℝ, ‖a t‖) * C, mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hC, fun x ↦ ?_⟩
  change ‖∫ t : ℝ, a t * b (x - t)‖ ≤ (∫ t : ℝ, ‖a t‖) * C
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ‖a t * b (x - t)‖) volume :=
    (ha.aestronglyMeasurable.mul
      (hb_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).norm
  have hint : Integrable (fun t : ℝ ↦ ‖a t * b (x - t)‖) volume :=
    (ha.norm.mul_const C).mono' hmeas (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
      exact mul_le_mul_of_nonneg_left (hbC _) (norm_nonneg _))
  calc (∫ t : ℝ, ‖a t * b (x - t)‖)
      ≤ ∫ t : ℝ, ‖a t‖ * C :=
        integral_mono hint (ha.norm.mul_const C) fun t ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbC _) (norm_nonneg _)
    _ = (∫ t : ℝ, ‖a t‖) * C := integral_mul_const _ _

private lemma fourier_sub_eq {u v : ℝ → ℂ} (hu : Integrable u volume) (hv : Integrable v volume)
    (ξ : ℝ) : 𝓕 (fun x ↦ u x - v x) ξ = 𝓕 u ξ - 𝓕 v ξ := by
  simp only [Real.fourier_eq]
  rw [← integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hu)
    ((Real.fourierIntegral_convergent_iff ξ).mpr hv)]
  congr 1; ext x; simp [smul_sub]

private lemma neumannIter_props {ψ₀ : ℝ → ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hψ₀ : Integrable ψ₀ volume)
    (hh_le : (∫ x : ℝ, ‖bandKernelDil r₀ x -
      (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] bandKernelDil r₀) x‖) ≤ 1 / 2)
    (f : 𝓢(ℝ, ℂ)) (hf_supp : Function.support (𝓕 (f : ℝ → ℂ)) ⊆ Set.Ioo (-(r₀ / 2)) (r₀ / 2)) :
    let h : ℝ → ℂ := fun x ↦
      bandKernelDil r₀ x - (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] bandKernelDil r₀) x
    let g : ℕ → ℝ → ℂ := Nat.rec (fun x ↦ f x) (fun _ u ↦ h ⋆[ContinuousLinearMap.mul ℂ ℂ] u)
    ∀ k : ℕ, Integrable (g k) volume ∧ Continuous (g k) ∧
      (∃ C ≥ 0, ∀ x : ℝ, ‖g k x‖ ≤ C) ∧
      (∀ ξ : ℝ, 𝓕 (g k) ξ = (𝓕 h ξ) ^ k * (𝓕 f) ξ) ∧
      (∀ x : ℝ, (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] g k) x = g k x - g (k + 1) x) := by
  intro h g
  have hΦ : Integrable (bandKernelDil r₀) volume := integrable_bandKernelDil hr₀
  have hψΦ := hψ₀.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hΦ
  have hh_int : Integrable h volume := hΦ.sub hψΦ
  have hh_fourier (ξ : ℝ) : 𝓕 h ξ = bandBumpSchwartz (ξ / r₀) * (1 - 𝓕 ψ₀ ξ) := by
    rw [fourier_sub_eq hΦ hψΦ ξ, Real.fourier_mul_convolution_eq hψ₀ hΦ ξ,
      fourier_bandKernelDil hr₀ ξ]
    ring
  have hbasic : ∀ k : ℕ, Integrable (g k) volume ∧ Continuous (g k) ∧
      (∃ C ≥ 0, ∀ x : ℝ, ‖g k x‖ ≤ C) ∧
      (∀ ξ : ℝ, 𝓕 (g k) ξ = (𝓕 h ξ) ^ k * (𝓕 f) ξ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨f.integrable, f.continuous,
        ⟨SchwartzMap.seminorm ℝ 0 0 f, apply_nonneg _ _,
          fun x ↦ by simpa [g] using SchwartzMap.le_seminorm ℝ 0 0 f x⟩,
        fun ξ ↦ by simp [g, SchwartzMap.fourier_coe]⟩
    | succ k ih =>
      obtain ⟨hint, hcont, hbdd, hfour⟩ := ih
      obtain ⟨hc', hb'⟩ := continuous_and_bounded_convolution_mul hh_int hcont hbdd
      refine ⟨hh_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hint,
        hc', hb', fun ξ ↦ ?_⟩
      change 𝓕 (h ⋆[ContinuousLinearMap.mul ℂ ℂ] g k) ξ = (𝓕 h ξ) ^ (k + 1) * (𝓕 f) ξ
      rw [Real.fourier_mul_convolution_eq hh_int hint ξ, hfour ξ, pow_succ']; ring
  intro k
  obtain ⟨hint, hcont, hbdd, hfour⟩ := hbasic k
  obtain ⟨hint1, hcont1, -, hfour1⟩ := hbasic (k + 1)
  refine ⟨hint, hcont, hbdd, hfour, fun x ↦ ?_⟩
  have hconv_cont : Continuous (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] g k) :=
    (continuous_and_bounded_convolution_mul hψ₀ hcont hbdd).1
  have hconv_int : Integrable (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] g k) volume :=
    hψ₀.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hint
  have hfeq (ξ : ℝ) :
      𝓕 (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] g k) ξ = 𝓕 (fun u ↦ g k u - g (k + 1) u) ξ := by
    rw [Real.fourier_mul_convolution_eq hψ₀ hint ξ, fourier_sub_eq hint hint1 ξ,
      hfour ξ, hfour1 ξ, pow_succ']
    by_cases hξ : (𝓕 f) ξ = 0
    · simp [hξ]
    · have hmem : ξ ∈ Set.Ioo (-(r₀ / 2)) (r₀ / 2) := by
        apply hf_supp; rw [Function.mem_support, ← SchwartzMap.fourier_coe]; exact hξ
      have habs_lt : |ξ| < r₀ / 2 := abs_lt.mpr hmem
      have habs : |ξ / r₀| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hr₀, div_le_iff₀ hr₀]
        linarith
      rw [hh_fourier ξ, bandBumpSchwartz_eq_one habs, one_mul]; ring
  have hF_int : Integrable (𝓕 (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] g k)) volume := by
    have hcF : Continuous (𝓕 (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] g k)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hconv_int
    refine ((𝓕 f).integrable.norm.const_mul ((∫ u : ℝ, ‖ψ₀ u‖) * (1 / 2 : ℝ) ^ k)).mono'
      hcF.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.fourier_mul_convolution_eq hψ₀ hint ξ, hfour ξ, norm_mul, norm_mul, norm_pow]
    have h1 : ‖𝓕 ψ₀ ξ‖ ≤ ∫ u : ℝ, ‖ψ₀ u‖ := Real.norm_fourier_le_integral_norm ψ₀ ξ
    have h2 : ‖𝓕 h ξ‖ ≤ 1 / 2 := (Real.norm_fourier_le_integral_norm h ξ).trans hh_le
    calc ‖𝓕 ψ₀ ξ‖ * (‖𝓕 h ξ‖ ^ k * ‖(𝓕 f) ξ‖)
        ≤ (∫ u : ℝ, ‖ψ₀ u‖) * ((1 / 2 : ℝ) ^ k * ‖(𝓕 f) ξ‖) := by gcongr
      _ = (∫ u : ℝ, ‖ψ₀ u‖) * (1 / 2 : ℝ) ^ k * ‖(𝓕 f) ξ‖ := by ring
  have hinv1 := congrFun (hconv_cont.fourierInv_fourier_eq hconv_int hF_int) x
  have hinv2 := congrFun ((hcont.sub hcont1).fourierInv_fourier_eq (hint.sub hint1)
    (hF_int.congr (ae_of_all _ hfeq))) x
  change (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] g k) x = (g k - g (k + 1)) x
  rw [← hinv1, ← hinv2]
  exact Real.fourierInv_congr_ae (ae_of_all _ hfeq) x

private lemma neumannIter_tsum_enorm_bound {S : Set ℝ} [Countable S] {h : ℝ → ℂ} {g : ℕ → ℝ → ℂ}
    {M : ℝ} (hh_int : Integrable h volume) (hh_le : (∫ u : ℝ, ‖h u‖) ≤ 1 / 2)
    (hg_cont : ∀ k, Continuous (g k))
    (hg_step : ∀ k w, g (k + 1) w = (h ⋆[ContinuousLinearMap.mul ℂ ℂ] g k) w)
    (h0 : ∀ w : ℝ, (∑' p : S, ‖g 0 (w - p.1)‖ₑ) ≤ ENNReal.ofReal M) :
    ∀ k : ℕ, ∀ w : ℝ, (∑' p : S, ‖g k (w - p.1)‖ₑ) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k * M) := by
  intro k
  induction k with
  | zero => intro w; simpa using h0 w
  | succ k ih =>
    intro w
    have hterm (p : S) : ‖g (k + 1) (w - p.1)‖ₑ ≤
        ∫⁻ t : ℝ, ‖h t‖ₑ * ‖g k ((w - t) - p.1)‖ₑ := by
      rw [hg_step k (w - p.1)]
      change ‖∫ t : ℝ, h t * g k (w - p.1 - t)‖ₑ ≤ _
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t ↦ ?_)
      rw [eNorm_mul, sub_right_comm]
    calc (∑' p : S, ‖g (k + 1) (w - p.1)‖ₑ)
        ≤ ∑' p : S, ∫⁻ t : ℝ, ‖h t‖ₑ * ‖g k ((w - t) - p.1)‖ₑ := tsum_le_tsum hterm
      _ = ∫⁻ t : ℝ, ∑' p : S, ‖h t‖ₑ * ‖g k ((w - t) - p.1)‖ₑ := by
          refine (lintegral_tsum fun p ↦ ?_).symm
          have hm : Continuous fun t : ℝ ↦ g k ((w - t) - p.1) :=
            (hg_cont k).comp ((continuous_const.sub continuous_id).sub continuous_const)
          exact hh_int.aestronglyMeasurable.eNorm.mul hm.aestronglyMeasurable.eNorm
      _ = ∫⁻ t : ℝ, ‖h t‖ₑ * (∑' p : S, ‖g k ((w - t) - p.1)‖ₑ) := by
          congr 1; ext t; rw [ENNReal.tsum_mul_left]
      _ ≤ ∫⁻ t : ℝ, ‖h t‖ₑ * ENNReal.ofReal ((1 / 2 : ℝ) ^ k * M) :=
          lintegral_mono fun t ↦ mul_le_mul_right (ih (w - t)) _
      _ = (∫⁻ t : ℝ, ‖h t‖ₑ) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k * M) :=
          lintegral_mul_const'' _ hh_int.aestronglyMeasurable.eNorm
      _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k * M) := by
          gcongr
          rw [← ofReal_integral_norm_eq_lintegral_eNorm hh_int]
          exact ENNReal.ofReal_le_ofReal hh_le
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) * M) := by
          rw [← ENNReal.ofReal_mul (by norm_num), pow_succ', mul_assoc]

/-- **Neumann-series band-limited tiling identity.**
If `ψ ∈ L¹(ℝ)` (not necessarily nonnegative) tiles `ℝ` a.e. at level `1` along a set `S ⊆ ℝ`
of finite local complexity, then there exists a bandwidth radius `a > 0` such that every Schwartz
function `f ∈ 𝓢(ℝ, ℂ)` with `Function.support (𝓕 (f : ℝ → ℂ)) ⊆ Set.Ioo (-a) a` tiles `ℝ`
everywhere along `S` with constant sum `((∫ u, ψ u) : ℂ)⁻¹ * ∫ u, f u`. -/
theorem exists_bandRadius_tsum_eq_inv_integral_mul_integral
    {ψ : ℝ → ℝ} {S : Set ℝ}
    (hψ : Integrable ψ volume) (hS : HasFiniteLocalComplexity S)
    (htile : ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ ψ (ξ - s.1)) ∧ (∑' s : S, ψ (ξ - s.1)) = 1) :
    ∃ a > 0, ∀ (f : 𝓢(ℝ, ℂ)), Function.support (𝓕 (f : ℝ → ℂ)) ⊆ Set.Ioo (-a) a → ∀ x : ℝ,
      Summable (fun s : S ↦ f (x - s.1)) ∧
        (∑' s : S, f (x - s.1)) = ((∫ u : ℝ, ψ u : ℝ) : ℂ)⁻¹ * ∫ u : ℝ, f u := by
  have hint_pos := integral_pos_of_flc_of_ae_tsum_eq_one hψ hS htile
  obtain ⟨s, hs_mono, hs_range, hs_fin⟩ := hasFiniteLocalComplexity_iff.mp hS
  obtain ⟨δ₀, hδ₀, hlo⟩ := exists_gap_pos_of_strictMono_finite hs_mono hs_fin
  have : Countable S := hs_range ▸ Set.countable_range s
  let eS : ℤ ≃ S := Equiv.ofBijective (fun n ↦ ⟨s n, hs_range ▸ ⟨n, rfl⟩⟩)
    ⟨fun _ _ h ↦ hs_mono.injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by obtain ⟨n, rfl⟩ := hs_range ▸ hy; exact ⟨n, rfl⟩⟩
  let Ip : ℝ := ∫ u : ℝ, ψ u
  let ψ₀ : ℝ → ℂ := fun u ↦ ((Ip⁻¹ * ψ u : ℝ) : ℂ)
  have hψ₀ : Integrable ψ₀ volume := Complex.ofRealCLM.integrable_comp (hψ.const_mul Ip⁻¹)
  have hψ₀_int : ∫ u : ℝ, ψ₀ u = 1 := by
    change ∫ u : ℝ, Complex.ofRealCLM (Ip⁻¹ * ψ u) = 1
    rw [Complex.ofRealCLM.integral_comp_comm (hψ.const_mul Ip⁻¹), integral_const_mul]
    simp [Ip, inv_mul_cancel₀ hint_pos.ne']
  obtain ⟨r₀, hr₀, hh_le⟩ := exists_bandKernelDil_norm_sub_conv_le_half hψ₀ hψ₀_int
  refine ⟨r₀ / 2, half_pos hr₀, fun f hf_supp x ↦ ?_⟩
  let h : ℝ → ℂ := fun u ↦
    bandKernelDil r₀ u - (ψ₀ ⋆[ContinuousLinearMap.mul ℂ ℂ] bandKernelDil r₀) u
  let g : ℕ → ℝ → ℂ := Nat.rec (fun u ↦ f u) (fun _ u ↦ h ⋆[ContinuousLinearMap.mul ℂ ℂ] u)
  have hprops := neumannIter_props hr₀ hψ₀ hh_le f hf_supp
  have hh_int : Integrable h volume :=
    (integrable_bandKernelDil hr₀).sub
      (hψ₀.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (integrable_bandKernelDil hr₀))
  obtain ⟨M, hM, hM_bd⟩ := schwartz_tsum_enorm_le_uniform hδ₀ hlo f
  have hg_enorm : ∀ k : ℕ, ∀ w : ℝ,
      (∑' p : S, ‖g k (w - p.1)‖ₑ) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k * M) :=
    neumannIter_tsum_enorm_bound (S := S) (h := h) (g := g) hh_int hh_le
      (fun k ↦ (hprops k).2.1) (fun _ _ ↦ rfl) (fun w ↦ by rw [← eS.tsum_eq]; exact hM_bd w)
  have hg_summ (k : ℕ) (w : ℝ) : Summable fun p : S ↦ g k (w - p.1) :=
    (tsum_eNorm_ne_top_iff_summable_norm.mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hg_enorm k w))).of_norm
  have hmp_sub (c : ℝ) : MeasurePreserving (fun y : ℝ ↦ c - y) volume volume := by
    have h1 := (measurePreserving_add_left volume c).comp (Measure.measurePreserving_neg volume)
    simpa [Function.comp_def, sub_eq_add_neg] using h1
  have hstep_sum (k : ℕ) :
      (∑' p : S, g k (x - p.1)) - (∑' p : S, g (k + 1) (x - p.1)) =
        ((Ip : ℂ)⁻¹) * ∫ y : ℝ, g k y := by
    rw [← (hg_summ k x).tsum_sub (hg_summ (k + 1) x)]
    have hrew : (fun p : S ↦ g k (x - p.1) - g (k + 1) (x - p.1)) =
        fun p : S ↦ ∫ y : ℝ, ψ₀ ((x - y) - p.1) * g k y := by
      ext p
      rw [← (hprops k).2.2.2.2 (x - p.1)]
      change (∫ t : ℝ, ψ₀ t * g k ((x - p.1) - t)) = ∫ y : ℝ, ψ₀ ((x - y) - p.1) * g k y
      rw [← integral_sub_left_eq_self (fun t ↦ ψ₀ t * g k ((x - p.1) - t)) volume (x - p.1)]
      congr 1; ext y; rw [sub_sub_cancel, sub_right_comm]
    rw [hrew]
    have hmeas_p (p : S) : AEStronglyMeasurable
        (fun y : ℝ ↦ ψ₀ ((x - y) - p.1) * g k y) volume := by
      have hm1 : AEStronglyMeasurable (fun y : ℝ ↦ ψ₀ ((x - p.1) - y)) volume :=
        hψ₀.aestronglyMeasurable.comp_measurePreserving (hmp_sub (x - p.1))
      exact (hm1.congr (ae_of_all _ fun y ↦ by rw [sub_right_comm])).mul
        (hprops k).2.1.aestronglyMeasurable
    have hfin : (∑' p : S, ∫⁻ y : ℝ, ‖ψ₀ ((x - y) - p.1) * g k y‖ₑ) ≠ ⊤ := by
      have hterm (p : S) : (∫⁻ y : ℝ, ‖ψ₀ ((x - y) - p.1) * g k y‖ₑ) =
          ∫⁻ t : ℝ, ‖ψ₀ t‖ₑ * ‖g k ((x - t) - p.1)‖ₑ := by
        rw [← lintegral_sub_left_eq_self
          (fun y : ℝ ↦ ‖ψ₀ ((x - y) - p.1) * g k y‖ₑ) (x - p.1)]
        refine lintegral_congr fun t ↦ ?_
        rw [eNorm_mul, show x - (x - p.1 - t) - p.1 = t by ring, sub_right_comm]
      have hmeas_t (p : S) : Measurable (fun t : ℝ ↦ ‖g k ((x - t) - p.1)‖ₑ) :=
        (((hprops k).2.1.comp
          ((continuous_const.sub continuous_id).sub continuous_const)).eNorm).measurable
      simp_rw [hterm]
      have hswap : (∑' p : S, ∫⁻ t : ℝ, ‖ψ₀ t‖ₑ * ‖g k ((x - t) - p.1)‖ₑ) =
          ∫⁻ t : ℝ, ∑' p : S, ‖ψ₀ t‖ₑ * ‖g k ((x - t) - p.1)‖ₑ :=
        (lintegral_tsum fun p ↦ hψ₀.aestronglyMeasurable.eNorm.mul (hmeas_t p).aemeasurable).symm
      rw [hswap]
      have hle : (∫⁻ t : ℝ, ∑' p : S, ‖ψ₀ t‖ₑ * ‖g k ((x - t) - p.1)‖ₑ) ≤
          (∫⁻ t : ℝ, ‖ψ₀ t‖ₑ) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k * M) := by
        calc (∫⁻ t : ℝ, ∑' p : S, ‖ψ₀ t‖ₑ * ‖g k ((x - t) - p.1)‖ₑ)
            = ∫⁻ t : ℝ, ‖ψ₀ t‖ₑ * (∑' p : S, ‖g k ((x - t) - p.1)‖ₑ) := by
                congr 1; ext t; rw [ENNReal.tsum_mul_left]
          _ ≤ ∫⁻ t : ℝ, ‖ψ₀ t‖ₑ * ENNReal.ofReal ((1 / 2 : ℝ) ^ k * M) :=
                lintegral_mono fun t ↦ mul_le_mul_right (hg_enorm k (x - t)) _
          _ = (∫⁻ t : ℝ, ‖ψ₀ t‖ₑ) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k * M) :=
                lintegral_mul_const'' _ hψ₀.aestronglyMeasurable.eNorm
      exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top hψ₀.hasFiniteIntegral.ne ENNReal.ofReal_ne_top) hle
    rw [← integral_tsum hmeas_p hfin]
    have hae : (fun y : ℝ ↦ ∑' p : S, ψ₀ ((x - y) - p.1) * g k y) =ᵐ[volume]
        fun y : ℝ ↦ ((Ip : ℂ)⁻¹) * g k y := by
      filter_upwards [(hmp_sub x).quasiMeasurePreserving.ae htile] with y hy
      rw [tsum_mul_right]; congr 1
      have hsum_c : (∑' p : S, ψ₀ ((x - y) - p.1)) =
          (((Ip⁻¹ : ℝ) * ∑' p : S, ψ ((x - y) - p.1) : ℝ) : ℂ) := by
        simp only [ψ₀]; rw [← Complex.ofReal_tsum, tsum_mul_left]
      rw [hsum_c, hy.2, mul_one, Complex.ofReal_inv]
    rw [integral_congr_ae hae, integral_const_mul]
  have hint_zero (k : ℕ) : ∫ y : ℝ, g (k + 1) y = 0 := by
    have h0 : 𝓕 (g (k + 1)) 0 = ∫ y : ℝ, g (k + 1) y := by simp [Real.fourier_eq']
    rw [← h0, (hprops (k + 1)).2.2.2.1 0]
    have hh0 : 𝓕 h 0 = 0 := by
      have hΦ := integrable_bandKernelDil hr₀
      rw [fourier_sub_eq hΦ (hψ₀.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hΦ) 0,
        Real.fourier_mul_convolution_eq hψ₀ hΦ 0]
      have hψ0 : 𝓕 ψ₀ 0 = 1 := by simpa [Real.fourier_eq'] using hψ₀_int
      rw [hψ0, one_mul, sub_self]
    rw [hh0, zero_pow (Nat.succ_ne_zero k), zero_mul]
  have hconst (k : ℕ) : (∑' p : S, g (k + 1) (x - p.1)) = ∑' p : S, g 1 (x - p.1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hs := hstep_sum (k + 1)
      rw [hint_zero k, mul_zero, sub_eq_zero] at hs
      rw [← hs, ih]
  have hg1_zero : (∑' p : S, g 1 (x - p.1)) = 0 := by
    have htend0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * M) atTop (𝓝 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)
      simpa using (hp.comp (tendsto_add_atTop_nat 1)).mul_const M
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend0
      (Eventually.of_forall fun k ↦ ?_))
    rw [← hconst k]
    have he : ENNReal.ofReal ‖∑' p : S, g (k + 1) (x - p.1)‖ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) * M) := by
      rw [ofReal_norm]
      exact eNorm_tsum_le_tsum_eNorm.trans (hg_enorm (k + 1) x)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
  refine ⟨hg_summ 0 x, ?_⟩
  have h0 := hstep_sum 0
  change (∑' p : S, f (x - p.1)) - (∑' p : S, g 1 (x - p.1)) =
    ((Ip : ℂ)⁻¹) * ∫ y : ℝ, f y at h0
  rw [hg1_zero, sub_zero] at h0
  exact h0

end BandLimitedTiling

/-! ### 3. Laplace-Jump Functions, Holomorphicity, and Growth Bounds -/

section LaplaceTiling

/-- Upper half-plane Laplace--Dirichlet transform associated with a sequence `s : ℤ → ℝ` and
density `D : ℂ`, normalized by the principal-part pole `D / (2 π i z)`. -/
def laplaceTilingPlus (s : ℤ → ℝ) (D : ℂ) (z : ℂ) : ℂ :=
  (∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s k * z)) + D / (2 * Real.pi * Complex.I * z)

lemma laplaceTilingPlus_def (s : ℤ → ℝ) (D : ℂ) (z : ℂ) :
    laplaceTilingPlus s D z =
      (∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s k * z)) +
        D / (2 * Real.pi * Complex.I * z) := rfl

/-- Lower half-plane Laplace--Dirichlet transform associated with a sequence `s : ℤ → ℝ` and
density `D : ℂ`, normalized by the principal-part pole `D / (2 π i z)`. -/
def laplaceTilingMinus (s : ℤ → ℝ) (D : ℂ) (z : ℂ) : ℂ :=
  -(∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s (-(k + 1 : ℤ)) * z)) +
    D / (2 * Real.pi * Complex.I * z)

lemma laplaceTilingMinus_def (s : ℤ → ℝ) (D : ℂ) (z : ℂ) :
    laplaceTilingMinus s D z =
      -(∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s (-(k + 1 : ℤ)) * z)) +
        D / (2 * Real.pi * Complex.I * z) := rfl

private lemma laplaceTilingMinus_eq_neg_plus (s : ℤ → ℝ) (D : ℂ) (z : ℂ) :
    laplaceTilingMinus s D z = -laplaceTilingPlus (reflectSeq s) D (-z) := by
  rw [laplaceTilingMinus_def, laplaceTilingPlus_def]
  have hterm (k : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * ↑(reflectSeq s k) * -z) =
        Complex.exp (2 * Real.pi * Complex.I * ↑(s (-(k + 1 : ℤ))) * z) := by
    congr 1; dsimp only [reflectSeq]
    rw [show -(k : ℤ) - 1 = -(k + 1 : ℤ) by omega]; push_cast; ring
  simp_rw [hterm, mul_neg, div_neg]; ring

private lemma norm_exp_two_pi_I_mul (t : ℝ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z)‖ = Real.exp (-2 * Real.pi * t * z.im) := by
  rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma summable_exp_laplacePlus {s : ℤ → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) {z : ℂ} (hz : 0 < z.im) :
    Summable fun k : ℕ ↦ ‖Complex.exp (2 * Real.pi * Complex.I * s k * z)‖ := by
  let r : ℝ := Real.exp (-2 * Real.pi * δ₀ * z.im)
  have hpos : 0 < 2 * Real.pi * δ₀ * z.im := by positivity
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left
    (Real.exp (-2 * Real.pi * s 0 * z.im))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_exp_two_pi_I_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hstep := step_lower_nat hlo 0 k; simp only [zero_add] at hstep
  have h2pz : 0 < 2 * Real.pi * z.im := by positivity
  nlinarith

/-- `laplaceTilingPlus s D` is holomorphic on the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_laplaceTilingPlus {s : ℤ → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) (D : ℂ) :
    DifferentiableOn ℂ (laplaceTilingPlus s D) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.im := hz₀
  let U : Set ℂ := {w : ℂ | z₀.im / 2 < w.im ∧ w.im < z₀.im + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hz₀U : z₀ ∈ U := ⟨by linarith, by linarith⟩
  let r : ℝ := Real.exp (-2 * Real.pi * δ₀ * (z₀.im / 2))
  have hpos : 0 < 2 * Real.pi * δ₀ * (z₀.im / 2) := by positivity
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let u : ℕ → ℝ := fun k ↦ Real.exp (2 * Real.pi * |s 0| * (z₀.im + 1)) * r ^ k
  have hu : Summable u := (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
  have hdiff_sum : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s k * w)) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k ↦ ((differentiable_id.const_mul _).cexp).differentiableOn) hU_open fun k w hw ↦ ?_
    rw [norm_exp_two_pi_I_mul]
    change Real.exp (-2 * Real.pi * s k * w.im) ≤
      Real.exp (2 * Real.pi * |s 0| * (z₀.im + 1)) * r ^ k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hstep := step_lower_nat hlo 0 k; simp only [zero_add] at hstep
    have hw_pos : 0 < w.im := lt_trans (half_pos hz₀_pos) hw.1
    have h1 : -s 0 * w.im ≤ |s 0| * (z₀.im + 1) := by
      have : -s 0 ≤ |s 0| := neg_le_abs (s 0)
      nlinarith [abs_nonneg (s 0), hw.2]
    have h2 : (k : ℝ) * δ₀ * (z₀.im / 2) ≤ (k : ℝ) * δ₀ * w.im :=
      mul_le_mul_of_nonneg_left hw.1.le (mul_nonneg (Nat.cast_nonneg k) hδ₀.le)
    have h3 : -s k * w.im ≤ -s 0 * w.im - (k : ℝ) * δ₀ * w.im := by nlinarith
    have h2p : 0 < 2 * Real.pi := by positivity
    nlinarith
  have hdiff_pole : DifferentiableAt ℂ (fun w : ℂ ↦ D / (2 * Real.pi * Complex.I * w)) z₀ := by
    refine differentiableAt_const D |>.div (differentiableAt_id.const_mul _) ?_
    have hz₀_ne : z₀ ≠ 0 := fun h ↦ by simp [h] at hz₀_pos
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) hz₀_ne
  exact ((hdiff_sum.differentiableAt (hU_open.mem_nhds hz₀U)).add hdiff_pole).differentiableWithinAt

/-- `laplaceTilingMinus s D` is holomorphic on the open lower half-plane `{z : ℂ | z.im < 0}`. -/
theorem differentiableOn_laplaceTilingMinus {s : ℤ → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) (D : ℂ) :
    DifferentiableOn ℂ (laplaceTilingMinus s D) {z : ℂ | z.im < 0} := by
  have hplus := differentiableOn_laplaceTilingPlus (s := reflectSeq s)
    hδ₀ (step_lower_reflect hlo) D
  have hfun : laplaceTilingMinus s D =
      fun z ↦ -laplaceTilingPlus (reflectSeq s) D (-z) :=
    funext (laplaceTilingMinus_eq_neg_plus s D)
  rw [hfun]
  exact (hplus.comp differentiable_neg.differentiableOn (fun z hz ↦ by simpa using hz)).neg

/-- Growth bound `O(1 + (Im z)⁻¹)` for `laplaceTilingPlus s D` on the strip `0 < Im z ≤ 1`. -/
theorem norm_laplaceTilingPlus_le {s : ℤ → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) (D : ℂ) :
    ∃ C > 0, ∀ z : ℂ, 0 < z.im → z.im ≤ 1 →
      ‖laplaceTilingPlus s D z‖ ≤ C * (1 + z.im⁻¹) := by
  let A : ℝ := Real.exp (2 * Real.pi * |s 0|)
  let C : ℝ := max A (A * (2 * Real.pi * δ₀)⁻¹ + ‖D‖ / (2 * Real.pi))
  refine ⟨C, lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _), fun z hz_pos hz_le ↦ ?_⟩
  rw [laplaceTilingPlus_def]
  have hsum_norm := summable_exp_laplacePlus hδ₀ hlo hz_pos
  let r : ℝ := Real.exp (-2 * Real.pi * δ₀ * z.im)
  have hpos : 0 < 2 * Real.pi * δ₀ * z.im := by positivity
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun k : ℕ ↦ A * r ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left A
  have hterm (k : ℕ) : ‖Complex.exp (2 * Real.pi * Complex.I * s k * z)‖ ≤ A * r ^ k := by
    rw [norm_exp_two_pi_I_mul]
    change Real.exp (-2 * Real.pi * s k * z.im) ≤ Real.exp (2 * Real.pi * |s 0|) * r ^ k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hstep := step_lower_nat hlo 0 k; simp only [zero_add] at hstep
    have h1 : -s 0 * z.im ≤ |s 0| := by nlinarith [neg_le_abs (s 0), abs_nonneg (s 0)]
    have h2 : -s k * z.im ≤ -s 0 * z.im - (k : ℝ) * δ₀ * z.im := by nlinarith
    have h2p : 0 < 2 * Real.pi := by positivity
    nlinarith
  have h1 : ‖∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s k * z)‖ ≤
      A * (1 + (2 * Real.pi * δ₀)⁻¹ * z.im⁻¹) := by
    calc ‖∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s k * z)‖
        ≤ ∑' k : ℕ, ‖Complex.exp (2 * Real.pi * Complex.I * s k * z)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, A * r ^ k := Summable.tsum_le_tsum hterm hsum_norm hgeom
      _ = A * (1 - r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt]
      _ ≤ A * (1 + (2 * Real.pi * δ₀ * z.im)⁻¹) := by
          gcongr
          simpa [r, neg_mul] using inv_one_sub_exp_neg_le hpos
      _ = A * (1 + (2 * Real.pi * δ₀)⁻¹ * z.im⁻¹) := by rw [mul_inv]
  have h2 : ‖D / (2 * Real.pi * Complex.I * z)‖ ≤ (‖D‖ / (2 * Real.pi)) * z.im⁻¹ := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hzim : z.im ≤ ‖z‖ := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
    calc ‖D‖ / (2 * Real.pi * ‖z‖)
        ≤ ‖D‖ / (2 * Real.pi * z.im) :=
          div_le_div_of_nonneg_left (norm_nonneg D) (by positivity)
            (mul_le_mul_of_nonneg_left hzim (by positivity))
      _ = (‖D‖ / (2 * Real.pi)) * z.im⁻¹ := by rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hC1 : A ≤ C := le_max_left _ _
  have hC2 : A * (2 * Real.pi * δ₀)⁻¹ + ‖D‖ / (2 * Real.pi) ≤ C := le_max_right _ _
  calc ‖(∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s k * z)) +
          D / (2 * Real.pi * Complex.I * z)‖
      ≤ ‖∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s k * z)‖ +
          ‖D / (2 * Real.pi * Complex.I * z)‖ := norm_add_le _ _
    _ ≤ A * (1 + (2 * Real.pi * δ₀)⁻¹ * z.im⁻¹) + (‖D‖ / (2 * Real.pi)) * z.im⁻¹ :=
        add_le_add h1 h2
    _ = A + (A * (2 * Real.pi * δ₀)⁻¹ + ‖D‖ / (2 * Real.pi)) * z.im⁻¹ := by ring
    _ ≤ C + C * z.im⁻¹ := by gcongr
    _ = C * (1 + z.im⁻¹) := by ring

/-- Growth bound `O(1 + (-Im z)⁻¹)` for `laplaceTilingMinus s D` on the strip `-1 ≤ Im z < 0`. -/
theorem norm_laplaceTilingMinus_le {s : ℤ → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) (D : ℂ) :
    ∃ C > 0, ∀ z : ℂ, -1 ≤ z.im → z.im < 0 →
      ‖laplaceTilingMinus s D z‖ ≤ C * (1 + (-z.im)⁻¹) := by
  obtain ⟨C, hC, hbd⟩ := norm_laplaceTilingPlus_le (s := reflectSeq s)
    hδ₀ (step_lower_reflect hlo) D
  refine ⟨C, hC, fun z hz_ge hz_neg ↦ ?_⟩
  rw [laplaceTilingMinus_eq_neg_plus, norm_neg]
  simpa using hbd (-z) (by simpa using hz_neg) (by simp; linarith)

end LaplaceTiling

/-! ### 4. Boundary Jump Convergence -/

section LaplaceJump

private lemma pole_jump_eq (D : ℂ) (ξ : ℝ) {y : ℝ} (hy : 0 < y) :
    D / (2 * Real.pi * Complex.I * (ξ + y * Complex.I)) -
      D / (2 * Real.pi * Complex.I * (ξ - y * Complex.I)) =
    -(D / Real.pi) * ((y / (ξ ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  have hden1 : (ξ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hden2 : (ξ : ℂ) - (y : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hsq : ((ξ : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (ξ ^ 2 + y ^ 2 : ℝ) ≠ 0)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) + (y : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hden1
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) - (y : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hden2
  rw [div_sub_div _ _ h1 h2, neg_mul, div_mul_div_comm, ← neg_div,
    div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero hpi hsq)]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc (D * (2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) - (y : ℂ) * Complex.I)) -
          2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) + (y : ℂ) * Complex.I) * D) *
        ((Real.pi : ℂ) * ((ξ : ℂ) ^ 2 + (y : ℂ) ^ 2))
      = -4 * D * (Real.pi : ℂ) ^ 2 * (y : ℂ) * Complex.I ^ 2 * ((ξ : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
          ring
    _ = 4 * D * (Real.pi : ℂ) ^ 2 * (y : ℂ) * ((ξ : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
          rw [hI]; ring
    _ = -(D * (y : ℂ)) * (4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 *
          ((ξ : ℂ) ^ 2 - (y : ℂ) ^ 2 * Complex.I ^ 2)) := by
          rw [hI]; ring
    _ = -(D * (y : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) + (y : ℂ) * Complex.I) *
          (2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) - (y : ℂ) * Complex.I))) := by
          ring

private lemma tendsto_poisson_integral {η : ℝ → ℂ} (hη_cont : Continuous η)
    (hη_supp : HasCompactSupport η) :
    Tendsto (fun y : ℝ ↦ ∫ ξ : ℝ, η ξ * ((y / (ξ ^ 2 + y ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (η 0 * (Real.pi : ℂ))) := by
  obtain ⟨M, hM⟩ := hη_supp.exists_bound_of_continuous hη_cont
  have hsubst (y : ℝ) (hy : 0 < y) :
      (∫ ξ : ℝ, η ξ * ((y / (ξ ^ 2 + y ^ 2) : ℝ) : ℂ)) =
        ∫ t : ℝ, η (y * t) * (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) := by
    have hcomp := Measure.integral_comp_mul_left
      (g := fun ξ : ℝ ↦ η ξ * ((y / (ξ ^ 2 + y ^ 2) : ℝ) : ℂ)) y
    rw [abs_inv, abs_of_pos hy, real_smul] at hcomp
    have hrew : (∫ t : ℝ, η (y * t) * ((y / ((y * t) ^ 2 + y ^ 2) : ℝ) : ℂ)) =
        ((y⁻¹ : ℝ) : ℂ) * ∫ t : ℝ, η (y * t) * (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      have hrat : y / ((y * t) ^ 2 + y ^ 2) = y⁻¹ * (1 + t ^ 2)⁻¹ := by
        have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
        field_simp [hy.ne', hpos.ne']; ring
      rw [hrat, Complex.ofReal_mul]; ring
    rw [hrew] at hcomp
    have hy_inv_ne : ((y⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hy.ne')
    exact (mul_left_cancel₀ hy_inv_ne hcomp).symm
  have hlim : Tendsto (fun y : ℝ ↦ ∫ t : ℝ, η (y * t) * (((1 + t ^ 2)⁻¹ : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, η 0 * (((1 + t ^ 2)⁻¹ : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun t : ℝ ↦ M * (1 + t ^ 2)⁻¹) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun y ↦ ?_
      have h1 : Continuous fun t : ℝ ↦ 1 + t ^ 2 :=
        continuous_const.add (continuous_id.pow 2)
      have hinv : Continuous fun t : ℝ ↦ (1 + t ^ 2)⁻¹ :=
        h1.inv₀ fun t ↦ by positivity
      exact ((hη_cont.comp (continuous_const.mul continuous_id)).mul
        (Complex.continuous_ofReal.comp hinv)).aestronglyMeasurable
    · refine Eventually.of_forall fun y ↦ ae_of_all _ fun t ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
    · exact integrable_inv_one_add_sq.const_mul M
    · refine ae_of_all _ fun t ↦ ?_
      have h0 : Tendsto (fun y : ℝ ↦ y * t) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun y : ℝ ↦ y * t := continuous_id.mul continuous_const
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      exact (hη_cont.continuousAt.tendsto.comp h0).mul tendsto_const_nhds
  have hval : (∫ t : ℝ, η 0 * (((1 + t ^ 2)⁻¹ : ℝ) : ℂ)) = η 0 * (Real.pi : ℂ) := by
    rw [integral_const_mul]; congr 1
    change ∫ t : ℝ, Complex.ofRealCLM ((1 + t ^ 2)⁻¹) = (Real.pi : ℂ)
    rw [Complex.ofRealCLM.integral_comp_comm integrable_inv_one_add_sq,
      integral_univ_inv_one_add_sq]
    rfl
  rw [hval] at hlim
  exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hsubst y hy).symm)

private lemma integral_laplacePlus_series {s : ℤ → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n)
    (ηS : 𝓢(ℝ, ℂ)) {y : ℝ} (hy : 0 < y) :
    (∫ ξ : ℝ, ηS ξ *
        (∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s k * (ξ + y * Complex.I)))) =
      ∑' k : ℕ, (Real.exp (-2 * Real.pi * s k * y) : ℂ) * (𝓕⁻ ηS) (s k) := by
  have hfin : (∑' k : ℕ, ∫⁻ ξ : ℝ,
      ‖ηS ξ * Complex.exp (2 * Real.pi * Complex.I * s k * (ξ + y * Complex.I))‖ₑ) ≠ ⊤ := by
    have hterm (k : ℕ) : (∫⁻ ξ : ℝ,
        ‖ηS ξ * Complex.exp (2 * Real.pi * Complex.I * s k * (ξ + y * Complex.I))‖ₑ) =
        (∫⁻ ξ : ℝ, ‖ηS ξ‖ₑ) * ENNReal.ofReal (Real.exp (-2 * Real.pi * s k * y)) := by
      rw [← lintegral_mul_const'' _ ηS.integrable.aestronglyMeasurable.eNorm]
      refine lintegral_congr fun ξ ↦ ?_
      rw [eNorm_mul, ← ofReal_norm (Complex.exp _), norm_exp_two_pi_I_mul]; simp
    simp_rw [hterm, ENNReal.tsum_mul_left]
    have hsum_real : Summable fun k : ℕ ↦ Real.exp (-2 * Real.pi * s k * y) := by
      simpa [norm_exp_two_pi_I_mul] using
        summable_exp_laplacePlus hδ₀ hlo (z := (y : ℂ) * Complex.I) (by simpa using hy)
    have hsum_ne : (∑' k : ℕ, ENNReal.ofReal (Real.exp (-2 * Real.pi * s k * y))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hsum_real]
      exact ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top ηS.integrable.hasFiniteIntegral.ne hsum_ne
  have hmeas (k : ℕ) : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ηS ξ * Complex.exp (2 * Real.pi * Complex.I * s k * (ξ + y * Complex.I)))
      volume :=
    (ηS.continuous.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.add continuous_const)))).aestronglyMeasurable
  have hstep1 : (∫ ξ : ℝ, ηS ξ *
        (∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s k * (ξ + y * Complex.I)))) =
      ∑' k : ℕ, ∫ ξ : ℝ,
        ηS ξ * Complex.exp (2 * Real.pi * Complex.I * s k * (ξ + y * Complex.I)) := by
    rw [show (fun ξ : ℝ ↦ ηS ξ *
          (∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s k * (ξ + y * Complex.I)))) =
        fun ξ : ℝ ↦ ∑' k : ℕ,
          ηS ξ * Complex.exp (2 * Real.pi * Complex.I * s k * (ξ + y * Complex.I)) by
        ext ξ; rw [tsum_mul_left]]
    exact integral_tsum hmeas hfin
  rw [hstep1]
  refine tsum_congr fun k ↦ ?_
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [Complex.ofReal_exp, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  have harg : (2 * Real.pi * Complex.I * (s k : ℂ) * ((ξ : ℂ) + (y : ℂ) * Complex.I)) =
      ((-2 * Real.pi * s k * y : ℝ) : ℂ) + ↑(2 * Real.pi * inner ℝ ξ (s k)) * Complex.I := by
    simp only [Real.inner_apply]; push_cast
    linear_combination 2 * (Real.pi : ℂ) * (s k : ℂ) * (y : ℂ) * Complex.I_sq
  rw [harg]; ring

private lemma integral_laplaceMinus_series {s : ℤ → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n)
    (ηS : 𝓢(ℝ, ℂ)) {y : ℝ} (hy : 0 < y) :
    (∫ ξ : ℝ, ηS ξ * (∑' k : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * s (-(k + 1 : ℤ)) * (ξ - y * Complex.I)))) =
      ∑' k : ℕ, (Real.exp (2 * Real.pi * s (-(k + 1 : ℤ)) * y) : ℂ) *
        (𝓕⁻ ηS) (s (-(k + 1 : ℤ))) := by
  let ηNeg : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv ηS
  have hplus := integral_laplacePlus_series (s := reflectSeq s) hδ₀ (step_lower_reflect hlo) ηNeg hy
  have hlhs : (∫ ξ : ℝ, ηNeg ξ *
        (∑' k : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * (reflectSeq s k) * (ξ + y * Complex.I)))) =
      ∫ ξ : ℝ, ηS ξ * (∑' k : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * s (-(k + 1 : ℤ)) * (ξ - y * Complex.I))) := by
    rw [← integral_neg_eq_self (f := fun ξ : ℝ ↦ ηS ξ * (∑' k : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * s (-(k + 1 : ℤ)) * (ξ - y * Complex.I)))) volume]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hηNeg_apply : ηNeg ξ = ηS (-ξ) := by
      simp [ηNeg, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    dsimp only; rw [hηNeg_apply]
    congr 1; refine tsum_congr fun k ↦ ?_; congr 1
    dsimp only [reflectSeq]
    rw [show -(k : ℤ) - 1 = -(k + 1 : ℤ) by omega]; push_cast; ring
  rw [hlhs] at hplus
  refine hplus.trans (tsum_congr fun k ↦ ?_)
  dsimp only [reflectSeq]
  have hi : -(k : ℤ) - 1 = -(k + 1 : ℤ) := by omega
  have hfour : (𝓕⁻ ηNeg) (-s (-(k + 1 : ℤ))) = (𝓕⁻ ηS) (s (-(k + 1 : ℤ))) := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
      Real.fourierInv_eq', ← integral_neg_eq_self _ volume]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hηNeg_apply : ηNeg (-ξ) = ηS ξ := by
      simp [ηNeg, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    dsimp only; rw [hηNeg_apply]; simp
  rw [hi, hfour]; ring_nf

private lemma integrable_laplace_jump_terms {s : ℤ → ℝ} {δ₀ : ℝ} (D : ℂ)
    (hδ₀ : 0 < δ₀) (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n)
    (ηS : 𝓢(ℝ, ℂ)) {y : ℝ} (hy : 0 < y) :
    Integrable (fun ξ : ℝ ↦ ηS ξ *
        (∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s k * (ξ + y * Complex.I)))) volume ∧
      Integrable (fun ξ : ℝ ↦ ηS ξ *
        (∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s (-(k + 1 : ℤ)) * (ξ - y * Complex.I))))
        volume ∧
      Integrable (fun ξ : ℝ ↦
        -(D / Real.pi) * (ηS ξ * ((y / (ξ ^ 2 + y ^ 2) : ℝ) : ℂ))) volume := by
  have hsum_plus : Summable fun k : ℕ ↦ Real.exp (-2 * Real.pi * s k * y) := by
    simpa [norm_exp_two_pi_I_mul] using
      summable_exp_laplacePlus hδ₀ hlo (z := (y : ℂ) * Complex.I) (by simpa using hy)
  have hsum_minus : Summable fun k : ℕ ↦ Real.exp (2 * Real.pi * s (-(k + 1 : ℤ)) * y) := by
    have h := summable_exp_laplacePlus (s := reflectSeq s) hδ₀ (step_lower_reflect hlo)
      (z := (y : ℂ) * Complex.I) (by simpa using hy)
    refine h.congr fun k ↦ ?_
    rw [norm_exp_two_pi_I_mul]; dsimp only [reflectSeq]
    simp [show -(k : ℤ) - 1 = -(k + 1 : ℤ) by omega]
  refine ⟨?_, ?_, ?_⟩
  · refine (ηS.integrable.norm.mul_const (∑' k : ℕ, Real.exp (-2 * Real.pi * s k * y))).mono' ?_
      (ae_of_all _ fun ξ ↦ ?_)
    · have hc : Continuous fun ξ : ℝ ↦
          ∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s k * (ξ + y * Complex.I)) :=
        continuous_tsum (fun k ↦ Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))) hsum_plus
          fun k ξ ↦ by rw [norm_exp_two_pi_I_mul]; simp
      exact (ηS.continuous.mul hc).aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (norm_tsum_le_tsum_norm (by simpa [norm_exp_two_pi_I_mul] using hsum_plus)).trans_eq
        (tsum_congr fun k ↦ by rw [norm_exp_two_pi_I_mul]; simp)
  · refine (ηS.integrable.norm.mul_const
        (∑' k : ℕ, Real.exp (2 * Real.pi * s (-(k + 1 : ℤ)) * y))).mono' ?_
      (ae_of_all _ fun ξ ↦ ?_)
    · have hc : Continuous fun ξ : ℝ ↦ ∑' k : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * s (-(k + 1 : ℤ)) * (ξ - y * Complex.I)) :=
        continuous_tsum (fun k ↦ Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const))) hsum_minus
          fun k ξ ↦ by rw [norm_exp_two_pi_I_mul]; simp
      exact (ηS.continuous.mul hc).aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (norm_tsum_le_tsum_norm
        (hsum_minus.congr fun k ↦ by rw [norm_exp_two_pi_I_mul]; simp)).trans_eq
        (tsum_congr fun k ↦ by rw [norm_exp_two_pi_I_mul]; simp)
  · refine ((ηS.integrable.norm.mul_const y⁻¹).const_mul ‖-(D / (Real.pi : ℂ))‖).mono' ?_
      (ae_of_all _ fun ξ ↦ ?_)
    · have hden : Continuous fun ξ : ℝ ↦ ξ ^ 2 + y ^ 2 :=
        (continuous_id.pow 2).add continuous_const
      have hdiv : Continuous fun ξ : ℝ ↦ y / (ξ ^ 2 + y ^ 2) :=
        continuous_const.div hden fun ξ ↦ by positivity
      exact (continuous_const.mul (ηS.continuous.mul
        (Complex.continuous_ofReal.comp hdiv))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _)
      have : y / (ξ ^ 2 + y ^ 2) ≤ y / y ^ 2 :=
        div_le_div_of_nonneg_left hy.le (by positivity) (by nlinarith)
      exact this.trans_eq (by field_simp [hy.ne'])

private lemma tendsto_exp_weighted_tsum {s : ℤ → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n)
    {c : ℕ → ℂ} (hc : Summable fun k : ℕ ↦ ‖c k‖) :
    Tendsto (fun y : ℝ ↦ ∑' k : ℕ, (Real.exp (-2 * Real.pi * s k * y) : ℂ) * c k)
      (𝓝[>] 0) (𝓝 (∑' k : ℕ, c k)) := by
  have hmem_Iio : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  refine tendsto_tsum_of_dominated_convergence
    (hc.mul_left (Real.exp (2 * Real.pi * |s 0|))) (fun k ↦ ?_) ?_
  · have hcont : Continuous fun y : ℝ ↦
        (Real.exp (-2 * Real.pi * s k * y) : ℂ) * c k :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul continuous_const
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, hmem_Iio] with y hy_pos hy_lt k
    have hy0 : 0 < y := hy_pos
    have hy1 : y < 1 := hy_lt
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hstep := step_lower_nat hlo 0 k; simp only [zero_add] at hstep
    have h1 : -s 0 * y ≤ |s 0| := by nlinarith [neg_le_abs (s 0), abs_nonneg (s 0)]
    have h2 : -s k * y ≤ -s 0 * y := by nlinarith [mul_nonneg (Nat.cast_nonneg k) hδ₀.le]
    have h2p : 0 < 2 * Real.pi := by positivity
    nlinarith

/-- **Boundary jump vanishing for band-limited tilings.**
If `s : ℤ → ℝ` has uniform lower gap `δ₀ > 0` and satisfies the band-limited tiling identity
`∑' n : ℤ, f (x - s n) = D * ∫ u, f u` for all `f ∈ 𝓢(ℝ, ℂ)` with
`tsupport (𝓕 (f : ℝ → ℂ)) ⊆ (-a, a)`, then for every smooth compactly supported test function
`η : ℝ → ℂ` (`ContDiff ℝ ∞ η`) with `tsupport η ⊆ (-a, a)`, the boundary jump integral
`∫ ξ, η ξ * (laplaceTilingPlus s D (ξ + i y) - laplaceTilingMinus s D (ξ - i y))`
tends to `0` as `y → 0⁺`. -/
theorem tendsto_integral_laplaceTiling_jump {s : ℤ → ℝ} {δ₀ a : ℝ} (D : ℂ)
    (hδ₀ : 0 < δ₀) (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n)
    (htile : ∀ f : 𝓢(ℝ, ℂ), tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Set.Ioo (-a) a → ∀ x : ℝ,
      (∑' n : ℤ, f (x - s n)) = D * ∫ u : ℝ, f u)
    {η : ℝ → ℂ} (hη_smooth : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Set.Ioo (-a) a) :
    Tendsto (fun y : ℝ ↦ ∫ ξ : ℝ, η ξ *
        (laplaceTilingPlus s D (ξ + y * Complex.I) -
          laplaceTilingMinus s D (ξ - y * Complex.I)))
      (𝓝[>] 0) (𝓝 0) := by
  let ηS : 𝓢(ℝ, ℂ) := hη_supp.toSchwartzMap hη_smooth
  have hηS_coe : (ηS : ℝ → ℂ) = η := rfl
  let f : 𝓢(ℝ, ℂ) := 𝓕 ηS
  have hf_fourier (ξ : ℝ) : 𝓕 (f : ℝ → ℂ) ξ = η (-ξ) := by
    rw [← SchwartzMap.fourier_coe]
    have hinv : (𝓕⁻ (𝓕 ηS)) (-ξ) = ηS (-ξ) := by rw [FourierTransform.fourierInv_fourier_eq]
    rw [SchwartzMap.fourierInv_apply_eq] at hinv
    simpa [f, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, hηS_coe] using hinv
  have hf_tsupp : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Set.Ioo (-a) a := by
    have hsupp : Function.support (𝓕 (f : ℝ → ℂ)) = (Homeomorph.neg ℝ) ⁻¹' Function.support η := by
      ext ξ; simp [Function.mem_support, hf_fourier]
    intro ξ hξ
    rw [tsupport, hsupp, ← (Homeomorph.neg ℝ).preimage_closure] at hξ
    have hmem : -ξ ∈ Set.Ioo (-a) a := hη_sub hξ
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hf_int : ∫ u : ℝ, f u = η 0 := by
    have h0 : 𝓕 (f : ℝ → ℂ) 0 = ∫ u : ℝ, f u := by simp [Real.fourier_eq']
    rw [← h0, hf_fourier 0, neg_zero]
  have hf_eval (n : ℤ) : f (0 - s n) = (𝓕⁻ ηS) (s n) := by
    rw [zero_sub, SchwartzMap.fourierInv_apply_eq]
    simp [f, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  have hsum_int : Summable fun n : ℤ ↦ ‖(𝓕⁻ ηS) (s n)‖ := by
    obtain ⟨M, -, hM⟩ := schwartz_tsum_enorm_le_uniform hδ₀ hlo f
    have hs := tsum_eNorm_ne_top_iff_summable_norm.mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM 0))
    exact hs.congr fun n ↦ by rw [hf_eval n]
  have hsum_split : (∑' k : ℕ, (𝓕⁻ ηS) (s k)) + (∑' k : ℕ, (𝓕⁻ ηS) (s (-(k + 1 : ℤ)))) =
      D * η 0 := by
    let e : ℕ ⊕ ℕ ≃ ℤ :=
      { toFun := Sum.elim (fun k : ℕ ↦ (k : ℤ)) (fun k : ℕ ↦ -(k + 1 : ℤ))
        invFun := fun n ↦ if 0 ≤ n then Sum.inl n.toNat else Sum.inr ((-n - 1).toNat)
        left_inv := by
          rintro (k | k)
          · simp
          · simp; omega
        right_inv := by intro n; dsimp only; split_ifs with h <;> (simp; omega) }
    have hsumZ : Summable fun n : ℤ ↦ (𝓕⁻ ηS) (s n) := hsum_int.of_norm
    have hsumL : Summable fun k : ℕ ↦ (𝓕⁻ ηS) (s k) :=
      hsumZ.comp_injective fun _ _ h ↦ by exact_mod_cast h
    have hsumR : Summable fun k : ℕ ↦ (𝓕⁻ ηS) (s (-(k + 1 : ℤ))) :=
      hsumZ.comp_injective fun _ _ h ↦ by omega
    have h1 : (∑' n : ℤ, (𝓕⁻ ηS) (s n)) =
        (∑' k : ℕ, (𝓕⁻ ηS) (s k)) + (∑' k : ℕ, (𝓕⁻ ηS) (s (-(k + 1 : ℤ)))) := by
      rw [← e.tsum_eq, hsumL.tsum_sum hsumR]; rfl
    rw [← h1, tsum_congr fun n ↦ (hf_eval n).symm, htile f hf_tsupp 0, hf_int]
  have hlim_plus := tendsto_exp_weighted_tsum hδ₀ hlo
    (c := fun k ↦ (𝓕⁻ ηS) (s k))
    (hsum_int.comp_injective fun _ _ h ↦ by exact_mod_cast h)
  have hlim_minus : Tendsto (fun y : ℝ ↦
      ∑' k : ℕ, (Real.exp (2 * Real.pi * s (-(k + 1 : ℤ)) * y) : ℂ) * (𝓕⁻ ηS) (s (-(k + 1 : ℤ))))
      (𝓝[>] 0) (𝓝 (∑' k : ℕ, (𝓕⁻ ηS) (s (-(k + 1 : ℤ))))) := by
    have h := tendsto_exp_weighted_tsum (s := reflectSeq s) hδ₀ (step_lower_reflect hlo)
      (c := fun k ↦ (𝓕⁻ ηS) (s (-(k + 1 : ℤ))))
      (hsum_int.comp_injective fun _ _ h ↦ by omega)
    refine h.congr fun y ↦ tsum_congr fun k ↦ ?_
    dsimp only [reflectSeq]
    rw [show -(k : ℤ) - 1 = -(k + 1 : ℤ) by omega]; ring_nf
  have hlim_pole : Tendsto (fun y : ℝ ↦
      -(D / Real.pi) * ∫ ξ : ℝ, η ξ * ((y / (ξ ^ 2 + y ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-(D * η 0))) := by
    have hp := (tendsto_poisson_integral hη_smooth.continuous hη_supp).const_mul (-(D / Real.pi))
    have hval : -(D / (Real.pi : ℂ)) * (η 0 * (Real.pi : ℂ)) = -(D * η 0) := by
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rwa [hval] at hp
  have hlim_total : Tendsto (fun y : ℝ ↦
      (∑' k : ℕ, (Real.exp (-2 * Real.pi * s k * y) : ℂ) * (𝓕⁻ ηS) (s k)) +
        (∑' k : ℕ, (Real.exp (2 * Real.pi * s (-(k + 1 : ℤ)) * y) : ℂ) *
          (𝓕⁻ ηS) (s (-(k + 1 : ℤ)))) +
        (-(D / Real.pi) * ∫ ξ : ℝ, η ξ * ((y / (ξ ^ 2 + y ^ 2) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hadd := (hlim_plus.add hlim_minus).add hlim_pole
    rwa [hsum_split, add_neg_cancel] at hadd
  refine hlim_total.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨hi1, hi2, hi3⟩ := integrable_laplace_jump_terms D hδ₀ hlo ηS hy
  let F₁ : ℝ → ℂ := fun ξ ↦ ηS ξ *
    (∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s k * (ξ + y * Complex.I)))
  let F₂ : ℝ → ℂ := fun ξ ↦ ηS ξ *
    (∑' k : ℕ, Complex.exp (2 * Real.pi * Complex.I * s (-(k + 1 : ℤ)) * (ξ - y * Complex.I)))
  let F₃ : ℝ → ℂ := fun ξ ↦ -(D / Real.pi) * (ηS ξ * ((y / (ξ ^ 2 + y ^ 2) : ℝ) : ℂ))
  have hi1' : Integrable F₁ volume := hi1
  have hi2' : Integrable F₂ volume := hi2
  have hi3' : Integrable F₃ volume := hi3
  have hrew : (∫ ξ : ℝ, η ξ *
      (laplaceTilingPlus s D (ξ + y * Complex.I) - laplaceTilingMinus s D (ξ - y * Complex.I))) =
      ∫ ξ : ℝ, ((F₁ ξ + F₂ ξ) + F₃ ξ) := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [F₁, F₂, F₃]
    rw [laplaceTilingPlus_def, laplaceTilingMinus_def, hηS_coe]
    have hp := pole_jump_eq D ξ hy
    linear_combination η ξ * hp
  have hsplit1 : (∫ ξ : ℝ, ((F₁ ξ + F₂ ξ) + F₃ ξ)) =
      (∫ ξ : ℝ, (F₁ ξ + F₂ ξ)) + ∫ ξ : ℝ, F₃ ξ := integral_add (hi1'.add hi2') hi3'
  have hsplit2 : (∫ ξ : ℝ, (F₁ ξ + F₂ ξ)) = (∫ ξ : ℝ, F₁ ξ) + ∫ ξ : ℝ, F₂ ξ :=
    integral_add hi1' hi2'
  have hpole_eq : (∫ ξ : ℝ, F₃ ξ) =
      -(D / Real.pi) * ∫ ξ : ℝ, η ξ * ((y / (ξ ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    dsimp only [F₃]; rw [integral_const_mul, hηS_coe]
  rw [hrew, hsplit1, hsplit2, hpole_eq,
    integral_laplacePlus_series hδ₀ hlo ηS hy, integral_laplaceMinus_series hδ₀ hlo ηS hy]

end LaplaceJump

/-! ### 5. Half-Line Uniqueness along the Imaginary Axis -/

section HalfLineUniqueness

private lemma nat_seq_eq_of_tsum_exp_eq {a₁ a₂ : ℕ → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hlo₁ : ∀ k : ℕ, δ₀ ≤ a₁ (k + 1) - a₁ k)
    (hlo₂ : ∀ k : ℕ, δ₀ ≤ a₂ (k + 1) - a₂ k)
    (heq : ∀ y : ℝ, 0 < y →
      (∑' k : ℕ, Real.exp (-2 * Real.pi * a₁ k * y)) =
        ∑' k : ℕ, Real.exp (-2 * Real.pi * a₂ k * y)) :
    ∀ k : ℕ, a₁ k = a₂ k := by
  have hstep (a : ℕ → ℝ) (hlo : ∀ k : ℕ, δ₀ ≤ a (k + 1) - a k) (k m : ℕ) :
      a k + (m : ℝ) * δ₀ ≤ a (k + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hg := hlo (k + m)
      rw [show k + (m + 1) = k + m + 1 by omega]; push_cast; linarith
  have hsumm (a : ℕ → ℝ) (hlo : ∀ k : ℕ, δ₀ ≤ a (k + 1) - a k) {y : ℝ} (hy : 0 < y) :
      Summable fun k : ℕ ↦ Real.exp (-2 * Real.pi * a k * y) := by
    let r : ℝ := Real.exp (-2 * Real.pi * δ₀ * y)
    have hpos : 0 < 2 * Real.pi * δ₀ * y := by positivity
    have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
      (Real.exp (-2 * Real.pi * a 0 * y))).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := hstep a hlo 0 k; simp only [zero_add] at this
    have h2py : 0 < 2 * Real.pi * y := by positivity
    nlinarith
  have hnot_lt (b₁ b₂ : ℕ → ℝ) (h₁ : ∀ k, δ₀ ≤ b₁ (k + 1) - b₁ k)
      (h₂ : ∀ k, δ₀ ≤ b₂ (k + 1) - b₂ k)
      (htail : ∀ y : ℝ, 0 < y →
        (∑' m : ℕ, Real.exp (-2 * Real.pi * b₁ m * y)) =
          ∑' m : ℕ, Real.exp (-2 * Real.pi * b₂ m * y)) : ¬ b₁ 0 < b₂ 0 := by
    intro hlt
    set Δ : ℝ := b₂ 0 - b₁ 0
    have hΔ : 0 < Δ := sub_pos.mpr hlt
    have hbound (y : ℝ) (hy : 0 < y) :
        (1 : ℝ) ≤ Real.exp (-2 * Real.pi * Δ * y) / (1 - Real.exp (-2 * Real.pi * δ₀ * y)) := by
      have hs1 := hsumm b₁ h₁ hy
      have hs2 := hsumm b₂ h₂ hy
      have h1_le : (1 : ℝ) ≤ Real.exp (2 * Real.pi * b₁ 0 * y) *
          ∑' m : ℕ, Real.exp (-2 * Real.pi * b₁ m * y) := by
        have h0 := hs1.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le
        calc (1 : ℝ) = Real.exp (2 * Real.pi * b₁ 0 * y) * Real.exp (-2 * Real.pi * b₁ 0 * y) := by
              rw [← Real.exp_add]; simp
          _ ≤ Real.exp (2 * Real.pi * b₁ 0 * y) * ∑' m : ℕ, Real.exp (-2 * Real.pi * b₁ m * y) :=
              mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
      rw [htail y hy, ← tsum_mul_left] at h1_le
      let r : ℝ := Real.exp (-2 * Real.pi * δ₀ * y)
      have hpos : 0 < 2 * Real.pi * δ₀ * y := by positivity
      have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hgeom : Summable fun m : ℕ ↦ Real.exp (-2 * Real.pi * Δ * y) * r ^ m :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _
      have hterm (m : ℕ) :
          Real.exp (2 * Real.pi * b₁ 0 * y) * Real.exp (-2 * Real.pi * b₂ m * y) ≤
            Real.exp (-2 * Real.pi * Δ * y) * r ^ m := by
        rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := hstep b₂ h₂ 0 m; simp only [zero_add] at this
        have h2py : 0 < 2 * Real.pi * y := by positivity
        nlinarith
      calc (1 : ℝ) ≤ ∑' m : ℕ, Real.exp (2 * Real.pi * b₁ 0 * y) *
              Real.exp (-2 * Real.pi * b₂ m * y) := h1_le
        _ ≤ ∑' m : ℕ, Real.exp (-2 * Real.pi * Δ * y) * r ^ m :=
            Summable.tsum_le_tsum hterm (hs2.mul_left _) hgeom
        _ = Real.exp (-2 * Real.pi * Δ * y) / (1 - r) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr, div_eq_mul_inv]
    have hc1 : -2 * Real.pi * Δ < 0 := by
      have hp : 0 < 2 * Real.pi * Δ := by positivity
      linarith
    have hc2 : -2 * Real.pi * δ₀ < 0 := by
      have hp : 0 < 2 * Real.pi * δ₀ := by positivity
      linarith
    have htend_num : Tendsto (fun y : ℝ ↦ Real.exp (-2 * Real.pi * Δ * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc1)
    have htend_den : Tendsto (fun y : ℝ ↦ 1 - Real.exp (-2 * Real.pi * δ₀ * y)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc2))
    have htend : Tendsto
        (fun y : ℝ ↦ Real.exp (-2 * Real.pi * Δ * y) / (1 - Real.exp (-2 * Real.pi * δ₀ * y)))
        atTop (𝓝 0) := by
      simpa [Pi.div_def] using htend_num.div htend_den one_ne_zero
    have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy; exact hbound y hy)
    linarith
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have htail (y : ℝ) (hy : 0 < y) :
        (∑' m : ℕ, Real.exp (-2 * Real.pi * a₁ (k + m) * y)) =
          ∑' m : ℕ, Real.exp (-2 * Real.pi * a₂ (k + m) * y) := by
      have h1 := (hsumm a₁ hlo₁ hy).sum_add_tsum_nat_add k
      have h2 := (hsumm a₂ hlo₂ hy).sum_add_tsum_nat_add k
      have hfin : ∑ i ∈ Finset.range k, Real.exp (-2 * Real.pi * a₁ i * y) =
          ∑ i ∈ Finset.range k, Real.exp (-2 * Real.pi * a₂ i * y) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
      have htot := heq y hy
      rw [← h1, ← h2, hfin] at htot
      have hc := add_left_cancel htot
      simpa [add_comm k] using hc
    rcases lt_trichotomy (a₁ k) (a₂ k) with hlt | heqk | hgt
    · exact (hnot_lt (fun m ↦ a₁ (k + m)) (fun m ↦ a₂ (k + m))
        (fun m ↦ by simpa [add_assoc] using hlo₁ (k + m))
        (fun m ↦ by simpa [add_assoc] using hlo₂ (k + m)) htail (by simpa using hlt)).elim
    · exact heqk
    · exact (hnot_lt (fun m ↦ a₂ (k + m)) (fun m ↦ a₁ (k + m))
        (fun m ↦ by simpa [add_assoc] using hlo₂ (k + m))
        (fun m ↦ by simpa [add_assoc] using hlo₁ (k + m))
        (fun y hy ↦ (htail y hy).symm) (by simpa using hgt)).elim

/-- **Upper half-line uniqueness.** If two sequences `s₁, s₂ : ℤ → ℝ` have uniform lower step
bound `δ₀ > 0` and their upper Laplace transforms `laplaceTilingPlus` agree along `i y` for all
`y > 0`, then `s₁ k = s₂ k` for every `k : ℕ`. -/
theorem eq_on_nat_of_laplaceTilingPlus_eq {s₁ s₂ : ℤ → ℝ} {δ₀ : ℝ} {D : ℂ}
    (hδ₀ : 0 < δ₀)
    (hlo₁ : ∀ n : ℤ, δ₀ ≤ s₁ (n + 1) - s₁ n)
    (hlo₂ : ∀ n : ℤ, δ₀ ≤ s₂ (n + 1) - s₂ n)
    (heq : ∀ y : ℝ, 0 < y →
      laplaceTilingPlus s₁ D (Complex.I * y) = laplaceTilingPlus s₂ D (Complex.I * y)) :
    ∀ k : ℕ, s₁ k = s₂ k := by
  refine nat_seq_eq_of_tsum_exp_eq hδ₀
    (fun k ↦ by simpa [Nat.cast_add] using hlo₁ k)
    (fun k ↦ by simpa [Nat.cast_add] using hlo₂ k) fun y hy ↦ ?_
  have h1 := heq y hy
  simp only [laplaceTilingPlus_def] at h1
  have h2 := add_right_cancel h1
  have harg (t : ℝ) : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (Complex.I * (y : ℂ))) =
      ((Real.exp (-2 * Real.pi * t * y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1
    push_cast; linear_combination 2 * (Real.pi : ℂ) * (t : ℂ) * (y : ℂ) * Complex.I_sq
  simp_rw [harg, ← Complex.ofReal_tsum] at h2
  exact Complex.ofReal_injective h2

/-- **Lower half-line uniqueness.** If two sequences `s₁, s₂ : ℤ → ℝ` have uniform lower step
bound `δ₀ > 0` and their lower Laplace transforms `laplaceTilingMinus` agree along `-i y` for all
`y > 0`, then `s₁ (-(k + 1)) = s₂ (-(k + 1))` for every `k : ℕ`. -/
theorem eq_on_negSucc_of_laplaceTilingMinus_eq {s₁ s₂ : ℤ → ℝ} {δ₀ : ℝ} {D : ℂ}
    (hδ₀ : 0 < δ₀)
    (hlo₁ : ∀ n : ℤ, δ₀ ≤ s₁ (n + 1) - s₁ n)
    (hlo₂ : ∀ n : ℤ, δ₀ ≤ s₂ (n + 1) - s₂ n)
    (heq : ∀ y : ℝ, 0 < y →
      laplaceTilingMinus s₁ D (-Complex.I * y) = laplaceTilingMinus s₂ D (-Complex.I * y)) :
    ∀ k : ℕ, s₁ (-(k + 1 : ℤ)) = s₂ (-(k + 1 : ℤ)) := by
  have h := eq_on_nat_of_laplaceTilingPlus_eq (s₁ := reflectSeq s₁) (s₂ := reflectSeq s₂)
    hδ₀ (step_lower_reflect hlo₁) (step_lower_reflect hlo₂) (D := D) fun y hy ↦ by
      have h1 := heq y hy
      rw [laplaceTilingMinus_eq_neg_plus, laplaceTilingMinus_eq_neg_plus] at h1
      simpa using neg_injective h1
  intro k
  have hk := neg_injective (h k)
  rwa [show -(k : ℤ) - 1 = -(k + 1 : ℤ) by omega] at hk

end HalfLineUniqueness

end MeasureTheory
