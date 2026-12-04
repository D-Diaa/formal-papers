module

public import PaperLib.Analysis.SpecialFunctions.OlverHypergeometric.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Polynomial Growth and Decay Bounds for Olver's Hypergeometric Function Along Rays

This module establishes uniform polynomial growth and decay bounds for Olver's regularized Gauss
hypergeometric function `Complex.olverGaussHG a b c (w₀ - (s : ℂ) * r)` along rays `s ≥ 0` in the
cut complex plane `{w : ℂ | 1 - w ∈ Complex.slitPlane}` for arbitrary complex parameters
`a b c : ℂ`, together with sharpness at logarithmic resonance `a.re = b.re`:

1. **Uniform linear-scale bounds for the ray kernel**: automatic cut avoidance for nonnegative real
   ray directions (`Complex.one_sub_sub_mul_ofReal_mem_slitPlane`), asymptotic and global two-sided
   linear-scale modulus bounds `c₀ * (1 + t * s) ≤ ‖1 - t * (w₀ - s * r)‖ ≤ M₀ * (1 + t * s)` for
   `t ∈ [0, 1]` (`Complex.exists_ray_kernel_norm_bounds_of_ge`,
   `Complex.exists_ray_kernel_norm_bounds`), and the principal-power bound
   `‖(1 - t * (w₀ - s * r)) ^ (-a)‖ ≤ K * (1 + t * s) ^ (-a.re)`
   (`Complex.exists_ray_kernel_cpow_norm_le`).
2. **Global ray polynomial growth/decay bound**: dyadic-scale decomposition of Euler's regularized
   Beta integral in the strip `0 < b.re`, `0 < (c - b).re` combined with induction along the global
   pole-free contiguous relations yields
   `‖olverGaussHG a b c (w₀ - s * r)‖ ≤ C * ((1 + s) ^ (-a.re + ε) + (1 + s) ^ (-b.re + ε))` for
   all `a b c : ℂ` and `ε > 0` (`Complex.exists_norm_olverGaussHG_ray_le`), specialized to the
   Jacobi argument `(1 - (z + s)) / 2` when `z + 1 ∈ Complex.slitPlane`
   (`Complex.exists_norm_olverGaussHG_half_one_sub_add_le`).
3. **Sharpness at logarithmic resonance**: explicit evaluation
   `olverGaussHG 1 1 2 (-s) = Real.log (1 + s) / s` for `s > 0`
   (`Complex.olverGaussHG_one_one_two_neg_ofReal`), divergence
   `(1 + s) * ‖olverGaussHG 1 1 2 (-s)‖ → +∞` as `s → +∞`
   (`Complex.tendsto_one_add_mul_norm_olverGaussHG_one_one_two_atTop`), and refutation of the
   `ε = 0` bound `C * (1 + s) ^ (-1)` (`Complex.not_exists_norm_olverGaussHG_one_one_two_le_inv`).

## Main declarations

* `Complex.one_sub_sub_mul_ofReal_mem_slitPlane`, `Complex.exists_ray_kernel_norm_bounds_of_ge`,
  `Complex.exists_ray_kernel_norm_bounds`, `Complex.exists_ray_kernel_cpow_norm_le`.
* `Complex.exists_norm_olverGaussHG_ray_le`,
  `Complex.exists_norm_olverGaussHG_half_one_sub_add_le`.
* `Complex.olverGaussHG_one_one_two_neg_ofReal`,
  `Complex.tendsto_one_add_mul_norm_olverGaussHG_one_one_two_atTop`,
  `Complex.not_exists_norm_olverGaussHG_one_one_two_le_inv`.
-/

public section

noncomputable section

namespace Complex

open Filter MeasureTheory

/-! ### 1. Uniform Linear-Scale Bounds for the Cut-Plane Ray Kernel -/

/-- Along any nonnegative real ray direction `r ≥ 0`, if `1 - w₀ ∈ Complex.slitPlane`, then
`1 - (w₀ - (s : ℂ) * (r : ℂ)) ∈ Complex.slitPlane` for every `s ≥ 0`. -/
theorem one_sub_sub_mul_ofReal_mem_slitPlane {w₀ : ℂ} (hw₀ : 1 - w₀ ∈ Complex.slitPlane)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    1 - (w₀ - (s : ℂ) * (r : ℂ)) ∈ Complex.slitPlane := by
  have hsr : 0 ≤ s * r := mul_nonneg hs hr
  rw [mem_slitPlane_iff] at hw₀ ⊢
  rcases hw₀ with hre | him
  · left
    simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hre ⊢
    linarith
  · right
    simpa [sub_im, one_im, mul_im, ofReal_re, ofReal_im] using him

private lemma norm_ray_kernel_le (w₀ r : ℂ) {s : ℝ} (hs : 0 ≤ s) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖1 - (t : ℂ) * (w₀ - (s : ℂ) * r)‖ ≤ (1 + ‖w₀‖ + ‖r‖) * (1 + t * s) := by
  have hts : 0 ≤ t * s := mul_nonneg ht.1 hs
  have hrew : 1 - (t : ℂ) * (w₀ - (s : ℂ) * r) =
      (1 - (t : ℂ) * w₀) + ((t * s : ℝ) : ℂ) * r := by push_cast; ring
  rw [hrew]
  calc ‖(1 - (t : ℂ) * w₀) + ((t * s : ℝ) : ℂ) * r‖
      ≤ ‖(1 : ℂ) - (t : ℂ) * w₀‖ + ‖((t * s : ℝ) : ℂ) * r‖ := norm_add_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖(t : ℂ) * w₀‖) + ‖((t * s : ℝ) : ℂ) * r‖ := by
        gcongr; exact norm_sub_le _ _
    _ = 1 + t * ‖w₀‖ + (t * s) * ‖r‖ := by
        rw [norm_one, norm_mul, norm_mul, Complex.norm_of_nonneg ht.1, Complex.norm_of_nonneg hts]
    _ ≤ (1 + ‖w₀‖ + ‖r‖) * (1 + t * s) := by
        have ht_le : t ≤ 1 + t * s := by linarith [ht.2]
        nlinarith [norm_nonneg w₀, norm_nonneg r]

/-- For any basepoint `w₀ : ℂ` and ray direction `r ∈ Complex.slitPlane`, there exist constants
`δ₀ > 0` and `S₀ ≥ 1` such that for all `s ≥ S₀` and all `t ∈ [0, 1]`,
`δ₀ * (1 + t * s) ≤ ‖1 - t * (w₀ - s * r)‖ ≤ (1 + ‖w₀‖ + ‖r‖) * (1 + t * s)`. -/
theorem exists_ray_kernel_norm_bounds_of_ge (w₀ : ℂ) {r : ℂ} (hr : r ∈ Complex.slitPlane) :
    ∃ δ₀ > 0, ∃ S₀ ≥ (1 : ℝ), ∀ s : ℝ, S₀ ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      δ₀ * (1 + t * s) ≤ ‖1 - (t : ℂ) * (w₀ - (s : ℂ) * r)‖ ∧
        ‖1 - (t : ℂ) * (w₀ - (s : ℂ) * r)‖ ≤ (1 + ‖w₀‖ + ‖r‖) * (1 + t * s) := by
  let g : ℝ → ℝ := fun θ ↦ ‖1 - (θ : ℂ) * (1 - r)‖
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (show ContinuousOn g (Set.Icc 0 1) by dsimp [g]; fun_prop)
  have hg₀_pos : 0 < g θ₀ := norm_pos_iff.mpr (slitPlane_ne_zero
    (one_sub_ofReal_mul_mem_slitPlane (by simpa using hr) hθ₀_mem.1 hθ₀_mem.2))
  let δ₀ : ℝ := g θ₀ / 2
  have hδ₀ : 0 < δ₀ := half_pos hg₀_pos
  refine ⟨δ₀, hδ₀, max 1 (‖w₀‖ / δ₀), le_max_left _ _, fun s hs t ht ↦ ⟨?_, ?_⟩⟩
  · have hs0 : 0 ≤ s := (zero_le_one.trans (le_max_left _ _)).trans hs
    have hts : 0 ≤ t * s := mul_nonneg ht.1 hs0
    have h1ts : 0 < 1 + t * s := by linarith
    let θ : ℝ := t * s / (1 + t * s)
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hts h1ts.le, div_le_one_of_le₀ (by linarith) h1ts.le⟩
    have hgθ : 2 * δ₀ ≤ g θ := by
      have hmin : g θ₀ ≤ g θ := hθ₀_min hθ_mem
      dsimp [δ₀]; linarith
    let A : ℂ := ((1 + t * s : ℝ) : ℂ) * (1 - (θ : ℂ) * (1 - r))
    let B : ℂ := (t : ℂ) * w₀
    have hAB : A - B = 1 - (t : ℂ) * (w₀ - (s : ℂ) * r) := by
      have hmul_θC : ((1 + t * s : ℝ) : ℂ) * (θ : ℂ) = (t : ℂ) * (s : ℂ) := by
        exact_mod_cast mul_div_cancel₀ (t * s) h1ts.ne'
      dsimp [A, B]; push_cast at hmul_θC ⊢; linear_combination -(1 - r) * hmul_θC
    have hA_norm : (1 + t * s) * (2 * δ₀) ≤ ‖A‖ := by
      dsimp [A]; rw [norm_mul, Complex.norm_of_nonneg h1ts.le]
      exact mul_le_mul_of_nonneg_left hgθ h1ts.le
    have hw₀_le : ‖w₀‖ ≤ δ₀ * s := by
      have h := (div_le_iff₀ hδ₀).mp ((le_max_right 1 (‖w₀‖ / δ₀)).trans hs); linarith
    have hB_norm : ‖B‖ ≤ δ₀ * (1 + t * s) := by
      dsimp [B]; rw [norm_mul, Complex.norm_of_nonneg ht.1]
      nlinarith [mul_le_mul_of_nonneg_left hw₀_le ht.1]
    have htri : ‖A‖ ≤ ‖A - B‖ + ‖B‖ := by simpa using norm_add_le (A - B) B
    rw [← hAB]; linarith
  · exact norm_ray_kernel_le w₀ r ((zero_le_one.trans (le_max_left _ _)).trans hs) ht

/-- Along any cut-avoiding ray `s ↦ w₀ - s * r` (`s ≥ 0`) with direction `r ∈ Complex.slitPlane`,
there exists `c₀ > 0` such that for all `s ≥ 0` and all `t ∈ [0, 1]`, the linear kernel
`1 - t * (w₀ - s * r)` lies in `Complex.slitPlane` and satisfies
`c₀ * (1 + t * s) ≤ ‖1 - t * (w₀ - s * r)‖ ≤ (1 + ‖w₀‖ + ‖r‖) * (1 + t * s)`. -/
theorem exists_ray_kernel_norm_bounds {w₀ r : ℂ} (hr : r ∈ Complex.slitPlane)
    (hray : ∀ s : ℝ, 0 ≤ s → 1 - (w₀ - (s : ℂ) * r) ∈ Complex.slitPlane) :
    ∃ c₀ > 0, ∀ s : ℝ, 0 ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      1 - (t : ℂ) * (w₀ - (s : ℂ) * r) ∈ Complex.slitPlane ∧
        c₀ * (1 + t * s) ≤ ‖1 - (t : ℂ) * (w₀ - (s : ℂ) * r)‖ ∧
        ‖1 - (t : ℂ) * (w₀ - (s : ℂ) * r)‖ ≤ (1 + ‖w₀‖ + ‖r‖) * (1 + t * s) := by
  obtain ⟨δ₀, hδ₀, S₀, hS₀, hge⟩ := exists_ray_kernel_norm_bounds_of_ge w₀ hr
  let K : Set (ℝ × ℝ) := Set.Icc 0 S₀ ×ˢ Set.Icc 0 1
  have hK_ne : K.Nonempty :=
    ⟨(0, 0), ⟨Set.left_mem_Icc.mpr (zero_le_one.trans hS₀), Set.left_mem_Icc.mpr zero_le_one⟩⟩
  let q : ℝ × ℝ → ℝ := fun p ↦ ‖1 - (p.2 : ℂ) * (w₀ - (p.1 : ℂ) * r)‖ / (1 + p.2 * p.1)
  have hq_cont : ContinuousOn q K :=
    ContinuousOn.div (ContinuousOn.norm (by fun_prop)) (by fun_prop) fun p hp ↦ by
      linarith [mul_nonneg hp.2.1 hp.1.1]
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hK_ne hq_cont
  have hp₀_slit : 1 - (p₀.2 : ℂ) * (w₀ - (p₀.1 : ℂ) * r) ∈ Complex.slitPlane :=
    one_sub_ofReal_mul_mem_slitPlane (hray p₀.1 hp₀_mem.1.1) hp₀_mem.2.1 hp₀_mem.2.2
  have hp₀_pos : 0 < q p₀ := div_pos (norm_pos_iff.mpr (slitPlane_ne_zero hp₀_slit))
    (by linarith [mul_nonneg hp₀_mem.2.1 hp₀_mem.1.1])
  refine ⟨min δ₀ (q p₀), lt_min hδ₀ hp₀_pos, fun s hs t ht ↦ ?_⟩
  refine ⟨one_sub_ofReal_mul_mem_slitPlane (hray s hs) ht.1 ht.2, ?_, norm_ray_kernel_le w₀ r hs ht⟩
  have h1ts : 0 < 1 + t * s := by linarith [mul_nonneg ht.1 hs]
  rcases le_or_gt S₀ s with hs_ge | hs_lt
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h1ts.le).trans (hge s hs_ge t ht).1
  · have hq_le : q p₀ ≤ q (s, t) := hp₀_min ⟨⟨hs, hs_lt.le⟩, ht⟩
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h1ts.le).trans
      ((le_div_iff₀ h1ts).mp hq_le)

/-- Along any cut-avoiding ray `s ↦ w₀ - s * r` (`s ≥ 0`) with direction `r ∈ Complex.slitPlane`,
for every `a : ℂ` there exists `K > 0` such that for all `s ≥ 0` and all `t ∈ [0, 1]`,
`‖(1 - t * (w₀ - s * r)) ^ (-a)‖ ≤ K * (1 + t * s) ^ (-a.re)`. -/
theorem exists_ray_kernel_cpow_norm_le (a : ℂ) {w₀ r : ℂ} (hr : r ∈ Complex.slitPlane)
    (hray : ∀ s : ℝ, 0 ≤ s → 1 - (w₀ - (s : ℂ) * r) ∈ Complex.slitPlane) :
    ∃ K > 0, ∀ s : ℝ, 0 ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - (t : ℂ) * (w₀ - (s : ℂ) * r)) ^ (-a)‖ ≤ K * (1 + t * s) ^ (-a.re) := by
  obtain ⟨c₀, hc₀, hbounds⟩ := exists_ray_kernel_norm_bounds hr hray
  let M₀ : ℝ := 1 + ‖w₀‖ + ‖r‖
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  let Cpow : ℝ := max (c₀ ^ (-a.re)) (M₀ ^ (-a.re))
  have hCpow : 0 < Cpow := lt_max_of_lt_left (Real.rpow_pos_of_pos hc₀ _)
  let K : ℝ := Real.exp (Real.pi * |a.im|) * Cpow
  refine ⟨K, mul_pos (Real.exp_pos _) hCpow, fun s hs t ht ↦ ?_⟩
  obtain ⟨_, hlow, hhigh⟩ := hbounds s hs t ht
  let ζ : ℂ := 1 - (t : ℂ) * (w₀ - (s : ℂ) * r)
  have h1ts : 0 < 1 + t * s := by linarith [mul_nonneg ht.1 hs]
  have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le (mul_pos hc₀ h1ts) hlow
  have hexp : (Real.exp (ζ.arg * (-a).im))⁻¹ ≤ Real.exp (Real.pi * |a.im|) := by
    rw [← Real.exp_neg, neg_im, mul_neg, neg_neg]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_arg_le_pi ζ) (abs_nonneg _)
  have hrpow : ‖ζ‖ ^ (-a.re) ≤ Cpow * (1 + t * s) ^ (-a.re) := by
    rcases le_or_gt 0 (-a.re) with hre | hre
    · calc ‖ζ‖ ^ (-a.re)
          ≤ (M₀ * (1 + t * s)) ^ (-a.re) := Real.rpow_le_rpow hζ_pos.le hhigh hre
        _ = M₀ ^ (-a.re) * (1 + t * s) ^ (-a.re) := Real.mul_rpow hM₀.le h1ts.le
        _ ≤ Cpow * (1 + t * s) ^ (-a.re) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1ts.le _)
    · calc ‖ζ‖ ^ (-a.re)
          ≤ (c₀ * (1 + t * s)) ^ (-a.re) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ h1ts) hlow hre.le
        _ = c₀ ^ (-a.re) * (1 + t * s) ^ (-a.re) := Real.mul_rpow hc₀.le h1ts.le
        _ ≤ Cpow * (1 + t * s) ^ (-a.re) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1ts.le _)
  calc ‖ζ ^ (-a)‖
      ≤ ‖ζ‖ ^ (-a).re / Real.exp (ζ.arg * (-a).im) := norm_cpow_le ζ (-a)
    _ = (Real.exp (ζ.arg * (-a).im))⁻¹ * ‖ζ‖ ^ (-a.re) := by rw [neg_re, div_eq_inv_mul]
    _ ≤ Real.exp (Real.pi * |a.im|) * (Cpow * (1 + t * s) ^ (-a.re)) :=
        mul_le_mul hexp hrpow (Real.rpow_nonneg hζ_pos.le _) (Real.exp_pos _).le
    _ = K * (1 + t * s) ^ (-a.re) := by dsimp [K]; ring

/-! ### 2. Global Ray Polynomial Growth and Decay Estimate -/

private lemma rpow_le_max_of_Icc {x u v : ℝ} (hu : 0 < u) (hx : x ∈ Set.Icc u v) (p : ℝ) :
    x ^ p ≤ max (u ^ p) (v ^ p) := by
  have hx_pos : 0 < x := lt_of_lt_of_le hu hx.1
  rcases le_or_gt 0 p with hp | hp
  · exact (Real.rpow_le_rpow hx_pos.le hx.2 hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hu hx.1 hp.le).trans (le_max_left _ _)

private lemma log_one_add_le_inv_mul_rpow {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    Real.log (1 + s) ≤ ε⁻¹ * (1 + s) ^ ε := by
  have h1s : 0 < 1 + s := by linarith
  refine (le_inv_mul_iff₀ hε).mpr ?_
  calc ε * Real.log (1 + s)
      = Real.log ((1 + s) ^ ε) := (Real.log_rpow h1s ε).symm
    _ ≤ (1 + s) ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1s ε)
    _ ≤ (1 + s) ^ ε := by linarith

private lemma euler_kernel_rpow_le_of_ge {α s t : ℝ} (hs : 0 ≤ s)
    (htu : (2 * (1 + s))⁻¹ ≤ t) (ht1 : t ≤ 1) :
    (1 + t * s) ^ (-α) ≤ max (1 ^ (-α)) ((3 : ℝ) ^ (-α)) * (1 + s) ^ (-α) * t ^ (-α) := by
  let R : ℝ := 1 + s
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hu_pos : 0 < (2 * R)⁻¹ := inv_pos.mpr (by positivity)
  have ht_pos : 0 < t := lt_of_lt_of_le hu_pos htu
  have htR_pos : 0 < t * R := mul_pos ht_pos hR_pos
  have hlow : t * R ≤ 1 + t * s := by dsimp [R]; nlinarith
  have h2tR : 1 ≤ 2 * (t * R) := by
    have hinv : (2 * R)⁻¹ * (2 * R) ≤ t * (2 * R) :=
      mul_le_mul_of_nonneg_right htu (by positivity)
    rw [inv_mul_cancel₀ (by positivity)] at hinv; linarith
  have hhigh : 1 + t * s ≤ 3 * (t * R) := by dsimp [R]; nlinarith
  have hquot : (1 + t * s) / (t * R) ∈ Set.Icc (1 : ℝ) 3 :=
    ⟨(le_div_iff₀ htR_pos).mpr (by linarith), (div_le_iff₀ htR_pos).mpr hhigh⟩
  have hq_pow := rpow_le_max_of_Icc zero_lt_one hquot (-α)
  have h1ts_pos : 0 < 1 + t * s := lt_of_lt_of_le htR_pos hlow
  calc (1 + t * s) ^ (-α)
      = ((1 + t * s) / (t * R)) ^ (-α) * (t * R) ^ (-α) := by
        rw [Real.div_rpow h1ts_pos.le htR_pos.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos htR_pos _).ne']
    _ ≤ max (1 ^ (-α)) ((3 : ℝ) ^ (-α)) * (t * R) ^ (-α) :=
        mul_le_mul_of_nonneg_right hq_pow (Real.rpow_nonneg htR_pos.le _)
    _ = max (1 ^ (-α)) ((3 : ℝ) ^ (-α)) * R ^ (-α) * t ^ (-α) := by
        rw [Real.mul_rpow ht_pos.le hR_pos.le]; ring

private lemma intervalIntegrable_euler_real_kernel {α β γ s : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hs : 0 ≤ s) {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable
      (fun t : ℝ ↦ t ^ (β - 1) * (1 - t) ^ (γ - 1) * (1 + t * s) ^ (-α)) volume u v := by
  refine (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hβ hγ hu hv).mul_continuousOn ?_
  refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
  linarith [mul_nonneg (Set.uIcc_subset_Icc hu hv ht).1 hs]

private lemma euler_real_integral_left_le {α β γ ε : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ C₁ > 0, ∀ s : ℝ, 0 ≤ s →
      ∫ t in (0 : ℝ)..(2 * (1 + s))⁻¹,
          t ^ (β - 1) * (1 - t) ^ (γ - 1) * (1 + t * s) ^ (-α) ≤
        C₁ * (1 + s) ^ (-β + ε) := by
  let A₁ : ℝ := max ((1 / 2 : ℝ) ^ (γ - 1)) (1 ^ (γ - 1))
  let A₂ : ℝ := max (1 ^ (-α)) ((2 : ℝ) ^ (-α))
  have hA₁ : 0 < A₁ := lt_max_of_lt_left (Real.rpow_pos_of_pos (by norm_num) _)
  have hA₂ : 0 < A₂ := lt_max_of_lt_left (Real.rpow_pos_of_pos zero_lt_one _)
  let C₁ : ℝ := A₁ * A₂ * ((2 : ℝ) ^ (-β) / β)
  have hC₁ : 0 < C₁ := mul_pos (mul_pos hA₁ hA₂) (div_pos (Real.rpow_pos_of_pos two_pos _) hβ)
  refine ⟨C₁, hC₁, fun s hs ↦ ?_⟩
  let R : ℝ := 1 + s
  have hR1 : 1 ≤ R := by dsimp [R]; linarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  let u : ℝ := (2 * R)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr (by positivity)
  have hu_half : u ≤ 1 / 2 := by dsimp [u]; rw [one_div]; exact inv_anti₀ two_pos (by linarith)
  have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu_pos.le, hu_half.trans (by norm_num)⟩
  have hmono :
      (∫ t in (0 : ℝ)..u, t ^ (β - 1) * (1 - t) ^ (γ - 1) * (1 + t * s) ^ (-α)) ≤
        ∫ t in (0 : ℝ)..u, A₁ * A₂ * t ^ (β - 1) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hu_pos.le
      (intervalIntegrable_euler_real_kernel hβ hγ hs ⟨le_rfl, zero_le_one⟩ hu_Icc)
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (A₁ * A₂))
      fun t ht ↦ ?_
    have h1t : 1 - t ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [ht.2, hu_half], by linarith [ht.1]⟩
    have h1ts : 1 + t * s ∈ Set.Icc (1 : ℝ) 2 := by
      refine ⟨by nlinarith [ht.1], ?_⟩
      have hts_le : t * s ≤ u * R := mul_le_mul ht.2.le (by dsimp [R]; linarith) hs hu_pos.le
      have huR : u * R = 1 / 2 := by dsimp [u]; field_simp [hR_pos.ne']
      linarith
    have hb1 : (1 - t) ^ (γ - 1) ≤ A₁ := rpow_le_max_of_Icc (by norm_num) h1t (γ - 1)
    have hb2 : (1 + t * s) ^ (-α) ≤ A₂ := rpow_le_max_of_Icc zero_lt_one h1ts (-α)
    calc t ^ (β - 1) * (1 - t) ^ (γ - 1) * (1 + t * s) ^ (-α)
        = t ^ (β - 1) * ((1 - t) ^ (γ - 1) * (1 + t * s) ^ (-α)) := by ring
      _ ≤ t ^ (β - 1) * (A₁ * A₂) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hb1 hb2 (Real.rpow_nonneg (by linarith [h1ts.1]) _) hA₁.le)
            (Real.rpow_nonneg ht.1.le _)
      _ = A₁ * A₂ * t ^ (β - 1) := by ring
  have heval : ∫ t in (0 : ℝ)..u, A₁ * A₂ * t ^ (β - 1) = C₁ * R ^ (-β) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    simp only [sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]
    have hu_pow : u ^ β = (2 : ℝ) ^ (-β) * R ^ (-β) := by
      dsimp [u]; rw [← Real.rpow_neg_eq_inv_rpow, Real.mul_rpow two_pos.le hR_pos.le]
    rw [hu_pow]; dsimp [C₁]; ring
  exact (hmono.trans_eq heval).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)) hC₁.le)

private lemma euler_real_integral_mid_le {α β γ ε : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ C₂ > 0, ∀ s : ℝ, 0 ≤ s →
      ∫ t in (2 * (1 + s))⁻¹..(1 / 2),
          t ^ (β - 1) * (1 - t) ^ (γ - 1) * (1 + t * s) ^ (-α) ≤
        C₂ * ((1 + s) ^ (-α + ε) + (1 + s) ^ (-β + ε)) := by
  let A₁ : ℝ := max ((1 / 2 : ℝ) ^ (γ - 1)) (1 ^ (γ - 1))
  let A₃ : ℝ := max (1 ^ (-α)) ((3 : ℝ) ^ (-α))
  have hA₁ : 0 < A₁ := lt_max_of_lt_left (Real.rpow_pos_of_pos (by norm_num) _)
  have hA₃ : 0 < A₃ := lt_max_of_lt_left (Real.rpow_pos_of_pos zero_lt_one _)
  let K₂ : ℝ := A₁ * A₃ * ε⁻¹
  have hK₂ : 0 < K₂ := mul_pos (mul_pos hA₁ hA₃) (inv_pos.mpr hε)
  let C₂ : ℝ := K₂ * (1 + (2 : ℝ) ^ (α - β))
  have hC₂ : 0 < C₂ := mul_pos hK₂ (by linarith [Real.rpow_pos_of_pos two_pos (α - β)])
  refine ⟨C₂, hC₂, fun s hs ↦ ?_⟩
  let R : ℝ := 1 + s
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let u : ℝ := (2 * R)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr (by positivity)
  have hu_half : u ≤ 1 / 2 := by
    dsimp [u]; rw [one_div]; exact inv_anti₀ two_pos (by dsimp [R]; linarith)
  have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu_pos.le, hu_half.trans (by norm_num)⟩
  have hhalf_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  let M₂ : ℝ := A₁ * A₃ * R ^ (-α) * (1 + (2 : ℝ) ^ (α - β) * R ^ (α - β))
  have hM₂_nn : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ M₂ * t⁻¹) volume u (1 / 2) :=
    (intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
      rw [Set.uIcc_of_le hu_half] at ht
      exact (lt_of_lt_of_le hu_pos ht.1).ne') continuousOn_id).const_mul M₂
  have hmono :
      (∫ t in u..(1 / 2), t ^ (β - 1) * (1 - t) ^ (γ - 1) * (1 + t * s) ^ (-α)) ≤
        ∫ t in u..(1 / 2), M₂ * t⁻¹ := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hu_half
      (intervalIntegrable_euler_real_kernel hβ hγ hs hu_Icc hhalf_Icc) hint_inv fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hu_pos ht.1.le
    have hb1 : (1 - t) ^ (γ - 1) ≤ A₁ :=
      rpow_le_max_of_Icc (by norm_num) ⟨by linarith [ht.2], by linarith [ht_pos]⟩ (γ - 1)
    have hb2 : (1 + t * s) ^ (-α) ≤ A₃ * R ^ (-α) * t ^ (-α) :=
      euler_kernel_rpow_le_of_ge hs ht.1.le (ht.2.le.trans (by norm_num))
    have ht_ba : t ^ (β - α) ≤ 1 + (2 : ℝ) ^ (α - β) * R ^ (α - β) := by
      have hu_pow : u ^ (β - α) = (2 : ℝ) ^ (α - β) * R ^ (α - β) := by
        dsimp [u]
        rw [← Real.rpow_neg_eq_inv_rpow, neg_sub, Real.mul_rpow two_pos.le hR_pos.le]
      have ht_u1 : t ∈ Set.Icc u 1 := ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩
      have hmax := rpow_le_max_of_Icc hu_pos ht_u1 (β - α)
      rw [Real.one_rpow, hu_pow] at hmax
      have hpos_ur : 0 < (2 : ℝ) ^ (α - β) * R ^ (α - β) :=
        mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hR_pos _)
      exact hmax.trans (max_le (by linarith) (by linarith))
    have ht_comb : t ^ (β - 1) * t ^ (-α) = t ^ (β - α) * t⁻¹ := by
      rw [← Real.rpow_add ht_pos, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; ring
    dsimp [M₂]
    calc t ^ (β - 1) * (1 - t) ^ (γ - 1) * (1 + t * s) ^ (-α)
        ≤ t ^ (β - 1) * A₁ * (A₃ * R ^ (-α) * t ^ (-α)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb1 (Real.rpow_nonneg ht_pos.le _)) hb2
            (Real.rpow_nonneg (by nlinarith) _)
            (mul_nonneg (Real.rpow_nonneg ht_pos.le _) hA₁.le)
      _ = A₁ * A₃ * R ^ (-α) * (t ^ (β - 1) * t ^ (-α)) := by ring
      _ = A₁ * A₃ * R ^ (-α) * t ^ (β - α) * t⁻¹ := by rw [ht_comb]; ring
      _ ≤ A₁ * A₃ * R ^ (-α) * (1 + (2 : ℝ) ^ (α - β) * R ^ (α - β)) * t⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_ba (by positivity))
            (inv_nonneg.mpr ht_pos.le)
  have heval : ∫ t in u..(1 / 2), M₂ * t⁻¹ = M₂ * Real.log R := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hu_pos (by norm_num)]
    have hdiv : (1 / 2 : ℝ) / u = R := by dsimp [u]; field_simp
    rw [hdiv]
  have halg : M₂ * (ε⁻¹ * R ^ ε) ≤ C₂ * (R ^ (-α + ε) + R ^ (-β + ε)) := by
    have hR_ae : R ^ (-α) * R ^ ε = R ^ (-α + ε) := (Real.rpow_add hR_pos (-α) ε).symm
    have hR_be : R ^ (-α) * R ^ (α - β) * R ^ ε = R ^ (-β + ε) := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
    have h1 : M₂ * (ε⁻¹ * R ^ ε) =
        K₂ * R ^ (-α + ε) + K₂ * (2 : ℝ) ^ (α - β) * R ^ (-β + ε) := by
      dsimp [M₂, K₂]; linear_combination K₂ * hR_ae + K₂ * (2 : ℝ) ^ (α - β) * hR_be
    have hexp : C₂ * (R ^ (-α + ε) + R ^ (-β + ε)) -
        (K₂ * R ^ (-α + ε) + K₂ * (2 : ℝ) ^ (α - β) * R ^ (-β + ε)) =
        K₂ * (2 : ℝ) ^ (α - β) * R ^ (-α + ε) + K₂ * R ^ (-β + ε) := by dsimp [C₂]; ring
    have hpos : 0 ≤ K₂ * (2 : ℝ) ^ (α - β) * R ^ (-α + ε) + K₂ * R ^ (-β + ε) := by positivity
    rw [h1]; linarith
  exact ((hmono.trans_eq heval).trans
    (mul_le_mul_of_nonneg_left (log_one_add_le_inv_mul_rpow hs hε) hM₂_nn)).trans halg

private lemma euler_real_integral_right_le {α β γ ε : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ C₃ > 0, ∀ s : ℝ, 0 ≤ s →
      ∫ t in (1 / 2 : ℝ)..1,
          t ^ (β - 1) * (1 - t) ^ (γ - 1) * (1 + t * s) ^ (-α) ≤
        C₃ * (1 + s) ^ (-α + ε) := by
  let A₃ : ℝ := max (1 ^ (-α)) ((3 : ℝ) ^ (-α))
  let A₄ : ℝ := max ((1 / 2 : ℝ) ^ (β - α - 1)) (1 ^ (β - α - 1))
  have hA₃ : 0 < A₃ := lt_max_of_lt_left (Real.rpow_pos_of_pos zero_lt_one _)
  have hA₄ : 0 < A₄ := lt_max_of_lt_left (Real.rpow_pos_of_pos (by norm_num) _)
  let C₃ : ℝ := A₃ * A₄ * ((1 / 2 : ℝ) ^ γ / γ)
  have hC₃ : 0 < C₃ :=
    mul_pos (mul_pos hA₃ hA₄) (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hγ)
  refine ⟨C₃, hC₃, fun s hs ↦ ?_⟩
  let R : ℝ := 1 + s
  have hR1 : 1 ≤ R := by dsimp [R]; linarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hu_half : (2 * R)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (by linarith)
  have hhalf_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  let M₃ : ℝ := A₃ * A₄ * R ^ (-α)
  have h1t_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (γ - 1)) volume (1 / 2) 1 := by
    simpa using TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow zero_lt_one hγ
      hhalf_Icc ⟨zero_le_one, le_rfl⟩
  have hmono :
      (∫ t in (1 / 2 : ℝ)..1, t ^ (β - 1) * (1 - t) ^ (γ - 1) * (1 + t * s) ^ (-α)) ≤
        ∫ t in (1 / 2 : ℝ)..1, M₃ * (1 - t) ^ (γ - 1) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (intervalIntegrable_euler_real_kernel hβ hγ hs hhalf_Icc ⟨zero_le_one, le_rfl⟩)
      (h1t_int.const_mul M₃) fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have hb2 : (1 + t * s) ^ (-α) ≤ A₃ * R ^ (-α) * t ^ (-α) :=
      euler_kernel_rpow_le_of_ge hs (hu_half.trans ht.1.le) ht.2.le
    have ht_ba : t ^ (β - α - 1) ≤ A₄ :=
      rpow_le_max_of_Icc (by norm_num) ⟨ht.1.le, ht.2.le⟩ (β - α - 1)
    have ht_comb : t ^ (β - 1) * t ^ (-α) = t ^ (β - α - 1) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    dsimp [M₃]
    calc t ^ (β - 1) * (1 - t) ^ (γ - 1) * (1 + t * s) ^ (-α)
        ≤ t ^ (β - 1) * (1 - t) ^ (γ - 1) * (A₃ * R ^ (-α) * t ^ (-α)) :=
          mul_le_mul_of_nonneg_left hb2
            (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg h1t_pos.le _))
      _ = A₃ * (t ^ (β - 1) * t ^ (-α)) * R ^ (-α) * (1 - t) ^ (γ - 1) := by ring
      _ = A₃ * t ^ (β - α - 1) * R ^ (-α) * (1 - t) ^ (γ - 1) := by rw [ht_comb]
      _ ≤ A₃ * A₄ * R ^ (-α) * (1 - t) ^ (γ - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1t_pos.le _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_ba hA₃.le)
            (Real.rpow_nonneg hR_pos.le _)
  have heval : ∫ t in (1 / 2 : ℝ)..1, M₃ * (1 - t) ^ (γ - 1) = C₃ * R ^ (-α) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (γ - 1)) 1,
      sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, integral_rpow (Or.inl (by linarith))]
    simp only [sub_add_cancel, Real.zero_rpow hγ.ne', sub_zero]
    dsimp [M₃, C₃]; ring
  exact (hmono.trans_eq heval).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)) hC₃.le)

private lemma euler_real_integral_ray_le {α β γ ε : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ B > 0, ∀ s : ℝ, 0 ≤ s →
      ∫ t in (0 : ℝ)..1, t ^ (β - 1) * (1 - t) ^ (γ - 1) * (1 + t * s) ^ (-α) ≤
        B * ((1 + s) ^ (-α + ε) + (1 + s) ^ (-β + ε)) := by
  obtain ⟨C₁, hC₁, h1⟩ := euler_real_integral_left_le (α := α) hβ hγ hε
  obtain ⟨C₂, hC₂, h2⟩ := euler_real_integral_mid_le (α := α) hβ hγ hε
  obtain ⟨C₃, hC₃, h3⟩ := euler_real_integral_right_le (α := α) hβ hγ hε
  refine ⟨C₁ + C₂ + C₃, by positivity, fun s hs ↦ ?_⟩
  have h1s : 0 < 1 + s := by linarith
  let u : ℝ := (2 * (1 + s))⁻¹
  have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨inv_nonneg.mpr (by positivity), ?_⟩
    have hu_half : u ≤ 1 / 2 := by dsimp [u]; rw [one_div]; exact inv_anti₀ two_pos (by linarith)
    exact hu_half.trans (by norm_num)
  have hhalf_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_euler_real_kernel (α := α) hβ hγ hs ⟨le_rfl, zero_le_one⟩ hhalf_Icc)
    (intervalIntegrable_euler_real_kernel (α := α) hβ hγ hs hhalf_Icc ⟨zero_le_one, le_rfl⟩)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_euler_real_kernel (α := α) hβ hγ hs ⟨le_rfl, zero_le_one⟩ hu_Icc)
    (intervalIntegrable_euler_real_kernel (α := α) hβ hγ hs hu_Icc hhalf_Icc)).symm
  have hI1 := h1 s hs
  have hI2 := h2 s hs
  have hI3 := h3 s hs
  have hRa_nn : 0 ≤ (1 + s) ^ (-α + ε) := Real.rpow_nonneg h1s.le _
  have hRb_nn : 0 ≤ (1 + s) ^ (-β + ε) := Real.rpow_nonneg h1s.le _
  rw [hsplit1, hsplit2]
  nlinarith

private lemma exists_norm_olverGaussHG_ray_le_strip {a b c w₀ r : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hr : r ∈ Complex.slitPlane)
    (hray : ∀ s : ℝ, 0 ≤ s → 1 - (w₀ - (s : ℂ) * r) ∈ Complex.slitPlane)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℝ, 0 ≤ s →
      ‖olverGaussHG a b c (w₀ - (s : ℂ) * r)‖ ≤
        C * ((1 + s) ^ (-a.re + ε) + (1 + s) ^ (-b.re + ε)) := by
  obtain ⟨K, hK, hcpow⟩ := exists_ray_kernel_cpow_norm_le a hr hray
  obtain ⟨B, hB, hint_le⟩ := euler_real_integral_ray_le (α := a.re) hb hcb hε
  let P : ℝ := ‖(Complex.Gamma b * Complex.Gamma (c - b))⁻¹‖ + 1
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨P * K * B, by positivity, fun s hs ↦ ?_⟩
  let ws : ℂ := w₀ - (s : ℂ) * r
  rw [olverGaussHG_eq_euler_integral hb hcb (hray s hs), olverEulerIntegral_def, norm_mul]
  let g : ℝ → ℝ := fun t ↦
    K * (t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1) * (1 + t * s) ^ (-a.re))
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_euler_real_kernel hb hcb hs
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul K
  have hnorm_int :
      ‖∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - (t : ℂ) * ws) ^ (-a)‖ ≤
      ∫ t in (0 : ℝ)..1, g t := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hg_int
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 htIoc
    have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨htIoc.1, lt_of_le_of_ne htIoc.2 ht1⟩
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t_cast : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    have hker : ‖(1 - (t : ℂ) * ws) ^ (-a)‖ ≤ K * (1 + t * s) ^ (-a.re) :=
      hcpow s hs t ⟨ht.1.le, ht.2.le⟩
    simp only [g, h1t_cast, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1,
      norm_cpow_eq_rpow_re_of_pos h1t_pos, sub_re, one_re]
    calc t ^ (b.re - 1) * (1 - t) ^ (c.re - b.re - 1) * ‖(1 - (t : ℂ) * ws) ^ (-a)‖
        ≤ t ^ (b.re - 1) * (1 - t) ^ (c.re - b.re - 1) * (K * (1 + t * s) ^ (-a.re)) :=
          mul_le_mul_of_nonneg_left hker
            (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t_pos.le _))
      _ = K * (t ^ (b.re - 1) * (1 - t) ^ (c.re - b.re - 1) * (1 + t * s) ^ (-a.re)) := by ring
  have hint_g :
      ∫ t in (0 : ℝ)..1, g t ≤ K * (B * ((1 + s) ^ (-a.re + ε) + (1 + s) ^ (-b.re + ε))) := by
    dsimp [g]; rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hint_le s hs) hK.le
  calc ‖(Complex.Gamma b * Complex.Gamma (c - b))⁻¹‖ *
          ‖∫ t in (0 : ℝ)..1,
            (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - (t : ℂ) * ws) ^ (-a)‖
      ≤ P * ∫ t in (0 : ℝ)..1, g t :=
        mul_le_mul (by dsimp [P]; linarith) hnorm_int (norm_nonneg _) hP.le
    _ ≤ P * (K * (B * ((1 + s) ^ (-a.re + ε) + (1 + s) ^ (-b.re + ε)))) :=
        mul_le_mul_of_nonneg_left hint_g hP.le
    _ = P * K * B * ((1 + s) ^ (-a.re + ε) + (1 + s) ^ (-b.re + ε)) := by ring

private lemma norm_mul_ray_shifted_le (κ w₀ r F : ℂ) {a b : ℂ} {s ε C : ℝ} (hs : 0 ≤ s)
    (hF : ‖F‖ ≤ C * ((1 + s) ^ (-(a + 1).re + ε) + (1 + s) ^ (-(b + 1).re + ε))) :
    ‖κ * (w₀ - (s : ℂ) * r) * F‖ ≤
      (‖κ‖ + 1) * (‖w₀‖ + ‖r‖ + 1) * C * ((1 + s) ^ (-a.re + ε) + (1 + s) ^ (-b.re + ε)) := by
  have h1s : 0 < 1 + s := by linarith
  have hw_le : ‖w₀ - (s : ℂ) * r‖ ≤ (‖w₀‖ + ‖r‖ + 1) * (1 + s) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg hs]
    nlinarith [norm_nonneg w₀, norm_nonneg r]
  have hrpow_shift : ∀ x : ℝ, (1 + s) * (1 + s) ^ (-(x + 1) + ε) = (1 + s) ^ (-x + ε) := fun x ↦ by
    calc (1 + s) * (1 + s) ^ (-(x + 1) + ε)
        = (1 + s) ^ (1 : ℝ) * (1 + s) ^ (-(x + 1) + ε) := by rw [Real.rpow_one]
      _ = (1 + s) ^ (1 + (-(x + 1) + ε)) := (Real.rpow_add h1s _ _).symm
      _ = (1 + s) ^ (-x + ε) := by congr 1; ring
  simp only [add_re, one_re] at hF
  rw [norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_mul (by linarith : ‖κ‖ ≤ ‖κ‖ + 1) hw_le (norm_nonneg _)
    (by positivity)) hF (norm_nonneg _) (by positivity)).trans_eq ?_
  linear_combination (‖κ‖ + 1) * (‖w₀‖ + ‖r‖ + 1) * C * hrpow_shift a.re +
    (‖κ‖ + 1) * (‖w₀‖ + ‖r‖ + 1) * C * hrpow_shift b.re

private lemma exists_norm_olverGaussHG_ray_le_zero (M : ℕ) {a b c w₀ r : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re + M) (hr : r ∈ Complex.slitPlane)
    (hray : ∀ s : ℝ, 0 ≤ s → 1 - (w₀ - (s : ℂ) * r) ∈ Complex.slitPlane)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℝ, 0 ≤ s →
      ‖olverGaussHG a b c (w₀ - (s : ℂ) * r)‖ ≤
        C * ((1 + s) ^ (-a.re + ε) + (1 + s) ^ (-b.re + ε)) := by
  induction M generalizing a b c with
  | zero => exact exists_norm_olverGaussHG_ray_le_strip hb (by simpa using hcb) hr hray hε
  | succ M ih =>
    obtain ⟨C₁, hC₁, hb1⟩ := ih (a := a) (b := b) (c := c + 1) hb
      (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith)
    obtain ⟨C₂, hC₂, hb2⟩ := ih (a := a + 1) (b := b + 1) (c := c + 2)
      (by simp only [add_re, one_re]; linarith)
      (by simp only [sub_re, add_re, one_re, re_ofNat, Nat.cast_succ] at hcb ⊢; linarith)
    let C : ℝ := (‖c‖ + 1) * C₁ + (‖a * b‖ + 1) * (‖w₀‖ + ‖r‖ + 1) * C₂
    refine ⟨C, by positivity, fun s hs ↦ ?_⟩
    let ws : ℂ := w₀ - (s : ℂ) * r
    let S : ℝ := (1 + s) ^ (-a.re + ε) + (1 + s) ^ (-b.re + ε)
    rw [olverGaussHG_shift_c a b c (hray s hs)]
    have hterm1 : ‖c * olverGaussHG a b (c + 1) ws‖ ≤ (‖c‖ + 1) * C₁ * S := by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (by linarith) (hb1 s hs) (norm_nonneg _) (by positivity)
    have hterm2 :=
      norm_mul_ray_shifted_le (a * b) w₀ r (olverGaussHG (a + 1) (b + 1) (c + 2) ws) hs (hb2 s hs)
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by dsimp [C]; ring))

private lemma exists_norm_olverGaussHG_ray_le_shift (N M : ℕ) {a b c w₀ r : ℂ}
    (hb : 0 < b.re + N) (hcb : 0 < (c - b).re - N + M) (hr : r ∈ Complex.slitPlane)
    (hray : ∀ s : ℝ, 0 ≤ s → 1 - (w₀ - (s : ℂ) * r) ∈ Complex.slitPlane)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℝ, 0 ≤ s →
      ‖olverGaussHG a b c (w₀ - (s : ℂ) * r)‖ ≤
        C * ((1 + s) ^ (-a.re + ε) + (1 + s) ^ (-b.re + ε)) := by
  induction N generalizing a b c with
  | zero =>
    exact exists_norm_olverGaussHG_ray_le_zero M (by simpa using hb) (by simpa using hcb)
      hr hray hε
  | succ N ih =>
    obtain ⟨C₃, hC₃, hb3⟩ := ih (a := a) (b := b + 1) (c := c)
      (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
      (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith)
    obtain ⟨C₄, hC₄, hb4⟩ := ih (a := a + 1) (b := b + 1) (c := c + 1)
      (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
      (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith)
    let C : ℝ := C₃ + (‖a‖ + 1) * (‖w₀‖ + ‖r‖ + 1) * C₄
    refine ⟨C, by positivity, fun s hs ↦ ?_⟩
    let ws : ℂ := w₀ - (s : ℂ) * r
    let S : ℝ := (1 + s) ^ (-a.re + ε) + (1 + s) ^ (-b.re + ε)
    rw [olverGaussHG_shift_b a b c (hray s hs)]
    have hterm1 : ‖olverGaussHG a (b + 1) c ws‖ ≤ C₃ * S := by
      have h3_le := hb3 s hs
      simp only [add_re, one_re] at h3_le
      have hb_mon : (1 + s) ^ (-(b.re + 1) + ε) ≤ (1 + s) ^ (-b.re + ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact h3_le.trans (mul_le_mul_of_nonneg_left (by dsimp [S]; linarith) hC₃.le)
    have hterm2 :=
      norm_mul_ray_shifted_le a w₀ r (olverGaussHG (a + 1) (b + 1) (c + 1) ws) hs (hb4 s hs)
    exact (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by dsimp [C]; ring))

/-- **Global ray polynomial growth and decay bound** for Olver's regularized Gauss hypergeometric
function: for all parameters `a b c : ℂ`, every ray `s ↦ w₀ - s * r` (`s ≥ 0`) in the cut plane
`{w : ℂ | 1 - w ∈ Complex.slitPlane}` with direction `r ∈ Complex.slitPlane`, and every `ε > 0`,
there exists `C > 0` such that
`‖olverGaussHG a b c (w₀ - s * r)‖ ≤ C * ((1 + s) ^ (-a.re + ε) + (1 + s) ^ (-b.re + ε))` for all
`s ≥ 0`. -/
theorem exists_norm_olverGaussHG_ray_le (a b c : ℂ) {w₀ r : ℂ}
    (hr : r ∈ Complex.slitPlane)
    (hray : ∀ s : ℝ, 0 ≤ s → 1 - (w₀ - (s : ℂ) * r) ∈ Complex.slitPlane)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℝ, 0 ≤ s →
      ‖olverGaussHG a b c (w₀ - (s : ℂ) * r)‖ ≤
        C * ((1 + s) ^ (-a.re + ε) + (1 + s) ^ (-b.re + ε)) := by
  let N : ℕ := Nat.ceil (1 - b.re) + 1
  let M : ℕ := Nat.ceil (1 - (c - b - (N : ℂ)).re) + 1
  have hN_ge : 1 - b.re ≤ (Nat.ceil (1 - b.re) : ℝ) := Nat.le_ceil (1 - b.re)
  have hM_ge : 1 - (c - b - (N : ℂ)).re ≤ (Nat.ceil (1 - (c - b - (N : ℂ)).re) : ℝ) :=
    Nat.le_ceil (1 - (c - b - (N : ℂ)).re)
  have hb : 0 < b.re + (N : ℝ) := by dsimp [N]; push_cast; linarith
  have hcb : 0 < (c - b).re - (N : ℝ) + (M : ℝ) := by
    dsimp [M]; simp only [sub_re, natCast_re] at hM_ge ⊢; push_cast; linarith
  exact exists_norm_olverGaussHG_ray_le_shift N M hb hcb hr hray hε

/-- Specialization of `Complex.exists_norm_olverGaussHG_ray_le` to the Jacobi argument
`w = (1 - (z + s)) / 2` along horizontal rays `z + s` (`s ≥ 0`) with `z + 1 ∈ Complex.slitPlane`. -/
theorem exists_norm_olverGaussHG_half_one_sub_add_le (a b c : ℂ) {z : ℂ}
    (hz : z + 1 ∈ Complex.slitPlane) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℝ, 0 ≤ s →
      ‖olverGaussHG a b c ((1 - (z + (s : ℂ))) / 2)‖ ≤
        C * ((1 + s) ^ (-a.re + ε) + (1 + s) ^ (-b.re + ε)) := by
  let w₀ : ℂ := (1 - z) / 2
  have hw₀ : 1 - w₀ ∈ Complex.slitPlane := by
    have hrew : 1 - w₀ = ((1 / 2 : ℝ) : ℂ) * (z + 1) := by dsimp [w₀]; push_cast; ring
    rw [hrew, mem_slitPlane_iff]
    rw [mem_slitPlane_iff] at hz
    rcases hz with hre | him
    · left; simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; linarith
    · right; simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      exact mul_ne_zero (by norm_num) him
  have hr : (((1 / 2 : ℝ) : ℂ)) ∈ Complex.slitPlane := ofReal_mem_slitPlane.mpr (by norm_num)
  have hray : ∀ s : ℝ, 0 ≤ s →
      1 - (w₀ - (s : ℂ) * ((1 / 2 : ℝ) : ℂ)) ∈ Complex.slitPlane := fun s hs ↦
    one_sub_sub_mul_ofReal_mem_slitPlane hw₀ (by norm_num) hs
  obtain ⟨C, hC, hbound⟩ := exists_norm_olverGaussHG_ray_le a b c hr hray hε
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  have harg : (1 - (z + (s : ℂ))) / 2 = w₀ - (s : ℂ) * ((1 / 2 : ℝ) : ℂ) := by
    dsimp [w₀]; push_cast; ring
  rw [harg]
  exact hbound s hs

/-! ### 3. Sharpness at Logarithmic Resonance (`a = b = 1`, `c = 2`) -/

/-- Closed-form logarithmic evaluation along the negative real ray: for every `s > 0`,
`olverGaussHG 1 1 2 (-(s : ℂ)) = (Real.log (1 + s) / s : ℝ)`. -/
theorem olverGaussHG_one_one_two_neg_ofReal {s : ℝ} (hs : 0 < s) :
    olverGaussHG 1 1 2 (-(s : ℂ)) = (Real.log (1 + s) / s : ℝ) := by
  have hb : 0 < (1 : ℂ).re := by simp
  have hcb : 0 < ((2 : ℂ) - 1).re := by norm_num
  have hw : 1 - (-(s : ℂ)) ∈ Complex.slitPlane := by
    rw [show (1 : ℂ) - (-(s : ℂ)) = ((1 + s : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_mem_slitPlane.mpr (by linarith)
  rw [olverGaussHG_eq_euler_integral hb hcb hw, olverEulerIntegral_def]
  have hG : (Complex.Gamma 1 * Complex.Gamma (2 - 1))⁻¹ = 1 := by
    rw [show (2 : ℂ) - 1 = 1 by ring, Complex.Gamma_one]; norm_num
  rw [hG, one_mul]
  have hint_eq :
      (∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ ((1 : ℂ) - 1) * (1 - (t : ℂ)) ^ ((2 : ℂ) - 1 - 1) *
          (1 - (t : ℂ) * (-(s : ℂ))) ^ (-(1 : ℂ))) =
      ∫ t in (0 : ℝ)..1, (((1 + t * s)⁻¹ : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [sub_self, show (2 : ℂ) - 1 - 1 = 0 by ring, cpow_zero, cpow_zero, one_mul, one_mul,
      cpow_neg_one, show (1 : ℂ) - (t : ℂ) * (-(s : ℂ)) = ((1 + t * s : ℝ) : ℂ) by push_cast; ring,
      ofReal_inv]
  rw [hint_eq, intervalIntegral.integral_ofReal]
  congr 1
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.log (1 + x * s) / s) ((1 + t * s)⁻¹) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 + t * s := by nlinarith [ht.1]
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x * s) s t := by
      simpa using ((hasDerivAt_id t).mul_const s).const_add 1
    refine ((hlin.log hpos.ne').div_const s).congr_deriv ?_
    field_simp [hs.ne', hpos.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 + t * s)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_)
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (by nlinarith [ht.1] : 0 < 1 + t * s).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.log_one]

/-- At logarithmic resonance `(a, b, c) = (1, 1, 2)`,
`(1 + s) * ‖olverGaussHG 1 1 2 (-(s : ℂ))‖ → +∞` as `s → +∞`. -/
theorem tendsto_one_add_mul_norm_olverGaussHG_one_one_two_atTop :
    Tendsto (fun s : ℝ ↦ (1 + s) * ‖olverGaussHG 1 1 2 (-(s : ℂ))‖) atTop atTop := by
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 + s)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hlog_nn : 0 ≤ Real.log (1 + s) := Real.log_nonneg (by linarith)
  rw [olverGaussHG_one_one_two_neg_ofReal hs0, Complex.norm_of_nonneg (div_nonneg hlog_nn hs0.le)]
  calc Real.log (1 + s)
      = 1 * Real.log (1 + s) := (one_mul _).symm
    _ ≤ ((1 + s) / s) * Real.log (1 + s) :=
        mul_le_mul_of_nonneg_right ((one_le_div hs0).mpr (by linarith)) hlog_nn
    _ = (1 + s) * (Real.log (1 + s) / s) := by ring

/-- **Sharpness of the `+ ε` exponent slack at logarithmic resonance**: at `(a, b, c) = (1, 1, 2)`
(where `a.re = b.re = 1`), there is no constant `C : ℝ` such that
`‖olverGaussHG 1 1 2 (-(s : ℂ))‖ ≤ C * (1 + s) ^ (-1 : ℝ)` for all `s ≥ 0`. -/
theorem not_exists_norm_olverGaussHG_one_one_two_le_inv :
    ¬ ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖olverGaussHG 1 1 2 (-(s : ℂ))‖ ≤ C * (1 + s) ^ (-1 : ℝ) := by
  rintro ⟨C, hC⟩
  obtain ⟨s, hgt, hs⟩ :=
    ((tendsto_one_add_mul_norm_olverGaussHG_one_one_two_atTop.eventually_gt_atTop C).and
      (eventually_ge_atTop (0 : ℝ))).exists
  have h1s : 0 < 1 + s := by linarith
  have hle := mul_le_mul_of_nonneg_left (hC s hs) h1s.le
  have hrhs : (1 + s) * (C * (1 + s) ^ (-1 : ℝ)) = C := by
    rw [Real.rpow_neg_one, ← mul_assoc, mul_comm (1 + s) C, mul_assoc,
      mul_inv_cancel₀ h1s.ne', mul_one]
  rw [hrhs] at hle
  exact hgt.not_ge hle

end Complex
