module

public import PaperLib.Optimization.Control.DiskControlStratification

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Uniqueness of Regular Extremals Across Hyperbolic Disk-Control Singularities

This module builds on `PaperLib.Optimization.Control.DiskControlSingularity`,
`PaperLib.Optimization.Control.DiskControlBlowup`, and
`PaperLib.Optimization.Control.DiskControlStratification` to prove unconditional incoming and
outgoing uniqueness of maximized Hamiltonian extremals meeting a hyperbolic singular point
`z_* ∈ Σ_-`:

- For any `C^2` control-affine disk system on a finite-dimensional real normed space `E`, any
  hyperbolic singular point `z_* ∈ Σ_-`, and either sign `s ∈ {-1, 1}`, any two continuous curves
  `γ₁, γ₂` on `uIcc 0 t₁` (`s * t₁ < 0`) starting at `z_*` that stay outside `Σ` and solve
  `d/dt γ = X_{H^{max}}(γ)` on `uIoo 0 t₁` coincide identically on `uIcc 0 t₁`, without assuming
  existence of a limiting control as `t → 0`.
- Standard Cauchy–Lipschitz uniqueness off `Σ` (`eqOn_diskMaxHamiltonian_of_notMem_Icc`) is also
  exported for downstream unified-flow constructions.

## Main declarations

- `Dynamics.eqOn_diskMaxHamiltonian_of_notMem_Icc`: Cauchy–Lipschitz uniqueness for `X_{H^{max}}`
  on any compact interval staying outside `Σ`.
- `Dynamics.eqOn_of_hasDerivAt_diskMaxHamiltonian_hyperbolic`: unconditional uniqueness of
  incoming (`s = 1`) and outgoing (`s = -1`) regular extremals meeting `Σ_-`.
-/

@[expose] public section

open Filter Metric Set TauCeti
open scoped ContDiff NNReal Topology

noncomputable section

namespace Dynamics

/-! ### Singular-ODE Uniqueness Across `Σ_-` -/

section SingularUniqueness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Auxiliary barrier lemma for the singular slope differential inequality: if `Δw` is bounded on
`(0, τ₀]` and satisfies `τ * (2 * Δw τ * Δw' τ) + α * ((Δw τ)² - m²) < 0` wherever `|Δw τ| > m`,
then `|Δw τ| ≤ m` for all `τ ∈ (0, τ₀]`. -/
private lemma abs_le_of_singular_dissipation {τ₀ α m : ℝ} (hτ₀ : 0 < τ₀) (hα : 0 < α)
    (hm : 0 ≤ m) {Δw Δw' : ℝ → ℝ}
    (hΔw_d : ∀ τ ∈ Ioc 0 τ₀, HasDerivAt Δw (Δw' τ) τ)
    (hΔw_bd : ∃ B : ℝ, ∀ τ ∈ Ioc 0 τ₀, |Δw τ| ≤ B)
    (hdiss : ∀ τ ∈ Ioc 0 τ₀, m < |Δw τ| →
      τ * (2 * Δw τ * Δw' τ) + α * ((Δw τ) ^ 2 - m ^ 2) < 0) :
    ∀ τ ∈ Ioc 0 τ₀, |Δw τ| ≤ m := by
  obtain ⟨B, hB⟩ := hΔw_bd
  by_contra hnot
  push Not at hnot
  obtain ⟨τ₁, hτ₁, hgt⟩ := hnot
  let g : ℝ → ℝ := fun τ ↦ τ ^ α * ((Δw τ) ^ 2 - m ^ 2)
  have hg_pos : 0 < g τ₁ := by
    have hsq : m ^ 2 < (Δw τ₁) ^ 2 := by
      rw [← sq_abs (Δw τ₁)]; nlinarith [abs_nonneg (Δw τ₁)]
    exact mul_pos (Real.rpow_pos_of_pos hτ₁.1 α) (sub_pos.mpr hsq)
  have hg_zero : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun τ : ℝ ↦ τ ^ α) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα.ne'] using
        (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).continuousWithinAt.tendsto
    refine squeeze_zero_norm' (a := fun τ ↦ |τ ^ α| * (max B 0 ^ 2 + m ^ 2)) ?_
      (by simpa using hpow.abs.mul_const (max B 0 ^ 2 + m ^ 2))
    filter_upwards [Ioo_mem_nhdsGT hτ₀] with τ hτ
    have hBτ : |Δw τ| ≤ max B 0 := (hB τ ⟨hτ.1, hτ.2.le⟩).trans (le_max_left _ _)
    have hsq_le : (Δw τ) ^ 2 ≤ max B 0 ^ 2 := by
      rw [← sq_abs (Δw τ)]; nlinarith [abs_nonneg (Δw τ), le_max_right B 0]
    have hsub_le : |(Δw τ) ^ 2 - m ^ 2| ≤ max B 0 ^ 2 + m ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Δw τ), sq_nonneg m]
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left hsub_le (abs_nonneg _)
  obtain ⟨η, hη_pos, hη_lt, hη_small⟩ : ∃ η, 0 < η ∧ η < τ₁ ∧ g η < g τ₁ :=
    ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η from self_mem_nhdsWithin).and
      ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), η < τ₁ from nhdsWithin_le_nhds (Iio_mem_nhds hτ₁.1)).and
        (hg_zero.eventually (Iio_mem_nhds hg_pos)))).exists
  have hg_deriv : ∀ τ ∈ Ioc 0 τ₀, HasDerivAt g
      (τ ^ (α - 1) * (τ * (2 * Δw τ * Δw' τ) + α * ((Δw τ) ^ 2 - m ^ 2))) τ := fun τ hτ ↦ by
    have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ α) (α * τ ^ (α - 1)) τ :=
      Real.hasDerivAt_rpow_const (Or.inl hτ.1.ne')
    have hd2 : HasDerivAt (fun r : ℝ ↦ (Δw r) ^ 2 - m ^ 2) (2 * Δw τ * Δw' τ) τ :=
      (((hΔw_d τ hτ).pow 2).sub_const (m ^ 2)).congr_deriv (by ring)
    refine (hd1.mul hd2).congr_deriv ?_
    rw [show τ ^ α = τ ^ (α - 1) * τ by rw [← Real.rpow_add_one hτ.1.ne', sub_add_cancel]]; ring
  have hg_cont : ContinuousOn g (Icc η τ₁) := fun τ hτ ↦
    (hg_deriv τ ⟨hη_pos.trans_le hτ.1, hτ.2.trans hτ₁.2⟩).continuousAt.continuousWithinAt
  obtain ⟨τm, hτm_mem, hτm_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hη_lt.le) hg_cont
  have hτm_gt_η : η < τm := lt_of_le_of_ne hτm_mem.1 fun h ↦ by
    subst h
    have hge : g τ₁ ≤ g η := hτm_max (right_mem_Icc.mpr hη_lt.le)
    linarith
  have hτm_pos : 0 < τm := hη_pos.trans hτm_gt_η
  have hτm_Ioc : τm ∈ Ioc 0 τ₀ := ⟨hτm_pos, hτm_mem.2.trans hτ₁.2⟩
  have hg_τm_pos : 0 < g τm := hg_pos.trans_le (hτm_max (right_mem_Icc.mpr hη_lt.le))
  have hΔw_gt : m < |Δw τm| := by
    have hsub : 0 < (Δw τm) ^ 2 - m ^ 2 :=
      pos_of_mul_pos_right hg_τm_pos (Real.rpow_pos_of_pos hτm_pos α).le
    by_contra hle; push Not at hle
    have : (Δw τm) ^ 2 ≤ m ^ 2 := by rw [← sq_abs (Δw τm)]; nlinarith [abs_nonneg (Δw τm)]
    linarith
  have hg'_neg := mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hτm_pos (α - 1))
    (hdiss τm hτm_Ioc hΔw_gt)
  have hmax_deriv :
      0 ≤ τm ^ (α - 1) * (τm * (2 * Δw τm * Δw' τm) + α * ((Δw τm) ^ 2 - m ^ 2)) := by
    have hloc : IsLocalMaxOn g (Iic τm) τm := Filter.eventually_of_mem (Ioc_mem_nhdsLE hτm_gt_η)
      fun x hx ↦ hτm_max ⟨hx.1.le, hx.2.trans hτm_mem.2⟩
    have hneg_mem : (-1 : ℝ) ∈ posTangentConeAt (Iic τm) τm :=
      mem_posTangentConeAt_of_frequently_mem (Filter.Eventually.frequently
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
          change τm + t • (-1 : ℝ) ≤ τm
          simp only [smul_eq_mul, mul_neg, mul_one]; linarith [show 0 < t from ht]))
    have hle0 := hloc.hasFDerivWithinAt_nonpos
      ((hg_deriv τm hτm_Ioc).hasDerivWithinAt (s := Iic τm)).hasFDerivWithinAt hneg_mem
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, neg_one_mul] at hle0
    linarith
  linarith

/-- `1`-Lipschitz property of `w ↦ √(1 + w²)`. -/
private lemma sqrt_one_add_sq_lip (x y : ℝ) :
    |Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)| ≤ |x - y| := by
  have hsum_pos : 0 < Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2) :=
    add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  have hprod : (Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)) *
      (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2)) = (x - y) * (x + y) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ 1 + y ^ 2)]
  have habs_le : |x + y| ≤ Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2) := by
    have h1 : |x| ≤ Real.sqrt (1 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have h2 : |y| ≤ Real.sqrt (1 + y ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine le_of_mul_le_mul_right ?_ hsum_pos
  calc |Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)| *
        (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2))
      = |(Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)) *
          (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2))| := by
        rw [abs_mul, abs_of_pos hsum_pos]
    _ = |x - y| * |x + y| := by rw [hprod, abs_mul]
    _ ≤ |x - y| * (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2)) :=
        mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)

/-- Elementary algebraic contraction of the slope function `φ(w) = -R * w + s * h * √(1 + w²)`
for `s² = 1`: `(w₁ - w₂) * (φ w₁ - φ w₂) ≤ -(R - |h|) * (w₁ - w₂)²`. -/
private lemma slope_drift_contraction {R h s : ℝ} (hs : s ^ 2 = 1) (w₁ w₂ : ℝ) :
    (w₁ - w₂) * ((-R * w₁ + s * h * Real.sqrt (1 + w₁ ^ 2)) -
      (-R * w₂ + s * h * Real.sqrt (1 + w₂ ^ 2))) ≤ -(R - |h|) * (w₁ - w₂) ^ 2 := by
  have hs_abs : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  have hsqrt_lip : |Real.sqrt (1 + w₁ ^ 2) - Real.sqrt (1 + w₂ ^ 2)| ≤ |w₁ - w₂| :=
    sqrt_one_add_sq_lip w₁ w₂
  have hterm : (w₁ - w₂) * (s * h * (Real.sqrt (1 + w₁ ^ 2) - Real.sqrt (1 + w₂ ^ 2))) ≤
      |h| * (w₁ - w₂) ^ 2 := by
    calc (w₁ - w₂) * (s * h * (Real.sqrt (1 + w₁ ^ 2) - Real.sqrt (1 + w₂ ^ 2)))
        ≤ |(w₁ - w₂) * (s * h * (Real.sqrt (1 + w₁ ^ 2) - Real.sqrt (1 + w₂ ^ 2)))| :=
          le_abs_self _
      _ = |w₁ - w₂| * (|s| * |h| * |Real.sqrt (1 + w₁ ^ 2) - Real.sqrt (1 + w₂ ^ 2)|) := by
          simp only [abs_mul]
      _ ≤ |w₁ - w₂| * (1 * |h| * |w₁ - w₂|) := by rw [hs_abs]; gcongr
      _ = |h| * (w₁ - w₂) ^ 2 := by rw [one_mul, ← sq_abs (w₁ - w₂)]; ring
  have hident : (w₁ - w₂) * ((-R * w₁ + s * h * Real.sqrt (1 + w₁ ^ 2)) -
      (-R * w₂ + s * h * Real.sqrt (1 + w₂ ^ 2))) =
      -R * (w₁ - w₂) ^ 2 +
        (w₁ - w₂) * (s * h * (Real.sqrt (1 + w₁ ^ 2) - Real.sqrt (1 + w₂ ^ 2))) := by ring
  rw [hident]; linarith

/-- Express the unit maximizer `(H₁, H₂) / √(H₁² + H₂²)` in the orthonormal frame
`ν = (-a/R, -b/R)`, `νPerp = (b/R, -a/R)` when `(-s) * h_ν > 0` and `w = h_perp / h_ν`. -/
private lemma diskMaximizer_in_frame {ν₁ ν₂ H₁ H₂ s : ℝ} (hν : ν₁ ^ 2 + ν₂ ^ 2 = 1)
    (hs : s ^ 2 = 1) (hpos : 0 < (-s) * (ν₁ * H₁ + ν₂ * H₂)) :
    let hνVal := ν₁ * H₁ + ν₂ * H₂
    let hPerpVal := (-ν₂) * H₁ + ν₁ * H₂
    let w := hPerpVal / hνVal
    let u := diskMaximizer H₁ H₂
    u = (((-s) * ν₁ + (-s) * w * (-ν₂)) / Real.sqrt (1 + w ^ 2),
         ((-s) * ν₂ + (-s) * w * ν₁) / Real.sqrt (1 + w ^ 2)) ∧
    ν₁ * u.1 + ν₂ * u.2 = (-s) / Real.sqrt (1 + w ^ 2) ∧
    (-ν₂) * u.1 + ν₁ * u.2 = (-s) * w / Real.sqrt (1 + w ^ 2) := by
  intro hνVal hPerpVal w u
  have hs_abs : |-s| = 1 := by rw [abs_neg, ← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
  have hhν_ne : hνVal ≠ 0 := fun h0 ↦ by
    have hp : 0 < (-s) * hνVal := hpos
    rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
  have hH1 : H₁ = ν₁ * hνVal + (-ν₂) * hPerpVal := by
    have : ν₁ * hνVal + (-ν₂) * hPerpVal = (ν₁ ^ 2 + ν₂ ^ 2) * H₁ := by
      dsimp only [hνVal, hPerpVal]; ring
    rw [this, hν, one_mul]
  have hH2 : H₂ = ν₂ * hνVal + ν₁ * hPerpVal := by
    have : ν₂ * hνVal + ν₁ * hPerpVal = (ν₁ ^ 2 + ν₂ ^ 2) * H₂ := by
      dsimp only [hνVal, hPerpVal]; ring
    rw [this, hν, one_mul]
  have hnorm2 : H₁ ^ 2 + H₂ ^ 2 = hνVal ^ 2 * (1 + w ^ 2) := by
    have hsum : H₁ ^ 2 + H₂ ^ 2 = (ν₁ ^ 2 + ν₂ ^ 2) * (hνVal ^ 2 + hPerpVal ^ 2) := by
      rw [hH1, hH2]; ring
    rw [hsum, hν, one_mul]; dsimp only [w]; field_simp [hhν_ne]
  have habs_hν : |hνVal| = (-s) * hνVal := by
    have h1 : |(-s) * hνVal| = (-s) * hνVal := abs_of_pos hpos
    rwa [abs_mul, hs_abs, one_mul] at h1
  have hrad : Real.sqrt (H₁ ^ 2 + H₂ ^ 2) = ((-s) * hνVal) * Real.sqrt (1 + w ^ 2) := by
    rw [hnorm2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, habs_hν]
  have hsr_pos : 0 < Real.sqrt (1 + w ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hu_eq : u = (((-s) * ν₁ + (-s) * w * (-ν₂)) / Real.sqrt (1 + w ^ 2),
      ((-s) * ν₂ + (-s) * w * ν₁) / Real.sqrt (1 + w ^ 2)) := by
    ext
    · rw [show u.1 = H₁ / Real.sqrt (H₁ ^ 2 + H₂ ^ 2) from diskMaximizer_fst H₁ H₂, hrad, hH1]
      dsimp only [w]
      field_simp [hhν_ne, hsr_pos.ne', hs_ne]
      linear_combination (ν₁ * hνVal - ν₂ * hPerpVal) * hs
    · rw [show u.2 = H₂ / Real.sqrt (H₁ ^ 2 + H₂ ^ 2) from diskMaximizer_snd H₁ H₂, hrad, hH2]
      dsimp only [w]
      field_simp [hhν_ne, hsr_pos.ne', hs_ne]
      linear_combination (ν₂ * hνVal + ν₁ * hPerpVal) * hs
  refine ⟨hu_eq, ?_, ?_⟩
  · rw [congrArg Prod.fst hu_eq, congrArg Prod.snd hu_eq]
    dsimp only
    rw [show ν₁ * (((-s) * ν₁ + (-s) * w * (-ν₂)) / Real.sqrt (1 + w ^ 2)) +
        ν₂ * (((-s) * ν₂ + (-s) * w * ν₁) / Real.sqrt (1 + w ^ 2)) =
        (ν₁ * ((-s) * ν₁ + (-s) * w * (-ν₂)) + ν₂ * ((-s) * ν₂ + (-s) * w * ν₁)) /
          Real.sqrt (1 + w ^ 2) by ring]
    congr 1; linear_combination (-s) * hν
  · rw [congrArg Prod.fst hu_eq, congrArg Prod.snd hu_eq]
    dsimp only
    rw [show (-ν₂) * (((-s) * ν₁ + (-s) * w * (-ν₂)) / Real.sqrt (1 + w ^ 2)) +
        ν₁ * (((-s) * ν₂ + (-s) * w * ν₁) / Real.sqrt (1 + w ^ 2)) =
        ((-ν₂) * ((-s) * ν₁ + (-s) * w * (-ν₂)) + ν₁ * ((-s) * ν₂ + (-s) * w * ν₁)) /
          Real.sqrt (1 + w ^ 2) by ring]
    congr 1; linear_combination ((-s) * w) * hν

/-- Lipschitz estimate for the unit circle map `w ↦ ((-s) ν + (-s) w νPerp) / √(1 + w²)`. -/
private lemma norm_frameControl_sub_le {ν₁ ν₂ s : ℝ} (hν : ν₁ ^ 2 + ν₂ ^ 2 = 1) (hs : s ^ 2 = 1)
    (w₁ w₂ : ℝ) :
    |((-s) * ν₁ + (-s) * w₁ * (-ν₂)) / Real.sqrt (1 + w₁ ^ 2) -
      ((-s) * ν₁ + (-s) * w₂ * (-ν₂)) / Real.sqrt (1 + w₂ ^ 2)| ≤ 2 * |w₁ - w₂| ∧
    |((-s) * ν₂ + (-s) * w₁ * ν₁) / Real.sqrt (1 + w₁ ^ 2) -
      ((-s) * ν₂ + (-s) * w₂ * ν₁) / Real.sqrt (1 + w₂ ^ 2)| ≤ 2 * |w₁ - w₂| := by
  have hs_abs : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  have hν1 : |ν₁| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ν₂])).trans_eq Real.sqrt_one
  have hν2 : |ν₂| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ν₁])).trans_eq Real.sqrt_one
  have hinv_lip :
      |1 / Real.sqrt (1 + w₁ ^ 2) - 1 / Real.sqrt (1 + w₂ ^ 2)| ≤ |w₁ - w₂| := by
    have hs1 : 1 ≤ Real.sqrt (1 + w₁ ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg w₁])
    have hs2 : 1 ≤ Real.sqrt (1 + w₂ ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg w₂])
    have h12 : 1 ≤ Real.sqrt (1 + w₁ ^ 2) * Real.sqrt (1 + w₂ ^ 2) := by nlinarith
    have hdiff : 1 / Real.sqrt (1 + w₁ ^ 2) - 1 / Real.sqrt (1 + w₂ ^ 2) =
        (Real.sqrt (1 + w₂ ^ 2) - Real.sqrt (1 + w₁ ^ 2)) /
          (Real.sqrt (1 + w₁ ^ 2) * Real.sqrt (1 + w₂ ^ 2)) := by
      field_simp [(by linarith : Real.sqrt (1 + w₁ ^ 2) ≠ 0),
        (by linarith : Real.sqrt (1 + w₂ ^ 2) ≠ 0)]
    rw [hdiff, abs_div,
      abs_of_pos (by linarith : 0 < Real.sqrt (1 + w₁ ^ 2) * Real.sqrt (1 + w₂ ^ 2))]
    refine (div_le_self (abs_nonneg _) h12).trans ?_
    rw [abs_sub_comm]; exact sqrt_one_add_sq_lip w₁ w₂
  have hw_lip :
      |w₁ / Real.sqrt (1 + w₁ ^ 2) - w₂ / Real.sqrt (1 + w₂ ^ 2)| ≤ |w₁ - w₂| := by
    have hderiv : ∀ w : ℝ, HasDerivAt (fun x ↦ x / Real.sqrt (1 + x ^ 2))
        ((1 + w ^ 2) ^ (-(3 : ℝ) / 2)) w := fun w ↦ by
      have hpos : 0 < 1 + w ^ 2 := by positivity
      have hspos : 0 < Real.sqrt (1 + w ^ 2) := Real.sqrt_pos.mpr hpos
      have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
          (w / Real.sqrt (1 + w ^ 2)) w := by
        have hd := ((hasDerivAt_pow 2 w).const_add (1 : ℝ)).sqrt hpos.ne'
        refine hd.congr_deriv ?_; field_simp [hspos.ne']; ring
      refine ((hasDerivAt_id w).div hsq hspos.ne').congr_deriv ?_
      have hsq2 : Real.sqrt (1 + w ^ 2) ^ 2 = 1 + w ^ 2 := Real.sq_sqrt hpos.le
      have hpow3 : (1 + w ^ 2) ^ (-(3 : ℝ) / 2) =
          1 / ((1 + w ^ 2) * Real.sqrt (1 + w ^ 2)) := by
        rw [show (-(3 : ℝ) / 2 : ℝ) = -(1 + (1 / 2 : ℝ)) by norm_num, Real.rpow_neg hpos.le,
          Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
      rw [hpow3]; simp only [id_eq]; field_simp [hspos.ne', hpos.ne']; nlinarith [hsq2]
    have hbd : ∀ w : ℝ, ‖(1 + w ^ 2) ^ (-(3 : ℝ) / 2)‖ ≤ (1 : ℝ) := fun w ↦ by
      have hge1 : 1 ≤ 1 + w ^ 2 := by linarith [sq_nonneg w]
      have hpos : 0 < 1 + w ^ 2 := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x ↦ x / Real.sqrt (1 + x ^ 2))
      (f' := fun w ↦ (1 + w ^ 2) ^ (-(3 : ℝ) / 2)) (C := 1)
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) (fun x _ ↦ hbd x) convex_univ (mem_univ w₂)
      (mem_univ w₁)
    simpa [Real.norm_eq_abs] using hlip
  constructor
  · have heq : ((-s) * ν₁ + (-s) * w₁ * (-ν₂)) / Real.sqrt (1 + w₁ ^ 2) -
        ((-s) * ν₁ + (-s) * w₂ * (-ν₂)) / Real.sqrt (1 + w₂ ^ 2) =
        (-s) * ν₁ * (1 / Real.sqrt (1 + w₁ ^ 2) - 1 / Real.sqrt (1 + w₂ ^ 2)) +
        (-s) * (-ν₂) * (w₁ / Real.sqrt (1 + w₁ ^ 2) - w₂ / Real.sqrt (1 + w₂ ^ 2)) := by ring
    rw [heq]
    have ht := abs_add_le
      ((-s) * ν₁ * (1 / Real.sqrt (1 + w₁ ^ 2) - 1 / Real.sqrt (1 + w₂ ^ 2)))
      ((-s) * (-ν₂) * (w₁ / Real.sqrt (1 + w₁ ^ 2) - w₂ / Real.sqrt (1 + w₂ ^ 2)))
    simp only [abs_mul, abs_neg, hs_abs, one_mul] at ht
    nlinarith [ht, hν1, hν2, hinv_lip, hw_lip, abs_nonneg ν₁, abs_nonneg ν₂,
      abs_nonneg (1 / Real.sqrt (1 + w₁ ^ 2) - 1 / Real.sqrt (1 + w₂ ^ 2)),
      abs_nonneg (w₁ / Real.sqrt (1 + w₁ ^ 2) - w₂ / Real.sqrt (1 + w₂ ^ 2))]
  · have heq : ((-s) * ν₂ + (-s) * w₁ * ν₁) / Real.sqrt (1 + w₁ ^ 2) -
        ((-s) * ν₂ + (-s) * w₂ * ν₁) / Real.sqrt (1 + w₂ ^ 2) =
        (-s) * ν₂ * (1 / Real.sqrt (1 + w₁ ^ 2) - 1 / Real.sqrt (1 + w₂ ^ 2)) +
        (-s) * ν₁ * (w₁ / Real.sqrt (1 + w₁ ^ 2) - w₂ / Real.sqrt (1 + w₂ ^ 2)) := by ring
    rw [heq]
    have ht := abs_add_le
      ((-s) * ν₂ * (1 / Real.sqrt (1 + w₁ ^ 2) - 1 / Real.sqrt (1 + w₂ ^ 2)))
      ((-s) * ν₁ * (w₁ / Real.sqrt (1 + w₁ ^ 2) - w₂ / Real.sqrt (1 + w₂ ^ 2)))
    simp only [abs_mul, abs_neg, hs_abs, one_mul] at ht
    nlinarith [ht, hν1, hν2, hinv_lip, hw_lip, abs_nonneg ν₁, abs_nonneg ν₂,
      abs_nonneg (1 / Real.sqrt (1 + w₁ ^ 2) - 1 / Real.sqrt (1 + w₂ ^ 2)),
      abs_nonneg (w₁ / Real.sqrt (1 + w₁ ^ 2) - w₂ / Real.sqrt (1 + w₂ ^ 2))]

/-- Standard Cauchy–Lipschitz uniqueness for `X_{H^{max}}` on any compact interval `[a, b]`
staying inside `Prod.fst ⁻¹' U_E \ Σ`. -/
theorem eqOn_diskMaxHamiltonian_of_notMem_Icc {F₀ F₁ F₂ : E → E} {p0 a b : ℝ}
    {U_E : Set E} (hU_E : IsOpen U_E)
    (hF₀ : ContDiffOn ℝ 2 F₀ U_E) (hF₁ : ContDiffOn ℝ 2 F₁ U_E) (hF₂ : ContDiffOn ℝ 2 F₂ U_E)
    {γ₁ γ₂ : ℝ → E × StrongDual ℝ E} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (heq₀ : γ₁ t₀ = γ₂ t₀)
    (hγ₁_cont : ContinuousOn γ₁ (Icc a b)) (hγ₂_cont : ContinuousOn γ₂ (Icc a b))
    (hγ₁_U : ∀ t ∈ Icc a b, (γ₁ t).1 ∈ U_E)
    (hγ₁_off : ∀ t ∈ Icc a b, γ₁ t ∉ diskSingularLocus F₁ F₂)
    (hγ₁_ode : ∀ t ∈ Icc a b, HasDerivAt γ₁
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ₁ t)) t)
    (hγ₂_ode : ∀ t ∈ Icc a b, HasDerivAt γ₂
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ₂ t)) t) :
    EqOn γ₁ γ₂ (Icc a b) := by
  let Z := E × StrongDual ℝ E
  let v : Z → Z := strongDualCotangentSymplecticForm.hamiltonianVectorField
    (diskMaxHamiltonian F₀ F₁ F₂ p0)
  have hv_cd : ∀ z : Z, z.1 ∈ U_E → z ∉ diskSingularLocus F₁ F₂ → ContDiffAt ℝ 1 v z := by
    intro z hzU hzOff
    have hnotSig_open : IsOpen ((Prod.fst ⁻¹' U_E : Set Z) ∩ (diskSingularLocus F₁ F₂)ᶜ) := by
      have hHc (F : E → E) (hF : ContDiffOn ℝ 2 F U_E) :
          ContinuousOn (linearHamiltonian F) (Prod.fst ⁻¹' U_E) := fun w hw ↦
        (differentiableAt_linearHamiltonian
          (((hF.contDiffAt (hU_E.mem_nhds hw)).of_le (by norm_num)).differentiableAt
            one_ne_zero)).continuousAt.continuousWithinAt
      have hEq : (Prod.fst ⁻¹' U_E : Set Z) ∩ (diskSingularLocus F₁ F₂)ᶜ =
          (Prod.fst ⁻¹' U_E) ∩ (fun w : Z ↦ (linearHamiltonian F₁ w, linearHamiltonian F₂ w)) ⁻¹'
            ({(0 : ℝ × ℝ)}ᶜ) := by
        ext w
        simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_singleton_iff, Prod.ext_iff,
          Prod.fst_zero, Prod.snd_zero]
        rw [mem_diskSingularLocus_iff]
      rw [hEq]
      exact ((hHc F₁ hF₁).prodMk (hHc F₂ hF₂)).isOpen_inter_preimage
        (hU_E.preimage continuous_fst) isClosed_singleton.isOpen_compl
    have hev : v =ᶠ[𝓝 z] fun w ↦ diskExtremalField F₀ F₁ F₂ w
        (diskMaximizer (linearHamiltonian F₁ w) (linearHamiltonian F₂ w)) := by
      filter_upwards [hnotSig_open.mem_nhds ⟨hzU, hzOff⟩] with w hw
      exact hamiltonianVectorField_diskMaxHamiltonian_of_notMem hw.2
        (((hF₀.contDiffAt (hU_E.mem_nhds hw.1)).of_le (by norm_num)).differentiableAt one_ne_zero)
        (((hF₁.contDiffAt (hU_E.mem_nhds hw.1)).of_le (by norm_num)).differentiableAt one_ne_zero)
        (((hF₂.contDiffAt (hU_E.mem_nhds hw.1)).of_le (by norm_num)).differentiableAt one_ne_zero)
    have hH1 : ContDiffAt ℝ 1 (linearHamiltonian F₁) z :=
      contDiffAt_linearHamiltonian ((hF₁.contDiffAt (hU_E.mem_nhds hzU)).of_le (by norm_num))
    have hH2 : ContDiffAt ℝ 1 (linearHamiltonian F₂) z :=
      contDiffAt_linearHamiltonian ((hF₂.contDiffAt (hU_E.mem_nhds hzU)).of_le (by norm_num))
    have hr2 : (linearHamiltonian F₁ z) ^ 2 + (linearHamiltonian F₂ z) ^ 2 ≠ 0 := fun h0 ↦
      hzOff ⟨by nlinarith [sq_nonneg (linearHamiltonian F₁ z), sq_nonneg (linearHamiltonian F₂ z)],
        by nlinarith [sq_nonneg (linearHamiltonian F₁ z), sq_nonneg (linearHamiltonian F₂ z)]⟩
    have hr : ContDiffAt ℝ 1
        (fun w ↦ Real.sqrt ((linearHamiltonian F₁ w) ^ 2 + (linearHamiltonian F₂ w) ^ 2)) z :=
      ((hH1.pow 2).add (hH2.pow 2)).sqrt hr2
    have hr0 : Real.sqrt ((linearHamiltonian F₁ z) ^ 2 + (linearHamiltonian F₂ z) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hr2.symm)).ne'
    have hu : ContDiffAt ℝ 1
        (fun w ↦ diskMaximizer (linearHamiltonian F₁ w) (linearHamiltonian F₂ w)) z :=
      (hH1.div hr hr0).prodMk (hH2.div hr hr0)
    have hF0z := hF₀.contDiffAt (hU_E.mem_nhds hzU)
    have hF1z := hF₁.contDiffAt (hU_E.mem_nhds hzU)
    have hF2z := hF₂.contDiffAt (hU_E.mem_nhds hzU)
    have h11 : ((1 : ℕ∞) : ℕ∞ω) + 1 = (2 : ℕ∞ω) := by norm_num
    have hcd0 := (contDiffAt_diskExtremalField (n := 1) (h11.symm ▸ hF0z) (h11.symm ▸ hF1z)
      (h11.symm ▸ hF2z)).comp z (contDiffAt_id.prodMk hu)
    exact hcd0.congr_of_eventuallyEq hev
  -- Clopen argument on `Icc a b` for `S = {t ∈ Icc a b | γ₁ t = γ₂ t}`
  let S : Set (Icc a b) := {t | γ₁ t.1 = γ₂ t.1}
  have hS_closed : IsClosed S :=
    isClosed_eq (hγ₁_cont.comp_continuous continuous_subtype_val fun t ↦ t.2)
      (hγ₂_cont.comp_continuous continuous_subtype_val fun t ↦ t.2)
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro ⟨t, ht⟩ hEq
    obtain ⟨K, Uv, hUv, hLip⟩ :=
      (hv_cd (γ₁ t) (hγ₁_U t ht) (hγ₁_off t ht)).exists_lipschitzOnWith
    obtain ⟨δ, hδ_pos, hδ⟩ :
        ∃ δ > 0, ∀ s ∈ Icc a b, |s - t| < δ → γ₁ s ∈ Uv ∧ γ₂ s ∈ Uv := by
      have h1 : ∀ᶠ s in 𝓝[Icc a b] t, γ₁ s ∈ Uv :=
        (hγ₁_cont.continuousWithinAt ht).tendsto.eventually hUv
      have h2 : ∀ᶠ s in 𝓝[Icc a b] t, γ₂ s ∈ Uv := by
        have h := (hγ₂_cont.continuousWithinAt ht).tendsto
        rw [← hEq] at h; exact h.eventually hUv
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        (Metric.nhdsWithin_basis_ball (s := Icc a b) (x := t)).eventually_iff.mp (h1.and h2)
      exact ⟨δ, hδ_pos, fun s hs hst ↦ hδ ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hst, hs⟩⟩
    rw [Metric.mem_nhds_iff]
    refine ⟨δ, hδ_pos, fun ⟨s, hs⟩ hdist ↦ ?_⟩
    have hst : |s - t| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    rcases le_total t s with hts | hst_le
    · have hsub : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1 hs.2
      have hbd (r : ℝ) (hr : r ∈ Ico t s) : |r - t| < δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
        linarith [abs_of_nonneg (sub_nonneg.mpr hts), hr.2]
      exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ v) (s := fun _ ↦ Uv) (K := K)
        (fun _ _ ↦ hLip) (hγ₁_cont.mono hsub)
        (fun r hr ↦ (hγ₁_ode r (hsub ⟨hr.1, hr.2.le⟩)).hasDerivWithinAt)
        (fun r hr ↦ (hδ r (hsub ⟨hr.1, hr.2.le⟩) (hbd r hr)).1)
        (hγ₂_cont.mono hsub)
        (fun r hr ↦ (hγ₂_ode r (hsub ⟨hr.1, hr.2.le⟩)).hasDerivWithinAt)
        (fun r hr ↦ (hδ r (hsub ⟨hr.1, hr.2.le⟩) (hbd r hr)).2)
        hEq (right_mem_Icc.mpr hts)
    · have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
      have hbd (r : ℝ) (hr : r ∈ Ioc s t) : |r - t| < δ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hr.2)]
        linarith [abs_of_nonpos (sub_nonpos.mpr hst_le), hr.1]
      exact ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ v) (s := fun _ ↦ Uv) (K := K)
        (fun _ _ ↦ hLip) (hγ₁_cont.mono hsub)
        (fun r hr ↦ (hγ₁_ode r (hsub ⟨hr.1.le, hr.2⟩)).hasDerivWithinAt)
        (fun r hr ↦ (hδ r (hsub ⟨hr.1.le, hr.2⟩) (hbd r hr)).1)
        (hγ₂_cont.mono hsub)
        (fun r hr ↦ (hγ₂_ode r (hsub ⟨hr.1.le, hr.2⟩)).hasDerivWithinAt)
        (fun r hr ↦ (hδ r (hsub ⟨hr.1.le, hr.2⟩) (hbd r hr)).2)
        hEq (left_mem_Icc.mpr hst_le)
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hS_univ : S = univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨t₀, ht₀⟩, heq₀⟩
  intro t ht
  exact show (⟨t, ht⟩ : Icc a b) ∈ S by rw [hS_univ]; trivial

/-- Algebraic dissipation step for a singular slope difference `Δw` satisfying
`h_den * Δw' = drift_diff + pert + rem`. -/
private lemma singular_dissipation_step {R h0 s M_A τ h_den m w₁ w₂ dw' pert rem : ℝ}
    (hs : s ^ 2 = 1) (hgap : 0 < R - |h0|) (hM_A : 0 < M_A) (hτ : 0 < τ)
    (hh_pos : 0 < h_den) (hh_ub : h_den ≤ M_A * τ) (hm : 0 ≤ m) (hgt : m < |w₁ - w₂|)
    (hmul : h_den * dw' =
      ((-R * w₁ + s * h0 * Real.sqrt (1 + w₁ ^ 2)) -
        (-R * w₂ + s * h0 * Real.sqrt (1 + w₂ ^ 2))) + pert + rem)
    (hpert : |pert| ≤ ((R - |h0|) / 4) * |w₁ - w₂|)
    (hrem : |rem| ≤ ((R - |h0|) / 4) * m) :
    τ * (2 * (w₁ - w₂) * dw') + ((R - |h0|) / (4 * M_A)) * ((w₁ - w₂) ^ 2 - m ^ 2) < 0 := by
  have hcontr := slope_drift_contraction (R := R) (h := h0) hs w₁ w₂
  have hprod_le : h_den * ((w₁ - w₂) * dw') ≤ -(R - |h0|) / 2 * (w₁ - w₂) ^ 2 := by
    have h1_eq : h_den * ((w₁ - w₂) * dw') = (w₁ - w₂) * (h_den * dw') := by ring
    rw [h1_eq, hmul, mul_add, mul_add]
    have h2_le : (w₁ - w₂) * pert ≤ ((R - |h0|) / 4) * (w₁ - w₂) ^ 2 := by
      calc (w₁ - w₂) * pert ≤ |(w₁ - w₂) * pert| := le_abs_self _
        _ = |w₁ - w₂| * |pert| := abs_mul _ _
        _ ≤ |w₁ - w₂| * (((R - |h0|) / 4) * |w₁ - w₂|) :=
            mul_le_mul_of_nonneg_left hpert (abs_nonneg _)
        _ = ((R - |h0|) / 4) * (w₁ - w₂) ^ 2 := by rw [← sq_abs (w₁ - w₂)]; ring
    have h3_le : (w₁ - w₂) * rem ≤ ((R - |h0|) / 4) * (w₁ - w₂) ^ 2 := by
      calc (w₁ - w₂) * rem ≤ |(w₁ - w₂) * rem| := le_abs_self _
        _ = |w₁ - w₂| * |rem| := abs_mul _ _
        _ ≤ |w₁ - w₂| * (((R - |h0|) / 4) * m) := mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
        _ ≤ ((R - |h0|) / 4) * (w₁ - w₂) ^ 2 := by
            rw [← sq_abs (w₁ - w₂)]
            have h1 : |w₁ - w₂| * (((R - |h0|) / 4) * m) ≤
                |w₁ - w₂| * (((R - |h0|) / 4) * |w₁ - w₂|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hgt.le (by positivity)) (abs_nonneg _)
            linarith [show |w₁ - w₂| * (((R - |h0|) / 4) * |w₁ - w₂|) =
              ((R - |h0|) / 4) * |w₁ - w₂| ^ 2 by ring]
    linarith [hcontr, h2_le, h3_le]
  have hpos_sq : 0 < (w₁ - w₂) ^ 2 := by
    have : 0 < |w₁ - w₂| := lt_of_le_of_lt hm hgt
    rw [← sq_abs (w₁ - w₂)]; positivity
  have hdiv_le : τ * (2 * (w₁ - w₂) * dw') ≤ -((R - |h0|) / M_A) * (w₁ - w₂) ^ 2 := by
    have hstep : 2 * (w₁ - w₂) * dw' ≤ -((R - |h0|) / h_den) * (w₁ - w₂) ^ 2 := by
      rw [show -((R - |h0|) / h_den) * (w₁ - w₂) ^ 2 = (-(R - |h0|) * (w₁ - w₂) ^ 2) / h_den by
        ring, le_div_iff₀ hh_pos]
      linarith
    have hinv : 1 / (M_A * τ) ≤ 1 / h_den := one_div_le_one_div_of_le hh_pos hh_ub
    calc τ * (2 * (w₁ - w₂) * dw')
        ≤ τ * (-((R - |h0|) / h_den) * (w₁ - w₂) ^ 2) := mul_le_mul_of_nonneg_left hstep hτ.le
      _ = -(τ * (R - |h0|) * (w₁ - w₂) ^ 2) * (1 / h_den) := by ring
      _ ≤ -(τ * (R - |h0|) * (w₁ - w₂) ^ 2) * (1 / (M_A * τ)) := by
          have hnn : 0 ≤ τ * (R - |h0|) * (w₁ - w₂) ^ 2 := by positivity
          nlinarith
      _ = -((R - |h0|) / M_A) * (w₁ - w₂) ^ 2 := by field_simp [hτ.ne', hM_A.ne']
  have hα_lt : ((R - |h0|) / (4 * M_A)) * ((w₁ - w₂) ^ 2 - m ^ 2) ≤
      ((R - |h0|) / (4 * M_A)) * (w₁ - w₂) ^ 2 :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg m)) (by positivity)
  have hstrict : -((R - |h0|) / M_A) * (w₁ - w₂) ^ 2 +
      ((R - |h0|) / (4 * M_A)) * (w₁ - w₂) ^ 2 < 0 := by
    have hcoeff : 0 < 3 * (R - |h0|) / (4 * M_A) := by positivity
    have heq : -((R - |h0|) / M_A) * (w₁ - w₂) ^ 2 +
        ((R - |h0|) / (4 * M_A)) * (w₁ - w₂) ^ 2 =
        -(3 * (R - |h0|) / (4 * M_A)) * (w₁ - w₂) ^ 2 := by ring
    rw [heq]; nlinarith
  linarith

/-- Perturbation bound `|(R - A) * (w₁ - w₂) + s * (H - h0) * (√(1 + w₁²) - √(1 + w₂²))| ≤
((R - |h0|) / 4) * |w₁ - w₂|` when `|A - R|, |H - h0| ≤ (R - |h0|) / 8`. -/
private lemma singular_pert_le {R h0 s A H w₁ w₂ : ℝ} (hs : s ^ 2 = 1)
    (hA : |A - R| ≤ (R - |h0|) / 8) (hH : |H - h0| ≤ (R - |h0|) / 8) :
    |(R - A) * (w₁ - w₂) + s * (H - h0) * (Real.sqrt (1 + w₁ ^ 2) - Real.sqrt (1 + w₂ ^ 2))| ≤
      ((R - |h0|) / 4) * |w₁ - w₂| := by
  have hs1 : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  have h1 : |R - A| ≤ (R - |h0|) / 8 := by rw [abs_sub_comm]; exact hA
  have hgap_nn : 0 ≤ (R - |h0|) / 8 := (abs_nonneg _).trans hA
  have hterm1 : |(R - A) * (w₁ - w₂)| ≤ ((R - |h0|) / 8) * |w₁ - w₂| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hterm2 : |s * (H - h0) * (Real.sqrt (1 + w₁ ^ 2) - Real.sqrt (1 + w₂ ^ 2))| ≤
      ((R - |h0|) / 8) * |w₁ - w₂| := by
    rw [abs_mul, abs_mul, hs1, one_mul]
    exact mul_le_mul hH (sqrt_one_add_sq_lip w₁ w₂) (abs_nonneg _) hgap_nn
  have htri := abs_add_le ((R - A) * (w₁ - w₂))
    (s * (H - h0) * (Real.sqrt (1 + w₁ ^ 2) - Real.sqrt (1 + w₂ ^ 2)))
  linarith

/-- Integral/MVT distance bound on `[0, τ₀]` for a continuous curve with bounded derivative on
`(0, τ₀]`: if `f 0 = 0` and `‖f' r‖ ≤ M` on `(0, τ₀]`, then `‖f τ‖ ≤ M * τ`. -/
private lemma norm_le_mul_of_hasDerivAt_Ioc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ₀ M : ℝ} {f f' : ℝ → F}
    (hf_cont : ContinuousOn f (Icc 0 τ₀)) (hf0 : f 0 = 0)
    (hf_d : ∀ r ∈ Ioc 0 τ₀, HasDerivAt f (f' r) r) (hf_bd : ∀ r ∈ Ioc 0 τ₀, ‖f' r‖ ≤ M) :
    ∀ τ ∈ Icc 0 τ₀, ‖f τ‖ ≤ M * τ := fun τ hτ ↦ by
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · simp [hf0]
  · have hcont : ContinuousOn f (Icc 0 τ) := hf_cont.mono (Icc_subset_Icc_right hτ.2)
    have hstep : ∀ ε ∈ Ioo 0 τ, ‖f τ - f ε‖ ≤ M * (τ - ε) := fun ε hε ↦ by
      have hsub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
        (s := Icc ε τ)
        (fun r hr ↦ (hf_d r ⟨hε.1.trans_le hr.1, hr.2.trans hτ.2⟩).hasDerivWithinAt)
        (fun r hr ↦ hf_bd r ⟨hε.1.trans_le hr.1, hr.2.trans hτ.2⟩)
        (convex_Icc ε τ) (left_mem_Icc.mpr hε.2.le) (right_mem_Icc.mpr hε.2.le)
      simpa [abs_of_pos (sub_pos.mpr hε.2)] using hsub
    have hle_f : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 τ] 0 := nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hτ_pos) fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
    have hlim_l : Tendsto (fun ε ↦ ‖f τ - f ε‖) (𝓝[>] 0) (𝓝 ‖f τ‖) := by
      have hc0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
        simpa [hf0] using (hcont.continuousWithinAt (left_mem_Icc.mpr hτ_pos.le)).tendsto.mono_left
          hle_f
      simpa using (tendsto_const_nhds.sub hc0).norm
    have hlim_r : Tendsto (fun ε : ℝ ↦ M * (τ - ε)) (𝓝[>] 0) (𝓝 (M * τ)) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub hid)
    exact le_of_tendsto_of_tendsto hlim_l hlim_r
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hτ_pos) hstep)

/-- Local hyperbolic orthonormal frame and Lipschitz neighborhood around `zStar ∈ Σ_-`. -/
private lemma exists_hyperbolicFrame_ball {F₀ F₁ F₂ : E → E} {s : ℝ} (hs : s ^ 2 = 1)
    {zStar : E × StrongDual ℝ E} (hzStar : zStar ∈ diskHyperbolicLocus F₀ F₁ F₂)
    {U_E : Set E} (hU_E : IsOpen U_E) (hzStar_E : zStar.1 ∈ U_E)
    (hF₀ : ContDiffOn ℝ 2 F₀ U_E) (hF₁ : ContDiffOn ℝ 2 F₁ U_E) (hF₂ : ContDiffOn ℝ 2 F₂ U_E) :
    let Z := E × StrongDual ℝ E
    let H₁ : Z → ℝ := linearHamiltonian F₁
    let H₂ : Z → ℝ := linearHamiltonian F₂
    let H₀₁ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀) H₁
    let H₀₂ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀) H₂
    let H₁₂ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket H₁ H₂
    let X0 : Z → Z := fun z ↦
      strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) z
    let X1 : Z → Z := fun z ↦
      strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₁) z
    let X2 : Z → Z := fun z ↦
      strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₂) z
    ∃ (R h0 ν₁ ν₂ wStar c₀ M_A M_w M_X rB : ℝ)
      (K_Aν K_Aperp K_12 K_hν K_X0 K_X1 K_X2 : ℝ≥0),
      let hν : Z → ℝ := fun z ↦ ν₁ * H₁ z + ν₂ * H₂ z
      let A_ν : Z → ℝ := fun z ↦ ν₁ * (-H₀₁ z) + ν₂ * (-H₀₂ z)
      let A_perp : Z → ℝ := fun z ↦ (-ν₂) * (-H₀₁ z) + ν₁ * (-H₀₂ z)
      (0 < R ∧ 0 < R - |h0| ∧ h0 = H₁₂ zStar ∧ ν₁ ^ 2 + ν₂ ^ 2 = 1 ∧
        A_ν zStar = R ∧ A_perp zStar = 0 ∧ -R * wStar + s * h0 * Real.sqrt (1 + wStar ^ 2) = 0) ∧
      (0 < c₀ ∧ 0 < M_A ∧ 0 < M_w ∧ M_w * c₀ = 2 * M_A ∧ 0 < M_X ∧ 0 < rB) ∧
      (LipschitzOnWith K_Aν A_ν (ball zStar rB) ∧
        LipschitzOnWith K_Aperp A_perp (ball zStar rB) ∧
        LipschitzOnWith K_12 H₁₂ (ball zStar rB) ∧
        LipschitzOnWith K_hν hν (ball zStar rB) ∧
        LipschitzOnWith K_X0 X0 (ball zStar rB) ∧
        LipschitzOnWith K_X1 X1 (ball zStar rB) ∧
        LipschitzOnWith K_X2 X2 (ball zStar rB)) ∧
      (∀ z ∈ ball zStar rB,
        z.1 ∈ U_E ∧ c₀ ≤ A_ν z - |H₁₂ z| ∧ |A_ν z| + |H₁₂ z| ≤ M_A ∧
        |A_perp z| + |H₁₂ z| ≤ M_A ∧ |A_ν z - R| ≤ (R - |h0|) / 8 ∧
        |H₁₂ z - h0| ≤ (R - |h0|) / 8 ∧ ‖X0 z‖ + ‖X1 z‖ + ‖X2 z‖ ≤ M_X) := by
  dsimp only
  let Z := E × StrongDual ℝ E
  let H₁ : Z → ℝ := linearHamiltonian F₁
  let H₂ : Z → ℝ := linearHamiltonian F₂
  let H₀₁ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀) H₁
  let H₀₂ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀) H₂
  let H₁₂ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket H₁ H₂
  set a0 := H₀₁ zStar; set b0 := H₀₂ zStar; set h0 := H₁₂ zStar
  have hR2 : 0 < a0 ^ 2 + b0 ^ 2 := by have := hzStar.2; nlinarith [sq_nonneg h0]
  set R := Real.sqrt (a0 ^ 2 + b0 ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr hR2
  have hhR : |h0| < R := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg h0) hzStar.2
  have hgap : 0 < R - |h0| := sub_pos.mpr hhR
  have hR2_h2 : 0 < R ^ 2 - h0 ^ 2 := by rw [Real.sq_sqrt hR2.le]; linarith [hzStar.2]
  set ν₁ := -a0 / R; set ν₂ := -b0 / R
  have hν_norm : ν₁ ^ 2 + ν₂ ^ 2 = 1 := by
    simp only [ν₁, ν₂, div_pow, neg_sq, ← add_div]
    rw [Real.sq_sqrt hR2.le, div_self hR2.ne']
  have hν_a : ν₁ * (-a0) + ν₂ * (-b0) = R := by
    simp only [ν₁, ν₂]; field_simp [hR.ne']; rw [Real.sq_sqrt hR2.le]
  have hν_perp_a : (-ν₂) * (-a0) + ν₁ * (-b0) = 0 := by simp only [ν₁, ν₂]; ring
  set wStar : ℝ := s * h0 / Real.sqrt (R ^ 2 - h0 ^ 2)
  have hwStar_root : -R * wStar + s * h0 * Real.sqrt (1 + wStar ^ 2) = 0 := by
    have h1w : 1 + wStar ^ 2 = R ^ 2 / (R ^ 2 - h0 ^ 2) := by
      dsimp only [wStar]; rw [div_pow, mul_pow, hs, one_mul, Real.sq_sqrt hR2_h2.le]
      field_simp [hR2_h2.ne']; ring
    have hsr : Real.sqrt (1 + wStar ^ 2) = R / Real.sqrt (R ^ 2 - h0 ^ 2) := by
      rw [h1w, Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR.le]
    rw [hsr]; dsimp only [wStar]; ring
  let hν : Z → ℝ := fun z ↦ ν₁ * H₁ z + ν₂ * H₂ z
  let A_ν : Z → ℝ := fun z ↦ ν₁ * (-H₀₁ z) + ν₂ * (-H₀₂ z)
  let A_perp : Z → ℝ := fun z ↦ (-ν₂) * (-H₀₁ z) + ν₁ * (-H₀₂ z)
  have h11 : ((1 : ℕ∞) : ℕ∞ω) + 1 = (2 : ℕ∞ω) := by norm_num
  have hF0_at : ContDiffAt ℝ 2 F₀ zStar.1 := hF₀.contDiffAt (hU_E.mem_nhds hzStar_E)
  have hF1_at : ContDiffAt ℝ 2 F₁ zStar.1 := hF₁.contDiffAt (hU_E.mem_nhds hzStar_E)
  have hF2_at : ContDiffAt ℝ 2 F₂ zStar.1 := hF₂.contDiffAt (hU_E.mem_nhds hzStar_E)
  have hF0_11 : ContDiffAt ℝ (((1 : ℕ∞) : ℕ∞ω) + 1) F₀ zStar.1 := h11.symm ▸ hF0_at
  have hF1_11 : ContDiffAt ℝ (((1 : ℕ∞) : ℕ∞ω) + 1) F₁ zStar.1 := h11.symm ▸ hF1_at
  have hF2_11 : ContDiffAt ℝ (((1 : ℕ∞) : ℕ∞ω) + 1) F₂ zStar.1 := h11.symm ▸ hF2_at
  have h01_cd : ContDiffAt ℝ 1 H₀₁ zStar :=
    contDiffAt_poissonBracket_linearHamiltonian (n := 1) hF0_11 hF1_11
  have h02_cd : ContDiffAt ℝ 1 H₀₂ zStar :=
    contDiffAt_poissonBracket_linearHamiltonian (n := 1) hF0_11 hF2_11
  have h12_cd : ContDiffAt ℝ 1 H₁₂ zStar :=
    contDiffAt_poissonBracket_linearHamiltonian (n := 1) hF1_11 hF2_11
  have hAν_cd : ContDiffAt ℝ 1 A_ν zStar :=
    (contDiffAt_const.mul h01_cd.neg).add (contDiffAt_const.mul h02_cd.neg)
  have hAperp_cd : ContDiffAt ℝ 1 A_perp zStar :=
    (contDiffAt_const.mul h01_cd.neg).add (contDiffAt_const.mul h02_cd.neg)
  have hhν_cd : ContDiffAt ℝ 2 hν zStar :=
    (contDiffAt_const.mul (contDiffAt_linearHamiltonian hF1_at)).add
      (contDiffAt_const.mul (contDiffAt_linearHamiltonian hF2_at))
  let X0 := fun z : Z ↦
    strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) z
  let X1 := fun z : Z ↦
    strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₁) z
  let X2 := fun z : Z ↦
    strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₂) z
  have hX0_cd : ContDiffAt ℝ 1 X0 zStar :=
    ((contDiffAt_diskExtremalField (n := 1) hF0_11 hF1_11 hF2_11).comp zStar
      (contDiffAt_id.prodMk (contDiffAt_const (c := (0, 0))))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [X0, diskExtremalField_def])
  have hX1_cd : ContDiffAt ℝ 1 X1 zStar :=
    (((contDiffAt_diskExtremalField (n := 1) hF0_11 hF1_11 hF2_11).comp zStar
      (contDiffAt_id.prodMk (contDiffAt_const (c := (1, 0))))).sub hX0_cd).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [X0, X1, diskExtremalField_def])
  have hX2_cd : ContDiffAt ℝ 1 X2 zStar :=
    (((contDiffAt_diskExtremalField (n := 1) hF0_11 hF1_11 hF2_11).comp zStar
      (contDiffAt_id.prodMk (contDiffAt_const (c := (0, 1))))).sub hX0_cd).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [X0, X2, diskExtremalField_def])
  obtain ⟨K_Aν, s_Aν, hs_Aν, hLip_Aν⟩ := hAν_cd.exists_lipschitzOnWith
  obtain ⟨K_Aperp, s_Aperp, hs_Aperp, hLip_Aperp⟩ := hAperp_cd.exists_lipschitzOnWith
  obtain ⟨K_12, s_12, hs_12, hLip_12⟩ := h12_cd.exists_lipschitzOnWith
  obtain ⟨K_hν, s_hν, hs_hν, hLip_hν⟩ := (hhν_cd.of_le (by norm_num)).exists_lipschitzOnWith
  obtain ⟨K_X0, s_X0, hs_X0, hLip_X0⟩ := hX0_cd.exists_lipschitzOnWith
  obtain ⟨K_X1, s_X1, hs_X1, hLip_X1⟩ := hX1_cd.exists_lipschitzOnWith
  obtain ⟨K_X2, s_X2, hs_X2, hLip_X2⟩ := hX2_cd.exists_lipschitzOnWith
  set c₀ := (R - |h0|) / 2; have hc₀_pos : 0 < c₀ := by positivity
  set M_A := R + |h0| + 1; have hM_A_pos : 0 < M_A := by positivity
  set M_w := 2 * M_A / c₀; have hM_w_pos : 0 < M_w := by positivity
  set M_X := ‖X0 zStar‖ + ‖X1 zStar‖ + ‖X2 zStar‖ + 3; have hM_X_pos : 0 < M_X := by positivity
  have hball_ev : ∀ᶠ z : Z in 𝓝 zStar,
      (z ∈ s_Aν ∧ z ∈ s_Aperp ∧ z ∈ s_12 ∧ z ∈ s_hν) ∧
      (z ∈ s_X0 ∧ z ∈ s_X1 ∧ z ∈ s_X2 ∧ z.1 ∈ U_E) ∧
      (c₀ ≤ A_ν z - |H₁₂ z| ∧ |A_ν z| + |H₁₂ z| ≤ M_A ∧ |A_perp z| + |H₁₂ z| ≤ M_A) ∧
      (|A_ν z - R| ≤ (R - |h0|) / 8 ∧ |H₁₂ z - h0| ≤ (R - |h0|) / 8 ∧
        ‖X0 z‖ + ‖X1 z‖ + ‖X2 z‖ ≤ M_X) := by
    have h1 := (hAν_cd.continuousAt.sub h12_cd.continuousAt.abs).eventually (Ioi_mem_nhds
      (by change c₀ < A_ν zStar - |h0|
          rw [show A_ν zStar = R from hν_a]; dsimp only [c₀]; linarith))
    have h2 := (hAν_cd.continuousAt.abs.add h12_cd.continuousAt.abs).eventually (Iio_mem_nhds
      (by change |A_ν zStar| + |h0| < M_A
          rw [show A_ν zStar = R from hν_a, abs_of_pos hR]; dsimp only [M_A]; linarith))
    have h3 := (hAperp_cd.continuousAt.abs.add h12_cd.continuousAt.abs).eventually (Iio_mem_nhds
      (by change |A_perp zStar| + |h0| < M_A
          rw [show A_perp zStar = 0 from hν_perp_a, abs_zero, zero_add]
          dsimp only [M_A]; linarith))
    have h4 := (hAν_cd.continuousAt.sub continuousAt_const).abs.eventually (Iio_mem_nhds
      (by change |A_ν zStar - R| < (R - |h0|) / 8
          rw [show A_ν zStar = R from hν_a, sub_self, abs_zero]; linarith))
    have h5 := (h12_cd.continuousAt.sub continuousAt_const).abs.eventually (Iio_mem_nhds
      (by change |h0 - h0| < (R - |h0|) / 8; rw [sub_self, abs_zero]; linarith))
    have h6 := ((hX0_cd.continuousAt.norm.add hX1_cd.continuousAt.norm).add
      hX2_cd.continuousAt.norm).eventually (Iio_mem_nhds
      (by change ‖X0 zStar‖ + ‖X1 zStar‖ + ‖X2 zStar‖ < M_X; dsimp only [M_X]; linarith))
    filter_upwards [hs_Aν, hs_Aperp, hs_12, hs_hν, hs_X0, hs_X1, hs_X2,
      continuousAt_fst.eventually (hU_E.mem_nhds hzStar_E), h1, h2, h3, h4, h5, h6]
      with z a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    exact ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8⟩, ⟨a9.le, a10.le, a11.le⟩, ⟨a12.le, a13.le, a14.le⟩⟩
  obtain ⟨rB, hrB_pos, hrB⟩ := Metric.mem_nhds_iff.mp hball_ev
  refine ⟨R, h0, ν₁, ν₂, wStar, c₀, M_A, M_w, M_X, rB, K_Aν, K_Aperp, K_12, K_hν, K_X0, K_X1, K_X2,
    ⟨hR, hgap, rfl, hν_norm, hν_a, hν_perp_a, hwStar_root⟩,
    ⟨hc₀_pos, hM_A_pos, hM_w_pos, by dsimp only [M_w]; field_simp [hc₀_pos.ne'], hM_X_pos, hrB_pos⟩,
    ⟨hLip_Aν.mono fun _ hz ↦ (hrB hz).1.1, hLip_Aperp.mono fun _ hz ↦ (hrB hz).1.2.1,
      hLip_12.mono fun _ hz ↦ (hrB hz).1.2.2.1, hLip_hν.mono fun _ hz ↦ (hrB hz).1.2.2.2,
      hLip_X0.mono fun _ hz ↦ (hrB hz).2.1.1, hLip_X1.mono fun _ hz ↦ (hrB hz).2.1.2.1,
      hLip_X2.mono fun _ hz ↦ (hrB hz).2.1.2.2.1⟩,
    fun z hz ↦ ⟨(hrB hz).2.1.2.2.2, (hrB hz).2.2.1.1, (hrB hz).2.2.1.2.1, (hrB hz).2.2.1.2.2,
      (hrB hz).2.2.2.1, (hrB hz).2.2.2.2.1, (hrB hz).2.2.2.2.2⟩⟩

/-- Single-curve derivative, lower/upper frame-component, and slope-ODE estimates for a rescaled
regular extremal `η(τ) = γ((-s) * τ)` staying inside the hyperbolic ball `ball zStar rB`. -/
private lemma hyperbolic_rescaled_curve_estimates {F₀ F₁ F₂ : E → E} {p0 s t₁ : ℝ}
    (hs : s ^ 2 = 1) {zStar : E × StrongDual ℝ E} (hzStar : zStar ∈ diskHyperbolicLocus F₀ F₁ F₂)
    {U_E : Set E} (hU_E : IsOpen U_E)
    (hF₀ : ContDiffOn ℝ 2 F₀ U_E) (hF₁ : ContDiffOn ℝ 2 F₁ U_E) (hF₂ : ContDiffOn ℝ 2 F₂ U_E)
    {ν₁ ν₂ c₀ M_A M_w M_X rB τ₀ τ_end : ℝ}
    (hν_norm : ν₁ ^ 2 + ν₂ ^ 2 = 1) (hc₀_pos : 0 < c₀) (hM_A_pos : 0 < M_A)
    (hM_w_pos : 0 < M_w) (hMw_c0 : M_w * c₀ = 2 * M_A) (hτ₀_lt_end : τ₀ < τ_end)
    (hmap_Ioo : MapsTo (fun τ : ℝ ↦ (-s) * τ) (Ioo 0 τ_end) (uIoo 0 t₁))
    (hrB : ∀ z ∈ ball zStar rB,
      z.1 ∈ U_E ∧
      c₀ ≤ (ν₁ * (-strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀)
          (linearHamiltonian F₁) z) +
        ν₂ * (-strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀)
          (linearHamiltonian F₂) z)) -
        |strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) z| ∧
      |ν₁ * (-strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀)
          (linearHamiltonian F₁) z) +
        ν₂ * (-strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀)
          (linearHamiltonian F₂) z)| +
        |strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) z| ≤ M_A ∧
      |(-ν₂) * (-strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀)
          (linearHamiltonian F₁) z) +
        ν₁ * (-strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀)
          (linearHamiltonian F₂) z)| +
        |strongDualCotangentSymplecticForm.poissonBracket
          (linearHamiltonian F₁) (linearHamiltonian F₂) z| ≤ M_A ∧
      ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) z‖ +
      ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₁) z‖ +
      ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₂) z‖ ≤ M_X)
    {γ : ℝ → E × StrongDual ℝ E}
    (hη_cont : ContinuousOn (fun τ ↦ γ ((-s) * τ)) (Icc 0 τ_end)) (hγ0 : γ 0 = zStar)
    (hγ_off : ∀ t ∈ uIoo 0 t₁, γ t ∉ diskSingularLocus F₁ F₂)
    (hγ_ode : ∀ t ∈ uIoo 0 t₁, HasDerivAt γ
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ t)) t)
    (hη_ball : ∀ τ ∈ Icc 0 τ₀, γ ((-s) * τ) ∈ ball zStar rB) :
    let Z := E × StrongDual ℝ E
    let H₁ : Z → ℝ := linearHamiltonian F₁
    let H₂ : Z → ℝ := linearHamiltonian F₂
    let H₀₁ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀) H₁
    let H₀₂ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀) H₂
    let H₁₂ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket H₁ H₂
    let hν : Z → ℝ := fun z ↦ ν₁ * H₁ z + ν₂ * H₂ z
    let hPerp : Z → ℝ := fun z ↦ (-ν₂) * H₁ z + ν₁ * H₂ z
    let A_ν : Z → ℝ := fun z ↦ ν₁ * (-H₀₁ z) + ν₂ * (-H₀₂ z)
    let A_perp : Z → ℝ := fun z ↦ (-ν₂) * (-H₀₁ z) + ν₁ * (-H₀₂ z)
    let η : ℝ → Z := fun τ ↦ γ ((-s) * τ)
    (∀ τ ∈ Ioc 0 τ₀,
      let u := diskMaximizer (H₁ (η τ)) (H₂ (η τ))
      let w := hPerp (η τ) / hν (η τ)
      HasDerivAt η ((-s) • diskExtremalField F₀ F₁ F₂ (η τ) u) τ ∧
      c₀ * τ ≤ (-s) * hν (η τ) ∧ (-s) * hν (η τ) ≤ M_A * τ ∧ |w| ≤ M_w ∧
      HasDerivAt (fun r ↦ hPerp (η r) / hν (η r))
        ((A_perp (η τ) - w * A_ν (η τ) + s * H₁₂ (η τ) * Real.sqrt (1 + w ^ 2)) /
          ((-s) * hν (η τ))) τ) ∧
    (∀ τ ∈ Icc 0 τ₀, ‖η τ - zStar‖ ≤ M_X * τ) := by
  dsimp only
  let Z := E × StrongDual ℝ E
  let H₁ : Z → ℝ := linearHamiltonian F₁
  let H₂ : Z → ℝ := linearHamiltonian F₂
  let H₀₁ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀) H₁
  let H₀₂ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀) H₂
  let H₁₂ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket H₁ H₂
  let hν : Z → ℝ := fun z ↦ ν₁ * H₁ z + ν₂ * H₂ z
  let hPerp : Z → ℝ := fun z ↦ (-ν₂) * H₁ z + ν₁ * H₂ z
  let A_ν : Z → ℝ := fun z ↦ ν₁ * (-H₀₁ z) + ν₂ * (-H₀₂ z)
  let A_perp : Z → ℝ := fun z ↦ (-ν₂) * (-H₀₁ z) + ν₁ * (-H₀₂ z)
  let η : ℝ → Z := fun τ ↦ γ ((-s) * τ)
  have hs_sq : (-s) ^ 2 = 1 := by rw [neg_sq]; exact hs
  have hs_abs : |-s| = 1 := by rw [abs_neg, ← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  have hη0 : η 0 = zStar := by simp [η, hγ0]
  have hderiv (τ : ℝ) (hτ : τ ∈ Ioc 0 τ₀) :
      let u := diskMaximizer (H₁ (η τ)) (H₂ (η τ))
      HasDerivAt η ((-s) • diskExtremalField F₀ F₁ F₂ (η τ) u) τ ∧
      HasDerivAt (fun r ↦ (-s) * hν (η r))
        (A_ν (η τ) + H₁₂ (η τ) * ((-ν₂) * u.1 + ν₁ * u.2)) τ ∧
      HasDerivAt (fun r ↦ (-s) * hPerp (η r))
        (A_perp (η τ) - H₁₂ (η τ) * (ν₁ * u.1 + ν₂ * u.2)) τ := by
    intro u
    have ht_Ioo : (-s) * τ ∈ uIoo 0 t₁ := hmap_Ioo ⟨hτ.1, hτ.2.trans_lt hτ₀_lt_end⟩
    have hU : (η τ).1 ∈ U_E := (hrB _ (hη_ball τ ⟨hτ.1.le, hτ.2⟩)).1
    have hF0d :=
      ((hF₀.contDiffAt (hU_E.mem_nhds hU)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hF1d :=
      ((hF₁.contDiffAt (hU_E.mem_nhds hU)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hF2d :=
      ((hF₂.contDiffAt (hU_E.mem_nhds hU)).of_le (by norm_num)).differentiableAt one_ne_zero
    have hode_t := hγ_ode ((-s) * τ) ht_Ioo
    rw [hamiltonianVectorField_diskMaxHamiltonian_of_notMem (hγ_off _ ht_Ioo)
      hF0d hF1d hF2d] at hode_t
    have hη_d : HasDerivAt η ((-s) • diskExtremalField F₀ F₁ F₂ (η τ) u) τ := by
      simpa [η, u, H₁, H₂, mul_one, Function.comp_def] using
        hode_t.scomp τ ((hasDerivAt_id τ).const_mul (-s))
    have hH12_d := hasDerivAt_linearHamiltonian_along_diskExtremal hode_t hF1d hF2d
    have hH1_η : HasDerivAt (fun r ↦ H₁ (η r)) ((-s) * (-H₀₁ (η τ) + u.2 * H₁₂ (η τ))) τ := by
      simpa [Function.comp_def, η, u, H₁, H₀₁, H₁₂, mul_comm] using
        hH12_d.1.comp τ ((hasDerivAt_id τ).const_mul (-s))
    have hH2_η : HasDerivAt (fun r ↦ H₂ (η r)) ((-s) * (-H₀₂ (η τ) - u.1 * H₁₂ (η τ))) τ := by
      simpa [Function.comp_def, η, u, H₂, H₀₂, H₁₂, mul_comm] using
        hH12_d.2.comp τ ((hasDerivAt_id τ).const_mul (-s))
    refine ⟨hη_d, ?_, ?_⟩
    · refine (((hH1_η.const_mul ν₁).add (hH2_η.const_mul ν₂)).const_mul (-s)).congr_deriv ?_
      have : (-s) * (ν₁ * ((-s) * (-H₀₁ (η τ) + u.2 * H₁₂ (η τ))) +
          ν₂ * ((-s) * (-H₀₂ (η τ) - u.1 * H₁₂ (η τ)))) =
          (-s) ^ 2 * (A_ν (η τ) + H₁₂ (η τ) * ((-ν₂) * u.1 + ν₁ * u.2)) := by
        dsimp only [A_ν]; ring
      rw [this, hs_sq, one_mul]
    · refine (((hH1_η.const_mul (-ν₂)).add (hH2_η.const_mul ν₁)).const_mul (-s)).congr_deriv ?_
      have : (-s) * ((-ν₂) * ((-s) * (-H₀₁ (η τ) + u.2 * H₁₂ (η τ))) +
          ν₁ * ((-s) * (-H₀₂ (η τ) - u.1 * H₁₂ (η τ)))) =
          (-s) ^ 2 * (A_perp (η τ) - H₁₂ (η τ) * (ν₁ * u.1 + ν₂ * u.2)) := by
        dsimp only [A_perp]; ring
      rw [this, hs_sq, one_mul]
  have hbounds (τ : ℝ) (hτ : τ ∈ Ioc 0 τ₀) :
      c₀ * τ ≤ (-s) * hν (η τ) ∧ (-s) * hν (η τ) ≤ M_A * τ ∧
        |hPerp (η τ) / hν (η τ)| ≤ M_w := by
    have hH1c : ContinuousOn (fun r ↦ H₁ (η r)) (Icc 0 τ) := fun r hr ↦ by
      have hU := (hrB _ (hη_ball r ⟨hr.1, hr.2.trans hτ.2⟩)).1
      have hF1d :=
        ((hF₁.contDiffAt (hU_E.mem_nhds hU)).of_le (by norm_num)).differentiableAt one_ne_zero
      exact ContinuousAt.comp_continuousWithinAt (f := η) (g := H₁)
        (differentiableAt_linearHamiltonian hF1d).continuousAt
        ((hη_cont.mono (Icc_subset_Icc_right (hτ.2.trans hτ₀_lt_end.le))).continuousWithinAt hr)
    have hH2c : ContinuousOn (fun r ↦ H₂ (η r)) (Icc 0 τ) := fun r hr ↦ by
      have hU := (hrB _ (hη_ball r ⟨hr.1, hr.2.trans hτ.2⟩)).1
      have hF2d :=
        ((hF₂.contDiffAt (hU_E.mem_nhds hU)).of_le (by norm_num)).differentiableAt one_ne_zero
      exact ContinuousAt.comp_continuousWithinAt (f := η) (g := H₂)
        (differentiableAt_linearHamiltonian hF2d).continuousAt
        ((hη_cont.mono (Icc_subset_Icc_right (hτ.2.trans hτ₀_lt_end.le))).continuousWithinAt hr)
    have h0_ν : (-s) * hν (η 0) = 0 := by rw [hη0]; simp [hν, H₁, H₂, hzStar.1.1, hzStar.1.2]
    have h0_perp : (-s) * hPerp (η 0) = 0 := by
      rw [hη0]; simp [hPerp, H₁, H₂, hzStar.1.1, hzStar.1.2]
    obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope (fun r ↦ (-s) * hν (η r))
      (fun r ↦ A_ν (η r) + H₁₂ (η r) * ((-ν₂) * (diskMaximizer (H₁ (η r)) (H₂ (η r))).1 +
        ν₁ * (diskMaximizer (H₁ (η r)) (H₂ (η r))).2))
      hτ.1
      (continuousOn_const.mul ((continuousOn_const.mul hH1c).add (continuousOn_const.mul hH2c)))
      (fun r hr ↦ (hderiv r ⟨hr.1, hr.2.le.trans hτ.2⟩).2.1)
    obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope (fun r ↦ (-s) * hPerp (η r))
      (fun r ↦ A_perp (η r) - H₁₂ (η r) * (ν₁ * (diskMaximizer (H₁ (η r)) (H₂ (η r))).1 +
        ν₂ * (diskMaximizer (H₁ (η r)) (H₂ (η r))).2))
      hτ.1
      (continuousOn_const.mul ((continuousOn_const.mul hH1c).add (continuousOn_const.mul hH2c)))
      (fun r hr ↦ (hderiv r ⟨hr.1, hr.2.le.trans hτ.2⟩).2.2)
    have hcs_le (a b u₁ u₂ : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (hu : u₁ ^ 2 + u₂ ^ 2 ≤ 1) :
        |a * u₁ + b * u₂| ≤ 1 := by
      have hsq : (a * u₁ + b * u₂) ^ 2 ≤ 1 := by
        have hid : (a * u₁ + b * u₂) ^ 2 + (a * u₂ - b * u₁) ^ 2 =
            (a ^ 2 + b ^ 2) * (u₁ ^ 2 + u₂ ^ 2) := by ring
        rw [hab, one_mul] at hid; linarith [sq_nonneg (a * u₂ - b * u₁)]
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
    have hξ₁_b := hrB _ (hη_ball ξ₁ ⟨hξ₁.1.le, hξ₁.2.le.trans hτ.2⟩)
    have hξ₂_b := hrB _ (hη_ball ξ₂ ⟨hξ₂.1.le, hξ₂.2.le.trans hτ.2⟩)
    set uξ₁ := diskMaximizer (H₁ (η ξ₁)) (H₂ (η ξ₁))
    set uξ₂ := diskMaximizer (H₁ (η ξ₂)) (H₂ (η ξ₂))
    have hdot₁ : |(-ν₂) * uξ₁.1 + ν₁ * uξ₁.2| ≤ 1 :=
      hcs_le (-ν₂) ν₁ _ _ (by rw [neg_sq, add_comm]; exact hν_norm)
        (diskMaximizer_mem_unitDisk2D _ _)
    have hdot₂ : |ν₁ * uξ₂.1 + ν₂ * uξ₂.2| ≤ 1 :=
      hcs_le ν₁ ν₂ _ _ hν_norm (diskMaximizer_mem_unitDisk2D _ _)
    have habs₁ : |H₁₂ (η ξ₁) * ((-ν₂) * uξ₁.1 + ν₁ * uξ₁.2)| ≤ |H₁₂ (η ξ₁)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hdot₁
    have hlow : c₀ ≤ ((-s) * hν (η τ)) / τ := by
      rw [show ((-s) * hν (η τ)) / τ =
        A_ν (η ξ₁) + H₁₂ (η ξ₁) * ((-ν₂) * uξ₁.1 + ν₁ * uξ₁.2) by
        simpa only [h0_ν, sub_zero] using hslope₁.symm]
      linarith [neg_abs_le (H₁₂ (η ξ₁) * ((-ν₂) * uξ₁.1 + ν₁ * uξ₁.2)), hξ₁_b.2.1]
    have hhigh : ((-s) * hν (η τ)) / τ ≤ M_A := by
      rw [show ((-s) * hν (η τ)) / τ =
        A_ν (η ξ₁) + H₁₂ (η ξ₁) * ((-ν₂) * uξ₁.1 + ν₁ * uξ₁.2) by
        simpa only [h0_ν, sub_zero] using hslope₁.symm]
      linarith [le_abs_self (A_ν (η ξ₁)), le_abs_self (H₁₂ (η ξ₁) * ((-ν₂) * uξ₁.1 + ν₁ * uξ₁.2)),
        habs₁, hξ₁_b.2.2.1]
    have hperp_bd : |((-s) * hPerp (η τ)) / τ| ≤ M_A := by
      rw [show ((-s) * hPerp (η τ)) / τ =
        A_perp (η ξ₂) - H₁₂ (η ξ₂) * (ν₁ * uξ₂.1 + ν₂ * uξ₂.2) by
        simpa only [h0_perp, sub_zero] using hslope₂.symm]
      have htri : |A_perp (η ξ₂) - H₁₂ (η ξ₂) * (ν₁ * uξ₂.1 + ν₂ * uξ₂.2)| ≤
          |A_perp (η ξ₂)| + |H₁₂ (η ξ₂)| * |ν₁ * uξ₂.1 + ν₂ * uξ₂.2| := by
        rw [← abs_mul]; exact abs_sub _ _
      calc |A_perp (η ξ₂) - H₁₂ (η ξ₂) * (ν₁ * uξ₂.1 + ν₂ * uξ₂.2)|
          ≤ |A_perp (η ξ₂)| + |H₁₂ (η ξ₂)| * |ν₁ * uξ₂.1 + ν₂ * uξ₂.2| := htri
        _ ≤ |A_perp (η ξ₂)| + |H₁₂ (η ξ₂)| * 1 := by gcongr
        _ ≤ M_A := by linarith [hξ₂_b.2.2.2.1]
    have hlow' : c₀ * τ ≤ (-s) * hν (η τ) := (le_div_iff₀ hτ.1).mp hlow
    have hhigh' : (-s) * hν (η τ) ≤ M_A * τ := (div_le_iff₀ hτ.1).mp hhigh
    have hperp_bd' : |(-s) * hPerp (η τ)| ≤ M_A * τ := by
      rw [abs_div, abs_of_pos hτ.1, div_le_iff₀ hτ.1] at hperp_bd; exact hperp_bd
    have hdiv_eq : |hPerp (η τ) / hν (η τ)| = |(-s) * hPerp (η τ)| / ((-s) * hν (η τ)) := by
      rw [abs_div, abs_mul, hs_abs, one_mul]
      have hpos : 0 < (-s) * hν (η τ) := lt_of_lt_of_le (mul_pos hc₀_pos hτ.1) hlow'
      have habs : |hν (η τ)| = (-s) * hν (η τ) := by
        have h := abs_of_pos hpos; rwa [abs_mul, hs_abs, one_mul] at h
      rw [habs]
    refine ⟨hlow', hhigh', ?_⟩
    rw [hdiv_eq, div_le_iff₀ (lt_of_lt_of_le (mul_pos hc₀_pos hτ.1) hlow')]
    calc |(-s) * hPerp (η τ)| ≤ M_A * τ := hperp_bd'
      _ ≤ 2 * (M_A * τ) := by linarith [mul_pos hM_A_pos hτ.1]
      _ = M_w * (c₀ * τ) := by rw [← mul_assoc, ← mul_assoc, hMw_c0]
      _ ≤ M_w * ((-s) * hν (η τ)) := mul_le_mul_of_nonneg_left hlow' hM_w_pos.le
  refine ⟨fun τ hτ ↦ ?_, norm_le_mul_of_hasDerivAt_Ioc
    ((hη_cont.mono (Icc_subset_Icc_right hτ₀_lt_end.le)).sub continuousOn_const)
    (by simp [hγ0]) (fun r hr ↦ (hderiv r hr).1.sub_const zStar) (fun r hr ↦ by
      have hbp := hrB _ (hη_ball r ⟨hr.1.le, hr.2⟩)
      set u := diskMaximizer (H₁ (η r)) (H₂ (η r))
      have hu1 : |u.1| ≤ 1 := abs_fst_le_one_of_mem_unitDisk2D (diskMaximizer_mem_unitDisk2D _ _)
      have hu2 : |u.2| ≤ 1 := abs_snd_le_one_of_mem_unitDisk2D (diskMaximizer_mem_unitDisk2D _ _)
      rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul, diskExtremalField_def]
      have t1 := norm_add_le
        (strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) (η r) +
          u.1 • strongDualCotangentSymplecticForm.hamiltonianVectorField
            (linearHamiltonian F₁) (η r))
        (u.2 • strongDualCotangentSymplecticForm.hamiltonianVectorField
          (linearHamiltonian F₂) (η r))
      have t2 := norm_add_le
        (strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) (η r))
        (u.1 • strongDualCotangentSymplecticForm.hamiltonianVectorField
          (linearHamiltonian F₁) (η r))
      simp only [norm_smul, Real.norm_eq_abs] at t1 t2
      have h1 : |u.1| * ‖strongDualCotangentSymplecticForm.hamiltonianVectorField
          (linearHamiltonian F₁) (η r)‖ ≤
          ‖strongDualCotangentSymplecticForm.hamiltonianVectorField
            (linearHamiltonian F₁) (η r)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hu1
      have h2 : |u.2| * ‖strongDualCotangentSymplecticForm.hamiltonianVectorField
          (linearHamiltonian F₂) (η r)‖ ≤
          ‖strongDualCotangentSymplecticForm.hamiltonianVectorField
            (linearHamiltonian F₂) (η r)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hu2
      linarith [hbp.2.2.2.2])⟩
  have hb := hbounds τ hτ
  have hd := hderiv τ hτ
  refine ⟨hd.1, hb.1, hb.2.1, hb.2.2, ?_⟩
  set w := hPerp (η τ) / hν (η τ)
  have hpos : 0 < (-s) * hν (η τ) := lt_of_lt_of_le (mul_pos hc₀_pos hτ.1) hb.1
  have hfr := diskMaximizer_in_frame hν_norm hs hpos
  have hquot_eq : (fun r ↦ hPerp (η r) / hν (η r)) =
      fun r ↦ ((-s) * hPerp (η r)) / ((-s) * hν (η r)) := funext fun r ↦ by
    have hsne : -s ≠ 0 := neg_ne_zero.mpr fun h0 ↦ by rw [h0] at hs; norm_num at hs
    exact (mul_div_mul_left _ _ hsne).symm
  rw [hquot_eq]
  refine (hd.2.2.div hd.2.1 hpos.ne').congr_deriv ?_
  set u := diskMaximizer (H₁ (η τ)) (H₂ (η τ))
  rw [show ν₁ * u.1 + ν₂ * u.2 = (-s) / Real.sqrt (1 + w ^ 2) from hfr.2.1,
    show (-ν₂) * u.1 + ν₁ * u.2 = (-s) * w / Real.sqrt (1 + w ^ 2) from hfr.2.2]
  have hsr : 0 < Real.sqrt (1 + w ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + w ^ 2) ^ 2 = 1 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hhne : hν (η τ) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hw_eq : (-s) * hPerp (η τ) = w * ((-s) * hν (η τ)) := by dsimp only [w]; field_simp [hhne]
  set D := (-s) * hν (η τ)
  have hcomb : -((-s) / Real.sqrt (1 + w ^ 2)) - w * ((-s) * w / Real.sqrt (1 + w ^ 2)) =
      s * Real.sqrt (1 + w ^ 2) := by field_simp [hsr.ne']; linear_combination (-s) * hsq
  have hnum : (A_perp (η τ) - H₁₂ (η τ) * ((-s) / Real.sqrt (1 + w ^ 2))) * D -
      (-s) * hPerp (η τ) * (A_ν (η τ) + H₁₂ (η τ) * ((-s) * w / Real.sqrt (1 + w ^ 2))) =
      (A_perp (η τ) - w * A_ν (η τ) + s * H₁₂ (η τ) * Real.sqrt (1 + w ^ 2)) * D := by
    rw [hw_eq]
    calc (A_perp (η τ) - H₁₂ (η τ) * ((-s) / Real.sqrt (1 + w ^ 2))) * D -
          w * D * (A_ν (η τ) + H₁₂ (η τ) * ((-s) * w / Real.sqrt (1 + w ^ 2)))
        = (A_perp (η τ) - w * A_ν (η τ) + H₁₂ (η τ) *
            (-((-s) / Real.sqrt (1 + w ^ 2)) - w * ((-s) * w / Real.sqrt (1 + w ^ 2)))) * D := by
          ring
      _ = (A_perp (η τ) - w * A_ν (η τ) + s * H₁₂ (η τ) * Real.sqrt (1 + w ^ 2)) * D := by
          rw [hcomb]; ring
  rw [hnum, sq D, mul_div_mul_right _ _ hpos.ne']

/-- Local small-time uniqueness on `Icc 0 τ₀` for rescaled regular extremals meeting `zStar ∈ Σ_-`.
Extracted from `eqOn_of_hasDerivAt_diskMaxHamiltonian_hyperbolic` to keep kernel checking fast. -/
private lemma exists_small_eqOn_hyperbolic {F₀ F₁ F₂ : E → E} {p0 s t₁ : ℝ}
    (hs : s ^ 2 = 1) (hst : s * t₁ < 0)
    {zStar : E × StrongDual ℝ E} (hzStar : zStar ∈ diskHyperbolicLocus F₀ F₁ F₂)
    {U_E : Set E} (hU_E : IsOpen U_E) (hzStar_E : zStar.1 ∈ U_E)
    (hF₀ : ContDiffOn ℝ 2 F₀ U_E) (hF₁ : ContDiffOn ℝ 2 F₁ U_E) (hF₂ : ContDiffOn ℝ 2 F₂ U_E)
    {γ₁ γ₂ : ℝ → E × StrongDual ℝ E}
    (hγ₁_cont : ContinuousOn γ₁ (uIcc 0 t₁)) (hγ₂_cont : ContinuousOn γ₂ (uIcc 0 t₁))
    (hγ₁_0 : γ₁ 0 = zStar) (hγ₂_0 : γ₂ 0 = zStar)
    (hγ₁_off : ∀ t ∈ uIoo 0 t₁, γ₁ t ∉ diskSingularLocus F₁ F₂)
    (hγ₂_off : ∀ t ∈ uIoo 0 t₁, γ₂ t ∉ diskSingularLocus F₁ F₂)
    (hγ₁_ode : ∀ t ∈ uIoo 0 t₁, HasDerivAt γ₁
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ₁ t)) t)
    (hγ₂_ode : ∀ t ∈ uIoo 0 t₁, HasDerivAt γ₂
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ₂ t)) t) :
    ∃ t_ref ∈ uIoo 0 t₁, γ₁ t_ref = γ₂ t_ref := by
  let Z := E × StrongDual ℝ E
  let H₁ : Z → ℝ := linearHamiltonian F₁; let H₂ : Z → ℝ := linearHamiltonian F₂
  let H₁₂ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket H₁ H₂
  let H₀₁ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀) H₁
  let H₀₂ : Z → ℝ := strongDualCotangentSymplecticForm.poissonBracket (linearHamiltonian F₀) H₂
  let X0 : Z → Z :=
    strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀)
  let X1 : Z → Z :=
    strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₁)
  let X2 : Z → Z :=
    strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₂)
  obtain ⟨R, h0, ν₁, ν₂, wStar, c₀, M_A, M_w, M_X, rB, K_Aν, K_Aperp, K_12, K_hν, K_X0, K_X1, K_X2,
    ⟨_, hgap, hh0_eq, hν_norm, hν_a, hν_perp_a, hwStar_root⟩,
    ⟨hc₀_pos, hM_A_pos, hM_w_pos, hMw_c0, hM_X_pos, hrB_pos⟩,
    ⟨hLip_Aν, hLip_Aperp, hLip_12, hLip_hν, hLip_X0, hLip_X1, hLip_X2⟩, hrB⟩ :=
    exists_hyperbolicFrame_ball hs hzStar hU_E hzStar_E hF₀ hF₁ hF₂
  let hν : Z → ℝ := fun z ↦ ν₁ * H₁ z + ν₂ * H₂ z
  let hPerp : Z → ℝ := fun z ↦ (-ν₂) * H₁ z + ν₁ * H₂ z
  let A_ν : Z → ℝ := fun z ↦ ν₁ * (-H₀₁ z) + ν₂ * (-H₀₂ z)
  let A_perp : Z → ℝ := fun z ↦ (-ν₂) * (-H₀₁ z) + ν₁ * (-H₀₂ z)
  set τ_end := (-s) * t₁; have hτ_end_pos : 0 < τ_end := by dsimp only [τ_end]; linarith
  have hs_abs : |-s| = 1 := by rw [abs_neg, ← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  have hs1 : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  let η₁ : ℝ → Z := fun τ ↦ γ₁ ((-s) * τ); let η₂ : ℝ → Z := fun τ ↦ γ₂ ((-s) * τ)
  have hη₁_0 : η₁ 0 = zStar := by simp [η₁, hγ₁_0]
  have hη₂_0 : η₂ 0 = zStar := by simp [η₂, hγ₂_0]
  have hmap_Icc : MapsTo (fun τ : ℝ ↦ (-s) * τ) (Icc 0 τ_end) (uIcc 0 t₁) := fun τ hτ ↦ by
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · rw [uIcc_of_ge (by linarith : t₁ ≤ 0)]
      exact ⟨by dsimp only [τ_end] at hτ; linarith [hτ.2], by linarith [hτ.1]⟩
    · rw [uIcc_of_le (by linarith : 0 ≤ t₁)]
      exact ⟨by linarith [hτ.1], by dsimp only [τ_end] at hτ; linarith [hτ.2]⟩
  have hmap_Ioo : MapsTo (fun τ : ℝ ↦ (-s) * τ) (Ioo 0 τ_end) (uIoo 0 t₁) := fun τ hτ ↦ by
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · rw [uIoo_of_ge (by linarith : t₁ ≤ 0)]
      exact ⟨by dsimp only [τ_end] at hτ; linarith [hτ.2], by linarith [hτ.1]⟩
    · rw [uIoo_of_le (by linarith : 0 ≤ t₁)]
      exact ⟨by linarith [hτ.1], by dsimp only [τ_end] at hτ; linarith [hτ.2]⟩
  have hη₁_cont : ContinuousOn η₁ (Icc 0 τ_end) :=
    hγ₁_cont.comp (continuousOn_const.mul continuousOn_id) hmap_Icc
  have hη₂_cont : ContinuousOn η₂ (Icc 0 τ_end) :=
    hγ₂_cont.comp (continuousOn_const.mul continuousOn_id) hmap_Icc
  set C_star0 : ℝ :=
    ((K_Aperp : ℝ) + |wStar| * (K_Aν : ℝ) + Real.sqrt (1 + wStar ^ 2) * (K_12 : ℝ) + 1) * M_X
  have hC_star0_pos : 0 < C_star0 := by positivity
  set C_star : ℝ := 4 * C_star0 / (R - |h0|)
  have hC_star_pos : 0 < C_star := by positivity
  set B₂ : ℝ := (C_star0 + M_A * C_star) / c₀ + 1
  have hB₂_pos : 0 < B₂ := by positivity
  set C_lip : ℝ :=
    (K_Aperp : ℝ) + M_w * (K_Aν : ℝ) + (1 + M_w) * (K_12 : ℝ) + B₂ * (K_hν : ℝ) + 1
  have hC_lip_pos : 0 < C_lip := by positivity
  set C_X : ℝ := (K_X0 : ℝ) + (K_X1 : ℝ) + (K_X2 : ℝ) + 1
  set α_w : ℝ := (R - |h0|) / (4 * M_A)
  have hα_w_pos : 0 < α_w := by positivity
  set C_w : ℝ := 4 * C_lip / (R - |h0|)
  have hC_w_pos : 0 < C_w := by positivity
  set C_tot : ℝ := C_X + 2 * M_X * C_w
  have hC_tot_pos : 0 < C_tot := by positivity
  have hnear : ∀ᶠ τ : ℝ in 𝓝[≥] 0,
      τ < τ_end ∧ η₁ τ ∈ ball zStar rB ∧ η₂ τ ∈ ball zStar rB ∧ τ < 1 / (2 * C_tot) := by
    have hle : 𝓝[≥] (0 : ℝ) ≤ 𝓝[Icc 0 τ_end] 0 := nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ico_mem_nhdsGE hτ_end_pos) fun _ hx ↦ ⟨hx.1, hx.2.le⟩)
    have hc1 : Tendsto η₁ (𝓝[≥] 0) (𝓝 zStar) := by
      have h := (hη₁_cont.continuousWithinAt ⟨le_rfl, hτ_end_pos.le⟩).tendsto
      rw [hη₁_0] at h; exact h.mono_left hle
    have hc2 : Tendsto η₂ (𝓝[≥] 0) (𝓝 zStar) := by
      have h := (hη₂_cont.continuousWithinAt ⟨le_rfl, hτ_end_pos.le⟩).tendsto
      rw [hη₂_0] at h; exact h.mono_left hle
    have hf1 : ∀ᶠ τ : ℝ in 𝓝[≥] 0, τ < τ_end := nhdsWithin_le_nhds (Iio_mem_nhds hτ_end_pos)
    have hf4 : ∀ᶠ τ : ℝ in 𝓝[≥] 0, τ < 1 / (2 * C_tot) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    exact hf1.and ((hc1.eventually (ball_mem_nhds zStar hrB_pos)).and
      ((hc2.eventually (ball_mem_nhds zStar hrB_pos)).and hf4))
  obtain ⟨τ₀, hτ₀_pos, hτ₀_all⟩ :
      ∃ τ₀ > 0, ∀ τ ∈ Icc 0 τ₀,
        τ < τ_end ∧ η₁ τ ∈ ball zStar rB ∧ η₂ τ ∈ ball zStar rB ∧ τ < 1 / (2 * C_tot) := by
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGE_basis (0 : ℝ)).eventually_iff.mp hnear
    exact ⟨δ / 2, half_pos hδ_pos, fun τ hτ ↦ hδ ⟨hτ.1, by linarith [hτ.2]⟩⟩
  have hτ₀_lt_end : τ₀ < τ_end := (hτ₀_all τ₀ (right_mem_Icc.mpr hτ₀_pos.le)).1
  have hτ₀_lt_inv : τ₀ < 1 / (2 * C_tot) := (hτ₀_all τ₀ (right_mem_Icc.mpr hτ₀_pos.le)).2.2.2
  have hrB_short : ∀ z ∈ ball zStar rB,
      z.1 ∈ U_E ∧ c₀ ≤ A_ν z - |H₁₂ z| ∧ |A_ν z| + |H₁₂ z| ≤ M_A ∧
      |A_perp z| + |H₁₂ z| ≤ M_A ∧ ‖X0 z‖ + ‖X1 z‖ + ‖X2 z‖ ≤ M_X := fun z hz ↦
    let h := hrB z hz
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩
  obtain ⟨hest₁, -⟩ := hyperbolic_rescaled_curve_estimates hs hzStar hU_E hF₀ hF₁ hF₂
    hν_norm hc₀_pos hM_A_pos hM_w_pos hMw_c0 hτ₀_lt_end hmap_Ioo hrB_short
    hη₁_cont hγ₁_0 hγ₁_off hγ₁_ode (fun r hr ↦ (hτ₀_all r hr).2.1)
  obtain ⟨hest₂, hη₂_dist⟩ := hyperbolic_rescaled_curve_estimates hs hzStar hU_E hF₀ hF₁ hF₂
    hν_norm hc₀_pos hM_A_pos hM_w_pos hMw_c0 hτ₀_lt_end hmap_Ioo hrB_short
    hη₂_cont hγ₂_0 hγ₂_off hγ₂_ode (fun r hr ↦ (hτ₀_all r hr).2.2.1)
  let w₁ : ℝ → ℝ := fun τ ↦ hPerp (η₁ τ) / hν (η₁ τ)
  let w₂ : ℝ → ℝ := fun τ ↦ hPerp (η₂ τ) / hν (η₂ τ)
  have hrem_star (τ d : ℝ) (hτ : τ ∈ Ioc 0 τ₀) (hd : ‖η₂ τ - zStar‖ ≤ M_X * d) (hd0 : 0 < d) :
      |A_perp (η₂ τ) - wStar * (A_ν (η₂ τ) - R) +
        s * (H₁₂ (η₂ τ) - h0) * Real.sqrt (1 + wStar ^ 2)| ≤ C_star0 * d := by
    have hb2m := (hτ₀_all τ ⟨hτ.1.le, hτ.2⟩).2.2.1
    have hb0m : zStar ∈ ball zStar rB := Metric.mem_ball_self hrB_pos
    have hd_z : dist (η₂ τ) zStar ≤ M_X * d := by rw [dist_eq_norm]; exact hd
    have hAperp_d : |A_perp (η₂ τ)| ≤ (K_Aperp : ℝ) * (M_X * d) := by
      have h := hLip_Aperp.dist_le_mul _ hb2m _ hb0m
      have h0 : A_perp zStar = 0 := hν_perp_a
      change |A_perp (η₂ τ) - A_perp zStar| ≤ (K_Aperp : ℝ) * dist (η₂ τ) zStar at h
      rw [h0, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left hd_z K_Aperp.coe_nonneg)
    have hAν_d : |A_ν (η₂ τ) - R| ≤ (K_Aν : ℝ) * (M_X * d) := by
      have h := hLip_Aν.dist_le_mul _ hb2m _ hb0m
      have h0 : A_ν zStar = R := hν_a
      change |A_ν (η₂ τ) - A_ν zStar| ≤ (K_Aν : ℝ) * dist (η₂ τ) zStar at h
      rw [h0] at h
      exact h.trans (mul_le_mul_of_nonneg_left hd_z K_Aν.coe_nonneg)
    have h12_d : |H₁₂ (η₂ τ) - h0| ≤ (K_12 : ℝ) * (M_X * d) := by
      have h := hLip_12.dist_le_mul _ hb2m _ hb0m
      rw [Real.dist_eq, ← hh0_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left hd_z K_12.coe_nonneg)
    have ht1 := abs_add_le (A_perp (η₂ τ) - wStar * (A_ν (η₂ τ) - R))
      (s * (H₁₂ (η₂ τ) - h0) * Real.sqrt (1 + wStar ^ 2))
    have ht2 := abs_sub (A_perp (η₂ τ)) (wStar * (A_ν (η₂ τ) - R))
    have h2a : |wStar * (A_ν (η₂ τ) - R)| ≤ |wStar| * ((K_Aν : ℝ) * (M_X * d)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hAν_d (abs_nonneg _)
    have h3a : |s * (H₁₂ (η₂ τ) - h0) * Real.sqrt (1 + wStar ^ 2)| ≤
        Real.sqrt (1 + wStar ^ 2) * ((K_12 : ℝ) * (M_X * d)) := by
      rw [abs_mul, abs_mul, hs1, one_mul,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity)), mul_comm]
      exact mul_le_mul_of_nonneg_left h12_d (Real.sqrt_nonneg _)
    have hsum : (K_Aperp : ℝ) * (M_X * d) + |wStar| * ((K_Aν : ℝ) * (M_X * d)) +
        Real.sqrt (1 + wStar ^ 2) * ((K_12 : ℝ) * (M_X * d)) + M_X * d = C_star0 * d := by
      dsimp only [C_star0]; ring
    linarith [ht1, ht2, hAperp_d, h2a, h3a, mul_pos hM_X_pos hd0]
  let w₁' : ℝ → ℝ := fun τ ↦
    (A_perp (η₁ τ) - w₁ τ * A_ν (η₁ τ) + s * H₁₂ (η₁ τ) * Real.sqrt (1 + (w₁ τ) ^ 2)) /
      ((-s) * hν (η₁ τ))
  let w₂' : ℝ → ℝ := fun τ ↦
    (A_perp (η₂ τ) - w₂ τ * A_ν (η₂ τ) + s * H₁₂ (η₂ τ) * Real.sqrt (1 + (w₂ τ) ^ 2)) /
      ((-s) * hν (η₂ τ))
  have hw₂_close : ∀ τ₁ ∈ Ioc 0 τ₀, |w₂ τ₁ - wStar| ≤ C_star * τ₁ := fun τ₁ hτ₁ ↦ by
    have hbound_sub : ∀ τ ∈ Ioc 0 τ₁, |w₂ τ - wStar| ≤ C_star * τ₁ := by
      refine abs_le_of_singular_dissipation hτ₁.1 hα_w_pos (mul_nonneg hC_star_pos.le hτ₁.1.le)
        (fun τ hτ ↦ (hest₂ τ ⟨hτ.1, hτ.2.trans hτ₁.2⟩).2.2.2.2.sub_const wStar)
        ⟨M_w + |wStar|, fun τ hτ ↦
          (abs_sub _ _).trans (by linarith [(hest₂ τ ⟨hτ.1, hτ.2.trans hτ₁.2⟩).2.2.2.1])⟩
        fun τ hτ hgt ↦ ?_
      have hτ_all : τ ∈ Ioc 0 τ₀ := ⟨hτ.1, hτ.2.trans hτ₁.2⟩
      set h2 := (-s) * hν (η₂ τ)
      have hh2_pos : 0 < h2 := lt_of_lt_of_le (mul_pos hc₀_pos hτ.1) (hest₂ τ hτ_all).2.1
      have hbp := hrB _ (hτ₀_all τ ⟨hτ.1.le, hτ_all.2⟩).2.2.1
      have hmul2 : h2 * w₂' τ =
          ((-R * w₂ τ + s * h0 * Real.sqrt (1 + (w₂ τ) ^ 2)) -
            (-R * wStar + s * h0 * Real.sqrt (1 + wStar ^ 2))) +
          ((R - A_ν (η₂ τ)) * (w₂ τ - wStar) +
            s * (H₁₂ (η₂ τ) - h0) * (Real.sqrt (1 + (w₂ τ) ^ 2) - Real.sqrt (1 + wStar ^ 2))) +
          (A_perp (η₂ τ) - wStar * (A_ν (η₂ τ) - R) +
            s * (H₁₂ (η₂ τ) - h0) * Real.sqrt (1 + wStar ^ 2)) := by
        have hcancel : h2 * w₂' τ = A_perp (η₂ τ) - w₂ τ * A_ν (η₂ τ) +
            s * H₁₂ (η₂ τ) * Real.sqrt (1 + (w₂ τ) ^ 2) := mul_div_cancel₀ _ hh2_pos.ne'
        rw [hcancel, hwStar_root]; ring
      have hrem2 : |A_perp (η₂ τ) - wStar * (A_ν (η₂ τ) - R) +
            s * (H₁₂ (η₂ τ) - h0) * Real.sqrt (1 + wStar ^ 2)| ≤
          ((R - |h0|) / 4) * (C_star * τ₁) := by
        have hcs : C_star0 * τ₁ = ((R - |h0|) / 4) * (C_star * τ₁) := by
          dsimp only [C_star]; field_simp [hgap.ne']
        rw [← hcs]
        exact hrem_star τ τ₁ hτ_all
          ((hη₂_dist τ ⟨hτ.1.le, hτ_all.2⟩).trans (mul_le_mul_of_nonneg_left hτ.2 hM_X_pos.le))
          hτ₁.1
      exact singular_dissipation_step hs hgap hM_A_pos hτ.1 hh2_pos (hest₂ τ hτ_all).2.2.1
        (mul_nonneg hC_star_pos.le hτ₁.1.le) hgt hmul2
        (singular_pert_le hs hbp.2.2.2.2.1 hbp.2.2.2.2.2.1) hrem2
    exact hbound_sub τ₁ ⟨hτ₁.1, le_rfl⟩
  have hB₂_bd : ∀ τ ∈ Ioc 0 τ₀, |w₂' τ| ≤ B₂ := fun τ hτ ↦ by
    set h2 := (-s) * hν (η₂ τ)
    have hh2_lb : c₀ * τ ≤ h2 := (hest₂ τ hτ).2.1
    have hh2_pos : 0 < h2 := lt_of_lt_of_le (mul_pos hc₀_pos hτ.1) hh2_lb
    have hbp := hrB _ (hτ₀_all τ ⟨hτ.1.le, hτ.2⟩).2.2.1
    have hnum_eq : A_perp (η₂ τ) - w₂ τ * A_ν (η₂ τ) +
        s * H₁₂ (η₂ τ) * Real.sqrt (1 + (w₂ τ) ^ 2) =
        (A_perp (η₂ τ) - wStar * (A_ν (η₂ τ) - R) +
          s * (H₁₂ (η₂ τ) - h0) * Real.sqrt (1 + wStar ^ 2)) +
        (-A_ν (η₂ τ) * (w₂ τ - wStar) +
          s * H₁₂ (η₂ τ) * (Real.sqrt (1 + (w₂ τ) ^ 2) - Real.sqrt (1 + wStar ^ 2))) := by
      linarith [hwStar_root]
    have hpart1 := hrem_star τ τ hτ (hη₂_dist τ ⟨hτ.1.le, hτ.2⟩) hτ.1
    have hpart2 : |-A_ν (η₂ τ) * (w₂ τ - wStar) +
        s * H₁₂ (η₂ τ) * (Real.sqrt (1 + (w₂ τ) ^ 2) - Real.sqrt (1 + wStar ^ 2))| ≤
        M_A * (C_star * τ) := by
      have h1 : |-A_ν (η₂ τ) * (w₂ τ - wStar)| ≤ |A_ν (η₂ τ)| * (C_star * τ) := by
        rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hw₂_close τ hτ) (abs_nonneg _)
      have h2 : |s * H₁₂ (η₂ τ) * (Real.sqrt (1 + (w₂ τ) ^ 2) - Real.sqrt (1 + wStar ^ 2))| ≤
          |H₁₂ (η₂ τ)| * (C_star * τ) := by
        rw [abs_mul, abs_mul, hs1, one_mul]
        exact mul_le_mul_of_nonneg_left ((sqrt_one_add_sq_lip _ _).trans (hw₂_close τ hτ))
          (abs_nonneg _)
      have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
      rw [← add_mul] at htri
      exact htri.trans (mul_le_mul_of_nonneg_right hbp.2.2.1 (mul_nonneg hC_star_pos.le hτ.1.le))
    rw [show |w₂' τ| = |A_perp (η₂ τ) - w₂ τ * A_ν (η₂ τ) +
        s * H₁₂ (η₂ τ) * Real.sqrt (1 + (w₂ τ) ^ 2)| / h2 by
      dsimp only [w₂', h2]; rw [abs_div, abs_of_pos hh2_pos], hnum_eq]
    have hnum_bd : |(A_perp (η₂ τ) - wStar * (A_ν (η₂ τ) - R) +
          s * (H₁₂ (η₂ τ) - h0) * Real.sqrt (1 + wStar ^ 2)) +
        (-A_ν (η₂ τ) * (w₂ τ - wStar) +
          s * H₁₂ (η₂ τ) * (Real.sqrt (1 + (w₂ τ) ^ 2) - Real.sqrt (1 + wStar ^ 2)))| ≤
        (C_star0 + M_A * C_star) * τ := by
      have := (abs_add_le _ _).trans (add_le_add hpart1 hpart2); linarith
    have hnum_nn : 0 ≤ (C_star0 + M_A * C_star) * τ :=
      mul_nonneg (add_nonneg hC_star0_pos.le (mul_nonneg hM_A_pos.le hC_star_pos.le)) hτ.1.le
    calc _ ≤ ((C_star0 + M_A * C_star) * τ) / (c₀ * τ) :=
          div_le_div₀ hnum_nn hnum_bd (mul_pos hc₀_pos hτ.1) hh2_lb
      _ = (C_star0 + M_A * C_star) / c₀ := by field_simp [hτ.1.ne', hc₀_pos.ne']
      _ ≤ B₂ := by dsimp only [B₂]; linarith
  obtain ⟨τ_max, hτ_max_mem, hτ_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hτ₀_pos.le)
      (continuous_norm.comp_continuousOn
        ((hη₁_cont.mono (Icc_subset_Icc_right hτ₀_lt_end.le)).sub
          (hη₂_cont.mono (Icc_subset_Icc_right hτ₀_lt_end.le))))
  set M_z : ℝ := ‖η₁ τ_max - η₂ τ_max‖
  have hM_z_nonneg : 0 ≤ M_z := norm_nonneg _
  have hM_z_ge : ∀ τ ∈ Icc 0 τ₀, ‖η₁ τ - η₂ τ‖ ≤ M_z := fun τ hτ ↦ hτ_max hτ
  have hw_diff_le : ∀ τ ∈ Ioc 0 τ₀, |w₁ τ - w₂ τ| ≤ C_w * M_z := by
    refine abs_le_of_singular_dissipation hτ₀_pos hα_w_pos (mul_nonneg hC_w_pos.le hM_z_nonneg)
      (fun τ hτ ↦ (hest₁ τ hτ).2.2.2.2.sub (hest₂ τ hτ).2.2.2.2)
      ⟨2 * M_w, fun τ hτ ↦
        (abs_sub _ _).trans (by linarith [(hest₁ τ hτ).2.2.2.1, (hest₂ τ hτ).2.2.2.1])⟩
      fun τ hτ hgt ↦ ?_
    set h1 := (-s) * hν (η₁ τ); set h2 := (-s) * hν (η₂ τ)
    have hh1_pos : 0 < h1 := lt_of_lt_of_le (mul_pos hc₀_pos hτ.1) (hest₁ τ hτ).2.1
    have hh2_pos : 0 < h2 := lt_of_lt_of_le (mul_pos hc₀_pos hτ.1) (hest₂ τ hτ).2.1
    have hb1m := (hτ₀_all τ ⟨hτ.1.le, hτ.2⟩).2.1
    have hb2m := (hτ₀_all τ ⟨hτ.1.le, hτ.2⟩).2.2.1
    have hb1_prop := hrB _ hb1m
    have hmul_eq : h1 * (w₁' τ - w₂' τ) =
        ((-R * w₁ τ + s * h0 * Real.sqrt (1 + (w₁ τ) ^ 2)) -
          (-R * w₂ τ + s * h0 * Real.sqrt (1 + (w₂ τ) ^ 2))) +
        ((R - A_ν (η₁ τ)) * (w₁ τ - w₂ τ) +
          s * (H₁₂ (η₁ τ) - h0) * (Real.sqrt (1 + (w₁ τ) ^ 2) - Real.sqrt (1 + (w₂ τ) ^ 2))) +
        ((A_perp (η₁ τ) - A_perp (η₂ τ)) - w₂ τ * (A_ν (η₁ τ) - A_ν (η₂ τ)) +
          s * (H₁₂ (η₁ τ) - H₁₂ (η₂ τ)) * Real.sqrt (1 + (w₂ τ) ^ 2) + (h2 - h1) * w₂' τ) := by
      have hw1_mul : h1 * w₁' τ =
          A_perp (η₁ τ) - w₁ τ * A_ν (η₁ τ) + s * H₁₂ (η₁ τ) * Real.sqrt (1 + (w₁ τ) ^ 2) :=
        mul_div_cancel₀ _ hh1_pos.ne'
      have hw2_mul : h2 * w₂' τ =
          A_perp (η₂ τ) - w₂ τ * A_ν (η₂ τ) + s * H₁₂ (η₂ τ) * Real.sqrt (1 + (w₂ τ) ^ 2) :=
        mul_div_cancel₀ _ hh2_pos.ne'
      have hsub : h1 * (w₁' τ - w₂' τ) = h1 * w₁' τ - h2 * w₂' τ + (h2 - h1) * w₂' τ := by ring
      rw [hsub, hw1_mul, hw2_mul]; ring
    have hlip_err : |(A_perp (η₁ τ) - A_perp (η₂ τ)) - w₂ τ * (A_ν (η₁ τ) - A_ν (η₂ τ)) +
        s * (H₁₂ (η₁ τ) - H₁₂ (η₂ τ)) * Real.sqrt (1 + (w₂ τ) ^ 2) + (h2 - h1) * w₂' τ| ≤
        C_lip * M_z := by
      have hd_z : dist (η₁ τ) (η₂ τ) ≤ M_z := by
        rw [dist_eq_norm]; exact hM_z_ge τ ⟨hτ.1.le, hτ.2⟩
      have hAperp_d : |A_perp (η₁ τ) - A_perp (η₂ τ)| ≤ (K_Aperp : ℝ) * M_z := by
        have h := hLip_Aperp.dist_le_mul _ hb1m _ hb2m
        rw [Real.dist_eq] at h
        exact h.trans (mul_le_mul_of_nonneg_left hd_z K_Aperp.coe_nonneg)
      have hAν_d : |A_ν (η₁ τ) - A_ν (η₂ τ)| ≤ (K_Aν : ℝ) * M_z := by
        have h := hLip_Aν.dist_le_mul _ hb1m _ hb2m
        rw [Real.dist_eq] at h
        exact h.trans (mul_le_mul_of_nonneg_left hd_z K_Aν.coe_nonneg)
      have h12_d : |H₁₂ (η₁ τ) - H₁₂ (η₂ τ)| ≤ (K_12 : ℝ) * M_z := by
        have h := hLip_12.dist_le_mul _ hb1m _ hb2m
        rw [Real.dist_eq] at h
        exact h.trans (mul_le_mul_of_nonneg_left hd_z K_12.coe_nonneg)
      have hhν_d : |h2 - h1| ≤ (K_hν : ℝ) * M_z := by
        rw [show |h2 - h1| = |hν (η₁ τ) - hν (η₂ τ)| by
          dsimp only [h1, h2]; rw [← mul_sub, abs_mul, hs_abs, one_mul, abs_sub_comm]]
        have h := hLip_hν.dist_le_mul _ hb1m _ hb2m
        rw [Real.dist_eq] at h
        exact h.trans (mul_le_mul_of_nonneg_left hd_z K_hν.coe_nonneg)
      have hw2_bd : |w₂ τ| ≤ M_w := (hest₂ τ hτ).2.2.2.1
      have hsr_bd : Real.sqrt (1 + (w₂ τ) ^ 2) ≤ 1 + M_w := by
        have hsq : 1 + (w₂ τ) ^ 2 ≤ (1 + M_w) ^ 2 := by
          have hw2_sq : (w₂ τ) ^ 2 ≤ M_w ^ 2 := by
            rw [← sq_abs (w₂ τ)]; exact pow_le_pow_left₀ (abs_nonneg _) hw2_bd 2
          linarith [show (1 + M_w) ^ 2 = 1 + 2 * M_w + M_w ^ 2 by ring, hM_w_pos]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith [hM_w_pos]))
      have htri1 := abs_add_le
        ((A_perp (η₁ τ) - A_perp (η₂ τ)) - w₂ τ * (A_ν (η₁ τ) - A_ν (η₂ τ)) +
          s * (H₁₂ (η₁ τ) - H₁₂ (η₂ τ)) * Real.sqrt (1 + (w₂ τ) ^ 2)) ((h2 - h1) * w₂' τ)
      have htri2 := abs_add_le
        ((A_perp (η₁ τ) - A_perp (η₂ τ)) - w₂ τ * (A_ν (η₁ τ) - A_ν (η₂ τ)))
        (s * (H₁₂ (η₁ τ) - H₁₂ (η₂ τ)) * Real.sqrt (1 + (w₂ τ) ^ 2))
      have htri3 := abs_sub (A_perp (η₁ τ) - A_perp (η₂ τ)) (w₂ τ * (A_ν (η₁ τ) - A_ν (η₂ τ)))
      have hterm2 : |w₂ τ * (A_ν (η₁ τ) - A_ν (η₂ τ))| ≤ M_w * ((K_Aν : ℝ) * M_z) := by
        rw [abs_mul]; exact mul_le_mul hw2_bd hAν_d (abs_nonneg _) hM_w_pos.le
      have hterm3 : |s * (H₁₂ (η₁ τ) - H₁₂ (η₂ τ)) * Real.sqrt (1 + (w₂ τ) ^ 2)| ≤
          ((K_12 : ℝ) * M_z) * (1 + M_w) := by
        rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
        exact mul_le_mul h12_d hsr_bd (Real.sqrt_nonneg _) (by positivity)
      have hterm4 : |(h2 - h1) * w₂' τ| ≤ ((K_hν : ℝ) * M_z) * B₂ := by
        rw [abs_mul]; exact mul_le_mul hhν_d (hB₂_bd τ hτ) (abs_nonneg _) (by positivity)
      have hsum : (K_Aperp : ℝ) * M_z + M_w * ((K_Aν : ℝ) * M_z) +
          ((K_12 : ℝ) * M_z) * (1 + M_w) + ((K_hν : ℝ) * M_z) * B₂ + M_z = C_lip * M_z := by
        dsimp only [C_lip]; ring
      have htot : |A_perp (η₁ τ) - A_perp (η₂ τ)| + |w₂ τ * (A_ν (η₁ τ) - A_ν (η₂ τ))| +
          |s * (H₁₂ (η₁ τ) - H₁₂ (η₂ τ)) * Real.sqrt (1 + (w₂ τ) ^ 2)| + |(h2 - h1) * w₂' τ| ≤
          C_lip * M_z := by
        linarith [hAperp_d, hterm2, hterm3, hterm4, hM_z_nonneg, hsum]
      linarith [htri1, htri2, htri3, htot]
    have hcw_eq : C_lip * M_z = ((R - |h0|) / 4) * (C_w * M_z) := by
      dsimp only [C_w]; field_simp [hgap.ne']
    exact singular_dissipation_step hs hgap hM_A_pos hτ.1 hh1_pos (hest₁ τ hτ).2.2.1
      (mul_nonneg hC_w_pos.le hM_z_nonneg) hgt hmul_eq
      (singular_pert_le hs hb1_prop.2.2.2.2.1 hb1_prop.2.2.2.2.2.1) (hcw_eq ▸ hlip_err)
  have hdiff_deriv_le : ∀ τ ∈ Ioc 0 τ₀,
      ‖(-s) • diskExtremalField F₀ F₁ F₂ (η₁ τ) (diskMaximizer (H₁ (η₁ τ)) (H₂ (η₁ τ))) -
       (-s) • diskExtremalField F₀ F₁ F₂ (η₂ τ) (diskMaximizer (H₁ (η₂ τ)) (H₂ (η₂ τ)))‖ ≤
      C_tot * M_z := fun τ hτ ↦ by
    have hb1m := (hτ₀_all τ ⟨hτ.1.le, hτ.2⟩).2.1
    have hb2m := (hτ₀_all τ ⟨hτ.1.le, hτ.2⟩).2.2.1
    have hb2p := hrB _ hb2m
    set u₁ := diskMaximizer (H₁ (η₁ τ)) (H₂ (η₁ τ))
    set u₂ := diskMaximizer (H₁ (η₂ τ)) (H₂ (η₂ τ))
    have hfr1 := diskMaximizer_in_frame hν_norm hs
      (lt_of_lt_of_le (mul_pos hc₀_pos hτ.1) (hest₁ τ hτ).2.1)
    have hfr2 := diskMaximizer_in_frame hν_norm hs
      (lt_of_lt_of_le (mul_pos hc₀_pos hτ.1) (hest₂ τ hτ).2.1)
    have hu_lip := norm_frameControl_sub_le hν_norm hs (w₁ τ) (w₂ τ)
    have hu1_diff : |u₁.1 - u₂.1| ≤ 2 * C_w * M_z := by
      rw [congrArg Prod.fst hfr1.1, congrArg Prod.fst hfr2.1]
      exact hu_lip.1.trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw_diff_le τ hτ) (by norm_num))
    have hu2_diff : |u₁.2 - u₂.2| ≤ 2 * C_w * M_z := by
      rw [congrArg Prod.snd hfr1.1, congrArg Prod.snd hfr2.1]
      exact hu_lip.2.trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw_diff_le τ hτ) (by norm_num))
    have hsplit : diskExtremalField F₀ F₁ F₂ (η₁ τ) u₁ -
        diskExtremalField F₀ F₁ F₂ (η₂ τ) u₂ =
        (X0 (η₁ τ) - X0 (η₂ τ)) + u₁.1 • (X1 (η₁ τ) - X1 (η₂ τ)) +
        u₁.2 • (X2 (η₁ τ) - X2 (η₂ τ)) +
        (u₁.1 - u₂.1) • X1 (η₂ τ) + (u₁.2 - u₂.2) • X2 (η₂ τ) := by
      let a0 := X0 (η₁ τ); let b0 := X0 (η₂ τ)
      let a1 := X1 (η₁ τ); let b1 := X1 (η₂ τ)
      let a2 := X2 (η₁ τ); let b2 := X2 (η₂ τ)
      change (a0 + u₁.1 • a1 + u₁.2 • a2) - (b0 + u₂.1 • b1 + u₂.2 • b2) =
        (a0 - b0) + u₁.1 • (a1 - b1) + u₁.2 • (a2 - b2) +
        (u₁.1 - u₂.1) • b1 + (u₁.2 - u₂.2) • b2
      simp only [smul_sub, sub_smul]; abel
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, hs_abs, one_mul, hsplit]
    have hd_z : dist (η₁ τ) (η₂ τ) ≤ M_z := by
      rw [dist_eq_norm]; exact hM_z_ge τ ⟨hτ.1.le, hτ.2⟩
    have hX0_d : ‖X0 (η₁ τ) - X0 (η₂ τ)‖ ≤ (K_X0 : ℝ) * M_z := by
      have h := hLip_X0.dist_le_mul _ hb1m _ hb2m
      rw [dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left hd_z K_X0.coe_nonneg)
    have hX1_d : ‖X1 (η₁ τ) - X1 (η₂ τ)‖ ≤ (K_X1 : ℝ) * M_z := by
      have h := hLip_X1.dist_le_mul _ hb1m _ hb2m
      rw [dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left hd_z K_X1.coe_nonneg)
    have hX2_d : ‖X2 (η₁ τ) - X2 (η₂ τ)‖ ≤ (K_X2 : ℝ) * M_z := by
      have h := hLip_X2.dist_le_mul _ hb1m _ hb2m
      rw [dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left hd_z K_X2.coe_nonneg)
    have hu1_1 : |u₁.1| ≤ 1 :=
      abs_fst_le_one_of_mem_unitDisk2D (diskMaximizer_mem_unitDisk2D _ _)
    have hu1_2 : |u₁.2| ≤ 1 :=
      abs_snd_le_one_of_mem_unitDisk2D (diskMaximizer_mem_unitDisk2D _ _)
    have hX12_n : ‖X1 (η₂ τ)‖ + ‖X2 (η₂ τ)‖ ≤ M_X := by
      linarith [hb2p.2.2.2.2.2.2, norm_nonneg (X0 (η₂ τ))]
    have htri4 : ‖(X0 (η₁ τ) - X0 (η₂ τ)) + u₁.1 • (X1 (η₁ τ) - X1 (η₂ τ)) +
            u₁.2 • (X2 (η₁ τ) - X2 (η₂ τ)) +
            (u₁.1 - u₂.1) • X1 (η₂ τ) + (u₁.2 - u₂.2) • X2 (η₂ τ)‖ ≤
          ‖X0 (η₁ τ) - X0 (η₂ τ)‖ + |u₁.1| * ‖X1 (η₁ τ) - X1 (η₂ τ)‖ +
            |u₁.2| * ‖X2 (η₁ τ) - X2 (η₂ τ)‖ +
            |u₁.1 - u₂.1| * ‖X1 (η₂ τ)‖ + |u₁.2 - u₂.2| * ‖X2 (η₂ τ)‖ := by
      let v0 := X0 (η₁ τ) - X0 (η₂ τ); let v1 := u₁.1 • (X1 (η₁ τ) - X1 (η₂ τ))
      let v2 := u₁.2 • (X2 (η₁ τ) - X2 (η₂ τ)); let v3 := (u₁.1 - u₂.1) • X1 (η₂ τ)
      let v4 := (u₁.2 - u₂.2) • X2 (η₂ τ)
      have t1 := norm_add_le (v0 + v1 + v2 + v3) v4
      have t2 := norm_add_le (v0 + v1 + v2) v3
      have t3 := norm_add_le (v0 + v1) v2; have t4 := norm_add_le v0 v1
      simp only [v1, v2, v3, v4, norm_smul, Real.norm_eq_abs] at t1 t2 t3 t4
      linarith
    have hmul1 : |u₁.1| * ‖X1 (η₁ τ) - X1 (η₂ τ)‖ ≤ (K_X1 : ℝ) * M_z :=
      (mul_le_mul hu1_1 hX1_d (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hmul2 : |u₁.2| * ‖X2 (η₁ τ) - X2 (η₂ τ)‖ ≤ (K_X2 : ℝ) * M_z :=
      (mul_le_mul hu1_2 hX2_d (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hmul3 : |u₁.1 - u₂.1| * ‖X1 (η₂ τ)‖ ≤ (2 * C_w * M_z) * ‖X1 (η₂ τ)‖ :=
      mul_le_mul_of_nonneg_right hu1_diff (norm_nonneg _)
    have hmul4 : |u₁.2 - u₂.2| * ‖X2 (η₂ τ)‖ ≤ (2 * C_w * M_z) * ‖X2 (η₂ τ)‖ :=
      mul_le_mul_of_nonneg_right hu2_diff (norm_nonneg _)
    have h1 : ((K_X0 : ℝ) + (K_X1 : ℝ) + (K_X2 : ℝ)) * M_z ≤ C_X * M_z :=
      mul_le_mul_of_nonneg_right (by dsimp only [C_X]; linarith) hM_z_nonneg
    have h2 : (2 * C_w * M_z) * (‖X1 (η₂ τ)‖ + ‖X2 (η₂ τ)‖) ≤ (2 * C_w * M_z) * M_X :=
      mul_le_mul_of_nonneg_left hX12_n (by positivity)
    have htot_eq : C_X * M_z + (2 * C_w * M_z) * M_X = C_tot * M_z := by dsimp only [C_tot]; ring
    linarith
  have hM_z_zero : M_z = 0 := by
    have hbound : ∀ τ ∈ Icc 0 τ₀, ‖η₁ τ - η₂ τ‖ ≤ C_tot * M_z * τ :=
      norm_le_mul_of_hasDerivAt_Ioc
        ((hη₁_cont.mono (Icc_subset_Icc_right hτ₀_lt_end.le)).sub
          (hη₂_cont.mono (Icc_subset_Icc_right hτ₀_lt_end.le)))
        (by simp [hη₁_0, hη₂_0])
        (fun r hr ↦ (hest₁ r hr).1.sub (hest₂ r hr).1)
        hdiff_deriv_le
    have hle : M_z ≤ C_tot * M_z * τ₀ :=
      (hbound τ_max hτ_max_mem).trans
        (mul_le_mul_of_nonneg_left hτ_max_mem.2 (mul_nonneg hC_tot_pos.le hM_z_nonneg))
    have hhalf : C_tot * τ₀ < 1 / 2 := by
      have h2C : (0 : ℝ) < 2 * C_tot := mul_pos two_pos hC_tot_pos
      have hmul2 : τ₀ * (2 * C_tot) < 1 := (lt_div_iff₀ h2C).mp hτ₀_lt_inv
      linarith
    have hmul : C_tot * M_z * τ₀ ≤ (1 / 2) * M_z := by
      calc C_tot * M_z * τ₀ = (C_tot * τ₀) * M_z := by ring
        _ ≤ (1 / 2) * M_z := mul_le_mul_of_nonneg_right hhalf.le hM_z_nonneg
    linarith
  have hη_eq_small : ∀ τ ∈ Icc 0 τ₀, η₁ τ = η₂ τ := fun τ hτ ↦
    sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (hM_z_zero ▸ hM_z_ge τ hτ) (norm_nonneg _)))
  exact ⟨(-s) * (τ₀ / 2), hmap_Ioo ⟨half_pos hτ₀_pos, (half_lt_self hτ₀_pos).trans hτ₀_lt_end⟩,
    hη_eq_small (τ₀ / 2) ⟨(half_pos hτ₀_pos).le, (half_lt_self hτ₀_pos).le⟩⟩

/-- **Unconditional uniqueness of incoming (`s = 1`) and outgoing (`s = -1`) regular extremals
meeting a hyperbolic singular point `z_* ∈ Σ_-`.**
Assume `F₀, F₁, F₂ : E → E` are `C^2` on an open neighborhood `U_E` of `z_*.1`, `z_* ∈ Σ_-`, and
`s ∈ {-1, 1}`. Then any two continuous curves `γ₁, γ₂` on `uIcc 0 t₁` (`s * t₁ < 0`) starting at
`z_*` that stay inside `Prod.fst ⁻¹' U_E \ Σ` and solve `d/dt γ = X_{H^{max}}(γ)` on `uIoo 0 t₁`
agree identically on `uIcc 0 t₁`. No hypothesis on existence of a limiting control as `t → 0` is
required. -/
theorem eqOn_of_hasDerivAt_diskMaxHamiltonian_hyperbolic {F₀ F₁ F₂ : E → E} {p0 s t₁ : ℝ}
    (hs : s ^ 2 = 1) (hst : s * t₁ < 0)
    {zStar : E × StrongDual ℝ E} (hzStar : zStar ∈ diskHyperbolicLocus F₀ F₁ F₂)
    {U_E : Set E} (hU_E : IsOpen U_E) (hzStar_E : zStar.1 ∈ U_E)
    (hF₀ : ContDiffOn ℝ 2 F₀ U_E) (hF₁ : ContDiffOn ℝ 2 F₁ U_E) (hF₂ : ContDiffOn ℝ 2 F₂ U_E)
    {γ₁ γ₂ : ℝ → E × StrongDual ℝ E}
    (hγ₁_cont : ContinuousOn γ₁ (uIcc 0 t₁)) (hγ₂_cont : ContinuousOn γ₂ (uIcc 0 t₁))
    (hγ₁_0 : γ₁ 0 = zStar) (hγ₂_0 : γ₂ 0 = zStar)
    (hγ₁_U : ∀ t ∈ uIoo 0 t₁, (γ₁ t).1 ∈ U_E)
    (hγ₁_off : ∀ t ∈ uIoo 0 t₁, γ₁ t ∉ diskSingularLocus F₁ F₂)
    (hγ₂_off : ∀ t ∈ uIoo 0 t₁, γ₂ t ∉ diskSingularLocus F₁ F₂)
    (hγ₁_ode : ∀ t ∈ uIoo 0 t₁, HasDerivAt γ₁
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ₁ t)) t)
    (hγ₂_ode : ∀ t ∈ uIoo 0 t₁, HasDerivAt γ₂
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ₂ t)) t) :
    EqOn γ₁ γ₂ (uIcc 0 t₁) := by
  obtain ⟨t_ref, ht_ref_mem, heq_ref⟩ := exists_small_eqOn_hyperbolic hs hst hzStar hU_E hzStar_E
    hF₀ hF₁ hF₂ hγ₁_cont hγ₂_cont hγ₁_0 hγ₂_0 hγ₁_off hγ₂_off hγ₁_ode hγ₂_ode
  have hγ_eq_uIoo : ∀ t ∈ uIoo 0 t₁, γ₁ t = γ₂ t := fun t ht ↦ by
    have hsub : Icc (min t_ref t) (max t_ref t) ⊆ uIoo 0 t₁ := fun r hr ↦
      ⟨lt_of_lt_of_le (lt_min ht_ref_mem.1 ht.1) hr.1,
        lt_of_le_of_lt hr.2 (max_lt ht_ref_mem.2 ht.2)⟩
    exact eqOn_diskMaxHamiltonian_of_notMem_Icc hU_E hF₀ hF₁ hF₂
      (left_mem_uIcc (a := t_ref) (b := t)) heq_ref
      (hγ₁_cont.mono (hsub.trans Ioo_subset_Icc_self))
      (hγ₂_cont.mono (hsub.trans Ioo_subset_Icc_self))
      (fun r hr ↦ hγ₁_U r (hsub hr)) (fun r hr ↦ hγ₁_off r (hsub hr))
      (fun r hr ↦ hγ₁_ode r (hsub hr)) (fun r hr ↦ hγ₂_ode r (hsub hr))
      (right_mem_uIcc (a := t_ref) (b := t))
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0; rw [hγ₁_0, hγ₂_0]
  · by_cases htt1 : t = t₁
    · rw [htt1]
      rcases sq_eq_one_iff.mp hs with rfl | rfl
      · have ht1_neg : t₁ < 0 := by linarith
        have hle : 𝓝[>] t₁ ≤ 𝓝[uIcc 0 t₁] t₁ := nhdsWithin_le_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsGT ht1_neg) fun r hr ↦ by
            rw [uIcc_of_ge ht1_neg.le]; exact ⟨hr.1.le, hr.2.le⟩)
        exact tendsto_nhds_unique
          ((hγ₁_cont.continuousWithinAt right_mem_uIcc).tendsto.mono_left hle)
          (((hγ₂_cont.continuousWithinAt right_mem_uIcc).tendsto.mono_left hle).congr'
            (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT ht1_neg) fun r hr ↦
              (hγ_eq_uIoo r (by rw [uIoo_of_ge ht1_neg.le]; exact hr)).symm))
      · have ht1_pos : 0 < t₁ := by linarith
        have hle : 𝓝[<] t₁ ≤ 𝓝[uIcc 0 t₁] t₁ := nhdsWithin_le_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsLT ht1_pos) fun r hr ↦ by
            rw [uIcc_of_le ht1_pos.le]; exact ⟨hr.1.le, hr.2.le⟩)
        exact tendsto_nhds_unique
          ((hγ₁_cont.continuousWithinAt right_mem_uIcc).tendsto.mono_left hle)
          (((hγ₂_cont.continuousWithinAt right_mem_uIcc).tendsto.mono_left hle).congr'
            (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT ht1_pos) fun r hr ↦
              (hγ_eq_uIoo r (by rw [uIoo_of_le ht1_pos.le]; exact hr)).symm))
    · refine hγ_eq_uIoo t ?_
      rcases sq_eq_one_iff.mp hs with rfl | rfl
      · have ht1_neg : t₁ < 0 := by linarith
        rw [uIcc_of_ge ht1_neg.le] at ht; rw [uIoo_of_ge ht1_neg.le]
        exact ⟨lt_of_le_of_ne ht.1 (Ne.symm htt1), lt_of_le_of_ne ht.2 ht0⟩
      · have ht1_pos : 0 < t₁ := by linarith
        rw [uIcc_of_le ht1_pos.le] at ht; rw [uIoo_of_le ht1_pos.le]
        exact ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htt1⟩

end SingularUniqueness

end Dynamics

end
