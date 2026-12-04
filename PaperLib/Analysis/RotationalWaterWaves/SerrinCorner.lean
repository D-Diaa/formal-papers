module

public import PaperLib.Analysis.RotationalWaterWaves.HeightProblem

import PaperLib.Analysis.RotationalWaterWaves.StripElliptic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Serrin's Corner Lemma at the Top and Bottom Corners of a Half-Strip

This module proves Serrin's corner lemma at the top corner $(\lambda, 1)$ and the bottom corner
$(\lambda, 0)$ of a half-strip $[\lambda, \infty) \times [0, 1]$ for the reflected difference
$v^\lambda(q, p) = h(2\lambda - q, p) - h(q, p)$ of a Dubreil–Jacotin solitary-wave height
solution $h$.

## Main declarations

- `WaterWave.djDiff_serrin_top_corner`: at $(\lambda, 1)$, if $v^\lambda > 0$ on
  $(\lambda, \infty) \times (0, 1]$ and $h_q(\lambda, p) < 0$ on $(0, 1)$, then
  $h_q(\lambda, 1) < 0$.
- `WaterWave.djDiff_serrin_bot_corner`: at $(\lambda, 0)$, if $v^\lambda > 0$ on
  $(\lambda, \infty) \times (0, 1)$, $v^\lambda_p(q, 0) > 0$ for all $q > \lambda$, and
  $h_q(\lambda, p) < 0$ on $(0, 1)$, then $h_{qp}(\lambda, 0) < 0$.
-/

@[expose] public section

namespace WaterWave

open Filter Metric Set
open scoped Topology

section SerrinCorner

private lemma exists_pos_mul_le_of_zero_deriv_pos {f : ℝ → ℝ} {ρ d : ℝ}
    (hρ : 0 < ρ) (hd : 0 < d)
    (hcont : ContinuousOn f (Icc 0 ρ)) (hf0 : f 0 = 0)
    (hderiv : HasDerivWithinAt f d (Icc 0 ρ) 0) (hpos : ∀ t ∈ Ioc 0 ρ, 0 < f t) :
    ∃ c > 0, ∀ t ∈ Icc 0 ρ, c * t ≤ f t := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  have hgt : ∀ᶠ t in 𝓝[Icc 0 ρ \ {0}] 0, d / 2 < slope f 0 t :=
    hslope.eventually (Ioi_mem_nhds (by linarith))
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hgt
  obtain ⟨δ, hδ, hδ_prop⟩ := hgt
  set r := min (δ / 2) ρ
  have hr : 0 < r := lt_min (by positivity) hρ
  have hr_le_ρ : r ≤ ρ := min_le_right _ _
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨t₁, ht₁, ht₁_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hr_le_ρ)
    (hcont.mono (Icc_subset_Icc_left hr.le))
  have hm : 0 < f t₁ := hpos t₁ ⟨hr.trans_le ht₁.1, ht₁.2⟩
  refine ⟨min (d / 2) (f t₁ / ρ), lt_min (by positivity) (div_pos hm hρ), fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hf0]
  · by_cases htr : t ≤ r
    · have hdist : t ∈ Metric.ball 0 δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact htr.trans_lt hr_lt_δ
      have hs : d / 2 < slope f 0 t := hδ_prop ⟨hdist, ⟨ht, ht_pos.ne'⟩⟩
      rw [slope_def_field, hf0, sub_zero, sub_zero, lt_div_iff₀ ht_pos] at hs
      have hc : min (d / 2) (f t₁ / ρ) ≤ d / 2 := min_le_left _ _
      nlinarith
    · have hft : f t₁ ≤ f t := ht₁_min ⟨le_of_not_ge htr, ht.2⟩
      have hc : min (d / 2) (f t₁ / ρ) ≤ f t₁ / ρ := min_le_right _ _
      calc min (d / 2) (f t₁ / ρ) * t ≤ (f t₁ / ρ) * ρ :=
            mul_le_mul hc ht.2 ht_pos.le (div_nonneg hm.le hρ.le)
        _ = f t₁ := div_mul_cancel₀ _ hρ.ne'
        _ ≤ f t := hft

/-- Elementary exponential corner barrier $\psi(x, y) = \varepsilon x y e^{\alpha (x + y)}$
yielding a quadratic diagonal lower bound $w(q_0 + t, p_0 + s_y t) \ge \varepsilon t^2$ near a
right-angle corner where $a_{01}$ vanishes linearly. -/
private theorem serrin_corner_diagonal_lower_bound {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r₁ r₂ : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsDubreilJacotinHeightSolution γ ω r₁ u₁)
    (hu₂ : IsDubreilJacotinHeightSolution γ ω r₂ u₂)
    {q₀ p₀ sy ρ₀ K : ℝ} (hsy : sy = 1 ∨ sy = -1) (hρ₀ : 0 < ρ₀) (hK : 0 ≤ K)
    (hstrip : ∀ x ∈ Icc 0 ρ₀, ∀ y ∈ Icc 0 ρ₀, p₀ + sy * y ∈ Icc (0 : ℝ) 1)
    (hstrip_open : ∀ x ∈ Ioo 0 ρ₀, ∀ y ∈ Ioo 0 ρ₀, p₀ + sy * y ∈ Ioo (0 : ℝ) 1)
    (ha12 : ∀ x ∈ Ioo 0 ρ₀, ∀ y ∈ Ioo 0 ρ₀,
      |stripDerivQ u₁ (q₀ + x) (p₀ + sy * y) /
        stripDerivP u₁ (q₀ + x) (p₀ + sy * y)| ≤ K * (x + y))
    (hw_nonneg : ∀ x ∈ Icc 0 ρ₀, ∀ y ∈ Icc 0 ρ₀,
      0 ≤ u₁ (q₀ + x) (p₀ + sy * y) - u₂ (q₀ + x) (p₀ + sy * y))
    (hedge_y : ∀ ρ ∈ Ioc 0 ρ₀, ∃ c₁ > 0, ∀ x ∈ Icc 0 ρ,
      c₁ * x ≤ u₁ (q₀ + x) (p₀ + sy * ρ) - u₂ (q₀ + x) (p₀ + sy * ρ))
    (hedge_x : ∀ ρ ∈ Ioc 0 ρ₀, ∃ c₂ > 0, ∀ y ∈ Icc 0 ρ,
      c₂ * y ≤ u₁ (q₀ + ρ) (p₀ + sy * y) - u₂ (q₀ + ρ) (p₀ + sy * y)) :
    ∃ ρ ∈ Ioc 0 ρ₀, ∃ ε > 0, ∀ t ∈ Icc 0 ρ,
      ε * t ^ 2 ≤ u₁ (q₀ + t) (p₀ + sy * t) - u₂ (q₀ + t) (p₀ + sy * t) := by
  have hsy2 : sy ^ 2 = 1 := by rcases hsy with rfl | rfl <;> norm_num
  have hsy_abs : |sy| = 1 := by rcases hsy with rfl | rfl <;> norm_num
  obtain ⟨lamE, hlamE, β, hβ, hA_diag, hcomp⟩ := exists_djDiff_rect_comparison hω hu₁ hu₂
  set α := max 1 ((2 * K + 2 * β + 2) / lamE)
  have hα1 : 1 ≤ α := le_max_left _ _
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hα_lam : 2 * K + 2 * β + 2 ≤ α * lamE := by
    have h := le_max_right (1 : ℝ) ((2 * K + 2 * β + 2) / lamE)
    rwa [div_le_iff₀ hlamE] at h
  set ρ := min ρ₀ (min (1 / (4 * (K + 1) * α)) (lamE / (4 * (K + 1))))
  have hρ_pos : 0 < ρ := lt_min hρ₀ (lt_min (by positivity) (by positivity))
  have hρ_le : ρ ≤ ρ₀ := min_le_left _ _
  have h4Kαρ : 4 * K * α * ρ ≤ 1 := by
    have h1 : ρ ≤ 1 / (4 * (K + 1) * α) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : 4 * (K + 1) * α * ρ ≤ 1 := by rwa [le_div_iff₀ (by positivity), mul_comm] at h1
    nlinarith
  have h4Kρ : 4 * K * ρ ≤ lamE := by
    have h1 : ρ ≤ lamE / (4 * (K + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : 4 * (K + 1) * ρ ≤ lamE := by rwa [le_div_iff₀ (by positivity), mul_comm] at h1
    nlinarith
  obtain ⟨c₁, hc₁, hcy⟩ := hedge_y ρ ⟨hρ_pos, hρ_le⟩
  obtain ⟨c₂, hc₂, hcx⟩ := hedge_x ρ ⟨hρ_pos, hρ_le⟩
  set M_bar := ρ * Real.exp (2 * α * ρ)
  have hM_bar : 0 < M_bar := mul_pos hρ_pos (Real.exp_pos _)
  set ε := min (c₁ / M_bar) (c₂ / M_bar)
  have hε : 0 < ε := lt_min (div_pos hc₁ hM_bar) (div_pos hc₂ hM_bar)
  let ψ : ℝ → ℝ → ℝ := fun q p ↦
    ε * ((q - q₀) * (sy * (p - p₀)) * Real.exp (α * ((q - q₀) + sy * (p - p₀))))
  have hψ_cd : ContDiff ℝ 2 (Function.uncurry ψ) := by
    change ContDiff ℝ 2 (fun z : ℝ × ℝ ↦
      ε * ((z.1 - q₀) * (sy * (z.2 - p₀)) *
        Real.exp (α * ((z.1 - q₀) + sy * (z.2 - p₀)))))
    fun_prop
  have hψ_dQ : ∀ q p, stripDerivQ ψ q p =
      ε * ((sy * (p - p₀) + α * (q - q₀) * (sy * (p - p₀))) *
        Real.exp (α * ((q - q₀) + sy * (p - p₀)))) := fun q p ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - q₀) * (sy * (p - p₀))) (sy * (p - p₀)) q := by
      simpa using ((hasDerivAt_id q).sub_const q₀).mul_const (sy * (p - p₀))
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (α * ((t - q₀) + sy * (p - p₀))))
        (α * Real.exp (α * ((q - q₀) + sy * (p - p₀)))) q := by
      have hin : HasDerivAt (fun t : ℝ ↦ α * ((t - q₀) + sy * (p - p₀))) α q := by
        simpa using ((((hasDerivAt_id q).sub_const q₀).add_const (sy * (p - p₀))).const_mul α)
      exact hin.exp.congr_deriv (by ring)
    rw [stripDerivQ_apply]
    exact (((h1.mul h2).const_mul ε).congr_deriv (by ring)).deriv
  have hψ_dP : ∀ q, ∀ p ∈ Icc (0 : ℝ) 1, stripDerivP ψ q p =
      ε * (sy * ((q - q₀) + α * (q - q₀) * (sy * (p - p₀))) *
        Real.exp (α * ((q - q₀) + sy * (p - p₀)))) := fun q p hp ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (q - q₀) * (sy * (t - p₀))) (sy * (q - q₀)) p :=
      ((((hasDerivAt_id p).sub_const p₀).const_mul sy).const_mul (q - q₀)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (α * ((q - q₀) + sy * (t - p₀))))
        (α * sy * Real.exp (α * ((q - q₀) + sy * (p - p₀)))) p := by
      have hin : HasDerivAt (fun t : ℝ ↦ α * ((q - q₀) + sy * (t - p₀))) (α * sy) p :=
        (((((hasDerivAt_id p).sub_const p₀).const_mul sy).const_add (q - q₀)).const_mul
          α).congr_deriv (by ring)
      exact hin.exp.congr_deriv (by ring)
    rw [stripDerivP_apply]
    exact ((((h1.mul h2).const_mul ε).congr_deriv (by ring)).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one p hp)
  have hψ_dQQ : ∀ q p, stripDerivQQ ψ q p =
      ε * ((2 * α * (sy * (p - p₀)) + α ^ 2 * (q - q₀) * (sy * (p - p₀))) *
        Real.exp (α * ((q - q₀) + sy * (p - p₀)))) := fun q p ↦ by
    rw [stripDerivQQ_apply, show (fun q' ↦ stripDerivQ ψ q' p) =
      fun q' ↦ ε * ((sy * (p - p₀) + α * (q' - q₀) * (sy * (p - p₀))) *
        Real.exp (α * ((q' - q₀) + sy * (p - p₀)))) from funext fun q' ↦ hψ_dQ q' p]
    have h1 : HasDerivAt (fun t : ℝ ↦ sy * (p - p₀) + α * (t - q₀) * (sy * (p - p₀)))
        (α * (sy * (p - p₀))) q :=
      (((((hasDerivAt_id q).sub_const q₀).const_mul α).mul_const
        (sy * (p - p₀))).const_add (sy * (p - p₀))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (α * ((t - q₀) + sy * (p - p₀))))
        (α * Real.exp (α * ((q - q₀) + sy * (p - p₀)))) q := by
      have hin : HasDerivAt (fun t : ℝ ↦ α * ((t - q₀) + sy * (p - p₀))) α q := by
        simpa using ((((hasDerivAt_id q).sub_const q₀).add_const (sy * (p - p₀))).const_mul α)
      exact hin.exp.congr_deriv (by ring)
    exact (((h1.mul h2).const_mul ε).congr_deriv (by ring)).deriv
  have hψ_dQP : ∀ q, ∀ p ∈ Icc (0 : ℝ) 1, stripDerivQP ψ q p =
      ε * (sy * (1 + α * (q - q₀) + α * (sy * (p - p₀)) +
          α ^ 2 * (q - q₀) * (sy * (p - p₀))) *
        Real.exp (α * ((q - q₀) + sy * (p - p₀)))) := fun q p hp ↦ by
    rw [stripDerivQP_apply, show (fun q' ↦ stripDerivP ψ q' p) =
      fun q' ↦ ε * (sy * ((q' - q₀) + α * (q' - q₀) * (sy * (p - p₀))) *
        Real.exp (α * ((q' - q₀) + sy * (p - p₀)))) from funext fun q' ↦ hψ_dP q' p hp]
    have h1 : HasDerivAt (fun t : ℝ ↦ sy * ((t - q₀) + α * (t - q₀) * (sy * (p - p₀))))
        (sy * (1 + α * (sy * (p - p₀)))) q :=
      ((((hasDerivAt_id q).sub_const q₀).add
        ((((hasDerivAt_id q).sub_const q₀).const_mul α).mul_const (sy * (p - p₀)))).const_mul
          sy).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (α * ((t - q₀) + sy * (p - p₀))))
        (α * Real.exp (α * ((q - q₀) + sy * (p - p₀)))) q := by
      have hin : HasDerivAt (fun t : ℝ ↦ α * ((t - q₀) + sy * (p - p₀))) α q := by
        simpa using ((((hasDerivAt_id q).sub_const q₀).add_const (sy * (p - p₀))).const_mul α)
      exact hin.exp.congr_deriv (by ring)
    exact (((h1.mul h2).const_mul ε).congr_deriv (by ring)).deriv
  have hψ_dPP : ∀ q, ∀ p ∈ Icc (0 : ℝ) 1, stripDerivPP ψ q p =
      ε * ((2 * α * (q - q₀) + α ^ 2 * (q - q₀) * (sy * (p - p₀))) *
        Real.exp (α * ((q - q₀) + sy * (p - p₀)))) := fun q p hp ↦ by
    have heq : EqOn (fun p' ↦ stripDerivP ψ q p')
        (fun p' ↦ ε * (sy * ((q - q₀) + α * (q - q₀) * (sy * (p' - p₀))) *
          Real.exp (α * ((q - q₀) + sy * (p' - p₀))))) (Icc (0 : ℝ) 1) :=
      fun p' hp' ↦ hψ_dP q p' hp'
    rw [stripDerivPP_apply, derivWithin_congr heq (heq hp)]
    have h1 : HasDerivAt (fun t : ℝ ↦ sy * ((q - q₀) + α * (q - q₀) * (sy * (t - p₀))))
        (sy ^ 2 * α * (q - q₀)) p :=
      ((((((hasDerivAt_id p).sub_const p₀).const_mul sy).const_mul (α * (q - q₀))).const_add
        (q - q₀)).const_mul sy).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (α * ((q - q₀) + sy * (t - p₀))))
        (α * sy * Real.exp (α * ((q - q₀) + sy * (p - p₀)))) p := by
      have hin : HasDerivAt (fun t : ℝ ↦ α * ((q - q₀) + sy * (t - p₀))) (α * sy) p :=
        (((((hasDerivAt_id p).sub_const p₀).const_mul sy).const_add (q - q₀)).const_mul
          α).congr_deriv (by ring)
      exact hin.exp.congr_deriv (by ring)
    have hd_eq :
        ε * (sy ^ 2 * α * (q - q₀) * Real.exp (α * ((q - q₀) + sy * (p - p₀))) +
          sy * ((q - q₀) + α * (q - q₀) * (sy * (p - p₀))) *
            (α * sy * Real.exp (α * ((q - q₀) + sy * (p - p₀))))) =
        ε * ((2 * α * (q - q₀) + α ^ 2 * (q - q₀) * (sy * (p - p₀))) *
          Real.exp (α * ((q - q₀) + sy * (p - p₀)))) := by
      linear_combination
        ε * (2 * α * (q - q₀) + α ^ 2 * (q - q₀) * (sy * (p - p₀))) *
          Real.exp (α * ((q - q₀) + sy * (p - p₀))) * hsy2
    exact ((((h1.mul h2).const_mul ε).congr_deriv hd_eq).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one p hp)
  set c_lo : ℝ := if sy = 1 then p₀ else p₀ - ρ
  set c_hi : ℝ := if sy = 1 then p₀ + ρ else p₀
  have hc_lt : c_lo < c_hi := by
    rcases hsy with rfl | rfl
    · simp only [c_lo, c_hi, ite_true]; linarith
    · simp only [c_lo, c_hi, show (-1 : ℝ) ≠ 1 by norm_num, ite_false]; linarith
  have hc_lo_0 : 0 ≤ c_lo := by
    rcases hsy with rfl | rfl
    · simp only [c_lo, ite_true]
      simpa using (hstrip 0 ⟨le_rfl, hρ₀.le⟩ 0 ⟨le_rfl, hρ₀.le⟩).1
    · simp only [c_lo, show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
      have h := (hstrip 0 ⟨le_rfl, hρ₀.le⟩ ρ ⟨hρ_pos.le, hρ_le⟩).1
      linarith
  have hc_hi_1 : c_hi ≤ 1 := by
    rcases hsy with rfl | rfl
    · simp only [c_hi, ite_true]
      have h := (hstrip 0 ⟨le_rfl, hρ₀.le⟩ ρ ⟨hρ_pos.le, hρ_le⟩).2
      linarith
    · simp only [c_hi, show (-1 : ℝ) ≠ 1 by norm_num, ite_false]
      simpa using (hstrip 0 ⟨le_rfl, hρ₀.le⟩ 0 ⟨le_rfl, hρ₀.le⟩).2
  have hIcc_y : ∀ p : ℝ, p ∈ Icc c_lo c_hi ↔ sy * (p - p₀) ∈ Icc 0 ρ := fun p ↦ by
    rcases hsy with rfl | rfl
    · simp only [c_lo, c_hi, ite_true, one_mul, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    · simp only [c_lo, c_hi, show (-1 : ℝ) ≠ 1 by norm_num, ite_false, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
  have hIoo_y : ∀ p : ℝ, p ∈ Ioo c_lo c_hi ↔ sy * (p - p₀) ∈ Ioo 0 ρ := fun p ↦ by
    rcases hsy with rfl | rfl
    · simp only [c_lo, c_hi, ite_true, one_mul, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    · simp only [c_lo, c_hi, show (-1 : ℝ) ≠ 1 by norm_num, ite_false, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
  have hcoord : ∀ q p : ℝ,
      q = q₀ + (q - q₀) ∧ p = p₀ + sy * (sy * (p - p₀)) := fun q p ↦
    ⟨by ring, by linear_combination -(p - p₀) * hsy2⟩
  have hle_rect := hcomp q₀ (q₀ + ρ) c_lo c_hi (by linarith) hc_lo_0 hc_lt hc_hi_1 ψ
    hψ_cd.contDiffOn ?_ ?_
  · refine ⟨ρ, ⟨hρ_pos, hρ_le⟩, ε, hε, fun t ht ↦ ?_⟩
    have hq_mem : q₀ + t ∈ Icc q₀ (q₀ + ρ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hp_mem : p₀ + sy * t ∈ Icc c_lo c_hi := by
      rw [hIcc_y]
      have : sy * (p₀ + sy * t - p₀) = t := by linear_combination t * hsy2
      rwa [this]
    have hle := hle_rect (q₀ + t) hq_mem (p₀ + sy * t) hp_mem
    have hψ_val : ψ (q₀ + t) (p₀ + sy * t) = ε * (t ^ 2 * Real.exp (2 * α * t)) := by
      dsimp only [ψ]
      have hsy_t : sy * (p₀ + sy * t - p₀) = t := by linear_combination t * hsy2
      rw [add_sub_cancel_left, hsy_t, show α * (t + t) = 2 * α * t by ring]; ring
    rw [hψ_val] at hle
    have hexp_ge : 1 ≤ Real.exp (2 * α * t) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hα0.le) ht.1)
    have hmul : ε * t ^ 2 * 1 ≤ ε * t ^ 2 * Real.exp (2 * α * t) :=
      mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg hε.le (sq_nonneg t))
    linarith
  · intro q hq p hp
    set x := q - q₀
    set y := sy * (p - p₀)
    have hx0 : 0 < x := by linarith [hq.1]
    have hxρ : x < ρ := by linarith [hq.2]
    have hy_mem : y ∈ Ioo 0 ρ := (hIoo_y p).mp hp
    have hy0 : 0 < y := hy_mem.1
    have hyρ : y < ρ := hy_mem.2
    have hp_open : p ∈ Ioo (0 : ℝ) 1 := ⟨hc_lo_0.trans_lt hp.1, hp.2.trans_le hc_hi_1⟩
    have hp_Icc : p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp_open
    rw [hψ_dQQ, hψ_dQP _ _ hp_Icc, hψ_dPP _ _ hp_Icc, hψ_dQ, hψ_dP _ _ hp_Icc]
    set E := Real.exp (α * (x + y))
    have hE : 0 < E := Real.exp_pos _
    set r12 := stripDerivQ u₁ q p / stripDerivP u₁ q p
    set a11 := (1 + (stripDerivQ u₁ q p) ^ 2) / (stripDerivP u₁ q p) ^ 2
    have ⟨ha00_ge, ha11_ge⟩ := hA_diag q p hp_open
    have hr12_le : |r12| ≤ K * (x + y) := by
      have h := ha12 x ⟨hx0, hxρ.trans_le hρ_le⟩ y ⟨hy0, hyρ.trans_le hρ_le⟩
      rwa [← (hcoord q p).1, ← (hcoord q p).2] at h
    have habsQ : |ε * ((y + α * x * y) * E)| = ε * ((y + α * x * y) * E) :=
      abs_of_nonneg (by positivity)
    have habsP : |ε * (sy * (x + α * x * y) * E)| = ε * ((x + α * x * y) * E) := by
      rw [abs_mul, abs_of_pos hε, abs_mul, abs_mul, hsy_abs, one_mul,
        abs_of_nonneg (by positivity : 0 ≤ x + α * x * y), abs_of_pos hE]
    change 0 ≤ ε * ((2 * α * y + α ^ 2 * x * y) * E) -
      2 * r12 * (ε * (sy * (1 + α * x + α * y + α ^ 2 * x * y) * E)) +
      a11 * (ε * ((2 * α * x + α ^ 2 * x * y) * E)) -
      β * (|ε * ((y + α * x * y) * E)| + |ε * (sy * (x + α * x * y) * E)|)
    rw [habsQ, habsP]
    have hfac :
        ε * ((2 * α * y + α ^ 2 * x * y) * E) -
          2 * r12 * (ε * (sy * (1 + α * x + α * y + α ^ 2 * x * y) * E)) +
          a11 * (ε * ((2 * α * x + α ^ 2 * x * y) * E)) -
          β * (ε * ((y + α * x * y) * E) + ε * ((x + α * x * y) * E)) =
        ε * E * ((2 * α * y + α ^ 2 * x * y) + a11 * (2 * α * x + α ^ 2 * x * y) -
          2 * r12 * sy * (1 + α * (x + y) + α ^ 2 * x * y) -
          β * (y + α * x * y) - β * (x + α * x * y)) := by ring
    rw [hfac]
    refine mul_nonneg (mul_nonneg hε.le hE.le) ?_
    have hterm1 : lamE * (2 * α * y + α ^ 2 * x * y) ≤ 2 * α * y + α ^ 2 * x * y := by
      simpa using mul_le_mul_of_nonneg_right ha00_ge (by positivity : 0 ≤ 2 * α * y + α ^ 2 * x * y)
    have hterm2 : lamE * (2 * α * x + α ^ 2 * x * y) ≤ a11 * (2 * α * x + α ^ 2 * x * y) :=
      mul_le_mul_of_nonneg_right ha11_ge (by positivity)
    have hcross_abs : |2 * r12 * sy * (1 + α * (x + y) + α ^ 2 * x * y)| ≤
        2 * K * (x + y) * (1 + α * (x + y) + α ^ 2 * x * y) := by
      have hpos_br : 0 ≤ 1 + α * (x + y) + α ^ 2 * x * y := by positivity
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hsy_abs, mul_one,
        abs_of_nonneg hpos_br]
      exact mul_le_mul_of_nonneg_right (by linarith) hpos_br
    have hcross_le : 2 * r12 * sy * (1 + α * (x + y) + α ^ 2 * x * y) ≤
        2 * K * (x + y) + 4 * K * α * ρ * (x + y) + 4 * K * α ^ 2 * ρ * (x * y) := by
      have h1 := (abs_le.mp hcross_abs).2
      have hxy_sum : x + y ≤ 2 * ρ := by linarith
      have hsq : (x + y) * (x + y) ≤ 2 * ρ * (x + y) :=
        mul_le_mul_of_nonneg_right hxy_sum (by linarith)
      have hmul_xy : (x + y) * (x * y) ≤ 2 * ρ * (x * y) :=
        mul_le_mul_of_nonneg_right hxy_sum (mul_nonneg hx0.le hy0.le)
      have h2Kα : 2 * K * α * ((x + y) * (x + y)) ≤ 2 * K * α * (2 * ρ * (x + y)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h2Kα2 : 2 * K * α ^ 2 * ((x + y) * (x * y)) ≤ 2 * K * α ^ 2 * (2 * ρ * (x * y)) :=
        mul_le_mul_of_nonneg_left hmul_xy (by positivity)
      linarith
    have hbr1 : 0 ≤ (x + y) * (2 * α * lamE - 2 * K - β - 4 * K * α * ρ) :=
      mul_nonneg (by linarith) (by linarith)
    have hbr2 : 0 ≤ (x * y) * (2 * α ^ 2 * lamE - 2 * α * β - 4 * K * α ^ 2 * ρ) := by
      refine mul_nonneg (mul_nonneg hx0.le hy0.le) ?_
      have h1 : 0 ≤ α * (α * lamE - 2 * β) := mul_nonneg hα0.le (by linarith)
      have h2 : 0 ≤ α ^ 2 * (lamE - 4 * K * ρ) := mul_nonneg (sq_nonneg α) (by linarith)
      linarith
    linarith
  · intro q hq p hp hbdry
    set x := q - q₀
    set y := sy * (p - p₀)
    have hx : x ∈ Icc 0 ρ := ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hy : y ∈ Icc 0 ρ := (hIcc_y p).mp hp
    have hxy_cases : x = 0 ∨ x = ρ ∨ y = 0 ∨ y = ρ := by
      rcases hbdry with rfl | rfl | rfl | rfl
      · exact Or.inl (sub_self _)
      · exact Or.inr (Or.inl (by ring))
      · rcases hsy with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (by simp [y, c_lo])))
        · exact Or.inr (Or.inr (Or.inr (by simp [y, c_lo, show (-1 : ℝ) ≠ 1 by norm_num])))
      · rcases hsy with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (by simp [y, c_hi])))
        · exact Or.inr (Or.inr (Or.inl (by simp [y, c_hi, show (-1 : ℝ) ≠ 1 by norm_num])))
    have hw_val : u₁ q p - u₂ q p =
        u₁ (q₀ + x) (p₀ + sy * y) - u₂ (q₀ + x) (p₀ + sy * y) := by
      rw [← (hcoord q p).1, ← (hcoord q p).2]
    rw [hw_val]
    change ε * (x * y * Real.exp (α * (x + y))) ≤ _
    rcases hxy_cases with hx0 | hxρ | hy0 | hyρ
    · rw [hx0, zero_mul, zero_mul, mul_zero]
      exact hw_nonneg 0 ⟨le_rfl, hρ₀.le⟩ y ⟨hy.1, hy.2.trans hρ_le⟩
    · rw [hxρ]
      have hexp : Real.exp (α * (ρ + y)) ≤ Real.exp (2 * α * ρ) :=
        Real.exp_le_exp.mpr (by nlinarith [hy.2])
      have hε_le : ε ≤ c₂ / M_bar := min_le_right _ _
      have h1 : ε * (ρ * y * Real.exp (α * (ρ + y))) ≤ ε * (M_bar * y) := by
        have : ρ * y * Real.exp (α * (ρ + y)) ≤ M_bar * y := by
          dsimp only [M_bar]; nlinarith [mul_nonneg hρ_pos.le hy.1]
        exact mul_le_mul_of_nonneg_left this hε.le
      have h2 : ε * (M_bar * y) ≤ c₂ * y := by
        have : ε * M_bar ≤ c₂ := (le_div_iff₀ hM_bar).mp hε_le
        nlinarith [hy.1]
      linarith [hcx y hy]
    · rw [hy0, mul_zero, zero_mul, mul_zero]
      exact hw_nonneg x ⟨hx.1, hx.2.trans hρ_le⟩ 0 ⟨le_rfl, hρ₀.le⟩
    · rw [hyρ]
      have hexp : Real.exp (α * (x + ρ)) ≤ Real.exp (2 * α * ρ) :=
        Real.exp_le_exp.mpr (by nlinarith [hx.2])
      have hε_le : ε ≤ c₁ / M_bar := min_le_left _ _
      have h1 : ε * (x * ρ * Real.exp (α * (x + ρ))) ≤ ε * (M_bar * x) := by
        have : x * ρ * Real.exp (α * (x + ρ)) ≤ M_bar * x := by
          dsimp only [M_bar]; nlinarith [mul_nonneg hρ_pos.le hx.1]
        exact mul_le_mul_of_nonneg_left this hε.le
      have h2 : ε * (M_bar * x) ≤ c₁ * x := by
        have : ε * M_bar ≤ c₁ := (le_div_iff₀ hM_bar).mp hε_le
        nlinarith [hx.1]
      linarith [hcy x hx]

private lemma diag_second_deriv_pos_of_quad_lower {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip) {q₀ p₀ sy ρ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) (hstrip : ∀ t ∈ Icc 0 ρ, p₀ + sy * t ∈ Icc (0 : ℝ) 1)
    (h0 : w q₀ p₀ = 0) (h1 : stripDerivQ w q₀ p₀ + sy * stripDerivP w q₀ p₀ = 0)
    (hquad : ∀ t ∈ Icc 0 ρ, ε * t ^ 2 ≤ w (q₀ + t) (p₀ + sy * t)) :
    ε ≤ stripDerivQQ w q₀ p₀ + 2 * sy * stripDerivQP w q₀ p₀ +
      sy ^ 2 * stripDerivPP w q₀ p₀ := by
  let φ : ℝ → ℝ := fun t ↦ w (q₀ + t) (p₀ + sy * t)
  let φ' : ℝ → ℝ := fun t ↦ stripDerivQ w (q₀ + t) (p₀ + sy * t) +
    sy * stripDerivP w (q₀ + t) (p₀ + sy * t)
  let φ'' : ℝ → ℝ := fun t ↦ stripDerivQQ w (q₀ + t) (p₀ + sy * t) +
    2 * sy * stripDerivQP w (q₀ + t) (p₀ + sy * t) +
    sy ^ 2 * stripDerivPP w (q₀ + t) (p₀ + sy * t)
  have hcurve : ∀ t ∈ Icc 0 ρ, (q₀ + t, p₀ + sy * t) ∈ closedUnitStrip :=
    fun t ht ↦ ⟨mem_univ _, hstrip t ht⟩
  have hd_curve : ∀ t : ℝ, HasDerivWithinAt (fun s : ℝ ↦ (q₀ + s, p₀ + sy * s))
      ((1 : ℝ), sy) (Icc 0 ρ) t := fun t ↦
    (((hasDerivAt_id t).const_add q₀).hasDerivWithinAt).prodMk
      (((((hasDerivAt_id t).const_mul sy).const_add p₀).congr_deriv (by ring)).hasDerivWithinAt)
  have hd_comp : ∀ u : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip →
      ∀ t ∈ Icc 0 ρ, HasDerivWithinAt (fun s : ℝ ↦ u (q₀ + s) (p₀ + sy * s))
        (stripDerivQ u (q₀ + t) (p₀ + sy * t) + sy * stripDerivP u (q₀ + t) (p₀ + sy * t))
        (Icc 0 ρ) t := by
    intro u hu t ht
    have hdiff := (hu.differentiableOn one_ne_zero) (q₀ + t, p₀ + sy * t) (hcurve t ht)
    have hc := hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt t (hd_curve t) hcurve
    have hdecomp : ((1 : ℝ), sy) =
        (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + sy • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hval : fderivWithin ℝ (Function.uncurry u) closedUnitStrip
        (q₀ + t, p₀ + sy * t) (1, sy) =
        stripDerivQ u (q₀ + t) (p₀ + sy * t) +
          sy * stripDerivP u (q₀ + t) (p₀ + sy * t) := by
      rw [hdecomp, map_add, map_smul, map_smul, one_smul, smul_eq_mul,
        stripDerivQ_eq_fderivWithin_of_contDiffOn_one hu (hstrip t ht),
        stripDerivP_eq_fderivWithin_of_contDiffOn_one hu (hstrip t ht)]
    rwa [hval] at hc
  have hdφ : ∀ t ∈ Icc 0 ρ, HasDerivWithinAt φ (φ' t) (Icc 0 ρ) t :=
    hd_comp w (hw.of_le one_le_two)
  have hdφ' : ∀ t ∈ Icc 0 ρ, HasDerivWithinAt φ' (φ'' t) (Icc 0 ρ) t := by
    intro t ht
    have hQ := hd_comp (stripDerivQ w) (contDiffOn_stripDerivQ_of_contDiffOn_two hw) t ht
    have hP := hd_comp (stripDerivP w) (contDiffOn_stripDerivP_of_contDiffOn_two hw) t ht
    have hschwarz : stripDerivP (stripDerivQ w) (q₀ + t) (p₀ + sy * t) =
        stripDerivQP w (q₀ + t) (p₀ + sy * t) :=
      derivWithin_stripDerivQ_eq_stripDerivQP hw (hstrip t ht)
    refine (hQ.add (hP.const_mul sy)).congr_deriv ?_
    rw [hschwarz]; dsimp only [φ'']
    change stripDerivQQ w (q₀ + t) (p₀ + sy * t) +
      sy * stripDerivQP w (q₀ + t) (p₀ + sy * t) +
      sy * (stripDerivQP w (q₀ + t) (p₀ + sy * t) +
        sy * stripDerivPP w (q₀ + t) (p₀ + sy * t)) = _
    ring
  have hφ''_cont : ContinuousOn φ'' (Icc 0 ρ) := by
    have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hw
    have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hw
    have hemb : ContinuousOn (fun s : ℝ ↦ (q₀ + s, p₀ + sy * s)) (Icc 0 ρ) := by fun_prop
    have hQQ := (continuousOn_stripDerivQ_of_contDiffOn_one hQ1).comp hemb hcurve
    have hQP := (continuousOn_stripDerivQ_of_contDiffOn_one hP1).comp hemb hcurve
    have hPP := (continuousOn_stripDerivP_of_contDiffOn_one hP1).comp hemb hcurve
    exact (hQQ.add (continuousOn_const.mul hQP)).add (continuousOn_const.mul hPP)
  have hclose : ∀ t ∈ Ioc 0 ρ, ∃ c ∈ Ioo 0 t, ε ≤ φ'' c := by
    intro t ht
    have hsub1 : Icc 0 t ⊆ Icc 0 ρ := Icc_subset_Icc_right ht.2
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      fun s hs ↦ ((hdφ s (hsub1 hs)).continuousWithinAt).mono hsub1
    have hφ_diff : ∀ s ∈ Ioo 0 t, HasDerivAt φ (φ' s) s := fun s hs ↦
      (hdφ s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    obtain ⟨t₁, ht₁, hmv1⟩ := exists_hasDerivAt_eq_slope φ φ' ht.1 hφ_cont hφ_diff
    have hsub2 : Icc 0 t₁ ⊆ Icc 0 ρ := Icc_subset_Icc_right (ht₁.2.le.trans ht.2)
    have hφ'_cont : ContinuousOn φ' (Icc 0 t₁) :=
      fun s hs ↦ ((hdφ' s (hsub2 hs)).continuousWithinAt).mono hsub2
    have hφ'_diff : ∀ s ∈ Ioo 0 t₁, HasDerivAt φ' (φ'' s) s := fun s hs ↦
      (hdφ' s ⟨hs.1.le, hs.2.le.trans (ht₁.2.le.trans ht.2)⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le (ht₁.2.le.trans ht.2)))
    obtain ⟨t₂, ht₂, hmv2⟩ :=
      exists_hasDerivAt_eq_slope φ' φ'' ht₁.1 hφ'_cont hφ'_diff
    have hφ0 : φ 0 = 0 := by simpa [φ] using h0
    have hφ'0 : φ' 0 = 0 := by simpa [φ'] using h1
    rw [hφ0, sub_zero, sub_zero, eq_div_iff ht.1.ne'] at hmv1
    rw [hφ'0, sub_zero, sub_zero, eq_div_iff ht₁.1.ne'] at hmv2
    have hprod : φ t = t * t₁ * φ'' t₂ := by
      calc φ t = φ' t₁ * t := hmv1.symm
        _ = (φ'' t₂ * t₁) * t := by rw [hmv2]
        _ = t * t₁ * φ'' t₂ := by ring
    have hlb : ε * t ^ 2 ≤ t * t₁ * φ'' t₂ := hprod ▸ hquad t ⟨ht.1.le, ht.2⟩
    have hφ''_pos : 0 < φ'' t₂ := by
      by_contra hle; push Not at hle
      have : t * t₁ * φ'' t₂ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.1.le ht₁.1.le) hle
      nlinarith [sq_pos_of_pos ht.1]
    have hle_t2 : ε * t ^ 2 ≤ t ^ 2 * φ'' t₂ := by
      have : t * t₁ * φ'' t₂ ≤ t * t * φ'' t₂ := by
        nlinarith [ht₁.2, mul_pos ht.1 hφ''_pos]
      nlinarith
    exact ⟨t₂, ⟨ht₂.1, ht₂.2.trans ht₁.2⟩, by nlinarith [sq_pos_of_pos ht.1]⟩
  by_contra hlt
  push Not at hlt
  have hlt0 : φ'' 0 < ε := by simpa [φ''] using hlt
  have hev := (hφ''_cont 0 (left_mem_Icc.mpr hρ.le)).eventually (Iio_mem_nhds hlt0)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev
  set t := min (δ / 2) ρ
  have ht : t ∈ Ioc 0 ρ := ⟨lt_min (by positivity) hρ, min_le_right _ _⟩
  obtain ⟨c, hc, hc_ge⟩ := hclose t ht
  have hc_ball : c ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact hc.2.trans_le ((min_le_left _ _).trans (by linarith))
  have hc_lt : φ'' c < ε := hδ_prop ⟨hc_ball, ⟨hc.1.le, hc.2.le.trans ht.2⟩⟩
  linarith

private lemma exists_lip_stripDerivQ {γ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : MemStripC2Holder γ u) :
    ∃ B ≥ 0, ∀ q₀ : ℝ, ∀ p₀ ∈ Icc (0 : ℝ) 1, ∀ q : ℝ,
      ∀ p ∈ Icc (0 : ℝ) 1,
      |stripDerivQ u q p - stripDerivQ u q₀ p₀| ≤ B * (|q - q₀| + |p - p₀|) := by
  obtain ⟨B, _, hB, _, hbdd, _⟩ := hu.exists_common_bounds
  refine ⟨B, hB, fun q₀ p₀ hp₀ q p hp ↦ ?_⟩
  have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hu.contDiffOn
  have h1 : |stripDerivQ u q p - stripDerivQ u q₀ p| ≤ B * |q - q₀| := by
    have hdiff : ∀ x ∈ Set.univ, HasDerivAt (fun q' ↦ stripDerivQ u q' p)
        (stripDerivQQ u x p) x := fun x _ ↦ by
      have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one hQ1 (q := x) hp
      rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hQ1 hp] at hd
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun q' ↦ stripDerivQ u q' p)
      (s := Set.univ) (fun x _ ↦ (hdiff x trivial).differentiableAt)
      (fun x _ ↦ by
        rw [(hdiff x trivial).deriv, Real.norm_eq_abs]
        exact (hbdd (x, p) ⟨mem_univ x, hp⟩).2.2.2.1)
      convex_univ (mem_univ q₀) (mem_univ q)
    simpa [Real.norm_eq_abs] using hlip
  have h2 : |stripDerivQ u q₀ p - stripDerivQ u q₀ p₀| ≤ B * |p - p₀| := by
    have hcont : ContinuousOn (fun p' ↦ stripDerivQ u q₀ p') (Icc (0 : ℝ) 1) :=
      (continuousOn_stripDerivQ_of_contDiffOn_one (hu.contDiffOn.of_le one_le_two)).comp
        (continuousOn_const.prodMk continuousOn_id) (fun _ hp' ↦ ⟨mem_univ q₀, hp'⟩)
    have hdiff : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun p' ↦ stripDerivQ u q₀ p')
        (stripDerivQP u q₀ y) y := fun y hy ↦ by
      have hy_Icc : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
      have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hQ1 (q := q₀) hy_Icc
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hQ1 hy_Icc, stripDerivP_apply,
        derivWithin_stripDerivQ_eq_stripDerivQP hu.contDiffOn hy_Icc] at hd
      exact hd.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
    have hbd_seg : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        |stripDerivQ u q₀ b - stripDerivQ u q₀ a| ≤ B * (b - a) := by
      intro a b ha hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun p' ↦ stripDerivQ u q₀ p')
          (fun p' ↦ stripDerivQP u q₀ p') hlt (hcont.mono hsub)
          (fun y hy ↦ hdiff y ⟨ha.1.trans_lt hy.1, hy.2.trans_le hb.2⟩)
        rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
        have hcB : |stripDerivQP u q₀ c| ≤ B :=
          (hbdd (q₀, c) ⟨mem_univ q₀, hsub (Ioo_subset_Icc_self hc)⟩).2.2.2.2.1
        rw [← hmv, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        exact mul_le_mul_of_nonneg_right hcB (sub_nonneg.mpr hab)
    rcases le_total p₀ p with hle | hle
    · simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using hbd_seg p₀ p hp₀ hp hle
    · rw [abs_sub_comm, abs_sub_comm p p₀, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hbd_seg p p₀ hp hp₀ hle
  calc |stripDerivQ u q p - stripDerivQ u q₀ p₀|
      = |(stripDerivQ u q p - stripDerivQ u q₀ p) +
          (stripDerivQ u q₀ p - stripDerivQ u q₀ p₀)| := by ring_nf
    _ ≤ |stripDerivQ u q p - stripDerivQ u q₀ p| +
          |stripDerivQ u q₀ p - stripDerivQ u q₀ p₀| := abs_add_le _ _
    _ ≤ B * |q - q₀| + B * |p - p₀| := add_le_add h1 h2
    _ = B * (|q - q₀| + |p - p₀|) := by ring

/-- **Serrin's top-corner lemma** at $(\lambda, 1)$ for the reflected difference
$v^\lambda(q, p) = h(2\lambda - q, p) - h(q, p)$: if $v^\lambda > 0$ on
$(\lambda, \infty) \times (0, 1]$ and $h_q(\lambda, p) < 0$ on $(0, 1)$, then
$h_q(\lambda, 1) < 0$. -/
theorem djDiff_serrin_top_corner {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) (lam : ℝ)
    (hpos : ∀ q > lam, ∀ p ∈ Ioc (0 : ℝ) 1, 0 < h (2 * lam - q) p - h q p)
    (hwall : ∀ p ∈ Ioo (0 : ℝ) 1, stripDerivQ h lam p < 0) :
    stripDerivQ h lam 1 < 0 := by
  have hQ_cont : ContinuousOn (fun p ↦ stripDerivQ h lam p) (Icc (0 : ℝ) 1) :=
    (continuousOn_stripDerivQ_of_contDiffOn_one
      (hh.memStripC2Holder.contDiffOn.of_le one_le_two)).comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hp ↦ ⟨mem_univ lam, hp⟩)
  have hle0 : stripDerivQ h lam 1 ≤ 0 := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n + 2 : ℝ))
        atTop (𝓝[Icc (0 : ℝ) 1] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ ?_)
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun n ↦ by simp only [Function.comp_apply]; push_cast; ring
        simpa using tendsto_const_nhds.sub h0
      · have hpos_d : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hle1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one hpos_d).mpr (by linarith)
        exact ⟨by linarith, by linarith [div_pos one_pos hpos_d]⟩
    refine le_of_tendsto ((hQ_cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp hlim)
      (Eventually.of_forall fun n ↦ (hwall _ ?_).le)
    have hpos_d : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one hpos_d).mpr (by linarith)
    exact ⟨by linarith, by linarith [div_pos one_pos hpos_d]⟩
  refine lt_of_le_of_ne hle0 fun hq0 ↦ ?_
  have hqp0 : stripDerivQP h lam 1 = 0 :=
    stripDerivQP_eq_zero_of_top_bernoulli_of_stripDerivQ_eq_zero hh hq0
  let u₁ : ℝ → ℝ → ℝ := horizShift (-2 * lam) (horizReflect h)
  have hu₁ : IsDubreilJacotinHeightSolution γ ω r u₁ :=
    (hh.horizReflect).horizShift (-2 * lam)
  have hu₁_eq : ∀ q p, u₁ q p = h (2 * lam - q) p := fun q p ↦ by
    simp [u₁, horizShift_apply, horizReflect_apply]; ring_nf
  have hu₁_dQ : ∀ q p, stripDerivQ u₁ q p = -stripDerivQ h (2 * lam - q) p := fun q p ↦ by
    simp only [u₁, stripDerivQ_horizShift, stripDerivQ_horizReflect]; ring_nf
  have hu₁_dP : ∀ q p, stripDerivP u₁ q p = stripDerivP h (2 * lam - q) p := fun q p ↦ by
    simp only [u₁, stripDerivP_horizShift, stripDerivP_horizReflect]; ring_nf
  have hu₁_dQQ : ∀ q p, stripDerivQQ u₁ q p = stripDerivQQ h (2 * lam - q) p := fun q p ↦ by
    simp only [u₁, stripDerivQQ_horizShift, stripDerivQQ_horizReflect]; ring_nf
  have hu₁_dQP : ∀ q p, stripDerivQP u₁ q p = -stripDerivQP h (2 * lam - q) p :=
    fun q p ↦ by simp only [u₁, stripDerivQP_horizShift, stripDerivQP_horizReflect]; ring_nf
  have hu₁_dPP : ∀ q p, stripDerivPP u₁ q p = stripDerivPP h (2 * lam - q) p := fun q p ↦ by
    simp only [u₁, stripDerivPP_horizShift, stripDerivPP_horizReflect]; ring_nf
  obtain ⟨δ, hδ, hδ_le⟩ := hu₁.exists_pos_le_stripDerivP
  obtain ⟨B_lip, hB_lip, hlip⟩ := exists_lip_stripDerivQ hu₁.memStripC2Holder
  have hu₁_q0 : stripDerivQ u₁ lam 1 = 0 := by
    rw [hu₁_dQ, show 2 * lam - lam = lam by ring, hq0, neg_zero]
  set w : ℝ → ℝ → ℝ := fun q p ↦ u₁ q p - h q p
  have hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hu₁.memStripC2Holder.contDiffOn.sub hh.memStripC2Holder.contDiffOn
  obtain ⟨ρ, hρ, ε, hε, hquad⟩ := serrin_corner_diagonal_lower_bound hω hu₁ hh
    (q₀ := lam) (p₀ := 1) (sy := -1) (ρ₀ := 1 / 2) (K := B_lip / δ)
    (Or.inr rfl) (by norm_num) (div_nonneg hB_lip hδ.le)
    (fun _ _ y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    (fun _ _ y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    (fun x hx y hy ↦ by
      have hp_Icc : 1 + -1 * y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hnum := hlip lam 1 (right_mem_Icc.mpr zero_le_one) (lam + x) (1 + -1 * y) hp_Icc
      rw [hu₁_q0, sub_zero, add_sub_cancel_left,
        show (1 + -1 * y) - 1 = -y by ring, abs_neg, abs_of_pos hx.1, abs_of_pos hy.1] at hnum
      have hden : δ ≤ stripDerivP u₁ (lam + x) (1 + -1 * y) :=
        hδ_le (lam + x, 1 + -1 * y) ⟨mem_univ _, hp_Icc⟩
      rw [abs_div, abs_of_pos (hδ.trans_le hden), div_mul_eq_mul_div]
      exact div_le_div₀ (mul_nonneg hB_lip (by linarith [hx.1, hy.1])) hnum hδ hden)
    (fun x hx y hy ↦ by
      rw [hu₁_eq]
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simp [show 2 * lam - lam = lam by ring]
      · exact (hpos (lam + x) (by linarith) (1 + -1 * y)
          ⟨by linarith [hy.2], by linarith [hy.1]⟩).le)
    (fun ρ' hρ' ↦ by
      have hp_open : 1 + -1 * ρ' ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hρ'.2], by linarith [hρ'.1]⟩
      have hp_Icc : 1 + -1 * ρ' ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp_open
      have hd_w : HasDerivAt (fun x : ℝ ↦ w (lam + x) (1 + -1 * ρ'))
          (-2 * stripDerivQ h lam (1 + -1 * ρ')) 0 := by
        have hdq := hasDerivAt_stripDerivQ_of_contDiffOn_one (hw_cd.of_le one_le_two)
          (q := lam) hp_Icc
        rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one (hw_cd.of_le one_le_two) hp_Icc,
          (stripDeriv_sub hu₁.memStripC2Holder.contDiffOn
            hh.memStripC2Holder.contDiffOn hp_Icc).1,
          hu₁_dQ, show 2 * lam - lam = lam by ring] at hdq
        have hdq' : HasDerivAt (fun q' ↦ w q' (1 + -1 * ρ'))
            (-stripDerivQ h lam (1 + -1 * ρ') - stripDerivQ h lam (1 + -1 * ρ')) (lam + 0) := by
          simpa using hdq
        have hcomp := hdq'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add lam)
        exact hcomp.congr_deriv (by ring)
      have hcont_seg : ContinuousOn (fun x : ℝ ↦ w (lam + x) (1 + -1 * ρ')) (Icc 0 ρ') :=
        hw_cd.continuousOn.comp
          ((continuousOn_const.add continuousOn_id).prodMk continuousOn_const)
          (fun _ _ ↦ ⟨mem_univ _, hp_Icc⟩)
      exact exists_pos_mul_le_of_zero_deriv_pos hρ'.1 (by linarith [hwall _ hp_open]) hcont_seg
        (by simp [hu₁_eq, show 2 * lam - lam = lam by ring])
        hd_w.hasDerivWithinAt
        (fun x hx ↦ by
          rw [hu₁_eq]
          exact hpos (lam + x) (by linarith [hx.1]) (1 + -1 * ρ') (Ioo_subset_Ioc_self hp_open)))
    (fun ρ' hρ' ↦ by
      have hcont_seg : ContinuousOn (fun y : ℝ ↦ w (lam + ρ') (1 + -1 * y)) (Icc 0 ρ') :=
        hw_cd.continuousOn.comp
          (continuousOn_const.prodMk
            (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
          (fun y hy ↦ by
            simp only [Pi.add_apply, Pi.mul_apply, id_eq]
            exact ⟨mem_univ _, ⟨by linarith [hy.2, hρ'.2], by linarith [hy.1]⟩⟩)
      obtain ⟨y₁, hy₁, hy₁_min⟩ :=
        isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hρ'.1.le) hcont_seg
      have hm : 0 < w (lam + ρ') (1 + -1 * y₁) := by
        change 0 < u₁ (lam + ρ') (1 + -1 * y₁) - h (lam + ρ') (1 + -1 * y₁)
        rw [hu₁_eq]
        exact hpos (lam + ρ') (by linarith [hρ'.1]) (1 + -1 * y₁)
          ⟨by linarith [hy₁.2, hρ'.2], by linarith [hy₁.1]⟩
      refine ⟨w (lam + ρ') (1 + -1 * y₁) / ρ', div_pos hm hρ'.1, fun y hy ↦ ?_⟩
      calc w (lam + ρ') (1 + -1 * y₁) / ρ' * y
          ≤ w (lam + ρ') (1 + -1 * y₁) / ρ' * ρ' :=
            mul_le_mul_of_nonneg_left hy.2 (div_nonneg hm.le hρ'.1.le)
        _ = w (lam + ρ') (1 + -1 * y₁) := div_mul_cancel₀ _ hρ'.1.ne'
        _ ≤ w (lam + ρ') (1 + -1 * y) := hy₁_min hy)
  have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨hdQ, hdP, hdQQ, hdQP, hdPP⟩ :=
    stripDeriv_sub hu₁.memStripC2Holder.contDiffOn hh.memStripC2Holder.contDiffOn hp1 (q := lam)
  have hw0 : w lam 1 = 0 := by simp [w, hu₁_eq, show 2 * lam - lam = lam by ring]
  have hwQ : stripDerivQ w lam 1 = 0 := by
    rw [hdQ, hu₁_dQ, show 2 * lam - lam = lam by ring, hq0]; ring
  have hwP : stripDerivP w lam 1 = 0 := by
    rw [hdP, hu₁_dP, show 2 * lam - lam = lam by ring, sub_self]
  have hwQQ : stripDerivQQ w lam 1 = 0 := by
    rw [hdQQ, hu₁_dQQ, show 2 * lam - lam = lam by ring, sub_self]
  have hwQP : stripDerivQP w lam 1 = 0 := by
    rw [hdQP, hu₁_dQP, show 2 * lam - lam = lam by ring, hqp0]; ring
  have hwPP : stripDerivPP w lam 1 = 0 := by
    rw [hdPP, hu₁_dPP, show 2 * lam - lam = lam by ring, sub_self]
  have hcontra := diag_second_deriv_pos_of_quad_lower hw_cd (q₀ := lam) (p₀ := 1) (sy := -1)
    hρ.1 hε (fun t ht ↦ ⟨by linarith [ht.2, hρ.2], by linarith [ht.1]⟩)
    hw0 (by rw [hwQ, hwP]; ring) hquad
  rw [hwQQ, hwQP, hwPP] at hcontra
  linarith

/-- **Serrin's bottom-corner lemma** at $(\lambda, 0)$ for the reflected difference
$v^\lambda(q, p) = h(2\lambda - q, p) - h(q, p)$: if $v^\lambda > 0$ on
$(\lambda, \infty) \times (0, 1)$, $v^\lambda_p(q, 0) > 0$ for all $q > \lambda$, and
$h_q(\lambda, p) < 0$ on $(0, 1)$, then $h_{qp}(\lambda, 0) < 0$. -/
theorem djDiff_serrin_bot_corner {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) (lam : ℝ)
    (hpos : ∀ q > lam, ∀ p ∈ Ioo (0 : ℝ) 1, 0 < h (2 * lam - q) p - h q p)
    (hbot : ∀ q > lam, stripDerivP h q 0 < stripDerivP h (2 * lam - q) 0)
    (hwall : ∀ p ∈ Ioo (0 : ℝ) 1, stripDerivQ h lam p < 0) :
    stripDerivQP h lam 0 < 0 := by
  let u₁ : ℝ → ℝ → ℝ := horizShift (-2 * lam) (horizReflect h)
  have hu₁ : IsDubreilJacotinHeightSolution γ ω r u₁ :=
    (hh.horizReflect).horizShift (-2 * lam)
  have hu₁_eq : ∀ q p, u₁ q p = h (2 * lam - q) p := fun q p ↦ by
    simp [u₁, horizShift_apply, horizReflect_apply]; ring_nf
  have hu₁_dQ : ∀ q p, stripDerivQ u₁ q p = -stripDerivQ h (2 * lam - q) p := fun q p ↦ by
    simp only [u₁, stripDerivQ_horizShift, stripDerivQ_horizReflect]; ring_nf
  have hu₁_dP : ∀ q p, stripDerivP u₁ q p = stripDerivP h (2 * lam - q) p := fun q p ↦ by
    simp only [u₁, stripDerivP_horizShift, stripDerivP_horizReflect]; ring_nf
  have hu₁_dQQ : ∀ q p, stripDerivQQ u₁ q p = stripDerivQQ h (2 * lam - q) p := fun q p ↦ by
    simp only [u₁, stripDerivQQ_horizShift, stripDerivQQ_horizReflect]; ring_nf
  have hu₁_dQP : ∀ q p, stripDerivQP u₁ q p = -stripDerivQP h (2 * lam - q) p :=
    fun q p ↦ by simp only [u₁, stripDerivQP_horizShift, stripDerivQP_horizReflect]; ring_nf
  have hu₁_dPP : ∀ q p, stripDerivPP u₁ q p = stripDerivPP h (2 * lam - q) p := fun q p ↦ by
    simp only [u₁, stripDerivPP_horizShift, stripDerivPP_horizReflect]; ring_nf
  obtain ⟨δ, hδ, hδ_le⟩ := hu₁.exists_pos_le_stripDerivP
  obtain ⟨B_lip, hB_lip, hlip⟩ := exists_lip_stripDerivQ hu₁.memStripC2Holder
  have hu₁_q0 : stripDerivQ u₁ lam 0 = 0 := hu₁.stripDerivQ_zero lam
  set w : ℝ → ℝ → ℝ := fun q p ↦ u₁ q p - h q p
  have hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hu₁.memStripC2Holder.contDiffOn.sub hh.memStripC2Holder.contDiffOn
  obtain ⟨ρ, hρ, ε, hε, hquad⟩ := serrin_corner_diagonal_lower_bound hω hu₁ hh
    (q₀ := lam) (p₀ := 0) (sy := 1) (ρ₀ := 1 / 2) (K := B_lip / δ)
    (Or.inl rfl) (by norm_num) (div_nonneg hB_lip hδ.le)
    (fun _ _ y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (fun _ _ y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (fun x hx y hy ↦ by
      have hp_Icc : 0 + 1 * y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hnum := hlip lam 0 (left_mem_Icc.mpr zero_le_one) (lam + x) (0 + 1 * y) hp_Icc
      rw [hu₁_q0, sub_zero, add_sub_cancel_left, zero_add, one_mul, sub_zero,
        abs_of_pos hx.1, abs_of_pos hy.1] at hnum
      have hden : δ ≤ stripDerivP u₁ (lam + x) (0 + 1 * y) :=
        hδ_le (lam + x, 0 + 1 * y) ⟨mem_univ _, hp_Icc⟩
      rw [abs_div, abs_of_pos (hδ.trans_le hden), div_mul_eq_mul_div, zero_add, one_mul]
      exact div_le_div₀ (mul_nonneg hB_lip (by linarith [hx.1, hy.1]))
        hnum hδ (by simpa using hden))
    (fun x hx y hy ↦ by
      rw [hu₁_eq, zero_add, one_mul]
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simp [show 2 * lam - lam = lam by ring]
      · rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
        · simp [hh.bot_zero]
        · exact (hpos (lam + x) (by linarith) y ⟨hy_pos, by linarith [hy.2]⟩).le)
    (fun ρ' hρ' ↦ by
      have hp_open : 0 + 1 * ρ' ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hρ'.1], by linarith [hρ'.2]⟩
      have hp_Icc : 0 + 1 * ρ' ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp_open
      have hd_w : HasDerivAt (fun x : ℝ ↦ w (lam + x) (0 + 1 * ρ'))
          (-2 * stripDerivQ h lam (0 + 1 * ρ')) 0 := by
        have hdq := hasDerivAt_stripDerivQ_of_contDiffOn_one (hw_cd.of_le one_le_two)
          (q := lam) hp_Icc
        rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one (hw_cd.of_le one_le_two) hp_Icc,
          (stripDeriv_sub hu₁.memStripC2Holder.contDiffOn
            hh.memStripC2Holder.contDiffOn hp_Icc).1,
          hu₁_dQ, show 2 * lam - lam = lam by ring] at hdq
        have hdq' : HasDerivAt (fun q' ↦ w q' (0 + 1 * ρ'))
            (-stripDerivQ h lam (0 + 1 * ρ') - stripDerivQ h lam (0 + 1 * ρ')) (lam + 0) := by
          simpa using hdq
        have hcomp := hdq'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add lam)
        exact hcomp.congr_deriv (by ring)
      have hcont_seg : ContinuousOn (fun x : ℝ ↦ w (lam + x) (0 + 1 * ρ')) (Icc 0 ρ') :=
        hw_cd.continuousOn.comp
          ((continuousOn_const.add continuousOn_id).prodMk continuousOn_const)
          (fun _ _ ↦ ⟨mem_univ _, hp_Icc⟩)
      exact exists_pos_mul_le_of_zero_deriv_pos hρ'.1 (by linarith [hwall _ hp_open]) hcont_seg
        (by simp [hu₁_eq, show 2 * lam - lam = lam by ring])
        hd_w.hasDerivWithinAt
        (fun x hx ↦ by
          rw [hu₁_eq]
          exact hpos (lam + x) (by linarith [hx.1]) (0 + 1 * ρ') hp_open))
    (fun ρ' hρ' ↦ by
      have hp0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
      have hcont_seg : ContinuousOn (fun y : ℝ ↦ w (lam + ρ') (0 + 1 * y)) (Icc 0 ρ') :=
        hw_cd.continuousOn.comp
          (continuousOn_const.prodMk
            (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
          (fun y hy ↦ by
            simp only [Pi.add_apply, Pi.mul_apply, id_eq]
            exact ⟨mem_univ _, ⟨by linarith [hy.1], by linarith [hy.2, hρ'.2]⟩⟩)
      have hdw : HasDerivWithinAt (fun y : ℝ ↦ w (lam + ρ') (0 + 1 * y))
          (stripDerivP h (2 * lam - (lam + ρ')) 0 - stripDerivP h (lam + ρ') 0)
          (Icc 0 ρ') 0 := by
        have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one (hw_cd.of_le one_le_two)
          (q := lam + ρ') hp0
        rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one (hw_cd.of_le one_le_two) hp0,
          (stripDeriv_sub hu₁.memStripC2Holder.contDiffOn
            hh.memStripC2Holder.contDiffOn hp0).2.1,
          hu₁_dP] at h1
        have hsub : Icc 0 ρ' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith [hρ'.2])
        simpa using h1.mono hsub
      exact exists_pos_mul_le_of_zero_deriv_pos hρ'.1
        (sub_pos.mpr (hbot (lam + ρ') (by linarith [hρ'.1]))) hcont_seg
        (by simp [hu₁_eq, hh.bot_zero])
        hdw
        (fun y hy ↦ by
          rw [hu₁_eq, zero_add, one_mul]
          exact hpos (lam + ρ') (by linarith [hρ'.1]) y ⟨hy.1, by linarith [hy.2, hρ'.2]⟩))
  have hp0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  obtain ⟨hdQ, hdP, hdQQ, hdQP, hdPP⟩ :=
    stripDeriv_sub hu₁.memStripC2Holder.contDiffOn hh.memStripC2Holder.contDiffOn hp0 (q := lam)
  have hw0 : w lam 0 = 0 := by simp [w, hu₁_eq, hh.bot_zero]
  have hwQ : stripDerivQ w lam 0 = 0 := by
    rw [hdQ, hu₁_q0, hh.stripDerivQ_zero lam, sub_self]
  have hwP : stripDerivP w lam 0 = 0 := by
    rw [hdP, hu₁_dP, show 2 * lam - lam = lam by ring, sub_self]
  have hwQQ : stripDerivQQ w lam 0 = 0 := by
    rw [hdQQ, hu₁_dQQ, show 2 * lam - lam = lam by ring, sub_self]
  have hwQP : stripDerivQP w lam 0 = -2 * stripDerivQP h lam 0 := by
    rw [hdQP, hu₁_dQP, show 2 * lam - lam = lam by ring]; ring
  have hwPP : stripDerivPP w lam 0 = 0 := by
    rw [hdPP, hu₁_dPP, show 2 * lam - lam = lam by ring, sub_self]
  have hdiag := diag_second_deriv_pos_of_quad_lower hw_cd (q₀ := lam) (p₀ := 0) (sy := 1)
    hρ.1 hε (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2, hρ.2]⟩)
    hw0 (by rw [hwQ, hwP]; ring) hquad
  rw [hwQQ, hwQP, hwPP] at hdiag
  linarith

end SerrinCorner

end WaterWave
