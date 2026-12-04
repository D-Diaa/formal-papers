module

public import PaperLib.Dynamics.Billiard.LemonTable
public import PaperLib.Dynamics.Billiard.ReturnSection

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Asymmetric Lemon Billiard Phase Structure and Cross-Arc Transitions

This module develops the geometric phase-space structure and cross-arc transition maps of
asymmetric lemon billiard tables (`Dynamics.LemonParams`), covering:

- Exact norm-squared comparisons between the small and large circular arcs and sharp quadratic
  characterizations of `Dynamics.billiardExitTimeCircle`.
- Exact cross-arc and same-arc transition domains, large-circle shear formulas, cross-arc
  transition equations, time-reversal and reflection conjugacies, two-sided inverse identities
  on nonsingular interior points, and section characterizations for
  $M_r^{\\mathrm{out}}$, $M_r^{\\mathrm{in}}$, $M_R^{\\mathrm{out}}$, and
  $M_R^{\\mathrm{in}}$.

All results are proved under standard Lean axioms.
-/

public section

namespace Dynamics

/-! ### Section 1: Parameter bounds, circle comparisons, and exit-time characterizations -/

section CircleComparisons

/-- Symmetric form $r \sin \zeta = R \sin \varsigma$ of the chord-matching identity. -/
theorem LemonParams.r_sin_ζ_eq_R_sin_ς (p : LemonParams) :
    p.r * Real.sin p.ζ = p.R * Real.sin p.ς :=
  p.R_mul_sin_ς.symm

/-- The center separation $b = R \cos \varsigma - r \cos \zeta$ is strictly less than $R$. -/
theorem LemonParams.centerDist_lt_R (p : LemonParams) : p.centerDist < p.R := by
  rw [LemonParams.centerDist_def]
  have h1 : p.R * Real.cos p.ς ≤ p.R := mul_le_of_le_one_right p.R_pos.le (Real.cos_le_one p.ς)
  have h2 : 0 < p.r * Real.cos p.ζ := mul_pos p.hr p.cos_ζ_pos
  linarith

/-- Exact squared Euclidean norm of $\gamma_R(\Phi)$ relative to the small-disk center $(0, 0)$. -/
theorem LemonParams.planarNormSq_gammaLarge (p : LemonParams) (Φ : ℝ) :
    planarNormSq (p.gammaLarge Φ) =
      p.r ^ 2 - 2 * p.centerDist * p.R * (Real.cos Φ - Real.cos p.ς) := by
  have hς : planarNormSq (p.gammaLarge p.ς) = p.r ^ 2 := by
    rw [p.gammaLarge_ς, ← p.gammaSmall_ζ, p.planarNormSq_gammaSmall]
  simp only [planarNormSq_apply, LemonParams.gammaLarge_def] at hς ⊢
  linear_combination hς + p.R ^ 2 * (Real.sin_sq_add_cos_sq Φ - Real.sin_sq_add_cos_sq p.ς)

private lemma cos_gt_cos_of_mem_Ioo_neg {α ψ : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2)
    (hψ : ψ ∈ Set.Ioo (-α) α) : Real.cos α < Real.cos ψ := by
  by_cases h0 : 0 ≤ ψ
  · exact Real.strictAntiOn_cos ⟨h0, by linarith [hψ.2, Real.pi_pos]⟩
      ⟨hα0.le, by linarith [Real.pi_pos]⟩ hψ.2
  · rw [← Real.cos_neg ψ]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith [hψ.1, Real.pi_pos]⟩
      ⟨hα0.le, by linarith [Real.pi_pos]⟩ (by linarith [hψ.1])

private lemma cos_lt_cos_of_mem_Ioo {α ψ : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2)
    (hψ : ψ ∈ Set.Ioo α (2 * Real.pi - α)) : Real.cos ψ < Real.cos α := by
  by_cases hpi : ψ ≤ Real.pi
  · exact Real.strictAntiOn_cos ⟨hα0.le, by linarith [Real.pi_pos]⟩ ⟨by linarith [hψ.1], hpi⟩ hψ.1
  · rw [← Real.cos_two_pi_sub ψ]
    exact Real.strictAntiOn_cos ⟨hα0.le, by linarith [Real.pi_pos]⟩
      ⟨by linarith [hψ.2], by linarith⟩ (by linarith [hψ.2])

/-- Interior points of $\Gamma_R$ ($\Phi \in (-\varsigma, \varsigma)$) lie strictly inside
$B_r(0, 0)$. -/
theorem LemonParams.planarNormSq_gammaLarge_lt_r_sq (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) : planarNormSq (p.gammaLarge Φ) < p.r ^ 2 := by
  rw [p.planarNormSq_gammaLarge]
  have hcos := cos_gt_cos_of_mem_Ioo_neg p.ς_pos p.ς_lt_pi_div_two hΦ
  nlinarith [mul_pos (mul_pos two_pos p.centerDist_pos) p.R_pos]

/-- At $\Phi = \varsigma$, $\gamma_R(\varsigma)$ lies on $\partial B_r(0, 0)$. -/
theorem LemonParams.planarNormSq_gammaLarge_eq_r_sq_of_ς (p : LemonParams) :
    planarNormSq (p.gammaLarge p.ς) = p.r ^ 2 := by
  rw [p.planarNormSq_gammaLarge, sub_self, mul_zero, sub_zero]

/-- At $\Phi = -\varsigma$, $\gamma_R(-\varsigma)$ lies on $\partial B_r(0, 0)$. -/
theorem LemonParams.planarNormSq_gammaLarge_eq_r_sq_of_neg_ς (p : LemonParams) :
    planarNormSq (p.gammaLarge (-p.ς)) = p.r ^ 2 := by
  rw [p.planarNormSq_gammaLarge, Real.cos_neg, sub_self, mul_zero, sub_zero]

/-- Points $\gamma_R(\Phi)$ with $\Phi \in (\varsigma, 2 \pi - \varsigma)$ lie strictly outside
$\overline{B}_r(0, 0)$. -/
theorem LemonParams.planarNormSq_gammaLarge_gt_r_sq (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo p.ς (2 * Real.pi - p.ς)) : p.r ^ 2 < planarNormSq (p.gammaLarge Φ) := by
  rw [p.planarNormSq_gammaLarge]
  have hcos := cos_lt_cos_of_mem_Ioo p.ς_pos p.ς_lt_pi_div_two hΦ
  nlinarith [mul_pos (mul_pos two_pos p.centerDist_pos) p.R_pos]

/-- Every large-arc point $\gamma_R(\Phi)$ with $\Phi \in [-\varsigma, \varsigma]$ lies in
`lemonTable`. -/
theorem LemonParams.gammaLarge_mem_lemonTable (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Icc (-p.ς) p.ς) : p.gammaLarge Φ ∈ p.lemonTable := by
  refine ⟨?_, by rw [p.planarNormSq_gammaLarge_sub_centerLarge]⟩
  rcases eq_or_lt_of_le hΦ.1 with rfl | h1
  · rw [p.planarNormSq_gammaLarge_eq_r_sq_of_neg_ς]
  · rcases eq_or_lt_of_le hΦ.2 with rfl | h2
    · rw [p.planarNormSq_gammaLarge_eq_r_sq_of_ς]
    · exact (p.planarNormSq_gammaLarge_lt_r_sq ⟨h1, h2⟩).le

/-- Interior points of $\Gamma_r$ ($\varphi \in (\zeta, 2 \pi - \zeta)$) lie strictly inside
$B_R(0, b)$. -/
theorem LemonParams.planarNormSq_gammaSmall_sub_centerLarge_lt_R_sq (p : LemonParams) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ)) :
    planarNormSq ((p.gammaSmall φ).1, (p.gammaSmall φ).2 - p.centerDist) < p.R ^ 2 := by
  rw [p.planarNormSq_gammaSmall_sub_centerLarge]
  have hcos := cos_lt_cos_of_mem_Ioo p.hζ_pos p.hζ_lt hφ
  nlinarith [mul_pos (mul_pos two_pos p.centerDist_pos) p.hr]

/-- At $\varphi = \zeta$, $\gamma_r(\zeta)$ lies on $\partial B_R(0, b)$. -/
theorem LemonParams.planarNormSq_gammaSmall_sub_centerLarge_eq_R_sq_of_ζ (p : LemonParams) :
    planarNormSq ((p.gammaSmall p.ζ).1, (p.gammaSmall p.ζ).2 - p.centerDist) = p.R ^ 2 := by
  rw [p.planarNormSq_gammaSmall_sub_centerLarge, sub_self, mul_zero, add_zero]

/-- At $\varphi = 2 \pi - \zeta$, $\gamma_r(2 \pi - \zeta)$ lies on $\partial B_R(0, b)$. -/
theorem LemonParams.planarNormSq_gammaSmall_sub_centerLarge_eq_R_sq_of_two_pi_sub_ζ
    (p : LemonParams) :
    planarNormSq ((p.gammaSmall (2 * Real.pi - p.ζ)).1,
        (p.gammaSmall (2 * Real.pi - p.ζ)).2 - p.centerDist) = p.R ^ 2 := by
  rw [p.planarNormSq_gammaSmall_sub_centerLarge, Real.cos_two_pi_sub, sub_self, mul_zero, add_zero]

/-- Points $\gamma_r(\varphi)$ with $\varphi \in (-\zeta, \zeta)$ lie strictly outside
$\overline{B}_R(0, b)$. -/
theorem LemonParams.planarNormSq_gammaSmall_sub_centerLarge_gt_R_sq (p : LemonParams) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (-p.ζ) p.ζ) :
    p.R ^ 2 < planarNormSq ((p.gammaSmall φ).1, (p.gammaSmall φ).2 - p.centerDist) := by
  rw [p.planarNormSq_gammaSmall_sub_centerLarge]
  have hcos := cos_gt_cos_of_mem_Ioo_neg p.hζ_pos p.hζ_lt hφ
  nlinarith [mul_pos (mul_pos two_pos p.centerDist_pos) p.hr]

/-- Wrapped form: points $\gamma_r(\varphi)$ with $\varphi \in (2 \pi - \zeta, 2 \pi + \zeta)$ lie
strictly outside $\overline{B}_R(0, b)$. -/
theorem LemonParams.planarNormSq_gammaSmall_sub_centerLarge_gt_R_sq_two_pi (p : LemonParams) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (2 * Real.pi - p.ζ) (2 * Real.pi + p.ζ)) :
    p.R ^ 2 < planarNormSq ((p.gammaSmall φ).1, (p.gammaSmall φ).2 - p.centerDist) := by
  have h := p.planarNormSq_gammaSmall_sub_centerLarge_gt_R_sq
    (φ := φ - 2 * Real.pi) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  rwa [p.gammaSmall_sub_two_pi] at h

private lemma circle_ray_normSq_diff {c q v : ℝ × ℝ} {rad t : ℝ} (hv : planarNormSq v = 1) :
    let w := (q.1 - c.1, q.2 - c.2)
    planarNormSq (q.1 + t * v.1 - c.1, q.2 + t * v.2 - c.2) - rad ^ 2 =
      (t + planarDot w v) ^ 2 - (planarDot w v ^ 2 + rad ^ 2 - planarNormSq w) := by
  simp only [planarNormSq_apply, planarDot_apply] at hv ⊢; linear_combination t ^ 2 * hv

/-- Strict positivity of `billiardExitTimeCircle` when starting strictly inside the disk. -/
theorem billiardExitTimeCircle_pos {c q v : ℝ × ℝ} {rad : ℝ} (hv : planarNormSq v = 1)
    (hq : planarNormSq (q.1 - c.1, q.2 - c.2) < rad ^ 2) :
    0 < billiardExitTimeCircle c rad q v := by
  simpa using lt_billiardExitTimeCircle_of_normSq_lt hv (t := 0) (by simpa using hq)

/-- At `t = billiardExitTimeCircle c rad q v`, the ray point lies on the circle of radius `rad`. -/
theorem planarNormSq_add_exitTime_eq {c q v : ℝ × ℝ} {rad : ℝ} (hv : planarNormSq v = 1)
    (hdisc : 0 ≤ planarDot (q.1 - c.1, q.2 - c.2) v ^ 2 + rad ^ 2 -
      planarNormSq (q.1 - c.1, q.2 - c.2)) :
    let τ := billiardExitTimeCircle c rad q v
    planarNormSq (q.1 + τ * v.1 - c.1, q.2 + τ * v.2 - c.2) = rad ^ 2 := by
  intro τ
  have hdiff := circle_ray_normSq_diff (c := c) (q := q) (rad := rad) (t := τ) hv
  have hτ : τ + planarDot (q.1 - c.1, q.2 - c.2) v =
      Real.sqrt (planarDot (q.1 - c.1, q.2 - c.2) v ^ 2 + rad ^ 2 -
        planarNormSq (q.1 - c.1, q.2 - c.2)) := by
    dsimp only [τ]; rw [billiardExitTimeCircle_def]; dsimp only; ring
  dsimp only at hdiff; rw [hτ, Real.sq_sqrt hdisc, sub_self] at hdiff; linarith

private lemma circle_ray_normSq_fac {c q v : ℝ × ℝ} {rad t : ℝ}
    (hv : planarNormSq v = 1) (hq : planarNormSq (q.1 - c.1, q.2 - c.2) < rad ^ 2) (ht : 0 ≤ t) :
    ∃ s > 0, planarNormSq (q.1 + t * v.1 - c.1, q.2 + t * v.2 - c.2) - rad ^ 2 =
      (t - billiardExitTimeCircle c rad q v) * s := by
  set w := (q.1 - c.1, q.2 - c.2); set D := planarDot w v ^ 2 + rad ^ 2 - planarNormSq w
  have hDpos : 0 < D := by linarith [sq_nonneg (planarDot w v)]
  have h1 : |planarDot w v| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨t + planarDot w v + Real.sqrt D, by linarith [(abs_lt.mp h1).1], ?_⟩
  have hdiff := circle_ray_normSq_diff (c := c) (q := q) (rad := rad) (t := t) hv
  have hτ : t - billiardExitTimeCircle c rad q v = (t + planarDot w v) - Real.sqrt D := by
    rw [billiardExitTimeCircle_def]; dsimp only; ring
  rw [hdiff, hτ]; linear_combination -(Real.sq_sqrt hDpos.le).symm

/-- Quadratic exit-time equivalence for a ray starting strictly inside a disk (`0 ≤ t`). -/
theorem planarNormSq_add_smul_vel_sub_center_gt_iff {c q v : ℝ × ℝ} {rad t : ℝ}
    (hv : planarNormSq v = 1) (hq : planarNormSq (q.1 - c.1, q.2 - c.2) < rad ^ 2)
    (ht : 0 ≤ t) :
    rad ^ 2 < planarNormSq (q.1 + t * v.1 - c.1, q.2 + t * v.2 - c.2) ↔
      billiardExitTimeCircle c rad q v < t := by
  obtain ⟨s, hs, hfac⟩ := circle_ray_normSq_fac hv hq ht
  rw [← sub_pos, hfac, mul_pos_iff_of_pos_right hs, sub_pos]

/-- Equivalent reversed orientation of `planarNormSq_add_smul_vel_sub_center_gt_iff`. -/
theorem billiardExitTimeCircle_lt_iff_normSq_gt {c q v : ℝ × ℝ} {rad t : ℝ}
    (hv : planarNormSq v = 1) (hq : planarNormSq (q.1 - c.1, q.2 - c.2) < rad ^ 2)
    (ht : 0 ≤ t) :
    billiardExitTimeCircle c rad q v < t ↔
      rad ^ 2 < planarNormSq (q.1 + t * v.1 - c.1, q.2 + t * v.2 - c.2) :=
  (planarNormSq_add_smul_vel_sub_center_gt_iff hv hq ht).symm

/-- Open-disk complement of `planarNormSq_add_smul_vel_sub_center_gt_iff` (`0 ≤ t`). -/
theorem planarNormSq_add_smul_vel_sub_center_lt_iff {c q v : ℝ × ℝ} {rad t : ℝ}
    (hv : planarNormSq v = 1) (hq : planarNormSq (q.1 - c.1, q.2 - c.2) < rad ^ 2)
    (ht : 0 ≤ t) :
    planarNormSq (q.1 + t * v.1 - c.1, q.2 + t * v.2 - c.2) < rad ^ 2 ↔
      t < billiardExitTimeCircle c rad q v := by
  obtain ⟨s, hs, hfac⟩ := circle_ray_normSq_fac hv hq ht
  rw [← sub_neg, hfac]; exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

end CircleComparisons

/-! ### Section 2: Transition domains, large-circle shear, cross-arc maps, and symmetries -/

section TransitionMaps

private lemma cos_gt_cos_of_Ioo_two_pi {α ψ : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2)
    (hψ : ψ ∈ Set.Ioo α (4 * Real.pi - α)) :
    Real.cos α < Real.cos ψ ↔ ψ ∈ Set.Ioo (2 * Real.pi - α) (2 * Real.pi + α) := by
  constructor
  · intro hcos; by_contra hmem
    rcases le_or_gt ψ (2 * Real.pi - α) with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · simp [Real.cos_two_pi_sub] at hcos
      · linarith [cos_lt_cos_of_mem_Ioo hα0 hα ⟨hψ.1, hlt⟩]
    · have hge : 2 * Real.pi + α ≤ ψ := not_lt.mp fun hlt => hmem ⟨hgt, hlt⟩
      rcases eq_or_lt_of_le hge with rfl | hgt2
      · rw [show 2 * Real.pi + α = α + 2 * Real.pi by ring, Real.cos_add_two_pi] at hcos
        exact lt_irrefl _ hcos
      · have hlt := cos_lt_cos_of_mem_Ioo hα0 hα
          (ψ := ψ - 2 * Real.pi) ⟨by linarith, by linarith [hψ.2]⟩
        rw [Real.cos_sub_two_pi] at hlt; linarith
  · intro hmem; rw [← Real.cos_sub_two_pi ψ]
    exact cos_gt_cos_of_mem_Ioo_neg hα0 hα ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma cos_lt_cos_of_Ioo_neg {α ψ : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2)
    (hψ : ψ ∈ Set.Ioo (-α) (2 * Real.pi + α)) :
    Real.cos ψ < Real.cos α ↔ ψ ∈ Set.Ioo α (2 * Real.pi - α) := by
  constructor
  · intro hcos; by_contra hmem
    rcases le_or_gt ψ α with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact lt_irrefl _ hcos
      · linarith [cos_gt_cos_of_mem_Ioo_neg hα0 hα ⟨hψ.1, hlt⟩]
    · have hge : 2 * Real.pi - α ≤ ψ := not_lt.mp fun hlt => hmem ⟨hgt, hlt⟩
      rcases eq_or_lt_of_le hge with rfl | hgt2
      · simp [Real.cos_two_pi_sub] at hcos
      · have hgt' := cos_gt_cos_of_mem_Ioo_neg hα0 hα
          (ψ := ψ - 2 * Real.pi) ⟨by linarith, by linarith [hψ.2]⟩
        rw [Real.cos_sub_two_pi] at hgt'; linarith
  · exact fun hmem => cos_lt_cos_of_mem_Ioo hα0 hα hmem

/-- Periodicity of `LemonParams.gammaLarge` modulo $2 \pi$. -/
theorem LemonParams.gammaLarge_sub_two_pi (p : LemonParams) (Φ : ℝ) :
    p.gammaLarge (Φ - 2 * Real.pi) = p.gammaLarge Φ := by
  simp [LemonParams.gammaLarge_def, Real.sin_sub_two_pi, Real.cos_sub_two_pi]

private lemma LemonParams.gammaLarge_flight_sub_zero (p : LemonParams) (Φ θ : ℝ) :
    ((p.gammaLarge Φ).1 + (2 * p.R * Real.sin θ) * (billiardVel Φ θ).1 - 0,
      (p.gammaLarge Φ).2 + (2 * p.R * Real.sin θ) * (billiardVel Φ θ).2 - 0) =
      p.gammaLarge (Φ + 2 * θ) := by
  have hpt := p.gammaLarge_add_flight Φ θ
  simpa [billiardVel_apply] using hpt

/-- Characterization of cross-arc exit from $\mathrm{int}\,M_r$ to $\Gamma_R$. -/
theorem LemonParams.exitTimeLarge_lt_exitTimeSmall_small_iff (p : LemonParams) {φ θ : ℝ}
    (hφ : φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ)) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    p.exitTimeLarge (p.gammaSmall φ) (billiardVel φ θ) <
        p.exitTimeSmall (p.gammaSmall φ) (billiardVel φ θ) ↔
      φ + 2 * θ ∈ Set.Ioo (2 * Real.pi - p.ζ) (2 * Real.pi + p.ζ) := by
  rw [p.exitTimeSmall_gammaSmall φ hθ]
  have hq : planarNormSq ((p.gammaSmall φ).1 - (0, p.centerDist).1,
      (p.gammaSmall φ).2 - (0, p.centerDist).2) < p.R ^ 2 := by
    simpa using p.planarNormSq_gammaSmall_sub_centerLarge_lt_R_sq hφ
  have ht : 0 ≤ 2 * p.r * Real.sin θ :=
    mul_nonneg (mul_pos two_pos p.hr).le (Real.sin_nonneg_of_mem_Icc hθ)
  rw [LemonParams.exitTimeLarge_def,
    billiardExitTimeCircle_lt_iff_normSq_gt (planarNormSq_billiardVel φ θ) hq ht]
  have hpt := p.gammaSmall_add_flight φ θ
  rw [show (p.gammaSmall φ).1 + (2 * p.r * Real.sin θ) * (billiardVel φ θ).1 - 0 =
      (p.gammaSmall (φ + 2 * θ)).1 by linarith [congrArg Prod.fst hpt],
    show (p.gammaSmall φ).2 + (2 * p.r * Real.sin θ) * (billiardVel φ θ).2 - p.centerDist =
      (p.gammaSmall (φ + 2 * θ)).2 - p.centerDist by linarith [congrArg Prod.snd hpt],
    p.planarNormSq_gammaSmall_sub_centerLarge]
  have hpos : 0 < 2 * p.centerDist * p.r := mul_pos (mul_pos two_pos p.centerDist_pos) p.hr
  have hcos_iff : p.R ^ 2 < p.R ^ 2 + 2 * p.centerDist * p.r *
      (Real.cos (φ + 2 * θ) - Real.cos p.ζ) ↔ Real.cos p.ζ < Real.cos (φ + 2 * θ) :=
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  rw [hcos_iff]
  exact cos_gt_cos_of_Ioo_two_pi p.hζ_pos p.hζ_lt
    ⟨by linarith [hφ.1, hθ.1], by linarith [hφ.2, hθ.2]⟩

/-- Characterization of cross-arc exit from $\mathrm{int}\,M_R$ to $\Gamma_r$. -/
theorem LemonParams.exitTimeSmall_lt_exitTimeLarge_large_iff (p : LemonParams) {Φ θ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    p.exitTimeSmall (p.gammaLarge Φ) (billiardVel Φ θ) <
        p.exitTimeLarge (p.gammaLarge Φ) (billiardVel Φ θ) ↔
      Φ + 2 * θ ∈ Set.Ioo p.ς (2 * Real.pi - p.ς) := by
  rw [p.exitTimeLarge_gammaLarge Φ hθ]
  have hq : planarNormSq ((p.gammaLarge Φ).1 - 0, (p.gammaLarge Φ).2 - 0) < p.r ^ 2 := by
    simpa using p.planarNormSq_gammaLarge_lt_r_sq hΦ
  have ht : 0 ≤ 2 * p.R * Real.sin θ :=
    mul_nonneg (mul_pos two_pos p.R_pos).le (Real.sin_nonneg_of_mem_Icc hθ)
  rw [LemonParams.exitTimeSmall_def,
    billiardExitTimeCircle_lt_iff_normSq_gt (planarNormSq_billiardVel Φ θ) hq ht,
    p.gammaLarge_flight_sub_zero Φ θ, p.planarNormSq_gammaLarge]
  have hpos : 0 < 2 * p.centerDist * p.R := mul_pos (mul_pos two_pos p.centerDist_pos) p.R_pos
  have hcos_iff : p.r ^ 2 < p.r ^ 2 - 2 * p.centerDist * p.R *
      (Real.cos (Φ + 2 * θ) - Real.cos p.ς) ↔ Real.cos (Φ + 2 * θ) < Real.cos p.ς :=
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  rw [hcos_iff]
  exact cos_lt_cos_of_Ioo_neg p.ς_pos p.ς_lt_pi_div_two
    ⟨by linarith [hΦ.1, hθ.1], by linarith [hΦ.2, hθ.2]⟩

/-- When $\Phi + 2\theta \in [-\varsigma, \varsigma]$, the large-circle exit time does not exceed
the small-circle exit time. -/
theorem LemonParams.exitTimeLarge_le_exitTimeSmall_of_mem_Icc (p : LemonParams) {Φ θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hψ : Φ + 2 * θ ∈ Set.Icc (-p.ς) p.ς) :
    p.exitTimeLarge (p.gammaLarge Φ) (billiardVel Φ θ) ≤
      p.exitTimeSmall (p.gammaLarge Φ) (billiardVel Φ θ) := by
  rw [p.exitTimeLarge_gammaLarge Φ hθ]
  apply le_billiardExitTimeCircle_of_normSq_le (planarNormSq_billiardVel Φ θ)
  rw [p.gammaLarge_flight_sub_zero]; exact (p.gammaLarge_mem_lemonTable hψ).1

/-- Strict version of `exitTimeLarge_le_exitTimeSmall_of_mem_Icc` for
$\Phi + 2\theta \in (-\varsigma, \varsigma)$. -/
theorem LemonParams.exitTimeLarge_lt_exitTimeSmall_of_mem_Ioo (p : LemonParams) {Φ θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hψ : Φ + 2 * θ ∈ Set.Ioo (-p.ς) p.ς) :
    p.exitTimeLarge (p.gammaLarge Φ) (billiardVel Φ θ) <
      p.exitTimeSmall (p.gammaLarge Φ) (billiardVel Φ θ) := by
  rw [p.exitTimeLarge_gammaLarge Φ hθ]
  apply lt_billiardExitTimeCircle_of_normSq_lt (planarNormSq_billiardVel Φ θ)
  rw [p.gammaLarge_flight_sub_zero]; exact p.planarNormSq_gammaLarge_lt_r_sq hψ

/-- Wrapped strict inequality $\Phi + 2\theta - 2\pi \in (-\varsigma, \varsigma)$. -/
theorem LemonParams.exitTimeLarge_lt_exitTimeSmall_of_sub_two_pi_mem_Ioo (p : LemonParams)
    {Φ θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hψ : Φ + 2 * θ - 2 * Real.pi ∈ Set.Ioo (-p.ς) p.ς) :
    p.exitTimeLarge (p.gammaLarge Φ) (billiardVel Φ θ) <
      p.exitTimeSmall (p.gammaLarge Φ) (billiardVel Φ θ) := by
  rw [p.exitTimeLarge_gammaLarge Φ hθ]
  apply lt_billiardExitTimeCircle_of_normSq_lt (planarNormSq_billiardVel Φ θ)
  rw [p.gammaLarge_flight_sub_zero, ← p.gammaLarge_sub_two_pi]
  exact p.planarNormSq_gammaLarge_lt_r_sq hψ

/-- Flight-time formula on $\Gamma_R$ whenever the large-circle exit occurs first. -/
theorem LemonParams.flightTime_large_of_le (p : LemonParams) {Φ θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hle : p.exitTimeLarge (p.gammaLarge Φ) (billiardVel Φ θ) ≤
      p.exitTimeSmall (p.gammaLarge Φ) (billiardVel Φ θ)) :
    p.flightTime (.large Φ θ) = 2 * p.R * Real.sin θ := by
  rw [LemonParams.flightTime_def, LemonParams.pos_large, LemonParams.vel_large, min_eq_right hle]
  exact p.exitTimeLarge_gammaLarge Φ hθ

/-- Geometric circular shear on $\Gamma_R$: when $\Phi + 2\theta \in (-\varsigma, \varsigma)$,
the lemon billiard map acts as $(\Phi, \theta) \mapsto (\Phi + 2\theta, \theta)$ with flight time
$2 R \sin \theta$. -/
theorem LemonParams.billiardMap_large_shear (p : LemonParams) {Φ θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hψ : Φ + 2 * θ ∈ Set.Ioo (-p.ς) p.ς) :
    p.billiardMap (.large Φ θ) = .large (Φ + 2 * θ) θ ∧
      p.flightTime (.large Φ θ) = 2 * p.R * Real.sin θ := by
  have hlt := p.exitTimeLarge_lt_exitTimeSmall_of_mem_Ioo hθ hψ
  refine ⟨?_, p.flightTime_large_of_le hθ hlt.le⟩
  simp only [LemonParams.billiardMap_def, LemonParams.pos_large, LemonParams.vel_large,
    not_le_of_gt hlt, ↓reduceIte]
  rw [p.exitTimeLarge_gammaLarge Φ hθ, p.gammaLarge_add_flight Φ θ,
    p.billiardCircleAngleLarge_gammaLarge (by linarith [p.ς_lt_pi_div_two, hψ.1])
      (by linarith [p.ς_lt_pi_div_two, hψ.2]), billiardReflAngle_billiardVel Φ θ hθ]

/-- Wrapped geometric circular shear on $\Gamma_R$ for
$\Phi + 2\theta - 2\pi \in (-\varsigma, \varsigma)$. -/
theorem LemonParams.billiardMap_large_shear_wrap (p : LemonParams) {Φ θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hψ : Φ + 2 * θ - 2 * Real.pi ∈ Set.Ioo (-p.ς) p.ς) :
    p.billiardMap (.large Φ θ) = .large (Φ + 2 * θ - 2 * Real.pi) θ ∧
      p.flightTime (.large Φ θ) = 2 * p.R * Real.sin θ := by
  have hlt := p.exitTimeLarge_lt_exitTimeSmall_of_sub_two_pi_mem_Ioo hθ hψ
  refine ⟨?_, p.flightTime_large_of_le hθ hlt.le⟩
  simp only [LemonParams.billiardMap_def, LemonParams.pos_large, LemonParams.vel_large,
    not_le_of_gt hlt, ↓reduceIte]
  rw [p.exitTimeLarge_gammaLarge Φ hθ, p.gammaLarge_add_flight Φ θ,
    ← p.gammaLarge_sub_two_pi (Φ + 2 * θ),
    p.billiardCircleAngleLarge_gammaLarge (by linarith [p.ς_lt_pi_div_two, hψ.1])
      (by linarith [p.ς_lt_pi_div_two, hψ.2]), billiardReflAngle_billiardVel_sub_two_pi Φ θ hθ]

/-- Small-arc interior landing under `billiardMap` when
$\varphi + 2\theta \in (\zeta, 2\pi - \zeta)$. -/
theorem LemonParams.billiardMap_small_mem_smallComponentInt_of_mem_Ioo (p : LemonParams) {φ θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hψ : φ + 2 * θ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ)) :
    p.billiardMap (.small φ θ) ∈ p.smallComponentInt := by
  rw [(p.billiardMap_small_shear ⟨hθ.1.le, hθ.2.le⟩ ⟨hψ.1.le, hψ.2.le⟩).1,
    p.mem_smallComponentInt_small]
  exact ⟨hψ, hθ⟩

/-- Small-arc interior landing under `billiardMap` when
$\varphi + 2\theta - 2\pi \in (\zeta, 2\pi - \zeta)$. -/
theorem LemonParams.billiardMap_small_mem_smallComponentInt_of_sub_two_pi_mem_Ioo (p : LemonParams)
    {φ θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hψ : φ + 2 * θ - 2 * Real.pi ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ)) :
    p.billiardMap (.small φ θ) ∈ p.smallComponentInt := by
  rw [(p.billiardMap_small_shear_wrap ⟨hθ.1.le, hθ.2.le⟩ ⟨hψ.1.le, hψ.2.le⟩).1,
    p.mem_smallComponentInt_small]
  exact ⟨hψ, hθ⟩

private lemma LemonParams.gammaLarge_arctan_eq (p : LemonParams) {q' : ℝ × ℝ}
    (hq : planarNormSq (q'.1, q'.2 - p.centerDist) = p.R ^ 2) (hq2 : q'.2 < p.centerDist) :
    p.gammaLarge (billiardCircleAngleLarge p.centerDist q') = q' := by
  have hden : 0 < p.centerDist - q'.2 := sub_pos.mpr hq2
  have hsq : 1 + (q'.1 / (p.centerDist - q'.2)) ^ 2 = p.R ^ 2 / (p.centerDist - q'.2) ^ 2 := by
    simp only [planarNormSq_apply] at hq; field_simp [hden.ne']; linarith
  have hrt : Real.sqrt (1 + (q'.1 / (p.centerDist - q'.2)) ^ 2) = p.R / (p.centerDist - q'.2) := by
    rw [hsq, Real.sqrt_div (sq_nonneg p.R), Real.sqrt_sq p.R_pos.le, Real.sqrt_sq hden.le]
  ext
  · simp only [LemonParams.gammaLarge_def, billiardCircleAngleLarge_def, Real.sin_arctan, hrt]
    field_simp [p.R_pos.ne', hden.ne']
  · simp only [LemonParams.gammaLarge_def, billiardCircleAngleLarge_def, Real.cos_arctan, hrt]
    field_simp [p.R_pos.ne', hden.ne']; ring

private lemma LemonParams.gammaSmall_circleAngle_eq (p : LemonParams) {q' : ℝ × ℝ}
    (hq : planarNormSq q' = p.r ^ 2) :
    p.gammaSmall (billiardCircleAngleSmall q') = q' := by
  set z : ℂ := ⟨q'.2, -q'.1⟩
  have hnorm : ‖z‖ = p.r := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp only [planarNormSq_apply] at hq
    rw [show z.re * z.re + z.im * z.im = p.r ^ 2 by dsimp only [z]; linarith,
      Real.sqrt_sq p.hr.le]
  have hz := Complex.norm_mul_exp_arg_mul_I z
  rw [hnorm, Complex.exp_mul_I] at hz
  have hre := congrArg Complex.re hz; have him := congrArg Complex.im hz
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero] at hre him
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre him
  simp only [Complex.ofReal_re, Complex.ofReal_im] at hre him
  ext
  · simp only [LemonParams.gammaSmall_def, billiardCircleAngleSmall_def]
    rw [add_comm Real.pi z.arg, Real.sin_add_pi]; linarith [show z.im = -q'.1 from rfl]
  · simp only [LemonParams.gammaSmall_def, billiardCircleAngleSmall_def]
    rw [add_comm Real.pi z.arg, Real.cos_add_pi]; linarith [show z.re = q'.2 from rfl]

private lemma sin_pos_iff_mem_Ioo_of_mem_Ioo {ψ : ℝ} (hlo : -Real.pi ≤ ψ) (hhi : ψ ≤ 2 * Real.pi) :
    0 < Real.sin ψ ↔ ψ ∈ Set.Ioo 0 Real.pi := by
  refine ⟨fun hpos => ?_, fun h => Real.sin_pos_of_pos_of_lt_pi h.1 h.2⟩
  by_contra hmem
  rcases le_or_gt ψ 0 with hle | hgt
  · have h1 : Real.sin ψ ≤ 0 := by
      rw [← neg_neg ψ, Real.sin_neg, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  · have hge : Real.pi ≤ ψ := not_lt.mp fun h => hmem ⟨hgt, h⟩
    have h1 : Real.sin ψ ≤ 0 := by
      rw [show Real.sin ψ = -Real.sin (ψ - Real.pi) by rw [Real.sin_sub_pi, neg_neg], neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith

/-- Inner product between the centered large-circle point and outgoing unit velocity. -/
theorem LemonParams.planarDot_gammaLarge_vel (p : LemonParams) (Φ θ : ℝ) :
    planarDot ((p.gammaLarge Φ).1, (p.gammaLarge Φ).2 - p.centerDist) (billiardVel Φ θ) =
      -p.R * Real.sin θ := by
  simp only [LemonParams.gammaLarge_def, billiardVel_apply, planarDot_apply, sub_sub_cancel_left]
  have hs := Real.sin_sub Φ (Φ + θ)
  rw [show Φ - (Φ + θ) = -θ by ring, Real.sin_neg] at hs; linear_combination -p.R * hs

/-- Inner product between the small-circle point and outgoing unit velocity. -/
theorem LemonParams.planarDot_gammaSmall_vel (p : LemonParams) (φ θ : ℝ) :
    planarDot (p.gammaSmall φ) (billiardVel φ θ) = -p.r * Real.sin θ := by
  simp only [LemonParams.gammaSmall_def, billiardVel_apply, planarDot_apply]
  have hs := Real.sin_sub φ (φ + θ)
  rw [show φ - (φ + θ) = -θ by ring, Real.sin_neg] at hs; linear_combination -p.r * hs

/-- Exact cross-arc transition formula from $\mathrm{int}\,M_r$ to $\mathrm{int}\,M_R$. -/
theorem LemonParams.billiardMap_small_eq_large (p : LemonParams) {φ θ : ℝ}
    (hφ : φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ)) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hψ : φ + 2 * θ ∈ Set.Ioo (2 * Real.pi - p.ζ) (2 * Real.pi + p.ζ)) :
    let q := p.gammaSmall φ
    let v := billiardVel φ θ
    let τ := p.exitTimeLarge q v
    let q' := (q.1 + τ * v.1, q.2 + τ * v.2)
    let Φ₁ := billiardCircleAngleLarge p.centerDist q'
    let θ₁ := Φ₁ - (φ + θ) + 2 * Real.pi
    Φ₁ ∈ Set.Ioo (-p.ς) p.ς ∧ θ₁ ∈ Set.Ioo 0 Real.pi ∧
      p.billiardMap (.small φ θ) = .large Φ₁ θ₁ ∧ p.flightTime (.small φ θ) = τ ∧
      p.gammaLarge Φ₁ = q' ∧ 0 < τ ∧
      p.R * Real.sin θ₁ = Real.sqrt (planarDot (q.1, q.2 - p.centerDist) v ^ 2 + p.R ^ 2 -
        planarNormSq (q.1, q.2 - p.centerDist)) := by
  intro q v τ q' Φ₁ θ₁
  have hθc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2.le⟩
  have hlt : τ < p.exitTimeSmall q v := (p.exitTimeLarge_lt_exitTimeSmall_small_iff hφ hθc).mpr hψ
  have hqR : planarNormSq (q.1 - (0, p.centerDist).1, q.2 - (0, p.centerDist).2) < p.R ^ 2 := by
    simpa using p.planarNormSq_gammaSmall_sub_centerLarge_lt_R_sq hφ
  have hτpos : 0 < τ := billiardExitTimeCircle_pos (planarNormSq_billiardVel φ θ) hqR
  have hq'R : planarNormSq (q'.1, q'.2 - p.centerDist) = p.R ^ 2 := by
    simpa [q', τ, v, LemonParams.exitTimeLarge_def] using
      planarNormSq_add_exitTime_eq (c := (0, p.centerDist)) (planarNormSq_billiardVel φ θ)
        (by linarith [sq_nonneg (planarDot (q.1 - 0, q.2 - p.centerDist) v)])
  have hq'r : planarNormSq q' < p.r ^ 2 := by
    rw [p.exitTimeSmall_gammaSmall φ hθc] at hlt
    have hdiff := circle_ray_normSq_diff (c := (0, 0)) (q := q) (v := v) (rad := p.r) (t := τ)
      (planarNormSq_billiardVel φ θ)
    have hdot := p.planarDot_gammaSmall_vel φ θ
    have hnorm : planarNormSq (q.1, q.2) = p.r ^ 2 := by simpa using p.planarNormSq_gammaSmall φ
    simp only [q', sub_zero] at hdiff ⊢; rw [hdot, hnorm] at hdiff
    have : τ * (τ - 2 * p.r * Real.sin θ) < 0 := mul_neg_of_pos_of_neg hτpos (sub_neg.mpr hlt)
    linarith
  have hq'2 : q'.2 < p.centerDist := by
    simp only [planarNormSq_apply] at hq'R hq'r
    have h2 : p.r ^ 2 < p.R ^ 2 := sq_lt_sq' (by linarith [p.hr, p.R_pos]) p.hR
    have hmul : 2 * p.centerDist * q'.2 < p.centerDist ^ 2 := by nlinarith
    nlinarith [p.centerDist_pos]
  have hγ : p.gammaLarge Φ₁ = q' := p.gammaLarge_arctan_eq hq'R hq'2
  have hΦ_Ioo : Φ₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hΦ_ς : Φ₁ ∈ Set.Ioo (-p.ς) p.ς := by
    by_contra hmem
    have hpos : p.r ^ 2 ≤ planarNormSq (p.gammaLarge Φ₁) := by
      rw [p.planarNormSq_gammaLarge]
      have hcos : Real.cos Φ₁ ≤ Real.cos p.ς := by
        rcases le_or_gt p.ς Φ₁ with h1 | h1
        · exact Real.strictAntiOn_cos.antitoneOn
            ⟨p.ς_pos.le, by linarith [p.ς_lt_pi_div_two, Real.pi_pos]⟩
            ⟨p.ς_pos.le.trans h1, hΦ_Ioo.2.le.trans (by linarith [Real.pi_pos])⟩ h1
        · rw [← Real.cos_neg Φ₁]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨p.ς_pos.le, by linarith [p.ς_lt_pi_div_two, Real.pi_pos]⟩
            ⟨by linarith [not_lt.mp fun h => hmem ⟨h, h1⟩], by linarith [hΦ_Ioo.1, Real.pi_pos]⟩
            (by linarith [not_lt.mp fun h => hmem ⟨h, h1⟩])
      nlinarith [mul_pos (mul_pos two_pos p.centerDist_pos) p.R_pos]
    rw [hγ] at hpos; linarith
  have hsqrt : p.R * Real.sin θ₁ = Real.sqrt (planarDot (q.1, q.2 - p.centerDist) v ^ 2 +
      p.R ^ 2 - planarNormSq (q.1, q.2 - p.centerDist)) := by
    have hdot : planarDot (q'.1, q'.2 - p.centerDist) v = p.R * Real.sin (Φ₁ - (φ + θ)) := by
      rw [← hγ]; simp only [LemonParams.gammaLarge_def, v, billiardVel_apply, planarDot_apply,
        sub_sub_cancel_left]; linear_combination -p.R * Real.sin_sub Φ₁ (φ + θ)
    have hdot2 : planarDot (q'.1, q'.2 - p.centerDist) v =
        planarDot (q.1, q.2 - p.centerDist) v + τ := by
      have hv1 := planarNormSq_billiardVel φ θ
      simp only [q', planarDot_apply, planarNormSq_apply] at hv1 ⊢; linear_combination τ * hv1
    have hτdef : planarDot (q.1, q.2 - p.centerDist) v + τ = Real.sqrt (planarDot (q.1,
        q.2 - p.centerDist) v ^ 2 + p.R ^ 2 - planarNormSq (q.1, q.2 - p.centerDist)) := by
      dsimp only [τ]
      rw [LemonParams.exitTimeLarge_def, billiardExitTimeCircle_def]
      simp [planarDot_apply, planarNormSq_apply]; ring
    rw [show Real.sin θ₁ = Real.sin (Φ₁ - (φ + θ)) from Real.sin_add_two_pi _, ← hdot, hdot2, hτdef]
  have hsin_pos : 0 < Real.sin θ₁ := by
    have hdisc : 0 < planarDot (q.1, q.2 - p.centerDist) v ^ 2 + p.R ^ 2 -
        planarNormSq (q.1, q.2 - p.centerDist) := by
      simp only [planarNormSq_apply] at hqR ⊢
      linarith [sq_nonneg (planarDot (q.1, q.2 - p.centerDist) v)]
    exact pos_of_mul_pos_right (by rw [hsqrt]; exact Real.sqrt_pos.mpr hdisc) p.R_pos.le
  have hθ₁ : θ₁ ∈ Set.Ioo 0 Real.pi :=
    (sin_pos_iff_mem_Ioo_of_mem_Ioo
      (by linarith [hΦ_ς.1, p.ς_lt_ζ, p.hζ_pos, hφ.2, hθ.2])
      (by linarith [hΦ_ς.2, p.ς_lt_ζ, hφ.1, hθ.1])).mp hsin_pos
  have hrefl : billiardReflAngle Φ₁ v = θ₁ := by
    rw [billiardReflAngle_def]
    have hdot : v.1 * Real.cos Φ₁ + v.2 * Real.sin Φ₁ = Real.cos θ₁ := by
      dsimp only [v, θ₁]; rw [billiardVel_apply, Real.cos_add_two_pi, Real.cos_sub]; ring
    rw [hdot, Real.arccos_cos hθ₁.1.le hθ₁.2.le]
  have hmap : p.billiardMap (.small φ θ) = .large Φ₁ θ₁ := by
    rw [LemonParams.billiardMap_def]; dsimp only
    rw [LemonParams.pos_small, LemonParams.vel_small,
      ite_eq_right_iff.mpr fun h => absurd hlt (not_lt.mpr h)]
    exact congrArg (LemonPhase.large Φ₁) hrefl
  exact ⟨hΦ_ς, hθ₁, hmap, by rw [LemonParams.flightTime_def]; exact min_eq_right hlt.le,
    hγ, hτpos, hsqrt⟩

/-- Exact cross-arc transition formula from $\mathrm{int}\,M_R$ to $\mathrm{int}\,M_r$. -/
theorem LemonParams.billiardMap_large_eq_small (p : LemonParams) {Φ θ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hψ : Φ + 2 * θ ∈ Set.Ioo p.ς (2 * Real.pi - p.ς)) :
    let q := p.gammaLarge Φ
    let v := billiardVel Φ θ
    let τ := p.exitTimeSmall q v
    let q' := (q.1 + τ * v.1, q.2 + τ * v.2)
    let φ₂ := billiardCircleAngleSmall q'
    let θ₂ := φ₂ - (Φ + θ)
    φ₂ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) ∧ θ₂ ∈ Set.Ioo 0 Real.pi ∧
      p.billiardMap (.large Φ θ) = .small φ₂ θ₂ ∧ p.flightTime (.large Φ θ) = τ ∧
      p.gammaSmall φ₂ = q' ∧ 0 < τ ∧
      p.r * Real.sin θ₂ = Real.sqrt (planarDot q v ^ 2 + p.r ^ 2 - planarNormSq q) := by
  intro q v τ q' φ₂ θ₂
  have hθc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2.le⟩
  have hlt : τ < p.exitTimeLarge q v := (p.exitTimeSmall_lt_exitTimeLarge_large_iff hΦ hθc).mpr hψ
  have hqr : planarNormSq (q.1 - (0, 0).1, q.2 - (0, 0).2) < p.r ^ 2 := by
    simpa using p.planarNormSq_gammaLarge_lt_r_sq hΦ
  have hτpos : 0 < τ := billiardExitTimeCircle_pos (planarNormSq_billiardVel Φ θ) hqr
  have hq'r : planarNormSq q' = p.r ^ 2 := by
    simpa [q', τ, v, LemonParams.exitTimeSmall_def] using planarNormSq_add_exitTime_eq (c := (0, 0))
      (planarNormSq_billiardVel Φ θ) (by linarith [sq_nonneg (planarDot (q.1 - 0, q.2 - 0) v)])
  have hq'R : planarNormSq (q'.1, q'.2 - p.centerDist) < p.R ^ 2 := by
    rw [p.exitTimeLarge_gammaLarge Φ hθc] at hlt
    have hdiff := circle_ray_normSq_diff (c := (0, p.centerDist)) (q := q) (v := v) (rad := p.R)
      (t := τ) (planarNormSq_billiardVel Φ θ)
    have hdot := p.planarDot_gammaLarge_vel Φ θ
    have hnorm : planarNormSq (q.1, q.2 - p.centerDist) = p.R ^ 2 := by
      simpa using p.planarNormSq_gammaLarge_sub_centerLarge Φ
    simp only [q', sub_zero] at hdiff ⊢; rw [hdot, hnorm] at hdiff
    have : τ * (τ - 2 * p.R * Real.sin θ) < 0 := mul_neg_of_pos_of_neg hτpos (sub_neg.mpr hlt)
    linarith
  have hγ : p.gammaSmall φ₂ = q' := p.gammaSmall_circleAngle_eq hq'r
  have hnot_bot : q'.1 ≠ 0 ∨ 0 ≤ q'.2 := by
    by_contra hbot; push Not at hbot; simp only [planarNormSq_apply] at hq'r hq'R
    have hq2 : q'.2 = -p.r := by nlinarith [p.hr]
    have h0 := p.planarNormSq_gammaSmall_sub_centerLarge_gt_R_sq ⟨neg_lt_zero.mpr p.hζ_pos,
      p.hζ_pos⟩
    simp only [LemonParams.gammaSmall_def, planarNormSq_apply, Real.sin_zero, Real.cos_zero,
      mul_zero, mul_one] at h0
    rw [hbot.1, hq2] at hq'R; linarith
  have harg_ne : (⟨q'.2, -q'.1⟩ : ℂ).arg ≠ Real.pi := by
    intro hpi; have hcond := Complex.arg_eq_pi_iff.mp hpi
    rcases hnot_bot with h1 | h2
    · exact h1 (by have him := hcond.2; dsimp at him; linarith)
    · exact not_lt_of_ge h2 hcond.1
  have hφ_2π : φ₂ ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨by dsimp only [φ₂]; rw [billiardCircleAngleSmall_def]
        linarith [Complex.neg_pi_lt_arg (⟨q'.2, -q'.1⟩ : ℂ)],
     by dsimp only [φ₂]; rw [billiardCircleAngleSmall_def]
        linarith [lt_of_le_of_ne (Complex.arg_le_pi _) harg_ne]⟩
  have hφ_ζ : φ₂ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) := by
    rw [← hγ, p.planarNormSq_gammaSmall_sub_centerLarge] at hq'R
    have hpos : 0 < 2 * p.centerDist * p.r := mul_pos (mul_pos two_pos p.centerDist_pos) p.hr
    exact (cos_lt_cos_of_Ioo_neg p.hζ_pos p.hζ_lt
      ⟨by linarith [p.hζ_pos, hφ_2π.1], by linarith [p.hζ_pos, hφ_2π.2]⟩).mp (by nlinarith)
  have hsqrt : p.r * Real.sin θ₂ = Real.sqrt (planarDot q v ^ 2 + p.r ^ 2 - planarNormSq q) := by
    have hdot : planarDot q' v = p.r * Real.sin θ₂ := by
      rw [← hγ]; simp only [LemonParams.gammaSmall_def, v, billiardVel_apply, planarDot_apply, θ₂]
      linear_combination -p.r * Real.sin_sub φ₂ (Φ + θ)
    have hdot2 : planarDot q' v = planarDot q v + τ := by
      have hv1 := planarNormSq_billiardVel Φ θ
      simp only [q', planarDot_apply, planarNormSq_apply] at hv1 ⊢; linear_combination τ * hv1
    have hτdef : planarDot q v + τ = Real.sqrt (planarDot q v ^ 2 + p.r ^ 2 - planarNormSq q) := by
      dsimp only [τ]; rw [LemonParams.exitTimeSmall_def, billiardExitTimeCircle_def]
      simp [planarDot_apply, planarNormSq_apply]; ring
    rw [← hdot, hdot2, hτdef]
  have hsin_pos : 0 < Real.sin θ₂ := by
    have hdisc : 0 < planarDot q v ^ 2 + p.r ^ 2 - planarNormSq q := by
      simp only [planarNormSq_apply] at hqr ⊢; linarith [sq_nonneg (planarDot q v)]
    exact pos_of_mul_pos_right (by rw [hsqrt]; exact Real.sqrt_pos.mpr hdisc) p.hr.le
  have hθ₂ : θ₂ ∈ Set.Ioo 0 Real.pi :=
    (sin_pos_iff_mem_Ioo_of_mem_Ioo (by linarith [hφ_2π.1, hΦ.2, hψ.2, Real.pi_pos])
      (by linarith [hφ_2π.2, hΦ.1, hψ.1])).mp hsin_pos
  have hrefl : billiardReflAngle φ₂ v = θ₂ := by
    rw [billiardReflAngle_def]
    have hdot : v.1 * Real.cos φ₂ + v.2 * Real.sin φ₂ = Real.cos θ₂ := by
      dsimp only [v, θ₂]; rw [billiardVel_apply, Real.cos_sub]; ring
    rw [hdot, Real.arccos_cos hθ₂.1.le hθ₂.2.le]
  have hmap : p.billiardMap (.large Φ θ) = .small φ₂ θ₂ := by
    rw [LemonParams.billiardMap_def]; dsimp only
    rw [LemonParams.pos_large, LemonParams.vel_large, ite_eq_left_iff.mpr fun h => absurd hlt.le h]
    exact congrArg (LemonPhase.small φ₂) hrefl
  exact ⟨hφ_ζ, hθ₂, hmap, by rw [LemonParams.flightTime_def]; exact min_eq_left hlt.le,
    hγ, hτpos, hsqrt⟩

private lemma LemonParams.pos_symI_symJ (p : LemonParams) (x : LemonPhase) :
    p.pos x.symI.symJ = (-(p.pos x).1, (p.pos x).2) := by
  cases x <;> simp [LemonParams.gammaSmall_def, LemonParams.gammaLarge_def,
    Real.sin_two_pi_sub, Real.cos_two_pi_sub]

private lemma LemonParams.vel_symI_symJ (p : LemonParams) (x : LemonPhase) :
    p.vel x.symI.symJ = (-(p.vel x).1, (p.vel x).2) := by
  cases x with
  | small φ θ =>
    simp only [LemonPhase.symI_small, LemonPhase.symJ_small, LemonParams.vel_small,
      billiardVel_apply]
    ext <;> [have := Real.cos_add_two_pi (Real.pi - (φ + θ));
      have := Real.sin_add_two_pi (Real.pi - (φ + θ))] <;>
      [rw [show (2 * Real.pi - φ) + (Real.pi - θ) = (Real.pi - (φ + θ)) + 2 * Real.pi by ring,
        this, Real.cos_pi_sub];
       rw [show (2 * Real.pi - φ) + (Real.pi - θ) = (Real.pi - (φ + θ)) + 2 * Real.pi by ring,
        this, Real.sin_pi_sub]]
  | large Φ θ =>
    simp only [LemonPhase.symI_large, LemonPhase.symJ_large, LemonParams.vel_large,
      billiardVel_apply]
    ext <;> [rw [show -Φ + (Real.pi - θ) = Real.pi - (Φ + θ) by ring, Real.cos_pi_sub];
      rw [show -Φ + (Real.pi - θ) = Real.pi - (Φ + θ) by ring, Real.sin_pi_sub]]

private lemma exitTime_reflectX (cy rad : ℝ) (q v : ℝ × ℝ) :
    billiardExitTimeCircle (0, cy) rad (-q.1, q.2) (-v.1, v.2) =
      billiardExitTimeCircle (0, cy) rad q v := by
  rw [billiardExitTimeCircle_def, billiardExitTimeCircle_def]
  simp only [planarDot_apply, planarNormSq_apply, sub_zero]; ring_nf

/-- Equality characterization of `billiardExitTimeCircle` for a ray starting strictly inside a
disk. -/
theorem billiardExitTimeCircle_eq_of_normSq_eq {c q v : ℝ × ℝ} {rad t : ℝ}
    (hv : planarNormSq v = 1) (hq : planarNormSq (q.1 - c.1, q.2 - c.2) < rad ^ 2) (ht : 0 ≤ t)
    (heq : planarNormSq (q.1 + t * v.1 - c.1, q.2 + t * v.2 - c.2) = rad ^ 2) :
    billiardExitTimeCircle c rad q v = t := by
  obtain ⟨s, hs, hfac⟩ := circle_ray_normSq_fac hv hq ht
  rw [heq, sub_self] at hfac; rcases mul_eq_zero.mp hfac.symm with h0 | h0 <;> linarith

private lemma LemonParams.billiardMap_small_hit_normSq_le (p : LemonParams) {x : LemonPhase}
    (hx : x ∈ p.smallComponentInt ∪ p.largeComponentInt)
    (hle : p.exitTimeSmall (p.pos x) (p.vel x) ≤ p.exitTimeLarge (p.pos x) (p.vel x)) :
    let q := p.pos x; let v := p.vel x; let tS := p.exitTimeSmall q v
    let q' := (q.1 + tS * v.1, q.2 + tS * v.2)
    planarNormSq q' = p.r ^ 2 ∧ planarNormSq (q'.1, q'.2 - p.centerDist) ≤ p.R ^ 2 := by
  intro q v tS q'
  rcases hx with hx | hx <;> rcases x with ⟨φ, θ⟩ | ⟨Φ, θ⟩ <;> simp only [
    LemonParams.mem_smallComponentInt_small, LemonParams.mem_smallComponentInt_large,
    LemonParams.mem_largeComponentInt_small, LemonParams.mem_largeComponentInt_large] at hx
  · have hθc : θ ∈ Set.Icc 0 Real.pi := ⟨hx.2.1.le, hx.2.2.le⟩
    have htS : tS = 2 * p.r * Real.sin θ := p.exitTimeSmall_gammaSmall φ hθc
    have hr : planarNormSq q' = p.r ^ 2 := by
      have hpt := p.gammaSmall_add_flight φ θ
      have hq'eq : q' = p.gammaSmall (φ + 2 * θ) := by
        simpa [q', q, v, htS, LemonParams.pos_small, LemonParams.vel_small] using hpt
      rw [hq'eq]; exact p.planarNormSq_gammaSmall (φ + 2 * θ)
    have hqR : planarNormSq ((p.gammaSmall φ).1 - 0, (p.gammaSmall φ).2 - p.centerDist) <
        p.R ^ 2 := by simpa using p.planarNormSq_gammaSmall_sub_centerLarge_lt_R_sq hx.1
    have ht0 : 0 ≤ tS := by
      rw [htS]; exact mul_nonneg (mul_pos two_pos p.hr).le (Real.sin_nonneg_of_mem_Icc hθc)
    refine ⟨hr, ?_⟩
    by_contra hgt; push Not at hgt
    have hgt' : p.R ^ 2 < planarNormSq ((p.gammaSmall φ).1 + tS * (billiardVel φ θ).1 -
        (0 : ℝ × ℝ).1, (p.gammaSmall φ).2 + tS * (billiardVel φ θ).2 - p.centerDist) := by
      simpa [q', q, v] using hgt
    exact not_lt_of_ge hle ((planarNormSq_add_smul_vel_sub_center_gt_iff (c := (0, p.centerDist))
      (planarNormSq_billiardVel φ θ) hqR ht0).mp hgt')
  · have hθc : θ ∈ Set.Icc 0 Real.pi := ⟨hx.2.1.le, hx.2.2.le⟩
    have hqr : planarNormSq (q.1 - 0, q.2 - 0) < p.r ^ 2 := by
      simpa [q] using p.planarNormSq_gammaLarge_lt_r_sq hx.1
    have htS0 : 0 ≤ tS := (billiardExitTimeCircle_pos (planarNormSq_billiardVel Φ θ) hqr).le
    have hr : planarNormSq q' = p.r ^ 2 := by
      simpa [q', tS, v, LemonParams.exitTimeSmall_def, LemonParams.vel_large] using
        planarNormSq_add_exitTime_eq (c := (0, 0)) (planarNormSq_billiardVel Φ θ)
          (by linarith [sq_nonneg (planarDot (q.1 - 0, q.2 - 0) (billiardVel Φ θ)), hqr])
    have hdiff := circle_ray_normSq_diff (c := (0, p.centerDist)) (q := q) (v := v)
      (rad := p.R) (t := tS) (planarNormSq_billiardVel Φ θ)
    have hdot := p.planarDot_gammaLarge_vel Φ θ
    have hnorm := p.planarNormSq_gammaLarge_sub_centerLarge Φ
    have htL := p.exitTimeLarge_gammaLarge Φ hθc
    simp only [q, v, LemonParams.pos_large, LemonParams.vel_large, sub_zero] at hdiff
    rw [hdot, hnorm] at hdiff
    have hsub : planarNormSq (q'.1, q'.2 - p.centerDist) - p.R ^ 2 =
        tS * (tS - p.exitTimeLarge (p.gammaLarge Φ) (billiardVel Φ θ)) := by
      simp only [q', q, v, LemonParams.pos_large, LemonParams.vel_large] at hdiff ⊢
      rw [htL]; linarith
    have hnonpos : tS * (tS - p.exitTimeLarge (p.gammaLarge Φ) (billiardVel Φ θ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos htS0 (sub_nonpos.mpr hle)
    exact ⟨hr, by linarith⟩

/-- Reflection conjugation $J(T(x)) = T^{-1}(J(x))$ on
$\mathrm{int}\,M_r \cup \mathrm{int}\,M_R$. -/
theorem LemonParams.billiardMap_symJ_conj (p : LemonParams) {x : LemonPhase}
    (hx : x ∈ p.smallComponentInt ∪ p.largeComponentInt) :
    (p.billiardMap x).symJ = p.billiardMapInv x.symJ := by
  rw [LemonParams.billiardMapInv_def, ← LemonPhase.symI_symJ_comm]
  set q := p.pos x; set v := p.vel x
  set tS := p.exitTimeSmall q v; set tL := p.exitTimeLarge q v
  have htS : p.exitTimeSmall (p.pos x.symI.symJ) (p.vel x.symI.symJ) = tS := by
    rw [p.pos_symI_symJ, p.vel_symI_symJ]; exact exitTime_reflectX 0 p.r q v
  have htL : p.exitTimeLarge (p.pos x.symI.symJ) (p.vel x.symI.symJ) = tL := by
    rw [p.pos_symI_symJ, p.vel_symI_symJ]; exact exitTime_reflectX p.centerDist p.R q v
  rw [LemonParams.billiardMap_def, LemonParams.billiardMap_def]; dsimp only
  rw [htS, htL, p.pos_symI_symJ, p.vel_symI_symJ]
  split_ifs with hle
  · set q' := (q.1 + tS * v.1, q.2 + tS * v.2)
    rw [show (-q.1 + tS * -v.1, q.2 + tS * v.2) = (-q'.1, q'.2) by ext <;> ring]
    obtain ⟨hq'r, hq'R⟩ := p.billiardMap_small_hit_normSq_le hx hle
    change planarNormSq q' = p.r ^ 2 at hq'r
    change planarNormSq (q'.1, q'.2 - p.centerDist) ≤ p.R ^ 2 at hq'R
    have harg_ne : (⟨q'.2, -q'.1⟩ : ℂ).arg ≠ Real.pi := by
      intro hpi; have hcond := Complex.arg_eq_pi_iff.mp hpi
      have h1 : q'.1 = 0 := by have him := hcond.2; dsimp at him; linarith
      have h2 : q'.2 = -p.r := by
        simp only [planarNormSq_apply] at hq'r; rw [h1] at hq'r; nlinarith [hcond.1, p.hr]
      have hR0 := p.planarNormSq_gammaSmall_sub_centerLarge_gt_R_sq
        ⟨neg_lt_zero.mpr p.hζ_pos, p.hζ_pos⟩
      simp only [LemonParams.gammaSmall_def, Real.sin_zero, Real.cos_zero, mul_zero, mul_one,
        planarNormSq_apply] at hR0
      simp only [planarNormSq_apply] at hq'R; rw [h1, h2] at hq'R; linarith
    have hconj : (⟨q'.2, q'.1⟩ : ℂ) = starRingEnd ℂ ⟨q'.2, -q'.1⟩ := Complex.ext rfl (by simp)
    have hφJ : billiardCircleAngleSmall (-q'.1, q'.2) =
      2 * Real.pi - billiardCircleAngleSmall q' := by
      simp only [billiardCircleAngleSmall_def, neg_neg, hconj, Complex.arg_conj]
      rw [ite_eq_right_iff.mpr fun h => absurd h harg_ne]; ring
    have hreflJ : billiardReflAngle (2 * Real.pi - billiardCircleAngleSmall q') (-v.1, v.2) =
        Real.pi - billiardReflAngle (billiardCircleAngleSmall q') v := by
      simp only [billiardReflAngle_def, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
      rw [show (-v.1) * Real.cos (billiardCircleAngleSmall q') +
        v.2 * (-Real.sin (billiardCircleAngleSmall q')) =
        -(v.1 * Real.cos (billiardCircleAngleSmall q') +
        v.2 * Real.sin (billiardCircleAngleSmall q')) by ring, Real.arccos_neg]
    dsimp only [v] at hreflJ
    simp only [LemonPhase.symJ_small, LemonPhase.symI_small, hφJ, hreflJ, sub_sub_cancel]
  · set q' := (q.1 + tL * v.1, q.2 + tL * v.2)
    rw [show (-q.1 + tL * -v.1, q.2 + tL * v.2) = (-q'.1, q'.2) by ext <;> ring]
    have hΦJ : billiardCircleAngleLarge p.centerDist (-q'.1, q'.2) =
        -billiardCircleAngleLarge p.centerDist q' := by
      simp only [billiardCircleAngleLarge_def, neg_div, Real.arctan_neg]
    have hreflJ : billiardReflAngle (-billiardCircleAngleLarge p.centerDist q') (-v.1, v.2) =
        Real.pi - billiardReflAngle (billiardCircleAngleLarge p.centerDist q') v := by
      simp only [billiardReflAngle_def, Real.cos_neg, Real.sin_neg]
      rw [show (-v.1) * Real.cos (billiardCircleAngleLarge p.centerDist q') +
        v.2 * (-Real.sin (billiardCircleAngleLarge p.centerDist q')) =
        -(v.1 * Real.cos (billiardCircleAngleLarge p.centerDist q') +
        v.2 * Real.sin (billiardCircleAngleLarge p.centerDist q')) by ring, Real.arccos_neg]
    dsimp only [v] at hreflJ
    simp only [LemonPhase.symJ_large, LemonPhase.symI_large, hΦJ, hreflJ, sub_sub_cancel]

/-- Mirror symmetry $I \circ J$ commutes with `billiardMap` on
$\mathrm{int}\,M_r \cup \mathrm{int}\,M_R$. -/
theorem LemonParams.billiardMap_symI_symJ_comm (p : LemonParams) {x : LemonPhase}
    (hx : x ∈ p.smallComponentInt ∪ p.largeComponentInt) :
    p.billiardMap x.symI.symJ = (p.billiardMap x).symI.symJ := by
  have h1 := congrArg LemonPhase.symI (p.billiardMap_symJ_conj hx)
  rw [LemonParams.billiardMapInv_def, LemonPhase.symI_symI, ← LemonPhase.symI_symJ_comm,
    ← LemonPhase.symI_symJ_comm] at h1
  exact h1.symm

private lemma billiardCircleAngleSmall_mem_two_pi_sub_of_normSq_eq {p : LemonParams} {q' : ℝ × ℝ}
    (hq : planarNormSq q' = p.r ^ 2) (hR : planarNormSq (q'.1, q'.2 - p.centerDist) = p.R ^ 2) :
    billiardCircleAngleSmall q' = p.ζ ∨ billiardCircleAngleSmall q' = 2 * Real.pi - p.ζ := by
  have hγ := p.gammaSmall_circleAngle_eq hq; set φ := billiardCircleAngleSmall q'
  have hcos : Real.cos φ = Real.cos p.ζ := by
    rw [← hγ, p.planarNormSq_gammaSmall_sub_centerLarge] at hR
    nlinarith [mul_pos (mul_pos two_pos p.centerDist_pos) p.hr]
  have hφ : φ ∈ Set.Ioc 0 (2 * Real.pi) :=
    ⟨by dsimp only [φ]; rw [billiardCircleAngleSmall_def]
        linarith [Complex.neg_pi_lt_arg (⟨q'.2, -q'.1⟩ : ℂ)],
     by dsimp only [φ]; rw [billiardCircleAngleSmall_def]
        linarith [Complex.arg_le_pi (⟨q'.2, -q'.1⟩ : ℂ)]⟩
  by_cases hpi : φ ≤ Real.pi
  · left; exact Real.injOn_cos ⟨hφ.1.le, hpi⟩ ⟨p.hζ_pos.le, by linarith [p.hζ_lt, Real.pi_pos]⟩ hcos
  · right
    have hsub : 2 * Real.pi - φ = p.ζ := Real.injOn_cos ⟨by linarith [hφ.2], by linarith⟩
      ⟨p.hζ_pos.le, by linarith [p.hζ_lt, Real.pi_pos]⟩ (by rw [Real.cos_two_pi_sub, hcos])
    linarith

private lemma planarNormSq_neg_billiardVel (α θ : ℝ) : planarNormSq (-billiardVel α θ) = 1 := by
  rw [planarNormSq_neg, planarNormSq_billiardVel]

private lemma billiardReflAngle_neg_vel_same (α θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    billiardReflAngle α (-billiardVel α θ) = Real.pi - θ := by
  rw [billiardReflAngle_def]
  have hdot : (-billiardVel α θ).1 * Real.cos α + (-billiardVel α θ).2 * Real.sin α =
      Real.cos (Real.pi - θ) := by
    simp only [Prod.fst_neg, Prod.snd_neg, billiardVel_apply, Real.cos_pi_sub]
    have hc := Real.cos_sub α (α + θ); rw [sub_add_cancel_left, Real.cos_neg] at hc; linarith
  rw [hdot, Real.arccos_cos (by linarith [hθ.2]) (by linarith [hθ.1])]

private lemma LemonParams.not_mem_int_of_exitTime_eq (p : LemonParams) {x : LemonPhase}
    (hx : x ∈ p.smallComponentInt ∪ p.largeComponentInt)
    (heq : p.exitTimeSmall (p.pos x) (p.vel x) = p.exitTimeLarge (p.pos x) (p.vel x)) :
    p.billiardMap x ∉ p.smallComponentInt ∪ p.largeComponentInt := by
  intro hx'
  set q := p.pos x; set v := p.vel x; set tS := p.exitTimeSmall q v
  set q' := (q.1 + tS * v.1, q.2 + tS * v.2)
  have hqr : planarNormSq q' = p.r ^ 2 := (p.billiardMap_small_hit_normSq_le hx heq.le).1
  have hqR : planarNormSq (q'.1, q'.2 - p.centerDist) = p.R ^ 2 := by
    have hv : planarNormSq v = 1 := by cases x <;> exact planarNormSq_billiardVel _ _
    have hdisc : 0 ≤ planarDot (q.1 - 0, q.2 - p.centerDist) v ^ 2 + p.R ^ 2 -
        planarNormSq (q.1 - 0, q.2 - p.centerDist) := by
      rcases hx with hx | hx <;> rcases x with ⟨φ, θ⟩ | ⟨Φ, θ⟩ <;> simp only [
        LemonParams.mem_smallComponentInt_small, LemonParams.mem_smallComponentInt_large,
        LemonParams.mem_largeComponentInt_small, LemonParams.mem_largeComponentInt_large] at hx
      · have := p.planarNormSq_gammaSmall_sub_centerLarge_lt_R_sq hx.1
        simp only [q, LemonParams.pos_small, sub_zero]
        linarith [sq_nonneg (planarDot ((p.gammaSmall φ).1, (p.gammaSmall φ).2 - p.centerDist) v)]
      · have := p.planarNormSq_gammaLarge_sub_centerLarge Φ
        simp only [q, LemonParams.pos_large, sub_zero]
        linarith [sq_nonneg (planarDot ((p.gammaLarge Φ).1, (p.gammaLarge Φ).2 - p.centerDist) v)]
    simpa [q', tS, LemonParams.exitTimeLarge_def, heq] using
      planarNormSq_add_exitTime_eq (c := (0, p.centerDist)) (q := q) (v := v) (rad := p.R) hv hdisc
  rw [p.billiardMap_def] at hx'; dsimp only at hx'
  rw [ite_eq_left_iff.mpr fun h => absurd heq.le h] at hx'
  simp only [Set.mem_union, p.mem_smallComponentInt_small, p.mem_largeComponentInt_small,
    or_false] at hx'
  rcases billiardCircleAngleSmall_mem_two_pi_sub_of_normSq_eq hqr hqR with h0 | h0 <;>
    linarith [hx'.1.1, hx'.1.2]

/-- Left inverse identity $T^{-1}(T(x)) = x$ on nonsingular interior points. -/
theorem LemonParams.billiardMapInv_billiardMap (p : LemonParams) {x : LemonPhase}
    (hx : x ∈ p.smallComponentInt ∪ p.largeComponentInt)
    (hx' : p.billiardMap x ∈ p.smallComponentInt ∪ p.largeComponentInt) :
    p.billiardMapInv (p.billiardMap x) = x := by
  rcases hx with hx | hx <;> rcases x with ⟨φ, θ⟩ | ⟨Φ, θ⟩ <;> simp only [
    LemonParams.mem_smallComponentInt_small, LemonParams.mem_smallComponentInt_large,
    LemonParams.mem_largeComponentInt_small, LemonParams.mem_largeComponentInt_large] at hx
  · have hθc : θ ∈ Set.Icc 0 Real.pi := ⟨hx.2.1.le, hx.2.2.le⟩
    rcases lt_trichotomy (φ + 2 * θ) (2 * Real.pi - p.ζ) with h1 | h1 | h1
    · rw [(p.billiardMap_small_shear hθc ⟨by linarith [hx.1.1, hx.2.1], h1.le⟩).1,
        LemonParams.billiardMapInv_def, LemonPhase.symI_small,
        (p.billiardMap_small_shear_wrap ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩
          ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩).1]
      simp [LemonPhase.symI_small]; ring
    · have hmap := p.billiardMap_small_of_le hθc
        (by linarith [p.hζ_pos, hx.1.1, hx.2.1])
        (by linarith [p.hζ_pos, h1])
        (p.exitTimeSmall_le_exitTimeLarge_of_mem_Icc hθc ⟨by linarith [hx.1.1, hx.2.1], h1.le⟩)
      rw [hmap, h1] at hx'
      simp [p.mem_smallComponentInt_small, p.mem_largeComponentInt_small] at hx'
    · rcases lt_trichotomy (φ + 2 * θ) (2 * Real.pi + p.ζ) with h2 | h2 | h2
      · obtain ⟨_, _, hmap, _, hγ, hτpos, _⟩ := p.billiardMap_small_eq_large hx.1 hx.2 ⟨h1, h2⟩
        set q := p.gammaSmall φ; set v := billiardVel φ θ
        set τ := p.exitTimeLarge q v; set q' := (q.1 + τ * v.1, q.2 + τ * v.2)
        set Φ₁ := billiardCircleAngleLarge p.centerDist q'; set θ₁ := Φ₁ - (φ + θ) + 2 * Real.pi
        have hv1 : billiardVel Φ₁ (Real.pi - θ₁) = -v := by
          dsimp only [v, θ₁]; rw [billiardVel_apply, billiardVel_apply]
          ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;>
            [rw [show Φ₁ + (Real.pi - (Φ₁ - (φ + θ) + 2 * Real.pi)) = (φ + θ) - Real.pi by ring,
              Real.cos_sub_pi];
             rw [show Φ₁ + (Real.pi - (Φ₁ - (φ + θ) + 2 * Real.pi)) = (φ + θ) - Real.pi by ring,
              Real.sin_sub_pi]]
        have hq'0 : q'.1 + τ * (-v).1 = q.1 ∧ q'.2 + τ * (-v).2 = q.2 := by
          dsimp only [q']; simp only [Prod.fst_neg, Prod.snd_neg]; constructor <;> ring
        have hqr : planarNormSq (q'.1 - 0, q'.2 - 0) < p.r ^ 2 := by
          have hlt := (p.exitTimeLarge_lt_exitTimeSmall_small_iff hx.1 hθc).mpr ⟨h1, h2⟩
          rw [p.exitTimeSmall_gammaSmall φ hθc] at hlt
          have hdiff := circle_ray_normSq_diff (c := (0, 0)) (q := q) (v := v) (rad := p.r)
            (t := τ) (planarNormSq_billiardVel φ θ)
          simp only [sub_zero] at hdiff
          rw [p.planarDot_gammaSmall_vel, p.planarNormSq_gammaSmall] at hdiff
          have : τ * (τ - 2 * p.r * Real.sin θ) < 0 := mul_neg_of_pos_of_neg hτpos (sub_neg.mpr hlt)
          simp only [q', sub_zero] at hdiff ⊢; linarith
        have htS : p.exitTimeSmall q' (-v) = τ := by
          rw [LemonParams.exitTimeSmall_def]
          exact billiardExitTimeCircle_eq_of_normSq_eq (planarNormSq_neg_billiardVel φ θ)
            hqr hτpos.le (by
              simp only [sub_zero, hq'0.1, hq'0.2]; exact p.planarNormSq_gammaSmall φ)
        have htL : τ < p.exitTimeLarge q' (-v) := by
          rw [LemonParams.exitTimeLarge_def]
          apply lt_billiardExitTimeCircle_of_normSq_lt (planarNormSq_neg_billiardVel φ θ)
          rw [hq'0.1, hq'0.2]; simpa using p.planarNormSq_gammaSmall_sub_centerLarge_lt_R_sq hx.1
        rw [hmap, LemonParams.billiardMapInv_def, LemonPhase.symI_large,
          LemonParams.billiardMap_def]; dsimp only
        rw [LemonParams.pos_large, LemonParams.vel_large, hγ, hv1, htS]
        split_ifs with hle
        · rw [hq'0.1, hq'0.2, p.billiardCircleAngleSmall_gammaSmall (lt_trans p.hζ_pos hx.1.1)
              (lt_trans hx.1.2 (by linarith [p.hζ_pos])),
            billiardReflAngle_neg_vel_same φ θ hθc, LemonPhase.symI_small, sub_sub_cancel]
        · exact absurd htL.le hle
      · have hmap := p.billiardMap_small_sub_two_pi_of_le (φ := φ) (θ := θ) hθc
          (by linarith [p.hζ_pos, h2]) (by linarith [p.hζ_lt, Real.pi_pos, h2])
          (p.exitTimeSmall_le_exitTimeLarge_of_sub_two_pi_mem_Icc (φ := φ) (θ := θ) hθc
            ⟨by linarith [p.hζ_pos, h2], by linarith [p.hζ_lt, Real.pi_pos, h2]⟩)
        rw [hmap, show φ + 2 * θ - 2 * Real.pi = p.ζ by linarith] at hx'
        simp [p.mem_smallComponentInt_small, p.mem_largeComponentInt_small] at hx'
      · rw [(p.billiardMap_small_shear_wrap hθc ⟨by linarith [h2], by linarith [hx.1.2, hx.2.2]⟩).1,
          LemonParams.billiardMapInv_def, LemonPhase.symI_small,
          (p.billiardMap_small_shear ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩
            ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩).1]
        simp [LemonPhase.symI_small]; ring
  · have hθc : θ ∈ Set.Icc 0 Real.pi := ⟨hx.2.1.le, hx.2.2.le⟩
    have hx_in : LemonPhase.large Φ θ ∈ p.smallComponentInt ∪ p.largeComponentInt :=
      Or.inr ((p.mem_largeComponentInt_large Φ θ).mpr hx)
    rcases lt_trichotomy (Φ + 2 * θ) p.ς with h1 | h1 | h1
    · rw [(p.billiardMap_large_shear hθc ⟨by linarith [hx.1.1, hx.2.1], h1⟩).1,
        LemonParams.billiardMapInv_def, LemonPhase.symI_large,
        (p.billiardMap_large_shear_wrap ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩
          ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩).1]
      simp [LemonPhase.symI_large]; ring
    · exfalso; apply p.not_mem_int_of_exitTime_eq hx_in _ hx'
      have ht0 : 0 ≤ 2 * p.R * Real.sin θ :=
        mul_nonneg (mul_pos two_pos p.R_pos).le (Real.sin_nonneg_of_mem_Icc hθc)
      have hqr : planarNormSq ((p.gammaLarge Φ).1 - 0, (p.gammaLarge Φ).2 - 0) < p.r ^ 2 := by
        simpa using p.planarNormSq_gammaLarge_lt_r_sq hx.1
      rw [LemonParams.pos_large, LemonParams.vel_large, p.exitTimeLarge_gammaLarge Φ hθc,
        LemonParams.exitTimeSmall_def]
      exact billiardExitTimeCircle_eq_of_normSq_eq (planarNormSq_billiardVel Φ θ) hqr ht0
        (by rw [p.gammaLarge_flight_sub_zero, h1]; exact p.planarNormSq_gammaLarge_eq_r_sq_of_ς)
    · rcases lt_trichotomy (Φ + 2 * θ) (2 * Real.pi - p.ς) with h2 | h2 | h2
      · obtain ⟨_, _, hmap, _, hγ, hτpos, _⟩ := p.billiardMap_large_eq_small hx.1 hx.2 ⟨h1, h2⟩
        set q := p.gammaLarge Φ; set v := billiardVel Φ θ
        set τ := p.exitTimeSmall q v; set q' := (q.1 + τ * v.1, q.2 + τ * v.2)
        set φ₂ := billiardCircleAngleSmall q'; set θ₂ := φ₂ - (Φ + θ)
        have hv1 : billiardVel φ₂ (Real.pi - θ₂) = -v := by
          dsimp only [v, θ₂]; rw [billiardVel_apply, billiardVel_apply]
          ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;>
            [rw [show φ₂ + (Real.pi - (φ₂ - (Φ + θ))) = (Φ + θ) + Real.pi by ring, Real.cos_add_pi];
             rw [show φ₂ + (Real.pi - (φ₂ - (Φ + θ))) = (Φ + θ) + Real.pi by ring, Real.sin_add_pi]]
        have hq'0 : q'.1 + τ * (-v).1 = q.1 ∧ q'.2 + τ * (-v).2 = q.2 := by
          dsimp only [q']; simp only [Prod.fst_neg, Prod.snd_neg]; constructor <;> ring
        have hqR : planarNormSq (q'.1 - 0, q'.2 - p.centerDist) < p.R ^ 2 := by
          have hlt := (p.exitTimeSmall_lt_exitTimeLarge_large_iff hx.1 hθc).mpr ⟨h1, h2⟩
          rw [p.exitTimeLarge_gammaLarge Φ hθc] at hlt
          have hdiff := circle_ray_normSq_diff (c := (0, p.centerDist)) (q := q) (v := v)
            (rad := p.R) (t := τ) (planarNormSq_billiardVel Φ θ)
          simp only [sub_zero] at hdiff
          rw [p.planarDot_gammaLarge_vel, p.planarNormSq_gammaLarge_sub_centerLarge] at hdiff
          have : τ * (τ - 2 * p.R * Real.sin θ) < 0 := mul_neg_of_pos_of_neg hτpos (sub_neg.mpr hlt)
          simp only [q', sub_zero] at hdiff ⊢; linarith
        have htL : p.exitTimeLarge q' (-v) = τ := by
          rw [LemonParams.exitTimeLarge_def]
          exact billiardExitTimeCircle_eq_of_normSq_eq (planarNormSq_neg_billiardVel Φ θ)
            hqR hτpos.le (by
              simp only [sub_zero, hq'0.1, hq'0.2]
              exact p.planarNormSq_gammaLarge_sub_centerLarge Φ)
        have htS : τ < p.exitTimeSmall q' (-v) := by
          rw [LemonParams.exitTimeSmall_def]
          apply lt_billiardExitTimeCircle_of_normSq_lt (planarNormSq_neg_billiardVel Φ θ)
          rw [hq'0.1, hq'0.2]; simpa using p.planarNormSq_gammaLarge_lt_r_sq hx.1
        rw [hmap, LemonParams.billiardMapInv_def, LemonPhase.symI_small,
          LemonParams.billiardMap_def]; dsimp only
        rw [LemonParams.pos_small, LemonParams.vel_small, hγ, hv1, htL]
        split_ifs with hle
        · exact absurd htS (not_lt.mpr hle)
        · rw [hq'0.1, hq'0.2,
              p.billiardCircleAngleLarge_gammaLarge (by linarith [p.ς_lt_pi_div_two, hx.1.1])
                (by linarith [p.ς_lt_pi_div_two, hx.1.2]),
            billiardReflAngle_neg_vel_same Φ θ hθc, LemonPhase.symI_large, sub_sub_cancel]
      · exfalso; apply p.not_mem_int_of_exitTime_eq hx_in _ hx'
        have ht0 : 0 ≤ 2 * p.R * Real.sin θ :=
          mul_nonneg (mul_pos two_pos p.R_pos).le (Real.sin_nonneg_of_mem_Icc hθc)
        have hqr : planarNormSq ((p.gammaLarge Φ).1 - 0, (p.gammaLarge Φ).2 - 0) < p.r ^ 2 := by
          simpa using p.planarNormSq_gammaLarge_lt_r_sq hx.1
        rw [LemonParams.pos_large, LemonParams.vel_large, p.exitTimeLarge_gammaLarge Φ hθc,
          LemonParams.exitTimeSmall_def]
        exact billiardExitTimeCircle_eq_of_normSq_eq (planarNormSq_billiardVel Φ θ) hqr ht0
          (by rw [p.gammaLarge_flight_sub_zero, h2, ← p.gammaLarge_sub_two_pi (2 * Real.pi - p.ς),
                show (2 * Real.pi - p.ς) - 2 * Real.pi = -p.ς by ring]
              exact p.planarNormSq_gammaLarge_eq_r_sq_of_neg_ς)
      · rw [(p.billiardMap_large_shear_wrap hθc ⟨by linarith, by linarith [hx.1.2, hx.2.2]⟩).1,
          LemonParams.billiardMapInv_def, LemonPhase.symI_large,
          (p.billiardMap_large_shear ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩
            ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩).1]
        simp [LemonPhase.symI_large]; ring

/-- Right inverse identity $T(T^{-1}(y)) = y$ on nonsingular interior points. -/
theorem LemonParams.billiardMap_billiardMapInv (p : LemonParams) {y : LemonPhase}
    (hy : y ∈ p.smallComponentInt ∪ p.largeComponentInt)
    (hy' : p.billiardMapInv y ∈ p.smallComponentInt ∪ p.largeComponentInt) :
    p.billiardMap (p.billiardMapInv y) = y := by
  have hyI : y.symI ∈ p.smallComponentInt ∪ p.largeComponentInt := by
    simpa [p.symI_mem_smallComponentInt_iff, p.symI_mem_largeComponentInt_iff] using hy
  have hyI' : p.billiardMap y.symI ∈ p.smallComponentInt ∪ p.largeComponentInt := by
    rw [← LemonPhase.symI_symI (p.billiardMap y.symI), ← LemonParams.billiardMapInv_def]
    simpa [p.symI_mem_smallComponentInt_iff, p.symI_mem_largeComponentInt_iff] using hy'
  simpa [LemonParams.billiardMapInv_def] using
    congrArg LemonPhase.symI (p.billiardMapInv_billiardMap hyI hyI')

/-- Coordinate characterization of $M_r^{\mathrm{out}} = \mathrm{int}\,M_r \cap
T^{-1}(\mathrm{int}\,M_R)$. -/
theorem LemonParams.mem_small_inter_billiardMap_preimage_large_iff (p : LemonParams)
    (x : LemonPhase) :
    x ∈ p.smallComponentInt ∧ p.billiardMap x ∈ p.largeComponentInt ↔
      ∃ φ θ, x = .small φ θ ∧ φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) ∧ θ ∈ Set.Ioo 0 Real.pi ∧
        φ + 2 * θ ∈ Set.Ioo (2 * Real.pi - p.ζ) (2 * Real.pi + p.ζ) := by
  constructor
  · rintro ⟨hx, hL⟩
    rcases x with ⟨φ, θ⟩ | ⟨Φ, θ⟩
    · simp only [LemonParams.mem_smallComponentInt_small] at hx
      refine ⟨φ, θ, rfl, hx.1, hx.2, ?_⟩
      rw [← p.exitTimeLarge_lt_exitTimeSmall_small_iff hx.1 ⟨hx.2.1.le, hx.2.2.le⟩]
      by_contra hle; push Not at hle
      rw [p.billiardMap_def] at hL; dsimp only at hL
      rw [LemonParams.pos_small, LemonParams.vel_small, ite_eq_left_iff.mpr fun h => absurd hle h]
        at hL
      simp [p.mem_largeComponentInt_small] at hL
    · simp [p.mem_smallComponentInt_large] at hx
  · rintro ⟨φ, θ, rfl, hφ, hθ, hψ⟩
    obtain ⟨hΦ, hθ₁, hmap, _⟩ := p.billiardMap_small_eq_large hφ hθ hψ
    refine ⟨(p.mem_smallComponentInt_small φ θ).mpr ⟨hφ, hθ⟩, ?_⟩
    rw [hmap, p.mem_largeComponentInt_large]; exact ⟨hΦ, hθ₁⟩

private lemma LemonParams.mem_inter_image_iff_symI (p : LemonParams) {A B : Set LemonPhase}
    (hA_sub : A ⊆ p.smallComponentInt ∪ p.largeComponentInt)
    (hB_sub : B ⊆ p.smallComponentInt ∪ p.largeComponentInt)
    (hA_sym : ∀ z, z.symI ∈ A ↔ z ∈ A) (hB_sym : ∀ z, z.symI ∈ B ↔ z ∈ B) (x : LemonPhase) :
    x ∈ A ∧ x ∈ p.billiardMap '' B ↔ x.symI ∈ A ∧ p.billiardMap x.symI ∈ B := by
  constructor
  · rintro ⟨hx, y, hy, rfl⟩
    refine ⟨(hA_sym _).mpr hx, ?_⟩
    rw [← LemonPhase.symI_symI (p.billiardMap _), ← LemonParams.billiardMapInv_def,
      p.billiardMapInv_billiardMap (hB_sub hy) (hA_sub hx)]
    exact (hB_sym _).mpr hy
  · rintro ⟨hxI, hyI⟩
    set y := p.billiardMapInv x
    have hyB : y ∈ B := by
      rw [← hB_sym]; simpa [y, LemonParams.billiardMapInv_def] using hyI
    exact ⟨(hA_sym _).mp hxI, y, hyB,
      p.billiardMap_billiardMapInv (hA_sub ((hA_sym _).mp hxI)) (hB_sub hyB)⟩

/-- Coordinate characterization of $M_r^{\mathrm{in}} = \mathrm{int}\,M_r \cap
T(\mathrm{int}\,M_R)$. -/
theorem LemonParams.mem_small_inter_billiardMap_image_large_iff (p : LemonParams)
    (x : LemonPhase) :
    x ∈ p.smallComponentInt ∧ x ∈ p.billiardMap '' p.largeComponentInt ↔
      ∃ φ θ, x = .small φ θ ∧ φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) ∧ θ ∈ Set.Ioo 0 Real.pi ∧
        φ - 2 * θ ∈ Set.Ioo (-p.ζ) p.ζ := by
  rw [p.mem_inter_image_iff_symI Set.subset_union_left Set.subset_union_right
    p.symI_mem_smallComponentInt_iff p.symI_mem_largeComponentInt_iff,
    p.mem_small_inter_billiardMap_preimage_large_iff]
  constructor
  · rintro ⟨φ, θ, hxy, hφ, hθ, hψ⟩
    have hbx : x = .small φ (Real.pi - θ) := by
      simpa [LemonPhase.symI_small] using congrArg LemonPhase.symI hxy
    exact ⟨φ, Real.pi - θ, hbx, hφ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
      ⟨by linarith [hψ.1], by linarith [hψ.2]⟩⟩
  · rintro ⟨φ, θ, rfl, hφ, hθ, hψ⟩
    exact ⟨φ, Real.pi - θ, rfl, hφ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
      ⟨by linarith [hψ.1], by linarith [hψ.2]⟩⟩

/-- Coordinate characterization of $M_R^{\mathrm{out}} = \mathrm{int}\,M_R \cap
T^{-1}(\mathrm{int}\,M_r)$. -/
theorem LemonParams.mem_large_inter_billiardMap_preimage_small_iff (p : LemonParams)
    (x : LemonPhase) :
    x ∈ p.largeComponentInt ∧ p.billiardMap x ∈ p.smallComponentInt ↔
      ∃ Φ θ, x = .large Φ θ ∧ Φ ∈ Set.Ioo (-p.ς) p.ς ∧ θ ∈ Set.Ioo 0 Real.pi ∧
        Φ + 2 * θ ∈ Set.Ioo p.ς (2 * Real.pi - p.ς) := by
  constructor
  · rintro ⟨hx, hS⟩
    rcases x with ⟨φ, θ⟩ | ⟨Φ, θ⟩
    · simp [p.mem_largeComponentInt_small] at hx
    · simp only [LemonParams.mem_largeComponentInt_large] at hx
      refine ⟨Φ, θ, rfl, hx.1, hx.2, ?_⟩
      rw [← p.exitTimeSmall_lt_exitTimeLarge_large_iff hx.1 ⟨hx.2.1.le, hx.2.2.le⟩]
      by_contra hle; push Not at hle
      have hlt : p.exitTimeLarge (p.gammaLarge Φ) (billiardVel Φ θ) <
          p.exitTimeSmall (p.gammaLarge Φ) (billiardVel Φ θ) := by
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exact absurd (Or.inl hS) (p.not_mem_int_of_exitTime_eq
            (Or.inr ((p.mem_largeComponentInt_large Φ θ).mpr hx)) heq.symm)
      rw [p.billiardMap_def] at hS; dsimp only at hS
      rw [LemonParams.pos_large, LemonParams.vel_large,
        ite_eq_right_iff.mpr fun h => absurd hlt (not_lt.mpr h)] at hS
      simp [p.mem_smallComponentInt_large] at hS
  · rintro ⟨Φ, θ, rfl, hΦ, hθ, hψ⟩
    obtain ⟨hφ, hθ₂, hmap, _⟩ := p.billiardMap_large_eq_small hΦ hθ hψ
    refine ⟨(p.mem_largeComponentInt_large Φ θ).mpr ⟨hΦ, hθ⟩, ?_⟩
    rw [hmap, p.mem_smallComponentInt_small]; exact ⟨hφ, hθ₂⟩

/-- Coordinate characterization of $M_R^{\mathrm{in}} = \mathrm{int}\,M_R \cap
T(\mathrm{int}\,M_r)$. -/
theorem LemonParams.mem_large_inter_billiardMap_image_small_iff (p : LemonParams)
    (x : LemonPhase) :
    x ∈ p.largeComponentInt ∧ x ∈ p.billiardMap '' p.smallComponentInt ↔
      ∃ Φ θ, x = .large Φ θ ∧ Φ ∈ Set.Ioo (-p.ς) p.ς ∧ θ ∈ Set.Ioo 0 Real.pi ∧
        Φ + 2 * (Real.pi - θ) ∈ Set.Ioo p.ς (2 * Real.pi - p.ς) := by
  rw [p.mem_inter_image_iff_symI Set.subset_union_right Set.subset_union_left
    p.symI_mem_largeComponentInt_iff p.symI_mem_smallComponentInt_iff,
    p.mem_large_inter_billiardMap_preimage_small_iff]
  constructor
  · rintro ⟨Φ, θ, hxy, hΦ, hθ, hψ⟩
    have hbx : x = .large Φ (Real.pi - θ) := by
      simpa [LemonPhase.symI_large] using congrArg LemonPhase.symI hxy
    exact ⟨Φ, Real.pi - θ, hbx, hΦ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
      by simpa [sub_sub_cancel] using hψ⟩
  · rintro ⟨Φ, θ, rfl, hΦ, hθ, hψ⟩
    exact ⟨Φ, Real.pi - θ, rfl, hΦ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, hψ⟩

end TransitionMaps

end Dynamics
