module

public import PaperLib.Analysis.QuantitativeRectifiability.LipschitzGraph

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Radial Patching and Euclidean Grid Coverings for Big-Pieces Stability

This module supplies the pure Euclidean geometry primitives used in the proof of the
David–Semmes quantitative Big-Pieces stability theorem (`MeasureTheory.davidSemmes_bigPieces_ur`):

1. **Radial ball projection**: `MeasureTheory.radialProj`, mapping $\mathbb{R}^n$ onto
   $\overline{B}(0, R)$ with Lipschitz constant $1$.
2. **Single-ball and multi-ball radial Lipschitz patching**: `MeasureTheory.ballPatch` and
   `MeasureTheory.multiBallPatch`, which modify a globally $M$-Lipschitz map
   $g : \mathbb{R}^n \to \mathbb{R}^{n+1}$ inside finitely many pairwise disjoint balls
   $B(u_j, \rho_j)$ so that the outer annulus $\frac{1}{2}\rho_j \le \lVert x - u_j \rVert \le
   \rho_j$ surjectively preserves $g(\overline{B}(u_j, \rho_j))$ while the inner ball
   $\lVert x - u_j \rVert \le \frac{1}{4}\rho_j$ attaches a new $M_\Omega$-Lipschitz chart
   $h_j(\overline{B}(0, s_j))$ with explicit global Lipschitz control.
3. **Euclidean grid coverings and diameter / ball extraction**: finite dyadic-style grid
   partitions of closed balls in $\mathbb{R}^{n+1}$ yielding quantitative lower bounds on
   $\mathrm{ediam}(\Omega)$ and pigeonhole ball concentration without Zorn's lemma.
-/

@[expose] public section

open Set Metric MeasureTheory Measure
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Radial projection onto closed balls -/

section RadialProjection

/-- Radial projection onto the closed ball $\overline{B}(0, R) \subseteq \mathbb{R}^n$. -/
noncomputable def radialProj {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

theorem radialProj_of_norm_le {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ R) :
    radialProj R x = x := by
  simp [radialProj, hx]

theorem radialProj_of_norm_gt {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : R < ‖x‖) :
    radialProj R x = (R / ‖x‖) • x := by
  simp [radialProj, not_le.mpr hx]

theorem radialProj_mem_closedBall {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin n)) :
    radialProj R x ∈ Metric.closedBall 0 R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hx : ‖x‖ ≤ R
  · rwa [radialProj_of_norm_le hx]
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
    rw [radialProj_of_norm_gt (lt_of_not_ge hx), norm_smul, Real.norm_of_nonneg
      (div_nonneg hR hx_pos.le), div_mul_cancel₀ R hx_pos.ne']

@[simp]
theorem radialProj_zero {n : ℕ} (R : ℝ) : radialProj R (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  unfold radialProj
  split_ifs <;> simp

theorem radialProj_image_closedBall {n : ℕ} {s R : ℝ} (hs : 0 ≤ s) (hsR : s ≤ R) :
    radialProj (n := n) s '' Metric.closedBall 0 R = Metric.closedBall 0 s := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, -, rfl⟩
    exact radialProj_mem_closedBall hs x
  · intro x hx
    refine ⟨x, Metric.closedBall_subset_closedBall hsR hx, ?_⟩
    exact radialProj_of_norm_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

private lemma radialProj_dist_sq_le_of_le_gt {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ R) (hy : R < ‖y‖) :
    ‖x - (R / ‖y‖) • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR hy
  have hc : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg
    (div_nonneg hR hy_pos.le), div_mul_cancel₀ R hy_pos.ne', inner_smul_right]
  have hdiv : ⟪x, y⟫ / ‖y‖ ≤ ‖x‖ := (div_le_iff₀ hy_pos).mpr hc
  have h1 : 2 * (R / ‖y‖ * ⟪x, y⟫) = 2 * R * (⟪x, y⟫ / ‖y‖) := by ring
  have h2 : 2 * ⟪x, y⟫ = 2 * ‖y‖ * (⟪x, y⟫ / ‖y‖) := by
    field_simp [hy_pos.ne']
  have hdiff : ‖y‖ ^ 2 - R ^ 2 - 2 * (‖y‖ - R) * (⟪x, y⟫ / ‖y‖) =
      (‖y‖ - R) * (‖y‖ + R - 2 * (⟪x, y⟫ / ‖y‖)) := by ring
  have hpos : 0 ≤ (‖y‖ - R) * (‖y‖ + R - 2 * (⟪x, y⟫ / ‖y‖)) :=
    mul_nonneg (sub_nonneg.mpr hy.le) (by linarith)
  linarith

/-- Radial projection onto $\overline{B}(0, R) \subseteq \mathbb{R}^n$ is $1$-Lipschitz. -/
theorem lipschitzWith_radialProj {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (radialProj (n := n) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · rw [radialProj_of_norm_le hx, radialProj_of_norm_le hy]
  · rw [radialProj_of_norm_le hx, radialProj_of_norm_gt (lt_of_not_ge hy)]
    exact radialProj_dist_sq_le_of_le_gt hR hx (lt_of_not_ge hy)
  · rw [radialProj_of_norm_gt (lt_of_not_ge hx), radialProj_of_norm_le hy,
      norm_sub_rev, norm_sub_rev x y]
    exact radialProj_dist_sq_le_of_le_gt hR hy (lt_of_not_ge hx)
  · have hx' : R < ‖x‖ := lt_of_not_ge hx
    have hy' : R < ‖y‖ := lt_of_not_ge hy
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR hx'
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR hy'
    rw [radialProj_of_norm_gt hx', radialProj_of_norm_gt hy', norm_sub_sq_real, norm_sub_sq_real,
      norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le),
      Real.norm_of_nonneg (div_nonneg hR hy_pos.le), div_mul_cancel₀ R hx_pos.ne',
      div_mul_cancel₀ R hy_pos.ne', inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hc : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hq_nn : 0 ≤ 1 - ⟪x, y⟫ / (‖x‖ * ‖y‖) := by
      rw [sub_nonneg, div_le_one (mul_pos hx_pos hy_pos)]
      exact hc
    have hRsq : R ^ 2 ≤ ‖x‖ * ‖y‖ := by nlinarith
    have hmul : 2 * R ^ 2 * (1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) ≤
        2 * (‖x‖ * ‖y‖) * (1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) :=
      mul_le_mul_of_nonneg_right (by linarith) hq_nn
    have hLHS : R ^ 2 - 2 * (R / ‖x‖ * (R / ‖y‖ * ⟪x, y⟫)) + R ^ 2 =
        2 * R ^ 2 * (1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) := by
      field_simp [hx_pos.ne', hy_pos.ne']
      ring
    have hRHS : ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 =
        (‖x‖ - ‖y‖) ^ 2 + 2 * (‖x‖ * ‖y‖) * (1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) := by
      field_simp [hx_pos.ne', hy_pos.ne']
      ring
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

end RadialProjection

/-! ### Section 2: Single-ball and multi-ball radial Lipschitz patching -/

section RadialPatching

/-- Elementary Lipschitz bound for normalization $x \mapsto \lVert x \rVert^{-1} x$ outside a ball
of radius $a > 0$. -/
theorem norm_inv_norm_smul_sub_le {n : ℕ} {a : ℝ} (ha : 0 < a)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : a ≤ ‖x‖) (hy : a ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ (2 / a) * ‖x - y‖ := by
  have hx_pos : 0 < ‖x‖ := ha.trans_le hx
  have hy_pos : 0 < ‖y‖ := ha.trans_le hy
  have hsplit : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have h1 : ‖‖x‖⁻¹ • (x - y)‖ = ‖x‖⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
  have h2 : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ ≤ ‖x‖⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hsub : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
      field_simp [hx_pos.ne', hy_pos.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hx_pos hy_pos), div_mul_eq_mul_div,
      mul_div_mul_right _ _ hy_pos.ne', div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using abs_norm_sub_norm_le x y)
      (inv_nonneg.mpr hx_pos.le)
  have hinv : ‖x‖⁻¹ ≤ a⁻¹ := inv_anti₀ ha hx
  calc ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖
      ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ ≤ ‖x‖⁻¹ * ‖x - y‖ + ‖x‖⁻¹ * ‖x - y‖ := by linarith
    _ = 2 * ‖x‖⁻¹ * ‖x - y‖ := by ring
    _ ≤ 2 * a⁻¹ * ‖x - y‖ := by gcongr
    _ = (2 / a) * ‖x - y‖ := by rw [div_eq_mul_inv]

/-- Single-ball radial Lipschitz patch modifying `g` inside `B(u₀, ρ)`:
* on `‖x - u₀‖ ≤ ρ / 4`, it places a rescaled copy of `h` on `closedBall 0 s`;
* on `ρ / 4 ≤ ‖x - u₀‖ ≤ ρ / 2`, it linearly interpolates radially to `g u₀`;
* on `ρ / 2 ≤ ‖x - u₀‖ ≤ ρ`, it maps the annulus surjectively onto `g (closedBall u₀ ρ)`;
* outside `B(u₀, ρ)`, it agrees with `g`. -/
noncomputable def ballPatch {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (u₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  let v := x - u₀
  let t := ‖v‖
  if t ≤ ρ / 4 then
    h ((4 * s / ρ) • v)
  else if t ≤ ρ / 2 then
    g u₀ + (2 - 4 * t / ρ) • (h ((s / t) • v) - g u₀)
  else if t ≤ ρ then
    g (u₀ + (2 - ρ / t) • v)
  else
    g x

theorem ballPatch_of_le_quarter {n : ℕ}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {u₀ x : EuclideanSpace ℝ (Fin n)} {ρ s : ℝ} (hx : ‖x - u₀‖ ≤ ρ / 4) :
    ballPatch g u₀ ρ h s x = h ((4 * s / ρ) • (x - u₀)) := by
  simp [ballPatch, hx]

theorem ballPatch_of_quarter_le_half {n : ℕ}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {u₀ x : EuclideanSpace ℝ (Fin n)} {ρ s : ℝ} (hρ : 0 < ρ)
    (hx1 : ρ / 4 ≤ ‖x - u₀‖) (hx2 : ‖x - u₀‖ ≤ ρ / 2) :
    ballPatch g u₀ ρ h s x =
      g u₀ + (2 - 4 * ‖x - u₀‖ / ρ) • (h ((s / ‖x - u₀‖) • (x - u₀)) - g u₀) := by
  by_cases hlt : ‖x - u₀‖ ≤ ρ / 4
  · have heq : ‖x - u₀‖ = ρ / 4 := le_antisymm hlt hx1
    rw [ballPatch_of_le_quarter hlt, heq]
    have h1 : 2 - 4 * (ρ / 4) / ρ = 1 := by field_simp [hρ.ne']; ring
    have h2 : s / (ρ / 4) = 4 * s / ρ := by field_simp [hρ.ne']
    rw [h1, one_smul, h2, add_sub_cancel]
  · simp [ballPatch, hlt, hx2]

theorem ballPatch_of_half_le_one {n : ℕ}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {u₀ x : EuclideanSpace ℝ (Fin n)} {ρ s : ℝ} (hρ : 0 < ρ)
    (hx1 : ρ / 2 ≤ ‖x - u₀‖) (hx2 : ‖x - u₀‖ ≤ ρ) :
    ballPatch g u₀ ρ h s x = g (u₀ + (2 - ρ / ‖x - u₀‖) • (x - u₀)) := by
  by_cases hle2 : ‖x - u₀‖ ≤ ρ / 2
  · have heq : ‖x - u₀‖ = ρ / 2 := le_antisymm hle2 hx1
    have hq : ρ / 4 ≤ ‖x - u₀‖ := by linarith
    rw [ballPatch_of_quarter_le_half hρ hq hle2, heq]
    have h1 : 2 - 4 * (ρ / 2) / ρ = 0 := by field_simp [hρ.ne']; ring
    have h2 : 2 - ρ / (ρ / 2) = 0 := by field_simp [hρ.ne']; ring
    simp [h1, h2]
  · have hq : ¬ ‖x - u₀‖ ≤ ρ / 4 := by linarith
    simp [ballPatch, hq, hle2, hx2]

theorem ballPatch_of_ge {n : ℕ}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {u₀ x : EuclideanSpace ℝ (Fin n)} {ρ s : ℝ} (hρ : 0 < ρ) (hx : ρ ≤ ‖x - u₀‖) :
    ballPatch g u₀ ρ h s x = g x := by
  by_cases hle : ‖x - u₀‖ ≤ ρ
  · have heq : ‖x - u₀‖ = ρ := le_antisymm hle hx
    rw [ballPatch_of_half_le_one hρ (by linarith) hle, heq, div_self hρ.ne']
    norm_num
  · have hq : ¬ ‖x - u₀‖ ≤ ρ / 4 := by linarith
    have hh : ¬ ‖x - u₀‖ ≤ ρ / 2 := by linarith
    simp [ballPatch, hq, hh, hle]

theorem ballPatch_surj_inner {n : ℕ}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {u₀ : EuclideanSpace ℝ (Fin n)} {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    h '' Metric.closedBall 0 s ⊆ ballPatch g u₀ ρ h s '' Metric.closedBall u₀ ρ := by
  rintro _ ⟨w, hw, rfl⟩
  have hw_le : ‖w‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  let x : EuclideanSpace ℝ (Fin n) := u₀ + (ρ / (4 * s)) • w
  have hx_norm : ‖x - u₀‖ ≤ ρ / 4 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (ρ / (4 * s)) * ‖w‖ ≤ (ρ / (4 * s)) * s := by gcongr
      _ = ρ / 4 := by field_simp [hs.ne']
  refine ⟨x, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith), ?_⟩
  rw [ballPatch_of_le_quarter hx_norm]
  congr 1
  rw [add_sub_cancel_left, smul_smul]
  have hcoef : 4 * s / ρ * (ρ / (4 * s)) = 1 := by field_simp [hρ.ne', hs.ne']
  rw [hcoef, one_smul]

theorem ballPatch_surj_outer {n : ℕ} (hn : 1 ≤ n)
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {u₀ : EuclideanSpace ℝ (Fin n)} {ρ s : ℝ} (hρ : 0 < ρ) :
    g '' Metric.closedBall u₀ ρ ⊆ ballPatch g u₀ ρ h s '' Metric.closedBall u₀ ρ := by
  rintro _ ⟨v, hv, rfl⟩
  have hv_le : ‖v - u₀‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
  rcases eq_or_ne v u₀ with rfl | h0
  · let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    let x : EuclideanSpace ℝ (Fin n) := v + (ρ / 2) • e
    have hx_norm : ‖x - v‖ = ρ / 2 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]
    refine ⟨x, Metric.mem_closedBall.mpr (by rw [dist_eq_norm, hx_norm]; linarith), ?_⟩
    rw [ballPatch_of_half_le_one hρ (by linarith) (by linarith), hx_norm]
    have hcoef : 2 - ρ / (ρ / 2) = 0 := by field_simp [hρ.ne']; ring
    simp [hcoef]
  · have ht_pos : 0 < ‖v - u₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
    let r' : ℝ := (‖v - u₀‖ + ρ) / 2
    have hr'_lo : ρ / 2 ≤ r' := by dsimp [r']; linarith
    have hr'_hi : r' ≤ ρ := by dsimp [r']; linarith
    have hr'_pos : 0 < r' := by linarith
    let x : EuclideanSpace ℝ (Fin n) := u₀ + (r' / ‖v - u₀‖) • (v - u₀)
    have hx_norm : ‖x - u₀‖ = r' := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ ht_pos.ne']
    refine ⟨x, Metric.mem_closedBall.mpr (by rw [dist_eq_norm, hx_norm]; exact hr'_hi), ?_⟩
    rw [ballPatch_of_half_le_one hρ (by linarith) (by linarith), hx_norm]
    congr 1
    rw [add_sub_cancel_left, smul_smul]
    have hcoef : (2 - ρ / r') * (r' / ‖v - u₀‖) = 1 := by
      dsimp [r']
      field_simp [hr'_pos.ne', ht_pos.ne']
      ring
    rw [hcoef, one_smul, add_sub_cancel]

private lemma ballPatch_dist_le_inner {n : ℕ}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {M_Ω M : ℝ≥0} {u₀ : EuclideanSpace ℝ (Fin n)} {ρ r s : ℝ}
    (hρ_eq : ρ = r / (M : ℝ)) (hM : 0 < (M : ℝ)) (hr : 0 < r) (hs_pos : 0 < s) (hs_le : s ≤ r)
    (hh : LipschitzOnWith M_Ω h (Metric.closedBall 0 s))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x - u₀‖ ≤ ρ / 4) (hy : ‖y - u₀‖ ≤ ρ / 4) :
    dist (ballPatch g u₀ ρ h s x) (ballPatch g u₀ ρ h s y) ≤
      (4 * (M_Ω : ℝ) * (M : ℝ)) * dist x y := by
  have hρ : 0 < ρ := by rw [hρ_eq]; positivity
  rw [ballPatch_of_le_quarter hx, ballPatch_of_le_quarter hy]
  have hmem (z : EuclideanSpace ℝ (Fin n)) (hz : ‖z - u₀‖ ≤ ρ / 4) :
      (4 * s / ρ) • (z - u₀) ∈ Metric.closedBall 0 s := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (4 * s / ρ) * ‖z - u₀‖ ≤ (4 * s / ρ) * (ρ / 4) := by gcongr
      _ = s := by field_simp [hρ.ne']
  have hd := hh.dist_le_mul _ (hmem x hx) _ (hmem y hy)
  have hscale : dist ((4 * s / ρ) • (x - u₀)) ((4 * s / ρ) • (y - u₀)) =
      (4 * s / ρ) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      sub_sub_sub_cancel_right]
  rw [hscale] at hd
  have hcoef : 4 * s / ρ ≤ 4 * (M : ℝ) := by
    rw [hρ_eq, div_div_eq_mul_div, div_le_iff₀ hr]
    nlinarith
  calc dist (h ((4 * s / ρ) • (x - u₀))) (h ((4 * s / ρ) • (y - u₀)))
      ≤ (M_Ω : ℝ) * ((4 * s / ρ) * dist x y) := hd
    _ ≤ (M_Ω : ℝ) * ((4 * (M : ℝ)) * dist x y) := by gcongr
    _ = (4 * (M_Ω : ℝ) * (M : ℝ)) * dist x y := by ring

private lemma ballPatch_dist_le_mid {n : ℕ}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {M_Ω M : ℝ≥0} {u₀ : EuclideanSpace ℝ (Fin n)} {ρ r s B : ℝ}
    (hρ_eq : ρ = r / (M : ℝ)) (hM : 0 < (M : ℝ)) (hr : 0 < r) (hs_pos : 0 < s) (hs_le : s ≤ r)
    (_hB : 0 ≤ B)
    (hh : LipschitzOnWith M_Ω h (Metric.closedBall 0 s))
    (hdist : ∀ w ∈ Metric.closedBall 0 s, dist (h w) (g u₀) ≤ B * r)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx1 : ρ / 4 ≤ ‖x - u₀‖) (hx2 : ‖x - u₀‖ ≤ ρ / 2)
    (hy1 : ρ / 4 ≤ ‖y - u₀‖) (hy2 : ‖y - u₀‖ ≤ ρ / 2) :
    dist (ballPatch g u₀ ρ h s x) (ballPatch g u₀ ρ h s y) ≤
      ((4 * B + 8 * (M_Ω : ℝ)) * (M : ℝ)) * dist x y := by
  have hρ : 0 < ρ := by rw [hρ_eq]; positivity
  have hx_pos : 0 < ‖x - u₀‖ := by linarith
  have hy_pos : 0 < ‖y - u₀‖ := by linarith
  rw [ballPatch_of_quarter_le_half hρ hx1 hx2, ballPatch_of_quarter_le_half hρ hy1 hy2,
    dist_eq_norm, add_sub_add_left_eq_sub]
  set lx : ℝ := 2 - 4 * ‖x - u₀‖ / ρ
  set ly : ℝ := 2 - 4 * ‖y - u₀‖ / ρ
  set px : EuclideanSpace ℝ (Fin n) := (s / ‖x - u₀‖) • (x - u₀)
  set py : EuclideanSpace ℝ (Fin n) := (s / ‖y - u₀‖) • (y - u₀)
  have hpx_mem : px ∈ Metric.closedBall 0 s := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ s hx_pos.ne']
  have hpy_mem : py ∈ Metric.closedBall 0 s := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ s hy_pos.ne']
  have hly_nn : 0 ≤ ly := by
    dsimp [ly]; rw [sub_nonneg, div_le_iff₀ hρ]; linarith
  have hly_le : ly ≤ 1 := by
    dsimp [ly]
    have h1 : 1 ≤ 4 * ‖y - u₀‖ / ρ := by rw [le_div_iff₀ hρ]; linarith
    linarith
  have hl_diff : |lx - ly| ≤ (4 * (M : ℝ) / r) * dist x y := by
    have heq : lx - ly = -(4 / ρ) * (‖x - u₀‖ - ‖y - u₀‖) := by dsimp [lx, ly]; ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity)]
    have hn_le : |‖x - u₀‖ - ‖y - u₀‖| ≤ dist x y := by
      simpa [dist_eq_norm, sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - u₀) (y - u₀)
    have h4 : 4 / ρ = 4 * (M : ℝ) / r := by rw [hρ_eq]; field_simp [hM.ne', hr.ne']
    rw [h4]
    exact mul_le_mul_of_nonneg_left hn_le (by positivity)
  have hp_diff : dist px py ≤ (8 * (M : ℝ)) * dist x y := by
    rw [dist_eq_norm]
    have hpeq : px - py = s • (‖x - u₀‖⁻¹ • (x - u₀) - ‖y - u₀‖⁻¹ • (y - u₀)) := by
      simp only [px, py, div_eq_mul_inv, mul_smul, smul_sub]
    rw [hpeq, norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hinv := norm_inv_norm_smul_sub_le (a := ρ / 4) (by positivity) hx1 hy1
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm] at hinv
    have hcoef : s * (2 / (ρ / 4)) ≤ 8 * (M : ℝ) := by
      rw [hρ_eq]
      have heq2 : s * (2 / (r / (M : ℝ) / 4)) = (8 * (M : ℝ)) * (s / r) := by
        field_simp [hM.ne', hr.ne']; ring
      rw [heq2]
      calc (8 * (M : ℝ)) * (s / r) ≤ (8 * (M : ℝ)) * 1 := by
            gcongr; exact (div_le_one hr).mpr hs_le
        _ = 8 * (M : ℝ) := mul_one _
    calc s * ‖‖x - u₀‖⁻¹ • (x - u₀) - ‖y - u₀‖⁻¹ • (y - u₀)‖
        ≤ s * ((2 / (ρ / 4)) * dist x y) := mul_le_mul_of_nonneg_left hinv hs_pos.le
      _ = s * (2 / (ρ / 4)) * dist x y := by ring
      _ ≤ (8 * (M : ℝ)) * dist x y := by gcongr
  have hsplit : lx • (h px - g u₀) - ly • (h py - g u₀) =
      (lx - ly) • (h px - g u₀) + ly • (h px - h py) := by
    module
  rw [hsplit]
  have hterm1 : ‖(lx - ly) • (h px - g u₀)‖ ≤ 4 * B * (M : ℝ) * dist x y := by
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    calc |lx - ly| * dist (h px) (g u₀)
        ≤ ((4 * (M : ℝ) / r) * dist x y) * (B * r) :=
          mul_le_mul hl_diff (hdist px hpx_mem) dist_nonneg (by positivity)
      _ = 4 * B * (M : ℝ) * dist x y := by field_simp [hr.ne']
  have hterm2 : ‖ly • (h px - h py)‖ ≤ 8 * (M_Ω : ℝ) * (M : ℝ) * dist x y := by
    rw [norm_smul, Real.norm_of_nonneg hly_nn, ← dist_eq_norm]
    have hd := hh.dist_le_mul px hpx_mem py hpy_mem
    calc ly * dist (h px) (h py) ≤ 1 * ((M_Ω : ℝ) * dist px py) :=
          mul_le_mul hly_le hd dist_nonneg zero_le_one
      _ ≤ (M_Ω : ℝ) * ((8 * (M : ℝ)) * dist x y) := by rw [one_mul]; gcongr
      _ = 8 * (M_Ω : ℝ) * (M : ℝ) * dist x y := by ring
  calc ‖(lx - ly) • (h px - g u₀) + ly • (h px - h py)‖
      ≤ ‖(lx - ly) • (h px - g u₀)‖ + ‖ly • (h px - h py)‖ := norm_add_le _ _
    _ ≤ 4 * B * (M : ℝ) * dist x y + 8 * (M_Ω : ℝ) * (M : ℝ) * dist x y := add_le_add hterm1 hterm2
    _ = ((4 * B + 8 * (M_Ω : ℝ)) * (M : ℝ)) * dist x y := by ring

private lemma ballPatch_dist_le_outer {n : ℕ}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {M : ℝ≥0} {u₀ : EuclideanSpace ℝ (Fin n)} {ρ s : ℝ} (hρ : 0 < ρ)
    (hg : LipschitzWith M g) {x y : EuclideanSpace ℝ (Fin n)}
    (hx1 : ρ / 2 ≤ ‖x - u₀‖) (hx2 : ‖x - u₀‖ ≤ ρ)
    (hy1 : ρ / 2 ≤ ‖y - u₀‖) (hy2 : ‖y - u₀‖ ≤ ρ) :
    dist (ballPatch g u₀ ρ h s x) (ballPatch g u₀ ρ h s y) ≤ (6 * (M : ℝ)) * dist x y := by
  rw [ballPatch_of_half_le_one hρ hx1 hx2, ballPatch_of_half_le_one hρ hy1 hy2]
  have h1 := hg.dist_le_mul (u₀ + (2 - ρ / ‖x - u₀‖) • (x - u₀))
    (u₀ + (2 - ρ / ‖y - u₀‖) • (y - u₀))
  have hpsi : dist (u₀ + (2 - ρ / ‖x - u₀‖) • (x - u₀))
      (u₀ + (2 - ρ / ‖y - u₀‖) • (y - u₀)) ≤ 6 * dist x y := by
    rw [dist_add_left, dist_eq_norm]
    have heq : (2 - ρ / ‖x - u₀‖) • (x - u₀) - (2 - ρ / ‖y - u₀‖) • (y - u₀) =
        (2 : ℝ) • (x - y) - ρ • (‖x - u₀‖⁻¹ • (x - u₀) - ‖y - u₀‖⁻¹ • (y - u₀)) := by
      simp only [sub_smul, div_eq_mul_inv, mul_smul, smul_sub]; abel
    rw [heq]
    have hinv := norm_inv_norm_smul_sub_le (a := ρ / 2) (by positivity) hx1 hy1
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm] at hinv
    have hnorm2 : ‖(2 : ℝ) • (x - y)‖ = 2 * dist x y := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm]
    have hnormρ : ‖ρ • (‖x - u₀‖⁻¹ • (x - u₀) - ‖y - u₀‖⁻¹ • (y - u₀))‖ ≤ 4 * dist x y := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      calc ρ * ‖‖x - u₀‖⁻¹ • (x - u₀) - ‖y - u₀‖⁻¹ • (y - u₀)‖
          ≤ ρ * ((2 / (ρ / 2)) * dist x y) := mul_le_mul_of_nonneg_left hinv hρ.le
        _ = 4 * dist x y := by field_simp [hρ.ne']; ring
    calc ‖(2 : ℝ) • (x - y) - ρ • (‖x - u₀‖⁻¹ • (x - u₀) - ‖y - u₀‖⁻¹ • (y - u₀))‖
        ≤ ‖(2 : ℝ) • (x - y)‖ + ‖ρ • (‖x - u₀‖⁻¹ • (x - u₀) - ‖y - u₀‖⁻¹ • (y - u₀))‖ :=
          norm_sub_le _ _
      _ ≤ 2 * dist x y + 4 * dist x y := by linarith
      _ = 6 * dist x y := by ring
  let qx := u₀ + (2 - ρ / ‖x - u₀‖) • (x - u₀)
  let qy := u₀ + (2 - ρ / ‖y - u₀‖) • (y - u₀)
  calc dist (g qx) (g qy)
      ≤ (M : ℝ) * dist qx qy := h1
    _ ≤ (M : ℝ) * (6 * dist x y) := mul_le_mul_of_nonneg_left hpsi M.coe_nonneg
    _ = (6 * (M : ℝ)) * dist x y := by ring

private lemma continuous_ballPatch {n : ℕ}
    {g h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {M_Ω M : ℝ≥0} {u₀ : EuclideanSpace ℝ (Fin n)} {ρ r s B : ℝ}
    (hρ_eq : ρ = r / (M : ℝ)) (hM : 0 < (M : ℝ)) (hr : 0 < r) (hs_pos : 0 < s) (hs_le : s ≤ r)
    (hB : 0 ≤ B) (hg : LipschitzWith M g)
    (hh : LipschitzOnWith M_Ω h (Metric.closedBall 0 s))
    (hdist : ∀ w ∈ Metric.closedBall 0 s, dist (h w) (g u₀) ≤ B * r) :
    Continuous (ballPatch g u₀ ρ h s) := by
  have hρ : 0 < ρ := by rw [hρ_eq]; positivity
  set L : ℝ≥0 := Real.toNNReal ((4 * B + 8 * (M_Ω : ℝ) + 6) * (M : ℝ))
  have hL_ge : (4 * B + 8 * (M_Ω : ℝ) + 6) * (M : ℝ) ≤ (L : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
  let A1 : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x - u₀‖ ≤ ρ / 4}
  let A2 : Set (EuclideanSpace ℝ (Fin n)) := {x | ρ / 4 ≤ ‖x - u₀‖ ∧ ‖x - u₀‖ ≤ ρ / 2}
  let A3 : Set (EuclideanSpace ℝ (Fin n)) := {x | ρ / 2 ≤ ‖x - u₀‖ ∧ ‖x - u₀‖ ≤ ρ}
  let A4 : Set (EuclideanSpace ℝ (Fin n)) := {x | ρ ≤ ‖x - u₀‖}
  have hcont_norm : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - u₀‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  have hA1_c : IsClosed A1 := isClosed_le hcont_norm continuous_const
  have hA2_c : IsClosed A2 := (isClosed_le continuous_const hcont_norm).inter
    (isClosed_le hcont_norm continuous_const)
  have hA3_c : IsClosed A3 := (isClosed_le continuous_const hcont_norm).inter
    (isClosed_le hcont_norm continuous_const)
  have hA4_c : IsClosed A4 := isClosed_le continuous_const hcont_norm
  have h1 : ContinuousOn (ballPatch g u₀ ρ h s) A1 :=
    (LipschitzOnWith.of_dist_le_mul (K := L) (s := A1) fun x hx y hy ↦
      (ballPatch_dist_le_inner hρ_eq hM hr hs_pos hs_le hh hx hy).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [M.coe_nonneg, M_Ω.coe_nonneg]) dist_nonneg)
      ).continuousOn
  have h2 : ContinuousOn (ballPatch g u₀ ρ h s) A2 :=
    (LipschitzOnWith.of_dist_le_mul (K := L) (s := A2) fun x hx y hy ↦
      (ballPatch_dist_le_mid hρ_eq hM hr hs_pos hs_le hB hh hdist hx.1 hx.2 hy.1 hy.2).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [M.coe_nonneg, M_Ω.coe_nonneg]) dist_nonneg)
      ).continuousOn
  have h3 : ContinuousOn (ballPatch g u₀ ρ h s) A3 :=
    (LipschitzOnWith.of_dist_le_mul (K := L) (s := A3) fun x hx y hy ↦
      (ballPatch_dist_le_outer hρ hg hx.1 hx.2 hy.1 hy.2).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [M.coe_nonneg, M_Ω.coe_nonneg]) dist_nonneg)
      ).continuousOn
  have h4 : ContinuousOn (ballPatch g u₀ ρ h s) A4 :=
    hg.continuous.continuousOn.congr fun x hx ↦ ballPatch_of_ge hρ hx
  have hcov : A1 ∪ A2 ∪ A3 ∪ A4 = Set.univ := by
    ext x; simp only [A1, A2, A3, A4, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    by_cases c1 : ‖x - u₀‖ ≤ ρ / 4
    · exact Or.inl (Or.inl (Or.inl c1))
    · by_cases c2 : ‖x - u₀‖ ≤ ρ / 2
      · exact Or.inl (Or.inl (Or.inr ⟨le_of_not_ge c1, c2⟩))
      · by_cases c3 : ‖x - u₀‖ ≤ ρ
        · exact Or.inl (Or.inr ⟨le_of_not_ge c2, c3⟩)
        · exact Or.inr (le_of_not_ge c3)
  rw [← continuousOn_univ, ← hcov]
  exact (((h1.union_of_isClosed h2 hA1_c hA2_c).union_of_isClosed h3 (hA1_c.union hA2_c)
    hA3_c).union_of_isClosed h4 ((hA1_c.union hA2_c).union hA3_c) hA4_c)

/-- Multi-ball radial Lipschitz patch simultaneously modifying `g` inside a finite pairwise-disjoint
family of open balls `{B(u j, ρ j)}_{j ∈ S}`. -/
noncomputable def multiBallPatch {n : ℕ} {ι : Type*} (S : Finset ι)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (u : ι → EuclideanSpace ℝ (Fin n)) (ρ : ι → ℝ)
    (h : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (s : ι → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  @dite _ (∃ j ∈ S, x ∈ Metric.ball (u j) (ρ j)) (Classical.propDecidable _)
    (fun hx ↦ ballPatch g (u hx.choose) (ρ hx.choose) (h hx.choose) (s hx.choose) x)
    (fun _ ↦ g x)

private lemma disjoint_closedBall_ball_of_disjoint_ball {n : ℕ}
    {a b : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hdisj : Disjoint (Metric.ball a r₁) (Metric.ball b r₂)) :
    Disjoint (Metric.closedBall a r₁) (Metric.ball b r₂) := by
  rw [← closure_ball a hr₁.ne']
  exact hdisj.closure_left isOpen_ball

theorem multiBallPatch_eq_of_not_mem {n : ℕ} {ι : Type*} {S : Finset ι}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {u : ι → EuclideanSpace ℝ (Fin n)} {ρ : ι → ℝ}
    {h : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {s : ι → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ j ∈ S, x ∉ Metric.ball (u j) (ρ j)) :
    multiBallPatch S g u ρ h s x = g x := by
  have hnot : ¬ ∃ j ∈ S, x ∈ Metric.ball (u j) (ρ j) := fun ⟨j, hj, hxj⟩ ↦ hx j hj hxj
  unfold multiBallPatch
  rw [dite_eq_right fun h ↦ (hnot h).elim]

@[simp]
theorem multiBallPatch_empty {n : ℕ} {ι : Type*}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (u : ι → EuclideanSpace ℝ (Fin n)) (ρ : ι → ℝ)
    (h : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (s : ι → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    multiBallPatch (∅ : Finset ι) g u ρ h s x = g x :=
  multiBallPatch_eq_of_not_mem fun _ hj ↦ (Finset.notMem_empty _ hj).elim

theorem multiBallPatch_eq_ballPatch_of_mem_closedBall {n : ℕ} {ι : Type*} {S : Finset ι}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {u : ι → EuclideanSpace ℝ (Fin n)} {ρ : ι → ℝ}
    {h : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {s : ι → ℝ}
    (hdisj : (S : Set ι).PairwiseDisjoint fun j ↦ Metric.ball (u j) (ρ j))
    (hρ_pos : ∀ j ∈ S, 0 < ρ j)
    {j : ι} (hj : j ∈ S) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (u j) (ρ j)) :
    multiBallPatch S g u ρ h s x = ballPatch g (u j) (ρ j) (h j) (s j) x := by
  by_cases hex : ∃ i ∈ S, x ∈ Metric.ball (u i) (ρ i)
  · have hchoose_mem : hex.choose ∈ S := hex.choose_spec.1
    have hchoose_ball : x ∈ Metric.ball (u hex.choose) (ρ hex.choose) := hex.choose_spec.2
    have heq : hex.choose = j := by
      by_contra hne
      have hd := disjoint_closedBall_ball_of_disjoint_ball (hρ_pos j hj)
        (hdisj (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hchoose_mem) (Ne.symm hne))
      exact disjoint_left.mp hd hx hchoose_ball
    unfold multiBallPatch
    rw [dite_eq_left hex, heq]
  · unfold multiBallPatch
    rw [dite_eq_right fun h ↦ (hex h).elim]
    have hx_not_ball : x ∉ Metric.ball (u j) (ρ j) := fun hxj ↦ hex ⟨j, hj, hxj⟩
    have hge : ρ j ≤ ‖x - u j‖ := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx_not_ball
      exact hx_not_ball
    exact (ballPatch_of_ge (hρ_pos j hj) hge).symm

theorem multiBallPatch_surj_old {n : ℕ} {ι : Type*} (hn : 1 ≤ n) {S : Finset ι}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {u : ι → EuclideanSpace ℝ (Fin n)} {ρ : ι → ℝ}
    {h : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {s : ι → ℝ}
    {R_old R_new : ℝ} (hR : R_old ≤ R_new)
    (hdisj : (S : Set ι).PairwiseDisjoint fun j ↦ Metric.ball (u j) (ρ j))
    (hρ_pos : ∀ j ∈ S, 0 < ρ j)
    (hsub : ∀ j ∈ S, Metric.closedBall (u j) (ρ j) ⊆ Metric.closedBall 0 R_new) :
    g '' Metric.closedBall 0 R_old ⊆ multiBallPatch S g u ρ h s '' Metric.closedBall 0 R_new := by
  rintro _ ⟨v, hv, rfl⟩
  by_cases hex : ∃ j ∈ S, v ∈ Metric.ball (u j) (ρ j)
  · obtain ⟨j, hj, hvj⟩ := hex
    obtain ⟨w, hw, hgw⟩ := ballPatch_surj_outer hn (g := g) (h := h j) (s := s j)
      (hρ_pos j hj) ⟨v, Metric.ball_subset_closedBall hvj, rfl⟩
    refine ⟨w, hsub j hj hw, ?_⟩
    rw [multiBallPatch_eq_ballPatch_of_mem_closedBall hdisj hρ_pos hj hw, hgw]
  · refine ⟨v, Metric.closedBall_subset_closedBall hR hv, ?_⟩
    exact multiBallPatch_eq_of_not_mem fun j hj hvj ↦ hex ⟨j, hj, hvj⟩

theorem multiBallPatch_surj_new {n : ℕ} {ι : Type*} {S : Finset ι}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {u : ι → EuclideanSpace ℝ (Fin n)} {ρ : ι → ℝ}
    {h : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {s : ι → ℝ}
    {R_new : ℝ}
    (hdisj : (S : Set ι).PairwiseDisjoint fun j ↦ Metric.ball (u j) (ρ j))
    (hρ_pos : ∀ j ∈ S, 0 < ρ j) (hs_pos : ∀ j ∈ S, 0 < s j)
    (hsub : ∀ j ∈ S, Metric.closedBall (u j) (ρ j) ⊆ Metric.closedBall 0 R_new)
    {j : ι} (hj : j ∈ S) :
    h j '' Metric.closedBall 0 (s j) ⊆
      multiBallPatch S g u ρ h s '' Metric.closedBall 0 R_new := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨x, hx, hfx⟩ := ballPatch_surj_inner (g := g) (u₀ := u j) (hρ_pos j hj) (hs_pos j hj)
    ⟨w, hw, rfl⟩
  refine ⟨x, hsub j hj hx, ?_⟩
  rw [multiBallPatch_eq_ballPatch_of_mem_closedBall hdisj hρ_pos hj hx, hfx]

private lemma exists_pos_right_avoid_norm {n : ℕ} {x y u₀ : EuclideanSpace ℝ (Fin n)}
    (hxy : x ≠ y) (t₀ c : ℝ) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo t₀ (t₀ + ε), ‖((1 - t) • x + t • y) - u₀‖ ≠ c := by
  let a : ℝ := ‖y - x‖ ^ 2
  have ha : 0 < a := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)) 2
  let d : EuclideanSpace ℝ (Fin n) := ((1 - t₀) • x + t₀ • y) - u₀
  let b : ℝ := 2 * ⟪d, y - x⟫
  have hquad (t : ℝ) :
      ‖((1 - t) • x + t • y) - u₀‖ ^ 2 =
        ‖d‖ ^ 2 + b * (t - t₀) + a * (t - t₀) ^ 2 := by
    have hvec : ((1 - t) • x + t • y) - u₀ = d + (t - t₀) • (y - x) := by
      dsimp [d]; module
    rw [hvec, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    dsimp [a, b]; ring
  let q : ℝ → ℝ := fun t ↦ ‖d‖ ^ 2 - c ^ 2 + b * (t - t₀) + a * (t - t₀) ^ 2
  have hq_ne (t : ℝ) (hqt : q t ≠ 0) : ‖((1 - t) • x + t • y) - u₀‖ ≠ c := by
    intro heq
    apply hqt
    have hsq : ‖((1 - t) • x + t • y) - u₀‖ ^ 2 = c ^ 2 := by rw [heq]
    dsimp [q]
    linarith [hquad t]
  by_cases h0 : ‖d‖ ^ 2 - c ^ 2 = 0
  · by_cases hb : b = 0
    · refine ⟨1, zero_lt_one, fun t ht ↦ hq_ne t ?_⟩
      dsimp [q]; rw [h0, hb]
      have hpos : 0 < a * (t - t₀) ^ 2 := mul_pos ha (pow_pos (sub_pos.mpr ht.1) 2)
      linarith
    · refine ⟨|b| / a, div_pos (abs_pos.mpr hb) ha, fun t ht ↦ hq_ne t ?_⟩
      dsimp [q]; rw [h0]
      have hfac : 0 + b * (t - t₀) + a * (t - t₀) ^ 2 = (t - t₀) * (b + a * (t - t₀)) := by ring
      rw [hfac]
      refine mul_ne_zero (sub_pos.mpr ht.1).ne' ?_
      have hdt_lt : t - t₀ < |b| / a := by linarith [ht.2]
      have hadt : a * (t - t₀) < |b| := by
        have := (lt_div_iff₀' ha).mp hdt_lt; linarith
      rcases lt_or_gt_of_ne hb with hneg | hpos
      · rw [abs_of_neg hneg] at hadt; linarith
      · have hdt_pos : 0 < t - t₀ := sub_pos.mpr ht.1
        nlinarith
  · have habs : 0 < |‖d‖ ^ 2 - c ^ 2| := abs_pos.mpr h0
    let M₁ : ℝ := |b| + a
    have hM₁ : 0 < M₁ := add_pos_of_nonneg_of_pos (abs_nonneg b) ha
    let ε : ℝ := min 1 (|‖d‖ ^ 2 - c ^ 2| / (2 * M₁))
    refine ⟨ε, lt_min zero_lt_one (div_pos habs (by positivity)), fun t ht ↦ hq_ne t ?_⟩
    have hdt_pos : 0 < t - t₀ := sub_pos.mpr ht.1
    have hdt_lt1 : t - t₀ < 1 := (sub_lt_iff_lt_add'.mpr ht.2).trans_le (min_le_left _ _)
    have hdt_lt2 : t - t₀ < |‖d‖ ^ 2 - c ^ 2| / (2 * M₁) :=
      (sub_lt_iff_lt_add'.mpr ht.2).trans_le (min_le_right _ _)
    have hsq_le : (t - t₀) ^ 2 ≤ t - t₀ := by nlinarith
    have hpert : |b * (t - t₀) + a * (t - t₀) ^ 2| < |‖d‖ ^ 2 - c ^ 2| := by
      calc |b * (t - t₀) + a * (t - t₀) ^ 2|
          ≤ |b * (t - t₀)| + |a * (t - t₀) ^ 2| := abs_add_le _ _
        _ = |b| * (t - t₀) + a * (t - t₀) ^ 2 := by
            rw [abs_mul, abs_of_pos hdt_pos, abs_of_pos (mul_pos ha (pow_pos hdt_pos 2))]
        _ ≤ |b| * (t - t₀) + a * (t - t₀) := by nlinarith
        _ = M₁ * (t - t₀) := by dsimp [M₁]; ring
        _ < M₁ * (|‖d‖ ^ 2 - c ^ 2| / (2 * M₁)) := mul_lt_mul_of_pos_left hdt_lt2 hM₁
        _ = |‖d‖ ^ 2 - c ^ 2| / 2 := by field_simp [hM₁.ne']
        _ < |‖d‖ ^ 2 - c ^ 2| := half_lt_self habs
    intro heq
    have hq_eq : ‖d‖ ^ 2 - c ^ 2 = -(b * (t - t₀) + a * (t - t₀) ^ 2) := by
      dsimp [q] at heq; linarith
    rw [hq_eq, abs_neg] at hpert
    exact lt_irrefl _ hpert

private lemma continuous_multiBallPatch {n : ℕ} {ι : Type*} {S : Finset ι}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {M_Ω M : ℝ≥0} {u : ι → EuclideanSpace ℝ (Fin n)} {ρ r : ι → ℝ}
    {h : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {s : ι → ℝ} {B : ℝ}
    (hdisj : (S : Set ι).PairwiseDisjoint fun j ↦ Metric.ball (u j) (ρ j))
    (hρ_eq : ∀ j ∈ S, ρ j = r j / (M : ℝ)) (hM : 0 < (M : ℝ))
    (hr_pos : ∀ j ∈ S, 0 < r j) (hs_pos : ∀ j ∈ S, 0 < s j) (hs_le : ∀ j ∈ S, s j ≤ r j)
    (hB : 0 ≤ B) (hg : LipschitzWith M g)
    (hh : ∀ j ∈ S, LipschitzOnWith M_Ω (h j) (Metric.closedBall 0 (s j)))
    (hdist : ∀ j ∈ S, ∀ w ∈ Metric.closedBall 0 (s j), dist (h j w) (g (u j)) ≤ B * r j) :
    Continuous (multiBallPatch S g u ρ h s) := by
  have hρ_pos : ∀ j ∈ S, 0 < ρ j := fun j hj ↦ by rw [hρ_eq j hj]; exact div_pos (hr_pos j hj) hM
  let F_out : Set (EuclideanSpace ℝ (Fin n)) := (⋃ j ∈ S, Metric.ball (u j) (ρ j))ᶜ
  have hF_out_closed : IsClosed F_out := (isOpen_biUnion fun _ _ ↦ isOpen_ball).isClosed_compl
  have hcont_out : ContinuousOn (multiBallPatch S g u ρ h s) F_out :=
    hg.continuous.continuousOn.congr fun x hx ↦
      multiBallPatch_eq_of_not_mem fun j hj hxj ↦ hx (mem_biUnion hj hxj)
  have hcont_balls : ∀ T : Finset ι, T ⊆ S →
      ContinuousOn (multiBallPatch S g u ρ h s) (⋃ j ∈ T, Metric.closedBall (u j) (ρ j)) := by
    intro T
    classical
    refine Finset.induction_on T (fun _ ↦ by simp) fun a T' _ ih hsub ↦ ?_
    have haS : a ∈ S := hsub (Finset.mem_insert_self a T')
    have hT'S : T' ⊆ S := (Finset.subset_insert a T').trans hsub
    have hsplit : (⋃ j ∈ insert a T', Metric.closedBall (u j) (ρ j)) =
        Metric.closedBall (u a) (ρ a) ∪ (⋃ j ∈ T', Metric.closedBall (u j) (ρ j)) := by
      ext x; simp
    rw [hsplit]
    have hca : ContinuousOn (multiBallPatch S g u ρ h s) (Metric.closedBall (u a) (ρ a)) :=
      (continuous_ballPatch (hρ_eq a haS) hM (hr_pos a haS) (hs_pos a haS) (hs_le a haS) hB hg
        (hh a haS) (hdist a haS)).continuousOn.congr fun x hx ↦
        multiBallPatch_eq_ballPatch_of_mem_closedBall hdisj hρ_pos haS hx
    exact hca.union_of_isClosed (ih hT'S) isClosed_closedBall
      (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall)
  have hcov : F_out ∪ (⋃ j ∈ S, Metric.closedBall (u j) (ρ j)) = Set.univ := by
    ext x
    simp only [F_out, mem_union, mem_compl_iff, mem_iUnion, exists_prop, mem_univ, iff_true]
    by_cases hex : ∃ j ∈ S, x ∈ Metric.ball (u j) (ρ j)
    · obtain ⟨j, hj, hxj⟩ := hex
      exact Or.inr ⟨j, hj, Metric.ball_subset_closedBall hxj⟩
    · exact Or.inl hex
  rw [← continuousOn_univ, ← hcov]
  exact hcont_out.union_of_isClosed (hcont_balls S Subset.rfl) hF_out_closed
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall)

/-- Global Lipschitz bound for `MeasureTheory.multiBallPatch`: modifying a globally $M$-Lipschitz
map $g$ on finitely many pairwise-disjoint balls $B(u_j, r_j / M)$ with attached
$M_\Omega$-Lipschitz charts $h_j$ within distance $B r_j$ of $g(u_j)$ yields a globally
$((4 B + 8 M_\Omega + 6) M)$-Lipschitz map on all of $\mathbb{R}^n$. -/
theorem lipschitzWith_multiBallPatch {n : ℕ} {ι : Type*} {S : Finset ι}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {M_Ω M : ℝ≥0} {u : ι → EuclideanSpace ℝ (Fin n)} {ρ r : ι → ℝ}
    {h : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {s : ι → ℝ} {B : ℝ}
    (hdisj : (S : Set ι).PairwiseDisjoint fun j ↦ Metric.ball (u j) (ρ j))
    (hρ_eq : ∀ j ∈ S, ρ j = r j / (M : ℝ)) (hM : 0 < (M : ℝ))
    (hr_pos : ∀ j ∈ S, 0 < r j) (hs_pos : ∀ j ∈ S, 0 < s j) (hs_le : ∀ j ∈ S, s j ≤ r j)
    (hB : 0 ≤ B) (hg : LipschitzWith M g)
    (hh : ∀ j ∈ S, LipschitzOnWith M_Ω (h j) (Metric.closedBall 0 (s j)))
    (hdist : ∀ j ∈ S, ∀ w ∈ Metric.closedBall 0 (s j), dist (h j w) (g (u j)) ≤ B * r j) :
    LipschitzWith (Real.toNNReal ((4 * B + 8 * (M_Ω : ℝ) + 6) * (M : ℝ)))
      (multiBallPatch S g u ρ h s) := by
  have hρ_pos : ∀ j ∈ S, 0 < ρ j := fun j hj ↦ by rw [hρ_eq j hj]; exact div_pos (hr_pos j hj) hM
  set L : ℝ := (4 * B + 8 * (M_Ω : ℝ) + 6) * (M : ℝ) with hL_eq
  have hL_nn : 0 ≤ L := by rw [hL_eq]; positivity
  have hcont := continuous_multiBallPatch hdisj hρ_eq hM hr_pos hs_pos hs_le hB hg hh hdist
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hL_nn]
  by_cases hxy : x = y
  · subst hxy; simp
  let F := multiBallPatch S g u ρ h s
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_0 : γ 0 = x := by simp [γ]
  have hγ_1 : γ 1 = y := by simp [γ]
  have hγ_dist (t₁ t₂ : ℝ) : dist (γ t₁) (γ t₂) = |t₁ - t₂| * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hvec : γ t₁ - γ t₂ = (t₁ - t₂) • (y - x) := by dsimp [γ]; module
    rw [hvec, norm_smul, Real.norm_eq_abs, norm_sub_rev]
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | dist (F (γ t)) (F x) ≤ L * t * dist x y}
  have h0T : (0 : ℝ) ∈ T := by simp [T, hγ_0]
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hT_closed : IsClosed T := by
    have h1 : IsClosed {t : ℝ | dist (F (γ t)) (F x) ≤ L * t * dist x y} :=
      isClosed_le ((hcont.comp hγ_cont).dist continuous_const)
        (Continuous.mul (Continuous.mul continuous_const continuous_id) continuous_const)
    exact isClosed_Icc.inter h1
  set t₀ : ℝ := sSup T
  have ht₀_mem : t₀ ∈ T := hT_closed.csSup_mem ⟨0, h0T⟩ hT_bdd
  have ht₀_eq_one : t₀ = 1 := by
    by_contra hne
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 hne
    have hex_avoid : ∀ j ∈ S, ∃ ε > 0, ∀ t ∈ Set.Ioo t₀ (t₀ + ε),
        ‖γ t - u j‖ ≠ ρ j / 4 ∧ ‖γ t - u j‖ ≠ ρ j / 2 ∧ ‖γ t - u j‖ ≠ ρ j := by
      intro j _
      obtain ⟨ε₁, hε₁, ha₁⟩ := exists_pos_right_avoid_norm hxy t₀ (ρ j / 4) (u₀ := u j)
      obtain ⟨ε₂, hε₂, ha₂⟩ := exists_pos_right_avoid_norm hxy t₀ (ρ j / 2) (u₀ := u j)
      obtain ⟨ε₃, hε₃, ha₃⟩ := exists_pos_right_avoid_norm hxy t₀ (ρ j) (u₀ := u j)
      refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun t ht ↦ ?_⟩
      exact ⟨ha₁ t ⟨ht.1, ht.2.trans_le (by linarith [min_le_left ε₁ (min ε₂ ε₃)])⟩,
        ha₂ t ⟨ht.1, ht.2.trans_le
          (by linarith [min_le_right ε₁ (min ε₂ ε₃), min_le_left ε₂ ε₃])⟩,
        ha₃ t ⟨ht.1, ht.2.trans_le
          (by linarith [min_le_right ε₁ (min ε₂ ε₃), min_le_right ε₂ ε₃])⟩⟩
    have hex_all : ∃ ε > 0, ε ≤ 1 - t₀ ∧ ∀ j ∈ S, ∀ t ∈ Set.Ioo t₀ (t₀ + ε),
        ‖γ t - u j‖ ≠ ρ j / 4 ∧ ‖γ t - u j‖ ≠ ρ j / 2 ∧ ‖γ t - u j‖ ≠ ρ j := by
      have hind : ∀ U : Finset ι, U ⊆ S → ∃ ε > 0, ε ≤ 1 - t₀ ∧
          ∀ j ∈ U, ∀ t ∈ Set.Ioo t₀ (t₀ + ε),
            ‖γ t - u j‖ ≠ ρ j / 4 ∧ ‖γ t - u j‖ ≠ ρ j / 2 ∧ ‖γ t - u j‖ ≠ ρ j := by
        intro U
        classical
        refine Finset.induction_on U (fun _ ↦ ⟨1 - t₀, sub_pos.mpr ht₀_lt, le_rfl, by simp⟩)
          fun a U' _ ih hsub ↦ ?_
        obtain ⟨ε₁, hε₁, hle₁, ha₁⟩ := ih ((Finset.subset_insert a U').trans hsub)
        obtain ⟨ε₂, hε₂, ha₂⟩ := hex_avoid a (hsub (Finset.mem_insert_self a U'))
        refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans hle₁, fun j hj t ht ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact ha₂ t ⟨ht.1, ht.2.trans_le (by linarith [min_le_right ε₁ ε₂])⟩
        · exact ha₁ j hj' t ⟨ht.1, ht.2.trans_le (by linarith [min_le_left ε₁ ε₂])⟩
      exact hind S Subset.rfl
    obtain ⟨ε, hε_pos, hε_le, havoid⟩ := hex_all
    let tm : ℝ := t₀ + ε / 2
    have htm_mem : tm ∈ Set.Ioo t₀ (t₀ + ε) := ⟨by dsimp [tm]; linarith, by dsimp [tm]; linarith⟩
    have hstep : dist (F (γ (t₀ + ε))) (F (γ t₀)) ≤ L * ε * dist x y := by
      have hdist_step : dist (γ (t₀ + ε)) (γ t₀) = ε * dist x y := by
        rw [hγ_dist, show t₀ + ε - t₀ = ε by ring, abs_of_pos hε_pos]
      have hεd : 0 ≤ ε * dist x y := mul_nonneg hε_pos.le dist_nonneg
      by_cases hex_j : ∃ j ∈ S, ‖γ tm - u j‖ < ρ j
      · obtain ⟨j, hj, hjm⟩ := hex_j
        let φ : ℝ → ℝ := fun t ↦ ‖γ t - u j‖
        have hφ_cont : Continuous φ :=
          continuous_norm.comp (hγ_cont.sub continuous_const)
        have hkeep_lt (c : ℝ) (hc : ∀ t ∈ Set.Ioo t₀ (t₀ + ε), φ t ≠ c) (hcm : φ tm < c) :
            φ t₀ ≤ c ∧ φ (t₀ + ε) ≤ c := by
          have hall : ∀ t ∈ Set.Ioo t₀ (t₀ + ε), φ t < c := by
            intro t ht
            by_contra hge
            have hgt : c < φ t := lt_of_le_of_ne (not_lt.mp hge) (hc t ht).symm
            have hconn : IsConnected (Set.Ioo t₀ (t₀ + ε)) :=
              isConnected_Ioo (by linarith)
            have hmem_img : c ∈ φ '' Set.Ioo t₀ (t₀ + ε) :=
              hconn.image φ hφ_cont.continuousOn |>.Icc_subset
                ⟨tm, htm_mem, rfl⟩ ⟨t, ht, rfl⟩ ⟨hcm.le, hgt.le⟩
            obtain ⟨s', hs', hφs'⟩ := hmem_img
            exact hc s' hs' hφs'
          have hcl : Set.Icc t₀ (t₀ + ε) ⊆ {t | φ t ≤ c} := by
            have hsub_cl : Set.Ioo t₀ (t₀ + ε) ⊆ {t | φ t ≤ c} := fun t ht ↦ (hall t ht).le
            rw [← closure_Ioo (by linarith : t₀ ≠ t₀ + ε)]
            exact closure_minimal hsub_cl (isClosed_le hφ_cont continuous_const)
          exact ⟨hcl ⟨le_rfl, by linarith⟩, hcl ⟨by linarith, le_rfl⟩⟩
        have hkeep_gt (c : ℝ) (hc : ∀ t ∈ Set.Ioo t₀ (t₀ + ε), φ t ≠ c) (hcm : c < φ tm) :
            c ≤ φ t₀ ∧ c ≤ φ (t₀ + ε) := by
          have hall : ∀ t ∈ Set.Ioo t₀ (t₀ + ε), c < φ t := by
            intro t ht
            by_contra hle
            have hlt : φ t < c := lt_of_le_of_ne (not_lt.mp hle) (hc t ht)
            have hconn : IsConnected (Set.Ioo t₀ (t₀ + ε)) :=
              isConnected_Ioo (by linarith)
            have hmem_img : c ∈ φ '' Set.Ioo t₀ (t₀ + ε) :=
              hconn.image φ hφ_cont.continuousOn |>.Icc_subset
                ⟨t, ht, rfl⟩ ⟨tm, htm_mem, rfl⟩ ⟨hlt.le, hcm.le⟩
            obtain ⟨s', hs', hφs'⟩ := hmem_img
            exact hc s' hs' hφs'
          have hcl : Set.Icc t₀ (t₀ + ε) ⊆ {t | c ≤ φ t} := by
            have hsub_cl : Set.Ioo t₀ (t₀ + ε) ⊆ {t | c ≤ φ t} := fun t ht ↦ (hall t ht).le
            rw [← closure_Ioo (by linarith : t₀ ≠ t₀ + ε)]
            exact closure_minimal hsub_cl (isClosed_le continuous_const hφ_cont)
          exact ⟨hcl ⟨le_rfl, by linarith⟩, hcl ⟨by linarith, le_rfl⟩⟩
        have hρ_le := hkeep_lt (ρ j) (fun t ht ↦ (havoid j hj t ht).2.2) hjm
        have hF_eq1 : F (γ (t₀ + ε)) = ballPatch g (u j) (ρ j) (h j) (s j) (γ (t₀ + ε)) :=
          multiBallPatch_eq_ballPatch_of_mem_closedBall hdisj hρ_pos hj
            (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hρ_le.2))
        have hF_eq0 : F (γ t₀) = ballPatch g (u j) (ρ j) (h j) (s j) (γ t₀) :=
          multiBallPatch_eq_ballPatch_of_mem_closedBall hdisj hρ_pos hj
            (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hρ_le.1))
        rw [hF_eq1, hF_eq0]
        by_cases hq : φ tm < ρ j / 4
        · have hle := hkeep_lt (ρ j / 4) (fun t ht ↦ (havoid j hj t ht).1) hq
          refine (ballPatch_dist_le_inner (hρ_eq j hj) hM (hr_pos j hj) (hs_pos j hj) (hs_le j hj)
            (hh j hj) hle.2 hle.1).trans ?_
          rw [hdist_step]
          have hc : 4 * (M_Ω : ℝ) * (M : ℝ) ≤ L := by
            rw [hL_eq]; nlinarith [hB, M.coe_nonneg, M_Ω.coe_nonneg]
          nlinarith
        · have hq_gt : ρ j / 4 < φ tm :=
            lt_of_le_of_ne (not_lt.mp hq) (havoid j hj tm htm_mem).1.symm
          have hq_ge := hkeep_gt (ρ j / 4) (fun t ht ↦ (havoid j hj t ht).1) hq_gt
          by_cases hh2 : φ tm < ρ j / 2
          · have hh2_le := hkeep_lt (ρ j / 2) (fun t ht ↦ (havoid j hj t ht).2.1) hh2
            refine (ballPatch_dist_le_mid (hρ_eq j hj) hM (hr_pos j hj) (hs_pos j hj)
              (hs_le j hj) hB (hh j hj) (hdist j hj) hq_ge.2 hh2_le.2 hq_ge.1 hh2_le.1).trans ?_
            rw [hdist_step]
            have hc : (4 * B + 8 * (M_Ω : ℝ)) * (M : ℝ) ≤ L := by
              rw [hL_eq]; nlinarith [hB, M.coe_nonneg, M_Ω.coe_nonneg]
            nlinarith
          · have hh2_gt : ρ j / 2 < φ tm :=
              lt_of_le_of_ne (not_lt.mp hh2) (havoid j hj tm htm_mem).2.1.symm
            have hh2_ge := hkeep_gt (ρ j / 2) (fun t ht ↦ (havoid j hj t ht).2.1) hh2_gt
            refine (ballPatch_dist_le_outer (hρ_pos j hj) hg hh2_ge.2 hρ_le.2
              hh2_ge.1 hρ_le.1).trans ?_
            rw [hdist_step]
            have hc : 6 * (M : ℝ) ≤ L := by
              rw [hL_eq]; nlinarith [hB, M.coe_nonneg, M_Ω.coe_nonneg]
            nlinarith
      · push Not at hex_j
        have hout (j : ι) (hj : j ∈ S) : ρ j ≤ ‖γ t₀ - u j‖ ∧ ρ j ≤ ‖γ (t₀ + ε) - u j‖ := by
          let φ : ℝ → ℝ := fun t ↦ ‖γ t - u j‖
          have hφ_cont : Continuous φ := continuous_norm.comp (hγ_cont.sub continuous_const)
          have hgt_m : ρ j < φ tm :=
            lt_of_le_of_ne (hex_j j hj) (havoid j hj tm htm_mem).2.2.symm
          have hall : ∀ t ∈ Set.Ioo t₀ (t₀ + ε), ρ j < φ t := by
            intro t ht
            by_contra hle
            have hlt : φ t < ρ j := lt_of_le_of_ne (not_lt.mp hle) (havoid j hj t ht).2.2
            have hconn : IsConnected (Set.Ioo t₀ (t₀ + ε)) := isConnected_Ioo (by linarith)
            have hmem_img : ρ j ∈ φ '' Set.Ioo t₀ (t₀ + ε) :=
              hconn.image φ hφ_cont.continuousOn |>.Icc_subset
                ⟨t, ht, rfl⟩ ⟨tm, htm_mem, rfl⟩ ⟨hlt.le, hgt_m.le⟩
            obtain ⟨s', hs', hφs'⟩ := hmem_img
            exact (havoid j hj s' hs').2.2 hφs'
          have hcl : Set.Icc t₀ (t₀ + ε) ⊆ {t | ρ j ≤ φ t} := by
            have hsub_cl : Set.Ioo t₀ (t₀ + ε) ⊆ {t | ρ j ≤ φ t} := fun t ht ↦ (hall t ht).le
            rw [← closure_Ioo (by linarith : t₀ ≠ t₀ + ε)]
            exact closure_minimal hsub_cl (isClosed_le continuous_const hφ_cont)
          exact ⟨hcl ⟨le_rfl, by linarith⟩, hcl ⟨by linarith, le_rfl⟩⟩
        have hF_eq1 : F (γ (t₀ + ε)) = g (γ (t₀ + ε)) :=
          multiBallPatch_eq_of_not_mem fun j hj hmem ↦
            not_lt.mpr (hout j hj).2 (by simpa [Metric.mem_ball, dist_eq_norm] using hmem)
        have hF_eq0 : F (γ t₀) = g (γ t₀) :=
          multiBallPatch_eq_of_not_mem fun j hj hmem ↦
            not_lt.mpr (hout j hj).1 (by simpa [Metric.mem_ball, dist_eq_norm] using hmem)
        rw [hF_eq1, hF_eq0]
        refine (hg.dist_le_mul _ _).trans ?_
        rw [hdist_step]
        have hc : (M : ℝ) ≤ L := by
          rw [hL_eq]; nlinarith [hB, M.coe_nonneg, M_Ω.coe_nonneg]
        nlinarith
    have hmem_next : t₀ + ε ∈ T := by
      refine ⟨⟨by linarith [ht₀_mem.1.1], by linarith⟩, ?_⟩
      calc dist (F (γ (t₀ + ε))) (F x)
          ≤ dist (F (γ (t₀ + ε))) (F (γ t₀)) + dist (F (γ t₀)) (F x) := dist_triangle _ _ _
        _ ≤ L * ε * dist x y + L * t₀ * dist x y := add_le_add hstep ht₀_mem.2
        _ = L * (t₀ + ε) * dist x y := by ring
    linarith [le_csSup hT_bdd hmem_next]
  have h1T : (1 : ℝ) ∈ T := ht₀_eq_one ▸ ht₀_mem
  simpa [T, F, hγ_1, mul_one, dist_comm] using h1T.2

end RadialPatching

/-! ### Section 3: Euclidean grid coverings, diameter lower bounds, and ball extraction -/

section GridCovering

/-- Grid subdivision count `⌈2 (D / ρ) (n + 1)⌉ + 1` along each coordinate axis. -/
noncomputable def gridDiv (D ρ : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (2 * (D / ρ) * (n + 1 : ℝ)) + 1

/-- Finite grid covering of `S ∩ closedBall y₀ D` in `ℝ^(n+1)` by cells of diameter `< ρ`,
indexed by `Fin (n + 1) → Fin (gridDiv D ρ n)`. -/
theorem exists_grid_cover_closedBall {n : ℕ} (y₀ : EuclideanSpace ℝ (Fin (n + 1)))
    {D ρ : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    ∃ P : (Fin (n + 1) → Fin (gridDiv D ρ n)) → Set (EuclideanSpace ℝ (Fin (n + 1))),
      S ∩ Metric.closedBall y₀ D ⊆ ⋃ c, P c ∧
      (∀ c, P c ⊆ S ∩ Metric.closedBall y₀ D) ∧
      (∀ c, ∀ z ∈ P c, ∀ w ∈ P c, dist z w < ρ) := by
  set k : ℕ := gridDiv D ρ n with hk_def
  have hk_pos : 0 < k := Nat.succ_pos _
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hk_gt : 2 * (D / ρ) * (n + 1 : ℝ) < k := by
    have h1 : 2 * (D / ρ) * (n + 1 : ℝ) ≤ Nat.ceil (2 * (D / ρ) * (n + 1 : ℝ)) :=
      Nat.le_ceil _
    rw [hk_def, gridDiv]; push_cast; linarith
  let coordIdx : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 1) → Fin k := fun z i ↦
    ⟨min (Nat.floor (((z i - y₀ i + D) / (2 * D)) * (k : ℝ))) (k - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hk_pos zero_lt_one)⟩
  let P : (Fin (n + 1) → Fin k) → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun c ↦ {z ∈ S ∩ Metric.closedBall y₀ D | coordIdx z = c}
  refine ⟨P, fun z hz ↦ mem_iUnion.mpr ⟨coordIdx z, hz, rfl⟩, fun _ _ hz ↦ hz.1, ?_⟩
  intro c z hz w hw
  have hcoord_le (q : EuclideanSpace ℝ (Fin (n + 1))) (hq : q ∈ Metric.closedBall y₀ D)
      (i : Fin (n + 1)) : |q i - y₀ i| ≤ D := by
    have hdist : ‖q - y₀‖ ≤ D := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
    calc |q i - y₀ i| = ‖(q - y₀) i‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖q - y₀‖ := PiLp.norm_apply_le (q - y₀) i
      _ ≤ D := hdist
  have hcell_bound (q : EuclideanSpace ℝ (Fin (n + 1))) (hq : q ∈ P c) (i : Fin (n + 1)) :
      ((c i : ℕ) : ℝ) ≤ ((q i - y₀ i + D) / (2 * D)) * (k : ℝ) ∧
        ((q i - y₀ i + D) / (2 * D)) * (k : ℝ) ≤ ((c i : ℕ) : ℝ) + 1 := by
    have habs := hcoord_le q hq.1.2 i
    have hlo : 0 ≤ q i - y₀ i + D := by linarith [(abs_le.mp habs).1]
    have hhi : q i - y₀ i + D ≤ 2 * D := by linarith [(abs_le.mp habs).2]
    set t : ℝ := ((q i - y₀ i + D) / (2 * D)) * (k : ℝ)
    have ht_nn : 0 ≤ t := by dsimp [t]; positivity
    have ht_le : t ≤ k := by
      dsimp [t]
      calc ((q i - y₀ i + D) / (2 * D)) * (k : ℝ) ≤ 1 * (k : ℝ) := by
            gcongr; exact (div_le_one (by positivity)).mpr hhi
        _ = k := one_mul _
    have hci : (c i : ℕ) = min (Nat.floor t) (k - 1) := by
      have h := congr_fun hq.2 i
      simpa [coordIdx, t] using congr_arg Fin.val h.symm
    rw [hci]
    by_cases hfl : Nat.floor t ≤ k - 1
    · rw [min_eq_left hfl]
      exact ⟨Nat.floor_le ht_nn, (Nat.lt_floor_add_one t).le⟩
    · rw [min_eq_right (le_of_not_ge hfl)]
      have hfl_ge : k ≤ Nat.floor t := by omega
      have ht_ge : (k : ℝ) ≤ t := (Nat.cast_le.mpr hfl_ge).trans (Nat.floor_le ht_nn)
      have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring
      exact ⟨by linarith, by linarith⟩
  have hcoord_diff (i : Fin (n + 1)) : |z i - w i| ≤ 2 * D / (k : ℝ) := by
    have hz_b := hcell_bound z hz i
    have hw_b := hcell_bound w hw i
    have hdiff_t : |(((z i - y₀ i + D) / (2 * D)) * (k : ℝ)) -
        (((w i - y₀ i + D) / (2 * D)) * (k : ℝ))| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hsimp : (((z i - y₀ i + D) / (2 * D)) * (k : ℝ)) -
        (((w i - y₀ i + D) / (2 * D)) * (k : ℝ)) = (z i - w i) * ((k : ℝ) / (2 * D)) := by
      field_simp [hD.ne']; ring
    have hk2D : (0 : ℝ) < (k : ℝ) / (2 * D) := by positivity
    rw [hsimp, abs_mul, abs_of_pos hk2D] at hdiff_t
    have hmul := (le_div_iff₀ hk2D).mpr hdiff_t
    simpa [one_div, inv_div] using hmul
  have hsq_le : dist z w ^ 2 ≤ ((n + 1 : ℝ) * (2 * D / (k : ℝ))) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin (n + 1), (z - w).ofLp i ^ 2 ≤
        (n + 1 : ℝ) * (2 * D / (k : ℝ)) ^ 2 := by
      calc ∑ i : Fin (n + 1), (z - w).ofLp i ^ 2
          ≤ ∑ _i : Fin (n + 1), (2 * D / (k : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← sq_abs ((z - w).ofLp i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_diff i) 2
        _ = (n + 1 : ℝ) * (2 * D / (k : ℝ)) ^ 2 := by simp
    have hge1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq_ge : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
    calc ∑ i : Fin (n + 1), (z - w).ofLp i ^ 2
        ≤ (n + 1 : ℝ) * (2 * D / (k : ℝ)) ^ 2 := hsum
      _ ≤ (n + 1 : ℝ) ^ 2 * (2 * D / (k : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_ge (sq_nonneg _)
      _ = ((n + 1 : ℝ) * (2 * D / (k : ℝ))) ^ 2 := by ring
  have hdist_le : dist z w ≤ (n + 1 : ℝ) * (2 * D / (k : ℝ)) := by
    exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hsq_le
  have hlt_ρ : (n + 1 : ℝ) * (2 * D / (k : ℝ)) < ρ := by
    rw [show (n + 1 : ℝ) * (2 * D / (k : ℝ)) = (2 * D * (n + 1 : ℝ)) / (k : ℝ) by ring,
      div_lt_iff₀ hk_real_pos]
    have hmul := mul_lt_mul_of_pos_right hk_gt hρ
    have heq : 2 * (D / ρ) * (n + 1 : ℝ) * ρ = 2 * D * (n + 1 : ℝ) := by
      field_simp [hρ.ne']
    linarith
  exact hdist_le.trans_lt hlt_ρ

/-- Explicit scale constant $c_0(n, \delta, C_\Omega) > 0$ such that any $(n, C_\Omega)$-ADR set
$\Omega \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$) with $\mathcal{H}^n(\Omega) \ge \delta r^n$
satisfies $\mathrm{ediam}(\Omega) \ge c_0 r$. -/
noncomputable def diamScaleConst (n : ℕ) (δ C_Ω : ℝ) : ℝ :=
  (δ / (((4 * (n + 1) + 1 : ℕ) : ℝ) ^ (n + 1) * C_Ω)) ^ ((n : ℝ)⁻¹)

theorem diamScaleConst_pos {n : ℕ} {δ C_Ω : ℝ} (hδ : 0 < δ) (hC_Ω : 0 < C_Ω) :
    0 < diamScaleConst n δ C_Ω := by
  dsimp [diamScaleConst]
  exact Real.rpow_pos_of_pos (div_pos hδ (mul_pos (pow_pos (by positivity) _) hC_Ω)) _

/-- Diameter lower bound for an $(n, C_\Omega)$-ADR set $\Omega \subseteq \mathbb{R}^{n+1}$
($n \ge 1$) containing a subset $F$ with $\mathcal{H}^n(F) \ge \delta r^n$. -/
theorem ediam_ge_of_adr_measure_ge {n : ℕ} (hn : 1 ≤ n) {C_Ω δ r : ℝ}
    {Ω F : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsADRegularSetWith n C_Ω Ω) (hδ : 0 < δ) (hr : 0 < r) (hFΩ : F ⊆ Ω)
    (hmeas : ENNReal.ofReal (δ * r ^ n) ≤ μH[n] F) :
    ENNReal.ofReal (diamScaleConst n δ C_Ω * r) ≤ Metric.ediam Ω := by
  by_cases htop : Metric.ediam Ω = ⊤
  · simp [htop]
  have hC_pos : 0 < C_Ω := hΩ.pos_constant
  have hdiam_pos : 0 < Metric.ediam Ω := hΩ.ediam_pos hn
  set D : ℝ := (Metric.ediam Ω).toReal
  have hD_pos : 0 < D := ENNReal.toReal_pos hdiam_pos.ne' htop
  have hD_eq : Metric.ediam Ω = ENNReal.ofReal D := (ENNReal.ofReal_toReal htop).symm
  have hF_pos : 0 < μH[n] F := (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hmeas
  obtain ⟨y₀, hy₀⟩ := nonempty_of_measure_ne_zero hF_pos.ne'
  have hΩ_sub : Ω ⊆ Ω ∩ Metric.closedBall y₀ D := fun z hz ↦ by
    refine ⟨hz, Metric.mem_closedBall.mpr ?_⟩
    have hed : edist z y₀ ≤ Metric.ediam Ω := Metric.edist_le_ediam_of_mem hz (hFΩ hy₀)
    rw [edist_dist, hD_eq] at hed
    exact (ENNReal.ofReal_le_ofReal_iff hD_pos.le).mp hed
  let k : ℕ := gridDiv D (D / 2) n
  obtain ⟨P, hP_cov, hP_sub, hP_diam⟩ := exists_grid_cover_closedBall y₀ hD_pos (half_pos hD_pos) Ω
  have hk_eq : k = 4 * (n + 1) + 1 := by
    dsimp [k, gridDiv]
    have h1 : 2 * (D / (D / 2)) * (n + 1 : ℝ) = ((4 * (n + 1) : ℕ) : ℝ) := by
      field_simp [hD_pos.ne']; push_cast; ring
    rw [h1, Nat.ceil_natCast]
  have hcell_le (c : Fin (n + 1) → Fin k) : μH[n] (P c) ≤ ENNReal.ofReal (C_Ω * D ^ n) := by
    by_cases hne : (P c).Nonempty
    · obtain ⟨w, hw⟩ := hne
      have hsub_ball : P c ⊆ Ω ∩ Metric.ball w (D / 2) := fun z hz ↦
        ⟨(hP_sub c hz).1, Metric.mem_ball.mpr (hP_diam c z hz w hw)⟩
      refine (measure_mono hsub_ball).trans ?_
      have hhalf_le : ENNReal.ofReal (D / 2) ≤ Metric.ediam Ω := by
        rw [hD_eq]; exact ENNReal.ofReal_le_ofReal (half_le_self hD_pos.le)
      refine (hΩ.upper_bound (hP_sub c hw).1 (half_pos hD_pos) hhalf_le).trans ?_
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (half_pos hD_pos).le (half_le_self hD_pos.le) n) hC_pos.le)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
  have hΩ_le : μH[n] Ω ≤ ENNReal.ofReal ((k : ℝ) ^ (n + 1) * C_Ω * D ^ n) := by
    calc μH[n] Ω ≤ μH[n] (⋃ c, P c) := measure_mono (hΩ_sub.trans hP_cov)
      _ ≤ ∑ c : Fin (n + 1) → Fin k, μH[n] (P c) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _c : Fin (n + 1) → Fin k, ENNReal.ofReal (C_Ω * D ^ n) :=
          Finset.sum_le_sum fun c _ ↦ hcell_le c
      _ = ((k ^ (n + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C_Ω * D ^ n) := by
          simp [Fintype.card_fin]
      _ = ENNReal.ofReal ((k : ℝ) ^ (n + 1) * C_Ω * D ^ n) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
  have hreal_le : δ * r ^ n ≤ (k : ℝ) ^ (n + 1) * C_Ω * D ^ n := by
    have hchain := hmeas.trans ((measure_mono hFΩ).trans hΩ_le)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have hden_pos : 0 < (k : ℝ) ^ (n + 1) * C_Ω := by
    have hk_pos : (0 : ℝ) < k := by rw [hk_eq]; positivity
    positivity
  have hpow_le : (diamScaleConst n δ C_Ω * r) ^ n ≤ D ^ n := by
    rw [mul_pow, diamScaleConst]
    have hbase_nn : 0 ≤ δ / (((4 * (n + 1) + 1 : ℕ) : ℝ) ^ (n + 1) * C_Ω) := by positivity
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hbase_nn,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [← hk_eq]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith
  have hc_le : diamScaleConst n δ C_Ω * r ≤ D := by
    exact le_of_pow_le_pow_left₀ (by omega : n ≠ 0) hD_pos.le hpow_le
  rw [hD_eq]
  exact ENNReal.ofReal_le_ofReal hc_le

/-- Grid-covering cardinality constant $K_0(n, \gamma)$ for covering $B(x, r) \subseteq
\mathbb{R}^{n+1}$ by balls of radius $\gamma r$. -/
noncomputable def gridCoverCount (n : ℕ) (γ : ℝ) : ℝ :=
  ((Nat.ceil (2 * (1 / γ) * (n + 1 : ℝ)) + 1 : ℕ) : ℝ) ^ (n + 1)

theorem gridCoverCount_pos (n : ℕ) (γ : ℝ) : 0 < gridCoverCount n γ := by
  dsimp [gridCoverCount]; positivity

/-- Pigeonhole ball extraction: if $F \subseteq B(x, r) \subseteq \mathbb{R}^{n+1}$ has
$\mathcal{H}^n(F) \ge \delta r^n$ and $0 < \gamma \le 1$, there exists $y_0 \in F$ such that
$\mathcal{H}^n(F \cap B(y_0, \gamma r)) \ge (\delta / K_0(n, \gamma)) r^n$. -/
theorem exists_ball_measure_ge_of_grid {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    {r γ δ : ℝ} {F : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hr : 0 < r) (hγ : 0 < γ) (hδ : 0 < δ) (hFsub : F ⊆ Metric.ball x r)
    (hmeas : ENNReal.ofReal (δ * r ^ n) ≤ μH[n] F) :
    ∃ y₀ ∈ F, ENNReal.ofReal (δ / gridCoverCount n γ * r ^ n) ≤
      μH[n] (F ∩ Metric.ball y₀ (γ * r)) := by
  let k : ℕ := gridDiv r (γ * r) n
  obtain ⟨P, hP_cov, hP_sub, hP_diam⟩ := exists_grid_cover_closedBall x hr (mul_pos hγ hr) F
  have hratio : r / (γ * r) = 1 / γ := by field_simp [hr.ne', hγ.ne']
  have hk_eq : (k : ℝ) ^ (n + 1) = gridCoverCount n γ := by
    dsimp [k, gridDiv, gridCoverCount]; rw [hratio]
  have hF_inter : F ⊆ F ∩ Metric.closedBall x r := fun z hz ↦
    ⟨hz, Metric.ball_subset_closedBall (hFsub hz)⟩
  have hsum_ge : ENNReal.ofReal (δ * r ^ n) ≤ ∑ c : Fin (n + 1) → Fin k, μH[n] (P c) :=
    hmeas.trans ((measure_mono (hF_inter.trans hP_cov)).trans (measure_iUnion_fintype_le _ _))
  have hex_c : ∃ c : Fin (n + 1) → Fin k,
      ENNReal.ofReal (δ / gridCoverCount n γ * r ^ n) ≤ μH[n] (P c) := by
    by_contra! hall
    have huniv_ne : (Finset.univ : Finset (Fin (n + 1) → Fin k)).Nonempty :=
      ⟨fun _ ↦ ⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
    have hK_pos : 0 < gridCoverCount n γ := gridCoverCount_pos n γ
    have hfin (c : Fin (n + 1) → Fin k) : μH[n] (P c) ≠ ⊤ := (hall c).ne_top
    have hlt_real (c : Fin (n + 1) → Fin k) :
        (μH[n] (P c)).toReal < δ / gridCoverCount n γ * r ^ n := by
      have hc := hall c
      rw [← ENNReal.ofReal_toReal (hfin c)] at hc
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (div_pos hδ hK_pos) (pow_pos hr n))).mp hc
    have hstrict : ∑ c : Fin (n + 1) → Fin k, (μH[n] (P c)).toReal <
        ∑ _c : Fin (n + 1) → Fin k, (δ / gridCoverCount n γ * r ^ n) :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun c _ ↦ hlt_real c
    have hRHS : ∑ _c : Fin (n + 1) → Fin k, (δ / gridCoverCount n γ * r ^ n) = δ * r ^ n := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [Fintype.card_fun, Fintype.card_fin]
      rw [Nat.cast_pow, hk_eq]
      field_simp [hK_pos.ne']
    have hLHS : δ * r ^ n ≤ ∑ c : Fin (n + 1) → Fin k, (μH[n] (P c)).toReal := by
      rw [← ENNReal.toReal_sum fun c _ ↦ hfin c]
      have hsum_ne_top : (∑ c : Fin (n + 1) → Fin k, μH[n] (P c)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun c _ ↦ hfin c
      have hsum_eq := hsum_ge
      rw [← ENNReal.ofReal_toReal hsum_ne_top] at hsum_eq
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsum_eq
    linarith
  obtain ⟨c, hc⟩ := hex_c
  have hPc_pos : 0 < μH[n] (P c) :=
    (ENNReal.ofReal_pos.mpr (mul_pos (div_pos hδ (gridCoverCount_pos n γ)) (pow_pos hr n))).trans_le
      hc
  obtain ⟨y₀, hy₀⟩ := nonempty_of_measure_ne_zero hPc_pos.ne'
  refine ⟨y₀, (hP_sub c hy₀).1, hc.trans (measure_mono fun z hz ↦ ?_)⟩
  exact ⟨(hP_sub c hz).1, Metric.mem_ball.mpr (hP_diam c z hz y₀ hy₀)⟩

end GridCovering

end MeasureTheory


