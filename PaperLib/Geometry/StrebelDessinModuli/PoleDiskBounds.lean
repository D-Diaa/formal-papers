module

public import PaperLib.Geometry.StrebelDessinModuli.FourPoleModuli
public import PaperLib.Geometry.StrebelDessinModuli.LocalFlatChart

import PaperLib.Geometry.StrebelDessinModuli.ComplexCompactness
import PaperLib.Geometry.StrebelDessinModuli.RingEmbedRigidity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Uniform Four-Pole Ring-Domain Disks, `S₃` Normalization, and Accessory-Parameter Bounds

Uniform analytic a priori bounds for unit-residue four-pole Strebel differentials
`fourPoleQuadDiff w μ` on `OnePoint ℂ`:

* `exists_uniform_pole_disk_zero`, `exists_uniform_fourPole_disks`: uniform Euclidean pole-disk
  lower bounds covered by `W.φ p '' Metric.ball 0 (1 / 2)` for bounded `(w, μ)` away from `{0, 1}`.
* `exists_s3_normalized_rep`: `S₃` normalization reducing any Legendre parameter `(w, μ)` to a
  Möbius-equivalent `(w', μ')` with `‖w'‖ ≤ 1` and `1 / 2 ≤ ‖w' - 1‖`.
* `norm_mu_le_of_isStrebelOn`: universal accessory-parameter bound `‖μ‖ ≤ 1000000` whenever
  `‖w‖ ≤ 1` and `fourPoleQuadDiff w μ` is Strebel on `fourPoleSet w`.
-/

public noncomputable section

open Complex Filter IsManifold Metric OnePoint Set Topology
open scoped Manifold MatrixGroups

namespace TauCeti.RiemannSurface

/-! ### 3. Uniform Pole-Disk Bounds for `fourPoleQuadDiff w μ` -/

section UniformPoleDisks

private theorem exists_holo_inverse_of_deriv_close_one {u : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hu0 : u 0 = 0) (hu_diff : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, DifferentiableAt ℂ u z)
    (hu_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖deriv u z - 1‖ ≤ 1 / 4) :
    ∃ v : ℂ → ℂ,
      v 0 = 0 ∧
      DifferentiableOn ℂ v (Metric.ball 0 (ρ / 2)) ∧
      Set.InjOn v (Metric.ball 0 (ρ / 2)) ∧
      (∀ a ∈ Metric.ball (0 : ℂ) (ρ / 2), v a ∈ Metric.ball (0 : ℂ) ρ ∧ u (v a) = a) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (ρ / 6), u z ∈ Metric.ball (0 : ℂ) (ρ / 4) ∧ v (u z) = z) := by
  classical
  let s : Set ℂ := Metric.closedBall 0 ρ
  have hs_comp : IsComplete s := (isCompact_closedBall (0 : ℂ) ρ).isComplete
  have hs_conv : Convex ℝ s := convex_closedBall 0 ρ
  have h0_mem : (0 : ℂ) ∈ s := Metric.mem_closedBall_self hρ.le
  have hsub_lip : ∀ z₁ ∈ s, ∀ z₂ ∈ s,
      ‖(z₁ - u z₁) - (z₂ - u z₂)‖ ≤ (1 / 4 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hhd : ∀ z ∈ s, HasDerivWithinAt (fun w ↦ w - u w) (1 - deriv u z) s z := fun z hz ↦
      ((hasDerivAt_id z).sub (hu_diff z hz).hasDerivAt).hasDerivWithinAt
    exact hs_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hhd
      (fun z hz ↦ by rw [norm_sub_rev]; exact hu_deriv z hz) hz₂ hz₁
  have hTa_maps : ∀ a ∈ Metric.closedBall (0 : ℂ) (ρ / 2),
      MapsTo (fun z ↦ z + (a - u z)) s s := by
    intro a ha z hz
    have hz' : z ∈ s := hz
    rw [mem_closedBall_zero_iff] at ha hz ⊢
    have hdiff := hsub_lip z hz' 0 h0_mem
    simp only [hu0, sub_zero] at hdiff
    calc ‖z + (a - u z)‖ = ‖(z - u z) + a‖ := by ring_nf
      _ ≤ ‖z - u z‖ + ‖a‖ := norm_add_le _ _
      _ ≤ (1 / 4 : ℝ) * ‖z‖ + ‖a‖ := by linarith
      _ ≤ (1 / 4 : ℝ) * ρ + ρ / 2 := by linarith
      _ ≤ ρ := by linarith
  have hTa_contr : ∀ (a : ℂ) (ha : a ∈ Metric.closedBall (0 : ℂ) (ρ / 2)),
      ContractingWith (1 / 4 : NNReal) ((hTa_maps a ha).restrict (fun z ↦ z + (a - u z)) s s) := by
    intro a ha
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    have hrew : (x.1 + (a - u x.1)) - (y.1 + (a - u y.1)) = (x.1 - u x.1) - (y.1 - u y.1) := by
      ring
    rw [hrew]
    exact hsub_lip x.1 x.2 y.1 y.2
  have hv_exists : ∀ a ∈ Metric.closedBall (0 : ℂ) (ρ / 2),
      ∃ z ∈ s, u z = a := by
    intro a ha
    obtain ⟨z, hzs, hfix, _⟩ :=
      (hTa_contr a ha).exists_fixedPoint' hs_comp (hTa_maps a ha) h0_mem (edist_ne_top _ _)
    change z + (a - u z) = z at hfix
    exact ⟨z, hzs, by linear_combination -hfix⟩
  let v : ℂ → ℂ := fun a ↦
    if ha : a ∈ Metric.closedBall (0 : ℂ) (ρ / 2) then (hv_exists a ha).choose else 0
  have hv_mem : ∀ a ∈ Metric.closedBall (0 : ℂ) (ρ / 2), v a ∈ s := fun a ha ↦ by
    dsimp only [v]; rw [dite_eq_left ha]; exact (hv_exists a ha).choose_spec.1
  have hv_inv : ∀ a ∈ Metric.closedBall (0 : ℂ) (ρ / 2), u (v a) = a := fun a ha ↦ by
    dsimp only [v]; rw [dite_eq_left ha]; exact (hv_exists a ha).choose_spec.2
  have hu_inj : Set.InjOn u s := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have h1 := hsub_lip z₁ hz₁ z₂ hz₂
    rw [hEq] at h1
    have h2 : ‖z₁ - z₂‖ ≤ (1 / 4 : ℝ) * ‖z₁ - z₂‖ := by simpa [sub_sub_sub_cancel_right] using h1
    have h0 : ‖z₁ - z₂‖ = 0 := by nlinarith [norm_nonneg (z₁ - z₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hv_lip : ∀ a₁ ∈ Metric.closedBall (0 : ℂ) (ρ / 2),
      ∀ a₂ ∈ Metric.closedBall (0 : ℂ) (ρ / 2), ‖v a₁ - v a₂‖ ≤ (4 / 3 : ℝ) * ‖a₁ - a₂‖ := by
    intro a₁ ha₁ a₂ ha₂
    have h1 := hsub_lip (v a₁) (hv_mem a₁ ha₁) (v a₂) (hv_mem a₂ ha₂)
    rw [hv_inv a₁ ha₁, hv_inv a₂ ha₂] at h1
    have htri : ‖v a₁ - v a₂‖ - ‖a₁ - a₂‖ ≤ ‖(v a₁ - a₁) - (v a₂ - a₂)‖ := by
      have heq : (v a₁ - v a₂) - (a₁ - a₂) = (v a₁ - a₁) - (v a₂ - a₂) := by ring
      rw [← heq]; exact norm_sub_norm_le _ _
    linarith
  have hv0 : v 0 = 0 :=
    hu_inj (hv_mem 0 (Metric.mem_closedBall_self (half_pos hρ).le)) h0_mem
      ((hv_inv 0 (Metric.mem_closedBall_self (half_pos hρ).le)).trans hu0.symm)
  have hv_ball : ∀ a ∈ Metric.ball (0 : ℂ) (ρ / 2), v a ∈ Metric.ball (0 : ℂ) ρ := by
    intro a ha
    have ha_cl : a ∈ Metric.closedBall (0 : ℂ) (ρ / 2) := Metric.ball_subset_closedBall ha
    have hle := hv_lip a ha_cl 0 (Metric.mem_closedBall_self (half_pos hρ).le)
    rw [hv0, sub_zero, sub_zero] at hle
    rw [mem_ball_zero_iff] at ha ⊢
    linarith
  have hv_diff : DifferentiableOn ℂ v (Metric.ball 0 (ρ / 2)) := by
    intro a ha
    have ha_cl : a ∈ Metric.closedBall (0 : ℂ) (ρ / 2) := Metric.ball_subset_closedBall ha
    have hcont_v : ContinuousAt v a := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball a ha
      refine ⟨min δ₁ (ε / 2), lt_min hδ₁_pos (half_pos hε), fun x hx ↦ ?_⟩
      have hx_cl : x ∈ Metric.closedBall (0 : ℂ) (ρ / 2) :=
        Metric.ball_subset_closedBall (hδ₁ (lt_of_lt_of_le hx (min_le_left _ _)))
      have hlip := hv_lip x hx_cl a ha_cl
      rw [dist_eq_norm] at hx ⊢
      have hlt : ‖x - a‖ < ε / 2 := lt_of_lt_of_le hx (min_le_right _ _)
      linarith
    have hdu_ne : deriv u (v a) ≠ 0 := by
      intro hd0
      have hle := hu_deriv (v a) (hv_mem a ha_cl)
      rw [hd0, zero_sub, norm_neg, norm_one] at hle
      norm_num at hle
    have hev : ∀ᶠ y in 𝓝 a, u (v y) = y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ha] with y hy
      exact hv_inv y (Metric.ball_subset_closedBall hy)
    exact (HasDerivAt.of_local_left_inverse hcont_v (hu_diff (v a) (hv_mem a ha_cl)).hasDerivAt
      hdu_ne hev).differentiableAt.differentiableWithinAt
  have hv_inj : Set.InjOn v (Metric.ball 0 (ρ / 2)) := fun a₁ ha₁ a₂ ha₂ hEq ↦ by
    rw [← hv_inv a₁ (Metric.ball_subset_closedBall ha₁), hEq,
      hv_inv a₂ (Metric.ball_subset_closedBall ha₂)]
  refine ⟨v, hv0, hv_diff, hv_inj,
    fun a ha ↦ ⟨hv_ball a ha, hv_inv a (Metric.ball_subset_closedBall ha)⟩, fun z hz ↦ ?_⟩
  have hz_s : z ∈ s := by
    rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall_zero_iff]; linarith
  have h1 := hsub_lip z hz_s 0 h0_mem
  simp only [hu0, sub_zero] at h1
  have huz_norm : ‖u z‖ < ρ / 4 := by
    have htri : ‖u z‖ - ‖z‖ ≤ ‖z - u z‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    rw [mem_ball_zero_iff] at hz
    linarith
  have huz_ball4 : u z ∈ Metric.ball (0 : ℂ) (ρ / 4) := mem_ball_zero_iff.mpr huz_norm
  have huz_cl2 : u z ∈ Metric.closedBall (0 : ℂ) (ρ / 2) := by
    rw [mem_closedBall_zero_iff]; linarith
  exact ⟨huz_ball4, hu_inj (hv_mem (u z) huz_cl2) hz_s (hv_inv (u z) huz_cl2)⟩

private theorem norm_exp_sub_one_le_two_mul {z : ℂ} (hz : ‖z‖ ≤ 1 / 16) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  have hhd : ∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 16),
      HasDerivWithinAt Complex.exp (Complex.exp w) (Metric.closedBall 0 (1 / 16)) w :=
    fun w _ ↦ (Complex.hasDerivAt_exp w).hasDerivWithinAt
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 16), ‖Complex.exp w‖ ≤ 2 := by
    intro w hw
    rw [Complex.norm_exp]
    have hre : w.re ≤ 1 / 16 := (Complex.re_le_norm w).trans (mem_closedBall_zero_iff.mp hw)
    have hexp_le : Real.exp w.re ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
    have hsq : Real.exp (1 / 2) ^ 2 ≤ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
      have h1 := Real.exp_one_lt_d9
      linarith
    nlinarith [Real.exp_pos (1 / 2)]
  have hmvt := (convex_closedBall (0 : ℂ) (1 / 16)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hhd hbound (Metric.mem_closedBall_self (by norm_num)) (mem_closedBall_zero_iff.mpr hz)
  simpa [Complex.exp_zero] using hmvt

/-- Uniform Euclidean disk around the pole `0` covered by `W.φ ⟨0, _⟩ '' ball 0 (1 / 2)` for all
four-pole Strebel parameters `(w, μ)` with `η ≤ ‖w‖ ≤ M`, `η ≤ ‖w - 1‖`, and `‖μ‖ ≤ M`. -/
theorem exists_uniform_pole_disk_zero {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M) :
    ∃ r > 0, ∀ (w μ : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1)
      (W : StrebelWitness (fourPoleQuadDiff w μ) (fourPoleSet w) (fun _ ↦ 1)),
      η ≤ ‖w‖ → η ≤ ‖w - 1‖ → ‖w‖ ≤ M → ‖μ‖ ≤ M →
      ∀ z ∈ Metric.ball (0 : ℂ) r,
        (z : OnePoint ℂ) ∈ W.φ ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ '' Metric.ball 0 (1 / 2) := by
  let r₀ : ℝ := min η 1 / 2
  have hr₀_pos : 0 < r₀ := half_pos (lt_min hη zero_lt_one)
  have hr₀_le_half : r₀ ≤ 1 / 2 := by
    have : min η 1 ≤ 1 := min_le_right _ _; dsimp only [r₀]; linarith
  have hr₀_le_η : r₀ ≤ η / 2 := by
    have : min η 1 ≤ η := min_le_left _ _; dsimp only [r₀]; linarith
  let B : ℝ := 2 + (2 * M + 3) / r₀
  have hB_pos : 0 < B := by positivity
  let δ : ℝ := min r₀ (1 / (2 * B))
  have hδ_pos : 0 < δ := lt_min hr₀_pos (by positivity)
  let ρ : ℝ := δ / 8
  have hρ_pos : 0 < ρ := by positivity
  refine ⟨ρ / 6, by positivity, fun w μ hw0 hw1 W hηw _hηw1 _hMw hMμ ↦ ?_⟩
  have hst : (fourPoleQuadDiff w μ).IsStrebelOn (fourPoleSet w) (fun _ ↦ 1) := by
    refine ⟨meromorphicAt_fourPoleQuadDiff w μ,
      fun x hx ↦ holomorphicAt_fourPoleQuadDiff_of_notMem w μ hx,
      fun p hp ↦ isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ hp,
      fun p hp ↦ fourPoleQuadDiff_apply_eq_zero hp,
      ⟨W.U, W.φ, W.ψ, fun p ↦ ⟨W.isOpen_U p, W.mem_U p⟩, W.pairwise_disjoint, W.dense_iUnion,
        fun p ↦ ⟨W.mapsTo_φ p, W.mapsTo_ψ p, W.leftInvOn p, W.rightInvOn p, W.φ_zero p,
          W.mdiff_φ p, W.mdiff_ψ p, W.coeff_pullback_φ p⟩⟩⟩
  let H : ℂ → ℂ := fun z ↦ (fourPoleNumerator w μ).eval z / ((z - 1) ^ 2 * (z - w) ^ 2)
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) δ, (z - 1) ≠ 0 ∧ (z - w) ≠ 0 := by
    intro z hz
    have hz_norm : ‖z‖ < r₀ := (mem_ball_zero_iff.mp hz).trans_le (min_le_left _ _)
    refine ⟨sub_ne_zero.mpr (fun h1 ↦ by rw [h1, norm_one] at hz_norm; linarith),
      sub_ne_zero.mpr (fun hw' ↦ by rw [hw'] at hz_norm; linarith)⟩
  have hH_sub_one : ∀ z ∈ Metric.ball (0 : ℂ) δ,
      H z - 1 = z * (z / (z - 1) ^ 2 + z / (z - w) ^ 2 + (μ - 2 * z) / ((z - 1) * (z - w))) := by
    intro z hz
    obtain ⟨h1, hw'⟩ := hden_ne z hz
    have hnum : (fourPoleNumerator w μ).eval z =
        (z - 1) ^ 2 * (z - w) ^ 2 + z ^ 2 * (z - w) ^ 2 + z ^ 2 * (z - 1) ^ 2 +
          (μ - 2 * z) * z * (z - 1) * (z - w) := by
      simp [fourPoleNumerator_def]
    simp only [H, hnum]
    field_simp [h1, hw']; ring
  have hH_bound : ∀ z ∈ Metric.ball (0 : ℂ) δ, ‖H z - 1‖ ≤ B * ‖z‖ := by
    intro z hz
    have hz_norm : ‖z‖ < r₀ := (mem_ball_zero_iff.mp hz).trans_le (min_le_left _ _)
    have hz1_ge : 1 / 2 ≤ ‖z - 1‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, norm_sub_rev] at htri; linarith
    have hzw_ge : r₀ ≤ ‖z - w‖ := by
      have htri := norm_sub_norm_le w z
      rw [norm_sub_rev] at htri; linarith
    have h1 : ‖z / (z - 1) ^ 2‖ ≤ 2 := by
      rw [norm_div, norm_pow]
      have hden : (1 / 4 : ℝ) ≤ ‖z - 1‖ ^ 2 := by nlinarith
      calc ‖z‖ / ‖z - 1‖ ^ 2 ≤ (1 / 2) / (1 / 4) := by
            gcongr; linarith
        _ = 2 := by norm_num
    have h2 : ‖z / (z - w) ^ 2‖ ≤ 1 / r₀ := by
      rw [norm_div, norm_pow]
      calc ‖z‖ / ‖z - w‖ ^ 2 ≤ r₀ / r₀ ^ 2 := by gcongr
        _ = 1 / r₀ := by field_simp [hr₀_pos.ne']
    have h3 : ‖(μ - 2 * z) / ((z - 1) * (z - w))‖ ≤ (2 * M + 2) / r₀ := by
      rw [norm_div, norm_mul]
      have hnum : ‖μ - 2 * z‖ ≤ M + 1 := by
        calc ‖μ - 2 * z‖ ≤ ‖μ‖ + ‖(2 : ℂ) * z‖ := norm_sub_le _ _
          _ = ‖μ‖ + 2 * ‖z‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ M + 1 := by linarith
      have hden : (1 / 2 : ℝ) * r₀ ≤ ‖z - 1‖ * ‖z - w‖ := by nlinarith
      calc ‖μ - 2 * z‖ / (‖z - 1‖ * ‖z - w‖) ≤ (M + 1) / ((1 / 2) * r₀) := by gcongr
        _ = (2 * M + 2) / r₀ := by field_simp [hr₀_pos.ne']
    rw [hH_sub_one z hz, norm_mul]
    have hsum : ‖z / (z - 1) ^ 2 + z / (z - w) ^ 2 + (μ - 2 * z) / ((z - 1) * (z - w))‖ ≤ B := by
      calc _ ≤ ‖z / (z - 1) ^ 2 + z / (z - w) ^ 2‖ + ‖(μ - 2 * z) / ((z - 1) * (z - w))‖ :=
            norm_add_le _ _
        _ ≤ (‖z / (z - 1) ^ 2‖ + ‖z / (z - w) ^ 2‖) + ‖(μ - 2 * z) / ((z - 1) * (z - w))‖ := by
            linarith [norm_add_le (z / (z - 1) ^ 2) (z / (z - w) ^ 2)]
        _ ≤ 2 + 1 / r₀ + (2 * M + 2) / r₀ := by linarith
        _ = B := by simp only [B]; ring
    calc ‖z‖ * ‖z / (z - 1) ^ 2 + z / (z - w) ^ 2 + (μ - 2 * z) / ((z - 1) * (z - w))‖
        ≤ ‖z‖ * B := mul_le_mul_of_nonneg_left hsum (norm_nonneg z)
      _ = B * ‖z‖ := mul_comm _ _
  have hH_lt_half : ∀ z ∈ Metric.ball (0 : ℂ) δ, ‖H z - 1‖ < 1 / 2 := by
    intro z hz
    have hδB : δ * B ≤ 1 / 2 := by
      calc δ * B ≤ (1 / (2 * B)) * B :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hB_pos.le
        _ = 1 / 2 := by field_simp [hB_pos.ne']
    calc ‖H z - 1‖ ≤ B * ‖z‖ := hH_bound z hz
      _ < B * δ := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hB_pos
      _ ≤ 1 / 2 := by linarith
  have hH_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) δ, 0 < (H z).re := by
    intro z hz
    have hlt := hH_lt_half z hz
    have hre : 1 - (H z).re ≤ ‖H z - 1‖ := by
      have : 1 - (H z).re = (1 - H z).re := by simp
      rw [this, norm_sub_rev]; exact Complex.re_le_norm _
    linarith
  have hH_slit : ∀ z ∈ Metric.ball (0 : ℂ) δ, H z ∈ Complex.slitPlane :=
    fun z hz ↦ Or.inl (hH_re_pos z hz)
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 δ) := by
    intro z hz
    obtain ⟨h1, hw'⟩ := hden_ne z hz
    have hnum : DifferentiableAt ℂ (fun u : ℂ ↦ (fourPoleNumerator w μ).eval u) z :=
      (fourPoleNumerator w μ).differentiableAt
    have hden : DifferentiableAt ℂ (fun u : ℂ ↦ (u - 1) ^ 2 * (u - w) ^ 2) z :=
      (((differentiableAt_id.sub (differentiableAt_const _)).pow 2).mul
        ((differentiableAt_id.sub (differentiableAt_const _)).pow 2))
    exact (hnum.div hden
      (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 hw'))).differentiableWithinAt
  have hH0 : H 0 = 1 := by
    have h0 := hH_sub_one 0 (Metric.mem_ball_self hδ_pos)
    rw [zero_mul] at h0; exact sub_eq_zero.mp h0
  let S : ℂ → ℂ := fun z ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (H z))
  have hS0 : S 0 = 1 := by simp [S, hH0]
  have hS_sq : ∀ z ∈ Metric.ball (0 : ℂ) δ, S z ^ 2 = H z := fun z hz ↦ by
    simp only [S, sq, ← Complex.exp_add]
    have h1 : (1 / 2 : ℂ) * Complex.log (H z) + (1 / 2 : ℂ) * Complex.log (H z) =
        Complex.log (H z) := by ring
    rw [h1, Complex.exp_log (Complex.slitPlane_ne_zero (hH_slit z hz))]
  have hS_diff : DifferentiableOn ℂ S (Metric.ball 0 δ) := fun z hz ↦ by
    have hlog : DifferentiableAt ℂ (fun u ↦ Complex.log (H u)) z :=
      (Complex.hasDerivAt_log (hH_slit z hz)).differentiableAt.comp z
        (hH_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
    exact (Complex.differentiableAt_exp.comp z (hlog.const_mul (1 / 2 : ℂ))).differentiableWithinAt
  have hS_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) δ, 0 < (S z).re := by
    intro z hz
    simp only [S, Complex.exp_re]
    apply mul_pos (Real.exp_pos _)
    have him : ((1 / 2 : ℂ) * Complex.log (H z)).im = Complex.arg (H z) / 2 := by
      have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.log_im]; ring
    rw [him]
    have harg_abs : |Complex.arg (H z)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hH_re_pos z hz))
    rw [abs_lt] at harg_abs
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hS_bound : ∀ z ∈ Metric.ball (0 : ℂ) δ, ‖S z - 1‖ ≤ B * ‖z‖ := by
    intro z hz
    have hfac : (S z - 1) * (S z + 1) = H z - 1 := by
      linear_combination hS_sq z hz
    have hplus : 1 ≤ ‖S z + 1‖ := by
      have hre : 1 < (S z + 1).re := by simp [hS_re_pos z hz]
      exact hre.le.trans (Complex.re_le_norm _)
    have hmul : ‖S z - 1‖ * 1 ≤ ‖H z - 1‖ := by
      calc ‖S z - 1‖ * 1 ≤ ‖S z - 1‖ * ‖S z + 1‖ :=
            mul_le_mul_of_nonneg_left hplus (norm_nonneg _)
        _ = ‖(S z - 1) * (S z + 1)‖ := (norm_mul _ _).symm
        _ = ‖H z - 1‖ := by rw [hfac]
    rw [mul_one] at hmul
    exact hmul.trans (hH_bound z hz)
  let d : ℂ → ℂ := dslope S 0
  have hd_diff : DifferentiableOn ℂ d (Metric.ball 0 δ) :=
    (Complex.differentiableOn_dslope
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))).mpr hS_diff
  have hd_mul : ∀ z : ℂ, z * d z = S z - 1 := fun z ↦ by
    simpa [d, hS0, smul_eq_mul] using sub_smul_dslope S 0 z
  have hd_bound : ∀ z ∈ Metric.ball (0 : ℂ) δ, ‖d z‖ ≤ B := by
    have hne : ∀ z ∈ Metric.ball (0 : ℂ) δ \ {0}, ‖d z‖ ≤ B := by
      intro z ⟨hz, hz0⟩
      have h1 : ‖z‖ * ‖d z‖ ≤ B * ‖z‖ := by
        rw [← norm_mul, hd_mul z]; exact hS_bound z hz
      exact le_of_mul_le_mul_right (by linarith) (norm_pos_iff.mpr hz0)
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hcont : ContinuousAt (fun w ↦ ‖d w‖) 0 :=
        (hd_diff.differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))).continuousAt.norm
      have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖d w‖ ≤ B := by
        filter_upwards [nhdsWithin_le_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)),
          self_mem_nhdsWithin] with w hw hw0
        exact hne w ⟨hw, hw0⟩
      exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
    · exact hne z ⟨hz, hz0⟩
  obtain ⟨G, hG_deriv⟩ := exists_primitive_on_convex Metric.isOpen_ball (convex_ball 0 δ) hd_diff
  let G₀ : ℂ → ℂ := fun z ↦ G z - G 0
  have hG₀_zero : G₀ 0 = 0 := sub_self _
  have hG₀_deriv : ∀ z ∈ Metric.ball (0 : ℂ) δ, HasDerivAt G₀ (d z) z := fun z hz ↦
    (hG_deriv z hz).sub_const (G 0)
  have hG₀_bound : ∀ z ∈ Metric.ball (0 : ℂ) δ, ‖G₀ z‖ ≤ B * ‖z‖ := fun z hz ↦ by
    have hmvt := (convex_ball (0 : ℂ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw ↦ (hG₀_deriv w hw).hasDerivWithinAt) hd_bound
      (Metric.mem_ball_self hδ_pos) hz
    simpa [hG₀_zero] using hmvt
  let u : ℂ → ℂ := fun z ↦ z * Complex.exp (G₀ z)
  have hu0 : u 0 = 0 := by simp [u]
  have hu_hasDeriv : ∀ z ∈ Metric.ball (0 : ℂ) δ, HasDerivAt u (S z * Complex.exp (G₀ z)) z := by
    intro z hz
    have hexp : HasDerivAt (fun w ↦ Complex.exp (G₀ w)) (Complex.exp (G₀ z) * d z) z :=
      (Complex.hasDerivAt_exp (G₀ z)).comp z (hG₀_deriv z hz)
    have hmul := (hasDerivAt_id z).mul hexp
    refine hmul.congr_deriv ?_
    calc 1 * Complex.exp (G₀ z) + z * (Complex.exp (G₀ z) * d z)
        = (1 + z * d z) * Complex.exp (G₀ z) := by ring
      _ = S z * Complex.exp (G₀ z) := by rw [hd_mul z]; ring
  have hcl_sub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) δ :=
    Metric.closedBall_subset_ball (by simp only [ρ]; linarith)
  have hu_deriv_close : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖deriv u z - 1‖ ≤ 1 / 4 := by
    intro z hz
    have hz_δ : z ∈ Metric.ball (0 : ℂ) δ := hcl_sub hz
    rw [(hu_hasDeriv z hz_δ).deriv]
    have hBz : B * ‖z‖ ≤ 1 / 16 := by
      have hz_ρ : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp hz
      have hδB : δ * B ≤ 1 / 2 := by
        calc δ * B ≤ (1 / (2 * B)) * B :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hB_pos.le
          _ = 1 / 2 := by field_simp [hB_pos.ne']
      calc B * ‖z‖ ≤ B * (δ / 8) := mul_le_mul_of_nonneg_left hz_ρ hB_pos.le
        _ = (δ * B) / 8 := by ring
        _ ≤ (1 / 2) / 8 := by linarith
        _ = 1 / 16 := by norm_num
    have hG_le : ‖G₀ z‖ ≤ 1 / 16 := (hG₀_bound z hz_δ).trans hBz
    have hS_le : ‖S z - 1‖ ≤ 1 / 16 := (hS_bound z hz_δ).trans hBz
    have hexp_sub : ‖Complex.exp (G₀ z) - 1‖ ≤ 1 / 8 :=
      (norm_exp_sub_one_le_two_mul hG_le).trans (by linarith)
    have hexp_le : ‖Complex.exp (G₀ z)‖ ≤ 9 / 8 := by
      have htri := norm_sub_norm_le (Complex.exp (G₀ z)) 1
      rw [norm_one] at htri; linarith
    have hid : S z * Complex.exp (G₀ z) - 1 =
        (S z - 1) * Complex.exp (G₀ z) + (Complex.exp (G₀ z) - 1) := by ring
    rw [hid]
    calc ‖(S z - 1) * Complex.exp (G₀ z) + (Complex.exp (G₀ z) - 1)‖
        ≤ ‖(S z - 1) * Complex.exp (G₀ z)‖ + ‖Complex.exp (G₀ z) - 1‖ := norm_add_le _ _
      _ = ‖S z - 1‖ * ‖Complex.exp (G₀ z)‖ + ‖Complex.exp (G₀ z) - 1‖ := by rw [norm_mul]
      _ ≤ (1 / 16) * (9 / 8) + 1 / 8 := by nlinarith [norm_nonneg (S z - 1)]
      _ ≤ 1 / 4 := by norm_num
  obtain ⟨v, hv0, hv_diff, hv_inj, hv_props, hu_inv⟩ :=
    exists_holo_inverse_of_deriv_close_one hρ_pos hu0
      (fun z hz ↦ (hu_hasDeriv z (hcl_sub hz)).differentiableAt) hu_deriv_close
  let R : ℝ := ρ / 2
  have hR_pos : 0 < R := half_pos hρ_pos
  let h : ℂ → OnePoint ℂ := fun ζ ↦ ((v ((R : ℂ) * ζ) : ℂ) : OnePoint ℂ)
  have hmul_ball : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, (R : ℂ) * ζ ∈ Metric.ball (0 : ℂ) R := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    exact mul_lt_of_lt_one_right hR_pos (mem_ball_zero_iff.mp hζ)
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hh_mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h (Metric.ball 0 1) := by
    have hv_comp : DifferentiableOn ℂ (fun ζ ↦ v ((R : ℂ) * ζ)) (Metric.ball 0 1) :=
      hv_diff.comp (differentiable_id.const_mul (R : ℂ)).differentiableOn hmul_ball
    exact (OnePoint.contMDiff_coe.mdifferentiable (by simp)).comp_mdifferentiableOn
      hv_comp.mdifferentiableOn
  have hh_inj : Set.InjOn h (Metric.ball 0 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ hEq
    have hEq' := OnePoint.coe_injective hEq
    have hEq'' := hv_inj (hmul_ball ζ₁ hζ₁) (hmul_ball ζ₂ hζ₂) hEq'
    exact mul_left_cancel₀ hR_ne hEq''
  have hh_zero : h 0 = ((0 : ℂ) : OnePoint ℂ) := by simp [h, hv0]
  have hh_coeff : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0},
      ((fourPoleQuadDiff w μ).pullback h).coeff (OpenPartialHomeomorph.refl ℂ) ζ =
        -(((1 : ℝ) / (2 * Real.pi) : ℂ) ^ 2) / ζ ^ 2 := by
    intro ζ ⟨hζ, hζ0⟩
    have hRζ : (R : ℂ) * ζ ∈ Metric.ball (0 : ℂ) R := hmul_ball ζ hζ
    obtain ⟨hv_ρ, huv⟩ := hv_props ((R : ℂ) * ζ) hRζ
    have hv_δ : v ((R : ℂ) * ζ) ∈ Metric.ball (0 : ℂ) δ :=
      hcl_sub (Metric.ball_subset_closedBall hv_ρ)
    have hv_ne0 : v ((R : ℂ) * ζ) ≠ 0 := fun hvz ↦ by
      rw [hvz, hu0] at huv
      exact mul_ne_zero hR_ne hζ0 huv.symm
    have hpb := (fourPoleQuadDiff w μ).coeff_pullback refl_mem_maximalAtlas_one
      (IsManifold.chart_mem_maximalAtlas (((v ((R : ℂ) * ζ) : ℂ) : OnePoint ℂ)))
      (mem_univ ζ) (mem_chart_source ℂ _)
      ((hh_mdiff ζ hζ).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hζ))
    rw [OpenPartialHomeomorph.refl_apply, OnePoint.chartAt_coe, OnePoint.affineChart_coe] at hpb
    have hcomp_eq : ((affineChart ∘ h) ∘ (OpenPartialHomeomorph.refl ℂ).symm) =
        fun t ↦ v ((R : ℂ) * t) := funext fun t ↦ by simp [h]
    rw [hcomp_eq] at hpb
    have hchain : deriv u (v ((R : ℂ) * ζ)) * deriv (fun t ↦ v ((R : ℂ) * t)) ζ = (R : ℂ) := by
      have hvd : HasDerivAt (fun t ↦ v ((R : ℂ) * t)) (deriv (fun t ↦ v ((R : ℂ) * t)) ζ) ζ :=
        ((hv_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hRζ)).comp ζ
          (differentiableAt_id.const_mul (R : ℂ))).hasDerivAt
      have hcomp_d : HasDerivAt (fun t ↦ u (v ((R : ℂ) * t)))
          (deriv u (v ((R : ℂ) * ζ)) * deriv (fun t ↦ v ((R : ℂ) * t)) ζ) ζ := by
        change HasDerivAt (u ∘ fun t ↦ v ((R : ℂ) * t)) _ ζ
        exact (hu_hasDeriv _ hv_δ).differentiableAt.hasDerivAt.comp ζ hvd
      have hev : (fun t ↦ u (v ((R : ℂ) * t))) =ᶠ[𝓝 ζ] fun t ↦ (R : ℂ) * t := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hζ] with t ht
        exact (hv_props ((R : ℂ) * t) (hmul_ball t ht)).2
      have hlin : HasDerivAt (fun t ↦ (R : ℂ) * t) (R : ℂ) ζ := by
        simpa using (hasDerivAt_id ζ).const_mul (R : ℂ)
      exact (hcomp_d.congr_of_eventuallyEq hev.symm).unique hlin
    have hdu_val : deriv u (v ((R : ℂ) * ζ)) =
        S (v ((R : ℂ) * ζ)) * Complex.exp (G₀ (v ((R : ℂ) * ζ))) :=
      (hu_hasDeriv _ hv_δ).deriv
    have hdu_ne : deriv u (v ((R : ℂ) * ζ)) ≠ 0 := by
      intro hd0
      have hle := hu_deriv_close _ (Metric.ball_subset_closedBall hv_ρ)
      rw [hd0, zero_sub, norm_neg, norm_one] at hle; norm_num at hle
    have hderiv_v : deriv (fun t ↦ v ((R : ℂ) * t)) ζ = (R : ℂ) / deriv u (v ((R : ℂ) * ζ)) :=
      eq_div_of_mul_eq hdu_ne (by rw [mul_comm]; exact hchain)
    have hq_val : (fourPoleQuadDiff w μ).coeff affineChart (v ((R : ℂ) * ζ)) =
        -(1 / (4 * (Real.pi : ℂ) ^ 2)) * H (v ((R : ℂ) * ζ)) / (v ((R : ℂ) * ζ)) ^ 2 := by
      rw [coeff_fourPoleQuadDiff_affineChart]
      simp only [H]
      rw [mul_div_assoc', div_div]
      congr 1; ring
    have hsq_ratio : H (v ((R : ℂ) * ζ)) / (v ((R : ℂ) * ζ)) ^ 2 *
        ((R : ℂ) / deriv u (v ((R : ℂ) * ζ))) ^ 2 = 1 / ζ ^ 2 := by
      rw [← hS_sq _ hv_δ, hdu_val]
      have hS_ne : S (v ((R : ℂ) * ζ)) ≠ 0 := Complex.exp_ne_zero _
      have hexp_ne : Complex.exp (G₀ (v ((R : ℂ) * ζ))) ≠ 0 := Complex.exp_ne_zero _
      have hu_eq : v ((R : ℂ) * ζ) * Complex.exp (G₀ (v ((R : ℂ) * ζ))) = (R : ℂ) * ζ := huv
      have h2 : (v ((R : ℂ) * ζ)) ^ 2 * (Complex.exp (G₀ (v ((R : ℂ) * ζ)))) ^ 2 =
          (R : ℂ) ^ 2 * ζ ^ 2 := by
        rw [← mul_pow, hu_eq, mul_pow]
      calc S (v ((R : ℂ) * ζ)) ^ 2 / (v ((R : ℂ) * ζ)) ^ 2 *
              ((R : ℂ) / (S (v ((R : ℂ) * ζ)) * Complex.exp (G₀ (v ((R : ℂ) * ζ))))) ^ 2
          = (R : ℂ) ^ 2 /
              ((v ((R : ℂ) * ζ)) ^ 2 * (Complex.exp (G₀ (v ((R : ℂ) * ζ)))) ^ 2) := by
              field_simp [hv_ne0, hS_ne, hexp_ne]
        _ = (R : ℂ) ^ 2 / ((R : ℂ) ^ 2 * ζ ^ 2) := by rw [h2]
        _ = 1 / ζ ^ 2 := by field_simp [hR_ne, hζ0]
    simp only [id_eq] at hpb
    rw [hpb, hderiv_v, hq_val]
    have hconst : -(((1 : ℝ) / (2 * Real.pi) : ℂ) ^ 2) = -(1 / (4 * (Real.pi : ℂ) ^ 2)) := by
      push_cast; ring
    rw [hconst]
    calc -(1 / (4 * (Real.pi : ℂ) ^ 2)) * H (v ((R : ℂ) * ζ)) / (v ((R : ℂ) * ζ)) ^ 2 *
            ((R : ℂ) / deriv u (v ((R : ℂ) * ζ))) ^ 2
        = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
            (H (v ((R : ℂ) * ζ)) / (v ((R : ℂ) * ζ)) ^ 2 *
              ((R : ℂ) / deriv u (v ((R : ℂ) * ζ))) ^ 2) := by ring
      _ = -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (1 / ζ ^ 2) := by rw [hsq_ratio]
      _ = -(1 / (4 * (Real.pi : ℂ) ^ 2)) / ζ ^ 2 := by ring
  have hP3 : 3 ≤ (fourPoleSet w).card := by
    rw [card_fourPoleSet hw0 hw1]; decide
  obtain ⟨c, _hc_pos, hc_le, hh_eq⟩ := norm_scale_le_one_of_local_ring_embed hst hP3 W
    ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ hh_mdiff hh_inj hh_zero (fun ζ hζ ↦ by
      simpa using hh_coeff ζ hζ)
  intro z hz
  obtain ⟨huz_ball4, hvuz⟩ := hu_inv z hz
  let ζ : ℂ := u z / (R : ℂ)
  have hζ_norm : ‖ζ‖ < 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    have h1 : ‖u z‖ < ρ / 4 := mem_ball_zero_iff.mp huz_ball4
    rw [div_lt_iff₀ hR_pos]; simp only [R]; linarith
  have hζ_ball1 : ζ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith
  have hcζ_half : c * ζ ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖c‖ * ‖ζ‖ ≤ 1 * ‖ζ‖ := mul_le_mul_of_nonneg_right hc_le (norm_nonneg ζ)
      _ = ‖ζ‖ := one_mul _
      _ < 1 / 2 := hζ_norm
  refine ⟨c * ζ, hcζ_half, ?_⟩
  rw [← hh_eq ζ hζ_ball1]
  simp only [h, ζ, mul_div_cancel₀ _ hR_ne, hvuz]

private def strebelWitnessCast {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {q₁ q₂ : QuadraticDifferential X} {P₁ P₂ : Finset X} {L : X → ℝ}
    (hq : q₁ = q₂) (hP : P₁ = P₂) (W : StrebelWitness q₁ P₁ L) :
    StrebelWitness q₂ P₂ L where
  U p := W.U ⟨p.1, hP.symm ▸ p.2⟩
  φ p := W.φ ⟨p.1, hP.symm ▸ p.2⟩
  ψ p := W.ψ ⟨p.1, hP.symm ▸ p.2⟩
  isOpen_U p := W.isOpen_U ⟨p.1, hP.symm ▸ p.2⟩
  mem_U p := W.mem_U ⟨p.1, hP.symm ▸ p.2⟩
  pairwise_disjoint := by subst hP; exact W.pairwise_disjoint
  dense_iUnion := by subst hP; exact W.dense_iUnion
  mapsTo_φ p := W.mapsTo_φ ⟨p.1, hP.symm ▸ p.2⟩
  mapsTo_ψ p := W.mapsTo_ψ ⟨p.1, hP.symm ▸ p.2⟩
  leftInvOn p := W.leftInvOn ⟨p.1, hP.symm ▸ p.2⟩
  rightInvOn p := W.rightInvOn ⟨p.1, hP.symm ▸ p.2⟩
  φ_zero p := W.φ_zero ⟨p.1, hP.symm ▸ p.2⟩
  mdiff_φ p := W.mdiff_φ ⟨p.1, hP.symm ▸ p.2⟩
  mdiff_ψ p := W.mdiff_ψ ⟨p.1, hP.symm ▸ p.2⟩
  coeff_pullback_φ p z hz := by subst hq; exact W.coeff_pullback_φ ⟨p.1, hP.symm ▸ p.2⟩ z hz

private theorem strebelWitness_cast_φ {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {q₁ q₂ : QuadraticDifferential X} {P₁ P₂ : Finset X} {L : X → ℝ}
    (hq : q₁ = q₂) (hP : P₁ = P₂) (W : StrebelWitness q₁ P₁ L)
    (p : P₂) (hp₁ : p.1 ∈ P₁) (ζ : ℂ) :
    (strebelWitnessCast hq hP W).φ p ζ = W.φ ⟨p.1, hp₁⟩ ζ :=
  rfl

private theorem exists_uniform_pole_disk_one {η M : ℝ} (hη : 0 < η) (hM : 1 ≤ M) :
    ∃ r₁ > 0, ∀ (w μ : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1)
      (W : StrebelWitness (fourPoleQuadDiff w μ) (fourPoleSet w) (fun _ ↦ 1)),
      η ≤ ‖w‖ → η ≤ ‖w - 1‖ → ‖w‖ ≤ M → ‖μ‖ ≤ M →
      ∀ z ∈ Metric.ball (1 : ℂ) r₁,
        (z : OnePoint ℂ) ∈ W.φ ⟨((1 : ℂ) : OnePoint ℂ), by simp⟩ '' Metric.ball 0 (1 / 2) := by
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := exists_uniform_pole_disk_zero hη (by linarith : 0 ≤ M + 2)
  refine ⟨r₁, hr₁_pos, fun w μ hw0 hw1 W hηw hηw1 hMw hMμ z hz ↦ ?_⟩
  let g₁ : GL (Fin 2) ℂ := mkGL2 (-1) 1 0 1 (by norm_num)
  have hg₁_coe : ∀ u : ℂ, g₁ • (u : OnePoint ℂ) = ((1 - u : ℂ) : OnePoint ℂ) := fun u ↦ by
    rw [OnePoint.smul_some_eq_ite]; simp [g₁]; ring
  have hg₁_inf : g₁ • (∞ : OnePoint ℂ) = ∞ := by
    rw [OnePoint.smul_infty_eq_ite]; simp [g₁]
  have hg₁_inv : ∀ x : OnePoint ℂ, g₁⁻¹ • x = g₁ • x := fun x ↦ by
    rw [inv_smul_eq_iff]
    induction x using OnePoint.rec with
    | infty => simp [hg₁_inf]
    | coe u => simp [hg₁_coe]
  have hP_eq : (fourPoleSet w).map (mobiusDiffeomorph g₁).symm.toEquiv.toEmbedding =
      fourPoleSet (1 - w) := by
    ext x
    simp only [Finset.mem_map, Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk,
      mobiusDiffeomorph_symm, mobiusDiffeomorph_apply, hg₁_inv, mem_fourPoleSet]
    constructor
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [hg₁_coe, hg₁_inf]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨((1 : ℂ) : OnePoint ℂ), Or.inr (Or.inl rfl), by simp [hg₁_coe]⟩
      · exact ⟨((0 : ℂ) : OnePoint ℂ), Or.inl rfl, by simp [hg₁_coe]⟩
      · exact ⟨(w : OnePoint ℂ), Or.inr (Or.inr (Or.inl rfl)), by simp [hg₁_coe]⟩
      · exact ⟨∞, Or.inr (Or.inr (Or.inr rfl)), hg₁_inf⟩
  let W₁' := W.pullbackDiffeomorph (mobiusDiffeomorph g₁)
  have hq_eq : (fourPoleQuadDiff w μ).pullback (mobiusDiffeomorph g₁) =
      fourPoleQuadDiff (1 - w) (2 - μ) := pullback_one_sub_fourPoleQuadDiff w μ
  let W₁ : StrebelWitness (fourPoleQuadDiff (1 - w) (2 - μ)) (fourPoleSet (1 - w)) (fun _ ↦ 1) :=
    strebelWitnessCast hq_eq hP_eq W₁'
  have h1w_ne0 : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have h1w_ne1 : 1 - w ≠ 1 := fun h ↦ hw0 (by linear_combination -h)
  have h1w_ge : η ≤ ‖1 - w‖ := by rw [norm_sub_rev]; exact hηw1
  have h1w_sub1_ge : η ≤ ‖(1 - w) - 1‖ := by
    have : (1 - w) - 1 = -w := by ring
    rw [this, norm_neg]; exact hηw
  have h1w_le : ‖1 - w‖ ≤ M + 2 := by
    calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ := by rw [norm_one]
      _ ≤ M + 2 := by linarith
  have h2μ_le : ‖2 - μ‖ ≤ M + 2 := by
    calc ‖2 - μ‖ ≤ ‖(2 : ℂ)‖ + ‖μ‖ := norm_sub_le _ _
      _ = 2 + ‖μ‖ := by rw [Complex.norm_ofNat]
      _ ≤ M + 2 := by linarith
  have h1z_ball : 1 - z ∈ Metric.ball (0 : ℂ) r₁ := by
    rw [mem_ball_zero_iff, norm_sub_rev]
    exact dist_eq_norm z 1 ▸ Metric.mem_ball.mp hz
  obtain ⟨ζ, hζ, hW₁_eq⟩ := hr₁ (1 - w) (2 - μ) h1w_ne0 h1w_ne1 W₁
    h1w_ge h1w_sub1_ge h1w_le h2μ_le (1 - z) h1z_ball
  have hφ_cast : W₁.φ ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ ζ =
      (mobiusDiffeomorph g₁).symm (W.φ ⟨((1 : ℂ) : OnePoint ℂ), by simp⟩ ζ) := by
    have hmem0 : ((0 : ℂ) : OnePoint ℂ) ∈
        (fourPoleSet w).map (mobiusDiffeomorph g₁).symm.toEquiv.toEmbedding := by
      rw [hP_eq]; simp
    have hcast : W₁.φ ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ ζ =
        W₁'.φ ⟨((0 : ℂ) : OnePoint ℂ), hmem0⟩ ζ :=
      strebelWitness_cast_φ hq_eq hP_eq W₁' _ hmem0 ζ
    rw [hcast]
    have hg0 : mobiusDiffeomorph g₁ ((0 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
      simp [mobiusDiffeomorph_apply, hg₁_coe]
    change (mobiusDiffeomorph g₁).symm
      (W.φ ⟨mobiusDiffeomorph g₁ ((0 : ℂ) : OnePoint ℂ), _⟩ ζ) = _
    congr 1; congr 1; exact Subtype.ext hg0
  refine ⟨ζ, hζ, ?_⟩
  rw [hφ_cast] at hW₁_eq
  have happ := congrArg (mobiusDiffeomorph g₁) hW₁_eq
  simp only [Diffeomorph.apply_symm_apply, mobiusDiffeomorph_apply, hg₁_coe,
    sub_sub_cancel] at happ
  exact happ

private theorem pullback_klein_fourPoleQuadDiff {w μ : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (W : StrebelWitness (fourPoleQuadDiff w μ) (fourPoleSet w) (fun _ ↦ 1))
    {k : GL (Fin 2) ℂ}
    (hk_coe : ∀ u : ℂ, k • (u : OnePoint ℂ) =
      if u - 1 = 0 then ∞ else (((u - w) / (u - 1) : ℂ) : OnePoint ℂ))
    (hP_k : (fourPoleSet w).map (mobiusDiffeomorph k).symm.toEquiv.toEmbedding = fourPoleSet w) :
    (fourPoleQuadDiff w μ).pullback (mobiusDiffeomorph k) = fourPoleQuadDiff w μ := by
  have hst_k : ((fourPoleQuadDiff w μ).pullback (mobiusDiffeomorph k)).IsStrebelOn
      (fourPoleSet w) (fun _ ↦ 1) := by
    have hst : (fourPoleQuadDiff w μ).IsStrebelOn (fourPoleSet w) (fun _ ↦ 1) :=
      ⟨meromorphicAt_fourPoleQuadDiff w μ,
        fun x hx ↦ holomorphicAt_fourPoleQuadDiff_of_notMem w μ hx,
        fun p hp ↦ isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ hp,
        fun p hp ↦ fourPoleQuadDiff_apply_eq_zero hp,
        ⟨W.U, W.φ, W.ψ, fun p ↦ ⟨W.isOpen_U p, W.mem_U p⟩, W.pairwise_disjoint, W.dense_iUnion,
          fun p ↦ ⟨W.mapsTo_φ p, W.mapsTo_ψ p, W.leftInvOn p, W.rightInvOn p, W.φ_zero p,
            W.mdiff_φ p, W.mdiff_ψ p, W.coeff_pullback_φ p⟩⟩⟩
    have hst_k' := hst.pullback_diffeomorph (mobiusDiffeomorph k)
    rwa [hP_k] at hst_k'
  obtain ⟨μ', hμ'_eq, _⟩ := existsUnique_fourPoleQuadDiff hw0 hw1 hst_k.meromorphicAt
    (fun x hx ↦ hst_k.holomorphicAt_of_notMem hx) (fun p hp ↦ hst_k.isStrebelRingPole hp)
    (fun p hp ↦ hst_k.apply_eq_zero hp)
  have hμ_eq : μ' = μ := by
    obtain ⟨z, hz0, hz1, hzw⟩ : ∃ z : ℂ, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ w := by
      by_cases hw2 : w = 2
      · refine ⟨3, by norm_num, by norm_num, by rw [hw2]; norm_num⟩
      · refine ⟨2, by norm_num, by norm_num, fun h ↦ hw2 h.symm⟩
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
    have hkz : mobiusDiffeomorph k (z : OnePoint ℂ) =
        (((z - w) / (z - 1) : ℂ) : OnePoint ℂ) := by
      simp [mobiusDiffeomorph_apply, hk_coe, hz1']
    have hpb := (fourPoleQuadDiff w μ).coeff_pullback
      (IsManifold.chart_mem_maximalAtlas (z : OnePoint ℂ))
      (IsManifold.chart_mem_maximalAtlas (((z - w) / (z - 1) : ℂ) : OnePoint ℂ))
      (mem_chart_source ℂ _) (by rw [hkz]; exact mem_chart_source ℂ _)
      ((mobiusDiffeomorph k).contMDiff.mdifferentiable (by simp) _)
    rw [OnePoint.chartAt_coe, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
      hkz, OnePoint.affineChart_coe, hμ'_eq] at hpb
    have hloc : ((affineChart ∘ mobiusDiffeomorph k) ∘ affineChart.symm) =ᶠ[𝓝 z]
        fun t : ℂ ↦ (t - w) / (t - 1) := by
      filter_upwards [(isOpen_ne (x := (1 : ℂ))).mem_nhds hz1] with t ht
      simp only [Function.comp_def, OnePoint.affineChart_symm_apply, mobiusDiffeomorph_apply,
        hk_coe, sub_ne_zero.mpr ht, ↓reduceIte, OnePoint.affineChart_coe]
    have hhd : HasDerivAt (fun t : ℂ ↦ (t - w) / (t - 1)) ((w - 1) / (z - 1) ^ 2) z := by
      have h1 := ((hasDerivAt_id z).sub_const w).div ((hasDerivAt_id z).sub_const 1) hz1'
      refine h1.congr_deriv ?_; simp only [id_eq]; ring
    rw [hloc.deriv_eq, hhd.deriv, coeff_fourPoleQuadDiff_affineChart,
      coeff_fourPoleQuadDiff_affineChart] at hpb
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
    have hpi : (4 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hu1 : (z - w) / (z - 1) - 1 = (1 - w) / (z - 1) := by field_simp [hz1']; ring
    have huw : (z - w) / (z - 1) - w = z * (1 - w) / (z - 1) := by field_simp [hz1']; ring
    have hrhs : (fourPoleNumerator w μ).eval ((z - w) / (z - 1)) /
        (((z - w) / (z - 1)) ^ 2 * ((z - w) / (z - 1) - 1) ^ 2 *
          ((z - w) / (z - 1) - w) ^ 2) * ((w - 1) / (z - 1) ^ 2) ^ 2 =
        (fourPoleNumerator w μ).eval z / (z ^ 2 * (z - 1) ^ 2 * (z - w) ^ 2) := by
      simp only [fourPoleNumerator_def, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_ofNat]
      rw [hu1, huw]
      field_simp [hz0, hz1', hzw', h1w]
      ring
    have hc_ne : -(1 / (4 * (Real.pi : ℂ) ^ 2)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero one_ne_zero hpi)
    have hden_ne : z ^ 2 * (z - 1) ^ 2 * (z - w) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz0) (pow_ne_zero 2 hz1')) (pow_ne_zero 2 hzw')
    have hpb' : -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        ((fourPoleNumerator w μ').eval z / (z ^ 2 * (z - 1) ^ 2 * (z - w) ^ 2)) =
        -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        ((fourPoleNumerator w μ).eval z / (z ^ 2 * (z - 1) ^ 2 * (z - w) ^ 2)) := by
      calc -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
              ((fourPoleNumerator w μ').eval z / (z ^ 2 * (z - 1) ^ 2 * (z - w) ^ 2))
          = -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (fourPoleNumerator w μ').eval z /
              (z ^ 2 * (z - 1) ^ 2 * (z - w) ^ 2) := by ring
        _ = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
              ((fourPoleNumerator w μ).eval ((z - w) / (z - 1)) /
                (((z - w) / (z - 1)) ^ 2 * ((z - w) / (z - 1) - 1) ^ 2 *
                  ((z - w) / (z - 1) - w) ^ 2) * ((w - 1) / (z - 1) ^ 2) ^ 2) := by
            rw [hpb]; ring
        _ = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
              ((fourPoleNumerator w μ).eval z / (z ^ 2 * (z - 1) ^ 2 * (z - w) ^ 2)) := by
            rw [hrhs]
    have heval_eq : (fourPoleNumerator w μ').eval z = (fourPoleNumerator w μ).eval z :=
      (div_left_inj₀ hden_ne).mp (mul_left_cancel₀ hc_ne hpb')
    simp only [fourPoleNumerator_def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_ofNat] at heval_eq
    have hdiff : (μ' - μ) * (z * (z - 1) * (z - w)) = 0 := by linear_combination heval_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right
      (mul_ne_zero (mul_ne_zero hz0 hz1') hzw'))
  rw [hμ'_eq, hμ_eq]

private theorem exists_uniform_pole_disk_w {η M : ℝ} (hη : 0 < η) (hM : 1 ≤ M) :
    ∃ r_w > 0, ∀ (w μ : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1)
      (W : StrebelWitness (fourPoleQuadDiff w μ) (fourPoleSet w) (fun _ ↦ 1)),
      η ≤ ‖w‖ → η ≤ ‖w - 1‖ → ‖w‖ ≤ M → ‖μ‖ ≤ M →
      ∀ u ∈ Metric.ball w r_w,
        (u : OnePoint ℂ) ∈ W.φ ⟨(w : OnePoint ℂ), by simp⟩ '' Metric.ball 0 (1 / 2) := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_uniform_pole_disk_zero hη (by linarith : 0 ≤ M)
  let r_w : ℝ := min (η / 2) (r₀ * η / 2)
  refine ⟨r_w, lt_min (half_pos hη) (by positivity), fun w μ hw0 hw1 W hηw hηw1 hMw hMμ u hu ↦ ?_⟩
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have hd : (1 : ℂ) * (-1) - (-w) * 1 ≠ 0 := by
    rw [show (1 : ℂ) * (-1) - (-w) * 1 = w - 1 by ring]; exact hw1'
  let k : GL (Fin 2) ℂ := mkGL2 1 (-w) 1 (-1) hd
  have hk_coe : ∀ v : ℂ, k • (v : OnePoint ℂ) =
      if v - 1 = 0 then ∞ else (((v - w) / (v - 1) : ℂ) : OnePoint ℂ) := fun v ↦ by
    rw [OnePoint.smul_some_eq_ite]; simp [k, ← sub_eq_add_neg]
  have hk_inf : k • (∞ : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    rw [OnePoint.smul_infty_eq_ite]; simp [k]
  have hk_inv : ∀ x : OnePoint ℂ, k⁻¹ • x = k • x := fun x ↦ by
    rw [inv_smul_eq_iff]
    induction x using OnePoint.rec with
    | infty => simp [hk_inf, hk_coe]
    | coe v =>
      by_cases hv1 : v - 1 = 0
      · have hv : v = 1 := sub_eq_zero.mp hv1
        subst hv; simp [hk_coe, hk_inf]
      · simp only [hk_coe, hv1, ↓reduceIte]
        have hsub : (v - w) / (v - 1) - 1 = (1 - w) / (v - 1) := by field_simp [hv1]; ring
        have hne : (v - w) / (v - 1) - 1 ≠ 0 := by
          rw [hsub]; exact div_ne_zero (sub_ne_zero.mpr hw1.symm) hv1
        simp only [hne, ↓reduceIte, OnePoint.coe_eq_coe]
        field_simp [hv1, sub_ne_zero.mpr hw1.symm]; ring
  have hP_k : (fourPoleSet w).map (mobiusDiffeomorph k).symm.toEquiv.toEmbedding =
      fourPoleSet w := by
    ext x
    simp only [Finset.mem_map, Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk,
      mobiusDiffeomorph_symm, mobiusDiffeomorph_apply, hk_inv, mem_fourPoleSet]
    constructor
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [hk_coe, hk_inf, hw1']
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨(w : OnePoint ℂ), Or.inr (Or.inr (Or.inl rfl)), by simp [hk_coe, hw1']⟩
      · exact ⟨∞, Or.inr (Or.inr (Or.inr rfl)), hk_inf⟩
      · exact ⟨((0 : ℂ) : OnePoint ℂ), Or.inl rfl, by simp [hk_coe]⟩
      · exact ⟨((1 : ℂ) : OnePoint ℂ), Or.inr (Or.inl rfl), by simp [hk_coe]⟩
  have hq_k := pullback_klein_fourPoleQuadDiff hw0 hw1 W hk_coe hP_k
  let Wk' := W.pullbackDiffeomorph (mobiusDiffeomorph k)
  let Wk : StrebelWitness (fourPoleQuadDiff w μ) (fourPoleSet w) (fun _ ↦ 1) :=
    strebelWitnessCast hq_k hP_k Wk'
  have huw : ‖u - w‖ < r_w := dist_eq_norm u w ▸ Metric.mem_ball.mp hu
  have hu1_ge : η / 2 ≤ ‖u - 1‖ := by
    have htri := norm_sub_norm_le (w - 1) (w - u)
    have hsub : (w - 1) - (w - u) = u - 1 := by ring
    rw [hsub, norm_sub_rev w u] at htri
    have : ‖u - w‖ < η / 2 := huw.trans_le (min_le_left _ _)
    linarith
  have hu1_ne : u - 1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu1_ge; linarith
  let z : ℂ := (u - w) / (u - 1)
  have hz_ball : z ∈ Metric.ball (0 : ℂ) r₀ := by
    rw [mem_ball_zero_iff, norm_div]
    have hlt : ‖u - w‖ < r₀ * η / 2 := huw.trans_le (min_le_right _ _)
    calc ‖u - w‖ / ‖u - 1‖ ≤ ‖u - w‖ / (η / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hη) hu1_ge
      _ < (r₀ * η / 2) / (η / 2) := div_lt_div_of_pos_right hlt (half_pos hη)
      _ = r₀ := by field_simp [hη.ne']
  obtain ⟨ζ, hζ, hWk_eq⟩ := hr₀ w μ hw0 hw1 Wk hηw hηw1 hMw hMμ z hz_ball
  have hφ_cast : Wk.φ ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ ζ =
      (mobiusDiffeomorph k).symm (W.φ ⟨(w : OnePoint ℂ), by simp⟩ ζ) := by
    have hmem0 : ((0 : ℂ) : OnePoint ℂ) ∈
        (fourPoleSet w).map (mobiusDiffeomorph k).symm.toEquiv.toEmbedding := by
      rw [hP_k]; simp
    have hcast : Wk.φ ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ ζ =
        Wk'.φ ⟨((0 : ℂ) : OnePoint ℂ), hmem0⟩ ζ :=
      strebelWitness_cast_φ hq_k hP_k Wk' _ hmem0 ζ
    rw [hcast]
    have hg0 : mobiusDiffeomorph k ((0 : ℂ) : OnePoint ℂ) = (w : OnePoint ℂ) := by
      simp [mobiusDiffeomorph_apply, hk_coe]
    change (mobiusDiffeomorph k).symm
      (W.φ ⟨mobiusDiffeomorph k ((0 : ℂ) : OnePoint ℂ), _⟩ ζ) = _
    congr 1; congr 1; exact Subtype.ext hg0
  refine ⟨ζ, hζ, ?_⟩
  rw [hφ_cast] at hWk_eq
  have happ := congrArg (mobiusDiffeomorph k) hWk_eq
  simp only [Diffeomorph.apply_symm_apply, mobiusDiffeomorph_apply] at happ
  have hkz_eq : k • (z : OnePoint ℂ) = (u : OnePoint ℂ) := by
    have hkz_u : k • (u : OnePoint ℂ) = (z : OnePoint ℂ) := by
      simp [hk_coe, hu1_ne, z]
    rw [← hkz_u, ← hk_inv, inv_smul_smul]
  rwa [hkz_eq] at happ

private theorem exists_uniform_pole_disk_infty {η M : ℝ} (hη : 0 < η) (hM : 1 ≤ M) :
    ∃ r_inf > 0, ∀ (w μ : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1)
      (W : StrebelWitness (fourPoleQuadDiff w μ) (fourPoleSet w) (fun _ ↦ 1)),
      η ≤ ‖w‖ → η ≤ ‖w - 1‖ → ‖w‖ ≤ M → ‖μ‖ ≤ M →
      ∀ z ∈ Metric.ball (0 : ℂ) r_inf,
        invChart.symm z ∈ W.φ ⟨∞, by simp⟩ '' Metric.ball 0 (1 / 2) := by
  let η' : ℝ := min (1 / M) (η / M)
  let M' : ℝ := max (1 / η) (M / η)
  have hη'_pos : 0 < η' := lt_min (by positivity) (by positivity)
  have hM'_nonneg : 0 ≤ M' := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨r_inf, hr_inf_pos, hr_inf⟩ := exists_uniform_pole_disk_zero hη'_pos hM'_nonneg
  refine ⟨r_inf, hr_inf_pos, fun w μ hw0 hw1 W hηw hηw1 hMw hMμ z hz ↦ ?_⟩
  let g_inf : GL (Fin 2) ℂ := mkGL2 0 1 1 0 (by norm_num)
  have hginf_coe : ∀ u : ℂ, g_inf • (u : OnePoint ℂ) =
      if u = 0 then ∞ else ((u⁻¹ : ℂ) : OnePoint ℂ) := fun u ↦ by
    rw [OnePoint.smul_some_eq_ite]; simp [g_inf]
  have hginf_inf : g_inf • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [OnePoint.smul_infty_eq_ite]; simp [g_inf]
  have hginf_inv : ∀ x : OnePoint ℂ, g_inf⁻¹ • x = g_inf • x := fun x ↦ by
    rw [inv_smul_eq_iff]
    induction x using OnePoint.rec with
    | infty => simp [hginf_inf, hginf_coe]
    | coe u =>
      by_cases hu0 : u = 0
      · subst hu0; simp [hginf_coe, hginf_inf]
      · simp [hginf_coe, hu0]
  have hP_eq : (fourPoleSet w).map (mobiusDiffeomorph g_inf).symm.toEquiv.toEmbedding =
      fourPoleSet w⁻¹ := by
    ext x
    simp only [Finset.mem_map, Diffeomorph.coe_toEquiv, Function.Embedding.coeFn_mk,
      mobiusDiffeomorph_symm, mobiusDiffeomorph_apply, hginf_inv, mem_fourPoleSet]
    constructor
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [hginf_coe, hginf_inf, hw0]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨∞, Or.inr (Or.inr (Or.inr rfl)), hginf_inf⟩
      · exact ⟨((1 : ℂ) : OnePoint ℂ), Or.inr (Or.inl rfl), by simp [hginf_coe]⟩
      · exact ⟨(w : OnePoint ℂ), Or.inr (Or.inr (Or.inl rfl)), by simp [hginf_coe, hw0]⟩
      · exact ⟨((0 : ℂ) : OnePoint ℂ), Or.inl rfl, by simp [hginf_coe]⟩
  let Winf' := W.pullbackDiffeomorph (mobiusDiffeomorph g_inf)
  have hq_eq : (fourPoleQuadDiff w μ).pullback (mobiusDiffeomorph g_inf) =
      fourPoleQuadDiff w⁻¹ (μ / w) := pullback_inv_fourPoleQuadDiff hw0 μ
  let Winf : StrebelWitness (fourPoleQuadDiff w⁻¹ (μ / w)) (fourPoleSet w⁻¹) (fun _ ↦ 1) :=
    strebelWitnessCast hq_eq hP_eq Winf'
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hwinv_ge : η' ≤ ‖w⁻¹‖ := by
    rw [norm_inv]
    exact (min_le_left _ _).trans (one_div_le_one_div_of_le hw_pos hMw |>.trans_eq (one_div _))
  have hwinv_sub1_ge : η' ≤ ‖w⁻¹ - 1‖ := by
    have heq : w⁻¹ - 1 = (1 - w) / w := by field_simp [hw0]
    rw [heq, norm_div, norm_sub_rev]
    exact (min_le_right _ _).trans (div_le_div₀ (norm_nonneg _) hηw1 hw_pos hMw)
  have hwinv_le : ‖w⁻¹‖ ≤ M' := by
    rw [norm_inv]
    exact (inv_anti₀ hη hηw).trans ((one_div η).symm ▸ le_max_left _ _)
  have hμw_le : ‖μ / w‖ ≤ M' := by
    rw [norm_div]
    exact (div_le_div₀ (by linarith) hMμ hη hηw).trans (le_max_right _ _)
  obtain ⟨ζ, hζ, hWinf_eq⟩ := hr_inf w⁻¹ (μ / w) (inv_ne_zero hw0) (inv_ne_one.mpr hw1) Winf
    hwinv_ge hwinv_sub1_ge hwinv_le hμw_le z hz
  have hφ_cast : Winf.φ ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ ζ =
      (mobiusDiffeomorph g_inf).symm (W.φ ⟨∞, by simp⟩ ζ) := by
    have hmem0 : ((0 : ℂ) : OnePoint ℂ) ∈
        (fourPoleSet w).map (mobiusDiffeomorph g_inf).symm.toEquiv.toEmbedding := by
      rw [hP_eq]; simp
    have hcast : Winf.φ ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ ζ =
        Winf'.φ ⟨((0 : ℂ) : OnePoint ℂ), hmem0⟩ ζ :=
      strebelWitness_cast_φ hq_eq hP_eq Winf' _ hmem0 ζ
    rw [hcast]
    have hg0 : mobiusDiffeomorph g_inf ((0 : ℂ) : OnePoint ℂ) = ∞ := by
      simp [mobiusDiffeomorph_apply, hginf_coe]
    change (mobiusDiffeomorph g_inf).symm
      (W.φ ⟨mobiusDiffeomorph g_inf ((0 : ℂ) : OnePoint ℂ), _⟩ ζ) = _
    congr 1; congr 1; exact Subtype.ext hg0
  refine ⟨ζ, hζ, ?_⟩
  rw [hφ_cast] at hWinf_eq
  have happ := congrArg (mobiusDiffeomorph g_inf) hWinf_eq
  simp only [Diffeomorph.apply_symm_apply, mobiusDiffeomorph_apply, hginf_coe] at happ
  have hsymm : invChart.symm z = if z = 0 then ∞ else ((z⁻¹ : ℂ) : OnePoint ℂ) := by
    by_cases hz0 : z = 0
    · subst hz0; simp [OnePoint.invChart_symm_zero]
    · simp [hz0, OnePoint.invChart_symm_of_ne_zero hz0]
  rwa [← hsymm] at happ

/-- Uniform Euclidean/spherical disks around all four poles `{0, 1, w, ∞}` covered by
`W.φ p '' Metric.ball 0 (1 / 2)` for bounded parameters `(w, μ)` bounded away from `0` and `1`. -/
theorem exists_uniform_fourPole_disks {η M : ℝ} (hη : 0 < η) (hM : 1 ≤ M) :
    ∃ r > 0, ∀ (w μ : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1)
      (W : StrebelWitness (fourPoleQuadDiff w μ) (fourPoleSet w) (fun _ ↦ 1)),
      η ≤ ‖w‖ → η ≤ ‖w - 1‖ → ‖w‖ ≤ M → ‖μ‖ ≤ M →
      (∀ z ∈ Metric.ball (0 : ℂ) r,
        (z : OnePoint ℂ) ∈ W.φ ⟨((0 : ℂ) : OnePoint ℂ), by simp⟩ '' Metric.ball 0 (1 / 2)) ∧
      (∀ z ∈ Metric.ball (1 : ℂ) r,
        (z : OnePoint ℂ) ∈ W.φ ⟨((1 : ℂ) : OnePoint ℂ), by simp⟩ '' Metric.ball 0 (1 / 2)) ∧
      (∀ z ∈ Metric.ball w r,
        (z : OnePoint ℂ) ∈ W.φ ⟨(w : OnePoint ℂ), by simp⟩ '' Metric.ball 0 (1 / 2)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r,
        invChart.symm z ∈ W.φ ⟨∞, by simp⟩ '' Metric.ball 0 (1 / 2)) := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_uniform_pole_disk_zero hη (by linarith : 0 ≤ M)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := exists_uniform_pole_disk_one hη hM
  obtain ⟨r_w, hr_w_pos, hr_w⟩ := exists_uniform_pole_disk_w hη hM
  obtain ⟨r_inf, hr_inf_pos, hr_inf⟩ := exists_uniform_pole_disk_infty hη hM
  refine ⟨min (min r₀ r₁) (min r_w r_inf),
    lt_min (lt_min hr₀_pos hr₁_pos) (lt_min hr_w_pos hr_inf_pos),
    fun w μ hw0 hw1 W hηw hηw1 hMw hMμ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun z hz ↦ hr₀ w μ hw0 hw1 W hηw hηw1 hMw hMμ z
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)
  · exact fun z hz ↦ hr₁ w μ hw0 hw1 W hηw hηw1 hMw hMμ z
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz)
  · exact fun z hz ↦ hr_w w μ hw0 hw1 W hηw hηw1 hMw hMμ z
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)
  · exact fun z hz ↦ hr_inf w μ hw0 hw1 W hηw hηw1 hMw hMμ z
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)

end UniformPoleDisks

/-! ### 4. `S₃` Normalization of Legendre Four-Pole Parameters -/

section S3Normalization

/-- Any Legendre parameter `(w, μ)` (`w ∉ {0, 1}`) is Möbius-equivalent (via `z ↦ z⁻¹` and
`z ↦ 1 - z`) to a Legendre parameter `(w', μ')` satisfying `‖w'‖ ≤ 1` and `1 / 2 ≤ ‖w' - 1‖`. -/
theorem exists_s3_normalized_rep {w μ : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    ∃ w' μ' : ℂ, w' ≠ 0 ∧ w' ≠ 1 ∧ ‖w'‖ ≤ 1 ∧ 1 / 2 ≤ ‖w' - 1‖ ∧
      (fourPoleQuadDiff w μ).IsMobiusEquiv (fourPoleQuadDiff w' μ') := by
  have hstep1 : ∃ w₁ μ₁ : ℂ, w₁ ≠ 0 ∧ w₁ ≠ 1 ∧ ‖w₁‖ ≤ 1 ∧
      (fourPoleQuadDiff w μ).IsMobiusEquiv (fourPoleQuadDiff w₁ μ₁) := by
    by_cases hle : ‖w‖ ≤ 1
    · exact ⟨w, μ, hw0, hw1, hle, QuadraticDifferential.IsMobiusEquiv.refl _⟩
    · push Not at hle
      refine ⟨w⁻¹, μ / w, inv_ne_zero hw0, inv_ne_one.mpr hw1, ?_,
        ⟨mkGL2 0 1 1 0 (by norm_num), (pullback_inv_fourPoleQuadDiff hw0 μ).symm⟩⟩
      rw [norm_inv]; exact (inv_le_one_of_one_le₀ hle.le)
  obtain ⟨w₁, μ₁, hw₁0, hw₁1, hw₁_le, heq₁⟩ := hstep1
  by_cases hcmp : ‖w₁‖ ≤ ‖1 - w₁‖
  · refine ⟨w₁, μ₁, hw₁0, hw₁1, hw₁_le, ?_, heq₁⟩
    have htri : (1 : ℝ) ≤ ‖w₁‖ + ‖1 - w₁‖ := by
      have h1 : (1 : ℝ) = ‖w₁ + (1 - w₁)‖ := by rw [add_sub_cancel, norm_one]
      exact h1.le.trans (norm_add_le w₁ (1 - w₁))
    rw [norm_sub_rev]; linarith
  · push Not at hcmp
    refine ⟨1 - w₁, 2 - μ₁, sub_ne_zero.mpr hw₁1.symm, fun h ↦ hw₁0 (by linear_combination -h),
      hcmp.le.trans hw₁_le, ?_,
      heq₁.trans ⟨mkGL2 (-1) 1 0 1 (by norm_num), (pullback_one_sub_fourPoleQuadDiff w₁ μ₁).symm⟩⟩
    have hsub : (1 - w₁) - 1 = -w₁ := by ring
    rw [hsub, norm_neg]
    have htri : (1 : ℝ) ≤ ‖w₁‖ + ‖1 - w₁‖ := by
      have h1 : (1 : ℝ) = ‖w₁ + (1 - w₁)‖ := by rw [add_sub_cancel, norm_one]
      exact h1.le.trans (norm_add_le w₁ (1 - w₁))
    linarith

end S3Normalization

/-! ### 5. Universal Accessory-Parameter Bound `‖μ‖ ≤ 1000000` -/

section AccessoryBound

/-- If `‖w‖ ≤ 1` and `fourPoleQuadDiff w μ` is Strebel on `fourPoleSet w`, then
`‖μ‖ ≤ 1000000`. -/
theorem norm_mu_le_of_isStrebelOn {w μ : ℂ} (hw : ‖w‖ ≤ 1)
    (hst : (fourPoleQuadDiff w μ).IsStrebelOn (fourPoleSet w) (fun _ ↦ 1)) :
    ‖μ‖ ≤ 1000000 := by
  by_contra hgt
  push Not at hgt
  have hμ_ne : μ ≠ 0 := norm_pos_iff.mp (by linarith)
  let B : Set ℂ := Metric.ball (3 : ℂ) 1
  let D : ℂ → ℂ := fun z ↦ z * (z - 1) * (z - w)
  let R : ℂ → ℂ := fun z ↦
    (z - 1) ^ 2 * (z - w) ^ 2 + z ^ 2 * (z - w) ^ 2 + z ^ 2 * (z - 1) ^ 2 - 2 * z * D z
  let c : ℂ := -(1 / (4 * (Real.pi : ℂ) ^ 2)) * μ
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc_norm : 15000 < ‖c‖ := by
    have h1 : ‖c‖ = ‖μ‖ / (4 * Real.pi ^ 2) := by
      simp only [c, norm_mul, norm_neg, norm_div, norm_one, norm_pow, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
      ring
    rw [h1, lt_div_iff₀ (by positivity)]
    nlinarith
  have hc_ne : c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hB_geom : ∀ z ∈ B,
      2 < z.re ∧ 1 < (z - 1).re ∧ 1 < (z - w).re ∧
      2 < ‖z‖ ∧ ‖z‖ < 4 ∧ 1 < ‖z - 1‖ ∧ ‖z - 1‖ < 3 ∧ 1 < ‖z - w‖ ∧ ‖z - w‖ < 5 := by
    intro z hz
    have hdist : ‖z - 3‖ < 1 := dist_eq_norm z 3 ▸ Metric.mem_ball.mp hz
    have hre3 : (z - 3).re = z.re - 3 := by simp
    have hre_diff : |z.re - 3| < 1 := by
      rw [← hre3]; exact (Complex.abs_re_le_norm (z - 3)).trans_lt hdist
    rw [abs_lt] at hre_diff
    have hz_re : 2 < z.re := by linarith
    have hz1_re : 1 < (z - 1).re := by simp; linarith
    have hzw_re : 1 < (z - w).re := by
      have hw_re : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
      simp only [Complex.sub_re]; linarith
    have hz_gt : 2 < ‖z‖ := hz_re.trans_le (Complex.re_le_norm z)
    have hz_lt : ‖z‖ < 4 := by
      have htri : ‖z‖ ≤ ‖z - 3‖ + ‖(3 : ℂ)‖ := by
        simpa using norm_add_le (z - 3) 3
      rw [Complex.norm_ofNat] at htri; linarith
    have hz1_gt : 1 < ‖z - 1‖ := hz1_re.trans_le (Complex.re_le_norm _)
    have hz1_lt : ‖z - 1‖ < 3 := by
      have htri : ‖z - 1‖ ≤ ‖z - 3‖ + ‖(2 : ℂ)‖ := by
        have : z - 1 = (z - 3) + 2 := by ring
        rw [this]; exact norm_add_le _ _
      rw [Complex.norm_ofNat] at htri; linarith
    have hzw_gt : 1 < ‖z - w‖ := hzw_re.trans_le (Complex.re_le_norm _)
    have hzw_lt : ‖z - w‖ < 5 := by
      have htri := norm_sub_le z w; linarith
    exact ⟨hz_re, hz1_re, hzw_re, hz_gt, hz_lt, hz1_gt, hz1_lt, hzw_gt, hzw_lt⟩
  have hD_bounds : ∀ z ∈ B, 2 < ‖D z‖ ∧ ‖D z‖ < 60 := fun z hz ↦ by
    obtain ⟨_, _, _, hz_gt, hz_lt, hz1_gt, hz1_lt, hzw_gt, hzw_lt⟩ := hB_geom z hz
    have h12_lo : 2 < ‖z‖ * ‖z - 1‖ := by nlinarith
    have h12_hi : ‖z‖ * ‖z - 1‖ < 12 := by nlinarith
    simp only [D, norm_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  have hR_bound : ∀ z ∈ B, ‖R z‖ < 1300 := fun z hz ↦ by
    obtain ⟨_, _, _, _, hz_lt, _, hz1_lt, _, hzw_lt⟩ := hB_geom z hz
    have hD_lt : ‖D z‖ < 60 := (hD_bounds z hz).2
    have hsq0 : ‖z‖ ^ 2 < 16 := by nlinarith [norm_nonneg z]
    have hsq1 : ‖z - 1‖ ^ 2 < 9 := by nlinarith [norm_nonneg (z - 1)]
    have hsqw : ‖z - w‖ ^ 2 < 25 := by nlinarith [norm_nonneg (z - w)]
    have h1 : ‖(z - 1) ^ 2 * (z - w) ^ 2‖ < 225 := by
      rw [norm_mul, norm_pow, norm_pow]; nlinarith [sq_nonneg ‖z - 1‖, sq_nonneg ‖z - w‖]
    have h2 : ‖z ^ 2 * (z - w) ^ 2‖ < 400 := by
      rw [norm_mul, norm_pow, norm_pow]; nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖z - w‖]
    have h3 : ‖z ^ 2 * (z - 1) ^ 2‖ < 144 := by
      rw [norm_mul, norm_pow, norm_pow]; nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖z - 1‖]
    have h4 : ‖(2 : ℂ) * z * D z‖ < 480 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]; nlinarith [norm_nonneg z, norm_nonneg (D z)]
    have htri1 := norm_sub_le
      ((z - 1) ^ 2 * (z - w) ^ 2 + z ^ 2 * (z - w) ^ 2 + z ^ 2 * (z - 1) ^ 2) (2 * z * D z)
    have htri2 := norm_add_le
      ((z - 1) ^ 2 * (z - w) ^ 2 + z ^ 2 * (z - w) ^ 2) (z ^ 2 * (z - 1) ^ 2)
    have htri3 := norm_add_le ((z - 1) ^ 2 * (z - w) ^ 2) (z ^ 2 * (z - w) ^ 2)
    simp only [R]; linarith
  have herr_lt : ∀ z ∈ B, ‖R z / (μ * D z)‖ < 1 / 2 := fun z hz ↦ by
    rw [norm_div, norm_mul]
    have hD_gt : 2 < ‖D z‖ := (hD_bounds z hz).1
    have hR_lt : ‖R z‖ < 1300 := hR_bound z hz
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hq_fac : ∀ z ∈ B,
      (fourPoleQuadDiff w μ).coeff affineChart z = c / D z * (1 + R z / (μ * D z)) := by
    intro z hz
    have hD_ne : D z ≠ 0 := norm_pos_iff.mp (by linarith [(hD_bounds z hz).1])
    rw [coeff_fourPoleQuadDiff_affineChart]
    have hnum : (fourPoleNumerator w μ).eval z = μ * D z + R z := by
      simp only [fourPoleNumerator_def, D, R, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_ofNat]
      ring
    have hden : z ^ 2 * (z - 1) ^ 2 * (z - w) ^ 2 = (D z) ^ 2 := by simp only [D]; ring
    rw [hnum, hden]
    simp only [c]
    field_simp [hD_ne, hμ_ne, hpi_ne]
  have hq_ge : ∀ z ∈ B, 100 < ‖(fourPoleQuadDiff w μ).coeff affineChart z‖ := fun z hz ↦ by
    rw [hq_fac z hz, norm_mul, norm_div]
    have hD_lt : ‖D z‖ < 60 := (hD_bounds z hz).2
    have hD_pos : 0 < ‖D z‖ := by linarith [(hD_bounds z hz).1]
    have h1_gt : 1 / 2 < ‖1 + R z / (μ * D z)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(R z / (μ * D z)))
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri
      linarith [herr_lt z hz]
    have hc_div : 250 < ‖c‖ / ‖D z‖ := by
      rw [lt_div_iff₀ hD_pos]; nlinarith
    nlinarith
  -- Construct an explicit holomorphic square root `s` of `fourPoleQuadDiff w μ` on `B`.
  let α : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log c)
  have hα_sq : α ^ 2 = c := by
    simp only [α, sq, ← Complex.exp_add]
    rw [show (1 / 2 : ℂ) * Complex.log c + (1 / 2 : ℂ) * Complex.log c = Complex.log c by ring,
      Complex.exp_log hc_ne]
  let s : ℂ → ℂ := fun z ↦
    α * Complex.exp (-(1 / 2 : ℂ) * Complex.log z) *
      Complex.exp (-(1 / 2 : ℂ) * Complex.log (z - 1)) *
      Complex.exp (-(1 / 2 : ℂ) * Complex.log (z - w)) *
      Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + R z / (μ * D z)))
  have hs_sq : ∀ z ∈ B, s z ^ 2 = (fourPoleQuadDiff w μ).coeff affineChart z := by
    intro z hz
    obtain ⟨hz_re, hz1_re, hzw_re, _, _, _, _, _, _⟩ := hB_geom z hz
    have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero (Or.inl (by linarith))
    have hz1_ne : z - 1 ≠ 0 := Complex.slitPlane_ne_zero (Or.inl (by linarith))
    have hzw_ne : z - w ≠ 0 := Complex.slitPlane_ne_zero (Or.inl (by linarith))
    have herr_re : 0 < (1 + R z / (μ * D z)).re := by
      have hre : -(R z / (μ * D z)).re ≤ ‖R z / (μ * D z)‖ := by
        simpa using Complex.re_le_norm (-(R z / (μ * D z)))
      simp only [Complex.add_re, Complex.one_re]; linarith [herr_lt z hz]
    have herr_ne : 1 + R z / (μ * D z) ≠ 0 := Complex.slitPlane_ne_zero (Or.inl herr_re)
    have hsq_neg : ∀ u : ℂ, u ≠ 0 → Complex.exp (-(1 / 2 : ℂ) * Complex.log u) ^ 2 = u⁻¹ :=
      fun u hu ↦ by
        have hadd : -(1 / 2 : ℂ) * Complex.log u + -(1 / 2 : ℂ) * Complex.log u =
            -Complex.log u := by ring
        rw [sq, ← Complex.exp_add, hadd, Complex.exp_neg, Complex.exp_log hu]
    have hsq_pos : ∀ u : ℂ, u ≠ 0 → Complex.exp ((1 / 2 : ℂ) * Complex.log u) ^ 2 = u :=
      fun u hu ↦ by
        have hadd : (1 / 2 : ℂ) * Complex.log u + (1 / 2 : ℂ) * Complex.log u =
            Complex.log u := by ring
        rw [sq, ← Complex.exp_add, hadd, Complex.exp_log hu]
    rw [hq_fac z hz]
    simp only [s, mul_pow, hα_sq, hsq_neg z hz_ne, hsq_neg (z - 1) hz1_ne, hsq_neg (z - w) hzw_ne,
      hsq_pos _ herr_ne, D]
    field_simp [hz_ne, hz1_ne, hzw_ne]
  have hs_diff : DifferentiableOn ℂ s B := by
    intro z hz
    obtain ⟨hz_re, hz1_re, hzw_re, _, _, _, _, _, _⟩ := hB_geom z hz
    have herr_slit : 1 + R z / (μ * D z) ∈ Complex.slitPlane := by
      left
      have hre : -(R z / (μ * D z)).re ≤ ‖R z / (μ * D z)‖ := by
        simpa using Complex.re_le_norm (-(R z / (μ * D z)))
      simp only [Complex.add_re, Complex.one_re]; linarith [herr_lt z hz]
    have hD_diff : DifferentiableAt ℂ D z := by fun_prop
    have hR_diff : DifferentiableAt ℂ R z := by fun_prop
    have hD_ne : D z ≠ 0 := norm_pos_iff.mp (by linarith [(hD_bounds z hz).1])
    have herr_diff : DifferentiableAt ℂ (fun u ↦ 1 + R u / (μ * D u)) z :=
      (differentiableAt_const _).add
        (hR_diff.div (hD_diff.const_mul μ) (mul_ne_zero hμ_ne hD_ne))
    have h1 : DifferentiableAt ℂ (fun u ↦ Complex.exp (-(1 / 2 : ℂ) * Complex.log u)) z :=
      Complex.differentiableAt_exp.comp z
        (((Complex.hasDerivAt_log (z := z) (Or.inl (by linarith))).differentiableAt).const_mul _)
    have h2 : DifferentiableAt ℂ (fun u ↦ Complex.exp (-(1 / 2 : ℂ) * Complex.log (u - 1))) z :=
      Complex.differentiableAt_exp.comp z
        ((((Complex.hasDerivAt_log (z := z - 1) (Or.inl (by linarith))).differentiableAt.comp z
          (differentiableAt_id.sub (differentiableAt_const _)))).const_mul _)
    have h3 : DifferentiableAt ℂ (fun u ↦ Complex.exp (-(1 / 2 : ℂ) * Complex.log (u - w))) z :=
      Complex.differentiableAt_exp.comp z
        ((((Complex.hasDerivAt_log (z := z - w) (Or.inl (by linarith))).differentiableAt.comp z
          (differentiableAt_id.sub (differentiableAt_const _)))).const_mul _)
    have h4 : DifferentiableAt ℂ
        (fun u ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + R u / (μ * D u)))) z :=
      Complex.differentiableAt_exp.comp z
        ((((Complex.hasDerivAt_log herr_slit).differentiableAt.comp z herr_diff)).const_mul _)
    exact (((((differentiableAt_const α).mul h1).mul h2).mul h3).mul h4).differentiableWithinAt
  -- Pick a closed regular trajectory starting in `ball 3 (1 / 4)` and staying in `ball 3 (3 / 4)`.
  let W : StrebelWitness (fourPoleQuadDiff w μ) (fourPoleSet w) (fun _ ↦ 1) :=
    hst.nonempty_witness.some
  have hopen_ball : IsOpen (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (3 : ℂ) (1 / 4)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  obtain ⟨x₀, ⟨z₀, hz₀_ball, rfl⟩, hx₀_U⟩ :=
    dense_iff_inter_open.mp W.dense_iUnion _ hopen_ball
      ⟨((3 : ℂ) : OnePoint ℂ), 3, Metric.mem_ball_self (by norm_num), rfl⟩
  obtain ⟨p, hp_mem⟩ := mem_iUnion.mp hx₀_U
  let ζ₀ : ℂ := W.ψ p (z₀ : OnePoint ℂ)
  have hζ₀_ball : ζ₀ ∈ Metric.ball (0 : ℂ) 1 := W.mapsTo_ψ p hp_mem
  have hz₀_B : z₀ ∈ B := Metric.ball_subset_ball (by norm_num) hz₀_ball
  have hζ₀_ne : ζ₀ ≠ 0 := by
    intro h0
    have hp_eq : (z₀ : OnePoint ℂ) = p.1 := (W.ψ_eq_zero_iff hp_mem).mp h0
    have hp_in : (z₀ : OnePoint ℂ) ∈ fourPoleSet w := hp_eq ▸ p.2
    rw [mem_fourPoleSet] at hp_in
    obtain ⟨hz_re, hz1_re, hzw_re, _, _, _, _, _, _⟩ := hB_geom z₀ hz₀_B
    rcases hp_in with h | h | h | h
    · have := OnePoint.coe_injective h; rw [this] at hz_re; simp at hz_re; linarith
    · have := OnePoint.coe_injective h; rw [this] at hz1_re; simp at hz1_re; linarith
    · have := OnePoint.coe_injective h; rw [this] at hzw_re; simp at hzw_re; linarith
    · exact OnePoint.coe_ne_infty _ h
  let γ : ℝ → OnePoint ℂ :=
    fun t ↦ W.φ p (ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))
  have harg_ball : ∀ t : ℝ,
      ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) ∈ Metric.ball 0 1 :=
    fun t ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * (t : ℂ)).re = 0 := by
        have hfac : (2 * Real.pi * Complex.I * (t : ℂ)) =
            (((2 * Real.pi * t : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [hfac, Complex.mul_I_re, Complex.ofReal_im]; norm_num
      rw [hre, Real.exp_zero, mul_one]
      exact mem_ball_zero_iff.mp hζ₀_ball
  have hγ_cont : Continuous γ := by
    refine (W.continuousOn_φ p).comp_continuous ?_ harg_ball
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hγ0 : γ 0 = (z₀ : OnePoint ℂ) := by
    simp only [γ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ζ₀]
    exact W.rightInvOn p hp_mem
  have hγ1 : γ 1 = γ 0 := by
    simp only [γ, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero]
  let η : ℝ → ℂ := fun t ↦ affineChart (γ t)
  have hη_deriv_eq : ∀ t : ℝ, γ t ∈ ((↑) : ℂ → OnePoint ℂ) '' B →
      HasDerivAt η (deriv η t) t ∧
      (fourPoleQuadDiff w μ).coeff affineChart (η t) * (deriv η t) ^ 2 = 1 := by
    intro t ⟨z, _hzB, hγz⟩
    let ζt : ℂ := ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
    have hζt_ball : ζt ∈ Metric.ball (0 : ℂ) 1 := harg_ball t
    have hζt_ne : ζt ≠ 0 := mul_ne_zero hζ₀_ne (Complex.exp_ne_zero _)
    have hφ_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (W.φ p) ζt :=
      (W.mdiff_φ p ζt hζt_ball).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hζt_ball)
    have haff_φ : DifferentiableAt ℂ (affineChart ∘ W.φ p) ζt := by
      have hchart : affineChart = chartAt ℂ (W.φ p ζt) := by
        change affineChart = chartAt ℂ (γ t)
        rw [← hγz, OnePoint.chartAt_coe]
      rw [hchart]
      exact ((mdifferentiableAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (W.φ p ζt))
        (mem_chart_source ℂ _)).comp ζt hφ_md).differentiableAt
    have hloop_d : HasDerivAt (fun u : ℂ ↦ ζ₀ * Complex.exp (2 * Real.pi * Complex.I * u))
        (2 * Real.pi * Complex.I * ζt) (t : ℂ) := by
      have h1 : HasDerivAt (fun u : ℂ ↦ 2 * Real.pi * Complex.I * u)
          (2 * Real.pi * Complex.I) (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).const_mul (2 * Real.pi * Complex.I)
      have h2' : HasDerivAt (fun u : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * u))
          (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * (2 * Real.pi * Complex.I)) (t : ℂ) :=
        (Complex.hasDerivAt_exp _).comp (t : ℂ) h1
      refine (h2'.const_mul ζ₀).congr_deriv ?_; simp only [ζt]; ring
    have hη_d : HasDerivAt η
        (deriv (affineChart ∘ W.φ p) ζt * (2 * Real.pi * Complex.I * ζt)) t := by
      have hcomp := haff_φ.hasDerivAt.comp (t : ℂ) hloop_d
      simpa [η, γ, Function.comp] using hcomp.comp_ofReal
    refine ⟨hη_d.deriv ▸ hη_d, ?_⟩
    rw [hη_d.deriv]
    have hpb := (fourPoleQuadDiff w μ).coeff_pullback refl_mem_maximalAtlas_one
      (IsManifold.chart_mem_maximalAtlas (W.φ p ζt)) (mem_univ ζt) (mem_chart_source ℂ _) hφ_md
    have hchart : chartAt ℂ (W.φ p ζt) = affineChart := by
      change chartAt ℂ (γ t) = affineChart; rw [← hγz, OnePoint.chartAt_coe]
    rw [OpenPartialHomeomorph.refl_apply, hchart] at hpb
    have hcomp_id : ((affineChart ∘ W.φ p) ∘ (OpenPartialHomeomorph.refl ℂ).symm) =
        affineChart ∘ W.φ p := rfl
    rw [hcomp_id] at hpb
    have hWpb := W.coeff_pullback_φ p ζt ⟨hζt_ball, hζt_ne⟩
    simp only [id_eq] at hpb
    rw [hWpb] at hpb
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi_ne
    have hconst : (fourPoleQuadDiff w μ).coeff affineChart (η t) *
        (deriv (affineChart ∘ W.φ p) ζt) ^ 2 = -(1 / (2 * (Real.pi : ℂ))) ^ 2 / ζt ^ 2 := by
      simpa [η, γ, ζt] using hpb.symm
    calc (fourPoleQuadDiff w μ).coeff affineChart (η t) *
            (deriv (affineChart ∘ W.φ p) ζt * (2 * Real.pi * Complex.I * ζt)) ^ 2
        = ((fourPoleQuadDiff w μ).coeff affineChart (η t) *
            (deriv (affineChart ∘ W.φ p) ζt) ^ 2) * (2 * Real.pi * Complex.I * ζt) ^ 2 := by ring
      _ = (-(1 / (2 * (Real.pi : ℂ))) ^ 2 / ζt ^ 2) * (2 * Real.pi * Complex.I * ζt) ^ 2 := by
          rw [hconst]
      _ = 1 := by
          field_simp [h2pi_ne, hζt_ne]
          rw [Complex.I_sq]; ring
  -- Show `γ t ∈ coe '' ball 3 (3 / 4)` for all `t ∈ [0, 1]` by a supremum bootstrap.
  let U₃₄ : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (3 : ℂ) (3 / 4)
  let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∀ u ∈ Set.Icc (0 : ℝ) t, γ u ∈ U₃₄}
  have h0_A : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun u hu ↦ ?_⟩
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    rw [hu0, hγ0]
    exact ⟨z₀, Metric.ball_subset_ball (by norm_num) hz₀_ball, rfl⟩
  have hA_bound : ∀ t ∈ A, ∀ u ∈ Set.Icc (0 : ℝ) t,
      γ u ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (3 : ℂ) (1 / 2) := by
    intro t ht u hu
    have hη_in_B : ∀ v ∈ Set.Icc (0 : ℝ) u, γ v ∈ ((↑) : ℂ → OnePoint ℂ) '' B := fun v hv ↦ by
      obtain ⟨z, hz, hgz⟩ := ht.2 v ⟨hv.1, hv.2.trans hu.2⟩
      exact ⟨z, Metric.ball_subset_ball (by norm_num) hz, hgz⟩
    have hspeed : ∀ v ∈ Set.Icc (0 : ℝ) u, ‖deriv η v‖ ≤ 1 / 10 := by
      intro v hv
      obtain ⟨_, heq1⟩ := hη_deriv_eq v (hη_in_B v hv)
      obtain ⟨z, hzB, hgz⟩ := hη_in_B v hv
      have hηv : η v = z := by simp [η, ← hgz]
      have hq100 : 100 < ‖(fourPoleQuadDiff w μ).coeff affineChart (η v)‖ := hηv ▸ hq_ge z hzB
      have hnorm : ‖(fourPoleQuadDiff w μ).coeff affineChart (η v)‖ * ‖deriv η v‖ ^ 2 = 1 := by
        simpa [norm_mul, norm_pow] using congrArg norm heq1
      nlinarith [norm_nonneg (deriv η v)]
    have hmvt := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv ↦ (hη_deriv_eq v (hη_in_B v hv)).1.hasDerivWithinAt) hspeed
      ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩
    have hη0 : η 0 = z₀ := by simp [η, hγ0]
    have hdist0 : ‖η 0 - 3‖ < 1 / 4 := by
      rw [hη0]; exact dist_eq_norm z₀ 3 ▸ Metric.mem_ball.mp hz₀_ball
    have hu_le1 : u ≤ 1 := hu.2.trans ht.1.2
    have hdist_u : ‖η u - 3‖ ≤ 1 / 2 := by
      have htri : ‖η u - 3‖ ≤ ‖η u - η 0‖ + ‖η 0 - 3‖ := by
        have : η u - 3 = (η u - η 0) + (η 0 - 3) := by ring
        rw [this]; exact norm_add_le _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.1), sub_zero] at hmvt
      linarith
    obtain ⟨z, _, hgz⟩ := ht.2 u hu
    have hηu : η u = z := by simp [η, ← hgz]
    exact ⟨η u, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]), by rw [hηu, hgz]⟩
  have h1_A : (1 : ℝ) ∈ A := by
    let t_sup : ℝ := sSup A
    have hbdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
    have hne : A.Nonempty := ⟨0, h0_A⟩
    have ht_ge0 : 0 ≤ t_sup := le_csSup hbdd h0_A
    have ht_le1 : t_sup ≤ 1 := csSup_le hne fun _ ht ↦ ht.1.2
    have hlt_in : ∀ u ∈ Set.Ico (0 : ℝ) t_sup,
        γ u ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (3 : ℂ) (1 / 2) := by
      intro u ⟨hu0, hult⟩
      obtain ⟨t, htA, hut⟩ := (lt_csSup_iff hbdd hne).mp hult
      exact hA_bound t htA u ⟨hu0, hut.le⟩
    have htsup_in : γ t_sup ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (3 : ℂ) (1 / 2) := by
      by_cases ht0 : t_sup = 0
      · rw [ht0, hγ0]
        exact ⟨z₀, Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by norm_num) hz₀_ball), rfl⟩
      · have ht_pos : 0 < t_sup := lt_of_le_of_ne ht_ge0 (Ne.symm ht0)
        have hcl : IsClosed (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (3 : ℂ) (1 / 2)) :=
          ((isCompact_closedBall (3 : ℂ) (1 / 2)).image OnePoint.continuous_coe).isClosed
        have hev : ∀ᶠ u in 𝓝[<] t_sup,
            γ u ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (3 : ℂ) (1 / 2) := by
          filter_upwards [Ioo_mem_nhdsLT ht_pos] with u hu
          exact hlt_in u ⟨hu.1.le, hu.2⟩
        exact hcl.mem_of_tendsto (hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
    have htsup_A : t_sup ∈ A := by
      refine ⟨⟨ht_ge0, ht_le1⟩, fun u hu ↦ ?_⟩
      by_cases hut : u = t_sup
      · rw [hut]
        obtain ⟨z, hz, hgz⟩ := htsup_in
        exact ⟨z, Metric.closedBall_subset_ball (by norm_num) hz, hgz⟩
      · obtain ⟨z, hz, hgz⟩ := hlt_in u ⟨hu.1, lt_of_le_of_ne hu.2 hut⟩
        exact ⟨z, Metric.closedBall_subset_ball (by norm_num) hz, hgz⟩
    by_contra hnot1
    have ht_lt1 : t_sup < 1 := lt_of_le_of_ne ht_le1 fun h ↦ hnot1 (h ▸ htsup_A)
    have hU₃₄_open : IsOpen U₃₄ := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    have hγ_tsup : γ t_sup ∈ U₃₄ := htsup_A.2 t_sup ⟨ht_ge0, le_rfl⟩
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp
      (hγ_cont.continuousAt.preimage_mem_nhds (hU₃₄_open.mem_nhds hγ_tsup))
    let t' : ℝ := min 1 (t_sup + ε / 2)
    have ht'_gt : t_sup < t' := lt_min ht_lt1 (by linarith)
    have ht'_A : t' ∈ A := by
      refine ⟨⟨ht_ge0.trans ht'_gt.le, min_le_left _ _⟩, fun u hu ↦ ?_⟩
      by_cases hut : u ≤ t_sup
      · exact htsup_A.2 u ⟨hu.1, hut⟩
      · push Not at hut
        refine hε ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hut)]
        have : u ≤ t_sup + ε / 2 := hu.2.trans (min_le_right _ _)
        linarith
    linarith [le_csSup hbdd ht'_A]
  -- Now `η` is `C¹` on `[0, 1]` inside `B`, `η 1 = η 0`, and `(s (η t) * deriv η t)² = 1`.
  have hγ_in_B : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ((↑) : ℂ → OnePoint ℂ) '' B := fun t ht ↦ by
    obtain ⟨z, hz, hgz⟩ := h1_A.2 t ht
    exact ⟨z, Metric.ball_subset_ball (by norm_num) hz, hgz⟩
  have hη_in_B : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t ∈ B := fun t ht ↦ by
    obtain ⟨z, hzB, hgz⟩ := hγ_in_B t ht
    simpa [η, ← hgz] using hzB
  have hprod_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (s (η t) * deriv η t) ^ 2 = 1 := fun t ht ↦ by
    rw [mul_pow, hs_sq (η t) (hη_in_B t ht)]
    exact (hη_deriv_eq t (hγ_in_B t ht)).2
  have hη_cont : ContinuousOn η (Set.Icc 0 1) := fun t ht ↦
    (hη_deriv_eq t (hγ_in_B t ht)).1.continuousAt.continuousWithinAt
  have hη'_cont : ContinuousOn (deriv η) (Set.Icc 0 1) := by
    intro t ht
    let ζt : ℂ := ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
    have hζt_ball : ζt ∈ Metric.ball (0 : ℂ) 1 := harg_ball t
    have hV_open : IsOpen (Metric.ball (0 : ℂ) 1 ∩ (W.φ p) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' B)) :=
      (W.continuousOn_φ p).isOpen_inter_preimage Metric.isOpen_ball
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
    have hζt_V : ζt ∈ Metric.ball (0 : ℂ) 1 ∩ (W.φ p) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' B) :=
      ⟨hζt_ball, Set.mem_preimage.mpr (by simpa [γ, ζt] using hγ_in_B t ht)⟩
    have haff_diffV : DifferentiableOn ℂ (affineChart ∘ W.φ p)
        (Metric.ball (0 : ℂ) 1 ∩ (W.φ p) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' B)) := by
      intro u ⟨hu_ball, hu_B⟩
      obtain ⟨zu, _, hzu⟩ := hu_B
      have hchart : affineChart = chartAt ℂ (W.φ p u) := by
        rw [← hzu, OnePoint.chartAt_coe]
      rw [hchart]
      exact ((mdifferentiableAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (W.φ p u))
        (mem_chart_source ℂ _)).comp u ((W.mdiff_φ p u hu_ball).mdifferentiableAt
          (Metric.isOpen_ball.mem_nhds hu_ball))).differentiableAt.differentiableWithinAt
    have haff_ana : AnalyticAt ℂ (affineChart ∘ W.φ p) ζt :=
      (haff_diffV.analyticOnNhd hV_open) ζt hζt_V
    have hloop_cont : Continuous
        (fun u : ℝ ↦ ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    have hev_deriv : deriv η =ᶠ[𝓝 t] fun u : ℝ ↦
        deriv (affineChart ∘ W.φ p) (ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))) *
          (2 * Real.pi * Complex.I * (ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)))) := by
      filter_upwards [hloop_cont.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hζt_V)] with u hu
      have h1 : HasDerivAt (fun v : ℂ ↦ 2 * Real.pi * Complex.I * v)
          (2 * Real.pi * Complex.I) (u : ℂ) := by
        simpa using (hasDerivAt_id (u : ℂ)).const_mul (2 * Real.pi * Complex.I)
      have h2 : HasDerivAt (fun v : ℂ ↦ ζ₀ * Complex.exp (2 * Real.pi * Complex.I * v))
          (2 * Real.pi * Complex.I *
            (ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)))) (u : ℂ) := by
        refine (((Complex.hasDerivAt_exp _).comp (u : ℂ) h1).const_mul ζ₀).congr_deriv ?_; ring
      have h3 : HasDerivAt (affineChart ∘ W.φ p)
          (deriv (affineChart ∘ W.φ p) (ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))))
          (ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))) :=
        (haff_diffV.differentiableAt (hV_open.mem_nhds hu)).hasDerivAt
      exact ((h3.comp (u : ℂ) h2).comp_ofReal).deriv
    have hcont_rhs : ContinuousAt (fun u : ℝ ↦
        deriv (affineChart ∘ W.φ p) (ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))) *
          (2 * Real.pi * Complex.I *
            (ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))))) t :=
      (ContinuousAt.comp (g := deriv (affineChart ∘ W.φ p))
        (f := fun u : ℝ ↦ ζ₀ * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)))
        haff_ana.deriv.continuousAt (hloop_cont.continuousAt (x := t))).mul
        (continuousAt_const.mul (hloop_cont.continuousAt (x := t)))
    exact (hcont_rhs.congr hev_deriv.symm).continuousWithinAt
  have hprod_cont : ContinuousOn (fun t : ℝ ↦ s (η t) * deriv η t) (Set.Icc 0 1) :=
    (hs_diff.continuousOn.comp hη_cont hη_in_B).mul hη'_cont
  -- Since `(s (η t) * deriv η t)² = 1` on connected `[0, 1]`, it is constant `σ ∈ {1, -1}`.
  let σ : ℂ := s (η 0) * deriv η 0
  have hσ_sq : σ ^ 2 = 1 := hprod_sq 0 ⟨le_rfl, zero_le_one⟩
  have hσ_ne : σ ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hσ_sq; exact zero_ne_one hσ_sq
  have hprod_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, s (η t) * deriv η t = σ := by
    have hconn : IsPreconnected (Set.Icc (0 : ℝ) 1) := isPreconnected_Icc
    have himg_conn : IsPreconnected ((fun t : ℝ ↦ s (η t) * deriv η t) '' Set.Icc 0 1) :=
      hconn.image _ hprod_cont
    have hsub_pair : (fun t : ℝ ↦ s (η t) * deriv η t) '' Set.Icc 0 1 ⊆ ({1, -1} : Set ℂ) := by
      rintro _ ⟨t, ht, rfl⟩
      have h := sq_eq_one_iff.mp (hprod_sq t ht)
      simpa using h
    have h1_ne : (1 : ℂ) ≠ -1 := by norm_num
    intro t ht
    have h0_mem : σ ∈ (fun u : ℝ ↦ s (η u) * deriv η u) '' Set.Icc 0 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have ht_mem : s (η t) * deriv η t ∈ (fun u : ℝ ↦ s (η u) * deriv η u) '' Set.Icc 0 1 :=
      ⟨t, ht, rfl⟩
    by_contra hne
    have hdisj := himg_conn ({z : ℂ | ‖z - 1‖ < 1}) ({z : ℂ | ‖z + 1‖ < 1})
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
      (isOpen_lt (continuous_id.add continuous_const).norm continuous_const)
      (fun z hz ↦ by
        rcases hsub_pair hz with rfl | rfl
        · left; simp
        · right; simp)
      (by
        rcases sq_eq_one_iff.mp hσ_sq with hσ1 | hσm1
        · exact ⟨σ, h0_mem, by simp [hσ1]⟩
        · have ht1 : s (η t) * deriv η t = 1 :=
            (sq_eq_one_iff.mp (hprod_sq t ht)).resolve_right (by rw [← hσm1]; exact hne)
          exact ⟨s (η t) * deriv η t, ht_mem, by simp [ht1]⟩)
      (by
        rcases sq_eq_one_iff.mp hσ_sq with hσ1 | hσm1
        · have htm1 : s (η t) * deriv η t = -1 :=
            (sq_eq_one_iff.mp (hprod_sq t ht)).resolve_left (by rw [← hσ1]; exact hne)
          exact ⟨s (η t) * deriv η t, ht_mem, by simp [htm1]⟩
        · exact ⟨σ, h0_mem, by simp [hσm1]⟩)
    obtain ⟨z, _, h1, h2⟩ := hdisj
    have htri : ‖(2 : ℂ)‖ ≤ ‖z - 1‖ + ‖z + 1‖ := by
      have : (2 : ℂ) = (z + 1) - (z - 1) := by ring
      rw [this]; calc ‖(z + 1) - (z - 1)‖ ≤ ‖z + 1‖ + ‖z - 1‖ := norm_sub_le _ _
        _ = ‖z - 1‖ + ‖z + 1‖ := add_comm _ _
    rw [Complex.norm_ofNat] at htri
    simp only [Set.mem_ofPred_eq] at h1 h2
    linarith
  have hint_zero : ∫ t in (0 : ℝ)..1, s (η t) * deriv η t = 0 :=
    integral_comp_deriv_eq_zero_of_convex zero_le_one Metric.isOpen_ball (convex_ball 3 1) hs_diff
      hη_in_B (fun t ht ↦ (hη_deriv_eq t (hγ_in_B t ht)).1) hη'_cont (by simp [η, hγ1])
  have hint_σ : ∫ t in (0 : ℝ)..1, s (η t) * deriv η t = σ := by
    have hcongr : ∫ t in (0 : ℝ)..1, s (η t) * deriv η t = ∫ _ in (0 : ℝ)..1, σ :=
      intervalIntegral.integral_congr fun t ht ↦
        hprod_const t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
    rw [hcongr, intervalIntegral.integral_const, sub_zero, one_smul]
  exact hσ_ne (hint_σ.symm.trans hint_zero)

end AccessoryBound

end TauCeti.RiemannSurface
