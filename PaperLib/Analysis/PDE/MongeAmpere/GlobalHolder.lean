/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.DomainGeometry
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.PDE.MongeAmpere.BoundaryHolder
import PaperLib.Analysis.PDE.MongeAmpere.GlobalBounds
import PaperLib.Analysis.PDE.MongeAmpere.SectionHeight
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
import TauCeti.Analysis.Convex.Section.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Interior Engulfing and Global `C^{1,α}` Regularity for Monge–Ampère

Combines the section-height lower bound (`SectionHeight.lean`), Caffarelli's engulfing property
(`TauCeti.exists_convexSection_subset_convexSection`), local Forzani–Maldonado tangent-growth
estimates, and the boundary `C^{1,α}` gradient estimates (`BoundaryHolder.lean`) to prove the
complete global `C^{1,α}` a priori estimate for convex `C²(Ω) ∩ C(closure Ω)` solutions of
`lam ≤ det D²u ≤ Lam` on bounded uniformly convex `C³` domains `Ω ⊆ ℝⁿ` (`n ≥ 1`).

## Main declarations

* `TauCeti.PDE.interior_gradient_holder_of_section_height`: quantitative interior gradient Hölder
  estimate with polynomial dependence on `infDist y (frontier Ω)`.
* `TauCeti.PDE.mongeAmpere_global_c1alpha_dim_ge_two`: global `L∞`, gradient, and `C^{0,α₀}`
  gradient bounds in dimensions `n ≥ 2` by patching interior and boundary estimates.
* `TauCeti.PDE.mongeAmpere_global_c1alpha_proved`: complete global `C^{1,α}` theorem for all
  `n ≥ 1`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology Metric MeasureTheory
open scoped Gradient InnerProductSpace NNReal ENNReal

/-! ### Local engulfing and tangent-growth estimates -/

/-- Reverse tangent-gap inequality deduced from section engulfing at every height up to `H / 2`. -/
private lemma reverse_gap_le_of_convexSection
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Ω : Set E} {u : E → ℝ} {x y : E} {ℓ m : E →ₗ[ℝ] ℝ} {θ H : ℝ}
    (hx : x ∈ Ω) (hθ : 1 ≤ θ)
    (hD : 0 ≤ u y - u x - ℓ (y - x))
    (hH : 2 * (u y - u x - ℓ (y - x)) < H)
    (heng : ∀ h : ℝ, u y - u x - ℓ (y - x) < h → 2 * h ≤ H →
      TauCeti.convexSection Ω u x ℓ h ⊆ TauCeti.convexSection Ω u y m (θ * h)) :
    u x - u y - m (x - y) ≤ θ * (u y - u x - ℓ (y - x)) := by
  let D : ℝ := u y - u x - ℓ (y - x)
  have hθ0 : 0 ≤ θ := le_trans zero_le_one hθ
  have hθ1 : 0 < θ + 1 := by linarith only [hθ]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := min (ε / (θ + 1)) ((H - 2 * D) / 2)
  have hδ : 0 < δ := lt_min (div_pos hε hθ1) (by dsimp only [D]; linarith only [hH])
  have hδH : 2 * (D + δ) ≤ H := by
    have h := min_le_right (ε / (θ + 1)) ((H - 2 * D) / 2)
    dsimp only [δ]
    linarith only [h]
  have hxS : x ∈ TauCeti.convexSection Ω u x ℓ (D + δ) := by
    refine TauCeti.mem_convexSection_iff.2 ⟨hx, ?_⟩
    simp only [sub_self, map_zero]
    dsimp only [D] at hδ ⊢
    linarith only [hD, hδ]
  have hs := TauCeti.mem_convexSection_iff.1
    (heng (D + δ) (by dsimp only [D]; linarith only [hδ]) hδH hxS)
  have hδε : θ * δ ≤ ε := by
    calc θ * δ ≤ (θ + 1) * δ := by nlinarith only [hδ]
      _ ≤ (θ + 1) * (ε / (θ + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hθ1.le
      _ = ε := mul_div_cancel₀ _ hθ1.ne'
  dsimp only [D] at hs hδε ⊢
  nlinarith only [hs.2, hδε]

/-- Derivative of the tangent defect along a ray, requiring differentiability only at the point. -/
private lemma hasDerivAt_defect_ray_local {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x v : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hdiff : DifferentiableAt ℝ u (x + t • v)) :
    HasDerivAt
      (fun s : ℝ ↦ u (x + s • v) - u x - ⟪∇ u x, (x + s • v) - x⟫_ℝ)
      ⟪∇ u (x + t • v) - ∇ u x, v⟫_ℝ t := by
  have hp : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hu : HasDerivAt (fun s : ℝ ↦ u (x + s • v)) ⟪∇ u (x + t • v), v⟫_ℝ t := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hp
  have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪∇ u x, v⟫_ℝ) ⟪∇ u x, v⟫_ℝ t := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const ⟪∇ u x, v⟫_ℝ
  have heq : (fun s : ℝ ↦ u (x + s • v) - u x - ⟪∇ u x, (x + s • v) - x⟫_ℝ) =
      ((fun s : ℝ ↦ u (x + s • v) - u x) - fun s : ℝ ↦ s * ⟪∇ u x, v⟫_ℝ) := by
    funext s
    simp only [Pi.sub_apply, add_sub_cancel_left, real_inner_smul_right]
  rw [heq, inner_sub_left]
  exact (hu.sub_const (u x)).sub hlin

/-- Monotonicity of the tangent-defect power quotient along rays inside `closedBall x R`. -/
private lemma monotoneOn_ray_quotient_of_local_soft {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x v : EuclideanSpace ℝ (Fin n)} {R κ : ℝ}
    (hκ : 1 ≤ κ)
    (hdiff : ∀ z ∈ closedBall x R, DifferentiableAt ℝ u z)
    (hsoft : ∀ z ∈ closedBall x R,
      u z - u x - ⟪∇ u x, z - x⟫_ℝ ≤ κ * (u x - u z - ⟪∇ u z, x - z⟫_ℝ))
    (hv : ‖v‖ ≤ R) :
    MonotoneOn
      (fun t : ℝ ↦
        (u (x + t • v) - u x - ⟪∇ u x, (x + t • v) - x⟫_ℝ) / t ^ (1 + κ⁻¹))
      (Ioc (0 : ℝ) 1) := by
  have hmem : ∀ t ∈ Ioc (0 : ℝ) 1, x + t • v ∈ closedBall x R := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht.1]
    calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ ≤ R := by simpa only [one_mul] using hv
  refine TauCeti.monotoneOn_div_rpow_of_mul_le_mul_deriv
    (f' := fun t : ℝ ↦ ⟪∇ u (x + t • v) - ∇ u x, v⟫_ℝ)
    (convex_Ioc (0 : ℝ) 1) (fun _ ht ↦ ht.1) ?_ ?_ ?_
  · intro t ht
    exact (hasDerivAt_defect_ray_local (hdiff _ (hmem t ht))).continuousAt.continuousWithinAt
  · intro t ht
    exact hasDerivAt_defect_ray_local (hdiff _ (hmem t (interior_subset ht)))
  · intro t ht
    have ht' := interior_subset ht
    have hrev :
        u x - u (x + t • v) - ⟪∇ u (x + t • v), x - (x + t • v)⟫_ℝ =
          t * ⟪∇ u (x + t • v) - ∇ u x, v⟫_ℝ -
            (u (x + t • v) - u x - ⟪∇ u x, (x + t • v) - x⟫_ℝ) := by
      simp only [show x - (x + t • v) = -(t • v) by abel,
        add_sub_cancel_left, inner_neg_right, real_inner_smul_right, inner_sub_left]
      ring
    have hs := hsoft (x + t • v) (hmem t ht')
    rw [hrev] at hs
    have hkpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
    have hdiv :
        (u (x + t • v) - u x - ⟪∇ u x, (x + t • v) - x⟫_ℝ) / κ ≤
          t * ⟪∇ u (x + t • v) - ∇ u x, v⟫_ℝ -
            (u (x + t • v) - u x - ⟪∇ u x, (x + t • v) - x⟫_ℝ) := by
      refine (div_le_iff₀ hkpos).mpr ?_
      simpa only [mul_comm] using hs
    have hscaled :
        κ⁻¹ * (u (x + t • v) - u x - ⟪∇ u x, (x + t • v) - x⟫_ℝ) ≤
          t * ⟪∇ u (x + t • v) - ∇ u x, v⟫_ℝ -
            (u (x + t • v) - u x - ⟪∇ u x, (x + t • v) - x⟫_ℝ) := by
      simpa only [div_eq_mul_inv, mul_comm] using hdiv
    nlinarith only [hscaled]

/-- Local tangent-growth bound on `closedBall x R` from Lipschitz/gradient bounds and local soft
engulfing. -/
private lemma defect_le_of_local_lip_soft {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {R κ L₀ : ℝ}
    (hR : 0 < R) (hκ : 1 ≤ κ) (hL₀ : 0 ≤ L₀)
    (hdiff : ∀ z ∈ closedBall x R, DifferentiableAt ℝ u z)
    (hu_lip : ∀ z ∈ closedBall x R, |u z - u x| ≤ L₀ * ‖z - x‖)
    (hgrad_x : ‖∇ u x‖ ≤ L₀)
    (hsoft : ∀ z ∈ closedBall x R,
      u z - u x - ⟪∇ u x, z - x⟫_ℝ ≤ κ * (u x - u z - ⟪∇ u z, x - z⟫_ℝ)) :
    ∀ z ∈ closedBall x R,
      u z - u x - ⟪∇ u x, z - x⟫_ℝ ≤ (2 * L₀ * R ^ (-κ⁻¹)) * ‖z - x‖ ^ (1 + κ⁻¹) := by
  have hkpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  intro z hz
  have hz_le : ‖z - x‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
  by_cases hzx : z = x
  · subst hzx
    simp only [sub_self, inner_zero_right, norm_zero]
    positivity
  · have hr : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    let v : EuclideanSpace ℝ (Fin n) := (R / ‖z - x‖) • (z - x)
    have hvnorm : ‖v‖ = R := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hr), div_mul_cancel₀ _ hr.ne']
    have ht : ‖z - x‖ / R ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos hr hR, (div_le_iff₀ hR).mpr (by simpa only [one_mul] using hz_le)⟩
    have hpath : x + (‖z - x‖ / R) • v = z := by
      have hscale : (‖z - x‖ / R) * (R / ‖z - x‖) = 1 := by field_simp [hR.ne', hr.ne']
      dsimp only [v]
      rw [smul_smul, hscale, one_smul]
      abel
    have hxv_mem : x + v ∈ closedBall x R := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hvnorm]
    have hmono := monotoneOn_ray_quotient_of_local_soft hκ hdiff hsoft (le_of_eq hvnorm)
    have hquot := hmono ht ⟨zero_lt_one, le_rfl⟩ ht.2
    have hquot' :
        (u z - u x - ⟪∇ u x, z - x⟫_ℝ) / (‖z - x‖ / R) ^ (1 + κ⁻¹) ≤
          u (x + v) - u x - ⟪∇ u x, (x + v) - x⟫_ℝ := by
      simpa only [hpath, one_smul, Real.one_rpow, div_one] using hquot
    have hray : u z - u x - ⟪∇ u x, z - x⟫_ℝ ≤
        (u (x + v) - u x - ⟪∇ u x, (x + v) - x⟫_ℝ) * (‖z - x‖ / R) ^ (1 + κ⁻¹) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos ht.1 (1 + κ⁻¹))).mp hquot'
    have hbd : u (x + v) - u x - ⟪∇ u x, (x + v) - x⟫_ℝ ≤ 2 * L₀ * R := by
      have h1 : u (x + v) - u x ≤ L₀ * R := by
        have hlip := hu_lip (x + v) hxv_mem
        rw [add_sub_cancel_left, hvnorm] at hlip
        exact (le_abs_self _).trans hlip
      have h2 : -⟪∇ u x, (x + v) - x⟫_ℝ ≤ L₀ * R := by
        calc -⟪∇ u x, (x + v) - x⟫_ℝ
            ≤ |⟪∇ u x, (x + v) - x⟫_ℝ| := neg_le_abs _
          _ ≤ ‖∇ u x‖ * ‖(x + v) - x‖ := abs_real_inner_le_norm _ _
          _ = ‖∇ u x‖ * R := by rw [add_sub_cancel_left, hvnorm]
          _ ≤ L₀ * R := mul_le_mul_of_nonneg_right hgrad_x hR.le
      linarith only [h1, h2]
    have hstep := hray.trans
      (mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (div_nonneg hr.le hR.le) _))
    have hpow_eq : (2 * L₀ * R) * (‖z - x‖ / R) ^ (1 + κ⁻¹) =
        (2 * L₀ * R ^ (-κ⁻¹)) * ‖z - x‖ ^ (1 + κ⁻¹) := by
      rw [Real.div_rpow hr.le hR.le, Real.rpow_add hR, Real.rpow_one, Real.rpow_neg hR.le]
      have hRinv_ne : (R ^ κ⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
      field_simp [hR.ne', hRinv_ne]
    rwa [hpow_eq] at hstep

/-- Local gradient Hölder increment from a one-sided tangent-growth bound on `closedBall x R ⊆ Ω`.
-/
private lemma norm_gradient_sub_le_of_local_tangent_growth {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {R C β : ℝ}
    (hu_conv : ConvexOn ℝ Ω u) (hu_c : ContinuousOn u (closure Ω))
    (hxΩ : x ∈ Ω) (hyΩ : y ∈ Ω) (hball_sub : closedBall x R ⊆ Ω)
    (hdx : DifferentiableAt ℝ u x) (hdy : DifferentiableAt ℝ u y)
    (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hgrowth : ∀ z ∈ closedBall x R,
      u z - u x - ⟪∇ u x, z - x⟫_ℝ ≤ C * ‖z - x‖ ^ (1 + β))
    (hy_near : ‖y - x‖ ≤ R / 2) :
    ‖∇ u y - ∇ u x‖ ≤ 2 ^ (1 + β) * C * ‖y - x‖ ^ β := by
  let v : EuclideanSpace ℝ (Fin n) := ∇ u y - ∇ u x
  let r : ℝ := ‖y - x‖
  have hr0 : 0 ≤ r := norm_nonneg _
  by_cases hv : v = 0
  · rw [show ∇ u y - ∇ u x = 0 from hv, norm_zero]
    positivity
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hrpos : 0 < r := by
    rcases hr0.lt_or_eq with h | h
    · exact h
    · exfalso
      have heq : y = x := by rwa [eq_comm, norm_eq_zero, sub_eq_zero] at h
      exact hv (by dsimp only [v]; rw [heq, sub_self])
  let w : EuclideanSpace ℝ (Fin n) := (r / ‖v‖) • v
  have hwnorm : ‖w‖ = r := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hrpos hvpos), div_mul_cancel₀ _ hvpos.ne']
  have hzx : ‖y + w - x‖ ≤ 2 * r := by
    calc ‖y + w - x‖ = ‖(y - x) + w‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖w‖ := norm_add_le _ _
      _ = 2 * r := by rw [hwnorm]; dsimp only [r]; ring
  have hzw_mem : y + w ∈ closedBall x R := by
    rw [mem_closedBall, dist_eq_norm]
    exact hzx.trans (by linarith only [hy_near])
  have h1 : ⟪∇ u y, w⟫_ℝ ≤ u (y + w) - u y := by
    have hs := le_of_convexOn_continuousOn_gradient hu_conv hu_c hyΩ hdy
      (subset_closure (hball_sub hzw_mem))
    rw [add_sub_cancel_left] at hs
    linarith only [hs]
  have h2 : u x + ⟪∇ u x, y - x⟫_ℝ ≤ u y :=
    le_of_convexOn_continuousOn_gradient hu_conv hu_c hxΩ hdx (subset_closure hyΩ)
  have h3 := hgrowth (y + w) hzw_mem
  have hsplit : ⟪∇ u x, y + w - x⟫_ℝ = ⟪∇ u x, y - x⟫_ℝ + ⟪∇ u x, w⟫_ℝ := by
    rw [show y + w - x = (y - x) + w by abel, inner_add_right]
  have hpow : ‖y + w - x‖ ^ (1 + β) ≤ (2 * r) ^ (1 + β) :=
    Real.rpow_le_rpow (norm_nonneg _) hzx (by linarith only [hβ])
  have hkey : ⟪v, w⟫_ℝ ≤ C * (2 * r) ^ (1 + β) := by
    have hv_inner : ⟪v, w⟫_ℝ = ⟪∇ u y, w⟫_ℝ - ⟪∇ u x, w⟫_ℝ := inner_sub_left _ _ _
    have hC' : C * ‖y + w - x‖ ^ (1 + β) ≤ C * (2 * r) ^ (1 + β) :=
      mul_le_mul_of_nonneg_left hpow hC
    linarith only [hv_inner, h1, h2, h3, hsplit, hC']
  have hvw : ⟪v, w⟫_ℝ = r * ‖v‖ := by
    dsimp only [w]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hvpos.ne']
  have h2r : (2 * r) ^ (1 + β) = 2 ^ (1 + β) * (r * r ^ β) := by
    rw [Real.mul_rpow (by norm_num) hr0, Real.rpow_add hrpos, Real.rpow_one]
  rw [hvw, h2r] at hkey
  have hmul : r * ‖v‖ ≤ r * (2 ^ (1 + β) * C * r ^ β) := by
    calc r * ‖v‖ ≤ C * (2 ^ (1 + β) * (r * r ^ β)) := hkey
      _ = r * (2 ^ (1 + β) * C * r ^ β) := by ring
  exact le_of_mul_le_mul_left hmul hrpos

/-- The open ball `ball y (infDist y (frontier Ω))` around any `y ∈ Ω` lies inside `Ω`. -/
private lemma ball_infDist_frontier_subset {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    ball y (Metric.infDist y (frontier Ω)) ⊆ Ω := by
  intro z hz
  by_cases hzy : z = y
  · rwa [hzy]
  have hv_ne : z - y ≠ 0 := sub_ne_zero.mpr hzy
  obtain ⟨t, ht_pos, hray_in, hray_fr⟩ := ma_ray_exit_frontier hopen hbdd hy hv_ne
  by_cases ht1 : 1 < t
  · have hmem := hray_in 1 ⟨zero_le_one, ht1⟩
    rwa [one_smul, add_sub_cancel] at hmem
  · push Not at ht1
    exfalso
    have hle : Metric.infDist y (frontier Ω) ≤ dist y (y + t • (z - y)) :=
      Metric.infDist_le_dist_of_mem hray_fr
    have hdist_eq : dist y (y + t • (z - y)) = t * dist z y := by
      rw [dist_eq_norm, show y - (y + t • (z - y)) = -(t • (z - y)) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, dist_eq_norm]
    have hz_lt : dist z y < Metric.infDist y (frontier Ω) := mem_ball.mp hz
    have hmul_le : t * dist z y ≤ 1 * dist z y :=
      mul_le_mul_of_nonneg_right ht1 dist_nonneg
    linarith only [hle, hdist_eq, hz_lt, hmul_le]

/-! ### Quantitative interior gradient Hölder estimate -/

/-- **Quantitative interior gradient Hölder estimate**: for every `y ∈ Ω` with boundary distance
`d = infDist y (frontier Ω)`, every `z ∈ Ω` within `(c_r / 2) * d ^ (4 * (n + 2))` of `y`
satisfies `‖∇ u z - ∇ u y‖ ≤ C_int * ‖z - y‖ ^ β * d ^ (-(4 * (n + 2) * β))`, with universal
constants `β ∈ (0, 1]`, `c_r > 0`, and `C_int > 0`. -/
theorem interior_gradient_holder_of_section_height {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c δ_W m_ρ M₁ M₂ M₃ D_Ω lam Lam Mφ : ℝ}
    (hn2 : 2 ≤ n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (hD_Ω : 0 < D_Ω) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ M₁)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω) :
    ∃ β c_r C_int : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < c_r ∧ 0 < C_int ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ∀ y ∈ Ω, ∀ z ∈ Ω,
          ‖z - y‖ ≤ (c_r / 2) * (Metric.infDist y (frontier Ω)) ^ (4 * (n + 2)) →
          ‖∇ u z - ∇ u y‖ ≤
            C_int * ‖z - y‖ ^ β *
              (Metric.infDist y (frontier Ω)) ^ (-(((4 * (n + 2) : ℕ) : ℝ) * β)) := by
  classical
  have hn : 0 < n := by omega
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  obtain ⟨C_eng, heng⟩ :=
    TauCeti.exists_convexSection_subset_convexSection (volume : Measure (EuclideanSpace ℝ (Fin n)))
  let lam_nn : ℝ≥0 := ⟨lam, hlam.le⟩
  let Lam_nn : ℝ≥0 := ⟨Lam, hLam.le⟩
  have hlam_nn_pos : (0 : ℝ≥0) < lam_nn := by exact_mod_cast hlam
  let θ_nn : ℝ≥0 := 1 + C_eng * Lam_nn / lam_nn
  let θ : ℝ := (θ_nn : ℝ)
  have hθ_ge1 : (1 : ℝ) ≤ θ := by
    have h1 : (1 : ℝ≥0) ≤ θ_nn := le_add_of_nonneg_right (by positivity)
    exact_mod_cast h1
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ_ge1
  let β : ℝ := θ⁻¹
  have hβ_pos : 0 < β := inv_pos.mpr hθ_pos
  have hβ_le1 : β ≤ 1 := inv_le_one_of_one_le₀ hθ_ge1
  obtain ⟨_, _, _, L₀, _, _, _, hL₀, hGlob⟩ :=
    global_barriers_and_gradient_bound hn hopen hbdd hne hconv hW hclW
      (hρ3.of_le (by norm_num)) hc hD_Ω hM₁ hLam hMφ hfr hhess hdiam hgrad_le
  obtain ⟨c_h, hc_h_pos, hsec⟩ :=
    section_height_lower_bound hn2 hopen hbdd hne hconv hW hclW hρ3 hsign hfr hhess hballW
      hc hδ_W hm_ρ hM₁ hM₂ hM₃ hD_Ω hlam hlamLam hMφ hgrad_ge hgrad_le hderiv_le hdiam
  let K_h : ℕ := 4 * (n + 2)
  let c_r : ℝ := min ((1 / 2) / D_Ω ^ (K_h - 1)) (c_h * (1 / 2) ^ K_h / (8 * (L₀ + 1)))
  have hc_r_pos : 0 < c_r := by positivity
  let C_int : ℝ := 2 ^ (1 + β) * (2 * L₀) * c_r ^ (-β)
  have hC_int_pos : 0 < C_int := by positivity
  refine ⟨β, c_r, C_int, hβ_pos, hβ_le1, hc_r_pos, hC_int_pos, ?_⟩
  intro u φ hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry y hy z hz hzy_near
  obtain ⟨_, _, hu_grad, hu_lip⟩ :=
    hGlob hu_c hu_cd hu_conv (fun x hx ↦ (hdet x hx).2) hφ_c hφ_cd hφ_b hbdry
  have hMA_both := mongeAmpereMeasure_bounds_of_det_bounds hopen hu_conv hu_cd hdet
  have hlam_ofReal : ENNReal.ofReal lam = (lam_nn : ℝ≥0∞) :=
    ENNReal.ofReal_coe_nnreal (p := lam_nn)
  have hLam_ofReal : ENNReal.ofReal Lam = (Lam_nn : ℝ≥0∞) :=
    ENNReal.ofReal_coe_nnreal (p := Lam_nn)
  have hMA_lo : (lam_nn : ℝ≥0∞) • volume.restrict Ω ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) := by
    rw [← hlam_ofReal]; exact hMA_both.1
  have hMA_hi :
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (Lam_nn : ℝ≥0∞) • volume.restrict Ω := by
    rw [← hLam_ofReal]; exact hMA_both.2
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_bounded_open_nonempty hn hopen hbdd hne
  let d : ℝ := Metric.infDist y (frontier Ω)
  have hd_pos : 0 < d := by
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen y hy
    have hle : ε ≤ d := (Metric.le_infDist hfr_ne).mpr fun w hw ↦ by
      by_contra hlt
      push Not at hlt
      have hwΩ : w ∈ Ω := hball (by rwa [mem_ball, dist_comm])
      exact hw.2 (by rwa [hopen.interior_eq])
    exact lt_of_lt_of_le hε_pos hle
  have hd_le_D : d ≤ D_Ω := by
    obtain ⟨w, hw⟩ := hfr_ne
    calc d ≤ dist y w := Metric.infDist_le_dist_of_mem hw
      _ = ‖y - w‖ := dist_eq_norm y w
      _ ≤ D_Ω := hdiam y (subset_closure hy) w (frontier_subset_closure hw)
  let H_d : ℝ := c_h * (d / 2) ^ K_h
  have hH_d_pos : 0 < H_d := by positivity
  let R_d : ℝ := min (d / 2) (H_d / (8 * (L₀ + 1)))
  have hR_d_pos : 0 < R_d := by positivity
  have hR_d_ge : c_r * d ^ K_h ≤ R_d := by
    refine le_min ?_ ?_
    · have hK_eq : K_h = (K_h - 1) + 1 := by dsimp only [K_h]; omega
      have hpow_le : d ^ (K_h - 1) ≤ D_Ω ^ (K_h - 1) :=
        pow_le_pow_left₀ hd_pos.le hd_le_D _
      calc c_r * d ^ K_h
          ≤ ((1 / 2) / D_Ω ^ (K_h - 1)) * d ^ K_h :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = ((1 / 2) / D_Ω ^ (K_h - 1)) * (d ^ (K_h - 1) * d) := by
            have hd_split : d ^ K_h = d ^ (K_h - 1) * d := by rw [← pow_succ, ← hK_eq]
            rw [hd_split]
        _ ≤ ((1 / 2) / D_Ω ^ (K_h - 1)) * (D_Ω ^ (K_h - 1) * d) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hd_pos.le) (by positivity)
        _ = d / 2 := by
            have hneD : D_Ω ^ (K_h - 1) ≠ 0 := pow_ne_zero _ hD_Ω.ne'
            field_simp [hneD]
    · calc c_r * d ^ K_h
          ≤ (c_h * (1 / 2) ^ K_h / (8 * (L₀ + 1))) * d ^ K_h :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = H_d / (8 * (L₀ + 1)) := by
            dsimp only [H_d]
            rw [show d / 2 = (1 / 2) * d by ring, mul_pow]
            ring
  have hball_sub : closedBall y R_d ⊆ Ω := fun w hw ↦ by
    refine ball_infDist_frontier_subset hopen hbdd hy ?_
    rw [mem_ball]
    have hw_le : dist w y ≤ R_d := mem_closedBall.mp hw
    have hR_le : R_d ≤ d / 2 := min_le_left _ _
    linarith only [hw_le, hR_le, hd_pos]
  have hdiff_ball : ∀ w ∈ closedBall y R_d, DifferentiableAt ℝ u w := fun w hw ↦
    (hu_cd.contDiffAt (hopen.mem_nhds (hball_sub hw))).differentiableAt (by norm_num)
  have hsupport : ∀ a ∈ Ω, ∀ b ∈ Ω,
      u a + (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u a) b -
        innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u a) a) ≤ u b := fun a ha b hb ↦ by
    have hs := le_of_convexOn_continuousOn_gradient hu_conv hu_c ha
      ((hu_cd.contDiffAt (hopen.mem_nhds ha)).differentiableAt (by norm_num)) (subset_closure hb)
    rw [← map_sub, innerₗ_apply_apply]
    exact hs
  -- Local soft engulfing on `closedBall y R_d`.
  have hsoft : ∀ w ∈ closedBall y R_d,
      u w - u y - ⟪∇ u y, w - y⟫_ℝ ≤ θ * (u y - u w - ⟪∇ u w, y - w⟫_ℝ) := by
    intro w hw
    have hwΩ : w ∈ Ω := hball_sub hw
    have hw_dist_le : dist w y ≤ d / 2 := (mem_closedBall.mp hw).trans (min_le_left _ _)
    have hw_infDist : d / 2 ≤ Metric.infDist w (frontier Ω) :=
      (Metric.le_infDist hfr_ne).mpr fun q hq ↦ by
        have h1 : d ≤ dist y q := Metric.infDist_le_dist_of_mem hq
        have h2 : dist y q ≤ dist y w + dist w q := dist_triangle y w q
        rw [dist_comm y w] at h2
        linarith only [h1, h2, hw_dist_le]
    have hHd_le_Hw : H_d ≤ c_h * (Metric.infDist w (frontier Ω)) ^ K_h :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw_infDist K_h) hc_h_pos.le
    have hsec_w_full := hsec hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry w hwΩ
    have hsec_w :
        Bornology.IsBounded
          (TauCeti.convexSection Ω u w (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u w)) H_d) ∧
        closure (TauCeti.convexSection Ω u w (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u w)) H_d) ⊆
          Ω :=
      TauCeti.isBounded_convexSection_and_closure_subset_of_le hHd_le_Hw
        ⟨hsec_w_full.2.1, hsec_w_full.2.2⟩
    let ℓ := innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u w)
    let m := innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)
    have hD : 0 ≤ u y - u w - ℓ (y - w) := by
      have hs := hsupport w hwΩ y hy
      rw [← map_sub] at hs
      linarith only [hs]
    have hgap : u y - u w - ℓ (y - w) ≤ 2 * L₀ * ‖w - y‖ := by
      have hlip := hu_lip y (subset_closure hy) w (subset_closure hwΩ)
      rw [norm_sub_rev y w] at hlip
      have hi : -⟪∇ u w, y - w⟫_ℝ ≤ L₀ * ‖w - y‖ := by
        calc -⟪∇ u w, y - w⟫_ℝ
            ≤ |⟪∇ u w, y - w⟫_ℝ| := neg_le_abs _
          _ ≤ ‖∇ u w‖ * ‖y - w‖ := abs_real_inner_le_norm _ _
          _ = ‖∇ u w‖ * ‖w - y‖ := by rw [norm_sub_rev y w]
          _ ≤ L₀ * ‖w - y‖ := mul_le_mul_of_nonneg_right (hu_grad w hwΩ) (norm_nonneg _)
      have hℓ_eq : ℓ (y - w) = ⟪∇ u w, y - w⟫_ℝ := innerₗ_apply_apply _ _
      rw [hℓ_eq]
      linarith only [hlip, hi, le_abs_self (u y - u w)]
    have hheight : 2 * (u y - u w - ℓ (y - w)) < H_d := by
      have hwn : ‖w - y‖ ≤ R_d := by simpa only [mem_closedBall, dist_eq_norm] using hw
      have hR_H : 8 * (L₀ + 1) * R_d ≤ H_d := by
        have h1 : R_d ≤ H_d / (8 * (L₀ + 1)) := min_le_right _ _
        have h2 := (le_div_iff₀ (by positivity : 0 < 8 * (L₀ + 1))).mp h1
        linarith only [h2]
      have h1 : 2 * (u y - u w - ℓ (y - w)) ≤ 4 * L₀ * R_d := by
        have h2 : 4 * L₀ * ‖w - y‖ ≤ 4 * L₀ * R_d :=
          mul_le_mul_of_nonneg_left hwn (by positivity)
        linarith only [hgap, h2]
      nlinarith only [h1, hR_H, hR_d_pos, hL₀]
    have hrev := reverse_gap_le_of_convexSection (Ω := Ω) (u := u) (x := w) (y := y)
      (ℓ := ℓ) (m := m) (θ := θ) (H := H_d) hwΩ hθ_ge1 hD hheight fun h hh hH' ↦ by
        have hloc := TauCeti.isBounded_convexSection_and_closure_subset_of_le hH' hsec_w
        have hyS : y ∈ TauCeti.convexSection Ω u w ℓ h :=
          TauCeti.mem_convexSection_iff.2 ⟨hy, by linarith only [hh]⟩
        have heng_app := heng Ω u w ℓ h lam_nn Lam_nn hopen hu_conv (hsupport w hwΩ)
          hloc.1 hloc.2 hlam_nn_pos hMA_lo hMA_hi y hyS m (hsupport y hy)
        simpa only [θ, θ_nn, NNReal.coe_add, NNReal.coe_one, NNReal.coe_div, NNReal.coe_mul]
          using heng_app
    simpa only [ℓ, m, innerₗ_apply_apply] using hrev
  have hgrowth := defect_le_of_local_lip_soft hR_d_pos hθ_ge1 hL₀.le hdiff_ball
    (fun w hw ↦ hu_lip w (subset_closure (hball_sub hw)) y (subset_closure hy))
    (hu_grad y hy) hsoft
  have hz_near_R : ‖z - y‖ ≤ R_d / 2 := by
    have h1 : (c_r / 2) * d ^ K_h = (c_r * d ^ K_h) / 2 := by ring
    linarith only [hzy_near, h1, hR_d_ge]
  have hgrad_inc := norm_gradient_sub_le_of_local_tangent_growth hu_conv hu_c hy hz hball_sub
    (hdiff_ball y (mem_closedBall_self hR_d_pos.le))
    ((hu_cd.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num))
    (by positivity) hβ_pos.le hgrowth hz_near_R
  have hRd_rpow : R_d ^ (-β) ≤ c_r ^ (-β) * d ^ (-((K_h : ℝ) * β)) := by
    have h1 : R_d ^ (-β) ≤ (c_r * d ^ K_h) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hR_d_ge (by linarith only [hβ_pos])
    have h2 : (c_r * d ^ K_h) ^ (-β) = c_r ^ (-β) * d ^ (-((K_h : ℝ) * β)) := by
      rw [Real.mul_rpow hc_r_pos.le (pow_nonneg hd_pos.le K_h),
        ← Real.rpow_natCast d K_h, ← Real.rpow_mul hd_pos.le, mul_neg]
    rwa [h2] at h1
  calc ‖∇ u z - ∇ u y‖
      ≤ 2 ^ (1 + β) * (2 * L₀ * R_d ^ (-β)) * ‖z - y‖ ^ β := hgrad_inc
    _ ≤ 2 ^ (1 + β) * (2 * L₀ * (c_r ^ (-β) * d ^ (-((K_h : ℝ) * β)))) * ‖z - y‖ ^ β := by
        have hmul1 : 2 * L₀ * R_d ^ (-β) ≤ 2 * L₀ * (c_r ^ (-β) * d ^ (-((K_h : ℝ) * β))) :=
          mul_le_mul_of_nonneg_left hRd_rpow (by positivity)
        have hmul2 : 2 ^ (1 + β) * (2 * L₀ * R_d ^ (-β)) ≤
            2 ^ (1 + β) * (2 * L₀ * (c_r ^ (-β) * d ^ (-((K_h : ℝ) * β)))) :=
          mul_le_mul_of_nonneg_left hmul1 (by positivity)
        exact mul_le_mul_of_nonneg_right hmul2 (Real.rpow_nonneg (norm_nonneg _) _)
    _ = C_int * ‖z - y‖ ^ β * d ^ (-((K_h : ℝ) * β)) := by
        dsimp only [C_int]; ring

/-! ### Global `C^{1,α}` estimate by patching interior and boundary estimates -/

/-- **Global `C^{1,α}` Monge–Ampère boundary regularity in dimension `n ≥ 2`**: patches the
interior gradient Hölder estimate (`interior_gradient_holder_of_section_height`) with the boundary
gradient Hölder estimates (`boundary_c1alpha_estimates`). -/
theorem mongeAmpere_global_c1alpha_dim_ge_two {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c δ_W m_ρ M₁ M₂ M₃ D_Ω lam Lam Mφ : ℝ}
    (hn2 : 2 ≤ n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hballW : ∀ x ∈ closure Ω, closedBall x δ_W ⊆ W)
    (hc : 0 < c) (hδ_W : 0 < δ_W) (hm_ρ : 0 < m_ρ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (hD_Ω : 0 < D_Ω) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    (hgrad_ge : ∀ x ∈ frontier Ω, m_ρ ≤ ‖∇ ρ x‖)
    (hgrad_le : ∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ M₁)
    (hderiv_le : ∀ x ∈ closure Ω, ∀ y ∈ closedBall x δ_W,
      ‖∇ ρ y‖ ≤ M₁ ∧ ‖fderiv ℝ (∇ ρ) y‖ ≤ M₂ ∧ ‖iteratedFDeriv ℝ 3 ρ y‖ ≤ M₃)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω) :
    ∃ (α₀ : ℝ≥0) (C₁ : ℝ), 0 < α₀ ∧ α₀ < 1 ∧ 0 < C₁ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, |u x| ≤ C₁ ∧ ‖∇ u x‖ ≤ C₁) ∧ HolderOnWith C₁.toNNReal α₀ (∇ u) Ω := by
  have hn : 0 < n := by omega
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  obtain ⟨_, _, C₀, L₀, _, _, hC₀, hL₀, hGlob⟩ :=
    global_barriers_and_gradient_bound hn hopen hbdd hne hconv hW hclW
      (hρ3.of_le (by norm_num)) hc hD_Ω hM₁ hLam hMφ hfr hhess hdiam hgrad_le
  obtain ⟨_, _, C_g1, C_g2, _, _, hC_g1, hC_g2, hBdry⟩ :=
    boundary_c1alpha_estimates hn2 hopen hbdd hne hconv hW hclW hρ3 hsign hfr hhess hballW
      hc hδ_W hm_ρ hM₁ hM₂ hM₃ hD_Ω hlam hlamLam hMφ hgrad_ge hgrad_le hderiv_le hdiam
  obtain ⟨β, c_r, C_int, hβ_pos, _, hc_r_pos, hC_int_pos, hInt⟩ :=
    interior_gradient_holder_of_section_height hn2 hopen hbdd hne hconv hW hclW hρ3 hsign hfr
      hhess hballW hc hδ_W hm_ρ hM₁ hM₂ hM₃ hD_Ω hlam hlamLam hMφ hgrad_ge hgrad_le hderiv_le
      hdiam
  let K_h : ℕ := 4 * (n + 2)
  have hK_ge1 : (1 : ℝ) ≤ (K_h : ℝ) := by
    have : 1 ≤ K_h := by dsimp only [K_h]; omega
    exact_mod_cast this
  let α_b : ℝ := 1 / (n + 1 : ℝ)
  have hα_b_pos : 0 < α_b := by positivity
  have hα_b_lt1 : α_b < 1 := by
    dsimp only [α_b]
    rw [div_lt_one (by positivity : (0 : ℝ) < n + 1)]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [this]
  let σ : ℝ := β / (α_b + (K_h : ℝ) * β)
  have hden_pos : 0 < α_b + (K_h : ℝ) * β := by positivity
  have hσ_pos : 0 < σ := div_pos hβ_pos hden_pos
  have hKσ_lt1 : (K_h : ℝ) * σ < 1 := by
    dsimp only [σ]
    rw [mul_div_assoc', div_lt_one hden_pos]
    linarith only [hα_b_pos]
  have hσ_lt1 : σ < 1 := by
    have h1 : σ ≤ (K_h : ℝ) * σ := by nlinarith only [hK_ge1, hσ_pos]
    linarith only [h1, hKσ_lt1]
  let α₀_val : ℝ := α_b * σ
  have hα₀_pos : 0 < α₀_val := mul_pos hα_b_pos hσ_pos
  have hα₀_lt1 : α₀_val < 1 := by nlinarith only [hα_b_pos, hα_b_lt1, hσ_pos, hσ_lt1]
  have hα₀_eq : β - (K_h : ℝ) * β * σ = α₀_val := by
    dsimp only [α₀_val, σ]
    field_simp [hden_pos.ne']
    ring
  let α₀ : ℝ≥0 := ⟨α₀_val, hα₀_pos.le⟩
  let s₀ : ℝ := min 1 ((c_r / 2) ^ (1 / (1 - (K_h : ℝ) * σ)))
  have hs₀_pos : 0 < s₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  let C_far : ℝ := 2 * L₀ / s₀ ^ α₀_val
  let C_bdry : ℝ := 2 * C_g1 + 3 ^ α_b * C_g2
  let C_hol : ℝ := max (max C_far C_int) C_bdry
  let C₁ : ℝ := max (max C₀ L₀) C_hol
  have hC_far_pos : 0 < C_far := by positivity
  have hC_hol_pos : 0 < C_hol :=
    lt_of_lt_of_le hC_far_pos ((le_max_left _ _).trans (le_max_left _ _))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hC_hol_pos (le_max_right _ _)
  refine ⟨α₀, C₁, by exact_mod_cast hα₀_pos, by exact_mod_cast hα₀_lt1, hC₁_pos, ?_⟩
  intro u φ hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry
  obtain ⟨_, hu_abs, hu_grad, _⟩ :=
    hGlob hu_c hu_cd hu_conv (fun x hx ↦ (hdet x hx).2) hφ_c hφ_cd hφ_b hbdry
  obtain ⟨_, p, _, _, _, _, hp_int, hp_bdry⟩ :=
    hBdry hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry
  have hInt_u := hInt hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_bounded_open_nonempty hn hopen hbdd hne
  have hfr_comp : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- Helper: every `w ∈ Ω` admits a nearest boundary point `x_w ∈ frontier Ω`.
  have hexists_nearest : ∀ w ∈ Ω, ∃ x_w ∈ frontier Ω,
      ‖w - x_w‖ = Metric.infDist w (frontier Ω) ∧ ball w ‖w - x_w‖ ⊆ Ω := by
    intro w hw
    have hcont : ContinuousOn (fun q ↦ dist w q) (frontier Ω) :=
      (continuous_const.dist continuous_id).continuousOn
    obtain ⟨x_w, hx_w, hmin⟩ := hfr_comp.exists_isMinOn hfr_ne hcont
    have hdist_eq : dist w x_w = Metric.infDist w (frontier Ω) :=
      le_antisymm ((Metric.le_infDist hfr_ne).mpr fun q hq ↦ hmin hq)
        (Metric.infDist_le_dist_of_mem hx_w)
    have hnorm_eq : ‖w - x_w‖ = Metric.infDist w (frontier Ω) := by
      rwa [dist_eq_norm] at hdist_eq
    refine ⟨x_w, hx_w, hnorm_eq, ?_⟩
    rw [hnorm_eq]
    exact ball_infDist_frontier_subset hopen hbdd hw
  -- Ordered Hölder bound assuming `infDist z (frontier Ω) ≤ infDist y (frontier Ω)`.
  have hhol_ordered : ∀ y ∈ Ω, ∀ z ∈ Ω,
      Metric.infDist z (frontier Ω) ≤ Metric.infDist y (frontier Ω) →
      ‖∇ u y - ∇ u z‖ ≤ C_hol * ‖y - z‖ ^ α₀_val := by
    intro y hy z hz hd_le
    let s : ℝ := ‖y - z‖
    let d_y : ℝ := Metric.infDist y (frontier Ω)
    let d_z : ℝ := Metric.infDist z (frontier Ω)
    by_cases hs0 : s = 0
    · have heq : y = z := sub_eq_zero.mp (norm_eq_zero.mp hs0)
      subst heq
      simp only [sub_self, norm_zero]
      positivity
    have hs_pos : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0)
    by_cases hfar : s₀ ≤ s
    · have h1 : ‖∇ u y - ∇ u z‖ ≤ 2 * L₀ := by
        calc ‖∇ u y - ∇ u z‖ ≤ ‖∇ u y‖ + ‖∇ u z‖ := norm_sub_le _ _
          _ ≤ L₀ + L₀ := add_le_add (hu_grad y hy) (hu_grad z hz)
          _ = 2 * L₀ := by ring
      have h2 : s₀ ^ α₀_val ≤ s ^ α₀_val :=
        Real.rpow_le_rpow hs₀_pos.le hfar hα₀_pos.le
      calc ‖∇ u y - ∇ u z‖ ≤ 2 * L₀ := h1
        _ = C_far * s₀ ^ α₀_val := by
            dsimp only [C_far]
            rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs₀_pos _).ne']
        _ ≤ C_far * s ^ α₀_val := mul_le_mul_of_nonneg_left h2 hC_far_pos.le
        _ ≤ C_hol * s ^ α₀_val :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
              (Real.rpow_nonneg hs_pos.le _)
    · push Not at hfar
      by_cases hdeep : s ^ σ ≤ d_y
      · -- Deep interior regime: `s ≤ (c_r / 2) * d_y ^ K_h`.
        have h1K_pos : 0 < 1 - (K_h : ℝ) * σ := by linarith only [hKσ_lt1]
        have hs_le_pow : s ≤ (c_r / 2) ^ (1 / (1 - (K_h : ℝ) * σ)) :=
          hfar.le.trans (min_le_right _ _)
        have hs_pow1 : s ^ (1 - (K_h : ℝ) * σ) ≤ c_r / 2 := by
          calc s ^ (1 - (K_h : ℝ) * σ)
              ≤ ((c_r / 2) ^ (1 / (1 - (K_h : ℝ) * σ))) ^ (1 - (K_h : ℝ) * σ) :=
                Real.rpow_le_rpow hs_pos.le hs_le_pow h1K_pos.le
            _ = (c_r / 2) ^ ((1 / (1 - (K_h : ℝ) * σ)) * (1 - (K_h : ℝ) * σ)) := by
                rw [← Real.rpow_mul (by positivity)]
            _ = c_r / 2 := by
                rw [one_div_mul_cancel h1K_pos.ne', Real.rpow_one]
        have hs_le_cr : s ≤ (c_r / 2) * d_y ^ K_h := by
          have hmul : s = s ^ (1 - (K_h : ℝ) * σ) * s ^ ((K_h : ℝ) * σ) := by
            rw [← Real.rpow_add hs_pos]
            have : (1 - (K_h : ℝ) * σ) + (K_h : ℝ) * σ = 1 := by ring
            rw [this, Real.rpow_one]
          have hpow_d : s ^ ((K_h : ℝ) * σ) ≤ d_y ^ K_h := by
            calc s ^ ((K_h : ℝ) * σ) = (s ^ σ) ^ (K_h : ℝ) := by
                  rw [← Real.rpow_mul hs_pos.le, mul_comm]
              _ = (s ^ σ) ^ K_h := Real.rpow_natCast _ _
              _ ≤ d_y ^ K_h := pow_le_pow_left₀ (Real.rpow_nonneg hs_pos.le _) hdeep K_h
          calc s = s ^ (1 - (K_h : ℝ) * σ) * s ^ ((K_h : ℝ) * σ) := hmul
            _ ≤ (c_r / 2) * s ^ ((K_h : ℝ) * σ) :=
                mul_le_mul_of_nonneg_right hs_pow1 (Real.rpow_nonneg hs_pos.le _)
            _ ≤ (c_r / 2) * d_y ^ K_h :=
                mul_le_mul_of_nonneg_left hpow_d (by positivity)
        have hnear : ‖z - y‖ ≤ (c_r / 2) * d_y ^ K_h := by rwa [norm_sub_rev]
        have hint := hInt_u y hy z hz hnear
        rw [norm_sub_rev z y] at hint
        have hdy_rpow : d_y ^ (-((K_h : ℝ) * β)) ≤ s ^ (-(σ * ((K_h : ℝ) * β))) := by
          calc d_y ^ (-((K_h : ℝ) * β))
              ≤ (s ^ σ) ^ (-((K_h : ℝ) * β)) :=
                Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hs_pos _) hdeep
                  (neg_nonpos.mpr (by positivity))
            _ = s ^ (-(σ * ((K_h : ℝ) * β))) := by
                rw [← Real.rpow_mul hs_pos.le, mul_neg]
        have hexp_combine : s ^ β * s ^ (-(σ * ((K_h : ℝ) * β))) = s ^ α₀_val := by
          rw [← Real.rpow_add hs_pos]
          congr 1
          linarith only [hα₀_eq]
        calc ‖∇ u y - ∇ u z‖
            ≤ C_int * s ^ β * d_y ^ (-((K_h : ℝ) * β)) := by
              simpa only [norm_sub_rev] using hint
          _ ≤ C_int * s ^ β * s ^ (-(σ * ((K_h : ℝ) * β))) :=
              mul_le_mul_of_nonneg_left hdy_rpow (by positivity)
          _ = C_int * (s ^ β * s ^ (-(σ * ((K_h : ℝ) * β)))) := by ring
          _ = C_int * s ^ α₀_val := by rw [hexp_combine]
          _ ≤ C_hol * s ^ α₀_val :=
              mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
                (Real.rpow_nonneg hs_pos.le _)
      · -- Near-boundary regime: `d_z ≤ d_y < s ^ σ`, patch via nearest boundary points.
        push Not at hdeep
        have hdz_lt : d_z < s ^ σ := lt_of_le_of_lt hd_le hdeep
        obtain ⟨x_y, hx_y, hy_dist, hy_ball⟩ := hexists_nearest y hy
        obtain ⟨x_z, hx_z, hz_dist, hz_ball⟩ := hexists_nearest z hz
        have hs_le_one : s ≤ 1 := hfar.le.trans (min_le_left _ _)
        have hs_le_sig : s ≤ s ^ σ := by
          calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
            _ ≤ s ^ σ := Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le_one hσ_lt1.le
        have hxy_xz : ‖x_y - x_z‖ ≤ 3 * s ^ σ := by
          have hsplit : x_y - x_z = (x_y - y) + ((y - z) + (z - x_z)) := by abel
          calc ‖x_y - x_z‖ ≤ ‖x_y - y‖ + ‖(y - z) + (z - x_z)‖ := by
                rw [hsplit]; exact norm_add_le _ _
            _ ≤ ‖x_y - y‖ + (‖y - z‖ + ‖z - x_z‖) := by
                linarith only [norm_add_le (y - z) (z - x_z)]
            _ = d_y + (s + d_z) := by
                rw [norm_sub_rev x_y y, hy_dist, hz_dist]
            _ ≤ 3 * s ^ σ := by linarith only [hdeep, hdz_lt, hs_le_sig]
        have hpow_comb : (s ^ σ) ^ α_b = s ^ α₀_val := by
          rw [← Real.rpow_mul hs_pos.le, mul_comm]
        have h1 : ‖∇ u y - p x_y‖ ≤ C_g1 * s ^ α₀_val := by
          calc ‖∇ u y - p x_y‖ ≤ C_g1 * ‖y - x_y‖ ^ α_b := hp_int y hy x_y hx_y hy_ball
            _ ≤ C_g1 * (s ^ σ) ^ α_b :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (norm_nonneg _) (by rw [hy_dist]; exact hdeep.le)
                    hα_b_pos.le)
                  hC_g1.le
            _ = C_g1 * s ^ α₀_val := by rw [hpow_comb]
        have h2 : ‖∇ u z - p x_z‖ ≤ C_g1 * s ^ α₀_val := by
          calc ‖∇ u z - p x_z‖ ≤ C_g1 * ‖z - x_z‖ ^ α_b := hp_int z hz x_z hx_z hz_ball
            _ ≤ C_g1 * (s ^ σ) ^ α_b :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (norm_nonneg _) (by rw [hz_dist]; exact hdz_lt.le)
                    hα_b_pos.le)
                  hC_g1.le
            _ = C_g1 * s ^ α₀_val := by rw [hpow_comb]
        have h3 : ‖p x_y - p x_z‖ ≤ (3 ^ α_b * C_g2) * s ^ α₀_val := by
          calc ‖p x_y - p x_z‖ ≤ C_g2 * ‖x_y - x_z‖ ^ α_b := hp_bdry x_y hx_y x_z hx_z
            _ ≤ C_g2 * (3 * s ^ σ) ^ α_b :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (norm_nonneg _) hxy_xz hα_b_pos.le) hC_g2.le
            _ = C_g2 * (3 ^ α_b * (s ^ σ) ^ α_b) := by
                rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hs_pos.le _)]
            _ = (3 ^ α_b * C_g2) * s ^ α₀_val := by rw [hpow_comb]; ring
        have htri : ‖∇ u y - ∇ u z‖ ≤ ‖∇ u y - p x_y‖ + ‖p x_y - p x_z‖ + ‖∇ u z - p x_z‖ := by
          have hsplit : ∇ u y - ∇ u z = (∇ u y - p x_y) + ((p x_y - p x_z) + (p x_z - ∇ u z)) := by
            abel
          calc ‖∇ u y - ∇ u z‖
              ≤ ‖∇ u y - p x_y‖ + ‖(p x_y - p x_z) + (p x_z - ∇ u z)‖ := by
                rw [hsplit]; exact norm_add_le _ _
            _ ≤ ‖∇ u y - p x_y‖ + (‖p x_y - p x_z‖ + ‖p x_z - ∇ u z‖) := by
                linarith only [norm_add_le (p x_y - p x_z) (p x_z - ∇ u z)]
            _ = ‖∇ u y - p x_y‖ + ‖p x_y - p x_z‖ + ‖∇ u z - p x_z‖ := by
                rw [norm_sub_rev (p x_z) (∇ u z)]; ring
        calc ‖∇ u y - ∇ u z‖
            ≤ C_bdry * s ^ α₀_val := by dsimp only [C_bdry]; linarith only [htri, h1, h2, h3]
          _ ≤ C_hol * s ^ α₀_val :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs_pos.le _)
  refine ⟨fun x hx ↦ ⟨(hu_abs x (subset_closure hx)).trans ((le_max_left C₀ L₀).trans
      (le_max_left _ _)), (hu_grad x hx).trans ((le_max_right C₀ L₀).trans
      (le_max_left _ _))⟩, ?_⟩
  refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal C₁ hC₁_pos.le]
  have hsym : ‖∇ u y - ∇ u z‖ ≤ C_hol * ‖y - z‖ ^ α₀_val := by
    rcases le_total (Metric.infDist z (frontier Ω)) (Metric.infDist y (frontier Ω)) with h | h
    · exact hhol_ordered y hy z hz h
    · simpa only [norm_sub_rev] using hhol_ordered z hz y hy h
  exact hsym.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (norm_nonneg _) _))

/-- **Global `C^{1,α}` Monge–Ampère boundary regularity** for all dimensions `n ≥ 1` on a bounded
uniformly convex `C³` domain `Ω ⊆ ℝⁿ`. -/
theorem mongeAmpere_global_c1alpha_proved {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c lam Lam Mφ : ℝ}
    (hn : 0 < n) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hconv : Convex ℝ Ω) (hW : IsOpen W) (hclW : closure Ω ⊆ W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) :
    ∃ (α₀ : ℝ≥0) (C₁ : ℝ), 0 < α₀ ∧ α₀ < 1 ∧ 0 < C₁ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, |u x| ≤ C₁ ∧ ‖∇ u x‖ ≤ C₁) ∧ HolderOnWith C₁.toNNReal α₀ (∇ u) Ω := by
  by_cases hn1 : n = 1
  · subst hn1
    exact mongeAmpere_global_c1alpha_dim_one hopen hbdd hne hconv hW hclW hρ3
      hc hlam hlamLam hMφ hfr hhess
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨δ_W, D_Ω, m_ρ, M₁, M₂, M₃, hδ_W, hD_Ω, hm_ρ, hM₁, hM₂, hM₃,
        hballW, hdiam, hgrad_ge, hderiv_le⟩ :=
      exists_domain_bounds hn hopen hbdd hne hW hclW hρ3 hfr
    have hgrad_le : ∀ x ∈ closure Ω, ‖∇ ρ x‖ ≤ M₁ := fun x hx ↦
      (hderiv_le x hx x (mem_closedBall_self hδ_W.le)).1
    exact mongeAmpere_global_c1alpha_dim_ge_two hn2 hopen hbdd hne hconv hW hclW hρ3
      hsign hfr hhess hballW hc hδ_W hm_ρ hM₁ hM₂ hM₃ hD_Ω hlam hlamLam hMφ
      hgrad_ge hgrad_le hderiv_le hdiam

end TauCeti.PDE
