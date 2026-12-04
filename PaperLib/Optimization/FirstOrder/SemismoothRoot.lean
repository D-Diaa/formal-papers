/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import PaperLib.Optimization.TrustRegion.ConvergenceRate

/-!
# Undamped Semismooth Newton Root-Finding and Piecewise-Polyhedral Error Bounds

Domain-agnostic infrastructure for local root-finding of nonsmooth equations `F x = 0`: ratio-free
Q-quadratic convergence (`ConvergesQQuadraticallyTo`) with guarded `Filter.limsup` equivalences,
Banach perturbation of `IsCompactUSCAt` multifunctions and Qi–Sun local Q-superlinear / Q-quadratic
semismooth Newton convergence, the piecewise-affine Robinson–Hoffman polyhedral error bound on
bounded sets, and positive plus hypothesis-sharpness examples.

## Main declarations

- `ConvergesQQuadraticallyTo`, `convergesQQuadraticallyTo_def`, `convergesQQuadraticallyTo_iff`,
  `ConvergesQQuadraticallyTo.tendsto`, `tendsto_dist_zero`, `eventually_dist_zero_imp`,
  `convergesQSuperlinearlyTo`, `convergesQLinearlyTo`, `summable_dist`, `unique_limit`,
  `convergesQQuadraticallyTo_congr`, `convergesQQuadraticallyTo_of_forall_dist_le_mul_sq`,
  `limsup_dist_div_sq_le_of_eventually_le`, `eventually_dist_le_mul_sq_of_gt_limsup`,
  `convergesQQuadraticallyTo_iff_limsup_dist_div_sq`.
- `isUnit_clm_iff_bijective`, `isUnit_clm_iff_injective`, `isUnit_clm_iff_ker_eq_bot`,
  `IsCompactUSCAt.exists_ball_isUnit_and_norm_inverse_le`, `semismoothNewtonStep`,
  `semismoothNewtonStep_def`, `semismoothNewtonIter`, `semismoothNewtonIter_def`,
  `semismoothNewtonIter_zero`, `semismoothNewtonIter_succ`, `semismoothNewtonStep_of_eq_zero`,
  `semismoothNewtonIter_eq_const_of_eq_zero`, `apply_sub_semismoothNewtonStep`,
  `norm_sub_le_of_apply_sub_eq_neg`, `norm_semismoothNewtonStep_sub_le`,
  `exists_ball_semismoothNewton_qSuperlinear`, `exists_ball_semismoothNewton_qQuadratic`,
  `exists_ball_clarkeSemismoothNewton_qSuperlinear`,
  `exists_ball_clarkeSemismoothNewton_qQuadratic`.
- `exists_piecewiseAffine_polyhedral_error_bound`, `convergesQQuadraticallyTo_dyadic_finTwo`,
  `not_convergesQQuadraticallyTo_half_pow_sq_finTwo`, `isStronglySemismoothWrtAt_mul_abs_zero`,
  `semismoothNewtonIter_mul_abs`, `not_exists_clampedRamp_error_bound_univ`,
  `not_exists_sq_error_bound_Icc`.
-/

public section

open Filter Optimization Set
open scoped Topology NNReal

namespace PaperLib.Optimization

/-! ### Section 1: Q-Quadratic Convergence and Guarded Quotient Upper Limits -/

section QQuadratic

variable {H : Type*} [PseudoMetricSpace H]

/-- A sequence `x : ℕ → H` in a pseudometric space converges Q-quadratically to `xStar` if `x`
tends to `xStar` and `dist (x (l + 1)) xStar ≤ C * dist (x l) xStar ^ 2` holds eventually for some
`C ≥ 0`. -/
@[expose] def ConvergesQQuadraticallyTo (x : ℕ → H) (xStar : H) : Prop :=
  Tendsto x atTop (𝓝 xStar) ∧
    ∃ C ≥ 0, ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ C * dist (x l) xStar ^ 2

/-- Definitional equality unfolding `PaperLib.Optimization.ConvergesQQuadraticallyTo`. -/
lemma convergesQQuadraticallyTo_def (x : ℕ → H) (xStar : H) :
    ConvergesQQuadraticallyTo x xStar = (Tendsto x atTop (𝓝 xStar) ∧
      ∃ C ≥ 0, ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ C * dist (x l) xStar ^ 2) := rfl

/-- Characterization of `PaperLib.Optimization.ConvergesQQuadraticallyTo`. -/
lemma convergesQQuadraticallyTo_iff {x : ℕ → H} {xStar : H} :
    ConvergesQQuadraticallyTo x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      ∃ C ≥ 0, ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ C * dist (x l) xStar ^ 2 := Iff.rfl

/-- Any Q-quadratically convergent sequence converges to `xStar`. -/
theorem ConvergesQQuadraticallyTo.tendsto {x : ℕ → H} {xStar : H}
    (hx : ConvergesQQuadraticallyTo x xStar) : Tendsto x atTop (𝓝 xStar) := hx.1

/-- Any Q-quadratically convergent sequence has distances to `xStar` tending to `0`. -/
theorem ConvergesQQuadraticallyTo.tendsto_dist_zero {x : ℕ → H} {xStar : H}
    (hx : ConvergesQQuadraticallyTo x xStar) : Tendsto (fun l ↦ dist (x l) xStar) atTop (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero.mp hx.1

/-- Hitting zero distance to `xStar` eventually forces the next iterate to stay at distance `0`. -/
theorem ConvergesQQuadraticallyTo.eventually_dist_zero_imp {x : ℕ → H} {xStar : H}
    (hx : ConvergesQQuadraticallyTo x xStar) :
    ∀ᶠ l in atTop, dist (x l) xStar = 0 → dist (x (l + 1)) xStar = 0 :=
  let ⟨_, _, _, hle⟩ := hx
  hle.mono fun _ hl h0 ↦ le_antisymm (by simpa [h0] using hl) dist_nonneg

/-- Every Q-quadratically convergent sequence converges Q-superlinearly to the same limit. -/
theorem ConvergesQQuadraticallyTo.convergesQSuperlinearlyTo {x : ℕ → H} {xStar : H}
    (hx : ConvergesQQuadraticallyTo x xStar) : ConvergesQSuperlinearlyTo x xStar :=
  let ⟨hlim, _, _, hle⟩ := hx; convergesQSuperlinearlyTo_of_eventually_le_mul_sq hlim hle

/-- Every Q-quadratically convergent sequence converges Q-linearly for every factor `r ∈ (0, 1)`. -/
theorem ConvergesQQuadraticallyTo.convergesQLinearlyTo {x : ℕ → H} {xStar : H}
    (hx : ConvergesQQuadraticallyTo x xStar) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ConvergesQLinearlyTo x xStar r := hx.convergesQSuperlinearlyTo.convergesQLinearlyTo hr0 hr1

/-- Every Q-quadratically convergent sequence has summable error distances `dist (x l) xStar`. -/
theorem ConvergesQQuadraticallyTo.summable_dist {x : ℕ → H} {xStar : H}
    (hx : ConvergesQQuadraticallyTo x xStar) : Summable (fun l ↦ dist (x l) xStar) :=
  (hx.convergesQLinearlyTo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).summable_dist

/-- Q-quadratic convergence is invariant under eventual equality of sequences. -/
theorem convergesQQuadraticallyTo_congr {x y : ℕ → H} {xStar : H} (hxy : x =ᶠ[atTop] y) :
    ConvergesQQuadraticallyTo x xStar ↔ ConvergesQQuadraticallyTo y xStar := by
  have h1 : (fun l ↦ x (l + 1)) =ᶠ[atTop] (fun l ↦ y (l + 1)) :=
    (tendsto_add_atTop_nat 1).eventually hxy
  have hstep (C : ℝ) : (∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ C * dist (x l) xStar ^ 2) ↔
      ∀ᶠ l in atTop, dist (y (l + 1)) xStar ≤ C * dist (y l) xStar ^ 2 :=
    ⟨fun h ↦ (h.and (hxy.and h1)).mono fun _ hl ↦ by simpa [hl.2.1, hl.2.2] using hl.1,
     fun h ↦ (h.and (hxy.and h1)).mono fun _ hl ↦ by simpa [hl.2.1, hl.2.2] using hl.1⟩
  simp only [convergesQQuadraticallyTo_iff, tendsto_congr' hxy, hstep]

/-- Local quadratic contraction: if `0 ≤ C`, `dist (x (l + 1)) xStar ≤ C * dist (x l) xStar ^ 2`
for all `l`, and `C * dist (x 0) xStar < 1`, then `x` contracts and converges Q-quadratically. -/
theorem convergesQQuadraticallyTo_of_forall_dist_le_mul_sq {x : ℕ → H} {xStar : H} {C : ℝ}
    (hC : 0 ≤ C) (hrec : ∀ l, dist (x (l + 1)) xStar ≤ C * dist (x l) xStar ^ 2)
    (hinit : C * dist (x 0) xStar < 1) :
    (∀ l, dist (x (l + 1)) xStar ≤ (C * dist (x 0) xStar) * dist (x l) xStar) ∧
      Tendsto x atTop (𝓝 xStar) ∧ ConvergesQQuadraticallyTo x xStar := by
  set q : ℝ := C * dist (x 0) xStar
  have hq_nn : 0 ≤ q := mul_nonneg hC dist_nonneg
  have hbound : ∀ l, dist (x l) xStar ≤ dist (x 0) xStar := Nat.rec le_rfl fun l ih ↦
    calc dist (x (l + 1)) xStar ≤ (C * dist (x l) xStar) * dist (x l) xStar := by
          simpa only [sq, ← mul_assoc] using hrec l
      _ ≤ q * dist (x l) xStar :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih hC) dist_nonneg
      _ ≤ dist (x 0) xStar :=
          (mul_le_mul_of_nonneg_right hinit.le dist_nonneg).trans (by simpa using ih)
  have hlin : ∀ l, dist (x (l + 1)) xStar ≤ q * dist (x l) xStar := fun l ↦ (hrec l).trans <| by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound l) hC) dist_nonneg
  have hgeom : ∀ k, dist (x k) xStar ≤ q ^ k * dist (x 0) xStar := fun k ↦ by
    simpa using dist_le_pow_mul_of_forall_ge (N := 0) hq_nn (fun l _ ↦ hlin l) k
  have hpow : Tendsto (fun k ↦ q ^ k * dist (x 0) xStar) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hinit).mul_const (dist (x 0) xStar)
  have hlim := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hgeom hpow)
  exact ⟨hlin, hlim, hlim, C, hC, Eventually.of_forall hrec⟩

private lemma isCoboundedUnder_dist_div_sq (x : ℕ → H) (xStar : H) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun l ↦ dist (x (l + 1)) xStar / dist (x l) xStar ^ 2) :=
  ⟨0, fun _ ha ↦ let ⟨_, hl⟩ := (eventually_map.mp ha).exists
    (div_nonneg dist_nonneg (sq_nonneg _)).trans hl⟩

/-- Eventual quadratic error bounds imply filter boundedness and `Filter.limsup ≤ C`. -/
theorem limsup_dist_div_sq_le_of_eventually_le {x : ℕ → H} {xStar : H} {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ C * dist (x l) xStar ^ 2) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun l ↦ dist (x (l + 1)) xStar / dist (x l) xStar ^ 2) ∧
      Filter.IsCoboundedUnder (· ≤ ·) atTop
        (fun l ↦ dist (x (l + 1)) xStar / dist (x l) xStar ^ 2) ∧
      Filter.limsup (fun l ↦ dist (x (l + 1)) xStar / dist (x l) xStar ^ 2) atTop ≤ C ∧
      ∀ M > C, Filter.limsup (fun l ↦ dist (x (l + 1)) xStar / dist (x l) xStar ^ 2) atTop < M := by
  have hdiv : ∀ᶠ l in atTop, dist (x (l + 1)) xStar / dist (x l) xStar ^ 2 ≤ C :=
    hle.mono fun l hl ↦ (eq_or_lt_of_le (sq_nonneg (dist (x l) xStar))).elim
      (fun h0 ↦ by rw [← h0, div_zero]; exact hC) (fun hpos ↦ (div_le_iff₀ hpos).mpr hl)
  have hcob := isCoboundedUnder_dist_div_sq x xStar
  have hls := Filter.limsup_le_of_le hcob hdiv
  exact ⟨⟨C, eventually_map.mpr hdiv⟩, hcob, hls, fun M hM ↦ hls.trans_lt hM⟩

/-- Converse `limsup` bound: every `M > Filter.limsup` is positive and eventually bounds steps. -/
theorem eventually_dist_le_mul_sq_of_gt_limsup {x : ℕ → H} {xStar : H}
    (hguard : ∀ᶠ l in atTop, dist (x l) xStar = 0 → dist (x (l + 1)) xStar = 0)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun l ↦ dist (x (l + 1)) xStar / dist (x l) xStar ^ 2)) {M : ℝ}
    (hM : Filter.limsup (fun l ↦ dist (x (l + 1)) xStar / dist (x l) xStar ^ 2) atTop < M) :
    0 < M ∧ ∀ᶠ l in atTop, dist (x (l + 1)) xStar ≤ M * dist (x l) xStar ^ 2 := by
  have hls_nn := Filter.le_limsup_of_le hbdd fun _ hb ↦
    let ⟨_, hl⟩ := hb.exists; (div_nonneg dist_nonneg (sq_nonneg _)).trans hl
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨a, ha_ev, haM⟩ := exists_lt_of_csInf_lt ⟨B, eventually_map.mp hB⟩ hM
  refine ⟨lt_of_le_of_lt hls_nn hM, (hguard.and ha_ev).mono fun l ⟨hg, hl⟩ ↦ ?_⟩
  by_cases h0 : dist (x l) xStar = 0
  · rw [hg h0, h0]; simp
  · exact (div_le_iff₀ (sq_pos_of_ne_zero h0)).mp (hl.trans haM.le)

/-- Guarded quotient characterization of `ConvergesQQuadraticallyTo`. -/
theorem convergesQQuadraticallyTo_iff_limsup_dist_div_sq {x : ℕ → H} {xStar : H} :
    ConvergesQQuadraticallyTo x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      (∀ᶠ l in atTop, dist (x l) xStar = 0 → dist (x (l + 1)) xStar = 0) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun l ↦ dist (x (l + 1)) xStar / dist (x l) xStar ^ 2) := by
  refine ⟨fun hx ↦ ?_, fun ⟨hlim, hguard, hbdd⟩ ↦ ?_⟩
  · have hguard := hx.eventually_dist_zero_imp
    obtain ⟨hlim, C, hC, hle⟩ := hx
    exact ⟨hlim, hguard, (limsup_dist_div_sq_le_of_eventually_le hC hle).1⟩
  · let L := Filter.limsup (fun l ↦ dist (x (l + 1)) xStar / dist (x l) xStar ^ 2) atTop
    obtain ⟨hpos, hev⟩ := eventually_dist_le_mul_sq_of_gt_limsup hguard hbdd (lt_add_one L)
    exact ⟨hlim, L + 1, hpos.le, hev⟩

end QQuadratic

/-- Uniqueness of Q-quadratic limits in a metric space. -/
theorem ConvergesQQuadraticallyTo.unique_limit {H : Type*} [MetricSpace H]
    {x : ℕ → H} {x₁ x₂ : H} (h₁ : ConvergesQQuadraticallyTo x x₁)
    (h₂ : ConvergesQQuadraticallyTo x x₂) : x₁ = x₂ := tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-! ### Section 2: Qi–Sun Banach Perturbation and Undamped Semismooth Newton Root-Finding -/

section BanachInvertibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a real Banach space, `V : E →L[ℝ] E` is a ring unit iff `V` is bijective. -/
theorem isUnit_clm_iff_bijective {V : E →L[ℝ] E} : IsUnit V ↔ Function.Bijective V := by
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨fun x y hxy ↦ (DFunLike.congr_fun u.inv_val x).symm.trans
      ((congrArg u.inv hxy).trans (DFunLike.congr_fun u.inv_val y)),
    fun y ↦ ⟨(u.inv : E →L[ℝ] E) y, DFunLike.congr_fun u.val_inv y⟩⟩, fun hbij ↦ ?_⟩
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective V.toLinearMap hbij).toContinuousLinearEquivOfContinuous V.continuous
  exact ⟨⟨V, e.symm.toContinuousLinearMap,
    ContinuousLinearMap.ext e.right_inv, ContinuousLinearMap.ext e.left_inv⟩, rfl⟩

private lemma isUnit_and_norm_inverse_le_of_norm_sub_lt [Nontrivial (E →L[ℝ] E)]
    (u : (E →L[ℝ] E)ˣ) {V : E →L[ℝ] E}
    (hV : ‖V - (u : E →L[ℝ] E)‖ < (2 * ‖(↑u⁻¹ : E →L[ℝ] E)‖)⁻¹) :
    IsUnit V ∧ ‖Ring.inverse V‖ ≤ 2 * ‖(1 : E →L[ℝ] E)‖ * ‖(↑u⁻¹ : E →L[ℝ] E)‖ := by
  have hu_pos : 0 < ‖(↑u⁻¹ : E →L[ℝ] E)‖ := Units.norm_pos u⁻¹
  let t : E →L[ℝ] E := -((↑u⁻¹ : E →L[ℝ] E) * (V - u))
  have ht_half : ‖t‖ < 1 / 2 := by
    calc ‖t‖ ≤ ‖(↑u⁻¹ : E →L[ℝ] E)‖ * ‖V - (u : E →L[ℝ] E)‖ :=
            (norm_neg _).trans_le (norm_mul_le _ _)
      _ < ‖(↑u⁻¹ : E →L[ℝ] E)‖ * (2 * ‖(↑u⁻¹ : E →L[ℝ] E)‖)⁻¹ := mul_lt_mul_of_pos_left hV hu_pos
      _ = 1 / 2 := by field_simp [hu_pos.ne']
  let v : (E →L[ℝ] E)ˣ := Units.oneSub t (by linarith)
  have hv_norm : ‖(↑v⁻¹ : E →L[ℝ] E)‖ ≤ 2 * ‖(1 : E →L[ℝ] E)‖ := by
    have hid : (1 - t) * (↑v⁻¹ : E →L[ℝ] E) = 1 := v.val_inv
    rw [sub_mul, one_mul] at hid
    have heq : (↑v⁻¹ : E →L[ℝ] E) = 1 + t * (↑v⁻¹ : E →L[ℝ] E) := eq_add_of_sub_eq hid
    have htri : ‖(↑v⁻¹ : E →L[ℝ] E)‖ ≤ ‖(1 : E →L[ℝ] E)‖ + (1 / 2) * ‖(↑v⁻¹ : E →L[ℝ] E)‖ := by
      calc ‖(↑v⁻¹ : E →L[ℝ] E)‖ = ‖(1 : E →L[ℝ] E) + t * (↑v⁻¹ : E →L[ℝ] E)‖ := by rw [← heq]
        _ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖t‖ * ‖(↑v⁻¹ : E →L[ℝ] E)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
        _ ≤ ‖(1 : E →L[ℝ] E)‖ + (1 / 2) * ‖(↑v⁻¹ : E →L[ℝ] E)‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right ht_half.le (norm_nonneg _))
    linarith
  have hval : ((u * v : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = V := by
    change (u : E →L[ℝ] E) * (1 - t) = V; simp [t, mul_add, ← mul_assoc]
  refine ⟨hval ▸ (u * v).isUnit, ?_⟩
  rw [← hval, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hv_norm (norm_nonneg _))

/-- **Uniform local inverse bound for compact-USC operator multifunctions (Qi–Sun perturbation
lemma).** If `𝓜 : E → Set (E →L[ℝ] E)` is compact upper semicontinuous at `xStar` and every
`V₀ ∈ 𝓜 xStar` is invertible, then there exist `δ > 0` and `β > 0` such that every `V ∈ 𝓜 y` with
`y ∈ Metric.ball xStar δ` is invertible with `‖Ring.inverse V‖ ≤ β`. -/
theorem IsCompactUSCAt.exists_ball_isUnit_and_norm_inverse_le
    {𝓜 : E → Set (E →L[ℝ] E)} {xStar : E} (h𝓜 : IsCompactUSCAt 𝓜 xStar)
    (hunit : ∀ V₀ ∈ 𝓜 xStar, IsUnit V₀) :
    ∃ δ > 0, ∃ β > 0, ∀ y ∈ Metric.ball xStar δ, ∀ V ∈ 𝓜 y,
      IsUnit V ∧ ‖Ring.inverse V‖ ≤ β := by
  classical
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hsubCLM : Subsingleton (E →L[ℝ] E) :=
      ⟨fun A B ↦ ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
    exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ V _ ↦
      ⟨Subsingleton.elim V 1 ▸ isUnit_one, by simp [Subsingleton.elim (Ring.inverse V) 0]⟩⟩
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    have hntCLM : Nontrivial (E →L[ℝ] E) :=
      ⟨1, 0, fun h10 ↦ hx₀ (by simpa using DFunLike.congr_fun h10 x₀)⟩
    have hex : ∀ V₀ : E →L[ℝ] E, ∃ (r B : ℝ), 0 < r ∧ 0 < B ∧
        (V₀ ∈ 𝓜 xStar → ∀ V : E →L[ℝ] E, ‖V - V₀‖ < r → IsUnit V ∧ ‖Ring.inverse V‖ ≤ B) :=
      fun V₀ ↦ by
        by_cases hV₀ : V₀ ∈ 𝓜 xStar
        · obtain ⟨u, rfl⟩ := hunit V₀ hV₀
          have hu_pos : 0 < ‖(↑u⁻¹ : E →L[ℝ] E)‖ := Units.norm_pos u⁻¹
          refine ⟨(2 * ‖(↑u⁻¹ : E →L[ℝ] E)‖)⁻¹,
            2 * ‖(1 : E →L[ℝ] E)‖ * ‖(↑u⁻¹ : E →L[ℝ] E)‖ + 1,
            by positivity, by positivity, fun _ V hV ↦ ?_⟩
          obtain ⟨huV, hle⟩ := isUnit_and_norm_inverse_le_of_norm_sub_lt u hV
          exact ⟨huV, hle.trans (by linarith)⟩
        · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun h ↦ absurd h hV₀⟩
    choose r B hr_pos hB_pos hpert using hex
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := h𝓜.isCompact.elim_finite_subcover_image
      (c := fun V₀ ↦ Metric.ball V₀ (r V₀ / 2)) (fun _ _ ↦ Metric.isOpen_ball)
      (fun V₀ hV₀ ↦ mem_iUnion₂.mpr ⟨V₀, hV₀, Metric.mem_ball_self (half_pos (hr_pos V₀))⟩)
    let tf : Finset (E →L[ℝ] E) := ht_fin.toFinset
    have htf_ne : tf.Nonempty :=
      let ⟨V₀, hV₀⟩ := h𝓜.nonempty; let ⟨W, hWt, _⟩ := mem_iUnion₂.mp (ht_cov hV₀)
      ⟨W, ht_fin.mem_toFinset.mpr hWt⟩
    let ε : ℝ := tf.inf' htf_ne fun W ↦ r W / 2
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff htf_ne).mpr fun W _ ↦ half_pos (hr_pos W)
    let β : ℝ := tf.sup' htf_ne B
    have hβ_pos : 0 < β :=
      lt_of_lt_of_le (hB_pos htf_ne.choose) (Finset.le_sup' B htf_ne.choose_spec)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (h𝓜.2 ε hε_pos)
    refine ⟨δ, hδ_pos, β, hβ_pos, fun y hy V hV ↦ ?_⟩
    obtain ⟨M₀, hM₀, hVM₀⟩ := (hball hy).2 V hV
    obtain ⟨W, hWt, hM₀W⟩ := mem_iUnion₂.mp (ht_cov hM₀)
    have hWtf : W ∈ tf := ht_fin.mem_toFinset.mpr hWt
    have hε_le : ε ≤ r W / 2 := Finset.inf'_le (fun U ↦ r U / 2) hWtf
    have hMW_lt : ‖M₀ - W‖ < r W / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hM₀W
    obtain ⟨huV, hle⟩ := hpert W (ht_sub hWt) V
      ((norm_sub_le_norm_sub_add_norm_sub V M₀ W).trans_lt
        ((add_lt_add hVM₀ hMW_lt).trans_le (by linarith)))
    exact ⟨huV, hle.trans (Finset.le_sup' B hWtf)⟩

end BanachInvertibility

section SemismoothNewtonDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step of the undamped semismooth Newton method `y - (Ring.inverse (selectV y)) (F y)`. -/
@[expose] noncomputable def semismoothNewtonStep (F : E → E) (selectV : E → E →L[ℝ] E) (y : E) :
    E :=
  y - (Ring.inverse (selectV y)) (F y)

/-- Definitional unfolding of `PaperLib.Optimization.semismoothNewtonStep`. -/
theorem semismoothNewtonStep_def (F : E → E) (selectV : E → E →L[ℝ] E) (y : E) :
    semismoothNewtonStep F selectV y = y - (Ring.inverse (selectV y)) (F y) := rfl

/-- Undamped semismooth Newton iterate sequence starting from `y₀`. -/
@[expose] noncomputable def semismoothNewtonIter (F : E → E) (selectV : E → E →L[ℝ] E) (y₀ : E) :
    ℕ → E
  | 0 => y₀
  | k + 1 => semismoothNewtonStep F selectV (semismoothNewtonIter F selectV y₀ k)

/-- Definitional unfolding of `PaperLib.Optimization.semismoothNewtonIter` by cases on `k`. -/
theorem semismoothNewtonIter_def (F : E → E) (selectV : E → E →L[ℝ] E) (y₀ : E) (k : ℕ) :
    semismoothNewtonIter F selectV y₀ k = match k with
      | 0 => y₀
      | k + 1 => semismoothNewtonStep F selectV (semismoothNewtonIter F selectV y₀ k) := by
  cases k <;> rfl

/-- Base iterate of `PaperLib.Optimization.semismoothNewtonIter` at `k = 0`. -/
@[simp, grind =]
theorem semismoothNewtonIter_zero (F : E → E) (selectV : E → E →L[ℝ] E) (y₀ : E) :
    semismoothNewtonIter F selectV y₀ 0 = y₀ := rfl

/-- Recursive step of `PaperLib.Optimization.semismoothNewtonIter` at `k + 1`. -/
@[simp, grind =]
theorem semismoothNewtonIter_succ (F : E → E) (selectV : E → E →L[ℝ] E) (y₀ : E) (k : ℕ) :
    semismoothNewtonIter F selectV y₀ (k + 1) =
      semismoothNewtonStep F selectV (semismoothNewtonIter F selectV y₀ k) := rfl

/-- Every root `F y = 0` is a fixed point of `PaperLib.Optimization.semismoothNewtonStep`. -/
@[grind =]
theorem semismoothNewtonStep_of_eq_zero {F : E → E} (selectV : E → E →L[ℝ] E) {y : E}
    (hy : F y = 0) : semismoothNewtonStep F selectV y = y := by simp [semismoothNewtonStep_def, hy]

/-- Starting `PaperLib.Optimization.semismoothNewtonIter` at a root `F y₀ = 0` yields the constant
sequence `fun _ ↦ y₀`. -/
theorem semismoothNewtonIter_eq_const_of_eq_zero {F : E → E} (selectV : E → E →L[ℝ] E) {y₀ : E}
    (hy₀ : F y₀ = 0) : ∀ k, semismoothNewtonIter F selectV y₀ k = y₀
  | 0 => rfl
  | k + 1 => by
    rw [semismoothNewtonIter_succ, semismoothNewtonIter_eq_const_of_eq_zero selectV hy₀ k,
      semismoothNewtonStep_of_eq_zero selectV hy₀]

/-- When `selectV y` is invertible, `semismoothNewtonStep` solves `V (y⁺ - y) = -F y`. -/
theorem apply_sub_semismoothNewtonStep {F : E → E} {selectV : E → E →L[ℝ] E} {y : E}
    (hV : IsUnit (selectV y)) : selectV y (semismoothNewtonStep F selectV y - y) = -F y := by
  obtain ⟨u, hu⟩ := hV
  rw [show semismoothNewtonStep F selectV y - y = -((Ring.inverse (selectV y)) (F y)) by
    simp [semismoothNewtonStep_def], ← hu, Ring.inverse_unit, map_neg, neg_inj]
  exact DFunLike.congr_fun u.val_inv (F y)

/-- Relational single-step Newton error bound around a root `F xStar = 0`. -/
theorem norm_sub_le_of_apply_sub_eq_neg {F : E → E} {xStar y yNext : E} {V : E →L[ℝ] E}
    (hxStar : F xStar = 0) (hV : IsUnit V) (hstep : V (yNext - y) = -F y) :
    ‖yNext - xStar‖ ≤ ‖Ring.inverse V‖ * ‖F y - F xStar - V (y - xStar)‖ := by
  obtain ⟨u, rfl⟩ := hV
  have hlin : (u : E →L[ℝ] E) (yNext - xStar) =
      -(F y - F xStar - (u : E →L[ℝ] E) (y - xStar)) := by
    rw [show yNext - xStar = (yNext - y) + (y - xStar) by abel, map_add, hstep, hxStar, sub_zero]
    abel
  have hleft : (Ring.inverse (u : E →L[ℝ] E)) ((u : E →L[ℝ] E) (yNext - xStar)) = yNext - xStar :=
    Ring.inverse_unit u ▸ DFunLike.congr_fun u.inv_val (yNext - xStar)
  rw [← hleft, hlin, map_neg, norm_neg]
  exact (Ring.inverse (u : E →L[ℝ] E)).le_opNorm _

/-- Functional single-step Newton error bound around a root `F xStar = 0`. -/
theorem norm_semismoothNewtonStep_sub_le {F : E → E} {selectV : E → E →L[ℝ] E} {xStar y : E}
    (hxStar : F xStar = 0) (hV : IsUnit (selectV y)) :
    ‖semismoothNewtonStep F selectV y - xStar‖ ≤
      ‖Ring.inverse (selectV y)‖ * ‖F y - F xStar - selectV y (y - xStar)‖ :=
  norm_sub_le_of_apply_sub_eq_neg hxStar hV (apply_sub_semismoothNewtonStep hV)

private lemma semismoothNewtonIter_mem_and_apply {F : E → E} {selectV : E → E →L[ℝ] E}
    {xStar y₀ : E} {δ : ℝ} (hy₀ : y₀ ∈ Metric.ball xStar δ)
    (hunit : ∀ z ∈ Metric.ball xStar δ, IsUnit (selectV z))
    (hmap : ∀ z ∈ Metric.ball xStar δ, selectV z (semismoothNewtonStep F selectV z - z) = -F z →
      semismoothNewtonStep F selectV z ∈ Metric.ball xStar δ) :
    (∀ k, semismoothNewtonIter F selectV y₀ k ∈ Metric.ball xStar δ) ∧
      ∀ k, selectV (semismoothNewtonIter F selectV y₀ k)
        (semismoothNewtonIter F selectV y₀ (k + 1) - semismoothNewtonIter F selectV y₀ k) =
        -F (semismoothNewtonIter F selectV y₀ k) := by
  have hstay : ∀ k, semismoothNewtonIter F selectV y₀ k ∈ Metric.ball xStar δ :=
    Nat.rec hy₀ fun _ ih ↦ hmap _ ih (apply_sub_semismoothNewtonStep (hunit _ ih))
  exact ⟨hstay, fun k ↦ apply_sub_semismoothNewtonStep (hunit _ (hstay k))⟩

end SemismoothNewtonDefs

section QiSunConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Qi–Sun local Q-superlinear convergence theorem on a real Banach space.** If `F xStar = 0`,
`F` is semismooth at `xStar` with respect to `𝓜`, and every `V ∈ 𝓜 xStar` is invertible, then on
some ball `Metric.ball xStar δ` (`δ > 0`) every `V ∈ 𝓜 y` is invertible and both
`semismoothNewtonIter` and any relational Newton sequence stay in the ball and converge
Q-superlinearly to `xStar`. -/
theorem exists_ball_semismoothNewton_qSuperlinear {F : E → E} {𝓜 : E → Set (E →L[ℝ] E)}
    {xStar : E} (hxStar : F xStar = 0) (hsemi : IsSemismoothWrtAt F 𝓜 xStar)
    (hunit : ∀ V ∈ 𝓜 xStar, IsUnit V) :
    ∃ δ > 0, (∀ y ∈ Metric.ball xStar δ, ∀ V ∈ 𝓜 y, IsUnit V) ∧
      (∀ y₀ ∈ Metric.ball xStar δ, ∀ selectV : E → E →L[ℝ] E,
        (∀ y ∈ Metric.ball xStar δ, selectV y ∈ 𝓜 y) →
        let y := semismoothNewtonIter F selectV y₀
        (∀ k, y k ∈ Metric.ball xStar δ) ∧
          (∀ k, selectV (y k) (y (k + 1) - y k) = -F (y k)) ∧ ConvergesQSuperlinearlyTo y xStar) ∧
      (∀ y : ℕ → E, y 0 ∈ Metric.ball xStar δ →
        (∀ k, ∃ V ∈ 𝓜 (y k), V (y (k + 1) - y k) = -F (y k)) →
        (∀ k, y k ∈ Metric.ball xStar δ) ∧ ConvergesQSuperlinearlyTo y xStar) := by
  obtain ⟨δ₁, hδ₁_pos, β, hβ_pos, hinv⟩ :=
    IsCompactUSCAt.exists_ball_isUnit_and_norm_inverse_le hsemi.2.1 hunit
  obtain ⟨δ₂, hδ₂_pos, happrox_half⟩ :=
    Metric.mem_nhds_iff.mp (hsemi.2.2.2 (1 / (2 * β)) (by positivity))
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hone_step : ∀ z ∈ Metric.ball xStar δ, ∀ zNext : E, ∀ V ∈ 𝓜 z,
      V (zNext - z) = -F z → ‖zNext - xStar‖ ≤ (1 / 2) * ‖z - xStar‖ := by
    intro z hz zNext V hV hstep
    have hh₂ : z - xStar ∈ Metric.ball (0 : E) δ₂ := by
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
    obtain ⟨huV, hβV⟩ := hinv z (Metric.ball_subset_ball (min_le_left _ _) hz) V hV
    have hrem : ‖F z - F xStar - V (z - xStar)‖ ≤ (1 / (2 * β)) * ‖z - xStar‖ := by
      simpa [add_sub_cancel] using happrox_half hh₂ V (by simpa [add_sub_cancel] using hV)
    calc ‖zNext - xStar‖ ≤ β * ((1 / (2 * β)) * ‖z - xStar‖) :=
          (norm_sub_le_of_apply_sub_eq_neg hxStar huV hstep).trans
            (mul_le_mul hβV hrem (norm_nonneg _) hβ_pos.le)
      _ = (1 / 2) * ‖z - xStar‖ := by field_simp [hβ_pos.ne']
  have hrel_conv : ∀ y : ℕ → E, y 0 ∈ Metric.ball xStar δ →
      (∀ k, ∃ V ∈ 𝓜 (y k), V (y (k + 1) - y k) = -F (y k)) →
      (∀ k, y k ∈ Metric.ball xStar δ) ∧ ConvergesQSuperlinearlyTo y xStar := by
    intro y hy0 hrel
    have hstay : ∀ k, y k ∈ Metric.ball xStar δ := fun k ↦ by
      induction k with
      | zero => exact hy0
      | succ k ih =>
        obtain ⟨V, hV, hstep⟩ := hrel k
        have hle := hone_step (y k) ih (y (k + 1)) V hV hstep
        have hk_lt : ‖y k - xStar‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using ih
        rw [Metric.mem_ball, dist_eq_norm]; linarith [norm_nonneg (y k - xStar)]
    have hq_half : ConvergesQLinearlyTo y xStar (1 / 2) :=
      ⟨by norm_num, by norm_num, Eventually.of_forall fun k ↦ by
        obtain ⟨V, hV, hstep⟩ := hrel k
        simpa [dist_eq_norm] using hone_step (y k) (hstay k) (y (k + 1)) V hV hstep⟩
    have hy_sub : Tendsto (fun k ↦ y k - xStar) atTop (𝓝 (0 : E)) := by
      simpa using hq_half.tendsto.sub_const xStar
    refine ⟨hstay, fun r hr ↦ ?_⟩
    refine (hy_sub.eventually (hsemi.2.2.2 (r / β) (div_pos hr hβ_pos))).mono fun k hk ↦ ?_
    obtain ⟨V, hV, hstep⟩ := hrel k
    obtain ⟨huV, hβV⟩ := hinv (y k) (Metric.ball_subset_ball (min_le_left _ _) (hstay k)) V hV
    have hrem : ‖F (y k) - F xStar - V (y k - xStar)‖ ≤ (r / β) * ‖y k - xStar‖ := by
      simpa [add_sub_cancel] using hk V (by simpa [add_sub_cancel] using hV)
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖y (k + 1) - xStar‖ ≤ β * ((r / β) * ‖y k - xStar‖) :=
          (norm_sub_le_of_apply_sub_eq_neg hxStar huV hstep).trans
            (mul_le_mul hβV hrem (norm_nonneg _) hβ_pos.le)
      _ = r * ‖y k - xStar‖ := by field_simp [hβ_pos.ne']
  have hunit_ball : ∀ y ∈ Metric.ball xStar δ, ∀ V ∈ 𝓜 y, IsUnit V := fun y hy V hV ↦
    (hinv y (Metric.ball_subset_ball (min_le_left _ _) hy) V hV).1
  refine ⟨δ, hδ_pos, hunit_ball, fun y₀ hy₀ selectV hsel ↦ ?_, hrel_conv⟩
  obtain ⟨hstay, heq⟩ := semismoothNewtonIter_mem_and_apply hy₀
    (fun z hz ↦ hunit_ball z hz _ (hsel z hz))
    (fun z hz hstep ↦ by
      have hle := hone_step z hz _ _ (hsel z hz) hstep
      have hz_lt : ‖z - xStar‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      rw [Metric.mem_ball, dist_eq_norm]; linarith [norm_nonneg (z - xStar)])
  exact ⟨hstay, heq, (hrel_conv _ hy₀ fun k ↦ ⟨_, hsel _ (hstay k), heq k⟩).2⟩

/-- **Qi–Sun local Q-quadratic convergence theorem on a real Banach space.** If `F xStar = 0`,
`F` is strongly semismooth at `xStar` with respect to `𝓜`, and every `V ∈ 𝓜 xStar` is invertible,
then there exist `δ > 0` and `M > 0` such that on `Metric.ball xStar δ`, every `V ∈ 𝓜 y` is
invertible and both `semismoothNewtonIter` and any relational Newton sequence stay in the ball,
satisfy `‖y (k + 1) - xStar‖ ≤ M * ‖y k - xStar‖ ^ 2`, and converge Q-quadratically to `xStar`. -/
theorem exists_ball_semismoothNewton_qQuadratic {F : E → E} {𝓜 : E → Set (E →L[ℝ] E)}
    {xStar : E} (hxStar : F xStar = 0) (hstrong : IsStronglySemismoothWrtAt F 𝓜 xStar)
    (hunit : ∀ V ∈ 𝓜 xStar, IsUnit V) :
    ∃ δ > 0, ∃ M > 0, (∀ y ∈ Metric.ball xStar δ, ∀ V ∈ 𝓜 y, IsUnit V) ∧
      (∀ y₀ ∈ Metric.ball xStar δ, ∀ selectV : E → E →L[ℝ] E,
        (∀ y ∈ Metric.ball xStar δ, selectV y ∈ 𝓜 y) →
        let y := semismoothNewtonIter F selectV y₀
        (∀ k, y k ∈ Metric.ball xStar δ) ∧ (∀ k, selectV (y k) (y (k + 1) - y k) = -F (y k)) ∧
          (∀ k, ‖y (k + 1) - xStar‖ ≤ M * ‖y k - xStar‖ ^ 2) ∧ ConvergesQQuadraticallyTo y xStar) ∧
      (∀ y : ℕ → E, y 0 ∈ Metric.ball xStar δ →
        (∀ k, ∃ V ∈ 𝓜 (y k), V (y (k + 1) - y k) = -F (y k)) →
        (∀ k, y k ∈ Metric.ball xStar δ) ∧ (∀ k, ‖y (k + 1) - xStar‖ ≤ M * ‖y k - xStar‖ ^ 2) ∧
          ConvergesQQuadraticallyTo y xStar) := by
  obtain ⟨δ₁, hδ₁_pos, β, hβ_pos, hinv⟩ :=
    IsCompactUSCAt.exists_ball_isUnit_and_norm_inverse_le hstrong.2.1 hunit
  obtain ⟨C, hC_nn, hquad_nhds⟩ := hstrong.2.2.2
  obtain ⟨δ₂, hδ₂_pos, hquad_ball⟩ := Metric.mem_nhds_iff.mp hquad_nhds
  let M : ℝ := β * C + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (min δ₁ δ₂) (1 / (2 * M))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (by positivity)
  have hδ_le₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_leM : δ ≤ 1 / (2 * M) := min_le_right _ _
  have hquad_step : ∀ z ∈ Metric.ball xStar δ, ∀ zNext : E, ∀ V ∈ 𝓜 z,
      V (zNext - z) = -F z → ‖zNext - xStar‖ ≤ M * ‖z - xStar‖ ^ 2 := by
    intro z hz zNext V hV hstep
    have hh₂ : z - xStar ∈ Metric.ball (0 : E) δ₂ := by
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hz).trans_le hδ_le₂
    obtain ⟨huV, hβV⟩ := hinv z (Metric.ball_subset_ball hδ_le₁ hz) V hV
    have hrem : ‖F z - F xStar - V (z - xStar)‖ ≤ C * ‖z - xStar‖ ^ 2 := by
      simpa [add_sub_cancel] using hquad_ball hh₂ V (by simpa [add_sub_cancel] using hV)
    have hβC : β * C ≤ M := by dsimp [M]; linarith
    calc ‖zNext - xStar‖ ≤ β * (C * ‖z - xStar‖ ^ 2) :=
          (norm_sub_le_of_apply_sub_eq_neg hxStar huV hstep).trans
            (mul_le_mul hβV hrem (norm_nonneg _) hβ_pos.le)
      _ = (β * C) * ‖z - xStar‖ ^ 2 := by ring
      _ ≤ M * ‖z - xStar‖ ^ 2 := mul_le_mul_of_nonneg_right hβC (sq_nonneg _)
  have hball_next : ∀ z ∈ Metric.ball xStar δ, ∀ zNext : E,
      ‖zNext - xStar‖ ≤ M * ‖z - xStar‖ ^ 2 → zNext ∈ Metric.ball xStar δ := by
    intro z hz zNext hle
    have hz_lt : ‖z - xStar‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hMz : M * ‖z - xStar‖ ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left (hz_lt.le.trans hδ_leM) hM_pos.le
      have h2 : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM_pos.ne']
      linarith
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖zNext - xStar‖ ≤ (M * ‖z - xStar‖) * ‖z - xStar‖ := by linarith [hle]
      _ ≤ (1 / 2) * ‖z - xStar‖ := mul_le_mul_of_nonneg_right hMz (norm_nonneg _)
      _ < δ := by linarith [norm_nonneg (z - xStar)]
  have hrel_conv : ∀ y : ℕ → E, y 0 ∈ Metric.ball xStar δ →
      (∀ k, ∃ V ∈ 𝓜 (y k), V (y (k + 1) - y k) = -F (y k)) →
      (∀ k, y k ∈ Metric.ball xStar δ) ∧ (∀ k, ‖y (k + 1) - xStar‖ ≤ M * ‖y k - xStar‖ ^ 2) ∧
        ConvergesQQuadraticallyTo y xStar := by
    intro y hy0 hrel
    have hstay : ∀ k, y k ∈ Metric.ball xStar δ := fun k ↦ by
      induction k with
      | zero => exact hy0
      | succ k ih =>
        obtain ⟨V, hV, hstep⟩ := hrel k
        exact hball_next (y k) ih (y (k + 1)) (hquad_step (y k) ih (y (k + 1)) V hV hstep)
    have hrec : ∀ k, ‖y (k + 1) - xStar‖ ≤ M * ‖y k - xStar‖ ^ 2 := fun k ↦
      let ⟨V, hV, hstep⟩ := hrel k; hquad_step (y k) (hstay k) (y (k + 1)) V hV hstep
    have hinit : M * dist (y 0) xStar < 1 := by
      have hmul := mul_lt_mul_of_pos_left ((Metric.mem_ball.mp hy0).trans_le hδ_leM) hM_pos
      have hhalf : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM_pos.ne']
      linarith
    exact ⟨hstay, hrec, (convergesQQuadraticallyTo_of_forall_dist_le_mul_sq hM_pos.le
      (fun k ↦ by simpa [dist_eq_norm] using hrec k) hinit).2.2⟩
  have hunit_ball : ∀ y ∈ Metric.ball xStar δ, ∀ V ∈ 𝓜 y, IsUnit V := fun y hy V hV ↦
    (hinv y (Metric.ball_subset_ball hδ_le₁ hy) V hV).1
  refine ⟨δ, hδ_pos, M, hM_pos, hunit_ball, fun y₀ hy₀ selectV hsel ↦ ?_, hrel_conv⟩
  obtain ⟨hstay, heq⟩ := semismoothNewtonIter_mem_and_apply hy₀
    (fun z hz ↦ hunit_ball z hz _ (hsel z hz))
    (fun z hz hstep ↦ hball_next z hz _ (hquad_step z hz _ _ (hsel z hz) hstep))
  obtain ⟨_, hrec, hq⟩ := hrel_conv _ hy₀ fun k ↦ ⟨_, hsel _ (hstay k), heq k⟩
  exact ⟨hstay, heq, hrec, hq⟩

end QiSunConvergence

section ClarkeQiSun

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space, `V : E →L[ℝ] E` is a unit iff `V` is injective. -/
theorem isUnit_clm_iff_injective {V : E →L[ℝ] E} : IsUnit V ↔ Function.Injective V :=
  isUnit_clm_iff_bijective.trans
    ⟨fun h ↦ h.1, fun hinj ↦ (LinearEquiv.ofInjectiveEndo V.toLinearMap hinj).bijective⟩

/-- On a finite-dimensional real normed space, `V : E →L[ℝ] E` is a unit iff its kernel is `⊥`. -/
theorem isUnit_clm_iff_ker_eq_bot {V : E →L[ℝ] E} : IsUnit V ↔ LinearMap.ker V.toLinearMap = ⊥ :=
  isUnit_clm_iff_injective.trans LinearMap.ker_eq_bot.symm

/-- **Finite-dimensional Clarke semismooth Newton local Q-superlinear convergence.** -/
theorem exists_ball_clarkeSemismoothNewton_qSuperlinear {F : E → E} {xStar : E}
    (hxStar : F xStar = 0)
    (hsemi : IsSemismoothWrtAt F (VariationalAnalysis.clarkeJacobian F) xStar)
    (hker : ∀ V ∈ VariationalAnalysis.clarkeJacobian F xStar, LinearMap.ker V.toLinearMap = ⊥) :
    ∃ δ > 0, (∀ y ∈ Metric.ball xStar δ, ∀ V ∈ VariationalAnalysis.clarkeJacobian F y, IsUnit V) ∧
      (∀ y₀ ∈ Metric.ball xStar δ, ∀ selectV : E → E →L[ℝ] E,
        (∀ y ∈ Metric.ball xStar δ, selectV y ∈ VariationalAnalysis.clarkeJacobian F y) →
        let y := semismoothNewtonIter F selectV y₀
        (∀ k, y k ∈ Metric.ball xStar δ) ∧
          (∀ k, selectV (y k) (y (k + 1) - y k) = -F (y k)) ∧ ConvergesQSuperlinearlyTo y xStar) ∧
      (∀ y : ℕ → E, y 0 ∈ Metric.ball xStar δ →
        (∀ k, ∃ V ∈ VariationalAnalysis.clarkeJacobian F (y k), V (y (k + 1) - y k) = -F (y k)) →
        (∀ k, y k ∈ Metric.ball xStar δ) ∧ ConvergesQSuperlinearlyTo y xStar) :=
  exists_ball_semismoothNewton_qSuperlinear hxStar hsemi
    fun _ hV ↦ isUnit_clm_iff_ker_eq_bot.mpr (hker _ hV)

/-- **Finite-dimensional Clarke semismooth Newton local Q-quadratic convergence.** -/
theorem exists_ball_clarkeSemismoothNewton_qQuadratic {F : E → E} {xStar : E}
    (hxStar : F xStar = 0)
    (hstrong : IsStronglySemismoothWrtAt F (VariationalAnalysis.clarkeJacobian F) xStar)
    (hker : ∀ V ∈ VariationalAnalysis.clarkeJacobian F xStar, LinearMap.ker V.toLinearMap = ⊥) :
    ∃ δ > 0, ∃ M > 0,
      (∀ y ∈ Metric.ball xStar δ, ∀ V ∈ VariationalAnalysis.clarkeJacobian F y, IsUnit V) ∧
      (∀ y₀ ∈ Metric.ball xStar δ, ∀ selectV : E → E →L[ℝ] E,
        (∀ y ∈ Metric.ball xStar δ, selectV y ∈ VariationalAnalysis.clarkeJacobian F y) →
        let y := semismoothNewtonIter F selectV y₀
        (∀ k, y k ∈ Metric.ball xStar δ) ∧ (∀ k, selectV (y k) (y (k + 1) - y k) = -F (y k)) ∧
          (∀ k, ‖y (k + 1) - xStar‖ ≤ M * ‖y k - xStar‖ ^ 2) ∧ ConvergesQQuadraticallyTo y xStar) ∧
      (∀ y : ℕ → E, y 0 ∈ Metric.ball xStar δ →
        (∀ k, ∃ V ∈ VariationalAnalysis.clarkeJacobian F (y k), V (y (k + 1) - y k) = -F (y k)) →
        (∀ k, y k ∈ Metric.ball xStar δ) ∧ (∀ k, ‖y (k + 1) - xStar‖ ≤ M * ‖y k - xStar‖ ^ 2) ∧
          ConvergesQQuadraticallyTo y xStar) :=
  exists_ball_semismoothNewton_qQuadratic hxStar hstrong
    fun _ hV ↦ isUnit_clm_iff_ker_eq_bot.mpr (hker _ hV)

end ClarkeQiSun

/-! ### Section 3: Piecewise-Affine Robinson–Hoffman Local Error Bound -/

section PiecewisePolyhedralErrorBound

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Piecewise-affine Robinson–Hoffman error bound on bounded sets.** Let `P : ι → Set E` be a
finite family of convex polyhedra on each of which `G : E → F` agrees with `x ↦ L i x + c i`. If
`Z = {z | G z = 0}` is nonempty and `S ⊆ E` is bounded with `S ⊆ ⋃ i, P i`, then there exists
`κ > 0` such that `κ * Metric.infDist x Z ≤ ‖G x‖` for all `x ∈ S`. -/
theorem exists_piecewiseAffine_polyhedral_error_bound {ι : Type*} [Finite ι]
    {P : ι → Set E} (hP : ∀ i, TauCeti.IsConvexPolyhedron (P i))
    {L : ι → E →L[ℝ] F} {c : ι → F} {G : E → F} (hG : ∀ i, ∀ x ∈ P i, G x = L i x + c i)
    (hZ : {z : E | G z = 0}.Nonempty) {S : Set E}
    (hS : Bornology.IsBounded S) (hcov : S ⊆ ⋃ i, P i) :
    ∃ κ > 0, ∀ x ∈ S, κ * Metric.infDist x {z : E | G z = 0} ≤ ‖G x‖ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set Z : Set E := {z : E | G z = 0}
  obtain ⟨z₀, hz₀⟩ := hZ
  obtain ⟨D₀, hD₀⟩ := hS.subset_closedBall z₀
  let R : ℝ := max D₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right D₀ 1)
  have hdist_le_R : ∀ x ∈ S, Metric.infDist x Z ≤ R := fun x hxS ↦
    (Metric.infDist_le_dist_of_mem hz₀).trans
      ((Metric.mem_closedBall.mp (hD₀ hxS)).trans (le_max_left D₀ 1))
  have hpiece : ∀ i : ι, ∃ M > 0, ∀ x ∈ S, x ∈ P i → Metric.infDist x Z ≤ M * ‖G x‖ := fun i ↦ by
    by_cases hPZ : ({x ∈ P i | L i x = -c i}).Nonempty
    · obtain ⟨Ci, hCi_pos, hCi⟩ := TauCeti.exists_hoffman_bound_inter_affine (hP i) (L i) (-c i) hPZ
      refine ⟨Ci, hCi_pos, fun x _ hxPi ↦ ?_⟩
      let p := GameTheory.hilbertProjection {x ∈ P i | L i x = -c i} hPZ
        (TauCeti.isConvexPolyhedron_inter_affine (hP i) (L i) (-c i)).isClosed.isComplete
        (TauCeti.isConvexPolyhedron_inter_affine (hP i) (L i) (-c i)).convex x
      have hp_mem : p ∈ {x ∈ P i | L i x = -c i} := GameTheory.hilbertProjection_mem _ hPZ _ _ x
      have hpZ : p ∈ Z := by change G p = 0; rw [hG i p hp_mem.1, hp_mem.2, neg_add_cancel]
      calc Metric.infDist x Z ≤ ‖x - p‖ := dist_eq_norm x p ▸ Metric.infDist_le_dist_of_mem hpZ
        _ ≤ Ci * ‖G x‖ := by simpa only [sub_neg_eq_add, ← hG i x hxPi] using hCi x hxPi
    · by_cases hPS : (P i ∩ closure S).Nonempty
      · obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
          (hS.isCompact_closure.inter_left (hP i).isClosed).exists_isMinOn hPS
            (((L i).continuous.add continuous_const).norm).continuousOn
        let m : ℝ := ‖L i y₀ + c i‖
        have hm_pos : 0 < m := norm_pos_iff.mpr fun h0 ↦
          hPZ ⟨y₀, hy₀_mem.1, eq_neg_of_add_eq_zero_left h0⟩
        refine ⟨R / m, div_pos hR_pos hm_pos, fun x hxS hxPi ↦ ?_⟩
        have hm_le : m ≤ ‖G x‖ := by rw [hG i x hxPi]; exact hy₀_min ⟨hxPi, subset_closure hxS⟩
        calc Metric.infDist x Z ≤ (R / m) * m :=
              (div_mul_cancel₀ R hm_pos.ne').symm ▸ hdist_le_R x hxS
          _ ≤ (R / m) * ‖G x‖ := mul_le_mul_of_nonneg_left hm_le (div_pos hR_pos hm_pos).le
      · exact ⟨1, zero_lt_one, fun x hxS hxPi ↦ absurd ⟨x, hxPi, subset_closure hxS⟩ hPS⟩
  choose M hM_pos hM_bound using hpiece
  let Msum : ℝ := 1 + ∑ i : ι, M i
  have hMsum_pos : 0 < Msum :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ (hM_pos i).le)
  refine ⟨Msum⁻¹, inv_pos.mpr hMsum_pos, fun x hxS ↦ ?_⟩
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov hxS)
  have hMi_le : M i ≤ Msum := by
    linarith [Finset.single_le_sum (fun j _ ↦ (hM_pos j).le) (Finset.mem_univ i)]
  have hle : Metric.infDist x Z ≤ Msum * ‖G x‖ :=
    (hM_bound i x hxS hxi).trans (mul_le_mul_of_nonneg_right hMi_le (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hMsum_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hMsum_pos.ne' _)

end PiecewisePolyhedralErrorBound

/-! ### Section 4: Positive Examples and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Positive Q-quadratic witness on `EuclideanSpace ℝ (Fin 2)` (`n ↦ ((1 / 2) ^ (2 ^ n)) • e₀`). -/
theorem convergesQQuadraticallyTo_dyadic_finTwo :
    ConvergesQQuadraticallyTo
      (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (2 ^ n)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hnorm (n : ℕ) : dist (((1 / 2 : ℝ) ^ (2 ^ n)) • e₀) 0 = (1 / 2 : ℝ) ^ (2 ^ n) := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  exact (convergesQQuadraticallyTo_of_forall_dist_le_mul_sq zero_le_one (C := 1)
    (fun n ↦ by rw [hnorm (n + 1), hnorm n, one_mul, pow_succ, pow_mul])
    (by rw [hnorm 0]; norm_num)).2.2

/-- Strict separation witness on `EuclideanSpace ℝ (Fin 2)` (`n ↦ ((1 / 2) ^ (n ^ 2)) • e₀`). -/
theorem not_convergesQQuadraticallyTo_half_pow_sq_finTwo :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    ConvergesQSuperlinearlyTo (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n ^ 2)) • e₀) 0 ∧
      ¬ ConvergesQQuadraticallyTo (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n ^ 2)) • e₀) 0 := by
  intro e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  refine ⟨fun r hr ↦ (convergesQSuperlinearlyTo_half_pow_sq r hr).mono fun n hn ↦ ?_, ?_⟩
  · have hp1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((n + 1) ^ 2) := by positivity
    have hp2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n ^ 2) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hp1, Real.dist_eq, sub_zero, abs_of_nonneg hp2] at hn
    simpa [dist_zero_right, norm_smul, Real.norm_of_nonneg hp1, Real.norm_of_nonneg hp2, he₀]
      using hn
  · rintro ⟨_, C, hC, hle⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hle
    obtain ⟨M, hM⟩ := exists_nat_gt C
    let l : ℕ := max N (M + 3)
    have hstep := hN l (le_max_left N (M + 3))
    have hp1 : (0 : ℝ) < (1 / 2 : ℝ) ^ ((l + 1) ^ 2) := by positivity
    have hp2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (l ^ 2) := by positivity
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hp1.le, he₀, mul_one, dist_zero_right,
      norm_smul, Real.norm_of_nonneg hp2.le, he₀, mul_one, ← pow_mul, mul_comm (l ^ 2) 2] at hstep
    have hl_ge : M + 3 ≤ l := le_max_right N (M + 3)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by nlinarith : (l + 1) ^ 2 + (M + 1) ≤ 2 * l ^ 2)
    have hpow_le : (1 / 2 : ℝ) ^ (2 * l ^ 2) ≤
        (1 / 2 : ℝ) ^ ((l + 1) ^ 2) * (1 / 2 : ℝ) ^ (M + 1) := by
      rw [hd, pow_add, pow_add]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have h2M : (M : ℝ) < (2 : ℝ) ^ (M + 1) := by
      exact_mod_cast lt_trans (Nat.lt_succ_self M) Nat.lt_two_pow_self
    have hCM : C * (1 / 2 : ℝ) ^ (M + 1) < 1 := by
      rw [one_div, inv_pow]; exact (mul_inv_lt_iff₀ (by positivity)).mpr (by linarith [hM, h2M])
    have hlt := mul_lt_mul_of_pos_right hCM hp1
    nlinarith [hstep.trans (mul_le_mul_of_nonneg_left hpow_le hC)]

/-- Active nonsmooth Qi–Sun Q-quadratic semismooth Newton witness on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_ball_piecewiseLinear_semismoothNewton_finTwo_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ (max (u 0) 0 + u 0) • e₀ + (u 1) • e₁
    let A : Bool → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun b ↦
      if b then (2 : ℝ) • (EuclideanSpace.proj (0 : Fin 2)).smulRight e₀ +
        (EuclideanSpace.proj (1 : Fin 2)).smulRight e₁
      else ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    ∃ δ > (0 : ℝ), ∃ M > (0 : ℝ), ∀ y₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
      ∀ selectV : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
        selectV y ∈ {T | ∃ b, y ∈ (if b then {u | 0 ≤ u 0} else {u | u 0 ≤ 0}) ∧ A b = T}) →
      (∀ k, ‖semismoothNewtonIter F selectV y₀ (k + 1)‖ ≤
        M * ‖semismoothNewtonIter F selectV y₀ k‖ ^ 2) ∧
        ConvergesQQuadraticallyTo (semismoothNewtonIter F selectV y₀) 0 := by
  intro e₀ e₁ F A
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let P : Bool → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun b ↦ if b then {u | 0 ≤ u 0} else {u | u 0 ≤ 0}
  have hcont : Continuous F :=
    (((p₀.continuous.max continuous_const).add p₀.continuous).smul continuous_const).add
      (p₁.continuous.smul continuous_const)
  have hP_closed : ∀ b, IsClosed (P b) := fun b ↦ by
    cases b <;> [exact isClosed_le p₀.continuous continuous_const;
      exact isClosed_le continuous_const p₀.continuous]
  have hP_conv : ∀ b, Convex ℝ (P b) := fun b ↦ by
    cases b <;> intro _ hx _ hy _ _ ha hc _
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
        (mul_nonpos_of_nonneg_of_nonpos hc hy)
    · exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hc hy)
  have hP_cov : ⋃ b, P b = Set.univ := Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr <|
    (le_total 0 (u 0)).elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  have hF_eq : ∀ b, ∀ u ∈ P b, F u = A b u + 0 := fun b u hu ↦ by
    cases b <;> [have hu0 : u 0 ≤ 0 := hu; have hu0 : 0 ≤ u 0 := hu]
    · ext i; fin_cases i <;> simp [F, A, e₀, e₁, max_eq_right hu0]
    · ext i; fin_cases i <;> simp [F, A, e₀, e₁, EuclideanSpace.proj, max_eq_left hu0, two_mul]
  have hstrong := isStronglySemismoothWrtAt_piecewiseAffine_convex hcont hP_closed hP_conv hP_cov A
    (fun _ ↦ 0) hF_eq 0
  have hunit0 : ∀ V ∈ ({T | ∃ b, (0 : EuclideanSpace ℝ (Fin 2)) ∈ P b ∧ A b = T} :
      Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))), IsUnit V := by
    rintro _ ⟨b, _, rfl⟩; cases b
    · exact isUnit_one
    · rw [isUnit_clm_iff_injective]; intro u w huw
      have h0 := congrFun (congrArg WithLp.ofLp huw) 0
      have h1 := congrFun (congrArg WithLp.ofLp huw) 1
      simp only [A, ↓reduceIte, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, e₀, e₁,
        EuclideanSpace.proj, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
        at h0 h1
      ext i; fin_cases i <;> dsimp at h0 h1 ⊢ <;> linarith
  obtain ⟨δ, hδ, M, hM, _, hiter, _⟩ :=
    exists_ball_semismoothNewton_qQuadratic (by simp [F] : F 0 = 0) hstrong hunit0
  exact ⟨δ, hδ, M, hM, fun y₀ hy₀ selectV hsel ↦
    let ⟨_, _, hrec, hq⟩ := hiter y₀ hy₀ selectV hsel; ⟨fun k ↦ by simpa using hrec k, hq⟩⟩

private lemma abs_mul_abs_sub_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(x * |x| - y * |y|)| ≤ 2 * |x - y| := by
  have haux : ∀ {u v : ℝ}, |u| ≤ 1 → |v| ≤ 1 → v ≤ u → |(u * |u| - v * |v|)| ≤ 2 * |u - v| :=
    fun {u v} hu hv hvu ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
      rcases le_total 0 v with hv0 | hv0
      · have hu0 : 0 ≤ u := hv0.trans hvu
        rw [abs_of_nonneg hu0, abs_of_nonneg hv0, abs_of_nonneg (by nlinarith)]
        nlinarith [abs_of_nonneg hu0 ▸ hu, abs_of_nonneg hv0 ▸ hv]
      · rcases le_total 0 u with hu0 | hu0
        · rw [abs_of_nonneg hu0, abs_of_nonpos hv0, abs_of_nonneg (by nlinarith)]
          nlinarith [abs_of_nonneg hu0 ▸ hu, abs_of_nonpos hv0 ▸ hv]
        · rw [abs_of_nonpos hu0, abs_of_nonpos hv0, abs_of_nonneg (by nlinarith)]
          nlinarith [abs_of_nonpos hu0 ▸ hu, abs_of_nonpos hv0 ▸ hv]
  exact (le_total y x).elim (haux hx hy) fun h ↦ by simpa [abs_sub_comm] using haux hy hx h

/-- The signed-square map `x ↦ x * |x|` on `ℝ` is strongly semismooth at `0` with respect to
`x ↦ {(2 * |x|) • ContinuousLinearMap.id ℝ ℝ}`. -/
theorem isStronglySemismoothWrtAt_mul_abs_zero :
    IsStronglySemismoothWrtAt (fun x : ℝ ↦ x * |x|)
      (fun x : ℝ ↦ {(2 * |x|) • ContinuousLinearMap.id ℝ ℝ}) 0 := by
  have hlip : LipschitzOnWith 2 (fun x : ℝ ↦ x * |x|) (Metric.closedBall (0 : ℝ) 1) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      simpa [Metric.mem_closedBall, Real.dist_eq] using abs_mul_abs_sub_le
        (by simpa [Metric.mem_closedBall, Real.dist_eq] using hx)
        (by simpa [Metric.mem_closedBall, Real.dist_eq] using hy)
  have husc : IsCompactUSCAt (fun x : ℝ ↦ {(2 * |x|) • ContinuousLinearMap.id ℝ ℝ}) 0 := by
    refine ⟨isCompact_singleton, fun ε hε ↦ ?_⟩
    have hcont : Continuous (fun x : ℝ ↦ (2 * |x|) • ContinuousLinearMap.id ℝ ℝ) :=
      (continuous_const.mul continuous_abs).smul continuous_const
    refine (hcont.continuousAt.eventually (Metric.ball_mem_nhds _ hε)).mono fun y hy ↦
      ⟨singleton_nonempty _, fun M hM ↦ ⟨_, mem_singleton _, ?_⟩⟩
    rw [mem_singleton_iff.mp hM]; simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hdir : HasRightDirDerivAt (fun x : ℝ ↦ x * |x|) (0 : ℝ →L[ℝ] ℝ) 0 := fun v ↦ by
    refine (show Tendsto (fun t : ℝ ↦ |t| * (v * |v|)) (𝓝[>] 0) (𝓝 0) by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const
        (v * |v|)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
    simp only [zero_add, zero_mul, sub_zero, smul_eq_mul, abs_mul, abs_of_pos ht0]
    field_simp [ht0.ne']
  refine ⟨⟨2, Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 zero_lt_one, hlip⟩,
    husc, ⟨0, hdir⟩, 1, zero_le_one, Eventually.of_forall fun h M hM ↦ ?_⟩
  rw [mem_singleton_iff.mp hM]
  simp only [zero_add, zero_mul, sub_zero, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Real.norm_eq_abs, one_mul]
  exact (by rw [show h * |h| - 2 * |h| * h = -(h * |h|) by ring,
    abs_neg, abs_mul, abs_abs, sq] : |h * |h| - 2 * |h| * h| = |h| ^ 2).le

/-- Exact closed-form iterates of the undamped semismooth Newton method for `x ↦ x * |x|` on `ℝ`. -/
theorem semismoothNewtonIter_mul_abs (y₀ : ℝ) :
    ∀ k, semismoothNewtonIter (fun x : ℝ ↦ x * |x|)
      (fun x : ℝ ↦ (2 * |x|) • ContinuousLinearMap.id ℝ ℝ) y₀ k = (1 / 2 : ℝ) ^ k * y₀ := by
  have hstep : ∀ y : ℝ, semismoothNewtonStep (fun x : ℝ ↦ x * |x|)
      (fun x : ℝ ↦ (2 * |x|) • ContinuousLinearMap.id ℝ ℝ) y = (1 / 2 : ℝ) * y := fun y ↦ by
    by_cases hy : y = 0
    · simp [hy, semismoothNewtonStep_def]
    · have h2y : 2 * |y| ≠ 0 := mul_ne_zero two_ne_zero (abs_ne_zero.mpr hy)
      have hid : ∀ a b : ℝ, a * b = 1 →
          (a • ContinuousLinearMap.id ℝ ℝ) * (b • ContinuousLinearMap.id ℝ ℝ) = 1 :=
        fun a b hab ↦ ContinuousLinearMap.ext fun z ↦ by
          simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
            ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearMap.one_def]
          rw [← mul_assoc, hab, one_mul]
      let u : (ℝ →L[ℝ] ℝ)ˣ := ⟨(2 * |y|) • ContinuousLinearMap.id ℝ ℝ,
        (2 * |y|)⁻¹ • ContinuousLinearMap.id ℝ ℝ,
        hid _ _ (mul_inv_cancel₀ h2y), hid _ _ (inv_mul_cancel₀ h2y)⟩
      rw [semismoothNewtonStep_def, show Ring.inverse ((2 * |y|) • ContinuousLinearMap.id ℝ ℝ) =
        (2 * |y|)⁻¹ • ContinuousLinearMap.id ℝ ℝ from Ring.inverse_unit u]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      field_simp [abs_ne_zero.mpr hy]; ring
  exact Nat.rec (by simp) fun _ ih ↦ by rw [semismoothNewtonIter_succ, hstep, ih, pow_succ']; ring

/-- **Sharpness of Jacobian nonsingularity (`x ↦ x * |x|` on `ℝ`).** -/
private theorem exists_mul_abs_singular_newton_sharpness_witness :
    let F : ℝ → ℝ := fun x ↦ x * |x|
    let selectV : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ (2 * |x|) • ContinuousLinearMap.id ℝ ℝ
    F 0 = 0 ∧ IsStronglySemismoothWrtAt F (fun x ↦ {selectV x}) 0 ∧ ¬ IsUnit (selectV 0) ∧
      ∀ δ > 0, ∃ y₀ ∈ Metric.ball (0 : ℝ) δ,
        ¬ ConvergesQSuperlinearlyTo (semismoothNewtonIter F selectV y₀) 0 ∧
        ¬ ConvergesQQuadraticallyTo (semismoothNewtonIter F selectV y₀) 0 ∧
        ∀ r < (1 / 2 : ℝ), ¬ ConvergesQLinearlyTo (semismoothNewtonIter F selectV y₀) 0 r := by
  refine ⟨by simp, isStronglySemismoothWrtAt_mul_abs_zero, fun hu ↦ ?_, fun δ hδ ↦ ?_⟩
  · have h01 : (0 : ℝ) = 1 := (isUnit_clm_iff_bijective.mp hu).1
      (show ((2 * |(0 : ℝ)|) • ContinuousLinearMap.id ℝ ℝ) 0 =
        ((2 * |(0 : ℝ)|) • ContinuousLinearMap.id ℝ ℝ) 1 by simp)
    norm_num at h01
  · let y₀ : ℝ := δ / 2
    have hy₀_pos : 0 < y₀ := half_pos hδ
    have hnot_qlin : ∀ r < (1 / 2 : ℝ),
        ¬ ConvergesQLinearlyTo (semismoothNewtonIter (fun x : ℝ ↦ x * |x|)
          (fun x : ℝ ↦ (2 * |x|) • ContinuousLinearMap.id ℝ ℝ) y₀) 0 r := fun r hr hq ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp hq.2.2
      have hstep := hN N le_rfl
      rw [semismoothNewtonIter_mul_abs, semismoothNewtonIter_mul_abs] at hstep
      have hp1 : 0 < (1 / 2 : ℝ) ^ (N + 1) * y₀ := by positivity
      have hp2 : 0 < (1 / 2 : ℝ) ^ N * y₀ := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_pos hp1, Real.dist_eq, sub_zero, abs_of_pos hp2,
        pow_succ', mul_assoc] at hstep
      linarith [le_of_mul_le_mul_right hstep hp2]
    have hnot_sup : ¬ ConvergesQSuperlinearlyTo (semismoothNewtonIter (fun x : ℝ ↦ x * |x|)
        (fun x : ℝ ↦ (2 * |x|) • ContinuousLinearMap.id ℝ ℝ) y₀) 0 := fun hsup ↦
      hnot_qlin (1 / 4) (by norm_num) (hsup.convergesQLinearlyTo (by norm_num) (by norm_num))
    have hy₀_ball : y₀ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy₀_pos]; exact half_lt_self hδ
    exact ⟨y₀, hy₀_ball, hnot_sup, fun hquad ↦ hnot_sup hquad.convergesQSuperlinearlyTo, hnot_qlin⟩

/-- **Singular projection non-Q-linear sharpness witness on `EuclideanSpace ℝ (Fin 2)`.** -/
private theorem exists_proj_singular_nonQLinear_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let P₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj (0 : Fin 2)).smulRight e₀
    P₀ 0 = 0 ∧ IsStronglySemismoothWrtAt (fun u ↦ P₀ u) (fun _ ↦ {P₀}) 0 ∧ ¬ IsUnit P₀ ∧
      ∀ δ > 0, ∃ y₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
        ∀ r : ℝ, ¬ ConvergesQLinearlyTo (semismoothNewtonIter (fun u ↦ P₀ u) (fun _ ↦ P₀) y₀)
          0 r := by
  intro e₀ P₀
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hnot_unit : ¬ IsUnit P₀ := fun hu ↦ by
    have he10 : e₁ = 0 := (isUnit_clm_iff_injective.mp hu)
      (by ext i; simp [P₀, e₀, e₁, EuclideanSpace.proj])
    have h1 : (1 : ℝ) = 0 := by simpa [e₁] using congrFun (congrArg WithLp.ofLp he10) 1
    norm_num at h1
  refine ⟨map_zero P₀, by simpa only [add_zero] using isStronglySemismoothWrtAt_affine P₀ 0 0,
    hnot_unit, fun δ hδ ↦ ?_⟩
  let y₀ : EuclideanSpace ℝ (Fin 2) := (δ / 2) • e₀
  have hy₀_norm : ‖y₀‖ = δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hδ).le]; simp [e₀, PiLp.norm_single]
  have hiter : ∀ k, semismoothNewtonIter (fun u ↦ P₀ u) (fun _ ↦ P₀) y₀ k = y₀ :=
    Nat.rec rfl fun _ ih ↦ by
      rw [semismoothNewtonIter_succ, ih, semismoothNewtonStep_def,
        Ring.inverse_non_unit P₀ hnot_unit, zero_apply, sub_zero]
  refine ⟨y₀, by rw [Metric.mem_ball, dist_zero_right, hy₀_norm]; exact half_lt_self hδ,
    fun r hq ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hq.2.2
  have hstep := hN N le_rfl
  rw [hiter (N + 1), hiter N, dist_zero_right, hy₀_norm] at hstep
  nlinarith [half_pos hδ, hq.2.1]

/-- Positive Robinson–Hoffman witness on `ℝ` (`x ↦ min (max x 0) 1` on `Set.Icc (-1) 2`). -/
private theorem exists_clampedRamp_polyhedral_error_bound_Icc_witness :
    ∃ κ > 0, ∀ x ∈ Set.Icc (-1 : ℝ) 2,
      κ * Metric.infDist x {z : ℝ | min (max z 0) 1 = 0} ≤ ‖min (max x 0) 1‖ := by
  let P : Fin 3 → Set ℝ := ![Set.Iic 0, Set.Icc 0 1, Set.Ici 1]
  let L : Fin 3 → ℝ →L[ℝ] ℝ := ![0, ContinuousLinearMap.id ℝ ℝ, 0]
  let c : Fin 3 → ℝ := ![0, 0, 1]
  have hP : ∀ i, TauCeti.IsConvexPolyhedron (P i) := fun i ↦ by
    fin_cases i
    · simpa [P, Set.Iic] using
        TauCeti.isConvexPolyhedron_setOf_le (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
    · exact TauCeti.isConvexPolyhedron_Icc 0 1
    · convert TauCeti.isConvexPolyhedron_setOf_le (ContinuousAffineMap.const ℝ ℝ 1 -
        (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap) using 1
      ext x; simp [P, Set.Ici]
  have hG : ∀ i, ∀ x ∈ P i, min (max x 0) 1 = L i x + c i := fun i x hx ↦ by
    fin_cases i
    · simp [L, c, max_eq_right hx]
    · simp [L, c, max_eq_left hx.1, min_eq_left hx.2]
    · simp [L, c, max_eq_left (zero_le_one.trans hx), min_eq_right hx]
  have hcov : Set.Icc (-1 : ℝ) 2 ⊆ ⋃ i, P i := fun x _ ↦ Set.mem_iUnion.mpr <|
    (le_total x 0).elim (fun hx0 ↦ ⟨0, hx0⟩) fun hx0 ↦
      (le_total x 1).elim (fun hx1 ↦ ⟨1, hx0, hx1⟩) (fun hx1 ↦ ⟨2, hx1⟩)
  exact exists_piecewiseAffine_polyhedral_error_bound hP hG
    ⟨0, by simp⟩ (Metric.isBounded_Icc (-1 : ℝ) 2) hcov

/-- **Sharpness of boundedness (`S = Set.univ` on `ℝ`).** -/
theorem not_exists_clampedRamp_error_bound_univ :
    ¬ ∃ κ > 0, ∀ x ∈ (Set.univ : Set ℝ),
      κ * Metric.infDist x {z : ℝ | min (max z 0) 1 = 0} ≤ ‖min (max x 0) 1‖ := by
  rintro ⟨κ, hκ_pos, hκ⟩
  let x : ℝ := max 1 (2 / κ)
  have hx1 : 1 ≤ x := le_max_left 1 (2 / κ)
  have hinf : x ≤ Metric.infDist x {z : ℝ | min (max z 0) 1 = 0} := by
    refine (Metric.le_infDist ⟨0, by simp⟩).mpr fun z hz ↦ ?_
    have hz0 : z ≤ 0 := by_contra fun hgt ↦
      (lt_min (lt_max_of_lt_left (lt_of_not_ge hgt)) zero_lt_one).ne' hz
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  have hbound := hκ x (mem_univ x)
  rw [max_eq_left (zero_le_one.trans hx1), min_eq_right hx1, Real.norm_eq_abs, abs_one] at hbound
  have hge2 : 2 ≤ κ * x := (mul_div_cancel₀ (2 : ℝ) hκ_pos.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (le_max_right 1 (2 / κ)) hκ_pos.le)
  linarith [(mul_le_mul_of_nonneg_left hinf hκ_pos.le).trans hbound]

/-- **Sharpness of piecewise-affine polyhedrality (`x ↦ x ^ 2` on `Set.Icc (-1) 1`).** -/
theorem not_exists_sq_error_bound_Icc :
    ¬ ∃ κ > 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      κ * Metric.infDist x {z : ℝ | z ^ 2 = 0} ≤ ‖x ^ 2‖ := by
  rintro ⟨κ, hκ_pos, hκ⟩
  let x : ℝ := min (1 / 2) (κ / 2)
  have hx_pos : 0 < x := lt_min (by norm_num) (half_pos hκ_pos)
  have hZ : {z : ℝ | z ^ 2 = 0} = {0} := by ext z; simp
  have hbound := hκ x ⟨by linarith, (min_le_left _ _).trans (by norm_num)⟩
  rw [hZ, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos hx_pos,
    Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hx_pos)] at hbound
  nlinarith [min_le_right (1 / 2) (κ / 2)]

end Witnesses

end PaperLib.Optimization
