module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Inner-Ball Radius and Schütt–Werner Proximal Resolvent Tail Bound

This module defines the inner-ball radius `Convex.innerBallRadius` and radial radius
`Convex.radialRadius` of a subset of a real normed space, establishes attainment and upper
semicontinuity of `Convex.innerBallRadius` on compact sets, proves the supporting outer-normal
inequality for boundary points admitting an interior ball, and derives Schütt–Werner's convex
function tail bound via the $1$-Lipschitz Minty proximal resolvent.

## Main declarations

- **Inner-ball & radial radius API**: `Convex.innerBallRadius`, `Convex.innerBallRadius_def`,
  `Convex.innerBallRadius_nonneg`, `Convex.innerBallRadius_empty`,
  `Convex.bddAbove_innerBallRadius_set`, `Convex.le_innerBallRadius_of_closedBall_subset`,
  `Convex.exists_closedBall_innerBallRadius`, `Convex.isClosed_setOf_le_innerBallRadius`,
  `Convex.radialRadius`, `Convex.radialRadius_def`, `Convex.radialRadius_nonneg`,
  `Convex.radialRadius_empty`.
- **Supporting outer-normal & proximal resolvent tail bound**:
  `Convex.inner_sub_le_zero_of_closedBall_subset`, `Convex.schutt_werner_convex_tail_bound`.
-/

open MeasureTheory Metric Module Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Convex

/-! ### 1. Inner-ball radius and radial radius API -/

section InnerBallRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **inner-ball radius** of a set `K ⊆ E` at `x ∈ E`: the supremum of radii `r ≥ 0` of
closed balls `closedBall c r ⊆ K` containing `x`. -/
@[expose] public noncomputable def innerBallRadius (K : Set E) (x : E) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ c : E, closedBall c r ⊆ K ∧ x ∈ closedBall c r}

omit [NormedSpace ℝ E] in
public theorem innerBallRadius_def (K : Set E) (x : E) :
    innerBallRadius K x =
      sSup {r : ℝ | 0 ≤ r ∧ ∃ c : E, closedBall c r ⊆ K ∧ x ∈ closedBall c r} := rfl

omit [NormedSpace ℝ E] in
public theorem innerBallRadius_nonneg (K : Set E) (x : E) : 0 ≤ innerBallRadius K x :=
  Real.sSup_nonneg fun _ h ↦ h.1

omit [NormedSpace ℝ E] in
@[simp, grind =]
public theorem innerBallRadius_empty (x : E) : innerBallRadius (∅ : Set E) x = 0 := by
  have hs : {r : ℝ | 0 ≤ r ∧ ∃ c : E, closedBall c r ⊆ (∅ : Set E) ∧ x ∈ closedBall c r} =
      ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, hc, hxc⟩ ↦ hc hxc
  rw [innerBallRadius_def, hs, Real.sSup_empty]

/-- The **radial radius** $\rho_K(u) = \sup \{r \ge 0 \mid r u \in K\}$ of a set `K ⊆ E` in
direction `u`. -/
@[expose] public noncomputable def radialRadius (K : Set E) (u : E) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ r • u ∈ K}

public theorem radialRadius_def (K : Set E) (u : E) :
    radialRadius K u = sSup {r : ℝ | 0 ≤ r ∧ r • u ∈ K} := rfl

public theorem radialRadius_nonneg (K : Set E) (u : E) : 0 ≤ radialRadius K u :=
  Real.sSup_nonneg fun _ h ↦ h.1

@[simp, grind =]
public theorem radialRadius_empty (u : E) : radialRadius (∅ : Set E) u = 0 := by
  have hs : {r : ℝ | 0 ≤ r ∧ r • u ∈ (∅ : Set E)} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h⟩ ↦ h
  rw [radialRadius_def, hs, Real.sSup_empty]

private lemma mem_innerBallRadius_set_le [Nontrivial E] {K : Set E} {R : ℝ}
    (hR : ∀ y ∈ K, ‖y‖ ≤ R) (x : E) {r : ℝ}
    (hr : r ∈ {r : ℝ | 0 ≤ r ∧ ∃ c : E, closedBall c r ⊆ K ∧ x ∈ closedBall c r}) :
    r ≤ 2 * R := by
  rcases hr with ⟨hr0, c, hcK, _⟩; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hc_le : ‖c‖ ≤ R := hR c (hcK (mem_closedBall_self hr0))
  have hce_le : ‖c + r • e‖ ≤ R := hR _ <| hcK <| by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr0, he, mul_one]
  calc r = ‖(c + r • e) - c‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0, he, mul_one]
    _ ≤ ‖c + r • e‖ + ‖c‖ := norm_sub_le _ _
    _ ≤ 2 * R := by linarith

public theorem bddAbove_innerBallRadius_set [Nontrivial E] {K : Set E}
    (hK : Bornology.IsBounded K) (x : E) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∃ c : E, closedBall c r ⊆ K ∧ x ∈ closedBall c r} := by
  obtain ⟨R, _, hR⟩ := hK.exists_pos_norm_le
  exact ⟨2 * R, fun _ hr ↦ mem_innerBallRadius_set_le hR x hr⟩

public theorem le_innerBallRadius_of_closedBall_subset [Nontrivial E] {K : Set E}
    (hK : Bornology.IsBounded K) {c x : E} {r : ℝ} (hr : 0 ≤ r) (hcK : closedBall c r ⊆ K)
    (hxc : x ∈ closedBall c r) : r ≤ innerBallRadius K x :=
  le_csSup (bddAbove_innerBallRadius_set hK x) ⟨hr, c, hcK, hxc⟩

private lemma closedBall_subset_of_tendsto {K : Set E} (hK_closed : IsClosed K)
    {c_seq : ℕ → E} {r_seq : ℕ → ℝ} {c : E} {r : ℝ} (hc_lim : Tendsto c_seq atTop (𝓝 c))
    (hr_lim : Tendsto r_seq atTop (𝓝 r)) (hr_pos : 0 < r)
    (hsub : ∀ k, closedBall (c_seq k) (r_seq k) ⊆ K) : closedBall c r ⊆ K := by
  intro y hy; rw [mem_closedBall, dist_eq_norm] at hy
  have hy_lim : Tendsto (fun k ↦ c_seq k + (r_seq k / r) • (y - c)) atTop (𝓝 y) := by
    have h1 := ((hr_lim.div_const r).smul (tendsto_const_nhds (x := y - c)))
    rw [div_self hr_pos.ne', one_smul] at h1; simpa using hc_lim.add h1
  refine hK_closed.mem_of_tendsto hy_lim ?_
  filter_upwards [hr_lim.eventually (Ioi_mem_nhds (half_lt_self hr_pos))] with k hk
  refine hsub k ?_
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_nonneg (by linarith) hr_pos.le)]
  exact (mul_le_mul_of_nonneg_left hy (div_nonneg (by linarith) hr_pos.le)).trans_eq
    (div_mul_cancel₀ _ hr_pos.ne')

/-- For a compact set `K` in a nontrivial normed space, the inner-ball radius at any
`x ∈ K` is attained by a closed ball inside `K` containing `x`. -/
public theorem exists_closedBall_innerBallRadius [Nontrivial E] {K : Set E}
    (hK : IsCompact K) {x : E} (hx : x ∈ K) :
    ∃ c : E, closedBall c (innerBallRadius K x) ⊆ K ∧
      x ∈ closedBall c (innerBallRadius K x) := by
  set r := innerBallRadius K x
  rcases (innerBallRadius_nonneg K x).eq_or_lt with hr0 | hr_pos
  · exact ⟨x, by dsimp [r]; rw [← hr0, closedBall_zero]; exact singleton_subset_iff.mpr hx,
      by dsimp [r]; rw [← hr0]; exact mem_closedBall_self le_rfl⟩
  · set S := {ρ : ℝ | 0 ≤ ρ ∧ ∃ c : E, closedBall c ρ ⊆ K ∧ x ∈ closedBall c ρ}
    have hS_ne : S.Nonempty := ⟨0, le_rfl, x, by simpa using hx, by simp⟩
    have hex (k : ℕ) : ∃ ρ ∈ S, r - 1 / ((k : ℝ) + 1) < ρ :=
      exists_lt_of_lt_csSup hS_ne (by
        change _ < r; linarith [one_div_pos.mpr (by positivity : 0 < (k : ℝ) + 1)])
    choose ρ_seq hρ_mem hρ_gt using hex
    have hρ_lim : Tendsto ρ_seq atTop (𝓝 r) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))
        tendsto_const_nhds (fun k ↦ (hρ_gt k).le)
        (fun k ↦ le_csSup (bddAbove_innerBallRadius_set hK.isBounded x) (hρ_mem k))
    choose c_seq hc_sub hxc using fun k ↦ (hρ_mem k).2
    obtain ⟨c, _, φ, hφ_mono, hφ_lim⟩ :=
      hK.tendsto_subseq (fun k ↦ hc_sub k (mem_closedBall_self (hρ_mem k).1))
    exact ⟨c, closedBall_subset_of_tendsto hK.isClosed hφ_lim
      (hρ_lim.comp hφ_mono.tendsto_atTop) hr_pos (fun k ↦ hc_sub (φ k)),
      mem_closedBall.mpr <| le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hφ_lim)
        (hρ_lim.comp hφ_mono.tendsto_atTop)
        (Eventually.of_forall fun k ↦ mem_closedBall.mp (hxc (φ k)))⟩

/-- For a compact set `K` in a nontrivial normed space and any `τ : ℝ`, the superlevel
set `{x : E | τ ≤ innerBallRadius K x}` is closed. -/
public theorem isClosed_setOf_le_innerBallRadius [Nontrivial E] {K : Set E}
    (hK : IsCompact K) (τ : ℝ) : IsClosed {x : E | τ ≤ innerBallRadius K x} := by
  by_cases hτ : τ ≤ 0
  · rw [show {x : E | τ ≤ innerBallRadius K x} = univ from
      eq_univ_iff_forall.mpr fun x ↦ hτ.trans (innerBallRadius_nonneg K x)]; exact isClosed_univ
  · push Not at hτ; rw [← isSeqClosed_iff_isClosed]
    intro x_seq x hx_mem hx_lim; obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
    have hx_in_K (k : ℕ) : x_seq k ∈ K := by
      by_contra hnot
      have hemp : {r : ℝ | 0 ≤ r ∧ ∃ c : E, closedBall c r ⊆ K ∧ x_seq k ∈ closedBall c r} =
          ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, hcK, hxc⟩ ↦ hnot (hcK hxc)
      have hk := hx_mem k; rw [mem_ofPred_eq, innerBallRadius_def, hemp, Real.sSup_empty] at hk
      linarith
    choose c_seq hc_sub hxc using fun k ↦ exists_closedBall_innerBallRadius hK (hx_in_K k)
    have hr_mem (k : ℕ) : (c_seq k, innerBallRadius K (x_seq k)) ∈ K ×ˢ Icc τ (2 * R) :=
      ⟨hc_sub k (mem_closedBall_self (innerBallRadius_nonneg K _)), hx_mem k,
        csSup_le ⟨0, le_rfl, x_seq k, by simpa using hx_in_K k, by simp⟩
          (fun _ hr ↦ mem_innerBallRadius_set_le hR (x_seq k) hr)⟩
    obtain ⟨⟨c, r⟩, ⟨_, hrτ, _⟩, φ, hφ_mono, hφ_lim⟩ :=
      (hK.prod isCompact_Icc).tendsto_subseq hr_mem
    have hc_lim := (continuous_fst.tendsto (c, r)).comp hφ_lim
    have hr_lim := (continuous_snd.tendsto (c, r)).comp hφ_lim
    have hxc' : x ∈ closedBall c r := mem_closedBall.mpr <|
      le_of_tendsto_of_tendsto ((hx_lim.comp hφ_mono.tendsto_atTop).dist hc_lim) hr_lim
        (Eventually.of_forall fun k ↦ mem_closedBall.mp (hxc (φ k)))
    exact hrτ.trans (le_innerBallRadius_of_closedBall_subset hK.isBounded
      (lt_of_lt_of_le hτ hrτ).le (closedBall_subset_of_tendsto hK.isClosed hc_lim hr_lim
        (lt_of_lt_of_le hτ hrτ) (fun k ↦ hc_sub (φ k))) hxc')

end InnerBallRadius

section OuterNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If a closed ball `closedBall c r ⊆ K` (`0 < r`) of a convex set `K` touches a boundary point
`x ∉ interior K`, then `r⁻¹ • (x - c)` is an outer normal vector to `K` at `x`. -/
public theorem inner_sub_le_zero_of_closedBall_subset {K : Set E} (hK_conv : Convex ℝ K)
    {c x : E} {r : ℝ} (hr : 0 < r) (hcK : closedBall c r ⊆ K) (hxc : x ∈ closedBall c r)
    (hx_fr : x ∉ interior K) : ∀ y ∈ K, ⟪y - x, r⁻¹ • (x - c)⟫ ≤ 0 := by
  have hnorm : ‖x - c‖ = r := le_antisymm (mem_closedBall_iff_norm.mp hxc) <| by
    by_contra hlt; push Not at hlt
    exact hx_fr (interior_maximal (ball_subset_closedBall.trans hcK) isOpen_ball
      (mem_ball_iff_norm.mpr hlt))
  intro y hy; by_contra hpos; push Not at hpos
  have hpos' : 0 < ⟪x - c, y - x⟫ := by
    rw [real_inner_smul_right, real_inner_comm] at hpos
    exact pos_of_mul_pos_right hpos (inv_nonneg.mpr hr.le)
  have hden : 0 < ‖y - c‖ ^ 2 + 2 * ⟪x - c, y - x⟫ := by positivity
  let θ : ℝ := min (1 / 2) (⟪x - c, y - x⟫ / (‖y - c‖ ^ 2 + 2 * ⟪x - c, y - x⟫))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hpos' hden)
  have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hball : ‖x - ((1 - θ) • c + θ • y)‖ < (1 - θ) * r := by
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (sub_nonneg.mpr hθ1.le) hr.le) ?_
    have h_inner_eq : ⟪x - c, y - c⟫ = r ^ 2 + ⟪x - c, y - x⟫ := by
      rw [show y - c = (x - c) + (y - x) by abel, inner_add_right,
        real_inner_self_eq_norm_sq, hnorm]
    rw [show x - ((1 - θ) • c + θ • y) = (x - c) - θ • (y - c) by module, @norm_sub_sq_real,
      inner_smul_right, norm_smul, Real.norm_of_nonneg hθ0.le, hnorm, h_inner_eq]
    have hθ_mul : θ * (‖y - c‖ ^ 2 + 2 * ⟪x - c, y - x⟫) ≤ ⟪x - c, y - x⟫ :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    have h1 : θ ^ 2 * ‖y - c‖ ^ 2 ≤ θ * ‖y - c‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith [sq_nonneg θ, sq_nonneg r]
  have hsub : ball ((1 - θ) • c + θ • y) ((1 - θ) * r) ⊆ K := fun z hz ↦ by
    let w : E := c + (1 - θ)⁻¹ • (z - ((1 - θ) • c + θ • y))
    have hw : w ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hθ1.le)),
        inv_mul_le_iff₀ (sub_pos.mpr hθ1)]
      exact (mem_ball_iff_norm.mp hz).le
    rw [show z = (1 - θ) • w + θ • y by
      dsimp [w]; rw [smul_add, smul_smul, mul_inv_cancel₀ (sub_pos.mpr hθ1).ne', one_smul]; abel]
    exact hK_conv (hcK hw) hy (sub_nonneg.mpr hθ1.le) hθ0.le (sub_add_cancel 1 θ)
  exact hx_fr (interior_maximal hsub isOpen_ball (mem_ball_iff_norm.mpr hball))

end OuterNormal

/-! ### 2. Proximal resolvent and Schütt–Werner convex-function tail bound -/

section SchuttWernerResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma exists_prox_minimizer {F : H → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hF_lip : ∀ x y : H, |F x - F y| ≤ M * ‖x - y‖) {t : ℝ} (ht : 0 < t) (w : H) :
    ∃ x : H, ∀ z : H, F x + ‖x - w‖ ^ 2 / (2 * t) ≤ F z + ‖z - w‖ ^ 2 / (2 * t) := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / (M + 1), div_pos hε (by positivity), fun y hy ↦ by
      rw [dist_eq_norm] at hy; rw [Real.dist_eq]
      exact (hF_lip y x).trans_lt (by
        nlinarith [norm_nonneg (y - x), mul_div_cancel₀ ε (by positivity : M + 1 ≠ 0)])⟩
  let R₀ : ℝ := 2 * t * M + 1
  obtain ⟨x, _, hx_min⟩ := (isCompact_closedBall w R₀).exists_isMinOn
    ⟨w, mem_closedBall_self (by positivity)⟩
    (hF_cont.add (((continuous_id.sub continuous_const).norm.pow 2).div_const _)).continuousOn
  refine ⟨x, fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall w R₀
  · exact hx_min hz
  · rw [mem_closedBall, dist_eq_norm, not_le] at hz
    have hFz : F w - M * ‖z - w‖ ≤ F z := by
      have := (abs_le.mp (hF_lip w z)).2; rw [norm_sub_rev] at this; linarith
    have hzw_pos : 0 < ‖z - w‖ := lt_trans (by positivity) hz
    have hsq : M * ‖z - w‖ < ‖z - w‖ ^ 2 / (2 * t) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [show M * ‖z - w‖ * (2 * t) < R₀ * ‖z - w‖ by dsimp [R₀]; nlinarith]
    exact (hx_min (mem_closedBall_self (by positivity))).trans <| by
      change F w + ‖w - w‖ ^ 2 / (2 * t) ≤ F z + ‖z - w‖ ^ 2 / (2 * t)
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, add_zero]; linarith

omit [FiniteDimensional ℝ H] in
private lemma mem_subdifferential_of_prox_minimizer {F : H → ℝ} (hF_conv : ConvexOn ℝ univ F)
    {t : ℝ} (ht : 0 < t) {w x : H}
    (hx : ∀ z : H, F x + ‖x - w‖ ^ 2 / (2 * t) ≤ F z + ‖z - w‖ ^ 2 / (2 * t)) :
    ∀ z : H, F x + ⟪t⁻¹ • (w - x), z - x⟫ ≤ F z := by
  intro z; suffices h : ⟪t⁻¹ • (w - x), z - x⟫ ≤ F z - F x by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hθ_lim : Tendsto (fun θ : ℝ ↦ θ * ‖z - x‖ ^ 2 / (2 * t)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun θ : ℝ ↦ θ * ‖z - x‖ ^ 2 / (2 * t)) := by fun_prop
    simpa only [zero_mul, zero_div] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, hθ_small, ⟨hθ_pos, hθ_lt⟩⟩ :=
    ((hθ_lim.eventually (Iio_mem_nhds hε)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have h1 := hF_conv.2 (mem_univ x) (mem_univ z) (sub_nonneg.mpr hθ_lt.le) hθ_pos.le
    (sub_add_cancel 1 θ)
  have hmin := hx ((1 - θ) • x + θ • z)
  rw [show ((1 - θ) • x + θ • z) - w = (x - w) + θ • (z - x) by module, @norm_add_sq_real,
    inner_smul_right, norm_smul, Real.norm_of_nonneg hθ_pos.le] at hmin
  have h1' : F ((1 - θ) • x + θ • z) - F x ≤ θ * (F z - F x) := by
    dsimp only [smul_eq_mul] at h1; linarith
  have hmin' : (F x - F ((1 - θ) • x + θ • z)) * (2 * t) ≤
      2 * θ * ⟪x - w, z - x⟫ + θ ^ 2 * ‖z - x‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hmin (by positivity : 0 ≤ 2 * t)
    field_simp [ht.ne'] at this ⊢; linarith
  have hkey : θ * (⟪t⁻¹ • (w - x), z - x⟫ - (F z - F x)) * (2 * t) ≤
      θ * (θ * ‖z - x‖ ^ 2 / (2 * t)) * (2 * t) := by
    rw [inner_smul_left, RCLike.conj_to_real, ← neg_sub x w, inner_neg_left]
    have h2t : θ * (t⁻¹ * -⟪x - w, z - x⟫ - (F z - F x)) * (2 * t) =
        -2 * θ * ⟪x - w, z - x⟫ - θ * (F z - F x) * (2 * t) := by field_simp [ht.ne']
    have h3t : θ * (θ * ‖z - x‖ ^ 2 / (2 * t)) * (2 * t) = θ ^ 2 * ‖z - x‖ ^ 2 := by
      field_simp [ht.ne']
    rw [h2t, h3t]; nlinarith [mul_le_mul_of_nonneg_right h1' (by positivity : 0 ≤ 2 * t)]
  linarith [le_of_mul_le_mul_left (le_of_mul_le_mul_right hkey (by positivity)) hθ_pos,
    mem_Iio.mp hθ_small]

omit [FiniteDimensional ℝ H] in
private lemma norm_sub_le_norm_add_smul_sub {F : H → ℝ} {t : ℝ} (ht : 0 ≤ t) {x₁ x₂ y₁ y₂ : H}
    (h₁ : ∀ z : H, F x₁ + ⟪y₁, z - x₁⟫ ≤ F z) (h₂ : ∀ z : H, F x₂ + ⟪y₂, z - x₂⟫ ≤ F z) :
    ‖x₁ - x₂‖ ≤ ‖(x₁ + t • y₁) - (x₂ + t • y₂)‖ := by
  have hmono : 0 ≤ ⟪x₁ - x₂, y₁ - y₂⟫ := by
    have a := h₁ x₂; have b := h₂ x₁; rw [← neg_sub x₁ x₂, inner_neg_right] at a
    rw [real_inner_comm, inner_sub_left]; linarith
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [show (x₁ + t • y₁) - (x₂ + t • y₂) = (x₁ - x₂) + t • (y₁ - y₂) by module,
    @norm_add_sq_real, inner_smul_right]
  nlinarith [sq_nonneg ‖t • (y₁ - y₂)‖]

omit [FiniteDimensional ℝ H] in
private lemma prox_minimizer_eq_of_subgrad {F : H → ℝ} {t : ℝ} (ht : 0 < t)
    {R : H → H} (hR_sub : ∀ w z, F (R w) + ⟪t⁻¹ • (w - R w), z - R w⟫ ≤ F z)
    {x y : H} (hy : ∀ z : H, F x + ⟪y, z - x⟫ ≤ F z) : R (x + t • y) = x := by
  have h := norm_sub_le_norm_add_smul_sub ht.le (hR_sub (x + t • y)) hy
  have heq : R (x + t • y) + t • (t⁻¹ • (x + t • y - R (x + t • y))) = x + t • y := by
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]; abel
  rwa [heq, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h

private lemma add_pow_sub_pow_le {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ R)
    (d : ℕ) : (a + b) ^ d - a ^ d ≤ (d : ℝ) * R ^ (d - 1) * b := by
  have hR : 0 ≤ R := by linarith
  have hdiff : (a + b) ^ d - a ^ d = b * ∑ k ∈ Finset.range d, (a + b) ^ k * a ^ (d - 1 - k) := by
    have h := geom_sum₂_mul (a + b) a d; rw [add_sub_cancel_left] at h; linarith
  rw [hdiff]
  have hterm : ∀ k ∈ Finset.range d, (a + b) ^ k * a ^ (d - 1 - k) ≤ R ^ (d - 1) := fun k hk ↦ by
    have hk_lt : k < d := Finset.mem_range.mp hk
    calc (a + b) ^ k * a ^ (d - 1 - k) ≤ R ^ k * R ^ (d - 1 - k) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hab k)
            (pow_le_pow_left₀ ha (by linarith) _) (by positivity) (by positivity)
      _ = R ^ (d - 1) := by rw [← pow_add, show k + (d - 1 - k) = d - 1 by omega]
  calc b * ∑ k ∈ Finset.range d, (a + b) ^ k * a ^ (d - 1 - k)
      ≤ b * ∑ _k ∈ Finset.range d, R ^ (d - 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hb
    _ = (d : ℝ) * R ^ (d - 1) * b := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Schütt–Werner convex-function tail bound** via the $1$-Lipschitz Minty resolvent:
for a globally Lipschitz convex function `F` on a finite-dimensional real inner product space,
any subset `S ⊆ ball 0 r₁` whose points admit a subgradient monotonicity defect at scale `t`
is contained in a measurable set `W` of volume at most `C * t`. -/
public theorem schutt_werner_convex_tail_bound [Nontrivial H] [MeasurableSpace H] [BorelSpace H]
    {F : H → ℝ} (hF_conv : ConvexOn ℝ univ F) {M : ℝ}
    (hF_lip : ∀ x y : H, |F x - F y| ≤ M * ‖x - y‖) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → 4 * t ≤ r₁ → ∀ S : Set H, S ⊆ ball (0 : H) r₁ →
      (∀ x₀ ∈ S, ∃ x₁ y₀ y₁ : H,
        (∀ z : H, F x₀ + ⟪y₀, z - x₀⟫ ≤ F z) ∧ (∀ z : H, F x₁ + ⟪y₁, z - x₁⟫ ≤ F z) ∧
        0 < ‖x₁ - x₀‖ ∧ ‖x₁ - x₀‖ < 2 * t ∧
        (1 / (2 * t)) * ‖x₁ - x₀‖ ^ 2 ≤ ⟪y₁ - y₀, x₁ - x₀⟫) →
      ∃ W : Set H, MeasurableSet W ∧ S ⊆ W ∧ volume W ≠ ⊤ ∧ volume.real W ≤ C * t := by
  classical
  set d : ℕ := finrank ℝ H; let η : ℝ := Real.sqrt 2 - 1
  have hη_pos : 0 < η := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hη_lt1 : η < 1 := by
    have : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
    linarith
  let c₂ : ℝ := (η / 4) ^ d; have hc₂_pos : 0 < c₂ := by positivity
  have hM0 : 0 ≤ M := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have h0 := (abs_nonneg (F v - F 0)).trans (hF_lip v 0)
    rw [sub_zero] at h0; exact nonneg_of_mul_nonneg_left h0 (norm_pos_iff.mpr hv)
  let ωH : ℝ := volume.real (ball (0 : H) 1)
  have hωH_pos : 0 < ωH :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_ne_top
  let U_rad : ℝ := 2 * r₁; let Rmax : ℝ := U_rad + (r₁ / 4) * M
  let C_ball : ℝ := ωH * (d : ℝ) * Rmax ^ (d - 1) * M
  refine ⟨5 ^ d * (C_ball + 1) / c₂, by positivity, fun {t} ht h4t S hS_sub hS_hyp ↦ ?_⟩
  choose R_raw hR_raw using fun w ↦ exists_prox_minimizer hM0 hF_lip ht w
  have hR_sub (w z : H) : F (R_raw w) + ⟪t⁻¹ • (w - R_raw w), z - R_raw w⟫ ≤ F z :=
    mem_subdifferential_of_prox_minimizer hF_conv ht (hR_raw w) z
  have hR_lip : LipschitzWith 1 R_raw := LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h := norm_sub_le_norm_add_smul_sub ht.le (hR_sub w₁) (hR_sub w₂)
    have heq (w : H) : R_raw w + t • (t⁻¹ • (w - R_raw w)) = w := by
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]; abel
    rwa [heq w₁, heq w₂] at h
  have hR_disp (w : H) : ‖w - R_raw w‖ ≤ t * M := by
    have hsub := hR_sub w
    have h_le : ‖t⁻¹ • (w - R_raw w)‖ ≤ M := by
      by_cases hy0 : t⁻¹ • (w - R_raw w) = 0
      · simpa [hy0] using hM0
      · have h1 := hsub (R_raw w + t⁻¹ • (w - R_raw w))
        rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
        have h2 := (abs_le.mp (hF_lip (R_raw w + t⁻¹ • (w - R_raw w)) (R_raw w))).2
        rw [add_sub_cancel_left] at h2
        exact le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.mpr hy0)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_le_iff₀ ht] at h_le
    linarith
  choose x₁ y₀ y₁ hy₀ hy₁ hh_pos hh_lt hmono_c using fun x₀ (hx₀ : x₀ ∈ S) ↦ hS_hyp x₀ hx₀
  let rad : H → ℝ := fun x₀ ↦ if hx₀ : x₀ ∈ S then 2 * ‖x₁ x₀ hx₀ - x₀‖ else 0
  have hrad_eq {x₀ : H} (hx₀ : x₀ ∈ S) : rad x₀ = 2 * ‖x₁ x₀ hx₀ - x₀‖ := by
    dsimp [rad]; split_ifs; rfl
  obtain ⟨I, hI_sub, hI_disj, hI_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall S id rad (4 * t)
      (fun x₀ hx₀ ↦ by rw [hrad_eq hx₀]; linarith [hh_lt x₀ hx₀]) 5 (by norm_num)
  have hI_cnt : I.Countable := hI_disj.countable_of_nonempty_interior fun x₀ hx₀ ↦
    ⟨x₀, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x₀ <| by
      rw [hrad_eq (hI_sub hx₀)]; linarith [hh_pos x₀ (hI_sub hx₀)])⟩
  have : Countable I := hI_cnt.to_subtype
  let W : Set H := ⋃ x₀ ∈ I, closedBall x₀ (5 * rad x₀)
  refine ⟨W, MeasurableSet.biUnion hI_cnt fun _ _ ↦ measurableSet_closedBall, fun x₀ hx₀ ↦ ?_, ?_⟩
  · obtain ⟨b, hbI, hcov_b⟩ := hI_cov x₀ hx₀
    exact mem_biUnion hbI (hcov_b (mem_closedBall_self (by rw [hrad_eq hx₀]; positivity)))
  · let U : Set H := ball (0 : H) U_rad
    have hpre_sub : R_raw ⁻¹' U ⊆ ball (0 : H) (U_rad + t * M) := fun w hw ↦ by
      rw [mem_preimage, mem_ball_zero_iff] at hw; rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖R_raw w + (w - R_raw w)‖ := by abel_nf
        _ ≤ ‖R_raw w‖ + ‖w - R_raw w‖ := norm_add_le _ _
        _ < U_rad + t * M := by linarith [hR_disp w]
    have h_meas_pre (x₀ : H) (hx₀ : x₀ ∈ I) :
        (1 + c₂) * volume.real (ball x₀ (rad x₀)) ≤ volume.real (R_raw ⁻¹' ball x₀ (rad x₀)) := by
      have hx₀S : x₀ ∈ S := hI_sub hx₀; set h : ℝ := ‖x₁ x₀ hx₀S - x₀‖
      have hh0 : 0 < h := hh_pos x₀ hx₀S; have hrad : rad x₀ = 2 * h := hrad_eq hx₀S
      have hrad_pos : 0 < rad x₀ := by rw [hrad]; positivity
      let w₀ : H := x₀ + t • y₀ x₀ hx₀S; let w₁ : H := x₁ x₀ hx₀S + t • y₁ x₀ hx₀S
      have hRw₀ : R_raw w₀ = x₀ := prox_minimizer_eq_of_subgrad ht hR_sub (hy₀ x₀ hx₀S)
      have hRw₁ : R_raw w₁ = x₁ x₀ hx₀S := prox_minimizer_eq_of_subgrad ht hR_sub (hy₁ x₀ hx₀S)
      have hw_dist : Real.sqrt 2 * h ≤ ‖w₁ - w₀‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have hm := mul_le_mul_of_nonneg_left (hmono_c x₀ hx₀S) (by linarith : 0 ≤ 2 * t)
        rw [real_inner_comm] at hm
        have hmt : 2 * t * ((1 / (2 * t)) * h ^ 2) = h ^ 2 := by field_simp [ht.ne']
        rw [show w₁ - w₀ = (x₁ x₀ hx₀S - x₀) + t • (y₁ x₀ hx₀S - y₀ x₀ hx₀S) by
          dsimp [w₁, w₀]; module, @norm_add_sq_real, inner_smul_right]
        nlinarith [sq_nonneg ‖t • (y₁ x₀ hx₀S - y₀ x₀ hx₀S)‖]
      have hw_ne : w₁ - w₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hw_dist)
      let v : H := ‖w₁ - w₀‖⁻¹ • (w₁ - w₀)
      have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
      let w_star : H := w₁ + ((1 - η / 2) * h) • v
      have hB0_sub : ball w₀ (rad x₀) ⊆ R_raw ⁻¹' ball x₀ (rad x₀) := fun w hw ↦ by
        rw [mem_preimage, mem_ball]; nth_rw 1 [← hRw₀]
        exact (hR_lip.dist_le_mul w w₀).trans_lt (by simpa using mem_ball.mp hw)
      have hB1_sub : ball w_star ((η / 2) * h) ⊆ R_raw ⁻¹' ball x₀ (rad x₀) := fun w hw ↦ by
        rw [mem_preimage, mem_ball, dist_eq_norm]
        have hsw : ‖w_star - w₁‖ = (1 - η / 2) * h := by
          rw [show w_star - w₁ = ((1 - η / 2) * h) • v by dsimp [w_star]; abel,
            norm_smul, hv, mul_one, Real.norm_of_nonneg (by nlinarith)]
        have hww1 : ‖w - w₁‖ < h := by
          linarith [norm_sub_le_norm_sub_add_norm_sub w w_star w₁, mem_ball_iff_norm.mp hw]
        have hRx : ‖R_raw w - x₁ x₀ hx₀S‖ ≤ ‖w - w₁‖ := by
          rw [← hRw₁, ← dist_eq_norm, ← dist_eq_norm]; simpa using hR_lip.dist_le_mul w w₁
        have htri := norm_add_le (R_raw w - x₁ x₀ hx₀S) (x₁ x₀ hx₀S - x₀)
        rw [show (R_raw w - x₁ x₀ hx₀S) + (x₁ x₀ hx₀S - x₀) = R_raw w - x₀ by abel] at htri
        rw [hrad]; linarith
      have hdisj : Disjoint (ball w₀ (rad x₀)) (ball w_star ((η / 2) * h)) :=
        Set.disjoint_left.mpr fun w hw0 hw_star ↦ by
          rw [mem_ball, dist_eq_norm] at hw0 hw_star
          have hw10 : w₁ - w₀ = ‖w₁ - w₀‖ • v := by
            dsimp [v]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_smul]
          have hws0 : w_star - w₀ = (‖w₁ - w₀‖ + (1 - η / 2) * h) • v := by
            dsimp [w_star]
            rw [show w₁ + ((1 - η / 2) * h) • v - w₀ = (w₁ - w₀) + ((1 - η / 2) * h) • v by abel]
            nth_rw 1 [hw10]; rw [← add_smul]
          have hws_norm : (2 + η / 2) * h ≤ ‖w_star - w₀‖ := by
            rw [hws0, norm_smul, hv, mul_one,
              Real.norm_of_nonneg (by nlinarith [norm_nonneg (w₁ - w₀)])]; dsimp [η]; linarith
          have htri := norm_sub_le_norm_sub_add_norm_sub w_star w w₀
          rw [norm_sub_rev w_star w] at htri; rw [hrad] at hw0; linarith
      have hpre_fin : volume (R_raw ⁻¹' ball x₀ (rad x₀)) ≠ ⊤ :=
        ne_top_of_le_ne_top (measure_ball_lt_top (x := x₀) (r := rad x₀ + t * M)).ne
          (measure_mono fun w hw ↦ by
            rw [mem_preimage, mem_ball, dist_eq_norm] at hw; rw [mem_ball, dist_eq_norm]
            linarith [norm_sub_le_norm_sub_add_norm_sub w (R_raw w) x₀, hR_disp w])
      have hunion := measureReal_mono (union_subset hB0_sub hB1_sub) hpre_fin
      rw [measureReal_union hdisj measurableSet_ball
        measure_ball_ne_top measure_ball_ne_top] at hunion
      have hvol0 : volume.real (ball w₀ (rad x₀)) = volume.real (ball x₀ (rad x₀)) := by
        simp only [measureReal_def, Measure.addHaar_ball_of_pos volume _ hrad_pos]
      have hvol1 :
          volume.real (ball w_star ((η / 2) * h)) = c₂ * volume.real (ball x₀ (rad x₀)) := by
        have r1_pos : 0 < (η / 2) * h := by positivity
        simp only [measureReal_def, Measure.addHaar_ball_of_pos volume _ r1_pos,
          Measure.addHaar_ball_of_pos volume _ hrad_pos, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg r1_pos.le _),
          ENNReal.toReal_ofReal (pow_nonneg hrad_pos.le _)]
        have hratio : ((η / 2) * h) ^ d = c₂ * (rad x₀) ^ d := by
          rw [hrad]; dsimp [c₂]; rw [← mul_pow]; congr 1; ring
        rw [hratio]; ring
      linarith
    have hB_sub_U (x₀ : H) (hx₀ : x₀ ∈ I) : ball x₀ (rad x₀) ⊆ U := fun y hy ↦ by
      have hx₀S : x₀ ∈ S := hI_sub hx₀
      have hrad_le : rad x₀ ≤ 4 * t := by rw [hrad_eq hx₀S]; linarith [hh_lt x₀ hx₀S]
      rw [mem_ball_zero_iff]
      calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ < U_rad := by
          linarith [mem_ball_iff_norm.mp hy, hrad_le, h4t, mem_ball_zero_iff.mp (hS_sub hx₀S),
            show U_rad = 2 * r₁ from rfl]
    have hdisj_balls : I.PairwiseDisjoint fun x₀ ↦ ball x₀ (rad x₀) :=
      hI_disj.mono fun _ ↦ ball_subset_closedBall
    have hdisj_pre : I.PairwiseDisjoint fun x₀ ↦ R_raw ⁻¹' ball x₀ (rad x₀) :=
      fun a ha b hb hab ↦ (hdisj_balls ha hb hab).preimage R_raw
    let U_rem : Set H := U \ ⋃ x₀ ∈ I, ball x₀ (rad x₀)
    have h_surj : ∀ y : H, ∃ w : H, R_raw w = y := fun y ↦ by
      obtain ⟨p, hp⟩ := hF_conv.exists_forall_add_inner_le isOpen_univ (mem_univ y)
      exact ⟨y + t • p, prox_minimizer_eq_of_subgrad ht hR_sub fun z ↦ by
        simpa only [real_inner_comm] using hp z (mem_univ z)⟩
    have h_pre_U_fin : volume (R_raw ⁻¹' U) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_ne_top (measure_mono hpre_sub)
    have h_rem_le : volume.real U_rem ≤ volume.real (R_raw ⁻¹' U_rem) := by
      refine ENNReal.toReal_mono (ne_top_of_le_ne_top h_pre_U_fin
        (measure_mono (preimage_mono sdiff_subset))) ?_
      have himg : R_raw '' (R_raw ⁻¹' U_rem) = U_rem :=
        image_preimage_eq_iff.mpr fun y _ ↦ h_surj y
      calc volume U_rem = μHE[d] (R_raw '' (R_raw ⁻¹' U_rem)) := by
            rw [himg, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
        _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ d * μHE[d] (R_raw ⁻¹' U_rem) :=
            (hR_lip.lipschitzOnWith (s := R_raw ⁻¹' U_rem)).euclideanHausdorffMeasure_image_le d
        _ = volume (R_raw ⁻¹' U_rem) := by
            rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, ENNReal.coe_one, one_pow,
              one_mul]
    have h_split_U : volume.real U =
        volume.real U_rem + ∑' x₀ : I, volume.real (ball (x₀ : H) (rad x₀)) := by
      have hU_eq : U = U_rem ∪ ⋃ x₀ ∈ I, ball x₀ (rad x₀) := by
        ext y; simp only [U_rem, mem_union, Set.mem_sdiff, mem_iUnion]; tauto
      rw [hU_eq, measureReal_union (disjoint_sdiff_self_left : Disjoint U_rem _)
        (MeasurableSet.biUnion hI_cnt fun _ _ ↦ measurableSet_ball)
        (ne_top_of_le_ne_top measure_ball_ne_top (measure_mono sdiff_subset))
        (ne_top_of_le_ne_top measure_ball_ne_top (measure_mono (iUnion₂_subset hB_sub_U)))]
      congr 1; rw [measureReal_def, measure_biUnion hI_cnt hdisj_balls fun _ _ ↦ measurableSet_ball,
        ENNReal.tsum_toReal_eq (fun _ ↦ measure_ball_ne_top)]; rfl
    have h_split_pre : ∑' x₀ : I, volume.real (R_raw ⁻¹' ball (x₀ : H) (rad x₀)) +
        volume.real (R_raw ⁻¹' U_rem) ≤ volume.real (R_raw ⁻¹' U) := by
      have hsub : (⋃ x₀ ∈ I, R_raw ⁻¹' ball x₀ (rad x₀)) ∪ R_raw ⁻¹' U_rem ⊆ R_raw ⁻¹' U :=
        union_subset (iUnion₂_subset fun x₀ hx₀ ↦ preimage_mono (hB_sub_U x₀ hx₀))
          (preimage_mono sdiff_subset)
      have hdisj_ur : Disjoint (⋃ x₀ ∈ I, R_raw ⁻¹' ball x₀ (rad x₀)) (R_raw ⁻¹' U_rem) := by
        rw [← preimage_iUnion₂]; exact (disjoint_sdiff_self_right).preimage R_raw
      have hle := measureReal_mono hsub h_pre_U_fin
      rw [measureReal_union hdisj_ur
        ((measurableSet_ball.diff (MeasurableSet.biUnion hI_cnt fun _ _ ↦
          measurableSet_ball)).preimage hR_lip.continuous.measurable)
        (ne_top_of_le_ne_top h_pre_U_fin
          (measure_mono (iUnion₂_subset fun x₀ hx₀ ↦ preimage_mono (hB_sub_U x₀ hx₀))))
        (ne_top_of_le_ne_top h_pre_U_fin (measure_mono (preimage_mono sdiff_subset)))] at hle
      have hmr_eq : volume.real (⋃ x₀ ∈ I, R_raw ⁻¹' ball x₀ (rad x₀)) =
          ∑' x₀ : I, volume.real (R_raw ⁻¹' ball (x₀ : H) (rad x₀)) := by
        rw [measureReal_def, measure_biUnion hI_cnt hdisj_pre fun _ _ ↦
            measurableSet_ball.preimage hR_lip.continuous.measurable,
          ENNReal.tsum_toReal_eq fun (a : I) ↦ ne_top_of_le_ne_top h_pre_U_fin
            (measure_mono (preimage_mono (hB_sub_U a a.2)))]; rfl
      linarith
    have h_sum_balls : Summable (fun x₀ : I ↦ volume.real (ball (x₀ : H) (rad x₀))) :=
      ENNReal.summable_toReal <| by
        rw [← measure_biUnion hI_cnt hdisj_balls fun _ _ ↦ measurableSet_ball]
        exact ((measure_mono (iUnion₂_subset hB_sub_U)).trans_lt measure_ball_lt_top).ne
    have h_sum_pre : Summable (fun x₀ : I ↦ volume.real (R_raw ⁻¹' ball (x₀ : H) (rad x₀))) :=
      ENNReal.summable_toReal <| by
        rw [← measure_biUnion hI_cnt hdisj_pre fun _ _ ↦
          measurableSet_ball.preimage hR_lip.continuous.measurable]
        exact ((measure_mono (iUnion₂_subset fun x₀ hx₀ ↦
          preimage_mono (hB_sub_U x₀ hx₀))).trans_lt h_pre_U_fin.lt_top).ne
    have h_tsum_le : (1 + c₂) * ∑' x₀ : I, volume.real (ball (x₀ : H) (rad x₀)) ≤
        ∑' x₀ : I, volume.real (R_raw ⁻¹' ball (x₀ : H) (rad x₀)) := by
      rw [← h_sum_balls.tsum_mul_left]
      exact (h_sum_balls.mul_left (1 + c₂)).tsum_le_tsum (fun x₀ ↦ h_meas_pre x₀ x₀.2) h_sum_pre
    have h_vol_diff : volume.real (R_raw ⁻¹' U) - volume.real U ≤ C_ball * t := by
      have h2 : volume.real (ball (0 : H) (U_rad + t * M)) - volume.real U =
          ωH * ((U_rad + t * M) ^ d - U_rad ^ d) := by
        dsimp only [U, ωH]
        rw [measureReal_def, measureReal_def, measureReal_def,
          Measure.addHaar_ball_of_pos volume (0 : H) (by positivity : 0 < U_rad + t * M),
          Measure.addHaar_ball_of_pos volume (0 : H) (by positivity : 0 < U_rad),
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
        change (U_rad + t * M) ^ d * _ - U_rad ^ d * _ = _; ring
      have hpow := add_pow_sub_pow_le (by positivity) (by positivity)
        (by dsimp [Rmax]; nlinarith : U_rad + t * M ≤ Rmax) d
      calc volume.real (R_raw ⁻¹' U) - volume.real U
          ≤ volume.real (ball (0 : H) (U_rad + t * M)) - volume.real U :=
            sub_le_sub_right (measureReal_mono hpre_sub measure_ball_ne_top) _
        _ ≤ ωH * ((d : ℝ) * Rmax ^ (d - 1) * (t * M)) := by
            rw [h2]; exact mul_le_mul_of_nonneg_left hpow hωH_pos.le
        _ = C_ball * t := by dsimp [C_ball]; ring
    have h_sum_bound : ∑' x₀ : I, volume.real (ball (x₀ : H) (rad x₀)) ≤ C_ball * t / c₂ := by
      rw [le_div_iff₀ hc₂_pos]; linarith
    have hW_enn :
        volume W ≤ ENNReal.ofReal (5 ^ d) * ∑' x₀ : I, volume (ball (x₀ : H) (rad x₀)) := by
      rw [show W = ⋃ x₀ : I, closedBall (x₀ : H) (5 * rad x₀) by ext y; simp [W]]
      refine (measure_iUnion_le _).trans ?_; rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun x₀ ↦ by
        have hx₀S : (x₀ : H) ∈ S := hI_sub x₀.2
        have hrad_pos : 0 < rad x₀ := by rw [hrad_eq hx₀S]; linarith [hh_pos x₀ hx₀S]
        rw [Measure.addHaar_closedBall volume (x₀ : H) (by positivity),
          Measure.addHaar_ball_of_pos volume (x₀ : H) hrad_pos,
          mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
    have hsum_enn : ∑' x₀ : I, volume (ball (x₀ : H) (rad x₀)) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_ne_top <| by
        rw [← measure_biUnion hI_cnt hdisj_balls fun _ _ ↦ measurableSet_ball]
        exact measure_mono (iUnion₂_subset hB_sub_U)
    refine ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_enn) hW_enn, ?_⟩
    have hW_real := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_enn) hW_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.tsum_toReal_eq (fun _ ↦ measure_ball_ne_top)] at hW_real
    simp_rw [← measureReal_def] at hW_real
    calc volume.real W
        ≤ 5 ^ d * ∑' x₀ : I, volume.real (ball (x₀ : H) (rad x₀)) := hW_real
      _ ≤ 5 ^ d * (C_ball * t / c₂) := mul_le_mul_of_nonneg_left h_sum_bound (by positivity)
      _ ≤ (5 ^ d * (C_ball + 1) / c₂) * t := by
          rw [show (5 ^ d * (C_ball + 1) / c₂) * t = 5 ^ d * (C_ball * t / c₂) +
            5 ^ d * t / c₂ by ring]; linarith [show 0 ≤ 5 ^ d * t / c₂ by positivity]

end SchuttWernerResolvent

end Convex
