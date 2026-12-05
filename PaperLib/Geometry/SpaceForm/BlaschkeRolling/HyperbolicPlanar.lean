module

public import PaperLib.Geometry.SpaceForm.BlaschkeRolling.HyperbolicLocal

import PaperLib.Geometry.Convex.BlaschkeRolling
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two-Dimensional Polar Support Analysis and Planar Hyperbolic Blaschke Rolling

Two-dimensional polar support-function calculus in Beltrami–Klein coordinates on
`SpaceForm.HyperbolicSpace 2 (-1)` ($\mu > 0$), Lorentz Parseval and curvature-comparison
identities, countable-exception Dini-slope monotonicity along the boundary support map, and the
planar hyperbolic Blaschke rolling theorem across all three regimes (geodesic balls $\mu > 1$,
horoballs $\mu = 1$, and equidistant regions $0 < \mu < 1$).

## Main declarations

* `SpaceForm.subset_hyperbolicLambdaBall_finTwo`: two-dimensional unit-curvature hyperbolic
  Blaschke rolling containment theorem (`K ⊆ hyperbolicLambdaBall (-1) μ w`).
-/

public section
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace SpaceForm

/-! ### Polar Support-Function Calculus and 2D Hyperbolic Blaschke Rolling -/

section PlanarHyperbolicBlaschke

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def vec2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma e2_norm_sq (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  have := real_inner_self_eq_norm_sq v
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, ← sq] at this
  linarith

private lemma inner_vec2 (x : E2) (a b : ℝ) : ⟪x, vec2 a b⟫ = x 0 * a + x 1 * b := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, vec2, mul_comm]

private lemma norm_vec2_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [e2_norm_sq, vec2_zero, vec2_one]

private lemma continuous_vec2 : Continuous fun p : ℝ × ℝ ↦ vec2 p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private def reflY : E2 ≃ₗᵢ[ℝ] E2 where
  toFun v := vec2 (v 0) (-v 1)
  invFun v := vec2 (v 0) (-v 1)
  map_add' _ _ := by ext i; fin_cases i <;> simp [vec2]; abel
  map_smul' _ _ := by ext i; fin_cases i <;> simp [vec2]
  left_inv v := by ext i; fin_cases i <;> simp [vec2]
  right_inv v := by ext i; fin_cases i <;> simp [vec2]
  norm_map' v := by
    change ‖vec2 (v 0) (-v 1)‖ = ‖v‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg v)).mp (by rw [norm_vec2_sq, e2_norm_sq]; ring)


private def uPol (θ : ℝ) : E2 := vec2 (Real.cos θ) (Real.sin θ)

private def uPol' (θ : ℝ) : E2 := vec2 (-Real.sin θ) (Real.cos θ)

private lemma uPol_norm (θ : ℝ) : ‖uPol θ‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [uPol, norm_vec2_sq, one_pow, Real.cos_sq_add_sin_sq]

private lemma uPol_ne_zero (θ : ℝ) : uPol θ ≠ 0 := fun h ↦ by
  have := uPol_norm θ; rw [h, norm_zero] at this; norm_num at this

private lemma continuous_uPol : Continuous uPol :=
  continuous_vec2.comp (Real.continuous_cos.prodMk Real.continuous_sin)

private lemma continuous_uPol' : Continuous uPol' :=
  continuous_vec2.comp (Real.continuous_sin.neg.prodMk Real.continuous_cos)

private lemma one_sub_norm_sq_pos_of_mem_ball {v : E2} (hv : v ∈ Metric.ball (0 : E2) 1) :
    0 < 1 - ‖v‖ ^ 2 := by
  have hb : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
  nlinarith [norm_nonneg v]

private lemma one_sub_inner_uPol_sq_pos {v : E2} (hv : 0 < 1 - ‖v‖ ^ 2) (θ : ℝ) :
    0 < 1 - ⟪v, uPol θ⟫ ^ 2 := by
  have hcs : |⟪v, uPol θ⟫| ≤ ‖v‖ := by simpa [uPol_norm] using abs_real_inner_le_norm v (uPol θ)
  have hle : ⟪v, uPol θ⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  linarith

private lemma innerSupportFun_uPol_pos {KB : ConvexBody E2}
    (h0_int : (0 : E2) ∈ interior (KB : Set E2)) (θ : ℝ) :
    0 < KB.innerSupportFun (uPol θ) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  have hmem : (ρ / 2) • uPol θ ∈ (KB : Set E2) := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hρ).le,
      uPol_norm, mul_one]; exact half_lt_self hρ)
  have hle := KB.inner_le_innerSupportFun (uPol θ) hmem
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, uPol_norm, one_pow, mul_one] at hle
  exact lt_of_lt_of_le (half_pos hρ) hle

private lemma hasDerivAt_supportFun_polar {KB : ConvexBody E2} {q : ℝ → E2}
    (hq_mem : ∀ θ, q θ ∈ (KB : Set E2))
    (hq_eq : ∀ θ, ⟪q θ, uPol θ⟫ = KB.innerSupportFun (uPol θ))
    (hq_cont : Continuous q) (θ : ℝ) :
    HasDerivAt (fun t ↦ KB.innerSupportFun (uPol t)) ⟪q θ, uPol' θ⟫ θ := by
  have hdiff : HasDerivAt (fun t ↦ ⟪q θ, uPol t⟫) ⟪q θ, uPol' θ⟫ θ := by
    have heq : (fun t ↦ ⟪q θ, uPol t⟫) = fun t ↦ q θ 0 * Real.cos t + q θ 1 * Real.sin t := by
      ext t; exact inner_vec2 _ _ _
    rw [heq, uPol', inner_vec2]
    exact (((Real.hasDerivAt_cos θ).const_mul (q θ 0)).add
      ((Real.hasDerivAt_sin θ).const_mul (q θ 1))).congr_deriv (by ring)
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hdiff) (ε / 2) (half_pos hε)
  have h2 := Metric.continuousAt_iff.mp (hq_cont.continuousAt (x := θ)) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1 ⊢
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := h1
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht htθ ↦ ?_⟩
  have hts : t - θ ≠ 0 := sub_ne_zero.mpr htθ
  have hlo : ⟪q θ, uPol t - uPol θ⟫ ≤
      KB.innerSupportFun (uPol t) - KB.innerSupportFun (uPol θ) := by
    rw [inner_sub_right, hq_eq θ]; linarith [KB.inner_le_innerSupportFun (uPol t) (hq_mem θ)]
  have hhi : KB.innerSupportFun (uPol t) - KB.innerSupportFun (uPol θ) ≤
      ⟪q t, uPol t - uPol θ⟫ := by
    rw [inner_sub_right, hq_eq t]; linarith [KB.inner_le_innerSupportFun (uPol θ) (hq_mem t)]
  have hbase : |⟪q θ, uPol t - uPol θ⟫ / (t - θ) - ⟪q θ, uPol' θ⟫| < ε / 2 := by
    have h := hδ₁_sub (lt_of_lt_of_le ht (min_le_left _ _)) htθ
    simpa [slope_def_field, Real.dist_eq, inner_sub_right] using h
  have hcs_diff : |⟪q t - q θ, uPol t - uPol θ⟫| ≤ ‖q t - q θ‖ * |t - θ| := by
    have hdu : ‖uPol t - uPol θ‖ ≤ |t - θ| := by
      have hsq : ‖uPol t - uPol θ‖ ^ 2 = (Real.cos t - Real.cos θ) ^ 2 +
          (Real.sin t - Real.sin θ) ^ 2 := by
        rw [e2_norm_sq]; simp [uPol, vec2]
      have htrig : (Real.cos t - Real.cos θ) ^ 2 + (Real.sin t - Real.sin θ) ^ 2 =
          4 * Real.sin ((t - θ) / 2) ^ 2 := by
        rw [Real.cos_sub_cos, Real.sin_sub_sin]
        linear_combination 4 * Real.sin ((t - θ) / 2) ^ 2 * Real.sin_sq_add_cos_sq ((t + θ) / 2)
      have hle2 : 4 * Real.sin ((t - θ) / 2) ^ 2 ≤ (t - θ) ^ 2 := by
        have h1 : Real.sin ((t - θ) / 2) ^ 2 ≤ ((t - θ) / 2) ^ 2 := by
          rw [← sq_abs, ← sq_abs ((t - θ) / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [hsq, htrig, sq_abs]; exact hle2)
    calc |⟪q t - q θ, uPol t - uPol θ⟫|
        ≤ ‖q t - q θ‖ * ‖uPol t - uPol θ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖q t - q θ‖ * |t - θ| := mul_le_mul_of_nonneg_left hdu (norm_nonneg _)
  have hqt_lt : ‖q t - q θ‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ₂_sub (lt_of_lt_of_le ht (min_le_right _ _))
  have hgap : |(⟪q t, uPol t - uPol θ⟫ - ⟪q θ, uPol t - uPol θ⟫) / (t - θ)| < ε / 2 := by
    rw [← inner_sub_left, abs_div]
    calc |⟪q t - q θ, uPol t - uPol θ⟫| / |t - θ|
        ≤ (‖q t - q θ‖ * |t - θ|) / |t - θ| := div_le_div_of_nonneg_right hcs_diff (abs_nonneg _)
      _ = ‖q t - q θ‖ := mul_div_cancel_right₀ _ (abs_pos.mpr hts).ne'
      _ < ε / 2 := hqt_lt
  rw [slope_def_field, Real.dist_eq]
  set S_t := (KB.innerSupportFun (uPol t) - KB.innerSupportFun (uPol θ)) / (t - θ)
  set A_t := ⟪q θ, uPol t - uPol θ⟫ / (t - θ)
  set B_t := ⟪q t, uPol t - uPol θ⟫ / (t - θ)
  have hbetween : |S_t - A_t| ≤ |B_t - A_t| := by
    rw [show S_t - A_t = (KB.innerSupportFun (uPol t) - KB.innerSupportFun (uPol θ) -
          ⟪q θ, uPol t - uPol θ⟫) / (t - θ) by dsimp only [S_t, A_t]; ring,
      show B_t - A_t = (⟪q t, uPol t - uPol θ⟫ - ⟪q θ, uPol t - uPol θ⟫) / (t - θ) by
          dsimp only [B_t, A_t]; ring, abs_div, abs_div]
    exact div_le_div_of_nonneg_right
      (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith) (abs_nonneg _)
  have hBA : |B_t - A_t| < ε / 2 := by
    rwa [show B_t - A_t = (⟪q t, uPol t - uPol θ⟫ - ⟪q θ, uPol t - uPol θ⟫) / (t - θ) by
      dsimp only [A_t, B_t]; ring]
  calc |S_t - ⟪q θ, uPol' θ⟫| = |(S_t - A_t) + (A_t - ⟪q θ, uPol' θ⟫)| := by ring_nf
    _ ≤ |S_t - A_t| + |A_t - ⟪q θ, uPol' θ⟫| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hbetween hBA) hbase
    _ = ε := add_halves ε

private lemma exists_angle_unit (v : E2) (hv : v ≠ 0) :
    ∃ θ : ℝ, v = ‖v‖ • uPol θ := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℂ := ⟨v 0 / ‖v‖, v 1 / ‖v‖⟩
  have hc_norm : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := (e2_norm_sq v).symm
    have h1 : v 0 / ‖v‖ * (v 0 / ‖v‖) + v 1 / ‖v‖ * (v 1 / ‖v‖) = 1 := by
      field_simp [hpos.ne']; linarith
    rw [h1, Real.sqrt_one]
  refine ⟨c.arg, ?_⟩
  ext i; fin_cases i
  · change v 0 = ‖v‖ * Real.cos c.arg
    rw [Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hc_norm; norm_num at hc_norm), hc_norm]
    simp [c, div_one, mul_div_cancel₀ _ hpos.ne']
  · change v 1 = ‖v‖ * Real.sin c.arg
    rw [Complex.sin_arg, hc_norm]
    simp [c, div_one, mul_div_cancel₀ _ hpos.ne']

private lemma smooth_normal_polar {K : Set E2} (hK_int : (interior K).Nonempty)
    {KB : ConvexBody E2} (hKB : (KB : Set E2) = K) {q : ℝ → E2}
    (hq_mem : ∀ θ, q θ ∈ K) (hq_eq : ∀ θ, ⟪q θ, uPol θ⟫ = KB.innerSupportFun (uPol θ))
    (hq_unique : ∀ {θ : ℝ} {y : E2}, y ∈ K → (∀ w ∈ K, ⟪w, uPol θ⟫ ≤ ⟪y, uPol θ⟫) → y = q θ)
    {θ₀ : ℝ} (huniq : ∀ t ∈ Ioo (θ₀ - 1) (θ₀ + 1), q t = q θ₀ → t = θ₀)
    {v : E2} (hv_ne : v ≠ 0) (hv_out : ∀ y ∈ K, ⟪y - q θ₀, v⟫ ≤ 0) :
    v = ‖v‖ • uPol θ₀ := by
  let u₀ := uPol θ₀; let u'₀ := uPol' θ₀
  have horth : ⟪u₀, u'₀⟫ = 0 := by
    change ⟪vec2 (Real.cos θ₀) (Real.sin θ₀), vec2 (-Real.sin θ₀) (Real.cos θ₀)⟫ = 0
    rw [inner_vec2, vec2_zero, vec2_one]; ring
  have hu'_norm : ‖u'₀‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      change ‖vec2 (-Real.sin θ₀) (Real.cos θ₀)‖ ^ 2 = 1 ^ 2
      rw [norm_vec2_sq, one_pow, neg_sq, add_comm, Real.cos_sq_add_sin_sq]
  have hcol : ⟪v, u'₀⟫ = 0 := by
    by_contra hne
    let α : ℝ := 1 / (4 * (‖v‖ + 1))
    have hα_pos : 0 < α := by positivity
    have hα_lt : α * ‖v‖ < 1 / 4 := by
      rw [show α * ‖v‖ = ‖v‖ / (4 * (‖v‖ + 1)) by ring, div_lt_iff₀ (by positivity)]
      linarith [norm_nonneg v]
    let w : E2 := u₀ + α • v
    have hw_u0 : 3 / 4 < ⟪w, u₀⟫ := by
      rw [inner_add_left, real_inner_self_eq_norm_sq, uPol_norm, one_pow, real_inner_smul_left]
      have hcs : |⟪v, u₀⟫| ≤ ‖v‖ := by simpa [u₀, uPol_norm] using abs_real_inner_le_norm v u₀
      nlinarith [(abs_le.mp hcs).1]
    have hw_u' : |⟪w, u'₀⟫| < 1 / 4 := by
      rw [inner_add_left, horth, zero_add, real_inner_smul_left, abs_mul, abs_of_pos hα_pos]
      have hcs : |⟪v, u'₀⟫| ≤ ‖v‖ := by simpa [hu'_norm] using abs_real_inner_le_norm v u'₀
      nlinarith
    let δ := Real.arctan (⟪w, u'₀⟫ / ⟪w, u₀⟫)
    have hδ_ne : δ ≠ 0 := fun h0 ↦ by
      have htan := congrArg Real.tan h0
      rw [Real.tan_arctan, Real.tan_zero] at htan
      have hwu'0 : ⟪w, u'₀⟫ = 0 := (div_eq_zero_iff.mp htan).resolve_right (by linarith)
      rw [inner_add_left, horth, zero_add, real_inner_smul_left] at hwu'0
      exact hne ((mul_eq_zero.mp hwu'0).resolve_left hα_pos.ne')
    have hδ_abs : |δ| < 1 := by
      have hrat : |⟪w, u'₀⟫ / ⟪w, u₀⟫| < 1 := by
        rw [abs_div, abs_of_pos (by linarith : 0 < ⟪w, u₀⟫), div_lt_one (by linarith)]; linarith
      have h1 : |δ| < Real.pi / 4 := by
        rw [abs_lt]; constructor
        · have := Real.arctan_strictMono (abs_lt.mp hrat).1
          rwa [Real.arctan_neg, Real.arctan_one] at this
        · have := Real.arctan_strictMono (abs_lt.mp hrat).2
          rwa [Real.arctan_one] at this
      linarith [Real.pi_lt_four]
    have hcos_pos : 0 < Real.cos δ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, (abs_lt.mp hδ_abs).1],
        by linarith [Real.pi_gt_three, (abs_lt.mp hδ_abs).2]⟩
    have hw_eq : w = (⟪w, u₀⟫ / Real.cos δ) • uPol (θ₀ + δ) := by
      have htan : Real.sin δ / Real.cos δ = ⟪w, u'₀⟫ / ⟪w, u₀⟫ := by
        rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      have hwu0 : ⟪w, u₀⟫ = w 0 * Real.cos θ₀ + w 1 * Real.sin θ₀ := inner_vec2 w _ _
      have hwu' : ⟪w, u'₀⟫ = -w 0 * Real.sin θ₀ + w 1 * Real.cos θ₀ := by
        change ⟪w, vec2 (-Real.sin θ₀) (Real.cos θ₀)⟫ = _; rw [inner_vec2]; ring
      have hcs := Real.cos_sq_add_sin_sq θ₀
      have hsin_eq : ⟪w, u₀⟫ * Real.sin δ = ⟪w, u'₀⟫ * Real.cos δ := by
        have := (div_eq_div_iff hcos_pos.ne' (by linarith : ⟪w, u₀⟫ ≠ 0)).mp htan; linarith
      ext i; fin_cases i
      · change w 0 = ⟪w, u₀⟫ / Real.cos δ * Real.cos (θ₀ + δ)
        rw [Real.cos_add]; field_simp [hcos_pos.ne']
        linear_combination -w 0 * Real.cos δ * hcs - Real.cos δ * Real.cos θ₀ * hwu0 +
          Real.cos δ * Real.sin θ₀ * hwu' + Real.sin θ₀ * hsin_eq
      · change w 1 = ⟪w, u₀⟫ / Real.cos δ * Real.sin (θ₀ + δ)
        rw [Real.sin_add]; field_simp [hcos_pos.ne']
        linear_combination -w 1 * Real.cos δ * hcs - Real.cos δ * Real.sin θ₀ * hwu0 -
          Real.cos δ * Real.cos θ₀ * hwu' - Real.cos θ₀ * hsin_eq
    have hqt : q (θ₀ + δ) = q θ₀ := by
      refine (hq_unique (hq_mem θ₀) fun y hy ↦ ?_).symm
      have hle_w : ⟪y - q θ₀, w⟫ ≤ 0 := by
        rw [show w = u₀ + α • v from rfl, inner_add_right, real_inner_smul_right, inner_sub_left]
        have h1 : ⟪y, u₀⟫ ≤ ⟪q θ₀, u₀⟫ :=
          (KB.inner_le_innerSupportFun u₀ (by rwa [← SetLike.mem_coe, hKB])).trans_eq
            (hq_eq θ₀).symm
        nlinarith [hv_out y hy]
      rw [hw_eq, real_inner_smul_right, inner_sub_left] at hle_w
      nlinarith [div_pos (show 0 < ⟪w, u₀⟫ by linarith) hcos_pos]
    exact hδ_ne (by
      linarith [huniq (θ₀ + δ) ⟨by linarith [(abs_lt.mp hδ_abs).1],
        by linarith [(abs_lt.mp hδ_abs).2]⟩ hqt])
  have hv_exp : v = ⟪v, u₀⟫ • u₀ := by
    have hvu0 : ⟪v, u₀⟫ = v 0 * Real.cos θ₀ + v 1 * Real.sin θ₀ := inner_vec2 v _ _
    have hvu' : -v 0 * Real.sin θ₀ + v 1 * Real.cos θ₀ = 0 := by
      have h : ⟪v, vec2 (-Real.sin θ₀) (Real.cos θ₀)⟫ = 0 := hcol
      rw [inner_vec2] at h; linarith
    have hcs := Real.cos_sq_add_sin_sq θ₀
    ext i; fin_cases i
    · change v 0 = ⟪v, u₀⟫ * Real.cos θ₀
      linear_combination -v 0 * hcs - Real.cos θ₀ * hvu0 - Real.sin θ₀ * hvu'
    · change v 1 = ⟪v, u₀⟫ * Real.sin θ₀
      linear_combination -v 1 * hcs - Real.sin θ₀ * hvu0 + Real.cos θ₀ * hvu'
  have hpos_vu : 0 < ⟪v, u₀⟫ := by
    by_contra hle; push Not at hle
    have hneg : ⟪v, u₀⟫ < 0 := lt_of_le_of_ne hle fun h0 ↦ hv_ne (by rw [hv_exp, h0, zero_smul])
    obtain ⟨x_int, hx_int⟩ := hK_int
    have hconst : ∀ y ∈ K, ⟪y - q θ₀, u₀⟫ = 0 := fun y hy ↦ by
      have h1 : ⟪y - q θ₀, u₀⟫ ≤ 0 := by
        rw [inner_sub_left]
        linarith [(KB.inner_le_innerSupportFun u₀
          (by rwa [← SetLike.mem_coe, hKB])).trans_eq (hq_eq θ₀).symm]
      have h2 : ⟪v, u₀⟫ * ⟪y - q θ₀, u₀⟫ ≤ 0 := by
        have := hv_out y hy; rwa [hv_exp, real_inner_smul_right] at this
      nlinarith
    exact (linear_support_mem_frontier_euc (uPol_ne_zero θ₀) (interior_subset hx_int)
      fun y hy ↦ by
        have := hconst y hy; have := hconst x_int (interior_subset hx_int)
        rw [inner_sub_left] at *; linarith).2 hx_int
  have hnorm_eq : ‖v‖ = ⟪v, u₀⟫ := by
    conv_lhs => rw [hv_exp]
    rw [norm_smul, Real.norm_of_nonneg hpos_vu.le, uPol_norm, mul_one]
  rwa [hnorm_eq]

private lemma polar_fiber_and_countable {KB : ConvexBody E2} {q : ℝ → E2}
    (hq_mem : ∀ θ, q θ ∈ (KB : Set E2))
    (hq_eq : ∀ θ, ⟪q θ, uPol θ⟫ = KB.innerSupportFun (uPol θ))
    (hq_unique : ∀ {θ : ℝ} {y : E2}, y ∈ (KB : Set E2) →
      (∀ w ∈ (KB : Set E2), ⟪w, uPol θ⟫ ≤ ⟪y, uPol θ⟫) → y = q θ)
    {a b : ℝ} (hab_len : b - a ≤ 1) :
    (∀ {t₁ t₂ t : ℝ}, t₁ ≤ t → t ≤ t₂ → t₂ - t₁ ≤ 2 → q t₁ = q t₂ → q t = q t₁) ∧
      ({θ ∈ Ioo a b | (∃ t ∈ Ioo (θ - 1) θ, q t = q θ) ∧
        (∀ u ∈ Ioo θ (θ + 1), q u ≠ q θ)}).Countable := by
  have hq_max : ∀ θ, ∀ y ∈ (KB : Set E2), ⟪y, uPol θ⟫ ≤ ⟪q θ, uPol θ⟫ := fun θ y hy ↦
    (KB.inner_le_innerSupportFun (uPol θ) hy).trans_eq (hq_eq θ).symm
  have hfiber : ∀ {t₁ t₂ t : ℝ}, t₁ ≤ t → t ≤ t₂ → t₂ - t₁ ≤ 2 → q t₁ = q t₂ → q t = q t₁ := by
    intro t₁ t₂ t ht₁ ht₂ hlen hqeq
    by_cases h12 : t₁ = t₂
    · rw [le_antisymm (h12 ▸ ht₂) ht₁]
    · have hpos : 0 < t₂ - t₁ := sub_pos.mpr (lt_of_le_of_ne (le_trans ht₁ ht₂) h12)
      have hsin12 : 0 < Real.sin (t₂ - t₁) :=
        Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_gt_three])
      let α₁ := Real.sin (t₂ - t) / Real.sin (t₂ - t₁)
      let α₂ := Real.sin (t - t₁) / Real.sin (t₂ - t₁)
      have hα₁ : 0 ≤ α₁ := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht₂)
        (by linarith [Real.pi_gt_three])) hsin12.le
      have hα₂ : 0 ≤ α₂ := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht₁)
        (by linarith [Real.pi_gt_three])) hsin12.le
      have hu_comb : uPol t = α₁ • uPol t₁ + α₂ • uPol t₂ := by
        ext i; fin_cases i
        · change Real.cos t = α₁ * Real.cos t₁ + α₂ * Real.cos t₂
          dsimp only [α₁, α₂]; field_simp [hsin12.ne']
          linear_combination -Real.cos t₁ * Real.sin_sub t₂ t - Real.cos t₂ * Real.sin_sub t t₁ +
            Real.cos t * Real.sin_sub t₂ t₁
        · change Real.sin t = α₁ * Real.sin t₁ + α₂ * Real.sin t₂
          dsimp only [α₁, α₂]; field_simp [hsin12.ne']
          linear_combination -Real.sin t₁ * Real.sin_sub t₂ t - Real.sin t₂ * Real.sin_sub t t₁ +
            Real.sin t * Real.sin_sub t₂ t₁
      refine (hq_unique (hq_mem t₁) fun w hw ↦ ?_).symm
      rw [hu_comb, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
      nlinarith [hq_max t₁ w hw, show ⟪w, uPol t₂⟫ ≤ ⟪q t₁, uPol t₂⟫ from hqeq ▸ hq_max t₂ w hw]
  refine ⟨hfiber, ?_⟩
  set S : Set ℝ := {θ ∈ Ioo a b | (∃ t ∈ Ioo (θ - 1) θ, q t = q θ) ∧
    (∀ u ∈ Ioo θ (θ + 1), q u ≠ q θ)}
  have hex_rat : ∀ θ ∈ S, ∃ r : ℚ, (r : ℝ) ∈ Ioo (θ - 1) θ ∧ q (r : ℝ) = q θ := fun θ hθ ↦ by
    obtain ⟨t, ⟨ht1, ht2⟩, hqt⟩ := hθ.2.1
    obtain ⟨r, htr, hrθ⟩ := exists_rat_btwn ht2
    exact ⟨r, ⟨by linarith, hrθ⟩, (hfiber htr.le hrθ.le (by linarith) hqt).trans hqt⟩
  choose r _ hr_eq using hex_rat
  classical
  refine Set.countable_iff_exists_injOn.mpr
    ⟨fun θ ↦ if hθ : θ ∈ S then Encodable.encode (r θ hθ) else 0, fun θ₁ hθ₁ θ₂ hθ₂ heq ↦ ?_⟩
  simp only [hθ₁, hθ₂, ↓reduceDIte] at heq
  have hr12 := Encodable.encode_injective heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hθ₁.2.2 θ₂ ⟨hlt, by linarith [hθ₁.1.1, hθ₂.1.2]⟩
      (by rw [← hr_eq θ₂ hθ₂, ← hr12, hr_eq θ₁ hθ₁])
  · exact hθ₂.2.2 θ₁ ⟨hgt, by linarith [hθ₂.1.1, hθ₁.1.2]⟩
      (by rw [← hr_eq θ₁ hθ₁, hr12, hr_eq θ₂ hθ₂])

private lemma polar_univalent_local_G {μ : ℝ} (hμ : 0 < μ)
    {K : Set (HyperbolicSpace 2 (-1))} (hK_cpt : IsCompact K) (hK_conv : IsHyperbolicConvex K)
    (hK_loc : IsLocallyLambdaConvexHyperbolic (-1) μ K)
    {KB : ConvexBody E2} (hKB : (KB : Set E2) = Subtype.val '' (hyperbolicKleinHomeomorph 2 '' K))
    (h0_int : (0 : E2) ∈ interior (KB : Set E2))
    {q : ℝ → E2} (hq_cont : Continuous q) (hq_mem : ∀ θ, q θ ∈ (KB : Set E2))
    (hq_eq : ∀ θ, ⟪q θ, uPol θ⟫ = KB.innerSupportFun (uPol θ))
    (hq_unique : ∀ {θ : ℝ} {y : E2}, y ∈ (KB : Set E2) →
      (∀ w ∈ (KB : Set E2), ⟪w, uPol θ⟫ ≤ ⟪y, uPol θ⟫) → y = q θ)
    {θ₀ : ℝ} (huniq : ∀ t ∈ Ioo (θ₀ - 1) (θ₀ + 1), q t = q θ₀ → t = θ₀) :
    let H : ℝ → ℝ := fun θ ↦ KB.innerSupportFun (uPol θ)
    let Hp : ℝ → ℝ := fun θ ↦ ⟪q θ, uPol' θ⟫
    let z₀ : ℝ := Real.sqrt (1 - ‖q θ₀‖ ^ 2)
    let sq₀ : ℝ := Real.sqrt (1 - H θ₀ ^ 2)
    ∃ (w : ℝ × E2) (η : ℝ), 0 < η ∧
      w.1 = μ / z₀ - H θ₀ / sq₀ ∧
      w.2 0 = (μ / z₀) * q θ₀ 0 - Real.cos θ₀ / sq₀ ∧
      w.2 1 = (μ / z₀) * q θ₀ 1 - Real.sin θ₀ / sq₀ ∧
      (∀ t, HasDerivAt
        (fun θ ↦ w.1 * H θ - Real.sqrt (1 - H θ ^ 2) - (w.2 0 * Real.cos θ + w.2 1 * Real.sin θ))
        ((w.1 + H t / Real.sqrt (1 - H t ^ 2)) * Hp t - (-w.2 0 * Real.sin t + w.2 1 * Real.cos t))
        t) ∧
      (w.1 * H θ₀ - sq₀ - (w.2 0 * Real.cos θ₀ + w.2 1 * Real.sin θ₀) = 0) ∧
      (∀ t, dist t θ₀ < η →
        (w.1 * H t - Real.sqrt (1 - H t ^ 2) - (w.2 0 * Real.cos t + w.2 1 * Real.sin t) ≤ 0) ∧
        (z₀ / 2 ≤ Real.sqrt (1 - ‖q t‖ ^ 2)) ∧
        (⟪q t - q θ₀, (1 / sq₀) • uPol θ₀⟫ + (μ / (2 * z₀)) * ‖q t - q θ₀‖ ^ 2 ≤ 0) ∧
        (μ * Real.sqrt (1 - ‖q t‖ ^ 2) - (w.1 - (q t 0 * w.2 0 + q t 1 * w.2 1)) ≤
          -⟪q t - q θ₀, (1 / sq₀) • uPol θ₀⟫)) := by
  intro H Hp z₀ sq₀
  let κ := hyperbolicKleinHomeomorph 2
  set K_E : Set E2 := Subtype.val '' (κ '' K)
  have hKE_ball : K_E ⊆ Metric.ball 0 1 := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hq_memE : ∀ θ, q θ ∈ K_E := fun θ ↦ hKB ▸ hq_mem θ
  have hq_max : ∀ θ, ∀ y ∈ K_E, ⟪y, uPol θ⟫ ≤ ⟪q θ, uPol θ⟫ := fun θ y hy ↦
    (KB.inner_le_innerSupportFun (uPol θ) (by rwa [← SetLike.mem_coe, hKB])).trans_eq (hq_eq θ).symm
  have hH_eq : ∀ θ, H θ = ⟪q θ, uPol θ⟫ := fun θ ↦ (hq_eq θ).symm
  have hH_deriv : ∀ θ, HasDerivAt H (Hp θ) θ := hasDerivAt_supportFun_polar hq_mem hq_eq hq_cont
  have hqn_pos : ∀ θ, 0 < 1 - ‖q θ‖ ^ 2 := fun θ ↦
    one_sub_norm_sq_pos_of_mem_ball (hKE_ball (hq_memE θ))
  have hsq_pos : ∀ θ, 0 < 1 - H θ ^ 2 := fun θ ↦ by
    rw [hH_eq]; exact one_sub_inner_uPol_sq_pos (hqn_pos θ) θ
  have hz₀_pos : 0 < z₀ := Real.sqrt_pos.mpr (hqn_pos θ₀)
  have hsq₀_pos : 0 < sq₀ := Real.sqrt_pos.mpr (hsq_pos θ₀)
  obtain ⟨qm, hqm_eq, hpm_fr⟩ := klein_frontier_mem_hyperbolic_frontier hK_cpt
    (linear_support_mem_frontier_euc (uPol_ne_zero θ₀) (hq_memE θ₀) (hq_max θ₀))
  obtain ⟨w, hw, U₀, hU₀, hpmw, hU₀fr⟩ :=
    isLocallyLambdaConvexHyperbolic_iff.mp hK_loc _ hpm_fr
  obtain ⟨U_b, hU_b, hU_bK⟩ := (isLocallyLambdaConvexHyperbolic_iff_local_body (by norm_num)
    (by norm_num) hμ hK_cpt.isClosed hK_conv hpm_fr hw hpmw).mp ⟨U₀, hU₀, hU₀fr⟩
  have hpmw' : -TauCeti.lorentzForm ((κ.symm qm).toHyperboloid : ℝ × E2) w = μ := by
    simpa only [neg_neg, Real.sqrt_one, div_one] using hpmw
  obtain ⟨_, hv_id, hqw_eq, hloc_quad⟩ := klein_normal_and_strict_local hμ hw hpmw'
  have hz₀_qm : Real.sqrt (1 - ‖(qm : E2)‖ ^ 2) = z₀ := by simp [z₀, hqm_eq]
  set v₀ : E2 := -w.2 + (μ / z₀) • (qm : E2)
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    rw [hz₀_qm] at hv_id; change ⟪v₀, v₀⟫ - ⟪(qm : E2), v₀⟫ ^ 2 = 1 at hv_id
    rw [h0, inner_zero_right, inner_zero_right] at hv_id; norm_num at hv_id
  obtain ⟨ρ_b, hρ_b, hball_b⟩ := Metric.mem_nhds_iff.mp
    (κ.symm.continuous.continuousAt.preimage_mem_nhds hU_b)
  have hv₀_out : ∀ y ∈ K_E, ⟪y - q θ₀, v₀⟫ ≤ 0 := fun y hy ↦ by
    rw [← hqm_eq]
    have h := inner_le_zero_of_klein_local hμ (hKB ▸ KB.convex) hKE_ball (hqm_eq ▸ hq_memE θ₀) hw
      hpmw' (Metric.ball_mem_nhds (qm : E2) hρ_b)
      (fun y' hy' ↦ by
        rcases hy'.2 with ⟨q', ⟨p', hp'K, rfl⟩, hq'eq⟩
        have hy'_eq : y' = κ p' := Subtype.ext hq'eq.symm
        rw [hy'_eq, κ.symm_apply_apply]
        refine hU_bK ⟨?_, hp'K⟩
        have h1 : κ.symm (κ p') ∈ U_b := hball_b (hy'_eq ▸ hy'.1)
        rwa [κ.symm_apply_apply] at h1) hy
    rwa [hz₀_qm] at h
  have hv₀_vec : v₀ = ‖v₀‖ • uPol θ₀ :=
    smooth_normal_polar (hKB ▸ ⟨0, h0_int⟩) hKB hq_memE hq_eq
      (fun hy hm ↦ hq_unique (hKB ▸ hy) fun z hz ↦ hm z (hKB ▸ hz)) huniq hv₀_ne hv₀_out
  have hv₀_norm : ‖v₀‖ = 1 / sq₀ := by
    rw [hz₀_qm] at hv_id; change ⟪v₀, v₀⟫ - ⟪(qm : E2), v₀⟫ ^ 2 = 1 at hv_id
    rw [hqm_eq, hv₀_vec, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, uPol_norm, one_pow, mul_one, ← hH_eq θ₀] at hv_id
    have hsq : ‖v₀‖ ^ 2 * (1 - H θ₀ ^ 2) = 1 := by linear_combination hv_id
    have h2 : (‖v₀‖ * sq₀) ^ 2 = 1 := by rw [mul_pow, Real.sq_sqrt (hsq_pos θ₀).le]; exact hsq
    exact eq_one_div_of_mul_eq_one_left (by nlinarith [mul_pos (norm_pos_iff.mpr hv₀_ne) hsq₀_pos])
  have hv₀_eq : v₀ = (1 / sq₀) • uPol θ₀ := hv₀_norm ▸ hv₀_vec
  have hw20 : w.2 0 = (μ / z₀) * q θ₀ 0 - Real.cos θ₀ / sq₀ := by
    have h0 := congr_fun (congr_arg WithLp.ofLp (show v₀ = -w.2 + (μ / z₀) • (qm : E2) from rfl)) 0
    rw [hqm_eq, hv₀_eq] at h0
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, uPol, vec2_zero] at h0
    linarith [one_div_mul_eq_div sq₀ (Real.cos θ₀)]
  have hw21 : w.2 1 = (μ / z₀) * q θ₀ 1 - Real.sin θ₀ / sq₀ := by
    have h1 := congr_fun (congr_arg WithLp.ofLp (show v₀ = -w.2 + (μ / z₀) • (qm : E2) from rfl)) 1
    rw [hqm_eq, hv₀_eq] at h1
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, uPol, vec2_one] at h1
    linarith [one_div_mul_eq_div sq₀ (Real.sin θ₀)]
  have hw1 : w.1 = μ / z₀ - H θ₀ / sq₀ := by
    have hqw' := hqw_eq; rw [hz₀_qm, hqm_eq] at hqw'
    have hin : ⟪q θ₀, w.2⟫ = q θ₀ 0 * w.2 0 + q θ₀ 1 * w.2 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have hz₀_sq : z₀ ^ 2 = 1 - (q θ₀ 0 ^ 2 + q θ₀ 1 ^ 2) := by
      dsimp only [z₀]; rw [Real.sq_sqrt (hqn_pos θ₀).le, e2_norm_sq]
    have hHθ₀ : H θ₀ = q θ₀ 0 * Real.cos θ₀ + q θ₀ 1 * Real.sin θ₀ := by
      rw [hH_eq, uPol, inner_vec2]
    rw [hin, hw20, hw21] at hqw'; rw [hHθ₀]; field_simp [hz₀_pos.ne', hsq₀_pos.ne'] at hqw' ⊢
    linear_combination hqw' + μ * sq₀ * hz₀_sq
  have hcont_lin : ContinuousAt (fun t : ℝ ↦ w.1 - ⟪q t, w.2⟫) θ₀ :=
    continuousAt_const.sub (hq_cont.continuousAt.inner continuousAt_const)
  have hlin_pos₀ : 0 < w.1 - ⟪q θ₀, w.2⟫ := by rw [← hqm_eq, hqw_eq, hz₀_qm]; positivity
  have hcont_z : ContinuousAt (fun t : ℝ ↦ Real.sqrt (1 - ‖q t‖ ^ 2)) θ₀ :=
    (Real.continuous_sqrt.comp (by fun_prop)).continuousAt
  have hev_b : ∀ᶠ t in 𝓝 θ₀, q t ∈ Metric.ball (qm : E2) ρ_b :=
    hq_cont.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by simp [hqm_eq, hρ_b]))
  have hev : ∀ᶠ t in 𝓝 θ₀, q t ∈ Metric.ball (qm : E2) ρ_b ∧
      0 ≤ w.1 - ⟪q t, w.2⟫ ∧ z₀ / 2 ≤ Real.sqrt (1 - ‖q t‖ ^ 2) :=
    ((hev_b.and (hcont_lin.eventually (Ioi_mem_nhds hlin_pos₀) |>.mono fun _ h ↦ le_of_lt h)).and
      (hcont_z.eventually (Ioi_mem_nhds (by linarith : z₀ / 2 < Real.sqrt (1 - ‖q θ₀‖ ^ 2)))
        |>.mono fun _ h ↦ le_of_lt h)).mono fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩
  obtain ⟨η, hη, hη_sub⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨w, η, hη, hw1, hw20, hw21, fun θ ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · have hsqt : 0 < Real.sqrt (1 - H θ ^ 2) := Real.sqrt_pos.mpr (hsq_pos θ)
    have hquad : HasDerivAt (fun t : ℝ ↦ 1 - H t ^ 2) (-2 * H θ * Hp θ) θ :=
      ((hasDerivAt_const θ (1 : ℝ)).sub ((hH_deriv θ).pow 2)).congr_deriv (by ring)
    have hsqd : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - H t ^ 2))
        (-H θ * Hp θ / Real.sqrt (1 - H θ ^ 2)) θ :=
      ((Real.hasDerivAt_sqrt (hsq_pos θ).ne').comp θ hquad).congr_deriv (by
        field_simp [hsqt.ne'])
    have htrig : HasDerivAt (fun t : ℝ ↦ w.2 0 * Real.cos t + w.2 1 * Real.sin t)
        (-w.2 0 * Real.sin θ + w.2 1 * Real.cos θ) θ :=
      (((Real.hasDerivAt_cos θ).const_mul (w.2 0)).add
        ((Real.hasDerivAt_sin θ).const_mul (w.2 1))).congr_deriv (by ring)
    exact ((((hH_deriv θ).const_mul w.1).sub hsqd).sub htrig).congr_deriv (by
      field_simp [hsqt.ne']; ring)
  · rw [hw1, hw20, hw21]
    have hHθ₀ : H θ₀ = q θ₀ 0 * Real.cos θ₀ + q θ₀ 1 * Real.sin θ₀ := by
      rw [hH_eq, uPol, inner_vec2]
    have hsq2 : sq₀ ^ 2 = 1 - H θ₀ ^ 2 := Real.sq_sqrt (hsq_pos θ₀).le
    have hcs := Real.cos_sq_add_sin_sq θ₀
    field_simp [hz₀_pos.ne', hsq₀_pos.ne']
    linear_combination μ * sq₀ * hHθ₀ - z₀ * hsq2 + z₀ * hcs
  · obtain ⟨hdist_b, hlin_t, hz_t⟩ := hη_sub ht
    have hB_t : κ.symm ⟨q t, hKE_ball (hq_memE t)⟩ ∈ hyperbolicLambdaBall (-1) μ w := by
      rcases hq_memE t with ⟨q', ⟨p', hp'K, rfl⟩, hq'eq⟩
      have hsub_eq : (⟨q t, hKE_ball (hq_memE t)⟩ : Metric.ball (0 : E2) 1) = κ p' :=
        Subtype.ext hq'eq.symm
      rw [hsub_eq, κ.symm_apply_apply]
      refine hU_bK ⟨?_, hp'K⟩
      have h1 : κ.symm (κ p') ∈ U_b := hball_b (by
        rw [Metric.mem_ball, Subtype.dist_eq]; change dist (κ p' : E2) (qm : E2) < ρ_b; rwa [hq'eq])
      rwa [κ.symm_apply_apply] at h1
    have hGt : w.1 * H t - Real.sqrt (1 - H t ^ 2) -
        (w.2 0 * Real.cos t + w.2 1 * Real.sin t) ≤ 0 := by
      have hmink : w.1 ^ 2 - w.2 0 ^ 2 - w.2 1 ^ 2 = μ ^ 2 - 1 := by
        have h := (isHyperbolicLambdaParam_iff.mp hw).1
        rw [TauCeti.minkowskiNormSq_def, show (-(-1 : ℝ)) = 1 by norm_num, Real.sqrt_one,
          div_one, e2_norm_sq] at h; linarith
      have hlt1 : q t 0 ^ 2 + q t 1 ^ 2 < 1 := by rw [← e2_norm_sq]; linarith [hqn_pos t]
      have hin_w : ⟪q t, w.2⟫ = q t 0 * w.2 0 + q t 1 * w.2 1 := by
        simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
      have hB_in := (mem_hyperbolicLambdaBall_klein ⟨q t, hKE_ball (hq_memE t)⟩).mp hB_t
      change w.1 - ⟪q t, w.2⟫ ≤ μ * Real.sqrt (1 - ‖q t‖ ^ 2) at hB_in
      rw [hin_w, e2_norm_sq, show 1 - (q t 0 ^ 2 + q t 1 ^ 2) =
        1 - q t 0 ^ 2 - q t 1 ^ 2 by ring] at hB_in
      have hP := (lorentz_parseval_polar (θ := t) hmink hlt1 (by rwa [← hin_w]) hB_in).2
      have hHt : H t = q t 0 * Real.cos t + q t 1 * Real.sin t := by rw [hH_eq, uPol, inner_vec2]
      rwa [hHt]
    have hquad_t := (hloc_quad ⟨q t, hKE_ball (hq_memE t)⟩ hB_t).1
    rw [hz₀_qm] at hquad_t
    change ⟪q t - (qm : E2), v₀⟫ + (μ / (2 * z₀)) * ‖q t - (qm : E2)‖ ^ 2 ≤ 0 at hquad_t
    rw [hqm_eq, hv₀_eq] at hquad_t
    have hDc_ub : μ * Real.sqrt (1 - ‖q t‖ ^ 2) - (w.1 - (q t 0 * w.2 0 + q t 1 * w.2 1)) ≤
        -⟪q t - q θ₀, (1 / sq₀) • uPol θ₀⟫ := by
      set d := q t - q θ₀
      have hnorm_y : 1 - ‖q t‖ ^ 2 = (1 - ‖q θ₀‖ ^ 2) - 2 * ⟪q θ₀, d⟫ - ‖d‖ ^ 2 := by
        have hyq : q t = q θ₀ + d := by simp [d]
        rw [hyq, norm_add_sq_real]; ring
      have hsqrt_ub : Real.sqrt (1 - ‖q t‖ ^ 2) ≤ z₀ - (2 * ⟪q θ₀, d⟫ + ‖d‖ ^ 2) / (2 * z₀) := by
        have hrhs : z₀ - (2 * ⟪q θ₀, d⟫ + ‖d‖ ^ 2) / (2 * z₀) =
            ((1 - ‖q θ₀‖ ^ 2) + (1 - ‖q t‖ ^ 2)) / (2 * z₀) := by
          rw [hnorm_y]; field_simp [hz₀_pos.ne']; linarith [Real.sq_sqrt (hqn_pos θ₀).le]
        rw [hrhs, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (Real.sqrt (1 - ‖q t‖ ^ 2) - z₀), Real.sq_sqrt (hqn_pos t).le,
          Real.sq_sqrt (hqn_pos θ₀).le]
      have hlin_id : ⟪d, (1 / sq₀) • uPol θ₀⟫ = (w.1 - ⟪q t, w.2⟫) - (w.1 - ⟪q θ₀, w.2⟫) +
          (μ / z₀) * ⟪q θ₀, d⟫ := by
        rw [← hv₀_eq]; dsimp only [v₀, d]; rw [hqm_eq]
        simp only [inner_sub_left, inner_add_right, inner_neg_right, real_inner_smul_right]
        rw [real_inner_comm (q θ₀)]; simp only [inner_sub_right]; ring
      have hqw_θ₀ : w.1 - ⟪q θ₀, w.2⟫ = μ * z₀ := by rw [← hqm_eq, ← hz₀_qm]; exact hqw_eq
      have hin_t : ⟪q t, w.2⟫ = q t 0 * w.2 0 + q t 1 * w.2 1 := by
        simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
      have hmul := mul_le_mul_of_nonneg_left hsqrt_ub hμ.le
      have halg : μ * (z₀ - (2 * ⟪q θ₀, d⟫ + ‖d‖ ^ 2) / (2 * z₀)) =
          μ * z₀ - (μ / z₀) * ⟪q θ₀, d⟫ - (μ / (2 * z₀)) * ‖d‖ ^ 2 := by
        field_simp [hz₀_pos.ne']; ring
      rw [halg] at hmul; rw [← hin_t]
      linarith [show 0 ≤ (μ / (2 * z₀)) * ‖d‖ ^ 2 by positivity]
    exact ⟨hGt, hz_t, hquad_t, hDc_ub⟩

private lemma w0_antitoneOn_polar {μ : ℝ} (hμ : 0 < μ)
    {K : Set (HyperbolicSpace 2 (-1))} (hK_cpt : IsCompact K) (hK_conv : IsHyperbolicConvex K)
    (hK_loc : IsLocallyLambdaConvexHyperbolic (-1) μ K)
    {KB : ConvexBody E2} (hKB : (KB : Set E2) = Subtype.val '' (hyperbolicKleinHomeomorph 2 '' K))
    (h0_int : (0 : E2) ∈ interior (KB : Set E2))
    {q : ℝ → E2} (hq_cont : Continuous q) (hq_mem : ∀ θ, q θ ∈ (KB : Set E2))
    (hq_eq : ∀ θ, ⟪q θ, uPol θ⟫ = KB.innerSupportFun (uPol θ))
    (hq_unique : ∀ {θ : ℝ} {y : E2}, y ∈ (KB : Set E2) →
      (∀ w ∈ (KB : Set E2), ⟪w, uPol θ⟫ ≤ ⟪y, uPol θ⟫) → y = q θ)
    {a b : ℝ} (hab_len : b - a ≤ 1)
    (hHp_nn : ∀ θ ∈ Icc a b, 0 ≤ ⟪q θ, uPol' θ⟫) :
    AntitoneOn (fun θ ↦ μ / Real.sqrt (1 - ‖q θ‖ ^ 2) -
      ⟪q θ, uPol θ⟫ / Real.sqrt (1 - ⟪q θ, uPol θ⟫ ^ 2)) (Icc a b) := by
  have hKE_ball : (KB : Set E2) ⊆ Metric.ball 0 1 := by
    rw [hKB]; rintro _ ⟨y, _, rfl⟩; exact y.2
  have hq_max : ∀ θ, ∀ y ∈ (KB : Set E2), ⟪y, uPol θ⟫ ≤ ⟪q θ, uPol θ⟫ := fun θ y hy ↦
    (KB.inner_le_innerSupportFun (uPol θ) hy).trans_eq (hq_eq θ).symm
  let H : ℝ → ℝ := fun θ ↦ KB.innerSupportFun (uPol θ)
  let Hp : ℝ → ℝ := fun θ ↦ ⟪q θ, uPol' θ⟫
  have hH_eq : ∀ θ, H θ = ⟪q θ, uPol θ⟫ := fun θ ↦ (hq_eq θ).symm
  have hH_deriv : ∀ θ, HasDerivAt H (Hp θ) θ := hasDerivAt_supportFun_polar hq_mem hq_eq hq_cont
  have hH_pos : ∀ θ, 0 < H θ := innerSupportFun_uPol_pos h0_int
  have hqn_pos : ∀ θ, 0 < 1 - ‖q θ‖ ^ 2 := fun θ ↦
    one_sub_norm_sq_pos_of_mem_ball (hKE_ball (hq_mem θ))
  have hsq_pos : ∀ θ, 0 < 1 - H θ ^ 2 := fun θ ↦ by
    rw [hH_eq]; exact one_sub_inner_uPol_sq_pos (hqn_pos θ) θ
  let W₀ : ℝ → ℝ := fun θ ↦ μ / Real.sqrt (1 - ‖q θ‖ ^ 2) - H θ / Real.sqrt (1 - H θ ^ 2)
  rw [show (fun θ ↦ μ / Real.sqrt (1 - ‖q θ‖ ^ 2) -
      ⟪q θ, uPol θ⟫ / Real.sqrt (1 - ⟪q θ, uPol θ⟫ ^ 2)) = W₀ by ext θ; simp only [W₀, hH_eq]]
  have hH_cont : Continuous H := by
    rw [show H = fun θ ↦ ⟪q θ, uPol θ⟫ from funext hH_eq]; exact hq_cont.inner continuous_uPol
  have hW₀_cont : Continuous W₀ :=
    (continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
      fun θ ↦ (Real.sqrt_pos.mpr (hqn_pos θ)).ne').sub
      (hH_cont.div (Real.continuous_sqrt.comp (by fun_prop))
        fun θ ↦ (Real.sqrt_pos.mpr (hsq_pos θ)).ne')
  obtain ⟨hfiber, hS_cnt⟩ := polar_fiber_and_countable hq_mem hq_eq hq_unique hab_len
  refine Convex.antitoneOn_of_right_slope_nonpos_of_countable hW₀_cont.continuousOn hS_cnt
    fun θ₀ ⟨hθ₀_ioo, hθ₀S⟩ ε hε δ hδ ↦ ?_
  by_cases hex_right : ∃ u ∈ Ioo θ₀ (θ₀ + 1), q u = q θ₀
  · obtain ⟨u, ⟨hu1, hu2⟩, hqu⟩ := hex_right
    let h' : ℝ := min (min (u - θ₀) (b - θ₀)) δ / 2
    have hh'_pos : 0 < h' := half_pos (lt_min (lt_min (sub_pos.mpr hu1) (sub_pos.mpr hθ₀_ioo.2)) hδ)
    have hh'_ltδ : h' < δ :=
      (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans_lt (half_lt_self hδ)
    have hh'_leu : h' ≤ u - θ₀ :=
      (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two).trans
        (half_le_self (sub_pos.mpr hu1).le)
    have hh'_leb : θ₀ + h' ≤ b := by
      have h1 : h' ≤ b - θ₀ :=
        (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
          zero_le_two).trans (half_le_self (sub_pos.mpr hθ₀_ioo.2).le)
      linarith
    have hq_eq' : q (θ₀ + h') = q θ₀ := hfiber (by linarith) (by linarith) (by linarith) hqu.symm
    have hH_le : H θ₀ ≤ H (θ₀ + h') :=
      monotoneOn_of_deriv_nonneg (convex_Icc θ₀ (θ₀ + h')) hH_cont.continuousOn
        (fun t _ ↦ (hH_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hH_deriv t).deriv]
          exact hHp_nn t ⟨by linarith [hθ₀_ioo.1, (interior_Icc (a := θ₀) (b := θ₀ + h') ▸ ht).1],
            by linarith [(interior_Icc (a := θ₀) (b := θ₀ + h') ▸ ht).2]⟩)
        ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have hf_le : H θ₀ / Real.sqrt (1 - H θ₀ ^ 2) ≤
        H (θ₀ + h') / Real.sqrt (1 - H (θ₀ + h') ^ 2) :=
      (div_le_div_of_nonneg_right hH_le (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (hH_pos (θ₀ + h')).le (Real.sqrt_pos.mpr (hsq_pos (θ₀ + h')))
          (Real.sqrt_le_sqrt (by nlinarith [hH_pos θ₀, hH_pos (θ₀ + h')])))
    refine ⟨h', ⟨hh'_pos, hh'_ltδ⟩, ?_⟩
    dsimp only [W₀]; rw [hq_eq']; linarith [mul_pos hε hh'_pos]
  · push Not at hex_right
    have huniq_q : ∀ t ∈ Ioo (θ₀ - 1) (θ₀ + 1), q t = q θ₀ → t = θ₀ := fun t ht hqt ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hθ₀S ⟨hθ₀_ioo, ⟨t, ⟨ht.1, hlt⟩, hqt⟩, fun u hu ↦ hex_right u hu⟩
      · exact hex_right t ⟨hgt, ht.2⟩ hqt
    obtain ⟨w, η, hη, hw1, hw20, hw21, hG_deriv, hGθ₀, hη_sub⟩ :=
      polar_univalent_local_G hμ hK_cpt hK_conv hK_loc hKB h0_int hq_cont hq_mem hq_eq hq_unique
        huniq_q
    set z₀ := Real.sqrt (1 - ‖q θ₀‖ ^ 2); set sq₀ := Real.sqrt (1 - H θ₀ ^ 2)
    have hz₀_pos : 0 < z₀ := Real.sqrt_pos.mpr (hqn_pos θ₀)
    have hsq₀_pos : 0 < sq₀ := Real.sqrt_pos.mpr (hsq_pos θ₀)
    let G : ℝ → ℝ := fun θ ↦
      w.1 * H θ - Real.sqrt (1 - H θ ^ 2) - (w.2 0 * Real.cos θ + w.2 1 * Real.sin θ)
    let dG : ℝ → ℝ := fun θ ↦
      (w.1 + H θ / Real.sqrt (1 - H θ ^ 2)) * Hp θ - (-w.2 0 * Real.sin θ + w.2 1 * Real.cos θ)
    let K_lip : ℝ := (2 * z₀ / (μ * sq₀ ^ 2)) / (z₀ / 2) ^ 2
    have hK_lip_pos : 0 < K_lip := by positivity
    let r : ℝ := min (min (min (η / 2) (δ / 2)) (b - θ₀)) (ε / (2 * K_lip))
    have hr_pos : 0 < r := lt_min (lt_min (lt_min (half_pos hη) (half_pos hδ))
      (sub_pos.mpr hθ₀_ioo.2)) (by positivity)
    have hr_ltη : r < η :=
      (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans_lt
        (half_lt_self hη)
    have hr_ltδ : r < δ :=
      (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans_lt
        (half_lt_self hδ)
    have hr_leb : θ₀ + r ≤ b := by
      have : r ≤ b - θ₀ := (min_le_left _ _).trans (min_le_right _ _); linarith
    have hr_leε : K_lip * r ≤ ε / 2 := by
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K_lip)).mp (min_le_right _ _ : r ≤ _)
      linarith
    have hGr_le : G (θ₀ + r) ≤ 0 :=
      (hη_sub (θ₀ + r) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]; exact hr_ltη)).1
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G dG (show θ₀ < θ₀ + r by linarith)
      (fun t _ ↦ (hG_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hG_deriv t)
    have hdG_c : dG c ≤ 0 := by
      change G θ₀ = 0 at hGθ₀
      rw [hc_eq, hGθ₀, sub_zero, add_sub_cancel_left]
      exact div_nonpos_of_nonpos_of_nonneg hGr_le hr_pos.le
    obtain ⟨hGc_le, hz_c_ge, hquad_c, hDc_ub1⟩ := hη_sub c (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]; linarith [hc_mem.2])
    set dc : ℝ := c - θ₀; set d : E2 := q c - q θ₀
    have hdc_pos : 0 < dc := sub_pos.mpr hc_mem.1
    have hdc_lt : dc < r := by dsimp only [dc]; linarith [hc_mem.2]
    have hd_sup : -⟪d, (1 / sq₀) • uPol θ₀⟫ ≤ (1 / sq₀) * dc * ‖d‖ := by
      have hsub : 0 ≤ ⟪d, uPol c⟫ := by
        dsimp only [d]; rw [inner_sub_left]; linarith [hq_max c (q θ₀) (hq_mem θ₀)]
      have hdu : ‖uPol c - uPol θ₀‖ ≤ dc := by
        have hsq : ‖uPol c - uPol θ₀‖ ^ 2 = 4 * Real.sin (dc / 2) ^ 2 := by
          rw [e2_norm_sq]; simp only [uPol, vec2, PiLp.sub_apply]
          change (Real.cos c - Real.cos θ₀) ^ 2 + (Real.sin c - Real.sin θ₀) ^ 2 = _
          rw [Real.cos_sub_cos, Real.sin_sub_sin]
          linear_combination 4 * Real.sin (dc / 2) ^ 2 * Real.sin_sq_add_cos_sq ((c + θ₀) / 2)
        have hsin_le : |Real.sin (dc / 2)| ≤ dc / 2 := by
          simpa [abs_of_pos (half_pos hdc_pos)] using (Real.abs_sin_le_abs (x := dc / 2))
        have hle2 : 4 * Real.sin (dc / 2) ^ 2 ≤ dc ^ 2 := by
          have h1 : Real.sin (dc / 2) ^ 2 ≤ (dc / 2) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
          linarith
        exact (sq_le_sq₀ (norm_nonneg _) hdc_pos.le).mp (by rw [hsq]; exact hle2)
      have hcs_d : ⟪d, uPol c - uPol θ₀⟫ ≤ ‖d‖ * dc :=
        (real_inner_le_norm d _).trans (mul_le_mul_of_nonneg_left hdu (norm_nonneg d))
      rw [inner_sub_right] at hcs_d
      rw [real_inner_smul_right]; nlinarith [one_div_pos.mpr hsq₀_pos]
    have hd_norm_le : ‖d‖ ≤ (2 * z₀ / (μ * sq₀)) * dc := by
      have h1 : (μ / (2 * z₀)) * ‖d‖ ^ 2 ≤ (1 / sq₀) * dc * ‖d‖ := by
        linarith only [hquad_c, hd_sup]
      by_cases hd0 : ‖d‖ = 0
      · rw [hd0]; positivity
      · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
        have h2 : ‖d‖ * (μ / (2 * z₀)) ≤ (1 / sq₀) * dc := by nlinarith only [h1, hd_pos]
        calc ‖d‖ ≤ (1 / sq₀) * dc / (μ / (2 * z₀)) :=
              (le_div_iff₀ (show (0 : ℝ) < μ / (2 * z₀) by positivity)).mpr h2
          _ = (2 * z₀ / (μ * sq₀)) * dc := by field_simp [hμ.ne', hz₀_pos.ne', hsq₀_pos.ne']
    set zc := Real.sqrt (1 - ‖q c‖ ^ 2); set sqc := Real.sqrt (1 - H c ^ 2)
    have hzc_pos : 0 < zc := Real.sqrt_pos.mpr (hqn_pos c)
    have hsqc_pos : 0 < sqc := Real.sqrt_pos.mpr (hsq_pos c)
    set Dc := μ * zc - (w.1 - (q c 0 * w.2 0 + q c 1 * w.2 1))
    have hDc_le : Dc ≤ (2 * z₀ / (μ * sq₀ ^ 2)) * dc ^ 2 := by
      calc Dc ≤ -⟪d, (1 / sq₀) • uPol θ₀⟫ := hDc_ub1
        _ ≤ (1 / sq₀) * dc * ‖d‖ := hd_sup
        _ ≤ (1 / sq₀) * dc * ((2 * z₀ / (μ * sq₀)) * dc) :=
            mul_le_mul_of_nonneg_left hd_norm_le (by positivity)
        _ = (2 * z₀ / (μ * sq₀ ^ 2)) * dc ^ 2 := by ring
    have hHc : H c = q c 0 * Real.cos c + q c 1 * Real.sin c := by rw [hH_eq, uPol, inner_vec2]
    have hHpc : Hp c = -q c 0 * Real.sin c + q c 1 * Real.cos c := by
      dsimp only [Hp]; rw [uPol', inner_vec2]; ring
    have hmaster := polar_master_w0_identity (μ := μ) (w1 := w.1) (w20 := w.2 0) (w21 := w.2 1)
      (x0 := q c 0) (x1 := q c 1) (θ := c) hzc_pos.ne'
      (by dsimp only [zc]; rw [Real.sq_sqrt (hqn_pos c).le, e2_norm_sq]; ring)
      hsqc_pos.ne' (by dsimp only [sqc]; rw [← hHc]; exact Real.sq_sqrt (hsq_pos c).le)
    have hW₀_diff : W₀ c - W₀ θ₀ = (Dc + H c * G c + Hp c * dG c) / zc ^ 2 := by
      rw [show W₀ θ₀ = w.1 from hw1.symm]
      change μ / zc - H c / sqc - w.1 = (Dc + H c * G c + Hp c * dG c) / zc ^ 2
      have hG_eq : G c = w.1 * H c - sqc - (w.2 0 * Real.cos c + w.2 1 * Real.sin c) := rfl
      have hdG_eq : dG c =
          (w.1 + H c / sqc) * Hp c - (-w.2 0 * Real.sin c + w.2 1 * Real.cos c) := rfl
      rw [hG_eq, hdG_eq]; dsimp only [Dc]; rw [hHc, hHpc]; exact hmaster
    have hterm2 : H c * G c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hH_pos c).le hGc_le
    have hterm3 : Hp c * dG c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hHp_nn c ⟨le_trans hθ₀_ioo.1.le hc_mem.1.le,
        le_trans hc_mem.2.le hr_leb⟩) hdG_c
    have hzc_sq_ge : (z₀ / 2) ^ 2 ≤ zc ^ 2 := by nlinarith only [half_pos hz₀_pos, hz_c_ge]
    refine ⟨dc, ⟨hdc_pos, hdc_lt.trans hr_ltδ⟩, ?_⟩
    rw [show θ₀ + dc = c by dsimp only [dc]; ring, hW₀_diff, div_le_iff₀ (sq_pos_of_pos hzc_pos)]
    have hDc_bound : Dc ≤ (ε / 2) * (z₀ / 2) ^ 2 * dc := by
      have hK_eq : 2 * z₀ / (μ * sq₀ ^ 2) = K_lip * (z₀ / 2) ^ 2 := by
        dsimp only [K_lip]; field_simp [(half_pos hz₀_pos).ne']
      rw [hK_eq] at hDc_le
      have hmul_dc : K_lip * dc ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left hdc_lt.le hK_lip_pos.le).trans hr_leε
      calc Dc ≤ (K_lip * (z₀ / 2) ^ 2) * dc ^ 2 := hDc_le
        _ = (K_lip * dc) * ((z₀ / 2) ^ 2 * dc) := by ring
        _ ≤ (ε / 2) * ((z₀ / 2) ^ 2 * dc) := mul_le_mul_of_nonneg_right hmul_dc (by positivity)
        _ = (ε / 2) * (z₀ / 2) ^ 2 * dc := by ring
    have hε_dc : 0 ≤ ε * dc := mul_nonneg hε.le hdc_pos.le
    have hmul_z : (ε / 2) * (z₀ / 2) ^ 2 * dc ≤ ε * dc * zc ^ 2 := by
      nlinarith only [hzc_sq_ge, hε_dc, sq_nonneg (z₀ / 2)]
    linarith only [hDc_bound, hterm2, hterm3, hmul_z]

private lemma w0_monotoneOn_polar {μ : ℝ} (hμ : 0 < μ)
    {K : Set (HyperbolicSpace 2 (-1))} (hK_cpt : IsCompact K) (hK_conv : IsHyperbolicConvex K)
    (hK_loc : IsLocallyLambdaConvexHyperbolic (-1) μ K)
    {KB : ConvexBody E2} (hKB : (KB : Set E2) = Subtype.val '' (hyperbolicKleinHomeomorph 2 '' K))
    (h0_int : (0 : E2) ∈ interior (KB : Set E2))
    {q : ℝ → E2} (hq_cont : Continuous q) (hq_mem : ∀ θ, q θ ∈ (KB : Set E2))
    (hq_eq : ∀ θ, ⟪q θ, uPol θ⟫ = KB.innerSupportFun (uPol θ))
    (hq_unique : ∀ {θ : ℝ} {y : E2}, y ∈ (KB : Set E2) →
      (∀ w ∈ (KB : Set E2), ⟪w, uPol θ⟫ ≤ ⟪y, uPol θ⟫) → y = q θ)
    {a b : ℝ} (hab_len : b - a ≤ 1)
    (hHp_np : ∀ θ ∈ Icc a b, ⟪q θ, uPol' θ⟫ ≤ 0) :
    MonotoneOn (fun θ ↦ μ / Real.sqrt (1 - ‖q θ‖ ^ 2) -
      ⟪q θ, uPol θ⟫ / Real.sqrt (1 - ⟪q θ, uPol θ⟫ ^ 2)) (Icc a b) := by
  let L : (ℝ × E2) ≃L[ℝ] (ℝ × E2) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr reflY.toContinuousLinearEquiv
  have hqL : ∀ v, TauCeti.minkowskiNormSq (L v) = TauCeti.minkowskiNormSq v := fun v ↦ by
    simp [L, TauCeti.minkowskiNormSq_def, reflY.norm_map]
  have hFL : MapsTo L (TauCeti.futureCone E2) (TauCeti.futureCone E2) := fun v hv ↦ by
    rw [TauCeti.mem_futureCone] at hv ⊢; simpa [L, reflY.norm_map] using hv
  let Φ := HyperbolicSpace.ofLorentz (c := -1) L hqL hFL
  let K' : Set (HyperbolicSpace 2 (-1)) := Φ '' K
  have hΦ_klein : ∀ p : HyperbolicSpace 2 (-1),
      (hyperbolicKleinHomeomorph 2 (Φ p) : E2) =
        reflY (hyperbolicKleinHomeomorph 2 p : E2) := fun p ↦ by
    rw [coe_hyperbolicKleinHomeomorph, coe_hyperbolicKleinHomeomorph,
      val_hyperboloidToKlein,
      val_hyperboloidToKlein, ← HyperbolicSpace.toHyperboloid_def,
      ← HyperbolicSpace.toHyperboloid_def, HyperbolicSpace.coe_toHyperboloid_ofLorentz]
    rw [map_smul]; rfl
  have hK'_E : Subtype.val '' (hyperbolicKleinHomeomorph 2 '' K') = reflY '' (KB : Set E2) := by
    rw [hKB]; ext z; constructor
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(hyperbolicKleinHomeomorph 2 p : E2),
        ⟨hyperbolicKleinHomeomorph 2 p, ⟨p, hp, rfl⟩, rfl⟩,
        (hΦ_klein p).symm⟩
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨hyperbolicKleinHomeomorph 2 (Φ p), ⟨Φ p, ⟨p, hp, rfl⟩, rfl⟩, hΦ_klein p⟩
  have hK'_conv : IsHyperbolicConvex K' :=
    HyperbolicSpace.isHyperbolicConvex_ofLorentz_image L hqL hFL hK_conv
  have hK'_loc : IsLocallyLambdaConvexHyperbolic (-1) μ K' :=
    isLocallyLambdaConvexHyperbolic_ofLorentz_image L hqL hFL hK_loc
  let KB' : ConvexBody E2 := ⟨reflY '' (KB : Set E2), KB.convex.linear_image reflY.toLinearMap,
    KB.isCompact.image reflY.continuous, KB.nonempty.image reflY⟩
  have h0_int' : (0 : E2) ∈ interior (KB' : Set E2) := by
    change (0 : E2) ∈ interior (reflY.toHomeomorph '' (KB : Set E2))
    rw [← reflY.toHomeomorph.image_interior]; exact ⟨0, h0_int, map_zero reflY⟩
  have huPol_refl : ∀ θ, reflY (uPol θ) = uPol (-θ) := fun θ ↦ by
    ext i; fin_cases i <;> simp [reflY, uPol, vec2, Real.cos_neg, Real.sin_neg]
  have huPol'_refl : ∀ θ, reflY (uPol' θ) = -uPol' (-θ) := fun θ ↦ by
    ext i; fin_cases i <;> simp [reflY, uPol', vec2, Real.cos_neg, Real.sin_neg]
  let q' : ℝ → E2 := fun θ ↦ reflY (q (-θ))
  have hq'_mem : ∀ θ, q' θ ∈ (KB' : Set E2) := fun θ ↦ ⟨q (-θ), hq_mem (-θ), rfl⟩
  have hq'_max : ∀ θ, ∀ y ∈ (KB' : Set E2), ⟪y, uPol θ⟫ ≤ ⟪q' θ, uPol θ⟫ := by
    rintro θ _ ⟨y, hy, rfl⟩
    rw [show uPol θ = reflY (uPol (-θ)) by rw [huPol_refl, neg_neg],
      reflY.inner_map_map, reflY.inner_map_map]
    exact (KB.inner_le_innerSupportFun (uPol (-θ)) hy).trans_eq (hq_eq (-θ)).symm
  have hq'_eq : ∀ θ, ⟪q' θ, uPol θ⟫ = KB'.innerSupportFun (uPol θ) := fun θ ↦
    le_antisymm (KB'.inner_le_innerSupportFun (uPol θ) (hq'_mem θ))
      (let ⟨y, hy, hy_eq⟩ := KB'.exists_mem_inner_eq_innerSupportFun (uPol θ)
       hy_eq ▸ hq'_max θ y hy)
  have hq'_unique : ∀ {θ : ℝ} {y : E2}, y ∈ (KB' : Set E2) →
      (∀ w ∈ (KB' : Set E2), ⟪w, uPol θ⟫ ≤ ⟪y, uPol θ⟫) → y = q' θ := by
    rintro θ _ ⟨y, hy, rfl⟩ hmax
    have hy_eq : y = q (-θ) := hq_unique hy fun w hw ↦ by
      have h := hmax (reflY w) ⟨w, hw, rfl⟩
      rwa [show uPol θ = reflY (uPol (-θ)) by rw [huPol_refl, neg_neg],
        reflY.inner_map_map, reflY.inner_map_map] at h
    simp [q', hy_eq]
  have hanti := w0_antitoneOn_polar hμ (hK_cpt.image Φ.continuous) hK'_conv hK'_loc hK'_E.symm
    h0_int' (reflY.continuous.comp (hq_cont.comp continuous_neg)) hq'_mem hq'_eq hq'_unique
    (a := -b) (b := -a) (by linarith) fun θ ⟨h1, h2⟩ ↦ by
      have h := hHp_np (-θ) ⟨by linarith, by linarith⟩
      change 0 ≤ ⟪reflY (q (-θ)), uPol' θ⟫
      rw [show uPol' θ = -reflY (uPol' (-θ)) by rw [huPol'_refl, neg_neg, neg_neg],
        inner_neg_right, reflY.inner_map_map]; linarith
  intro x hx y hy hxy
  have h := hanti (show -y ∈ Icc (-b) (-a) from ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    (show -x ∈ Icc (-b) (-a) from ⟨by linarith [hx.2], by linarith [hx.1]⟩) (by linarith)
  have hinner : ∀ t : ℝ, ⟪reflY (q t), uPol (-t)⟫ = ⟪q t, uPol t⟫ := fun t ↦ by
    rw [← huPol_refl t, reflY.inner_map_map]
  simpa [q', reflY.norm_map, hinner] using h

private lemma hp_strictAntiOn_of_w0_gt_mu {μ : ℝ} (hμ : 0 < μ)
    {K : Set (HyperbolicSpace 2 (-1))} (hK_cpt : IsCompact K) (hK_conv : IsHyperbolicConvex K)
    (hK_loc : IsLocallyLambdaConvexHyperbolic (-1) μ K)
    {KB : ConvexBody E2} (hKB : (KB : Set E2) = Subtype.val '' (hyperbolicKleinHomeomorph 2 '' K))
    (h0_int : (0 : E2) ∈ interior (KB : Set E2))
    {q : ℝ → E2} (hq_cont : Continuous q) (hq_mem : ∀ θ, q θ ∈ (KB : Set E2))
    (hq_eq : ∀ θ, ⟪q θ, uPol θ⟫ = KB.innerSupportFun (uPol θ))
    (hq_unique : ∀ {θ : ℝ} {y : E2}, y ∈ (KB : Set E2) →
      (∀ w ∈ (KB : Set E2), ⟪w, uPol θ⟫ ≤ ⟪y, uPol θ⟫) → y = q θ)
    {θ₁ : ℝ} (hHp₁ : ⟪q θ₁, uPol' θ₁⟫ = 0)
    (hW₁ : μ < μ / Real.sqrt (1 - ‖q θ₁‖ ^ 2) -
      ⟪q θ₁, uPol θ₁⟫ / Real.sqrt (1 - ⟪q θ₁, uPol θ₁⟫ ^ 2)) :
    ∃ η ∈ Ioc (0 : ℝ) (1 / 2), StrictAntiOn (fun θ ↦ ⟪q θ, uPol' θ⟫) (Icc (θ₁ - η) (θ₁ + η)) := by
  have hKE_ball : (KB : Set E2) ⊆ Metric.ball 0 1 := by rw [hKB]; rintro _ ⟨y, _, rfl⟩; exact y.2
  let H : ℝ → ℝ := fun θ ↦ KB.innerSupportFun (uPol θ)
  let Hp : ℝ → ℝ := fun θ ↦ ⟪q θ, uPol' θ⟫
  have hH_eq : ∀ θ, H θ = ⟪q θ, uPol θ⟫ := fun θ ↦ (hq_eq θ).symm
  have hH_deriv : ∀ θ, HasDerivAt H (Hp θ) θ := hasDerivAt_supportFun_polar hq_mem hq_eq hq_cont
  have hH_pos : ∀ θ, 0 < H θ := innerSupportFun_uPol_pos h0_int
  have hqn_pos : ∀ θ, 0 < 1 - ‖q θ‖ ^ 2 := fun θ ↦
    one_sub_norm_sq_pos_of_mem_ball (hKE_ball (hq_mem θ))
  have hsq_pos : ∀ θ, 0 < 1 - H θ ^ 2 := fun θ ↦ by
    rw [hH_eq]; exact one_sub_inner_uPol_sq_pos (hqn_pos θ) θ
  have hnorm_orth : ∀ θ, ‖q θ‖ ^ 2 = H θ ^ 2 + Hp θ ^ 2 := fun θ ↦ by
    rw [e2_norm_sq, hH_eq θ]; dsimp only [Hp]; rw [uPol, uPol', inner_vec2, inner_vec2]
    linear_combination -(q θ 0 ^ 2 + q θ 1 ^ 2) * Real.cos_sq_add_sin_sq θ
  have hq1_sq : ‖q θ₁‖ ^ 2 = H θ₁ ^ 2 := by rw [hnorm_orth θ₁]; dsimp only [Hp]; rw [hHp₁]; ring
  have hμH₁ : 0 < μ * H θ₁ - 1 := by
    rw [← hH_eq θ₁, hq1_sq] at hW₁
    set sq₁ := Real.sqrt (1 - H θ₁ ^ 2)
    have hsq₁ : 0 < sq₁ := Real.sqrt_pos.mpr (hsq_pos θ₁)
    have h2 : μ * sq₁ < μ - H θ₁ := by
      have := (lt_div_iff₀ hsq₁).mp (by rwa [← sub_div] at hW₁); linarith
    have h3 : (μ * sq₁) ^ 2 < (μ - H θ₁) ^ 2 := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (hsq_pos θ₁).le] at h3
    have hH1_pos := hH_pos θ₁; have hH1_lt1 : H θ₁ < 1 := by nlinarith [hsq_pos θ₁]
    have h4 : 2 * μ < (μ ^ 2 + 1) * H θ₁ := by nlinarith
    have hμ_gt1 : 1 < μ := by nlinarith
    nlinarith [sq_nonneg (μ - 1)]
  let ψ : ℝ → ℝ := fun θ ↦ (μ / Real.sqrt (1 - ‖q θ‖ ^ 2)) * H θ - 1 / Real.sqrt (1 - H θ ^ 2)
  have hψ₁ : 0 < ψ θ₁ := by
    dsimp only [ψ]; rw [hq1_sq, ← mul_div_right_comm, ← sub_div]
    exact div_pos hμH₁ (Real.sqrt_pos.mpr (hsq_pos θ₁))
  have hH_cont : Continuous H := by
    rw [show H = fun θ ↦ ⟪q θ, uPol θ⟫ from funext hH_eq]; exact hq_cont.inner continuous_uPol
  have hψ_cont : Continuous ψ :=
    ((continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
      fun θ ↦ (Real.sqrt_pos.mpr (hqn_pos θ)).ne').mul hH_cont).sub
      (continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
        fun θ ↦ (Real.sqrt_pos.mpr (hsq_pos θ)).ne')
  have hHp_cont : Continuous Hp := hq_cont.inner continuous_uPol'
  have hz₁_pos : 0 < Real.sqrt (1 - ‖q θ₁‖ ^ 2) := Real.sqrt_pos.mpr (hqn_pos θ₁)
  have hev_nhd : ∀ᶠ θ in 𝓝 θ₁,
      ψ θ₁ / 2 < ψ θ ∧ H θ₁ / 2 < H θ ∧
        Real.sqrt (1 - ‖q θ₁‖ ^ 2) / 2 < Real.sqrt (1 - ‖q θ‖ ^ 2) :=
    ((hψ_cont.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hψ₁))).and
      (hH_cont.continuousAt.eventually (Ioi_mem_nhds (half_lt_self (hH_pos θ₁))))).and
      ((Real.continuous_sqrt.comp
        (by fun_prop : Continuous fun t ↦ 1 - ‖q t‖ ^ 2)).continuousAt.eventually
        (Ioi_mem_nhds (half_lt_self hz₁_pos)))
    |>.mono fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩
  obtain ⟨η₀, hη₀, hη₀_sub⟩ := Metric.eventually_nhds_iff.mp hev_nhd
  let η : ℝ := min (η₀ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₀) (by norm_num)
  have hη_le : η ≤ 1 / 2 := min_le_right _ _
  have hη_lt : η < η₀ := (min_le_left _ _).trans_lt (half_lt_self hη₀)
  refine ⟨η, ⟨hη_pos, hη_le⟩, ?_⟩
  let a := θ₁ - η; let b := θ₁ + η
  let σ : ℝ := min (H θ₁ / 2) (ψ θ₁ / (4 * (2 * μ / Real.sqrt (1 - ‖q θ₁‖ ^ 2))))
  have hσ_pos : 0 < σ := lt_min (half_pos (hH_pos θ₁)) (by positivity)
  suffices hanti : AntitoneOn (fun θ ↦ Hp θ + σ * θ) (Icc a b) by
    intro x hx y hy hxy; nlinarith [hanti hx hy hxy.le, mul_pos hσ_pos (sub_pos.mpr hxy)]
  obtain ⟨hfiber, hS_cnt⟩ := polar_fiber_and_countable hq_mem hq_eq hq_unique (a := a) (b := b)
    (by dsimp only [a, b]; linarith)
  refine Convex.antitoneOn_of_right_slope_nonpos_of_countable
    (hHp_cont.add (continuous_const.mul continuous_id)).continuousOn hS_cnt
    fun θ₀ ⟨hθ₀_ioo, hθ₀S⟩ ε hε δ hδ ↦ ?_
  have hθ₀_props := hη₀_sub (y := θ₀) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hθ₀_ioo.1, hθ₀_ioo.2])
  by_cases hex_right : ∃ u ∈ Ioo θ₀ (θ₀ + 1), q u = q θ₀
  · obtain ⟨u, ⟨hu1, hu2⟩, hqu⟩ := hex_right
    have hderiv_flat : HasDerivAt (fun t ↦ ⟪q θ₀, uPol' t⟫ + σ * t) (-H θ₀ + σ) θ₀ := by
      have h1 : HasDerivAt (fun t ↦ ⟪q θ₀, uPol' t⟫) (-H θ₀) θ₀ := by
        rw [show (fun t ↦ ⟪q θ₀, uPol' t⟫) = fun t ↦ -q θ₀ 0 * Real.sin t + q θ₀ 1 * Real.cos t by
          ext t; rw [uPol', inner_vec2]; ring, hH_eq, uPol, inner_vec2]
        exact (((Real.hasDerivAt_sin θ₀).const_mul (-q θ₀ 0)).add
          ((Real.hasDerivAt_cos θ₀).const_mul (q θ₀ 1))).congr_deriv (by ring)
      exact (h1.add ((hasDerivAt_id θ₀).const_mul σ)).congr_deriv (by ring)
    have hneg_slope : -H θ₀ + σ ≤ 0 := by
      linarith [hθ₀_props.2.1,
        min_le_left (H θ₁ / 2) (ψ θ₁ / (4 * (2 * μ / Real.sqrt (1 - ‖q θ₁‖ ^ 2))))]
    obtain ⟨h', hslope_lt, hh'_ioo⟩ := ((hderiv_flat.tendsto_slope_zero_right.eventually
      (Iio_mem_nhds (by linarith : -H θ₀ + σ < ε))).and
      (Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hu1) hδ))).exists
    have hq_eq' : q (θ₀ + h') = q θ₀ :=
      hfiber (by linarith [hh'_ioo.1]) (by linarith [hh'_ioo.2, min_le_left (u - θ₀) δ])
        (by linarith) hqu.symm
    refine ⟨h', ⟨hh'_ioo.1, hh'_ioo.2.trans_le (min_le_right _ _)⟩, ?_⟩
    rw [smul_eq_mul] at hslope_lt
    have h1 := mul_lt_mul_of_pos_left hslope_lt hh'_ioo.1
    rw [← mul_assoc, mul_inv_cancel₀ hh'_ioo.1.ne', one_mul] at h1
    dsimp only [Hp]; rw [hq_eq']; linarith
  · push Not at hex_right
    have huniq_q : ∀ t ∈ Ioo (θ₀ - 1) (θ₀ + 1), q t = q θ₀ → t = θ₀ := fun t ht hqt ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hθ₀S ⟨hθ₀_ioo, ⟨t, ⟨ht.1, hlt⟩, hqt⟩, fun u hu ↦ hex_right u hu⟩
      · exact hex_right t ⟨hgt, ht.2⟩ hqt
    obtain ⟨w, η₁, hη₁, hw1, hw20, hw21, hG_deriv, hGθ₀, hη₁_sub⟩ :=
      polar_univalent_local_G hμ hK_cpt hK_conv hK_loc hKB h0_int hq_cont hq_mem hq_eq hq_unique
        huniq_q
    set z₀ := Real.sqrt (1 - ‖q θ₀‖ ^ 2); set sq₀ := Real.sqrt (1 - H θ₀ ^ 2)
    have hz₀_pos : 0 < z₀ := Real.sqrt_pos.mpr (hqn_pos θ₀)
    have hsq₀_pos : 0 < sq₀ := Real.sqrt_pos.mpr (hsq_pos θ₀)
    have hw1_plus : w.1 + H θ₀ / sq₀ = μ / z₀ := by rw [hw1]; ring
    let R_rem : ℝ → ℝ := fun t ↦
      (H t / Real.sqrt (1 - H t ^ 2) - H θ₀ / sq₀) * Hp t -
        ((-w.2 0 * Real.sin t + w.2 1 * Real.cos t) -
          (-w.2 0 * Real.sin θ₀ + w.2 1 * Real.cos θ₀))
    have hR_deriv : HasDerivAt R_rem
        ((Hp θ₀ ^ 2 / sq₀ ^ 3) + (w.2 0 * Real.cos θ₀ + w.2 1 * Real.sin θ₀)) θ₀ := by
      have htrig_d : HasDerivAt (fun t ↦ -w.2 0 * Real.sin t + w.2 1 * Real.cos t)
          (-(w.2 0 * Real.cos θ₀ + w.2 1 * Real.sin θ₀)) θ₀ :=
        (((Real.hasDerivAt_sin θ₀).const_mul (-w.2 0)).add
          ((Real.hasDerivAt_cos θ₀).const_mul (w.2 1))).congr_deriv (by ring)
      have hf_d : HasDerivAt (fun t ↦ H t / Real.sqrt (1 - H t ^ 2)) (Hp θ₀ / sq₀ ^ 3) θ₀ := by
        have hquad : HasDerivAt (fun t : ℝ ↦ 1 - H t ^ 2) (-2 * H θ₀ * Hp θ₀) θ₀ :=
          ((hasDerivAt_const θ₀ (1 : ℝ)).sub ((hH_deriv θ₀).pow 2)).congr_deriv (by ring)
        have hsqd : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - H t ^ 2)) (-H θ₀ * Hp θ₀ / sq₀) θ₀ :=
          ((Real.hasDerivAt_sqrt (hsq_pos θ₀).ne').comp θ₀ hquad).congr_deriv (by
            change 1 / (2 * sq₀) * (-2 * H θ₀ * Hp θ₀) = -H θ₀ * Hp θ₀ / sq₀
            field_simp [hsq₀_pos.ne'])
        refine ((hH_deriv θ₀).div hsqd hsq₀_pos.ne').congr_deriv ?_
        have hsq2 : sq₀ ^ 2 = 1 - H θ₀ ^ 2 := Real.sq_sqrt (hsq_pos θ₀).le
        change (Hp θ₀ * sq₀ - H θ₀ * (-H θ₀ * Hp θ₀ / sq₀)) / sq₀ ^ 2 = Hp θ₀ / sq₀ ^ 3
        field_simp [hsq₀_pos.ne']; linear_combination Hp θ₀ * hsq2
      have hmul_o : HasDerivAt (fun t ↦ (H t / Real.sqrt (1 - H t ^ 2) - H θ₀ / sq₀) * Hp t)
          (Hp θ₀ ^ 2 / sq₀ ^ 3) θ₀ := by
        have hf0 := hf_d.sub_const (H θ₀ / sq₀)
        rw [hasDerivAt_iff_tendsto_slope] at hf0 ⊢
        have htend := hf0.mul (hHp_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        rw [show Hp θ₀ / sq₀ ^ 3 * Hp θ₀ = Hp θ₀ ^ 2 / sq₀ ^ 3 by ring] at htend
        exact htend.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field]; ring)
      exact (hmul_o.sub (htrig_d.sub_const _)).congr_deriv (by ring)
    have hw2_u0 : w.2 0 * Real.cos θ₀ + w.2 1 * Real.sin θ₀ = ψ θ₀ := by
      change w.2 0 * Real.cos θ₀ + w.2 1 * Real.sin θ₀ = μ / z₀ * H θ₀ - 1 / sq₀
      rw [hw20, hw21, hH_eq θ₀, uPol, inner_vec2]
      field_simp [hz₀_pos.ne', hsq₀_pos.ne']
      linear_combination -z₀ * Real.cos_sq_add_sin_sq θ₀
    have hgt : ψ θ₁ / 4 < (Hp θ₀ ^ 2 / sq₀ ^ 3) + ψ θ₀ := by
      have : 0 ≤ Hp θ₀ ^ 2 / sq₀ ^ 3 := by positivity
      linarith only [hθ₀_props.1, this, hψ₁]
    have ht_sl := hR_deriv.tendsto_slope_zero_right; rw [hw2_u0] at ht_sl
    obtain ⟨η₂, hη₂, hη₂_sub⟩ := Metric.eventually_nhds_iff.mp <|
      eventually_nhdsWithin_iff.mp (ht_sl.eventually (Ioi_mem_nhds hgt))
    let r : ℝ := min (min (η₁ / 2) (η₂ / 2)) (δ / 2)
    have hr_pos : 0 < r := lt_min (lt_min (half_pos hη₁) (half_pos hη₂)) (half_pos hδ)
    have hr_ltη₁ : r < η₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη₁)
    have hr_ltη₂ : r < η₂ :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη₂)
    have hr_ltδ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    let G : ℝ → ℝ := fun θ ↦
      w.1 * H θ - Real.sqrt (1 - H θ ^ 2) - (w.2 0 * Real.cos θ + w.2 1 * Real.sin θ)
    let dG : ℝ → ℝ := fun θ ↦
      (w.1 + H θ / Real.sqrt (1 - H θ ^ 2)) * Hp θ - (-w.2 0 * Real.sin θ + w.2 1 * Real.cos θ)
    have hGr_le : G (θ₀ + r) ≤ 0 :=
      (hη₁_sub (θ₀ + r) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]; exact hr_ltη₁)).1
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G dG (show θ₀ < θ₀ + r by linarith)
      (fun t _ ↦ (hG_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hG_deriv t)
    have hdG_c : dG c ≤ 0 := by
      change G θ₀ = 0 at hGθ₀
      rw [hc_eq, hGθ₀, sub_zero, add_sub_cancel_left]
      exact div_nonpos_of_nonpos_of_nonneg hGr_le hr_pos.le
    have hdG_θ₀ : dG θ₀ = 0 := by
      dsimp only [dG]; rw [hw1_plus, hw20, hw21]
      have hHpθ₀ : Hp θ₀ = -q θ₀ 0 * Real.sin θ₀ + q θ₀ 1 * Real.cos θ₀ := by
        dsimp only [Hp]; rw [uPol', inner_vec2]; ring
      rw [hHpθ₀]; ring
    have hRc_gt : (ψ θ₁ / 4) * (c - θ₀) < R_rem c := by
      have hpos : 0 < c - θ₀ := sub_pos.mpr hc_mem.1
      have hsl := hη₂_sub (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith only [hc_mem.2, hr_ltη₂]) hpos
      have hR0 : R_rem θ₀ = 0 := by
        change (H θ₀ / sq₀ - H θ₀ / sq₀) * Hp θ₀ - _ = 0; ring
      rw [smul_eq_mul, add_sub_cancel, hR0, sub_zero] at hsl
      have h2 := mul_lt_mul_of_pos_left hsl hpos
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at h2
      exact h2
    have hdG_decomp : dG c - dG θ₀ = (μ / z₀) * (Hp c - Hp θ₀) + R_rem c := by
      dsimp only [dG, R_rem]; rw [← hw1_plus]; ring
    have hμ_z₀_le : μ / z₀ < 2 * μ / Real.sqrt (1 - ‖q θ₁‖ ^ 2) := by
      rw [div_lt_div_iff₀ hz₀_pos hz₁_pos]; nlinarith only [hθ₀_props.2.2, hμ]
    have hσ_mul : σ * (μ / z₀) ≤ ψ θ₁ / 4 := by
      have h2 := (le_div_iff₀ (show (0 : ℝ) < 4 * (2 * μ / Real.sqrt (1 - ‖q θ₁‖ ^ 2)) by
        positivity)).mp (min_le_right _ _ : σ ≤ _)
      nlinarith only [h2, hμ_z₀_le, hσ_pos]
    refine ⟨c - θ₀, ⟨sub_pos.mpr hc_mem.1, by linarith only [hc_mem.2, hr_ltδ]⟩, ?_⟩
    rw [add_sub_cancel]
    have hpos_c : 0 < c - θ₀ := sub_pos.mpr hc_mem.1
    have hneg_tot : (μ / z₀) * ((Hp c + σ * c) - (Hp θ₀ + σ * θ₀)) ≤ 0 := by
      have heq : (μ / z₀) * ((Hp c + σ * c) - (Hp θ₀ + σ * θ₀)) =
          (μ / z₀) * (Hp c - Hp θ₀) + (σ * (μ / z₀)) * (c - θ₀) := by ring
      rw [heq]; nlinarith only [hdG_decomp, hdG_c, hdG_θ₀, hRc_gt, hσ_mul, hpos_c]
    have hle0 := nonpos_of_mul_nonpos_right hneg_tot (div_pos hμ hz₀_pos)
    nlinarith only [hle0, hε, hpos_c]

/-- **Two-dimensional unit-curvature hyperbolic Blaschke rolling containment**: for `0 < μ`, if
`K ⊆ HyperbolicSpace 2 (-1)` is a compact hyperbolically convex set with nonempty interior that is
locally `μ`-convex, then every locally supporting hyperbolic `μ`-ball at `p ∈ frontier K` contains
all of `K`. -/
theorem subset_hyperbolicLambdaBall_finTwo {μ : ℝ} (hμ : 0 < μ)
    {K : Set (HyperbolicSpace 2 (-1))} (hK_cpt : IsCompact K) (hK_conv : IsHyperbolicConvex K)
    (hK_int : (interior K).Nonempty) (hK_loc : IsLocallyLambdaConvexHyperbolic (-1) μ K)
    {p : HyperbolicSpace 2 (-1)} (hp_fr : p ∈ frontier K)
    {w : ℝ × EuclideanSpace ℝ (Fin 2)} (hw : IsHyperbolicLambdaParam (-1) μ w)
    (hpw : -TauCeti.lorentzForm (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)) w = μ)
    {U : Set (HyperbolicSpace 2 (-1))} (hU : U ∈ 𝓝 p)
    (hUfr : U ∩ frontier K ⊆ hyperbolicLambdaBall (-1) μ w) :
    K ⊆ hyperbolicLambdaBall (-1) μ w := by
  rw [← closure_interior_eq_hyperbolic hK_cpt.isClosed hK_conv hK_int]
  refine closure_minimal (fun q₀ hq₀_int ↦ ?_) (isClosed_hyperbolicLambdaBall (-1) μ w)
  obtain ⟨L, hqL, hFL, hLq₀⟩ := HyperbolicSpace.exists_isometry_to_origin q₀
  let Φ := HyperbolicSpace.ofLorentz (c := -1) L hqL hFL
  let K' : Set (HyperbolicSpace 2 (-1)) := Φ '' K
  let p' : HyperbolicSpace 2 (-1) := Φ p
  let w' : ℝ × E2 := L w
  have hw' : IsHyperbolicLambdaParam (-1) μ w' :=
    HyperbolicSpace.isHyperbolicLambdaParam_ofLorentz (by norm_num) L hqL hFL hw
  have hK'_cpt : IsCompact K' := hK_cpt.image Φ.continuous
  have hK'_conv : IsHyperbolicConvex K' :=
    HyperbolicSpace.isHyperbolicConvex_ofLorentz_image L hqL hFL hK_conv
  have hK'_loc : IsLocallyLambdaConvexHyperbolic (-1) μ K' :=
    isLocallyLambdaConvexHyperbolic_ofLorentz_image L hqL hFL hK_loc
  have horig_int : HyperbolicSpace.origin ∈ interior K' := by
    rw [show K' = Φ.toHomeomorph '' K from rfl, ← Φ.toHomeomorph.image_interior]
    exact ⟨q₀, hq₀_int, hLq₀⟩
  have hp'_fr : p' ∈ frontier K' := by
    rw [show K' = Φ.toHomeomorph '' K from rfl, ← Φ.toHomeomorph.image_frontier]
    exact ⟨p, hp_fr, rfl⟩
  have hp'w' : -TauCeti.lorentzForm (p'.toHyperboloid : ℝ × E2) w' = μ := by
    rw [HyperbolicSpace.coe_toHyperboloid_ofLorentz, lorentzForm_ofLorentz L hqL]; exact hpw
  have hU'_loc : ∃ U' ∈ 𝓝 p', U' ∩ K' ⊆ hyperbolicLambdaBall (-1) μ w' := by
    obtain ⟨Ub, hUb, hUbK⟩ := (isLocallyLambdaConvexHyperbolic_iff_local_body (by norm_num)
      (by norm_num) hμ hK_cpt.isClosed hK_conv hp_fr hw (by simpa using hpw)).mp ⟨U, hU, hUfr⟩
    refine ⟨Φ '' Ub, Φ.toHomeomorph.isOpenMap.image_mem_nhds hUb, ?_⟩
    rintro y ⟨⟨u, huU, rfl⟩, ⟨v, hvK, huv⟩⟩
    have hvu : v = u := Φ.injective huv
    rw [← HyperbolicSpace.ofLorentz_image_hyperbolicLambdaBall L hqL hFL w]
    exact ⟨u, hUbK ⟨huU, hvu ▸ hvK⟩, rfl⟩
  suffices hw'1_le : w'.1 ≤ μ by
    have hmem' : Φ q₀ ∈ hyperbolicLambdaBall (-1) μ w' := by
      rw [hLq₀, mem_hyperbolicLambdaBall, neg_neg, Real.sqrt_one, div_one,
        HyperbolicSpace.coe_toHyperboloid_origin, TauCeti.lorentzForm_apply]
      simpa using hw'1_le
    rw [← HyperbolicSpace.ofLorentz_image_hyperbolicLambdaBall L hqL hFL w] at hmem'
    rcases hmem' with ⟨y, hyB, hy_eq⟩
    rwa [← Φ.injective hy_eq]
  let κ := hyperbolicKleinHomeomorph 2
  set K_E : Set E2 := Subtype.val '' (κ '' K')
  have hKE_cpt : IsCompact K_E := (hK'_cpt.image κ.continuous).image continuous_subtype_val
  have hKE_conv : Convex ℝ K_E := by
    have heq : K_E = (fun x : HyperbolicSpace 2 (-1) ↦
        (hyperboloidToKlein x.val).toBall.1) '' K' := by
      ext z; simp [K_E, κ, coe_hyperbolicKleinHomeomorph]
    exact heq ▸ isHyperbolicConvex_iff_convex_klein.mp hK'_conv
  have hKE_ball : K_E ⊆ Metric.ball 0 1 := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have h0_int : (0 : E2) ∈ interior K_E := by
    have h0_eq : (κ HyperbolicSpace.origin : E2) = 0 := by
      rw [coe_hyperbolicKleinHomeomorph, val_hyperboloidToKlein,
        ← HyperbolicSpace.toHyperboloid_def,
        HyperbolicSpace.coe_toHyperboloid_origin, inv_one, one_smul]
    rw [← h0_eq]
    exact interior_maximal (image_mono (image_mono interior_subset))
      (Metric.isOpen_ball.isOpenMap_subtype_val _ (κ.isOpenMap _ isOpen_interior))
      (mem_image_of_mem Subtype.val (mem_image_of_mem κ horig_int))
  let KB : ConvexBody E2 := ⟨K_E, hKE_conv, hKE_cpt, ⟨0, interior_subset h0_int⟩⟩
  let x : E2 → E2 := fun u ↦ Classical.choose (KB.exists_mem_inner_eq_innerSupportFun u)
  have hx_mem : ∀ u, x u ∈ K_E := fun u ↦
    (Classical.choose_spec (KB.exists_mem_inner_eq_innerSupportFun u)).1
  have hx_eq : ∀ u, ⟪x u, u⟫ = KB.innerSupportFun u := fun u ↦
    (Classical.choose_spec (KB.exists_mem_inner_eq_innerSupportFun u)).2
  have hx_unique : ∀ {u y : E2}, u ≠ 0 → y ∈ K_E → (∀ z ∈ K_E, ⟪z, u⟫ ≤ ⟪y, u⟫) → y = x u :=
    fun {u _} hu hy hmax ↦
      strict_support_unique_klein (by norm_num) hμ hK'_cpt hK'_conv hK'_loc hu hy (hx_mem u) hmax
        (fun z hz ↦ (KB.inner_le_innerSupportFun u hz).trans_eq (hx_eq u).symm)
  let q : ℝ → E2 := fun θ ↦ x (uPol θ)
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun θ ↦
    ContinuousAt.comp (g := x) (f := uPol)
      (supportPoint_continuousAt_euc hKE_cpt rfl hx_mem hx_eq hx_unique (uPol_ne_zero θ))
      continuous_uPol.continuousAt
  have hq_mem : ∀ θ, q θ ∈ K_E := fun θ ↦ hx_mem (uPol θ)
  have hq_eq : ∀ θ, ⟪q θ, uPol θ⟫ = KB.innerSupportFun (uPol θ) := fun θ ↦ hx_eq (uPol θ)
  have hq_unique : ∀ {θ : ℝ} {y : E2}, y ∈ K_E → (∀ z ∈ K_E, ⟪z, uPol θ⟫ ≤ ⟪y, uPol θ⟫) →
      y = q θ := fun {θ _} hy hmax ↦ hx_unique (uPol_ne_zero θ) hy hmax
  have huPol_per_int : ∀ (k : ℤ) (θ : ℝ), uPol (θ + k * (2 * Real.pi)) = uPol θ := fun k θ ↦ by
    ext i; fin_cases i
    · exact Real.cos_add_int_mul_two_pi θ k
    · exact Real.sin_add_int_mul_two_pi θ k
  let H : ℝ → ℝ := fun θ ↦ KB.innerSupportFun (uPol θ)
  let Hp : ℝ → ℝ := fun θ ↦ ⟪q θ, uPol' θ⟫
  let W₀ : ℝ → ℝ := fun θ ↦ μ / Real.sqrt (1 - ‖q θ‖ ^ 2) -
    ⟪q θ, uPol θ⟫ / Real.sqrt (1 - ⟪q θ, uPol θ⟫ ^ 2)
  have hH_eq : ∀ θ, H θ = ⟪q θ, uPol θ⟫ := fun θ ↦ (hq_eq θ).symm
  have hH_deriv : ∀ θ, HasDerivAt H (Hp θ) θ := hasDerivAt_supportFun_polar hq_mem hq_eq hq_cont
  have hqn_pos : ∀ θ, 0 < 1 - ‖q θ‖ ^ 2 := fun θ ↦
    one_sub_norm_sq_pos_of_mem_ball (hKE_ball (hq_mem θ))
  have hsq_pos : ∀ θ, 0 < 1 - ⟪q θ, uPol θ⟫ ^ 2 := fun θ ↦
    one_sub_inner_uPol_sq_pos (hqn_pos θ) θ
  have hH_cont : Continuous H := by
    rw [show H = fun θ ↦ ⟪q θ, uPol θ⟫ from funext hH_eq]; exact hq_cont.inner continuous_uPol
  have hW₀_cont : Continuous W₀ :=
    (continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
      fun θ ↦ (Real.sqrt_pos.mpr (hqn_pos θ)).ne').sub
      ((hq_cont.inner continuous_uPol).div
        (Real.continuous_sqrt.comp (continuous_const.sub ((hq_cont.inner continuous_uPol).pow 2)))
        fun θ ↦ (Real.sqrt_pos.mpr (hsq_pos θ)).ne')
  have hW₀_per_int : ∀ (k : ℤ) (θ : ℝ), W₀ (θ + k * (2 * Real.pi)) = W₀ θ := fun k θ ↦ by
    simp only [W₀, q, huPol_per_int k θ]
  have hW₀_per : ∀ θ, W₀ (θ + 2 * Real.pi) = W₀ θ := fun θ ↦ by
    simpa using hW₀_per_int 1 θ
  have hw'_eq_W₀ : ∃ θs : ℝ, w'.1 = W₀ θs := by
    obtain ⟨U', hU', hU'K⟩ := hU'_loc
    let qm := κ p'
    have hqm_K : (qm : E2) ∈ K_E :=
      ⟨qm, ⟨p', frontier_subset_iff_isClosed.mpr hK'_cpt.isClosed hp'_fr, rfl⟩, rfl⟩
    have hp'w'_k : -TauCeti.lorentzForm ((κ.symm qm).toHyperboloid : ℝ × E2) w' = μ := by
      dsimp only [qm]; rw [κ.symm_apply_apply]
      simpa only [neg_neg, Real.sqrt_one, div_one] using hp'w'
    obtain ⟨hqn_m, hv_id, hqw_eq, _⟩ := klein_normal_and_strict_local hμ hw' hp'w'_k
    set zm := Real.sqrt (1 - ‖(qm : E2)‖ ^ 2)
    have hzm_pos : 0 < zm := Real.sqrt_pos.mpr hqn_m
    set vm : E2 := -w'.2 + (μ / zm) • (qm : E2)
    have hvm_ne : vm ≠ 0 := fun h0 ↦ by
      rw [h0, inner_zero_right, inner_zero_right] at hv_id; norm_num at hv_id
    obtain ⟨ρ', hρ', hball'⟩ := Metric.mem_nhds_iff.mp
      (κ.symm.continuous.continuousAt.preimage_mem_nhds
        (by rwa [κ.symm_apply_apply] : U' ∈ 𝓝 (κ.symm qm)))
    have hvm_out : ∀ y ∈ K_E, ⟪y - (qm : E2), vm⟫ ≤ 0 := fun y hy ↦
      inner_le_zero_of_klein_local hμ hKE_conv hKE_ball hqm_K hw' hp'w'_k
        (Metric.ball_mem_nhds (qm : E2) hρ')
        (fun y' hy' ↦ by
          rcases hy'.2 with ⟨q', ⟨x', hx'K, rfl⟩, hq'eq⟩
          have hy'_eq : y' = κ x' := Subtype.ext hq'eq.symm
          rw [hy'_eq, κ.symm_apply_apply]
          refine hU'K ⟨?_, hx'K⟩
          have h1 : κ.symm (κ x') ∈ U' := hball' (hy'_eq ▸ hy'.1)
          rwa [κ.symm_apply_apply] at h1) hy
    obtain ⟨θs, hvm_eq⟩ := exists_angle_unit vm hvm_ne
    have hq_star : q θs = (qm : E2) := (hq_unique hqm_K fun y hy ↦ by
      have h := hvm_out y hy
      rw [hvm_eq, real_inner_smul_right, inner_sub_left] at h
      nlinarith [norm_pos_iff.mpr hvm_ne]).symm
    refine ⟨θs, ?_⟩
    set sq_s := Real.sqrt (1 - ⟪q θs, uPol θs⟫ ^ 2)
    have hsq_s_pos : 0 < sq_s := Real.sqrt_pos.mpr (hsq_pos θs)
    have hvm_norm : ‖vm‖ = 1 / sq_s := by
      have hid := hv_id
      rw [← hq_star, hvm_eq, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, uPol_norm, one_pow, mul_one] at hid
      have hsq : ‖vm‖ ^ 2 * (1 - ⟪q θs, uPol θs⟫ ^ 2) = 1 := by linear_combination hid
      have h2 : (‖vm‖ * sq_s) ^ 2 = 1 := by rw [mul_pow, Real.sq_sqrt (hsq_pos θs).le]; exact hsq
      exact eq_one_div_of_mul_eq_one_left
        (by nlinarith [mul_pos (norm_pos_iff.mpr hvm_ne) hsq_s_pos])
    have hw2_eq : w'.2 = (μ / zm) • q θs - (1 / sq_s) • uPol θs := by
      have hv_def : vm = -w'.2 + (μ / zm) • (qm : E2) := rfl
      rw [← hq_star, hvm_eq, hvm_norm] at hv_def
      exact eq_sub_of_add_eq (by rw [hv_def]; abel)
    have hqw' := hqw_eq; rw [← hq_star, hw2_eq, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq] at hqw'
    have hzm_sq : zm ^ 2 = 1 - ‖q θs‖ ^ 2 := by
      rw [show zm = Real.sqrt (1 - ‖q θs‖ ^ 2) by simp [zm, hq_star], Real.sq_sqrt (hqn_pos θs).le]
    have hW₀_eq : W₀ θs = μ / zm - ⟪q θs, uPol θs⟫ / sq_s := by
      dsimp only [W₀, sq_s]; rw [show Real.sqrt (1 - ‖q θs‖ ^ 2) = zm by simp [zm, hq_star]]
    rw [hW₀_eq]; field_simp [hzm_pos.ne', hsq_s_pos.ne'] at hqw' ⊢
    linear_combination hqw' + μ * sq_s * hzm_sq
  obtain ⟨θs, hθs⟩ := hw'_eq_W₀
  obtain ⟨θ_max, _, hθ_max_ge⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)) hW₀_cont.continuousOn
  set W_max := W₀ θ_max
  have hW₀_le_max : ∀ θ : ℝ, W₀ θ ≤ W_max := fun θ ↦ by
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ' : ℝ := θ - k * (2 * Real.pi)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hθ'_mem : θ' ∈ Icc 0 (2 * Real.pi) :=
      ⟨by have := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
          dsimp only [θ', k]; linarith,
       by have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
          dsimp only [θ', k]; linarith⟩
    have heq : W₀ θ' = W₀ θ := by simpa [θ', sub_eq_add_neg] using hW₀_per_int (-k) θ
    rw [← heq]; exact hθ_max_ge hθ'_mem
  suffices hWmax_le : W_max ≤ μ by linarith [hW₀_le_max θs]
  by_contra hgt; push Not at hgt
  have hopen_zero : ∀ θ₁ : ℝ, W₀ θ₁ = W_max → Hp θ₁ = 0 →
      ∃ η ∈ Ioc (0 : ℝ) (1 / 2), (∀ t ∈ Icc (θ₁ - η) (θ₁ + η), W₀ t = W_max) ∧
        StrictAntiOn Hp (Icc (θ₁ - η) (θ₁ + η)) := fun θ₁ hW₁ hHp₁ ↦ by
    obtain ⟨η, hη, hanti⟩ := hp_strictAntiOn_of_w0_gt_mu hμ hK'_cpt hK'_conv hK'_loc rfl h0_int
      hq_cont hq_mem hq_eq hq_unique hHp₁ (by change μ < W₀ θ₁; linarith)
    have hleft_nn : ∀ t ∈ Icc (θ₁ - η) θ₁, 0 ≤ Hp t := fun t ht ↦ by
      rcases ht.2.eq_or_lt with rfl | hlt
      · exact hHp₁.ge
      · have := hanti ⟨ht.1, by linarith [hη.1]⟩ ⟨by linarith [hη.1], by linarith [hη.1]⟩ hlt
        dsimp only [Hp] at hHp₁ ⊢; linarith
    have hright_np : ∀ t ∈ Icc θ₁ (θ₁ + η), Hp t ≤ 0 := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | hlt
      · exact hHp₁.le
      · have := hanti ⟨by linarith [hη.1], by linarith [hη.1]⟩ ⟨by linarith [hη.1], ht.2⟩ hlt
        dsimp only [Hp] at hHp₁ ⊢; linarith
    have hW_left := w0_antitoneOn_polar hμ hK'_cpt hK'_conv hK'_loc rfl h0_int
      hq_cont hq_mem hq_eq hq_unique (by linarith [hη.2]) hleft_nn
    have hW_right := w0_monotoneOn_polar hμ hK'_cpt hK'_conv hK'_loc rfl h0_int
      hq_cont hq_mem hq_eq hq_unique (by linarith [hη.2]) hright_np
    refine ⟨η, hη, fun t ht ↦ le_antisymm (hW₀_le_max t) ?_, hanti⟩
    rcases le_total t θ₁ with hle | hge
    · exact hW₁ ▸ hW_left ⟨ht.1, hle⟩ ⟨by linarith [hη.1], le_rfl⟩ hle
    · exact hW₁ ▸ hW_right ⟨le_rfl, by linarith [hη.1]⟩ ⟨hge, ht.2⟩ hge
  have hno_local_min_H : ∀ θ₁ : ℝ, W₀ θ₁ = W_max → Hp θ₁ = 0 →
      ¬ (∃ δ > 0, ∀ t ∈ Icc θ₁ (θ₁ + δ), H θ₁ ≤ H t) := by
    intro θ₁ hW₁ hHp₁ ⟨δ, hδ, hmin⟩
    obtain ⟨η, hη, _, hanti⟩ := hopen_zero θ₁ hW₁ hHp₁
    let ε := min δ η
    have hε : 0 < ε := lt_min hδ hη.1
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope H Hp (show θ₁ < θ₁ + ε by linarith)
      (fun t _ ↦ (hH_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hH_deriv t)
    have hH_ge : 0 ≤ Hp c := by
      rw [hc_eq, add_sub_cancel_left]
      exact div_nonneg (sub_nonneg.mpr (hmin (θ₁ + ε) ⟨by linarith, by linarith [min_le_left δ η]⟩))
        hε.le
    have hHp_lt : Hp c < 0 := hHp₁ ▸ hanti ⟨by linarith [hη.1], by linarith [hη.1]⟩
      ⟨by linarith [hc_mem.1, hη.1], by linarith [hc_mem.2, min_le_right δ η]⟩ hc_mem.1
    linarith
  have hHp_cont : Continuous Hp := hq_cont.inner continuous_uPol'
  by_cases hall : ∀ θ : ℝ, W₀ θ = W_max
  · obtain ⟨θ₁, hθ₁_mem, hθ₁_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)) hH_cont.continuousOn
    have hH_min_all : ∀ t : ℝ, H θ₁ ≤ H t := fun t ↦ by
      let k : ℤ := ⌊t / (2 * Real.pi)⌋
      let t' : ℝ := t - k * (2 * Real.pi)
      have h2pi : 0 < 2 * Real.pi := by positivity
      have ht'_mem : t' ∈ Icc 0 (2 * Real.pi) :=
        ⟨by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * Real.pi)))],
         by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))]⟩
      have hHt' : H t' = H t := by
        have hu : uPol t' = uPol t := by simpa [t', sub_eq_add_neg] using huPol_per_int (-k) t
        simp only [H, hu]
      rw [← hHt']; exact hθ₁_min ht'_mem
    have hHp₁ : Hp θ₁ = 0 :=
      IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall hH_min_all) (hH_deriv θ₁)
    exact hno_local_min_H θ₁ (hall θ₁) hHp₁ ⟨1, zero_lt_one, fun t _ ↦ hH_min_all t⟩
  · push Not at hall
    obtain ⟨θ_bad, hθ_bad⟩ := hall
    have hbad_lt : W₀ θ_bad < W_max := lt_of_le_of_ne (hW₀_le_max θ_bad) hθ_bad
    let k_shift : ℤ := ⌊(θ_max - θ_bad) / (2 * Real.pi)⌋
    let θ_0 : ℝ := θ_max - k_shift * (2 * Real.pi)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hθ_0_ge : θ_bad ≤ θ_0 := by
      linarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((θ_max - θ_bad) / (2 * Real.pi)))]
    have hθ_0_lt : θ_0 < θ_bad + 2 * Real.pi := by
      linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ_max - θ_bad) / (2 * Real.pi)))]
    have hW_θ0 : W₀ θ_0 = W_max := by
      simpa [θ_0, sub_eq_add_neg] using hW₀_per_int (-k_shift) θ_max
    have hbad_R : W₀ (θ_bad + 2 * Real.pi) < W_max := by rwa [hW₀_per]
    let A_L : Set ℝ := {t ∈ Icc θ_bad θ_0 | W₀ t < W_max}
    let A_R : Set ℝ := {t ∈ Icc θ_0 (θ_bad + 2 * Real.pi) | W₀ t < W_max}
    have hAL_ne : A_L.Nonempty := ⟨θ_bad, ⟨le_rfl, hθ_0_ge⟩, hbad_lt⟩
    have hAR_ne : A_R.Nonempty := ⟨θ_bad + 2 * Real.pi, ⟨hθ_0_lt.le, le_rfl⟩, hbad_R⟩
    have hAL_bdd : BddAbove A_L := ⟨θ_0, fun _ h ↦ h.1.2⟩
    have hAR_bdd : BddBelow A_R := ⟨θ_0, fun _ h ↦ h.1.1⟩
    let a := sSup A_L; let b := sInf A_R
    have ha_le : a ≤ θ_0 := csSup_le hAL_ne fun _ ht ↦ ht.1.2
    have hb_ge : θ_0 ≤ b := le_csInf hAR_ne fun _ ht ↦ ht.1.1
    have hab : a ≤ b := le_trans ha_le hb_ge
    have hbad_le_a : θ_bad ≤ a := le_csSup hAL_bdd ⟨⟨le_rfl, hθ_0_ge⟩, hbad_lt⟩
    have hb_le_badR : b ≤ θ_bad + 2 * Real.pi := csInf_le hAR_bdd ⟨⟨hθ_0_lt.le, le_rfl⟩, hbad_R⟩
    have hW_Icc : ∀ t ∈ Icc a b, W₀ t = W_max := fun t ⟨ht1, ht2⟩ ↦ by
      by_contra hne
      have hlt : W₀ t < W_max := lt_of_le_of_ne (hW₀_le_max t) hne
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
        (isOpen_lt hW₀_cont continuous_const) t hlt
      rcases le_total t θ_0 with htle | htge
      · by_cases ht_eq : t = θ_0
        · rw [ht_eq, hW_θ0] at hlt; exact lt_irrefl _ hlt
        · let t' := min θ_0 (t + ε / 2)
          have ht'_mem : t' ∈ A_L := ⟨⟨by dsimp only [t']; exact le_min hθ_0_ge (by linarith),
            min_le_left _ _⟩,
            hball (by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by
                dsimp only [t']; exact le_min htle (by linarith)))]
              have h1 : t' ≤ t + ε / 2 := min_le_right _ _
              linarith [half_lt_self hε])⟩
          have ht'_gt : a < t' := by
            have : t < t' := lt_min (lt_of_le_of_ne htle ht_eq) (by linarith)
            linarith
          exact not_lt_of_ge (le_csSup hAL_bdd ht'_mem) ht'_gt
      · by_cases ht_eq : t = θ_0
        · rw [ht_eq, hW_θ0] at hlt; exact lt_irrefl _ hlt
        · let t' := max θ_0 (t - ε / 2)
          have ht'_mem : t' ∈ A_R := ⟨⟨le_max_left _ _,
            by dsimp only [t']; exact max_le hθ_0_lt.le (by linarith)⟩,
            hball (by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by
                dsimp only [t']; exact max_le htge (by linarith)))]
              have h1 : t - ε / 2 ≤ t' := le_max_right _ _
              linarith [half_lt_self hε])⟩
          have ht'_lt : t' < b := by
            have : t' < t := max_lt (lt_of_le_of_ne htge (Ne.symm ht_eq)) (by linarith)
            linarith
          exact not_lt_of_ge (csInf_le hAR_bdd ht'_mem) ht'_lt
    have hWa : W₀ a = W_max := hW_Icc a ⟨le_rfl, hab⟩
    have hWb : W₀ b = W_max := hW_Icc b ⟨hab, le_rfl⟩
    have hleft_lt : ∀ δ > 0, ∃ t ∈ Ioo (a - δ) a, W₀ t < W_max := fun δ hδ ↦ by
      obtain ⟨t, htA, ht_gt⟩ := exists_lt_of_lt_csSup hAL_ne (sub_lt_self a hδ)
      have ht_le : t ≤ a := le_csSup hAL_bdd htA
      have ht_ne : t ≠ a := fun heq ↦ by have h2 := htA.2; rw [heq, hWa] at h2; exact lt_irrefl _ h2
      exact ⟨t, ⟨ht_gt, lt_of_le_of_ne ht_le ht_ne⟩, htA.2⟩
    have hright_lt : ∀ δ > 0, ∃ t ∈ Ioo b (b + δ), W₀ t < W_max := fun δ hδ ↦ by
      obtain ⟨t, htA, ht_lt⟩ := exists_lt_of_csInf_lt hAR_ne (lt_add_of_pos_right b hδ)
      have ht_ge : b ≤ t := csInf_le hAR_bdd htA
      have ht_ne : t ≠ b := fun heq ↦ by have h2 := htA.2; rw [heq, hWb] at h2; exact lt_irrefl _ h2
      exact ⟨t, ⟨lt_of_le_of_ne ht_ge (Ne.symm ht_ne), ht_lt⟩, htA.2⟩
    have hHpa_np : Hp a ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp
        (hHp_cont.continuousAt.eventually (Ioi_mem_nhds hpos))
      let r := min (δ / 2) 1
      have hr : 0 < r := lt_min (half_pos hδ) zero_lt_one
      have hanti := w0_antitoneOn_polar hμ hK'_cpt hK'_conv hK'_loc rfl h0_int
        hq_cont hq_mem hq_eq hq_unique (a := a - r) (b := a) (by linarith [min_le_right (δ / 2) 1])
        fun t ⟨h1, h2⟩ ↦ (hδ_sub (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h2)]
          linarith [min_le_left (δ / 2) 1, half_lt_self hδ])).le
      obtain ⟨t, ⟨ht1, ht2⟩, ht_lt⟩ := hleft_lt r hr
      linarith [hanti ⟨ht1.le, ht2.le⟩ ⟨by linarith, le_rfl⟩ ht2.le]
    have hHpb_nn : 0 ≤ Hp b := by
      by_contra hneg; push Not at hneg
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp
        (hHp_cont.continuousAt.eventually (Iio_mem_nhds hneg))
      let r := min (δ / 2) 1
      have hr : 0 < r := lt_min (half_pos hδ) zero_lt_one
      have hmono := w0_monotoneOn_polar hμ hK'_cpt hK'_conv hK'_loc rfl h0_int
        hq_cont hq_mem hq_eq hq_unique (a := b) (b := b + r) (by linarith [min_le_right (δ / 2) 1])
        fun t ⟨h1, h2⟩ ↦ (hδ_sub (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
          linarith [min_le_left (δ / 2) 1, half_lt_self hδ])).le
      obtain ⟨t, ⟨ht1, ht2⟩, ht_lt⟩ := hright_lt r hr
      linarith [hmono ⟨le_rfl, by linarith⟩ ⟨ht1.le, ht2.le⟩ ht1.le]
    rcases hab.eq_or_lt with hab_eq | hab_lt
    · have hHpa0 : Hp a = 0 := le_antisymm hHpa_np (hab_eq ▸ hHpb_nn)
      obtain ⟨η, hη, hW_eq, _⟩ := hopen_zero a hWa hHpa0
      obtain ⟨t, ⟨ht1, ht2⟩, ht_lt⟩ := hleft_lt η hη.1
      linarith [hW_eq t ⟨ht1.le, by linarith⟩]
    · obtain ⟨θ₁, hθ₁_mem, hθ₁_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
        hH_cont.continuousOn
      rcases hθ₁_mem.1.eq_or_lt with h1 | h1
      · have hHpa_nn : 0 ≤ Hp a := by
          refine ge_of_tendsto (hH_deriv a).tendsto_slope_zero_right ?_
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab_lt)] with h hh
          rw [smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr hh.1.le)
            (sub_nonneg.mpr (h1 ▸ hθ₁_min ⟨by linarith [hh.1], by linarith [hh.2]⟩))
        have hHpa0 : Hp a = 0 := le_antisymm hHpa_np hHpa_nn
        obtain ⟨η, hη, hW_eq, _⟩ := hopen_zero a hWa hHpa0
        obtain ⟨t, ⟨ht1, ht2⟩, ht_lt⟩ := hleft_lt η hη.1
        linarith [hW_eq t ⟨ht1.le, by linarith⟩]
      · rcases hθ₁_mem.2.eq_or_lt with h2 | h2
        · have hHpb_np : Hp b ≤ 0 := by
            refine le_of_tendsto (hH_deriv b).tendsto_slope_zero_left ?_
            filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (sub_pos.mpr hab_lt))] with h hh
            rw [smul_eq_mul]
            exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hh.2.le)
              (sub_nonneg.mpr (h2 ▸ hθ₁_min ⟨by linarith [hh.1], by linarith [hh.2]⟩))
          have hHpb0 : Hp b = 0 := le_antisymm hHpb_np hHpb_nn
          obtain ⟨η, hη, hW_eq, _⟩ := hopen_zero b hWb hHpb0
          obtain ⟨t, ⟨ht1, ht2⟩, ht_lt⟩ := hright_lt η hη.1
          linarith [hW_eq t ⟨by linarith, ht2.le⟩]
        · have hHp₁ : Hp θ₁ = 0 := IsLocalMin.hasDerivAt_eq_zero
            (Filter.eventually_of_mem (Icc_mem_nhds h1 h2) hθ₁_min) (hH_deriv θ₁)
          exact hno_local_min_H θ₁ (hW_Icc θ₁ hθ₁_mem) hHp₁
            ⟨b - θ₁, sub_pos.mpr h2, fun t ht ↦
              hθ₁_min ⟨by linarith [h1, ht.1], by linarith [ht.2]⟩⟩

end PlanarHyperbolicBlaschke

end SpaceForm

end
