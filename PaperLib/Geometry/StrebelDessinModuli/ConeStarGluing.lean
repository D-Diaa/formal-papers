module

public import PaperLib.Geometry.StrebelDessinModuli.ConeLiouvilleMap

import Mathlib.Topology.MetricSpace.Thickening

/-!
# Star-Shaped Developing Map Gluing and Stereographic Metric Bounds

This module proves uniqueness of spherical developing maps on preconnected open sets, constructs
global spherical developing maps on star-shaped open domains in `ℂ` by gluing along ball chains,
and defines stereographic projection `stereoProj : OnePoint ℂ → ℝ × ℝ × ℝ` with its metric-length
derivative bound.
-/

public noncomputable section

open Complex Filter Function Matrix Metric OnePoint Set Topology
open scoped Manifold MatrixGroups

namespace TauCeti.RiemannSurface

/-! ### 1. Uniqueness and Star-Shaped Gluing of Spherical Developing Maps -/

/-- If `A ∈ SU(2)` fixes a spherical developing map `f` near a point `z₀` where `ρ z₀ > 0`, then
`A` acts as the identity on all of `OnePoint ℂ`. -/
theorem su2_eq_id_of_smul_eqOn_devMap {ρ : ℂ → ℝ} {f : ℂ → OnePoint ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hUo : IsOpen U) (hf : IsSphericalDevMap ρ f U) (hz₀ : z₀ ∈ U) (hρ : 0 < ρ z₀)
    {A : GL (Fin 2) ℂ} (hA : IsSU2 A) (heq : ∀ᶠ z in 𝓝 z₀, A • f z = f z) :
    ∀ x : OnePoint ℂ, A • x = x := by
  obtain ⟨V, hV_su2, hV0⟩ := exists_su2_smul_eq_zero (f z₀)
  let B : GL (Fin 2) ℂ := V * A * V⁻¹
  have hB_su2 : IsSU2 B := isSU2_mul (isSU2_mul hV_su2 hA) (isSU2_inv hV_su2)
  rcases hB_su2 with ⟨a, b, hab, hBeq⟩
  let g : ℂ → OnePoint ℂ := fun z ↦ V • f z
  have hg : IsSphericalDevMap ρ g U := hf.smul_su2 hUo hV_su2
  have hg0 : g z₀ = ((0 : ℂ) : OnePoint ℂ) := hV0
  have hBg : ∀ᶠ z in 𝓝 z₀, B • g z = g z := by
    filter_upwards [heq] with z hz
    simp only [B, g, mul_smul, inv_smul_smul, hz]
  have hB0 : B • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [← hg0]; exact hBg.self_of_nhds
  have hb0 : b = 0 := by
    rw [hBeq] at hB0
    simp only [OnePoint.smul_some_eq_ite, su2GL_00, su2GL_01, su2GL_10, su2GL_11,
      mul_zero, zero_add] at hB0
    split_ifs at hB0 with ha0
    · exact absurd hB0 (OnePoint.coe_ne_infty 0).symm
    · have hdiv : b / star a = 0 := OnePoint.coe_injective hB0
      exact (div_eq_zero_iff.mp hdiv).resolve_right ha0
  have ha_norm : ‖a‖ = 1 := by
    rw [hb0, norm_zero, zero_pow two_ne_zero, add_zero] at hab
    nlinarith [norm_nonneg a]
  have ha_ne : a ≠ 0 := by rw [← norm_ne_zero_iff, ha_norm]; norm_num
  have hstar_a : star a = a⁻¹ := by
    have h1 : a * star a = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha_norm]; norm_num
    exact eq_inv_of_mul_eq_one_right h1
  have hg_ne_inf : ∀ᶠ z in 𝓝 z₀, g z ≠ ∞ := by
    have hcont : ContinuousAt g z₀ := (hg.1.mdifferentiableAt (hUo.mem_nhds hz₀)).continuousAt
    exact hcont.eventually (isOpen_ne.mem_nhds (by rw [hg0]; exact OnePoint.coe_ne_infty 0))
  have haff_eq : (fun z ↦ a ^ 2 * affineChart (g z)) =ᶠ[𝓝 z₀] (affineChart ∘ g) := by
    filter_upwards [hBg, hg_ne_inf] with z hBz hzne
    have hstep : affineChart (B • g z) = affineChart (g z) := congrArg affineChart hBz
    dsimp only [Function.comp_apply]
    conv_rhs => rw [← hstep]
    cases hx : g z with
    | infty => exact absurd hx hzne
    | coe w =>
      rw [hBeq]
      simp only [OnePoint.smul_some_eq_ite, su2GL_00, su2GL_01, su2GL_10, su2GL_11, hb0,
        star_zero, neg_zero, zero_mul, zero_add, add_zero, hstar_a, inv_ne_zero ha_ne,
        ↓reduceIte, OnePoint.affineChart_coe, div_inv_eq_mul, sq]
      ring
  have hdg_ne : deriv (affineChart ∘ g) z₀ ≠ 0 := by
    have hmet := hg.2.1 z₀ hz₀ (by rw [hg0]; exact OnePoint.coe_ne_infty 0)
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at hmet; linarith
  have hder_eq : a ^ 2 * deriv (affineChart ∘ g) z₀ = deriv (affineChart ∘ g) z₀ := by
    have hd := (hg.differentiableAt_affine hUo hz₀
      (by rw [hg0]; exact OnePoint.coe_ne_infty 0)).hasDerivAt
    have h1 : deriv (fun z ↦ a ^ 2 * affineChart (g z)) z₀ =
        a ^ 2 * deriv (affineChart ∘ g) z₀ := (hd.const_mul (a ^ 2)).deriv
    rw [← h1, haff_eq.deriv_eq]
  have ha_sq : a ^ 2 = 1 := mul_right_cancel₀ hdg_ne (by simpa using hder_eq)
  have hB_id : ∀ y : OnePoint ℂ, B • y = y := by
    intro y
    rw [hBeq]
    cases y with
    | infty =>
      simp only [OnePoint.smul_infty_eq_ite, su2GL_10, hb0, star_zero, neg_zero, ↓reduceIte]
    | coe w =>
      simp only [OnePoint.smul_some_eq_ite, su2GL_00, su2GL_01, su2GL_10, su2GL_11, hb0,
        star_zero, neg_zero, zero_mul, zero_add, add_zero, hstar_a, inv_ne_zero ha_ne,
        ↓reduceIte, div_inv_eq_mul]
      congr 1; linear_combination w * ha_sq
  intro x
  have h1 := hB_id (V • x)
  simp only [B, mul_smul, inv_smul_smul] at h1
  have h2 := congrArg (fun y ↦ V⁻¹ • y) h1
  simpa [inv_smul_smul] using h2

/-- Two spherical developing maps for the same positive density `ρ` on a preconnected open set `U`
that agree near a point `z₀ ∈ U` must agree everywhere on `U`. -/
theorem devMap_eqOn_of_eventuallyEq {ρ : ℂ → ℝ} {f g : ℂ → OnePoint ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hpos : ∀ z ∈ U, 0 < ρ z)
    (hf : IsSphericalDevMap ρ f U) (hg : IsSphericalDevMap ρ g U)
    (hz₀ : z₀ ∈ U) (heq : f =ᶠ[𝓝 z₀] g) :
    ∀ z ∈ U, f z = g z := by
  obtain ⟨A, hA, hAg⟩ := psu2_rigidity_onePoint hUo hUc ⟨z₀, hz₀⟩ hpos hf hg
  have hfix : ∀ᶠ z in 𝓝 z₀, A • f z = f z := by
    filter_upwards [hUo.mem_nhds hz₀, heq] with z hzU hfg
    rw [← hAg z hzU, hfg]
  have hAid := su2_eq_id_of_smul_eqOn_devMap hUo hf hz₀ (hpos z₀ hz₀) hA hfix
  intro z hzU
  rw [hAg z hzU, hAid (f z)]

/-- Gluing helper: on a star-shaped open domain `U` from `z₀`, for any `z ∈ U` and fixed local
developing map `f₀` near `z₀`, there exist a radius `r > 0`, an open neighborhood `V ⊆ U`
containing `ball z r` and every segment `[z₀, w]` for `w ∈ ball z (r / 2)`, and a spherical
developing map `F` on `V` agreeing with `f₀` near `z₀`. -/
private lemma exists_devMap_segment_nbhd {ρ : ℂ → ℝ} {U : Set ℂ} {z₀ z : ℂ}
    {f₀ : ℂ → OnePoint ℂ} {r₀ : ℝ}
    (hUo : IsOpen U) (hUstar : StarConvex ℝ z₀ U) (_hz₀ : z₀ ∈ U) (hz : z ∈ U)
    (hpos : ∀ w ∈ U, 0 < ρ w)
    (hcd : ∀ w ∈ U, ContDiffAt ℝ 2 (fun t ↦ Real.log (ρ t)) w)
    (hcurv : ∀ w ∈ U, complexLaplacian (fun t ↦ Real.log (ρ t)) w = -2 * ρ w)
    (hr₀ : 0 < r₀) (hb₀ : ball z₀ r₀ ⊆ U) (hf₀ : IsSphericalDevMap ρ f₀ (ball z₀ r₀)) :
    ∃ (r : ℝ) (V : Set ℂ) (F : ℂ → OnePoint ℂ),
      0 < r ∧ IsOpen V ∧ V ⊆ U ∧ ball z r ⊆ V ∧
      (∀ w ∈ ball z (r / 2), segment ℝ z₀ w ⊆ V) ∧
      IsSphericalDevMap ρ F V ∧ F =ᶠ[𝓝 z₀] f₀ := by
  classical
  have hK_sub : segment ℝ z₀ z ⊆ U := hUstar.segment_subset hz
  have hK_comp : IsCompact (segment ℝ z₀ z) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r, hr, hthick⟩ := hK_comp.exists_thickening_subset_open hUo hK_sub
  let N : ℕ := Nat.floor (2 * ‖z - z₀‖ / r) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep : ‖z - z₀‖ / (N : ℝ) < r / 2 := by
    have hlt : 2 * ‖z - z₀‖ / r < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ hr).mp hlt
    linarith
  let c : ℕ → ℂ := fun k ↦ z₀ + (((k : ℝ) / (N : ℝ)) : ℂ) * (z - z₀)
  have hc_mem : ∀ k ≤ N, c k ∈ segment ℝ z₀ z := by
    intro k hk
    rw [segment_eq_image']
    refine ⟨(k : ℝ) / (N : ℝ), ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hk)⟩, ?_⟩
    simp only [c, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast]
  have hc_ball_sub : ∀ k ≤ N, ball (c k) r ⊆ U := fun k hk ↦
    (Metric.ball_subset_thickening (hc_mem k hk) r).trans hthick
  have hc_dist : ∀ k : ℕ, dist (c k) (c (k + 1)) < r / 2 := by
    intro k
    have hsub : c k - c (k + 1) = -(((1 : ℝ) / (N : ℝ) : ℂ) * (z - z₀)) := by
      simp only [c]; push_cast; ring
    rw [dist_eq_norm, hsub, norm_neg, norm_mul, norm_div, Complex.ofReal_one, norm_one,
      Complex.ofReal_natCast, Complex.norm_natCast, one_div, inv_mul_eq_div]
    exact hstep
  -- Local developing maps on each ball `ball (c k) r` (`k ≤ N`).
  have hloc : ∀ k : ℕ, k ≤ N → ∃ g : ℂ → OnePoint ℂ, IsSphericalDevMap ρ g (ball (c k) r) :=
    fun k hk ↦ exists_local_developing_map hr
      (fun w hw ↦ hpos w (hc_ball_sub k hk hw))
      (fun w hw ↦ hcd w (hc_ball_sub k hk hw))
      (fun w hw ↦ hcurv w (hc_ball_sub k hk hw))
  -- Build a chain of developing maps `h k` (`k ≤ N`) agreeing on consecutive overlapping balls
  -- and matching `f₀` near `z₀` at `k = 0`.
  have hchain : ∀ m : ℕ, m ≤ N →
      ∃ h : ℕ → ℂ → OnePoint ℂ,
        (∀ k ≤ m, IsSphericalDevMap ρ (h k) (ball (c k) r)) ∧
        h 0 =ᶠ[𝓝 z₀] f₀ ∧
        (∀ k, k + 1 ≤ m → ∀ x ∈ ball (c k) r ∩ ball (c (k + 1)) r, h k x = h (k + 1) x) := by
    intro m
    induction m with
    | zero =>
      intro h0N
      obtain ⟨g₀, hg₀⟩ := hloc 0 h0N
      have hc0 : c 0 = z₀ := by simp [c]
      rw [hc0] at hg₀
      let r' : ℝ := min r r₀
      have hr' : 0 < r' := lt_min hr hr₀
      have hsub1 : ball z₀ r' ⊆ ball z₀ r := Metric.ball_subset_ball (min_le_left _ _)
      have hsub2 : ball z₀ r' ⊆ ball z₀ r₀ := Metric.ball_subset_ball (min_le_right _ _)
      obtain ⟨A, hA, hAf⟩ := psu2_rigidity_onePoint isOpen_ball
        (convex_ball z₀ r').isPreconnected ⟨z₀, Metric.mem_ball_self hr'⟩
        (fun w hw ↦ hpos w (hb₀ (hsub2 hw))) (hg₀.mono hsub1) (hf₀.mono hsub2)
      refine ⟨fun _ w ↦ A • g₀ w, ?_, ?_, fun k hk ↦ by omega⟩
      · intro k hk
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0; rw [hc0]
        exact hg₀.smul_su2 isOpen_ball hA
      · filter_upwards [Metric.ball_mem_nhds z₀ hr'] with w hw
        exact (hAf w hw).symm
    | succ m ih =>
      intro hmN
      obtain ⟨h, hh_dev, hh0, hh_ov⟩ := ih (Nat.le_of_succ_le hmN)
      obtain ⟨g_next, hg_next⟩ := hloc (m + 1) hmN
      let W : Set ℂ := ball (c m) r ∩ ball (c (m + 1)) r
      have hWo : IsOpen W := isOpen_ball.inter isOpen_ball
      have hWc : IsPreconnected W :=
        ((convex_ball (c m) r).inter (convex_ball (c (m + 1)) r)).isPreconnected
      have hWne : W.Nonempty := ⟨c m, Metric.mem_ball_self hr,
        by rw [Metric.mem_ball]; exact (hc_dist m).trans (half_lt_self hr)⟩
      have hWsub : W ⊆ U := Set.inter_subset_left.trans (hc_ball_sub m (Nat.le_of_succ_le hmN))
      obtain ⟨A, hA, hAg⟩ := psu2_rigidity_onePoint hWo hWc hWne (fun w hw ↦ hpos w (hWsub hw))
        (hg_next.mono Set.inter_subset_right) ((hh_dev m le_rfl).mono Set.inter_subset_left)
      let h' : ℕ → ℂ → OnePoint ℂ := fun k ↦ if k = m + 1 then fun w ↦ A • g_next w else h k
      refine ⟨h', ?_, ?_, ?_⟩
      · intro k hk
        by_cases hkm : k = m + 1
        · subst hkm; simp only [h', ↓reduceIte]
          exact hg_next.smul_su2 isOpen_ball hA
        · simp only [h', hkm, ↓reduceIte]
          exact hh_dev k (by omega)
      · have hne : (0 : ℕ) ≠ m + 1 := Nat.zero_ne_add_one m
        simpa [h', hne] using hh0
      · intro k hk x hx
        by_cases hkm : k = m
        · subst hkm
          have hne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
          simp only [h', hne, ↓reduceIte]
          exact hAg x hx
        · have hk1 : k ≠ m + 1 := by omega
          have hk2 : k + 1 ≠ m + 1 := by omega
          simp only [h', hk1, hk2, ↓reduceIte]
          exact hh_ov k (by omega) x hx
  obtain ⟨h, hh_dev, hh0, hh_ov⟩ := hchain N le_rfl
  -- Key convex-combination lemma: if `x ∈ ball (c i) r ∩ ball (c j) r` with `i ≤ j ≤ N`,
  -- then `x ∈ ball (c k) r` for every `i ≤ k ≤ j`, hence `h i x = h j x`.
  have hball_between : ∀ {i j k : ℕ}, i ≤ k → k ≤ j → ∀ x : ℂ,
      x ∈ ball (c i) r → x ∈ ball (c j) r → x ∈ ball (c k) r := by
    intro i j k hik hkj x hxi hxj
    by_cases hij : i = j
    · have : k = i := by omega
      rwa [this]
    · have hij_lt : (i : ℝ) < (j : ℝ) := by exact_mod_cast (show i < j by omega)
      let t : ℝ := ((k : ℝ) - (i : ℝ)) / ((j : ℝ) - (i : ℝ))
      have ht0 : 0 ≤ t :=
        div_nonneg (sub_nonneg.mpr (by exact_mod_cast hik)) (sub_pos.mpr hij_lt).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hij_lt)).mpr
        (sub_le_sub_right (by exact_mod_cast hkj) _)
      have hcomb : x - c k = ((1 - t : ℝ) : ℂ) * (x - c i) + (t : ℂ) * (x - c j) := by
        have hdenom : (j : ℂ) - (i : ℂ) ≠ 0 := by
          exact_mod_cast (sub_pos.mpr hij_lt).ne'
        have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
        simp only [c, t]
        push_cast
        field_simp [hdenom, hN_ne]
        ring
      rw [Metric.mem_ball, dist_eq_norm, hcomb]
      have hi' : ‖x - c i‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hxi
      have hj' : ‖x - c j‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hxj
      calc ‖((1 - t : ℝ) : ℂ) * (x - c i) + (t : ℂ) * (x - c j)‖
          ≤ ‖((1 - t : ℝ) : ℂ) * (x - c i)‖ + ‖(t : ℂ) * (x - c j)‖ := norm_add_le _ _
        _ = (1 - t) * ‖x - c i‖ + t * ‖x - c j‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
        _ < (1 - t) * r + t * r := by
            by_cases ht0' : t = 0
            · rw [ht0']; linarith
            · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
              nlinarith
        _ = r := by ring
  have hagree : ∀ i j, i ≤ N → j ≤ N → ∀ x ∈ ball (c i) r ∩ ball (c j) r, h i x = h j x := by
    have hstep_le : ∀ {i j : ℕ}, i ≤ j → j ≤ N →
        ∀ x ∈ ball (c i) r ∩ ball (c j) r, h i x = h j x := by
      intro i j hij hjN x ⟨hxi, hxj⟩
      induction j with
      | zero =>
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
        rw [hi0]
      | succ j ih =>
        by_cases h_eq : i = j + 1
        · rw [h_eq]
        · have hij' : i ≤ j := by omega
          have hxm : x ∈ ball (c j) r := hball_between hij' (Nat.le_succ j) x hxi hxj
          rw [ih hij' (Nat.le_of_succ_le hjN) hxm]
          exact hh_ov j hjN x ⟨hxm, hxj⟩
    intro i j hiN hjN x hx
    rcases le_total i j with hij | hji
    · exact hstep_le hij hjN x hx
    · exact (hstep_le hji hiN x ⟨hx.2, hx.1⟩).symm
  -- Glue into `F` on `V = ⋃ k : Fin (N + 1), ball (c k) r`.
  let V : Set ℂ := ⋃ k : Fin (N + 1), ball (c k.1) r
  let F : ℂ → OnePoint ℂ := fun x ↦
    if hx : ∃ k : Fin (N + 1), x ∈ ball (c k.1) r then h (Classical.choose hx).1 x else ∞
  have hF_eq : ∀ k : Fin (N + 1), ∀ x ∈ ball (c k.1) r, F x = h k.1 x := by
    intro k x hxk
    have hex : ∃ j : Fin (N + 1), x ∈ ball (c j.1) r := ⟨k, hxk⟩
    simp only [F, hex, ↓reduceDIte]
    exact hagree (Classical.choose hex).1 k.1 (Nat.lt_succ_iff.mp (Classical.choose hex).2)
      (Nat.lt_succ_iff.mp k.2) x ⟨Classical.choose_spec hex, hxk⟩
  have hVo : IsOpen V := isOpen_iUnion fun _ ↦ isOpen_ball
  have hVsub : V ⊆ U := Set.iUnion_subset fun k ↦ hc_ball_sub k.1 (Nat.lt_succ_iff.mp k.2)
  have hcN : c N = z := by
    have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    simp [c, hN_ne]
  have hball_z : ball z r ⊆ V := by
    rw [← hcN]; exact Set.subset_iUnion (fun k : Fin (N + 1) ↦ ball (c k.1) r) (Fin.last N)
  have hseg_sub : ∀ w ∈ ball z (r / 2), segment ℝ z₀ w ⊆ V := by
    intro w hw x hx
    rw [segment_eq_image'] at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    let k : ℕ := min N (Nat.floor (t * (N : ℝ)))
    have hkN : k ≤ N := min_le_left _ _
    refine Set.mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hkN⟩, ?_⟩
    have htk : |t - (k : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
      have hfloor_le : (Nat.floor (t * (N : ℝ)) : ℝ) ≤ t * (N : ℝ) :=
        Nat.floor_le (mul_nonneg ht0 hN_pos.le)
      have hlt_floor : t * (N : ℝ) < (Nat.floor (t * (N : ℝ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hk_eq : (k : ℝ) = min (N : ℝ) (Nat.floor (t * (N : ℝ)) : ℝ) := by
        simp only [k]; exact_mod_cast rfl
      have hle_tN : (k : ℝ) ≤ t * (N : ℝ) := by
        rw [hk_eq]; exact le_trans (min_le_right _ _) hfloor_le
      have htN_le : t * (N : ℝ) ≤ (k : ℝ) + 1 := by
        rw [hk_eq]
        rcases le_total (N : ℝ) (Nat.floor (t * (N : ℝ)) : ℝ) with h1 | h1
        · rw [min_eq_left h1]; nlinarith
        · rw [min_eq_right h1]; linarith
      rw [abs_le]
      constructor
      · have : -1 ≤ t * (N : ℝ) - (k : ℝ) := by linarith
        calc -(1 / (N : ℝ)) = (-1) / (N : ℝ) := by ring
          _ ≤ (t * (N : ℝ) - (k : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right this hN_pos.le
          _ = t - (k : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne']
      · have : t * (N : ℝ) - (k : ℝ) ≤ 1 := by linarith
        calc t - (k : ℝ) / (N : ℝ) = (t * (N : ℝ) - (k : ℝ)) / (N : ℝ) := by
              field_simp [hN_pos.ne']
          _ ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right this hN_pos.le
    have hdiff : (z₀ + t • (w - z₀)) - c k =
        (t : ℂ) * (w - z) + ((t - (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * (z - z₀) := by
      simp only [c, Complex.real_smul]; push_cast; ring
    have hwz : ‖w - z‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    rw [Metric.mem_ball, dist_eq_norm, hdiff]
    calc ‖(t : ℂ) * (w - z) + ((t - (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * (z - z₀)‖
        ≤ ‖(t : ℂ) * (w - z)‖ + ‖((t - (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * (z - z₀)‖ :=
          norm_add_le _ _
      _ = t * ‖w - z‖ + |t - (k : ℝ) / (N : ℝ)| * ‖z - z₀‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ht0, Real.norm_eq_abs]
      _ ≤ 1 * ‖w - z‖ + (1 / (N : ℝ)) * ‖z - z₀‖ := by
          gcongr
      _ < r / 2 + r / 2 := by
          rw [one_mul, one_div, inv_mul_eq_div]; linarith [hwz, hstep]
      _ = r := by ring
  have hF_dev : IsSphericalDevMap ρ F V := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
      have hev : F =ᶠ[𝓝 x] h k.1 := by
        filter_upwards [isOpen_ball.mem_nhds hxk] with y hy
        exact hF_eq k y hy
      have hmd := (hh_dev k.1 (Nat.lt_succ_iff.mp k.2)).1.mdifferentiableAt
        (isOpen_ball.mem_nhds hxk)
      exact (hmd.congr_of_eventuallyEq hev).mdifferentiableWithinAt
    · intro x hx hne
      rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
      have hev : F =ᶠ[𝓝 x] h k.1 := by
        filter_upwards [isOpen_ball.mem_nhds hxk] with y hy
        exact hF_eq k y hy
      have haff : (affineChart ∘ F) =ᶠ[𝓝 x] (affineChart ∘ h k.1) :=
        hev.mono fun y hy ↦ congrArg affineChart hy
      rw [haff.deriv_eq, hF_eq k x hxk]
      exact (hh_dev k.1 (Nat.lt_succ_iff.mp k.2)).2.1 x hxk (by rwa [← hF_eq k x hxk])
    · intro x hx heq
      rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
      have hev : F =ᶠ[𝓝 x] h k.1 := by
        filter_upwards [isOpen_ball.mem_nhds hxk] with y hy
        exact hF_eq k y hy
      have hinv : (invChart ∘ F) =ᶠ[𝓝 x] (invChart ∘ h k.1) :=
        hev.mono fun y hy ↦ congrArg invChart hy
      rw [hinv.deriv_eq]
      exact (hh_dev k.1 (Nat.lt_succ_iff.mp k.2)).2.2 x hxk (by rwa [← hF_eq k x hxk])
  have hF0 : F =ᶠ[𝓝 z₀] f₀ := by
    have hc0 : c 0 = z₀ := by simp [c]
    have hF_h0 : F =ᶠ[𝓝 z₀] h 0 := by
      have hz₀_b : z₀ ∈ ball (c 0) r := by rw [hc0]; exact Metric.mem_ball_self hr
      filter_upwards [isOpen_ball.mem_nhds hz₀_b] with y hy
      exact hF_eq ⟨0, Nat.zero_lt_succ N⟩ y hy
    exact hF_h0.trans hh0
  exact ⟨r, V, F, hr, hVo, hVsub, hball_z, hseg_sub, hF_dev, hF0⟩

/-- Every `C²` positive conformal density `ρ` solving the constant-curvature `+1` Liouville
equation `Δ log ρ = -2 ρ` on an open star-shaped domain `U ⊆ ℂ` admits a global holomorphic
spherical developing map `f : ℂ → OnePoint ℂ` on `U`. -/
theorem exists_developing_map_starConvex {ρ : ℂ → ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hUo : IsOpen U) (hUstar : StarConvex ℝ z₀ U) (hz₀ : z₀ ∈ U)
    (hpos : ∀ z ∈ U, 0 < ρ z)
    (hcd : ∀ z ∈ U, ContDiffAt ℝ 2 (fun w ↦ Real.log (ρ w)) z)
    (hcurv : ∀ z ∈ U, complexLaplacian (fun w ↦ Real.log (ρ w)) z = -2 * ρ z) :
    ∃ f : ℂ → OnePoint ℂ, IsSphericalDevMap ρ f U := by
  classical
  obtain ⟨r₀, hr₀, hb₀⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  obtain ⟨f₀, hf₀⟩ := exists_local_developing_map hr₀
    (fun w hw ↦ hpos w (hb₀ hw))
    (fun w hw ↦ hcd w (hb₀ hw))
    (fun w hw ↦ hcurv w (hb₀ hw))
  have hchoose : ∀ z : ℂ, z ∈ U →
      ∃ r > 0, ∃ V : Set ℂ, ∃ F : ℂ → OnePoint ℂ,
        IsOpen V ∧ V ⊆ U ∧ ball z r ⊆ V ∧
        (∀ w ∈ ball z (r / 2), segment ℝ z₀ w ⊆ V) ∧
        IsSphericalDevMap ρ F V ∧ F =ᶠ[𝓝 z₀] f₀ := fun z hz ↦ by
    obtain ⟨r, V, F, hr, hVo, hVsub, hball, hseg, hFdev, hF0⟩ :=
      exists_devMap_segment_nbhd hUo hUstar hz₀ hz hpos hcd hcurv hr₀ hb₀ hf₀
    exact ⟨r, hr, V, F, hVo, hVsub, hball, hseg, hFdev, hF0⟩
  let rOf (z : ℂ) (hz : z ∈ U) : ℝ := Classical.choose (hchoose z hz)
  let VOf (z : ℂ) (hz : z ∈ U) : Set ℂ := Classical.choose (Classical.choose_spec (hchoose z hz)).2
  let FOf (z : ℂ) (hz : z ∈ U) : ℂ → OnePoint ℂ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hchoose z hz)).2)
  have hspec (z : ℂ) (hz : z ∈ U) :
      0 < rOf z hz ∧ IsOpen (VOf z hz) ∧ VOf z hz ⊆ U ∧ ball z (rOf z hz) ⊆ VOf z hz ∧
      (∀ w ∈ ball z (rOf z hz / 2), segment ℝ z₀ w ⊆ VOf z hz) ∧
      IsSphericalDevMap ρ (FOf z hz) (VOf z hz) ∧ FOf z hz =ᶠ[𝓝 z₀] f₀ := by
    have h1 := Classical.choose_spec (hchoose z hz)
    have h2 := Classical.choose_spec h1.2
    have h3 := Classical.choose_spec h2
    exact ⟨h1.1, h3⟩
  let f : ℂ → OnePoint ℂ := fun z ↦ if hz : z ∈ U then FOf z hz z else ∞
  have hf_loc : ∀ z (hz : z ∈ U), f =ᶠ[𝓝 z] FOf z hz := by
    intro z hz
    have hs := hspec z hz
    have hhalf_pos : 0 < rOf z hz / 2 := half_pos hs.1
    filter_upwards [Metric.ball_mem_nhds z hhalf_pos] with w hw
    have hwV : w ∈ VOf z hz := hs.2.2.2.1 (Metric.ball_subset_ball (by linarith) hw)
    have hwU : w ∈ U := hs.2.2.1 hwV
    simp only [f, hwU, ↓reduceDIte]
    have hsw := hspec w hwU
    -- Both `VOf w hwU` and `VOf z hz` contain `segment ℝ z₀ w`, so `w` and `z₀` lie in the same
    -- connected component of `VOf w hwU ∩ VOf z hz`.
    have hseg_w : segment ℝ z₀ w ⊆ VOf w hwU :=
      hsw.2.2.2.2.1 w (Metric.mem_ball_self (half_pos hsw.1))
    have hseg_z : segment ℝ z₀ w ⊆ VOf z hz := hs.2.2.2.2.1 w hw
    let C : Set ℂ := connectedComponentIn (VOf w hwU ∩ VOf z hz) z₀
    have hIo : IsOpen (VOf w hwU ∩ VOf z hz) := hsw.2.1.inter hs.2.1
    have hCo : IsOpen C := hIo.connectedComponentIn
    have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
    have hz₀_seg : z₀ ∈ segment ℝ z₀ w := left_mem_segment ℝ z₀ w
    have hw_seg : w ∈ segment ℝ z₀ w := right_mem_segment ℝ z₀ w
    have hz₀_I : z₀ ∈ VOf w hwU ∩ VOf z hz := ⟨hseg_w hz₀_seg, hseg_z hz₀_seg⟩
    have hz₀_C : z₀ ∈ C := mem_connectedComponentIn hz₀_I
    have hw_C : w ∈ C := by
      have hseg_pre : IsPreconnected (segment ℝ z₀ w) := (convex_segment z₀ w).isPreconnected
      have hseg_sub : segment ℝ z₀ w ⊆ VOf w hwU ∩ VOf z hz := Set.subset_inter hseg_w hseg_z
      exact hseg_pre.subset_connectedComponentIn hz₀_seg hseg_sub hw_seg
    have hCsub1 : C ⊆ VOf w hwU :=
      connectedComponentIn_subset _ _ |>.trans Set.inter_subset_left
    have hCsub2 : C ⊆ VOf z hz :=
      connectedComponentIn_subset _ _ |>.trans Set.inter_subset_right
    exact devMap_eqOn_of_eventuallyEq hCo hCc
      (fun t ht ↦ hpos t (hsw.2.2.1 (hCsub1 ht)))
      (hsw.2.2.2.2.2.1.mono hCsub1) (hs.2.2.2.2.2.1.mono hCsub2)
      hz₀_C (hsw.2.2.2.2.2.2.trans hs.2.2.2.2.2.2.symm) w hw_C
  refine ⟨f, ?_, ?_, ?_⟩
  · intro z hz
    have hs := hspec z hz
    have hmd := hs.2.2.2.2.2.1.1.mdifferentiableAt
      (hs.2.1.mem_nhds (hs.2.2.2.1 (Metric.mem_ball_self hs.1)))
    exact (hmd.congr_of_eventuallyEq (hf_loc z hz)).mdifferentiableWithinAt
  · intro z hz hne
    have hs := hspec z hz
    have hev := hf_loc z hz
    have haff : (affineChart ∘ f) =ᶠ[𝓝 z] (affineChart ∘ FOf z hz) :=
      hev.mono fun y hy ↦ congrArg affineChart hy
    rw [haff.deriv_eq, hev.self_of_nhds]
    exact hs.2.2.2.2.2.1.2.1 z (hs.2.2.2.1 (Metric.mem_ball_self hs.1))
      (by rwa [← hev.self_of_nhds])
  · intro z hz heq
    have hs := hspec z hz
    have hev := hf_loc z hz
    have hinv : (invChart ∘ f) =ᶠ[𝓝 z] (invChart ∘ FOf z hz) :=
      hev.mono fun y hy ↦ congrArg invChart hy
    rw [hinv.deriv_eq]
    exact hs.2.2.2.2.2.1.2.2 z (hs.2.2.2.1 (Metric.mem_ball_self hs.1))
      (by rwa [← hev.self_of_nhds])

/-! ### 2. Stereographic Projection and Metric-Length Derivative Bound -/

/-- Stereographic projection `OnePoint ℂ → ℝ × ℝ × ℝ` onto the unit sphere `S² ⊂ ℝ³`, sending
`∞ ↦ (0, 0, 1)`. -/
@[expose] def stereoProj : OnePoint ℂ → ℝ × ℝ × ℝ
  | ∞ => (0, 0, 1)
  | (w : ℂ) =>
    (2 * w.re / (1 + ‖w‖ ^ 2), 2 * w.im / (1 + ‖w‖ ^ 2), (‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2))

lemma stereoProj_invChart_symm (u : ℂ) :
    stereoProj (invChart.symm u) =
      (2 * u.re / (1 + ‖u‖ ^ 2), -2 * u.im / (1 + ‖u‖ ^ 2), (1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2)) := by
  by_cases hu : u = 0
  · subst hu; simp [OnePoint.invChart_symm_zero, stereoProj]
  · rw [OnePoint.invChart_symm_of_ne_zero hu]
    simp only [stereoProj, Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq, norm_inv,
      inv_pow]
    have hnu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    have hden : 1 + ‖u‖ ^ 2 ≠ 0 := by positivity
    ext <;> dsimp only <;> field_simp [hnu, hden] <;> ring

lemma continuous_stereoProj : Continuous stereoProj := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | coe w =>
    have hev : stereoProj =ᶠ[𝓝 (w : OnePoint ℂ)] fun y ↦
        (2 * (affineChart y).re / (1 + ‖affineChart y‖ ^ 2),
          2 * (affineChart y).im / (1 + ‖affineChart y‖ ^ 2),
          (‖affineChart y‖ ^ 2 - 1) / (1 + ‖affineChart y‖ ^ 2)) := by
      filter_upwards [OnePoint.isOpen_range_coe.mem_nhds ⟨w, rfl⟩] with y hy
      rcases hy with ⟨u, rfl⟩
      simp [stereoProj, OnePoint.affineChart_coe]
    have haff : ContinuousAt (affineChart : OnePoint ℂ → ℂ) (w : OnePoint ℂ) :=
      affineChart.continuousOn.continuousAt
        (affineChart.open_source.mem_nhds
          (by rw [OnePoint.affineChart_source]; exact coe_ne_infty w))
    have hcomp : ContinuousAt (fun y : OnePoint ℂ ↦
        (2 * (affineChart y).re / (1 + ‖affineChart y‖ ^ 2),
          2 * (affineChart y).im / (1 + ‖affineChart y‖ ^ 2),
          (‖affineChart y‖ ^ 2 - 1) / (1 + ‖affineChart y‖ ^ 2))) (w : OnePoint ℂ) := by
      have hden : (1 : ℝ) + ‖affineChart (w : OnePoint ℂ)‖ ^ 2 ≠ 0 := by positivity
      have hc1 : ContinuousAt (fun y : OnePoint ℂ ↦
          2 * (affineChart y).re / (1 + ‖affineChart y‖ ^ 2)) (w : OnePoint ℂ) :=
        ((continuousAt_const.mul (Complex.continuous_re.continuousAt.comp haff)).div
          (continuousAt_const.add ((haff.norm).pow 2)) hden)
      have hc2 : ContinuousAt (fun y : OnePoint ℂ ↦
          2 * (affineChart y).im / (1 + ‖affineChart y‖ ^ 2)) (w : OnePoint ℂ) :=
        ((continuousAt_const.mul (Complex.continuous_im.continuousAt.comp haff)).div
          (continuousAt_const.add ((haff.norm).pow 2)) hden)
      have hc3 : ContinuousAt (fun y : OnePoint ℂ ↦
          (‖affineChart y‖ ^ 2 - 1) / (1 + ‖affineChart y‖ ^ 2)) (w : OnePoint ℂ) :=
        ((((haff.norm).pow 2).sub continuousAt_const).div
          (continuousAt_const.add ((haff.norm).pow 2)) hden)
      exact hc1.prodMk (hc2.prodMk hc3)
    exact hcomp.congr hev.symm
  | infty =>
    have hev : stereoProj =ᶠ[𝓝 (∞ : OnePoint ℂ)] fun y ↦
        (2 * (invChart y).re / (1 + ‖invChart y‖ ^ 2),
          -2 * (invChart y).im / (1 + ‖invChart y‖ ^ 2),
          (1 - ‖invChart y‖ ^ 2) / (1 + ‖invChart y‖ ^ 2)) := by
      filter_upwards [invChart.open_source.mem_nhds
        (by rw [OnePoint.invChart_source]; exact (coe_ne_infty 0).symm)] with y hy
      rw [← stereoProj_invChart_symm (invChart y), invChart.left_inv hy]
    have hinv : ContinuousAt (invChart : OnePoint ℂ → ℂ) (∞ : OnePoint ℂ) :=
      invChart.continuousOn.continuousAt
        (invChart.open_source.mem_nhds
          (by rw [OnePoint.invChart_source]; exact (coe_ne_infty 0).symm))
    have hcomp : ContinuousAt (fun y : OnePoint ℂ ↦
        (2 * (invChart y).re / (1 + ‖invChart y‖ ^ 2),
          -2 * (invChart y).im / (1 + ‖invChart y‖ ^ 2),
          (1 - ‖invChart y‖ ^ 2) / (1 + ‖invChart y‖ ^ 2))) (∞ : OnePoint ℂ) := by
      have hden : (1 : ℝ) + ‖invChart (∞ : OnePoint ℂ)‖ ^ 2 ≠ 0 := by positivity
      have hc1 : ContinuousAt (fun y : OnePoint ℂ ↦
          2 * (invChart y).re / (1 + ‖invChart y‖ ^ 2)) (∞ : OnePoint ℂ) :=
        ((continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hinv)).div
          (continuousAt_const.add ((hinv.norm).pow 2)) hden)
      have hc2 : ContinuousAt (fun y : OnePoint ℂ ↦
          -2 * (invChart y).im / (1 + ‖invChart y‖ ^ 2)) (∞ : OnePoint ℂ) :=
        ((continuousAt_const.mul (Complex.continuous_im.continuousAt.comp hinv)).div
          (continuousAt_const.add ((hinv.norm).pow 2)) hden)
      have hc3 : ContinuousAt (fun y : OnePoint ℂ ↦
          (1 - ‖invChart y‖ ^ 2) / (1 + ‖invChart y‖ ^ 2)) (∞ : OnePoint ℂ) :=
        ((continuousAt_const.sub ((hinv.norm).pow 2)).div
          (continuousAt_const.add ((hinv.norm).pow 2)) hden)
      exact hc1.prodMk (hc2.prodMk hc3)
    exact hcomp.congr hev.symm

lemma injective_stereoProj : Injective stereoProj := by
  intro x y hxy
  cases x with
  | infty =>
    cases y with
    | infty => rfl
    | coe w =>
      have h3 : (1 : ℝ) = (‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2) := congrArg (fun p ↦ p.2.2) hxy
      have hden : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
      have := (eq_div_iff hden.ne').mp h3
      linarith
  | coe w₁ =>
    cases y with
    | infty =>
      have h3 : (‖w₁‖ ^ 2 - 1) / (1 + ‖w₁‖ ^ 2) = (1 : ℝ) := congrArg (fun p ↦ p.2.2) hxy
      have hden : (0 : ℝ) < 1 + ‖w₁‖ ^ 2 := by positivity
      have := (div_eq_iff hden.ne').mp h3
      linarith
    | coe w₂ =>
      have h1 : 2 * w₁.re / (1 + ‖w₁‖ ^ 2) = 2 * w₂.re / (1 + ‖w₂‖ ^ 2) :=
        congrArg (fun p ↦ p.1) hxy
      have h2 : 2 * w₁.im / (1 + ‖w₁‖ ^ 2) = 2 * w₂.im / (1 + ‖w₂‖ ^ 2) :=
        congrArg (fun p ↦ p.2.1) hxy
      have h3 : (‖w₁‖ ^ 2 - 1) / (1 + ‖w₁‖ ^ 2) = (‖w₂‖ ^ 2 - 1) / (1 + ‖w₂‖ ^ 2) :=
        congrArg (fun p ↦ p.2.2) hxy
      have hd1 : (0 : ℝ) < 1 + ‖w₁‖ ^ 2 := by positivity
      have hd2 : (0 : ℝ) < 1 + ‖w₂‖ ^ 2 := by positivity
      have hnorm : ‖w₁‖ ^ 2 = ‖w₂‖ ^ 2 := by
        have hcross : (‖w₁‖ ^ 2 - 1) * (1 + ‖w₂‖ ^ 2) = (‖w₂‖ ^ 2 - 1) * (1 + ‖w₁‖ ^ 2) :=
          (div_eq_div_iff hd1.ne' hd2.ne').mp h3
        linarith
      rw [hnorm] at h1 h2
      have hre : w₁.re = w₂.re := by
        have := (div_left_inj₀ hd2.ne').mp h1; linarith
      have him : w₁.im = w₂.im := by
        have := (div_left_inj₀ hd2.ne').mp h2; linarith
      exact congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext hre him)

/-- Convergence of `stereoProj ∘ F` along a nontrivial filter implies convergence of `F` in
`OnePoint ℂ`. -/
lemma tendsto_of_tendsto_stereoProj {α : Type*} {l : Filter α} [l.NeBot]
    {F : α → OnePoint ℂ} {p : ℝ × ℝ × ℝ} (h : Tendsto (stereoProj ∘ F) l (𝓝 p)) :
    ∃ q : OnePoint ℂ, stereoProj q = p ∧ Tendsto F l (𝓝 q) := by
  have hemb : Topology.IsClosedEmbedding stereoProj :=
    continuous_stereoProj.isClosedEmbedding injective_stereoProj
  have hp_mem : p ∈ Set.range stereoProj := by
    have hcl : IsClosed (Set.range stereoProj) := hemb.isClosed_range
    exact hcl.mem_of_tendsto h (Filter.Eventually.of_forall fun a ↦ Set.mem_range_self (F a))
  rcases hp_mem with ⟨q, hq⟩
  refine ⟨q, hq, ?_⟩
  rw [← hq] at h
  exact hemb.isEmbedding.tendsto_nhds_iff.mpr h

/-- Metric-length derivative bound: along any differentiable curve `γ : ℝ → ℂ` inside `U`,
`stereoProj ∘ f ∘ γ` is differentiable with derivative norm at most `√(ρ (γ t)) * ‖γ' t‖`. -/
lemma hasDerivAt_stereoProj_comp_of_devMap {ρ : ℂ → ℝ} {f : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hf : IsSphericalDevMap ρ f U) {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hγt : γ t ∈ U) (hγ : HasDerivAt γ v t) :
    ∃ d : ℝ × ℝ × ℝ,
      HasDerivAt (fun s ↦ stereoProj (f (γ s))) d t ∧ ‖d‖ ≤ Real.sqrt (ρ (γ t)) * ‖v‖ := by
  have hnorm_le_sqrt : ∀ d₁ d₂ d₃ : ℝ, ‖(d₁, d₂, d₃)‖ ≤ Real.sqrt (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) := by
    intro d₁ d₂ d₃
    have hle1 : |d₁| ≤ Real.sqrt (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg d₂, sq_nonneg d₃])
    have hle2 : |d₂| ≤ Real.sqrt (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg d₁, sq_nonneg d₃])
    have hle3 : |d₃| ≤ Real.sqrt (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg d₁, sq_nonneg d₂])
    simpa [Prod.norm_def, Real.norm_eq_abs] using ⟨hle1, hle2, hle3⟩
  by_cases hinf : f (γ t) = ∞
  · -- Case `f (γ t) = ∞`: work in `invChart`, where `u = invChart ∘ f ∘ γ` satisfies `u t = 0`.
    have hinv_d : DifferentiableAt ℂ (invChart ∘ f) (γ t) := hf.differentiableAt_inv hUo hγt hinf
    let u : ℝ → ℂ := fun s ↦ invChart (f (γ s))
    let ξ : ℂ := v * deriv (invChart ∘ f) (γ t)
    have hu_der : HasDerivAt u ξ t := by
      have h1 := ((hinv_d.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp t
        hγ.hasFDerivAt).hasDerivAt
      exact h1.congr_deriv (by simp [ξ, smul_eq_mul])
    have hu0 : u t = 0 := by simp [u, hinf, OnePoint.invChart_infty]
    have hu_re : HasDerivAt (fun s ↦ (u s).re) ξ.re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu_der
    have hu_im : HasDerivAt (fun s ↦ (u s).im) ξ.im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu_der
    have hnsq_eq : (fun s ↦ ‖u s‖ ^ 2) = fun s ↦ (u s).re ^ 2 + (u s).im ^ 2 := funext fun s ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hnsq_der : HasDerivAt (fun s ↦ ‖u s‖ ^ 2) 0 t := by
      rw [hnsq_eq]
      have h1 := (hu_re.pow 2).add (hu_im.pow 2)
      refine h1.congr_deriv ?_; simp [hu0]
    have hD_der : HasDerivAt (fun s ↦ 1 + ‖u s‖ ^ 2) 0 t := hnsq_der.const_add 1
    have hD0 : (1 : ℝ) + ‖u t‖ ^ 2 = 1 := by simp [hu0]
    have hd1 : HasDerivAt (fun s ↦ 2 * (u s).re / (1 + ‖u s‖ ^ 2)) (2 * ξ.re) t := by
      have h := (hu_re.const_mul 2).div hD_der (by rw [hD0]; norm_num)
      refine h.congr_deriv ?_; simp [hu0]
    have hd2 : HasDerivAt (fun s ↦ -2 * (u s).im / (1 + ‖u s‖ ^ 2)) (-2 * ξ.im) t := by
      have h := (hu_im.const_mul (-2)).div hD_der (by rw [hD0]; norm_num)
      refine h.congr_deriv ?_; simp [hu0]
    have hd3 : HasDerivAt (fun s ↦ (1 - ‖u s‖ ^ 2) / (1 + ‖u s‖ ^ 2)) 0 t := by
      have h := (hnsq_der.const_sub 1).div hD_der (by rw [hD0]; norm_num)
      refine h.congr_deriv ?_; simp [hu0]
    have hev : (fun s ↦ stereoProj (f (γ s))) =ᶠ[𝓝 t]
        fun s ↦ (2 * (u s).re / (1 + ‖u s‖ ^ 2), -2 * (u s).im / (1 + ‖u s‖ ^ 2),
          (1 - ‖u s‖ ^ 2) / (1 + ‖u s‖ ^ 2)) := by
      have hcont : ContinuousAt (f ∘ γ) t :=
        (hf.1.mdifferentiableAt (hUo.mem_nhds hγt)).continuousAt.comp hγ.continuousAt
      filter_upwards [hcont.eventually (invChart.open_source.mem_nhds
        (by rw [Function.comp_apply, hinf, OnePoint.invChart_source]; exact (coe_ne_infty 0).symm))]
        with s hs
      have hs' : f (γ s) ∈ invChart.source := hs
      rw [← stereoProj_invChart_symm (u s), invChart.left_inv hs']
    refine ⟨(2 * ξ.re, -2 * ξ.im, 0),
      HasDerivAt.congr_of_eventuallyEq (hd1.prodMk (hd2.prodMk hd3)) hev, ?_⟩
    have hmet := hf.2.2 (γ t) hγt hinf
    have hsq : (2 * ξ.re) ^ 2 + (-2 * ξ.im) ^ 2 + 0 ^ 2 = ρ (γ t) * ‖v‖ ^ 2 := by
      have hξn : ξ.re ^ 2 + ξ.im ^ 2 = ‖ξ‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      calc (2 * ξ.re) ^ 2 + (-2 * ξ.im) ^ 2 + 0 ^ 2
          = 4 * (ξ.re ^ 2 + ξ.im ^ 2) := by ring
        _ = 4 * ‖v * deriv (invChart ∘ f) (γ t)‖ ^ 2 := by rw [hξn]
        _ = (4 * ‖deriv (invChart ∘ f) (γ t)‖ ^ 2) * ‖v‖ ^ 2 := by rw [norm_mul, mul_pow]; ring
        _ = ρ (γ t) * ‖v‖ ^ 2 := by rw [hmet]
    calc ‖(2 * ξ.re, -2 * ξ.im, (0 : ℝ))‖
        ≤ Real.sqrt ((2 * ξ.re) ^ 2 + (-2 * ξ.im) ^ 2 + 0 ^ 2) := hnorm_le_sqrt _ _ _
      _ = Real.sqrt (ρ (γ t) * ‖v‖ ^ 2) := by rw [hsq]
      _ = Real.sqrt (ρ (γ t)) * ‖v‖ := by
          rw [Real.sqrt_mul (by rw [← hmet]; positivity), Real.sqrt_sq (norm_nonneg v)]
  · -- Case `f (γ t) ≠ ∞`: work in `affineChart`.
    have haff_d : DifferentiableAt ℂ (affineChart ∘ f) (γ t) :=
      hf.differentiableAt_affine hUo hγt hinf
    let w : ℝ → ℂ := fun s ↦ affineChart (f (γ s))
    let ξ : ℂ := v * deriv (affineChart ∘ f) (γ t)
    have hw_der : HasDerivAt w ξ t := by
      have h1 := ((haff_d.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp t
        hγ.hasFDerivAt).hasDerivAt
      exact h1.congr_deriv (by simp [ξ, smul_eq_mul])
    have hw_re : HasDerivAt (fun s ↦ (w s).re) ξ.re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw_der
    have hw_im : HasDerivAt (fun s ↦ (w s).im) ξ.im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw_der
    let a : ℝ := (w t).re
    let b : ℝ := (w t).im
    let D : ℝ := 1 + ‖w t‖ ^ 2
    have hD_pos : 0 < D := by positivity
    have hD_eq : D = 1 + a ^ 2 + b ^ 2 := by
      dsimp only [D, a, b]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]; ring
    have hnsq_eq : (fun s ↦ ‖w s‖ ^ 2) = fun s ↦ (w s).re ^ 2 + (w s).im ^ 2 := funext fun s ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hnsq_der : HasDerivAt (fun s ↦ ‖w s‖ ^ 2) (2 * (a * ξ.re + b * ξ.im)) t := by
      rw [hnsq_eq]
      refine ((hw_re.pow 2).add (hw_im.pow 2)).congr_deriv ?_; simp only [a, b]; ring
    have hD_der : HasDerivAt (fun s ↦ 1 + ‖w s‖ ^ 2) (2 * (a * ξ.re + b * ξ.im)) t :=
      hnsq_der.const_add 1
    let d₁ : ℝ := 2 * (ξ.re * (1 - a ^ 2 + b ^ 2) - 2 * a * b * ξ.im) / D ^ 2
    let d₂ : ℝ := 2 * (-2 * a * b * ξ.re + ξ.im * (1 + a ^ 2 - b ^ 2)) / D ^ 2
    let d₃ : ℝ := 4 * (a * ξ.re + b * ξ.im) / D ^ 2
    have hd1 : HasDerivAt (fun s ↦ 2 * (w s).re / (1 + ‖w s‖ ^ 2)) d₁ t := by
      refine ((hw_re.const_mul 2).div hD_der hD_pos.ne').congr_deriv ?_
      simp only [d₁]; rw [show 1 + ‖w t‖ ^ 2 = D from rfl, hD_eq]; ring
    have hd2 : HasDerivAt (fun s ↦ 2 * (w s).im / (1 + ‖w s‖ ^ 2)) d₂ t := by
      refine ((hw_im.const_mul 2).div hD_der hD_pos.ne').congr_deriv ?_
      simp only [d₂]; rw [show 1 + ‖w t‖ ^ 2 = D from rfl, hD_eq]; ring
    have hd3 : HasDerivAt (fun s ↦ (‖w s‖ ^ 2 - 1) / (1 + ‖w s‖ ^ 2)) d₃ t := by
      refine ((hnsq_der.sub_const 1).div hD_der hD_pos.ne').congr_deriv ?_
      simp only [d₃]
      rw [show 1 + ‖w t‖ ^ 2 = D from rfl,
        show ‖w t‖ ^ 2 = a ^ 2 + b ^ 2 by linarith [hD_eq], hD_eq]
      ring
    have hev : (fun s ↦ stereoProj (f (γ s))) =ᶠ[𝓝 t]
        fun s ↦ (2 * (w s).re / (1 + ‖w s‖ ^ 2), 2 * (w s).im / (1 + ‖w s‖ ^ 2),
          (‖w s‖ ^ 2 - 1) / (1 + ‖w s‖ ^ 2)) := by
      have hcont : ContinuousAt (f ∘ γ) t :=
        (hf.1.mdifferentiableAt (hUo.mem_nhds hγt)).continuousAt.comp hγ.continuousAt
      filter_upwards [hcont.eventually (isOpen_ne.mem_nhds hinf)] with s hs
      cases hx : f (γ s) with
      | infty => exact absurd hx hs
      | coe z => simp [w, hx, stereoProj, OnePoint.affineChart_coe]
    refine ⟨(d₁, d₂, d₃),
      HasDerivAt.congr_of_eventuallyEq (hd1.prodMk (hd2.prodMk hd3)) hev, ?_⟩
    have hmet := hf.2.1 (γ t) hγt hinf
    have hsq : d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 = ρ (γ t) * ‖v‖ ^ 2 := by
      have hξn : ξ.re ^ 2 + ξ.im ^ 2 = ‖ξ‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      have hpoly : d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 = 4 / D ^ 2 * (ξ.re ^ 2 + ξ.im ^ 2) := by
        simp only [d₁, d₂, d₃]
        field_simp [hD_pos.ne']
        rw [hD_eq]; ring
      rw [hpoly, hξn]
      calc 4 / D ^ 2 * ‖v * deriv (affineChart ∘ f) (γ t)‖ ^ 2
          = (roundSphereDensity (affineChart (f (γ t))) *
              ‖deriv (affineChart ∘ f) (γ t)‖ ^ 2) * ‖v‖ ^ 2 := by
            rw [roundSphereDensity_def, norm_mul, mul_pow]; simp only [D, w]; ring
        _ = ρ (γ t) * ‖v‖ ^ 2 := by rw [hmet]
    have hρ_nn : 0 ≤ ρ (γ t) := by
      rw [← hmet]
      exact mul_nonneg (roundSphereDensity_pos _).le (sq_nonneg _)
    calc ‖(d₁, d₂, d₃)‖
        ≤ Real.sqrt (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) := hnorm_le_sqrt d₁ d₂ d₃
      _ = Real.sqrt (ρ (γ t) * ‖v‖ ^ 2) := by rw [hsq]
      _ = Real.sqrt (ρ (γ t)) * ‖v‖ := by
          rw [Real.sqrt_mul hρ_nn, Real.sqrt_sq (norm_nonneg v)]


end TauCeti.RiemannSurface
