module

public import PaperLib.Probability.JumpDirichletHeatKernel.TangentBarrier
public import PaperLib.Probability.JumpDirichletHeatKernel.EllipticComparison
public import PaperLib.Probability.JumpDirichletHeatKernel.BallSurvival

/-!
# Barrier Green's Identity and Nonlocal Generator Decomposition

Shared (under standard Lean axioms) barrier utilities for localized two-power tangent barriers on
uniform $C^{1,\eta}$
open sets:

1. `ProbabilityTheory.nonlocalGenerator_nonpos_of_nonpos_of_eq_zero_ball`: sign of the nonlocal
   generator on nonpositive bounded functions vanishing on a ball around $x$.
2. `ProbabilityTheory.barrier_domain_and_green`: unified Dirichlet-domain membership, continuity,
   integrability, and Green's identity for localized two-power tangent barriers.
3. `ProbabilityTheory.nonlocalGenerator_barrier_decomp`: four-term linearity of the nonlocal
   generator modulo additive constants.
-/

@[expose] public section

open MeasureTheory Set Filter Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

section BarrierUtilities

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- If a bounded measurable function $d \le 0$ vanishes identically on $B(x, \delta)$
($\delta \in (0, 1]$), then both generator integrands at $x$ are integrable and
$(\mathcal{L} d)(x) \le 0$. -/
theorem nonlocalGenerator_nonpos_of_nonpos_of_eq_zero_ball
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u)
    {M₀ δ : ℝ} (hM₀ : 0 ≤ M₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)}
    (hu_bdd : ∀ y, |u y| ≤ M₀) (hu_np : ∀ y, u y ≤ 0)
    (hu_zero : ∀ y ∈ Metric.ball x δ, u y = 0) :
    Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
        (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) volume ∧
      Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
        (u (x + h) - u x) * (κ x (x + h) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖h‖) volume ∧
      nonlocalGenerator β α ψ κ u x ≤ 0 := by
  obtain ⟨_, _, htail⟩ := nonlocalGenerator_tail_bound_of_eq_zero_ball hadm
  obtain ⟨hi₀, hi₁, _⟩ := htail hu_meas hM₀ hδ hδ1 hu_bdd hu_zero
  refine ⟨hi₀, hi₁, ?_⟩
  have hψ := hadm.hasTemperingProfile
  obtain ⟨_, _, _, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  obtain ⟨_, _, hcompl⟩ := radialProfile_compl_ball_bound hadm
  have hux : u x = 0 := hu_zero x (Metric.mem_ball_self hδ)
  have hj_meas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖h‖) :=
    (measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable
  have hj_nn : ∀ h : EuclideanSpace ℝ (Fin d),
      0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
    fun h ↦ stableLikeRadialProfile_nonneg d α hψ ‖h‖
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    u (x + h) * stableLikeRadialProfile β d α ψ ‖h‖
  have hF_meas : Measurable F :=
    (hu_meas.comp (measurable_const.add measurable_id)).mul hj_meas
  have hF_int : Integrable F volume := by
    have hdom_on := (hcompl hδ).1.const_mul M₀
    have hdom : Integrable (((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ).indicator
        (fun h ↦ M₀ * stableLikeRadialProfile β d α ψ ‖h‖)) volume :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet.compl).mpr hdom_on
    refine hdom.mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    dsimp only [F]
    by_cases hh : h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ
    · have hmem : x + h ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        simpa [Metric.mem_ball, dist_zero_right] using hh
      rw [hu_zero (x + h) hmem, zero_mul, norm_zero,
        Set.indicator_of_notMem (by simp [hh])]
    · rw [Set.indicator_of_mem hh, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj_nn h)]
      exact mul_le_mul_of_nonneg_right (hu_bdd (x + h)) (hj_nn h)
  have hF_neg_int : Integrable (fun h ↦ F (-h)) volume := hF_int.comp_neg
  have hF_neg_eq : ∫ h, F (-h) = ∫ h, F h := integral_neg_eq_self F volume
  have hterm1 : (1 / 2 : ℝ) * κ x x * ∫ h, (u (x + h) + u (x - h) - 2 * u x) *
      stableLikeRadialProfile β d α ψ ‖h‖ =
      ∫ h, κ x x * F h := by
    have hcongr : ∫ h, (u (x + h) + u (x - h) - 2 * u x) *
        stableLikeRadialProfile β d α ψ ‖h‖ = ∫ h, (F h + F (-h)) := by
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
      dsimp only [F]
      rw [hux, norm_neg, show x + -h = x - h by abel]
      ring
    rw [hcongr, integral_add hF_int hF_neg_int, hF_neg_eq]
    have h2 :
        (1 / 2 : ℝ) * κ x x * ((∫ h, F h) + (∫ h, F h)) = κ x x * ∫ h, F h := by ring
    rw [h2, ← integral_const_mul]
  rw [nonlocalGenerator_def, hterm1, ← integral_add (hF_int.const_mul (κ x x)) hi₁]
  refine integral_nonpos fun h ↦ ?_
  dsimp only [F]
  rw [hux, sub_zero]
  have heq : κ x x * (u (x + h) * stableLikeRadialProfile β d α ψ ‖h‖) +
      u (x + h) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖ =
      u (x + h) * (κ x (x + h) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
  rw [heq]
  exact mul_nonpos_of_nonpos_of_nonneg (hu_np (x + h))
    (mul_nonneg (hκ.nonneg x (x + h)) (hj_nn h))

/-- Product of two bounded globally Lipschitz real-valued functions is globally Lipschitz. -/
private lemma lipschitzWith_mul_of_bounded {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {K₁ K₂ : ℝ≥0} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_lip : LipschitzWith K₁ f) (hg_lip : LipschitzWith K₂ g)
    (hf_bd : ∀ x, |f x| ≤ M₁) (hg_bd : ∀ x, |g x| ≤ M₂) :
    LipschitzWith (M₁ * K₂ + M₂ * K₁).toNNReal (fun x ↦ f x * g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hsplit : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [hsplit]
  have h1 := hf_lip.dist_le_mul x y
  have h2 := hg_lip.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2
  calc |f x * (g x - g y) + (f x - f y) * g y|
      ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ M₁ * ((K₂ : ℝ) * dist x y) + ((K₁ : ℝ) * dist x y) * M₂ :=
        add_le_add (mul_le_mul (hf_bd x) h2 (abs_nonneg _) hM₁)
          (mul_le_mul h1 (hg_bd y) (abs_nonneg _) (mul_nonneg K₁.coe_nonneg dist_nonneg))
    _ = (M₁ * (K₂ : ℝ) + M₂ * (K₁ : ℝ)) * dist x y := by ring

/-- Multiplying any function by a compactly supported function preserves compact support. -/
private lemma hasCompactSupport_mul_left {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (fun x ↦ f x * g x) :=
  hg.mono (fun x hx hgx ↦ hx (by simp [hgx]))

/-- Uniform local $C^2$ bound for `clampedTangentRpow` on any compact set $S$ strictly inside
$\{\delta_0 < s < H\}$. -/
private lemma exists_clampedTangentRpow_c2_on_compact {Q n : EuclideanSpace ℝ (Fin d)}
    {η Λ₀ ε σ δ₀ H q : ℝ} (hn : ‖n‖ = 1) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hΛ₀ : 0 ≤ Λ₀) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hσ : |σ| ≤ 1)
    (hδ₀ : 0 < δ₀) (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_cpt : IsCompact S)
    (hS : ∀ x ∈ S,
      δ₀ < tangentHeight Q n η Λ₀ ε σ x ∧ tangentHeight Q n η Λ₀ ε σ x < H) :
    ∃ M₂ ≥ (0 : ℝ), ∃ δ_c2 > (0 : ℝ),
      ∀ x ∈ S, ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ_c2 →
        |clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q (x + h) +
          clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q (x - h) -
          2 * clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q x| ≤ M₂ * ‖h‖ ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  have hs_cont : Continuous (tangentHeight Q n η Λ₀ ε σ) :=
    (lipschitzWith_tangentHeight (Q := Q) hn hη₀ hη₁ hΛ₀ hε₀ hε₁ hσ).continuous
  obtain ⟨z_min, hz_min_S, hmin⟩ := hS_cpt.exists_isMinOn hSne hs_cont.continuousOn
  obtain ⟨z_max, hz_max_S, hmax⟩ := hS_cpt.exists_isMaxOn hSne hs_cont.continuousOn
  set r_m : ℝ := min (tangentHeight Q n η Λ₀ ε σ z_min - δ₀)
    (H - tangentHeight Q n η Λ₀ ε σ z_max)
  have hrm : 0 < r_m :=
    lt_min (sub_pos.mpr (hS z_min hz_min_S).1) (sub_pos.mpr (hS z_max hz_max_S).2)
  have hrm1 : r_m ≤ tangentHeight Q n η Λ₀ ε σ z_min - δ₀ := min_le_left _ _
  have hrm2 : r_m ≤ H - tangentHeight Q n η Λ₀ ε σ z_max := min_le_right _ _
  refine clampedTangentRpow_local_c2 hn hη₀ hη₁ hΛ₀ hε₀ hε₁ hσ hδ₀ hrm hq₀ hq₁
    fun x hx ↦ ?_
  have hlo :
      tangentHeight Q n η Λ₀ ε σ z_min ≤ tangentHeight Q n η Λ₀ ε σ x := hmin hx
  have hhi :
      tangentHeight Q n η Λ₀ ε σ x ≤ tangentHeight Q n η Λ₀ ε σ z_max := hmax hx
  exact ⟨by linarith, by linarith⟩

/-- Unified Dirichlet-domain membership, continuity, and Green's identity for localized
two-power tangent barriers
$$w(z) = c_{\mathrm{sc}}\bigl(a_1 u_1(z) + a_2 u_2(z) - c_0\bigr)\chi_{\mathrm{far}}(z) +
  c_{\mathrm{b}}\bigl(1 - \chi_{\mathrm{bump}}(z)\bigr)$$
tested against any $\varphi \in C_c^{\mathrm{Lip}}(W)$ on an open set $W \subseteq
\{\delta_0 < s < H\} \cap B(Q, R_{\mathrm{far}} / 2)$. -/
theorem barrier_domain_and_green (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {Q n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {η Λ₀ ε σ δ₀ H q₁ q₂ R_far r_bump c_sc a₁ a₂ c₀ c_b : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hΛ₀ : 0 ≤ Λ₀) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hσ : |σ| ≤ 1) (hδ₀ : 0 < δ₀) (hδH : δ₀ ≤ H)
    (hq₁₀ : 0 < q₁) (hq₁₁ : q₁ ≤ 1) (hq₂₀ : 0 < q₂) (hq₂₁ : q₂ ≤ 1)
    (hR_far : 0 < R_far) (hr_bump : 0 < r_bump)
    {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW_s : ∀ z ∈ W,
      δ₀ < tangentHeight Q n η Λ₀ ε σ z ∧ tangentHeight Q n η Λ₀ ε σ z < H)
    (hW_far : W ⊆ Metric.ball Q (R_far / 2)) :
    let u₁ := clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q₁
    let u₂ := clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q₂
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      c_sc * (a₁ * u₁ z + a₂ * u₂ z - c₀) * unitQuinticBump Q R_far z +
        c_b * (1 - unitQuinticBump Q r_bump z)
    w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      Continuous w ∧
      ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
        HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ →
        IntegrableOn (fun z ↦ φ z * nonlocalGenerator β α ψ κ w z) W volume ∧
          (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ =
            -∫ z in W, φ z * nonlocalGenerator β α ψ κ w z := by
  intro u₁ u₂ w
  have hH_pos : 0 < H := hδ₀.trans_le hδH
  obtain ⟨hu₁_val, hu₁_lip, _⟩ := clampedTangentRpow_bounds (Q := Q) (σ := σ)
    hn hη₀ hη₁ hΛ₀ hε₀ hε₁ hσ hδ₀ hδH hq₁₀ hq₁₁
  obtain ⟨hu₂_val, hu₂_lip, _⟩ := clampedTangentRpow_bounds (Q := Q) (σ := σ)
    hn hη₀ hη₁ hΛ₀ hε₀ hε₁ hσ hδ₀ hδH hq₂₀ hq₂₁
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ c_sc * (a₁ * u₁ z + a₂ * u₂ z - c₀)
  set M_g : ℝ := |c_sc| * (|a₁| * H ^ q₁ + |a₂| * H ^ q₂ + |c₀|)
  have hMg_nn : 0 ≤ M_g := by positivity
  have hg_bd : ∀ z, |g z| ≤ M_g := fun z ↦ by
    dsimp only [g, M_g]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : |a₁ * u₁ z + a₂ * u₂ z - c₀| ≤
        |a₁| * |u₁ z| + |a₂| * |u₂ z| + |c₀| := by
      have ha := abs_sub (a₁ * u₁ z + a₂ * u₂ z) c₀
      have hb := abs_add_le (a₁ * u₁ z) (a₂ * u₂ z)
      rw [abs_mul, abs_mul] at hb; linarith
    have hu1 : |u₁ z| ≤ H ^ q₁ := by
      rw [abs_of_nonneg (hu₁_val z).1]; exact (hu₁_val z).2
    have hu2 : |u₂ z| ≤ H ^ q₂ := by
      rw [abs_of_nonneg (hu₂_val z).1]; exact (hu₂_val z).2
    have hm1 := mul_le_mul_of_nonneg_left hu1 (abs_nonneg a₁)
    have hm2 := mul_le_mul_of_nonneg_left hu2 (abs_nonneg a₂)
    linarith
  set K₁_r : ℝ := q₁ * δ₀ ^ (q₁ - 1) * (1 + 4 * Λ₀)
  set K₂_r : ℝ := q₂ * δ₀ ^ (q₂ - 1) * (1 + 4 * Λ₀)
  set K_g : ℝ := |c_sc| * (|a₁| * K₁_r + |a₂| * K₂_r)
  have hKg_nn : 0 ≤ K_g := by positivity
  have hg_lip : LipschitzWith K_g.toNNReal g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ hKg_nn]
    dsimp only [g]
    have hrew : c_sc * (a₁ * u₁ x + a₂ * u₂ x - c₀) -
          c_sc * (a₁ * u₁ y + a₂ * u₂ y - c₀) =
        c_sc * (a₁ * (u₁ x - u₁ y) + a₂ * (u₂ x - u₂ y)) := by ring
    rw [hrew, abs_mul]
    have h1 := hu₁_lip.dist_le_mul x y
    have h2 := hu₂_lip.dist_le_mul x y
    rw [Real.dist_eq, Real.coe_toNNReal K₁_r (by positivity)] at h1
    rw [Real.dist_eq, Real.coe_toNNReal K₂_r (by positivity)] at h2
    have htri : |a₁ * (u₁ x - u₁ y) + a₂ * (u₂ x - u₂ y)| ≤
        |a₁| * (K₁_r * dist x y) + |a₂| * (K₂_r * dist x y) := by
      calc |a₁ * (u₁ x - u₁ y) + a₂ * (u₂ x - u₂ y)|
          ≤ |a₁| * |u₁ x - u₁ y| + |a₂| * |u₂ x - u₂ y| := by
            simpa [abs_mul] using abs_add_le (a₁ * (u₁ x - u₁ y)) (a₂ * (u₂ x - u₂ y))
        _ ≤ |a₁| * (K₁_r * dist x y) + |a₂| * (K₂_r * dist x y) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    calc |c_sc| * |a₁ * (u₁ x - u₁ y) + a₂ * (u₂ x - u₂ y)|
        ≤ |c_sc| * (|a₁| * (K₁_r * dist x y) + |a₂| * (K₂_r * dist x y)) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = K_g * dist x y := by dsimp only [K_g]; ring
  have hfar_lip := lipschitzWith_unitQuinticBump Q hR_far
  have hbmp_lip := lipschitzWith_unitQuinticBump Q hr_bump
  have hprod_lip := lipschitzWith_mul_of_bounded hMg_nn zero_le_one hg_lip hfar_lip
    hg_bd (abs_unitQuinticBump_le_one Q R_far)
  set K_w : ℝ := (M_g * (16 / R_far).toNNReal + 1 * K_g.toNNReal) + |c_b| * (16 / r_bump)
  have hKw_nn : 0 ≤ K_w := by positivity
  have hw_lip : LipschitzWith K_w.toNNReal w := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ hKw_nn]
    have hrew : w x - w y =
        (g x * unitQuinticBump Q R_far x - g y * unitQuinticBump Q R_far y) -
        c_b * (unitQuinticBump Q r_bump x - unitQuinticBump Q r_bump y) := by
      dsimp only [w, g]; ring
    rw [hrew]
    have h1 := hprod_lip.dist_le_mul x y
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h1
    have h2 := hbmp_lip.dist_le_mul x y
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h2
    calc |(g x * unitQuinticBump Q R_far x - g y * unitQuinticBump Q R_far y) -
            c_b * (unitQuinticBump Q r_bump x - unitQuinticBump Q r_bump y)|
        ≤ |g x * unitQuinticBump Q R_far x - g y * unitQuinticBump Q R_far y| +
            |c_b| * |unitQuinticBump Q r_bump x - unitQuinticBump Q r_bump y| := by
          simpa [abs_mul] using abs_sub
            (g x * unitQuinticBump Q R_far x - g y * unitQuinticBump Q R_far y)
            (c_b * (unitQuinticBump Q r_bump x - unitQuinticBump Q r_bump y))
      _ ≤ (M_g * ((16 / R_far).toNNReal : ℝ) + 1 * (K_g.toNNReal : ℝ)) * dist x y +
            |c_b| * ((16 / r_bump) * dist x y) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = K_w * dist x y := by dsimp only [K_w]; ring
  have hw_sub_supp : HasCompactSupport (fun z ↦ w z - c_b) := by
    have heq : (fun z ↦ w z - c_b) =
        fun z ↦ g z * unitQuinticBump Q R_far z + (-c_b) * unitQuinticBump Q r_bump z := by
      ext z; dsimp only [w, g]; ring
    rw [heq]
    exact (hasCompactSupport_mul_left (hasCompactSupport_unitQuinticBump Q hR_far)).add
      (hasCompactSupport_mul_left (hasCompactSupport_unitQuinticBump Q hr_bump))
  have hw_dom : w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_of_sub_const_lipschitz hadm hw_sub_supp hw_lip
  have hw_bd : ∀ z, |w z| ≤ M_g + |c_b| := fun z ↦ by
    dsimp only [w]
    have h1 : |g z * unitQuinticBump Q R_far z| ≤ M_g := by
      rw [abs_mul]
      exact (mul_le_mul (hg_bd z) (abs_unitQuinticBump_le_one Q R_far z)
        (abs_nonneg _) hMg_nn).trans_eq (mul_one _)
    have h2 : |c_b * (1 - unitQuinticBump Q r_bump z)| ≤ |c_b| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (unitQuinticBump_le_one Q r_bump z))]
      exact (mul_le_mul_of_nonneg_left
        (sub_le_self 1 (unitQuinticBump_nonneg Q r_bump z)) (abs_nonneg _)).trans_eq (mul_one _)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine ⟨hw_dom, hw_lip.continuous, fun {K} {φ} hφ_supp hφ_W hφ_lip ↦ ?_⟩
  have hφ_dom :=
    mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hφ_supp hφ_lip
  have hφ_int : Integrable φ volume :=
    hφ_lip.continuous.integrable_of_hasCompactSupport hφ_supp
  set S : Set (EuclideanSpace ℝ (Fin d)) := tsupport φ
  have hS_cpt : IsCompact S := hφ_supp
  obtain ⟨M₂₁, hM₂₁, δ₁, hδ₁, hc2₁⟩ := exists_clampedTangentRpow_c2_on_compact
    hn hη₀ hη₁ hΛ₀ hε₀ hε₁ hσ hδ₀ hq₁₀ hq₁₁ hS_cpt (fun z hz ↦ hW_s z (hφ_W hz))
  obtain ⟨M₂₂, hM₂₂, δ₂, hδ₂, hc2₂⟩ := exists_clampedTangentRpow_c2_on_compact
    hn hη₀ hη₁ hΛ₀ hε₀ hε₁ hσ hδ₀ hq₂₀ hq₂₁ hS_cpt (fun z hz ↦ hW_s z (hφ_W hz))
  -- Uniform distance from compact `S ⊆ B(Q, R_far / 2)` to `B(Q, R_far / 2)ᶜ`.
  have hδ_far_ex : ∃ δ_f > (0 : ℝ), ∀ z ∈ S, ∀ h : EuclideanSpace ℝ (Fin d),
      ‖h‖ < δ_f → unitQuinticBump Q R_far (z + h) = 1 := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · exact ⟨1, zero_lt_one, fun _ hz ↦ by simp [hSe] at hz⟩
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - Q‖) :=
      (continuous_id.sub continuous_const).norm
    obtain ⟨z₀, hz₀_S, hz₀_max⟩ := hS_cpt.exists_isMaxOn hSne hcont.continuousOn
    have hz₀_lt : ‖z₀ - Q‖ < R_far / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hW_far (hφ_W hz₀_S)
    refine ⟨R_far / 2 - ‖z₀ - Q‖, sub_pos.mpr hz₀_lt, fun z hz h hh ↦ ?_⟩
    refine unitQuinticBump_eq_one_of_norm_le hR_far ?_
    have hz_le : ‖z - Q‖ ≤ ‖z₀ - Q‖ := hz₀_max hz
    have hrew : z + h - Q = (z - Q) + h := by abel
    rw [hrew]
    exact (norm_add_le (z - Q) h).trans (by linarith)
  obtain ⟨δ_f, hδ_f, hfar1⟩ := hδ_far_ex
  set δ_loc : ℝ := min (min δ₁ δ₂) δ_f
  have hδ_loc : 0 < δ_loc := lt_min (lt_min hδ₁ hδ₂) hδ_f
  set M₂_w : ℝ := |c_sc| * (|a₁| * M₂₁ + |a₂| * M₂₂) + |c_b| * (1952 / r_bump ^ 2)
  have hM₂_w : 0 ≤ M₂_w := by positivity
  have hw_c2 : ∀ z ∈ S, ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ_loc →
      |w (z + h) + w (z - h) - 2 * w z| ≤ M₂_w * ‖h‖ ^ 2 := by
    intro z hz h hh
    have hh1 : ‖h‖ < δ₁ := (hh.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    have hh2 : ‖h‖ < δ₂ := (hh.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    have hhf : ‖h‖ < δ_f := hh.trans_le (min_le_right _ _)
    have hfp : unitQuinticBump Q R_far (z + h) = 1 := hfar1 z hz h hhf
    have hfm : unitQuinticBump Q R_far (z - h) = 1 := by
      simpa [sub_eq_add_neg] using hfar1 z hz (-h) (by rwa [norm_neg])
    have hf0 : unitQuinticBump Q R_far z = 1 := by
      simpa [add_zero] using hfar1 z hz 0 (by rw [norm_zero]; exact hδ_f)
    have hrew : w (z + h) + w (z - h) - 2 * w z =
        c_sc * (a₁ * (u₁ (z + h) + u₁ (z - h) - 2 * u₁ z) +
          a₂ * (u₂ (z + h) + u₂ (z - h) - 2 * u₂ z)) -
        c_b * (unitQuinticBump Q r_bump (z + h) + unitQuinticBump Q r_bump (z - h) -
          2 * unitQuinticBump Q r_bump z) := by
      dsimp only [w]; rw [hfp, hfm, hf0]; ring
    rw [hrew]
    have h1 := hc2₁ z hz h hh1
    have h2 := hc2₂ z hz h hh2
    have h3 := (unitQuinticBump_diff_bounds Q hr_bump z h).2
    have htri : |c_sc * (a₁ * (u₁ (z + h) + u₁ (z - h) - 2 * u₁ z) +
          a₂ * (u₂ (z + h) + u₂ (z - h) - 2 * u₂ z))| ≤
        |c_sc| * (|a₁| * M₂₁ + |a₂| * M₂₂) * ‖h‖ ^ 2 := by
      rw [abs_mul]
      have ha : |a₁ * (u₁ (z + h) + u₁ (z - h) - 2 * u₁ z) +
            a₂ * (u₂ (z + h) + u₂ (z - h) - 2 * u₂ z)| ≤
          (|a₁| * M₂₁ + |a₂| * M₂₂) * ‖h‖ ^ 2 := by
        calc _ ≤ |a₁| * |u₁ (z + h) + u₁ (z - h) - 2 * u₁ z| +
                |a₂| * |u₂ (z + h) + u₂ (z - h) - 2 * u₂ z| := by
              simpa [abs_mul] using abs_add_le
                (a₁ * (u₁ (z + h) + u₁ (z - h) - 2 * u₁ z))
                (a₂ * (u₂ (z + h) + u₂ (z - h) - 2 * u₂ z))
          _ ≤ |a₁| * (M₂₁ * ‖h‖ ^ 2) + |a₂| * (M₂₂ * ‖h‖ ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          _ = (|a₁| * M₂₁ + |a₂| * M₂₂) * ‖h‖ ^ 2 := by ring
      calc |c_sc| * |a₁ * (u₁ (z + h) + u₁ (z - h) - 2 * u₁ z) +
              a₂ * (u₂ (z + h) + u₂ (z - h) - 2 * u₂ z)|
          ≤ |c_sc| * ((|a₁| * M₂₁ + |a₂| * M₂₂) * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ha (abs_nonneg _)
        _ = |c_sc| * (|a₁| * M₂₁ + |a₂| * M₂₂) * ‖h‖ ^ 2 := by ring
    have htri2 : |c_b * (unitQuinticBump Q r_bump (z + h) + unitQuinticBump Q r_bump (z - h) -
          2 * unitQuinticBump Q r_bump z)| ≤ |c_b| * (1952 / r_bump ^ 2) * ‖h‖ ^ 2 := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    calc _ ≤ |c_sc * (a₁ * (u₁ (z + h) + u₁ (z - h) - 2 * u₁ z) +
              a₂ * (u₂ (z + h) + u₂ (z - h) - 2 * u₂ z))| +
            |c_b * (unitQuinticBump Q r_bump (z + h) + unitQuinticBump Q r_bump (z - h) -
              2 * unitQuinticBump Q r_bump z)| := abs_sub _ _
      _ ≤ |c_sc| * (|a₁| * M₂₁ + |a₂| * M₂₂) * ‖h‖ ^ 2 +
            |c_b| * (1952 / r_bump ^ 2) * ‖h‖ ^ 2 := add_le_add htri htri2
      _ = M₂_w * ‖h‖ ^ 2 := by dsimp only [M₂_w]; ring
  have hw_lip_loc : ∀ z ∈ S, ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ_loc →
      |w (z + h) - w z| ≤ K_w * ‖h‖ := fun z _ h _ ↦ by
    have hd := hw_lip.dist_le_mul (z + h) z
    simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K_w hKw_nn] using hd
  have hint_prod : IntegrableOn (fun z ↦ φ z * nonlocalGenerator β α ψ κ w z) W volume := by
    obtain ⟨L₃, L₄, ρ, hκ⟩ :=
      (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
    obtain ⟨C₂, _, Cρ, _, Ctail, _, hgb⟩ := nonlocalGenerator_integrable_and_bound hadm hκ
    have hLw_meas : Measurable (nonlocalGenerator β α ψ κ w) := by
      have heq : nonlocalGenerator β α ψ κ w = fun z ↦
          (1 / 2 : ℝ) * κ z z * (∫ v, (w (z + v) + w (z - v) - 2 * w z) *
            stableLikeRadialProfile β d α ψ ‖v‖) +
          (∫ v, (w (z + v) - w z) * (κ z (z + v) - κ z z) *
            stableLikeRadialProfile β d α ψ ‖v‖) := by
        ext z; exact nonlocalGenerator_def β α ψ κ w z
      rw [heq]
      have hw_m := hw_lip.continuous.measurable
      have hκ_m : Measurable (Function.uncurry κ) := hκ.2.2.2.1
      have hj_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦
          stableLikeRadialProfile β d α ψ ‖v‖) :=
        (measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
          continuous_norm.measurable
      have hm1 : Measurable (Function.uncurry (fun z v : EuclideanSpace ℝ (Fin d) ↦
          (w (z + v) + w (z - v) - 2 * w z) * stableLikeRadialProfile β d α ψ ‖v‖)) :=
        (((hw_m.comp (measurable_fst.add measurable_snd)).add
          (hw_m.comp (measurable_fst.sub measurable_snd))).sub
          (measurable_const.mul (hw_m.comp measurable_fst))).mul (hj_m.comp measurable_snd)
      have hm2 : Measurable (Function.uncurry (fun z v : EuclideanSpace ℝ (Fin d) ↦
          (w (z + v) - w z) * (κ z (z + v) - κ z z) *
            stableLikeRadialProfile β d α ψ ‖v‖)) :=
        (((hw_m.comp (measurable_fst.add measurable_snd)).sub
          (hw_m.comp measurable_fst)).mul
          ((hκ_m.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).sub
            (hκ_m.comp (measurable_fst.prodMk measurable_fst)))).mul (hj_m.comp measurable_snd)
      exact ((measurable_const.mul (hκ_m.comp (measurable_id.prodMk measurable_id))).mul
        hm1.stronglyMeasurable.integral_prod_right.measurable).add
        hm2.stronglyMeasurable.integral_prod_right.measurable
    obtain ⟨Mφ, hMφ⟩ := hS_cpt.exists_bound_of_continuousOn hφ_lip.continuous.continuousOn
    set δ_int : ℝ := min δ_loc 1
    have hδ_int : 0 < δ_int := lt_min hδ_loc zero_lt_one
    set B_gen : ℝ := (1 / 2 : ℝ) * L₃ * (M₂_w * C₂ * δ_int ^ (2 - α) +
        4 * (M_g + |c_b|) * Ctail * δ_int ^ (-α)) +
      (K_w * L₄ * Cρ * δ_int ^ (1 + ρ - α) +
        4 * (M_g + |c_b|) * L₃ * Ctail * δ_int ^ (-α))
    have hdom : Integrable (S.indicator (fun _ ↦ max Mφ 0 * max B_gen 0)) volume :=
      (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr
        (integrableOn_const hS_cpt.measure_lt_top.ne)
    have hprod_meas : Measurable (fun z ↦ φ z * nonlocalGenerator β α ψ κ w z) :=
      hφ_lip.continuous.measurable.mul hLw_meas
    refine (hdom.mono' hprod_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)).integrableOn
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS, Real.norm_eq_abs, abs_mul]
      have h1a : |φ z| ≤ Mφ := by simpa [Real.norm_eq_abs] using hMφ z hzS
      have h1 : |φ z| ≤ max Mφ 0 := h1a.trans (le_max_left _ _)
      have h2 : |nonlocalGenerator β α ψ κ w z| ≤ max B_gen 0 :=
        ((hgb hw_lip.continuous.measurable (by positivity) hKw_nn hM₂_w hδ_int (min_le_right _ _)
          (x := z) hw_bd (fun h hh ↦ hw_lip_loc z hzS h (hh.trans_le (min_le_left _ _)))
          (fun h hh ↦ hw_c2 z hzS h (hh.trans_le (min_le_left _ _)))).2.2).trans
          (le_max_left _ _)
      exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
    · rw [Set.indicator_of_notMem hzS, image_eq_zero_of_notMem_tsupport hzS, zero_mul, norm_zero]
  refine ⟨hint_prod, ?_⟩
  have hgreen := half_dirichletForm_eq_neg_integral_nonlocalGenerator hadm hw_dom hφ_dom hφ_int
    (S := S) (fun z hz ↦ image_eq_zero_of_notMem_tsupport hz)
    (by positivity) hKw_nn hM₂_w hδ_loc hw_bd hw_lip_loc hw_c2
  rw [hgreen]
  congr 1
  rw [← setIntegral_univ]
  exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
    (subset_univ W) (ae_of_all _ fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hS ↦ hz.2 (hφ_W hS)), zero_mul])

/-- Pointwise linear-combination identity for `nonlocalGenerator` on a four-term barrier
decomposition plus an additive constant. -/
theorem nonlocalGenerator_barrier_decomp
    {u₁ u₂ u₃ u₄ : EuclideanSpace ℝ (Fin d) → ℝ} {c₁ c₂ c₃ c₄ c₀ : ℝ}
    {z : EuclideanSpace ℝ (Fin d)}
    (hu₁_0 : Integrable (fun v ↦ (u₁ (z + v) + u₁ (z - v) - 2 * u₁ z) *
        stableLikeRadialProfile β d α ψ ‖v‖) volume)
    (hu₁_1 : Integrable (fun v ↦ (u₁ (z + v) - u₁ z) * (κ z (z + v) - κ z z) *
        stableLikeRadialProfile β d α ψ ‖v‖) volume)
    (hu₂_0 : Integrable (fun v ↦ (u₂ (z + v) + u₂ (z - v) - 2 * u₂ z) *
        stableLikeRadialProfile β d α ψ ‖v‖) volume)
    (hu₂_1 : Integrable (fun v ↦ (u₂ (z + v) - u₂ z) * (κ z (z + v) - κ z z) *
        stableLikeRadialProfile β d α ψ ‖v‖) volume)
    (hu₃_0 : Integrable (fun v ↦ (u₃ (z + v) + u₃ (z - v) - 2 * u₃ z) *
        stableLikeRadialProfile β d α ψ ‖v‖) volume)
    (hu₃_1 : Integrable (fun v ↦ (u₃ (z + v) - u₃ z) * (κ z (z + v) - κ z z) *
        stableLikeRadialProfile β d α ψ ‖v‖) volume)
    (hu₄_0 : Integrable (fun v ↦ (u₄ (z + v) + u₄ (z - v) - 2 * u₄ z) *
        stableLikeRadialProfile β d α ψ ‖v‖) volume)
    (hu₄_1 : Integrable (fun v ↦ (u₄ (z + v) - u₄ z) * (κ z (z + v) - κ z z) *
        stableLikeRadialProfile β d α ψ ‖v‖) volume) :
    nonlocalGenerator β α ψ κ
        (fun y ↦ c₁ * u₁ y + c₂ * u₂ y + c₃ * u₃ y + c₄ * u₄ y + c₀) z =
      c₁ * nonlocalGenerator β α ψ κ u₁ z + c₂ * nonlocalGenerator β α ψ κ u₂ z +
        c₃ * nonlocalGenerator β α ψ κ u₃ z +
        c₄ * nonlocalGenerator β α ψ κ u₄ z := by
  simp only [nonlocalGenerator_def]
  let f₁ := fun v ↦ c₁ * ((u₁ (z + v) + u₁ (z - v) - 2 * u₁ z) *
    stableLikeRadialProfile β d α ψ ‖v‖)
  let f₂ := fun v ↦ c₂ * ((u₂ (z + v) + u₂ (z - v) - 2 * u₂ z) *
    stableLikeRadialProfile β d α ψ ‖v‖)
  let f₃ := fun v ↦ c₃ * ((u₃ (z + v) + u₃ (z - v) - 2 * u₃ z) *
    stableLikeRadialProfile β d α ψ ‖v‖)
  let f₄ := fun v ↦ c₄ * ((u₄ (z + v) + u₄ (z - v) - 2 * u₄ z) *
    stableLikeRadialProfile β d α ψ ‖v‖)
  let g₁ := fun v ↦ c₁ * ((u₁ (z + v) - u₁ z) * (κ z (z + v) - κ z z) *
    stableLikeRadialProfile β d α ψ ‖v‖)
  let g₂ := fun v ↦ c₂ * ((u₂ (z + v) - u₂ z) * (κ z (z + v) - κ z z) *
    stableLikeRadialProfile β d α ψ ‖v‖)
  let g₃ := fun v ↦ c₃ * ((u₃ (z + v) - u₃ z) * (κ z (z + v) - κ z z) *
    stableLikeRadialProfile β d α ψ ‖v‖)
  let g₄ := fun v ↦ c₄ * ((u₄ (z + v) - u₄ z) * (κ z (z + v) - κ z z) *
    stableLikeRadialProfile β d α ψ ‖v‖)
  have hf12 : Integrable (fun v ↦ f₁ v + f₂ v) volume :=
    (hu₁_0.const_mul c₁).add (hu₂_0.const_mul c₂)
  have hf123 : Integrable (fun v ↦ (f₁ v + f₂ v) + f₃ v) volume :=
    hf12.add (hu₃_0.const_mul c₃)
  have hg12 : Integrable (fun v ↦ g₁ v + g₂ v) volume :=
    (hu₁_1.const_mul c₁).add (hu₂_1.const_mul c₂)
  have hg123 : Integrable (fun v ↦ (g₁ v + g₂ v) + g₃ v) volume :=
    hg12.add (hu₃_1.const_mul c₃)
  have hrew0 : (fun v ↦
        ((c₁ * u₁ (z + v) + c₂ * u₂ (z + v) + c₃ * u₃ (z + v) +
            c₄ * u₄ (z + v) + c₀) +
         (c₁ * u₁ (z - v) + c₂ * u₂ (z - v) + c₃ * u₃ (z - v) +
            c₄ * u₄ (z - v) + c₀) -
         2 * (c₁ * u₁ z + c₂ * u₂ z + c₃ * u₃ z + c₄ * u₄ z + c₀)) *
        stableLikeRadialProfile β d α ψ ‖v‖) =
      fun v ↦ ((f₁ v + f₂ v) + f₃ v) + f₄ v := by
    ext v; dsimp only [f₁, f₂, f₃, f₄]; ring
  have hrew1 : (fun v ↦
        ((c₁ * u₁ (z + v) + c₂ * u₂ (z + v) + c₃ * u₃ (z + v) +
            c₄ * u₄ (z + v) + c₀) -
         (c₁ * u₁ z + c₂ * u₂ z + c₃ * u₃ z + c₄ * u₄ z + c₀)) *
        (κ z (z + v) - κ z z) * stableLikeRadialProfile β d α ψ ‖v‖) =
      fun v ↦ ((g₁ v + g₂ v) + g₃ v) + g₄ v := by
    ext v; dsimp only [g₁, g₂, g₃, g₄]; ring
  rw [hrew0, hrew1,
    integral_add hf123 (hu₄_0.const_mul c₄), integral_add hf12 (hu₃_0.const_mul c₃),
    integral_add (hu₁_0.const_mul c₁) (hu₂_0.const_mul c₂),
    integral_add hg123 (hu₄_1.const_mul c₄), integral_add hg12 (hu₃_1.const_mul c₃),
    integral_add (hu₁_1.const_mul c₁) (hu₂_1.const_mul c₂)]
  simp only [integral_const_mul]
  ring

end BarrierUtilities

end ProbabilityTheory
