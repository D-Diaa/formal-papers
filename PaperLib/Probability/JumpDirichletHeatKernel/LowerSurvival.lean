module

public import PaperLib.Probability.JumpDirichletHeatKernel.BarrierGreen
public import PaperLib.Probability.JumpDirichletHeatKernel.WholeSpaceLower
public import PaperLib.Probability.JumpDirichletHeatKernel.WholeSpaceDiag
public import PaperLib.Probability.JumpDirichletHeatKernel.SpectralEigenvalue

/-!
# Lower Boundary Survival Estimates on Uniform $C^{1,\eta}$ Open Sets

Combines the uniform small-time ball survival lower bound (`BallSurvival`), fixed-radius killed-ball
interior lower bounds (`WholeSpaceLower`), the $C^{1,\eta}$ tangent-barrier generator asymptotics
(`TangentBarrier`), the unified barrier Green's identity (`BarrierGreen`), and the lower elliptic
barrier comparison principle (`EllipticComparison`) to prove the sharp small-time Dirichlet boundary
survival lower bound on uniform $C^{1,\eta}$ open sets ($\alpha / 2 < \eta \le 1$):

1. `exists_ball_survivalProb_lower_Ioc`: uniform interior survival lower bound on any ball of
   radius $r_c h(t)$ inside an open set $U$ for all $s \in [t, 2t]$ and $t \in (0, T]$.
2. `exists_c1Holder_lower_barrier`: explicit localized subharmonic barrier package `(U, W, w)` near
   any boundary point of a uniform $C^{1,\eta}$ open set.
3. `exists_c1Holder_survivalProb_lower`: uniform small-time lower bound
   $c\,(1 \wedge \delta_D(x) / t^{1/\alpha})^{\alpha / 2} \le P_t^D 1(x)$.
-/

@[expose] public section

open MeasureTheory Set Filter Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Uniform Interior Ball Survival Lower Bound on $(0, T]$ -/

section BallSurvivalIoc

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Uniform interior ball survival lower bound across all scales $t \in (0, T]$**:
given $r_c, h_0 \in (0, 1]$ and $T > 0$, there exist $c_0 > 0$ and $c_{\mathrm{cap}} > 0$ such
that for every $t \in (0, T]$ with scale $h = \min(h_0, (2t/c_0)^{1/\alpha} / r_c)$, every
$s \in [t, 2t]$, every open $U \subseteq \mathbb{R}^d$, and every $z \in \mathbb{R}^d$ with
$B(z, r_c h) \subseteq U$, we have $c_{\mathrm{cap}} \le P_s^U 1(z)$. -/
theorem exists_ball_survivalProb_lower_Ioc (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {r_c h₀ T : ℝ} (hrc_pos : 0 < r_c) (hrc_le1 : r_c ≤ 1)
    (hh₀_pos : 0 < h₀) (hh₀_le1 : h₀ ≤ 1) (hT_pos : 0 < T) :
    ∃ c₀ > (0 : ℝ), ∃ c_cap > (0 : ℝ), ∀ {t : ℝ}, t ∈ Ioc 0 T →
      let h : ℝ := min h₀ ((2 * t / c₀) ^ α⁻¹ / r_c)
      ∀ {s : ℝ}, s ∈ Icc t (2 * t) →
        ∀ {U : Set (EuclideanSpace ℝ (Fin d))}, IsOpen U →
          ∀ {z : EuclideanSpace ℝ (Fin d)}, Metric.ball z (r_c * h) ⊆ U →
            c_cap ≤ survivalProb (pD U) U s z volume := by
  have hα₀ : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨c₀, hc₀_pos, hball_surv⟩ := exists_uniform_ball_survival_lower hsys
  set r_max : ℝ := r_c * h₀
  have hrmax_pos : 0 < r_max := mul_pos hrc_pos hh₀_pos
  have hrmax_le1 : r_max ≤ 1 := by
    calc r_c * h₀ ≤ 1 * 1 := mul_le_mul hrc_le1 hh₀_le1 hh₀_pos.le zero_le_one
      _ = 1 := one_mul 1
  set t_lo : ℝ := min (c₀ * r_max ^ α / 2) (2 * T)
  have htlo_pos : 0 < t_lo := lt_min (by positivity) (by positivity)
  have htlo_le : t_lo ≤ 2 * T := min_le_right _ _
  obtain ⟨c_ball, hc_ball_pos, hball_ker⟩ :=
    exists_killed_ball_lower_Icc hsys hrmax_pos hrmax_le1 htlo_pos htlo_le
  set ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω_d := volume_real_unitBall_pos d
  set c_cap : ℝ := min (1 / 2 : ℝ) (c_ball * (r_max / 2) ^ d * ω_d)
  have hc_cap_pos : 0 < c_cap := lt_min (by norm_num) (by positivity)
  refine ⟨c₀, hc₀_pos, c_cap, hc_cap_pos, fun {t} ht ↦ ?_⟩
  intro h s hs U hU z hball_sub
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ T := ht.2
  have hs_pos : 0 < s := ht_pos.trans_le hs.1
  have hh_pos : 0 < h := lt_min hh₀_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _) hrc_pos)
  have hrh_pos : 0 < r_c * h := mul_pos hrc_pos hh_pos
  have hrh_le1 : r_c * h ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hrc_pos.le).trans hrmax_le1
  have hmono :
      survivalProb (pD (Metric.ball z (r_c * h))) (Metric.ball z (r_c * h)) s z volume ≤
        survivalProb (pD U) U s z volume :=
    hsys.killedFamily.isKilledSubMarkovFamily.survivalProb_mono_domain
      (Metric.isOpen_ball (x := z) (ε := r_c * h)) hU hball_sub hs_pos z
  rcases le_or_gt ((2 * t / c₀) ^ α⁻¹ / r_c) h₀ with hle | hlt
  · have hh_eq : h = (2 * t / c₀) ^ α⁻¹ / r_c := min_eq_right hle
    have hrh_eq : r_c * h = (2 * t / c₀) ^ α⁻¹ := by
      rw [hh_eq, mul_div_cancel₀ _ hrc_pos.ne']
    have hs_le : s ≤ c₀ * (min (r_c * h) 1) ^ α := by
      rw [min_eq_left hrh_le1, hrh_eq, ← Real.rpow_mul (by positivity),
        inv_mul_cancel₀ hα₀.ne', Real.rpow_one, mul_div_cancel₀ _ hc₀_pos.ne']
      exact hs.2
    have hhalf := hball_surv z hrh_pos ⟨hs_pos, hs_le⟩ z
      (Metric.mem_ball_self (half_pos hrh_pos))
    exact ((min_le_left _ _).trans hhalf).trans hmono
  · have hh_eq : h = h₀ := min_eq_left hlt.le
    have hrh_eq : r_c * h = r_max := by rw [hh_eq]
    have hpow_lt : r_max ^ α < 2 * t / c₀ := by
      have h1 : r_max < (2 * t / c₀) ^ α⁻¹ := by
        have := mul_lt_mul_of_pos_left hlt hrc_pos
        rwa [mul_div_cancel₀ _ hrc_pos.ne'] at this
      have h2 := Real.rpow_lt_rpow hrmax_pos.le h1 hα₀
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα₀.ne', Real.rpow_one] at h2
    have htlo_le_s : t_lo ≤ s := by
      have h1 : c₀ * r_max ^ α / 2 < t := by
        have := (lt_div_iff₀ hc₀_pos).mp hpow_lt
        linarith
      exact (min_le_left _ _).trans (h1.le.trans hs.1)
    have hs_Icc : s ∈ Icc t_lo (2 * T) := ⟨htlo_le_s, hs.2.trans (by linarith)⟩
    have hB_half_sub : Metric.ball z (r_max / 2) ⊆ Metric.ball z r_max :=
      Metric.ball_subset_ball (by linarith)
    have hB_half_sub_U : Metric.ball z (r_max / 2) ⊆ U :=
      hB_half_sub.trans (hrh_eq ▸ hball_sub)
    have hpU_int := (hsys.killedFamily.isSymmetricSubMarkovDensity hU).integrableOn hs_pos z
    have hpU_nn : ∀ y, 0 ≤ pD U s z y :=
      fun y ↦ (hsys.killedFamily.isSymmetricSubMarkovDensity hU).nonneg hs_pos z y
    have hset_le : ∫ y in Metric.ball z (r_max / 2), pD U s z y ≤
        survivalProb (pD U) U s z volume := by
      rw [survivalProb_apply]
      exact setIntegral_mono_set hpU_int (ae_of_all _ hpU_nn) hB_half_sub_U.eventuallySubset
    have hker_le : ∀ y ∈ Metric.ball z (r_max / 2), c_ball ≤ pD U s z y := fun y hy ↦ by
      have h1 := hball_ker z s hs_Icc z (Metric.mem_ball_self (half_pos hrmax_pos)) y hy
      have h2 := hsys.killedFamily.le_of_subset Metric.isOpen_ball hU
        (hrh_eq ▸ hball_sub) hs_pos z y
      exact h1.trans h2
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ c_ball)
        (Metric.ball z (r_max / 2)) volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hmono_int : ∫ _ in Metric.ball z (r_max / 2), c_ball ≤
        ∫ y in Metric.ball z (r_max / 2), pD U s z y :=
      setIntegral_mono_on hconst_int (hpU_int.mono_set hB_half_sub_U)
        Metric.isOpen_ball.measurableSet hker_le
    rw [setIntegral_const, smul_eq_mul,
      volume_real_ball_eq d z (half_pos hrmax_pos)] at hmono_int
    have hcap_le : c_cap ≤ (r_max / 2) ^ d * ω_d * c_ball := by
      have h1 : c_cap ≤ c_ball * (r_max / 2) ^ d * ω_d := min_le_right _ _
      linarith only [h1]
    exact hcap_le.trans (hmono_int.trans hset_le)

end BallSurvivalIoc

/-! ### 2. Subharmonic Lower Barrier and Small-Time Survival Lower Bound -/

section LowerBarrierAndSurvival

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pointwise subharmonicity ($\mathcal{L} w(z) \ge 0$) of the localized lower tangent barrier
$$w(y) = c_{\mathrm{sc}}\bigl(u_1(y) + A u_2(y) - c_0\bigr)\chi_{8 K_1 h}(y)
  - c_{\mathrm{cap}}\bigl(1 - \chi_{2 K_1 h}(y)\bigr)$$
with $\sigma = -1$, $A = h^{-\varepsilon_0}$, and
$c_{\mathrm{sc}} = (c_{\mathrm{cap}} / M_0)\,h^{-\alpha / 2}$. -/
private lemma lowerBarrier_generator_ge
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {Q n z : EuclideanSpace ℝ (Fin d)}
    {η Λ₀ ε δ₀ ε₀ C_err C_dr C_tail C_bump c_main M_cap M₀ K₁ h c_cap : ℝ}
    (hη_lo : α / 2 < η)
    (hε₀ : 0 < ε₀) (hε₀_p : α / 2 + ε₀ < α)
    (hC_err : 0 ≤ C_err) (hC_dr : 0 ≤ C_dr) (hC_bump : 0 ≤ C_bump)
    (hc_main : 0 < c_main) (hc_cap : 0 < c_cap)
    (hM_cap : 4 ≤ M_cap) (hM₀ : M₀ = M_cap ^ (α / 2) + M_cap ^ (α / 2 + ε₀))
    (hK₁ : 2 ≤ K₁) (hh_pos : 0 < h) (hMh : M_cap * h ≤ 1)
    (hδ₀_pos : 0 < δ₀)
    (hcap : C_err * M_cap ^ (α / 2 + ε₀ - α) ≤ (1 / 8 : ℝ) * c_main)
    (htail_K₁ : C_tail * K₁ ^ (-α) ≤ (1 / 8 : ℝ) * (c_main / M₀))
    (hbmp_K₁ : C_bump * K₁ ^ (-α) ≤ (1 / 8 : ℝ) * (c_main / M₀))
    (hh_e1 : C_err * h ^ ε₀ ≤ (1 / 8 : ℝ) * c_main)
    (hh_e2 : (2 * C_err + C_dr) * h ^ (α - (α / 2 + ε₀)) ≤ (1 / 8 : ℝ) * c_main)
    (hs_lo : δ₀ < tangentHeight Q n η Λ₀ ε (-1) z)
    (hs_hi : tangentHeight Q n η Λ₀ ε (-1) z ≤ h)
    (hu₁_gen :
      let s := tangentHeight Q n η Λ₀ ε (-1)
      let u₁ := clampedTangentRpow Q n η Λ₀ ε (-1) δ₀ (M_cap * h) (α / 2)
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (u₁ (z + v) + u₁ (z - v) - 2 * u₁ z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (u₁ (z + v) - u₁ z) * (κ z (z + v) - κ z z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        -(C_err * ((s z) ^ (α / 2 + η - α) + (s z) ^ (α / 2 + 2 * ε₀ - α) +
            (M_cap * h) ^ (α / 2 - α) + 1) + C_dr) ≤
          nonlocalGenerator β α ψ κ u₁ z)
    (hu₂_gen :
      let s := tangentHeight Q n η Λ₀ ε (-1)
      let u₂ := clampedTangentRpow Q n η Λ₀ ε (-1) δ₀ (M_cap * h) (α / 2 + ε₀)
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (u₂ (z + v) + u₂ (z - v) - 2 * u₂ z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (u₂ (z + v) - u₂ z) * (κ z (z + v) - κ z z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        c_main * (s z) ^ (α / 2 + ε₀ - α) -
          C_err * ((s z) ^ (α / 2 + ε₀ + η - α) + (s z) ^ (α / 2 + 2 * ε₀ - α) +
            (M_cap * h) ^ (α / 2 + ε₀ - α) + 1) - C_dr ≤
          nonlocalGenerator β α ψ κ u₂ z)
    (hd_far_gen :
      let u₁ := clampedTangentRpow Q n η Λ₀ ε (-1) δ₀ (M_cap * h) (α / 2)
      let u₂ := clampedTangentRpow Q n η Λ₀ ε (-1) δ₀ (M_cap * h) (α / 2 + ε₀)
      let A := h ^ (-ε₀)
      let c₀ := δ₀ ^ (α / 2) + A * δ₀ ^ (α / 2 + ε₀)
      let d_far : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
        (u₁ y + A * u₂ y - c₀) * (1 - unitQuinticBump Q (8 * K₁ * h) y)
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (d_far (z + v) + d_far (z - v) - 2 * d_far z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (d_far (z + v) - d_far z) * (κ z (z + v) - κ z z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        |nonlocalGenerator β α ψ κ d_far z| ≤
          C_tail * (M₀ * h ^ (α / 2)) * (K₁ * h) ^ (-α))
    (hbmp_gen :
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (unitQuinticBump Q (2 * K₁ * h) (z + v) +
            unitQuinticBump Q (2 * K₁ * h) (z - v) -
            2 * unitQuinticBump Q (2 * K₁ * h) z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (unitQuinticBump Q (2 * K₁ * h) (z + v) -
            unitQuinticBump Q (2 * K₁ * h) z) *
            (κ z (z + v) - κ z z) * stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        |nonlocalGenerator β α ψ κ (unitQuinticBump Q (2 * K₁ * h)) z| ≤
          C_bump * (2 * K₁ * h) ^ (-α)) :
    let u₁ := clampedTangentRpow Q n η Λ₀ ε (-1) δ₀ (M_cap * h) (α / 2)
    let u₂ := clampedTangentRpow Q n η Λ₀ ε (-1) δ₀ (M_cap * h) (α / 2 + ε₀)
    let A := h ^ (-ε₀)
    let c₀ := δ₀ ^ (α / 2) + A * δ₀ ^ (α / 2 + ε₀)
    let c_sc := (c_cap / M₀) * h ^ (-(α / 2))
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      c_sc * (1 * u₁ y + A * u₂ y - c₀) * unitQuinticBump Q (8 * K₁ * h) y +
        (-c_cap) * (1 - unitQuinticBump Q (2 * K₁ * h) y)
    0 ≤ nonlocalGenerator β α ψ κ w z := by
  intro u₁ u₂ A c₀ c_sc w
  have hα₀ : 0 < α := hadm.alpha_pos
  have hM_pos : 0 < M_cap := by linarith only [hM_cap]
  have hK₁_pos : 0 < K₁ := by linarith only [hK₁]
  have hh_le1 : h ≤ 1 := by nlinarith only [hMh, hM_cap, hh_pos]
  have hM₀_pos : 0 < M₀ := by rw [hM₀]; positivity
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hh_pos _
  have hc_sc_pos : 0 < c_sc := by dsimp only [c_sc]; positivity
  set s_z : ℝ := tangentHeight Q n η Λ₀ ε (-1) z
  have hs_pos : 0 < s_z := hδ₀_pos.trans hs_lo
  have hs_le1 : s_z ≤ 1 := hs_hi.trans hh_le1
  set p_exp : ℝ := α / 2 + ε₀
  have hp_sub_neg : p_exp - α < 0 := sub_neg.mpr hε₀_p
  have hsp_pos : 0 < s_z ^ (p_exp - α) := Real.rpow_pos_of_pos hs_pos _
  -- Rewrite `w` as a 4-term linear combination plus constant.
  let d_far : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (u₁ y + A * u₂ y - c₀) * (1 - unitQuinticBump Q (8 * K₁ * h) y)
  have hw_eq : w = fun y ↦
      c_sc * u₁ y + (c_sc * A) * u₂ y + (-c_sc) * d_far y +
        c_cap * unitQuinticBump Q (2 * K₁ * h) y + (-c_sc * c₀ - c_cap) := by
    ext y; dsimp only [w, d_far]; ring
  rw [hw_eq, nonlocalGenerator_barrier_decomp
    hu₁_gen.1 hu₁_gen.2.1 hu₂_gen.1 hu₂_gen.2.1
    hd_far_gen.1 hd_far_gen.2.1 hbmp_gen.1 hbmp_gen.2.1]
  -- Fundamental comparison `h^(-α/2) ≤ A * s_z^(p - α)`.
  have hhp_le_sp : h ^ (p_exp - α) ≤ s_z ^ (p_exp - α) :=
    Real.rpow_le_rpow_of_nonpos hs_pos hs_hi hp_sub_neg.le
  have hA_hp : A * h ^ (p_exp - α) = h ^ (-(α / 2)) := by
    dsimp only [A, p_exp]
    rw [← Real.rpow_add hh_pos]; congr 1; ring
  have hbase_le : h ^ (-(α / 2)) ≤ A * s_z ^ (p_exp - α) :=
    hA_hp.symm.trans_le (mul_le_mul_of_nonneg_left hhp_le_sp hA_pos.le)
  -- Auxiliary small-power bounds from `h ≤ 1` and `M_cap ≥ 4`.
  have hM_half : C_err * M_cap ^ (-(α / 2)) ≤ (1 / 8 : ℝ) * c_main := by
    have hpow : M_cap ^ (-(α / 2)) ≤ M_cap ^ (α / 2 + ε₀ - α) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hM_cap]) (by linarith only [hε₀])
    exact (mul_le_mul_of_nonneg_left hpow hC_err).trans hcap
  have hh_half : (2 * C_err + C_dr) * h ^ (α / 2) ≤ (1 / 8 : ℝ) * c_main := by
    have hpow : h ^ (α / 2) ≤ h ^ (α - (α / 2 + ε₀)) :=
      Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le1 (by linarith only [hε₀])
    exact (mul_le_mul_of_nonneg_left hpow (by linarith only [hC_err, hC_dr])).trans hh_e2
  have hh_2e : C_err * h ^ (2 * ε₀) ≤ (1 / 8 : ℝ) * c_main := by
    have hpow : h ^ (2 * ε₀) ≤ h ^ ε₀ :=
      Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le1 (by linarith only [hε₀])
    exact (mul_le_mul_of_nonneg_left hpow hC_err).trans hh_e1
  have hθ_split : s_z ^ (α / 2 + 2 * ε₀ - α) ≤ h ^ ε₀ * s_z ^ (p_exp - α) := by
    have heq : s_z ^ (α / 2 + 2 * ε₀ - α) = s_z ^ ε₀ * s_z ^ (p_exp - α) := by
      dsimp only [p_exp]; rw [← Real.rpow_add hs_pos]; congr 1; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs_pos.le hs_hi hε₀.le) hsp_pos.le
  -- Bound Term 1: `ℒ u₁ z ≥ -(3 / 8) * c_main * (A * s_z ^ (p_exp - α))`.
  have ht1 : -(3 / 8 : ℝ) * c_main * (A * s_z ^ (p_exp - α)) ≤
      nonlocalGenerator β α ψ κ u₁ z := by
    have ha : s_z ^ (α / 2 + η - α) ≤ 1 :=
      Real.rpow_le_one hs_pos.le hs_le1 (by linarith only [hη_lo])
    have hb : C_err * s_z ^ (α / 2 + 2 * ε₀ - α) ≤
        (1 / 8 : ℝ) * c_main * (A * s_z ^ (p_exp - α)) := by
      have hhe : h ^ ε₀ = h ^ (2 * ε₀) * A := by
        dsimp only [A]; rw [← Real.rpow_add hh_pos]; congr 1; ring
      calc C_err * s_z ^ (α / 2 + 2 * ε₀ - α)
          ≤ C_err * (h ^ ε₀ * s_z ^ (p_exp - α)) :=
            mul_le_mul_of_nonneg_left hθ_split hC_err
        _ = (C_err * h ^ (2 * ε₀)) * (A * s_z ^ (p_exp - α)) := by rw [hhe]; ring
        _ ≤ (1 / 8 : ℝ) * c_main * (A * s_z ^ (p_exp - α)) :=
            mul_le_mul_of_nonneg_right hh_2e (mul_pos hA_pos hsp_pos).le
    have hc : C_err * (M_cap * h) ^ (α / 2 - α) ≤
        (1 / 8 : ℝ) * c_main * (A * s_z ^ (p_exp - α)) := by
      have hrew : (M_cap * h) ^ (α / 2 - α) = M_cap ^ (-(α / 2)) * h ^ (-(α / 2)) := by
        rw [show α / 2 - α = -(α / 2) by ring, Real.mul_rpow hM_pos.le hh_pos.le]
      rw [hrew, ← mul_assoc]
      calc C_err * M_cap ^ (-(α / 2)) * h ^ (-(α / 2))
          ≤ ((1 / 8 : ℝ) * c_main) * h ^ (-(α / 2)) :=
            mul_le_mul_of_nonneg_right hM_half (Real.rpow_nonneg hh_pos.le _)
        _ ≤ ((1 / 8 : ℝ) * c_main) * (A * s_z ^ (p_exp - α)) :=
            mul_le_mul_of_nonneg_left hbase_le (by positivity)
    have hd : 2 * C_err + C_dr ≤ (1 / 8 : ℝ) * c_main * (A * s_z ^ (p_exp - α)) := by
      have hcancel : h ^ (α / 2) * h ^ (-(α / 2)) = 1 := by
        rw [← Real.rpow_add hh_pos, add_neg_cancel, Real.rpow_zero]
      calc 2 * C_err + C_dr
          = ((2 * C_err + C_dr) * h ^ (α / 2)) * h ^ (-(α / 2)) := by
            rw [mul_assoc, hcancel, mul_one]
        _ ≤ ((1 / 8 : ℝ) * c_main) * h ^ (-(α / 2)) :=
            mul_le_mul_of_nonneg_right hh_half (Real.rpow_nonneg hh_pos.le _)
        _ ≤ ((1 / 8 : ℝ) * c_main) * (A * s_z ^ (p_exp - α)) :=
            mul_le_mul_of_nonneg_left hbase_le (by positivity)
    have hsum : C_err * (s_z ^ (α / 2 + η - α) + s_z ^ (α / 2 + 2 * ε₀ - α) +
          (M_cap * h) ^ (α / 2 - α) + 1) + C_dr ≤
        (3 / 8 : ℝ) * c_main * (A * s_z ^ (p_exp - α)) := by
      have ha' : C_err * s_z ^ (α / 2 + η - α) ≤ C_err := by
        simpa using mul_le_mul_of_nonneg_left ha hC_err
      linarith only [ha', hb, hc, hd]
    linarith only [hu₁_gen.2.2, hsum]
  -- Bound Term 2: `ℒ u₂ z ≥ (5 / 8) * c_main * s_z ^ (p_exp - α)`.
  have ht2 : (5 / 8 : ℝ) * c_main * s_z ^ (p_exp - α) ≤
      nonlocalGenerator β α ψ κ u₂ z := by
    have ha : s_z ^ (α / 2 + ε₀ + η - α) ≤ 1 :=
      Real.rpow_le_one hs_pos.le hs_le1 (by linarith only [hη_lo, hε₀])
    have hb : C_err * s_z ^ (α / 2 + 2 * ε₀ - α) ≤
        (1 / 8 : ℝ) * c_main * s_z ^ (p_exp - α) := by
      calc C_err * s_z ^ (α / 2 + 2 * ε₀ - α)
          ≤ C_err * (h ^ ε₀ * s_z ^ (p_exp - α)) :=
            mul_le_mul_of_nonneg_left hθ_split hC_err
        _ = (C_err * h ^ ε₀) * s_z ^ (p_exp - α) := by ring
        _ ≤ (1 / 8 : ℝ) * c_main * s_z ^ (p_exp - α) :=
            mul_le_mul_of_nonneg_right hh_e1 hsp_pos.le
    have hc : C_err * (M_cap * h) ^ (α / 2 + ε₀ - α) ≤
        (1 / 8 : ℝ) * c_main * s_z ^ (p_exp - α) := by
      rw [Real.mul_rpow hM_pos.le hh_pos.le, ← mul_assoc]
      calc C_err * M_cap ^ (α / 2 + ε₀ - α) * h ^ (α / 2 + ε₀ - α)
          ≤ ((1 / 8 : ℝ) * c_main) * h ^ (p_exp - α) :=
            mul_le_mul_of_nonneg_right hcap (Real.rpow_nonneg hh_pos.le _)
        _ ≤ ((1 / 8 : ℝ) * c_main) * s_z ^ (p_exp - α) :=
            mul_le_mul_of_nonneg_left hhp_le_sp (by positivity)
    have hd : 2 * C_err + C_dr ≤ (1 / 8 : ℝ) * c_main * s_z ^ (p_exp - α) := by
      have hcancel : h ^ (α - (α / 2 + ε₀)) * h ^ (p_exp - α) = 1 := by
        dsimp only [p_exp]; rw [← Real.rpow_add hh_pos]; convert Real.rpow_zero h; ring
      calc 2 * C_err + C_dr
          = ((2 * C_err + C_dr) * h ^ (α - (α / 2 + ε₀))) * h ^ (p_exp - α) := by
            rw [mul_assoc, hcancel, mul_one]
        _ ≤ ((1 / 8 : ℝ) * c_main) * h ^ (p_exp - α) :=
            mul_le_mul_of_nonneg_right hh_e2 (Real.rpow_nonneg hh_pos.le _)
        _ ≤ ((1 / 8 : ℝ) * c_main) * s_z ^ (p_exp - α) :=
            mul_le_mul_of_nonneg_left hhp_le_sp (by positivity)
    have hsum : C_err * (s_z ^ (α / 2 + ε₀ + η - α) + s_z ^ (α / 2 + 2 * ε₀ - α) +
          (M_cap * h) ^ (α / 2 + ε₀ - α) + 1) + C_dr ≤
        (3 / 8 : ℝ) * c_main * s_z ^ (p_exp - α) := by
      have ha' : C_err * s_z ^ (α / 2 + ε₀ + η - α) ≤ C_err := by
        simpa using mul_le_mul_of_nonneg_left ha hC_err
      linarith only [ha', hb, hc, hd]
    linarith only [hu₂_gen.2.2, hsum]
  -- Combine Terms 1 and 2 into the positive main term `(1/4) * (c_cap * c_main / M₀) * h^(-α)`.
  have h12 : (1 / 4 : ℝ) * (c_cap * (c_main / M₀)) * h ^ (-α) ≤
      c_sc * nonlocalGenerator β α ψ κ u₁ z + (c_sc * A) * nonlocalGenerator β α ψ κ u₂ z := by
    have ht2A := mul_le_mul_of_nonneg_left ht2 hA_pos.le
    have hcomb : (1 / 4 : ℝ) * c_main * h ^ (-(α / 2)) ≤
        nonlocalGenerator β α ψ κ u₁ z + A * nonlocalGenerator β α ψ κ u₂ z := by
      have h1 : (1 / 4 : ℝ) * c_main * (A * s_z ^ (p_exp - α)) ≤
          nonlocalGenerator β α ψ κ u₁ z + A * nonlocalGenerator β α ψ κ u₂ z := by
        linarith only [ht1, ht2A]
      exact (mul_le_mul_of_nonneg_left hbase_le (by positivity)).trans h1
    have hmul := mul_le_mul_of_nonneg_left hcomb hc_sc_pos.le
    have hhh : h ^ (-(α / 2)) * h ^ (-(α / 2)) = h ^ (-α) := by
      rw [← Real.rpow_add hh_pos]; congr 1; ring
    have hlhs : c_sc * ((1 / 4 : ℝ) * c_main * h ^ (-(α / 2))) =
        (1 / 4 : ℝ) * (c_cap * (c_main / M₀)) * h ^ (-α) := by
      dsimp only [c_sc]
      calc (c_cap / M₀) * h ^ (-(α / 2)) * ((1 / 4 : ℝ) * c_main * h ^ (-(α / 2)))
          = (1 / 4 : ℝ) * (c_cap * (c_main / M₀)) * (h ^ (-(α / 2)) * h ^ (-(α / 2))) := by
            ring
        _ = (1 / 4 : ℝ) * (c_cap * (c_main / M₀)) * h ^ (-α) := by rw [hhh]
    linarith only [hmul, hlhs]
  -- Bound Term 3 (`-c_sc * ℒ d_far z`) and Term 4 (`c_cap * ℒ χ_side z`).
  have ht3 : -((1 / 8 : ℝ) * (c_cap * (c_main / M₀)) * h ^ (-α)) ≤
      (-c_sc) * nonlocalGenerator β α ψ κ d_far z := by
    have habs := (abs_le.mp hd_far_gen.2.2).2
    have hmul : -(c_sc * (C_tail * (M₀ * h ^ (α / 2)) * (K₁ * h) ^ (-α))) ≤
        (-c_sc) * nonlocalGenerator β α ψ κ d_far z := by
      nlinarith only [habs, hc_sc_pos]
    have hsimp : c_sc * (C_tail * (M₀ * h ^ (α / 2)) * (K₁ * h) ^ (-α)) =
        c_cap * (C_tail * K₁ ^ (-α)) * h ^ (-α) := by
      dsimp only [c_sc]
      have hhh : h ^ (-(α / 2)) * h ^ (α / 2) = 1 := by
        rw [← Real.rpow_add hh_pos, neg_add_cancel, Real.rpow_zero]
      rw [Real.mul_rpow hK₁_pos.le hh_pos.le]
      calc (c_cap / M₀) * h ^ (-(α / 2)) * (C_tail * (M₀ * h ^ (α / 2)) * (K₁ ^ (-α) * h ^ (-α)))
          = (c_cap * (M₀ / M₀)) * (h ^ (-(α / 2)) * h ^ (α / 2)) *
              (C_tail * K₁ ^ (-α)) * h ^ (-α) := by ring
        _ = c_cap * (C_tail * K₁ ^ (-α)) * h ^ (-α) := by
            rw [div_self hM₀_pos.ne', hhh]; ring
    have hbd : c_cap * (C_tail * K₁ ^ (-α)) * h ^ (-α) ≤
        (1 / 8 : ℝ) * (c_cap * (c_main / M₀)) * h ^ (-α) := by
      have h1 := mul_le_mul_of_nonneg_left htail_K₁ hc_cap.le
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hh_pos.le (-α))
      linarith only [h2]
    linarith only [hmul, hsimp, hbd]
  have ht4 : -((1 / 8 : ℝ) * (c_cap * (c_main / M₀)) * h ^ (-α)) ≤
      c_cap * nonlocalGenerator β α ψ κ (unitQuinticBump Q (2 * K₁ * h)) z := by
    have habs := (abs_le.mp hbmp_gen.2.2).1
    have h2le : (2 * K₁ * h) ^ (-α) ≤ K₁ ^ (-α) * h ^ (-α) := by
      rw [mul_assoc, Real.mul_rpow zero_le_two (mul_pos hK₁_pos hh_pos).le,
        Real.mul_rpow hK₁_pos.le hh_pos.le]
      have h2a : (2 : ℝ) ^ (-α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith only [hα₀])
      exact mul_le_of_le_one_left (by positivity) h2a
    have hbd : C_bump * (2 * K₁ * h) ^ (-α) ≤ (1 / 8 : ℝ) * (c_main / M₀) * h ^ (-α) := by
      calc C_bump * (2 * K₁ * h) ^ (-α)
          ≤ C_bump * (K₁ ^ (-α) * h ^ (-α)) := mul_le_mul_of_nonneg_left h2le hC_bump
        _ = (C_bump * K₁ ^ (-α)) * h ^ (-α) := by ring
        _ ≤ ((1 / 8 : ℝ) * (c_main / M₀)) * h ^ (-α) :=
            mul_le_mul_of_nonneg_right hbmp_K₁ (Real.rpow_nonneg hh_pos.le (-α))
    have hmul1 : -(c_cap * (C_bump * (2 * K₁ * h) ^ (-α))) ≤
        c_cap * nonlocalGenerator β α ψ κ (unitQuinticBump Q (2 * K₁ * h)) z := by
      nlinarith only [habs, hc_cap]
    have hmul2 := mul_le_mul_of_nonneg_left hbd hc_cap.le
    linarith only [hmul1, hmul2]
  linarith only [h12, ht3, ht4]

/-- Orthogonality of `tangentGraphGrad` to the unit normal `n`, yielding
$\|n - \nabla \psi_\varepsilon(v)\| \ge 1$. -/
private lemma one_le_norm_sub_tangentGraphGrad {η Λ₀ ε : ℝ}
    {n v : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hε : 0 < ε) :
    1 ≤ ‖n + (-1 : ℝ) • tangentGraphGrad η Λ₀ n ε v‖ := by
  have horth : ⟪tangentGraphGrad η Λ₀ n ε v, n⟫_ℝ = 0 := by
    have hd1 : HasFDerivAt (tangentGraph η Λ₀ n ε)
        (innerSL ℝ (tangentGraphGrad η Λ₀ n ε v)) (v + (0 : ℝ) • n) := by
      simpa using hasFDerivAt_tangentGraph (η := η) (Λ₀ := Λ₀) hn hε v
    have hlin : HasDerivAt (fun s : ℝ ↦ v + s • n) n 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const n |>.const_add v
    have hcomp := hd1.comp_hasDerivAt (0 : ℝ) hlin
    have hconst : (tangentGraph η Λ₀ n ε ∘ fun s : ℝ ↦ v + s • n) =
        fun _ ↦ tangentGraph η Λ₀ n ε v :=
      funext fun s ↦ tangentGraph_add_smul hn _ s
    rw [hconst] at hcomp
    simpa only [innerSL_apply_apply] using hcomp.unique (hasDerivAt_const (0 : ℝ) _)
  have hsq : ‖n + (-1 : ℝ) • tangentGraphGrad η Λ₀ n ε v‖ ^ 2 =
      1 + ‖tangentGraphGrad η Λ₀ n ε v‖ ^ 2 := by
    rw [neg_one_smul, ← sub_eq_add_neg, norm_sub_sq_real, hn, one_pow,
      real_inner_comm (tangentGraphGrad η Λ₀ n ε v) n, horth, mul_zero, sub_zero]
  nlinarith only [hsq, norm_nonneg (n + (-1 : ℝ) • tangentGraphGrad η Λ₀ n ε v),
    sq_nonneg ‖tangentGraphGrad η Λ₀ n ε v‖]

/-- **Localized Subharmonic Lower Barrier Package**: on every uniform $C^{1,\eta}$ open set $D$
with nonempty complement and every $x \in D$ with $\delta_D(x) < r_c h$ ($h \in (0, h_0]$,
$r_c = \mathrm{corkscrewConst}\,\Lambda_0$), there exist bounded open cylinders $W \subseteq U
\subseteq D$ with `HasLocalInwardTranslation` and a barrier $w \in \mathcal{F}(\mathbb{R}^d)$
satisfying $w \le c_{\mathrm{cap}}$, $w \le 0$ outside $U$, either $w \le 0$ or
$B(z, r_c h) \subseteq U$ on $U \setminus W$, $\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(w, \varphi)
\le 0$ for nonnegative $\varphi \in C_c^{\mathrm{Lip}}(W)$, and
$c_{\mathrm{cap}} c_{\mathrm{bar}} (\delta_D(x) / h)^{\alpha / 2} \le w(x)$. -/
theorem exists_c1Holder_lower_barrier (hd : 1 ≤ d)
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {η r₀ Λ₀ : ℝ} (hη_lo : α / 2 < η) (hη_hi : η ≤ 1)
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) :
    ∃ h₀ > (0 : ℝ), h₀ ≤ 1 ∧ ∃ c_bar > (0 : ℝ),
      ∀ {c_cap : ℝ}, 0 < c_cap →
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
      ∀ {h : ℝ}, h ∈ Ioc 0 h₀ →
      ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ D →
        boundaryDist D x < corkscrewConst Λ₀ * h →
        ∃ (U W : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
          HasLocalInwardTranslation U ∧ U ⊆ D ∧ Bornology.IsBounded U ∧
          HasLocalInwardTranslation W ∧ W ⊆ U ∧ x ∈ W ∧
          w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
          ContinuousOn w W ∧ (∀ z, w z ≤ c_cap) ∧ (∀ z, z ∉ U → w z ≤ 0) ∧
          (∀ z ∈ U \ W, w z ≤ 0 ∨ Metric.ball z (corkscrewConst Λ₀ * h) ⊆ U) ∧
          c_cap * c_bar * (boundaryDist D x / h) ^ (α / 2) ≤ w x ∧
          ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
            HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ →
            (∀ z, 0 ≤ φ z) →
            (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ ≤ 0 := by
  have hα₀ : 0 < α := hadm.alpha_pos
  have hα₂ : α < 2 := hadm.alpha_lt_two
  have hη₀ : 0 < η := (half_pos hα₀).trans hη_lo
  obtain ⟨L₃, _, _, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.1
  -- Step 1: Exponents `ε₀, p_exp = α/2 + ε₀, θ = α/2 + 2ε₀` and generator constants.
  set ε₀ : ℝ := (1 / 4 : ℝ) * min (α * η / 2) (min (α / 2) (1 - α / 2))
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    have h1 : 0 < α * η / 2 := by positivity
    have h2 : 0 < min (α / 2) (1 - α / 2) := lt_min (half_pos hα₀) (by linarith)
    positivity
  have hε₀_η : 2 * ε₀ ≤ α * η / 2 := by
    have h1 : ε₀ ≤ (1 / 4 : ℝ) * (α * η / 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    linarith
  have hε₀_α : 4 * ε₀ ≤ α / 2 := by
    have h1 : ε₀ ≤ (1 / 4 : ℝ) * (α / 2) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    linarith
  have hε₀_1 : 4 * ε₀ ≤ 1 - α / 2 := by
    have h1 : ε₀ ≤ (1 / 4 : ℝ) * (1 - α / 2) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
  set p_exp : ℝ := α / 2 + ε₀
  set θ : ℝ := α / 2 + 2 * ε₀
  have hp_lt_α : p_exp < α := by dsimp only [p_exp]; linarith
  have hp_lt_1 : p_exp < 1 := by dsimp only [p_exp]; linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt_α : θ < α := by dsimp only [θ]; linarith
  have hθ_le1 : θ ≤ (α / 2) * (1 + η) := by dsimp only [θ]; linarith
  have hθ_le2 : θ ≤ p_exp * (1 + η) :=
    hθ_le1.trans (by dsimp only [p_exp]; nlinarith only [hε₀_pos, hη₀])
  obtain ⟨C_e1, hCe1, C_d1, hCd1, hgen1⟩ := clampedTangentRpow_generator_approx hd hadm
    hη_lo hη_hi hΛ₀ le_rfl (by linarith) (by linarith) hθ_pos hθ_le1 hθ_lt_α
  obtain ⟨C_e2, hCe2, C_d2, hCd2, hgen2⟩ := clampedTangentRpow_generator_approx hd hadm
    hη_lo hη_hi hΛ₀ (by dsimp only [p_exp]; linarith) hp_lt_α hp_lt_1 hθ_pos hθ_le2 hθ_lt_α
  obtain ⟨C_tail, hCtail, htail_bd⟩ := nonlocalGenerator_tail_bound_of_eq_zero_ball hadm
  obtain ⟨C_bump, hCbump, hbmp_bd⟩ := exists_unitQuinticBump_generator_bound hadm
  set C_err : ℝ := (1 / 2 : ℝ) * L₃ * max C_e1 C_e2 + 1
  set C_dr : ℝ := max C_d1 C_d2 + 1
  have hC_err_pos : 0 < C_err := by
    have : 0 ≤ max C_e1 C_e2 := hCe1.trans (le_max_left _ _)
    positivity
  have hC_dr_pos : 0 < C_dr := by
    have : 0 ≤ max C_d1 C_d2 := hCd1.trans (le_max_left _ _)
    positivity
  have hCe1_le : (1 / 2 : ℝ) * L₃ * C_e1 ≤ C_err := by
    dsimp only [C_err]; nlinarith only [hL₃, le_max_left C_e1 C_e2]
  have hCe2_le : (1 / 2 : ℝ) * L₃ * C_e2 ≤ C_err := by
    dsimp only [C_err]; nlinarith only [hL₃, le_max_right C_e1 C_e2]
  have hCd1_le : C_d1 ≤ C_dr := by dsimp only [C_dr]; linarith only [le_max_left C_d1 C_d2]
  have hCd2_le : C_d2 ≤ C_dr := by dsimp only [C_dr]; linarith only [le_max_right C_d1 C_d2]
  set c_main : ℝ := (1 / 2 : ℝ) * L₃⁻¹ * sliceConst d α * oneDimFractionalConst α p_exp
  have hc_main_def : c_main = (1 / 2 : ℝ) * L₃⁻¹ * sliceConst d α *
      oneDimFractionalConst α (α / 2 + ε₀) := rfl
  have hc_main_pos : 0 < c_main := by
    have hsl := sliceConst_pos hd hα₀
    have h1d := oneDimFractionalConst_pos_of_half_lt hα₀ hα₂
      (by dsimp only [p_exp]; linarith only [hε₀_pos]) hp_lt_α
    positivity
  clear_value C_err C_dr c_main
  -- Step 2: Choose `M_cap ≥ 4`, `M₀`, `K₁ ≥ 2`, and `h₀ ∈ (0, 1]`.
  set M_cap : ℝ := max 4 ((8 * C_err / c_main) ^ (1 / (α - p_exp)))
  have hM_cap : 4 ≤ M_cap := le_max_left _ _
  have hM_pos : 0 < M_cap := by linarith only [hM_cap]
  have hcap : C_err * M_cap ^ (p_exp - α) ≤ (1 / 8 : ℝ) * c_main := by
    have hbase : 0 < 8 * C_err / c_main := by positivity
    have hM_ge : (8 * C_err / c_main) ^ (1 / (α - p_exp)) ≤ M_cap := le_max_right _ _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hM_ge
      (by linarith only [hp_lt_α] : 0 ≤ α - p_exp)
    rw [← Real.rpow_mul hbase.le,
      one_div_mul_cancel (by linarith only [hp_lt_α] : α - p_exp ≠ 0), Real.rpow_one] at hpow
    have h1 := (div_le_iff₀ hc_main_pos).mp hpow
    have hmul : M_cap ^ (p_exp - α) * M_cap ^ (α - p_exp) = 1 := by
      rw [← Real.rpow_add hM_pos, show p_exp - α + (α - p_exp) = 0 by ring, Real.rpow_zero]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hM_pos.le (p_exp - α))
    calc C_err * M_cap ^ (p_exp - α)
        = (1 / 8 : ℝ) * (M_cap ^ (p_exp - α) * (8 * C_err)) := by ring
      _ ≤ (1 / 8 : ℝ) * (M_cap ^ (p_exp - α) * (M_cap ^ (α - p_exp) * c_main)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (1 / 8 : ℝ) * c_main := by
          rw [← mul_assoc (M_cap ^ (p_exp - α)), hmul, one_mul]
  clear_value M_cap
  set M₀ : ℝ := M_cap ^ (α / 2) + M_cap ^ p_exp
  have hM₀_def : M₀ = M_cap ^ (α / 2) + M_cap ^ (α / 2 + ε₀) := rfl
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  clear_value M₀
  set C_tb : ℝ := max (max C_tail C_bump) 1
  have hCtb_pos : 0 < C_tb := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set K₁ : ℝ := max 2 ((8 * C_tb / (c_main / M₀)) ^ (1 / α))
  have hK₁ : 2 ≤ K₁ := le_max_left _ _
  have hK₁_pos : 0 < K₁ := by linarith only [hK₁]
  have htb_K₁ : C_tb * K₁ ^ (-α) ≤ (1 / 8 : ℝ) * (c_main / M₀) := by
    have hbase : 0 < 8 * C_tb / (c_main / M₀) := by positivity
    have hK_ge : (8 * C_tb / (c_main / M₀)) ^ (1 / α) ≤ K₁ := le_max_right _ _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hK_ge hα₀.le
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hα₀.ne', Real.rpow_one] at hpow
    have h1 := (div_le_iff₀ (by positivity : 0 < c_main / M₀)).mp hpow
    have hinv : K₁ ^ (-α) * K₁ ^ α = 1 := by
      rw [← Real.rpow_add hK₁_pos, neg_add_cancel, Real.rpow_zero]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hK₁_pos.le (-α))
    calc C_tb * K₁ ^ (-α) = (1 / 8 : ℝ) * (K₁ ^ (-α) * (8 * C_tb)) := by ring
      _ ≤ (1 / 8 : ℝ) * (K₁ ^ (-α) * (K₁ ^ α * (c_main / M₀))) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (1 / 8 : ℝ) * (c_main / M₀) := by
          rw [← mul_assoc (K₁ ^ (-α)), hinv, one_mul]
  have htail_K₁ : C_tail * K₁ ^ (-α) ≤ (1 / 8 : ℝ) * (c_main / M₀) :=
    (mul_le_mul_of_nonneg_right ((le_max_left C_tail C_bump).trans (le_max_left _ _))
      (Real.rpow_nonneg hK₁_pos.le (-α))).trans htb_K₁
  have hbmp_K₁ : C_bump * K₁ ^ (-α) ≤ (1 / 8 : ℝ) * (c_main / M₀) :=
    (mul_le_mul_of_nonneg_right ((le_max_right C_tail C_bump).trans (le_max_left _ _))
      (Real.rpow_nonneg hK₁_pos.le (-α))).trans htb_K₁
  clear_value K₁ C_tb
  set h_g1 : ℝ := min (1 / M_cap) (min (1 / (2 * K₁)) (r₀ / (5 * (1 + Λ₀) * K₁)))
  set h_g2 : ℝ := (1 / (16 * Λ₀ * (2 * K₁) ^ (1 + η))) ^ (1 / η)
  set h_e1 : ℝ := (c_main / (8 * C_err)) ^ (1 / ε₀)
  set h_e2 : ℝ := (c_main / (8 * (2 * C_err + C_dr))) ^ (1 / (α - p_exp))
  set h₀ : ℝ := min 1 (min h_g1 (min h_g2 (min h_e1 h_e2)))
  have hh₀_pos : 0 < h₀ := by
    have hg1 : 0 < h_g1 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hg2 : 0 < h_g2 := Real.rpow_pos_of_pos (by positivity) _
    have he1 : 0 < h_e1 := Real.rpow_pos_of_pos (by positivity) _
    have he2 : 0 < h_e2 := Real.rpow_pos_of_pos (by positivity) _
    exact lt_min zero_lt_one (lt_min hg1 (lt_min hg2 (lt_min he1 he2)))
  have hh₀_le1 : h₀ ≤ 1 := min_le_left _ _
  set c_bar : ℝ := ((3 / 4 : ℝ) ^ (α / 2)) / (2 * M₀)
  have hc_bar_pos : 0 < c_bar := by positivity
  refine ⟨h₀, hh₀_pos, hh₀_le1, c_bar, hc_bar_pos, fun {c_cap} hc_cap_pos {D} hD hDc {h} hh
      {x} hxD hdist_lt ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_le_h₀ : h ≤ h₀ := hh.2
  have hδx_pos : 0 < boundaryDist D x := boundaryDist_pos_of_isOpen hD.isOpen hDc hxD
  set r_c : ℝ := corkscrewConst Λ₀
  have hrc_le_half : r_c ≤ 1 / 2 := corkscrewConst_le_half hΛ₀
  have hrc_mul : r_c * (1 + Λ₀) = 1 / 2 := by
    have h1Λ : (1 : ℝ) + Λ₀ ≠ 0 := by linarith only [hΛ₀]
    dsimp only [r_c]; rw [corkscrewConst_def]; field_simp [h1Λ]
  have hh_g1 : h ≤ h_g1 := hh_le_h₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_g2 : h ≤ h_g2 :=
    hh_le_h₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_e1_le : h ≤ h_e1 := hh_le_h₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hh_e2_le : h ≤ h_e2 := hh_le_h₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hMh : M_cap * h ≤ 1 := by
    have h1 : h ≤ 1 / M_cap := hh_g1.trans (min_le_left _ _)
    linarith only [(le_div_iff₀ hM_pos).mp h1]
  have h2K₁h : 2 * K₁ * h ≤ 1 := by
    have h1 : h ≤ 1 / (2 * K₁) := hh_g1.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [(le_div_iff₀ (by positivity : 0 < 2 * K₁)).mp h1]
  have hK₁h : K₁ * h ≤ 1 := by nlinarith only [h2K₁h, hK₁_pos, hh_pos]
  have hhr₀ : 5 * (1 + Λ₀) * K₁ * h ≤ r₀ := by
    have h1 : h ≤ r₀ / (5 * (1 + Λ₀) * K₁) :=
      hh_g1.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [(le_div_iff₀ (by positivity : 0 < 5 * (1 + Λ₀) * K₁)).mp h1]
  have h4Λ : 4 * Λ₀ * (2 * K₁) ^ (1 + η) * h ^ η ≤ 1 / 4 := by
    dsimp only [h_g2] at hh_g2
    have h1 := Real.rpow_le_rpow hh_pos.le hh_g2 hη₀.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη₀.ne', Real.rpow_one] at h1
    linarith only [(le_div_iff₀ (by positivity : 0 < 16 * Λ₀ * (2 * K₁) ^ (1 + η))).mp h1]
  have hh_t1 : C_err * h ^ ε₀ ≤ (1 / 8 : ℝ) * c_main := by
    dsimp only [h_e1] at hh_e1_le
    have h1 := Real.rpow_le_rpow hh_pos.le hh_e1_le hε₀_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε₀_pos.ne', Real.rpow_one] at h1
    linarith only [(le_div_iff₀ (by positivity : 0 < 8 * C_err)).mp h1]
  have hh_t2 : (2 * C_err + C_dr) * h ^ (α - p_exp) ≤ (1 / 8 : ℝ) * c_main := by
    dsimp only [h_e2] at hh_e2_le
    have h1 := Real.rpow_le_rpow hh_pos.le hh_e2_le (by linarith only [hp_lt_α] : 0 ≤ α - p_exp)
    rw [← Real.rpow_mul (by positivity),
      one_div_mul_cancel (by linarith only [hp_lt_α] : α - p_exp ≠ 0), Real.rpow_one] at h1
    linarith only [(le_div_iff₀ (by positivity : 0 < 8 * (2 * C_err + C_dr))).mp h1]
  clear_value h_g1 h_g2 h_e1 h_e2 h₀
  have hdist_half : boundaryDist D x < h / 2 := by
    have : r_c * h ≤ h / 2 := by nlinarith only [hrc_le_half, hh_pos]
    linarith only [hdist_lt, this]
  have hdist_r₀ : boundaryDist D x < r₀ := by
    have hcoef : (1 / 2 : ℝ) ≤ 5 * (1 + Λ₀) * K₁ := by nlinarith only [hΛ₀, hK₁]
    have hle : h / 2 ≤ 5 * (1 + Λ₀) * K₁ * h := by nlinarith only [hcoef, hh_pos]
    linarith only [hdist_half, hle, hhr₀]
  obtain ⟨Q, _, n, φ, hn, hφ0, hdiff, hfd0, hinv, hbd, hhol, hchart, hxQ_norm, hx_eq⟩ :=
    exists_nearest_frontier_point_normal hD hDc hxD hdist_r₀
  -- Step 3: Choose `ε` and `δ₀` relative to `δ_D(x)` and `h`.
  set ε : ℝ := min 1 (min (2 * K₁ * h) ((boundaryDist D x / (8 * Λ₀)) ^ (1 / (1 + η))))
  have hε_pos : 0 < ε := lt_min zero_lt_one (lt_min (by positivity)
    (Real.rpow_pos_of_pos (by positivity) _))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε_2Kh : ε ≤ 2 * K₁ * h := (min_le_right _ _).trans (min_le_left _ _)
  have hε_δx : 2 * Λ₀ * ε ^ (1 + η) ≤ boundaryDist D x / 4 := by
    have h1 : ε ≤ (boundaryDist D x / (8 * Λ₀)) ^ (1 / (1 + η)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 := Real.rpow_le_rpow hε_pos.le h1 (by linarith only [hη₀] : 0 ≤ 1 + η)
    rw [← Real.rpow_mul (by positivity),
      one_div_mul_cancel (by linarith only [hη₀] : (1 : ℝ) + η ≠ 0), Real.rpow_one] at h2
    linarith only [(le_div_iff₀ (by positivity : 0 < 8 * Λ₀)).mp h2]
  clear_value ε
  set A : ℝ := h ^ (-ε₀)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hh_pos _
  set qx : ℝ := ((3 / 4 : ℝ) * boundaryDist D x) ^ (α / 2)
  have hqx_pos : 0 < qx := Real.rpow_pos_of_pos (by positivity) _
  set δ₀ : ℝ := min ((1 / 2 : ℝ) * boundaryDist D x)
    (min ((qx / 4) ^ (2 / α)) ((qx / (4 * A)) ^ (1 / p_exp)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity)
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
  have hδ₀_lt_half : δ₀ ≤ (1 / 2 : ℝ) * boundaryDist D x := min_le_left _ _
  have hδ₀_lt_h : δ₀ < h / 4 := by linarith only [hδ₀_lt_half, hdist_half]
  have hδ₀_pow1 : δ₀ ^ (α / 2) ≤ qx / 4 := by
    have h1 : δ₀ ≤ (qx / 4) ^ (2 / α) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := Real.rpow_le_rpow hδ₀_pos.le h1 (half_pos hα₀).le
    rwa [← Real.rpow_mul (by positivity),
      show (2 / α) * (α / 2) = 1 by field_simp [hα₀.ne'], Real.rpow_one] at h2
  have hδ₀_pow2 : A * δ₀ ^ p_exp ≤ qx / 4 := by
    have hp_pos : 0 < p_exp := by dsimp only [p_exp]; linarith only [hα₀, hε₀_pos]
    have h1 : δ₀ ≤ (qx / (4 * A)) ^ (1 / p_exp) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := Real.rpow_le_rpow hδ₀_pos.le h1 hp_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h2
    linarith only [(le_div_iff₀ (by positivity : 0 < 4 * A)).mp h2]
  clear_value δ₀
  -- Step 4: Cylinders `W ⊆ U ⊆ D` with `HasLocalInwardTranslation`.
  set H_U : ℝ := 2 * (1 + Λ₀) * K₁ * h
  have hHU_pos : 0 < H_U := by positivity
  let U : Set (EuclideanSpace ℝ (Fin d)) := c1HolderCylinder Q n φ (3 * K₁ * h) H_U
  let φ_W : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ tangentGraph η Λ₀ n ε v + δ₀
  let W : Set (EuclideanSpace ℝ (Fin d)) := c1HolderCylinder Q n φ_W (2 * K₁ * h) (h - δ₀)
  have hU_inward : HasLocalInwardTranslation U :=
    hasLocalInwardTranslation_c1HolderCylinder hn hdiff hinv hbd hΛ₀.le (by positivity) hHU_pos
  have hU_ballQ : U ⊆ Metric.ball Q r₀ :=
    (c1HolderCylinder_subset_ball hn hφ0 hdiff hinv hbd hΛ₀.le).trans
      (Metric.ball_subset_ball (by
        dsimp only [H_U]
        have heq : (1 + Λ₀) * (3 * K₁ * h) + 2 * (1 + Λ₀) * K₁ * h =
            5 * (1 + Λ₀) * K₁ * h := by ring
        linarith only [heq, hhr₀]))
  have hU_sub_D : U ⊆ D := fun z hz ↦ (hchart z (hU_ballQ hz)).mpr hz.2.1
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset hU_ballQ
  have hW_inward : HasLocalInwardTranslation W := by
    refine hasLocalInwardTranslation_c1HolderCylinder hn
      ((differentiable_tangentGraph hn hε_pos).add (differentiable_const δ₀))
      (fun v s ↦ by dsimp only [φ_W]; rw [tangentGraph_add_smul hn v s])
      (fun u ↦ ?_) (by positivity : 0 ≤ 4 * Λ₀) (by positivity)
      (by linarith only [hδ₀_lt_h, hh_pos])
    have hfd : fderiv ℝ φ_W u = fderiv ℝ (tangentGraph η Λ₀ n ε) u := by
      simpa only [φ_W] using fderiv_add_const (f := tangentGraph η Λ₀ n ε) (x := u) δ₀
    rw [hfd]
    exact norm_fderiv_tangentGraph_le hn hη₀ hη_hi hΛ₀.le hε_pos hε1 u
  have hφ_lip : LipschitzWith Λ₀.toNNReal φ :=
    lipschitzWith_of_nnNorm_fderiv_le hdiff fun u ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hΛ₀.le]; exact hbd u
  have hφ_abs_le : ∀ v : EuclideanSpace ℝ (Fin d), |φ v| ≤ Λ₀ * ‖v‖ := fun v ↦ by
    have h1 := hφ_lip.dist_le_mul v 0
    simpa [Real.dist_eq, hφ0, dist_zero_right, Real.coe_toNNReal _ hΛ₀.le] using h1
  have hψ_le_h4 : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖v - ⟪v, n⟫_ℝ • n‖ ≤ 2 * K₁ * h → tangentGraph η Λ₀ n ε v ≤ h / 4 := by
    intro v hv
    have h1 := tangentGraph_le_rpow (ε := ε) hη₀ hΛ₀.le n v
    have hsq : ‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2 ≤ 2 * (2 * K₁ * h) ^ 2 := by
      nlinarith only [hv, norm_nonneg (v - ⟪v, n⟫_ℝ • n), hε_2Kh, hε_pos]
    have h2 : (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) ≤
        2 * (2 * K₁ * h) ^ (1 + η) := by
      have h2p : (2 : ℝ) ^ ((1 + η) / 2) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 + η) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hη_hi])
          _ = 2 := Real.rpow_one 2
      calc (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2)
          ≤ (2 * (2 * K₁ * h) ^ 2) ^ ((1 + η) / 2) :=
            Real.rpow_le_rpow (by positivity) hsq (by positivity)
        _ = (2 : ℝ) ^ ((1 + η) / 2) * ((2 * K₁ * h) ^ 2) ^ ((1 + η) / 2) :=
            Real.mul_rpow zero_le_two (sq_nonneg _)
        _ = (2 : ℝ) ^ ((1 + η) / 2) * (2 * K₁ * h) ^ (1 + η) := by
            rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; congr 2; ring
        _ ≤ 2 * (2 * K₁ * h) ^ (1 + η) :=
            mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg (by positivity) _)
    have hpow : (2 * K₁ * h) ^ (1 + η) = (2 * K₁) ^ (1 + η) * (h ^ η * h) := by
      rw [Real.mul_rpow (by positivity) hh_pos.le, Real.rpow_add hh_pos, Real.rpow_one]; ring
    calc tangentGraph η Λ₀ n ε v
        ≤ 2 * Λ₀ * (2 * (2 * K₁ * h) ^ (1 + η)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (4 * Λ₀ * (2 * K₁) ^ (1 + η) * h ^ η) * h := by rw [hpow]; ring
      _ ≤ (1 / 4 : ℝ) * h := mul_le_mul_of_nonneg_right h4Λ hh_pos.le
      _ = h / 4 := by ring
  have hW_sub_U : W ⊆ U := by
    rintro z ⟨hz1, hz2, hz3⟩
    dsimp only [φ_W] at hz2 hz3
    have hψz := hψ_le_h4 (z - Q) hz1.le
    have hdom := abs_chart_add_le_tangentGraph hη₀ hη_hi hΛ₀ hε_pos hε1 hφ0 hdiff hfd0
      hinv hbd hhol (z - Q)
    have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) * Λ₀ * ε ^ (1 + η) := by positivity
    have hφ_le : |φ (z - Q)| ≤ tangentGraph η Λ₀ n ε (z - Q) := by linarith only [hdom, hnn]
    have hφ_abs := abs_le.mp hφ_le
    have hHU_ge : (3 / 2 : ℝ) * h ≤ H_U := by
      have h2ΛK : (3 / 2 : ℝ) ≤ 2 * (1 + Λ₀) * K₁ := by nlinarith only [hΛ₀, hK₁]
      dsimp only [H_U]; nlinarith only [h2ΛK, hh_pos]
    exact ⟨by nlinarith only [hz1, hK₁_pos, hh_pos],
      by linarith only [hz2, hφ_abs.2, hδ₀_pos],
      by linarith only [hz3, hψz, hφ_abs.1, hHU_ge]⟩
  have hW_s : ∀ z ∈ W,
      δ₀ < tangentHeight Q n η Λ₀ ε (-1) z ∧ tangentHeight Q n η Λ₀ ε (-1) z < h := by
    rintro z ⟨_, hz2, hz3⟩
    dsimp only [φ_W] at hz2 hz3
    rw [tangentHeight_def]
    exact ⟨by linarith only [hz2], by linarith only [hz3]⟩
  have hW_ball3 : ∀ z ∈ W, ‖z - Q‖ < 3 * K₁ * h := fun z hz ↦ by
    have hψz := hψ_le_h4 (z - Q) hz.1.le
    have hψnn := tangentGraph_nonneg (η := η) (ε := ε) hΛ₀.le n (z - Q)
    have hs := hW_s z hz
    rw [tangentHeight_def] at hs
    have hdot_le : |⟪z - Q, n⟫_ℝ| ≤ (5 / 4 : ℝ) * h := by
      rw [abs_le]
      exact ⟨by linarith only [hs.1, hψnn, hδ₀_pos, hh_pos], by linarith only [hs.2, hψz]⟩
    have hdec : z - Q = ((z - Q) - ⟪z - Q, n⟫_ℝ • n) + ⟪z - Q, n⟫_ℝ • n := by abel
    rw [hdec]
    calc ‖((z - Q) - ⟪z - Q, n⟫_ℝ • n) + ⟪z - Q, n⟫_ℝ • n‖
        ≤ ‖(z - Q) - ⟪z - Q, n⟫_ℝ • n‖ + ‖⟪z - Q, n⟫_ℝ • n‖ := norm_add_le _ _
      _ = ‖(z - Q) - ⟪z - Q, n⟫_ℝ • n‖ + |⟪z - Q, n⟫_ℝ| := by
          rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
      _ < 2 * K₁ * h + (5 / 4 : ℝ) * h := add_lt_add_of_lt_of_le hz.1 hdot_le
      _ ≤ 3 * K₁ * h := by nlinarith only [hK₁, hh_pos]
  have hxsub : x - Q = boundaryDist D x • n := (eq_sub_of_add_eq' hx_eq.symm).symm
  have hxdot : ⟪x - Q, n⟫_ℝ = boundaryDist D x := by
    rw [hxsub, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  have hxψ : tangentGraph η Λ₀ n ε (x - Q) = 2 * Λ₀ * ε ^ (1 + η) := by
    rw [hxsub, show boundaryDist D x • n = 0 + boundaryDist D x • n by abel,
      tangentGraph_add_smul hn, tangentGraph_zero hε_pos]
  have hsx_ge : (3 / 4 : ℝ) * boundaryDist D x ≤ tangentHeight Q n η Λ₀ ε (-1) x := by
    rw [tangentHeight_def, hxdot, hxψ]; linarith only [hε_δx]
  have hsx_le : tangentHeight Q n η Λ₀ ε (-1) x ≤ boundaryDist D x := by
    rw [tangentHeight_def, hxdot, hxψ]
    have hnn : (0 : ℝ) ≤ 2 * Λ₀ * ε ^ (1 + η) := by positivity
    linarith only [hnn]
  have hx_in_W : x ∈ W := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hxdot, hxsub, sub_self, norm_zero]; positivity
    · dsimp only [φ_W]; rw [hxdot, hxψ]; linarith only [hε_δx, hδ₀_lt_half, hδx_pos]
    · dsimp only [φ_W]; rw [hxdot, hxψ]
      have hnn : (0 : ℝ) ≤ 2 * Λ₀ * ε ^ (1 + η) := by positivity
      linarith only [hdist_half, hnn, hh_pos]
  -- Step 5: Define the barrier `w` and verify range, boundary, and exterior bounds.
  set H : ℝ := M_cap * h
  have hH_pos : 0 < H := mul_pos hM_pos hh_pos
  have hδ₀H : δ₀ ≤ H := by nlinarith only [hδ₀_lt_h, hM_cap, hh_pos]
  set c₀_bar : ℝ := δ₀ ^ (α / 2) + A * δ₀ ^ p_exp
  set c_sc : ℝ := (c_cap / M₀) * h ^ (-(α / 2))
  have hc_sc_pos : 0 < c_sc := by positivity
  let u₁ := clampedTangentRpow Q n η Λ₀ ε (-1) δ₀ H (α / 2)
  let u₂ := clampedTangentRpow Q n η Λ₀ ε (-1) δ₀ H p_exp
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    c_sc * (1 * u₁ z + A * u₂ z - c₀_bar) * unitQuinticBump Q (8 * K₁ * h) z +
      (-c_cap) * (1 - unitQuinticBump Q (2 * K₁ * h) z)
  have hM₀_eq : H ^ (α / 2) + A * H ^ p_exp = M₀ * h ^ (α / 2) := by
    dsimp only [H, A, p_exp]
    rw [hM₀_def, Real.mul_rpow hM_pos.le hh_pos.le, Real.mul_rpow hM_pos.le hh_pos.le,
      show h ^ (-ε₀) * (M_cap ^ (α / 2 + ε₀) * h ^ (α / 2 + ε₀)) =
        M_cap ^ (α / 2 + ε₀) * (h ^ (-ε₀) * h ^ (α / 2 + ε₀)) by ring,
      ← Real.rpow_add hh_pos, show -ε₀ + (α / 2 + ε₀) = α / 2 by ring]
    ring
  have hsc_M₀ : c_sc * (M₀ * h ^ (α / 2)) = c_cap := by
    dsimp only [c_sc]
    have hhh : h ^ (-(α / 2)) * h ^ (α / 2) = 1 := by
      rw [← Real.rpow_add hh_pos, neg_add_cancel, Real.rpow_zero]
    calc (c_cap / M₀) * h ^ (-(α / 2)) * (M₀ * h ^ (α / 2))
        = c_cap * (M₀ / M₀) * (h ^ (-(α / 2)) * h ^ (α / 2)) := by ring
      _ = c_cap := by rw [div_self hM₀_pos.ne', hhh, mul_one, mul_one]
  obtain ⟨hu₁_bd, hu₁_lip, _⟩ := clampedTangentRpow_bounds (Q := Q) (σ := -1) hn hη₀ hη_hi
    hΛ₀.le hε_pos hε1 (by norm_num) hδ₀_pos hδ₀H (half_pos hα₀) (by linarith)
  obtain ⟨hu₂_bd, hu₂_lip, _⟩ := clampedTangentRpow_bounds (Q := Q) (σ := -1) hn hη₀ hη_hi
    hΛ₀.le hε_pos hε1 (by norm_num) hδ₀_pos hδ₀H (by dsimp only [p_exp]; linarith) hp_lt_1.le
  have hg_range : ∀ z, 0 ≤ u₁ z + A * u₂ z - c₀_bar ∧
      u₁ z + A * u₂ z - c₀_bar ≤ M₀ * h ^ (α / 2) := fun z ↦ by
    have h1 : δ₀ ^ (α / 2) ≤ u₁ z := by
      dsimp only [u₁]; rw [clampedTangentRpow_def]
      exact Real.rpow_le_rpow hδ₀_pos.le (le_min (le_max_right _ _) hδ₀H) (half_pos hα₀).le
    have h2 : δ₀ ^ p_exp ≤ u₂ z := by
      dsimp only [u₂]; rw [clampedTangentRpow_def]
      exact Real.rpow_le_rpow hδ₀_pos.le (le_min (le_max_right _ _) hδ₀H)
        (by dsimp only [p_exp]; linarith only [hα₀, hε₀_pos])
    have hc₀_nn : 0 ≤ c₀_bar := by dsimp only [c₀_bar]; positivity
    exact ⟨by dsimp only [c₀_bar]; nlinarith only [h1, h2, hA_pos],
      by nlinarith only [(hu₁_bd z).2, (hu₂_bd z).2, hA_pos, hc₀_nn, hM₀_eq]⟩
  have hw_le_cap : ∀ z, w z ≤ c_cap := fun z ↦ by
    dsimp only [w]
    have hgr := hg_range z
    have h1 : c_sc * (1 * u₁ z + A * u₂ z - c₀_bar) * unitQuinticBump Q (8 * K₁ * h) z ≤
        c_sc * (M₀ * h ^ (α / 2)) := by
      have hm : (1 * u₁ z + A * u₂ z - c₀_bar) * unitQuinticBump Q (8 * K₁ * h) z ≤
          M₀ * h ^ (α / 2) := by
        nlinarith only [hgr.1, hgr.2, unitQuinticBump_le_one Q (8 * K₁ * h) z,
          unitQuinticBump_nonneg Q (8 * K₁ * h) z]
      nlinarith only [hm, hc_sc_pos]
    nlinarith only [h1, hsc_M₀, unitQuinticBump_le_one Q (2 * K₁ * h) z, hc_cap_pos]
  have hw_nonpos_of_le_δ₀ : ∀ z, tangentHeight Q n η Λ₀ ε (-1) z ≤ δ₀ → w z ≤ 0 := fun z hz ↦ by
    have hcl : min (max (tangentHeight Q n η Λ₀ ε (-1) z) δ₀) H = δ₀ := by
      rw [max_eq_right hz, min_eq_left hδ₀H]
    have hu1z : u₁ z = δ₀ ^ (α / 2) := by dsimp only [u₁]; rw [clampedTangentRpow_def, hcl]
    have hu2z : u₂ z = δ₀ ^ p_exp := by dsimp only [u₂]; rw [clampedTangentRpow_def, hcl]
    have h0 : 1 * u₁ z + A * u₂ z - c₀_bar = 0 := by
      rw [hu1z, hu2z]; dsimp only [c₀_bar]; ring
    dsimp only [w]; rw [h0, mul_zero, zero_mul, zero_add]
    nlinarith only [unitQuinticBump_le_one Q (2 * K₁ * h) z, hc_cap_pos]
  have hw_nonpos_of_far : ∀ z, (3 / 2 : ℝ) * K₁ * h ≤ ‖z - Q‖ → w z ≤ 0 := fun z hnorm ↦ by
    have hbz : unitQuinticBump Q (2 * K₁ * h) z = 0 :=
      unitQuinticBump_eq_zero_of_le_norm (by positivity) (by linarith only [hnorm])
    dsimp only [w]; rw [hbz, sub_zero, mul_one]
    have hgr := hg_range z
    have hm : (1 * u₁ z + A * u₂ z - c₀_bar) * unitQuinticBump Q (8 * K₁ * h) z ≤
        M₀ * h ^ (α / 2) := by
      nlinarith only [hgr.1, hgr.2, unitQuinticBump_le_one Q (8 * K₁ * h) z,
        unitQuinticBump_nonneg Q (8 * K₁ * h) z]
    have h1 : c_sc * (1 * u₁ z + A * u₂ z - c₀_bar) * unitQuinticBump Q (8 * K₁ * h) z ≤
        c_sc * (M₀ * h ^ (α / 2)) := by nlinarith only [hm, hc_sc_pos]
    linarith only [h1, hsc_M₀]
  have horth_le : ∀ v : EuclideanSpace ℝ (Fin d), ‖v - ⟪v, n⟫_ℝ • n‖ ≤ ‖v‖ := fun v ↦ by
    have hsq : ‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ⟪v, n⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hn,
        mul_one, sq_abs]; ring
    nlinarith only [hsq, norm_nonneg (v - ⟪v, n⟫_ℝ • n), norm_nonneg v, sq_nonneg ⟪v, n⟫_ℝ]
  have hφ_le_ψ : ∀ v : EuclideanSpace ℝ (Fin d), φ v ≤ tangentGraph η Λ₀ n ε v := fun v ↦ by
    have hdom := abs_chart_add_le_tangentGraph hη₀ hη_hi hΛ₀ hε_pos hε1 hφ0 hdiff hfd0
      hinv hbd hhol v
    have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) * Λ₀ * ε ^ (1 + η) := by positivity
    linarith only [hdom, hnn, le_abs_self (φ v)]
  have hw_out_U : ∀ z, z ∉ U → w z ≤ 0 := fun z hzU ↦ by
    by_cases hs : tangentHeight Q n η Λ₀ ε (-1) z ≤ δ₀
    · exact hw_nonpos_of_le_δ₀ z hs
    · by_cases hfar : (3 / 2 : ℝ) * K₁ * h ≤ ‖z - Q‖
      · exact hw_nonpos_of_far z hfar
      · push Not at hs hfar
        exfalso; apply hzU
        have hdot_abs : |⟪z - Q, n⟫_ℝ| ≤ ‖z - Q‖ := by
          simpa [hn] using abs_real_inner_le_norm (z - Q) n
        refine ⟨by nlinarith only [horth_le (z - Q), hfar, hK₁_pos, hh_pos], ?_, ?_⟩
        · rw [tangentHeight_def] at hs; linarith only [hs, hδ₀_pos, hφ_le_ψ (z - Q)]
        · have h1 : ⟪z - Q, n⟫_ℝ < (3 / 2 : ℝ) * K₁ * h := (abs_le.mp hdot_abs).2.trans_lt hfar
          have h2 : -(Λ₀ * ((3 / 2 : ℝ) * K₁ * h)) < φ (z - Q) := by
            have := (abs_le.mp (hφ_abs_le (z - Q))).1
            have hmul := mul_lt_mul_of_pos_left hfar hΛ₀
            linarith only [this, hmul]
          have hdiff : (3 / 2 : ℝ) * (1 + Λ₀) * (K₁ * h) ≤ H_U := by
            dsimp only [H_U]; nlinarith only [hΛ₀, mul_pos hK₁_pos hh_pos]
          linarith only [h1, h2, hdiff]
  have hw_U_diff_W : ∀ z ∈ U \ W, w z ≤ 0 ∨ Metric.ball z (r_c * h) ⊆ U := by
    intro z hzUW
    by_cases hs : tangentHeight Q n η Λ₀ ε (-1) z ≤ δ₀
    · exact Or.inl (hw_nonpos_of_le_δ₀ z hs)
    · by_cases hfar : (3 / 2 : ℝ) * K₁ * h ≤ ‖z - Q‖
      · exact Or.inl (hw_nonpos_of_far z hfar)
      · push Not at hs hfar
        refine Or.inr fun y hy ↦ ?_
        have hs_ge_h : h ≤ tangentHeight Q n η Λ₀ ε (-1) z := by
          by_contra hlt; push Not at hlt
          apply hzUW.2
          rw [tangentHeight_def] at hs hlt
          exact ⟨by nlinarith only [horth_le (z - Q), hfar, hK₁_pos, hh_pos],
            by dsimp only [φ_W]; linarith only [hs], by dsimp only [φ_W]; linarith only [hlt]⟩
        rw [Metric.mem_ball, dist_eq_norm] at hy
        have hyQ : ‖y - Q‖ < (7 / 4 : ℝ) * K₁ * h := by
          have htri : ‖y - Q‖ ≤ ‖y - z‖ + ‖z - Q‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (y - z) (z - Q)
          have hhalf_K : (1 / 2 : ℝ) * h ≤ (1 / 4 : ℝ) * K₁ * h := by nlinarith only [hK₁, hh_pos]
          have hrc_h : r_c * h ≤ (1 / 2 : ℝ) * h := by nlinarith only [hrc_le_half, hh_pos]
          linarith only [htri, hy, hfar, hhalf_K, hrc_h]
        have hφ_diff : |φ (y - Q) - φ (z - Q)| ≤ Λ₀ * ‖y - z‖ := by
          have h1 := hφ_lip.dist_le_mul (y - Q) (z - Q)
          simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right,
            Real.coe_toNNReal _ hΛ₀.le] using h1
        have hdot_diff : |⟪y - Q, n⟫_ℝ - ⟪z - Q, n⟫_ℝ| ≤ ‖y - z‖ := by
          rw [← inner_sub_left, sub_sub_sub_cancel_right]
          simpa [hn] using abs_real_inner_le_norm (y - z) n
        have hdot_y : |⟪y - Q, n⟫_ℝ| ≤ ‖y - Q‖ := by
          simpa [hn] using abs_real_inner_le_norm (y - Q) n
        refine ⟨by nlinarith only [horth_le (y - Q), hyQ, hK₁_pos, hh_pos], ?_, ?_⟩
        · rw [tangentHeight_def] at hs_ge_h
          have h1 := (abs_le.mp hφ_diff).2
          have h2 := (abs_le.mp hdot_diff).1
          have h3 : (1 + Λ₀) * ‖y - z‖ < (1 + Λ₀) * (r_c * h) :=
            mul_lt_mul_of_pos_left hy (by linarith only [hΛ₀])
          have h4 : (1 + Λ₀) * (r_c * h) = (1 / 2 : ℝ) * h := by
            rw [show (1 + Λ₀) * (r_c * h) = (r_c * (1 + Λ₀)) * h by ring, hrc_mul]
          linarith only [hs_ge_h, hφ_le_ψ (z - Q), h1, h2, h3, h4, hh_pos]
        · have h1 : ⟪y - Q, n⟫_ℝ < (7 / 4 : ℝ) * K₁ * h := (abs_le.mp hdot_y).2.trans_lt hyQ
          have h2 : -(Λ₀ * ((7 / 4 : ℝ) * K₁ * h)) < φ (y - Q) := by
            have := (abs_le.mp (hφ_abs_le (y - Q))).1
            have hmul := mul_lt_mul_of_pos_left hyQ hΛ₀
            linarith only [this, hmul]
          have hdiff : (7 / 4 : ℝ) * (1 + Λ₀) * (K₁ * h) ≤ H_U := by
            dsimp only [H_U]; nlinarith only [hΛ₀, mul_pos hK₁_pos hh_pos]
          linarith only [h1, h2, hdiff]
  -- Step 6: Pointwise lower bound at `x`.
  have hwx_ge : c_cap * c_bar * (boundaryDist D x / h) ^ (α / 2) ≤ w x := by
    have hχ_far_x : unitQuinticBump Q (8 * K₁ * h) x = 1 :=
      unitQuinticBump_eq_one_of_norm_le (by positivity)
        (by rw [hxQ_norm]; nlinarith only [hdist_half, hK₁, hh_pos])
    have hχ_side_x : unitQuinticBump Q (2 * K₁ * h) x = 1 :=
      unitQuinticBump_eq_one_of_norm_le (by positivity)
        (by rw [hxQ_norm]; nlinarith only [hdist_half, hK₁, hh_pos])
    have hu₁_x : qx ≤ u₁ x := by
      dsimp only [u₁, qx]; rw [clampedTangentRpow_def]
      have hsx_H : tangentHeight Q n η Λ₀ ε (-1) x ≤ H := by
        dsimp only [H]; nlinarith only [hsx_le, hdist_half, hM_cap, hh_pos]
      have hmax : (3 / 4 : ℝ) * boundaryDist D x ≤
          min (max (tangentHeight Q n η Λ₀ ε (-1) x) δ₀) H :=
        le_min (hsx_ge.trans (le_max_left _ _)) (hsx_ge.trans hsx_H)
      exact Real.rpow_le_rpow (by positivity) hmax (half_pos hα₀).le
    have hdiff_x : qx / 2 ≤ 1 * u₁ x + A * u₂ x - c₀_bar := by
      have hu₂_x_nn : 0 ≤ A * u₂ x := mul_nonneg hA_pos.le (hu₂_bd x).1
      dsimp only [c₀_bar]; linarith only [hu₁_x, hu₂_x_nn, hδ₀_pow1, hδ₀_pow2]
    have hwx_eq : w x = c_sc * (1 * u₁ x + A * u₂ x - c₀_bar) := by
      dsimp only [w]; rw [hχ_far_x, hχ_side_x, sub_self, mul_zero, add_zero, mul_one]
    have hlhs_eq : c_cap * c_bar * (boundaryDist D x / h) ^ (α / 2) = c_sc * (qx / 2) := by
      dsimp only [c_bar, c_sc, qx]
      rw [Real.div_rpow hδx_pos.le hh_pos.le, Real.mul_rpow (by norm_num) hδx_pos.le,
        Real.rpow_neg hh_pos.le, div_eq_mul_inv (boundaryDist D x ^ (α / 2))]
      ring
    rw [hlhs_eq, hwx_eq]
    exact mul_le_mul_of_nonneg_left hdiff_x hc_sc_pos.le
  -- Step 7: Green's identity and subharmonicity on `W`.
  obtain ⟨hw_dom, hw_cont, hgreen⟩ := barrier_domain_and_green hadm hn
    (R_far := 8 * K₁ * h) (r_bump := 2 * K₁ * h) (c_sc := c_sc)
    (a₁ := 1) (a₂ := A) (c₀ := c₀_bar) (c_b := -c_cap)
    hη₀ hη_hi hΛ₀.le hε_pos hε1 (by norm_num) hδ₀_pos hδ₀H
    (half_pos hα₀) (by linarith) (by dsimp only [p_exp]; linarith) hp_lt_1.le
    (by positivity) (by positivity)
    (fun z hz ↦ ⟨(hW_s z hz).1, (hW_s z hz).2.trans_le (by nlinarith only [hM_cap, hh_pos])⟩)
    (fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (hW_ball3 z hz).trans_le (by nlinarith only [hK₁_pos, hh_pos]))
  have hgen_W : ∀ z ∈ W, 0 ≤ nonlocalGenerator β α ψ κ w z := by
    intro z hz
    have hsz := hW_s z hz
    have hsz_H2 : tangentHeight Q n η Λ₀ ε (-1) z ≤ H / 2 := by
      dsimp only [H]; nlinarith only [hsz.2, hM_cap, hh_pos]
    have h1 := hgen1 hn hε_pos hε1 (by norm_num : |(-1 : ℝ)| ≤ 1) hδ₀_pos hMh hsz.1 hsz_H2
    have h2 := hgen2 hn hε_pos hε1 (by norm_num : |(-1 : ℝ)| ≤ 1) hδ₀_pos hMh hsz.1 hsz_H2
    have hκ_z : L₃⁻¹ ≤ κ z z ∧ κ z z ≤ L₃ := hκ.2.2.2.2.2.1 z z
    have hκ_nn : 0 ≤ κ z z := (inv_pos.mpr hL₃).le.trans hκ_z.1
    have hu₁_gen :
        Integrable (fun v ↦ (u₁ (z + v) + u₁ (z - v) - 2 * u₁ z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          Integrable (fun v ↦ (u₁ (z + v) - u₁ z) * (κ z (z + v) - κ z z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          -(C_err * (tangentHeight Q n η Λ₀ ε (-1) z ^ (α / 2 + η - α) +
              tangentHeight Q n η Λ₀ ε (-1) z ^ (α / 2 + 2 * ε₀ - α) +
              (M_cap * h) ^ (α / 2 - α) + 1) + C_dr) ≤
            nonlocalGenerator β α ψ κ u₁ z := by
      refine ⟨h1.1, h1.2.1, ?_⟩
      rw [nonlocalGenerator_def]
      have hlo := h1.2.2.1
      rw [oneDimFractionalConst_half_eq_zero hα₀ hα₂, mul_zero, zero_mul, zero_sub] at hlo
      have hdr := (abs_le.mp h1.2.2.2.2).1
      have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (1 / 2 : ℝ) * κ z z)
      have hsum_nn : 0 ≤ tangentHeight Q n η Λ₀ ε (-1) z ^ (α / 2 + η - α) +
          tangentHeight Q n η Λ₀ ε (-1) z ^ (θ - α) + H ^ (α / 2 - α) + 1 := by
        have hpos : 0 < tangentHeight Q n η Λ₀ ε (-1) z := hδ₀_pos.trans hsz.1
        positivity
      have hcoeff : (1 / 2 : ℝ) * κ z z * C_e1 ≤ C_err :=
        (by nlinarith only [hκ_z.2, hCe1] : (1 / 2 : ℝ) * κ z z * C_e1 ≤
          (1 / 2 : ℝ) * L₃ * C_e1).trans hCe1_le
      have herr_le : (1 / 2 : ℝ) * κ z z * (C_e1 *
            (tangentHeight Q n η Λ₀ ε (-1) z ^ (α / 2 + η - α) +
              tangentHeight Q n η Λ₀ ε (-1) z ^ (θ - α) + H ^ (α / 2 - α) + 1)) ≤
          C_err * (tangentHeight Q n η Λ₀ ε (-1) z ^ (α / 2 + η - α) +
            tangentHeight Q n η Λ₀ ε (-1) z ^ (θ - α) + H ^ (α / 2 - α) + 1) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff hsum_nn
      dsimp only [θ, H] at hmul herr_le
      linarith only [hmul, herr_le, hdr, hCd1_le]
    have hu₂_gen :
        Integrable (fun v ↦ (u₂ (z + v) + u₂ (z - v) - 2 * u₂ z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          Integrable (fun v ↦ (u₂ (z + v) - u₂ z) * (κ z (z + v) - κ z z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          c_main * tangentHeight Q n η Λ₀ ε (-1) z ^ (α / 2 + ε₀ - α) -
            C_err * (tangentHeight Q n η Λ₀ ε (-1) z ^ (α / 2 + ε₀ + η - α) +
              tangentHeight Q n η Λ₀ ε (-1) z ^ (α / 2 + 2 * ε₀ - α) +
              (M_cap * h) ^ (α / 2 + ε₀ - α) + 1) - C_dr ≤
            nonlocalGenerator β α ψ κ u₂ z := by
      refine ⟨h2.1, h2.2.1, ?_⟩
      rw [nonlocalGenerator_def]
      have hlo := h2.2.2.1
      have hdr := (abs_le.mp h2.2.2.2.2).1
      have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (1 / 2 : ℝ) * κ z z)
      have hLα : 1 ≤ ‖n + (-1 : ℝ) • tangentGraphGrad η Λ₀ n ε (z - Q)‖ ^ α :=
        Real.one_le_rpow (one_le_norm_sub_tangentGraphGrad hn hε_pos) hα₀.le
      have hmain_ge : c_main ≤ (1 / 2 : ℝ) * κ z z *
          (‖n + (-1 : ℝ) • tangentGraphGrad η Λ₀ n ε (z - Q)‖ ^ α *
            sliceConst d α * oneDimFractionalConst α p_exp) := by
        rw [hc_main_def]
        have hsl := sliceConst_pos hd hα₀
        have h1d := oneDimFractionalConst_pos_of_half_lt hα₀ hα₂
          (by dsimp only [p_exp]; linarith only [hε₀_pos]) hp_lt_α
        calc (1 / 2 : ℝ) * L₃⁻¹ * sliceConst d α * oneDimFractionalConst α (α / 2 + ε₀)
            ≤ (1 / 2 : ℝ) * κ z z * (1 * sliceConst d α * oneDimFractionalConst α p_exp) := by
              nlinarith only [hκ_z.1, mul_pos hsl h1d]
          _ ≤ (1 / 2 : ℝ) * κ z z *
                (‖n + (-1 : ℝ) • tangentGraphGrad η Λ₀ n ε (z - Q)‖ ^ α *
                  sliceConst d α * oneDimFractionalConst α p_exp) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLα hsl.le) h1d.le)
                (by positivity)
      have hsum_nn : 0 ≤ tangentHeight Q n η Λ₀ ε (-1) z ^ (p_exp + η - α) +
          tangentHeight Q n η Λ₀ ε (-1) z ^ (θ - α) + H ^ (p_exp - α) + 1 := by
        have hpos : 0 < tangentHeight Q n η Λ₀ ε (-1) z := hδ₀_pos.trans hsz.1
        positivity
      have hcoeff : (1 / 2 : ℝ) * κ z z * C_e2 ≤ C_err :=
        (by nlinarith only [hκ_z.2, hCe2] : (1 / 2 : ℝ) * κ z z * C_e2 ≤
          (1 / 2 : ℝ) * L₃ * C_e2).trans hCe2_le
      have herr_le : (1 / 2 : ℝ) * κ z z * (C_e2 *
            (tangentHeight Q n η Λ₀ ε (-1) z ^ (p_exp + η - α) +
              tangentHeight Q n η Λ₀ ε (-1) z ^ (θ - α) + H ^ (p_exp - α) + 1)) ≤
          C_err * (tangentHeight Q n η Λ₀ ε (-1) z ^ (p_exp + η - α) +
            tangentHeight Q n η Λ₀ ε (-1) z ^ (θ - α) + H ^ (p_exp - α) + 1) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff hsum_nn
      have hmain_s : c_main * tangentHeight Q n η Λ₀ ε (-1) z ^ (p_exp - α) ≤
          (1 / 2 : ℝ) * κ z z *
            (‖n + (-1 : ℝ) • tangentGraphGrad η Λ₀ n ε (z - Q)‖ ^ α *
              sliceConst d α * oneDimFractionalConst α p_exp *
              tangentHeight Q n η Λ₀ ε (-1) z ^ (p_exp - α)) := by
        have hpos : 0 < tangentHeight Q n η Λ₀ ε (-1) z := hδ₀_pos.trans hsz.1
        have h1 := mul_le_mul_of_nonneg_right hmain_ge
          (Real.rpow_nonneg hpos.le (p_exp - α))
        linarith only [h1]
      dsimp only [p_exp, θ, H] at hmul herr_le hmain_s
      linarith only [hmul, herr_le, hmain_s, hdr, hCd2_le]
    let d_far : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      (u₁ y + A * u₂ y - c₀_bar) * (1 - unitQuinticBump Q (8 * K₁ * h) y)
    have hd_far_gen :
        Integrable (fun v ↦ (d_far (z + v) + d_far (z - v) - 2 * d_far z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          Integrable (fun v ↦ (d_far (z + v) - d_far z) * (κ z (z + v) - κ z z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          |nonlocalGenerator β α ψ κ d_far z| ≤
            C_tail * (M₀ * h ^ (α / 2)) * (K₁ * h) ^ (-α) := by
      have hd_meas : Measurable d_far :=
        (((hu₁_lip.continuous.add (continuous_const.mul hu₂_lip.continuous)).sub
          continuous_const).mul
          (continuous_const.sub
            (lipschitzWith_unitQuinticBump Q (by positivity)).continuous)).measurable
      refine htail_bd (M₀ := M₀ * h ^ (α / 2)) hd_meas (by positivity)
        (mul_pos hK₁_pos hh_pos) hK₁h (fun y ↦ ?_) (fun y hy ↦ ?_)
      · dsimp only [d_far]
        have hgr := hg_range y
        have h1m_nn : 0 ≤ 1 - unitQuinticBump Q (8 * K₁ * h) y :=
          sub_nonneg.mpr (unitQuinticBump_le_one Q (8 * K₁ * h) y)
        have h1m_le1 : 1 - unitQuinticBump Q (8 * K₁ * h) y ≤ 1 := by
          linarith only [unitQuinticBump_nonneg Q (8 * K₁ * h) y]
        rw [abs_of_nonneg (mul_nonneg hgr.1 h1m_nn)]
        nlinarith only [hgr.1, hgr.2, h1m_nn, h1m_le1]
      · dsimp only [d_far]
        have hyQ : ‖y - Q‖ ≤ (8 * K₁ * h) / 2 := by
          rw [Metric.mem_ball, dist_eq_norm] at hy
          have htri : ‖y - Q‖ ≤ ‖y - z‖ + ‖z - Q‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (y - z) (z - Q)
          linarith only [htri, hy, hW_ball3 z hz]
        rw [unitQuinticBump_eq_one_of_norm_le (by positivity) hyQ, sub_self, mul_zero]
    have hbmp_gen :
        Integrable (fun v ↦ (unitQuinticBump Q (2 * K₁ * h) (z + v) +
            unitQuinticBump Q (2 * K₁ * h) (z - v) -
            2 * unitQuinticBump Q (2 * K₁ * h) z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          Integrable (fun v ↦ (unitQuinticBump Q (2 * K₁ * h) (z + v) -
            unitQuinticBump Q (2 * K₁ * h) z) * (κ z (z + v) - κ z z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          |nonlocalGenerator β α ψ κ (unitQuinticBump Q (2 * K₁ * h)) z| ≤
            C_bump * (2 * K₁ * h) ^ (-α) := by
      obtain ⟨_, _, _, _, _, _, hgb⟩ := nonlocalGenerator_integrable_and_bound hadm hκ
      have hr2_pos : 0 < 2 * K₁ * h := by positivity
      have hbm := (lipschitzWith_unitQuinticBump Q hr2_pos).continuous.measurable
      have hi := hgb hbm zero_le_one (by positivity) (by positivity) hr2_pos h2K₁h (x := z)
        (abs_unitQuinticBump_le_one Q (2 * K₁ * h))
        (fun v _ ↦ (unitQuinticBump_diff_bounds Q hr2_pos z v).1)
        (fun v _ ↦ (unitQuinticBump_diff_bounds Q hr2_pos z v).2)
      exact ⟨hi.1, hi.2.1, hbmp_bd Q hr2_pos h2K₁h z⟩
    exact lowerBarrier_generator_ge hadm hη_lo hε₀_pos hp_lt_α hC_err_pos.le hC_dr_pos.le
      hCbump hc_main_pos hc_cap_pos hM_cap hM₀_def hK₁ hh_pos hMh hδ₀_pos
      hcap htail_K₁ hbmp_K₁ hh_t1 hh_t2 hsz.1 hsz.2.le hu₁_gen hu₂_gen hd_far_gen hbmp_gen
  refine ⟨U, W, w, hU_inward, hU_sub_D, hU_bdd, hW_inward, hW_sub_U, hx_in_W,
    hw_dom, hw_cont.continuousOn, hw_le_cap, hw_out_U, hw_U_diff_W, hwx_ge, ?_⟩
  intro K φ_t hφ_supp hφ_W hφ_lip hφ_nn
  obtain ⟨_, hgr⟩ := hgreen hφ_supp hφ_W hφ_lip
  rw [hgr]
  have hnn : 0 ≤ ∫ z in W, φ_t z * nonlocalGenerator β α ψ κ w z :=
    setIntegral_nonneg hW_inward.isOpen.measurableSet fun z hz ↦
      mul_nonneg (hφ_nn z) (hgen_W z hz)
  linarith only [hnn]

/-- **Small-Time Boundary Survival Lower Bound**: on every uniform $C^{1,\eta}$ open set
$D \subseteq \mathbb{R}^d$ ($\alpha / 2 < \eta \le 1$) with nonempty complement,
$$c\,\bigl(1 \wedge \delta_D(x) / t^{1/\alpha}\bigr)^{\alpha / 2} \le P_t^D 1(x)$$
uniformly for $t \in (0, T]$ and $x \in D$. -/
theorem exists_c1Holder_survivalProb_lower (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {η r₀ Λ₀ T : ℝ} (hη_lo : α / 2 < η) (hη_hi : η ≤ 1)
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hT : 0 < T) :
    ∃ c > (0 : ℝ), ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
      ∀ t ∈ Ioc 0 T, ∀ x ∈ D,
        c * dirichletBoundaryFactor α D t x ≤ survivalProb (pD D) D t x volume := by
  have hα₀ : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨C_diag, _, hdiag⟩ := exists_wholeSpace_diag_upper hsys
  obtain ⟨h₀, hh₀_pos, hh₀_le1, c_bar, hc_bar_pos, hbar⟩ :=
    exists_c1Holder_lower_barrier hd hsys.admissible hη_lo hη_hi hr₀ hΛ₀
  set r_c : ℝ := corkscrewConst Λ₀
  have hrc_pos : 0 < r_c := corkscrewConst_pos hΛ₀
  have hrc_le1 : r_c ≤ 1 := (corkscrewConst_le_half hΛ₀).trans (by norm_num)
  obtain ⟨c_0, hc₀_pos, c_cap, hc_cap_pos, hball_low⟩ :=
    exists_ball_survivalProb_lower_Ioc hsys hrc_pos hrc_le1 hh₀_pos hh₀_le1 hT
  set C_h : ℝ := (2 / c_0) ^ α⁻¹ / r_c
  have hCh_pos : 0 < C_h := by positivity
  set c_lo : ℝ := min c_cap (c_cap * c_bar * C_h ^ (-(α / 2)))
  have hc_lo_pos : 0 < c_lo := lt_min hc_cap_pos (by positivity)
  refine ⟨c_lo, hc_lo_pos, fun {D} hD hDc t ht x hxD ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  set h : ℝ := min h₀ ((2 * t / c_0) ^ α⁻¹ / r_c)
  have hh_pos : 0 < h := lt_min hh₀_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _) hrc_pos)
  have hh_le_h₀ : h ≤ h₀ := min_le_left _ _
  have hh_le_t : h ≤ C_h * t ^ α⁻¹ := by
    calc h ≤ (2 * t / c_0) ^ α⁻¹ / r_c := min_le_right _ _
      _ = ((2 / c_0) * t) ^ α⁻¹ / r_c := by ring_nf
      _ = ((2 / c_0) ^ α⁻¹ * t ^ α⁻¹) / r_c := by rw [Real.mul_rpow (by positivity) ht_pos.le]
      _ = C_h * t ^ α⁻¹ := by dsimp only [C_h]; ring
  by_cases hdist_lt : boundaryDist D x < r_c * h
  swap
  · push Not at hdist_lt
    have hball_D : Metric.ball x (r_c * h) ⊆ D := by
      intro y hy
      by_contra hyD
      have hle := boundaryDist_le_dist_of_notMem (D := D) (x := x) hyD
      rw [Metric.mem_ball, dist_comm] at hy
      linarith only [hy, hle, hdist_lt]
    have hsurv := hball_low ht ⟨le_rfl, by linarith only [ht_pos]⟩ hD.isOpen hball_D
    calc c_lo * dirichletBoundaryFactor α D t x
        ≤ c_lo * 1 :=
          mul_le_mul_of_nonneg_left (dirichletBoundaryFactor_le_one hα₀.le D t x) hc_lo_pos.le
      _ = c_lo := mul_one _
      _ ≤ c_cap := min_le_left _ _
      _ ≤ survivalProb (pD D) D t x volume := hsurv
  · obtain ⟨U, W, w, hU_inward, hU_sub_D, hU_bdd, hW_inward, hW_sub_U, hx_in_W,
        hw_dom, hw_cont, hw_le_cap, hw_out_U, hw_UW, hwx_ge, hw_sub⟩ :=
      hbar hc_cap_pos hD hDc ⟨hh_pos, hh_le_h₀⟩ hxD hdist_lt
    have hM_U : ∀ z₁ ∈ U, ∀ z₂ ∈ U, pD U t z₁ z₂ ≤ C_diag * Real.exp t * t ^ (-(d : ℝ) / α) :=
      fun z₁ _ z₂ _ ↦
        (hsys.killedFamily.le_ambient hU_inward.isOpen ht_pos z₁ z₂).trans (hdiag ht_pos z₁ z₂)
    have hw_U_diff_W : ∀ z ∈ U \ W, w z ≤ survivalProb (pD U) U (2 * t) z volume := by
      intro z hz
      rcases hw_UW z hz with hle0 | hball_U
      · exact hle0.trans ((hsys.killedFamily.isSymmetricSubMarkovDensity
          hU_inward.isOpen).survivalProb_nonneg (by positivity) z)
      · exact (hw_le_cap z).trans
          (hball_low ht ⟨by linarith only [ht_pos], le_rfl⟩ hU_inward.isOpen hball_U)
    have hwx_le_U : w x ≤ survivalProb (pD U) U t x volume :=
      survivalProb_ge_of_barrier hsys hU_inward hU_bdd hW_inward hW_sub_U ht_pos hM_U
        hw_dom hw_cont (ae_of_all _ fun z _ ↦ hw_le_cap z)
        (ae_of_all _ hw_out_U) (ae_of_all _ hw_U_diff_W) hw_sub x hx_in_W
    have hU_le_D : survivalProb (pD U) U t x volume ≤ survivalProb (pD D) D t x volume :=
      hsys.killedFamily.isKilledSubMarkovFamily.survivalProb_mono_domain
        (show U ∈ {S : Set (EuclideanSpace ℝ (Fin d)) | IsOpen S} from hU_inward.isOpen)
        (show D ∈ {S : Set (EuclideanSpace ℝ (Fin d)) | IsOpen S} from hD.isOpen)
        hU_sub_D ht_pos x
    have hδx_pos : 0 < boundaryDist D x := boundaryDist_pos_of_isOpen hD.isOpen hDc hxD
    have htα_pos : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht_pos _
    have hbf_le : dirichletBoundaryFactor α D t x ≤ (boundaryDist D x / t ^ α⁻¹) ^ (α / 2) := by
      rw [dirichletBoundaryFactor_of_pos α D ht_pos x]
      exact Real.rpow_le_rpow (le_min zero_le_one (by positivity)) (min_le_right _ _)
        (half_pos hα₀).le
    have hdiv_le : boundaryDist D x / (C_h * t ^ α⁻¹) ≤ boundaryDist D x / h :=
      div_le_div_of_nonneg_left hδx_pos.le hh_pos hh_le_t
    have hpow_le : C_h ^ (-(α / 2)) * (boundaryDist D x / t ^ α⁻¹) ^ (α / 2) ≤
        (boundaryDist D x / h) ^ (α / 2) := by
      have heq : C_h ^ (-(α / 2)) * (boundaryDist D x / t ^ α⁻¹) ^ (α / 2) =
          (boundaryDist D x / (C_h * t ^ α⁻¹)) ^ (α / 2) := by
        rw [Real.div_rpow hδx_pos.le (mul_pos hCh_pos htα_pos).le,
          Real.div_rpow hδx_pos.le htα_pos.le,
          Real.mul_rpow hCh_pos.le htα_pos.le, Real.rpow_neg hCh_pos.le]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hCh_pos (α / 2)),
          ne_of_gt (Real.rpow_pos_of_pos htα_pos (α / 2))]
      rw [heq]
      exact Real.rpow_le_rpow (by positivity) hdiv_le (half_pos hα₀).le
    have hlo_wx : c_lo * dirichletBoundaryFactor α D t x ≤ w x := by
      calc c_lo * dirichletBoundaryFactor α D t x
          ≤ (c_cap * c_bar * C_h ^ (-(α / 2))) * (boundaryDist D x / t ^ α⁻¹) ^ (α / 2) :=
            mul_le_mul (min_le_right _ _) hbf_le (dirichletBoundaryFactor_nonneg α D t x)
              (by positivity)
        _ = (c_cap * c_bar) * (C_h ^ (-(α / 2)) * (boundaryDist D x / t ^ α⁻¹) ^ (α / 2)) := by
            ring
        _ ≤ (c_cap * c_bar) * (boundaryDist D x / h) ^ (α / 2) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ ≤ w x := hwx_ge
    exact hlo_wx.trans (hwx_le_U.trans hU_le_D)

end LowerBarrierAndSurvival

end ProbabilityTheory
