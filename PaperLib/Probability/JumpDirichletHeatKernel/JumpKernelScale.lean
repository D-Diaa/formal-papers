module

public import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Scale Comparability, Jump Tail and Second-Moment Bounds, Cutoff Energy, and UJS

Uniform scale-adapted analytical estimates for admissible Euclidean pure-jump kernels
`IsAdmissibleJumpKernel β α ψ κ` at scale $\Phi_{\beta, \alpha}(r) = \mathrm{stableLikeScale}\,
\beta\,\alpha\,r$ across all dimensions $d \ge 1$, stability indices $\alpha \in (0, 2)$, and
tempering exponents $\beta \in [0, \infty]$.

## Main declarations

* `ProbabilityTheory.jphScale_mul_le`, `ProbabilityTheory.le_jphScale_mul`,
  `ProbabilityTheory.stableLikeScale_div_le_rpow`: two-sided scale comparability for
  $\Phi_{\beta, \alpha}$.
* `ProbabilityTheory.exists_jump_tail_integral_bound`,
  `ProbabilityTheory.exists_jump_secondMoment_bound`,
  `ProbabilityTheory.exists_cutoff_energy_bound`: uniform exterior tail, interior second-moment,
  and Lipschitz cutoff energy bounds at scale $\Phi_{\beta, \alpha}(r)$.
* `ProbabilityTheory.exists_ujs_ball`: upper jump scaling (UJS) on concentric Euclidean balls.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Scale Comparability for `stableLikeScale` -/

section ScaleComparability

/-- Upper scaling bound $\Phi_{\beta, \alpha}(c r) \le \max(c^\alpha, c^2)\,\Phi_{\beta, \alpha}(r)$
for all $c > 0$, $r > 0$, $\alpha \in (0, 2)$, and $\beta \in [0, \infty]$. -/
theorem jphScale_mul_le (β : ℝ≥0∞) {α c r : ℝ} (_hα₀ : 0 < α) (hα₂ : α < 2)
    (hc : 0 < c) (hr : 0 < r) :
    stableLikeScale β α (c * r) ≤ max (c ^ α) (c ^ (2 : ℝ)) * stableLikeScale β α r := by
  have hcr : 0 < c * r := mul_pos hc hr
  have hcα : c ^ α ≤ max (c ^ α) (c ^ (2 : ℝ)) := le_max_left _ _
  have hc2 : c ^ (2 : ℝ) ≤ max (c ^ α) (c ^ (2 : ℝ)) := le_max_right _ _
  by_cases hβ : β = 0
  · subst hβ
    simp only [stableLikeScale_def, stableLikeAsymptoticScale_def, ↓reduceIte, not_le.mpr hcr,
      not_le.mpr hr, ite_self]
    rw [Real.mul_rpow hc.le hr.le]
    exact mul_le_mul_of_nonneg_right hcα (Real.rpow_nonneg hr.le _)
  · simp only [stableLikeScale_def, stableLikeAsymptoticScale_def, hβ, ↓reduceIte,
      not_le.mpr hcr, not_le.mpr hr]
    split_ifs with h1 h2 h2
    · rw [Real.mul_rpow hc.le hr.le]
      exact mul_le_mul_of_nonneg_right hcα (Real.rpow_nonneg hr.le _)
    · push Not at h2
      have hr_pow : r ^ α ≤ r ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2.le hα₂.le
      rw [Real.mul_rpow hc.le hr.le]
      calc c ^ α * r ^ α ≤ c ^ α * r ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left hr_pow (Real.rpow_nonneg hc.le _)
        _ ≤ max (c ^ α) (c ^ (2 : ℝ)) * r ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_right hcα (Real.rpow_nonneg hr.le _)
    · push Not at h1
      have hr_ge : r ^ (2 : ℝ) ≤ r ^ α :=
        Real.rpow_le_rpow_of_exponent_ge hr h2 hα₂.le
      rw [Real.mul_rpow hc.le hr.le]
      calc c ^ (2 : ℝ) * r ^ (2 : ℝ) ≤ c ^ (2 : ℝ) * r ^ α :=
            mul_le_mul_of_nonneg_left hr_ge (Real.rpow_nonneg hc.le _)
        _ ≤ max (c ^ α) (c ^ (2 : ℝ)) * r ^ α :=
            mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg hr.le _)
    · rw [Real.mul_rpow hc.le hr.le]
      exact mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg hr.le _)

/-- Lower scaling bound $\min(c^\alpha, c^2)\,\Phi_{\beta, \alpha}(r) \le
\Phi_{\beta, \alpha}(c r)$ for all $c > 0$, $r > 0$, $\alpha \in (0, 2)$, and $\beta \in
[0, \infty]$. -/
theorem le_jphScale_mul (β : ℝ≥0∞) {α c r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hc : 0 < c) (hr : 0 < r) :
    min (c ^ α) (c ^ (2 : ℝ)) * stableLikeScale β α r ≤ stableLikeScale β α (c * r) := by
  have hcr : 0 < c * r := mul_pos hc hr
  have hup := jphScale_mul_le β hα₀ hα₂ (inv_pos.mpr hc) hcr
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hup
  have hmin_pos : 0 < min (c ^ α) (c ^ (2 : ℝ)) :=
    lt_min (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hc _)
  have hinv_eq : (min (c ^ α) (c ^ (2 : ℝ)))⁻¹ = max (c⁻¹ ^ α) (c⁻¹ ^ (2 : ℝ)) := by
    rw [Real.inv_rpow hc.le, Real.inv_rpow hc.le]
    by_cases h : c ^ α ≤ c ^ (2 : ℝ)
    · rw [min_eq_left h, max_eq_left ((inv_le_inv₀ (Real.rpow_pos_of_pos hc _)
        (Real.rpow_pos_of_pos hc _)).mpr h)]
    · push Not at h
      rw [min_eq_right h.le, max_eq_right ((inv_le_inv₀ (Real.rpow_pos_of_pos hc _)
        (Real.rpow_pos_of_pos hc _)).mpr h.le)]
  rw [← hinv_eq] at hup
  have hmul := mul_le_mul_of_nonneg_left hup hmin_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hmin_pos.ne', one_mul] at hmul

/-- Sub-scale power comparison
$\Phi_{\beta, \alpha}(s) / \Phi_{\beta, \alpha}(r) \le (s / r)^\alpha$ for all $0 < s \le r$,
$\alpha \in (0, 2)$, and $\beta \in [0, \infty]$. -/
theorem stableLikeScale_div_le_rpow (β : ℝ≥0∞) {α s r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hs : 0 < s) (hsr : s ≤ r) :
    stableLikeScale β α s / stableLikeScale β α r ≤ (s / r) ^ α := by
  have hr : 0 < r := hs.trans_le hsr
  have hsr_le1 : s / r ≤ 1 := (div_le_one hr).mpr hsr
  have hsr_pos : 0 < s / r := div_pos hs hr
  have hup := jphScale_mul_le β hα₀ hα₂ hsr_pos hr
  rw [div_mul_cancel₀ s hr.ne'] at hup
  have hmax : max ((s / r) ^ α) ((s / r) ^ (2 : ℝ)) = (s / r) ^ α :=
    max_eq_left (Real.rpow_le_rpow_of_exponent_ge hsr_pos hsr_le1 hα₂.le)
  rw [hmax] at hup
  exact (div_le_iff₀ (stableLikeScale_pos β α hr)).mpr hup

end ScaleComparability

/-! ### 2. Radial Tail, Second-Moment, and Cutoff Energy Bounds -/

section TailAndSecondMoment

private lemma exp_ge_rpow_mul_const {γ p : ℝ} (hγ : 0 < γ) (hp : 0 < p) :
    ∃ c > 0, ∀ r ≥ 1, c * r ^ (2 : ℝ) ≤ Real.exp (γ * r ^ p) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / p)
  have hk_pos : 1 ≤ k := by
    by_contra h
    push Not at h
    have hk0 : k = 0 := Nat.lt_one_iff.mp h
    subst hk0
    have : (0 : ℝ) < 2 / p := by positivity
    linarith
  refine ⟨γ ^ k / (k.factorial : ℝ), by positivity, fun r hr1 ↦ ?_⟩
  have hpow : (2 : ℝ) ≤ (k : ℝ) * p := by
    have := (div_lt_iff₀ hp).mp hk; linarith
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hu : 0 ≤ γ * r ^ p := mul_nonneg hγ.le (Real.rpow_nonneg hr_pos.le _)
  have hexp := Real.pow_div_factorial_le_exp (γ * r ^ p) hu k
  have hr_rpow : r ^ (2 : ℝ) ≤ (r ^ p) ^ k := by
    rw [← Real.rpow_natCast (r ^ p) k, ← Real.rpow_mul hr_pos.le, mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le hr1 hpow
  calc γ ^ k / (k.factorial : ℝ) * r ^ (2 : ℝ)
      ≤ γ ^ k / (k.factorial : ℝ) * (r ^ p) ^ k :=
        mul_le_mul_of_nonneg_left hr_rpow (by positivity)
    _ = (γ * r ^ p) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
    _ ≤ Real.exp (γ * r ^ p) := hexp

private lemma integral_norm_rpow_compl_ball {d : ℕ} (hd : 1 ≤ d) {s R : ℝ}
    (hs : s < -(d : ℝ)) (hR : 0 < R) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ s) (Metric.ball 0 R)ᶜ volume ∧
      ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖x‖ ^ s =
        (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (R ^ ((d : ℝ) + s) / (-((d : ℝ) + s))) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    simp [finrank_euclideanSpace]
  have hs' : s < -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
    rw [hfinrank]; exact hs
  have hint_cb : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ s)
      (Metric.closedBall 0 R)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR).mpr hs'
  have hsph_zero : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R) = 0 :=
    Measure.addHaar_sphere volume 0 R
  have hae_eq : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ =ᵐ[volume]
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := by
    rw [ae_eq_set]
    have h1 : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ \
        (Metric.closedBall 0 R)ᶜ = Metric.sphere 0 R := by
      ext x; simp only [Set.mem_sdiff, mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall,
        Metric.mem_sphere, not_lt, not_le]
      exact ⟨fun ⟨hge, hle⟩ ↦ le_antisymm hle hge, fun h ↦ ⟨h.ge, h.le⟩⟩
    have h2 : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ \
        (Metric.ball 0 R)ᶜ = ∅ := by
      ext x; simp only [Set.mem_sdiff, mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall,
        mem_empty_iff_false, iff_false, not_and, not_not]
      intro h hlt; exact h hlt.le
    rw [h1, h2, hsph_zero, measure_empty]; exact ⟨rfl, rfl⟩
  have hint_b : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ s)
      (Metric.ball 0 R)ᶜ volume := hint_cb.congr_set_ae hae_eq
  refine ⟨hint_b, ?_⟩
  rw [setIntegral_congr_set hae_eq]
  let f : ℝ → ℝ := (Ioi R).indicator (fun r ↦ r ^ s)
  have hconv : ∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖x‖ ^ s =
      ∫ x : EuclideanSpace ℝ (Fin d), f ‖x‖ := by
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet.compl]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [f, Set.indicator, Metric.mem_closedBall, not_le]
  rw [hconv, integral_fun_norm_addHaar volume f, hfinrank]
  have heq : EqOn (fun r : ℝ ↦ r ^ (d - 1) • f r)
      ((Ioi R).indicator (fun r ↦ r ^ ((d : ℝ) - 1 + s))) (Ioi 0) := by
    intro r hr
    by_cases h : R < r
    · simp only [f, smul_eq_mul, indicator_of_mem (show r ∈ Ioi R from h)]
      rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr]
    · simp [f, h]
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r =
      ∫ r in Ioi R, r ^ ((d : ℝ) - 1 + s) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hR.le)]
  rw [hrad, integral_Ioi_rpow_of_lt (by linarith) hR]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have hexp : (d : ℝ) - 1 + s + 1 = (d : ℝ) + s := by ring
  rw [hexp, div_neg, mul_neg, neg_div]
  ring

/-- Uniform scale-adapted jump tail integral bound: there exists $C > 0$ such that for every
$x \in \mathbb{R}^d$ and $r > 0$, $y \mapsto J(x, y)$ is integrable on $B(x, r)^c$ with integral
at most $C / \Phi_{\beta, \alpha}(r)$. -/
theorem exists_jump_tail_integral_bound {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C > 0, ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y) (Metric.ball x r)ᶜ volume ∧
        ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψ κ x y ≤
          C / stableLikeScale β α r := by
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hadm.hasTemperingProfile
  obtain ⟨L₃, L₄, ρ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₁ : 0 < L₁ := hψ.L₁_pos
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hd := hadm.one_le_dim; have hα₀ := hadm.alpha_pos; have hα₂ := hadm.alpha_lt_two
  set ω : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω : 0 < ω := mul_pos (Nat.cast_pos.mpr hd) (volume_real_unitBall_pos d)
  have hmeas_y : ∀ x : EuclideanSpace ℝ (Fin d),
      Measurable (fun y ↦ stableLikeJumpKernel β α ψ κ x y) := fun x ↦
    (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff).comp (measurable_const.prodMk measurable_id)
  have hbase : ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y) (Metric.ball x r)ᶜ volume ∧
        ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψ κ x y ≤
          (L₃ * ω / α) * r ^ (-α) := by
    intro x r hr
    have hcomp := integral_norm_rpow_compl_ball hd (s := -(d : ℝ) - α) (by linarith) hr
    have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) x
    have hemb := (MeasurableEquiv.addRight x).measurableEmbedding
    have hpre : (fun z ↦ z + x) ⁻¹' (Metric.ball x r)ᶜ = (Metric.ball 0 r)ᶜ := by
      ext z; simp [Metric.mem_ball]
    have hint_norm : IntegrableOn (fun y ↦ ‖x - y‖ ^ (-(d : ℝ) - α)) (Metric.ball x r)ᶜ volume := by
      rw [← hpres.integrableOn_comp_preimage hemb, hpre]
      exact hcomp.1.congr (ae_of_all _ fun z ↦ by simp [norm_neg])
    have hint_J : IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y)
        (Metric.ball x r)ᶜ volume := by
      refine (hint_norm.const_mul L₃).mono' (hmeas_y x).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with y hy
      have hxy : r ≤ ‖x - y‖ := by
        simp only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hy
        rwa [norm_sub_rev]
      rw [Real.norm_of_nonneg (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff x y)]
      exact (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ x y).2.trans
        (mul_le_mul_of_nonneg_left
          (stableLikeRadialProfile_le_rpow d α hadm.hasTemperingProfile (hr.trans_le hxy))
          hL₃.le)
    refine ⟨hint_J, ?_⟩
    have hval : ∫ y in (Metric.ball x r)ᶜ, ‖x - y‖ ^ (-(d : ℝ) - α) = ω * (r ^ (-α) / α) := by
      rw [← hpres.setIntegral_preimage_emb hemb, hpre]
      have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖x - (z + x)‖ ^ (-(d : ℝ) - α)) =
          fun z ↦ ‖z‖ ^ (-(d : ℝ) - α) := by ext z; simp [norm_neg]
      rw [hfn, hcomp.2]
      have h1 : (d : ℝ) + (-(d : ℝ) - α) = -α := by ring
      rw [h1, neg_neg]
    calc ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψ κ x y
        ≤ ∫ y in (Metric.ball x r)ᶜ, L₃ * ‖x - y‖ ^ (-(d : ℝ) - α) := by
          refine setIntegral_mono_on hint_J (hint_norm.const_mul L₃)
            Metric.isOpen_ball.measurableSet.compl fun y hy ↦ ?_
          have hxy : r ≤ ‖x - y‖ := by
            simp only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hy
            rwa [norm_sub_rev]
          exact (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ x y).2.trans
            (mul_le_mul_of_nonneg_left
              (stableLikeRadialProfile_le_rpow d α hadm.hasTemperingProfile (hr.trans_le hxy))
              hL₃.le)
      _ = L₃ * ∫ y in (Metric.ball x r)ᶜ, ‖x - y‖ ^ (-(d : ℝ) - α) := integral_const_mul _ _
      _ = (L₃ * ω / α) * r ^ (-α) := by rw [hval]; ring
  by_cases hβ0 : β = 0
  · subst hβ0
    refine ⟨L₃ * ω / α, by positivity, fun x r hr ↦ ?_⟩
    obtain ⟨hi, hb⟩ := hbase x hr
    refine ⟨hi, hb.trans_eq ?_⟩
    simp only [stableLikeScale_def, stableLikeAsymptoticScale_def, ↓reduceIte, not_le.mpr hr,
      ite_self]
    rw [Real.rpow_neg hr.le]; ring
  · by_cases hβtop : β = ⊤
    · subst hβtop
      refine ⟨L₃ * ω / α, by positivity, fun x r hr ↦ ?_⟩
      obtain ⟨hi, hb⟩ := hbase x hr
      refine ⟨hi, ?_⟩
      by_cases hr1 : r ≤ 1
      · refine hb.trans_eq ?_
        simp only [stableLikeScale_def, not_le.mpr hr, hr1, ↓reduceIte]
        rw [Real.rpow_neg hr.le]; ring
      · push Not at hr1
        have hzero : ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel ⊤ α ψ κ x y = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
          have hxy : 1 < ‖x - y‖ := by
            simp only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hy
            rw [norm_sub_rev] at hy; exact hr1.trans_le hy
          rw [stableLikeJumpKernel_apply, stableLikeRadialProfile_top_of_one_lt d α ψ hxy, mul_zero]
        rw [hzero]
        exact div_nonneg (by positivity) (stableLikeScale_nonneg ⊤ α r)
    · have hβ_pos : 0 < β.toReal := ENNReal.toReal_pos hβ0 hβtop
      obtain ⟨c_e, hc_e, hexp⟩ := exp_ge_rpow_mul_const hψ.γ₁_pos hβ_pos
      let C : ℝ := max (L₃ * ω / α) (L₃ * ω / (L₁ * c_e * (2 + α)))
      have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      refine ⟨C, hC_pos, fun x r hr ↦ ?_⟩
      obtain ⟨hi, hb⟩ := hbase x hr
      refine ⟨hi, ?_⟩
      by_cases hr1 : r ≤ 1
      · have hsc : stableLikeScale β α r = r ^ α := by
          simp [stableLikeScale_def, not_le.mpr hr, hr1]
        rw [hsc, div_eq_mul_inv, ← Real.rpow_neg hr.le]
        exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))
      · push Not at hr1
        have hsc : stableLikeScale β α r = r ^ (2 : ℝ) := by
          simp [stableLikeScale_def, stableLikeAsymptoticScale_def, not_le.mpr hr,
            not_le.mpr hr1, hβ0]
        have hcomp2 := integral_norm_rpow_compl_ball hd (s := -(d : ℝ) - α - 2) (by linarith) hr
        have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) x
        have hemb := (MeasurableEquiv.addRight x).measurableEmbedding
        have hpre : (fun z ↦ z + x) ⁻¹' (Metric.ball x r)ᶜ = (Metric.ball 0 r)ᶜ := by
          ext z; simp [Metric.mem_ball]
        have hint2 : IntegrableOn (fun y ↦ ‖x - y‖ ^ (-(d : ℝ) - α - 2))
            (Metric.ball x r)ᶜ volume := by
          rw [← hpres.integrableOn_comp_preimage hemb, hpre]
          exact hcomp2.1.congr (ae_of_all _ fun z ↦ by simp [norm_neg])
        have hval2 : ∫ y in (Metric.ball x r)ᶜ, ‖x - y‖ ^ (-(d : ℝ) - α - 2) =
            ω * (r ^ (-α - 2) / (2 + α)) := by
          rw [← hpres.setIntegral_preimage_emb hemb, hpre]
          have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖x - (z + x)‖ ^ (-(d : ℝ) - α - 2)) =
              fun z ↦ ‖z‖ ^ (-(d : ℝ) - α - 2) := by ext z; simp [norm_neg]
          rw [hfn, hcomp2.2]
          have h1 : (d : ℝ) + (-(d : ℝ) - α - 2) = -α - 2 := by ring
          have h2 : -(-α - 2) = 2 + α := by ring
          rw [h1, h2]
        have hpt : ∀ y ∈ (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψ κ x y ≤
            (L₃ / (L₁ * c_e)) * ‖x - y‖ ^ (-(d : ℝ) - α - 2) := fun y hy ↦ by
          have hxy : 1 < ‖x - y‖ := by
            simp only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hy
            rw [norm_sub_rev] at hy; exact hr1.trans_le hy
          have hxy0 : 0 < ‖x - y‖ := zero_lt_one.trans hxy
          have hψ_lo : L₁ * c_e * ‖x - y‖ ^ (2 : ℝ) ≤ ψ ‖x - y‖ := by
            have h1 := (mul_le_mul_of_nonneg_left (hexp ‖x - y‖ hxy.le) hL₁.le).trans
              (hψ.bounds_of_ne_top hβtop hxy).1
            linarith [mul_assoc L₁ c_e (‖x - y‖ ^ (2 : ℝ))]
          have hinv : (ψ ‖x - y‖)⁻¹ ≤ (L₁ * c_e)⁻¹ * ‖x - y‖ ^ (-(2 : ℝ)) := by
            have hpos1 : 0 < L₁ * c_e * ‖x - y‖ ^ (2 : ℝ) := by positivity
            calc (ψ ‖x - y‖)⁻¹ ≤ (L₁ * c_e * ‖x - y‖ ^ (2 : ℝ))⁻¹ :=
                  (inv_le_inv₀ (hpos1.trans_le hψ_lo) hpos1).mpr hψ_lo
              _ = (L₁ * c_e)⁻¹ * (‖x - y‖ ^ (2 : ℝ))⁻¹ := mul_inv _ _
              _ = (L₁ * c_e)⁻¹ * ‖x - y‖ ^ (-(2 : ℝ)) := by rw [← Real.rpow_neg hxy0.le]
          calc stableLikeJumpKernel β α ψ κ x y
              ≤ L₃ * stableLikeRadialProfile β d α ψ ‖x - y‖ :=
                (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ x y).2
            _ = L₃ * (‖x - y‖ ^ (-(d : ℝ) - α) * (ψ ‖x - y‖)⁻¹) := by
                rw [stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hxy0]
            _ ≤ L₃ * (‖x - y‖ ^ (-(d : ℝ) - α) * ((L₁ * c_e)⁻¹ * ‖x - y‖ ^ (-(2 : ℝ)))) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hxy0.le _)) hL₃.le
            _ = (L₃ / (L₁ * c_e)) * ‖x - y‖ ^ (-(d : ℝ) - α - 2) := by
                rw [show -(d : ℝ) - α - 2 = (-(d : ℝ) - α) + (-(2 : ℝ)) by ring,
                  Real.rpow_add hxy0]
                ring
        have hle := setIntegral_mono_on hi (hint2.const_mul (L₃ / (L₁ * c_e)))
          Metric.isOpen_ball.measurableSet.compl hpt
        rw [integral_const_mul, hval2] at hle
        have hr_pow : r ^ (-α - 2) ≤ (r ^ (2 : ℝ))⁻¹ := by
          rw [← Real.rpow_neg hr.le]
          exact Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)
        rw [hsc, div_eq_mul_inv]
        calc ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψ κ x y
            ≤ (L₃ / (L₁ * c_e)) * (ω * (r ^ (-α - 2) / (2 + α))) := hle
          _ = (L₃ * ω / (L₁ * c_e * (2 + α))) * r ^ (-α - 2) := by
              field_simp [hL₁.ne', hc_e.ne', (by linarith : (2 : ℝ) + α ≠ 0)]
          _ ≤ C * (r ^ (2 : ℝ))⁻¹ := mul_le_mul (le_max_right _ _) hr_pow
              (Real.rpow_nonneg hr.le _) hC_pos.le

/-- Uniform scale-adapted jump second-moment bound: there exists $C > 0$ such that for every
$x \in \mathbb{R}^d$ and $r > 0$, $y \mapsto \|x - y\|^2 J(x, y)$ is integrable on $B(x, r)$ with
integral at most $C \, r^2 / \Phi_{\beta, \alpha}(r)$. -/
theorem exists_jump_secondMoment_bound {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C > 0, ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y)
        (Metric.ball x r) volume ∧
        ∫ y in Metric.ball x r, ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
          C * r ^ 2 / stableLikeScale β α r := by
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hadm.hasTemperingProfile
  obtain ⟨L₃, L₄, ρ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₁ : 0 < L₁ := hψ.L₁_pos
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hd := hadm.one_le_dim; have hα₀ := hadm.alpha_pos; have hα₂ := hadm.alpha_lt_two
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    simp [finrank_euclideanSpace]
  set ω : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω : 0 < ω := mul_pos (Nat.cast_pos.mpr hd) (volume_real_unitBall_pos d)
  have hmeas_y : ∀ x : EuclideanSpace ℝ (Fin d),
      Measurable (fun y ↦ ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y) := fun x ↦
    (((measurable_const.sub measurable_id).norm).pow_const 2).mul
      ((measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff).comp (measurable_const.prodMk measurable_id))
  have hbase : ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y)
        (Metric.ball x r) volume ∧
        ∫ y in Metric.ball x r, ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
          (L₃ * ω / (2 - α)) * r ^ (2 - α) := by
    intro x r hr
    have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 - (d : ℝ) - α := by
      rw [hfinrank]; linarith
    have hint_norm : IntegrableOn (fun y ↦ ‖x - y‖ ^ (2 - (d : ℝ) - α))
        (Metric.ball x r) volume :=
      TauCeti.integrableOn_norm_sub_rpow_ball hs x
    have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
        ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
          L₃ * ‖x - y‖ ^ (2 - (d : ℝ) - α) := fun y ↦ by
      by_cases hxy : x = y
      · subst hxy
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul]
        exact mul_nonneg hL₃.le (Real.rpow_nonneg le_rfl _)
      · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        calc ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y
            ≤ ‖x - y‖ ^ 2 * (L₃ * stableLikeRadialProfile β d α ψ ‖x - y‖) :=
              mul_le_mul_of_nonneg_left
                (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ x y).2 (sq_nonneg _)
          _ ≤ ‖x - y‖ ^ 2 * (L₃ * ‖x - y‖ ^ (-(d : ℝ) - α)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (stableLikeRadialProfile_le_rpow d α hadm.hasTemperingProfile hpos) hL₃.le)
                (sq_nonneg _)
          _ = L₃ * ‖x - y‖ ^ (2 - (d : ℝ) - α) := by
              rw [← Real.rpow_two ‖x - y‖, mul_left_comm, ← Real.rpow_add hpos]
              congr 2; ring
    have hint_J : IntegrableOn (fun y ↦ ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y)
        (Metric.ball x r) volume := by
      refine (hint_norm.const_mul L₃).mono' (hmeas_y x).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
        (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff x y))]
      exact hpt y
    refine ⟨hint_J, ?_⟩
    have hle := setIntegral_mono_on hint_J (hint_norm.const_mul L₃)
      Metric.isOpen_ball.measurableSet (fun y _ ↦ hpt y)
    rw [integral_const_mul, TauCeti.integral_norm_sub_rpow_ball hs hr.le x, hfinrank] at hle
    have h1 : (d : ℝ) + (2 - (d : ℝ) - α) = 2 - α := by ring
    rw [h1] at hle
    exact hle.trans_eq (by ring)
  by_cases hβ0 : β = 0
  · subst hβ0
    refine ⟨L₃ * ω / (2 - α), div_pos (mul_pos hL₃ hω) (sub_pos.mpr hα₂), fun x r hr ↦ ?_⟩
    obtain ⟨hi, hb⟩ := hbase x hr
    refine ⟨hi, hb.trans_eq ?_⟩
    simp only [stableLikeScale_def, stableLikeAsymptoticScale_def, ↓reduceIte, not_le.mpr hr,
      ite_self]
    rw [show r ^ (2 - α) = r ^ 2 / r ^ α by rw [Real.rpow_sub hr, Real.rpow_two]]
    ring
  · by_cases hβtop : β = ⊤
    · subst hβtop
      refine ⟨L₃ * ω / (2 - α), div_pos (mul_pos hL₃ hω) (sub_pos.mpr hα₂), fun x r hr ↦ ?_⟩
      obtain ⟨hi, hb⟩ := hbase x hr
      refine ⟨hi, ?_⟩
      by_cases hr1 : r ≤ 1
      · refine hb.trans_eq ?_
        simp only [stableLikeScale_def, not_le.mpr hr, hr1, ↓reduceIte]
        rw [show r ^ (2 - α) = r ^ 2 / r ^ α by rw [Real.rpow_sub hr, Real.rpow_two]]
        ring
      · push Not at hr1
        have hsc : stableLikeScale ⊤ α r = r ^ (2 : ℝ) := by
          simp [stableLikeScale_def, stableLikeAsymptoticScale_def, not_le.mpr hr, not_le.mpr hr1]
        have hsph : volume (Metric.sphere x 1) = 0 := Measure.addHaar_sphere volume x 1
        have hsplit : ∫ y in Metric.ball x r, ‖x - y‖ ^ 2 * stableLikeJumpKernel ⊤ α ψ κ x y =
            (∫ y in Metric.ball x 1, ‖x - y‖ ^ 2 * stableLikeJumpKernel ⊤ α ψ κ x y) +
            (∫ y in Metric.ball x r \ Metric.ball x 1,
              ‖x - y‖ ^ 2 * stableLikeJumpKernel ⊤ α ψ κ x y) := by
          rw [← setIntegral_union disjoint_sdiff_self_right
              (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
              (hi.mono_set (Metric.ball_subset_ball hr1.le)) (hi.mono_set sdiff_subset),
            union_sdiff_cancel (Metric.ball_subset_ball hr1.le)]
        have hzero : ∫ y in Metric.ball x r \ Metric.ball x 1,
            ‖x - y‖ ^ 2 * stableLikeJumpKernel ⊤ α ψ κ x y = 0 := by
          refine setIntegral_eq_zero_of_ae_eq_zero ?_
          filter_upwards [compl_mem_ae_iff.mpr hsph] with y hy_sph hy
          have h1le : 1 ≤ ‖x - y‖ := by
            have hny := hy.2; simp only [Metric.mem_ball, dist_eq_norm, not_lt] at hny
            rwa [norm_sub_rev]
          have hne : ‖x - y‖ ≠ 1 := fun h1 ↦ hy_sph <| by
            rw [Metric.mem_sphere, dist_eq_norm, norm_sub_rev]; exact h1
          have h1lt : 1 < ‖x - y‖ := lt_of_le_of_ne h1le hne.symm
          rw [stableLikeJumpKernel_apply, stableLikeRadialProfile_top_of_one_lt d α ψ h1lt,
            mul_zero, mul_zero]
        rw [hsplit, hzero, add_zero, hsc, Real.rpow_two,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 hr.ne')]
        simpa using (hbase x zero_lt_one).2
    · have hβ_pos : 0 < β.toReal := ENNReal.toReal_pos hβ0 hβtop
      obtain ⟨c_e, hc_e, hexp⟩ := exp_ge_rpow_mul_const hψ.γ₁_pos hβ_pos
      let C : ℝ := L₃ * ω / (2 - α) + L₃ * ω / (L₁ * c_e * α)
      have hC_pos : 0 < C := add_pos (div_pos (mul_pos hL₃ hω) (sub_pos.mpr hα₂))
        (div_pos (mul_pos hL₃ hω) (mul_pos (mul_pos hL₁ hc_e) hα₀))
      refine ⟨C, hC_pos, fun x r hr ↦ ?_⟩
      obtain ⟨hi, hb⟩ := hbase x hr
      refine ⟨hi, ?_⟩
      by_cases hr1 : r ≤ 1
      · have hsc : stableLikeScale β α r = r ^ α := by
          simp [stableLikeScale_def, not_le.mpr hr, hr1]
        rw [hsc, show C * r ^ 2 / r ^ α = C * r ^ (2 - α) by
          rw [mul_div_assoc, ← Real.rpow_two r, ← Real.rpow_sub hr]]
        exact hb.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (div_nonneg (mul_nonneg hL₃.le hω.le)
            (mul_nonneg (mul_nonneg hL₁.le hc_e.le) hα₀.le)))
          (Real.rpow_nonneg hr.le _))
      · push Not at hr1
        have hsc : stableLikeScale β α r = r ^ (2 : ℝ) := by
          simp [stableLikeScale_def, stableLikeAsymptoticScale_def, not_le.mpr hr,
            not_le.mpr hr1, hβ0]
        rw [hsc, Real.rpow_two, mul_div_cancel_right₀ _ (pow_ne_zero 2 hr.ne')]
        have hsplit : ∫ y in Metric.ball x r, ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y =
            (∫ y in Metric.ball x 1, ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y) +
            (∫ y in Metric.ball x r \ Metric.ball x 1,
              ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y) := by
          rw [← setIntegral_union disjoint_sdiff_self_right
              (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
              (hi.mono_set (Metric.ball_subset_ball hr1.le)) (hi.mono_set sdiff_subset),
            union_sdiff_cancel (Metric.ball_subset_ball hr1.le)]
        have hpart1 : ∫ y in Metric.ball x 1, ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
            L₃ * ω / (2 - α) := by
          simpa using (hbase x zero_lt_one).2
        have hcomp := integral_norm_rpow_compl_ball hd (s := -(d : ℝ) - α) (by linarith) zero_lt_one
        have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) x
        have hemb := (MeasurableEquiv.addRight x).measurableEmbedding
        have hpre : (fun z ↦ z + x) ⁻¹' (Metric.ball x 1)ᶜ = (Metric.ball 0 1)ᶜ := by
          ext z; simp [Metric.mem_ball]
        have hint_compl : IntegrableOn (fun y ↦ ‖x - y‖ ^ (-(d : ℝ) - α))
            (Metric.ball x 1)ᶜ volume := by
          rw [← hpres.integrableOn_comp_preimage hemb, hpre]
          exact hcomp.1.congr (ae_of_all _ fun z ↦ by simp [norm_neg])
        have hval_compl : ∫ y in (Metric.ball x 1)ᶜ, ‖x - y‖ ^ (-(d : ℝ) - α) = ω / α := by
          rw [← hpres.setIntegral_preimage_emb hemb, hpre]
          have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖x - (z + x)‖ ^ (-(d : ℝ) - α)) =
              fun z ↦ ‖z‖ ^ (-(d : ℝ) - α) := by ext z; simp [norm_neg]
          rw [hfn, hcomp.2]
          have h1 : (d : ℝ) + (-(d : ℝ) - α) = -α := by ring
          rw [h1, neg_neg, Real.one_rpow]; ring
        have hsph : volume (Metric.sphere x 1) = 0 := Measure.addHaar_sphere volume x 1
        have hpart2 : ∫ y in Metric.ball x r \ Metric.ball x 1,
            ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤ L₃ * ω / (L₁ * c_e * α) := by
          have hsub : Metric.ball x r \ Metric.ball x 1 ⊆ (Metric.ball x 1)ᶜ := fun y hy ↦ hy.2
          have hpt_ae : ∀ᵐ y ∂(volume.restrict (Metric.ball x r \ Metric.ball x 1)),
              ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
                (L₃ / (L₁ * c_e)) * ‖x - y‖ ^ (-(d : ℝ) - α) := by
            filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff
                Metric.isOpen_ball.measurableSet),
              ae_restrict_of_ae (compl_mem_ae_iff.mpr hsph)] with y hy hy_sph
            have h1le : 1 ≤ ‖x - y‖ := by
              have hny := hy.2; simp only [Metric.mem_ball, dist_eq_norm, not_lt] at hny
              rwa [norm_sub_rev]
            have hne : ‖x - y‖ ≠ 1 := fun h1 ↦ hy_sph <| by
              rw [Metric.mem_sphere, dist_eq_norm, norm_sub_rev]; exact h1
            have hxy : 1 < ‖x - y‖ := lt_of_le_of_ne h1le hne.symm
            have hxy0 : 0 < ‖x - y‖ := zero_lt_one.trans hxy
            have hψ_lo : L₁ * c_e * ‖x - y‖ ^ (2 : ℝ) ≤ ψ ‖x - y‖ := by
              have h1 := mul_le_mul_of_nonneg_left (hexp ‖x - y‖ hxy.le) hL₁.le
              have h2 := (hψ.bounds_of_ne_top hβtop hxy).1
              linarith [mul_assoc L₁ c_e (‖x - y‖ ^ (2 : ℝ))]
            have hinv : (ψ ‖x - y‖)⁻¹ ≤ (L₁ * c_e)⁻¹ * (‖x - y‖ ^ 2)⁻¹ := by
              have hpos1 : 0 < L₁ * c_e * ‖x - y‖ ^ 2 := by positivity
              rw [Real.rpow_two] at hψ_lo
              calc (ψ ‖x - y‖)⁻¹ ≤ (L₁ * c_e * ‖x - y‖ ^ 2)⁻¹ :=
                    (inv_le_inv₀ (hpos1.trans_le hψ_lo) hpos1).mpr hψ_lo
                _ = (L₁ * c_e)⁻¹ * (‖x - y‖ ^ 2)⁻¹ := mul_inv _ _
            calc ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y
                ≤ ‖x - y‖ ^ 2 * (L₃ * stableLikeRadialProfile β d α ψ ‖x - y‖) :=
                  mul_le_mul_of_nonneg_left
                    (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ x y).2 (sq_nonneg _)
              _ = ‖x - y‖ ^ 2 * (L₃ * (‖x - y‖ ^ (-(d : ℝ) - α) * (ψ ‖x - y‖)⁻¹)) := by
                  rw [stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hxy0]
              _ ≤ ‖x - y‖ ^ 2 * (L₃ * (‖x - y‖ ^ (-(d : ℝ) - α) *
                    ((L₁ * c_e)⁻¹ * (‖x - y‖ ^ 2)⁻¹))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hxy0.le _)) hL₃.le)
                    (sq_nonneg _)
              _ = (L₃ / (L₁ * c_e)) * ‖x - y‖ ^ (-(d : ℝ) - α) := by
                  have hne2 : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero 2 hxy0.ne'
                  field_simp [hne2]
          calc ∫ y in Metric.ball x r \ Metric.ball x 1,
                ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y
              ≤ ∫ y in Metric.ball x r \ Metric.ball x 1,
                  (L₃ / (L₁ * c_e)) * ‖x - y‖ ^ (-(d : ℝ) - α) :=
                integral_mono_ae (hi.mono_set sdiff_subset)
                  ((hint_compl.mono_set hsub).const_mul _) hpt_ae
            _ ≤ ∫ y in (Metric.ball x 1)ᶜ, (L₃ / (L₁ * c_e)) * ‖x - y‖ ^ (-(d : ℝ) - α) :=
                setIntegral_mono_set (hint_compl.const_mul _)
                  (ae_of_all _ fun y ↦
                    mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
                  hsub.eventuallySubset
            _ = (L₃ / (L₁ * c_e)) * ∫ y in (Metric.ball x 1)ᶜ, ‖x - y‖ ^ (-(d : ℝ) - α) :=
                integral_const_mul _ _
            _ = L₃ * ω / (L₁ * c_e * α) := by
                rw [hval_compl]; field_simp [hL₁.ne', hc_e.ne', hα₀.ne']
        rw [hsplit]; exact add_le_add hpart1 hpart2

/-- Uniform cutoff jump-energy bound: there exists $C > 0$ such that for any $L$-Lipschitz
function $\eta : \mathbb{R}^d \to \mathbb{R}$ with $0 \le \eta \le 1$, any $r > 0$, and any
$x \in \mathbb{R}^d$,
$\int_{\mathbb{R}^d} (\eta(x) - \eta(y))^2 J(x, y)\,dy \le
C (1 + (L r)^2) / \Phi_{\beta,\alpha}(r)$. -/
theorem exists_cutoff_energy_bound {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C > 0, ∀ {L : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzWith L η → (∀ y, 0 ≤ η y ∧ η y ≤ 1) →
      ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
        Integrable (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) volume ∧
          ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
            C * (1 + ((L : ℝ) * r) ^ 2) / stableLikeScale β α r := by
  obtain ⟨C₁, hC₁, htail⟩ := exists_jump_tail_integral_bound hadm
  obtain ⟨C₂, hC₂, hmom⟩ := exists_jump_secondMoment_bound hadm
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun {L} {η} hlip hη x r hr ↦ ?_⟩
  obtain ⟨ht_int, ht_le⟩ := htail x hr
  obtain ⟨hm_int, hm_le⟩ := hmom x hr
  have hmeas : Measurable (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) :=
    ((measurable_const.sub hlip.continuous.measurable).pow_const 2).mul
      ((measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff).comp (measurable_const.prodMk measurable_id))
  have hlip_sq : ∀ y, (η x - η y) ^ 2 ≤ (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := fun y ↦ by
    have h1 := hlip.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at h1
    calc (η x - η y) ^ 2 = |η x - η y| ^ 2 := (sq_abs _).symm
      _ ≤ ((L : ℝ) * ‖x - y‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := mul_pow _ _ 2
  have hone_sq : ∀ y, (η x - η y) ^ 2 ≤ 1 := fun y ↦ by
    have hx := hη x; have hy := hη y
    nlinarith
  have hint_in : IntegrableOn (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y)
      (Metric.ball x r) volume := by
    refine (hm_int.const_mul ((L : ℝ) ^ 2)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hJ := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff x y
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ)]
    exact (mul_le_mul_of_nonneg_right (hlip_sq y) hJ).trans_eq (by ring)
  have hint_out : IntegrableOn (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y)
      (Metric.ball x r)ᶜ volume := by
    refine ht_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hJ := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff x y
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ)]
    exact mul_le_of_le_one_left hJ (hone_sq y)
  have hint_all : Integrable (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y)
      volume := by
    rw [← integrableOn_univ, ← union_compl_self (Metric.ball x r)]
    exact hint_in.union hint_out
  refine ⟨hint_all, ?_⟩
  rw [← setIntegral_univ, ← union_compl_self (Metric.ball x r),
    setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl hint_in hint_out]
  have h1 : ∫ y in Metric.ball x r, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
      (L : ℝ) ^ 2 * (C₂ * r ^ 2 / stableLikeScale β α r) := by
    calc ∫ y in Metric.ball x r, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y
        ≤ ∫ y in Metric.ball x r, (L : ℝ) ^ 2 *
            (‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y) := by
          refine setIntegral_mono_on hint_in (hm_int.const_mul _) Metric.isOpen_ball.measurableSet
            fun y _ ↦ ?_
          have hJ := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
            hadm.hasEllipticHolderJumpCoeff x y
          exact (mul_le_mul_of_nonneg_right (hlip_sq y) hJ).trans_eq (by ring)
      _ = (L : ℝ) ^ 2 * ∫ y in Metric.ball x r, ‖x - y‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y :=
          integral_const_mul _ _
      _ ≤ (L : ℝ) ^ 2 * (C₂ * r ^ 2 / stableLikeScale β α r) :=
          mul_le_mul_of_nonneg_left hm_le (sq_nonneg _)
  have h2 : ∫ y in (Metric.ball x r)ᶜ, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
      C₁ / stableLikeScale β α r := by
    calc ∫ y in (Metric.ball x r)ᶜ, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y
        ≤ ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψ κ x y :=
          setIntegral_mono_on hint_out ht_int Metric.isOpen_ball.measurableSet.compl fun y _ ↦
            mul_le_of_le_one_left (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
              hadm.hasEllipticHolderJumpCoeff x y) (hone_sq y)
      _ ≤ C₁ / stableLikeScale β α r := ht_le
  have hsc : 0 < stableLikeScale β α r := stableLikeScale_pos β α hr
  have hC1 : C₁ ≤ max C₁ C₂ := le_max_left _ _
  have hC2 : C₂ ≤ max C₁ C₂ := le_max_right _ _
  have hsum : (L : ℝ) ^ 2 * (C₂ * r ^ 2 / stableLikeScale β α r) +
      C₁ / stableLikeScale β α r ≤
      max C₁ C₂ * (1 + ((L : ℝ) * r) ^ 2) / stableLikeScale β α r := by
    rw [show (L : ℝ) ^ 2 * (C₂ * r ^ 2 / stableLikeScale β α r) + C₁ / stableLikeScale β α r =
        (C₁ + C₂ * ((L : ℝ) * r) ^ 2) / stableLikeScale β α r by ring]
    refine div_le_div_of_nonneg_right ?_ hsc.le
    nlinarith [sq_nonneg ((L : ℝ) * r)]
  linarith

end TailAndSecondMoment

/-! ### 3. Upper Jump Scaling (UJS) on Euclidean Balls -/

section UJS

/-- **Upper Jump Scaling (UJS) on concentric Euclidean balls**: for every admissible jump kernel,
there exists $C_{\mathrm{UJS}} \ge 1$ such that for all $x_0 \in \mathbb{R}^d$, $0 < r < R$,
$z \in B(x_0, r)$, and $y \in B(x_0, R)^c$,
$J(z, y) \le C_{\mathrm{UJS}}\,(R / (R - r))^d \, \fint_{B(x_0, (R + r)/2)} J(x, y)\,dx$. -/
theorem exists_ujs_ball {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_ujs ≥ (1 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r R : ℝ}, 0 < r → r < R →
      ∀ z ∈ Metric.ball x₀ r, ∀ y ∈ (Metric.ball x₀ R)ᶜ,
        stableLikeJumpKernel β α ψ κ z y ≤
          C_ujs * (R / (R - r)) ^ d / volume.real (Metric.ball x₀ ((R + r) / 2)) *
            ∫ x in Metric.ball x₀ ((R + r) / 2), stableLikeJumpKernel β α ψ κ x y := by
  obtain ⟨L₃, L₄, ρ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL3_ge : 1 ≤ L₃ ^ 2 := by
    have h1 := hκ.lower_le 0 0
    have h2 := hκ.le_upper 0 0
    have hle : L₃⁻¹ ≤ L₃ := h1.trans h2
    have := mul_le_mul_of_nonneg_right hle hκ.L₃_pos.le
    rwa [inv_mul_cancel₀ hκ.L₃_pos.ne', ← sq] at this
  refine ⟨L₃ ^ 2 * 4 ^ d, one_le_mul_of_one_le_of_one_le hL3_ge (one_le_pow₀ (by norm_num)),
    fun x₀ {r R} hr hrR z hz y hy ↦ ?_⟩
  have hR_pos : 0 < R := hr.trans hrR
  have hdiff : 0 < R - r := sub_pos.mpr hrR
  have hmid : 0 < (R + r) / 2 := by linarith
  have hzy_ge : R - r < ‖y - z‖ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    simp only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hy
    have htri : ‖y - x₀‖ ≤ ‖y - z‖ + ‖z - x₀‖ := by
      have : y - x₀ = (y - z) + (z - x₀) := by abel
      rw [this]; exact norm_add_le _ _
    linarith
  have hzy_pos : 0 < ‖y - z‖ := hdiff.trans hzy_ge
  let ρs : ℝ := (R - r) / 4
  have hρs_pos : 0 < ρs := by positivity
  let c : EuclideanSpace ℝ (Fin d) := z + (ρs / ‖y - z‖) • (y - z)
  have hsub : Metric.ball c ρs ⊆ Metric.ball x₀ ((R + r) / 2) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx hz ⊢
    have hc_dist : ‖c - z‖ = ρs := by
      simp only [c, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hρs_pos.le
        hzy_pos.le), div_mul_cancel₀ _ hzy_pos.ne']
    have htri : ‖x - x₀‖ ≤ ‖x - c‖ + ‖c - z‖ + ‖z - x₀‖ := by
      have h1 : x - x₀ = (x - c) + (c - z) + (z - x₀) := by abel
      have h2 := norm_add_le ((x - c) + (c - z)) (z - x₀)
      have h3 := norm_add_le (x - c) (c - z)
      rw [h1]; linarith
    dsimp only [ρs] at hc_dist hx
    linarith
  have hdist_le : ∀ x ∈ Metric.ball c ρs, 0 < ‖x - y‖ ∧ ‖x - y‖ ≤ ‖z - y‖ := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hcy : y - c = (1 - ρs / ‖y - z‖) • (y - z) := by
      simp only [c, sub_smul, one_smul]; abel
    have hfrac_lt : ρs / ‖y - z‖ < 1 / 4 := by
      rw [div_lt_iff₀ hzy_pos]; dsimp only [ρs]; linarith
    have hcoef_pos : 0 < 1 - ρs / ‖y - z‖ := by linarith
    have hcy_norm : ‖y - c‖ = ‖y - z‖ - ρs := by
      rw [hcy, norm_smul, Real.norm_of_nonneg hcoef_pos.le, sub_mul, one_mul,
        div_mul_cancel₀ _ hzy_pos.ne']
    have hxy_le : ‖x - y‖ ≤ ‖z - y‖ := by
      have h1 : ‖x - y‖ ≤ ‖x - c‖ + ‖y - c‖ := by
        rw [norm_sub_rev x y]
        have : y - x = (c - x) + (y - c) := by abel
        rw [this]; exact (norm_add_le _ _).trans (by rw [norm_sub_rev c x])
      rw [norm_sub_rev z y]; linarith
    have hxy_pos : 0 < ‖x - y‖ := by
      have h1 : ‖y - c‖ ≤ ‖y - x‖ + ‖x - c‖ := by
        have : y - c = (y - x) + (x - c) := by abel
        rw [this]; exact norm_add_le _ _
      rw [norm_sub_rev x y]; dsimp only [ρs] at hcy_norm hx; linarith
    exact ⟨hxy_pos, hxy_le⟩
  have hJ_int : IntegrableOn (fun x ↦ stableLikeJumpKernel β α ψ κ x y)
      (Metric.ball x₀ ((R + r) / 2)) volume := by
    have hmeas_x : Measurable (fun x ↦ stableLikeJumpKernel β α ψ κ x y) :=
      (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff).comp (measurable_id.prodMk measurable_const)
    have hfin : volume (Metric.ball x₀ ((R + r) / 2)) ≠ ⊤ :=
      Metric.isBounded_ball.measure_lt_top.ne
    let M : ℝ := L₃ * stableLikeRadialProfile β d α ψ ((R - r) / 2)
    refine (integrableOn_const hfin (C := M)).mono' hmeas_x.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [Real.norm_of_nonneg (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff x y)]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    simp only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hy
    have hxy_ge : (R - r) / 2 < ‖x - y‖ := by
      have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
        have : y - x₀ = (y - x) + (x - x₀) := by abel
        rw [this]; exact norm_add_le _ _
      rw [norm_sub_rev x y]; linarith
    have hhalf_pos : 0 < (R - r) / 2 := div_pos hdiff zero_lt_two
    exact (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ x y).2.trans
      (mul_le_mul_of_nonneg_left
        (stableLikeRadialProfile_antitoneOn d hadm.alpha_pos.le hadm.hasTemperingProfile
          hhalf_pos (hhalf_pos.trans hxy_ge) hxy_ge.le)
        hκ.L₃_pos.le)
  have hpt : ∀ x ∈ Metric.ball c ρs,
      (L₃ ^ 2)⁻¹ * stableLikeJumpKernel β α ψ κ z y ≤ stableLikeJumpKernel β α ψ κ x y := by
    intro x hx
    obtain ⟨hxy_pos, hxy_le⟩ := hdist_le x hx
    have hzy_pos' : 0 < ‖z - y‖ := by rwa [norm_sub_rev]
    have hj_ge := stableLikeRadialProfile_antitoneOn d hadm.alpha_pos.le hadm.hasTemperingProfile
      hxy_pos hzy_pos' hxy_le
    calc (L₃ ^ 2)⁻¹ * stableLikeJumpKernel β α ψ κ z y
        ≤ (L₃ ^ 2)⁻¹ * (L₃ * stableLikeRadialProfile β d α ψ ‖z - y‖) :=
          mul_le_mul_of_nonneg_left
            (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ z y).2 (by positivity)
      _ = L₃⁻¹ * stableLikeRadialProfile β d α ψ ‖z - y‖ := by
          field_simp [hκ.L₃_pos.ne']
      _ ≤ L₃⁻¹ * stableLikeRadialProfile β d α ψ ‖x - y‖ :=
          mul_le_mul_of_nonneg_left hj_ge (inv_nonneg.mpr hκ.L₃_pos.le)
      _ ≤ stableLikeJumpKernel β α ψ κ x y :=
          (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ x y).1
  have hint_sub : ∫ x in Metric.ball c ρs,
      (L₃ ^ 2)⁻¹ * stableLikeJumpKernel β α ψ κ z y ≤
      ∫ x in Metric.ball x₀ ((R + r) / 2), stableLikeJumpKernel β α ψ κ x y := by
    calc ∫ x in Metric.ball c ρs, (L₃ ^ 2)⁻¹ * stableLikeJumpKernel β α ψ κ z y
        ≤ ∫ x in Metric.ball c ρs, stableLikeJumpKernel β α ψ κ x y :=
          setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
            (hJ_int.mono_set hsub) Metric.isOpen_ball.measurableSet hpt
      _ ≤ ∫ x in Metric.ball x₀ ((R + r) / 2), stableLikeJumpKernel β α ψ κ x y :=
          setIntegral_mono_set hJ_int
            (ae_of_all _ fun x ↦ stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
              hadm.hasEllipticHolderJumpCoeff x y)
            hsub.eventuallySubset
  rw [setIntegral_const, smul_eq_mul, volume_real_ball_eq d c hρs_pos] at hint_sub
  have hvol_mid := volume_real_ball_eq d x₀ hmid
  have hunit := volume_real_unitBall_pos d
  have hvol_mid_pos : 0 < volume.real (Metric.ball x₀ ((R + r) / 2)) := by
    rw [hvol_mid]; positivity
  have hratio : ((R + r) / 2) ^ d ≤ (4 * (R / (R - r))) ^ d * ρs ^ d := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ hmid.le ?_ d
    dsimp only [ρs]
    have hcancel : 4 * (R / (R - r)) * ((R - r) / 4) = R := by
      field_simp [hdiff.ne']
    rw [hcancel]; linarith
  have hvol_ratio : volume.real (Metric.ball x₀ ((R + r) / 2)) ≤
      4 ^ d * (R / (R - r)) ^ d *
        (ρs ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
    rw [hvol_mid, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right hratio hunit.le
  have hJ_nn : 0 ≤ stableLikeJumpKernel β α ψ κ z y :=
    stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff z y
  have hI_nn : 0 ≤ ∫ x in Metric.ball x₀ ((R + r) / 2), stableLikeJumpKernel β α ψ κ x y :=
    integral_nonneg fun x ↦ stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff x y
  have hstep : volume.real (Metric.ball x₀ ((R + r) / 2)) *
      stableLikeJumpKernel β α ψ κ z y ≤
      L₃ ^ 2 * 4 ^ d * (R / (R - r)) ^ d *
        ∫ x in Metric.ball x₀ ((R + r) / 2), stableLikeJumpKernel β α ψ κ x y := by
    have h1 := mul_le_mul_of_nonneg_right hvol_ratio hJ_nn
    have h2 : L₃ ^ 2 * (ρs ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ((L₃ ^ 2)⁻¹ * stableLikeJumpKernel β α ψ κ z y)) ≤
        L₃ ^ 2 * ∫ x in Metric.ball x₀ ((R + r) / 2), stableLikeJumpKernel β α ψ κ x y :=
      mul_le_mul_of_nonneg_left hint_sub (by positivity)
    have hsimp : L₃ ^ 2 * (ρs ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ((L₃ ^ 2)⁻¹ * stableLikeJumpKernel β α ψ κ z y)) =
        ρs ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          stableLikeJumpKernel β α ψ κ z y := by
      field_simp [hκ.L₃_pos.ne']
    rw [hsimp] at h2
    calc volume.real (Metric.ball x₀ ((R + r) / 2)) * stableLikeJumpKernel β α ψ κ z y
        ≤ 4 ^ d * (R / (R - r)) ^ d *
            (ρs ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
              stableLikeJumpKernel β α ψ κ z y) := by
          linarith [mul_assoc (4 ^ d * (R / (R - r)) ^ d)
            (ρs ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
            (stableLikeJumpKernel β α ψ κ z y)]
      _ ≤ 4 ^ d * (R / (R - r)) ^ d *
            (L₃ ^ 2 * ∫ x in Metric.ball x₀ ((R + r) / 2), stableLikeJumpKernel β α ψ κ x y) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = L₃ ^ 2 * 4 ^ d * (R / (R - r)) ^ d *
            ∫ x in Metric.ball x₀ ((R + r) / 2), stableLikeJumpKernel β α ψ κ x y := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hvol_mid_pos]
  linarith

end UJS

end ProbabilityTheory

