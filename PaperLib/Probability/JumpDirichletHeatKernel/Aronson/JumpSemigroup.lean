module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt

import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Jump Kernel Radial Integrals, Sub-Markov Semigroup, and Killed-Ball Survival

Under standard Lean axioms, analytic core for Euclidean stable-like jump heat kernels:

* Radial jump integral bounds (`integral_norm_sq_mul_radialProfile_ball_le`,
  `integral_radialProfile_compl_closedBall_le`, `integrable_norm_sq_mul_radialProfile_of_ne_zero`,
  `exists_integral_min_sq_mul_radialProfile_le`) controlled uniformly by `stableLikeScale β α R`.
* Pointwise and $L^2$/$L^1$/$L^\infty$ semigroup operators `jumpSemigroupOn` and `jumpSemigroup`
  for any symmetric sub-Markov transition density on $D \subseteq \mathbb{R}^d$, with symmetry,
  semigroup law, $L^2$-contractivity, $L^1$-contractivity, and spatial continuity of $P_t^D f$ for
  $t > 0$.
* Average killed-ball survival lower bound
  `IsJumpHuntHeatKernel.exists_avg_ball_survival_lower` deduced via the dyadic subadditivity
  identity $2 a(t) - a(2 t) = \|\varphi - P_t^B \varphi\|_2^2 \ge 0$ and the ambient Dirichlet form
  convergence clause.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Radial Jump Kernel Integral Bounds -/

section RadialJumpIntegrals

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- On a centered ball $B(0, r)$ ($r > 0$), $\|z\|^2 j(\|z\|)$ is integrable with bound
$d \omega_d r^{2 - \alpha} / (2 - \alpha)$. -/
theorem integral_norm_sq_mul_radialProfile_ball_le
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 r) volume ∧
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
          ‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖ ≤
        (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (r ^ (2 - α) / (2 - α)) := by
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 - (d : ℝ) - α := by
    rw [hfinrank]; linarith [hadm.alpha_lt_two]
  have hdom : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (2 - (d : ℝ) - α))
      (Metric.ball 0 r) volume :=
    TauCeti.integrableOn_norm_rpow_ball hs
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖) :=
    (continuous_norm.pow 2).measurable.mul
      ((measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
        continuous_norm.measurable)
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖ ≤ ‖z‖ ^ (2 - (d : ℝ) - α) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [stableLikeRadialProfile_of_nonpos, Real.rpow_nonneg]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      calc ‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖
          ≤ ‖z‖ ^ 2 * ‖z‖ ^ (-(d : ℝ) - α) :=
            mul_le_mul_of_nonneg_left
              (stableLikeRadialProfile_le_rpow d α hadm.hasTemperingProfile hz_pos) (sq_nonneg _)
        _ = ‖z‖ ^ (2 : ℝ) * ‖z‖ ^ (-(d : ℝ) - α) := by rw [Real.rpow_two]
        _ = ‖z‖ ^ (2 - (d : ℝ) - α) := by rw [← Real.rpow_add hz_pos]; congr 1; ring
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 r) volume := by
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _))]
    exact hpt z
  refine ⟨hint,
    (setIntegral_mono_on hint hdom Metric.isOpen_ball.measurableSet fun z _ ↦ hpt z).trans_eq ?_⟩
  rw [TauCeti.integral_norm_rpow_ball hs hr.le, hfinrank,
    show (d : ℝ) + (2 - (d : ℝ) - α) = 2 - α by ring]

private lemma volume_sphere_eq_zero {d : ℕ} (hd : 1 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d))
    (r : ℝ) : volume (Metric.sphere x₀ r) = 0 := by
  cases d with
  | zero => omega
  | succ n => exact Measure.addHaar_sphere volume x₀ r

/-- Outside a centered closed ball $\overline{B}(0, r)^c$ ($r > 0$), $j(\|z\|)$ is integrable with
bound $d \omega_d r^{-\alpha} / \alpha$. -/
theorem integral_radialProfile_compl_closedBall_le
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        stableLikeRadialProfile β d α ψ ‖z‖) (Metric.closedBall 0 r)ᶜ volume ∧
      ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
          stableLikeRadialProfile β d α ψ ‖z‖ ≤
        (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (r ^ (-α) / α) := by
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := hadm.nontrivial_space
  have hdom : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-(d : ℝ) - α))
      (Metric.closedBall 0 r)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := r) hr, hfinrank]
    linarith [hadm.alpha_pos]
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖z‖) :=
    (measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
      continuous_norm.measurable
  have hpt : ∀ z ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
      stableLikeRadialProfile β d α ψ ‖z‖ ≤ ‖z‖ ^ (-(d : ℝ) - α) := by
    intro z hz
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
    exact stableLikeRadialProfile_le_rpow d α hadm.hasTemperingProfile (hr.trans hz)
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖z‖) (Metric.closedBall 0 r)ᶜ volume := by
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet.compl] with z hz
    rw [Real.norm_of_nonneg (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)]
    exact hpt z hz
  refine ⟨hint, (setIntegral_mono_on hint hdom
      Metric.isClosed_closedBall.measurableSet.compl hpt).trans_eq ?_⟩
  let f : ℝ → ℝ := (Ioi r).indicator (fun s ↦ s ^ (-(d : ℝ) - α))
  have hconv : ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
      ‖z‖ ^ (-(d : ℝ) - α) = ∫ z : EuclideanSpace ℝ (Fin d), f ‖z‖ := by
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet.compl]
    congr 1; ext z; simp [f, Set.indicator, Metric.mem_closedBall, not_le]
  rw [hconv, MeasureTheory.integral_fun_norm_addHaar volume f]
  have hfin_nat : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [hfin_nat]
  have heq : Set.EqOn (fun s : ℝ ↦ s ^ (d - 1) • f s)
      ((Ioi r).indicator fun s ↦ s ^ (-1 - α)) (Ioi 0) := by
    intro s hs
    by_cases hsr : r < s
    · simp only [f, indicator_of_mem (show s ∈ Ioi r from hsr), smul_eq_mul]
      rw [← Real.rpow_natCast, Nat.cast_sub hadm.one_le_dim, Nat.cast_one, ← Real.rpow_add hs]
      congr 1; ring
    · simp [f, hsr]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hr.le),
    integral_Ioi_rpow_of_lt (by linarith [hadm.alpha_pos]) hr]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have hα_ne : α ≠ 0 := hadm.alpha_pos.ne'
  have hexp : -1 - α + 1 = -α := by ring
  rw [hexp]; field_simp [hα_ne]

/-- In every tempered or truncated regime $\beta \neq 0$, the second moment
$\int_{\mathbb{R}^d} \|z\|^2 j(\|z\|)\,dz$ is finite. -/
theorem integrable_norm_sq_mul_radialProfile_of_ne_zero
    (hadm : IsAdmissibleJumpKernel β α ψ κ) (hβ : β ≠ 0) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖) volume := by
  have hball := (integral_norm_sq_mul_radialProfile_ball_le hadm (r := 2) zero_lt_two).1
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖) :=
    (continuous_norm.pow 2).measurable.mul
      ((measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
        continuous_norm.measurable)
  have hcompl : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume := by
    by_cases htop : β = ⊤
    · subst htop
      refine (integrableOn_zero (μ := volume) (s := (Metric.closedBall 0 1)ᶜ)).congr_fun ?_
        Metric.isClosed_closedBall.measurableSet.compl
      intro z hz
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      simp [stableLikeRadialProfile_top_of_one_lt d α ψ hz]
    · obtain ⟨L₁, L₂, γ₁, γ₂, htemp⟩ := hadm.hasTemperingProfile
      have hβ_pos : 0 < β.toReal := ENNReal.toReal_pos hβ htop
      let m : ℕ := Nat.ceil (3 / β.toReal) + 1
      have hm_ge : 3 ≤ (m : ℝ) * β.toReal := by
        have h1 : 3 / β.toReal ≤ (m : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        exact (div_le_iff₀ hβ_pos).mp h1
      have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := hadm.nontrivial_space
      have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
      let C : ℝ := L₁⁻¹ * ((m.factorial : ℝ) / γ₁ ^ m)
      have hdom : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ C * ‖z‖ ^ (-(d : ℝ) - α - 1))
          (Metric.closedBall 0 1)ᶜ volume := by
        have hpow : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-(d : ℝ) - α - 1))
            (Metric.closedBall 0 1)ᶜ volume := by
          rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := 1) zero_lt_one, hfinrank]
          linarith [hadm.alpha_pos]
        exact hpow.const_mul C
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet.compl] with z hz
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have hz0 : 0 < ‖z‖ := zero_lt_one.trans hz
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
        (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)),
        stableLikeRadialProfile_of_ne_top_of_pos htop d α ψ hz0]
      have hψ_lb : L₁ * Real.exp (γ₁ * ‖z‖ ^ β.toReal) ≤ ψ ‖z‖ :=
        (htemp.bounds_of_ne_top htop hz).1
      have hψ_pos : 0 < L₁ * Real.exp (γ₁ * ‖z‖ ^ β.toReal) :=
        mul_pos htemp.L₁_pos (Real.exp_pos _)
      have hinv_le : (ψ ‖z‖)⁻¹ ≤ L₁⁻¹ * Real.exp (-(γ₁ * ‖z‖ ^ β.toReal)) := by
        calc (ψ ‖z‖)⁻¹ ≤ (L₁ * Real.exp (γ₁ * ‖z‖ ^ β.toReal))⁻¹ := inv_anti₀ hψ_pos hψ_lb
          _ = L₁⁻¹ * (Real.exp (γ₁ * ‖z‖ ^ β.toReal))⁻¹ := mul_inv ..
          _ = L₁⁻¹ * Real.exp (-(γ₁ * ‖z‖ ^ β.toReal)) := by rw [Real.exp_neg]
      have hexp_lb : (γ₁ * ‖z‖ ^ β.toReal) ^ m / (m.factorial : ℝ) ≤
          Real.exp (γ₁ * ‖z‖ ^ β.toReal) :=
        Real.pow_div_factorial_le_exp _ (mul_nonneg htemp.γ₁_pos.le (Real.rpow_nonneg hz0.le _)) m
      have hpow_pos : 0 < (γ₁ * ‖z‖ ^ β.toReal) ^ m / (m.factorial : ℝ) := by
        have hγ₁ := htemp.γ₁_pos
        have hrp := Real.rpow_pos_of_pos hz0 β.toReal
        positivity
      have hexp_inv : Real.exp (-(γ₁ * ‖z‖ ^ β.toReal)) ≤
          ((m.factorial : ℝ) / γ₁ ^ m) * ‖z‖ ^ (-(3 : ℝ)) := by
        have h1 : Real.exp (-(γ₁ * ‖z‖ ^ β.toReal)) ≤
            ((γ₁ * ‖z‖ ^ β.toReal) ^ m / (m.factorial : ℝ))⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ hpow_pos hexp_lb
        have h2 : ((γ₁ * ‖z‖ ^ β.toReal) ^ m / (m.factorial : ℝ))⁻¹ =
            ((m.factorial : ℝ) / γ₁ ^ m) * ‖z‖ ^ (-((m : ℝ) * β.toReal)) := by
          rw [inv_div, mul_pow, ← Real.rpow_natCast (‖z‖ ^ β.toReal) m,
            ← Real.rpow_mul hz0.le, mul_comm β.toReal (m : ℝ), div_mul_eq_div_div,
            div_eq_mul_inv, ← Real.rpow_neg hz0.le]
        rw [h2] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by have hγ₁ := htemp.γ₁_pos; positivity))
        exact Real.rpow_le_rpow_of_exponent_le hz.le (by linarith)
      have hcombine : ‖z‖ ^ 2 * (‖z‖ ^ (-(d : ℝ) - α) * (ψ ‖z‖)⁻¹) ≤
          C * (‖z‖ ^ 2 * ‖z‖ ^ (-(d : ℝ) - α) * ‖z‖ ^ (-(3 : ℝ))) := by
        have hstep1 : (ψ ‖z‖)⁻¹ ≤ C * ‖z‖ ^ (-(3 : ℝ)) :=
          hinv_le.trans
            ((mul_le_mul_of_nonneg_left hexp_inv (inv_nonneg.mpr htemp.L₁_pos.le)).trans_eq
              (by dsimp only [C]; ring))
        have hnn : 0 ≤ ‖z‖ ^ 2 * ‖z‖ ^ (-(d : ℝ) - α) := by positivity
        calc ‖z‖ ^ 2 * (‖z‖ ^ (-(d : ℝ) - α) * (ψ ‖z‖)⁻¹)
            = (‖z‖ ^ 2 * ‖z‖ ^ (-(d : ℝ) - α)) * (ψ ‖z‖)⁻¹ := by ring
          _ ≤ (‖z‖ ^ 2 * ‖z‖ ^ (-(d : ℝ) - α)) * (C * ‖z‖ ^ (-(3 : ℝ))) :=
              mul_le_mul_of_nonneg_left hstep1 hnn
          _ = C * (‖z‖ ^ 2 * ‖z‖ ^ (-(d : ℝ) - α) * ‖z‖ ^ (-(3 : ℝ))) := by ring
      refine hcombine.trans_eq ?_
      congr 1
      rw [← Real.rpow_two ‖z‖, ← Real.rpow_add hz0, ← Real.rpow_add hz0]
      congr 1; ring
  have hunion : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∪
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = Set.univ := by
    ext z
    simp only [mem_union, Metric.mem_ball, mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, mem_univ, iff_true, not_le]
    rcases le_or_gt ‖z‖ 1 with h | h; exacts [Or.inl (by linarith), Or.inr h]
  rw [← integrableOn_univ, ← hunion]
  exact hball.union hcompl

/-- Unified scale-adapted jump integral bound: there exists $C > 0$ such that for all $R > 0$,
$\int_{\mathbb{R}^d} \min((\|z\|/R)^2, 1)\,j(\|z\|)\,dz \le C / \Phi_{\beta, \alpha}(R)$. -/
theorem exists_integral_min_sq_mul_radialProfile_le
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C > 0, ∀ R > 0,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
          min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖) volume ∧
        ∫ z : EuclideanSpace ℝ (Fin d),
            min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖ ≤
          C / stableLikeScale β α R := by
  let ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω : 0 < ω := volume_real_unitBall_pos d
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr hadm.one_le_dim
  have hα0 := hadm.alpha_pos
  have hα2 := hadm.alpha_lt_two
  let C₁ : ℝ := (d : ℝ) * ω * ((2 - α)⁻¹ + α⁻¹)
  have hC₁ : 0 < C₁ := by
    have h1 : 0 < (2 - α)⁻¹ := inv_pos.mpr (by linarith)
    have h2 : 0 < α⁻¹ := inv_pos.mpr hα0
    positivity
  have hsmall_bound : ∀ R > 0,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
          min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖) volume ∧
        ∫ z : EuclideanSpace ℝ (Fin d),
            min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖ ≤
          C₁ / R ^ α := by
    intro R hR
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖
    have hf_meas : Measurable f :=
      (((continuous_norm.div_const R).pow 2).min continuous_const).measurable.mul
        ((measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
          continuous_norm.measurable)
    have hf_nn : ∀ z, 0 ≤ f z := fun z ↦
      mul_nonneg (le_min (sq_nonneg _) zero_le_one)
        (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
    obtain ⟨hball_int, hball_le⟩ := integral_norm_sq_mul_radialProfile_ball_le hadm hR
    obtain ⟨hcompl_int, hcompl_le⟩ := integral_radialProfile_compl_closedBall_le hadm hR
    have hclosed_ae : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R : Set _) =ᵐ[volume]
        Metric.ball 0 R := by
      have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆ Metric.closedBall 0 R :=
        Metric.ball_subset_closedBall
      have hdiff : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 R =
          Metric.sphere 0 R := Metric.closedBall_sdiff_ball
      have hnull : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R) = 0 :=
        volume_sphere_eq_zero hadm.one_le_dim 0 R
      exact ae_eq_set.mpr ⟨by rw [hdiff]; exact hnull,
        by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩
    have h_in : IntegrableOn f (Metric.closedBall 0 R) volume := by
      rw [integrableOn_congr_set_ae hclosed_ae]
      refine (hball_int.const_mul (R ^ (-(2 : ℝ)))).mono' hf_meas.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (hf_nn z)]; dsimp only [f]
      calc min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖
          ≤ (‖z‖ / R) ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _)
              (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
        _ = R ^ (-(2 : ℝ)) * (‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖) := by
            rw [div_pow, Real.rpow_neg hR.le, Real.rpow_two]; ring
    have h_out : IntegrableOn f (Metric.closedBall 0 R)ᶜ volume := by
      refine hcompl_int.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (hf_nn z)]; dsimp only [f]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)).trans_eq (one_mul _)
    have hint_all : Integrable f volume := by
      rw [← integrableOn_univ,
        ← union_compl_self (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)]
      exact h_in.union h_out
    refine ⟨hint_all, ?_⟩
    rw [← setIntegral_univ,
      ← union_compl_self (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R),
      setIntegral_union disjoint_compl_right
        Metric.isClosed_closedBall.measurableSet.compl h_in h_out]
    have hin_le : ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, f z ≤
        (d : ℝ) * ω * (2 - α)⁻¹ / R ^ α := by
      rw [setIntegral_congr_set hclosed_ae]
      have h1 : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, f z ≤
          R ^ (-(2 : ℝ)) * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
            ‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (h_in.congr_set_ae hclosed_ae.symm) (hball_int.const_mul _)
          Metric.isOpen_ball.measurableSet fun z _ ↦ ?_
        dsimp only [f]
        calc min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖
            ≤ (‖z‖ / R) ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖ :=
              mul_le_mul_of_nonneg_right (min_le_left _ _)
                (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
          _ = R ^ (-(2 : ℝ)) * (‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖) := by
              rw [div_pow, Real.rpow_neg hR.le, Real.rpow_two]; ring
      refine h1.trans ((mul_le_mul_of_nonneg_left hball_le (Real.rpow_nonneg hR.le _)).trans_eq ?_)
      have hpow : R ^ (-(2 : ℝ)) * R ^ (2 - α) = (R ^ α)⁻¹ := by
        rw [← Real.rpow_add hR, show -(2 : ℝ) + (2 - α) = -α by ring, Real.rpow_neg hR.le]
      calc R ^ (-(2 : ℝ)) * ((d : ℝ) * ω * (R ^ (2 - α) / (2 - α)))
          = (d : ℝ) * ω * (2 - α)⁻¹ * (R ^ (-(2 : ℝ)) * R ^ (2 - α)) := by ring
        _ = (d : ℝ) * ω * (2 - α)⁻¹ / R ^ α := by rw [hpow, div_eq_mul_inv]
    have hout_le : ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, f z ≤
        (d : ℝ) * ω * α⁻¹ / R ^ α := by
      have h1 : ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, f z ≤
          ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
            stableLikeRadialProfile β d α ψ ‖z‖ :=
        setIntegral_mono_on h_out hcompl_int Metric.isClosed_closedBall.measurableSet.compl
          fun z _ ↦
            (mul_le_mul_of_nonneg_right (min_le_right _ _)
              (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)).trans_eq (one_mul _)
      refine h1.trans (hcompl_le.trans_eq ?_)
      rw [Real.rpow_neg hR.le]; ring
    have hsum : (d : ℝ) * ω * (2 - α)⁻¹ / R ^ α + (d : ℝ) * ω * α⁻¹ / R ^ α = C₁ / R ^ α := by
      dsimp only [C₁]; ring
    linarith
  by_cases hβ : β = 0
  · subst hβ
    refine ⟨C₁, hC₁, fun R hR ↦ ?_⟩
    rw [stableLikeScale_zero_left, stableLikeAsymptoticScale_zero_of_pos α hR]
    exact hsmall_bound R hR
  · have hM2 := integrable_norm_sq_mul_radialProfile_of_ne_zero hadm hβ
    let M₂ := ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖
    refine ⟨max C₁ M₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun R hR ↦ ?_⟩
    obtain ⟨hint, hle⟩ := hsmall_bound R hR
    refine ⟨hint, ?_⟩
    by_cases hR1 : R ≤ 1
    · rw [stableLikeScale_of_mem_Ioc β α ⟨hR, hR1⟩]
      exact hle.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR.le _))
    · push Not at hR1
      rw [stableLikeScale_of_one_lt β α hR1,
        stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hR, Real.rpow_two]
      have h1 : ∫ z : EuclideanSpace ℝ (Fin d),
            min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖ ≤
          (R ^ 2)⁻¹ * M₂ := by
        dsimp only [M₂]
        rw [← integral_const_mul]
        refine integral_mono hint (hM2.const_mul _) fun z ↦ ?_
        calc min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖
            ≤ (‖z‖ / R) ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖ :=
              mul_le_mul_of_nonneg_right (min_le_left _ _)
                (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
          _ = (R ^ 2)⁻¹ * (‖z‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖z‖) := by
              rw [div_pow]; ring
      refine h1.trans ?_
      rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg R)

end RadialJumpIntegrals

/-! ### 2. Sub-Markov Kernel Semigroup on $\mathbb{R}^d$ -/

section JumpKernelSemigroup

variable {d : ℕ}

/-- Pointwise kernel semigroup operator $(P_t^D f)(x) = \int_D p(t, x, y) f(y)\,dy$ for $t > 0$
and $\mathbf{1}_D(x) f(x)$ for $t \le 0$. -/
noncomputable def jumpSemigroupOn
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then ∫ y in D, p t x y * f y else D.indicator f x

/-- Whole-space kernel semigroup operator $(P_t f)(x) = \int_{\mathbb{R}^d} p(t, x, y) f(y)\,dy$
for $t > 0$ and $f(x)$ for $t \le 0$. -/
noncomputable def jumpSemigroup
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then ∫ y, p t x y * f y else f x

/-- `jumpSemigroup` agrees with `jumpSemigroupOn` on `Set.univ`. -/
lemma jumpSemigroup_eq_jumpSemigroupOn_univ
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpSemigroup p t f = jumpSemigroupOn p Set.univ t f := by
  ext x; simp [jumpSemigroup, jumpSemigroupOn]

/-- Pointwise evaluation of `jumpSemigroupOn` for $t > 0$. -/
lemma jumpSemigroupOn_of_pos {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ} (ht : 0 < t)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    jumpSemigroupOn p D t f x = ∫ y in D, p t x y * f y := by
  simp [jumpSemigroupOn, ht]

/-- Pointwise evaluation of `jumpSemigroup` for $t > 0$. -/
lemma jumpSemigroup_of_pos {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} (ht : 0 < t) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    jumpSemigroup p t f x = ∫ y, p t x y * f y := by
  simp [jumpSemigroup, ht]

/-- Definitional evaluation formula for `jumpSemigroup`. -/
lemma jumpSemigroup_def {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    jumpSemigroup p t f x = if 0 < t then ∫ y, p t x y * f y else f x := rfl

/-- At $t = 0$, `jumpSemigroup` is the identity. -/
@[simp] lemma jumpSemigroup_zero
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpSemigroup p 0 f = f := by
  ext x; simp [jumpSemigroup]

section SubMarkovProperties

variable {D : Set (EuclideanSpace ℝ (Fin d))}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Every spatial slice $y \mapsto p(t, x, y)$ belongs to $L^2(D)$ with squared norm $p(2t, x, x)$.
-/
lemma memLp_two_slice_of_isSymmetricSubMarkovDensity
    (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun y ↦ p t x y) 2 (volume.restrict D) ∧
      ∫ y in D, (p t x y) ^ 2 = p (t + t) x x := by
  have hm : Measurable (fun y ↦ p t x y) :=
    hp.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hsq_eq : (fun y ↦ (p t x y) ^ 2) = fun y ↦ p t x y * p t y x := by
    ext y; rw [sq, hp.symm ht y x]
  have hint : IntegrableOn (fun y ↦ (p t x y) ^ 2) D volume := by
    rw [hsq_eq]; exact hp.integrableOn_mul ht ht x x
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hint, ?_⟩
  rw [hsq_eq, ← hp.chapmanKolmogorov ht ht x x]

/-- For $f \in L^2(\mathbb{R}^d)$ and $t > 0$, $y \mapsto p(t, x, y) f(y)$ is integrable on $D$. -/
lemma integrableOn_mul_of_memLp (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ p t x y * f y) D volume :=
  (memLp_two_slice_of_isSymmetricSubMarkovDensity hp ht x).1.integrable_mul (hf.restrict D)

/-- Exterior vanishing of `jumpSemigroupOn`: $P_t^D f(x) = 0$ for $x \notin D$. -/
lemma jumpSemigroupOn_eq_zero_of_notMem (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ}
    (_ht : 0 ≤ t) (f : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ D) :
    jumpSemigroupOn p D t f x = 0 := by
  by_cases ht0 : 0 < t
  · rw [jumpSemigroupOn_of_pos ht0]
    have h0 : ∀ y, p t x y * f y = 0 := fun y ↦ by
      rw [hp.eq_zero_of_notMem ht0 (Or.inl hx), zero_mul]
    simp [h0]
  · simp [jumpSemigroupOn, ht0, hx]

/-- Joint product integrability of $(x, y) \mapsto p(t, x, y) h(y)$ on $D \times D$ for every
nonnegative integrable $h$. -/
lemma integrableOn_prod_kernel_mul_nonneg (hp : IsSymmetricSubMarkovDensity D p volume)
    {t : ℝ} (ht : 0 < t) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IntegrableOn h D volume)
    (hh_nn : ∀ y, 0 ≤ h y) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p t q.1 q.2 * h q.2) ((volume.restrict D).prod (volume.restrict D)) := by
  have hp_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2) := hp.measurable.comp (measurable_const.prodMk measurable_id)
  have hh_snd : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ h q.2)
      ((volume.restrict D).prod (volume.restrict D)) :=
    hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hsm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p t q.1 q.2 * h q.2)
      ((volume.restrict D).prod (volume.restrict D)) :=
    hp_m.aestronglyMeasurable.mul hh_snd
  rw [integrable_prod_iff' hsm]
  refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
  · have hsym : (fun x ↦ p t x y * h y) = fun x ↦ p t y x * h y := by
      ext x; rw [hp.symm ht x y]
    rw [hsym]; exact (hp.integrableOn ht y).mul_const _
  · refine hh.mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact (hsm.norm.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right'
    · have hpt : (fun x ↦ ‖p t x y * h y‖) = fun x ↦ p t y x * h y := by
        ext x; rw [hp.symm ht x y, Real.norm_of_nonneg (mul_nonneg (hp.nonneg ht y x) (hh_nn y))]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hpt, integral_mul_const]
      exact mul_le_of_le_one_left (hh_nn y) (hp.survivalProb_le_one ht y)

/-- Strong measurability of `jumpSemigroupOn p D t f` for $f \in L^2(\mathbb{R}^d)$. -/
lemma aestronglyMeasurable_jumpSemigroupOn (hp : IsSymmetricSubMarkovDensity D p volume)
    {t : ℝ} (_ht : 0 ≤ t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    AEStronglyMeasurable (jumpSemigroupOn p D t f) volume := by
  by_cases ht0 : 0 < t
  · have hp_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p t q.1 q.2) := hp.measurable.comp (measurable_const.prodMk measurable_id)
    have hf_snd : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f q.2)
        (volume.prod (volume.restrict D)) :=
      (hf.restrict D).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hsm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p t q.1 q.2 * f q.2)
        (volume.prod (volume.restrict D)) :=
      hp_m.aestronglyMeasurable.mul hf_snd
    have hrew : jumpSemigroupOn p D t f = fun x ↦ ∫ y in D, p t x y * f y :=
      funext (jumpSemigroupOn_of_pos ht0 f)
    rw [hrew]; exact hsm.integral_prod_right'
  · have hrew : jumpSemigroupOn p D t f = D.indicator f := by
      ext x; simp [jumpSemigroupOn, ht0]
    rw [hrew]; exact hf.aestronglyMeasurable.indicator hp.measurableSet

/-- $L^2$-contractivity of `jumpSemigroupOn`: for $f \in L^2(\mathbb{R}^d)$ and $t \ge 0$,
$P_t^D f \in L^2(\mathbb{R}^d)$ and $\int (P_t^D f)^2 \le \int_D f^2 \le \int f^2$. -/
theorem memLp_two_jumpSemigroupOn_and_integral_sq_le
    (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ} (ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    MemLp (jumpSemigroupOn p D t f) 2 volume ∧
      ∫ x, (jumpSemigroupOn p D t f x) ^ 2 ≤ ∫ x in D, (f x) ^ 2 := by
  have hsm := aestronglyMeasurable_jumpSemigroupOn hp ht hf
  by_cases ht0 : 0 < t
  · have hprod := integrableOn_prod_kernel_mul_nonneg hp ht0
      ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).integrableOn
      (fun y ↦ sq_nonneg (f y))
    have hprod_left := (integrable_prod_iff hprod.aestronglyMeasurable).mp hprod
    have hpt_ae : ∀ᵐ x ∂(volume.restrict D),
        (jumpSemigroupOn p D t f x) ^ 2 ≤ ∫ y in D, p t x y * (f y) ^ 2 := by
      filter_upwards [hprod_left.1] with x hx_int
      rw [jumpSemigroupOn_of_pos ht0]
      have hpx_m : Measurable (fun y ↦ p t x y) :=
        hp.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hsqrt_m : Measurable (fun y ↦ Real.sqrt (p t x y)) :=
        Real.continuous_sqrt.measurable.comp hpx_m
      have hmem1 : MemLp (fun y ↦ Real.sqrt (p t x y)) 2 (volume.restrict D) := by
        rw [memLp_two_iff_integrable_sq hsqrt_m.aestronglyMeasurable]
        exact (hp.integrableOn ht0 x).congr (ae_of_all _ fun y ↦ by
          dsimp only; rw [Real.sq_sqrt (hp.nonneg ht0 x y)])
      have hmul_sm : AEStronglyMeasurable (fun y ↦ Real.sqrt (p t x y) * f y)
          (volume.restrict D) :=
        hsqrt_m.aestronglyMeasurable.mul (hf.restrict D).aestronglyMeasurable
      have hmem2 : MemLp (fun y ↦ Real.sqrt (p t x y) * f y) 2 (volume.restrict D) := by
        rw [memLp_two_iff_integrable_sq hmul_sm]
        exact hx_int.congr (ae_of_all _ fun y ↦ by
          dsimp only; rw [mul_pow, Real.sq_sqrt (hp.nonneg ht0 x y)])
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem1 hmem2
      have hlhs : (fun y ↦ Real.sqrt (p t x y) * (Real.sqrt (p t x y) * f y)) =
          fun y ↦ p t x y * f y := by
        ext y; rw [← mul_assoc, Real.mul_self_sqrt (hp.nonneg ht0 x y)]
      have hr1 : (fun y ↦ (Real.sqrt (p t x y)) ^ 2) = fun y ↦ p t x y := by
        ext y; exact Real.sq_sqrt (hp.nonneg ht0 x y)
      have hr2 : (fun y ↦ (Real.sqrt (p t x y) * f y) ^ 2) = fun y ↦ p t x y * (f y) ^ 2 := by
        ext y; rw [mul_pow, Real.sq_sqrt (hp.nonneg ht0 x y)]
      rw [hlhs, hr1, hr2] at hcs
      exact hcs.trans (mul_le_of_le_one_left
        (integral_nonneg fun y ↦ mul_nonneg (hp.nonneg ht0 x y) (sq_nonneg _))
        (hp.survivalProb_le_one ht0 x))
    have hdom_int : IntegrableOn (fun x ↦ ∫ y in D, p t x y * (f y) ^ 2) D volume :=
      hprod_left.2.congr (ae_of_all _ fun x ↦ by
        dsimp only
        have hpt : (fun y ↦ ‖p t x y * (f y) ^ 2‖) = fun y ↦ p t x y * (f y) ^ 2 := by
          ext y; rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg ht0 x y) (sq_nonneg _))]
        rw [hpt])
    have hsq_on : IntegrableOn (fun x ↦ (jumpSemigroupOn p D t f x) ^ 2) D volume := by
      refine hdom_int.mono' (hsm.restrict.pow 2) ?_
      filter_upwards [hpt_ae] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx
    have hsq_ind : D.indicator (fun x ↦ (jumpSemigroupOn p D t f x) ^ 2) =
        fun x ↦ (jumpSemigroupOn p D t f x) ^ 2 := by
      ext x; by_cases hx : x ∈ D
      · simp [hx]
      · simp [hx, jumpSemigroupOn_eq_zero_of_notMem hp ht f hx]
    have hsq_all : Integrable (fun x ↦ (jumpSemigroupOn p D t f x) ^ 2) volume := by
      rw [← hsq_ind]; exact (integrable_indicator_iff hp.measurableSet).mpr hsq_on
    refine ⟨(memLp_two_iff_integrable_sq hsm).mpr hsq_all, ?_⟩
    rw [← hsq_ind, integral_indicator hp.measurableSet]
    have h1 : ∫ x in D, (jumpSemigroupOn p D t f x) ^ 2 ≤
        ∫ x in D, ∫ y in D, p t x y * (f y) ^ 2 := integral_mono_ae hsq_on hdom_int hpt_ae
    have h2 : ∫ x in D, ∫ y in D, p t x y * (f y) ^ 2 =
        ∫ y in D, ∫ x in D, p t x y * (f y) ^ 2 := integral_integral_swap hprod
    rw [h2] at h1
    refine h1.trans ?_
    refine setIntegral_mono_on (hprod.swap.integral_prod_left)
      ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).integrableOn
      hp.measurableSet fun y _ ↦ ?_
    have hsym : (fun x ↦ p t x y * (f y) ^ 2) = fun x ↦ p t y x * (f y) ^ 2 := by
      ext x; rw [hp.symm ht0 x y]
    rw [hsym, integral_mul_const]
    exact mul_le_of_le_one_left (sq_nonneg _) (hp.survivalProb_le_one ht0 y)
  · have hrew : jumpSemigroupOn p D t f = D.indicator f := by
      ext x; simp [jumpSemigroupOn, ht0]
    have hsq_eq : (fun x ↦ (jumpSemigroupOn p D t f x) ^ 2) = D.indicator (fun x ↦ (f x) ^ 2) := by
      ext x; by_cases hx : x ∈ D <;> simp [hrew, hx]
    have hf_sq : Integrable (fun x ↦ (f x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
    have hsq_all : Integrable (fun x ↦ (jumpSemigroupOn p D t f x) ^ 2) volume := by
      rw [hsq_eq]; exact (integrable_indicator_iff hp.measurableSet).mpr hf_sq.integrableOn
    refine ⟨(memLp_two_iff_integrable_sq hsm).mpr hsq_all, ?_⟩
    rw [hsq_eq, integral_indicator hp.measurableSet]

/-- $L^1$-contractivity of `jumpSemigroupOn`: for $f \in L^1(\mathbb{R}^d)$ and $t > 0$,
$P_t^D f \in L^1(\mathbb{R}^d)$ and $\int |P_t^D f| \le \int_D |f|$. -/
theorem integrable_jumpSemigroupOn_and_integral_abs_le
    (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    Integrable (jumpSemigroupOn p D t f) volume ∧
      ∫ x, |jumpSemigroupOn p D t f x| ≤ ∫ x in D, |f x| := by
  have hprod := integrableOn_prod_kernel_mul_nonneg hp ht hf.abs.integrableOn (fun y ↦ abs_nonneg _)
  have hp_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2) := hp.measurable.comp (measurable_const.prodMk measurable_id)
  have hsm : AEStronglyMeasurable (jumpSemigroupOn p D t f) volume := by
    have hf_snd : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f q.2)
        (volume.prod (volume.restrict D)) :=
      hf.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have h1 : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p t q.1 q.2 * f q.2)
        (volume.prod (volume.restrict D)) :=
      hp_m.aestronglyMeasurable.mul hf_snd
    have hrew : jumpSemigroupOn p D t f = fun x ↦ ∫ y in D, p t x y * f y :=
      funext (jumpSemigroupOn_of_pos ht f)
    rw [hrew]; exact h1.integral_prod_right'
  have hprod_left := (integrable_prod_iff hprod.aestronglyMeasurable).mp hprod
  have hdom_int : IntegrableOn (fun x ↦ ∫ y in D, p t x y * |f y|) D volume :=
    hprod_left.2.congr (ae_of_all _ fun x ↦ by
      dsimp only
      have hpt : (fun y ↦ ‖p t x y * |f y|‖) = fun y ↦ p t x y * |f y| := by
        ext y; rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg ht x y) (abs_nonneg _))]
      rw [hpt])
  have hpt_ae : ∀ᵐ x ∂(volume.restrict D),
      |jumpSemigroupOn p D t f x| ≤ ∫ y in D, p t x y * |f y| := by
    filter_upwards [hprod_left.1] with x _
    rw [jumpSemigroupOn_of_pos ht]
    refine (abs_integral_le_integral_abs).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [abs_mul, abs_of_nonneg (hp.nonneg ht x y)]
  have hint_on : IntegrableOn (jumpSemigroupOn p D t f) D volume := by
    refine hdom_int.mono' hsm.restrict ?_
    filter_upwards [hpt_ae] with x hx; rw [Real.norm_eq_abs]; exact hx
  have hind : D.indicator (jumpSemigroupOn p D t f) = jumpSemigroupOn p D t f := by
    ext x; by_cases hx : x ∈ D
    · simp [hx]
    · simp [hx, jumpSemigroupOn_eq_zero_of_notMem hp ht.le f hx]
  have hint_all : Integrable (jumpSemigroupOn p D t f) volume := by
    rw [← hind]; exact (integrable_indicator_iff hp.measurableSet).mpr hint_on
  refine ⟨hint_all, ?_⟩
  have habs_ind : D.indicator (fun x ↦ |jumpSemigroupOn p D t f x|) =
      fun x ↦ |jumpSemigroupOn p D t f x| := by
    ext x; by_cases hx : x ∈ D
    · simp [hx]
    · simp [hx, jumpSemigroupOn_eq_zero_of_notMem hp ht.le f hx]
  rw [← habs_ind, integral_indicator hp.measurableSet]
  have h1 : ∫ x in D, |jumpSemigroupOn p D t f x| ≤ ∫ x in D, ∫ y in D, p t x y * |f y| :=
    integral_mono_ae hint_on.abs hdom_int hpt_ae
  rw [integral_integral_swap hprod] at h1
  refine h1.trans ?_
  refine setIntegral_mono_on (hprod.swap.integral_prod_left) hf.abs.integrableOn hp.measurableSet
    fun y _ ↦ ?_
  have hsym : (fun x ↦ p t x y * |f y|) = fun x ↦ p t y x * |f y| := by
    ext x; rw [hp.symm ht x y]
  rw [hsym, integral_mul_const]
  exact mul_le_of_le_one_left (abs_nonneg _) (hp.survivalProb_le_one ht y)

/-- Symmetry $\int_D g(x) (P_t^D f)(x)\,dx = \int_D (P_t^D g)(x) f(x)\,dx$ for $f, g \in L^2$. -/
theorem integral_mul_jumpSemigroupOn_symm (hp : IsSymmetricSubMarkovDensity D p volume)
    {t : ℝ} (_ht : 0 ≤ t) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x in D, g x * jumpSemigroupOn p D t f x = ∫ x in D, jumpSemigroupOn p D t g x * f x := by
  by_cases ht0 : 0 < t
  · have hprod_f := integrableOn_prod_kernel_mul_nonneg hp ht0
      ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).integrableOn
      (fun y ↦ sq_nonneg _)
    have hprod_g_sw := integrableOn_prod_kernel_mul_nonneg hp ht0
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg).integrableOn
      (fun y ↦ sq_nonneg _)
    have hprod_g : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p t q.1 q.2 * (g q.1) ^ 2) ((volume.restrict D).prod (volume.restrict D)) :=
      hprod_g_sw.swap.congr (ae_of_all _ fun q ↦ by
        dsimp only [Function.comp_apply, Prod.swap]; rw [hp.symm ht0 q.2 q.1])
    have hp_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p t q.1 q.2) := hp.measurable.comp (measurable_const.prodMk measurable_id)
    have hg_fst : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g q.1)
        ((volume.restrict D).prod (volume.restrict D)) :=
      (hg.restrict D).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hf_snd : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f q.2)
        ((volume.restrict D).prod (volume.restrict D)) :=
      (hf.restrict D).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hsm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          g q.1 * (p t q.1 q.2 * f q.2)) ((volume.restrict D).prod (volume.restrict D)) :=
      hg_fst.mul (hp_m.aestronglyMeasurable.mul hf_snd)
    have hprod : Integrable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          g q.1 * (p t q.1 q.2 * f q.2)) ((volume.restrict D).prod (volume.restrict D)) := by
      refine (hprod_g.add hprod_f).mono' hsm (ae_of_all _ fun q ↦ ?_)
      have hp0 := hp.nonneg ht0 q.1 q.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp0]
      have hab : |g q.1| * |f q.2| ≤ (g q.1) ^ 2 + (f q.2) ^ 2 := by
        have hsq : (|g q.1| - |f q.2|) ^ 2 = (g q.1) ^ 2 - 2 * |g q.1| * |f q.2| + (f q.2) ^ 2 := by
          rw [sub_sq, sq_abs, sq_abs]
        nlinarith [sq_nonneg (|g q.1| - |f q.2|), hsq]
      calc |g q.1| * (p t q.1 q.2 * |f q.2|) = p t q.1 q.2 * (|g q.1| * |f q.2|) := by ring
        _ ≤ p t q.1 q.2 * ((g q.1) ^ 2 + (f q.2) ^ 2) := mul_le_mul_of_nonneg_left hab hp0
        _ = p t q.1 q.2 * (g q.1) ^ 2 + p t q.1 q.2 * (f q.2) ^ 2 := by ring
    simp only [jumpSemigroupOn_of_pos ht0]
    have h1 : ∫ x in D, g x * ∫ y in D, p t x y * f y =
        ∫ x in D, ∫ y in D, g x * (p t x y * f y) :=
      integral_congr_ae (ae_of_all _ fun x ↦ (integral_const_mul _ _).symm)
    rw [h1, integral_integral_swap hprod]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hpt : (fun x ↦ g x * (p t x y * f y)) = fun x ↦ (p t y x * g x) * f y := by
      ext x; rw [hp.symm ht0 x y]; ring
    rw [hpt, integral_mul_const]
  · refine setIntegral_congr_fun hp.measurableSet fun x hx ↦ ?_
    simp [jumpSemigroupOn, ht0, hx, mul_comm]

/-- Pointwise semigroup composition $P_s^D (P_t^D f)(x) = P_{s + t}^D f(x)$ for $s, t > 0$ and
$f \in L^2(\mathbb{R}^d)$. -/
theorem jumpSemigroupOn_comp (hp : IsSymmetricSubMarkovDensity D p volume) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    jumpSemigroupOn p D s (jumpSemigroupOn p D t f) x = jumpSemigroupOn p D (s + t) f x := by
  rw [jumpSemigroupOn_of_pos hs, jumpSemigroupOn_of_pos (add_pos hs ht)]
  have hps_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p s x q.1 * p t q.1 q.2) :=
    (hp.measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).mul
      (hp.measurable.comp (measurable_const.prodMk measurable_id))
  have hf_snd : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f q.2)
      ((volume.restrict D).prod (volume.restrict D)) :=
    (hf.restrict D).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hsm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p s x q.1 * (p t q.1 q.2 * f q.2)) ((volume.restrict D).prod (volume.restrict D)) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p s x q.1 * (p t q.1 q.2 * f q.2)) =
        fun q ↦ (p s x q.1 * p t q.1 q.2) * f q.2 := by ext q; ring
    rw [heq]; exact hps_m.aestronglyMeasurable.mul hf_snd
  have hprod : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p s x q.1 * (p t q.1 q.2 * f q.2)) ((volume.restrict D).prod (volume.restrict D)) := by
    rw [integrable_prod_iff' hsm]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · have hpt : (fun z ↦ p s x z * (p t z y * f y)) = fun z ↦ (p s x z * p t z y) * f y := by
        ext z; ring
      rw [hpt]; exact (hp.integrableOn_mul hs ht x y).mul_const _
    · have hst := (integrableOn_mul_of_memLp hp (add_pos hs ht) hf x).abs
      refine hst.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hpt : (fun z ↦ ‖p s x z * (p t z y * f y)‖) = fun z ↦ (p s x z * p t z y) * |f y| := by
        ext z
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp.nonneg hs x z),
          abs_of_nonneg (hp.nonneg ht z y), mul_assoc]
      rw [hpt, integral_mul_const, ← hp.chapmanKolmogorov hs ht x y, abs_mul,
        abs_of_nonneg (hp.nonneg (add_pos hs ht) x y)]
  have h1 : ∫ z in D, p s x z * jumpSemigroupOn p D t f z =
      ∫ z in D, ∫ y in D, p s x z * (p t z y * f y) := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [jumpSemigroupOn_of_pos ht, integral_const_mul]
  rw [h1, integral_integral_swap hprod]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hpt : (fun z ↦ p s x z * (p t z y * f y)) = fun z ↦ (p s x z * p t z y) * f y := by
    ext z; ring
  rw [hpt, integral_mul_const, ← hp.chapmanKolmogorov hs ht x y]

/-- Positivity preservation of `jumpSemigroupOn`. -/
lemma jumpSemigroupOn_nonneg (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ} (_ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ y, 0 ≤ f y) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ jumpSemigroupOn p D t f x := by
  by_cases ht0 : 0 < t
  · rw [jumpSemigroupOn_of_pos ht0]
    exact integral_nonneg fun y ↦ mul_nonneg (hp.nonneg ht0 x y) (hf y)
  · simp only [jumpSemigroupOn, ht0, ↓reduceIte]
    by_cases hx : x ∈ D
    · simp [hx, hf x]
    · simp [hx]

/-- Constant upper bound preservation of `jumpSemigroupOn` for $0 \le f \le M$. -/
lemma jumpSemigroupOn_le_const (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ} (_ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : MemLp f 2 volume)
    (hfb : ∀ y, f y ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    jumpSemigroupOn p D t f x ≤ M := by
  by_cases ht0 : 0 < t
  · rw [jumpSemigroupOn_of_pos ht0]
    have hle : ∫ y in D, p t x y * f y ≤ ∫ y in D, p t x y * M :=
      integral_mono (integrableOn_mul_of_memLp hp ht0 hf x) ((hp.integrableOn ht0 x).mul_const M)
        fun y ↦ mul_le_mul_of_nonneg_left (hfb y) (hp.nonneg ht0 x y)
    refine hle.trans ?_
    rw [integral_mul_const]
    exact mul_le_of_le_one_left hM (hp.survivalProb_le_one ht0 x)
  · simp only [jumpSemigroupOn, ht0, ↓reduceIte]
    by_cases hx : x ∈ D
    · simp [hx, hfb x]
    · simp [hx, hM]

/-- Spatial continuity of $x \mapsto (P_t^D f)(x)$ on $D$ for $t > 0$ and $f \in L^2(\mathbb{R}^d)$
whenever $(t, x, y) \mapsto p(t, x, y)$ is continuous on $(0, \infty) \times D \times D$. -/
theorem continuousOn_jumpSemigroupOn (hp : IsSymmetricSubMarkovDensity D p volume)
    (hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ (D ×ˢ D)))
    {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    ContinuousOn (jumpSemigroupOn p D t f) D := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let I : ℝ := ∫ y in D, (f y) ^ 2
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have h2t : 0 < t + t := add_pos ht ht
  have hcont_2t : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p (t + t) q.1 q.2) (D ×ˢ D) :=
    hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hq ↦ ⟨h2t, hq⟩
  have hdiff_cont : ContinuousOn (fun x' : EuclideanSpace ℝ (Fin d) ↦
      p (t + t) x x - 2 * p (t + t) x x' + p (t + t) x' x') D := by
    have h1 : ContinuousOn (fun x' ↦ p (t + t) x x') D :=
      hcont_2t.comp (continuous_const.prodMk continuous_id).continuousOn fun x' hx' ↦ ⟨hx, hx'⟩
    have h2 : ContinuousOn (fun x' ↦ p (t + t) x' x') D :=
      hcont_2t.comp (continuous_id.prodMk continuous_id).continuousOn fun x' hx' ↦ ⟨hx', hx'⟩
    exact (continuousOn_const.sub (continuousOn_const.mul h1)).add h2
  have hval0 : p (t + t) x x - 2 * p (t + t) x x + p (t + t) x x = 0 := by ring
  let η : ℝ := ε ^ 2 / (I + 1)
  have hη : 0 < η := div_pos (sq_pos_of_pos hε) (by linarith)
  have hlim := Metric.tendsto_nhdsWithin_nhds.mp (hdiff_cont x hx).tendsto η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim
  refine ⟨δ, hδ_pos, fun x' hx' hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm, jumpSemigroupOn_of_pos ht, jumpSemigroupOn_of_pos ht,
    ← integral_sub (integrableOn_mul_of_memLp hp ht hf x) (integrableOn_mul_of_memLp hp ht hf x')]
  have hsub_pt : (fun y ↦ p t x y * f y - p t x' y * f y) =
      fun y ↦ (p t x y - p t x' y) * f y := by ext y; ring
  rw [hsub_pt]
  have hmem_diff : MemLp (fun y ↦ p t x y - p t x' y) 2 (volume.restrict D) :=
    (memLp_two_slice_of_isSymmetricSubMarkovDensity hp ht x).1.sub
      (memLp_two_slice_of_isSymmetricSubMarkovDensity hp ht x').1
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem_diff (hf.restrict D)
  have hnorm_sq : ∫ y in D, (p t x y - p t x' y) ^ 2 =
      p (t + t) x x - 2 * p (t + t) x x' + p (t + t) x' x' := by
    have hpt : (fun y ↦ (p t x y - p t x' y) ^ 2) =
        fun y ↦ ((p t x y) ^ 2 - 2 * (p t x y * p t y x')) + (p t x' y) ^ 2 := by
      ext y; rw [hp.symm ht y x']; ring
    have h1 : IntegrableOn (fun y ↦ (p t x y) ^ 2) D volume :=
      (memLp_two_iff_integrable_sq
        (memLp_two_slice_of_isSymmetricSubMarkovDensity hp ht x).1.aestronglyMeasurable).mp
        (memLp_two_slice_of_isSymmetricSubMarkovDensity hp ht x).1
    have h2 : IntegrableOn (fun y ↦ (p t x' y) ^ 2) D volume :=
      (memLp_two_iff_integrable_sq
        (memLp_two_slice_of_isSymmetricSubMarkovDensity hp ht x').1.aestronglyMeasurable).mp
        (memLp_two_slice_of_isSymmetricSubMarkovDensity hp ht x').1
    have h3 : IntegrableOn (fun y ↦ 2 * (p t x y * p t y x')) D volume :=
      (hp.integrableOn_mul ht ht x x').const_mul 2
    have h13 : IntegrableOn (fun y ↦ (p t x y) ^ 2 - 2 * (p t x y * p t y x')) D volume := h1.sub h3
    rw [hpt, integral_add h13 h2, integral_sub h1 h3, integral_const_mul,
      (memLp_two_slice_of_isSymmetricSubMarkovDensity hp ht x).2,
      (memLp_two_slice_of_isSymmetricSubMarkovDensity hp ht x').2,
      ← hp.chapmanKolmogorov ht ht x x']
  rw [hnorm_sq] at hcs
  have hsmall := hδ hx' hdist
  rw [Real.dist_eq, hval0, sub_zero] at hsmall
  have hdiff_le : p (t + t) x x - 2 * p (t + t) x x' + p (t + t) x' x' < η :=
    (le_abs_self _).trans_lt hsmall
  have hsq_lt : |∫ y in D, (p t x y - p t x' y) * f y| ^ 2 < ε ^ 2 := by
    rw [sq_abs]
    have h1 : (p (t + t) x x - 2 * p (t + t) x x' + p (t + t) x' x') * I ≤ η * I :=
      mul_le_mul_of_nonneg_right hdiff_le.le hI_nn
    have h2 : η * I < ε ^ 2 := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < I + 1)]
      nlinarith [sq_pos_of_pos hε]
    exact hcs.trans_lt (h1.trans_lt h2)
  nlinarith [abs_nonneg (∫ y in D, (p t x y - p t x' y) * f y)]

end SubMarkovProperties

end JumpKernelSemigroup

/-! ### 3. Average Killed-Ball Survival Lower Bound -/

section AverageKilledBallSurvival

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Radial cutoff bump function on $B(x_0, R / 2)$ equal to $1$ on $B(x_0, R / 4)$, $0$ outside
$B(x_0, R / 2)$, and $(4 / R)$-Lipschitz. -/
noncomputable def ballCutoff (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (min 1 (2 - 4 * ‖z - x₀‖ / R))

lemma ballCutoff_nonneg (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ballCutoff x₀ R z := le_max_left _ _

lemma ballCutoff_le_one (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ballCutoff x₀ R z ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ballCutoff_eq_one_of_le (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z - x₀‖ ≤ R / 4) :
    ballCutoff x₀ R z = 1 := by
  have h1 : 1 ≤ 2 - 4 * ‖z - x₀‖ / R := by
    have : 4 * ‖z - x₀‖ / R ≤ 1 := (div_le_one hR).mpr (by linarith)
    linarith
  simp [ballCutoff, min_eq_left h1]

lemma ballCutoff_eq_zero_of_ge (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin d)} (hz : R / 2 ≤ ‖z - x₀‖) :
    ballCutoff x₀ R z = 0 := by
  have h0 : 2 - 4 * ‖z - x₀‖ / R ≤ 0 := by
    have : 2 ≤ 4 * ‖z - x₀‖ / R := (le_div_iff₀ hR).mpr (by linarith)
    linarith
  simp [ballCutoff, min_eq_right (h0.trans zero_le_one), h0]

lemma lipschitzWith_ballCutoff (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    LipschitzWith (Real.toNNReal (4 / R)) (ballCutoff x₀ R) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  simp only [dist_eq_norm, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 4 / R)]
  have hcl : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b ↦ by
    have h1 := ((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_unitClamp).2 a b
    have heq : ∀ u : ℝ, max 0 (min 1 u) = min (max u 0) 1 := fun u ↦ by
      rcases le_total u 0 with hu0 | hu0
      · rw [min_eq_right (hu0.trans zero_le_one), max_eq_left hu0, max_eq_right hu0,
          min_eq_left zero_le_one]
      · rcases le_total u 1 with hu1 | hu1
        · rw [min_eq_right hu1, max_eq_right hu0, max_eq_left hu0, min_eq_left hu1]
        · rw [min_eq_left hu1, max_eq_right zero_le_one, max_eq_left (zero_le_one.trans hu1),
            min_eq_right hu1]
    simpa only [heq] using h1
  refine (hcl _ _).trans ?_
  have hdiff : (2 - 4 * ‖y - x₀‖ / R) - (2 - 4 * ‖z - x₀‖ / R) =
      -(4 / R) * (‖y - x₀‖ - ‖z - x₀‖) := by ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 4 / R)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (y - x₀) (z - x₀)

lemma tsupport_ballCutoff_subset (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    tsupport (ballCutoff x₀ R) ⊆ Metric.closedBall x₀ (R / 2) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro z hz
  rw [Function.mem_support] at hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hgt; push Not at hgt
  exact hz (ballCutoff_eq_zero_of_ge x₀ hR hgt.le)

lemma hasCompactSupport_ballCutoff (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (ballCutoff x₀ R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (R / 2))
    (subset_closure.trans (tsupport_ballCutoff_subset x₀ hR))

/-- Energy upper bound for `ballCutoff`:
$\mathcal{E}_{\mathbb{R}^d}(\varphi_{x_0, R}, \varphi_{x_0, R}) \le
C R^d / \Phi_{\beta, \alpha}(R)$. -/
theorem exists_ballCutoff_dirichletForm_le (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 < R →
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ (ballCutoff x₀ R) (ballCutoff x₀ R) ≤
        C * R ^ d / stableLikeScale β α R := by
  obtain ⟨L₃, L₄, ρ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_integral_min_sq_mul_radialProfile_le hadm
  let ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω : 0 < ω := volume_real_unitBall_pos d
  let C : ℝ := 32 * L₃ * ω * C₀
  have hC_pos : 0 < C := by have := hκ.L₃_pos; positivity
  refine ⟨C, hC_pos, fun x₀ {R} hR ↦ ?_⟩
  let φ := ballCutoff x₀ R
  have hφ_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ
    (hasCompactSupport_ballCutoff x₀ hR) (lipschitzWith_ballCutoff x₀ hR)
  rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hφ_dom, univ_prod_univ, setIntegral_univ]
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x₀ (R / 2)
  let indS : EuclideanSpace ℝ (Fin d) → ℝ := S.indicator 1
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hS_vol : volume.real S = (R / 2) ^ d * ω := by
    have hnull : volume (Metric.sphere x₀ (R / 2)) = 0 :=
      volume_sphere_eq_zero hadm.one_le_dim x₀ (R / 2)
    have hball_eq : volume S = volume (Metric.ball x₀ (R / 2)) := by
      have hu : S = Metric.ball x₀ (R / 2) ∪ Metric.sphere x₀ (R / 2) :=
        Metric.ball_union_sphere.symm
      rw [hu]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
        (measure_mono subset_union_left)
    rw [measureReal_def, hball_eq, ← measureReal_def, volume_real_ball_eq d x₀ (half_pos hR)]
  have hS_fin : volume S ≠ ⊤ := Metric.isBounded_closedBall.measure_lt_top.ne
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖
  obtain ⟨hg_int, hg_le⟩ := hC₀ R hR
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦
    mul_nonneg (le_min (sq_nonneg _) zero_le_one)
      (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
  have hg_symm : ∀ z, g (-z) = g z := fun z ↦ by simp [g]
  have hg_m : Measurable g :=
    (((continuous_norm.div_const R).pow 2).min continuous_const).measurable.mul
      ((measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
        continuous_norm.measurable)
  have h1_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      indS q.1 * g (q.1 - q.2)) (volume.prod volume) := by
    have hsm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ indS q.1 * g (q.1 - q.2))
        (volume.prod volume) :=
      (((measurable_const.indicator hS_meas).comp measurable_fst).mul
        (hg_m.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    rw [integrable_prod_iff hsm]
    refine ⟨ae_of_all _ fun x ↦ by simpa using (hg_int.comp_sub_left x).const_mul (indS x), ?_⟩
    have hinner : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y, ‖indS x * g (x - y)‖) =
        fun x ↦ indS x * ∫ z, g z := by
      ext x
      have hind_nn : 0 ≤ indS x := by by_cases hx : x ∈ S <;> simp [indS, hx]
      have hpt : (fun y ↦ ‖indS x * g (x - y)‖) = fun y ↦ indS x * g (x - y) :=
        funext fun y ↦ Real.norm_of_nonneg (mul_nonneg hind_nn (hg_nn _))
      rw [hpt, integral_const_mul, integral_sub_left_eq_self g volume x]
    rw [hinner]
    exact ((integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin)).mul_const _
  have h2_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      indS q.2 * g (q.1 - q.2)) (volume.prod volume) :=
    h1_int.swap.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_apply, Prod.swap]
      rw [show q.2 - q.1 = -(q.1 - q.2) by abel, hg_symm])
  have hdom_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (16 * L₃) * (indS q.1 * g (q.1 - q.2) + indS q.2 * g (q.1 - q.2))) (volume.prod volume) :=
    (h1_int.add h2_int).const_mul (16 * L₃)
  have hpt_le : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (φ q.1 - φ q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
        (16 * L₃) * (indS q.1 * g (q.1 - q.2) + indS q.2 * g (q.1 - q.2)) := by
    intro ⟨x, y⟩
    have hJ_ub := (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ x y).2
    have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff x y
    have hind_nn : ∀ z, 0 ≤ indS z := fun z ↦ by by_cases hz : z ∈ S <;> simp [indS, hz]
    by_cases hmem : x ∈ S ∨ y ∈ S
    · have hind_ge : 1 ≤ indS x + indS y := by
        rcases hmem with hx | hy
        · have hx1 : indS x = 1 := by simp [indS, hx]
          linarith [hind_nn y]
        · have hy1 : indS y = 1 := by simp [indS, hy]
          linarith [hind_nn x]
      have hlip : (φ x - φ y) ^ 2 ≤ 16 * (‖x - y‖ / R) ^ 2 := by
        have hdist := (lipschitzWith_ballCutoff x₀ hR).dist_le_mul x y
        rw [Real.dist_eq, dist_eq_norm,
          Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 4 / R)] at hdist
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdist 2
        rw [sq_abs] at hsq
        refine hsq.trans_eq ?_; ring
      have hbdd : (φ x - φ y) ^ 2 ≤ 1 := by
        have h1 : |φ x - φ y| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [ballCutoff_nonneg x₀ R x, ballCutoff_le_one x₀ R x,
            ballCutoff_nonneg x₀ R y, ballCutoff_le_one x₀ R y]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hmin_le : (φ x - φ y) ^ 2 ≤ 16 * min ((‖x - y‖ / R) ^ 2) 1 := by
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 16)]
        exact le_min hlip (hbdd.trans (by norm_num))
      calc (φ x - φ y) ^ 2 * stableLikeJumpKernel β α ψ κ x y
          ≤ (16 * min ((‖x - y‖ / R) ^ 2) 1) * (L₃ * stableLikeRadialProfile β d α ψ ‖x - y‖) :=
            mul_le_mul hmin_le hJ_ub hJ_nn (by positivity)
        _ = (16 * L₃) * g (x - y) := by dsimp only [g]; ring
        _ ≤ (16 * L₃) * ((indS x + indS y) * g (x - y)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hg_nn _) hind_ge)
              (by have := hκ.L₃_pos; positivity)
        _ = (16 * L₃) * (indS x * g (x - y) + indS y * g (x - y)) := by ring
    · push Not at hmem
      have hfx : φ x = 0 := by
        have hx : R / 2 < ‖x - x₀‖ := by
          simpa [S, Metric.mem_closedBall, dist_eq_norm] using hmem.1
        exact ballCutoff_eq_zero_of_ge x₀ hR hx.le
      have hfy : φ y = 0 := by
        have hy : R / 2 < ‖y - x₀‖ := by
          simpa [S, Metric.mem_closedBall, dist_eq_norm] using hmem.2
        exact ballCutoff_eq_zero_of_ge x₀ hR hy.le
      rw [hfx, hfy, sub_self, sq, zero_mul, zero_mul]
      exact mul_nonneg (by have := hκ.L₃_pos; positivity)
        (add_nonneg (mul_nonneg (hind_nn x) (hg_nn _)) (mul_nonneg (hind_nn y) (hg_nn _)))
  have hint_main : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (φ q.1 - φ q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    simpa [univ_prod_univ, integrableOn_univ] using hφ_dom.2
  have hstep := integral_mono hint_main hdom_int hpt_le
  have h1_eval : ∫ q, indS q.1 * g (q.1 - q.2) ∂(volume.prod volume) =
      volume.real S * ∫ z, g z := by
    rw [integral_prod _ h1_int]
    have hinner : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y, indS x * g (x - y)) =
        fun x ↦ indS x * ∫ z, g z := by
      ext x; rw [integral_const_mul, integral_sub_left_eq_self g volume x]
    rw [hinner, integral_mul_const]
    simp [indS, integral_indicator hS_meas]
  have h2_eval : ∫ q, indS q.2 * g (q.1 - q.2) ∂(volume.prod volume) =
      volume.real S * ∫ z, g z := by
    rw [integral_prod_symm _ h2_int]
    have hinner : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ x, indS y * g (x - y)) =
        fun y ↦ indS y * ∫ z, g z := by
      ext y
      have hsym_pt : (fun x ↦ indS y * g (x - y)) = fun x ↦ indS y * g (y - x) := by
        ext x; rw [show x - y = -(y - x) by abel, hg_symm]
      rw [hsym_pt, integral_const_mul, integral_sub_left_eq_self g volume y]
    rw [hinner, integral_mul_const]
    simp [indS, integral_indicator hS_meas]
  rw [integral_const_mul, integral_add h1_int h2_int, h1_eval, h2_eval] at hstep
  have hpow_le : (R / 2) ^ d ≤ R ^ d :=
    pow_le_pow_left₀ (half_pos hR).le (by linarith) d
  have hvol_le : volume.real S ≤ R ^ d * ω := by
    rw [hS_vol]; exact mul_le_mul_of_nonneg_right hpow_le hω.le
  let Ig : ℝ := ∫ z, g z
  have hstep' : ∫ q, (φ q.1 - φ q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
      ∂(volume.prod volume) ≤ (16 * L₃) * (volume.real S * Ig + volume.real S * Ig) := hstep
  calc ∫ q, (φ q.1 - φ q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)
      ≤ (16 * L₃) * (volume.real S * Ig + volume.real S * Ig) := hstep'
    _ = (32 * L₃) * (volume.real S * Ig) := by ring
    _ ≤ (32 * L₃) * ((R ^ d * ω) * (C₀ / stableLikeScale β α R)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul hvol_le hg_le (integral_nonneg hg_nn) (by positivity))
          (by have := hκ.L₃_pos; positivity)
    _ = C * R ^ d / stableLikeScale β α R := by dsimp only [C]; ring

end AverageKilledBallSurvival

end ProbabilityTheory

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section AverageKilledBallSurvival

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Average killed-ball survival lower bound: there exist $\kappa_0 > 0$ and $c_s > 0$ such that
for every $R > 0$, every $t \in (0, \kappa_0\,\Phi_{\beta, \alpha}(R)]$, and every $x_0 \in
\mathbb{R}^d$,
$\int_{B(x_0, R / 2)} \mathrm{survivalProb}\,(p_{B(x_0, R)})\,B(x_0, R)\,t\,z\,dz \ge c_s R^d$. -/
theorem IsJumpHuntHeatKernel.exists_avg_ball_survival_lower
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ κ₀ > 0, ∃ c_s > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 < R →
      ∀ t ∈ Ioc 0 (κ₀ * stableLikeScale β α R),
        c_s * R ^ d ≤ ∫ z in Metric.ball x₀ (R / 2),
          survivalProb (pD (Metric.ball x₀ R)) (Metric.ball x₀ R) t z volume := by
  obtain ⟨C_E, hCE_pos, hCE⟩ := exists_ballCutoff_dirichletForm_le hsys.admissible
  let ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω : 0 < ω := volume_real_unitBall_pos d
  let c₀ : ℝ := (1 / 4 : ℝ) ^ d * ω
  have hc₀ : 0 < c₀ := by positivity
  let κ₀ : ℝ := c₀ / C_E
  have hκ₀ : 0 < κ₀ := div_pos hc₀ hCE_pos
  refine ⟨κ₀, hκ₀, c₀ / 2, half_pos hc₀, fun x₀ {R} hR t ht ↦ ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ R
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity hB_open
  let φ := ballCutoff x₀ R
  have hφ_supp := hasCompactSupport_ballCutoff x₀ hR
  have hφ_lip := lipschitzWith_ballCutoff x₀ hR
  have hφ_tsupp : tsupport φ ⊆ B :=
    (tsupport_ballCutoff_subset x₀ hR).trans (Metric.closedBall_subset_ball (by linarith))
  have hφ_memLp : MemLp φ 2 volume := hφ_lip.continuous.memLp_of_hasCompactSupport hφ_supp
  -- Define `a s := ∫ z in B, φ z * (φ z - P_s^B φ z)` for `s > 0`
  let a : ℝ → ℝ := fun s ↦ ∫ z in B, φ z * (φ z - jumpSemigroupOn (pD B) B s φ z)
  have hdyadic : ∀ s > 0, a (2 * s) ≤ 2 * a s := by
    intro s hs
    have hPs_mem := (memLp_two_jumpSemigroupOn_and_integral_sq_le hpB hs.le hφ_memLp).1
    have hφ2 : IntegrableOn (fun z ↦ φ z * φ z) B volume :=
      (hφ_memLp.integrable_mul hφ_memLp).integrableOn
    have hPs2 : IntegrableOn (fun z ↦ jumpSemigroupOn (pD B) B s φ z *
        jumpSemigroupOn (pD B) B s φ z) B volume :=
      (hPs_mem.integrable_mul hPs_mem).integrableOn
    have hφPs : IntegrableOn (fun z ↦ φ z * jumpSemigroupOn (pD B) B s φ z) B volume :=
      (hφ_memLp.integrable_mul hPs_mem).integrableOn
    have hP2s_mem :=
      (memLp_two_jumpSemigroupOn_and_integral_sq_le hpB (t := 2 * s) (by linarith) hφ_memLp).1
    have hφP2s : IntegrableOn (fun z ↦ φ z * jumpSemigroupOn (pD B) B (2 * s) φ z) B volume :=
      (hφ_memLp.integrable_mul hP2s_mem).integrableOn
    have h2s_eq : ∫ z in B, φ z * jumpSemigroupOn (pD B) B (2 * s) φ z =
        ∫ z in B, (jumpSemigroupOn (pD B) B s φ z) ^ 2 := by
      have hcomp : jumpSemigroupOn (pD B) B (2 * s) φ =
          jumpSemigroupOn (pD B) B s (jumpSemigroupOn (pD B) B s φ) := by
        ext z; rw [two_mul, jumpSemigroupOn_comp hpB hs hs hφ_memLp z]
      rw [hcomp, integral_mul_jumpSemigroupOn_symm hpB hs.le hPs_mem hφ_memLp]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [sq])
    have has : a s = (∫ z in B, φ z * φ z) - ∫ z in B, φ z * jumpSemigroupOn (pD B) B s φ z := by
      dsimp only [a]
      rw [← integral_sub hφ2 hφPs]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    have ha2s : a (2 * s) = (∫ z in B, φ z * φ z) -
        ∫ z in B, (jumpSemigroupOn (pD B) B s φ z) ^ 2 := by
      dsimp only [a]
      rw [← h2s_eq, ← integral_sub hφ2 hφP2s]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    have hdiff_nn : 0 ≤ ∫ z in B, (φ z - jumpSemigroupOn (pD B) B s φ z) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : ∫ z in B, (φ z - jumpSemigroupOn (pD B) B s φ z) ^ 2 =
        (∫ z in B, φ z * φ z) - 2 * (∫ z in B, φ z * jumpSemigroupOn (pD B) B s φ z) +
          ∫ z in B, (jumpSemigroupOn (pD B) B s φ z) ^ 2 := by
      have hpt : (fun z ↦ (φ z - jumpSemigroupOn (pD B) B s φ z) ^ 2) =
          fun z ↦ (φ z * φ z - 2 * (φ z * jumpSemigroupOn (pD B) B s φ z)) +
            (jumpSemigroupOn (pD B) B s φ z) ^ 2 := by ext z; ring
      have hPs_sq : IntegrableOn (fun z ↦ (jumpSemigroupOn (pD B) B s φ z) ^ 2) B volume := by
        simpa only [sq] using hPs2
      have h2φPs : IntegrableOn (fun z ↦ 2 * (φ z * jumpSemigroupOn (pD B) B s φ z)) B volume :=
        hφPs.const_mul 2
      have hsub_int : IntegrableOn
          (fun z ↦ φ z * φ z - 2 * (φ z * jumpSemigroupOn (pD B) B s φ z)) B volume :=
        hφ2.sub h2φPs
      rw [hpt, integral_add hsub_int hPs_sq, integral_sub hφ2 h2φPs, integral_const_mul]
    linarith
  have hind : ∀ n : ℕ, a t ≤ (2 : ℝ) ^ n * a (t / (2 : ℝ) ^ n) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      have hpos : 0 < t / (2 : ℝ) ^ (k + 1) := div_pos ht.1 (by positivity)
      have hstep := hdyadic (t / (2 : ℝ) ^ (k + 1)) hpos
      have hrew : 2 * (t / (2 : ℝ) ^ (k + 1)) = t / (2 : ℝ) ^ k := by
        rw [pow_succ]; field_simp
      rw [hrew] at hstep
      calc a t ≤ (2 : ℝ) ^ k * a (t / (2 : ℝ) ^ k) := ih
        _ ≤ (2 : ℝ) ^ k * (2 * a (t / (2 : ℝ) ^ (k + 1))) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (2 : ℝ) ^ (k + 1) * a (t / (2 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
  have hlim_seq : Tendsto (fun n : ℕ ↦ (t / (2 : ℝ) ^ n)⁻¹ * a (t / (2 : ℝ) ^ n)) atTop
      (nhds ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ φ φ)) := by
    have hdir := hsys.tendsto_dirichletForm hB_open hφ_supp hφ_supp hφ_lip hφ_lip
      hφ_tsupp hφ_tsupp
    have hseq : Tendsto (fun n : ℕ ↦ t / (2 : ℝ) ^ n) atTop (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h2 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (nhds 0) := by
          simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (2 : ℝ)⁻¹ < 1)
        simpa [div_eq_mul_inv] using h2.const_mul t
      · exact Eventually.of_forall fun n ↦ div_pos ht.1 (by positivity)
    refine (hdir.comp hseq).congr fun n ↦ ?_
    have hpos : 0 < t / (2 : ℝ) ^ n := div_pos ht.1 (by positivity)
    simp only [Function.comp_apply, a, φ, jumpSemigroupOn_of_pos hpos]
  have ha_le : a t ≤ (t / 2) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ φ φ := by
    have hlim_t := hlim_seq.const_mul t
    have hev : ∀ n : ℕ, a t ≤ t * ((t / (2 : ℝ) ^ n)⁻¹ * a (t / (2 : ℝ) ^ n)) := fun n ↦ by
      refine (hind n).trans_eq ?_
      have htne : t ≠ 0 := ht.1.ne'
      have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [htne, h2ne]
    refine (ge_of_tendsto hlim_t (Eventually.of_forall hev)).trans_eq ?_; ring
  -- Now lower bound `∫_B φ²` and upper bound `∫_B φ * P_t^B φ ≤ ∫_{B(x₀, R/2)} survivalProb`
  have hφ2_lb : c₀ * R ^ d ≤ ∫ z in B, φ z * φ z := by
    have hsub : Metric.ball x₀ (R / 4) ⊆ B := Metric.ball_subset_ball (by linarith)
    have h1 : ∫ z in Metric.ball x₀ (R / 4), (1 : ℝ) ≤
        ∫ z in Metric.ball x₀ (R / 4), φ z * φ z := by
      refine setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
        (hφ_memLp.integrable_mul hφ_memLp).integrableOn Metric.isOpen_ball.measurableSet
        fun z hz ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz
      dsimp only [φ]
      rw [ballCutoff_eq_one_of_le x₀ hR hz.le, mul_one]
    have h2 : ∫ z in Metric.ball x₀ (R / 4), φ z * φ z ≤ ∫ z in B, φ z * φ z :=
      setIntegral_mono_set (hφ_memLp.integrable_mul hφ_memLp).integrableOn
        (ae_of_all _ fun z ↦ mul_self_nonneg _) hsub.eventuallySubset
    refine le_trans ?_ (h1.trans h2)
    rw [setIntegral_const, smul_eq_mul, mul_one, volume_real_ball_eq d x₀ (by positivity),
      show R / 4 = (1 / 4 : ℝ) * R by ring, mul_pow]
    dsimp only [c₀, ω]
    exact le_of_eq (by ring)
  have hsurv_int : IntegrableOn (fun z ↦ survivalProb (pD B) B t z volume)
      (Metric.ball x₀ (R / 2)) volume := by
    have hp_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pD B t q.1 q.2) := hpB.measurable.comp (measurable_const.prodMk measurable_id)
    have hsm : AEStronglyMeasurable (fun z ↦ survivalProb (pD B) B t z volume) volume := by
      simpa [survivalProb_apply] using hp_m.aestronglyMeasurable.integral_prod_right'
    refine (integrableOn_const (C := (1 : ℝ)) Metric.isBounded_ball.measure_lt_top.ne).mono'
      hsm.restrict (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hpB.survivalProb_nonneg ht.1 z)]
    exact hpB.survivalProb_le_one ht.1 z
  have hcross_le : ∫ z in B, φ z * jumpSemigroupOn (pD B) B t φ z ≤
      ∫ z in Metric.ball x₀ (R / 2), survivalProb (pD B) B t z volume := by
    have hPs_mem := (memLp_two_jumpSemigroupOn_and_integral_sq_le hpB ht.1.le hφ_memLp).1
    have hφPs : IntegrableOn (fun z ↦ φ z * jumpSemigroupOn (pD B) B t φ z) B volume :=
      (hφ_memLp.integrable_mul hPs_mem).integrableOn
    have hsupp_eq : ∫ z in B, φ z * jumpSemigroupOn (pD B) B t φ z =
        ∫ z in Metric.ball x₀ (R / 2), φ z * jumpSemigroupOn (pD B) B t φ z := by
      have hsub : Metric.ball x₀ (R / 2) ⊆ B := Metric.ball_subset_ball (by linarith)
      rw [← integral_indicator hB_open.measurableSet,
        ← integral_indicator Metric.isOpen_ball.measurableSet]
      congr 1; ext z
      by_cases hz : z ∈ Metric.ball x₀ (R / 2)
      · simp [hz, hsub hz]
      · simp only [Set.indicator, hz, ↓reduceIte]
        split_ifs
        · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz
          dsimp only [φ]
          rw [ballCutoff_eq_zero_of_ge x₀ hR hz, zero_mul]
        · rfl
    rw [hsupp_eq]
    refine setIntegral_mono_on (hφPs.mono_set (Metric.ball_subset_ball (by linarith)))
      hsurv_int Metric.isOpen_ball.measurableSet fun z _ ↦ ?_
    have hP_le : jumpSemigroupOn (pD B) B t φ z ≤ survivalProb (pD B) B t z volume := by
      rw [jumpSemigroupOn_of_pos ht.1, survivalProb_apply]
      refine integral_mono (integrableOn_mul_of_memLp hpB ht.1 hφ_memLp z)
        (hpB.integrableOn ht.1 z) fun y ↦ ?_
      exact mul_le_of_le_one_right (hpB.nonneg ht.1 z y) (ballCutoff_le_one x₀ R y)
    have hP_nn : 0 ≤ jumpSemigroupOn (pD B) B t φ z :=
      jumpSemigroupOn_nonneg hpB ht.1.le (ballCutoff_nonneg x₀ R) z
    exact (mul_le_of_le_one_left hP_nn (ballCutoff_le_one x₀ R z)).trans hP_le
  have ha_split : a t = (∫ z in B, φ z * φ z) - ∫ z in B, φ z * jumpSemigroupOn (pD B) B t φ z := by
    have hPs_mem := (memLp_two_jumpSemigroupOn_and_integral_sq_le hpB ht.1.le hφ_memLp).1
    have hφ2 : IntegrableOn (fun z ↦ φ z * φ z) B volume :=
      (hφ_memLp.integrable_mul hφ_memLp).integrableOn
    have hφPs : IntegrableOn (fun z ↦ φ z * jumpSemigroupOn (pD B) B t φ z) B volume :=
      (hφ_memLp.integrable_mul hPs_mem).integrableOn
    dsimp only [a]
    rw [← integral_sub hφ2 hφPs]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  have hE_bound : (t / 2) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ φ φ ≤
      (c₀ / 2) * R ^ d := by
    have h1 := mul_le_mul_of_nonneg_left (hCE x₀ hR) (div_nonneg ht.1.le zero_le_two)
    refine h1.trans ?_
    have hΦ_pos := stableLikeScale_pos β α hR
    have ht_le : t ≤ (c₀ / C_E) * stableLikeScale β α R := ht.2
    have hmul : (t / 2) * (C_E * R ^ d / stableLikeScale β α R) ≤
        ((c₀ / C_E) * stableLikeScale β α R / 2) * (C_E * R ^ d / stableLikeScale β α R) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht_le zero_le_two) (by positivity)
    refine hmul.trans_eq ?_
    field_simp [hCE_pos.ne', hΦ_pos.ne']
  linarith

end AverageKilledBallSurvival

end PaperLib.ProbabilityTheory
