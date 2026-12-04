module

public import PaperLib.Probability.JumpDirichletHeatKernel.DaviesWholeSpace

/-!
# Whole-Space Annulus Bounds and Master Davies Reduction

This module establishes the universal 3-shell exponential-power annulus estimate
(`integral_exp_mul_norm_rpow_annulus_le`) and reduces the Davies--Carlen--Kusuoka--Stroock
whole-space upper bound (`exists_wholeSpace_master_davies_bound`) to a single outer-shell
radial integral bound `M_out` and tail bound `M_tail`
(`exists_wholeSpace_master_annulus_bound`).
-/

@[expose] public section

open Filter MeasureTheory Set PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Universal 3-Shell Exponential-Power Annulus Bound -/

section AnnulusIntegral

private lemma rpow_le_eight_mul_exp_half {α x : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hx : 0 < x) :
    x ^ α ≤ 8 * Real.exp (x / 2) := by
  have h1 : x ^ α ≤ 1 + x ^ (2 : ℕ) := by
    by_cases hx1 : x ≤ 1
    · have hle : x ^ α ≤ 1 := Real.rpow_le_one hx.le hx1 hα₀.le
      linarith [sq_nonneg x]
    · push Not at hx1
      have hle : x ^ α ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hα₂.le
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hle
      linarith
  have h2 : 1 + x / 2 + (x / 2) ^ 2 / 2 ≤ Real.exp (x / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ x / 2 by positivity) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  nlinarith [sq_nonneg x]

private lemma integrableOn_rpow_compl_ball {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (-(d : ℝ) - α))
        (Metric.ball 0 r)ᶜ volume ∧
      ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, ‖h‖ ^ (-(d : ℝ) - α) ≤
        C * r ^ (-α) := by
  have hadm0 := isAdmissibleJumpKernel_canonical hd hα₀ hα₂ 0 zero_lt_one
  obtain ⟨C₀, hC₀_nn, hcompl⟩ := radialProfile_compl_ball_bound hadm0
  refine ⟨Real.exp 1 * (C₀ + 1), by positivity, fun {r} hr ↦ ?_⟩
  obtain ⟨hint0, hbd0⟩ := hcompl hr
  have hdom : ∀ h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
      ‖h‖ ^ (-(d : ℝ) - α) ≤
        Real.exp 1 * stableLikeRadialProfile 0 d α (canonicalTemperingProfile 0 1) ‖h‖ := by
    intro h hh
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hh
    have hh_pos : 0 < ‖h‖ := hr.trans_le hh
    rw [stableLikeRadialProfile_of_ne_top_of_pos ENNReal.zero_ne_top d α _ hh_pos]
    by_cases h1 : ‖h‖ ≤ 1
    · rw [canonicalTemperingProfile_of_le_one 0 1 h1, inv_one, mul_one]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hh_pos.le _) (Real.one_le_exp zero_le_one)
    · push Not at h1
      rw [canonicalTemperingProfile_of_one_lt_of_ne_top ENNReal.zero_ne_top 1 h1,
        ENNReal.toReal_zero, Real.rpow_zero, mul_one, ← mul_assoc, mul_comm (Real.exp 1),
        mul_assoc, mul_inv_cancel₀ (Real.exp_pos 1).ne', mul_one]
  have hmeas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (-(d : ℝ) - α)) :=
    continuous_norm.measurable.pow_const _
  have hint : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (-(d : ℝ) - α))
      (Metric.ball 0 r)ᶜ volume := by
    refine (hint0.const_mul (Real.exp 1)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    exact hdom h hh
  refine ⟨hint, ?_⟩
  calc ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, ‖h‖ ^ (-(d : ℝ) - α)
      ≤ ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
          Real.exp 1 * stableLikeRadialProfile 0 d α (canonicalTemperingProfile 0 1) ‖h‖ := by
        refine setIntegral_mono_on hint (hint0.const_mul _)
          Metric.isOpen_ball.measurableSet.compl hdom
    _ = Real.exp 1 * ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
          stableLikeRadialProfile 0 d α (canonicalTemperingProfile 0 1) ‖h‖ :=
        integral_const_mul _ _
    _ ≤ Real.exp 1 * (C₀ * r ^ (-α)) := mul_le_mul_of_nonneg_left hbd0 (Real.exp_nonneg 1)
    _ ≤ Real.exp 1 * (C₀ + 1) * r ^ (-α) := by
        have hrp : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr.le _
        have he : 0 ≤ Real.exp 1 := Real.exp_nonneg 1
        nlinarith

/-- **Universal 3-Shell Exponential-Power Annulus Bound**: for $d \ge 1$ and $0 < \alpha < 2$,
there exists $C > 0$ depending only on $(d, \alpha)$ such that for every $\mu > 0$, $\rho > 0$,
and $r_0 > 0$,
$$\int_{\overline{B}(0, \rho) \setminus B(0, r_0)} e^{\mu \|h\|}\,\|h\|^{-d - \alpha}\,dh
  \le C\,\bigl(e\,r_0^{-\alpha} + 12\,\rho^{-\alpha}\,e^{\mu \rho}\bigr).$$ -/
theorem integral_exp_mul_norm_rpow_annulus_le {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) :
    ∃ C > 0, ∀ {μ ρ r₀ : ℝ}, 0 < μ → 0 < ρ → 0 < r₀ →
      IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (μ * ‖h‖) * ‖h‖ ^ (-(d : ℝ) - α))
        (Metric.closedBall 0 ρ \ Metric.ball 0 r₀) volume ∧
      ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
          Real.exp (μ * ‖h‖) * ‖h‖ ^ (-(d : ℝ) - α) ≤
        C * (Real.exp 1 * r₀ ^ (-α) + 12 * ρ ^ (-α) * Real.exp (μ * ρ)) := by
  obtain ⟨C, hC_pos, hcomp⟩ := integrableOn_rpow_compl_ball hd hα₀ hα₂
  refine ⟨C, hC_pos, fun {μ ρ r₀} hμ hρ hr₀ ↦ ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ρ \ Metric.ball 0 r₀
  have hS_meas : MeasurableSet S :=
    Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦ Real.exp (μ * ‖h‖) * ‖h‖ ^ (-(d : ℝ) - α)
  have hf_nn : ∀ h, 0 ≤ f h := fun h ↦
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg h) _)
  have hf_meas : Measurable f :=
    (Real.measurable_exp.comp (measurable_const.mul continuous_norm.measurable)).mul
      (continuous_norm.measurable.pow_const _)
  have hS_sub : S ⊆ (Metric.ball 0 r₀)ᶜ := fun _ hx ↦ hx.2
  have hint_S : IntegrableOn f S volume := by
    refine (((hcomp hr₀).1.mono_set hS_sub).const_mul (Real.exp (μ * ρ))).mono'
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS_meas] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn h)]
    have hle : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh.1
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hμ.le))
      (Real.rpow_nonneg (norm_nonneg h) _)
  refine ⟨hint_S, ?_⟩
  let A₁ : Set (EuclideanSpace ℝ (Fin d)) := S ∩ Metric.ball 0 μ⁻¹
  let A₂ : Set (EuclideanSpace ℝ (Fin d)) := (S \ Metric.ball 0 μ⁻¹) ∩ Metric.ball 0 (ρ / 2)
  let A₃ : Set (EuclideanSpace ℝ (Fin d)) := (S \ Metric.ball 0 μ⁻¹) \ Metric.ball 0 (ρ / 2)
  have hA₁_meas : MeasurableSet A₁ := hS_meas.inter Metric.isOpen_ball.measurableSet
  have hB_meas : MeasurableSet (S \ Metric.ball 0 μ⁻¹) :=
    hS_meas.diff Metric.isOpen_ball.measurableSet
  have hA₂_meas : MeasurableSet A₂ := hB_meas.inter Metric.isOpen_ball.measurableSet
  have hA₃_meas : MeasurableSet A₃ := hB_meas.diff Metric.isOpen_ball.measurableSet
  have hS_eq : S = A₁ ∪ (A₂ ∪ A₃) := by
    ext h; simp only [A₁, A₂, A₃, mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
  have hdisj₁ : Disjoint A₁ (A₂ ∪ A₃) := by
    rw [Set.disjoint_left]; intro h h1 h2
    simp only [A₁, A₂, A₃, mem_union, mem_inter_iff, Set.mem_sdiff] at h1 h2
    rcases h2 with ⟨⟨_, hn⟩, _⟩ | ⟨⟨_, hn⟩, _⟩ <;> exact hn h1.2
  have hdisj₂ : Disjoint A₂ A₃ := by
    rw [Set.disjoint_left]; intro h h2 h3
    simp only [A₂, A₃, mem_inter_iff, Set.mem_sdiff] at h2 h3; exact h3.2 h2.2
  have hint_A₁ : IntegrableOn f A₁ volume := hint_S.mono_set inter_subset_left
  have hint_A₂ : IntegrableOn f A₂ volume :=
    hint_S.mono_set (inter_subset_left.trans sdiff_subset)
  have hint_A₃ : IntegrableOn f A₃ volume :=
    hint_S.mono_set (sdiff_subset.trans sdiff_subset)
  have hsplit : ∫ h in S, f h = (∫ h in A₁, f h) + (∫ h in A₂, f h) + ∫ h in A₃, f h := by
    rw [hS_eq, setIntegral_union hdisj₁ (hA₂_meas.union hA₃_meas) hint_A₁
      (hint_A₂.union hint_A₃), setIntegral_union hdisj₂ hA₃_meas hint_A₂ hint_A₃, add_assoc]
  -- Shell 1: `‖h‖ < μ⁻¹`, `A₁ ⊆ (ball 0 r₀)ᶜ`.
  have hI₁ : ∫ h in A₁, f h ≤ C * (Real.exp 1 * r₀ ^ (-α)) := by
    have hA₁_sub : A₁ ⊆ (Metric.ball 0 r₀)ᶜ := inter_subset_left.trans hS_sub
    have h1 : ∫ h in A₁, f h ≤ ∫ h in A₁, Real.exp 1 * ‖h‖ ^ (-(d : ℝ) - α) := by
      refine setIntegral_mono_on hint_A₁ (((hcomp hr₀).1.mono_set hA₁_sub).const_mul _) hA₁_meas ?_
      intro h hh
      have hlt : ‖h‖ < μ⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hh.2
      have hμh : μ * ‖h‖ ≤ 1 := by
        calc μ * ‖h‖ ≤ μ * μ⁻¹ := mul_le_mul_of_nonneg_left hlt.le hμ.le
          _ = 1 := mul_inv_cancel₀ hμ.ne'
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hμh)
        (Real.rpow_nonneg (norm_nonneg h) _)
    calc ∫ h in A₁, f h
        ≤ Real.exp 1 * ∫ h in A₁, ‖h‖ ^ (-(d : ℝ) - α) := by
          rwa [integral_const_mul] at h1
      _ ≤ Real.exp 1 * ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)ᶜ,
            ‖h‖ ^ (-(d : ℝ) - α) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set (hcomp hr₀).1 (ae_of_all _ fun h ↦
              Real.rpow_nonneg (norm_nonneg h) _) (Eventually.of_forall hA₁_sub))
            (Real.exp_nonneg 1)
      _ ≤ Real.exp 1 * (C * r₀ ^ (-α)) :=
          mul_le_mul_of_nonneg_left (hcomp hr₀).2 (Real.exp_nonneg 1)
      _ = C * (Real.exp 1 * r₀ ^ (-α)) := by ring
  -- Shell 2: `μ⁻¹ ≤ ‖h‖ < ρ / 2`, `A₂ ⊆ (ball 0 μ⁻¹)ᶜ`.
  have hI₂ : ∫ h in A₂, f h ≤ C * (8 * ρ ^ (-α) * Real.exp (μ * ρ)) := by
    have hA₂_sub : A₂ ⊆ (Metric.ball 0 μ⁻¹)ᶜ := fun _ hh ↦ hh.1.2
    have hinv_pos : 0 < μ⁻¹ := inv_pos.mpr hμ
    have h1 : ∫ h in A₂, f h ≤
        ∫ h in A₂, Real.exp (μ * ρ / 2) * ‖h‖ ^ (-(d : ℝ) - α) := by
      refine setIntegral_mono_on hint_A₂
        (((hcomp hinv_pos).1.mono_set hA₂_sub).const_mul _) hA₂_meas ?_
      intro h hh
      have hlt : ‖h‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hh.2
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hμ])) (Real.rpow_nonneg (norm_nonneg h) _)
    have halg : Real.exp (μ * ρ / 2) * (μ⁻¹) ^ (-α) ≤ 8 * ρ ^ (-α) * Real.exp (μ * ρ) := by
      rw [Real.inv_rpow hμ.le, ← Real.rpow_neg hμ.le, neg_neg]
      have hμρ : (μ * ρ) ^ α ≤ 8 * Real.exp (μ * ρ / 2) :=
        rpow_le_eight_mul_exp_half hα₀ hα₂ (mul_pos hμ hρ)
      rw [Real.mul_rpow hμ.le hρ.le] at hμρ
      have hstep := mul_le_mul_of_nonneg_right hμρ (Real.rpow_nonneg hρ.le (-α))
      rw [mul_assoc, ← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero, mul_one] at hstep
      calc Real.exp (μ * ρ / 2) * μ ^ α
          ≤ Real.exp (μ * ρ / 2) * (8 * Real.exp (μ * ρ / 2) * ρ ^ (-α)) :=
            mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg _)
        _ = 8 * ρ ^ (-α) * (Real.exp (μ * ρ / 2) * Real.exp (μ * ρ / 2)) := by ring
        _ = 8 * ρ ^ (-α) * Real.exp (μ * ρ) := by
            rw [← Real.exp_add]; congr 2; ring
    calc ∫ h in A₂, f h
        ≤ Real.exp (μ * ρ / 2) * ∫ h in A₂, ‖h‖ ^ (-(d : ℝ) - α) := by
          rwa [integral_const_mul] at h1
      _ ≤ Real.exp (μ * ρ / 2) * ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) μ⁻¹)ᶜ,
            ‖h‖ ^ (-(d : ℝ) - α) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set (hcomp hinv_pos).1 (ae_of_all _ fun h ↦
              Real.rpow_nonneg (norm_nonneg h) _) (Eventually.of_forall hA₂_sub))
            (Real.exp_nonneg _)
      _ ≤ Real.exp (μ * ρ / 2) * (C * (μ⁻¹) ^ (-α)) :=
          mul_le_mul_of_nonneg_left (hcomp hinv_pos).2 (Real.exp_nonneg _)
      _ = C * (Real.exp (μ * ρ / 2) * (μ⁻¹) ^ (-α)) := by ring
      _ ≤ C * (8 * ρ ^ (-α) * Real.exp (μ * ρ)) := mul_le_mul_of_nonneg_left halg hC_pos.le
  -- Shell 3: `ρ / 2 ≤ ‖h‖ ≤ ρ`, `A₃ ⊆ (ball 0 (ρ / 2))ᶜ`.
  have hI₃ : ∫ h in A₃, f h ≤ C * (4 * ρ ^ (-α) * Real.exp (μ * ρ)) := by
    have hA₃_sub : A₃ ⊆ (Metric.ball 0 (ρ / 2))ᶜ := fun _ hh ↦ hh.2
    have hhalf_pos : 0 < ρ / 2 := half_pos hρ
    have h1 : ∫ h in A₃, f h ≤ ∫ h in A₃, Real.exp (μ * ρ) * ‖h‖ ^ (-(d : ℝ) - α) := by
      refine setIntegral_mono_on hint_A₃
        (((hcomp hhalf_pos).1.mono_set hA₃_sub).const_mul _) hA₃_meas ?_
      intro h hh
      have hle : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh.1.1.1
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hμ.le))
        (Real.rpow_nonneg (norm_nonneg h) _)
    have h2pow : (ρ / 2) ^ (-α) ≤ 4 * ρ ^ (-α) := by
      rw [div_eq_mul_inv, Real.mul_rpow hρ.le (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
      have h2α : (2 : ℝ) ^ α ≤ 4 := by
        calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hα₂.le
          _ = 4 := by norm_num
      exact mul_le_mul_of_nonneg_right h2α (Real.rpow_nonneg hρ.le _)
    calc ∫ h in A₃, f h
        ≤ Real.exp (μ * ρ) * ∫ h in A₃, ‖h‖ ^ (-(d : ℝ) - α) := by
          rwa [integral_const_mul] at h1
      _ ≤ Real.exp (μ * ρ) * ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ / 2))ᶜ,
            ‖h‖ ^ (-(d : ℝ) - α) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set (hcomp hhalf_pos).1 (ae_of_all _ fun h ↦
              Real.rpow_nonneg (norm_nonneg h) _) (Eventually.of_forall hA₃_sub))
            (Real.exp_nonneg _)
      _ ≤ Real.exp (μ * ρ) * (C * (ρ / 2) ^ (-α)) :=
          mul_le_mul_of_nonneg_left (hcomp hhalf_pos).2 (Real.exp_nonneg _)
      _ ≤ Real.exp (μ * ρ) * (C * (4 * ρ ^ (-α))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2pow hC_pos.le) (Real.exp_nonneg _)
      _ = C * (4 * ρ ^ (-α) * Real.exp (μ * ρ)) := by ring
  rw [hsplit]
  linarith

end AnnulusIntegral

/-! ### 2. Unified Reduction of the Master Davies Bound to Outer-Shell Integrals -/

section MasterAnnulusReduction

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma radialProfile_norm_meas_nonneg {β : ℝ≥0∞} {d : ℕ} {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : HasTemperingProfile β ψ) :
    Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦ stableLikeRadialProfile β d α ψ ‖h‖) ∧
      ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
  ⟨(measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable,
    fun h ↦ stableLikeRadialProfile_nonneg d α hψ ‖h‖⟩

/-- Integrability of $h \mapsto e^{2\lambda \|h\|} j(\|h\|)$ on the annulus
$\overline{B}(0, \rho) \setminus B(0, r_0)$. -/
theorem integrableOn_exp_radial_outer (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ lam r₀ : ℝ} (hlam : 0 < lam) (hr₀ : 0 < r₀) :
    IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖)
      (Metric.closedBall 0 ρ \ Metric.ball 0 r₀) volume := by
  have hψ := hadm.hasTemperingProfile
  obtain ⟨_, _, hcompl⟩ := radialProfile_compl_ball_bound hadm
  have hSout_m : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \
      Metric.ball 0 r₀) :=
    Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
  obtain ⟨hj_meas, hj_nn⟩ := radialProfile_norm_meas_nonneg (d := d) (α := α) hψ
  have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀) ⊆
      (Metric.ball 0 r₀)ᶜ := fun _ hh ↦ hh.2
  refine (((hcompl hr₀).1.mono_set hsub).const_mul
      (Real.exp (2 * lam * ρ))).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).measurable.mul
      hj_meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hSout_m] with h hh
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hj_nn h))]
  have hle : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh.1
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle (by positivity))) (hj_nn h)

private lemma davies_gauge_shell_bound (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {L₃ L₄ ρκ C₂ : ℝ} (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρκ κ) (hC₂_nn : 0 ≤ C₂)
    (hball2 : ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖z‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 r) volume ∧
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖z‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖z‖ ≤ C₂ * r ^ (2 - α))
    {ρ lam r₀ M_out : ℝ} (hlam : 0 < lam) (hr₀ : 0 < r₀) (hlam_r₀ : lam * r₀ ≤ 1)
    (hM_out_bd : ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
        Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ h in Metric.closedBall 0 ρ,
        daviesJumpGauge (lam * ‖h‖) * stableLikeJumpKernel β α ψ κ x (x + h) ≤
      L₃ * Real.exp 2 * C₂ * r₀ ^ (-α) + L₃ * M_out := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  let Bρ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ρ
  let Br : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r₀
  let S_in : Set (EuclideanSpace ℝ (Fin d)) := Bρ ∩ Br
  let S_out : Set (EuclideanSpace ℝ (Fin d)) := Bρ \ Br
  have hSin_m : MeasurableSet S_in :=
    Metric.isClosed_closedBall.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hSout_m : MeasurableSet S_out :=
    Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hdisj : Disjoint S_in S_out := disjoint_sdiff_self_right.mono_left inter_subset_right
  have hj_nn : ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
    fun h ↦ stableLikeRadialProfile_nonneg d α hψ ‖h‖
  have hint_out_exp := integrableOn_exp_radial_outer hadm (ρ := ρ) hlam hr₀
  have hball2_bd := hball2 hr₀
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    daviesJumpGauge (lam * ‖h‖) * stableLikeJumpKernel β α ψ κ x (x + h)
  have hJ_meas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
      stableLikeJumpKernel β α ψ κ x (x + h)) :=
    (measurable_uncurry_stableLikeJumpKernel hψ hκ_has).comp
      (measurable_const.prodMk (measurable_const.add measurable_id))
  have hg_meas : Measurable g :=
    ((((Real.continuous_exp.comp (continuous_const.mul continuous_norm).abs).sub
      continuous_const).pow 2).measurable).mul hJ_meas
  have hg_nn : ∀ h, 0 ≤ g h := fun h ↦
    mul_nonneg (daviesJumpGauge_nonneg _) (stableLikeJumpKernel_nonneg hψ hκ_has _ _)
  have hJ_le : ∀ h, stableLikeJumpKernel β α ψ κ x (x + h) ≤
      L₃ * stableLikeRadialProfile β d α ψ ‖h‖ := fun h ↦ by
    have h1 := (stableLikeJumpKernel_bounds hψ hκ x (x + h)).2
    rwa [show x - (x + h) = -h by abel, norm_neg] at h1
  have hg_in_dom : ∀ h ∈ S_in, g h ≤
      (L₃ * Real.exp 2 * lam ^ 2) * (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
    intro h hh
    have hlt : ‖h‖ < r₀ := by simpa [Br, Metric.mem_ball, dist_zero_right] using hh.2
    have hlamh1 : lam * ‖h‖ ≤ 1 := (mul_le_mul_of_nonneg_left hlt.le hlam.le).trans hlam_r₀
    have hgauge : daviesJumpGauge (lam * ‖h‖) ≤ Real.exp 2 * lam ^ 2 * ‖h‖ ^ (2 : ℝ) := by
      rw [daviesJumpGauge_apply, abs_of_nonneg (by positivity)]
      have h1 := exp_sub_one_le_e_mul (by positivity : 0 ≤ lam * ‖h‖) hlamh1
      have h2 := pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp (by positivity))) h1 2
      calc (Real.exp (lam * ‖h‖) - 1) ^ 2
          ≤ (Real.exp 1 * (lam * ‖h‖)) ^ 2 := h2
        _ = (Real.exp 1 * Real.exp 1) * lam ^ 2 * ‖h‖ ^ (2 : ℕ) := by ring
        _ = Real.exp 2 * lam ^ 2 * ‖h‖ ^ (2 : ℝ) := by
            rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num,
              ← Real.rpow_natCast ‖h‖ 2]; norm_num
    calc g h ≤ (Real.exp 2 * lam ^ 2 * ‖h‖ ^ (2 : ℝ)) *
            (L₃ * stableLikeRadialProfile β d α ψ ‖h‖) :=
          mul_le_mul hgauge (hJ_le h) (stableLikeJumpKernel_nonneg hψ hκ_has _ _) (by positivity)
      _ = (L₃ * Real.exp 2 * lam ^ 2) *
            (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
  have hg_out_dom : ∀ h ∈ S_out, g h ≤
      L₃ * (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) := fun h _ ↦ by
    have hgauge : daviesJumpGauge (lam * ‖h‖) ≤ Real.exp (2 * lam * ‖h‖) := by
      rw [daviesJumpGauge_apply, abs_of_nonneg (by positivity)]
      have h1 : Real.exp (lam * ‖h‖) - 1 ≤ Real.exp (lam * ‖h‖) := by linarith
      have h2 := pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp (by positivity))) h1 2
      calc (Real.exp (lam * ‖h‖) - 1) ^ 2
          ≤ Real.exp (lam * ‖h‖) ^ 2 := h2
        _ = Real.exp (2 * lam * ‖h‖) := by rw [sq, ← Real.exp_add]; congr 1; ring
    calc g h ≤ Real.exp (2 * lam * ‖h‖) * (L₃ * stableLikeRadialProfile β d α ψ ‖h‖) :=
          mul_le_mul hgauge (hJ_le h) (stableLikeJumpKernel_nonneg hψ hκ_has _ _) (by positivity)
      _ = L₃ * (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
  have hint_in : IntegrableOn g S_in volume := by
    refine ((hball2_bd.1.mono_set inter_subset_right).const_mul
        (L₃ * Real.exp 2 * lam ^ 2)).mono'
      hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSin_m] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn h)]; exact hg_in_dom h hh
  have hint_out : IntegrableOn g S_out volume := by
    refine (hint_out_exp.const_mul L₃).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSout_m] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn h)]; exact hg_out_dom h hh
  have hIin : ∫ h in S_in, g h ≤ L₃ * Real.exp 2 * C₂ * r₀ ^ (-α) := by
    have h1 := setIntegral_mono_on hint_in
      ((hball2_bd.1.mono_set inter_subset_right).const_mul _) hSin_m hg_in_dom
    rw [integral_const_mul] at h1
    have h2 := setIntegral_mono_set hball2_bd.1 (ae_of_all _ fun h ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hj_nn h))
      (Eventually.of_forall (inter_subset_right : S_in ⊆ Br))
    have hr₀_2α : (lam * r₀) ^ 2 * r₀ ^ (-α) = lam ^ 2 * r₀ ^ (2 - α) := by
      rw [show (2 - α : ℝ) = ((2 : ℕ) : ℝ) + (-α) by push_cast; ring,
        Real.rpow_add hr₀, Real.rpow_natCast]; ring
    have hL₃_nn : 0 ≤ L₃ := hκ.L₃_pos.le
    calc ∫ h in S_in, g h
        ≤ L₃ * Real.exp 2 * lam ^ 2 * (C₂ * r₀ ^ (2 - α)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans hball2_bd.2) (by positivity))
      _ = L₃ * Real.exp 2 * C₂ * (lam ^ 2 * r₀ ^ (2 - α)) := by ring
      _ = L₃ * Real.exp 2 * C₂ * ((lam * r₀) ^ 2 * r₀ ^ (-α)) := by rw [← hr₀_2α]
      _ ≤ L₃ * Real.exp 2 * C₂ * (1 ^ 2 * r₀ ^ (-α)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlam_r₀ 2)
              (Real.rpow_nonneg hr₀.le _)) (by positivity)
      _ = L₃ * Real.exp 2 * C₂ * r₀ ^ (-α) := by ring
  have hIout : ∫ h in S_out, g h ≤ L₃ * M_out := by
    have h1 := setIntegral_mono_on hint_out (hint_out_exp.const_mul L₃) hSout_m hg_out_dom
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hM_out_bd hκ.L₃_pos.le)
  change ∫ h in Bρ, g h ≤ L₃ * Real.exp 2 * C₂ * r₀ ^ (-α) + L₃ * M_out
  rw [(inter_union_sdiff Bρ Br).symm, setIntegral_union hdisj hSout_m hint_in hint_out]
  exact add_le_add hIin hIout

private lemma davies_generator_symm_shell_bound (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C₂ : ℝ} (hC₂_nn : 0 ≤ C₂)
    (hball2 : ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖z‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 r) volume ∧
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖z‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖z‖ ≤ C₂ * r ^ (2 - α))
    {ρ lam R r₀ M_out s : ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hlam : 0 < lam) (hR : 0 < R) (hr₀ : 0 < r₀) (hlam_r₀ : lam * r₀ ≤ 1) (hr₀_R : r₀ ≤ R)
    (hs : |s| = 1)
    (hM_out_bd : ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
        Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out) :
    ∫ h in Metric.closedBall 0 ρ,
        (Real.exp (s * daviesBumpTest x₀ R lam (x + h)) +
          Real.exp (s * daviesBumpTest x₀ R lam (x - h)) -
          2 * Real.exp (s * daviesBumpTest x₀ R lam x)) *
          stableLikeRadialProfile β d α ψ ‖h‖ ≤
      (((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out) *
        Real.exp (s * daviesBumpTest x₀ R lam x) := by
  have hψ := hadm.hasTemperingProfile
  obtain ⟨_, _, hcompl⟩ := radialProfile_compl_ball_bound hadm
  let Bρ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ρ
  let Br : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r₀
  let S_in : Set (EuclideanSpace ℝ (Fin d)) := Bρ ∩ Br
  let S_out : Set (EuclideanSpace ℝ (Fin d)) := Bρ \ Br
  have hBρ_m : MeasurableSet Bρ := Metric.isClosed_closedBall.measurableSet
  have hSin_m : MeasurableSet S_in := hBρ_m.inter Metric.isOpen_ball.measurableSet
  have hSout_m : MeasurableSet S_out := hBρ_m.diff Metric.isOpen_ball.measurableSet
  have hdisj : Disjoint S_in S_out := disjoint_sdiff_self_right.mono_left inter_subset_right
  obtain ⟨hj_meas, hj_nn⟩ := radialProfile_norm_meas_nonneg (d := d) (α := α) hψ
  have hint_out_exp := integrableOn_exp_radial_outer hadm (ρ := ρ) hlam hr₀
  have hball2_bd := hball2 hr₀
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := daviesBumpTest x₀ R lam
  have hφ_cont : Continuous φ := by
    have heq : φ = fun y ↦ (lam * R / 16) * unitQuinticBump x₀ R y :=
      funext fun y ↦ daviesBumpTest_def x₀ R lam y
    rw [heq]; exact continuous_const.mul (lipschitzWith_unitQuinticBump x₀ hR).continuous
  have hφ_lip : ∀ h, |s * φ (x + h) - s * φ x| ≤ lam * ‖h‖ := fun h ↦ by
    rw [← mul_sub, abs_mul, hs, one_mul]
    exact (daviesBumpTest_diff_bounds hR hlam.le x h).1
  have hφ_lip_neg : ∀ h, |s * φ (x - h) - s * φ x| ≤ lam * ‖h‖ := fun h ↦ by
    have h1 := hφ_lip (-h); simpa only [norm_neg, sub_eq_add_neg] using h1
  have hφ_c2 : ∀ h, |(s * φ (x + h) - s * φ x) + (s * φ (x - h) - s * φ x)| ≤
      (122 * lam / R) * ‖h‖ ^ 2 := fun h ↦ by
    have hid : (s * φ (x + h) - s * φ x) + (s * φ (x - h) - s * φ x) =
        s * (φ (x + h) + φ (x - h) - 2 * φ x) := by ring
    rw [hid, abs_mul, hs, one_mul]
    exact (daviesBumpTest_diff_bounds hR hlam.le x h).2
  let e₀ : ℝ := Real.exp (s * φ x)
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    (Real.exp (s * φ (x + h) - s * φ x) + Real.exp (s * φ (x - h) - s * φ x) - 2) *
      stableLikeRadialProfile β d α ψ ‖h‖
  have hg₁_meas : Measurable g₁ := by
    have h1 : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦ s * φ (x + h) - s * φ x) :=
      (measurable_const.mul (hφ_cont.measurable.comp (measurable_const.add measurable_id))).sub
        measurable_const
    have h2 : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦ s * φ (x - h) - s * φ x) :=
      (measurable_const.mul (hφ_cont.measurable.comp (measurable_const.sub measurable_id))).sub
        measurable_const
    exact (((Real.measurable_exp.comp h1).add (Real.measurable_exp.comp h2)).sub
      measurable_const).mul hj_meas
  have hfactor : ∫ h in Bρ, (Real.exp (s * φ (x + h)) + Real.exp (s * φ (x - h)) - 2 * e₀) *
      stableLikeRadialProfile β d α ψ ‖h‖ = e₀ * ∫ h in Bρ, g₁ h := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hBρ_m fun h _ ↦ ?_
    dsimp only [e₀, g₁]
    have ha : Real.exp (s * φ x) * Real.exp (s * φ (x + h) - s * φ x) =
        Real.exp (s * φ (x + h)) := by rw [← Real.exp_add]; congr 1; ring
    have hb : Real.exp (s * φ x) * Real.exp (s * φ (x - h) - s * φ x) =
        Real.exp (s * φ (x - h)) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination -(stableLikeRadialProfile β d α ψ ‖h‖) * ha -
      (stableLikeRadialProfile β d α ψ ‖h‖) * hb
  have hg₁_in_dom : ∀ h ∈ S_in, |g₁ h| ≤
      (Real.exp 3 * lam ^ 2 + Real.exp 1 * (122 * lam / R)) *
        (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
    intro h hh
    have hlt : ‖h‖ < r₀ := by simpa [Br, Metric.mem_ball, dist_zero_right] using hh.2
    have hlamh1 : lam * ‖h‖ ≤ 1 := (mul_le_mul_of_nonneg_left hlt.le hlam.le).trans hlam_r₀
    have hdiff := abs_exp_add_exp_sub_two_le hlamh1 (hφ_lip h) (hφ_lip_neg h) (hφ_c2 h)
    dsimp only [g₁]
    rw [abs_mul, abs_of_nonneg (hj_nn h)]
    calc |Real.exp (s * φ (x + h) - s * φ x) + Real.exp (s * φ (x - h) - s * φ x) - 2| *
            stableLikeRadialProfile β d α ψ ‖h‖
        ≤ (Real.exp 3 * (lam * ‖h‖) ^ 2 + Real.exp 1 * (122 * lam / R * ‖h‖ ^ 2)) *
            stableLikeRadialProfile β d α ψ ‖h‖ :=
          mul_le_mul_of_nonneg_right hdiff (hj_nn h)
      _ = (Real.exp 3 * lam ^ 2 + Real.exp 1 * (122 * lam / R)) *
            (‖h‖ ^ (2 : ℕ) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
      _ = (Real.exp 3 * lam ^ 2 + Real.exp 1 * (122 * lam / R)) *
            (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
          rw [← Real.rpow_natCast ‖h‖ 2]; norm_num
  have hg₁_out_dom : ∀ h ∈ S_out, |g₁ h| ≤
      (2 * Real.exp (2 * lam * ρ) + 2) * stableLikeRadialProfile β d α ψ ‖h‖ := by
    intro h hh
    have hle : ‖h‖ ≤ ρ := by simpa [Bρ, Metric.mem_closedBall, dist_zero_right] using hh.1
    have h1 : Real.exp (s * φ (x + h) - s * φ x) ≤ Real.exp (2 * lam * ρ) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans
        ((hφ_lip h).trans (by nlinarith [hlam, norm_nonneg h, hle])))
    have h2 : Real.exp (s * φ (x - h) - s * φ x) ≤ Real.exp (2 * lam * ρ) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans
        ((hφ_lip_neg h).trans (by nlinarith [hlam, norm_nonneg h, hle])))
    dsimp only [g₁]
    rw [abs_mul, abs_of_nonneg (hj_nn h)]
    refine mul_le_mul_of_nonneg_right ?_ (hj_nn h)
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos (s * φ (x + h) - s * φ x),
      Real.exp_pos (s * φ (x - h) - s * φ x), Real.exp_pos (2 * lam * ρ)]
  have hg₁_out_le : ∀ h ∈ S_out, g₁ h ≤
      2 * (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) := fun h _ ↦ by
    have h1 := exp_add_exp_sub_two_le_two_mul_exp_sub_one (hφ_lip h) (hφ_lip_neg h)
    have h2 : Real.exp (lam * ‖h‖) - 1 ≤ Real.exp (2 * lam * ‖h‖) := by
      have he := Real.exp_le_exp.mpr
        (by nlinarith [hlam, norm_nonneg h] : lam * ‖h‖ ≤ 2 * lam * ‖h‖)
      linarith
    calc g₁ h ≤ (2 * Real.exp (2 * lam * ‖h‖)) * stableLikeRadialProfile β d α ψ ‖h‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (hj_nn h)
      _ = 2 * (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
  have hint_g₁_in : IntegrableOn g₁ S_in volume := by
    refine ((hball2_bd.1.mono_set inter_subset_right).const_mul
        (Real.exp 3 * lam ^ 2 + Real.exp 1 * (122 * lam / R))).mono'
      hg₁_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSin_m] with h hh
    rw [Real.norm_eq_abs]; exact hg₁_in_dom h hh
  have hint_g₁_out : IntegrableOn g₁ S_out volume := by
    have hsub : S_out ⊆ (Metric.ball 0 r₀)ᶜ := fun _ hh ↦ hh.2
    refine (((hcompl hr₀).1.mono_set hsub).const_mul (2 * Real.exp (2 * lam * ρ) + 2)).mono'
      hg₁_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSout_m] with h hh
    rw [Real.norm_eq_abs]; exact hg₁_out_dom h hh
  have hI₁_le : ∫ h in Bρ, g₁ h ≤
      ((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out := by
    rw [(inter_union_sdiff Bρ Br).symm, setIntegral_union hdisj hSout_m hint_g₁_in hint_g₁_out]
    have hIn : ∫ h in S_in, g₁ h ≤ ((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) := by
      have h1 : ∫ h in S_in, g₁ h ≤ ∫ h in S_in,
          (Real.exp 3 * lam ^ 2 + Real.exp 1 * (122 * lam / R)) *
            (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) :=
        setIntegral_mono_on hint_g₁_in
          ((hball2_bd.1.mono_set inter_subset_right).const_mul _) hSin_m
          (fun h hh ↦ (le_abs_self _).trans (hg₁_in_dom h hh))
      rw [integral_const_mul] at h1
      have h2 := setIntegral_mono_set hball2_bd.1 (ae_of_all _ fun h ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hj_nn h))
        (Eventually.of_forall (inter_subset_right : S_in ⊆ Br))
      have hlamR_r₀ : (lam / R) * r₀ ^ (2 - α) ≤ r₀ ^ (-α) := by
        have hid : (lam / R) * r₀ ^ (2 - α) = (lam * r₀) * (r₀ / R) * r₀ ^ (-α) := by
          rw [show (2 - α : ℝ) = ((2 : ℕ) : ℝ) + (-α) by push_cast; ring,
            Real.rpow_add hr₀, Real.rpow_natCast]; ring
        rw [hid]
        have hratio : r₀ / R ≤ 1 := (div_le_one hR).mpr hr₀_R
        have hprod : (lam * r₀) * (r₀ / R) ≤ 1 := by
          nlinarith [hlam_r₀, hratio, show 0 ≤ lam * r₀ by positivity,
            show 0 ≤ r₀ / R by positivity]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hr₀.le _) hprod
      have hlam2_r₀ : lam ^ 2 * r₀ ^ (2 - α) ≤ r₀ ^ (-α) := by
        have hid : lam ^ 2 * r₀ ^ (2 - α) = (lam * r₀) ^ 2 * r₀ ^ (-α) := by
          rw [show (2 - α : ℝ) = ((2 : ℕ) : ℝ) + (-α) by push_cast; ring,
            Real.rpow_add hr₀, Real.rpow_natCast]; ring
        rw [hid]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hr₀.le _)
          (by nlinarith [hlam_r₀, show 0 ≤ lam * r₀ by positivity])
      calc ∫ h in S_in, g₁ h
          ≤ (Real.exp 3 * lam ^ 2 + Real.exp 1 * (122 * lam / R)) * (C₂ * r₀ ^ (2 - α)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans hball2_bd.2) (by positivity))
        _ = C₂ * (Real.exp 3 * (lam ^ 2 * r₀ ^ (2 - α)) +
              122 * Real.exp 1 * ((lam / R) * r₀ ^ (2 - α))) := by ring
        _ ≤ C₂ * (Real.exp 3 * r₀ ^ (-α) + 122 * Real.exp 1 * r₀ ^ (-α)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hlam2_r₀ (Real.exp_nonneg 3))
                (mul_le_mul_of_nonneg_left hlamR_r₀ (by positivity))) hC₂_nn
        _ = ((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) := by ring
    have hOut : ∫ h in S_out, g₁ h ≤ 2 * M_out := by
      have h1 := setIntegral_mono_on hint_g₁_out (hint_out_exp.const_mul 2) hSout_m hg₁_out_le
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hM_out_bd zero_le_two)
    exact add_le_add hIn hOut
  change ∫ h in Bρ, (Real.exp (s * φ (x + h)) + Real.exp (s * φ (x - h)) - 2 * e₀) *
      stableLikeRadialProfile β d α ψ ‖h‖ ≤ _
  rw [hfactor, mul_comm e₀]
  exact mul_le_mul_of_nonneg_right hI₁_le (Real.exp_nonneg _)

private lemma davies_generator_holder_shell_bound (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {L₃ L₄ ρκ Cκ : ℝ} (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρκ κ) (hCκ_nn : 0 ≤ Cκ)
    (hballκ : ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖z‖ ^ (1 + ρκ) * stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 r) volume ∧
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖z‖ ^ (1 + ρκ) * stableLikeRadialProfile β d α ψ ‖z‖ ≤ Cκ * r ^ (1 + ρκ - α))
    {ρ lam R r₀ M_out s : ℝ} {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hlam : 0 < lam) (hR : 0 < R) (hr₀ : 0 < r₀) (hr₀_le1 : r₀ ≤ 1) (hlam_r₀ : lam * r₀ ≤ 1)
    (hs : |s| = 1)
    (hM_out_bd : ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ Metric.ball 0 r₀,
        Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out) :
    ∫ h in Metric.closedBall 0 ρ,
        (Real.exp (s * daviesBumpTest x₀ R lam (x + h)) -
          Real.exp (s * daviesBumpTest x₀ R lam x)) *
          (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖ ≤
      (Real.exp 1 * L₄ * Cκ * r₀ ^ (-α) + 2 * L₃ * M_out) *
        Real.exp (s * daviesBumpTest x₀ R lam x) := by
  have hψ := hadm.hasTemperingProfile
  have hρκ_pos : 0 < ρκ := lt_trans (half_pos hadm.alpha_pos) hκ.half_lt_rho
  let Bρ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ρ
  let Br : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r₀
  let S_in : Set (EuclideanSpace ℝ (Fin d)) := Bρ ∩ Br
  let S_out : Set (EuclideanSpace ℝ (Fin d)) := Bρ \ Br
  have hBρ_m : MeasurableSet Bρ := Metric.isClosed_closedBall.measurableSet
  have hSin_m : MeasurableSet S_in := hBρ_m.inter Metric.isOpen_ball.measurableSet
  have hSout_m : MeasurableSet S_out := hBρ_m.diff Metric.isOpen_ball.measurableSet
  have hdisj : Disjoint S_in S_out := disjoint_sdiff_self_right.mono_left inter_subset_right
  obtain ⟨hj_meas, hj_nn⟩ := radialProfile_norm_meas_nonneg (d := d) (α := α) hψ
  have hint_out_exp := integrableOn_exp_radial_outer hadm (ρ := ρ) hlam hr₀
  have hballκ_bd := hballκ hr₀
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := daviesBumpTest x₀ R lam
  have hφ_cont : Continuous φ := by
    have heq : φ = fun y ↦ (lam * R / 16) * unitQuinticBump x₀ R y :=
      funext fun y ↦ daviesBumpTest_def x₀ R lam y
    rw [heq]; exact continuous_const.mul (lipschitzWith_unitQuinticBump x₀ hR).continuous
  have hφ_lip : ∀ h, |s * φ (x + h) - s * φ x| ≤ lam * ‖h‖ := fun h ↦ by
    rw [← mul_sub, abs_mul, hs, one_mul]
    exact (daviesBumpTest_diff_bounds hR hlam.le x h).1
  let e₀ : ℝ := Real.exp (s * φ x)
  let g₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    (Real.exp (s * φ (x + h) - s * φ x) - 1) * (κ x (x + h) - κ x x) *
      stableLikeRadialProfile β d α ψ ‖h‖
  have hκx_meas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦ κ x (x + h) - κ x x) :=
    (hκ.measurable_uncurry.comp (measurable_const.prodMk (measurable_const.add measurable_id))).sub
      measurable_const
  have hg₂_meas : Measurable g₂ :=
    (((Real.measurable_exp.comp
      ((measurable_const.mul (hφ_cont.measurable.comp
        (measurable_const.add measurable_id))).sub measurable_const)).sub
      measurable_const).mul hκx_meas).mul hj_meas
  have hfactor : ∫ h in Bρ, (Real.exp (s * φ (x + h)) - e₀) * (κ x (x + h) - κ x x) *
      stableLikeRadialProfile β d α ψ ‖h‖ = e₀ * ∫ h in Bρ, g₂ h := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hBρ_m fun h _ ↦ ?_
    dsimp only [e₀, g₂]
    have ha : Real.exp (s * φ x) * Real.exp (s * φ (x + h) - s * φ x) =
        Real.exp (s * φ (x + h)) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination -((κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖) * ha
  have hg₂_in_dom : ∀ h ∈ S_in, |g₂ h| ≤
      (Real.exp 1 * L₄ * lam) *
        (‖h‖ ^ (1 + ρκ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
    intro h hh
    have hlt : ‖h‖ < r₀ := by simpa [Br, Metric.mem_ball, dist_zero_right] using hh.2
    have hlt1 : ‖x - (x + h)‖ < 1 := by
      rw [show x - (x + h) = -h by abel, norm_neg]; exact hlt.trans_le hr₀_le1
    have hκ_bd : |κ x (x + h) - κ x x| ≤ L₄ * ‖h‖ ^ ρκ := by
      have h1 := hκ.holder_bound hlt1
      rwa [show x - (x + h) = -h by abel, norm_neg] at h1
    have hlamh1 : lam * ‖h‖ ≤ 1 := (mul_le_mul_of_nonneg_left hlt.le hlam.le).trans hlam_r₀
    have hexp_bd : |Real.exp (s * φ (x + h) - s * φ x) - 1| ≤ Real.exp 1 * lam * ‖h‖ := by
      calc |Real.exp (s * φ (x + h) - s * φ x) - 1|
          ≤ Real.exp |s * φ (x + h) - s * φ x| - 1 := abs_exp_sub_one_le _
        _ ≤ Real.exp (lam * ‖h‖) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr (hφ_lip h)) 1
        _ ≤ Real.exp 1 * (lam * ‖h‖) := exp_sub_one_le_e_mul (by positivity) hlamh1
        _ = Real.exp 1 * lam * ‖h‖ := by ring
    dsimp only [g₂]
    rw [abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
    calc |Real.exp (s * φ (x + h) - s * φ x) - 1| * |κ x (x + h) - κ x x| *
            stableLikeRadialProfile β d α ψ ‖h‖
        ≤ (Real.exp 1 * lam * ‖h‖) * (L₄ * ‖h‖ ^ ρκ) *
            stableLikeRadialProfile β d α ψ ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_bd hκ_bd (abs_nonneg _) (by positivity)) (hj_nn h)
      _ = (Real.exp 1 * L₄ * lam) *
            ((‖h‖ * ‖h‖ ^ ρκ) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
      _ = (Real.exp 1 * L₄ * lam) *
            (‖h‖ ^ (1 + ρκ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
          by_cases hh0 : ‖h‖ = 0
          · rw [hh0, zero_mul, Real.zero_rpow (by positivity), zero_mul]
          · rw [Real.rpow_add (lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)), Real.rpow_one]
  have hg₂_out_dom : ∀ h ∈ S_out, |g₂ h| ≤
      2 * L₃ * (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) := fun h _ ↦ by
    have hκ_bd : |κ x (x + h) - κ x x| ≤ 2 * L₃ := by
      rw [abs_le]
      constructor <;> linarith [hκ.le_upper x (x + h), hκ.le_upper x x,
        hκ.nonneg x (x + h), hκ.nonneg x x]
    have hexp_bd : |Real.exp (s * φ (x + h) - s * φ x) - 1| ≤ Real.exp (2 * lam * ‖h‖) := by
      calc |Real.exp (s * φ (x + h) - s * φ x) - 1|
          ≤ Real.exp |s * φ (x + h) - s * φ x| - 1 := abs_exp_sub_one_le _
        _ ≤ Real.exp (lam * ‖h‖) := by have := Real.exp_le_exp.mpr (hφ_lip h); linarith
        _ ≤ Real.exp (2 * lam * ‖h‖) :=
            Real.exp_le_exp.mpr (by nlinarith [hlam, norm_nonneg h])
    dsimp only [g₂]
    rw [abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
    calc |Real.exp (s * φ (x + h) - s * φ x) - 1| * |κ x (x + h) - κ x x| *
            stableLikeRadialProfile β d α ψ ‖h‖
        ≤ Real.exp (2 * lam * ‖h‖) * (2 * L₃) * stableLikeRadialProfile β d α ψ ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_bd hκ_bd (abs_nonneg _) (Real.exp_nonneg _)) (hj_nn h)
      _ = 2 * L₃ * (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
  have hint_g₂_in : IntegrableOn g₂ S_in volume := by
    refine ((hballκ_bd.1.mono_set inter_subset_right).const_mul
        (Real.exp 1 * L₄ * lam)).mono'
      hg₂_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSin_m] with h hh
    rw [Real.norm_eq_abs]; exact hg₂_in_dom h hh
  have hint_g₂_out : IntegrableOn g₂ S_out volume := by
    refine (hint_out_exp.const_mul (2 * L₃)).mono' hg₂_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSout_m] with h hh
    rw [Real.norm_eq_abs]; exact hg₂_out_dom h hh
  have hI₂_le : ∫ h in Bρ, g₂ h ≤ Real.exp 1 * L₄ * Cκ * r₀ ^ (-α) + 2 * L₃ * M_out := by
    rw [(inter_union_sdiff Bρ Br).symm, setIntegral_union hdisj hSout_m hint_g₂_in hint_g₂_out]
    have hL₄_nn : 0 ≤ L₄ := hκ.L₄_pos.le
    have hL₃_nn : 0 ≤ L₃ := hκ.L₃_pos.le
    have hIn : ∫ h in S_in, g₂ h ≤ Real.exp 1 * L₄ * Cκ * r₀ ^ (-α) := by
      have h1 : ∫ h in S_in, g₂ h ≤ ∫ h in S_in,
          (Real.exp 1 * L₄ * lam) *
            (‖h‖ ^ (1 + ρκ) * stableLikeRadialProfile β d α ψ ‖h‖) :=
        setIntegral_mono_on hint_g₂_in
          ((hballκ_bd.1.mono_set inter_subset_right).const_mul _) hSin_m
          (fun h hh ↦ (le_abs_self _).trans (hg₂_in_dom h hh))
      rw [integral_const_mul] at h1
      have h2 := setIntegral_mono_set hballκ_bd.1 (ae_of_all _ fun h ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hj_nn h))
        (Eventually.of_forall (inter_subset_right : S_in ⊆ Br))
      have hpow_le : lam * r₀ ^ (1 + ρκ - α) ≤ r₀ ^ (-α) := by
        have hid : lam * r₀ ^ (1 + ρκ - α) = (lam * r₀) * r₀ ^ ρκ * r₀ ^ (-α) := by
          rw [show (1 + ρκ - α : ℝ) = (1 + ρκ) + (-α) by ring, Real.rpow_add hr₀,
            Real.rpow_add hr₀, Real.rpow_one]; ring
        rw [hid]
        have hrκ_le : r₀ ^ ρκ ≤ 1 := Real.rpow_le_one hr₀.le hr₀_le1 hρκ_pos.le
        have hprod : (lam * r₀) * r₀ ^ ρκ ≤ 1 := by
          nlinarith [hlam_r₀, hrκ_le, show 0 ≤ lam * r₀ by positivity,
            Real.rpow_nonneg hr₀.le ρκ]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hr₀.le _) hprod
      calc ∫ h in S_in, g₂ h
          ≤ Real.exp 1 * L₄ * lam * (Cκ * r₀ ^ (1 + ρκ - α)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans hballκ_bd.2) (by positivity))
        _ = Real.exp 1 * L₄ * Cκ * (lam * r₀ ^ (1 + ρκ - α)) := by ring
        _ ≤ Real.exp 1 * L₄ * Cκ * r₀ ^ (-α) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hOut : ∫ h in S_out, g₂ h ≤ 2 * L₃ * M_out := by
      have h1 : ∫ h in S_out, g₂ h ≤ ∫ h in S_out,
          2 * L₃ * (Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖) :=
        setIntegral_mono_on hint_g₂_out (hint_out_exp.const_mul (2 * L₃)) hSout_m
          (fun h hh ↦ (le_abs_self _).trans (hg₂_out_dom h hh))
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hM_out_bd (by positivity))
    exact add_le_add hIn hOut
  change ∫ h in Bρ, (Real.exp (s * φ (x + h)) - e₀) * (κ x (x + h) - κ x x) *
      stableLikeRadialProfile β d α ψ ‖h‖ ≤ _
  rw [hfactor, mul_comm e₀]
  exact mul_le_mul_of_nonneg_right hI₂_le (Real.exp_nonneg _)

/-- **Unified Master Annulus Davies Bound**: reduces `exists_wholeSpace_master_davies_bound`
directly to a single outer-shell integral bound `M_out` and tail kernel bound `M_tail`. -/
theorem exists_wholeSpace_master_annulus_bound (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C_m > 0, ∃ C_exp > 0, ∀ {t ρ lam M_out M_tail : ℝ},
      0 < t → 0 < ρ → 0 < lam → 0 ≤ M_out → 0 ≤ M_tail →
      ∀ {x₀ y₀ : EuclideanSpace ℝ (Fin d)}, x₀ ≠ y₀ →
      (∀ x y : EuclideanSpace ℝ (Fin d), ρ < ‖x - y‖ →
        stableLikeJumpKernel β α ψ κ x y ≤ M_tail) →
      (∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \
            Metric.ball 0 (min 1 (min lam⁻¹ ‖x₀ - y₀‖)),
          Real.exp (2 * lam * ‖h‖) * stableLikeRadialProfile β d α ψ ‖h‖ ≤ M_out) →
      p t x₀ y₀ ≤
        C_m * t ^ (-(d : ℝ) / α) *
          Real.exp (C_exp * ((min 1 ρ) ^ (-α) + (min 1 (min lam⁻¹ ‖x₀ - y₀‖)) ^ (-α) + M_out) * t -
            lam * ‖x₀ - y₀‖ / 16) + t * M_tail := by
  have hadm := hsys.admissible
  obtain ⟨C_m, hCm_pos, hmaster⟩ := exists_wholeSpace_master_davies_bound hsys
  obtain ⟨L₃, L₄, ρκ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hL₄ : 0 < L₄ := hκ.L₄_pos
  have hqκ : α < 1 + ρκ := by linarith [hκ.half_lt_rho, hadm.alpha_lt_two]
  obtain ⟨C₂, hC₂_nn, hball2⟩ := radialProfile_ball_rpow_bound hadm hadm.alpha_lt_two
  obtain ⟨Cκ, hCκ_nn, hballκ⟩ := radialProfile_ball_rpow_bound hadm hqκ
  let C_loc : ℝ := max (L₃ * Real.exp 2 * C₂ + L₃)
    ((1 / 2 : ℝ) * L₃ * ((Real.exp 3 + 122 * Real.exp 1) * C₂ + 2) +
      Real.exp 1 * L₄ * Cκ + 2 * L₃) + 1
  have hCloc_pos : 0 < C_loc := by positivity
  refine ⟨C_m, hCm_pos, max 1 ((3 / 2 : ℝ) * C_loc), by positivity,
    fun {t ρ lam M_out M_tail} ht hρ hlam hM_out hM_tail {x₀ y₀} hne htail hout ↦ ?_⟩
  let R : ℝ := ‖x₀ - y₀‖
  have hR_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let r₀ : ℝ := min 1 (min lam⁻¹ R)
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (lt_min (inv_pos.mpr hlam) hR_pos)
  have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
  have hr₀_le_inv : r₀ ≤ lam⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_le_R : r₀ ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  have hlam_r₀ : lam * r₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hr₀_le_inv hlam.le).trans_eq (mul_inv_cancel₀ hlam.ne')
  have hminρ_pos : 0 < min 1 ρ := lt_min zero_lt_one hρ
  let M : ℝ := C_loc * (r₀ ^ (-α) + M_out)
  have hrp_nn : 0 ≤ r₀ ^ (-α) := Real.rpow_nonneg hr₀_pos.le _
  have hM_nn : 0 ≤ M := mul_nonneg hCloc_pos.le (add_nonneg hrp_nn hM_out)
  have hΓ : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ h in Metric.closedBall 0 ρ,
        daviesJumpGauge (lam * ‖h‖) * stableLikeJumpKernel β α ψ κ x (x + h) ≤ M := by
    intro x
    have h1 := davies_gauge_shell_bound hadm hκ hC₂_nn hball2 hlam hr₀_pos hlam_r₀ hout x
    have hCloc_ge : L₃ * Real.exp 2 * C₂ + L₃ ≤ C_loc := by
      dsimp only [C_loc]; linarith [le_max_left (L₃ * Real.exp 2 * C₂ + L₃)
        ((1 / 2 : ℝ) * L₃ * ((Real.exp 3 + 122 * Real.exp 1) * C₂ + 2) +
          Real.exp 1 * L₄ * Cκ + 2 * L₃)]
    have hle : L₃ * Real.exp 2 * C₂ * r₀ ^ (-α) + L₃ * M_out ≤ C_loc * (r₀ ^ (-α) + M_out) := by
      have ha1 : L₃ * Real.exp 2 * C₂ ≤ C_loc := by linarith
      have ha2 : L₃ ≤ C_loc := by
        have : 0 ≤ L₃ * Real.exp 2 * C₂ := by positivity
        linarith
      nlinarith
    exact h1.trans hle
  have hL1 : ∀ s : ℝ, |s| = 1 → ∀ x : EuclideanSpace ℝ (Fin d),
      truncatedNonlocalGenerator β α ψ κ ρ
        (fun y ↦ Real.exp (s * daviesBumpTest x₀ ‖x₀ - y₀‖ lam y)) x ≤
        M * Real.exp (s * daviesBumpTest x₀ ‖x₀ - y₀‖ lam x) := by
    intro s hs x
    rw [truncatedNonlocalGenerator_def]
    have h1 := davies_generator_symm_shell_bound hadm hC₂_nn hball2 hlam hR_pos hr₀_pos hlam_r₀
      hr₀_le_R hs hout (x₀ := x₀) (x := x)
    have h2 := davies_generator_holder_shell_bound hadm hκ hCκ_nn hballκ hlam hR_pos hr₀_pos
      hr₀_le1 hlam_r₀ hs hout (x₀ := x₀) (x := x)
    let e₀ : ℝ := Real.exp (s * daviesBumpTest x₀ R lam x)
    have he₀_nn : 0 ≤ e₀ := Real.exp_nonneg _
    have hRHS1 : 0 ≤ ((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out := by positivity
    have hterm1 : (1 / 2 : ℝ) * κ x x *
        (∫ h in Metric.closedBall 0 ρ,
          (Real.exp (s * daviesBumpTest x₀ R lam (x + h)) +
            Real.exp (s * daviesBumpTest x₀ R lam (x - h)) -
            2 * Real.exp (s * daviesBumpTest x₀ R lam x)) *
            stableLikeRadialProfile β d α ψ ‖h‖) ≤
        ((1 / 2 : ℝ) * L₃ *
          (((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out)) * e₀ := by
      have hκ_nn : 0 ≤ (1 / 2 : ℝ) * κ x x := by linarith [hκ.nonneg x x]
      calc (1 / 2 : ℝ) * κ x x * _
          ≤ (1 / 2 : ℝ) * κ x x *
              ((((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out) * e₀) :=
            mul_le_mul_of_nonneg_left h1 hκ_nn
        _ ≤ (1 / 2 : ℝ) * L₃ *
              ((((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out) * e₀) :=
            mul_le_mul_of_nonneg_right (by linarith [hκ.le_upper x x]) (mul_nonneg hRHS1 he₀_nn)
        _ = ((1 / 2 : ℝ) * L₃ *
              (((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out)) * e₀ := by ring
    have hCloc_ge : (1 / 2 : ℝ) * L₃ * ((Real.exp 3 + 122 * Real.exp 1) * C₂ + 2) +
        Real.exp 1 * L₄ * Cκ + 2 * L₃ ≤ C_loc := by
      dsimp only [C_loc]; linarith [le_max_right (L₃ * Real.exp 2 * C₂ + L₃)
        ((1 / 2 : ℝ) * L₃ * ((Real.exp 3 + 122 * Real.exp 1) * C₂ + 2) +
          Real.exp 1 * L₄ * Cκ + 2 * L₃)]
    have hcoeff :
        (1 / 2 : ℝ) * L₃ * (((Real.exp 3 + 122 * Real.exp 1) * C₂) * r₀ ^ (-α) + 2 * M_out) +
          (Real.exp 1 * L₄ * Cκ * r₀ ^ (-α) + 2 * L₃ * M_out) ≤ M := by
      have ha1 : (1 / 2 : ℝ) * L₃ * ((Real.exp 3 + 122 * Real.exp 1) * C₂) +
          Real.exp 1 * L₄ * Cκ ≤ C_loc := by
        have hpos1 : 0 ≤ (1 / 2 : ℝ) * L₃ * 2 := by positivity
        have hpos2 : 0 ≤ 2 * L₃ := by positivity
        linarith
      have ha2 : (1 / 2 : ℝ) * L₃ * 2 + 2 * L₃ ≤ C_loc := by
        have hpos1 : 0 ≤ (1 / 2 : ℝ) * L₃ * ((Real.exp 3 + 122 * Real.exp 1) * C₂) := by positivity
        have hpos2 : 0 ≤ Real.exp 1 * L₄ * Cκ := by positivity
        linarith
      dsimp only [M]; nlinarith
    exact ((add_le_add hterm1 h2).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hcoeff he₀_nn)
  have hbd := hmaster ht hρ hlam.le hM_nn hM_nn hM_tail hne htail hΓ hL1
  refine hbd.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by positivity)) le_rfl)
  have hexp_le : (min 1 ρ) ^ (-α) + (1 / 2 : ℝ) * M + M ≤
      max 1 ((3 / 2 : ℝ) * C_loc) * ((min 1 ρ) ^ (-α) + r₀ ^ (-α) + M_out) := by
    have h1 : (1 : ℝ) ≤ max 1 ((3 / 2 : ℝ) * C_loc) := le_max_left _ _
    have h2 : (3 / 2 : ℝ) * C_loc ≤ max 1 ((3 / 2 : ℝ) * C_loc) := le_max_right _ _
    have hρp : 0 ≤ (min 1 ρ) ^ (-α) := Real.rpow_nonneg hminρ_pos.le _
    dsimp only [M]; nlinarith
  have hmul := mul_le_mul_of_nonneg_right hexp_le ht.le
  linarith

end MasterAnnulusReduction

end ProbabilityTheory
