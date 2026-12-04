module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.JumpDirichletHeatKernel.CauchySubordination
public import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt
import PaperLib.Probability.JumpDirichletHeatKernel.JumpExitBound
import PaperLib.Probability.JumpDirichletHeatKernel.JumpGreenBalayage
import PaperLib.Probability.JumpDirichletHeatKernel.JumpParabolicHarnack
import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.AronsonBoundProof

/-!
# Whole-Space Aronson Bounds, Ball Exit Regularity, and Parabolic Harnack Inequality

Proxy-free whole-space Aronson comparison predicates, scale-invariant ball exit survival bounds,
and scale-adapted ball parabolic Harnack inequalities for Euclidean symmetric pure-jump Hunt
processes on $\mathbb{R}^d$, together with (under standard Lean axioms) structural corollaries,
base-case witnesses
(including the genuine Bochner-subordinated Cauchy–Poisson jump heat kernel), hypothesis-sharpness
counterexamples, four canonical proved external `megatheorem`s, and their `@[megatheorem_corollary]`
consequences.

## Main declarations

* `ProbabilityTheory.SatisfiesAronsonProfileSandwich`, `SatisfiesWholeSpaceAronson`,
  `SatisfiesBallExitScaleBound`, `SatisfiesBallParabolicHarnack`: proxy-free predicates.
* `SatisfiesWholeSpaceAronson.{exists_pureStable_bounds, integrableOn_Ioi_of_ne,
  exists_greenFunction_bounds}`,
  `SatisfiesBallExitScaleBound.{exists_asymptoticScale_survival_lower,
  exists_singleJump_interior_ball_transition_lower, exists_interior_nearDiagonal_lower}`: unmarked
  (under standard Lean axioms) structural corollaries (together with their `_zero` pure-stable
  specializations).
* `satisfiesWholeSpaceAronson_modelPureStable`,
  `satisfiesWholeSpaceAronson_cauchyPoissonHeatKernel`,
  `isSymmetricSubMarkovDensity_cauchyPoisson_real`, `satisfiesBallExitScaleBound_ballUniform`,
  `satisfiesBallExitScaleBound_ballConstScaled`, `satisfiesBallParabolicHarnack_ballUniform`,
  `satisfiesBallParabolicHarnack_ballConstScaled`, and `not_*` sharpness counterexamples: unmarked
  (under standard Lean axioms) base-case witnesses and counterexamples.
* `fukushima_jumpHunt_exists`, `chenKumagai_wholeSpace_aronson`, `chenKumagai_ballExit_scaleBound`,
  `chenKumagai_ball_parabolicHarnack`: four canonical proved external `megatheorem`s, plus their
  `@[megatheorem_corollary]` consequences on `IsJumpHuntHeatKernel`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. standard Lean axioms Whole-Space Aronson, Ball Exit, and Ball Parabolic Harnack
Predicates -/

section CorePredicates

/-- Two-sided whole-space Aronson profile sandwich at time threshold $T > 0$ with comparison
parameters $\gamma \ge 1$, $C_1 \ge 1$, and $c \ge 1$: for $t \in (0, T]$, $p(t, x, y)$ is
comparable to `stableLikeSmallTimeProfile`, and for $t \ge T$, it is comparable to
`stableLikeLargeTimeProfile`. -/
def SatisfiesAronsonProfileSandwich {d : ℕ} (β : ℝ≥0∞) (α γ T C₁ c : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  1 ≤ γ ∧ 0 < T ∧ 1 ≤ C₁ ∧ 1 ≤ c ∧
    (∀ x y : EuclideanSpace ℝ (Fin d), Measurable fun t : ℝ ↦ p t x y) ∧
    (∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      c⁻¹ * stableLikeSmallTimeProfile β d α C₁ γ T t ‖x - y‖ ≤ p t x y ∧
        p t x y ≤ c * stableLikeSmallTimeProfile β d α C₁⁻¹ γ⁻¹ T t ‖x - y‖) ∧
    (∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
      c⁻¹ * stableLikeLargeTimeProfile β d α C₁ T t ‖x - y‖ ≤ p t x y ∧
        p t x y ≤ c * stableLikeLargeTimeProfile β d α C₁⁻¹ T t ‖x - y‖)

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesAronsonProfileSandwich`. -/
@[simp, grind =]
lemma satisfiesAronsonProfileSandwich_iff {d : ℕ} (β : ℝ≥0∞) (α γ T C₁ c : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesAronsonProfileSandwich β α γ T C₁ c p ↔
      1 ≤ γ ∧ 0 < T ∧ 1 ≤ C₁ ∧ 1 ≤ c ∧
        (∀ x y : EuclideanSpace ℝ (Fin d), Measurable fun t : ℝ ↦ p t x y) ∧
        (∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
          c⁻¹ * stableLikeSmallTimeProfile β d α C₁ γ T t ‖x - y‖ ≤ p t x y ∧
            p t x y ≤ c * stableLikeSmallTimeProfile β d α C₁⁻¹ γ⁻¹ T t ‖x - y‖) ∧
        (∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
          c⁻¹ * stableLikeLargeTimeProfile β d α C₁ T t ‖x - y‖ ≤ p t x y ∧
            p t x y ≤ c * stableLikeLargeTimeProfile β d α C₁⁻¹ T t ‖x - y‖) :=
  Iff.rfl

/-- Rate monotonicity of `ProbabilityTheory.SatisfiesAronsonProfileSandwich`: enlarging
$\gamma_1 \le \gamma_2$ preserves the two-sided Aronson profile sandwich. -/
theorem SatisfiesAronsonProfileSandwich.mono_rate {d : ℕ} {β : ℝ≥0∞} {α γ₁ γ₂ T C₁ c : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hγ : γ₁ ≤ γ₂)
    (hsand : SatisfiesAronsonProfileSandwich β α γ₁ T C₁ c p) :
    SatisfiesAronsonProfileSandwich β α γ₂ T C₁ c p := by
  obtain ⟨hγ₁, hT, hC₁, hc, hmeas, hsm, hlg⟩ := hsand
  have hγ_inv : γ₂⁻¹ ≤ γ₁⁻¹ := (inv_le_inv₀ (by linarith) (by linarith)).mpr hγ
  refine ⟨hγ₁.trans hγ, hT, hC₁, hc, hmeas, fun t ht x y ↦ ?_, hlg⟩
  obtain ⟨hlo, hhi⟩ := hsm t ht x y
  exact ⟨(mul_le_mul_of_nonneg_left
      (stableLikeSmallTimeProfile_anti_param β d α le_rfl hγ ht.1 ht.2 ‖x - y‖)
      (inv_nonneg.mpr (zero_le_one.trans hc))).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_left
      (stableLikeSmallTimeProfile_anti_param β d α le_rfl hγ_inv ht.1 ht.2 ‖x - y‖)
      (zero_le_one.trans hc))⟩

/-- Global whole-space two-sided Aronson heat-kernel specification at comparison rate $\gamma \ge 1$
across all positive time thresholds $T > 0$. -/
def SatisfiesWholeSpaceAronson {d : ℕ} (β : ℝ≥0∞) (α γ : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  1 ≤ γ ∧ ∀ T > 0, ∃ C₁ ≥ 1, ∃ c ≥ 1,
    SatisfiesAronsonProfileSandwich β α γ T C₁ c p

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesWholeSpaceAronson`. -/
@[simp, grind =]
lemma satisfiesWholeSpaceAronson_iff {d : ℕ} (β : ℝ≥0∞) (α γ : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesWholeSpaceAronson β α γ p ↔
      1 ≤ γ ∧ ∀ T > 0, ∃ C₁ ≥ 1, ∃ c ≥ 1,
        SatisfiesAronsonProfileSandwich β α γ T C₁ c p :=
  Iff.rfl

/-- Rate monotonicity of `ProbabilityTheory.SatisfiesWholeSpaceAronson`: enlarging
$\gamma_1 \le \gamma_2$ preserves global whole-space Aronson bounds. -/
theorem SatisfiesWholeSpaceAronson.mono_rate {d : ℕ} {β : ℝ≥0∞} {α γ₁ γ₂ : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hγ : γ₁ ≤ γ₂)
    (hAr : SatisfiesWholeSpaceAronson β α γ₁ p) :
    SatisfiesWholeSpaceAronson β α γ₂ p :=
  ⟨hAr.1.trans hγ, fun T hT ↦
    let ⟨C₁, hC₁, c, hc, hs⟩ := hAr.2 T hT
    ⟨C₁, hC₁, c, hc, hs.mono_rate hγ⟩⟩

/-- Scale-invariant ball exit survival bound: for every multiplier $\kappa_0 > 0$, there exists
$c > 0$ such that for every radius $r > 0$, every $t \in (0, \kappa_0\,\Phi_{\beta, \alpha}(r)]$,
and every center $y \in \mathbb{R}^d$, the ball survival probability is at least $c$. -/
def SatisfiesBallExitScaleBound {d : ℕ} (β : ℝ≥0∞) (α : ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ κ₀ > 0, ∃ c > 0, ∀ r > 0,
    ∀ t ∈ Ioc 0 (κ₀ * stableLikeScale β α r),
      ∀ y : EuclideanSpace ℝ (Fin d),
        c ≤ survivalProb (pD (Metric.ball y r)) (Metric.ball y r) t y volume

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesBallExitScaleBound`. -/
@[simp, grind =]
lemma satisfiesBallExitScaleBound_iff {d : ℕ} (β : ℝ≥0∞) (α : ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesBallExitScaleBound β α pD ↔
      ∀ κ₀ > 0, ∃ c > 0, ∀ r > 0,
        ∀ t ∈ Ioc 0 (κ₀ * stableLikeScale β α r),
          ∀ y : EuclideanSpace ℝ (Fin d),
            c ≤ survivalProb (pD (Metric.ball y r)) (Metric.ball y r) t y volume :=
  Iff.rfl

/-- Scale-adapted ball parabolic Harnack inequality on Euclidean balls $B(x_0, R) \subseteq D$
inside arbitrary open sets $D \subseteq \mathbb{R}^d$ for time-shifted killed transition densities
$(t, y) \mapsto p_D(s_0 + t, x_*, y)$ ($s_0 \ge 0$, $x_* \in D$) across separated parabolic
cylinders at natural time scale $\tau = \Phi_{\beta, \alpha}(R)$. -/
def SatisfiesBallParabolicHarnack {d : ℕ} (β : ℝ≥0∞) (α : ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ {δ θ₁ θ₂ θ₃ θ₄ : ℝ}, 0 < δ → δ < 1 → 0 < θ₁ → θ₁ ≤ θ₂ → θ₂ < θ₃ → θ₃ ≤ θ₄ →
    ∃ C_H ≥ 1, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 < R →
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D → Metric.ball x₀ R ⊆ D →
        ∀ {s₀ : ℝ}, 0 ≤ s₀ → ∀ x_star ∈ D,
          SatisfiesParabolicHarnack
            (Icc (θ₁ * stableLikeScale β α R) (θ₂ * stableLikeScale β α R) ×ˢ
              Metric.ball x₀ (δ * R))
            (Icc (θ₃ * stableLikeScale β α R) (θ₄ * stableLikeScale β α R) ×ˢ
              Metric.ball x₀ (δ * R))
            C_H (fun t y ↦ pD D (s₀ + t) x_star y)

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesBallParabolicHarnack`. -/
@[simp, grind =]
lemma satisfiesBallParabolicHarnack_iff {d : ℕ} (β : ℝ≥0∞) (α : ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesBallParabolicHarnack β α pD ↔
      ∀ {δ θ₁ θ₂ θ₃ θ₄ : ℝ}, 0 < δ → δ < 1 → 0 < θ₁ → θ₁ ≤ θ₂ → θ₂ < θ₃ → θ₃ ≤ θ₄ →
        ∃ C_H ≥ 1, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 < R →
          ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D → Metric.ball x₀ R ⊆ D →
            ∀ {s₀ : ℝ}, 0 ≤ s₀ → ∀ x_star ∈ D,
              SatisfiesParabolicHarnack
                (Icc (θ₁ * stableLikeScale β α R) (θ₂ * stableLikeScale β α R) ×ˢ
                  Metric.ball x₀ (δ * R))
                (Icc (θ₃ * stableLikeScale β α R) (θ₄ * stableLikeScale β α R) ×ˢ
                  Metric.ball x₀ (δ * R))
                C_H (fun t y ↦ pD D (s₀ + t) x_star y) :=
  Iff.rfl

end CorePredicates

/-! ### 2. standard Lean axioms Structural Corollaries -/

section StandardAxiomsStructuralCorollaries

/-- Global threshold-independent pure-stable ($\beta = 0$) two-sided heat-kernel bounds deduced
unconditionally from `ProbabilityTheory.SatisfiesWholeSpaceAronson 0 α γ p`: there exists
$c_0 \ge 1$ such that for all $t > 0$ and $x, y \in \mathbb{R}^d$, $p(t, x, y)$ is comparable to
$t^{-d/\alpha}$ on the diagonal and to $\min(t^{-d/\alpha},\, t\,\|x - y\|^{-d - \alpha})$ off the
diagonal. -/
theorem SatisfiesWholeSpaceAronson.exists_pureStable_bounds {d : ℕ} {α γ : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hAr : SatisfiesWholeSpaceAronson 0 α γ p) :
    ∃ c₀ ≥ 1, ∀ t > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
      c₀⁻¹ * (if x = y then t ^ (-(d : ℝ) / α)
        else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) ≤ p t x y ∧
      p t x y ≤ c₀ * (if x = y then t ^ (-(d : ℝ) / α)
        else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) := by
  obtain ⟨C₁, _, c, hc, hsand⟩ := hAr.2 1 zero_lt_one; have hγ := hAr.1
  have he_ge : 1 ≤ Real.exp γ := Real.one_le_exp (by linarith)
  let c₀ : ℝ := c * Real.exp γ; have hc₀ : 1 ≤ c₀ := one_le_mul_of_one_le_of_one_le hc he_ge
  have hc_le_c₀ : c ≤ c₀ := le_mul_of_one_le_right (by linarith) he_ge
  have hc₀_inv_le : c₀⁻¹ ≤ c⁻¹ :=
    (inv_le_inv₀ (zero_lt_one.trans_le hc₀) (zero_lt_one.trans_le hc)).mpr hc_le_c₀
  have hsand_c₀ : ∀ {u v : ℝ}, 0 ≤ u → c⁻¹ * u ≤ v → v ≤ c * u → c₀⁻¹ * u ≤ v ∧ v ≤ c₀ * u :=
    fun hu hlo hhi ↦ ⟨(mul_le_mul_of_nonneg_right hc₀_inv_le hu).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right hc_le_c₀ hu)⟩
  refine ⟨c₀, hc₀, fun t ht x y ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · obtain ⟨hlo, hhi⟩ := hsand.2.2.2.2.2.1 t ⟨ht, ht1⟩ x y
    by_cases hxy : x = y
    · subst hxy; simp only [sub_self, norm_zero, ↓reduceIte,
        stableLikeSmallTimeProfile_zero_right ht zero_lt_one] at hlo hhi ⊢
      exact hsand_c₀ (Real.rpow_nonneg ht.le _) hlo hhi
    · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      simp only [hxy, ↓reduceIte]
      rw [stableLikeSmallTimeProfile_of_le_one zero_le_one ht zero_lt_one hr] at hlo hhi
      simp only [ENNReal.toReal_zero, Real.rpow_zero, mul_one] at hlo hhi
      set A := t ^ (-(d : ℝ) / α); set B := t * ‖x - y‖ ^ (-(d : ℝ) - α)
      have hA : 0 ≤ A := Real.rpow_nonneg ht.le _; have hB : 0 ≤ B := by positivity
      refine ⟨?_, hhi.trans ((mul_le_mul_of_nonneg_left (min_le_min le_rfl (mul_le_of_le_one_right
        hB (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (by linarith))))))
        (by linarith)).trans (mul_le_mul_of_nonneg_right hc_le_c₀ (le_min hA hB)))⟩
      have hmin : Real.exp (-γ) * min A B ≤ min A (B * Real.exp (-γ)) := by
        rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
        exact min_le_min (mul_le_of_le_one_left hA (Real.exp_le_one_iff.mpr (by linarith)))
          (by rw [mul_comm])
      rw [show c₀⁻¹ * min A B = c⁻¹ * (Real.exp (-γ) * min A B) by
        simp only [c₀, mul_inv, Real.exp_neg]; ring]
      exact (mul_le_mul_of_nonneg_left hmin (by positivity)).trans hlo
  · push Not at ht1; obtain ⟨hlo, hhi⟩ := hsand.2.2.2.2.2.2 t ht1.le x y
    by_cases hxy : x = y
    · subst hxy; simp only [sub_self, norm_zero, ↓reduceIte,
        stableLikeLargeTimeProfile_zero_of_nonpos ht zero_lt_one le_rfl] at hlo hhi ⊢
      exact hsand_c₀ (Real.rpow_nonneg ht.le _) hlo hhi
    · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      simp only [hxy, ↓reduceIte]; rw [stableLikeLargeTimeProfile_zero_of_pos ht zero_lt_one hr]
        at hlo hhi
      exact hsand_c₀ (le_min (Real.rpow_nonneg ht.le _) (by positivity)) hlo hhi

private lemma SatisfiesAronsonProfileSandwich.bounds_globalProfile {d : ℕ} {β : ℝ≥0∞}
    {α γ T C₁ c : ℝ} {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsand : SatisfiesAronsonProfileSandwich β α γ T C₁ c p) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ p t x y ∧ c⁻¹ * stableLikeGlobalProfile β d α C₁ γ T t ‖x - y‖ ≤ p t x y ∧
      p t x y ≤ c * stableLikeGlobalProfile β d α C₁⁻¹ γ⁻¹ T t ‖x - y‖ := by
  have hc_inv : 0 ≤ c⁻¹ := inv_nonneg.mpr (zero_le_one.trans hsand.2.2.2.1)
  by_cases htT : t ≤ T
  · obtain ⟨hlo, hhi⟩ := hsand.2.2.2.2.2.1 t ⟨ht, htT⟩ x y
    rw [stableLikeGlobalProfile_of_le β d α C₁ γ htT,
      stableLikeGlobalProfile_of_le β d α C₁⁻¹ γ⁻¹ htT]
    exact ⟨(mul_nonneg hc_inv (stableLikeSmallTimeProfile_nonneg β d α C₁ γ T t ‖x - y‖)).trans
      hlo, hlo, hhi⟩
  · have hTt : T < t := not_le.mp htT
    obtain ⟨hlo, hhi⟩ := hsand.2.2.2.2.2.2 t hTt.le x y
    rw [stableLikeGlobalProfile_of_gt β d α C₁ γ hTt,
      stableLikeGlobalProfile_of_gt β d α C₁⁻¹ γ⁻¹ hTt]
    exact ⟨(mul_nonneg hc_inv (stableLikeLargeTimeProfile_nonneg β d α C₁ T t ‖x - y‖)).trans
      hlo, hlo, hhi⟩

/-- Off-diagonal time integrability of $t \mapsto p(t, x, y)$ on $(0, \infty)$ in the transient
dimension regime $(d : \mathbb{R}) > \alpha\,\mathbf{1}_{\beta = 0} + 2\,\mathbf{1}_{\beta \ne 0}$
under `ProbabilityTheory.SatisfiesWholeSpaceAronson`. -/
theorem SatisfiesWholeSpaceAronson.integrableOn_Ioi_of_ne {d : ℕ} {β : ℝ≥0∞} {α γ : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hAr : SatisfiesWholeSpaceAronson β α γ p) (hα₀ : 0 < α)
    (hd : (if β = 0 then α else 2) < (d : ℝ))
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    IntegrableOn (fun t ↦ p t x y) (Ioi 0) volume := by
  obtain ⟨C₁, _, c, _, hsand⟩ := hAr.2 1 zero_lt_one
  have hint_glob := integrableOn_Ioi_stableLikeGlobalProfile β hα₀
    (inv_pos.mpr (zero_lt_one.trans_le hsand.2.2.1)) (inv_pos.mpr (zero_lt_one.trans_le hsand.1))
    hd (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  refine (hint_glob.const_mul c).mono' (hsand.2.2.2.2.1 x y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  obtain ⟨hnn, _, hhi⟩ := hsand.bounds_globalProfile ht x y; rwa [Real.norm_of_nonneg hnn]

/-- Sharp two-sided whole-space Green-function estimate
$G_p(x, y) \asymp \|x - y\|^{\alpha - d} + \mathbf{1}_{\beta \ne 0}\,\|x - y\|^{2 - d}$ for all
$x \ne y$ in the transient dimension regime under `ProbabilityTheory.SatisfiesWholeSpaceAronson`. -/
theorem SatisfiesWholeSpaceAronson.exists_greenFunction_bounds {d : ℕ} {β : ℝ≥0∞} {α γ : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hAr : SatisfiesWholeSpaceAronson β α γ p) (hα₀ : 0 < α) (hα₂ : α < 2)
    (hd : (if β = 0 then α else 2) < (d : ℝ)) :
    ∃ c_G ≥ 1, ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
      c_G⁻¹ * (‖x - y‖ ^ (α - (d : ℝ)) +
        if β = 0 then 0 else ‖x - y‖ ^ (2 - (d : ℝ))) ≤ greenFunction p x y ∧
      greenFunction p x y ≤
        c_G * (‖x - y‖ ^ (α - (d : ℝ)) +
          if β = 0 then 0 else ‖x - y‖ ^ (2 - (d : ℝ))) := by
  obtain ⟨C₁, _, c, _, hsand⟩ := hAr.2 1 zero_lt_one
  have hC₁ : 0 < C₁ := zero_lt_one.trans_le hsand.2.2.1; have hC₁_inv := inv_pos.mpr hC₁
  have hγ : 0 < γ := zero_lt_one.trans_le hsand.1; have hγ_inv := inv_pos.mpr hγ
  have hc_pos : 0 < c := zero_lt_one.trans_le hsand.2.2.2.1
  obtain ⟨c₁, _, hc₁, _, hlo_glob⟩ := exists_green_profile_bounds β hα₀ hα₂ hC₁ hγ hd
  obtain ⟨_, c₂, _, hc₂, hhi_glob⟩ := exists_green_profile_bounds β hα₀ hα₂ hC₁_inv hγ_inv hd
  let c_G : ℝ := max 1 (max ((c⁻¹ * c₁)⁻¹) (c * c₂)); have hc_G : 1 ≤ c_G := le_max_left _ _
  refine ⟨c_G, hc_G, fun x y hxy ↦ ?_⟩
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hint_p := hAr.integrableOn_Ioi_of_ne hα₀ hd hxy
  have hcmp_lo : c⁻¹ * ∫ t in Ioi 0, stableLikeGlobalProfile β d α C₁ γ 1 t ‖x - y‖ ≤
      greenFunction p x y := by
    rw [← integral_const_mul, greenFunction_apply]
    refine integral_mono_ae
      ((integrableOn_Ioi_stableLikeGlobalProfile β hα₀ hC₁ hγ hd hr).const_mul c⁻¹) hint_p ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hsand.bounds_globalProfile ht x y).2.1
  have hcmp_hi : greenFunction p x y ≤
      c * ∫ t in Ioi 0, stableLikeGlobalProfile β d α C₁⁻¹ γ⁻¹ 1 t ‖x - y‖ := by
    rw [← integral_const_mul, greenFunction_apply]
    refine integral_mono_ae hint_p
      ((integrableOn_Ioi_stableLikeGlobalProfile β hα₀ hC₁_inv hγ_inv hd hr).const_mul c) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hsand.bounds_globalProfile ht x y).2.2
  set g := ‖x - y‖ ^ (α - (d : ℝ)) + if β = 0 then 0 else ‖x - y‖ ^ (2 - (d : ℝ))
  have hg_nn : 0 ≤ g := by dsimp [g]; split_ifs <;> positivity
  have hinv_le : c_G⁻¹ ≤ c⁻¹ * c₁ :=
    (inv_le_comm₀ (zero_lt_one.trans_le hc_G) (mul_pos (inv_pos.mpr hc_pos) hc₁)).mpr
      ((le_max_left _ _).trans (le_max_right _ _))
  exact ⟨((mul_le_mul_of_nonneg_right hinv_le hg_nn).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (hlo_glob ‖x - y‖ hr).1 (by positivity)).trans hcmp_lo),
    (hcmp_hi.trans (mul_le_mul_of_nonneg_left (hhi_glob ‖x - y‖ hr).2 hc_pos.le)).trans
      ((le_of_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hg_nn))⟩

section BallExitAndNearDiagonal

variable {d : ℕ} {α : ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pure-stable ($\beta = 0$) asymptotic-scale ball survival lower bound valid for all $t > 0$
with a threshold-independent constant $c(a) > 0$. -/
theorem SatisfiesBallExitScaleBound.exists_asymptoticScale_survival_lower_zero
    (hexit : SatisfiesBallExitScaleBound 0 α pD) (hα₀ : 0 < α) {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∀ t > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      c ≤ survivalProb
        (pD (Metric.ball y (a * stableLikeAsymptoticScaleInv 0 α t)))
        (Metric.ball y (a * stableLikeAsymptoticScaleInv 0 α t)) t y volume := by
  let κ₀ : ℝ := a ^ (-α)
  obtain ⟨c, hc, hsurv⟩ := hexit κ₀ (Real.rpow_pos_of_pos ha _)
  refine ⟨c, hc, fun t ht y ↦ ?_⟩
  have hscale_eq : κ₀ * stableLikeScale 0 α (a * stableLikeAsymptoticScaleInv 0 α t) = t := by
    rw [stableLikeScale_mul_asymptoticScaleInv_zero hα₀ ha ht]; dsimp [κ₀]
    rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
  exact hsurv _ (mul_pos ha (stableLikeAsymptoticScaleInv_pos 0 α ht)) t ⟨ht, hscale_eq.ge⟩ y

/-- Asymptotic-scale ball survival lower bound for all $\beta \in [0, \infty]$, $a > 0$, $T > 0$,
and $t \ge T$. -/
theorem SatisfiesBallExitScaleBound.exists_asymptoticScale_survival_lower {β : ℝ≥0∞}
    (hexit : SatisfiesBallExitScaleBound β α pD) (hα₀ : 0 < α) {a T : ℝ}
    (ha : 0 < a) (hT : 0 < T) :
    ∃ c > 0, ∀ t ≥ T, ∀ y : EuclideanSpace ℝ (Fin d),
      c ≤ survivalProb
        (pD (Metric.ball y (a * stableLikeAsymptoticScaleInv β α t)))
        (Metric.ball y (a * stableLikeAsymptoticScaleInv β α t)) t y volume := by
  obtain ⟨κ₀, hκ₀, hscale⟩ := exists_le_mul_stableLikeScale_asymptoticScaleInv β hα₀ ha hT
  obtain ⟨c, hc, hsurv⟩ := hexit κ₀ hκ₀
  refine ⟨c, hc, fun t ht y ↦ ?_⟩
  have ht0 : 0 < t := hT.trans_le ht
  exact hsurv _ (mul_pos ha (stableLikeAsymptoticScaleInv_pos β α ht0)) t ⟨ht0, hscale t ht⟩ y

private lemma exists_scale_singleJump_ball_transition {β : ℝ≥0∞} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) (hexit : SatisfiesBallExitScaleBound β α pD)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ c > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {R t : ℝ}, 0 < R → t ∈ Ioc 0 (κ₀ * stableLikeScale β α (R / 16)) →
        ∀ {x y : EuclideanSpace ℝ (Fin d)},
          Metric.ball x R ⊆ D → Metric.ball y R ⊆ D → R / 2 ≤ ‖x - y‖ →
          c * t * R ^ d * stableLikeRadialProfile β d α ψ ‖x - y‖ ≤
            transitionProb (pD D) t x (Metric.ball y (R / 2)) volume := by
  have hα₀ := hsys.admissible.alpha_pos; have hψ := hsys.admissible.hasTemperingProfile
  obtain ⟨L₃, _, _, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hsys.admissible.hasEllipticHolderJumpCoeff
  obtain ⟨c_s, hc_s, hsurv⟩ := hexit κ₀ hκ₀
  let ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω_d := volume_real_unitBall_pos d
  let c₀ : ℝ := c_s * c_s * L₃⁻¹ * ((1 / 16 : ℝ) ^ d * ω_d)
  have hc₀_pos : 0 < c₀ := by have hL₃ := hκ.L₃_pos; positivity
  refine ⟨c₀, hc₀_pos, fun {D} hD {R t} hR ht {x y} hxD hyD hxy_ge ↦ ?_⟩
  have ht0 : 0 < t := ht.1; let r₀ : ℝ := R / 16; have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hxy_pos : 0 < ‖y - x‖ := by rw [norm_sub_rev]; linarith
  let u : EuclideanSpace ℝ (Fin d) := (‖y - x‖)⁻¹ • (y - x)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hxy_pos.ne']
  let y' : EuclideanSpace ℝ (Fin d) := y - (2 * r₀) • u
  let U := Metric.ball x r₀; let V' := Metric.ball y' r₀; let V := Metric.ball y (R / 2)
  have hU_sub : U ⊆ D := (Metric.ball_subset_ball (by dsimp [r₀]; linarith)).trans hxD
  have hV_sub : V ⊆ D := (Metric.ball_subset_ball (by linarith)).trans hyD
  have hy'y : ‖y' - y‖ = 2 * r₀ := by
    simp only [y', sub_sub_cancel_left, norm_neg, norm_smul, hu_norm, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * r₀)]
  have hV'_sub_V : V' ⊆ V := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    dsimp [r₀] at hw hy'y; linarith [norm_sub_le_norm_sub_add_norm_sub w y' y]
  have hdist_bounds : ∀ z ∈ U, ∀ w ∈ V', 4 * r₀ ≤ ‖z - w‖ ∧ ‖z - w‖ ≤ ‖x - y‖ := by
    intro z hz w hw; rw [Metric.mem_ball, dist_eq_norm] at hz hw
    have h1 : ‖y - x‖ • u = y - x := by
      simp only [u, smul_smul, mul_inv_cancel₀ hxy_pos.ne', one_smul]
    have hxy'_eq : x - y' = -((‖y - x‖ - 2 * r₀) • u) := by
      calc x - y' = -(y - x) + (2 * r₀) • u := by simp only [y']; abel
        _ = -(‖y - x‖ • u) + (2 * r₀) • u := by rw [h1]
        _ = -((‖y - x‖ - 2 * r₀) • u) := by module
    have hxy8 : 8 * r₀ ≤ ‖x - y‖ := by dsimp [r₀]; linarith
    have hnorm_xy' : ‖x - y'‖ = ‖x - y‖ - 2 * r₀ := by
      rw [hxy'_eq, norm_neg, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by rw [norm_sub_rev]; linarith), norm_sub_rev]
    have hpert : ‖(z - x) - (w - y')‖ < 2 * r₀ :=
      (norm_sub_le _ _).trans_lt (by linarith [add_lt_add hz hw])
    refine ⟨?_, ?_⟩
    · have hrev := norm_sub_norm_le (x - y') ((w - y') - (z - x))
      rw [show (x - y') - ((w - y') - (z - x)) = z - w by abel,
        norm_sub_rev (w - y') (z - x), hnorm_xy'] at hrev; linarith
    · rw [show z - w = (x - y') + ((z - x) - (w - y')) by abel]
      linarith [norm_add_le (x - y') ((z - x) - (w - y')), hnorm_xy']
  have hdisj : Disjoint U V' := Set.disjoint_left.mpr fun z hzU hzV' ↦ by
    have h4 := (hdist_bounds z hzU z hzV').1; simp only [sub_self, norm_zero] at h4; linarith
  let j_min : ℝ := L₃⁻¹ * stableLikeRadialProfile β d α ψ ‖x - y‖
  let j_max : ℝ := L₃ * (4 * r₀) ^ (-(d : ℝ) - α)
  have hj_min_nn : 0 ≤ j_min :=
    mul_nonneg (inv_nonneg.mpr hκ.L₃_pos.le) (stableLikeRadialProfile_nonneg d α hψ ‖x - y‖)
  have hanti := stableLikeRadialProfile_antitoneOn (β := β) d hα₀.le hψ
  have hJ_bounds : ∀ z ∈ U, ∀ w ∈ V',
      j_min ≤ stableLikeJumpKernel β α ψ κ z w ∧ stableLikeJumpKernel β α ψ κ z w ≤ j_max := by
    intro z hz w hw; obtain ⟨h4, hle⟩ := hdist_bounds z hz w hw
    have hzw_pos : 0 < ‖z - w‖ := by linarith
    have h4_pos : 0 < 4 * r₀ := by positivity
    obtain ⟨hJlo, hJhi⟩ := stableLikeJumpKernel_bounds hψ hκ z w
    exact ⟨(mul_le_mul_of_nonneg_left (hanti hzw_pos (hzw_pos.trans_le hle) hle)
        (inv_nonneg.mpr hκ.L₃_pos.le)).trans hJlo,
      hJhi.trans (mul_le_mul_of_nonneg_left
        ((hanti h4_pos hzw_pos h4).trans (stableLikeRadialProfile_le_rpow d α hψ h4_pos))
        hκ.L₃_pos.le)⟩
  have hU_surv : ∀ s ∈ Ioo 0 t, c_s ≤ survivalProb (pD U) U s x volume := fun s hs ↦
    hsurv r₀ hr₀_pos s ⟨hs.1, hs.2.le.trans ht.2⟩ x
  have hV_trans : ∀ s ∈ Ioo 0 t, ∀ w ∈ V', c_s ≤ transitionProb (pD D) (t - s) w V volume := by
    intro s hs w hw; let W := Metric.ball w (5 * r₀)
    have hW_sub_V : W ⊆ V := fun q hq ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hw hq ⊢; dsimp [r₀] at hw hq hy'y
      linarith [norm_sub_le_norm_sub_add_norm_sub q w y, norm_sub_le_norm_sub_add_norm_sub w y' y]
    have hts_pos : 0 < t - s := sub_pos.mpr hs.2
    have hW_surv : c_s ≤ survivalProb (pD W) W (t - s) w volume :=
      hsurv (5 * r₀) (by positivity) (t - s) ⟨hts_pos, (by linarith [hs.1] : t - s ≤ t).trans
        (ht.2.trans (mul_le_mul_of_nonneg_left
          (stableLikeScale_mono β hα₀ (by dsimp [r₀]; linarith)) hκ₀.le))⟩ w
    rw [survivalProb_eq_transitionProb] at hW_surv
    exact hW_surv.trans ((hsys.killedFamily.isKilledSubMarkovFamily.transitionProb_mono_domain
      (Set.mem_ofPred.mpr Metric.isOpen_ball) (Set.mem_ofPred.mpr hD)
      (hW_sub_V.trans hV_sub) hts_pos w W).trans
      ((hsys.killedFamily.isSymmetricSubMarkovDensity hD).transitionProb_mono_set
        hts_pos w hW_sub_V))
  have hmain := hsys.ikedaWatanabe_lower_of_const_bounds hD Metric.isOpen_ball hU_sub
    measurableSet_ball measurableSet_ball hV'_sub_V hV_sub hdisj
    Metric.isBounded_ball.measure_lt_top.ne ht0 (Metric.mem_ball_self hr₀_pos)
    hc_s.le hj_min_nn hc_s.le hJ_bounds hU_surv hV_trans
  have hvol : volume.real V' = (1 / 16 : ℝ) ^ d * R ^ d * ω_d := by
    rw [volume_real_ball_eq d y' hr₀_pos]; dsimp [r₀, ω_d]; ring
  calc c₀ * t * R ^ d * stableLikeRadialProfile β d α ψ ‖x - y‖
      = t * c_s * j_min * c_s * volume.real V' := by rw [hvol]; dsimp [c₀, j_min]; ring
    _ ≤ transitionProb (pD D) t x V volume := hmain

private lemma singleJump_ball_transition_of_scale {β : ℝ≥0∞} {ψ : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {a φ_inv t κ₀ c₁ : ℝ}
    (ha : 0 < a) (hφ_pos : 0 < φ_inv) (ht0 : 0 < t)
    (ht_le : t ≤ κ₀ * stableLikeScale β α (a / 16 * φ_inv))
    (hgen : ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {R t : ℝ}, 0 < R → t ∈ Ioc 0 (κ₀ * stableLikeScale β α (R / 16)) →
        ∀ {x y : EuclideanSpace ℝ (Fin d)},
          Metric.ball x R ⊆ D → Metric.ball y R ⊆ D → R / 2 ≤ ‖x - y‖ →
          c₁ * t * R ^ d * stableLikeRadialProfile β d α ψ ‖x - y‖ ≤
            transitionProb (pD D) t x (Metric.ball y (R / 2)) volume)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hbd : a * φ_inv ≤ min (boundaryDist D x) (boundaryDist D y))
    (hxy : (a / 2) * φ_inv ≤ ‖x - y‖) :
    c₁ * a ^ d * t * φ_inv ^ d * stableLikeRadialProfile β d α ψ ‖x - y‖ ≤
      transitionProb (pD D) t x (Metric.ball y ((a / 2) * φ_inv)) volume := by
  let R : ℝ := a * φ_inv
  have hR16 : R / 16 = a / 16 * φ_inv := by dsimp [R]; ring
  have hR2 : R / 2 = (a / 2) * φ_inv := by dsimp [R]; ring
  have hstep := hgen hD (mul_pos ha hφ_pos) ⟨ht0, hR16 ▸ ht_le⟩
    (ball_subset_of_le_boundaryDist (hbd.trans (min_le_left _ _)))
    (ball_subset_of_le_boundaryDist (hbd.trans (min_le_right _ _))) (hR2 ▸ hxy)
  rw [hR2] at hstep
  exact (le_of_eq (by rw [mul_pow]; ring)).trans hstep

/-- Pure-stable ($\beta = 0$) single-jump interior ball transition lower bound on any open set
$D \subseteq \mathbb{R}^d$ for all $t > 0$ with a threshold-independent constant $c(a) > 0$. -/
theorem SatisfiesBallExitScaleBound.exists_singleJump_interior_ball_transition_lower_zero
    {ψ : ℝ → ℝ} {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hexit : SatisfiesBallExitScaleBound 0 α pD)
    (hsys : IsJumpHuntHeatKernel 0 α ψ κ p pD) {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {t : ℝ}, 0 < t → ∀ {x y : EuclideanSpace ℝ (Fin d)},
        a * stableLikeAsymptoticScaleInv 0 α t ≤ min (boundaryDist D x) (boundaryDist D y) →
        (a / 2) * stableLikeAsymptoticScaleInv 0 α t ≤ ‖x - y‖ →
        c * t * stableLikeAsymptoticScaleInv 0 α t ^ d *
          stableLikeRadialProfile 0 d α ψ ‖x - y‖ ≤
          transitionProb (pD D) t x
            (Metric.ball y ((a / 2) * stableLikeAsymptoticScaleInv 0 α t)) volume := by
  have hα₀ := hsys.admissible.alpha_pos; have ha16 : 0 < a / 16 := by positivity
  let κ₀ : ℝ := (a / 16) ^ (-α)
  obtain ⟨c₁, hc₁, hgen⟩ :=
    exists_scale_singleJump_ball_transition hsys hexit (Real.rpow_pos_of_pos ha16 (-α))
  refine ⟨c₁ * a ^ d, mul_pos hc₁ (pow_pos ha d), fun {D} hD {t} ht {x y} hbd hxy ↦ ?_⟩
  have ht_le : t ≤ κ₀ * stableLikeScale 0 α (a / 16 * stableLikeAsymptoticScaleInv 0 α t) := by
    rw [stableLikeScale_mul_asymptoticScaleInv_zero hα₀ ha16 ht]; dsimp [κ₀]
    rw [← mul_assoc, ← Real.rpow_add ha16, neg_add_cancel, Real.rpow_zero, one_mul]
  exact singleJump_ball_transition_of_scale hD ha
    (stableLikeAsymptoticScaleInv_pos 0 α ht) ht ht_le hgen hbd hxy

/-- Single-jump interior ball transition lower bound via the Ikeda–Watanabe Lévy-system inequality
on any open set $D \subseteq \mathbb{R}^d$ for all $\beta \in [0, \infty]$, $a > 0$, $T > 0$, and
$t \ge T$. -/
theorem SatisfiesBallExitScaleBound.exists_singleJump_interior_ball_transition_lower {β : ℝ≥0∞}
    {ψ : ℝ → ℝ} {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hexit : SatisfiesBallExitScaleBound β α pD)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    ∃ c > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {t : ℝ}, T ≤ t → ∀ {x y : EuclideanSpace ℝ (Fin d)},
        a * stableLikeAsymptoticScaleInv β α t ≤ min (boundaryDist D x) (boundaryDist D y) →
        (a / 2) * stableLikeAsymptoticScaleInv β α t ≤ ‖x - y‖ →
        c * t * stableLikeAsymptoticScaleInv β α t ^ d *
          stableLikeRadialProfile β d α ψ ‖x - y‖ ≤
          transitionProb (pD D) t x
            (Metric.ball y ((a / 2) * stableLikeAsymptoticScaleInv β α t)) volume := by
  obtain ⟨κ₀, hκ₀, hscale⟩ := exists_le_mul_stableLikeScale_asymptoticScaleInv β
    hsys.admissible.alpha_pos (by positivity : 0 < a / 16) hT
  obtain ⟨c₁, hc₁, hgen⟩ := exists_scale_singleJump_ball_transition hsys hexit hκ₀
  refine ⟨c₁ * a ^ d, mul_pos hc₁ (pow_pos ha d), fun {D} hD {t} ht {x y} hbd hxy ↦ ?_⟩
  have ht0 : 0 < t := hT.trans_le ht
  exact singleJump_ball_transition_of_scale hD ha
    (stableLikeAsymptoticScaleInv_pos β α ht0) ht0 (hscale t ht) hgen hbd hxy

private lemma exists_interval_ball_nearDiagonal_lower {β : ℝ≥0∞}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfam : IsConservativeKilledHeatKernelFamily p pD)
    (hexit : SatisfiesBallExitScaleBound β α pD)
    (hHarn : SatisfiesBallParabolicHarnack β α pD)
    {θ₃ θ₄ : ℝ} (hθ₃ : 0 < θ₃) (hθ₃₄ : θ₃ ≤ θ₄) :
    ∃ c > 0, ∀ (x : EuclideanSpace ℝ (Fin d)) {R t : ℝ}, 0 < R →
      t ∈ Icc (θ₃ * stableLikeScale β α R) (θ₄ * stableLikeScale β α R) →
      ∀ y ∈ Metric.ball x ((3 / 4 : ℝ) * R), c / R ^ d ≤ pD (Metric.ball x R) t x y := by
  obtain ⟨c_s, hc_s, hsurv⟩ := hexit (θ₃ / 4) (by positivity)
  obtain ⟨C_H, hC_H, hPH⟩ := hHarn (δ := 3 / 4) (θ₁ := θ₃ / 2) (θ₂ := θ₃ / 2)
    (θ₃ := θ₃) (θ₄ := θ₄) (by norm_num) (by norm_num) (by positivity) le_rfl (by linarith) hθ₃₄
  let ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω_d := volume_real_unitBall_pos d
  have hC_pos : 0 < C_H := zero_lt_one.trans_le hC_H
  refine ⟨C_H⁻¹ * (c_s ^ 2 / ω_d), by positivity, fun x {R t} hR ht y hy ↦ ?_⟩
  let B := Metric.ball x R; let τ := stableLikeScale β α R
  have hτ_pos : 0 < τ := stableLikeScale_pos β α hR
  have hsurv_x : c_s ≤ survivalProb (pD B) B ((θ₃ / 4) * τ) x volume :=
    hsurv R hR ((θ₃ / 4) * τ) ⟨by positivity, le_rfl⟩ x
  have hcs := (hfam.isSymmetricSubMarkovDensity (D := B)
    Metric.isOpen_ball).sq_survivalProb_le_measureReal_mul_diag (by positivity : 0 < (θ₃ / 4) * τ)
    Metric.isBounded_ball.measure_lt_top.ne x
  rw [show 2 * ((θ₃ / 4) * τ) = (θ₃ / 2) * τ by ring, volume_real_ball_eq d x hR] at hcs
  have hdiag_lo : (c_s ^ 2 / ω_d) / R ^ d ≤ pD B ((θ₃ / 2) * τ) x x := by
    rw [div_div, mul_comm ω_d, div_le_iff₀ (mul_pos (pow_pos hR d) hω_pos), mul_comm]
    exact (pow_le_pow_left₀ hc_s.le hsurv_x 2).trans hcs
  have hPH_inst : pD B ((θ₃ / 2) * τ) x x ≤ C_H * pD B t x y := by
    simpa only [zero_add] using hPH x hR Metric.isOpen_ball Subset.rfl (s₀ := 0) le_rfl x
      (Metric.mem_ball_self hR) ((θ₃ / 2) * τ, x)
      ⟨⟨le_rfl, le_rfl⟩, Metric.mem_ball_self (by positivity)⟩ (t, y) ⟨ht, hy⟩
  exact ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hdiag_lo
    (inv_nonneg.mpr hC_pos.le))).trans ((inv_mul_le_iff₀ hC_pos).mpr hPH_inst)

/-- Pure-stable ($\beta = 0$) interior near-diagonal killed heat-kernel lower bound on any open set
$D \subseteq \mathbb{R}^d$ for all $t > 0$ with a threshold-independent constant $c(a) > 0$. -/
theorem SatisfiesBallExitScaleBound.exists_interior_nearDiagonal_lower_zero
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hexit : SatisfiesBallExitScaleBound 0 α pD)
    (hfam : IsConservativeKilledHeatKernelFamily p pD)
    (hHarn : SatisfiesBallParabolicHarnack 0 α pD) (hα₀ : 0 < α) {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {t : ℝ}, 0 < t → ∀ {x y : EuclideanSpace ℝ (Fin d)},
        a * stableLikeAsymptoticScaleInv 0 α t ≤ min (boundaryDist D x) (boundaryDist D y) →
        2 * ‖x - y‖ ≤ a * stableLikeAsymptoticScaleInv 0 α t →
        c / stableLikeAsymptoticScaleInv 0 α t ^ d ≤ pD D t x y := by
  let θ : ℝ := a ^ (-α)
  obtain ⟨c₁, hc₁, hball⟩ := exists_interval_ball_nearDiagonal_lower hfam hexit hHarn
    (Real.rpow_pos_of_pos ha (-α)) le_rfl
  refine ⟨c₁ / a ^ d, div_pos hc₁ (pow_pos ha d), fun {D} hD {t} ht {x y} hbd hxy ↦ ?_⟩
  let φ_inv := stableLikeAsymptoticScaleInv 0 α t; let R := a * φ_inv
  have hR_pos : 0 < R := mul_pos ha (stableLikeAsymptoticScaleInv_pos 0 α ht)
  have hxD : Metric.ball x R ⊆ D := ball_subset_of_le_boundaryDist (hbd.trans (min_le_left _ _))
  have hy_mem : y ∈ Metric.ball x ((3 / 4 : ℝ) * R) := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; dsimp [R]; linarith
  have htime : θ * stableLikeScale 0 α R = t := by
    dsimp [θ, R, φ_inv]; rw [stableLikeScale_mul_asymptoticScaleInv_zero hα₀ ha ht,
      ← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
  exact ((le_of_eq (by dsimp [R]; rw [div_div, mul_pow])).trans
    (hball x hR_pos ⟨htime.le, htime.ge⟩ y hy_mem)).trans
    (hfam.le_of_subset Metric.isOpen_ball hD hxD ht x y)

/-- Interior near-diagonal killed heat-kernel lower bound on any open set $D \subseteq \mathbb{R}^d$
via Cauchy–Schwarz survival-to-diagonal domination and the ball parabolic Harnack inequality for
every $\beta \in [0, \infty]$, $0 < \alpha \le 2$, $a > 0$, $T > 0$, and $t \ge T$. -/
theorem SatisfiesBallExitScaleBound.exists_interior_nearDiagonal_lower {β : ℝ≥0∞}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hexit : SatisfiesBallExitScaleBound β α pD)
    (hfam : IsConservativeKilledHeatKernelFamily p pD)
    (hHarn : SatisfiesBallParabolicHarnack β α pD)
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    ∃ c > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {t : ℝ}, T ≤ t → ∀ {x y : EuclideanSpace ℝ (Fin d)},
        a * stableLikeAsymptoticScaleInv β α t ≤ min (boundaryDist D x) (boundaryDist D y) →
        2 * ‖x - y‖ ≤ a * stableLikeAsymptoticScaleInv β α t →
        c / stableLikeAsymptoticScaleInv β α t ^ d ≤ pD D t x y := by
  by_cases hβ0 : β = 0
  · subst hβ0
    obtain ⟨c, hc, h0⟩ := hexit.exists_interior_nearDiagonal_lower_zero hfam hHarn hα₀ ha
    exact ⟨c, hc, fun {D} hD {t} ht {x y} hbd hxy ↦ h0 hD (hT.trans_le ht) hbd hxy⟩
  · let θ_lo : ℝ := a ^ (-α) * T ^ (1 - α / 2); let θ_hi : ℝ := a ^ (-2 : ℝ)
    let θ₃ : ℝ := min θ_lo θ_hi; let θ₄ : ℝ := max θ_lo θ_hi
    have hθ₃ : 0 < θ₃ := lt_min (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hT _))
      (Real.rpow_pos_of_pos ha _)
    obtain ⟨c₁, hc₁, hball⟩ :=
      exists_interval_ball_nearDiagonal_lower hfam hexit hHarn hθ₃ min_le_max
    refine ⟨c₁ / a ^ d, div_pos hc₁ (pow_pos ha d), fun {D} hD {t} ht {x y} hbd hxy ↦ ?_⟩
    have ht0 : 0 < t := hT.trans_le ht
    let φ_inv : ℝ := stableLikeAsymptoticScaleInv β α t; let R : ℝ := a * φ_inv
    have hφ_eq : φ_inv = t ^ (2⁻¹ : ℝ) := stableLikeAsymptoticScaleInv_ne_zero_of_pos hβ0 α ht0
    have hR_pos : 0 < R := mul_pos ha (stableLikeAsymptoticScaleInv_pos β α ht0)
    have hxD : Metric.ball x R ⊆ D := ball_subset_of_le_boundaryDist (hbd.trans (min_le_left _ _))
    have hy_mem : y ∈ Metric.ball x ((3 / 4 : ℝ) * R) := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; dsimp [R]; linarith
    have hR_sq : R ^ (2 : ℝ) = a ^ (2 : ℝ) * t := by
      rw [show R = a * t ^ (2⁻¹ : ℝ) from by dsimp [R]; rw [hφ_eq],
        Real.mul_rpow ha.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]; norm_num
    have ht_mem : t ∈ Icc (θ₃ * stableLikeScale β α R) (θ₄ * stableLikeScale β α R) := by
      by_cases hR1 : 1 < R
      · have hhi_eq : θ_hi * stableLikeScale β α R = t := by
          rw [stableLikeScale_of_one_lt β α hR1,
            stableLikeAsymptoticScale_of_ne_zero_of_pos hβ0 α hR_pos, hR_sq]; dsimp [θ_hi]
          rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
        exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _)
            (stableLikeScale_nonneg β α R)).trans_eq hhi_eq, hhi_eq.symm.trans_le
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (stableLikeScale_nonneg β α R))⟩
      · push Not at hR1
        have hτ : stableLikeScale β α R = a ^ α * t ^ (α / 2) := by
          rw [stableLikeScale_of_mem_Ioc β α ⟨hR_pos, hR1⟩,
            show R = a * t ^ (2⁻¹ : ℝ) from by dsimp [R]; rw [hφ_eq],
            Real.mul_rpow ha.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le,
            show (2⁻¹ : ℝ) * α = α / 2 by ring]
        have h1α : 0 ≤ 1 - α / 2 := by linarith
        have ht_le_hi : t ≤ a ^ (-2 : ℝ) := by
          have h1 : a ^ (2 : ℝ) * t ≤ 1 := hR_sq ▸ Real.rpow_le_one hR_pos.le hR1 (by norm_num)
          exact (le_of_eq (by rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero,
            one_mul])).trans (mul_le_of_le_one_right (Real.rpow_nonneg ha.le _) h1)
        have hsplit : t ^ (1 - α / 2) * t ^ (α / 2) = t := by
          rw [← Real.rpow_add ht0, show 1 - α / 2 + α / 2 = 1 by ring, Real.rpow_one]
        have hlo_le : θ_lo * stableLikeScale β α R ≤ t := by
          rw [hτ]; dsimp [θ_lo]
          calc a ^ (-α) * T ^ (1 - α / 2) * (a ^ α * t ^ (α / 2))
              = (a ^ (-α) * a ^ α) * (T ^ (1 - α / 2) * t ^ (α / 2)) := by ring
            _ = T ^ (1 - α / 2) * t ^ (α / 2) := by
                rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
            _ ≤ t ^ (1 - α / 2) * t ^ (α / 2) := mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hT.le ht h1α) (Real.rpow_nonneg ht0.le _)
            _ = t := hsplit
        have hle_hi : t ≤ θ_hi * stableLikeScale β α R := by
          rw [hτ]; dsimp [θ_hi]
          calc t = t ^ (1 - α / 2) * t ^ (α / 2) := hsplit.symm
            _ ≤ (a ^ (-2 : ℝ)) ^ (1 - α / 2) * t ^ (α / 2) := mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow ht0.le ht_le_hi h1α) (Real.rpow_nonneg ht0.le _)
            _ = a ^ (-2 : ℝ) * (a ^ α * t ^ (α / 2)) := by
                rw [← Real.rpow_mul ha.le, ← mul_assoc, ← Real.rpow_add ha]; congr 2; ring
        exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _)
            (stableLikeScale_nonneg β α R)).trans hlo_le, hle_hi.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (stableLikeScale_nonneg β α R))⟩
    exact ((le_of_eq (by dsimp [R]; rw [div_div, mul_pow])).trans
      (hball x hR_pos ht_mem y hy_mem)).trans (hfam.le_of_subset Metric.isOpen_ball hD hxD ht0 x y)

end BallExitAndNearDiagonal

end StandardAxiomsStructuralCorollaries

/-! ### 3. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section BaseCaseWitnessesAndSharpness

private lemma satisfiesAronsonProfileSandwich_zero_of_bounds {d : ℕ} {α T c_lo c_hi c : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : 0 < T) (hc1 : 1 ≤ c) (hinv_lo : c⁻¹ ≤ c_lo)
    (hhi_c : c_hi ≤ c) (he_hi : Real.exp 1 * c_hi ≤ c)
    (hmeas : ∀ x y : EuclideanSpace ℝ (Fin d), Measurable fun t : ℝ ↦ p t x y)
    (hdiag : ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin d),
      c_lo * t ^ (-(d : ℝ) / α) ≤ p t x x ∧ p t x x ≤ c_hi * t ^ (-(d : ℝ) / α))
    (hoff : ∀ {t : ℝ}, 0 < t → ∀ {x y : EuclideanSpace ℝ (Fin d)}, x ≠ y →
      c_lo * min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)) ≤ p t x y ∧
      p t x y ≤ c_hi * min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) :
    SatisfiesAronsonProfileSandwich 0 α 1 T 1 c p := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  have hdiag_sand : ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin d),
      c⁻¹ * t ^ (-(d : ℝ) / α) ≤ p t x x ∧ p t x x ≤ c * t ^ (-(d : ℝ) / α) := fun ht0 x ↦
    let hA := Real.rpow_nonneg ht0.le (-(d : ℝ) / α)
    ⟨(mul_le_mul_of_nonneg_right hinv_lo hA).trans (hdiag ht0 x).1,
      (hdiag ht0 x).2.trans (mul_le_mul_of_nonneg_right hhi_c hA)⟩
  refine ⟨le_rfl, hT, le_rfl, hc1, hmeas, ?_, ?_⟩
  · intro t ht x y; have ht0 : 0 < t := ht.1
    by_cases hxy : x = y
    · subst hxy
      simpa only [sub_self, norm_zero, stableLikeSmallTimeProfile_zero_right ht0 hT] using
        hdiag_sand ht0 x
    · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      obtain ⟨hlo, hhi⟩ := hoff ht0 hxy
      rw [inv_one, stableLikeSmallTimeProfile_of_le_one zero_le_one ht0 hT hr,
        ENNReal.toReal_zero, Real.rpow_zero, mul_one]
      set A := t ^ (-(d : ℝ) / α); set B := t * ‖x - y‖ ^ (-(d : ℝ) - α)
      have hA : 0 ≤ A := Real.rpow_nonneg ht0.le _; have hB : 0 ≤ B := by positivity
      have hem1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      refine ⟨((mul_le_mul_of_nonneg_left (min_le_min le_rfl (mul_le_of_le_one_right hB hem1))
          (inv_nonneg.mpr hc_pos.le)).trans
        (mul_le_mul_of_nonneg_right hinv_lo (le_min hA hB))).trans hlo, ?_⟩
      have hmin_ge : Real.exp (-1 : ℝ) * min A B ≤ min A (B * Real.exp (-1 : ℝ)) := by
        rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
        exact min_le_min (mul_le_of_le_one_left hA hem1) (by rw [mul_comm])
      calc p t x y ≤ c_hi * min A B := hhi
        _ = (Real.exp 1 * c_hi) * (Real.exp (-1 : ℝ) * min A B) := by
            rw [show Real.exp 1 * c_hi * (Real.exp (-1 : ℝ) * min A B) =
                (Real.exp 1 * Real.exp (-1 : ℝ)) * (c_hi * min A B) by ring, ← Real.exp_add]; simp
        _ ≤ c * min A (B * Real.exp (-1 : ℝ)) :=
            mul_le_mul he_hi hmin_ge (mul_nonneg (Real.exp_pos _).le (le_min hA hB)) hc_pos.le
  · intro t ht x y; have ht0 : 0 < t := hT.trans_le ht
    by_cases hxy : x = y
    · subst hxy
      simpa only [sub_self, norm_zero, stableLikeLargeTimeProfile_zero_of_nonpos ht0 hT le_rfl]
        using hdiag_sand ht0 x
    · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      obtain ⟨hlo, hhi⟩ := hoff ht0 hxy
      rw [inv_one, stableLikeLargeTimeProfile_zero_of_pos ht0 hT hr]
      have hM : 0 ≤ min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)) :=
        le_min (Real.rpow_nonneg ht0.le _) (by positivity)
      exact ⟨(mul_le_mul_of_nonneg_right hinv_lo hM).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right hhi_c hM)⟩

/-- Explicit pure-stable ($\beta = 0$) Euclidean model kernel
$p_{\mathrm{model}}(t, x, y) = \Psi^2_{1, T}(t, \|x - y\|)$ for $\beta = 0$. -/
noncomputable def modelPureStableKernel (d : ℕ) (α T t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  stableLikeLargeTimeProfile 0 d α 1 T t ‖x - y‖

/-- Evaluation formula for `ProbabilityTheory.modelPureStableKernel`. -/
@[simp, grind =]
lemma modelPureStableKernel_apply (d : ℕ) (α T t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    modelPureStableKernel d α T t x y = stableLikeLargeTimeProfile 0 d α 1 T t ‖x - y‖ := rfl

/-- Threshold-independence of `ProbabilityTheory.modelPureStableKernel` for $T_1, T_2 > 0$. -/
theorem modelPureStableKernel_eq_of_pos (d : ℕ) (α : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁)
    (hT₂ : 0 < T₂) : modelPureStableKernel d α T₁ = modelPureStableKernel d α T₂ := by
  ext t x y
  by_cases ht : t ≤ 0
  · simp [stableLikeLargeTimeProfile_of_time_nonpos 0 d α 1 T₁ ht,
      stableLikeLargeTimeProfile_of_time_nonpos 0 d α 1 T₂ ht]
  · push Not at ht
    by_cases hxy : x = y
    · subst hxy; simp [stableLikeLargeTimeProfile_zero_of_nonpos ht hT₁ le_rfl,
        stableLikeLargeTimeProfile_zero_of_nonpos ht hT₂ le_rfl]
    · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      simp [stableLikeLargeTimeProfile_zero_of_pos ht hT₁ hr,
        stableLikeLargeTimeProfile_zero_of_pos ht hT₂ hr]

/-- `ProbabilityTheory.modelPureStableKernel` satisfies
`ProbabilityTheory.SatisfiesAronsonProfileSandwich` at $\beta = 0$, $\gamma = 1$, $C_1 = 1$, and
$c = e$ for every $T > 0$. -/
theorem satisfiesAronsonProfileSandwich_modelPureStableKernel (d : ℕ) {α T : ℝ} (hT : 0 < T) :
    SatisfiesAronsonProfileSandwich 0 α 1 T 1 (Real.exp 1) (modelPureStableKernel d α T) := by
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine satisfiesAronsonProfileSandwich_zero_of_bounds hT he1 (inv_le_one_of_one_le₀ he1) he1
    (by rw [mul_one]) (fun x y ↦ measurable_stableLikeLargeTimeProfile_left 0 d α 1 T ‖x - y‖)
    (fun ht _ ↦ by simp [stableLikeLargeTimeProfile_zero_of_nonpos ht hT le_rfl])
    (fun {_} ht {_ _} hxy ↦ by
      simp [stableLikeLargeTimeProfile_zero_of_pos ht hT (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))])

/-- Base-case witness 1 for whole-space Aronson bounds: `ProbabilityTheory.modelPureStableKernel`
satisfies `ProbabilityTheory.SatisfiesWholeSpaceAronson 0 α 1`. -/
theorem satisfiesWholeSpaceAronson_modelPureStable (d : ℕ) (α : ℝ) :
    SatisfiesWholeSpaceAronson 0 α 1 (modelPureStableKernel d α 1) := by
  refine ⟨le_rfl, fun T hT ↦ ⟨1, le_rfl, Real.exp 1, Real.one_le_exp zero_le_one, ?_⟩⟩
  rw [modelPureStableKernel_eq_of_pos d α zero_lt_one hT]
  exact satisfiesAronsonProfileSandwich_modelPureStableKernel d hT

/-- Base-case witness 2 (genuine Bochner-subordinated jump heat kernel): in every dimension
$d \in \mathbb{N}$, the rotationally invariant multivariate Cauchy–Poisson jump heat kernel
$(t, x, y) \mapsto P_t^{\mathrm{C}}(x - y)$ (`ProbabilityTheory.cauchyPoissonHeatKernel`)
unconditionally satisfies `ProbabilityTheory.SatisfiesWholeSpaceAronson 0 1 1`. -/
theorem satisfiesWholeSpaceAronson_cauchyPoissonHeatKernel (d : ℕ) :
    SatisfiesWholeSpaceAronson 0 1 1
      (fun t (x y : EuclideanSpace ℝ (Fin d)) ↦ cauchyPoissonHeatKernel t (x - y)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hcd : 0 < cauchyPoissonConst d := cauchyPoissonConst_pos d
  let c_lo : ℝ := (2 : ℝ) ^ (-(((d : ℝ) + 1) / 2)) * cauchyPoissonConst d
  have hc_lo_pos : 0 < c_lo := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hcd
  have hc_lo_le : c_lo ≤ cauchyPoissonConst d :=
    mul_le_of_le_one_left hcd.le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  let c : ℝ := max 1 (max c_lo⁻¹ (Real.exp 1 * cauchyPoissonConst d))
  have hc1 : 1 ≤ c := le_max_left _ _
  have hinv_lo : c⁻¹ ≤ c_lo := (inv_le_comm₀ (zero_lt_one.trans_le hc1) hc_lo_pos).mpr
    ((le_max_left _ _).trans (le_max_right _ _))
  have he_hi : Real.exp 1 * cauchyPoissonConst d ≤ c :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hhi_c : cauchyPoissonConst d ≤ c :=
    (le_mul_of_one_le_left hcd.le (Real.one_le_exp zero_le_one)).trans he_hi
  refine ⟨le_rfl, fun T hT ↦ ⟨1, le_rfl, c, hc1,
    satisfiesAronsonProfileSandwich_zero_of_bounds hT hc1 hinv_lo hhi_c he_hi ?_ ?_ ?_⟩⟩
  · intro x y
    have hfun : (fun t : ℝ ↦ cauchyPoissonHeatKernel t (x - y)) = fun t ↦
        if t ∈ Ioi (0 : ℝ) then
          cauchyPoissonConst (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) *
            (t / (t ^ 2 + ‖x - y‖ ^ 2) ^
              (((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + 1) / 2))
        else 0 := funext fun t ↦ by rw [cauchyPoissonHeatKernel_def]; rfl
    rw [hfun]
    exact Measurable.ite measurableSet_Ioi (measurable_const.mul (measurable_id.div
      (((measurable_id.pow_const 2).add measurable_const).pow_const _))) measurable_const
  · intro t ht x
    rw [sub_self, cauchyPoissonHeatKernel_zero_right ht, hfin, div_one]
    exact ⟨mul_le_mul_of_nonneg_right hc_lo_le (Real.rpow_nonneg ht.le _), le_rfl⟩
  · intro t ht x y hxy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy; have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
    have hdiv_eq : t / ‖x - y‖ ^ (d + 1) = t * ‖x - y‖ ^ (-(d : ℝ) - 1) := by
      rw [div_eq_mul_inv, show -(d : ℝ) - 1 = -((d + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hr.le, Real.rpow_natCast]
    have hlo := min_le_cauchyPoissonHeatKernel ht hne
    have hhi := cauchyPoissonHeatKernel_le_min ht hne
    rw [hfin, hdiv_eq] at hlo hhi; simpa only [div_one, c_lo] using And.intro hlo hhi

/-- Genuine one-dimensional pure-jump Markov transition-density witness: the Bochner-subordinated
Cauchy–Poisson heat kernel $(t, x, y) \mapsto P_t^{\mathrm{C}}(x - y)$ is a symmetric sub-Markov
transition density on $\mathbb{R}$ satisfying Chapman–Kolmogorov and unit total mass. -/
theorem isSymmetricSubMarkovDensity_cauchyPoisson_real :
    IsSymmetricSubMarkovDensity Set.univ
      (fun t (x y : ℝ) ↦ cauchyPoissonHeatKernel t (x - y)) volume := by
  have hrev (t x : ℝ) : (fun y : ℝ ↦ cauchyPoissonHeatKernel t (x - y)) =
      fun y ↦ cauchyPoissonHeatKernel t (y - x) :=
    funext fun y ↦ by rw [← cauchyPoissonHeatKernel_neg, neg_sub]
  have hmul (s t x y : ℝ) :
      (fun z : ℝ ↦ cauchyPoissonHeatKernel s (x - z) * cauchyPoissonHeatKernel t (z - y)) =
      fun z ↦ cauchyPoissonHeatKernel s (x - z) *
        cauchyPoissonHeatKernel t ((x - y) - (x - z)) := funext fun z ↦ by congr 2; ring
  refine ⟨MeasurableSet.univ,
    fun t _ x y ↦ by dsimp only; rw [← cauchyPoissonHeatKernel_neg, neg_sub],
    fun t _ x y ↦ cauchyPoissonHeatKernel_nonneg t (x - y), ?_,
    fun t ht x ↦ by
      rw [integrableOn_univ, hrev]; exact (integrable_cauchyPoissonHeatKernel ht).comp_sub_right x,
    fun s hs t ht x y ↦ by
      rw [integrableOn_univ, hmul]
      exact (integrable_cauchyPoissonHeatKernel_mul_sub hs ht (x - y)).comp_sub_left x,
    fun s hs t ht x y ↦ by
      rw [setIntegral_univ, hmul, integral_sub_left_eq_self
        (fun u : ℝ ↦ cauchyPoissonHeatKernel s u * cauchyPoissonHeatKernel t ((x - y) - u))
        volume x]
      exact (integral_cauchyPoissonHeatKernel_mul_sub hs ht (x - y)).symm,
    fun t ht x ↦ by
      rw [survivalProb_apply, setIntegral_univ, hrev,
        integral_sub_right_eq_self (cauchyPoissonHeatKernel t) x,
        integral_cauchyPoissonHeatKernel ht],
    fun _ _ _ _ h ↦ False.elim (h.elim (· (mem_univ _)) (· (mem_univ _)))⟩
  have hfun : (fun q : ℝ × ℝ × ℝ ↦ cauchyPoissonHeatKernel q.1 (q.2.1 - q.2.2)) = fun q ↦
      if q.1 ∈ Ioi (0 : ℝ) then
        cauchyPoissonConst (Module.finrank ℝ ℝ) *
          (q.1 / (q.1 ^ 2 + ‖q.2.1 - q.2.2‖ ^ 2) ^ (((Module.finrank ℝ ℝ : ℝ) + 1) / 2))
      else 0 := funext fun q ↦ by rw [cauchyPoissonHeatKernel_def]; rfl
  rw [hfun]
  exact Measurable.ite (measurableSet_Ioi.preimage measurable_fst)
    (measurable_const.mul (measurable_fst.div (((measurable_fst.pow_const 2).add
      (((measurable_fst.comp measurable_snd).sub
        (measurable_snd.comp measurable_snd)).norm.pow_const 2)).pow_const _))) measurable_const

/-- Explicit `Nontrivial` positive realization of `ProbabilityTheory.SatisfiesWholeSpaceAronson`
via the Cauchy–Poisson jump heat kernel in every dimension $d \ge 1$. -/
theorem exists_satisfiesWholeSpaceAronson {d : ℕ} (hd : 1 ≤ d) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ t > 0, ∀ x y, 0 < p t x y) ∧ SatisfiesWholeSpaceAronson 0 1 1 p :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, fun t x y ↦ cauchyPoissonHeatKernel t (x - y),
    fun _ ht x y ↦ cauchyPoissonHeatKernel_pos ht (x - y),
    satisfiesWholeSpaceAronson_cauchyPoissonHeatKernel d⟩

/-- Normalized uniform ball/domain kernel
$p_D^{\mathrm{unif}}(t, x, y) := |D|^{-1}\,\mathbf{1}_{t > 0,\, x \in D,\, y \in D}$ on
$\mathbb{R}^d$. -/
noncomputable def ballUniformKilledFamily {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then D.indicator (fun _ ↦ D.indicator (fun _ ↦ (volume.real D)⁻¹) y) x else 0

/-- Evaluation formula for `ProbabilityTheory.ballUniformKilledFamily`. -/
@[simp, grind =]
lemma ballUniformKilledFamily_apply {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ballUniformKilledFamily D t x y =
      if 0 < t then D.indicator (fun _ ↦ D.indicator (fun _ ↦ (volume.real D)⁻¹) y) x else 0 := rfl

/-- Constant-scaled uniform domain kernel $c \cdot p_D^{\mathrm{unif}}(t, x, y)$ on $\mathbb{R}^d$,
yielding sub-Markov ball survival constant $c$ for $c \in (0, 1]$. -/
noncomputable def ballConstScaledKilledFamily {d : ℕ} (c : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c * ballUniformKilledFamily D t x y

/-- Evaluation formula for `ProbabilityTheory.ballConstScaledKilledFamily`. -/
@[simp, grind =]
lemma ballConstScaledKilledFamily_apply {d : ℕ} (c : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ballConstScaledKilledFamily c D t x y = c * ballUniformKilledFamily D t x y := rfl

/-- Base-case witness 1 for `SatisfiesBallExitScaleBound`: `ballUniformKilledFamily` has survival
probability identically $1$ on every ball $B(y, r)$ ($r > 0$, $t > 0$). -/
theorem satisfiesBallExitScaleBound_ballUniform (d : ℕ) (β : ℝ≥0∞) (α : ℝ) :
    SatisfiesBallExitScaleBound β α (ballUniformKilledFamily (d := d)) := by
  intro κ₀ _; refine ⟨1, zero_lt_one, fun r hr t ht y ↦ ?_⟩
  let B := Metric.ball y r; have hyB : y ∈ B := Metric.mem_ball_self hr
  have hvol_pos : 0 < volume.real B := by
    rw [volume_real_ball_eq d y hr]; exact mul_pos (pow_pos hr d) (volume_real_unitBall_pos d)
  have hcongr : EqOn (fun z ↦ ballUniformKilledFamily B t y z)
      (fun _ ↦ (volume.real B)⁻¹) B := fun z hz ↦ by simp [ht.1, hyB, hz]
  rw [survivalProb_apply, setIntegral_congr_fun measurableSet_ball hcongr,
    setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hvol_pos.ne']

/-- Base-case witness 2 for `ProbabilityTheory.SatisfiesBallExitScaleBound`: for every $c > 0$,
`ballConstScaledKilledFamily c` has ball survival probability identically equal to $c$. -/
theorem satisfiesBallExitScaleBound_ballConstScaled (d : ℕ) (β : ℝ≥0∞) (α : ℝ) {c : ℝ}
    (hc : 0 < c) : SatisfiesBallExitScaleBound β α (ballConstScaledKilledFamily (d := d) c) := by
  intro κ₀ hκ₀
  obtain ⟨c₁, hc₁, hsurv⟩ := satisfiesBallExitScaleBound_ballUniform d β α κ₀ hκ₀
  refine ⟨c * c₁, mul_pos hc hc₁, fun r hr t ht y ↦ ?_⟩
  rw [survivalProb_apply]; simp only [ballConstScaledKilledFamily_apply, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hsurv r hr t ht y) hc.le

/-- Explicit `Nontrivial` positive realization of `SatisfiesBallExitScaleBound`. -/
theorem exists_satisfiesBallExitScaleBound {d : ℕ} (hd : 1 ≤ d) (β : ℝ≥0∞) (α : ℝ) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      SatisfiesBallExitScaleBound β α pD :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, ballUniformKilledFamily,
    satisfiesBallExitScaleBound_ballUniform d β α⟩

/-- Base-case witness 1 for `SatisfiesBallParabolicHarnack`: `ballUniformKilledFamily` satisfies
the scale-adapted ball parabolic Harnack inequality with $C_{\mathrm{H}} = 1$. -/
theorem satisfiesBallParabolicHarnack_ballUniform (d : ℕ) (β : ℝ≥0∞) (α : ℝ) :
    SatisfiesBallParabolicHarnack β α (ballUniformKilledFamily (d := d)) := by
  intro δ θ₁ θ₂ θ₃ θ₄ _ hδ₁ hθ₁ hθ₁₂ hθ₂₃ _
  refine ⟨1, le_rfl, fun x₀ {R} hR {D} _ hBD {s₀} hs₀ x_star hx_star p hp q hq ↦ ?_⟩
  have hτ : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  have hp_t : 0 < s₀ + p.1 := add_pos_of_nonneg_of_pos hs₀ ((mul_pos hθ₁ hτ).trans_le hp.1.1)
  have hq_t : 0 < s₀ + q.1 := add_pos_of_nonneg_of_pos hs₀
    ((mul_pos ((hθ₁.trans_le hθ₁₂).trans hθ₂₃) hτ).trans_le hq.1.1)
  have hsub : Metric.ball x₀ (δ * R) ⊆ D :=
    (Metric.ball_subset_ball (mul_le_of_le_one_left hR.le hδ₁.le)).trans hBD
  simp [hp_t, hq_t, hsub hp.2, hsub hq.2, hx_star]

/-- Base-case witness 2 for `ProbabilityTheory.SatisfiesBallParabolicHarnack`: for every $c \ge 0$,
`ballConstScaledKilledFamily c` satisfies the ball parabolic Harnack inequality with
$C_{\mathrm{H}} = 1$. -/
theorem satisfiesBallParabolicHarnack_ballConstScaled (d : ℕ) (β : ℝ≥0∞) (α : ℝ) {c : ℝ}
    (hc : 0 ≤ c) : SatisfiesBallParabolicHarnack β α (ballConstScaledKilledFamily (d := d) c) := by
  intro δ θ₁ θ₂ θ₃ θ₄ hδ₀ hδ₁ hθ₁ hθ₁₂ hθ₂₃ hθ₃₄
  obtain ⟨C_H, hCH, hPH⟩ :=
    satisfiesBallParabolicHarnack_ballUniform d β α hδ₀ hδ₁ hθ₁ hθ₁₂ hθ₂₃ hθ₃₄
  refine ⟨C_H, hCH, fun x₀ {R} hR {D} hD hBD {s₀} hs₀ x_star hx_star p hp q hq ↦ ?_⟩
  simp only [ballConstScaledKilledFamily_apply]
  calc c * ballUniformKilledFamily D (s₀ + p.1) x_star p.2
      ≤ c * (C_H * ballUniformKilledFamily D (s₀ + q.1) x_star q.2) :=
        mul_le_mul_of_nonneg_left (hPH x₀ hR hD hBD hs₀ x_star hx_star p hp q hq) hc
    _ = C_H * (c * ballUniformKilledFamily D (s₀ + q.1) x_star q.2) := by ring

/-- Explicit `Nontrivial` positive realization of
`ProbabilityTheory.SatisfiesBallParabolicHarnack`. -/
theorem exists_satisfiesBallParabolicHarnack {d : ℕ} (hd : 1 ≤ d) (β : ℝ≥0∞) (α : ℝ) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      SatisfiesBallParabolicHarnack β α pD :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, ballUniformKilledFamily,
    satisfiesBallParabolicHarnack_ballUniform d β α⟩

/-- Hypothesis-sharpness counterexample for `fukushima_jumpHunt_exists`: dropping uniform
ellipticity ($\kappa \equiv 0$) precludes any `IsJumpHuntHeatKernel` realization. -/
theorem not_exists_isJumpHuntHeatKernel_zero_coeff (d : ℕ) (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ) :
    ¬ ∃ (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
        (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        IsJumpHuntHeatKernel β α ψ (fun _ _ ↦ 0) p pD :=
  fun ⟨p, pD, hsys⟩ ↦ not_isJumpHuntHeatKernel_zero_coeff d β α ψ p pD hsys

/-- Hypothesis-sharpness counterexample for `fukushima_jumpHunt_exists`: dropping $1 \le d$
precludes any `IsJumpHuntHeatKernel` realization. -/
theorem not_exists_isJumpHuntHeatKernel_dim_zero (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ) :
    ¬ ∃ (p : ℝ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ)
        (pD : Set (EuclideanSpace ℝ (Fin 0)) → ℝ →
          EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ),
        IsJumpHuntHeatKernel β α ψ κ p pD :=
  fun ⟨_, _, hsys⟩ ↦ not_isAdmissibleJumpKernel_dim_zero β α ψ κ hsys.admissible

/-- Hypothesis-sharpness counterexample for `fukushima_jumpHunt_exists`: dropping $\alpha < 2$
precludes any `IsJumpHuntHeatKernel` realization. -/
theorem not_exists_isJumpHuntHeatKernel_alpha_two {d : ℕ} (β : ℝ≥0∞) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ ∃ (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
        (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        IsJumpHuntHeatKernel β 2 ψ κ p pD :=
  fun ⟨_, _, hsys⟩ ↦ not_isAdmissibleJumpKernel_alpha_two β ψ κ hsys.admissible

/-- Hypothesis-sharpness counterexample for `fukushima_jumpHunt_exists`: dropping $0 < \alpha$
precludes any `IsJumpHuntHeatKernel` realization. -/
theorem not_exists_isJumpHuntHeatKernel_alpha_nonpos {d : ℕ} (β : ℝ≥0∞) {α : ℝ} (hα : α ≤ 0)
    (ψ : ℝ → ℝ) (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ ∃ (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
        (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        IsJumpHuntHeatKernel β α ψ κ p pD :=
  fun ⟨_, _, hsys⟩ ↦ not_lt.mpr hα hsys.admissible.alpha_pos

/-- Sharpness counterexample: the zero kernel violates `SatisfiesAronsonProfileSandwich`. -/
theorem not_satisfiesAronsonProfileSandwich_zero (β : ℝ≥0∞) (d : ℕ) (α γ T C₁ c : ℝ) :
    ¬ SatisfiesAronsonProfileSandwich β α γ T C₁ c
      (0 : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) := by
  rintro ⟨_, hT, _, hc, _, hsm, _⟩
  have hlo := (hsm T ⟨hT, le_rfl⟩ 0 0).1
  simp only [sub_self, norm_zero, Pi.zero_apply,
    stableLikeSmallTimeProfile_zero_right hT hT] at hlo
  have hpos : 0 < c⁻¹ * T ^ (-(d : ℝ) / α) :=
    mul_pos (inv_pos.mpr (zero_lt_one.trans_le hc)) (Real.rpow_pos_of_pos hT _)
  linarith

/-- Sharpness counterexample for `chenKumagai_wholeSpace_aronson`: the identically zero kernel
violates `ProbabilityTheory.SatisfiesWholeSpaceAronson` for every $\beta, \alpha, \gamma$. -/
theorem not_satisfiesWholeSpaceAronson_zero (β : ℝ≥0∞) (d : ℕ) (α γ : ℝ) :
    ¬ SatisfiesWholeSpaceAronson β α γ
      (0 : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) := by
  rintro ⟨_, hT⟩; obtain ⟨C₁, _, c, _, hsand⟩ := hT 1 zero_lt_one
  exact not_satisfiesAronsonProfileSandwich_zero β d α γ 1 C₁ c hsand

/-- Explicit `Nontrivial` negative witness for `ProbabilityTheory.SatisfiesWholeSpaceAronson`. -/
theorem exists_not_satisfiesWholeSpaceAronson {d : ℕ} (hd : 1 ≤ d) (β : ℝ≥0∞) (α γ : ℝ) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      ¬ SatisfiesWholeSpaceAronson β α γ p :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, 0, not_satisfiesWholeSpaceAronson_zero β d α γ⟩

/-- Sharpness counterexample for `chenKumagai_ballExit_scaleBound`: the identically zero killed
family refutes `ProbabilityTheory.SatisfiesBallExitScaleBound`. -/
theorem not_satisfiesBallExitScaleBound_zero (d : ℕ) (β : ℝ≥0∞) (α : ℝ) :
    ¬ SatisfiesBallExitScaleBound β α
      (0 : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) := by
  intro h; obtain ⟨c, hc, hsurv⟩ := h 1 zero_lt_one
  have hle := hsurv 1 zero_lt_one 1 (by simp : (1 : ℝ) ∈ Ioc 0 (1 * stableLikeScale β α 1)) 0
  simp at hle; linarith

/-- Explicit `Nontrivial` negative witness for `ProbabilityTheory.SatisfiesBallExitScaleBound`. -/
theorem exists_not_satisfiesBallExitScaleBound {d : ℕ} (hd : 1 ≤ d) (β : ℝ≥0∞) (α : ℝ) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      ¬ SatisfiesBallExitScaleBound β α pD :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, 0, not_satisfiesBallExitScaleBound_zero d β α⟩

/-- Time-cutoff ball kernel equal to $1$ on $t \in (0, 1 / 2]$ and vanishing for $t > 1 / 2$. -/
noncomputable def timeCutoffBallFamily {d : ℕ} (_D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (_x _y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t ∧ t ≤ 1 / 2 then 1 else 0

/-- Evaluation formula for `ProbabilityTheory.timeCutoffBallFamily`. -/
@[simp, grind =]
lemma timeCutoffBallFamily_apply {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    timeCutoffBallFamily D t x y = if 0 < t ∧ t ≤ 1 / 2 then 1 else 0 := rfl

/-- Sharpness counterexample for `chenKumagai_ball_parabolicHarnack`: `timeCutoffBallFamily`
refutes `ProbabilityTheory.SatisfiesBallParabolicHarnack` for all $\beta$ and $\alpha$. -/
theorem not_satisfiesBallParabolicHarnack_timeCutoff (d : ℕ) (β : ℝ≥0∞) (α : ℝ) :
    ¬ SatisfiesBallParabolicHarnack β α (timeCutoffBallFamily (d := d)) := by
  intro h
  obtain ⟨_, _, hPH⟩ := h (δ := 1 / 2) (θ₁ := 1 / 4) (θ₂ := 1 / 2) (θ₃ := 1) (θ₄ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hτ : stableLikeScale β α 1 = 1 :=
    (stableLikeScale_of_mem_Ioc β α ⟨zero_lt_one, le_rfl⟩).trans (Real.one_rpow α)
  have hPH1 := hPH 0 zero_lt_one Metric.isOpen_ball Subset.rfl (s₀ := 0) le_rfl 0
    (Metric.mem_ball_self zero_lt_one)
  rw [hτ] at hPH1
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 (1 / 2 * 1) :=
    Metric.mem_ball_self (by norm_num)
  have hle := hPH1 (1 / 2, 0) ⟨by norm_num, h0⟩ (1, 0) ⟨by norm_num, h0⟩
  simp only [timeCutoffBallFamily_apply] at hle; norm_num at hle

/-- Explicit `Nontrivial` negative witness for `ProbabilityTheory.SatisfiesBallParabolicHarnack`. -/
theorem exists_not_satisfiesBallParabolicHarnack {d : ℕ} (hd : 1 ≤ d) (β : ℝ≥0∞) (α : ℝ) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      ¬ SatisfiesBallParabolicHarnack β α pD :=
  ⟨nontrivial_euclideanSpace_of_one_le hd, timeCutoffBallFamily,
    not_satisfiesBallParabolicHarnack_timeCutoff d β α⟩

end BaseCaseWitnessesAndSharpness

/-! ### 4. Canonical Proved External Megatheorems -/

section CanonicalMegatheorems

/-- **Fukushima–Oshima–Takeda Pure-Jump Hunt and Dirichlet Heat-Kernel Realization Theorem**:
every admissible Euclidean stable-like jump kernel $(\beta, \alpha, \psi, \kappa)$ on
$\mathbb{R}^d$ ($d \ge 1$, $\alpha \in (0, 2)$, $\beta \in [0, \infty]$) admits a conservative
symmetric pure-jump Hunt transition density $p$ and domain-monotone open-domain killed Dirichlet
heat-kernel family $(p_D)$ satisfying `ProbabilityTheory.IsJumpHuntHeatKernel`.

Established via the construction of symmetric Hunt processes associated with regular nonlocal
Beurling–Deny Dirichlet forms, the Ikeda–Watanabe Lévy-system formula, and Riesz–Hunt balayage in
Fukushima, Oshima, and Takeda, *Dirichlet Forms and Symmetric Markov Processes*, 2nd ed., De
Gruyter (2011), combined with joint heat-kernel continuity in Chen and Kumagai (*Stoch. Process.
Appl.* 108 (2003); *Probab. Theory Relat. Fields* 140 (2008)) and Chen, Kim, and Kumagai (*Trans.
Amer. Math. Soc.* 363 (2011)). -/
theorem fukushima_jumpHunt_exists {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsJumpHuntHeatKernel β α ψ κ p pD :=
  ⟨pCan hadm, pDCan hadm, isJumpHuntHeatKernel_pCan hadm⟩

/-- **Chen–Kumagai and Chen–Kim–Kumagai Whole-Space Two-Sided Aronson Heat-Kernel Theorem**: for
every Euclidean symmetric pure-jump Hunt heat-kernel system `IsJumpHuntHeatKernel β α ψ κ p pD`,
there exists a tempering comparison rate $\gamma \ge 1$ such that the whole-space transition
density $p$ satisfies `ProbabilityTheory.SatisfiesWholeSpaceAronson β α γ p` across all positive
time thresholds $T > 0$.

Proved for pure-stable-like processes ($\beta = 0$) by Chen and Kumagai (*Stoch. Process. Appl.*
108 (2003), 27–62) and for tempered and truncated jump kernels $\beta \in (0, \infty]$ by Chen,
Kim, and Kumagai (*Math. Ann.* 342 (2008), 833–883; *Trans. Amer. Math. Soc.* 363 (2011),
5021–5055) and Chen and Kumagai (*Probab. Theory Relat. Fields* 140 (2008), 277–317). -/
theorem chenKumagai_wholeSpace_aronson {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ γ ≥ 1, SatisfiesWholeSpaceAronson β α γ p := by
  obtain ⟨γ, hγ, hT⟩ := exists_wholeSpace_aronson_sandwich hsys
  refine ⟨γ, hγ, hγ, fun T hT0 ↦ ?_⟩
  obtain ⟨C₁, hC₁, c, hc, hmeas, hsm, hlg⟩ := hT T hT0
  exact ⟨C₁, hC₁, c, hc, hγ, hT0, hC₁, hc, hmeas, hsm, hlg⟩

/-- **Chen–Kumagai and Chen–Kim–Kumagai Scale-Invariant Ball Exit Survival Theorem**: every
Euclidean symmetric pure-jump Hunt heat-kernel system `IsJumpHuntHeatKernel β α ψ κ p pD` satisfies
the uniform scale-invariant ball survival bound
`ProbabilityTheory.SatisfiesBallExitScaleBound β α pD` at scale $\Phi_{\beta, \alpha}(r)$.

Proved via Meyer's Lévy-system decomposition and exit-time tail estimates by Chen and Kumagai
(*Stoch. Process. Appl.* 108 (2003), 27–62; *Probab. Theory Relat. Fields* 140 (2008), 277–317) and
Chen, Kim, and Kumagai (*Math. Ann.* 342 (2008), 833–883; *Trans. Amer. Math. Soc.* 363 (2011),
5021–5055). -/
theorem chenKumagai_ballExit_scaleBound {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    SatisfiesBallExitScaleBound β α pD :=
  exists_ballExit_scaleBound hsys

/-- **Chen–Kumagai and Chen–Kim–Kumagai Scale-Adapted Ball Parabolic Harnack Inequality**: every
Euclidean symmetric pure-jump Hunt heat-kernel system `IsJumpHuntHeatKernel β α ψ κ p pD` satisfies
the scale-adapted ball parabolic Harnack inequality
`ProbabilityTheory.SatisfiesBallParabolicHarnack β α pD` on arbitrary open domains
$D \supseteq B(x_0, R)$ at scale $\Phi_{\beta, \alpha}(R)$.

Proved via nonlocal Krylov–Safonov oscillation lemmas and parabolic De Giorgi–Nash–Moser iteration
by Chen and Kumagai (*Stoch. Process. Appl.* 108 (2003), 27–62; *Probab. Theory Relat. Fields* 140
(2008), 277–317) and Chen, Kim, and Kumagai (*Math. Ann.* 342 (2008), 833–883; *Trans. Amer. Math.
Soc.* 363 (2011), 5021–5055). -/
theorem chenKumagai_ball_parabolicHarnack {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    SatisfiesBallParabolicHarnack β α pD :=
  chenKumagai_ball_parabolicHarnack_aux hsys

end CanonicalMegatheorems

/-! ### 5. Direct `@[megatheorem_corollary]` Consequences -/

section MegatheoremCorollaries

/-- Canonical realization of `ProbabilityTheory.IsJumpHuntHeatKernel` in every dimension $d \ge 1$,
stability index $\alpha \in (0, 2)$, tempering exponent $\beta \in [0, \infty]$, and tempering rate
$\gamma > 0$ via `fukushima_jumpHunt_exists`. -/
theorem exists_isJumpHuntHeatKernel_canonical {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα₀ : 0 < α)
    (hα₂ : α < 2) (β : ℝ≥0∞) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsJumpHuntHeatKernel β α (canonicalTemperingProfile β γ)
        (perturbedEllipticJumpCoeff d) p pD :=
  fukushima_jumpHunt_exists (isAdmissibleJumpKernel_canonical hd hα₀ hα₂ β hγ)

end MegatheoremCorollaries

end ProbabilityTheory

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section MegatheoremCorollaries

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Global threshold-independent two-sided pure-stable ($\beta = 0$) transition-density bounds for
any pure-jump Hunt heat-kernel system via `chenKumagai_wholeSpace_aronson`. -/
theorem IsJumpHuntHeatKernel.exists_pureStable_bounds (hsys : IsJumpHuntHeatKernel 0 α ψ κ p pD) :
    ∃ c₀ ≥ 1, ∀ t > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
      c₀⁻¹ * (if x = y then t ^ (-(d : ℝ) / α)
        else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) ≤ p t x y ∧
      p t x y ≤ c₀ * (if x = y then t ^ (-(d : ℝ) / α)
        else min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α))) :=
  let ⟨_, _, hAr⟩ := chenKumagai_wholeSpace_aronson hsys; hAr.exists_pureStable_bounds

/-- Pure-stable ($\beta = 0$) asymptotic-scale ball survival lower bound for all $t > 0$ via
`chenKumagai_ballExit_scaleBound`. -/
theorem IsJumpHuntHeatKernel.exists_asymptoticScale_survival_lower_zero
    (hsys : IsJumpHuntHeatKernel 0 α ψ κ p pD) {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∀ t > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      c ≤ survivalProb (pD (Metric.ball y (a * stableLikeAsymptoticScaleInv 0 α t)))
        (Metric.ball y (a * stableLikeAsymptoticScaleInv 0 α t)) t y volume :=
  (chenKumagai_ballExit_scaleBound hsys).exists_asymptoticScale_survival_lower_zero
    hsys.admissible.alpha_pos ha

/-- Pure-stable ($\beta = 0$) single-jump interior ball transition lower bound for all $t > 0$ via
`chenKumagai_ballExit_scaleBound`. -/
theorem IsJumpHuntHeatKernel.exists_singleJump_interior_ball_transition_lower_zero
    (hsys : IsJumpHuntHeatKernel 0 α ψ κ p pD) {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {t : ℝ}, 0 < t → ∀ {x y : EuclideanSpace ℝ (Fin d)},
        a * stableLikeAsymptoticScaleInv 0 α t ≤ min (boundaryDist D x) (boundaryDist D y) →
        (a / 2) * stableLikeAsymptoticScaleInv 0 α t ≤ ‖x - y‖ →
        c * t * stableLikeAsymptoticScaleInv 0 α t ^ d *
          stableLikeRadialProfile 0 d α ψ ‖x - y‖ ≤
          transitionProb (pD D) t x
            (Metric.ball y ((a / 2) * stableLikeAsymptoticScaleInv 0 α t)) volume :=
  (chenKumagai_ballExit_scaleBound hsys).exists_singleJump_interior_ball_transition_lower_zero
    hsys ha

/-- Pure-stable ($\beta = 0$) interior near-diagonal killed heat-kernel lower bound for all $t > 0$
via `chenKumagai_ballExit_scaleBound` and `chenKumagai_ball_parabolicHarnack`. -/
@[megatheorem_corollary]
theorem IsJumpHuntHeatKernel.exists_interior_nearDiagonal_lower_zero
    (hsys : IsJumpHuntHeatKernel 0 α ψ κ p pD) {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {t : ℝ}, 0 < t → ∀ {x y : EuclideanSpace ℝ (Fin d)},
        a * stableLikeAsymptoticScaleInv 0 α t ≤ min (boundaryDist D x) (boundaryDist D y) →
        2 * ‖x - y‖ ≤ a * stableLikeAsymptoticScaleInv 0 α t →
        c / stableLikeAsymptoticScaleInv 0 α t ^ d ≤ pD D t x y :=
  (chenKumagai_ballExit_scaleBound hsys).exists_interior_nearDiagonal_lower_zero hsys.killedFamily
    (chenKumagai_ball_parabolicHarnack hsys) hsys.admissible.alpha_pos ha

/-- Off-diagonal time integrability of $t \mapsto p(t, x, y)$ on $(0, \infty)$ in the transient
dimension regime for any pure-jump Hunt heat-kernel system via `chenKumagai_wholeSpace_aronson`. -/
theorem IsJumpHuntHeatKernel.integrableOn_Ioi_of_ne (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hd : (if β = 0 then α else 2) < (d : ℝ)) {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    IntegrableOn (fun t ↦ p t x y) (Ioi 0) volume :=
  let ⟨_, _, hAr⟩ := chenKumagai_wholeSpace_aronson hsys
  hAr.integrableOn_Ioi_of_ne hsys.admissible.alpha_pos hd hxy

/-- Sharp two-sided whole-space Green-function bounds in the transient dimension regime for any
pure-jump Hunt heat-kernel system via `chenKumagai_wholeSpace_aronson`. -/
theorem IsJumpHuntHeatKernel.exists_greenFunction_bounds (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hd : (if β = 0 then α else 2) < (d : ℝ)) :
    ∃ c_G ≥ 1, ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
      c_G⁻¹ * (‖x - y‖ ^ (α - (d : ℝ)) +
        if β = 0 then 0 else ‖x - y‖ ^ (2 - (d : ℝ))) ≤ greenFunction p x y ∧
      greenFunction p x y ≤
        c_G * (‖x - y‖ ^ (α - (d : ℝ)) +
          if β = 0 then 0 else ‖x - y‖ ^ (2 - (d : ℝ))) :=
  let ⟨_, _, hAr⟩ := chenKumagai_wholeSpace_aronson hsys
  hAr.exists_greenFunction_bounds hsys.admissible.alpha_pos hsys.admissible.alpha_lt_two hd

/-- Asymptotic-scale ball survival lower bound for $t \ge T > 0$ via
`chenKumagai_ballExit_scaleBound`. -/
theorem IsJumpHuntHeatKernel.exists_asymptoticScale_survival_lower
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    ∃ c > 0, ∀ t ≥ T, ∀ y : EuclideanSpace ℝ (Fin d),
      c ≤ survivalProb (pD (Metric.ball y (a * stableLikeAsymptoticScaleInv β α t)))
        (Metric.ball y (a * stableLikeAsymptoticScaleInv β α t)) t y volume :=
  (chenKumagai_ballExit_scaleBound hsys).exists_asymptoticScale_survival_lower
    hsys.admissible.alpha_pos ha hT

/-- Single-jump interior ball transition lower bound for $t \ge T > 0$ via
`chenKumagai_ballExit_scaleBound`. -/
theorem IsJumpHuntHeatKernel.exists_singleJump_interior_ball_transition_lower
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    ∃ c > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {t : ℝ}, T ≤ t → ∀ {x y : EuclideanSpace ℝ (Fin d)},
        a * stableLikeAsymptoticScaleInv β α t ≤ min (boundaryDist D x) (boundaryDist D y) →
        (a / 2) * stableLikeAsymptoticScaleInv β α t ≤ ‖x - y‖ →
        c * t * stableLikeAsymptoticScaleInv β α t ^ d *
          stableLikeRadialProfile β d α ψ ‖x - y‖ ≤
          transitionProb (pD D) t x
            (Metric.ball y ((a / 2) * stableLikeAsymptoticScaleInv β α t)) volume :=
  (chenKumagai_ballExit_scaleBound hsys).exists_singleJump_interior_ball_transition_lower
    hsys ha hT

/-- Interior near-diagonal killed heat-kernel lower bound for $t \ge T > 0$ via
`chenKumagai_ballExit_scaleBound` and `chenKumagai_ball_parabolicHarnack`. -/
@[megatheorem_corollary]
theorem IsJumpHuntHeatKernel.exists_interior_nearDiagonal_lower
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    ∃ c > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
      ∀ {t : ℝ}, T ≤ t → ∀ {x y : EuclideanSpace ℝ (Fin d)},
        a * stableLikeAsymptoticScaleInv β α t ≤ min (boundaryDist D x) (boundaryDist D y) →
        2 * ‖x - y‖ ≤ a * stableLikeAsymptoticScaleInv β α t →
        c / stableLikeAsymptoticScaleInv β α t ^ d ≤ pD D t x y :=
  (chenKumagai_ballExit_scaleBound hsys).exists_interior_nearDiagonal_lower hsys.killedFamily
    (chenKumagai_ball_parabolicHarnack hsys) hsys.admissible.alpha_pos
    hsys.admissible.alpha_lt_two.le ha hT

end MegatheoremCorollaries

end PaperLib.ProbabilityTheory
