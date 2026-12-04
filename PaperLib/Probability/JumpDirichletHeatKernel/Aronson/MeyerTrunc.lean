module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.JumpHeatDeriv
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.SemigroupPerturb

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Meyer's Large-Jump Truncation and Perturbed Truncated Semigroups

Construction (under standard Lean axioms) of Meyer's large-jump truncation for whole-space pure-jump
Hunt semigroups
$(P_t)_{t \ge 0}$:

* Section 1: Truncated kernel $J_\rho(x, y) = \mathbf{1}_{\{\|x - y\| \le \rho\}} J(x, y)$, tail
  kernel $J^\rho(x, y) = \mathbf{1}_{\{\|x - y\| > \rho\}} J(x, y)$, tail jump rate
  $c_\rho(x) = \int J^\rho(x, y)\,dy$, bounded symmetric operators $C_\rho, K_\rho$ on
  $L^2(\mathbb{R}^d)$, and the tail Dirichlet form identity
  $\frac{1}{2}\,\mathcal{E}_{J^\rho}(u, v) = \langle u, (C_\rho - K_\rho) v \rangle$.
* Section 2: Perturbed symmetric contraction semigroups `truncSemigroup`
  ($Q_\rho = P^{C_\rho - K_\rho}$) and `killedTruncSemigroup` ($S_\rho = P^{-K_\rho}$), with exact
  form domain equality and bilinear form identifications.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Truncated and Tail Jump Kernels and Bounded Tail Operators -/

section TruncatedAndTailKernels

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Truncated jump kernel $J_\rho(x, y) := \mathbf{1}_{\{\|x - y\| \le \rho\}} J(x, y)$. -/
noncomputable def aronsonTruncJK (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖x - y‖ ≤ ρ then stableLikeJumpKernel β α ψ κ x y else 0

/-- Evaluation formula for `aronsonTruncJK`. -/
lemma truncJumpKernel_apply (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    aronsonTruncJK β α ψ κ ρ x y =
      if ‖x - y‖ ≤ ρ then stableLikeJumpKernel β α ψ κ x y else 0 := rfl

/-- `aronsonTruncJK` vanishes whenever `ρ < ‖x - y‖`. -/
@[simp] lemma truncJumpKernel_eq_zero_of_lt {ρ : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (h : ρ < ‖x - y‖) : aronsonTruncJK β α ψ κ ρ x y = 0 := by
  simp [aronsonTruncJK, not_le.mpr h]

/-- Large-jump tail kernel $J^\rho(x, y) := \mathbf{1}_{\{\|x - y\| > \rho\}} J(x, y)$. -/
noncomputable def aronsonTailJK (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ρ < ‖x - y‖ then stableLikeJumpKernel β α ψ κ x y else 0

/-- Large-jump tail rate $c_\rho(x) := \int_{\mathbb{R}^d} J^\rho(x, y)\,dy$. -/
noncomputable def tailJumpRate (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, aronsonTailJK β α ψ κ ρ x y

/-- Truncated nonlocal Dirichlet form
$\mathcal{E}_{J_\rho}(u, v) = \iint (u(x) - u(y))(v(x) - v(y))\,J_\rho(x, y)\,dy\,dx$. -/
noncomputable def truncDirichletForm (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, ∫ y, (u x - u y) * (v x - v y) * aronsonTruncJK β α ψ κ ρ x y

/-- Definitional equation for `truncDirichletForm`. -/
lemma truncDirichletForm_def (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    truncDirichletForm β α ψ κ ρ u v =
      ∫ x, ∫ y, (u x - u y) * (v x - v y) * aronsonTruncJK β α ψ κ ρ x y := rfl

/-- Large-jump tail Dirichlet form
$\mathcal{E}_{J^\rho}(u, v) = \iint (u(x) - u(y))(v(x) - v(y))\,J^\rho(x, y)\,dy\,dx$. -/
noncomputable def tailDirichletForm (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, ∫ y, (u x - u y) * (v x - v y) * aronsonTailJK β α ψ κ ρ x y

lemma truncJumpKernel_add_tailJumpKernel (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    aronsonTruncJK β α ψ κ ρ x y + aronsonTailJK β α ψ κ ρ x y =
      stableLikeJumpKernel β α ψ κ x y := by
  dsimp only [aronsonTruncJK, aronsonTailJK]
  by_cases h : ‖x - y‖ ≤ ρ
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

lemma aronsonTruncJK_nonneg (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ aronsonTruncJK β α ψ κ ρ x y := by
  dsimp only [aronsonTruncJK]
  split_ifs
  · exact stableLikeJumpKernel_nonneg hψ hκ x y
  · exact le_rfl

lemma aronsonTailJK_nonneg (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ aronsonTailJK β α ψ κ ρ x y := by
  dsimp only [aronsonTailJK]
  split_ifs
  · exact stableLikeJumpKernel_nonneg hψ hκ x y
  · exact le_rfl

lemma truncJumpKernel_le (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    aronsonTruncJK β α ψ κ ρ x y ≤ stableLikeJumpKernel β α ψ κ x y := by
  dsimp only [aronsonTruncJK]
  split_ifs
  · exact le_rfl
  · exact stableLikeJumpKernel_nonneg hψ hκ x y

lemma tailJumpKernel_le (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    aronsonTailJK β α ψ κ ρ x y ≤ stableLikeJumpKernel β α ψ κ x y := by
  dsimp only [aronsonTailJK]
  split_ifs
  · exact le_rfl
  · exact stableLikeJumpKernel_nonneg hψ hκ x y

lemma truncJumpKernel_symm (hκ : ∀ x y, κ x y = κ y x) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    aronsonTruncJK β α ψ κ ρ x y = aronsonTruncJK β α ψ κ ρ y x := by
  simp only [aronsonTruncJK, norm_sub_rev, stableLikeJumpKernel_symm hκ x y]

lemma aronsonTailJK_symm (hκ : ∀ x y, κ x y = κ y x) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    aronsonTailJK β α ψ κ ρ x y = aronsonTailJK β α ψ κ ρ y x := by
  simp only [aronsonTailJK, norm_sub_rev, stableLikeJumpKernel_symm hκ x y]

lemma measurable_uncurry_truncJumpKernel (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) :
    Measurable (Function.uncurry (aronsonTruncJK β α ψ κ ρ)) := by
  have hset : MeasurableSet
      {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ‖q.1 - q.2‖ ≤ ρ} :=
    (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
  exact Measurable.ite hset (measurable_uncurry_stableLikeJumpKernel hψ hκ) measurable_const

lemma measurable_uncurry_tailJumpKernel (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) :
    Measurable (Function.uncurry (aronsonTailJK β α ψ κ ρ)) := by
  have hset : MeasurableSet
      {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ρ < ‖q.1 - q.2‖} :=
    (isOpen_lt continuous_const (continuous_fst.sub continuous_snd).norm).measurableSet
  exact Measurable.ite hset (measurable_uncurry_stableLikeJumpKernel hψ hκ) measurable_const

/-- Uniform pointwise upper bound $J^\rho(x, y) \le L_3 j(\rho)$ for the tail kernel. -/
lemma tailJumpKernel_le_sup {L₃ L₄ r₀ : ℝ} (hα : 0 ≤ α)
    (hψ : HasTemperingProfile β ψ) (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ r₀ κ)
    {ρ : ℝ} (hρ : 0 < ρ) (x y : EuclideanSpace ℝ (Fin d)) :
    aronsonTailJK β α ψ κ ρ x y ≤ L₃ * stableLikeRadialProfile β d α ψ ρ := by
  dsimp only [aronsonTailJK]
  split_ifs with h
  · exact (stableLikeJumpKernel_bounds hψ hκ x y).2.trans
      (mul_le_mul_of_nonneg_left
        (stableLikeRadialProfile_antitoneOn d hα hψ hρ (hρ.trans h) h.le) hκ.L₃_pos.le)
  · exact mul_nonneg hκ.L₃_pos.le (stableLikeRadialProfile_nonneg d α hψ ρ)

/-- Integrability and uniform upper bound for the large-jump tail rate $c_\rho(x)$. -/
lemma integrable_tailJumpKernel_and_rate_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {L₃ L₄ r₀ : ℝ} (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ r₀ κ)
    {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ aronsonTailJK β α ψ κ ρ x y) volume ∧
      0 ≤ tailJumpRate β α ψ κ ρ x ∧
      tailJumpRate β α ψ κ ρ x ≤
        L₃ * ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (ρ ^ (-α) / α)) := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  have hrad := integral_radialProfile_compl_closedBall_le hadm hρ
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ.indicator
      (fun z ↦ L₃ * stableLikeRadialProfile β d α ψ ‖z‖)
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet.compl).mpr
      (hrad.1.const_mul L₃)
  have hg_shift : Integrable (fun y ↦ g (x - y)) volume :=
    hg_int.comp_sub_left x
  have hmeas_y : Measurable (aronsonTailJK β α ψ κ ρ x) :=
    (measurable_uncurry_tailJumpKernel hψ hκ_has ρ).of_uncurry_left
  have hle : ∀ y, aronsonTailJK β α ψ κ ρ x y ≤ g (x - y) := fun y ↦ by
    dsimp only [aronsonTailJK, g]
    by_cases h : ρ < ‖x - y‖
    · have hmem : x - y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ := by
        simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using h
      simp only [h, ↓reduceIte, indicator_of_mem hmem]
      exact (stableLikeJumpKernel_bounds hψ hκ x y).2
    · have hnot : x - y ∉ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ := by
        simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using h
      simp only [h, ↓reduceIte, indicator_of_notMem hnot, le_refl]
  have hint : Integrable (fun y ↦ aronsonTailJK β α ψ κ ρ x y) volume := by
    refine hg_shift.mono' hmeas_y.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (aronsonTailJK_nonneg hψ hκ_has ρ x y)]
    exact hle y
  refine ⟨hint, integral_nonneg (fun y ↦ aronsonTailJK_nonneg hψ hκ_has ρ x y), ?_⟩
  calc tailJumpRate β α ψ κ ρ x
      ≤ ∫ y, g (x - y) := integral_mono hint hg_shift hle
    _ = ∫ z, g z := integral_sub_left_eq_self g volume x
    _ = L₃ * ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ,
          stableLikeRadialProfile β d α ψ ‖z‖ := by
        dsimp only [g]
        rw [integral_indicator Metric.isClosed_closedBall.measurableSet.compl, integral_const_mul]
    _ ≤ L₃ * ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (ρ ^ (-α) / α)) :=
        mul_le_mul_of_nonneg_left hrad.2 hκ.L₃_pos.le

lemma measurable_tailJumpRate (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) :
    Measurable (tailJumpRate β α ψ κ ρ) :=
  (measurable_uncurry_tailJumpKernel hψ hκ ρ).stronglyMeasurable.integral_prod_right.measurable

lemma exists_tailJump_bounds (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M Λ : ℝ, 0 ≤ M ∧ 0 ≤ Λ ∧
      (∀ x y, aronsonTailJK β α ψ κ ρ x y ≤ M) ∧
      (∀ x, 0 ≤ tailJumpRate β α ψ κ ρ x ∧ tailJumpRate β α ψ κ ρ x ≤ Λ) ∧
      (∀ x, Integrable (fun y ↦ aronsonTailJK β α ψ κ ρ x y) volume) := by
  obtain ⟨L₃, L₄, r₀, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  let M : ℝ := L₃ * stableLikeRadialProfile β d α ψ ρ
  let Λ : ℝ := L₃ * ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
    (ρ ^ (-α) / α))
  have hM : 0 ≤ M := mul_nonneg hκ.L₃_pos.le
    (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ρ)
  have hΛ : 0 ≤ Λ := by
    have hr := Real.rpow_nonneg hρ.le (-α)
    have hα := hadm.alpha_pos.le
    positivity [hκ.L₃_pos.le]
  refine ⟨M, Λ, hM, hΛ,
    fun x y ↦ tailJumpKernel_le_sup hadm.alpha_pos.le hadm.hasTemperingProfile hκ hρ x y,
    fun x ↦ ⟨(integrable_tailJumpKernel_and_rate_le hadm hκ hρ x).2.1,
      (integrable_tailJumpKernel_and_rate_le hadm hκ hρ x).2.2⟩,
    fun x ↦ (integrable_tailJumpKernel_and_rate_le hadm hκ hρ x).1⟩

/-- Joint integrability of $(x, y) \mapsto J^\rho(x, y) g(y)$ for $g \in L^1(\mathbb{R}^d)$,
$g \ge 0$. -/
lemma integrable_prod_tailJumpKernel_mul_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g volume)
    (hg_nn : ∀ y, 0 ≤ g y) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      aronsonTailJK β α ψ κ ρ q.1 q.2 * g q.2) (volume.prod volume) := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨_, Λ, _, _, _, hrate, hint_y⟩ := exists_tailJump_bounds hadm hρ
  have hsm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        aronsonTailJK β α ψ κ ρ q.1 q.2 * g q.2) (volume.prod volume) :=
    (measurable_uncurry_tailJumpKernel hψ hκ_has ρ).aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [integrable_prod_iff' hsm]
  constructor
  · refine ae_of_all _ fun y ↦ ?_
    have hsym : (fun x ↦ aronsonTailJK β α ψ κ ρ x y * g y) =
        fun x ↦ aronsonTailJK β α ψ κ ρ y x * g y :=
      funext fun x ↦ by rw [aronsonTailJK_symm hκ_has.symm]
    rw [hsym]
    exact (hint_y y).mul_const (g y)
  · have heq : (fun y ↦ ∫ x, ‖aronsonTailJK β α ψ κ ρ x y * g y‖) =
        fun y ↦ tailJumpRate β α ψ κ ρ y * g y := by
      ext y
      have hpt : ∀ x, ‖aronsonTailJK β α ψ κ ρ x y * g y‖ =
          aronsonTailJK β α ψ κ ρ y x * g y := fun x ↦ by
        rw [aronsonTailJK_symm hκ_has.symm,
          Real.norm_of_nonneg (mul_nonneg (aronsonTailJK_nonneg hψ hκ_has ρ y x) (hg_nn y))]
      simp_rw [hpt, integral_mul_const]
      rfl
    rw [heq]
    refine (hg.const_mul Λ).mono'
      ((measurable_tailJumpRate hψ hκ_has ρ).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hrate y).1 (hg_nn y))]
    exact mul_le_mul_of_nonneg_right (hrate y).2 (hg_nn y)

/-- Pointwise integral operator $(K_\rho f)(x) = \int J^\rho(x, y) f(y)\,dy$. -/
noncomputable def tailKernelApply (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, aronsonTailJK β α ψ κ ρ x y * f y

/-- Evaluation formula for `tailKernelApply`. -/
lemma tailKernelApply_apply (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tailKernelApply β α ψ κ ρ f x = ∫ y, aronsonTailJK β α ψ κ ρ x y * f y := rfl

lemma integrable_tailJumpKernel_mul_of_memLp (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ aronsonTailJK β α ψ κ ρ x y * f y) volume := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨M, _, _, _, hJ_le, _, hint_y⟩ := exists_tailJump_bounds hadm hρ
  have hJ_m : Measurable (aronsonTailJK β α ψ κ ρ x) :=
    (measurable_uncurry_tailJumpKernel hψ hκ_has ρ).of_uncurry_left
  have hJ_L2 : MemLp (fun y ↦ aronsonTailJK β α ψ κ ρ x y) 2 volume := by
    rw [memLp_two_iff_integrable_sq hJ_m.aestronglyMeasurable]
    refine ((hint_y x).const_mul M).mono' (hJ_m.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hJ_le x y) (aronsonTailJK_nonneg hψ hκ_has ρ x y)
  exact hJ_L2.integrable_mul hf

/-- Schur $L^2$-bound for the pointwise tail kernel operator `tailKernelApply`. -/
lemma memLp_two_tailKernelApply_and_integral_sq_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hrate : ∀ x, tailJumpRate β α ψ κ ρ x ≤ Λ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    MemLp (tailKernelApply β α ψ κ ρ f) 2 volume ∧
      ∫ x, (tailKernelApply β α ψ κ ρ f x) ^ 2 ≤ Λ ^ 2 * ∫ x, (f x) ^ 2 := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨_, _, _, _, _, hrate_nn, hint_y⟩ := exists_tailJump_bounds hadm hρ
  have hprod := integrable_prod_tailJumpKernel_mul_nonneg hadm hρ
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf) (fun y ↦ sq_nonneg (f y))
  have hprod_left := (integrable_prod_iff hprod.aestronglyMeasurable).mp hprod
  have hsm : AEStronglyMeasurable (tailKernelApply β α ψ κ ρ f) volume := by
    have h1 : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          aronsonTailJK β α ψ κ ρ q.1 q.2 * f q.2) (volume.prod volume) :=
      (measurable_uncurry_tailJumpKernel hψ hκ_has ρ).aestronglyMeasurable.mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact h1.integral_prod_right'
  have hpt_ae : ∀ᵐ x, (tailKernelApply β α ψ κ ρ f x) ^ 2 ≤
      Λ * ∫ y, aronsonTailJK β α ψ κ ρ x y * (f y) ^ 2 := by
    filter_upwards [hprod_left.1] with x hx_int
    dsimp only [tailKernelApply]
    have hJx_m : Measurable (aronsonTailJK β α ψ κ ρ x) :=
      (measurable_uncurry_tailJumpKernel hψ hκ_has ρ).of_uncurry_left
    have hsqrt_m : Measurable (fun y ↦ Real.sqrt (aronsonTailJK β α ψ κ ρ x y)) :=
      Real.continuous_sqrt.measurable.comp hJx_m
    have hmem1 : MemLp (fun y ↦ Real.sqrt (aronsonTailJK β α ψ κ ρ x y)) 2 volume := by
      rw [memLp_two_iff_integrable_sq hsqrt_m.aestronglyMeasurable]
      exact (hint_y x).congr (ae_of_all _ fun y ↦ by
        dsimp only; rw [Real.sq_sqrt (aronsonTailJK_nonneg hψ hκ_has ρ x y)])
    have hmul_sm : AEStronglyMeasurable
        (fun y ↦ Real.sqrt (aronsonTailJK β α ψ κ ρ x y) * f y) volume :=
      hsqrt_m.aestronglyMeasurable.mul hf.aestronglyMeasurable
    have hmem2 :
        MemLp (fun y ↦ Real.sqrt (aronsonTailJK β α ψ κ ρ x y) * f y) 2 volume := by
      rw [memLp_two_iff_integrable_sq hmul_sm]
      exact hx_int.congr (ae_of_all _ fun y ↦ by
        dsimp only; rw [mul_pow, Real.sq_sqrt (aronsonTailJK_nonneg hψ hκ_has ρ x y)])
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem1 hmem2
    have hlhs : (fun y ↦ Real.sqrt (aronsonTailJK β α ψ κ ρ x y) *
        (Real.sqrt (aronsonTailJK β α ψ κ ρ x y) * f y)) =
        fun y ↦ aronsonTailJK β α ψ κ ρ x y * f y := by
      ext y; rw [← mul_assoc, Real.mul_self_sqrt (aronsonTailJK_nonneg hψ hκ_has ρ x y)]
    have hr1 : (fun y ↦ (Real.sqrt (aronsonTailJK β α ψ κ ρ x y)) ^ 2) =
        fun y ↦ aronsonTailJK β α ψ κ ρ x y := by
      ext y; exact Real.sq_sqrt (aronsonTailJK_nonneg hψ hκ_has ρ x y)
    have hr2 : (fun y ↦ (Real.sqrt (aronsonTailJK β α ψ κ ρ x y) * f y) ^ 2) =
        fun y ↦ aronsonTailJK β α ψ κ ρ x y * (f y) ^ 2 := by
      ext y; rw [mul_pow, Real.sq_sqrt (aronsonTailJK_nonneg hψ hκ_has ρ x y)]
    rw [hlhs, hr1, hr2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (hrate x)
      (integral_nonneg fun y ↦
        mul_nonneg (aronsonTailJK_nonneg hψ hκ_has ρ x y) (sq_nonneg _)))
  have hdom_int :
      Integrable (fun x ↦ ∫ y, aronsonTailJK β α ψ κ ρ x y * (f y) ^ 2) volume :=
    hprod_left.2.congr (ae_of_all _ fun x ↦ by
      dsimp only
      have hpt : (fun y ↦ ‖aronsonTailJK β α ψ κ ρ x y * (f y) ^ 2‖) =
          fun y ↦ aronsonTailJK β α ψ κ ρ x y * (f y) ^ 2 := by
        ext y
        rw [Real.norm_of_nonneg
          (mul_nonneg (aronsonTailJK_nonneg hψ hκ_has ρ x y) (sq_nonneg _))]
      rw [hpt])
  have hsq_int : Integrable (fun x ↦ (tailKernelApply β α ψ κ ρ f x) ^ 2) volume := by
    refine (hdom_int.const_mul Λ).mono' (hsm.pow 2) ?_
    filter_upwards [hpt_ae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨(memLp_two_iff_integrable_sq hsm).mpr hsq_int, ?_⟩
  have hswap : ∫ x, ∫ y, aronsonTailJK β α ψ κ ρ x y * (f y) ^ 2 =
      ∫ y, tailJumpRate β α ψ κ ρ y * (f y) ^ 2 := by
    rw [integral_integral_swap hprod]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hsym : (fun x ↦ aronsonTailJK β α ψ κ ρ x y * (f y) ^ 2) =
        fun x ↦ aronsonTailJK β α ψ κ ρ y x * (f y) ^ 2 :=
      funext fun x ↦ by rw [aronsonTailJK_symm hκ_has.symm]
    dsimp only
    rw [hsym, integral_mul_const]
    rfl
  calc ∫ x, (tailKernelApply β α ψ κ ρ f x) ^ 2
      ≤ ∫ x, Λ * ∫ y, aronsonTailJK β α ψ κ ρ x y * (f y) ^ 2 :=
        integral_mono_ae hsq_int (hdom_int.const_mul Λ) hpt_ae
    _ = Λ * ∫ y, tailJumpRate β α ψ κ ρ y * (f y) ^ 2 := by
        rw [integral_const_mul, hswap]
    _ ≤ Λ * ∫ y, Λ * (f y) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hΛ
        have hint_lhs :
            Integrable (fun y ↦ tailJumpRate β α ψ κ ρ y * (f y) ^ 2) volume := by
          refine (((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).const_mul Λ).mono'
            ((measurable_tailJumpRate hψ hκ_has ρ).aestronglyMeasurable.mul
              (hf.aestronglyMeasurable.pow 2))
            (ae_of_all _ fun y ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (hrate_nn y).1 (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hrate y) (sq_nonneg _)
        exact integral_mono hint_lhs
          (((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).const_mul Λ)
          (fun y ↦ mul_le_mul_of_nonneg_right (hrate y) (sq_nonneg _))
    _ = Λ ^ 2 * ∫ x, (f x) ^ 2 := by rw [integral_const_mul]; ring

lemma memLp_tailMulApply (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun x ↦ tailJumpRate β α ψ κ ρ x * u x) 2 volume := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨_, Λ, _, hΛ, _, hrate, _⟩ := exists_tailJump_bounds hadm hρ
  have hu := Lp.memLp u
  have hsm : AEStronglyMeasurable (fun x ↦ tailJumpRate β α ψ κ ρ x * u x) volume :=
    (measurable_tailJumpRate hψ hκ_has ρ).aestronglyMeasurable.mul hu.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hsm]
  refine (((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu).const_mul (Λ ^ 2)).mono'
    (hsm.pow 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq' (by linarith [(hrate x).1, hΛ]) (hrate x).2) (sq_nonneg _)

/-- Bounded symmetric multiplication operator $(C_\rho u)(x) = c_\rho(x) u(x)$ on
$L^2(\mathbb{R}^d)$. -/
noncomputable def tailMulOp (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  let hbdd := exists_tailJump_bounds hadm hρ
  let Λ : ℝ := Classical.choose (Classical.choose_spec hbdd)
  have hΛ_spec := Classical.choose_spec (Classical.choose_spec hbdd)
  have hΛ : 0 ≤ Λ := hΛ_spec.2.1
  have hrate :
      ∀ x, 0 ≤ tailJumpRate β α ψ κ ρ x ∧ tailJumpRate β α ψ κ ρ x ≤ Λ :=
    hΛ_spec.2.2.2.1
  let L : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    { toFun := fun u ↦ (memLp_tailMulApply hadm hρ u).toLp
        (fun x ↦ tailJumpRate β α ψ κ ρ x * u x)
      map_add' := fun u v ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_tailMulApply hadm hρ (u + v)),
          MemLp.coeFn_toLp (memLp_tailMulApply hadm hρ u),
          MemLp.coeFn_toLp (memLp_tailMulApply hadm hρ v), Lp.coeFn_add u v,
          Lp.coeFn_add ((memLp_tailMulApply hadm hρ u).toLp _)
            ((memLp_tailMulApply hadm hρ v).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_tailMulApply hadm hρ (c • u)),
          MemLp.coeFn_toLp (memLp_tailMulApply hadm hρ u),
          Lp.coeFn_smul c u, Lp.coeFn_smul c ((memLp_tailMulApply hadm hρ u).toLp _)]
          with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
        ring }
  L.mkContinuous Λ fun u ↦ by
    have hsq : ‖L u‖ ^ 2 ≤ (Λ * ‖u‖) ^ 2 := by
      rw [L2_norm_sq_eq_integral, mul_pow, L2_norm_sq_eq_integral, ← integral_const_mul]
      have h1 : ∫ x, ((L u) x) ^ 2 = ∫ x, (tailJumpRate β α ψ κ ρ x * u x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_tailMulApply hadm hρ u)] with x hx
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hx]
      rw [h1]
      have hu := Lp.memLp u
      exact integral_mono
        ((memLp_two_iff_integrable_sq
          (memLp_tailMulApply hadm hρ u).aestronglyMeasurable).mp (memLp_tailMulApply hadm hρ u))
        (((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu).const_mul (Λ ^ 2))
        (fun x ↦ by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq' (by linarith [(hrate x).1, hΛ]) (hrate x).2) (sq_nonneg _))
    nlinarith [norm_nonneg (L u), mul_nonneg hΛ (norm_nonneg u)]

lemma coeFn_tailMulOp (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (tailMulOp hadm hρ u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ tailJumpRate β α ψ κ ρ x * u x := by
  dsimp only [tailMulOp, LinearMap.mkContinuous_apply]
  exact MemLp.coeFn_toLp (memLp_tailMulApply hadm hρ u)

lemma inner_tailMulOp (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪u, tailMulOp hadm hρ v⟫ = ∫ x, tailJumpRate β α ψ κ ρ x * (u x * v x) := by
  rw [L2_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tailMulOp hadm hρ v] with x hx
  rw [hx]; ring

lemma tailMulOp_symm (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪tailMulOp hadm hρ u, v⟫ = ⟪u, tailMulOp hadm hρ v⟫ := by
  rw [real_inner_comm, inner_tailMulOp, inner_tailMulOp]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

lemma inner_tailMulOp_self_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ}
    (hρ : 0 < ρ) (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    0 ≤ ⟪u, tailMulOp hadm hρ u⟫ := by
  rw [inner_tailMulOp]
  obtain ⟨_, _, _, _, _, hrate, _⟩ := exists_tailJump_bounds hadm hρ
  exact integral_nonneg fun x ↦ mul_nonneg (hrate x).1 (mul_self_nonneg (u x))

lemma memLp_tailKernelApply (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (tailKernelApply β α ψ κ ρ u) 2 volume := by
  obtain ⟨_, Λ, _, hΛ, _, hrate, _⟩ := exists_tailJump_bounds hadm hρ
  exact (memLp_two_tailKernelApply_and_integral_sq_le hadm hρ hΛ
    (fun x ↦ (hrate x).2) (Lp.memLp u)).1

/-- Bounded symmetric integral operator $(K_\rho u)(x) = \int J^\rho(x, y) u(y)\,dy$ on
$L^2(\mathbb{R}^d)$. -/
noncomputable def tailKernelOp (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  let hbdd := exists_tailJump_bounds hadm hρ
  let Λ : ℝ := Classical.choose (Classical.choose_spec hbdd)
  have hΛ_spec := Classical.choose_spec (Classical.choose_spec hbdd)
  have hΛ : 0 ≤ Λ := hΛ_spec.2.1
  have hrate : ∀ x, tailJumpRate β α ψ κ ρ x ≤ Λ := fun x ↦ (hΛ_spec.2.2.2.1 x).2
  let L : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    { toFun := fun u ↦ (memLp_tailKernelApply hadm hρ u).toLp (tailKernelApply β α ψ κ ρ u)
      map_add' := fun u v ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_tailKernelApply hadm hρ (u + v)),
          MemLp.coeFn_toLp (memLp_tailKernelApply hadm hρ u),
          MemLp.coeFn_toLp (memLp_tailKernelApply hadm hρ v),
          Lp.coeFn_add ((memLp_tailKernelApply hadm hρ u).toLp _)
            ((memLp_tailKernelApply hadm hρ v).toLp _)] with x h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3]
        dsimp only [tailKernelApply]
        rw [← integral_add (integrable_tailJumpKernel_mul_of_memLp hadm hρ (Lp.memLp u) x)
          (integrable_tailJumpKernel_mul_of_memLp hadm hρ (Lp.memLp v) x)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_tailKernelApply hadm hρ (c • u)),
          MemLp.coeFn_toLp (memLp_tailKernelApply hadm hρ u),
          Lp.coeFn_smul c ((memLp_tailKernelApply hadm hρ u).toLp _)] with x h1 h2 h3
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, smul_eq_mul, h2]
        dsimp only [tailKernelApply]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
  L.mkContinuous Λ fun u ↦ by
    have hsq : ‖L u‖ ^ 2 ≤ (Λ * ‖u‖) ^ 2 := by
      rw [L2_norm_sq_eq_integral, mul_pow, L2_norm_sq_eq_integral]
      have h1 : ∫ x, ((L u) x) ^ 2 = ∫ x, (tailKernelApply β α ψ κ ρ u x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_tailKernelApply hadm hρ u)] with x hx
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hx]
      rw [h1]
      exact (memLp_two_tailKernelApply_and_integral_sq_le hadm hρ hΛ hrate (Lp.memLp u)).2
    nlinarith [norm_nonneg (L u), mul_nonneg hΛ (norm_nonneg u)]

lemma coeFn_tailKernelOp (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (tailKernelOp hadm hρ u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      tailKernelApply β α ψ κ ρ u := by
  dsimp only [tailKernelOp, LinearMap.mkContinuous_apply]
  exact MemLp.coeFn_toLp (memLp_tailKernelApply hadm hρ u)

lemma integrable_prod_tailJumpKernel_mul_pair (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.1 * v q.2 * aronsonTailJK β α ψ κ ρ q.1 q.2) (volume.prod volume) := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  have h1 := integrable_prod_tailJumpKernel_mul_nonneg hadm hρ
    ((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu) (fun y ↦ sq_nonneg (u y))
  have h1' : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      aronsonTailJK β α ψ κ ρ q.1 q.2 * (u q.1) ^ 2) (volume.prod volume) := by
    have hsw := h1.swap
    exact hsw.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_def, Prod.swap]
      rw [aronsonTailJK_symm hκ_has.symm])
  have h2 := integrable_prod_tailJumpKernel_mul_nonneg hadm hρ
    ((memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv) (fun y ↦ sq_nonneg (v y))
  have hsm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u q.1 * v q.2 * aronsonTailJK β α ψ κ ρ q.1 q.2) (volume.prod volume) :=
    ((hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
      (measurable_uncurry_tailJumpKernel hψ hκ_has ρ).aestronglyMeasurable
  refine (h1'.add h2).mono' hsm (ae_of_all _ fun q ↦ ?_)
  have hJ := aronsonTailJK_nonneg hψ hκ_has ρ q.1 q.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hJ]
  have habs : |u q.1 * v q.2| ≤ (u q.1) ^ 2 + (v q.2) ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|u q.1| - |v q.2|), sq_abs (u q.1), sq_abs (v q.2)]
  have hle := mul_le_mul_of_nonneg_right habs hJ
  dsimp only [Pi.add_apply]
  linarith

lemma inner_tailKernelOp (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪u, tailKernelOp hadm hρ v⟫ =
      ∫ x, ∫ y, u x * v y * aronsonTailJK β α ψ κ ρ x y := by
  rw [L2_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tailKernelOp hadm hρ v] with x hx
  rw [hx, tailKernelApply, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)

lemma tailKernelOp_symm (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪tailKernelOp hadm hρ u, v⟫ = ⟪u, tailKernelOp hadm hρ v⟫ := by
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  rw [real_inner_comm, inner_tailKernelOp, inner_tailKernelOp]
  rw [integral_integral_swap
    (integrable_prod_tailJumpKernel_mul_pair hadm hρ (Lp.memLp v) (Lp.memLp u))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  dsimp only
  rw [aronsonTailJK_symm hκ_has.symm]; ring

/-- Exact identity
$\frac{1}{2}\,\mathcal{E}_{J^\rho}(u, v) = \langle u, (C_\rho - K_\rho) v \rangle$
for all $u, v \in L^2(\mathbb{R}^d)$. -/
theorem half_tailDirichletForm_eq_inner_sub (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (1 / 2 : ℝ) * tailDirichletForm β α ψ κ ρ u v =
      ⟪hu.toLp u, (tailMulOp hadm hρ - tailKernelOp hadm hρ) (hv.toLp v)⟫ := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  have hprod_xx : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.1 * v q.1 * aronsonTailJK β α ψ κ ρ q.1 q.2) (volume.prod volume) := by
    have h1 := integrable_prod_tailJumpKernel_mul_nonneg hadm hρ
      (hu.integrable_mul hv).abs (fun y ↦ abs_nonneg _)
    have hsw := h1.swap
    have hsm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          u q.1 * v q.1 * aronsonTailJK β α ψ κ ρ q.1 q.2) (volume.prod volume) :=
      ((hu.aestronglyMeasurable.mul hv.aestronglyMeasurable).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        (measurable_uncurry_tailJumpKernel hψ hκ_has ρ).aestronglyMeasurable
    refine hsw.mono' hsm (ae_of_all _ fun q ↦ ?_)
    dsimp only [Function.comp_def, Prod.swap]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (aronsonTailJK_nonneg hψ hκ_has ρ q.1 q.2),
      aronsonTailJK_symm hκ_has.symm, mul_comm]
    exact le_rfl
  have hprod_yy : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.2 * v q.2 * aronsonTailJK β α ψ κ ρ q.1 q.2) (volume.prod volume) :=
    hprod_xx.swap.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_def, Prod.swap]; rw [aronsonTailJK_symm hκ_has.symm])
  have hprod_xy := integrable_prod_tailJumpKernel_mul_pair hadm hρ hu hv
  have hprod_yx : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.2 * v q.1 * aronsonTailJK β α ψ κ ρ q.1 q.2) (volume.prod volume) :=
    (integrable_prod_tailJumpKernel_mul_pair hadm hρ hu hv).swap.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_def, Prod.swap]
      rw [aronsonTailJK_symm hκ_has.symm])
  have hexpand : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (u q.1 - u q.2) * (v q.1 - v q.2) * aronsonTailJK β α ψ κ ρ q.1 q.2 =
        u q.1 * v q.1 * aronsonTailJK β α ψ κ ρ q.1 q.2 +
        u q.2 * v q.2 * aronsonTailJK β α ψ κ ρ q.1 q.2 -
        u q.1 * v q.2 * aronsonTailJK β α ψ κ ρ q.1 q.2 -
        u q.2 * v q.1 * aronsonTailJK β α ψ κ ρ q.1 q.2 := fun q ↦ by ring
  have hprod_all : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) * (v q.1 - v q.2) * aronsonTailJK β α ψ κ ρ q.1 q.2)
      (volume.prod volume) :=
    (((hprod_xx.add hprod_yy).sub hprod_xy).sub hprod_yx).congr
      (ae_of_all _ fun q ↦ (hexpand q).symm)
  have hE_eq : tailDirichletForm β α ψ κ ρ u v =
      (∫ q, u q.1 * v q.1 * aronsonTailJK β α ψ κ ρ q.1 q.2 ∂(volume.prod volume)) +
      (∫ q, u q.2 * v q.2 * aronsonTailJK β α ψ κ ρ q.1 q.2 ∂(volume.prod volume)) -
      (∫ q, u q.1 * v q.2 * aronsonTailJK β α ψ κ ρ q.1 q.2 ∂(volume.prod volume)) -
      (∫ q, u q.2 * v q.1 * aronsonTailJK β α ψ κ ρ q.1 q.2 ∂(volume.prod volume)) := by
    dsimp only [tailDirichletForm]
    have h12 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u q.1 * v q.1 * aronsonTailJK β α ψ κ ρ q.1 q.2 +
        u q.2 * v q.2 * aronsonTailJK β α ψ κ ρ q.1 q.2) (volume.prod volume) :=
      hprod_xx.add hprod_yy
    have h123 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u q.1 * v q.1 * aronsonTailJK β α ψ κ ρ q.1 q.2 +
        u q.2 * v q.2 * aronsonTailJK β α ψ κ ρ q.1 q.2 -
        u q.1 * v q.2 * aronsonTailJK β α ψ κ ρ q.1 q.2) (volume.prod volume) :=
      h12.sub hprod_xy
    rw [← integral_prod _ hprod_all, ← integral_add hprod_xx hprod_yy,
      ← integral_sub h12 hprod_xy, ← integral_sub h123 hprod_yx]
    exact integral_congr_ae (ae_of_all (volume.prod volume) hexpand)
  have hI1 : ∫ q, u q.1 * v q.1 * aronsonTailJK β α ψ κ ρ q.1 q.2 ∂(volume.prod volume) =
      ⟪hu.toLp u, tailMulOp hadm hρ (hv.toLp v)⟫ := by
    rw [integral_prod _ hprod_xx, inner_tailMulOp]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hu, MemLp.coeFn_toLp hv] with x hx hy
    rw [hx, hy, integral_const_mul, mul_comm]; rfl
  have hI2 : ∫ q, u q.2 * v q.2 * aronsonTailJK β α ψ κ ρ q.1 q.2 ∂(volume.prod volume) =
      ⟪hu.toLp u, tailMulOp hadm hρ (hv.toLp v)⟫ := by
    rw [integral_prod_symm _ hprod_yy, ← hI1, integral_prod _ hprod_xx]
    refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only
    rw [aronsonTailJK_symm hκ_has.symm]
  have hI3 : ∫ q, u q.1 * v q.2 * aronsonTailJK β α ψ κ ρ q.1 q.2 ∂(volume.prod volume) =
      ⟪hu.toLp u, tailKernelOp hadm hρ (hv.toLp v)⟫ := by
    rw [integral_prod _ hprod_xy, inner_tailKernelOp]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hu] with x hx
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hv] with y hy
    rw [hx, hy]
  have hI4 : ∫ q, u q.2 * v q.1 * aronsonTailJK β α ψ κ ρ q.1 q.2 ∂(volume.prod volume) =
      ⟪hu.toLp u, tailKernelOp hadm hρ (hv.toLp v)⟫ := by
    rw [integral_prod_symm _ hprod_yx, ← hI3, integral_prod _ hprod_xy]
    refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only
    rw [aronsonTailJK_symm hκ_has.symm]
  rw [hE_eq, hI1, hI2, hI3, hI4, sub_apply, inner_sub_right]
  ring

/-- Exact splitting $\mathcal{E}_{\mathbb{R}^d}(u, v) = \mathcal{E}_{J_\rho}(u, v) +
\mathcal{E}_{J^\rho}(u, v)$ on $\mathcal{F}(\mathbb{R}^d)$. -/
lemma nonlocalEuclideanDirichletForm_eq_trunc_add_tail (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v =
      truncDirichletForm β α ψ κ ρ u v + tailDirichletForm β α ψ κ ρ u v := by
  have hint_full : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (volume.prod volume) := by
    have h := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψ hκ hu hv
    simpa only [univ_prod_univ, integrableOn_univ] using h
  have hsm_uv : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u q.2) * (v q.1 - v q.2)) (volume.prod volume) :=
    (((hu.1.comp measurable_fst).sub (hu.1.comp measurable_snd)).mul
      ((hv.1.comp measurable_fst).sub (hv.1.comp measurable_snd))).aestronglyMeasurable
  have hint_tr : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) * (v q.1 - v q.2) * aronsonTruncJK β α ψ κ ρ q.1 q.2)
      (volume.prod volume) := by
    refine hint_full.norm.mono'
      (hsm_uv.mul (measurable_uncurry_truncJumpKernel hψ hκ ρ).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (aronsonTruncJK_nonneg hψ hκ ρ q.1 q.2),
      abs_of_nonneg (stableLikeJumpKernel_nonneg hψ hκ q.1 q.2)]
    exact mul_le_mul_of_nonneg_left (truncJumpKernel_le hψ hκ ρ q.1 q.2) (by positivity)
  have hint_ta : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) * (v q.1 - v q.2) * aronsonTailJK β α ψ κ ρ q.1 q.2)
      (volume.prod volume) := by
    refine hint_full.norm.mono'
      (hsm_uv.mul (measurable_uncurry_tailJumpKernel hψ hκ ρ).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (aronsonTailJK_nonneg hψ hκ ρ q.1 q.2),
      abs_of_nonneg (stableLikeJumpKernel_nonneg hψ hκ q.1 q.2)]
    exact mul_le_mul_of_nonneg_left (tailJumpKernel_le hψ hκ ρ q.1 q.2) (by positivity)
  rw [nonlocalEuclideanDirichletForm_eq_integral_prod hψ hκ hu hv, univ_prod_univ,
    setIntegral_univ]
  dsimp only [truncDirichletForm, tailDirichletForm]
  rw [← integral_prod _ hint_tr, ← integral_prod _ hint_ta, ← integral_add hint_tr hint_ta]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only
  rw [← mul_add, truncJumpKernel_add_tailJumpKernel]

lemma truncDirichletForm_self_nonneg (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ truncDirichletForm β α ψ κ ρ u u :=
  integral_nonneg fun x ↦ integral_nonneg fun y ↦
    mul_nonneg (mul_self_nonneg _) (aronsonTruncJK_nonneg hψ hκ ρ x y)

end TruncatedAndTailKernels

/-! ### 2. Truncated Semigroup $Q_\rho$ and Killed Truncated Semigroup $S_\rho$ -/

section TruncatedAndKilledSemigroups

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma tailDiff_symm (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (x y : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪(tailMulOp hadm hρ - tailKernelOp hadm hρ) x, y⟫ =
      ⟪x, (tailMulOp hadm hρ - tailKernelOp hadm hρ) y⟫ := by
  simp only [sub_apply, inner_sub_left, inner_sub_right, tailMulOp_symm, tailKernelOp_symm]

lemma negTailKernel_symm (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (x y : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪(-tailKernelOp hadm hρ) x, y⟫ = ⟪x, (-tailKernelOp hadm hρ) y⟫ := by
  simp only [neg_apply, inner_neg_left, inner_neg_right, tailKernelOp_symm]

lemma inner_tailDiff_le_form (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {ρ : ℝ}
    (hρ : 0 < ρ) {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ (jumpContractionSemigroup hsys).formDomain) :
    ⟪u, (tailMulOp hsys.admissible hρ - tailKernelOp hsys.admissible hρ) u⟫ ≤
      (jumpContractionSemigroup hsys).form u := by
  obtain ⟨w, hw_L2, hw_dom, hw_ae, hw_form⟩ :=
    hsys.exists_mem_dirichletDomain_of_mem_formDomain hu
  have hu_eq : u = hw_L2.toLp w :=
    Lp.ext (hw_ae.symm.trans (MemLp.coeFn_toLp hw_L2).symm)
  rw [hw_form, nonlocalEuclideanDirichletForm_eq_trunc_add_tail hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff ρ hw_dom hw_dom, mul_add, hu_eq,
    half_tailDirichletForm_eq_inner_sub hsys.admissible hρ hw_L2 hw_L2]
  linarith [truncDirichletForm_self_nonneg hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff ρ w]

lemma inner_neg_tailKernelOp_le_form (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ (jumpContractionSemigroup hsys).formDomain) :
    ⟪u, (-tailKernelOp hsys.admissible hρ) u⟫ ≤ (jumpContractionSemigroup hsys).form u := by
  have h1 := inner_tailDiff_le_form hsys hρ hu
  rw [sub_apply, inner_sub_right] at h1
  rw [neg_apply, inner_neg_right]
  linarith [inner_tailMulOp_self_nonneg hsys.admissible hρ u]

/-- Truncated jump semigroup $Q_\rho := P^{C_\rho - K_\rho}$ on $L^2(\mathbb{R}^d)$ with Dirichlet
form $\frac{1}{2}\,\mathcal{E}_{J_\rho}$. -/
noncomputable def truncSemigroup (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) :
    SymmetricContractionSemigroup (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  perturbedSemigroup (jumpContractionSemigroup hsys)
    (tailDiff_symm hsys.admissible hρ) (inner_tailDiff_le_form hsys hρ)

/-- Killed truncated jump semigroup $S_\rho := P^{-K_\rho}$ on $L^2(\mathbb{R}^d)$ with Dirichlet
form $\frac{1}{2}\,\mathcal{E}_{J_\rho}(u, v) + \langle u, C_\rho v \rangle$. -/
noncomputable def killedTruncSemigroup (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) :
    SymmetricContractionSemigroup (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  perturbedSemigroup (jumpContractionSemigroup hsys)
    (negTailKernel_symm hsys.admissible hρ) (inner_neg_tailKernelOp_le_form hsys hρ)

lemma truncSemigroup_formDomain_eq (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    u ∈ (truncSemigroup hsys hρ).formDomain ↔
      u ∈ (jumpContractionSemigroup hsys).formDomain :=
  (perturbedSemigroup_form_ident (jumpContractionSemigroup hsys)
    (tailDiff_symm hsys.admissible hρ) (inner_tailDiff_le_form hsys hρ)).1 u

lemma killedTruncSemigroup_formDomain_eq (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    u ∈ (killedTruncSemigroup hsys hρ).formDomain ↔
      u ∈ (jumpContractionSemigroup hsys).formDomain :=
  (perturbedSemigroup_form_ident (jumpContractionSemigroup hsys)
    (negTailKernel_symm hsys.admissible hρ) (inner_neg_tailKernelOp_le_form hsys hρ)).1 u

theorem truncSemigroup_bilinearForm_eq (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_L2 : MemLp u 2 volume) (hv_L2 : MemLp v 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    (truncSemigroup hsys hρ).bilinearForm (hu_L2.toLp u) (hv_L2.toLp v) =
      (1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ u v := by
  have hu_P := (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hu_L2 hu_dom).1
  have hv_P := (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hv_L2 hv_dom).1
  have hid := (perturbedSemigroup_form_ident (jumpContractionSemigroup hsys)
    (tailDiff_symm hsys.admissible hρ) (inner_tailDiff_le_form hsys hρ)).2.2 hu_P hv_P
  change (truncSemigroup hsys hρ).bilinearForm (hu_L2.toLp u) (hv_L2.toLp v) = _ at hid
  rw [hid, hsys.bilinearForm_eq_of_mem_dirichletDomain hu_L2 hv_L2 hu_dom hv_dom,
    nonlocalEuclideanDirichletForm_eq_trunc_add_tail hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff ρ hu_dom hv_dom,
    mul_add, half_tailDirichletForm_eq_inner_sub hsys.admissible hρ hu_L2 hv_L2]
  ring

theorem killedTruncSemigroup_bilinearForm_eq (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_L2 : MemLp u 2 volume) (hv_L2 : MemLp v 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv_dom : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    (killedTruncSemigroup hsys hρ).bilinearForm (hu_L2.toLp u) (hv_L2.toLp v) =
      (1 / 2 : ℝ) * truncDirichletForm β α ψ κ ρ u v +
        ⟪hu_L2.toLp u, tailMulOp hsys.admissible hρ (hv_L2.toLp v)⟫ := by
  have hu_P := (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hu_L2 hu_dom).1
  have hv_P := (hsys.mem_formDomain_and_form_eq_of_mem_dirichletDomain hv_L2 hv_dom).1
  have hid := (perturbedSemigroup_form_ident (jumpContractionSemigroup hsys)
    (negTailKernel_symm hsys.admissible hρ)
    (inner_neg_tailKernelOp_le_form hsys hρ)).2.2 hu_P hv_P
  change (killedTruncSemigroup hsys hρ).bilinearForm (hu_L2.toLp u) (hv_L2.toLp v) = _ at hid
  have hsub := half_tailDirichletForm_eq_inner_sub hsys.admissible hρ hu_L2 hv_L2
  rw [sub_apply, inner_sub_right] at hsub
  rw [hid, hsys.bilinearForm_eq_of_mem_dirichletDomain hu_L2 hv_L2 hu_dom hv_dom,
    nonlocalEuclideanDirichletForm_eq_trunc_add_tail hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff ρ hu_dom hv_dom,
    mul_add, hsub, neg_apply, inner_neg_right]
  ring

end TruncatedAndKilledSemigroups

end ProbabilityTheory
