module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpDirichletFatou
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpUltracontractivity

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Steklov Averages, Radial Cutoffs, and Regularity of Killed Jump Heat Kernels

Constructs the time-averaged Steklov heat kernel
$$u_h(t, x) := h^{-1} \int_t^{t+h} p_D(D, s_0 + s, x_*, x)\,ds$$
for a symmetric pure-jump Hunt heat kernel family $(p, p_D)$, with radial Lipschitz cutoffs,
sup-convolution upper approximations, Dirichlet-domain extension, semigroup identity, regularity,
and time integration by parts.

## Main declarations

* `ProbabilityTheory.jphRadialCut`: radial piecewise-linear Lipschitz cutoff equal to $1$ on
  $\overline{B(x_0, r_1)}$ and vanishing outside $B(x_0, r_2)$.
* `ProbabilityTheory.exists_lipschitz_upper_approx`: uniform Lipschitz upper approximation via
  sup-convolution.
* `ProbabilityTheory.mem_dirichletDomain_univ_of_compactSupport_subset`: extension of compactly
  supported elements of $\mathcal{F}(D)$ to $\mathcal{F}(\mathbb{R}^d)$.
* `ProbabilityTheory.integrable_separated_mul_jumpKernel`: integrability of separated products
  against the jump kernel $J(x, y)$.
* `ProbabilityTheory.steklovHeatKernel`, `ProbabilityTheory.steklovTimeDeriv`: Steklov average of
  $p_D(D, s_0 + \cdot, x_*, \cdot)$ and its exact time derivative.
* `ProbabilityTheory.killedSemigroup_steklovHeatKernel`: semigroup identity
  $P^D_\delta(u_h(t)) = u_h(t + \delta)$.
* `ProbabilityTheory.steklovHeatKernel_mem_dirichletDomain`: membership $u_h(t) \in \mathcal{F}(D)$.
* `ProbabilityTheory.steklov_time_ibp`: pointwise time integration-by-parts identity for smooth
  compositions $t \mapsto \chi(t)\,G(u_h(t, x) + \varepsilon)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Radial Cutoffs, Sup-Convolution Approximation, and Domain Extension -/

section CutoffAndExtension

/-- Radial piecewise-linear cutoff equal to $1$ on $\overline{B(x_0, r_1)}$ and $0$ outside
$B(x_0, r_2)$ for $r_1 < r_2$. -/
noncomputable def jphRadialCut {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (min 1 ((r₂ - ‖x - x₀‖) / (r₂ - r₁)))

lemma radialCutoff_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    jphRadialCut x₀ r₁ r₂ x = max 0 (min 1 ((r₂ - ‖x - x₀‖) / (r₂ - r₁))) := rfl

lemma radialCutoff_bounds {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ jphRadialCut x₀ r₁ r₂ x ∧ jphRadialCut x₀ r₁ r₂ x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma radialCutoff_eq_one {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ} (h : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x - x₀‖ ≤ r₁) :
    jphRadialCut x₀ r₁ r₂ x = 1 := by
  dsimp only [jphRadialCut]
  have hge : 1 ≤ (r₂ - ‖x - x₀‖) / (r₂ - r₁) := (one_le_div (sub_pos.mpr h)).mpr (by linarith)
  rw [min_eq_left hge, max_eq_right zero_le_one]

@[simp]
lemma radialCutoff_self {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    jphRadialCut x₀ r₁ r₂ x₀ = 1 :=
  radialCutoff_eq_one h (by simpa only [sub_self, norm_zero] using hr₁)

lemma radialCutoff_eq_zero {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ} (h : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : r₂ ≤ ‖x - x₀‖) :
    jphRadialCut x₀ r₁ r₂ x = 0 := by
  dsimp only [jphRadialCut]
  have hle : (r₂ - ‖x - x₀‖) / (r₂ - r₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
    (sub_pos.mpr h).le
  rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]

lemma lipschitzWith_radialCutoff {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (h : r₁ < r₂) :
    LipschitzWith ⟨(r₂ - r₁)⁻¹, inv_nonneg.mpr (sub_pos.mpr h).le⟩ (jphRadialCut x₀ r₁ r₂) := by
  have hd : 0 < r₂ - r₁ := sub_pos.mpr h
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change dist (jphRadialCut x₀ r₁ r₂ x) (jphRadialCut x₀ r₁ r₂ y) ≤ (r₂ - r₁)⁻¹ * dist x y
  dsimp only [jphRadialCut]
  rw [Real.dist_eq]
  have h1 : |max (0 : ℝ) (min 1 ((r₂ - ‖x - x₀‖) / (r₂ - r₁))) -
      max (0 : ℝ) (min 1 ((r₂ - ‖y - x₀‖) / (r₂ - r₁)))| ≤
      |min (1 : ℝ) ((r₂ - ‖x - x₀‖) / (r₂ - r₁)) -
        min (1 : ℝ) ((r₂ - ‖y - x₀‖) / (r₂ - r₁))| :=
    (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
  have h2 : |min (1 : ℝ) ((r₂ - ‖x - x₀‖) / (r₂ - r₁)) -
      min (1 : ℝ) ((r₂ - ‖y - x₀‖) / (r₂ - r₁))| ≤
      |(r₂ - ‖x - x₀‖) / (r₂ - r₁) - (r₂ - ‖y - x₀‖) / (r₂ - r₁)| :=
    (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
  have h3 : |(r₂ - ‖x - x₀‖) / (r₂ - r₁) - (r₂ - ‖y - x₀‖) / (r₂ - r₁)| =
      (r₂ - r₁)⁻¹ * |‖x - x₀‖ - ‖y - x₀‖| := by
    rw [show (r₂ - ‖x - x₀‖) / (r₂ - r₁) - (r₂ - ‖y - x₀‖) / (r₂ - r₁) =
        -((r₂ - r₁)⁻¹ * (‖x - x₀‖ - ‖y - x₀‖)) by field_simp [hd.ne']; ring,
      abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hd)]
  have h4 : |‖x - x₀‖ - ‖y - x₀‖| ≤ dist x y := by
    have := abs_norm_sub_norm_le (x - x₀) (y - x₀)
    rwa [sub_sub_sub_cancel_right, ← dist_eq_norm] at this
  exact (h1.trans h2).trans (h3.trans_le (mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hd.le)))

lemma hasCompactSupport_radialCutoff {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (h : r₁ < r₂) :
    HasCompactSupport (jphRadialCut x₀ r₁ r₂) ∧
      tsupport (jphRadialCut x₀ r₁ r₂) ⊆ Metric.closedBall x₀ r₂ := by
  have hsub : Function.support (jphRadialCut x₀ r₁ r₂) ⊆ Metric.closedBall x₀ r₂ := fun x hx ↦ by
    by_contra hnot
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
    exact hx (radialCutoff_eq_zero h hnot.le)
  exact ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r₂) hsub,
    closure_minimal hsub Metric.isClosed_closedBall⟩

private noncomputable def supConv {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun y ↦ max 0 (ψ y - L * dist x y)) '' Metric.closedBall x₀ r)

lemma exists_lipschitz_upper_approx {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {r r₁ : ℝ}
    (hr : 0 < r) (hr₁ : r < r₁) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_supp : tsupport ψ ⊆ Metric.ball x₀ r) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (L : ℝ≥0) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      LipschitzWith L g ∧ HasCompactSupport g ∧ tsupport g ⊆ Metric.ball x₀ r₁ ∧
        (∀ x, 0 ≤ g x) ∧ (∀ x, ψ x ≤ g x) ∧ (∀ x, g x ≤ ψ x + τ) := by
  have hψ_comp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r)
      ((subset_closure.trans hψ_supp).trans Metric.ball_subset_closedBall)
  have hψ_unif : UniformContinuous ψ := hψ_comp.uniformContinuous_of_continuous hψ_cont
  obtain ⟨M, hM⟩ := hψ_comp.exists_bound_of_continuous hψ_cont
  let M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ_le_M₀ : ∀ x, ψ x ≤ M₀ := fun x ↦
    (le_abs_self (ψ x)).trans ((hM x).trans (le_max_left _ _))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hψ_unif τ hτ
  let r_mid : ℝ := (r + r₁) / 2
  have hr_mid : r < r_mid := by dsimp only [r_mid]; linarith
  have hr_mid1 : r_mid < r₁ := by dsimp only [r_mid]; linarith
  let L₀ : ℝ := max (M₀ / δ) (M₀ / (r_mid - r)) + 1
  have hL₀_pos : 0 < L₀ := by
    have : 0 ≤ max (M₀ / δ) (M₀ / (r_mid - r)) :=
      le_max_of_le_left (div_nonneg hM₀_pos.le hδ_pos.le)
    dsimp only [L₀]; linarith
  let L : ℝ≥0 := ⟨L₀, hL₀_pos.le⟩
  let g := supConv x₀ r ψ L₀
  have hne : ∀ x, ((fun y ↦ max 0 (ψ y - L₀ * dist x y)) '' Metric.closedBall x₀ r).Nonempty :=
    fun x ↦ ⟨max 0 (ψ x₀ - L₀ * dist x x₀), x₀, Metric.mem_closedBall_self hr.le, rfl⟩
  have hbdd : ∀ x, BddAbove ((fun y ↦ max 0 (ψ y - L₀ * dist x y)) '' Metric.closedBall x₀ r) :=
    fun x ↦ ⟨M₀, by
      rintro _ ⟨y, _, rfl⟩
      refine max_le hM₀_pos.le ?_
      have : 0 ≤ L₀ * dist x y := mul_nonneg hL₀_pos.le dist_nonneg
      linarith [hψ_le_M₀ y]⟩
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
    (le_max_left 0 _).trans (le_csSup (hbdd x) ⟨x₀, Metric.mem_closedBall_self hr.le, rfl⟩)
  have hψ_le_g : ∀ x, ψ x ≤ g x := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall x₀ r
    · have heq : max 0 (ψ x - L₀ * dist x x) = ψ x := by
        rw [dist_self, mul_zero, sub_zero, max_eq_right (hψ_nn x)]
      rw [← heq]
      exact le_csSup (hbdd x) ⟨x, hx, rfl⟩
    · have hnot : x ∉ tsupport ψ := fun hm ↦ hx (Metric.ball_subset_closedBall (hψ_supp hm))
      rw [image_eq_zero_of_notMem_tsupport hnot]
      exact hg_nn x
  have hg_le : ∀ x, g x ≤ ψ x + τ := fun x ↦ by
    refine csSup_le (hne x) ?_
    rintro _ ⟨y, _, rfl⟩
    refine max_le (by linarith [hψ_nn x]) ?_
    by_cases hxy : dist x y < δ
    · have hclose := hδ hxy
      rw [Real.dist_eq] at hclose
      have : 0 ≤ L₀ * dist x y := mul_nonneg hL₀_pos.le dist_nonneg
      linarith [(abs_sub_le_iff.mp hclose.le).2]
    · push Not at hxy
      have hLge : M₀ / δ ≤ L₀ := by
        have := le_max_left (M₀ / δ) (M₀ / (r_mid - r))
        dsimp only [L₀]; linarith
      have hprod : M₀ ≤ L₀ * dist x y := by
        calc M₀ = (M₀ / δ) * δ := by field_simp [hδ_pos.ne']
          _ ≤ L₀ * dist x y := mul_le_mul hLge hxy hδ_pos.le hL₀_pos.le
      linarith [hψ_le_M₀ y, hψ_nn x]
  have hg_lip : LipschitzWith L g := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    change dist (g x₁) (g x₂) ≤ L₀ * dist x₁ x₂
    rw [Real.dist_eq]
    have hstep : ∀ a b, g a ≤ g b + L₀ * dist a b := fun a b ↦ by
      refine csSup_le (hne a) ?_
      rintro _ ⟨y, hy, rfl⟩
      have htri : dist b y ≤ dist a b + dist a y := by
        rw [dist_comm a b]; exact dist_triangle b a y
      have h1 : max 0 (ψ y - L₀ * dist a y) ≤
          max 0 (ψ y - L₀ * dist b y) + L₀ * dist a b := by
        refine max_le (add_nonneg (le_max_left _ _) (mul_nonneg hL₀_pos.le dist_nonneg)) ?_
        have h2 : L₀ * dist b y ≤ L₀ * dist a b + L₀ * dist a y := by
          have := mul_le_mul_of_nonneg_left htri hL₀_pos.le; linarith
        linarith [le_max_right (0 : ℝ) (ψ y - L₀ * dist b y)]
      have h3 : max 0 (ψ y - L₀ * dist b y) ≤ g b := le_csSup (hbdd b) ⟨y, hy, rfl⟩
      linarith
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hstep x₁ x₂], by rw [dist_comm] at *; linarith [hstep x₂ x₁]⟩
  have hg_supp_sub : Function.support g ⊆ Metric.closedBall x₀ r_mid := fun x hx ↦ by
    by_contra hnot
    refine hx (le_antisymm ?_ (hg_nn x))
    rw [Metric.mem_closedBall, not_le] at hnot
    refine csSup_le (hne x) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall] at hy
    have hxy : r_mid - r ≤ dist x y := by
      have htri := dist_triangle x y x₀
      linarith
    have hLge : M₀ / (r_mid - r) ≤ L₀ := by
      have := le_max_right (M₀ / δ) (M₀ / (r_mid - r))
      dsimp only [L₀]; linarith
    have hprod : M₀ ≤ L₀ * dist x y := by
      calc M₀ = (M₀ / (r_mid - r)) * (r_mid - r) := by field_simp [(sub_pos.mpr hr_mid).ne']
        _ ≤ L₀ * dist x y := mul_le_mul hLge hxy (sub_pos.mpr hr_mid).le hL₀_pos.le
    exact max_le le_rfl (by linarith [hψ_le_M₀ y])
  refine ⟨L, g, hg_lip,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r_mid) hg_supp_sub,
    (closure_minimal hg_supp_sub Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball hr_mid1),
    hg_nn, hψ_le_g, hg_le⟩

/-- Any function $f \in \mathcal{F}(D) \cap L^2(\mathbb{R}^d)$ vanishing outside $B(x_0, r) \subset
B(x_0, R) \subseteq D$ belongs to the whole-space Dirichlet domain $\mathcal{F}(\mathbb{R}^d)$. -/
theorem mem_dirichletDomain_univ_of_compactSupport_subset {d : ℕ} {β : ℝ≥0∞} {α : ℝ}
    {ψ : ℝ → ℝ} {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r R : ℝ} (hrR : r < R) (hball : Metric.ball x₀ R ⊆ D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_dom : f ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hf_zero : ∀ x, x ∉ Metric.ball x₀ r → f x = 0)
    (hf2 : Integrable (fun x ↦ f x ^ 2) volume) :
    f ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  have hψ := hadm.hasTemperingProfile
  have hκ := hadm.hasEllipticHolderJumpCoeff
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hψ hκ
  have hJ_nn := stableLikeJumpKernel_nonneg hψ hκ
  have hJ_symm : ∀ x y, stableLikeJumpKernel β α ψ κ x y = stableLikeJumpKernel β α ψ κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hκ.symm x y
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_jump_tail_integral_bound hadm
  refine ⟨hf_dom.1, ?_⟩
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (f q.1 - f q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
  have hg_meas : Measurable g :=
    (((hf_dom.1.comp measurable_fst).sub (hf_dom.1.comp measurable_snd)).pow_const 2).mul hJ_meas
  have hg_nn : ∀ q, 0 ≤ g q := fun q ↦ mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2)
  have hDC : IntegrableOn g (D ×ˢ Dᶜ) (volume.prod volume) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q ↦ hg_nn q)]
    rw [← Measure.prod_restrict,
      lintegral_prod (fun q ↦ ENNReal.ofReal (g q))
        (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable]
    have houter : ∀ x ∈ D, ∫⁻ y in Dᶜ, ENNReal.ofReal (g (x, y)) ≤
        ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (C_tail / stableLikeScale β α (R - r)) := by
      intro x _
      by_cases hxr : x ∈ Metric.ball x₀ r
      · have hsub : Dᶜ ⊆ (Metric.ball x (R - r))ᶜ := fun y hy hmem ↦ by
          apply hy; apply hball
          rw [Metric.mem_ball] at hxr hmem ⊢
          linarith [dist_triangle y x x₀]
        have hfx : ∀ y ∈ Dᶜ, g (x, y) = f x ^ 2 * stableLikeJumpKernel β α ψ κ x y := fun y hy ↦ by
          have hyr : y ∉ Metric.ball x₀ r := fun hmem ↦
            hy (hball (Metric.ball_subset_ball hrR.le hmem))
          dsimp only [g]; rw [hf_zero y hyr, sub_zero]
        have hrew : ∫⁻ y in Dᶜ, ENNReal.ofReal (g (x, y)) =
            ∫⁻ y in Dᶜ, ENNReal.ofReal (f x ^ 2) *
              ENNReal.ofReal (stableLikeJumpKernel β α ψ κ x y) := by
          refine setLIntegral_congr_fun hD.measurableSet.compl fun y hy ↦ ?_
          rw [hfx y hy, ENNReal.ofReal_mul (sq_nonneg _)]
        have hJy_m : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (stableLikeJumpKernel β α ψ κ x y)) :=
          ENNReal.measurable_ofReal.comp (hJ_meas.comp (measurable_const.prodMk measurable_id))
        rw [hrew, lintegral_const_mul _ hJy_m]
        refine mul_le_mul_of_nonneg_left ?_ (by simp)
        obtain ⟨ht_int, ht_le⟩ := htail x (sub_pos.mpr hrR)
        calc ∫⁻ y in Dᶜ, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ x y)
            ≤ ∫⁻ y in (Metric.ball x (R - r))ᶜ, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ x y) :=
              lintegral_mono_set hsub
          _ = ENNReal.ofReal (∫ y in (Metric.ball x (R - r))ᶜ,
                stableLikeJumpKernel β α ψ κ x y) :=
              (ofReal_integral_eq_lintegral_ofReal ht_int (ae_of_all _ fun y ↦ hJ_nn x y)).symm
          _ ≤ ENNReal.ofReal (C_tail / stableLikeScale β α (R - r)) :=
              ENNReal.ofReal_le_ofReal ht_le
      · have hzero : ∀ y ∈ Dᶜ, ENNReal.ofReal (g (x, y)) = 0 := fun y hy ↦ by
          have hyr : y ∉ Metric.ball x₀ r := fun hmem ↦
            hy (hball (Metric.ball_subset_ball hrR.le hmem))
          dsimp only [g]; rw [hf_zero x hxr, hf_zero y hyr, sub_self, zero_pow two_ne_zero,
            zero_mul, ENNReal.ofReal_zero]
        rw [setLIntegral_congr_fun hD.measurableSet.compl hzero, lintegral_zero]
        exact bot_le
    have hfx_m : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (f x ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hf_dom.1.pow_const 2)
    calc ∫⁻ x in D, ∫⁻ y in Dᶜ, ENNReal.ofReal (g (x, y))
        ≤ ∫⁻ x in D, ENNReal.ofReal (f x ^ 2) *
            ENNReal.ofReal (C_tail / stableLikeScale β α (R - r)) :=
          setLIntegral_mono_ae (hfx_m.mul measurable_const).aemeasurable (ae_of_all _ houter)
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x ^ 2) *
            ENNReal.ofReal (C_tail / stableLikeScale β α (R - r)) :=
          setLIntegral_le_lintegral D _
      _ = (∫⁻ x, ENNReal.ofReal (f x ^ 2)) *
            ENNReal.ofReal (C_tail / stableLikeScale β α (R - r)) :=
          lintegral_mul_const _ hfx_m
      _ < ⊤ := ENNReal.mul_lt_top
          (by rw [← ofReal_integral_eq_lintegral_ofReal hf2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
              exact ENNReal.ofReal_lt_top)
          ENNReal.ofReal_lt_top
  have hCD : IntegrableOn g (Dᶜ ×ˢ D) (volume.prod volume) := by
    have hswap : IntegrableOn (g ∘ Prod.swap) (Dᶜ ×ˢ D) (volume.prod volume) := by
      have hmp := Measure.measurePreserving_swap
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      have hpre : Dᶜ ×ˢ D = Prod.swap ⁻¹' (D ×ˢ Dᶜ) := by ext ⟨x, y⟩; simp
      rw [hpre]
      exact (hmp.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding).mpr hDC
    refine hswap.congr_fun (fun q _ ↦ ?_) (hD.measurableSet.compl.prod hD.measurableSet)
    dsimp only [Function.comp_apply, Prod.swap, g]
    rw [hJ_symm q.2 q.1]; ring
  have hCC : IntegrableOn g (Dᶜ ×ˢ Dᶜ) (volume.prod volume) := by
    refine (integrableOn_zero (s := Dᶜ ×ˢ Dᶜ) (μ := volume.prod volume)).congr_fun
      (fun q hq ↦ ?_) (hD.measurableSet.compl.prod hD.measurableSet.compl)
    have h1 : q.1 ∉ Metric.ball x₀ r := fun hm ↦ hq.1 (hball (Metric.ball_subset_ball hrR.le hm))
    have h2 : q.2 ∉ Metric.ball x₀ r := fun hm ↦ hq.2 (hball (Metric.ball_subset_ball hrR.le hm))
    dsimp only [g]; rw [hf_zero q.1 h1, hf_zero q.2 h2, sub_self, zero_pow two_ne_zero, zero_mul]
  have hunion : Set.univ ×ˢ Set.univ = ((D ×ˢ D ∪ D ×ˢ Dᶜ) ∪ (Dᶜ ×ˢ D ∪ Dᶜ ×ˢ Dᶜ)) := by
    ext ⟨x, y⟩; by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;> simp [hx, hy]
  rw [hunion]
  exact (hf_dom.2.union hDC).union (hCD.union hCC)

/-- Integrability of separated off-support product $f(x)\,g(y)\,J(x, y)$ on $\mathbb{R}^d \times
\mathbb{R}^d$ when $f$ is bounded and supported in $B(x_0, r_1)$ while $g$ is bounded and vanishes
on $B(x_0, r_2)$ ($r_1 < r_2$). -/
lemma integrable_separated_mul_jumpKernel {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₁ r₂ Mf Mg : ℝ} (hr₁₂ : r₁ < r₂)
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_bd : ∀ x, |f x| ≤ Mf) (hg_bd : ∀ y, |g y| ≤ Mg)
    (hf_zero : ∀ x, x ∉ Metric.ball x₀ r₁ → f x = 0)
    (hg_zero : ∀ y, y ∈ Metric.ball x₀ r₂ → g y = 0) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f q.1 * g q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C_tail, _, htail⟩ := exists_jump_tail_integral_bound hadm
  have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f q.1 * g q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    ((hf_m.comp measurable_fst).mul (hg_m.comp measurable_snd)).mul hJ_meas
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm,
    lintegral_prod (fun q ↦ ENNReal.ofReal ‖f q.1 * g q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2‖)
      (ENNReal.measurable_ofReal.comp hm.norm).aemeasurable]
  have hrow : ∀ x, ∫⁻ y, ENNReal.ofReal ‖f x * g y * stableLikeJumpKernel β α ψ κ x y‖ ≤
      (Metric.ball x₀ r₁).indicator (fun _ ↦ ENNReal.ofReal (Mf * Mg *
        (C_tail / stableLikeScale β α (r₂ - r₁)))) x := fun x ↦ by
    by_cases hxr : x ∈ Metric.ball x₀ r₁
    · rw [Set.indicator_of_mem hxr]
      obtain ⟨ht_int, ht_le⟩ := htail x (sub_pos.mpr hr₁₂)
      have hpt : ∀ y, ENNReal.ofReal ‖f x * g y * stableLikeJumpKernel β α ψ κ x y‖ ≤
          ((Metric.ball x (r₂ - r₁))ᶜ).indicator (fun y ↦ ENNReal.ofReal (Mf * Mg) *
            ENNReal.ofReal (stableLikeJumpKernel β α ψ κ x y)) y := fun y ↦ by
        by_cases hy : y ∈ (Metric.ball x (r₂ - r₁))ᶜ
        · rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_mul (mul_nonneg hMf hMg)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hJ_nn x y)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hf_bd x) (hg_bd y) (abs_nonneg _) hMf) (hJ_nn x y)
        · rw [Set.indicator_of_notMem hy]
          rw [mem_compl_iff, not_not, Metric.mem_ball] at hy
          rw [Metric.mem_ball] at hxr
          have hy2 : y ∈ Metric.ball x₀ r₂ := by
            rw [Metric.mem_ball]; linarith [dist_triangle y x x₀]
          rw [hg_zero y hy2, mul_zero, zero_mul, norm_zero, ENNReal.ofReal_zero]
      calc ∫⁻ y, ENNReal.ofReal ‖f x * g y * stableLikeJumpKernel β α ψ κ x y‖
          ≤ ∫⁻ y in (Metric.ball x (r₂ - r₁))ᶜ,
              ENNReal.ofReal (Mf * Mg) * ENNReal.ofReal (stableLikeJumpKernel β α ψ κ x y) := by
            rw [← lintegral_indicator Metric.isOpen_ball.measurableSet.compl]
            exact lintegral_mono hpt
        _ = ENNReal.ofReal (Mf * Mg) *
              ∫⁻ y in (Metric.ball x (r₂ - r₁))ᶜ,
                ENNReal.ofReal (stableLikeJumpKernel β α ψ κ x y) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              (hJ_meas.comp (measurable_const.prodMk measurable_id)))
        _ = ENNReal.ofReal (Mf * Mg) *
              ENNReal.ofReal (∫ y in (Metric.ball x (r₂ - r₁))ᶜ,
                stableLikeJumpKernel β α ψ κ x y) := by
            rw [ofReal_integral_eq_lintegral_ofReal ht_int (ae_of_all _ fun y ↦ hJ_nn x y)]
        _ ≤ ENNReal.ofReal (Mf * Mg * (C_tail / stableLikeScale β α (r₂ - r₁))) := by
            rw [ENNReal.ofReal_mul (mul_nonneg hMf hMg)]
            exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ht_le) (by simp)
    · rw [Set.indicator_of_notMem hxr]
      have h0 : ∀ y, ENNReal.ofReal ‖f x * g y * stableLikeJumpKernel β α ψ κ x y‖ = 0 := fun y ↦ by
        rw [hf_zero x hxr, zero_mul, zero_mul, norm_zero, ENNReal.ofReal_zero]
      simp_rw [h0]; simp
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal ‖f x * g y * stableLikeJumpKernel β α ψ κ x y‖
      ≤ ∫⁻ x, (Metric.ball x₀ r₁).indicator (fun _ ↦ ENNReal.ofReal (Mf * Mg *
          (C_tail / stableLikeScale β α (r₂ - r₁)))) x := lintegral_mono hrow
    _ = ENNReal.ofReal (Mf * Mg * (C_tail / stableLikeScale β α (r₂ - r₁))) *
          volume (Metric.ball x₀ r₁) := by
        rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

end CutoffAndExtension

/-! ### 2. Steklov Time-Averaged Heat Kernel and Regularity -/

section SteklovHeatKernel

/-- Time-averaged Steklov heat kernel $u_h(t, x) = h^{-1} \int_t^{t+h} p_D(D, s_0 + s, x_*, x)\,ds$.
Note that $u_h(t, x) = 0$ identically for $x \notin D$. -/
noncomputable def steklovHeatKernel {d : ℕ}
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (s₀ : ℝ) (x_star : EuclideanSpace ℝ (Fin d))
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  h⁻¹ * ∫ s in t..(t + h), pD D (s₀ + s) x_star x

/-- Exact time derivative $\partial_t u_h(t, x) = h^{-1}(p_D(D, s_0 + t + h, x_*, x) -
p_D(D, s_0 + t, x_*, x))$. -/
noncomputable def steklovTimeDeriv {d : ℕ}
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (s₀ : ℝ) (x_star : EuclideanSpace ℝ (Fin d))
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  h⁻¹ * (pD D (s₀ + t + h) x_star x - pD D (s₀ + t) x_star x)

@[simp]
lemma steklovHeatKernel_zero_width {d : ℕ}
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (s₀ : ℝ) (x_star : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    steklovHeatKernel pD D s₀ x_star 0 t x = 0 := by
  simp [steklovHeatKernel]

@[simp]
lemma steklovTimeDeriv_zero_width {d : ℕ}
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (s₀ : ℝ) (x_star : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    steklovTimeDeriv pD D s₀ x_star 0 t x = 0 := by
  simp [steklovTimeDeriv]

lemma steklovHeatKernel_def {d : ℕ}
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (s₀ : ℝ) (x_star : EuclideanSpace ℝ (Fin d))
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    steklovHeatKernel pD D s₀ x_star h t x = h⁻¹ * ∫ s in t..(t + h), pD D (s₀ + s) x_star x :=
  rfl

lemma steklovHeatKernel_nonneg {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {s₀ h t : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht : 0 < t)
    (x_star x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ steklovHeatKernel pD D s₀ x_star h t x := by
  dsimp only [steklovHeatKernel]
  refine mul_nonneg (inv_nonneg.mpr hh.le) ?_
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hp.nonneg (by linarith [hs.1]) x_star x

lemma steklovHeatKernel_eq_zero_of_notMem {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {s₀ h t : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht : 0 < t)
    {x_star x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ D) :
    steklovHeatKernel pD D s₀ x_star h t x = 0 := by
  dsimp only [steklovHeatKernel]
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hzero : ∫ s in Ioc t (t + h), pD D (s₀ + s) x_star x = ∫ _s in Ioc t (t + h), (0 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      hp.eq_zero_of_notMem (by linarith [hs.1]) (Or.inr hx)
  rw [hzero, integral_zero, mul_zero]

lemma measurable_steklovHeatKernel {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {s₀ h t : ℝ} (hh : 0 < h) (x_star : EuclideanSpace ℝ (Fin d)) :
    Measurable (steklovHeatKernel pD D s₀ x_star h t) := by
  have heq : steklovHeatKernel pD D s₀ x_star h t =
      fun x ↦ h⁻¹ * ∫ s in Ioc t (t + h), pD D (s₀ + s) x_star x := by
    ext x; dsimp only [steklovHeatKernel]; rw [intervalIntegral.integral_of_le (by linarith)]
  rw [heq]
  have hsm : StronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      pD D (s₀ + q.2) x_star q.1) :=
    (hp.measurable.comp ((measurable_const.add measurable_snd).prodMk
      (measurable_const.prodMk measurable_fst))).stronglyMeasurable
  exact measurable_const.mul
    (hsm.integral_prod_right' (ν := volume.restrict (Ioc t (t + h)))).measurable

lemma steklovHeatKernel_le_of_upper {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {s₀ h t M : ℝ} (hh : 0 < h) {x_star x : EuclideanSpace ℝ (Fin d)}
    (hM : ∀ s ∈ Ioc t (t + h), pD D (s₀ + s) x_star x ≤ M)
    (hnn : ∀ s ∈ Ioc t (t + h), 0 ≤ pD D (s₀ + s) x_star x) :
    steklovHeatKernel pD D s₀ x_star h t x ≤ M := by
  dsimp only [steklovHeatKernel]
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hm : Measurable (fun s : ℝ ↦ pD D (s₀ + s) x_star x) :=
    hp.measurable.comp ((measurable_id.const_add s₀).prodMk
      (measurable_const : Measurable fun _ : ℝ ↦ (x_star, x)))
  have hint : IntegrableOn (fun s ↦ pD D (s₀ + s) x_star x) (Ioc t (t + h)) volume := by
    refine (integrableOn_const (C := M) measure_Ioc_lt_top.ne).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (hnn s hs)]
    exact hM s hs
  have hle : ∫ s in Ioc t (t + h), pD D (s₀ + s) x_star x ≤ ∫ _s in Ioc t (t + h), M :=
    setIntegral_mono_on hint (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hM
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith), show t + h - t = h by ring] at hle
  have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at this

/-- Global uniform upper bound on `steklovHeatKernel` from ultracontractivity. -/
lemma steklovHeatKernel_le_global {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {C_diag : ℝ} (hC_diag : 0 < C_diag)
    (hglob : ∀ {u : ℝ}, 0 < u → ∀ x y, pD D u x y ≤ C_diag * (min u 1) ^ (-(d : ℝ) / α))
    {s₀ h t : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht : 0 < t)
    (x_star x : EuclideanSpace ℝ (Fin d)) :
    steklovHeatKernel pD D s₀ x_star h t x ≤
      C_diag * (min (s₀ + t) 1) ^ (-(d : ℝ) / α) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hα₀ := hsys.admissible.alpha_pos
  refine steklovHeatKernel_le_of_upper hp hh (fun s hs ↦ ?_)
    (fun s hs ↦ hp.nonneg (by linarith [hs.1]) x_star x)
  refine (hglob (by linarith [hs.1]) x_star x).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC_diag.le
  exact Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
    (min_le_min_right 1 (by linarith [hs.1]))
    (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d]) hα₀.le)

lemma steklovHeatKernel_integrable_and_l1_le_one {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {s₀ h t : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht : 0 < t)
    (x_star : EuclideanSpace ℝ (Fin d)) :
    Integrable (steklovHeatKernel pD D s₀ x_star h t) volume ∧
      ∫ x, steklovHeatKernel pD D s₀ x_star h t x ≤ 1 := by
  have hm := measurable_steklovHeatKernel hp (s₀ := s₀) (t := t) hh x_star
  have hnn : ∀ x, 0 ≤ steklovHeatKernel pD D s₀ x_star h t x :=
    steklovHeatKernel_nonneg hp hs₀ hh ht x_star
  have hmeas_prod : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ENNReal.ofReal (h⁻¹ * pD D (s₀ + q.2) x_star q.1)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (hp.measurable.comp ((measurable_const.add measurable_snd).prodMk
        (measurable_const.prodMk measurable_fst))))
  have hlin_le : ∫⁻ x, ENNReal.ofReal (steklovHeatKernel pD D s₀ x_star h t x) ≤ 1 := by
    have hrew : ∀ x, ENNReal.ofReal (steklovHeatKernel pD D s₀ x_star h t x) ≤
        ∫⁻ s in Ioc t (t + h), ENNReal.ofReal (h⁻¹ * pD D (s₀ + s) x_star x) := fun x ↦ by
      dsimp only [steklovHeatKernel]
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
      by_cases hint_s : IntegrableOn (fun s ↦ h⁻¹ * pD D (s₀ + s) x_star x) (Ioc t (t + h)) volume
      · rw [ofReal_integral_eq_lintegral_ofReal hint_s
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
            mul_nonneg (inv_nonneg.mpr hh.le) (hp.nonneg (by linarith [hs.1]) x_star x))]
      · rw [integral_undef hint_s, ENNReal.ofReal_zero]; exact bot_le
    calc ∫⁻ x, ENNReal.ofReal (steklovHeatKernel pD D s₀ x_star h t x)
        ≤ ∫⁻ x, ∫⁻ s in Ioc t (t + h), ENNReal.ofReal (h⁻¹ * pD D (s₀ + s) x_star x) :=
          lintegral_mono hrew
      _ = ∫⁻ s in Ioc t (t + h), ∫⁻ x, ENNReal.ofReal (h⁻¹ * pD D (s₀ + s) x_star x) :=
          lintegral_lintegral_swap hmeas_prod.aemeasurable
      _ ≤ ∫⁻ _s in Ioc t (t + h), ENNReal.ofReal h⁻¹ := by
          refine setLIntegral_mono_ae measurable_const.aemeasurable
            (ae_of_all _ fun s hs ↦ ?_)
          have hs_pos : 0 < s₀ + s := by linarith [hs.1]
          have hint_x := (hp.integrable hs_pos x_star).const_mul h⁻¹
          rw [← ofReal_integral_eq_lintegral_ofReal hint_x
            (ae_of_all _ fun x ↦ mul_nonneg (inv_nonneg.mpr hh.le) (hp.nonneg hs_pos x_star x)),
            integral_const_mul]
          have hsurv : ∫ x, pD D (s₀ + s) x_star x ≤ 1 := by
            have h1 : ∫ x, pD D (s₀ + s) x_star x = ∫ x in D, pD D (s₀ + s) x_star x := by
              rw [← integral_indicator hp.measurableSet]
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              by_cases hx : x ∈ D
              · rw [Set.indicator_of_mem hx]
              · rw [Set.indicator_of_notMem hx, hp.eq_zero_of_notMem hs_pos (Or.inr hx)]
            rw [h1]; exact hp.survivalProb_le_one hs_pos x_star
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (inv_nonneg.mpr hh.le) hsurv)
      _ = ENNReal.ofReal h⁻¹ * volume (Ioc t (t + h)) := setLIntegral_const _ _
      _ = 1 := by
          rw [Real.volume_Ioc, show t + h - t = h by ring,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le), inv_mul_cancel₀ hh.ne', ENNReal.ofReal_one]
  have hint : Integrable (steklovHeatKernel pD D s₀ x_star h t) volume := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
    exact hlin_le.trans_lt ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ x, steklovHeatKernel pD D s₀ x_star h t x) ≤ ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), ENNReal.ofReal_one]
    exact hlin_le
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hof

lemma steklovHeatKernel_integrable_sq {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s₀ h t : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht : 0 < t)
    (x_star : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ steklovHeatKernel pD D s₀ x_star h t x ^ 2) volume := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  obtain ⟨C_diag, hC_diag, hglob⟩ := exists_global_heatKernel_upper_bound hsys
  let M : ℝ := C_diag * (min (s₀ + t) 1) ^ (-(d : ℝ) / α)
  have hbd : ∀ x, steklovHeatKernel pD D s₀ x_star h t x ≤ M := fun x ↦
    steklovHeatKernel_le_global hsys hD hC_diag (fun hu a b ↦ (hglob hu a b).2 hD)
      hs₀ hh ht x_star x
  have h1 := (steklovHeatKernel_integrable_and_l1_le_one hp hs₀ hh ht x_star).1
  have hm := measurable_steklovHeatKernel hp (s₀ := s₀) (t := t) hh x_star
  refine (h1.const_mul M).mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hbd x) (steklovHeatKernel_nonneg hp hs₀ hh ht x_star x)

/-- Joint continuity of $(t, x) \mapsto u_h(t, x)$ on $(0, \infty) \times D$. -/
theorem continuousOn_steklovHeatKernel {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s₀ h : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      steklovHeatKernel pD D s₀ x_star h q.1 q.2) (Ioi 0 ×ˢ D) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hα₀ := hsys.admissible.alpha_pos
  obtain ⟨C_diag, hC_diag, hglob⟩ := exists_global_heatKernel_upper_bound hsys
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ D) := isOpen_Ioi.prod hD
  rw [hopen.continuousOn_iff]
  intro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  have ht₀' : 0 < t₀ := ht₀
  have hx₀' : x₀ ∈ D := hx₀
  have hrew : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      steklovHeatKernel pD D s₀ x_star h q.1 q.2) =
      fun q ↦ h⁻¹ * ∫ u in (0 : ℝ)..h, pD D (s₀ + (q.1 + u)) x_star q.2 := by
    ext ⟨t, x⟩
    dsimp only [steklovHeatKernel]
    congr 1
    have hshift := intervalIntegral.integral_comp_add_left
      (fun s : ℝ ↦ pD D (s₀ + s) x_star x) (a := (0 : ℝ)) (b := h) t
    simpa only [add_zero] using hshift.symm
  rw [hrew]
  refine continuousAt_const.mul ?_
  let U : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioi (t₀ / 2) ×ˢ D
  have hU_mem : U ∈ 𝓝 (t₀, x₀) :=
    (isOpen_Ioi.prod hD).mem_nhds ⟨Set.mem_Ioi.mpr (by linarith), hx₀'⟩
  let M : ℝ := C_diag * (min (s₀ + t₀ / 2) 1) ^ (-(d : ℝ) / α)
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · refine Filter.Eventually.of_forall fun q ↦ ?_
    exact (hp.measurable.comp (((measurable_id.const_add q.1).const_add s₀).prodMk
      (measurable_const : Measurable fun _ : ℝ ↦ (x_star, q.2)))).aestronglyMeasurable
  · filter_upwards [hU_mem] with q hq
    refine ae_of_all _ fun u hu ↦ ?_
    rw [uIoc_of_le hh.le] at hu
    have hq1 : t₀ / 2 < q.1 := hq.1
    have hpos : 0 < s₀ + (q.1 + u) := by linarith [hu.1]
    rw [Real.norm_of_nonneg (hp.nonneg hpos x_star q.2)]
    refine ((hglob hpos x_star q.2).2 hD).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC_diag.le
    exact Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
      (min_le_min_right 1 (by linarith [hu.1]))
      (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d]) hα₀.le)
  · refine ae_of_all _ fun u hu ↦ ?_
    rw [uIoc_of_le hh.le] at hu
    have hcont_pD : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pD D p.1 p.2.1 p.2.2) (s₀ + (t₀ + u), (x_star, x₀)) :=
      (hsys.killedFamily.continuousOn hD).continuousAt
        ((isOpen_Ioi.prod (hD.prod hD)).mem_nhds
          ⟨Set.mem_Ioi.mpr (by linarith [hu.1]), hx_star, hx₀'⟩)
    have hmap : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (s₀ + (q.1 + u), (x_star, q.2))) (t₀, x₀) :=
      (continuousAt_const.add (continuousAt_fst.add continuousAt_const)).prodMk
        (continuousAt_const.prodMk continuousAt_snd)
    exact hcont_pD.comp
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (s₀ + (q.1 + u), (x_star, q.2))) hmap

/-- Exact time derivative of $t \mapsto u_h(t, x)$ for $t > 0$ and $x \in D$. -/
theorem hasDerivAt_steklovHeatKernel {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s₀ h t : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht : 0 < t)
    {x_star x : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D) (hx : x ∈ D) :
    HasDerivAt (fun u ↦ steklovHeatKernel pD D s₀ x_star h u x)
      (steklovTimeDeriv pD D s₀ x_star h t x) t := by
  let f : ℝ → ℝ := fun s ↦ pD D (s₀ + s) x_star x
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (hsys.killedFamily.continuousOn_time hD hx_star hx).comp
      (continuous_const.add continuous_id).continuousOn
      (fun _ hs ↦ Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hs]))
  let a : ℝ := t / 2
  have ha_pos : 0 < a := half_pos ht
  have h1 : HasDerivAt (fun u ↦ ∫ s in a..u, f s) (f t) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact (hf_cont.mono fun s hs ↦ by
        rw [uIcc_of_le (by dsimp only [a]; linarith : a ≤ t)] at hs
        exact lt_of_lt_of_le ha_pos hs.1).intervalIntegrable
    · exact hf_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht
    · exact hf_cont.continuousAt (isOpen_Ioi.mem_nhds ht)
  have h2 : HasDerivAt (fun u ↦ ∫ s in a..(u + h), f s) (f (t + h)) t := by
    have hbase : HasDerivAt (fun v ↦ ∫ s in a..v, f s) (f (t + h)) (t + h) := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · exact (hf_cont.mono fun s hs ↦ by
          rw [uIcc_of_le (by dsimp only [a]; linarith : a ≤ t + h)] at hs
          exact lt_of_lt_of_le ha_pos hs.1).intervalIntegrable
      · exact hf_cont.stronglyMeasurableAtFilter isOpen_Ioi (t + h) (Set.mem_Ioi.mpr (by linarith))
      · exact hf_cont.continuousAt (isOpen_Ioi.mem_nhds (by linarith : 0 < t + h))
    simpa only [Function.comp_def, id_eq, mul_one] using
      hbase.comp t ((hasDerivAt_id t).add_const h)
  have hsub := (h2.sub h1).const_mul h⁻¹
  have hderiv_eq : h⁻¹ * (f (t + h) - f t) = steklovTimeDeriv pD D s₀ x_star h t x := by
    dsimp only [f, steklovTimeDeriv]; rw [add_assoc]
  rw [hderiv_eq] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds (show a < t by dsimp only [a]; linarith)] with u hu
  dsimp only [steklovHeatKernel]
  congr 1
  have hu_pos : 0 < u := ha_pos.trans hu
  have hint1 : IntervalIntegrable f volume a u :=
    (hf_cont.mono fun s hs ↦ by
      rw [uIcc_of_le (le_of_lt hu)] at hs; exact lt_of_lt_of_le ha_pos hs.1).intervalIntegrable
  have hint2 : IntervalIntegrable f volume u (u + h) :=
    (hf_cont.mono fun s hs ↦ by
      rw [uIcc_of_le (by linarith : u ≤ u + h)] at hs
      exact lt_of_lt_of_le hu_pos hs.1).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  dsimp only [Pi.sub_apply, f] at hadd ⊢
  linarith

/-- Semigroup identity $P^D_\delta (u_h(t)) = u_h(t + \delta)$ for $t, h, \delta > 0$. -/
theorem killedSemigroup_steklovHeatKernel {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s₀ h t δ : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht : 0 < t) (hδ : 0 < δ)
    (x_star x : EuclideanSpace ℝ (Fin d)) :
    killedSemigroupOp pD D δ (steklovHeatKernel pD D s₀ x_star h t) x =
      steklovHeatKernel pD D s₀ x_star h (t + δ) x := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hα₀ := hsys.admissible.alpha_pos
  obtain ⟨C_diag, hC_diag, hglob⟩ := exists_global_heatKernel_upper_bound hsys
  let M : ℝ := C_diag * (min (s₀ + t) 1) ^ (-(d : ℝ) / α)
  have hM_bound : ∀ {u : ℝ}, t ≤ u → ∀ a b, pD D (s₀ + u) a b ≤ M := fun hu a b ↦ by
    refine ((hglob (by linarith) a b).2 hD).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
        (min_le_min_right 1 (by linarith))
        (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d]) hα₀.le))
      hC_diag.le
  have hnn_lhs : 0 ≤ killedSemigroupOp pD D δ (steklovHeatKernel pD D s₀ x_star h t) x := by
    rw [killedSemigroup_of_pos hδ]
    exact setIntegral_nonneg hp.measurableSet fun y _ ↦
      mul_nonneg (hp.nonneg hδ x y) (steklovHeatKernel_nonneg hp hs₀ hh ht x_star y)
  have hnn_rhs : 0 ≤ steklovHeatKernel pD D s₀ x_star h (t + δ) x :=
    steklovHeatKernel_nonneg hp hs₀ hh (by linarith) x_star x
  suffices hof :
      ENNReal.ofReal (killedSemigroupOp pD D δ (steklovHeatKernel pD D s₀ x_star h t) x) =
      ENNReal.ofReal (steklovHeatKernel pD D s₀ x_star h (t + δ) x) by
    exact (ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_rhs).mp hof
  have hint_y : IntegrableOn (fun y ↦ pD D δ x y * steklovHeatKernel pD D s₀ x_star h t y)
      D volume := by
    have hm := measurable_steklovHeatKernel hp (s₀ := s₀) (t := t) hh x_star
    refine ((hp.integrableOn hδ x).const_mul M).mono'
      ((hp.measurable.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).mul hm).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hδ x y)
      (steklovHeatKernel_nonneg hp hs₀ hh ht x_star y)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (steklovHeatKernel_le_of_upper hp hh (fun s hs ↦ hM_bound hs.1.le x_star y)
        (fun s hs ↦ hp.nonneg (by linarith [hs.1]) x_star y))
      (hp.nonneg hδ x y)
  have hint_s : ∀ y, IntegrableOn (fun s ↦ pD D δ x y * (h⁻¹ * pD D (s₀ + s) x_star y))
      (Ioc t (t + h)) volume := fun y ↦ by
    have hm : Measurable (fun s : ℝ ↦ pD D δ x y * (h⁻¹ * pD D (s₀ + s) x_star y)) :=
      measurable_const.mul (measurable_const.mul
        (hp.measurable.comp ((measurable_id.const_add s₀).prodMk
          (measurable_const : Measurable fun _ : ℝ ↦ (x_star, y)))))
    refine (integrableOn_const (C := pD D δ x y * (h⁻¹ * M)) measure_Ioc_lt_top.ne).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg hδ x y)
      (mul_nonneg (inv_nonneg.mpr hh.le) (hp.nonneg (by linarith [hs.1]) x_star y)))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hM_bound hs.1.le x_star y) (inv_nonneg.mpr hh.le))
      (hp.nonneg hδ x y)
  have hmeas_ys : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ENNReal.ofReal (pD D δ x q.1 * (h⁻¹ * pD D (s₀ + q.2) x_star q.1))) :=
    ENNReal.measurable_ofReal.comp
      ((hp.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).mul
        (measurable_const.mul (hp.measurable.comp
          ((measurable_const.add measurable_snd).prodMk
            (measurable_const.prodMk measurable_fst)))))
  have hint_rhs : IntegrableOn (fun s ↦ h⁻¹ * pD D (s₀ + s + δ) x_star x)
      (Ioc t (t + h)) volume := by
    have hm : Measurable (fun s : ℝ ↦ h⁻¹ * pD D (s₀ + s + δ) x_star x) :=
      measurable_const.mul (hp.measurable.comp
        (((measurable_id.const_add s₀).add_const δ).prodMk
          (measurable_const : Measurable fun _ : ℝ ↦ (x_star, x))))
    refine (integrableOn_const (C := h⁻¹ * M) measure_Ioc_lt_top.ne).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hpos : 0 < s₀ + s + δ := by linarith [hs.1]
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) (hp.nonneg hpos x_star x))]
    have hrew : s₀ + s + δ = s₀ + (s + δ) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (hM_bound (by linarith [hs.1]) x_star x) (inv_nonneg.mpr hh.le)
  rw [killedSemigroup_of_pos hδ,
    ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun y ↦
      mul_nonneg (hp.nonneg hδ x y) (steklovHeatKernel_nonneg hp hs₀ hh ht x_star y))]
  calc ∫⁻ y in D, ENNReal.ofReal (pD D δ x y * steklovHeatKernel pD D s₀ x_star h t y)
      = ∫⁻ y in D, ∫⁻ s in Ioc t (t + h),
          ENNReal.ofReal (pD D δ x y * (h⁻¹ * pD D (s₀ + s) x_star y)) := by
        refine setLIntegral_congr_fun hp.measurableSet fun y _ ↦ ?_
        dsimp only [steklovHeatKernel]
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul,
          ← integral_const_mul]
        exact ofReal_integral_eq_lintegral_ofReal (hint_s y)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
            mul_nonneg (hp.nonneg hδ x y)
              (mul_nonneg (inv_nonneg.mpr hh.le) (hp.nonneg (by linarith [hs.1]) x_star y)))
    _ = ∫⁻ s in Ioc t (t + h), ∫⁻ y in D,
          ENNReal.ofReal (pD D δ x y * (h⁻¹ * pD D (s₀ + s) x_star y)) :=
        lintegral_lintegral_swap hmeas_ys.aemeasurable
    _ = ∫⁻ s in Ioc t (t + h), ENNReal.ofReal (h⁻¹ * pD D (s₀ + s + δ) x_star x) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hs_pos : 0 < s₀ + s := by linarith [hs.1]
        have hck := hp.chapmanKolmogorov hs_pos hδ x_star x
        have hint_eq : IntegrableOn
            (fun y ↦ pD D δ x y * (h⁻¹ * pD D (s₀ + s) x_star y)) D volume :=
          let h1 : IntegrableOn _ D volume :=
            (hp.integrableOn_mul hs_pos hδ x_star x).const_mul h⁻¹
          h1.congr_fun (fun y _ ↦ by rw [hp.symm hδ x y]; ring) hp.measurableSet
        rw [← ofReal_integral_eq_lintegral_ofReal hint_eq (ae_of_all _ fun y ↦
          mul_nonneg (hp.nonneg hδ x y) (mul_nonneg (inv_nonneg.mpr hh.le)
            (hp.nonneg hs_pos x_star y)))]
        congr 1
        rw [hck, ← integral_const_mul]
        refine setIntegral_congr_fun hp.measurableSet fun y _ ↦ ?_
        rw [hp.symm hδ x y]; ring
    _ = ENNReal.ofReal (∫ s in Ioc t (t + h), h⁻¹ * pD D (s₀ + s + δ) x_star x) :=
        (ofReal_integral_eq_lintegral_ofReal hint_rhs
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
            mul_nonneg (inv_nonneg.mpr hh.le) (hp.nonneg (by linarith [hs.1]) x_star x))).symm
    _ = ENNReal.ofReal (steklovHeatKernel pD D s₀ x_star h (t + δ) x) := by
        congr 1
        dsimp only [steklovHeatKernel]
        rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : t ≤ t + h)]
        congr 1
        have hrew : (fun s : ℝ ↦ pD D (s₀ + s + δ) x_star x) =
            fun s ↦ pD D (s₀ + (s + δ)) x_star x := by ext s; ring_nf
        rw [hrew, intervalIntegral.integral_comp_add_right (fun s ↦ pD D (s₀ + s) x_star x) δ]
        rw [show t + h + δ = t + δ + h by ring]

/-- Dirichlet-domain membership $u_h(t) \in \mathcal{F}(D)$ for all $t > 0$ and $h > 0$. -/
theorem steklovHeatKernel_mem_dirichletDomain {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s₀ h t : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht : 0 < t)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D) :
    steklovHeatKernel pD D s₀ x_star h t ∈ nonlocalEuclideanDirichletDomain β α ψ κ D := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have ht2 : 0 < t / 2 := half_pos ht
  have hsemi : steklovHeatKernel pD D s₀ x_star h t =
      killedSemigroupOp pD D (t / 2) (steklovHeatKernel pD D s₀ x_star h (t / 2)) := by
    ext x
    rw [killedSemigroup_steklovHeatKernel hsys hD hs₀ hh ht2 ht2 x_star x, add_halves]
  have hcont : ContinuousOn (steklovHeatKernel pD D s₀ x_star h t) D :=
    (continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).comp
      (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht, hx⟩
  have hmeas := measurable_steklovHeatKernel hp (s₀ := s₀) (t := t) hh x_star
  have hsq : IntegrableOn (fun x ↦ steklovHeatKernel pD D s₀ x_star h t x ^ 2) D volume :=
    (steklovHeatKernel_integrable_sq hsys hD hs₀ hh ht x_star).integrableOn
  have hmeas_half := measurable_steklovHeatKernel hp (s₀ := s₀) (t := t / 2) hh x_star
  have hsq_half : IntegrableOn (fun x ↦ steklovHeatKernel pD D s₀ x_star h (t / 2) x ^ 2)
      D volume := (steklovHeatKernel_integrable_sq hsys hD hs₀ hh ht2 x_star).integrableOn
  let M_E : ℝ := (2 * (t / 2))⁻¹ * ∫ x in D, steklovHeatKernel pD D s₀ x_star h (t / 2) x ^ 2
  have hME_nn : 0 ≤ M_E := mul_nonneg (by positivity)
    (setIntegral_nonneg hD.measurableSet fun _ _ ↦ sq_nonneg _)
  refine (mem_dirichletDomain_and_form_le_of_approxDirichletForm_le hsys hD hcont hmeas hsq hME_nn
    fun δ hδ ↦ ?_).1
  rw [hsemi]
  exact approxDirichletForm_killedSemigroup_le hp hmeas_half hsq_half ht2 hδ

/-- Pointwise convergence $u_h(t, x) \to p_D(D, s_0 + t, x_*, x)$ as $h \downarrow 0$. -/
theorem tendsto_steklovHeatKernel {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s₀ t : ℝ} (hs₀ : 0 ≤ s₀) (ht : 0 < t)
    {x_star x : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D) (hx : x ∈ D) :
    Tendsto (fun h ↦ steklovHeatKernel pD D s₀ x_star h t x)
      (nhdsWithin 0 (Ioi 0)) (nhds (pD D (s₀ + t) x_star x)) := by
  let f : ℝ → ℝ := fun s ↦ pD D (s₀ + s) x_star x
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (hsys.killedFamily.continuousOn_time hD hx_star hx).comp
      (continuous_const.add continuous_id).continuousOn
      (fun _ hs ↦ Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hs]))
  have hf_at : ContinuousAt f t := hf_cont.continuousAt (isOpen_Ioi.mem_nhds ht)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_at (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh
  rw [Real.dist_eq]
  have hint : IntegrableOn f (Ioc t (t + h)) volume :=
    (hf_cont.mono fun s hs ↦ by
      rw [uIcc_of_le (by linarith [hh.1] : t ≤ t + h)] at hs
      exact lt_of_lt_of_le ht hs.1).intervalIntegrable.1
  have hrew : steklovHeatKernel pD D s₀ x_star h t x - f t =
      h⁻¹ * ∫ s in Ioc t (t + h), (f s - f t) := by
    have hu_eq : steklovHeatKernel pD D s₀ x_star h t x = h⁻¹ * ∫ s in Ioc t (t + h), f s := by
      dsimp only [steklovHeatKernel, f]
      rw [intervalIntegral.integral_of_le (by linarith [hh.1])]
    rw [hu_eq, integral_sub hint (integrableOn_const measure_Ioc_lt_top.ne),
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [hh.1]), show t + h - t = h by ring]
    field_simp [hh.1.ne']
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hh.1)]
  have hle : |∫ s in Ioc t (t + h), (f s - f t)| ≤ h * (ε / 2) := by
    calc |∫ s in Ioc t (t + h), (f s - f t)|
        ≤ ∫ s in Ioc t (t + h), |f s - f t| := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ _s in Ioc t (t + h), (ε / 2) := by
          refine setIntegral_mono_on (hint.sub (integrableOn_const measure_Ioc_lt_top.ne)).abs
            (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun s hs ↦ ?_
          have hdist : dist s t < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2, hh.2]
          exact (Real.dist_eq (f s) (f t) ▸ hδ hdist).le
      _ = h * (ε / 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith [hh.1]), show t + h - t = h by ring]
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh.1.le)
  rw [← mul_assoc, inv_mul_cancel₀ hh.1.ne', one_mul] at hmul
  linarith

/-- Pointwise time integration by parts for smooth compositions
$t \mapsto \chi(t)\,G(u_h(t, x) + \varepsilon)$ on $[t_1, t_2] \subset (0, \infty)$. -/
theorem steklov_time_ibp {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s₀ h t₁ t₂ ε : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (hε : 0 < ε)
    {x_star x : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D) (hx : x ∈ D)
    {χ χ' G G' : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc t₁ t₂, HasDerivAt χ (χ' t) t) (hχ'_cont : ContinuousOn χ' (Icc t₁ t₂))
    (hG : ∀ y > 0, HasDerivAt G (G' y) y) (hG'_cont : ContinuousOn G' (Ioi 0)) :
    ∫ t in t₁..t₂, χ t * G' (steklovHeatKernel pD D s₀ x_star h t x + ε) *
        steklovTimeDeriv pD D s₀ x_star h t x =
      χ t₂ * G (steklovHeatKernel pD D s₀ x_star h t₂ x + ε) -
        χ t₁ * G (steklovHeatKernel pD D s₀ x_star h t₁ x + ε) -
        ∫ t in t₁..t₂, χ' t * G (steklovHeatKernel pD D s₀ x_star h t x + ε) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  let u : ℝ → ℝ := fun t ↦ steklovHeatKernel pD D s₀ x_star h t x + ε
  let u' : ℝ → ℝ := fun t ↦ steklovTimeDeriv pD D s₀ x_star h t x
  have hu_pos : ∀ t ∈ Icc t₁ t₂, 0 < u t := fun t ht ↦ by
    have := steklovHeatKernel_nonneg hp hs₀ hh (lt_of_lt_of_le ht₁ ht.1) x_star x
    dsimp only [u]; linarith
  have hu_cont : ContinuousOn u (Icc t₁ t₂) :=
    (((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun t (ht : t ∈ Icc t₁ t₂) ↦ ⟨lt_of_lt_of_le ht₁ ht.1, hx⟩).add continuousOn_const)
  have hu'_cont : ContinuousOn u' (Icc t₁ t₂) := by
    have hc1 : ContinuousOn (fun t ↦ pD D (s₀ + t + h) x_star x) (Icc t₁ t₂) :=
      (hsys.killedFamily.continuousOn_time hD hx_star hx).comp
        ((continuous_const.add continuous_id).add continuous_const).continuousOn
        fun t (ht : t ∈ Icc t₁ t₂) ↦ Set.mem_Ioi.mpr (by linarith [ht.1])
    have hc2 : ContinuousOn (fun t ↦ pD D (s₀ + t) x_star x) (Icc t₁ t₂) :=
      (hsys.killedFamily.continuousOn_time hD hx_star hx).comp
        (continuous_const.add continuous_id).continuousOn
        fun t (ht : t ∈ Icc t₁ t₂) ↦ Set.mem_Ioi.mpr (by linarith [ht.1])
    exact continuousOn_const.mul (hc1.sub hc2)
  have hχ_cont : ContinuousOn χ (Icc t₁ t₂) := fun t ht ↦ (hχ t ht).continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn G (Ioi 0) := fun y hy ↦ (hG y hy).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ uIcc t₁ t₂,
      HasDerivAt (fun s ↦ χ s * G (u s)) (χ' t * G (u t) + χ t * (G' (u t) * u' t)) t := by
    intro t ht
    rw [uIcc_of_le ht₁₂] at ht
    have hdu : HasDerivAt u (u' t) t :=
      (hasDerivAt_steklovHeatKernel hsys hD hs₀ hh (lt_of_lt_of_le ht₁ ht.1) hx_star hx).add_const ε
    exact (hχ t ht).mul ((hG (u t) (hu_pos t ht)).comp t hdu)
  have hint1 : IntervalIntegrable (fun t ↦ χ' t * G (u t)) volume t₁ t₂ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂]
    exact (hχ'_cont.mul (hG_cont.comp hu_cont hu_pos)).integrableOn_Icc
  have hint2 : IntervalIntegrable (fun t ↦ χ t * (G' (u t) * u' t)) volume t₁ t₂ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂]
    exact (hχ_cont.mul ((hG'_cont.comp hu_cont hu_pos).mul hu'_cont)).integrableOn_Icc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hassoc : (∫ t in t₁..t₂, χ t * G' (u t) * u' t) = ∫ t in t₁..t₂, χ t * (G' (u t) * u' t) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hassoc]
  linarith

end SteklovHeatKernel

section SteklovTimeDerivHelpers

lemma steklovTimeDeriv_eq_zero_of_notMem {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {s₀ h t : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht : 0 < t)
    {x_star x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ D) :
    steklovTimeDeriv pD D s₀ x_star h t x = 0 := by
  dsimp only [steklovTimeDeriv]
  rw [hp.eq_zero_of_notMem (by linarith) (Or.inr hx),
    hp.eq_zero_of_notMem (by linarith) (Or.inr hx), sub_self, mul_zero]

lemma measurable_steklovTimeDeriv {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    (s₀ h t : ℝ) (x_star : EuclideanSpace ℝ (Fin d)) :
    Measurable (steklovTimeDeriv pD D s₀ x_star h t) :=
  measurable_const.mul
    ((hp.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
      (hp.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))))

lemma continuousOn_steklovTimeDeriv {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s₀ h : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      steklovTimeDeriv pD D s₀ x_star h q.1 q.2) (Ioi 0 ×ˢ D) := by
  have hc1 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      pD D (s₀ + q.1 + h) x_star q.2) (Ioi 0 ×ˢ D) :=
    (hsys.killedFamily.continuousOn hD).comp
      (((continuous_const.add continuous_fst).add continuous_const).prodMk
        (continuous_const.prodMk continuous_snd)).continuousOn
      fun q hq ↦ ⟨Set.mem_Ioi.mpr (by dsimp only [Pi.add_apply]; linarith [Set.mem_Ioi.mp hq.1]),
        hx_star, hq.2⟩
  have hc2 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      pD D (s₀ + q.1) x_star q.2) (Ioi 0 ×ˢ D) :=
    (hsys.killedFamily.continuousOn hD).comp
      ((continuous_const.add continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd)).continuousOn
      fun q hq ↦ ⟨Set.mem_Ioi.mpr (by dsimp only [Pi.add_apply]; linarith [Set.mem_Ioi.mp hq.1]),
        hx_star, hq.2⟩
  exact continuousOn_const.mul (hc1.sub hc2)

lemma abs_steklovTimeDeriv_le_global {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {C_diag : ℝ} (hC_diag : 0 < C_diag)
    (hglob : ∀ {u : ℝ}, 0 < u → ∀ x y, pD D u x y ≤ C_diag * (min u 1) ^ (-(d : ℝ) / α))
    {s₀ h t : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht : 0 < t)
    (x_star x : EuclideanSpace ℝ (Fin d)) :
    |steklovTimeDeriv pD D s₀ x_star h t x| ≤
      h⁻¹ * (C_diag * (min (s₀ + t) 1) ^ (-(d : ℝ) / α)) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hα₀ := hsys.admissible.alpha_pos
  let M : ℝ := C_diag * (min (s₀ + t) 1) ^ (-(d : ℝ) / α)
  have h1 : 0 ≤ pD D (s₀ + t + h) x_star x := hp.nonneg (by linarith) x_star x
  have h2 : 0 ≤ pD D (s₀ + t) x_star x := hp.nonneg (by linarith) x_star x
  have h1M : pD D (s₀ + t + h) x_star x ≤ M :=
    (hglob (by linarith) x_star x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
        (min_le_min_right 1 (by linarith))
        (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d]) hα₀.le))
      hC_diag.le)
  have h2M : pD D (s₀ + t) x_star x ≤ M := hglob (by linarith) x_star x
  dsimp only [steklovTimeDeriv]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hh)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh.le)
  rw [abs_le]; constructor <;> linarith

end SteklovTimeDerivHelpers

end ProbabilityTheory
