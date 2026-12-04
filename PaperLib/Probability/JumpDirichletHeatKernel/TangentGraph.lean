module

public import PaperLib.Probability.JumpDirichletHeatKernel.HalfSpaceFractional
public import PaperLib.Probability.JumpDirichletHeatKernel.NonlocalGenerator
public import PaperLib.Probability.JumpDirichletHeatKernel.DomainApprox

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Smooth Tangent-Hypersurface Graphs and Generator Utilities

This module develops the geometric and analytic machinery for constructing $C^2$-regular
superharmonic and subharmonic barriers near the boundary of a uniform $C^{1,\eta}$ open set
$D \subset \mathbb{R}^d$ ($\alpha / 2 < \eta \le 1$):

1. **Dirichlet-domain and generator utilities**: domain membership for globally Lipschitz
   functions constant outside a compact set, linearity of `nonlocalGenerator`, and tail-only
   generator bounds for functions vanishing on a ball around $x$.
2. **Nearest frontier point and inward normal**: for $x \in D$ with $\delta_D(x) < r_0$, there
   exists $Q \in \partial D$ with chart $(n, \varphi)$ such that $\|x - Q\| = \delta_D(x)$ and
   $x = Q + \delta_D(x)\,n$.
3. **Smooth tangent graph $\psi_\varepsilon$**: for $\varepsilon \in (0, 1]$, the explicit
   $C^\infty$ $n$-invariant graph
   $$\psi_\varepsilon(v) :=
     2 \Lambda_0\,(\|v_\perp\|^2 + \varepsilon^2)^{(1+\eta)/2}\,(1 + \|v_\perp\|^2)^{-\eta/2}$$
   strictly dominates every local $C^{1,\eta}$ chart $\varphi$ by at least
   $\frac{1}{4}\Lambda_0 \varepsilon^{1+\eta}$, has global gradient norm $\le 4 \Lambda_0$,
   local $C^2$ bound $O(\Lambda_0 \varepsilon^{\eta - 1})$, and $\varepsilon$-uniform $C^{1,\eta}$
   Taylor error $|\psi_\varepsilon(v + h) - \psi_\varepsilon(v) -
   \langle \nabla \psi_\varepsilon(v), h \rangle| \le 24 \Lambda_0 \|h\|^{1 + \eta}$.
-/

@[expose] public section

open MeasureTheory Set Filter Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

section DomainAndGeneratorTools

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Any globally Lipschitz function that is constant outside a compact set belongs to the
ambient nonlocal Dirichlet domain $\mathcal{F}(\mathbb{R}^d)$. -/
theorem mem_nonlocalEuclideanDirichletDomain_of_sub_const_lipschitz
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {K : ℝ≥0}
    (hsupp : HasCompactSupport (fun x ↦ u x - c)) (hlip : LipschitzWith K u) :
    u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x - c
  have hv_lip : LipschitzWith K v := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa only [v, Real.dist_eq, sub_sub_sub_cancel_right] using hlip.dist_le_mul x y
  have hv_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hsupp hv_lip
  refine ⟨hlip.continuous.measurable, ?_⟩
  refine hv_dom.2.congr_fun (fun q _ ↦ ?_) (MeasurableSet.univ.prod MeasurableSet.univ)
  dsimp only [v]
  ring

/-- The radial jump profile $j(r)$ agrees identically with $r^{-d - \alpha}$ on $(0, 1]$. -/
lemma stableLikeRadialProfile_eq_rpow_of_mem_Ioc {β : ℝ≥0∞} (d : ℕ) (α : ℝ)
    {ψ : ℝ → ℝ} (hψ : HasTemperingProfile β ψ) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    stableLikeRadialProfile β d α ψ r = r ^ (-(d : ℝ) - α) := by
  by_cases hβ : β = ⊤
  · subst hβ; exact stableLikeRadialProfile_top_of_mem_Ioc d α ψ hr
  · rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hr.1,
      hψ.eq_one_of_mem_Ioc hr, inv_one, mul_one]

/-- Scaling bound $\int_{\|h\| > r} \|h\|^{\gamma - d - \alpha}\,dh \le C r^{\gamma - \alpha}$
for any $d \ge 1$, $\alpha > 0$, $\gamma < \alpha$, and $r > 0$. -/
theorem integral_compl_ball_norm_rpow_le {d : ℕ} (hd : 1 ≤ d) {α γ : ℝ} (hγα : γ < α) :
    ∃ C ≥ (0 : ℝ), ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (γ - (d : ℝ) - α))
        (Metric.ball 0 r)ᶜ volume ∧
      ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
          ‖h‖ ^ (γ - (d : ℝ) - α) ≤
        C * r ^ (γ - α) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hexp : γ - (d : ℝ) - α < -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hint_unit : IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (γ - (d : ℝ) - α))
      (Metric.closedBall 0 1)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
      (E := EuclideanSpace ℝ (Fin d)) (R := 1) zero_lt_one).mpr hexp
  have hint_unit_ball : IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (γ - (d : ℝ) - α))
      (Metric.ball 0 1)ᶜ volume := by
    refine hint_unit.congr_set_ae ?_
    have hsp : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = 0 :=
      Measure.addHaar_sphere volume 0 1
    have hdiff : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ \
        (Metric.closedBall 0 1)ᶜ = Metric.sphere 0 1 := by
      ext h
      simp only [Set.mem_sdiff, mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall,
        Metric.mem_sphere, not_lt, not_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h1 ↦ ⟨h1.ge, h1.le⟩⟩
    exact ae_eq_set.mpr ⟨by rw [hdiff, hsp],
      measure_mono_null (sdiff_eq_empty.mpr
        (compl_subset_compl.mpr Metric.ball_subset_closedBall)).subset measure_empty⟩
  set C₀ : ℝ :=
    ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ, ‖h‖ ^ (γ - (d : ℝ) - α)
  have hC₀_nn : 0 ≤ C₀ :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet.compl fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨C₀, hC₀_nn, fun {r} hr ↦ ?_⟩
  have hcb_int : IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (γ - (d : ℝ) - α))
      (Metric.closedBall 0 r)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
      (E := EuclideanSpace ℝ (Fin d)) (R := r) hr).mpr hexp
  have hae_set : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ =ᵐ[volume]
      (Metric.closedBall 0 r)ᶜ := by
    have hsp : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r) = 0 :=
      Measure.addHaar_sphere volume 0 r
    have hdiff : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ \
        (Metric.closedBall 0 r)ᶜ = Metric.sphere 0 r := by
      ext h
      simp only [Set.mem_sdiff, mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall,
        Metric.mem_sphere, not_lt, not_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h1 ↦ ⟨h1.ge, h1.le⟩⟩
    exact ae_eq_set.mpr ⟨by rw [hdiff, hsp],
      measure_mono_null (sdiff_eq_empty.mpr
        (compl_subset_compl.mpr Metric.ball_subset_closedBall)).subset measure_empty⟩
  have hb_int : IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (γ - (d : ℝ) - α))
      (Metric.ball 0 r)ᶜ volume := hcb_int.congr_set_ae hae_set
  refine ⟨hb_int, ?_⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ).indicator
      (fun h ↦ ‖h‖ ^ (γ - (d : ℝ) - α))
  have hscale : ∀ h : EuclideanSpace ℝ (Fin d),
      f (r • h) = r ^ (γ - (d : ℝ) - α) *
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ).indicator
          (fun w ↦ ‖w‖ ^ (γ - (d : ℝ) - α)) h := fun h ↦ by
    dsimp only [f]
    have hmem : r • h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ ↔
        h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
      simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hr.le, not_lt]
      constructor
      · intro h1; nlinarith
      · intro h1; nlinarith
    by_cases hh : h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ
    · rw [Set.indicator_of_mem (hmem.mpr hh), Set.indicator_of_mem hh,
        norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg h)]
    · rw [Set.indicator_of_notMem (mt hmem.mp hh), Set.indicator_of_notMem hh, mul_zero]
  have hch := Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) f r (hR := hr.le)
  rw [finrank_euclideanSpace_fin] at hch
  have heq :
      ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
          ‖h‖ ^ (γ - (d : ℝ) - α) =
      C₀ * r ^ (γ - α) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet.compl]
    change ∫ h, f h = C₀ * r ^ (γ - α)
    have hrpow : r ^ d ≠ 0 := pow_ne_zero d hr.ne'
    have hch' : ∫ h, f h = r ^ d * ∫ h, f (r • h) := by
      have h1 : (r ^ d)⁻¹ * ∫ h, f h = ∫ h, f (r • h) := by
        simpa [smul_eq_mul, inv_pow] using hch.symm
      calc ∫ h, f h = r ^ d * ((r ^ d)⁻¹ * ∫ h, f h) := by field_simp [hrpow]
        _ = r ^ d * ∫ h, f (r • h) := by rw [h1]
    rw [hch']
    simp_rw [hscale]
    rw [integral_const_mul, integral_indicator Metric.isOpen_ball.measurableSet.compl]
    change r ^ d * (r ^ (γ - (d : ℝ) - α) * C₀) = C₀ * r ^ (γ - α)
    rw [← mul_assoc, ← Real.rpow_natCast r d, ← Real.rpow_add hr]
    have hex : (d : ℝ) + (γ - (d : ℝ) - α) = γ - α := by ring
    rw [hex, mul_comm]
  exact heq.le

/-- Pointwise `nonlocalGenerator` of a constant function vanishes identically. -/
lemma nonlocalGenerator_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalGenerator β α ψ κ (fun _ ↦ c) x = 0 := by
  rw [nonlocalGenerator_def]
  have h1 : (fun h : EuclideanSpace ℝ (Fin d) ↦
      (c + c - 2 * c) * stableLikeRadialProfile β d α ψ ‖h‖) = fun _ ↦ 0 := by
    ext h; ring
  have h2 : (fun h : EuclideanSpace ℝ (Fin d) ↦
      (c - c) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖) =
      fun _ ↦ 0 := by
    ext h; ring
  rw [h1, h2, integral_zero, mul_zero, add_zero]

/-- Pointwise scaling linearity of `nonlocalGenerator`. -/
lemma nonlocalGenerator_const_mul (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalGenerator β α ψ κ (fun y ↦ c * u y) x =
      c * nonlocalGenerator β α ψ κ u x := by
  rw [nonlocalGenerator_def, nonlocalGenerator_def]
  have h1 : (fun h : EuclideanSpace ℝ (Fin d) ↦
      (c * u (x + h) + c * u (x - h) - 2 * (c * u x)) *
        stableLikeRadialProfile β d α ψ ‖h‖) =
      fun h ↦ c * ((u (x + h) + u (x - h) - 2 * u x) *
        stableLikeRadialProfile β d α ψ ‖h‖) := by ext h; ring
  have h2 : (fun h : EuclideanSpace ℝ (Fin d) ↦
      (c * u (x + h) - c * u x) * (κ x (x + h) - κ x x) *
        stableLikeRadialProfile β d α ψ ‖h‖) =
      fun h ↦ c * ((u (x + h) - u x) * (κ x (x + h) - κ x x) *
        stableLikeRadialProfile β d α ψ ‖h‖) := by ext h; ring
  rw [h1, h2, integral_const_mul, integral_const_mul]; ring

/-- Pointwise additivity of `nonlocalGenerator` when both component integrals are integrable. -/
lemma nonlocalGenerator_add {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu₀ : Integrable (fun h ↦ (u (x + h) + u (x - h) - 2 * u x) *
      stableLikeRadialProfile β d α ψ ‖h‖) volume)
    (hu₁ : Integrable (fun h ↦ (u (x + h) - u x) * (κ x (x + h) - κ x x) *
      stableLikeRadialProfile β d α ψ ‖h‖) volume)
    (hv₀ : Integrable (fun h ↦ (v (x + h) + v (x - h) - 2 * v x) *
      stableLikeRadialProfile β d α ψ ‖h‖) volume)
    (hv₁ : Integrable (fun h ↦ (v (x + h) - v x) * (κ x (x + h) - κ x x) *
      stableLikeRadialProfile β d α ψ ‖h‖) volume) :
    nonlocalGenerator β α ψ κ (fun y ↦ u y + v y) x =
      nonlocalGenerator β α ψ κ u x + nonlocalGenerator β α ψ κ v x := by
  rw [nonlocalGenerator_def, nonlocalGenerator_def, nonlocalGenerator_def]
  have h1 : (fun h : EuclideanSpace ℝ (Fin d) ↦
      (u (x + h) + v (x + h) + (u (x - h) + v (x - h)) - 2 * (u x + v x)) *
        stableLikeRadialProfile β d α ψ ‖h‖) =
      fun h ↦ (u (x + h) + u (x - h) - 2 * u x) *
        stableLikeRadialProfile β d α ψ ‖h‖ +
      (v (x + h) + v (x - h) - 2 * v x) *
        stableLikeRadialProfile β d α ψ ‖h‖ := by
    ext h; ring
  have h2 : (fun h : EuclideanSpace ℝ (Fin d) ↦
      (u (x + h) + v (x + h) - (u x + v x)) * (κ x (x + h) - κ x x) *
        stableLikeRadialProfile β d α ψ ‖h‖) =
      fun h ↦ (u (x + h) - u x) * (κ x (x + h) - κ x x) *
        stableLikeRadialProfile β d α ψ ‖h‖ +
      (v (x + h) - v x) * (κ x (x + h) - κ x x) *
        stableLikeRadialProfile β d α ψ ‖h‖ := by
    ext h; ring
  rw [h1, h2, integral_add hu₀ hv₀, integral_add hu₁ hv₁]; ring

/-- Pointwise subtractivity of `nonlocalGenerator` when both component integrals are integrable. -/
lemma nonlocalGenerator_sub {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu₀ : Integrable (fun h ↦ (u (x + h) + u (x - h) - 2 * u x) *
      stableLikeRadialProfile β d α ψ ‖h‖) volume)
    (hu₁ : Integrable (fun h ↦ (u (x + h) - u x) * (κ x (x + h) - κ x x) *
      stableLikeRadialProfile β d α ψ ‖h‖) volume)
    (hv₀ : Integrable (fun h ↦ (v (x + h) + v (x - h) - 2 * v x) *
      stableLikeRadialProfile β d α ψ ‖h‖) volume)
    (hv₁ : Integrable (fun h ↦ (v (x + h) - v x) * (κ x (x + h) - κ x x) *
      stableLikeRadialProfile β d α ψ ‖h‖) volume) :
    nonlocalGenerator β α ψ κ (fun y ↦ u y - v y) x =
      nonlocalGenerator β α ψ κ u x - nonlocalGenerator β α ψ κ v x := by
  have heq : (fun y ↦ u y - v y) = fun y ↦ u y + (-1 : ℝ) * v y := by ext y; ring
  rw [heq, nonlocalGenerator_add hu₀ hu₁
    (by
      have h : (fun h ↦ ((-1 : ℝ) * v (x + h) + (-1 : ℝ) * v (x - h) -
          2 * ((-1 : ℝ) * v x)) *
          stableLikeRadialProfile β d α ψ ‖h‖) =
          fun h ↦ (-1 : ℝ) * ((v (x + h) + v (x - h) - 2 * v x) *
            stableLikeRadialProfile β d α ψ ‖h‖) := by ext h; ring
      rw [h]; exact hv₀.const_mul (-1))
    (by
      have h : (fun h ↦ ((-1 : ℝ) * v (x + h) - (-1 : ℝ) * v x) * (κ x (x + h) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖h‖) =
          fun h ↦ (-1 : ℝ) * ((v (x + h) - v x) * (κ x (x + h) - κ x x) *
            stableLikeRadialProfile β d α ψ ‖h‖) := by ext h; ring
      rw [h]; exact hv₁.const_mul (-1)),
    nonlocalGenerator_const_mul]
  ring

/-- Tail-only generator bound for a bounded measurable function vanishing identically on
$B(x, \delta)$ ($\delta \in (0, 1]$): both generator integrands are integrable and
$|(\mathcal{L} u)(x)| \le C M_0 \delta^{-\alpha}$. -/
theorem nonlocalGenerator_tail_bound_of_eq_zero_ball
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C ≥ (0 : ℝ), ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable u →
      ∀ {M₀ δ : ℝ}, 0 ≤ M₀ → 0 < δ → δ ≤ 1 →
      ∀ {x : EuclideanSpace ℝ (Fin d)},
        (∀ y, |u y| ≤ M₀) →
        (∀ y ∈ Metric.ball x δ, u y = 0) →
        Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
            (u (x + h) + u (x - h) - 2 * u x) *
              stableLikeRadialProfile β d α ψ ‖h‖) volume ∧
          Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
            (u (x + h) - u x) * (κ x (x + h) - κ x x) *
              stableLikeRadialProfile β d α ψ ‖h‖) volume ∧
          |nonlocalGenerator β α ψ κ u x| ≤ C * M₀ * δ ^ (-α) := by
  obtain ⟨L₃, L₄, ρ, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C₂, _, Cρ, _, Ctail, hCtail, hgen⟩ :=
    nonlocalGenerator_integrable_and_bound hadm hκ
  refine ⟨6 * L₃ * Ctail, by have := hκ.1; positivity,
    fun {u} hu_meas {M₀ δ} hM₀ hδ hδ1 {x} hu_bdd hu_zero ↦ ?_⟩
  have hux : u x = 0 := hu_zero x (Metric.mem_ball_self hδ)
  have hlip : ∀ h : EuclideanSpace ℝ (Fin d),
      ‖h‖ < δ → |u (x + h) - u x| ≤ 0 * ‖h‖ := by
    intro h hh
    have hmem : x + h ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh
    rw [hu_zero (x + h) hmem, hux, sub_zero, abs_zero, zero_mul]
  have hc2 : ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ →
      |u (x + h) + u (x - h) - 2 * u x| ≤ 0 * ‖h‖ ^ 2 := by
    intro h hh
    have hp : x + h ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh
    have hm : x - h ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hh
    rw [hu_zero (x + h) hp, hu_zero (x - h) hm, hux]
    norm_num
  obtain ⟨hi₀, hi₁, hbd⟩ := hgen hu_meas hM₀ le_rfl le_rfl hδ hδ1 hu_bdd hlip hc2
  refine ⟨hi₀, hi₁, hbd.trans ?_⟩
  have hsimpl : (1 / 2 : ℝ) * L₃ * (0 * C₂ * δ ^ (2 - α) + 4 * M₀ * Ctail * δ ^ (-α)) +
      (0 * L₄ * Cρ * δ ^ (1 + ρ - α) + 4 * M₀ * L₃ * Ctail * δ ^ (-α)) =
      6 * L₃ * Ctail * M₀ * δ ^ (-α) := by ring
  rw [hsimpl]

end DomainAndGeneratorTools

/-! ### 2. Nearest Frontier Point and Normal Alignment -/

section NearestFrontierPoint

variable {d : ℕ}

/-- For any uniform $C^{1,\eta}$ open set $D \subset \mathbb{R}^d$ with nonempty complement
and any interior point $x \in D$ satisfying $\delta_D(x) < r_0$, there exists a nearest
boundary point $Q \in \partial D$ with local chart $(n, \varphi)$ such that
$\|x - Q\| = \delta_D(x)$ and $x = Q + \delta_D(x)\,n$. -/
theorem exists_nearest_frontier_point_normal {η r₀ Λ₀ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsC1HolderOpenSet η r₀ Λ₀ D)
    (hDc : Dᶜ.Nonempty) {x : EuclideanSpace ℝ (Fin d)} (hxD : x ∈ D)
    (hdist_lt : boundaryDist D x < r₀) :
    ∃ Q ∈ frontier D,
      ∃ (n : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        ‖n‖ = 1 ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧ fderiv ℝ φ 0 = 0 ∧
        (∀ v (t : ℝ), φ (v + t • n) = φ v) ∧
        (∀ u, ‖fderiv ℝ φ u‖ ≤ Λ₀) ∧
        (∀ u v, ‖fderiv ℝ φ u - fderiv ℝ φ v‖ ≤ Λ₀ * ‖u - v‖ ^ η) ∧
        (∀ z ∈ Metric.ball Q r₀, z ∈ D ↔ φ (z - Q) < ⟪z - Q, n⟫_ℝ) ∧
        ‖x - Q‖ = boundaryDist D x ∧
        x = Q + boundaryDist D x • n := by
  have hδ_pos : 0 < boundaryDist D x := boundaryDist_pos_of_isOpen hD.isOpen hDc hxD
  -- Step 1: attain `boundaryDist D x = infDist x Dᶜ` at some `Q ∈ Dᶜ`.
  let K : Set (EuclideanSpace ℝ (Fin d)) := Dᶜ ∩ Metric.closedBall x (boundaryDist D x + 1)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall x (boundaryDist D x + 1)).inter_left hD.isOpen.isClosed_compl
  have hK_nonempty : K.Nonempty := by
    have hlt : Metric.infDist x Dᶜ < boundaryDist D x + 1 := by
      rw [boundaryDist_def]; linarith
    obtain ⟨y, hyDc, hy_dist⟩ := (Metric.infDist_lt_iff hDc).mp hlt
    exact ⟨y, hyDc, by rw [Metric.mem_closedBall, dist_comm]; exact hy_dist.le⟩
  have hcont_dist : ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) ↦ dist x z) K :=
    (continuous_const.dist continuous_id).continuousOn
  obtain ⟨Q, hQK, hQ_min⟩ := hK_compact.exists_isMinOn hK_nonempty hcont_dist
  have hQ_notD : Q ∉ D := hQK.1
  have hQ_dist : dist x Q = boundaryDist D x := by
    refine le_antisymm ?_ (boundaryDist_le_dist_of_notMem hQ_notD)
    rw [boundaryDist_def, Metric.le_infDist hDc]
    intro y hyDc
    by_cases hyK : y ∈ K
    · exact hQ_min hyK
    · have hy_gt : boundaryDist D x + 1 < dist x y := by
        by_contra hle
        exact hyK ⟨hyDc, by rw [Metric.mem_closedBall, dist_comm]; exact not_lt.mp hle⟩
      have hQ_le : dist x Q ≤ boundaryDist D x + 1 := by
        simpa [Metric.mem_closedBall, dist_comm] using hQK.2
      linarith
  have hQ_norm : ‖x - Q‖ = boundaryDist D x := by simpa only [dist_eq_norm] using hQ_dist
  -- Step 2: `Q ∈ frontier D` (radial segment from `Q` toward `x` lies in `D`).
  have hQ_front : Q ∈ frontier D := by
    rw [frontier_eq_closure_inter_closure, hD.isOpen.isClosed_compl.closure_eq]
    refine ⟨?_, hQ_notD⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let θ : ℝ := min (1 / 2) (ε / (2 * boundaryDist D x))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let z : EuclideanSpace ℝ (Fin d) := Q + θ • (x - Q)
    have hxz : dist x z < boundaryDist D x := by
      have hsub : x - z = (1 - θ) • (x - Q) := by
        dsimp only [z]; rw [sub_smul, one_smul]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by linarith), hQ_norm]
      nlinarith
    have hzD : z ∈ D := ball_subset_of_le_boundaryDist le_rfl (by simpa [Metric.mem_ball,
      dist_comm] using hxz)
    have hQz : dist Q z < ε := by
      have hsub : Q - z = (-θ) • (x - Q) := by dsimp only [z]; rw [neg_smul]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hθ_pos, hQ_norm]
      have h1 : θ * boundaryDist D x ≤ ε / 2 := by
        have hle := min_le_right (1 / 2 : ℝ) (ε / (2 * boundaryDist D x))
        calc θ * boundaryDist D x
            ≤ (ε / (2 * boundaryDist D x)) * boundaryDist D x :=
              mul_le_mul_of_nonneg_right hle hδ_pos.le
          _ = ε / 2 := by field_simp [hδ_pos.ne']
      linarith
    exact ⟨z, hzD, hQz⟩
  -- Step 3: unpack chart `(n, φ)` at `Q` and differentiate along tangent curves `γ(t)`.
  obtain ⟨n, φ, hn, hφ0, hdiff, hfd0, hinv, hbd, hhol, hchart⟩ := hD.2.2.2.2.2 Q hQ_front
  have hx_ball : x ∈ Metric.ball Q r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hQ_norm.trans_lt hdist_lt
  have h_orth : ∀ v : EuclideanSpace ℝ (Fin d),
      ⟪v, n⟫_ℝ = 0 → ⟪x - Q, v⟫_ℝ = 0 := by
    intro v hvn
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ Q + t • v + φ (t • v) • n
    have hγ0 : γ 0 = Q := by simp [γ, hφ0]
    have hγ_deriv : HasDerivAt γ v 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have h2 : HasDerivAt (fun t : ℝ ↦ φ (t • v)) 0 0 := by
        have hc := (hdiff (0 • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
        refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        simp [zero_smul, hfd0]
      have h3 : HasDerivAt (fun t : ℝ ↦ φ (t • v) • n) 0 0 := by
        simpa using h2.smul_const n
      have h4 : HasDerivAt (fun t : ℝ ↦ Q + t • v) v 0 := h1.const_add Q
      exact ((h4.add h3).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (add_zero v)
    let F : ℝ → ℝ := fun t ↦ ‖x - γ t‖ ^ 2
    have hF_deriv : HasDerivAt F (-2 * ⟪x - Q, v⟫_ℝ) 0 := by
      have hsub : HasDerivAt (fun t : ℝ ↦ x - γ t) (-v) 0 := hγ_deriv.const_sub x
      have hsq : HasDerivAt (fun t : ℝ ↦ ⟪x - γ t, x - γ t⟫_ℝ)
          (⟪x - γ 0, -v⟫_ℝ + ⟪-v, x - γ 0⟫_ℝ) 0 := hsub.inner ℝ hsub
      have hFeq : F = fun t ↦ ⟪x - γ t, x - γ t⟫_ℝ := by
        ext t; exact (real_inner_self_eq_norm_sq (x - γ t)).symm
      rw [hFeq]
      convert hsq using 1
      rw [hγ0, inner_neg_right, inner_neg_left, real_inner_comm v (x - Q)]; ring
    have hγ_cont : Continuous γ :=
      (continuous_const.add (continuous_id.smul continuous_const)).add
        ((hdiff.continuous.comp (continuous_id.smul continuous_const)).smul continuous_const)
    have hmin_loc : IsLocalMin F 0 := by
      have hopen : IsOpen {t : ℝ | γ t ∈ Metric.ball Q r₀} :=
        Metric.isOpen_ball.preimage hγ_cont
      have h0mem : (0 : ℝ) ∈ {t : ℝ | γ t ∈ Metric.ball Q r₀} := by
        change γ 0 ∈ Metric.ball Q r₀
        rw [hγ0]
        exact Metric.mem_ball_self hD.2.2.1
      filter_upwards [hopen.mem_nhds h0mem] with t ht
      have hγ_notD : γ t ∉ D := by
        rw [hchart (γ t) ht]
        have hsub : γ t - Q = t • v + φ (t • v) • n := by dsimp only [γ]; abel
        rw [hsub, hinv, inner_add_left, real_inner_smul_left, hvn, mul_zero, zero_add,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
        exact lt_irrefl _
      have hle : boundaryDist D x ≤ ‖x - γ t‖ := by
        simpa [dist_eq_norm] using boundaryDist_le_dist_of_notMem hγ_notD
      dsimp only [F]
      rw [hγ0, hQ_norm]
      nlinarith [hδ_pos.le, norm_nonneg (x - γ t)]
    have hderiv0 : -2 * ⟪x - Q, v⟫_ℝ = 0 := hmin_loc.hasDerivAt_eq_zero hF_deriv
    linarith
  -- Step 4: apply orthogonality to the tangential projection `v := (x - Q) - ⟪x - Q, n⟫ • n`.
  set v : EuclideanSpace ℝ (Fin d) := (x - Q) - ⟪x - Q, n⟫_ℝ • n
  have hvn : ⟪v, n⟫_ℝ = 0 := by
    dsimp only [v]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
      sub_self]
  have hv_self : ⟪v, v⟫_ℝ = 0 := by
    have h1 := h_orth v hvn
    have h2 : ⟪v, v⟫_ℝ = ⟪x - Q, v⟫_ℝ - ⟪x - Q, n⟫_ℝ * ⟪n, v⟫_ℝ := by
      dsimp only [v]; rw [inner_sub_left, real_inner_smul_left]
    rw [h2, h1, real_inner_comm v n, hvn]; ring
  have hv0 : v = 0 := by
    rw [real_inner_self_eq_norm_sq] at hv_self
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv_self)
  have hcol : x - Q = ⟪x - Q, n⟫_ℝ • n := sub_eq_zero.mp hv0
  have hdot_pos : 0 < ⟪x - Q, n⟫_ℝ := by
    have hlt := (hchart x hx_ball).mp hxD
    have hφx : φ (x - Q) = 0 := by
      rw [hcol, show ⟪x - Q, n⟫_ℝ • n = 0 + ⟪x - Q, n⟫_ℝ • n by abel, hinv, hφ0]
    linarith
  have hdot_eq : ⟪x - Q, n⟫_ℝ = boundaryDist D x := by
    have h1 : ‖x - Q‖ = |⟪x - Q, n⟫_ℝ| := by
      calc ‖x - Q‖ = ‖⟪x - Q, n⟫_ℝ • n‖ := congr_arg norm hcol
        _ = |⟪x - Q, n⟫_ℝ| := by rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
    rw [abs_of_pos hdot_pos] at h1
    linarith
  have hx_eq : x = Q + boundaryDist D x • n := by
    rw [← hdot_eq, ← hcol]; abel
  exact ⟨Q, hQ_front, n, φ, hn, hφ0, hdiff, hfd0, hinv, hbd, hhol, hchart, hQ_norm, hx_eq⟩

end NearestFrontierPoint

/-! ### 3. Smooth Tangent Graph $\psi_\varepsilon$ and $\varepsilon$-Uniform $C^{1,\eta}$ Bounds -/

section SmoothTangentGraph

variable {d : ℕ}

/-- Scalar profile $F(u) = 2 \Lambda_0 (u + \varepsilon^2)^{(1+\eta)/2} (1 + u)^{-\eta/2}$
evaluated at the squared tangential radius $u = \|v_\perp\|^2$. -/
private noncomputable def tangentProfile (η Λ₀ ε u : ℝ) : ℝ :=
  2 * Λ₀ * (u + ε ^ 2) ^ ((1 + η) / 2) * (1 + u) ^ (-(η / 2))

private noncomputable def tangentProfile' (η Λ₀ ε u : ℝ) : ℝ :=
  Λ₀ * ((1 + η) * (u + ε ^ 2) ^ ((η - 1) / 2) * (1 + u) ^ (-(η / 2)) -
    η * (u + ε ^ 2) ^ ((1 + η) / 2) * (1 + u) ^ (-(η / 2) - 1))

private noncomputable def tangentProfile'' (η Λ₀ ε u : ℝ) : ℝ :=
  Λ₀ * ((1 + η) * ((η - 1) / 2) * (u + ε ^ 2) ^ ((η - 3) / 2) * (1 + u) ^ (-(η / 2)) -
    (1 + η) * η * (u + ε ^ 2) ^ ((η - 1) / 2) * (1 + u) ^ (-(η / 2) - 1) +
    η * (η / 2 + 1) * (u + ε ^ 2) ^ ((1 + η) / 2) * (1 + u) ^ (-(η / 2) - 2))

private lemma hasDerivAt_tangentProfile {η Λ₀ ε u : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) :
    HasDerivAt (tangentProfile η Λ₀ ε) (tangentProfile' η Λ₀ ε u) u := by
  have ha : 0 < u + ε ^ 2 := by positivity
  have hb : 0 < 1 + u := by linarith
  have hd1 : HasDerivAt (fun s : ℝ ↦ (s + ε ^ 2) ^ ((1 + η) / 2))
      (((1 + η) / 2) * (u + ε ^ 2) ^ ((η - 1) / 2)) u := by
    have h := ((hasDerivAt_id u).add_const (ε ^ 2)).rpow_const
      (p := (1 + η) / 2) (Or.inl ha.ne')
    refine h.congr_deriv ?_
    simp only [id_eq, one_mul, show (1 + η) / 2 - 1 = (η - 1) / 2 by ring]
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (-(η / 2)))
      ((-(η / 2)) * (1 + u) ^ (-(η / 2) - 1)) u := by
    have h := ((hasDerivAt_id u).const_add (1 : ℝ)).rpow_const
      (p := -(η / 2)) (Or.inl hb.ne')
    refine h.congr_deriv ?_
    simp only [id_eq, one_mul]
  have hprod := (hd1.mul hd2).const_mul (2 * Λ₀)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · unfold tangentProfile; simp only [Pi.mul_apply]; ring
  · unfold tangentProfile'; ring

private lemma hasDerivAt_tangentProfile' {η Λ₀ ε u : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) :
    HasDerivAt (tangentProfile' η Λ₀ ε) (tangentProfile'' η Λ₀ ε u) u := by
  have ha : 0 < u + ε ^ 2 := by positivity
  have hb : 0 < 1 + u := by linarith
  have hda1 : HasDerivAt (fun s : ℝ ↦ (s + ε ^ 2) ^ ((η - 1) / 2))
      (((η - 1) / 2) * (u + ε ^ 2) ^ ((η - 3) / 2)) u := by
    have h := ((hasDerivAt_id u).add_const (ε ^ 2)).rpow_const
      (p := (η - 1) / 2) (Or.inl ha.ne')
    refine h.congr_deriv ?_
    simp only [id_eq, one_mul, show (η - 1) / 2 - 1 = (η - 3) / 2 by ring]
  have hdb1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (-(η / 2)))
      ((-(η / 2)) * (1 + u) ^ (-(η / 2) - 1)) u := by
    have h := ((hasDerivAt_id u).const_add (1 : ℝ)).rpow_const
      (p := -(η / 2)) (Or.inl hb.ne')
    refine h.congr_deriv ?_
    simp only [id_eq, one_mul]
  have hda2 : HasDerivAt (fun s : ℝ ↦ (s + ε ^ 2) ^ ((1 + η) / 2))
      (((1 + η) / 2) * (u + ε ^ 2) ^ ((η - 1) / 2)) u := by
    have h := ((hasDerivAt_id u).add_const (ε ^ 2)).rpow_const
      (p := (1 + η) / 2) (Or.inl ha.ne')
    refine h.congr_deriv ?_
    simp only [id_eq, one_mul, show (1 + η) / 2 - 1 = (η - 1) / 2 by ring]
  have hdb2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (-(η / 2) - 1))
      ((-(η / 2) - 1) * (1 + u) ^ (-(η / 2) - 2)) u := by
    have h := ((hasDerivAt_id u).const_add (1 : ℝ)).rpow_const
      (p := -(η / 2) - 1) (Or.inl hb.ne')
    refine h.congr_deriv ?_
    simp only [id_eq, one_mul, show -(η / 2) - 1 - 1 = -(η / 2) - 2 by ring]
  have ht1 := (hda1.mul hdb1).const_mul (1 + η)
  have ht2 := (hda2.mul hdb2).const_mul η
  have htot := (ht1.sub ht2).const_mul Λ₀
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · unfold tangentProfile'; simp only [Pi.sub_apply, Pi.mul_apply]; ring
  · unfold tangentProfile''; ring

private lemma tangentProfile'_bounds {η Λ₀ ε u : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hΛ₀ : 0 ≤ Λ₀) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hu : 0 ≤ u) :
    0 ≤ tangentProfile' η Λ₀ ε u ∧
      tangentProfile' η Λ₀ ε u ≤
        2 * Λ₀ * (u + ε ^ 2) ^ ((η - 1) / 2) * (1 + u) ^ (-(η / 2)) := by
  set a : ℝ := u + ε ^ 2
  set b : ℝ := 1 + u
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; linarith
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith
  have hfac : tangentProfile' η Λ₀ ε u =
      Λ₀ * a ^ ((η - 1) / 2) * b ^ (-(η / 2)) * (1 + η - η * (a / b)) := by
    unfold tangentProfile'
    have h1 : a ^ ((1 + η) / 2) = a ^ ((η - 1) / 2) * a := by
      rw [← Real.rpow_add_one ha.ne']; congr 1; ring
    have h2 : b ^ (-(η / 2) - 1) = b ^ (-(η / 2)) * b⁻¹ := by
      rw [Real.rpow_sub hb, Real.rpow_one, div_eq_mul_inv]
    rw [h1, h2]; ring
  rw [hfac]
  have hab_le1 : a / b ≤ 1 := (div_le_one hb).mpr hab
  have hab_nn : 0 ≤ a / b := div_nonneg ha.le hb.le
  have hbr_lo : 1 ≤ 1 + η - η * (a / b) := by nlinarith
  have hbr_hi : 1 + η - η * (a / b) ≤ 2 := by nlinarith
  have hbase_nn : 0 ≤ Λ₀ * a ^ ((η - 1) / 2) * b ^ (-(η / 2)) :=
    mul_nonneg (mul_nonneg hΛ₀ (Real.rpow_nonneg ha.le _)) (Real.rpow_nonneg hb.le _)
  exact ⟨mul_nonneg hbase_nn (by linarith), by nlinarith⟩

private lemma abs_tangentProfile''_le {η Λ₀ ε u : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hΛ₀ : 0 ≤ Λ₀) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hu : 0 ≤ u) :
    |tangentProfile'' η Λ₀ ε u| ≤ 5 * Λ₀ * (u + ε ^ 2) ^ ((η - 3) / 2) := by
  set a : ℝ := u + ε ^ 2
  set b : ℝ := 1 + u
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb1 : 1 ≤ b := by dsimp only [b]; linarith
  have hb : 0 < b := zero_lt_one.trans_le hb1
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith
  have hb_rpow_le1 : b ^ (-(η / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith)
  have hab_le1 : a / b ≤ 1 := (div_le_one hb).mpr hab
  have ha_pow1 : a ^ ((η - 1) / 2) = a ^ ((η - 3) / 2) * a := by
    rw [← Real.rpow_add_one ha.ne']; congr 1; ring
  have ha_pow2 : a ^ ((1 + η) / 2) = a ^ ((η - 3) / 2) * a ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add ha]; congr 1; ring
  have hb_pow1 : b ^ (-(η / 2) - 1) = b ^ (-(η / 2)) * b⁻¹ := by
    rw [Real.rpow_sub hb, Real.rpow_one, div_eq_mul_inv]
  have hb_pow2 : b ^ (-(η / 2) - 2) = b ^ (-(η / 2)) * (b ^ 2)⁻¹ := by
    rw [Real.rpow_sub hb, Real.rpow_two, div_eq_mul_inv]
  unfold tangentProfile''
  rw [abs_mul, abs_of_nonneg hΛ₀]
  have hA : |(1 + η) * ((η - 1) / 2) * a ^ ((η - 3) / 2) * b ^ (-(η / 2))| ≤
      1 * a ^ ((η - 3) / 2) := by
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg ha.le _),
      abs_of_nonneg (Real.rpow_nonneg hb.le _)]
    have hc : |1 + η| * |(η - 1) / 2| ≤ 1 := by
      rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]; nlinarith
    calc |1 + η| * |(η - 1) / 2| * a ^ ((η - 3) / 2) * b ^ (-(η / 2))
        ≤ 1 * a ^ ((η - 3) / 2) * 1 := by gcongr
      _ = 1 * a ^ ((η - 3) / 2) := by ring
  have hB : |(1 + η) * η * a ^ ((η - 1) / 2) * b ^ (-(η / 2) - 1)| ≤
      2 * a ^ ((η - 3) / 2) := by
    rw [ha_pow1, hb_pow1, abs_of_nonneg (by positivity)]
    have hrew : (1 + η) * η * (a ^ ((η - 3) / 2) * a) * (b ^ (-(η / 2)) * b⁻¹) =
        ((1 + η) * η) * (a / b) * b ^ (-(η / 2)) * a ^ ((η - 3) / 2) := by ring
    rw [hrew]
    have h1 : (1 + η) * η ≤ 2 := by nlinarith
    have h2 : ((1 + η) * η) * (a / b) * b ^ (-(η / 2)) ≤ 2 := by
      calc ((1 + η) * η) * (a / b) * b ^ (-(η / 2))
          ≤ 2 * 1 * 1 := by gcongr
        _ = 2 := by ring
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ha.le _)
  have hC : |η * (η / 2 + 1) * a ^ ((1 + η) / 2) * b ^ (-(η / 2) - 2)| ≤
      2 * a ^ ((η - 3) / 2) := by
    rw [ha_pow2, hb_pow2, abs_of_nonneg (by positivity)]
    have hrew :
        η * (η / 2 + 1) * (a ^ ((η - 3) / 2) * a ^ 2) * (b ^ (-(η / 2)) * (b ^ 2)⁻¹) =
        (η * (η / 2 + 1)) * (a / b) ^ 2 * b ^ (-(η / 2)) * a ^ ((η - 3) / 2) := by
      rw [div_pow, div_eq_mul_inv]; ring
    rw [hrew]
    have h1 : η * (η / 2 + 1) ≤ 2 := by nlinarith
    have h2 : (a / b) ^ 2 ≤ 1 := by nlinarith [div_nonneg ha.le hb.le]
    have h3 : (η * (η / 2 + 1)) * (a / b) ^ 2 * b ^ (-(η / 2)) ≤ 2 := by
      calc (η * (η / 2 + 1)) * (a / b) ^ 2 * b ^ (-(η / 2))
          ≤ 2 * 1 * 1 := by gcongr
        _ = 2 := by ring
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ha.le _)
  have htri :
      |(1 + η) * ((η - 1) / 2) * a ^ ((η - 3) / 2) * b ^ (-(η / 2)) -
        (1 + η) * η * a ^ ((η - 1) / 2) * b ^ (-(η / 2) - 1) +
        η * (η / 2 + 1) * a ^ ((1 + η) / 2) * b ^ (-(η / 2) - 2)| ≤
      5 * a ^ ((η - 3) / 2) := by
    have h1 := abs_add_le
      ((1 + η) * ((η - 1) / 2) * a ^ ((η - 3) / 2) * b ^ (-(η / 2)) -
        (1 + η) * η * a ^ ((η - 1) / 2) * b ^ (-(η / 2) - 1))
      (η * (η / 2 + 1) * a ^ ((1 + η) / 2) * b ^ (-(η / 2) - 2))
    have h2 := abs_sub
      ((1 + η) * ((η - 1) / 2) * a ^ ((η - 3) / 2) * b ^ (-(η / 2)))
      ((1 + η) * η * a ^ ((η - 1) / 2) * b ^ (-(η / 2) - 1))
    linarith
  calc Λ₀ * |(1 + η) * ((η - 1) / 2) * a ^ ((η - 3) / 2) * b ^ (-(η / 2)) -
        (1 + η) * η * a ^ ((η - 1) / 2) * b ^ (-(η / 2) - 1) +
        η * (η / 2 + 1) * a ^ ((1 + η) / 2) * b ^ (-(η / 2) - 2)|
      ≤ Λ₀ * (5 * a ^ ((η - 3) / 2)) := mul_le_mul_of_nonneg_left htri hΛ₀
    _ = 5 * Λ₀ * a ^ ((η - 3) / 2) := by ring

/-- Smooth $n$-invariant tangent graph
$$\psi_\varepsilon(v) :=
  2 \Lambda_0\,(\|v_\perp\|^2 + \varepsilon^2)^{(1+\eta)/2}\,(1 + \|v_\perp\|^2)^{-\eta/2}$$
where $v_\perp = v - \langle v, n \rangle n$. -/
noncomputable def tangentGraph (η Λ₀ : ℝ) (n : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * Λ₀ * (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) *
    (1 + ‖v - ⟪v, n⟫_ℝ • n‖ ^ 2) ^ (-(η / 2))

@[simp]
lemma tangentGraph_def (η Λ₀ : ℝ) (n : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    tangentGraph η Λ₀ n ε v =
      2 * Λ₀ * (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) *
        (1 + ‖v - ⟪v, n⟫_ℝ • n‖ ^ 2) ^ (-(η / 2)) := rfl

/-- Explicit gradient vector $\nabla \psi_\varepsilon(v)$ of `tangentGraph`. -/
noncomputable def tangentGraphGrad (η Λ₀ : ℝ) (n : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 * (Λ₀ * ((1 + η) * (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((η - 1) / 2) *
      (1 + ‖v - ⟪v, n⟫_ℝ • n‖ ^ 2) ^ (-(η / 2)) -
    η * (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) *
      (1 + ‖v - ⟪v, n⟫_ℝ • n‖ ^ 2) ^ (-(η / 2) - 1)))) • (v - ⟪v, n⟫_ℝ • n)

private lemma tangentGraph_eq_profile (η Λ₀ : ℝ) (n : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    tangentGraph η Λ₀ n ε v =
      tangentProfile η Λ₀ ε (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2) := rfl

private lemma tangentGraphGrad_eq_profile (η Λ₀ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    tangentGraphGrad η Λ₀ n ε v =
      (2 * tangentProfile' η Λ₀ ε (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2)) •
        (v - ⟪v, n⟫_ℝ • n) := rfl

lemma tangentGraph_nonneg {η Λ₀ ε : ℝ} (hΛ₀ : 0 ≤ Λ₀)
    (n v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ tangentGraph η Λ₀ n ε v := by
  rw [tangentGraph_def]; positivity

lemma tangentGraph_zero {η Λ₀ ε : ℝ} (hε : 0 < ε) (n : EuclideanSpace ℝ (Fin d)) :
    tangentGraph η Λ₀ n ε 0 = 2 * Λ₀ * ε ^ (1 + η) := by
  rw [tangentGraph_def]
  simp only [inner_zero_left, zero_smul, sub_zero, norm_zero, zero_pow two_ne_zero, zero_add,
    add_zero, Real.one_rpow, mul_one]
  rw [← Real.rpow_two, ← Real.rpow_mul hε.le]
  congr 2; ring

lemma tangentGraph_add_smul {η Λ₀ ε : ℝ} {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    tangentGraph η Λ₀ n ε (v + t • n) = tangentGraph η Λ₀ n ε v := by
  have hproj : (v + t • n) - ⟪v + t • n, n⟫_ℝ • n = v - ⟪v, n⟫_ℝ • n := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
      add_smul]
    abel
  rw [tangentGraph_def, tangentGraph_def, hproj]

lemma tangentGraph_le_rpow {η Λ₀ ε : ℝ} (hη₀ : 0 < η) (hΛ₀ : 0 ≤ Λ₀)
    (n v : EuclideanSpace ℝ (Fin d)) :
    tangentGraph η Λ₀ n ε v ≤
      2 * Λ₀ * (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) := by
  rw [tangentGraph_def]
  have hb : (1 + ‖v - ⟪v, n⟫_ℝ • n‖ ^ 2) ^ (-(η / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖v - ⟪v, n⟫_ℝ • n‖])
      (by linarith)
  have hnn :
      0 ≤ 2 * Λ₀ * (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) := by positivity
  exact mul_le_of_le_one_right hnn hb

/-- Strict global domination of every $C^{1,\eta}$ chart $\varphi$ by `tangentGraph`:
$|\varphi(v)| + \frac{1}{4}\Lambda_0 \varepsilon^{1+\eta} \le \psi_\varepsilon(v)$
for all $v \in \mathbb{R}^d$ and $\varepsilon \in (0, 1]$. -/
theorem abs_chart_add_le_tangentGraph {η Λ₀ ε : ℝ}
    {n : EuclideanSpace ℝ (Fin d)} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hΛ₀ : 0 < Λ₀) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hφ0 : φ 0 = 0) (hdiff : Differentiable ℝ φ) (hfd0 : fderiv ℝ φ 0 = 0)
    (hinv : ∀ v (t : ℝ), φ (v + t • n) = φ v)
    (hbd : ∀ u, ‖fderiv ℝ φ u‖ ≤ Λ₀)
    (hhol : ∀ u v, ‖fderiv ℝ φ u - fderiv ℝ φ v‖ ≤ Λ₀ * ‖u - v‖ ^ η)
    (v : EuclideanSpace ℝ (Fin d)) :
    |φ v| + (1 / 4 : ℝ) * Λ₀ * ε ^ (1 + η) ≤ tangentGraph η Λ₀ n ε v := by
  set w : EuclideanSpace ℝ (Fin d) := v - ⟪v, n⟫_ℝ • n
  have hφv : φ v = φ w := by
    have hv : v = w + ⟪v, n⟫_ℝ • n := by dsimp only [w]; abel
    rw [hv, hinv]
  rw [hφv]
  -- Mean value bounds `|φ w| ≤ Λ₀ * ‖w‖` and `|φ w| ≤ Λ₀ * ‖w‖^(1 + η)`.
  have hlin : |φ w| ≤ Λ₀ * ‖w‖ := by
    have hlip : LipschitzWith Λ₀.toNNReal φ :=
      lipschitzWith_of_nnNorm_fderiv_le hdiff fun u ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hΛ₀.le]; exact hbd u
    have h1 := hlip.dist_le_mul w 0
    simpa [Real.dist_eq, hφ0, dist_zero_right, Real.coe_toNNReal _ hΛ₀.le] using h1
  have hsup : |φ w| ≤ Λ₀ * ‖w‖ ^ (1 + η) := by
    let g : ℝ → ℝ := fun t ↦ φ (t • w)
    have hgd : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt g (fderiv ℝ φ (t • w) w) (Icc 0 1) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s • w) w t := by
          simpa using (hasDerivAt_id t).smul_const w
        exact ((hdiff (t • w)).hasFDerivAt.comp_hasDerivAt t h1).hasDerivWithinAt
    have hgb : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ φ (t • w) w‖ ≤ Λ₀ * ‖w‖ ^ (1 + η) :=
      fun t ht ↦ by
        have h1 : ‖fderiv ℝ φ (t • w)‖ ≤ Λ₀ * ‖t • w‖ ^ η := by
          simpa [hfd0] using hhol (t • w) 0
        have h2 : ‖t • w‖ ^ η ≤ ‖w‖ ^ η := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          exact Real.rpow_le_rpow (mul_nonneg ht.1 (norm_nonneg w))
            (mul_le_of_le_one_left (norm_nonneg w) ht.2) hη₀.le
        calc ‖fderiv ℝ φ (t • w) w‖
            ≤ ‖fderiv ℝ φ (t • w)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (Λ₀ * ‖w‖ ^ η) * ‖w‖ :=
              mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hΛ₀.le))
                (norm_nonneg w)
          _ = Λ₀ * (‖w‖ ^ η * ‖w‖) := by ring
          _ = Λ₀ * ‖w‖ ^ (1 + η) := by
              by_cases hw0 : ‖w‖ = 0
              · rw [hw0, Real.zero_rpow hη₀.ne', mul_zero,
                  Real.zero_rpow (by linarith : (1 : ℝ) + η ≠ 0)]
              · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
                rw [← Real.rpow_add_one hw_pos.ne']; congr 2; ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hgd hgb
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simpa [g, hφ0, Real.norm_eq_abs] using hmvt
  -- Lower bound `tangentGraph ≥ √2 * Λ₀ * ...` split at `‖w‖ ≤ 1` vs `1 < ‖w‖`.
  have hsqrt2 : (5 / 4 : ℝ) ≤ 2 * (2 : ℝ) ^ (-(η / 2)) := by
    have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(η / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : ((5 / 4 : ℝ)) ^ 2 ≤ (2 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (2 : ℝ)⁻¹ := by
        rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two,
          show -(1 / 2 : ℝ) * 2 = -1 by ring, Real.rpow_neg_one]
      rw [mul_pow, hsq]; norm_num
    have h3 : (5 / 4 : ℝ) ≤ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      nlinarith [Real.rpow_nonneg zero_le_two (-(1 / 2 : ℝ))]
    linarith
  rw [tangentGraph_def]
  change |φ w| + (1 / 4 : ℝ) * Λ₀ * ε ^ (1 + η) ≤
    2 * Λ₀ * (‖w‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) * (1 + ‖w‖ ^ 2) ^ (-(η / 2))
  rcases le_or_gt ‖w‖ 1 with hw1 | hw1
  · have hb_le : 1 + ‖w‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg w]
    have hb_ge : (2 : ℝ) ^ (-(η / 2)) ≤ (1 + ‖w‖ ^ 2) ^ (-(η / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb_le (by linarith)
    have ha_ge_w : ‖w‖ ^ (1 + η) ≤ (‖w‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) := by
      calc ‖w‖ ^ (1 + η)
          = (‖w‖ ^ 2) ^ ((1 + η) / 2) := by
            rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg w)]; congr 1; ring
        _ ≤ (‖w‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) :=
            Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg ε]) (by linarith)
    have ha_ge_e : ε ^ (1 + η) ≤ (‖w‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) := by
      calc ε ^ (1 + η)
          = (ε ^ 2) ^ ((1 + η) / 2) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hε₀.le]; congr 1; ring
        _ ≤ (‖w‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) :=
            Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg ‖w‖]) (by linarith)
    have hmain : (5 / 4 : ℝ) * Λ₀ * (‖w‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) ≤
        2 * Λ₀ * (‖w‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) * (1 + ‖w‖ ^ 2) ^ (-(η / 2)) := by
      have h1 : (5 / 4 : ℝ) * Λ₀ ≤ 2 * Λ₀ * (1 + ‖w‖ ^ 2) ^ (-(η / 2)) := by
        calc (5 / 4 : ℝ) * Λ₀ ≤ (2 * (2 : ℝ) ^ (-(η / 2))) * Λ₀ :=
              mul_le_mul_of_nonneg_right hsqrt2 hΛ₀.le
          _ ≤ (2 * (1 + ‖w‖ ^ 2) ^ (-(η / 2))) * Λ₀ := by gcongr
          _ = 2 * Λ₀ * (1 + ‖w‖ ^ 2) ^ (-(η / 2)) := by ring
      have h2 := mul_le_mul_of_nonneg_right h1
        (Real.rpow_nonneg (by positivity : 0 ≤ ‖w‖ ^ 2 + ε ^ 2) ((1 + η) / 2))
      linarith
    nlinarith [hsup, ha_ge_w, ha_ge_e, hΛ₀]
  · have hpos_w : 0 < ‖w‖ := zero_lt_one.trans hw1
    have hdiv_ge : (1 / 2 : ℝ) ≤ (‖w‖ ^ 2 + ε ^ 2) / (1 + ‖w‖ ^ 2) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      nlinarith [sq_nonneg ε]
    have hrew : (‖w‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) * (1 + ‖w‖ ^ 2) ^ (-(η / 2)) =
        (‖w‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) *
          ((‖w‖ ^ 2 + ε ^ 2) / (1 + ‖w‖ ^ 2)) ^ (η / 2) := by
      have ha_pos : 0 < ‖w‖ ^ 2 + ε ^ 2 := by positivity
      have hb_pos : 0 < 1 + ‖w‖ ^ 2 := by positivity
      rw [Real.div_rpow ha_pos.le hb_pos.le,
        div_eq_mul_inv ((‖w‖ ^ 2 + ε ^ 2) ^ (η / 2)),
        ← Real.rpow_neg hb_pos.le, ← mul_assoc, ← Real.rpow_add ha_pos]
      congr 2; ring
    have ha_ge : ‖w‖ ≤ (‖w‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) := by
      calc ‖w‖ = (‖w‖ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hpos_w.le]; norm_num
        _ ≤ (‖w‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg ε]) (by norm_num)
    have hq_ge : (2 : ℝ) ^ (-(η / 2)) ≤
        ((‖w‖ ^ 2 + ε ^ 2) / (1 + ‖w‖ ^ 2)) ^ (η / 2) := by
      rw [Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two, ← one_div]
      exact Real.rpow_le_rpow (by norm_num) hdiv_ge (by linarith)
    have hmain : (5 / 4 : ℝ) * Λ₀ * ‖w‖ ≤
        2 * Λ₀ * (‖w‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) * (1 + ‖w‖ ^ 2) ^ (-(η / 2)) := by
      rw [mul_assoc (2 * Λ₀), hrew]
      calc (5 / 4 : ℝ) * Λ₀ * ‖w‖
          ≤ (2 * (2 : ℝ) ^ (-(η / 2))) * Λ₀ * ‖w‖ := by gcongr
        _ = 2 * Λ₀ * (‖w‖ * (2 : ℝ) ^ (-(η / 2))) := by ring
        _ ≤ 2 * Λ₀ * ((‖w‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) *
              ((‖w‖ ^ 2 + ε ^ 2) / (1 + ‖w‖ ^ 2)) ^ (η / 2)) := by
            gcongr
    have he_le : ε ^ (1 + η) ≤ 1 := Real.rpow_le_one hε₀.le hε₁ (by linarith)
    nlinarith [hlin, hw1, he_le, hΛ₀]

/-- Fréchet differentiability of `tangentGraph` with explicit gradient `tangentGraphGrad`. -/
theorem hasFDerivAt_tangentGraph {η Λ₀ ε : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (tangentGraph η Λ₀ n ε)
      (innerSL ℝ (tangentGraphGrad η Λ₀ n ε v)) v := by
  let P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ n).smulRight n
  have hP_apply : ∀ z, P z = z - ⟪z, n⟫_ℝ • n := fun z ↦ by
    simp [P, ContinuousLinearMap.smulRight_apply, real_inner_comm n z]
  have hP_symm : ∀ z w, ⟪P z, P w⟫_ℝ = ⟪P z, w⟫_ℝ := fun z w ↦ by
    have horth : ⟪z - ⟪z, n⟫_ℝ • n, n⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow,
        mul_one, sub_self]
    rw [hP_apply z, hP_apply w, inner_sub_right, real_inner_smul_right, horth, mul_zero,
      sub_zero]
  have hsq : HasFDerivAt (fun z ↦ ‖P z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (P v)) v := by
    have h1 : HasFDerivAt (fun z ↦ ⟪P z, P z⟫_ℝ)
        (innerSL ℝ (P v) ∘L P + innerSL ℝ (P v) ∘L P) v := by
      have h := (P.hasFDerivAt (x := v)).inner ℝ (P.hasFDerivAt (x := v))
      convert h using 1
      ext h'; simp [real_inner_comm]
    have heq : (fun z ↦ ‖P z‖ ^ 2) = fun z ↦ ⟪P z, P z⟫_ℝ := by
      ext z; exact (real_inner_self_eq_norm_sq (P z)).symm
    rw [heq]
    convert h1 using 1
    ext h'; simp [hP_symm, two_mul]
  have hcomp := (hasDerivAt_tangentProfile (η := η) (Λ₀ := Λ₀) hε
    (sq_nonneg ‖P v‖)).comp_hasFDerivAt v hsq
  have hfun :
      (tangentProfile η Λ₀ ε ∘ fun z ↦ ‖P z‖ ^ 2) = tangentGraph η Λ₀ n ε := by
    ext z
    dsimp only [Function.comp_apply]
    rw [tangentGraph_eq_profile, hP_apply]
  rw [hfun] at hcomp
  convert hcomp using 1
  ext h'
  simp [tangentGraphGrad_eq_profile, hP_apply]
  ring

lemma differentiable_tangentGraph {η Λ₀ ε : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (hε : 0 < ε) :
    Differentiable ℝ (tangentGraph η Λ₀ n ε) :=
  fun v ↦ (hasFDerivAt_tangentGraph hn hε v).differentiableAt

lemma fderiv_tangentGraph {η Λ₀ ε : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (tangentGraph η Λ₀ n ε) v = innerSL ℝ (tangentGraphGrad η Λ₀ n ε v) :=
  (hasFDerivAt_tangentGraph hn hε v).fderiv

/-- Global gradient norm bounds for `tangentGraph`:
$\|\nabla \psi_\varepsilon(v)\| \le 4 \Lambda_0$ and
$\|\nabla \psi_\varepsilon(v)\| \le 4 \Lambda_0 (\|v_\perp\|^2 + \varepsilon^2)^{\eta/2}$. -/
theorem norm_tangentGraphGrad_bounds {η Λ₀ ε : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hΛ₀ : 0 ≤ Λ₀) (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (v : EuclideanSpace ℝ (Fin d)) :
    ‖tangentGraphGrad η Λ₀ n ε v‖ ≤ 4 * Λ₀ ∧
      ‖tangentGraphGrad η Λ₀ n ε v‖ ≤
        4 * Λ₀ * (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ (η / 2) := by
  set w : EuclideanSpace ℝ (Fin d) := v - ⟪v, n⟫_ℝ • n
  set a : ℝ := ‖w‖ ^ 2 + ε ^ 2
  set b : ℝ := 1 + ‖w‖ ^ 2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb1 : 1 ≤ b := by dsimp only [b]; linarith [sq_nonneg ‖w‖]
  have hb : 0 < b := zero_lt_one.trans_le hb1
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith
  obtain ⟨hF'_nn, hF'_le⟩ :=
    tangentProfile'_bounds hη₀ hη₁ hΛ₀ hε₀ hε₁ (sq_nonneg ‖w‖)
  have hnorm : ‖tangentGraphGrad η Λ₀ n ε v‖ =
      2 * tangentProfile' η Λ₀ ε (‖w‖ ^ 2) * ‖w‖ := by
    rw [tangentGraphGrad_eq_profile]
    change ‖(2 * tangentProfile' η Λ₀ ε (‖w‖ ^ 2)) • w‖ = _
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two hF'_nn)]
  have hwa : ‖w‖ ≤ a ^ (1 / 2 : ℝ) := by
    calc ‖w‖ = (‖w‖ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg w)]; norm_num
      _ ≤ a ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg _) (by dsimp only [a]; linarith [sq_nonneg ε]) (by norm_num)
  have hstep :
      ‖tangentGraphGrad η Λ₀ n ε v‖ ≤ 4 * Λ₀ * a ^ (η / 2) * b ^ (-(η / 2)) := by
    rw [hnorm]
    calc 2 * tangentProfile' η Λ₀ ε (‖w‖ ^ 2) * ‖w‖
        ≤ 2 * (2 * Λ₀ * a ^ ((η - 1) / 2) * b ^ (-(η / 2))) * a ^ (1 / 2 : ℝ) := by
          gcongr
      _ = 4 * Λ₀ * (a ^ ((η - 1) / 2) * a ^ (1 / 2 : ℝ)) * b ^ (-(η / 2)) := by ring
      _ = 4 * Λ₀ * a ^ (η / 2) * b ^ (-(η / 2)) := by
          rw [← Real.rpow_add ha]; congr 3; ring
  have h1 : ‖tangentGraphGrad η Λ₀ n ε v‖ ≤ 4 * Λ₀ := by
    refine hstep.trans ?_
    have hq : a ^ (η / 2) * b ^ (-(η / 2)) ≤ 1 := by
      rw [Real.rpow_neg hb.le, ← div_eq_mul_inv, ← Real.div_rpow ha.le hb.le]
      exact Real.rpow_le_one (div_nonneg ha.le hb.le) ((div_le_one hb).mpr hab) (by linarith)
    calc 4 * Λ₀ * a ^ (η / 2) * b ^ (-(η / 2))
        = 4 * Λ₀ * (a ^ (η / 2) * b ^ (-(η / 2))) := by ring
      _ ≤ 4 * Λ₀ * 1 := mul_le_mul_of_nonneg_left hq (by linarith)
      _ = 4 * Λ₀ := mul_one _
  have h2 : ‖tangentGraphGrad η Λ₀ n ε v‖ ≤ 4 * Λ₀ * a ^ (η / 2) := by
    refine hstep.trans ?_
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith))
  exact ⟨h1, h2⟩

lemma norm_fderiv_tangentGraph_le {η Λ₀ ε : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hΛ₀ : 0 ≤ Λ₀) (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (v : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (tangentGraph η Λ₀ n ε) v‖ ≤ 4 * Λ₀ := by
  rw [fderiv_tangentGraph hn hε₀, innerSL_apply_norm]
  exact (norm_tangentGraphGrad_bounds hη₀ hη₁ hΛ₀ hε₀ hε₁ v).1

/-- Directional second-derivative bound along $t \mapsto \psi_\varepsilon(v + t h)$:
$|g''(t)| \le 24 \Lambda_0 (\|(v + t h)_\perp\|^2 + \varepsilon^2)^{(\eta - 1)/2} \|h\|^2$. -/
private lemma tangentGraph_line_derivs {η Λ₀ ε : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hΛ₀ : 0 ≤ Λ₀) (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (v h : EuclideanSpace ℝ (Fin d)) :
    let g : ℝ → ℝ := fun t ↦ tangentGraph η Λ₀ n ε (v + t • h)
    let g' : ℝ → ℝ := fun t ↦ ⟪tangentGraphGrad η Λ₀ n ε (v + t • h), h⟫_ℝ
    (∀ t, HasDerivAt g (g' t) t) ∧
    (∃ g'' : ℝ → ℝ, (∀ t, HasDerivAt g' (g'' t) t) ∧
      ∀ t, |g'' t| ≤
        24 * Λ₀ *
          (‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((η - 1) / 2) *
          ‖h‖ ^ 2) := by
  intro g g'
  set vp : EuclideanSpace ℝ (Fin d) := v - ⟪v, n⟫_ℝ • n
  set hp : EuclideanSpace ℝ (Fin d) := h - ⟪h, n⟫_ℝ • n
  have hproj : ∀ t : ℝ,
      (v + t • h) - ⟪v + t • h, n⟫_ℝ • n = vp + t • hp := fun t ↦ by
    dsimp only [vp, hp]
    rw [inner_add_left, real_inner_smul_left, add_smul, smul_sub, smul_smul]; abel
  have hhp_le : ‖hp‖ ≤ ‖h‖ := by
    have hsq : ‖hp‖ ^ 2 + ⟪h, n⟫_ℝ ^ 2 = ‖h‖ ^ 2 := by
      dsimp only [hp]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs,
        real_inner_smul_right]
      ring
    nlinarith [norm_nonneg hp, norm_nonneg h, sq_nonneg ⟪h, n⟫_ℝ]
  have hinner_hp : ∀ z : EuclideanSpace ℝ (Fin d), ⟪z - ⟪z, n⟫_ℝ • n, h⟫_ℝ =
      ⟪z - ⟪z, n⟫_ℝ • n, hp⟫_ℝ := fun z ↦ by
    have horth : ⟪z - ⟪z, n⟫_ℝ • n, n⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow,
        mul_one, sub_self]
    dsimp only [hp]
    rw [inner_sub_right, real_inner_smul_right, horth, mul_zero, sub_zero]
  let u : ℝ → ℝ := fun t ↦ ‖vp + t • hp‖ ^ 2
  let u' : ℝ → ℝ := fun t ↦ 2 * ⟪vp + t • hp, hp⟫_ℝ
  have hu_eq : ∀ t,
      u t = ‖vp‖ ^ 2 + 2 * t * ⟪vp, hp⟫_ℝ + t ^ 2 * ‖hp‖ ^ 2 := fun t ↦ by
    dsimp only [u]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hu_deriv : ∀ t, HasDerivAt u (u' t) t := fun t ↦ by
    have h1 :
        HasDerivAt (fun s : ℝ ↦ ‖vp‖ ^ 2 + 2 * s * ⟪vp, hp⟫_ℝ + s ^ 2 * ‖hp‖ ^ 2)
          (2 * ⟪vp, hp⟫_ℝ + 2 * t * ‖hp‖ ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 2 * s * ⟪vp, hp⟫_ℝ) (2 * ⟪vp, hp⟫_ℝ) t := by
        simpa [mul_assoc, mul_comm] using (hasDerivAt_id t).const_mul (2 * ⟪vp, hp⟫_ℝ)
      have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖hp‖ ^ 2) (2 * t * ‖hp‖ ^ 2) t := by
        simpa [mul_assoc] using (hasDerivAt_pow 2 t).mul_const (‖hp‖ ^ 2)
      exact ((ha.const_add (‖vp‖ ^ 2)).add hb).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hu_fun :
        u = fun s ↦ ‖vp‖ ^ 2 + 2 * s * ⟪vp, hp⟫_ℝ + s ^ 2 * ‖hp‖ ^ 2 := funext hu_eq
    rw [hu_fun]
    refine h1.congr_deriv ?_
    dsimp only [u']
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hu'_deriv : ∀ t, HasDerivAt u' (2 * ‖hp‖ ^ 2) t := fun t ↦ by
    have heq : u' = fun s : ℝ ↦ 2 * ⟪vp, hp⟫_ℝ + (2 * ‖hp‖ ^ 2) * s := by
      ext s; dsimp only [u']
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    rw [heq]
    simpa using ((hasDerivAt_id t).const_mul (2 * ‖hp‖ ^ 2)).const_add (2 * ⟪vp, hp⟫_ℝ)
  have hg_eq : g = fun t ↦ tangentProfile η Λ₀ ε (u t) := by
    ext t; dsimp only [g, u]; rw [tangentGraph_eq_profile, hproj t]
  have hg'_eq : g' = fun t ↦ tangentProfile' η Λ₀ ε (u t) * u' t := by
    ext t; dsimp only [g', u, u']
    rw [tangentGraphGrad_eq_profile, real_inner_smul_left, hinner_hp, hproj t]; ring
  have hgd : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    rw [hg_eq, hg'_eq]
    exact (hasDerivAt_tangentProfile (η := η) (Λ₀ := Λ₀) hε₀
      (sq_nonneg ‖vp + t • hp‖)).comp t (hu_deriv t)
  refine ⟨hgd, fun t ↦ tangentProfile'' η Λ₀ ε (u t) * (u' t) ^ 2 +
      tangentProfile' η Λ₀ ε (u t) * (2 * ‖hp‖ ^ 2), fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hg'_eq]
    have h1 := (hasDerivAt_tangentProfile' (η := η) (Λ₀ := Λ₀) hε₀
      (sq_nonneg ‖vp + t • hp‖)).comp t (hu_deriv t)
    have h2 := h1.mul (hu'_deriv t)
    exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp only [Function.comp_apply, u]; ring)
  · rw [hproj t]
    set a : ℝ := u t + ε ^ 2
    have ha : 0 < a := by dsimp only [a, u]; positivity
    have hu_le_a : u t ≤ a := by dsimp only [a]; linarith [sq_nonneg ε]
    have hu'_sq : (u' t) ^ 2 ≤ 4 * a * ‖h‖ ^ 2 := by
      have hcs : |⟪vp + t • hp, hp⟫_ℝ| ≤ ‖vp + t • hp‖ * ‖hp‖ :=
        abs_real_inner_le_norm _ _
      have hsq1 : (u' t) ^ 2 ≤ 4 * u t * ‖hp‖ ^ 2 := by
        dsimp only [u', u]
        have h1 : ⟪vp + t • hp, hp⟫_ℝ ^ 2 ≤ (‖vp + t • hp‖ * ‖hp‖) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
        nlinarith
      calc (u' t) ^ 2 ≤ 4 * u t * ‖hp‖ ^ 2 := hsq1
        _ ≤ 4 * a * ‖h‖ ^ 2 := by
          have h1 : ‖hp‖ ^ 2 ≤ ‖h‖ ^ 2 := by nlinarith [norm_nonneg hp, norm_nonneg h]
          nlinarith [sq_nonneg ‖hp‖, sq_nonneg ‖h‖]
    have hF'' :=
      abs_tangentProfile''_le hη₀ hη₁ hΛ₀ hε₀ hε₁ (sq_nonneg ‖vp + t • hp‖)
    obtain ⟨hF'_nn, hF'_le⟩ :=
      tangentProfile'_bounds hη₀ hη₁ hΛ₀ hε₀ hε₁ (sq_nonneg ‖vp + t • hp‖)
    have hF'_le' : |tangentProfile' η Λ₀ ε (u t)| ≤ 2 * Λ₀ * a ^ ((η - 1) / 2) := by
      rw [abs_of_nonneg hF'_nn]
      refine hF'_le.trans ?_
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖vp + t • hp‖])
          (by linarith))
    have ht1 : |tangentProfile'' η Λ₀ ε (u t) * (u' t) ^ 2| ≤
        20 * Λ₀ * a ^ ((η - 1) / 2) * ‖h‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (u' t))]
      calc |tangentProfile'' η Λ₀ ε (u t)| * (u' t) ^ 2
          ≤ (5 * Λ₀ * a ^ ((η - 3) / 2)) * (4 * a * ‖h‖ ^ 2) := by gcongr
        _ = 20 * Λ₀ * (a ^ ((η - 3) / 2) * a) * ‖h‖ ^ 2 := by ring
        _ = 20 * Λ₀ * a ^ ((η - 1) / 2) * ‖h‖ ^ 2 := by
            rw [← Real.rpow_add_one ha.ne']; congr 3; ring
    have ht2 : |tangentProfile' η Λ₀ ε (u t) * (2 * ‖hp‖ ^ 2)| ≤
        4 * Λ₀ * a ^ ((η - 1) / 2) * ‖h‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖hp‖ ^ 2)]
      have hhp2 : ‖hp‖ ^ 2 ≤ ‖h‖ ^ 2 := by nlinarith [norm_nonneg hp, norm_nonneg h]
      calc |tangentProfile' η Λ₀ ε (u t)| * (2 * ‖hp‖ ^ 2)
          ≤ (2 * Λ₀ * a ^ ((η - 1) / 2)) * (2 * ‖h‖ ^ 2) := by gcongr
        _ = 4 * Λ₀ * a ^ ((η - 1) / 2) * ‖h‖ ^ 2 := by ring
    exact (abs_add_le _ _).trans (by linarith)

/-- Global second-difference bound for `tangentGraph`:
$|\psi_\varepsilon(v + h) + \psi_\varepsilon(v - h) - 2 \psi_\varepsilon(v)|
  \le 24 \Lambda_0 \varepsilon^{\eta - 1} \|h\|^2$. -/
theorem tangentGraph_second_diff_le {η Λ₀ ε : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hΛ₀ : 0 ≤ Λ₀)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (v h : EuclideanSpace ℝ (Fin d)) :
    |tangentGraph η Λ₀ n ε (v + h) + tangentGraph η Λ₀ n ε (v - h) -
        2 * tangentGraph η Λ₀ n ε v| ≤
      24 * Λ₀ * ε ^ (η - 1) * ‖h‖ ^ 2 := by
  obtain ⟨hgd, g'', hg''d, hg''b⟩ :=
    tangentGraph_line_derivs hn hη₀ hη₁ hΛ₀ hε₀ hε₁ v h
  let g : ℝ → ℝ := fun t ↦ tangentGraph η Λ₀ n ε (v + t • h)
  let g' : ℝ → ℝ := fun t ↦ ⟪tangentGraphGrad η Λ₀ n ε (v + t • h), h⟫_ℝ
  have hM : ∀ t : ℝ, ‖g'' t‖ ≤ 24 * Λ₀ * ε ^ (η - 1) * ‖h‖ ^ 2 := fun t ↦ by
    rw [Real.norm_eq_abs]
    refine (hg''b t).trans ?_
    have ha_ge : ε ^ 2 ≤ ‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ^ 2 + ε ^ 2 := by
      linarith [sq_nonneg ‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖]
    have hpow :
        (‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((η - 1) / 2) ≤
          ε ^ (η - 1) := by
      calc (‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((η - 1) / 2)
          ≤ (ε ^ 2) ^ ((η - 1) / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε₀) ha_ge (by linarith)
        _ = ε ^ (η - 1) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hε₀.le]; congr 1; ring
    gcongr
  let F : ℝ → ℝ := fun t ↦ g t + g (-t) - 2 * g 0
  let F' : ℝ → ℝ := fun t ↦ g' t - g' (-t)
  have hFd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (F' t) (Icc 0 1) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ g (-s)) (-g' (-t)) t :=
      (((hgd (-t)).comp t (hasDerivAt_neg t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have h2 := ((hgd t).add h1).sub_const (2 * g 0)
    exact ((h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp only [F']; ring)).hasDerivWithinAt
  have hFb : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖F' t‖ ≤ 2 * (24 * Λ₀ * ε ^ (η - 1) * ‖h‖ ^ 2) * t :=
    fun t ht ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc (-t) t) (f := g') (f' := g'')
        (fun s _ ↦ (hg''d s).hasDerivWithinAt) (fun s _ ↦ hM s)
        (convex_Icc (-t) t) (x := -t) (y := t)
        ⟨le_rfl, by linarith [ht.1]⟩ ⟨by linarith [ht.1], le_rfl⟩
      have hdist : ‖t - (-t)‖ = 2 * t := by
        rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by linarith [ht.1])]
      rw [hdist] at hmvt
      have : 24 * Λ₀ * ε ^ (η - 1) * ‖h‖ ^ 2 * (2 * t) =
          2 * (24 * Λ₀ * ε ^ (η - 1) * ‖h‖ ^ 2) * t := by ring
      linarith
  let M : ℝ := 24 * Λ₀ * ε ^ (η - 1) * ‖h‖ ^ 2
  have hpos_dom : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ ↦ M * s ^ 2 - F s)
      (2 * M * t - F' t) (Icc 0 1) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ M * s ^ 2) (2 * M * t) t :=
      ((hasDerivAt_pow 2 t).const_mul M).congr_deriv (by ring)
    exact (h1.hasDerivWithinAt).sub (hFd t ht)
  have hneg_dom : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ ↦ M * s ^ 2 + F s)
      (2 * M * t + F' t) (Icc 0 1) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ M * s ^ 2) (2 * M * t) t :=
      ((hasDerivAt_pow 2 t).const_mul M).congr_deriv (by ring)
    exact (h1.hasDerivWithinAt).add (hFd t ht)
  have hmono1 : MonotoneOn (fun s : ℝ ↦ M * s ^ 2 - F s) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ 2 * M * t - F' t)
      (convex_Icc 0 1)
      (fun t ht ↦ (hpos_dom t ht).continuousWithinAt)
      (fun t ht ↦ (hpos_dom t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ by
        have h := hFb t (interior_subset ht)
        rw [Real.norm_eq_abs] at h
        linarith [(abs_le.mp h).2])
  have hmono2 : MonotoneOn (fun s : ℝ ↦ M * s ^ 2 + F s) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ 2 * M * t + F' t)
      (convex_Icc 0 1)
      (fun t ht ↦ (hneg_dom t ht).continuousWithinAt)
      (fun t ht ↦ (hneg_dom t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ by
        have h := hFb t (interior_subset ht)
        rw [Real.norm_eq_abs] at h
        linarith [(abs_le.mp h).1])
  have hF0 : F 0 = 0 := by dsimp only [F]; simp; ring
  have h1 := hmono1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h2 := hmono2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [hF0, zero_pow two_ne_zero, mul_zero, sub_zero, add_zero, one_pow, mul_one] at h1 h2
  have hF1 : F 1 = tangentGraph η Λ₀ n ε (v + h) + tangentGraph η Λ₀ n ε (v - h) -
      2 * tangentGraph η Λ₀ n ε v := by
    dsimp only [F, g]; simp [sub_eq_add_neg]
  rw [← hF1, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **$\varepsilon$-uniform $C^{1,\eta}$ Taylor bound for `tangentGraph`**:
$$|\psi_\varepsilon(v + h) - \psi_\varepsilon(v) - \langle \nabla \psi_\varepsilon(v), h \rangle|
  \le 24 \Lambda_0 \|h\|^{1 + \eta}$$
for all $v, h \in \mathbb{R}^d$ and all $\varepsilon \in (0, 1]$. -/
theorem tangentGraph_taylor_le {η Λ₀ ε : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hΛ₀ : 0 ≤ Λ₀) (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (v h : EuclideanSpace ℝ (Fin d)) :
    |tangentGraph η Λ₀ n ε (v + h) - tangentGraph η Λ₀ n ε v -
        ⟪tangentGraphGrad η Λ₀ n ε v, h⟫_ℝ| ≤
      24 * Λ₀ * ‖h‖ ^ (1 + η) := by
  by_cases hh0 : ‖h‖ = 0
  · have hzero : h = 0 := norm_eq_zero.mp hh0
    subst hzero; simp [Real.zero_rpow (by linarith : (1 : ℝ) + η ≠ 0)]
  have hh_pos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
  obtain ⟨hgd, g'', hg''d, hg''b⟩ :=
    tangentGraph_line_derivs hn hη₀ hη₁ hΛ₀ hε₀ hε₁ v h
  let g : ℝ → ℝ := fun t ↦ tangentGraph η Λ₀ n ε (v + t • h)
  let g' : ℝ → ℝ := fun t ↦ ⟪tangentGraphGrad η Λ₀ n ε (v + t • h), h⟫_ℝ
  let R : ℝ → ℝ := fun t ↦ g t - g 0 - t * g' 0
  have hRd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt R (g' t - g' 0) (Icc 0 1) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s * g' 0) (g' 0) t := by
      simpa using (hasDerivAt_id t).mul_const (g' 0)
    exact (((hgd t).sub_const (g 0)).sub hlin).hasDerivWithinAt
  have hR0 : R 0 = 0 := by dsimp only [R]; ring
  have hR1 : R 1 = tangentGraph η Λ₀ n ε (v + h) - tangentGraph η Λ₀ n ε v -
      ⟪tangentGraphGrad η Λ₀ n ε v, h⟫_ℝ := by
    dsimp only [R, g, g']; simp
  set r₀ : ℝ := Real.sqrt (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hproj_norm : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖z - ⟪z, n⟫_ℝ • n‖ ≤ ‖z‖ := fun z ↦ by
    have hsq : ‖z - ⟪z, n⟫_ℝ • n‖ ^ 2 + ⟪z, n⟫_ℝ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs,
        real_inner_smul_right]; ring
    nlinarith [norm_nonneg (z - ⟪z, n⟫_ℝ • n), norm_nonneg z, sq_nonneg ⟪z, n⟫_ℝ]
  rcases le_or_gt ‖h‖ (r₀ / 2) with hsmall | hbig
  · -- Small step: `‖(v + t h)_⊥‖^2 + ε^2 ≥ (r₀ / 2)^2 ≥ ‖h‖^2` on `[0, 1]`.
    have hlow : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖h‖ ^ 2 ≤
          ‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ^ 2 + ε ^ 2 := fun t ht ↦ by
      set vp := v - ⟪v, n⟫_ℝ • n
      set hp := h - ⟪h, n⟫_ℝ • n
      have heq : (v + t • h) - ⟪v + t • h, n⟫_ℝ • n = vp + t • hp := by
        dsimp only [vp, hp]
        rw [inner_add_left, real_inner_smul_left, add_smul, smul_sub, smul_smul]; abel
      rw [heq]
      have hthp : ‖t • hp‖ ≤ ‖h‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg hp) ht.2).trans (hproj_norm h)
      have htri : ‖vp‖ - ‖h‖ ≤ ‖vp + t • hp‖ := by
        have h1 : ‖vp‖ ≤ ‖vp + t • hp‖ + ‖t • hp‖ := by
          have := norm_add_le (vp + t • hp) (-(t • hp))
          simpa [norm_neg] using this
        linarith
      have hr₀_sq : r₀ ^ 2 = ‖vp‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      by_cases hvph : ‖vp‖ ≤ ‖h‖
      · have he2 : 3 * ‖h‖ ^ 2 ≤ ε ^ 2 := by nlinarith [hsmall, hr₀_sq, norm_nonneg vp]
        linarith [sq_nonneg ‖vp + t • hp‖, sq_nonneg ‖h‖]
      · have hpos_diff : 0 ≤ ‖vp‖ - ‖h‖ := by linarith
        have hsq1 : (‖vp‖ - ‖h‖) ^ 2 ≤ ‖vp + t • hp‖ ^ 2 := by
          nlinarith [norm_nonneg (vp + t • hp)]
        have h2 : ‖vp‖ ≤ r₀ := by
          have : ‖vp‖ ^ 2 ≤ r₀ ^ 2 := by linarith [hr₀_sq, sq_nonneg ε]
          nlinarith [norm_nonneg vp, hr₀_pos.le]
        -- `(r₀ - ‖h‖)^2 ≥ (r₀ / 2)^2 ≥ ‖h‖^2`.
        nlinarith [hsmall, hr₀_sq, h2, hsq1, hh_pos.le]
    have hg''_bd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖g'' t‖ ≤ 24 * Λ₀ * ‖h‖ ^ (1 + η) := fun t ht ↦ by
      rw [Real.norm_eq_abs]
      refine (hg''b t).trans ?_
      have hpow :
          (‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((η - 1) / 2) ≤
            ‖h‖ ^ (η - 1) := by
        calc (‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((η - 1) / 2)
            ≤ (‖h‖ ^ 2) ^ ((η - 1) / 2) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hh_pos) (hlow t ht) (by linarith)
          _ = ‖h‖ ^ (η - 1) := by
              rw [← Real.rpow_two, ← Real.rpow_mul hh_pos.le]; congr 1; ring
      calc 24 * Λ₀ *
            (‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((η - 1) / 2) *
              ‖h‖ ^ 2
          ≤ 24 * Λ₀ * ‖h‖ ^ (η - 1) * ‖h‖ ^ 2 := by gcongr
        _ = 24 * Λ₀ * (‖h‖ ^ (η - 1) * ‖h‖ ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
        _ = 24 * Λ₀ * ‖h‖ ^ (1 + η) := by
            rw [← Real.rpow_add hh_pos]; congr 2; ring
    have hg'_bd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖g' t - g' 0‖ ≤ 24 * Λ₀ * ‖h‖ ^ (1 + η) := fun t ht ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc 0 1) (f := g') (f' := g'')
        (fun s _ ↦ (hg''d s).hasDerivWithinAt) hg''_bd
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ht
      rw [sub_zero, Real.norm_of_nonneg ht.1] at hmvt
      exact hmvt.trans (mul_le_of_le_one_right (by positivity) ht.2)
    have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hRd hg'_bd
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simpa [hR0, hR1, Real.norm_eq_abs] using hmvt2
  · -- Large step: `r₀ < 2 ‖h‖`, bound `‖∇ψ_ε(v + t h)‖` and `‖∇ψ_ε(v)‖`.
    have hr₀_sq : r₀ ^ 2 = ‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hgr0 : |g' 0| ≤ 4 * Λ₀ * (2 * ‖h‖) ^ η * ‖h‖ := by
      dsimp only [g']
      rw [zero_smul, add_zero]
      have h1 := (abs_real_inner_le_norm (tangentGraphGrad η Λ₀ n ε v) h).trans
        (mul_le_mul_of_nonneg_right
          (norm_tangentGraphGrad_bounds (n := n) hη₀ hη₁ hΛ₀ hε₀ hε₁ v).2
          (norm_nonneg h))
      have hpow :
          (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ (η / 2) ≤ (2 * ‖h‖) ^ η := by
        rw [← hr₀_sq, ← Real.rpow_two, ← Real.rpow_mul hr₀_pos.le,
          show (2 : ℝ) * (η / 2) = η by ring]
        exact Real.rpow_le_rpow hr₀_pos.le (by linarith) hη₀.le
      calc |⟪tangentGraphGrad η Λ₀ n ε v, h⟫_ℝ|
          ≤ 4 * Λ₀ * (‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ (η / 2) * ‖h‖ := h1
        _ ≤ 4 * Λ₀ * (2 * ‖h‖) ^ η * ‖h‖ := by gcongr
    have hgrt : ∀ t ∈ Icc (0 : ℝ) 1,
        |g' t| ≤ 4 * Λ₀ * (3 * ‖h‖) ^ η * ‖h‖ := fun t ht ↦ by
      dsimp only [g']
      have h1 := (abs_real_inner_le_norm (tangentGraphGrad η Λ₀ n ε (v + t • h)) h).trans
        (mul_le_mul_of_nonneg_right
          (norm_tangentGraphGrad_bounds (n := n) hη₀ hη₁ hΛ₀ hε₀ hε₁ (v + t • h)).2
          (norm_nonneg h))
      have hvp_le : ‖v - ⟪v, n⟫_ℝ • n‖ ≤ r₀ := by
        have hvp2 : ‖v - ⟪v, n⟫_ℝ • n‖ ^ 2 ≤ r₀ ^ 2 := by
          linarith [hr₀_sq, sq_nonneg ε]
        nlinarith [norm_nonneg (v - ⟪v, n⟫_ℝ • n), hr₀_pos.le]
      have hproj_tri :
          ‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ≤
            ‖v - ⟪v, n⟫_ℝ • n‖ + ‖h‖ := by
        have heq : (v + t • h) - ⟪v + t • h, n⟫_ℝ • n =
            (v - ⟪v, n⟫_ℝ • n) + t • (h - ⟪h, n⟫_ℝ • n) := by
          rw [inner_add_left, real_inner_smul_left, add_smul, smul_sub, smul_smul]; abel
        rw [heq]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hproj_norm h)
      have ha_le :
          ‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ^ 2 + ε ^ 2 ≤
            (3 * ‖h‖) ^ 2 := by
        have hsq1 : ‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ^ 2 ≤
            (‖v - ⟪v, n⟫_ℝ • n‖ + ‖h‖) ^ 2 := by
          nlinarith [norm_nonneg ((v + t • h) - ⟪v + t • h, n⟫_ℝ • n),
            norm_nonneg (v - ⟪v, n⟫_ℝ • n), hh_pos.le]
        nlinarith [hr₀_sq, hvp_le, hbig, hh_pos.le, hsq1]
      have hpow : (‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ (η / 2) ≤
          (3 * ‖h‖) ^ η := by
        calc (‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ (η / 2)
            ≤ ((3 * ‖h‖) ^ 2) ^ (η / 2) :=
              Real.rpow_le_rpow (by positivity) ha_le (by linarith)
          _ = (3 * ‖h‖) ^ η := by
              rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; congr 1; ring
      calc |⟪tangentGraphGrad η Λ₀ n ε (v + t • h), h⟫_ℝ|
          ≤ 4 * Λ₀ *
              (‖(v + t • h) - ⟪v + t • h, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ (η / 2) *
                ‖h‖ := h1
        _ ≤ 4 * Λ₀ * (3 * ‖h‖) ^ η * ‖h‖ := by gcongr
    have h2η : (2 : ℝ) ^ η ≤ 2 := by
      calc (2 : ℝ) ^ η ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hη₁
        _ = 2 := Real.rpow_one 2
    have h3η : (3 : ℝ) ^ η ≤ 3 := by
      calc (3 : ℝ) ^ η ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hη₁
        _ = 3 := Real.rpow_one 3
    have hg'_bd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖g' t - g' 0‖ ≤ 24 * Λ₀ * ‖h‖ ^ (1 + η) := fun t ht ↦ by
      rw [Real.norm_eq_abs]
      have hpow_eq : ‖h‖ ^ η * ‖h‖ = ‖h‖ ^ (1 + η) := by
        rw [← Real.rpow_add_one hh_pos.ne']; congr 1; ring
      have h1 : (2 * ‖h‖) ^ η * ‖h‖ ≤ 2 * ‖h‖ ^ (1 + η) := by
        rw [Real.mul_rpow zero_le_two hh_pos.le, mul_assoc, hpow_eq]
        exact mul_le_mul_of_nonneg_right h2η (Real.rpow_nonneg hh_pos.le _)
      have h2 : (3 * ‖h‖) ^ η * ‖h‖ ≤ 3 * ‖h‖ ^ (1 + η) := by
        rw [Real.mul_rpow (by norm_num) hh_pos.le, mul_assoc, hpow_eq]
        exact mul_le_mul_of_nonneg_right h3η (Real.rpow_nonneg hh_pos.le _)
      have htri : |g' t - g' 0| ≤ |g' t| + |g' 0| := abs_sub _ _
      have ha1 := (hgrt t ht).trans (by
        calc 4 * Λ₀ * (3 * ‖h‖) ^ η * ‖h‖
            = 4 * Λ₀ * ((3 * ‖h‖) ^ η * ‖h‖) := by ring
          _ ≤ 4 * Λ₀ * (3 * ‖h‖ ^ (1 + η)) := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = 12 * Λ₀ * ‖h‖ ^ (1 + η) := by ring)
      have ha0 := hgr0.trans (by
        calc 4 * Λ₀ * (2 * ‖h‖) ^ η * ‖h‖
            = 4 * Λ₀ * ((2 * ‖h‖) ^ η * ‖h‖) := by ring
          _ ≤ 4 * Λ₀ * (2 * ‖h‖ ^ (1 + η)) := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = 8 * Λ₀ * ‖h‖ ^ (1 + η) := by ring)
      have hnn : 0 ≤ Λ₀ * ‖h‖ ^ (1 + η) :=
        mul_nonneg hΛ₀ (Real.rpow_nonneg hh_pos.le (1 + η))
      linarith
    have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hRd hg'_bd
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simpa [hR0, hR1, Real.norm_eq_abs] using hmvt2

end SmoothTangentGraph

end ProbabilityTheory
