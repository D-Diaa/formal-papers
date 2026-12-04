/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.BellmanHJB.Basic
public import PaperLib.Optimization.Control.BellmanHJB.Comparison

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Bellman Hamiltonian, Viscosity Characterization, Uniqueness, and Feedback Verification

Builds the Hamilton–Jacobi–Bellman (HJB) side of finite-horizon deterministic optimal control on
top of `PaperLib.Optimization.Control.BellmanHJB.Basic` and
`PaperLib.Optimization.Control.BellmanHJB.Comparison`:

1. Bellman Hamiltonian (`Dynamics.bellmanHamiltonian`) with definitional unfolding
   (`Dynamics.bellmanHamiltonian_def`), compact attainment
   (`Dynamics.exists_mem_eq_bellmanHamiltonian`), and the Crandall–Evans–Lions variable-doubling
   structural modulus (`Dynamics.exists_bellmanHamiltonian_sub_le`,
   `Dynamics.isCrandallLionsBackwardHamiltonianOn_bellmanHamiltonian`).
2. Evans's backward viscosity subsolution and supersolution touching inequalities on
   `(Ioo 0 tf) ×ˢ univ` (`Dynamics.valueFunction_subsolution_ineq_of_touchesAbove`,
   `Dynamics.valueFunction_supersolution_ineq_of_touchesBelow`), the backward HJB viscosity
   solution theorem (`Dynamics.isBackwardHJSolutionOn_valueFunction`), and global uniqueness of
   the value function among bounded continuous viscosity solutions
   (`Dynamics.eq_valueFunction_of_isBackwardHJSolutionOn`).
3. Classical $C^1$ feedback calibration and verification theorem
   (`Dynamics.bolzaObjective_eq_valueFunction_of_feedback`).
4. Explicit smooth feedback synthesis and nonsmooth value-function corner examples on
   `EuclideanSpace ℝ (Fin 1)` (`Dynamics.bellman_classical_feedback_witness_fin1` and
   `Dynamics.not_differentiableAt_valueFunction_exp_neg_sq_fin1`).

## Main declarations

* `Dynamics.bellmanHamiltonian`, `Dynamics.bellmanHamiltonian_def`,
  `Dynamics.exists_mem_eq_bellmanHamiltonian`, `Dynamics.exists_bellmanHamiltonian_sub_le`,
  `Dynamics.isCrandallLionsBackwardHamiltonianOn_bellmanHamiltonian`.
* `Dynamics.valueFunction_subsolution_ineq_of_touchesAbove`,
  `Dynamics.valueFunction_supersolution_ineq_of_touchesBelow`,
  `Dynamics.isBackwardHJSolutionOn_valueFunction`,
  `Dynamics.eq_valueFunction_of_isBackwardHJSolutionOn`,
  `Dynamics.bolzaObjective_eq_valueFunction_of_feedback`.
* `Dynamics.bellman_classical_feedback_witness_fin1`,
  `Dynamics.not_differentiableAt_valueFunction_exp_neg_sq_fin1`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped Gradient NNReal Topology Uniformity

namespace Dynamics

section BellmanHamiltonianDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bellman Hamiltonian `H(t, x, p) = sup_{a ∈ A} (-⟪F x a, p⟫ - ℓ x a t)` for the
backward-in-time Hamilton–Jacobi–Bellman equation `-∂ₜ v + H(t, x, ∇ₓ v) = 0`. -/
@[expose]
noncomputable def bellmanHamiltonian {U : Type*} (F : E → U → E) (A : Set U)
    (ℓ : E → U → ℝ → ℝ) (t : ℝ) (x p : E) : ℝ :=
  sSup ((fun a ↦ -⟪F x a, p⟫_ℝ - ℓ x a t) '' A)

/-- Definitional unfolding of `Dynamics.bellmanHamiltonian`. -/
theorem bellmanHamiltonian_def {U : Type*} (F : E → U → E) (A : Set U)
    (ℓ : E → U → ℝ → ℝ) (t : ℝ) (x p : E) :
    bellmanHamiltonian F A ℓ t x p = sSup ((fun a ↦ -⟪F x a, p⟫_ℝ - ℓ x a t) '' A) := rfl

end BellmanHamiltonianDef

section BellmanHamiltonianProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : Type*} [TopologicalSpace U]

private lemma bddAbove_bellmanHamiltonian_image {F : E → U → E} {A : Set U}
    {ℓ : E → U → ℝ → ℝ} {t : ℝ} {x p : E} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hℓ_a : ContinuousOn (fun a ↦ ℓ x a t) A) :
    BddAbove ((fun a ↦ -⟪F x a, p⟫_ℝ - ℓ x a t) '' A) := by
  have hFx : ContinuousOn (fun a ↦ F x a) A :=
    hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun a ha ↦ ⟨mem_univ x, ha⟩
  exact (hA.image_of_continuousOn ((hFx.inner continuousOn_const).neg.sub hℓ_a)).bddAbove

/-- **Compact attainment of `bellmanHamiltonian`**: for nonempty compact `A`, continuous `F` on
`univ ×ˢ A`, and continuous `a ↦ ℓ x a t` on `A`, there exists `a* ∈ A` attaining the supremum
in `bellmanHamiltonian F A ℓ t x p`. -/
theorem exists_mem_eq_bellmanHamiltonian {F : E → U → E} {A : Set U}
    {ℓ : E → U → ℝ → ℝ} {t : ℝ} {x p : E} (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hℓ_a : ContinuousOn (fun a ↦ ℓ x a t) A) :
    ∃ a ∈ A, bellmanHamiltonian F A ℓ t x p = -⟪F x a, p⟫_ℝ - ℓ x a t := by
  have hFx : ContinuousOn (fun a ↦ F x a) A :=
    hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun a ha ↦ ⟨mem_univ x, ha⟩
  obtain ⟨a, ha, hmax⟩ := hA.exists_isMaxOn hA_ne ((hFx.inner continuousOn_const).neg.sub hℓ_a)
  refine ⟨a, ha, ?_⟩; rw [bellmanHamiltonian_def]
  exact le_antisymm (csSup_le (hA_ne.image _) (by rintro _ ⟨b, hb, rfl⟩; exact hmax hb))
    (le_csSup (bddAbove_bellmanHamiltonian_image hA hF_cont hℓ_a) (mem_image_of_mem _ ha))

private lemma le_bellmanHamiltonian_of_mem {F : E → U → E} {A : Set U}
    {ℓ : E → U → ℝ → ℝ} {t : ℝ} {x p : E} {a : U} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hℓ_a : ContinuousOn (fun b ↦ ℓ x b t) A) (ha : a ∈ A) :
    -⟪F x a, p⟫_ℝ - ℓ x a t ≤ bellmanHamiltonian F A ℓ t x p := by
  rw [bellmanHamiltonian_def]
  exact le_csSup (bddAbove_bellmanHamiltonian_image hA hF_cont hℓ_a) (mem_image_of_mem _ ha)

end BellmanHamiltonianProps

section HamiltonianModulus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : Type*} [UniformSpace U]

/-- **Structural variable-doubling modulus for `bellmanHamiltonian`**: under Lipschitz `F` in `x`
uniformly on compact nonempty `A` and uniform continuity of `ℓ` on `univ ×ˢ A ×ˢ Icc 0 tf`, there
exist `L, C₀ ≥ 0` controlling
`bellmanHamiltonian F A ℓ s y (p - q₂) - bellmanHamiltonian F A ℓ t x (p + q₁)`. -/
theorem exists_bellmanHamiltonian_sub_le {F : E → U → E} {A : Set U} {K : ℝ≥0}
    {ℓ : E → U → ℝ → ℝ} {tf : ℝ} (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_uc : UniformContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf)) :
    ∃ L ≥ 0, ∃ C₀ ≥ 0, ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 tf, ∀ s ∈ Ioo 0 tf,
      ∀ (x y p q₁ q₂ : E), |t - s| + ‖x - y‖ < δ →
        bellmanHamiltonian F A ℓ s y (p - q₂) - bellmanHamiltonian F A ℓ t x (p + q₁) ≤
          L * ‖x - y‖ * ‖p‖ + C₀ * (1 + ‖x‖) * ‖q₁‖ + C₀ * (1 + ‖y‖) * ‖q₂‖ + ε := by
  obtain ⟨M₀, _, hM₀⟩ := exists_norm_zero_le_of_isCompact hA hF_cont
  have hℓ_cont := hℓ_uc.continuousOn
  refine ⟨(K : ℝ), K.coe_nonneg, max (K : ℝ) M₀, le_max_of_le_left K.coe_nonneg, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hℓ_mod⟩ := exists_delta_of_uniformContinuousOn_runningCost hℓ_uc hε
  refine ⟨δ, hδ, fun t ht s hs x y p q₁ q₂ hdist ↦ ?_⟩
  have hℓ_s : ContinuousOn (fun a ↦ ℓ y a s) A :=
    hℓ_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
      fun a ha ↦ ⟨mem_univ y, ha, Ioo_subset_Icc_self hs⟩
  have hℓ_t : ContinuousOn (fun a ↦ ℓ x a t) A :=
    hℓ_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
      fun a ha ↦ ⟨mem_univ x, ha, Ioo_subset_Icc_self ht⟩
  obtain ⟨a, ha, hH_s⟩ := exists_mem_eq_bellmanHamiltonian hA_ne hA hF_cont hℓ_s (p := p - q₂)
  have hH_t := le_bellmanHamiltonian_of_mem (p := p + q₁) hA hF_cont hℓ_t ha
  have hF_bnd : ∀ z : E, ‖F z a‖ ≤ max (K : ℝ) M₀ * (1 + ‖z‖) := fun z ↦ by
    have h1 : ‖F z a - F 0 a‖ ≤ (K : ℝ) * ‖z‖ := by
      simpa only [dist_eq_norm, sub_zero] using (hF_lip a ha).dist_le_mul z 0
    have hK_le : (K : ℝ) * ‖z‖ ≤ max (K : ℝ) M₀ * ‖z‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    calc ‖F z a‖ = ‖(F z a - F 0 a) + F 0 a‖ := by abel_nf
      _ ≤ ‖F z a - F 0 a‖ + ‖F 0 a‖ := norm_add_le _ _
      _ ≤ max (K : ℝ) M₀ * (1 + ‖z‖) := by
          linarith [h1, hM₀ a ha, hK_le, le_max_right (K : ℝ) M₀]
  have hdiff_id : (-⟪F y a, p - q₂⟫_ℝ - ℓ y a s) - (-⟪F x a, p + q₁⟫_ℝ - ℓ x a t) =
      ⟪F x a - F y a, p⟫_ℝ + ⟪F x a, q₁⟫_ℝ + ⟪F y a, q₂⟫_ℝ + (ℓ x a t - ℓ y a s) := by
    simp only [inner_add_right, inner_sub_right, inner_sub_left]; ring
  have h1 : ⟪F x a - F y a, p⟫_ℝ ≤ (K : ℝ) * ‖x - y‖ * ‖p‖ := by
    have hlip : ‖F x a - F y a‖ ≤ (K : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using (hF_lip a ha).dist_le_mul x y
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
  have h2 : ⟪F x a, q₁⟫_ℝ ≤ max (K : ℝ) M₀ * (1 + ‖x‖) * ‖q₁‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hF_bnd x) (norm_nonneg _))
  have h3 : ⟪F y a, q₂⟫_ℝ ≤ max (K : ℝ) M₀ * (1 + ‖y‖) * ‖q₂‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hF_bnd y) (norm_nonneg _))
  have h4 : ℓ x a t - ℓ y a s ≤ ε :=
    (le_abs_self _).trans (hℓ_mod x y a ha t (Ioo_subset_Icc_self ht) s (Ioo_subset_Icc_self hs)
      (by linarith [abs_nonneg (t - s)]) (by linarith [norm_nonneg (x - y)])).le
  rw [hH_s]
  calc (-⟪F y a, p - q₂⟫_ℝ - ℓ y a s) - bellmanHamiltonian F A ℓ t x (p + q₁)
    _ ≤ (-⟪F y a, p - q₂⟫_ℝ - ℓ y a s) - (-⟪F x a, p + q₁⟫_ℝ - ℓ x a t) := sub_le_sub_left hH_t _
    _ = ⟪F x a - F y a, p⟫_ℝ + ⟪F x a, q₁⟫_ℝ + ⟪F y a, q₂⟫_ℝ + (ℓ x a t - ℓ y a s) := hdiff_id
    _ ≤ (K : ℝ) * ‖x - y‖ * ‖p‖ + max (K : ℝ) M₀ * (1 + ‖x‖) * ‖q₁‖ +
          max (K : ℝ) M₀ * (1 + ‖y‖) * ‖q₂‖ + ε := by linarith

/-- `Dynamics.bellmanHamiltonian F A ℓ` satisfies the Crandall–Evans–Lions backward structural
modulus condition on `(0, tf)`. -/
theorem isCrandallLionsBackwardHamiltonianOn_bellmanHamiltonian {F : E → U → E} {A : Set U}
    {K : ℝ≥0} {ℓ : E → U → ℝ → ℝ} {tf : ℝ} (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_uc : UniformContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2)
      (univ ×ˢ A ×ˢ Icc 0 tf)) :
    IsCrandallLionsBackwardHamiltonianOn (Ioo 0 tf) (bellmanHamiltonian F A ℓ) := by
  rw [isCrandallLionsBackwardHamiltonianOn_iff]
  obtain ⟨L, hL, C₀, hC₀, hmod⟩ := exists_bellmanHamiltonian_sub_le hA_ne hA hF_cont hF_lip hℓ_uc
  exact ⟨L, C₀, hL, hC₀, hmod⟩

end HamiltonianModulus

section ViscosityAndVerification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma partial_t_and_grad_of_contDiffAt {ψ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀)) :
    deriv (fun t ↦ ψ t x₀) t₀ = fderiv ℝ (Function.uncurry ψ) (t₀, x₀) (1, 0) ∧
      ∀ v : E, ⟪gradient (ψ t₀) x₀, v⟫_ℝ = fderiv ℝ (Function.uncurry ψ) (t₀, x₀) (0, v) := by
  have hdiff := hψ.differentiableAt one_ne_zero
  refine ⟨?_, fun v ↦ ?_⟩
  · have hpair : HasDerivAt (fun t : ℝ ↦ (t, x₀)) (1, 0) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    have hcomp : HasDerivAt (fun t ↦ ψ t x₀)
        (fderiv ℝ (Function.uncurry ψ) (t₀, x₀) (1, 0)) t₀ := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hdiff.hasFDerivAt.comp_hasDerivAt t₀ hpair
    exact hcomp.deriv
  · have hpair : HasFDerivAt (fun x : E ↦ (t₀, x))
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x₀ :=
      (hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)
    have hfx : HasFDerivAt (fun x ↦ ψ t₀ x) ((fderiv ℝ (Function.uncurry ψ) (t₀, x₀)).comp
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) x₀ := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hdiff.hasFDerivAt.comp x₀ hpair
    rw [inner_gradient_left, hfx.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply]

private lemma peano_fderiv_expansion {ψ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀)) :
    ∀ η > 0, ∀ᶠ q : ℝ × E in 𝓝 (t₀, x₀),
      |ψ q.1 q.2 - ψ t₀ x₀ - ((q.1 - t₀) * deriv (fun t ↦ ψ t x₀) t₀ +
        ⟪gradient (ψ t₀) x₀, q.2 - x₀⟫_ℝ)| ≤ η * (|q.1 - t₀| + ‖q.2 - x₀‖) := by
  have hdiff := hψ.differentiableAt one_ne_zero
  obtain ⟨hdt, hgx⟩ := partial_t_and_grad_of_contDiffAt hψ
  have hL : ∀ (h : ℝ) (w : E), fderiv ℝ (Function.uncurry ψ) (t₀, x₀) (h, w) =
      h * deriv (fun t ↦ ψ t x₀) t₀ + ⟪gradient (ψ t₀) x₀, w⟫_ℝ := fun h w ↦ by
    have hsplit : (h, w) = h • ((1 : ℝ), (0 : E)) + ((0 : ℝ), w) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul, hdt, hgx w]
  intro η hη
  filter_upwards [Asymptotics.isLittleO_iff.mp hdiff.hasFDerivAt.isLittleO hη] with q hq
  have hnorm_le : ‖q - (t₀, x₀)‖ ≤ |q.1 - t₀| + ‖q.2 - x₀‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hq' : ‖ψ q.1 q.2 - ψ t₀ x₀ -
      ((q.1 - t₀) * deriv (fun t ↦ ψ t x₀) t₀ + ⟪gradient (ψ t₀) x₀, q.2 - x₀⟫_ℝ)‖ ≤
      η * ‖q - (t₀, x₀)‖ := by
    change ‖Function.uncurry ψ q - ψ t₀ x₀ - _‖ ≤ _
    simpa only [Function.uncurry_apply_pair, Prod.fst_sub, Prod.snd_sub, hL] using hq
  rw [← Real.norm_eq_abs]; exact hq'.trans (mul_le_mul_of_nonneg_left hnorm_le hη.le)

private lemma inner_sub_controlledSol_eq_integral {U : Type*} [TopologicalSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {F : E → U → E} {A : Set U} {K : ℝ≥0}
    (hA : IsCompact A) (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    {α : ℝ → U} (hα : α ∈ admissibleControls A) {t₀ h : ℝ} (ht₀ : 0 ≤ t₀) (hh : 0 ≤ h)
    (x₀ p₀ : E) :
    ⟪p₀, controlledSol F α t₀ x₀ (t₀ + h) - x₀⟫_ℝ =
      ∫ s in t₀..(t₀ + h), ⟪F (controlledSol F α t₀ x₀ s) (α s), p₀⟫_ℝ := by
  have hth : t₀ ≤ t₀ + h := by linarith
  have hf_int : IntervalIntegrable (fun s ↦ F (controlledSol F α t₀ x₀ s) (α s))
      volume t₀ (t₀ + h) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hth).mpr
      ((isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀ hth).integrableOn_comp
        (continuousOn_controlledSol_Icc hA hF_cont hF_lip hα ht₀ hth x₀))
  have hsub : controlledSol F α t₀ x₀ (t₀ + h) - x₀ =
      ∫ s in t₀..(t₀ + h), F (controlledSol F α t₀ x₀ s) (α s) := by
    rw [controlledSol_eq_add_intervalIntegral hA hF_cont hF_lip hα ht₀ hth x₀]; abel
  have hcomm := (innerSL ℝ p₀).intervalIntegral_comp_comm hf_int
  rw [hsub]; simp only [innerSL_apply_apply] at hcomm; rw [← hcomm]
  exact intervalIntegral.integral_congr fun s _ ↦ real_inner_comm _ _

private lemma intervalIntegrable_inner_controlledSol {U : Type*} [TopologicalSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {F : E → U → E} {A : Set U} {K : ℝ≥0}
    (hA : IsCompact A) (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    {α : ℝ → U} (hα : α ∈ admissibleControls A) {t₀ h : ℝ} (ht₀ : 0 ≤ t₀) (hh : 0 ≤ h)
    (x₀ p₀ : E) :
    IntervalIntegrable (fun s ↦ ⟪F (controlledSol F α t₀ x₀ s) (α s), p₀⟫_ℝ)
      volume t₀ (t₀ + h) := by
  have hth : t₀ ≤ t₀ + h := by linarith
  have hf_int := ((isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀
    hth).integrableOn_comp (continuousOn_controlledSol_Icc hA hF_cont hF_lip hα ht₀ hth x₀))
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hth).mpr
    (((innerSL ℝ p₀).integrable_comp hf_int).congr
      (.of_forall fun s ↦ by simp [innerSL_apply_apply, real_inner_comm]))

/-- **Evans §10.3 Theorem 2 (Subsolution Touching Inequality).**
If `0 < tf`, `ψ` is $C^1$ at `(t₀, x₀)`, and `ψ` touches `(t, x) ↦ valueFunction F A ℓ φ tf x t`
from above at `(t₀, x₀)` relative to `(Ioo 0 tf) ×ˢ univ`, then
`-deriv (fun t ↦ ψ t x₀) t₀ + bellmanHamiltonian F A ℓ t₀ x₀ (gradient (ψ t₀) x₀) ≤ 0`. -/
theorem valueFunction_subsolution_ineq_of_touchesAbove {U : Type*} [TopologicalSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {F : E → U → E} {A : Set U} {K : ℝ≥0}
    {ℓ : E → U → ℝ → ℝ} {φ : E → ℝ} {tf t₀ : ℝ} {x₀ : E} {ψ : ℝ → E → ℝ}
    (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ)
    (hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀))
    (htouch : TauCeti.PDE.TouchesEvoFromAboveOn (Ioo 0 tf) univ
      (fun t x ↦ valueFunction F A ℓ φ tf x t) ψ t₀ x₀) :
    -deriv (fun t ↦ ψ t x₀) t₀ + bellmanHamiltonian F A ℓ t₀ x₀ (gradient (ψ t₀) x₀) ≤ 0 := by
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at htouch
  rcases htouch with ⟨ht₀, _, hveq, hle⟩
  suffices hpt : ∀ a ∈ A,
      -⟪F x₀ a, gradient (ψ t₀) x₀⟫_ℝ - ℓ x₀ a t₀ ≤ deriv (fun t ↦ ψ t x₀) t₀ by
    have hsup : bellmanHamiltonian F A ℓ t₀ x₀ (gradient (ψ t₀) x₀) ≤
        deriv (fun t ↦ ψ t x₀) t₀ := by
      rw [bellmanHamiltonian_def]
      exact csSup_le (hA_ne.image _) (by rintro _ ⟨a, ha, rfl⟩; exact hpt a ha)
    linarith
  intro a ha; let α : ℝ → U := fun _ ↦ a
  have hα : α ∈ admissibleControls A := const_mem_admissibleControls ha
  let y : ℝ → E := controlledSol F α t₀ x₀
  have hy_cont := continuousOn_controlledSol_Icc hA hF_cont hF_lip hα ht₀.1.le ht₀.2.le x₀
  have htend_add : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝 0) (𝓝 t₀) := by
    have h0 : ContinuousAt (fun h : ℝ ↦ t₀ + h) (0 : ℝ) :=
      (continuous_const.add continuous_id).continuousAt
    simpa only [add_zero] using h0.tendsto
  have htend_y : Tendsto (fun h : ℝ ↦ (t₀ + h, y (t₀ + h))) (𝓝[>] 0)
      (𝓝[Ioo 0 tf ×ˢ univ] (t₀, x₀)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have hy_r : Tendsto (fun h ↦ y (t₀ + h)) (𝓝[>] 0) (𝓝 x₀) := by
        rw [← controlledSol_initial F α t₀ x₀]
        exact (hy_cont t₀ ⟨le_rfl, ht₀.2.le⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (htend_add.mono_left nhdsWithin_le_nhds) (by
              filter_upwards [Ioo_mem_nhdsGT (show 0 < tf - t₀ by linarith [ht₀.2])] with h hh
              exact ⟨by linarith [hh.1], by linarith [hh.2]⟩))
      exact (htend_add.mono_left nhdsWithin_le_nhds).prodMk_nhds hy_r
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < tf - t₀ by linarith [ht₀.2])] with h hh
      exact ⟨⟨by linarith [ht₀.1, hh.1], by linarith [hh.2]⟩, mem_univ _⟩
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_zero_le_of_isCompact hA hF_cont
  have hy_lip : ∀ᶠ h in 𝓝[>] 0, ‖y (t₀ + h) - x₀‖ ≤
      h * ((K : ℝ) * ‖x₀‖ + C₀) * Real.exp ((K : ℝ) * tf) := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < tf - t₀ by linarith [ht₀.2])] with h hh
    have hb := norm_controlledSol_sub_initial_le hA hF_cont hF_lip hC₀ hα ht₀.1.le
      (show t₀ ≤ t₀ + h by linarith [hh.1]) x₀
    have hexp : Real.exp ((K : ℝ) * (t₀ + h - t₀)) ≤ Real.exp ((K : ℝ) * tf) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht₀.1, hh.2]) K.coe_nonneg)
    have h_eq : (t₀ + h - t₀) * ((K : ℝ) * ‖x₀‖ + C₀) * Real.exp ((K : ℝ) * (t₀ + h - t₀)) =
        h * ((K : ℝ) * ‖x₀‖ + C₀) * Real.exp ((K : ℝ) * (t₀ + h - t₀)) := by ring
    exact (hb.trans_eq h_eq).trans (by gcongr; exact mul_nonneg hh.1.le (by positivity))
  suffices h_eps : ∀ ε > 0, -⟪F x₀ a, gradient (ψ t₀) x₀⟫_ℝ - ℓ x₀ a t₀ ≤
      deriv (fun t ↦ ψ t x₀) t₀ + ε by
    by_contra hlt; push Not at hlt
    linarith [h_eps ((-⟪F x₀ a, gradient (ψ t₀) x₀⟫_ℝ - ℓ x₀ a t₀ - deriv (fun t ↦ ψ t x₀) t₀) / 2)
      (by linarith)]
  intro ε hε; set d₀ := deriv (fun t ↦ ψ t x₀) t₀; set p₀ := gradient (ψ t₀) x₀
  set MF := ((K : ℝ) * ‖x₀‖ + C₀) * Real.exp ((K : ℝ) * tf) + 1
  have hMF_pos : 0 < MF := by positivity
  set η := (ε / 3) / (1 + MF)
  have hpeano : ∀ᶠ h in 𝓝[>] 0,
      |ψ (t₀ + h) (y (t₀ + h)) - ψ t₀ x₀ - (h * d₀ + ⟪p₀, y (t₀ + h) - x₀⟫_ℝ)| ≤
        η * (h + ‖y (t₀ + h) - x₀‖) := by
    filter_upwards [(htend_y.mono_right nhdsWithin_le_nhds).eventually
      (peano_fderiv_expansion hψ η (by positivity)), self_mem_nhdsWithin] with h hh hh_pos
    simpa only [add_sub_cancel_left, abs_of_pos (mem_Ioi.mp hh_pos)] using hh
  have hF_near : ∀ᶠ s in 𝓝[Icc t₀ tf] t₀, ‖F (y s) a - F x₀ a‖ * ‖p₀‖ ≤ ε / 3 := by
    have hFa : ContinuousAt (fun z ↦ F z a) x₀ := (hF_lip a ha).continuous.continuousAt
    rw [← show y t₀ = x₀ from controlledSol_initial F α t₀ x₀] at hFa
    have hFc : ContinuousWithinAt (fun s ↦ ‖F (y s) a - F x₀ a‖ * ‖p₀‖) (Icc t₀ tf) t₀ :=
      ((hFa.comp_continuousWithinAt (hy_cont t₀ ⟨le_rfl, ht₀.2.le⟩)).sub_const
        (F x₀ a)).norm.mul_const ‖p₀‖
    have h0val : ‖F (y t₀) a - F x₀ a‖ * ‖p₀‖ = 0 := by
      rw [show y t₀ = x₀ from controlledSol_initial F α t₀ x₀, sub_self, norm_zero, zero_mul]
    have htnd : Tendsto (fun s ↦ ‖F (y s) a - F x₀ a‖ * ‖p₀‖) (𝓝[Icc t₀ tf] t₀) (𝓝 0) := by
      simpa only [h0val] using hFc.tendsto
    exact (htnd.eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ le_of_lt h
  have hℓ_near : ∀ᶠ s in 𝓝[Icc t₀ tf] t₀, |ℓ (y s) a s - ℓ x₀ a t₀| ≤ ε / 3 := by
    have hmap : ContinuousWithinAt (fun s ↦ (y s, a, s)) (Icc t₀ tf) t₀ :=
      (hy_cont t₀ ⟨le_rfl, ht₀.2.le⟩).prodMk (continuousWithinAt_const.prodMk continuousWithinAt_id)
    have heq0 : (y t₀, a, t₀) = (x₀, a, t₀) := by
      rw [show y t₀ = x₀ from controlledSol_initial F α t₀ x₀]
    have hℓ_at : ContinuousWithinAt (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2)
        (univ ×ˢ A ×ˢ Icc 0 tf) (y t₀, a, t₀) := by
      rw [heq0]; exact hℓ_cont (x₀, a, t₀) ⟨mem_univ x₀, ha, Ioo_subset_Icc_self ht₀⟩
    have hℓc : ContinuousWithinAt (fun s ↦ |ℓ (y s) a s - ℓ x₀ a t₀|) (Icc t₀ tf) t₀ :=
      ((ContinuousWithinAt.comp (g := fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2)
        (f := fun s ↦ (y s, a, s)) hℓ_at hmap fun s hs ↦
          ⟨mem_univ _, ha, ht₀.1.le.trans hs.1, hs.2⟩).sub_const (ℓ x₀ a t₀)).abs
    have h0val : |ℓ (y t₀) a t₀ - ℓ x₀ a t₀| = 0 := by
      rw [show y t₀ = x₀ from controlledSol_initial F α t₀ x₀, sub_self, abs_zero]
    have htnd : Tendsto (fun s ↦ |ℓ (y s) a s - ℓ x₀ a t₀|) (𝓝[Icc t₀ tf] t₀) (𝓝 0) := by
      simpa only [h0val] using hℓc.tendsto
    exact (htnd.eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ le_of_lt h
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hF_near hℓ_near
  obtain ⟨δ₁, hδ₁, hF_ball⟩ := hF_near; obtain ⟨δ₂, hδ₂, hℓ_ball⟩ := hℓ_near
  have h_min_pos : 0 < min (tf - t₀) (min δ₁ δ₂) := lt_min (by linarith [ht₀.2]) (lt_min hδ₁ hδ₂)
  obtain ⟨h, hh_le, hh_y, hh_peano, hh_int⟩ :=
    ((htend_y.eventually hle).and (hy_lip.and (hpeano.and (Ioo_mem_nhdsGT h_min_pos)))).exists
  have hh0 : 0 < h := hh_int.1
  have hlt_tf : h < tf - t₀ := hh_int.2.trans_le (min_le_left _ _)
  have hlt_δ : h < min δ₁ δ₂ := hh_int.2.trans_le (min_le_right _ _)
  have hhtf : t₀ + h ≤ tf := by linarith
  have hth : t₀ ≤ t₀ + h := by linarith
  have hv_le_int : valueFunction F A ℓ φ tf x₀ t₀ ≤
      (∫ s in t₀..(t₀ + h), ℓ (y s) a s) + valueFunction F A ℓ φ tf (y (t₀ + h)) (t₀ + h) := by
    rw [valueFunction_dpp hA_ne hA hF_cont hF_lip hℓ_cont hℓ_bdd hφ_bdd ht₀.1.le hth hhtf x₀]
    exact csInf_le (bddBelow_dpp_image hA_ne hA hF_cont hF_lip hℓ_cont hℓ_bdd hφ_bdd
      ht₀.1.le hth hhtf x₀) (mem_image_of_mem _ hα)
  have h_peano_err : ψ (t₀ + h) (y (t₀ + h)) - ψ t₀ x₀ ≤
      h * d₀ + ⟪p₀, y (t₀ + h) - x₀⟫_ℝ + (ε / 3) * h := by
    have hnorm_sum : h + ‖y (t₀ + h) - x₀‖ ≤ (1 + MF) * h := by
      nlinarith [hh_y, Real.exp_pos ((K : ℝ) * tf)]
    have h3 := (mul_le_mul_of_nonneg_left hnorm_sum (by positivity : 0 ≤ η)).trans_eq
      (show η * ((1 + MF) * h) = (ε / 3) * h by dsimp only [η]; field_simp)
    linarith [(abs_le.mp hh_peano).2]
  have h_inner_int := inner_sub_controlledSol_eq_integral hA hF_cont hF_lip hα ht₀.1.le hh0.le x₀ p₀
  have hℓ_int : IntervalIntegrable (fun s ↦ ℓ (y s) a s) volume t₀ (t₀ + h) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hth).mpr (integrableOn_runningCost hA hF_cont
      hF_lip (hℓ_cont.mono (prod_mono_right (prod_mono_right (Icc_subset_Icc ht₀.1.le hhtf))))
      hα ht₀.1.le hth x₀)
  have hF_inner_int :=
    intervalIntegrable_inner_controlledSol hA hF_cont hF_lip hα ht₀.1.le hh0.le x₀ p₀
  have h_sum_int : (∫ s in t₀..(t₀ + h), (⟪F (y s) a, p₀⟫_ℝ + ℓ (y s) a s)) ≤
      h * (⟪F x₀ a, p₀⟫_ℝ + ℓ x₀ a t₀ + (ε / 3 + ε / 3)) := by
    calc (∫ s in t₀..(t₀ + h), (⟪F (y s) a, p₀⟫_ℝ + ℓ (y s) a s))
      _ ≤ ∫ _ in t₀..(t₀ + h), (⟪F x₀ a, p₀⟫_ℝ + ℓ x₀ a t₀ + (ε / 3 + ε / 3)) := by
          refine intervalIntegral.integral_mono_on hth (hF_inner_int.add hℓ_int)
            intervalIntegrable_const fun s hs ↦ ?_
          have hs_mem : s ∈ Icc t₀ tf := ⟨hs.1, hs.2.trans hhtf⟩
          have hs_dist : dist s t₀ < min δ₁ δ₂ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2, hlt_δ]
          have h1 : ⟪F (y s) a, p₀⟫_ℝ - ⟪F x₀ a, p₀⟫_ℝ ≤ ε / 3 := by
            rw [← inner_sub_left]; exact (real_inner_le_norm _ _).trans
              (hF_ball ⟨hs_dist.trans_le (min_le_left _ _), hs_mem⟩)
          have h2 : ℓ (y s) a s - ℓ x₀ a t₀ ≤ ε / 3 :=
            (le_abs_self _).trans (hℓ_ball ⟨hs_dist.trans_le (min_le_right _ _), hs_mem⟩)
          linarith
      _ = h * (⟪F x₀ a, p₀⟫_ℝ + ℓ x₀ a t₀ + (ε / 3 + ε / 3)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h_comb : 0 ≤ h * (d₀ + ⟪F x₀ a, p₀⟫_ℝ + ℓ x₀ a t₀ + ε) := by
    linarith [hv_le_int, hh_le, h_peano_err, h_inner_int,
      intervalIntegral.integral_add hF_inner_int hℓ_int, h_sum_int]
  linarith [(mul_nonneg_iff_of_pos_left hh0).mp h_comb]

/-- **Evans §10.3 Theorem 2 (Supersolution Touching Inequality).**
If `0 < tf`, `ℓ` is uniformly continuous and bounded on `univ ×ˢ A ×ˢ Icc 0 tf`, `φ` is bounded,
`ψ` is $C^1$ at `(t₀, x₀)`, and `ψ` touches `(t, x) ↦ valueFunction F A ℓ φ tf x t` from below at
`(t₀, x₀)` relative to `(Ioo 0 tf) ×ˢ univ`, then
`0 ≤ -deriv (fun t ↦ ψ t x₀) t₀ + bellmanHamiltonian F A ℓ t₀ x₀ (gradient (ψ t₀) x₀)`. -/
theorem valueFunction_supersolution_ineq_of_touchesBelow {U : Type*} [UniformSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {F : E → U → E} {A : Set U} {K : ℝ≥0}
    {ℓ : E → U → ℝ → ℝ} {φ : E → ℝ} {tf t₀ : ℝ} {x₀ : E} {ψ : ℝ → E → ℝ}
    (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_uc : UniformContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ)
    (hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀))
    (htouch : TauCeti.PDE.TouchesEvoFromBelowOn (Ioo 0 tf) univ
      (fun t x ↦ valueFunction F A ℓ φ tf x t) ψ t₀ x₀) :
    0 ≤ -deriv (fun t ↦ ψ t x₀) t₀ + bellmanHamiltonian F A ℓ t₀ x₀ (gradient (ψ t₀) x₀) := by
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at htouch
  rcases htouch with ⟨ht₀, _, hveq, hle⟩
  have hℓ_cont := hℓ_uc.continuousOn
  have hℓ_a : ContinuousOn (fun a ↦ ℓ x₀ a t₀) A :=
    hℓ_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
      fun a ha ↦ ⟨mem_univ x₀, ha, Ioo_subset_Icc_self ht₀⟩
  suffices h_eps : ∀ ε > 0, -4 * ε ≤ -deriv (fun t ↦ ψ t x₀) t₀ +
      bellmanHamiltonian F A ℓ t₀ x₀ (gradient (ψ t₀) x₀) by
    by_contra hlt; push Not at hlt
    linarith [h_eps (-(-deriv (fun t ↦ ψ t x₀) t₀ +
      bellmanHamiltonian F A ℓ t₀ x₀ (gradient (ψ t₀) x₀)) / 8) (by linarith)]
  intro ε hε
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_zero_le_of_isCompact hA hF_cont
  obtain ⟨δℓ, hδℓ, hℓ_mod⟩ := exists_delta_of_uniformContinuousOn_runningCost hℓ_uc hε
  set d₀ := deriv (fun t ↦ ψ t x₀) t₀; set p₀ := gradient (ψ t₀) x₀
  set MF := ((K : ℝ) * ‖x₀‖ + C₀) * Real.exp ((K : ℝ) * tf) + 1
  have hMF_pos : 0 < MF := by positivity
  set η := ε / (1 + MF)
  obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.eventually_nhds_iff.mp
    (peano_fderiv_expansion hψ η (by positivity))
  obtain ⟨r₂, hr₂, hr₂_bd⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hle
  set h_ub := min (tf - t₀) (min ((min r₁ r₂) / max 1 MF) (min (δℓ / max 1 MF)
    (min δℓ (ε / ((K : ℝ) * MF * ‖p₀‖ + 1)))))
  have h_ub_pos : 0 < h_ub :=
    lt_min (by linarith [ht₀.2]) (lt_min (div_pos (lt_min hr₁ hr₂) (by positivity))
      (lt_min (div_pos hδℓ (by positivity)) (lt_min hδℓ (div_pos hε (by positivity)))))
  set h := h_ub / 2; have hh0 : 0 < h := half_pos h_ub_pos
  have hh_lt : h < h_ub := half_lt_self h_ub_pos
  have hhtf : t₀ + h < tf := by linarith [hh_lt.trans_le (min_le_left _ _)]
  have hdpp := valueFunction_dpp hA_ne hA hF_cont hF_lip hℓ_cont hℓ_bdd hφ_bdd ht₀.1.le
    (show t₀ ≤ t₀ + h by linarith) hhtf.le x₀
  have h_lt_sup : valueFunction F A ℓ φ tf x₀ t₀ < valueFunction F A ℓ φ tf x₀ t₀ + ε * h := by
    linarith [mul_pos hε hh0]
  rw [hdpp] at h_lt_sup
  obtain ⟨_, ⟨α, hα, rfl⟩, hα_lt⟩ := (csInf_lt_iff (bddBelow_dpp_image hA_ne hA hF_cont hF_lip
    hℓ_cont hℓ_bdd hφ_bdd ht₀.1.le (show t₀ ≤ t₀ + h by linarith) hhtf.le x₀)
    ((nonempty_admissibleControls hA_ne).image _)).mp h_lt_sup
  let y : ℝ → E := controlledSol F α t₀ x₀
  have hy_bound : ∀ s ∈ Icc t₀ (t₀ + h), ‖y s - x₀‖ ≤ MF * h := fun s hs ↦ by
    have hb := norm_controlledSol_sub_initial_le hA hF_cont hF_lip hC₀ hα ht₀.1.le hs.1 x₀
    have hexp : Real.exp ((K : ℝ) * (s - t₀)) ≤ Real.exp ((K : ℝ) * tf) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht₀.1, hs.2, hhtf]) K.coe_nonneg)
    have hle_MF : (s - t₀) * ((K : ℝ) * ‖x₀‖ + C₀) * Real.exp ((K : ℝ) * (s - t₀)) ≤
        h * ((K : ℝ) * ‖x₀‖ + C₀) * Real.exp ((K : ℝ) * tf) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hs.2]) (by positivity)) hexp
        (Real.exp_nonneg _) (by positivity)
    exact (hb.trans hle_MF).trans (by dsimp only [MF]; nlinarith [Real.exp_pos ((K : ℝ) * tf)])
  have hq_dist : dist (t₀ + h, y (t₀ + h)) (t₀, x₀) < min r₁ r₂ := by
    rw [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh0, dist_eq_norm]
    have hdiv : h < min r₁ r₂ / max 1 MF :=
      hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    refine max_lt (hdiv.trans_le (div_le_self (lt_min hr₁ hr₂).le (le_max_left 1 MF))) ?_
    calc ‖y (t₀ + h) - x₀‖ ≤ max 1 MF * h := (hy_bound (t₀ + h) ⟨by linarith, le_rfl⟩).trans
            (mul_le_mul_of_nonneg_right (le_max_right 1 MF) hh0.le)
      _ < max 1 MF * (min r₁ r₂ / max 1 MF) := mul_lt_mul_of_pos_left hdiv (by positivity)
      _ = min r₁ r₂ := mul_div_cancel₀ _ (by positivity : max 1 MF ≠ 0)
  have hψ_le_v := hr₂_bd ⟨mem_ball.mpr (hq_dist.trans_le (min_le_right _ _)),
    ⟨⟨by linarith [ht₀.1], hhtf⟩, mem_univ _⟩⟩
  have h_peano : ψ (t₀ + h) (y (t₀ + h)) - ψ t₀ x₀ ≥
      h * d₀ + ⟪p₀, y (t₀ + h) - x₀⟫_ℝ - ε * h := by
    have hp := hr₁_bd (hq_dist.trans_le (min_le_left _ _))
    have hnorm_sum : |t₀ + h - t₀| + ‖y (t₀ + h) - x₀‖ ≤ (1 + MF) * h := by
      rw [add_sub_cancel_left, abs_of_pos hh0]; linarith [hy_bound (t₀ + h) ⟨by linarith, le_rfl⟩]
    have hbd_ε := (mul_le_mul_of_nonneg_left hnorm_sum (by positivity : 0 ≤ η)).trans_eq
      (show η * ((1 + MF) * h) = ε * h by dsimp only [η]; field_simp)
    linarith [(abs_le.mp hp).1]
  have h_inner_int :=
    inner_sub_controlledSol_eq_integral hA hF_cont hF_lip hα ht₀.1.le hh0.le x₀ p₀
  have hℓ_int : IntervalIntegrable (fun s ↦ ℓ (y s) (α s) s) volume t₀ (t₀ + h) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr (integrableOn_runningCost
      hA hF_cont hF_lip (hℓ_cont.mono (prod_mono_right (prod_mono_right
        (Icc_subset_Icc ht₀.1.le hhtf.le)))) hα ht₀.1.le (by linarith) x₀)
  have hF_inner_int :=
    intervalIntegrable_inner_controlledSol hA hF_cont hF_lip hα ht₀.1.le hh0.le x₀ p₀
  have h_sum_int : h * (-bellmanHamiltonian F A ℓ t₀ x₀ p₀ - 2 * ε) ≤
      ∫ s in t₀..(t₀ + h), (⟪F (y s) (α s), p₀⟫_ℝ + ℓ (y s) (α s) s) := by
    calc h * (-bellmanHamiltonian F A ℓ t₀ x₀ p₀ - 2 * ε)
      _ = ∫ _ in t₀..(t₀ + h), (-bellmanHamiltonian F A ℓ t₀ x₀ p₀ - 2 * ε) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ s in t₀..(t₀ + h), (⟪F (y s) (α s), p₀⟫_ℝ + ℓ (y s) (α s) s) := by
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (hF_inner_int.add hℓ_int) fun s hs ↦ ?_
          have ha : α s ∈ A := hα.2 s (ht₀.1.le.trans hs.1)
          have hH_le := le_bellmanHamiltonian_of_mem (p := p₀) hA hF_cont hℓ_a ha
          have hF_err : |⟪F (y s) (α s), p₀⟫_ℝ - ⟪F x₀ (α s), p₀⟫_ℝ| ≤ ε := by
            rw [← inner_sub_left]
            have hlip : ‖F (y s) (α s) - F x₀ (α s)‖ ≤ (K : ℝ) * ‖y s - x₀‖ := by
              simpa only [dist_eq_norm] using (hF_lip (α s) ha).dist_le_mul (y s) x₀
            have hh_eps := hh_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _))))
            calc |⟪F (y s) (α s) - F x₀ (α s), p₀⟫_ℝ|
              _ ≤ ‖F (y s) (α s) - F x₀ (α s)‖ * ‖p₀‖ := abs_real_inner_le_norm _ _
              _ ≤ h * ((K : ℝ) * MF * ‖p₀‖ + 1) := by
                  have hle1 : ‖F (y s) (α s) - F x₀ (α s)‖ * ‖p₀‖ ≤
                      ((K : ℝ) * (MF * h)) * ‖p₀‖ :=
                    mul_le_mul_of_nonneg_right (hlip.trans
                      (mul_le_mul_of_nonneg_left (hy_bound s hs) K.coe_nonneg)) (norm_nonneg _)
                  nlinarith [hh0.le]
              _ ≤ ε := ((lt_div_iff₀ (by positivity)).mp hh_eps).le
          have hy_lt_δ : ‖y s - x₀‖ < δℓ := by
            have hh_δ := hh_lt.trans_le
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            calc ‖y s - x₀‖ ≤ max 1 MF * h := (hy_bound s hs).trans
                  (mul_le_mul_of_nonneg_right (le_max_right 1 MF) hh0.le)
              _ < max 1 MF * (δℓ / max 1 MF) := mul_lt_mul_of_pos_left hh_δ (by positivity)
              _ = δℓ := mul_div_cancel₀ _ (by positivity : max 1 MF ≠ 0)
          have hst_lt_δ : |s - t₀| < δℓ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
            linarith [hs.2, hh_lt.trans_le ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))]
          have hℓ_err := hℓ_mod (y s) x₀ (α s) ha s ⟨ht₀.1.le.trans hs.1, hs.2.trans hhtf.le⟩
            t₀ (Ioo_subset_Icc_self ht₀) hy_lt_δ hst_lt_δ
          linarith [(abs_le.mp hF_err).1, (abs_le.mp hℓ_err.le).1]
  have h_comb : h * (d₀ - bellmanHamiltonian F A ℓ t₀ x₀ p₀ - 3 * ε) < h * ε := by
    linarith [hα_lt, hveq, hψ_le_v, h_peano, h_inner_int,
      intervalIntegral.integral_add hF_inner_int hℓ_int, h_sum_int]
  linarith [lt_of_mul_lt_mul_of_nonneg_left h_comb hh0.le]

/-- **Evans §10.3 Theorem 2 (`isBackwardHJSolutionOn_valueFunction`).**
The finite-horizon value function `(t, x) ↦ valueFunction F A ℓ φ tf x t` is a Crandall–Lions
viscosity solution of the backward Hamilton–Jacobi–Bellman equation
`-∂ₜ v + bellmanHamiltonian F A ℓ t x (∇ₓ v) = 0` on `(0, tf) × E`. -/
theorem isBackwardHJSolutionOn_valueFunction {U : Type*} [UniformSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {F : E → U → E} {A : Set U} {K : ℝ≥0}
    {ℓ : E → U → ℝ → ℝ} {φ : E → ℝ} {tf : ℝ}
    (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_uc : UniformContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) :
    IsBackwardHJSolutionOn (bellmanHamiltonian F A ℓ) (Ioo 0 tf) univ
      (fun t x ↦ valueFunction F A ℓ φ tf x t) :=
  ⟨fun _ _ _ hψ ht ↦ valueFunction_subsolution_ineq_of_touchesAbove hA_ne hA hF_cont hF_lip
      hℓ_uc.continuousOn hℓ_bdd hφ_bdd hψ ht,
   fun _ _ _ hψ ht ↦ valueFunction_supersolution_ineq_of_touchesBelow hA_ne hA hF_cont hF_lip
      hℓ_uc hℓ_bdd hφ_bdd hψ ht⟩

end ViscosityAndVerification

section ViscosityUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Global HJB Viscosity Uniqueness of the Value Function
(`eq_valueFunction_of_isBackwardHJSolutionOn`).**
On a finite-dimensional real Hilbert space `E`, if `0 < tf` and `u : ℝ → E → ℝ` is continuous and
uniformly bounded on `[0, tf] × E`, solves the backward HJB equation in the viscosity sense on
`(0, tf) × E`, and satisfies `u tf x = φ x` for all `x : E`, then
`u t x = valueFunction F A ℓ φ tf x t` for all `t ∈ [0, tf]` and `x : E`. -/
theorem eq_valueFunction_of_isBackwardHJSolutionOn {U : Type*} [UniformSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {F : E → U → E} {A : Set U} {K : ℝ≥0}
    {ℓ : E → U → ℝ → ℝ} {φ : E → ℝ} {tf : ℝ} {u : ℝ → E → ℝ}
    (htf : 0 < tf) (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_uc : UniformContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_uc : UniformContinuous φ) (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 tf ×ˢ univ))
    (hu_bdd : ∃ Mu, ∀ t ∈ Icc 0 tf, ∀ x : E, |u t x| ≤ Mu)
    (hu_sol : IsBackwardHJSolutionOn (bellmanHamiltonian F A ℓ) (Ioo 0 tf) univ u)
    (hu_term : ∀ x : E, u tf x = φ x) :
    ∀ t ∈ Icc 0 tf, ∀ x : E, u t x = valueFunction F A ℓ φ tf x t := by
  obtain ⟨Mℓ, hMℓ0, hMℓ⟩ := hℓ_bdd
  obtain ⟨Mφ, hMφ0, hMφ⟩ := hφ_bdd
  obtain ⟨Mu, hMu⟩ := hu_bdd
  have hv_cont : ContinuousOn (Function.uncurry fun t x ↦ valueFunction F A ℓ φ tf x t)
      (Icc 0 tf ×ˢ univ) :=
    continuousOn_valueFunction hA_ne hA hF_cont hF_lip hℓ_uc ⟨Mℓ, hMℓ0, hMℓ⟩ hφ_uc ⟨Mφ, hMφ0, hMφ⟩
  have hbdd_both : ∃ M, ∀ t ∈ Icc 0 tf, ∀ x : E,
      |u t x| ≤ M ∧ |valueFunction F A ℓ φ tf x t| ≤ M := by
    refine ⟨max Mu (tf * Mℓ + Mφ), fun t ht x ↦ ⟨(hMu t ht x).trans (le_max_left _ _), ?_⟩⟩
    have hv := abs_valueFunction_le hA_ne hA hF_cont hF_lip hℓ_uc.continuousOn hMℓ0 hMℓ hMφ0 hMφ
      ht.1 ht.2 x
    have hsub : (tf - t) * Mℓ + Mφ ≤ tf * Mℓ + Mφ := by nlinarith [ht.1]
    exact hv.trans (hsub.trans (le_max_right _ _))
  exact eqOn_of_isBackwardHJSolutionOn htf
    (isCrandallLionsBackwardHamiltonianOn_bellmanHamiltonian hA_ne hA hF_cont hF_lip hℓ_uc)
    hu_cont hv_cont hbdd_both hu_sol
    (isBackwardHJSolutionOn_valueFunction hA_ne hA hF_cont hF_lip hℓ_uc
      ⟨Mℓ, hMℓ0, hMℓ⟩ ⟨Mφ, hMφ0, hMφ⟩)
    fun x ↦ (hu_term x).trans (valueFunction_terminal hA_ne ℓ φ tf x).symm

end ViscosityUniqueness

section ClassicalFeedbackVerification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Classical $C^1$ Feedback Verification Theorem
(`bolzaObjective_eq_valueFunction_of_feedback`).**
Suppose `w : ℝ → E → ℝ` is $C^1$ at every `(t, x) ∈ Icc t₀ tf ×ˢ univ`, satisfies the terminal
condition `w tf x = φ x` for all `x`, and solves `-∂ₜ w(t, x) + H(t, x, ∇ₓ w(t, x)) = 0` on
`[t₀, tf] × E`. If `αStar : E → ℝ → U` attains the Bellman Hamiltonian along `∇ₓ w` and
`αOpen ∈ admissibleControls A` implements `αStar` along `yStar := controlledSol F αOpen t₀ x₀`,
then `bolzaObjective F ℓ φ tf x₀ t₀ αOpen = w t₀ x₀ ∧ w t₀ x₀ = valueFunction F A ℓ φ tf x₀ t₀`. -/
theorem bolzaObjective_eq_valueFunction_of_feedback {U : Type*} [TopologicalSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {F : E → U → E} {A : Set U} {K : ℝ≥0}
    {ℓ : E → U → ℝ → ℝ} {φ : E → ℝ} {tf t₀ : ℝ} {x₀ : E} {w : ℝ → E → ℝ}
    {αStar : E → ℝ → U} {αOpen : ℝ → U} (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (ht₀ : 0 ≤ t₀) (htf : t₀ ≤ tf)
    (hw_cd : ∀ t ∈ Icc t₀ tf, ∀ x : E, ContDiffAt ℝ 1 (Function.uncurry w) (t, x))
    (hw_term : ∀ x : E, w tf x = φ x)
    (hw_pde : ∀ t ∈ Icc t₀ tf, ∀ x : E,
      -deriv (fun s ↦ w s x) t + bellmanHamiltonian F A ℓ t x (gradient (w t) x) = 0)
    (hαStar_max : ∀ t ∈ Icc t₀ tf, ∀ x : E,
      -⟪F x (αStar x t), gradient (w t) x⟫_ℝ - ℓ x (αStar x t) t =
        bellmanHamiltonian F A ℓ t x (gradient (w t) x))
    (hαOpen : αOpen ∈ admissibleControls A)
    (hαOpen_eq : ∀ s ∈ Icc t₀ tf, αOpen s = αStar (controlledSol F αOpen t₀ x₀ s) s) :
    bolzaObjective F ℓ φ tf x₀ t₀ αOpen = w t₀ x₀ ∧
      w t₀ x₀ = valueFunction F A ℓ φ tf x₀ t₀ := by
  have h_cal : ∀ α ∈ admissibleControls A,
      w t₀ x₀ + ∫ s in t₀..tf, (deriv (fun r ↦ w r (controlledSol F α t₀ x₀ s)) s +
        ⟪F (controlledSol F α t₀ x₀ s) (α s), gradient (w s) (controlledSol F α t₀ x₀ s)⟫_ℝ +
        ℓ (controlledSol F α t₀ x₀ s) (α s) s) = bolzaObjective F ℓ φ tf x₀ t₀ α := by
    intro α hα; let y : ℝ → E := controlledSol F α t₀ x₀
    have hy_ac := absolutelyContinuousOnInterval_controlledSol hA hF_cont hF_lip hα ht₀ htf x₀
    have hy_deriv := ae_hasDerivAt_controlledSol hA hF_cont hF_lip hα ht₀ htf x₀
    have hcomp_ac : AbsolutelyContinuousOnInterval (fun s ↦ w s (y s)) t₀ tf :=
      ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
        hy_ac).comp_of_contDiffAt (φ := Function.uncurry w) fun _ ⟨s, hs, h⟩ ↦ by
        rw [← h]; rw [uIcc_of_le htf] at hs; exact hw_cd s hs (y s)
    have hcomp_deriv : ∀ᵐ s, s ∈ uIoc t₀ tf →
        HasDerivAt (fun r ↦ w r (y r))
          (deriv (fun r ↦ w r (y s)) s + ⟪F (y s) (α s), gradient (w s) (y s)⟫_ℝ) s := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_deriv] with s hs hmem
      rw [uIoc_of_le htf] at hmem; have hs_icc : s ∈ Icc t₀ tf := ⟨hmem.1.le, hmem.2⟩
      have hcd := hw_cd s hs_icc (y s); obtain ⟨hdt, hgx⟩ := partial_t_and_grad_of_contDiffAt hcd
      have h_pair : HasDerivAt (fun r ↦ (r, y r)) (1, F (y s) (α s)) s :=
        (hasDerivAt_id s).prodMk (hs hs_icc)
      have hchain : HasDerivAt (fun r ↦ w r (y r))
          (fderiv ℝ (Function.uncurry w) (s, y s) ((1 : ℝ), F (y s) (α s))) s := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair] using
          (hcd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s h_pair
      refine hchain.congr_deriv ?_
      rw [show ((1 : ℝ), F (y s) (α s)) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), F (y s) (α s)) by
        ext <;> simp, map_add, hdt, ← hgx (F (y s) (α s)), real_inner_comm]
    have hftc : (∫ s in t₀..tf, (deriv (fun r ↦ w r (y s)) s +
        ⟪F (y s) (α s), gradient (w s) (y s)⟫_ℝ)) = φ (y tf) - w t₀ x₀ := by
      have hcon := intervalIntegral.integral_congr_ae
        (hcomp_deriv.mono fun s hs hmem ↦ (hs hmem).deriv.symm)
      rw [hcon, hcomp_ac.integral_deriv_eq_sub, hw_term (y tf),
        show y t₀ = x₀ from controlledSol_initial F α t₀ x₀]
    have h_res_int : IntervalIntegrable (fun s ↦ deriv (fun r ↦ w r (y s)) s +
        ⟪F (y s) (α s), gradient (w s) (y s)⟫_ℝ) volume t₀ tf := by
      refine hcomp_ac.intervalIntegrable_deriv.congr_ae ?_
      change ∀ᵐ s ∂volume.restrict (uIoc t₀ tf), _
      rw [ae_restrict_iff' measurableSet_uIoc]
      exact hcomp_deriv.mono fun s hs hmem ↦ (hs hmem).deriv
    have hℓ_int := (intervalIntegrable_iff_integrableOn_Icc_of_le htf).mpr
      (integrableOn_runningCost hA hF_cont hF_lip
        (hℓ_cont.mono (prod_mono_right (prod_mono_right (Icc_subset_Icc_left ht₀)))) hα ht₀ htf x₀)
    rw [intervalIntegral.integral_add h_res_int hℓ_int, hftc, bolzaObjective_def]; ring
  have h_lower : ∀ α ∈ admissibleControls A, w t₀ x₀ ≤ bolzaObjective F ℓ φ tf x₀ t₀ α := by
    intro α hα; rw [← h_cal α hα]
    have h_int_nn : 0 ≤ ∫ s in t₀..tf, (deriv (fun r ↦ w r (controlledSol F α t₀ x₀ s)) s +
        ⟪F (controlledSol F α t₀ x₀ s) (α s), gradient (w s) (controlledSol F α t₀ x₀ s)⟫_ℝ +
        ℓ (controlledSol F α t₀ x₀ s) (α s) s) := by
      refine intervalIntegral.integral_nonneg htf fun s hs ↦ ?_
      have hℓ_s : ContinuousOn (fun a ↦ ℓ (controlledSol F α t₀ x₀ s) a s) A :=
        hℓ_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
          fun a ha ↦ ⟨mem_univ _, ha, ht₀.trans hs.1, hs.2⟩
      have hH_le := le_bellmanHamiltonian_of_mem (p := gradient (w s) (controlledSol F α t₀ x₀ s))
        hA hF_cont hℓ_s (hα.2 s (ht₀.trans hs.1))
      linarith [hw_pde s hs (controlledSol F α t₀ x₀ s)]
    linarith
  have h_open : bolzaObjective F ℓ φ tf x₀ t₀ αOpen = w t₀ x₀ := by
    rw [← h_cal αOpen hαOpen]
    have h_int_0 : (∫ s in t₀..tf, (deriv (fun r ↦ w r (controlledSol F αOpen t₀ x₀ s)) s +
        ⟪F (controlledSol F αOpen t₀ x₀ s) (αOpen s),
          gradient (w s) (controlledSol F αOpen t₀ x₀ s)⟫_ℝ +
        ℓ (controlledSol F αOpen t₀ x₀ s) (αOpen s) s)) = 0 := by
      have hcon : EqOn (fun s ↦ deriv (fun r ↦ w r (controlledSol F αOpen t₀ x₀ s)) s +
          ⟪F (controlledSol F αOpen t₀ x₀ s) (αOpen s),
            gradient (w s) (controlledSol F αOpen t₀ x₀ s)⟫_ℝ +
          ℓ (controlledSol F αOpen t₀ x₀ s) (αOpen s) s) (fun _ ↦ 0) (uIcc t₀ tf) := by
        intro s hs; rw [uIcc_of_le htf] at hs
        have heq_s := hαOpen_eq s hs; have hmax := hαStar_max s hs (controlledSol F αOpen t₀ x₀ s)
        have hpde := hw_pde s hs (controlledSol F αOpen t₀ x₀ s)
        dsimp only; rw [heq_s]; linarith
      rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_zero]
    linarith
  have h_bdd : BddBelow ((bolzaObjective F ℓ φ tf x₀ t₀) '' admissibleControls A) :=
    ⟨w t₀ x₀, by rintro _ ⟨α, hα, rfl⟩; exact h_lower α hα⟩
  have hle_val : w t₀ x₀ ≤ valueFunction F A ℓ φ tf x₀ t₀ := by
    rw [valueFunction_def]; exact le_csInf ((nonempty_admissibleControls hA_ne).image _)
      (by rintro _ ⟨α, hα, rfl⟩; exact h_lower α hα)
  have hval_le : valueFunction F A ℓ φ tf x₀ t₀ ≤ w t₀ x₀ := by
    rw [← h_open, valueFunction_def]; exact csInf_le h_bdd (mem_image_of_mem _ hαOpen)
  exact ⟨h_open, le_antisymm hle_val hval_le⟩

end ClassicalFeedbackVerification

section Witnesses

private noncomputable def unitVec1 : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)

private lemma norm_unitVec1 : ‖unitVec1‖ = 1 := by
  have h : ‖unitVec1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [unitVec1, dotProduct]
  nlinarith [norm_nonneg unitVec1]

private lemma unitVec1_inner_smul (a c : ℝ) : ⟪a • unitVec1, c • unitVec1⟫_ℝ = a * c := by
  rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitVec1]; simp

private lemma inner_unitVec1_eq (v : EuclideanSpace ℝ (Fin 1)) : ⟪unitVec1, v⟫_ℝ = v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [unitVec1, dotProduct]

/-- **Classical feedback verification example on `EuclideanSpace ℝ (Fin 1)`**:
for `F x a := a • unitVec1`, `A = Icc (-1) 1`,
`ℓ x a _ := 1/2 * a^2 + 1/8 * (Real.cos (x 0))^2`, `φ x := 1/2 * Real.sin (x 0)`, and `tf = 1`,
all regularity and classical $C^1$ verification hypotheses hold jointly, and
`valueFunction F A ℓ φ 1 x₀ t₀ = 1/2 * Real.sin (x₀ 0)` on `[0, 1] × EuclideanSpace ℝ (Fin 1)`. -/
theorem bellman_classical_feedback_witness_fin1 (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 1)
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    let u := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
    let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ a ↦ a • u
    let A : Set ℝ := Icc (-1) 1
    let ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ :=
      fun x a _ ↦ (1 / 2 : ℝ) * a ^ 2 + (1 / 8 : ℝ) * (Real.cos (x 0)) ^ 2
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.sin (x 0)
    valueFunction F A ℓ φ 1 x₀ t₀ = (1 / 2 : ℝ) * Real.sin (x₀ 0) := by
  intro u F A ℓ φ; change valueFunction (fun _ a ↦ a • unitVec1) A ℓ φ 1 x₀ t₀ = _
  let w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * Real.sin (x 0)
  let αStar : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x _ ↦ -(1 / 2 : ℝ) * Real.cos (x 0)
  have hA_ne : A.Nonempty := ⟨0, by norm_num [A]⟩; have hA : IsCompact A := isCompact_Icc
  have hF_cont : ContinuousOn (Function.uncurry (fun (_ : EuclideanSpace ℝ (Fin 1)) (a : ℝ) ↦
      a • unitVec1)) (univ ×ˢ A) := (continuous_snd.smul continuous_const).continuousOn
  have hF_lip : ∀ a ∈ A, LipschitzWith (0 : ℝ≥0)
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ a • unitVec1) := fun a _ ↦ LipschitzWith.const _
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hℓ_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ × ℝ ↦ ℓ p.1 p.2.1 p.2.2)
      (univ ×ˢ A ×ˢ Icc 0 1) :=
    ((continuous_const.mul ((continuous_fst.comp continuous_snd).pow 2)).add
      (continuous_const.mul
        ((Real.continuous_cos.comp (hcoord.comp continuous_fst)).pow 2))).continuousOn
  let g : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ x ↦ (-(1 / 2 : ℝ) * Real.cos (x 0)) • unitVec1
  have hg_lip : ∀ x y : EuclideanSpace ℝ (Fin 1), ‖g 0 x - g 0 y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x y
    have hsm : (-(1 / 2 : ℝ) * Real.cos (x 0)) • unitVec1 -
        (-(1 / 2 : ℝ) * Real.cos (y 0)) • unitVec1 =
        (-(1 / 2 : ℝ) * (Real.cos (x 0) - Real.cos (y 0))) • unitVec1 := by rw [← sub_smul]; ring_nf
    calc ‖g 0 x - g 0 y‖
      _ = ‖(-(1 / 2 : ℝ) * (Real.cos (x 0) - Real.cos (y 0))) • unitVec1‖ := by
          dsimp only [g]; rw [hsm]
      _ = (1 / 2 : ℝ) * |Real.cos (x 0) - Real.cos (y 0)| := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num),
            norm_unitVec1, mul_one]
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans
          (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0))
          (by norm_num)
  have hg_car : ODE.IsCaratheodoryLipschitzOn g t₀ 1 (fun _ ↦ (1 / 2 : ℝ)) := by
    rw [ODE.isCaratheodoryLipschitzOn_iff]
    exact ⟨ht₀.2, integrableOn_const (hs := measure_Icc_lt_top.ne),
      .of_forall fun _ ↦ by norm_num, fun _ ↦ aestronglyMeasurable_const,
      integrableOn_const (hs := measure_Icc_lt_top.ne), .of_forall fun _ x y ↦ hg_lip x y⟩
  let y := hg_car.forwardSol x₀; have hy_cont := hg_car.continuousOn_forwardSol x₀
  let αOpen : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * Real.cos (y (projIcc t₀ 1 ht₀.2 s) 0)
  have hαOpen : αOpen ∈ admissibleControls A :=
    ⟨(continuous_const.mul (Real.continuous_cos.comp (hcoord.comp
      (hy_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s ↦ (projIcc t₀ 1 ht₀.2 s).2)))).measurable, fun t _ ↦ by
      have hc := Real.abs_cos_le_one (y (projIcc t₀ 1 ht₀.2 t) 0)
      exact abs_le.mp (by
        dsimp only [αOpen]; rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]; linarith)⟩
  have hy_eq : EqOn y (controlledSol (fun _ a ↦ a • unitVec1) αOpen t₀ x₀) (Icc t₀ 1) := by
    refine eqOn_controlledSol_of_eq_add_intervalIntegral_Icc hA hF_cont hF_lip hαOpen
      ht₀.1 ht₀.2 hy_cont fun s hs ↦ ?_
    change hg_car.forwardSol x₀ s = _; rw [hg_car.forwardSol_eq_add_intervalIntegral x₀ s hs]
    congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs.1] at hr; dsimp only [g, αOpen]
    rw [projIcc_of_mem ht₀.2 ⟨hr.1, hr.2.trans hs.2⟩]
  have hw_grad : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient (w t) x = ((1 / 2 : ℝ) * Real.cos (x 0)) • unitVec1 := fun t x ↦ by
    have hsin := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).hasFDerivAt
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      ((hsin.const_mul (1 / 2 : ℝ)).congr_fderiv ?_)).gradient
    ext v; simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, toDual_apply_apply,
      real_inner_smul_left, inner_unitVec1_eq]; ring_nf
  have hw_cd : ∀ t ∈ Icc t₀ 1, ∀ x : EuclideanSpace ℝ (Fin 1),
      ContDiffAt ℝ 1 (Function.uncurry w) (t, x) := fun t _ x ↦
    (contDiff_const.mul (Real.contDiff_sin.comp
      ((EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).contDiff.comp contDiff_snd))).contDiffAt
  have h_ham : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1),
      bellmanHamiltonian (fun _ a ↦ a • unitVec1) A ℓ t x (gradient (w t) x) = 0 := fun t x ↦ by
    rw [hw_grad t x, bellmanHamiltonian_def]
    refine le_antisymm (csSup_le (hA_ne.image _) (by
      rintro _ ⟨a, _, rfl⟩; dsimp only [ℓ]; rw [unitVec1_inner_smul]
      nlinarith [sq_nonneg (a + (1 / 2 : ℝ) * Real.cos (x 0))])) ?_
    have hℓ_a : ContinuousOn (fun a ↦ ℓ x a t) A :=
      ((continuous_const.mul (continuous_id.pow 2)).add continuous_const).continuousOn
    refine le_csSup (bddAbove_bellmanHamiltonian_image hA hF_cont hℓ_a) ⟨αStar x t, ?_, ?_⟩
    · have h1 := Real.abs_cos_le_one (x 0)
      exact abs_le.mp (by
        dsimp only [αStar]; rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]; linarith)
    · dsimp only [αStar, ℓ]; rw [unitVec1_inner_smul]; ring
  exact (bolzaObjective_eq_valueFunction_of_feedback (w := w) (αStar := αStar)
    (αOpen := αOpen) hA_ne hA hF_cont hF_lip hℓ_cont ht₀.1 ht₀.2 hw_cd (fun _ ↦ rfl)
    (fun t _ x ↦ by rw [deriv_const, h_ham, neg_zero, add_zero])
    (fun t _ x ↦ by
      have hg := hw_grad t x
      have hh := h_ham t x
      rw [hg] at hh
      change -⟪(αStar x t) • unitVec1, gradient (w t) x⟫_ℝ - ℓ x (αStar x t) t =
        bellmanHamiltonian (fun _ a ↦ a • unitVec1) A ℓ t x (gradient (w t) x)
      rw [hg, hh]
      dsimp only [αStar, ℓ]; rw [unitVec1_inner_smul]; ring)
    hαOpen fun s hs ↦ by simp only [αOpen, αStar, projIcc_of_mem ht₀.2 hs, hy_eq hs]).2.symm

/-- **Nonsmooth value-function example on `EuclideanSpace ℝ (Fin 1)`**:
even with smooth bounded dynamics `F _ a := a • unitVec1`, `A = Icc (-1) 1`, zero running cost
`ℓ ≡ 0`, and smooth bounded terminal cost `φ x := Real.exp (-‖x‖ ^ 2)`, the value function at
`t = 0` satisfies `valueFunction F A ℓ φ 1 x 0 = Real.exp (-(|x 0| + 1) ^ 2)` on `|x 0| ≤ 1`,
so `x ↦ valueFunction F A ℓ φ 1 x 0` is **not** differentiable at `0`. -/
theorem not_differentiableAt_valueFunction_exp_neg_sq_fin1 :
    let u := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
    let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ a ↦ a • u
    let A : Set ℝ := Icc (-1) 1
    let ℓ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
    ¬ DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ valueFunction F A ℓ φ 1 x 0) 0 := by
  intro u F A ℓ φ hdiff
  have hA_ne : A.Nonempty := ⟨0, by norm_num [A]⟩; have hA : IsCompact A := isCompact_Icc
  have hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A) :=
    (continuous_snd.smul continuous_const).continuousOn
  have hF_lip : ∀ a ∈ A, LipschitzWith (0 : ℝ≥0) (fun x ↦ F x a) := fun a _ ↦
    LipschitzWith.const _
  have hℓ_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ × ℝ ↦ ℓ p.1 p.2.1 p.2.2)
      (univ ×ˢ A ×ˢ Icc 0 1) := continuousOn_const
  have hφ_bdd : ∃ Mφ ≥ 0, ∀ z : EuclideanSpace ℝ (Fin 1), |φ z| ≤ Mφ :=
    ⟨1, zero_le_one, fun z ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖z‖])⟩
  have h_val_eq : ∀ x : EuclideanSpace ℝ (Fin 1), |x 0| ≤ 1 →
      valueFunction F A ℓ φ 1 x 0 = Real.exp (-(|x 0| + 1) ^ 2) := fun x _ ↦ by
    have h_sol_coord : ∀ (α : ℝ → ℝ), α ∈ admissibleControls A →
        controlledSol F α 0 x 1 0 = x 0 + ∫ s in (0 : ℝ)..1, α s := fun α hα ↦ by
      have hint_eq :=
        controlledSol_eq_add_intervalIntegral hA hF_cont hF_lip hα le_rfl zero_le_one x
      have hf_int : IntervalIntegrable (fun s ↦ F (controlledSol F α 0 x s) (α s)) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          ((isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα le_rfl
            zero_le_one).integrableOn_comp
            (continuousOn_controlledSol_Icc hA hF_cont hF_lip hα le_rfl zero_le_one x))
      have hproj := (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).intervalIntegral_comp_comm hf_int
      have hev : (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)) (controlledSol F α 0 x 1) =
          x 0 + ∫ s in (0 : ℝ)..1, α s := by
        rw [hint_eq, map_add, ← hproj]
        simp only [EuclideanSpace.coe_proj, map_smul, smul_eq_mul, F]
        have hu : u 0 = 1 := by simp [u]
        simp [hu]
      simpa only [EuclideanSpace.coe_proj] using hev
    have h_norm_sq : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 = (z 0) ^ 2 := fun z ↦ by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, sq]
    refine le_antisymm ?_ ?_
    · set a₀ : ℝ := if 0 ≤ x 0 then 1 else -1
      have ha₀ : a₀ ∈ A := by dsimp only [a₀]; split_ifs <;> norm_num [A]
      have h_le := valueFunction_le_bolzaObjective hA hF_cont hF_lip hℓ_cont
        ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp [ℓ]⟩ hφ_bdd
        le_rfl zero_le_one x (const_mem_admissibleControls ha₀)
      have h_obj : bolzaObjective F ℓ φ 1 x 0 (fun _ ↦ a₀) = Real.exp (-(|x 0| + 1) ^ 2) := by
        rw [bolzaObjective_def]; simp only [ℓ, intervalIntegral.integral_zero, zero_add]
        have hc := h_sol_coord (fun _ ↦ a₀) (const_mem_admissibleControls ha₀)
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hc
        dsimp only [φ]; rw [h_norm_sq, hc]; congr 1; congr 1
        dsimp only [a₀]; split_ifs with hx0
        · rw [abs_of_nonneg hx0]
        · rw [abs_of_neg (not_le.mp hx0)]; ring
      exact h_le.trans_eq h_obj
    · rw [le_valueFunction_iff hA_ne hA hF_cont hF_lip hℓ_cont
        ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp [ℓ]⟩ hφ_bdd le_rfl zero_le_one x]
      intro α hα; rw [bolzaObjective_def]; simp only [ℓ, intervalIntegral.integral_zero, zero_add]
      dsimp only [φ]; rw [h_norm_sq, h_sol_coord α hα]
      have hint_abs : |∫ s in (0 : ℝ)..1, α s| ≤ 1 := by
        have hα_int : IntervalIntegrable α volume 0 1 := by
          have hf_int := ((isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα le_rfl
            zero_le_one).integrableOn_comp
            (continuousOn_controlledSol_Icc hA hF_cont hF_lip hα le_rfl zero_le_one x))
          have hpr := (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).integrable_comp hf_int
          refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ?_
          change Integrable (fun s ↦ _) (volume.restrict (Icc 0 1))
          simpa [F, EuclideanSpace.coe_proj, u] using hpr
        exact (abs_intervalIntegral_le_of_le zero_le_one hα_int fun s hs ↦
          abs_le.mpr (hα.2 s hs.1)).trans_eq (by ring)
      have hsq : (x 0 + ∫ s in (0 : ℝ)..1, α s) ^ 2 ≤ (|x 0| + 1) ^ 2 := by
        have h1 : |x 0 + ∫ s in (0 : ℝ)..1, α s| ≤ |x 0| + 1 :=
          (abs_add_le _ _).trans (add_le_add le_rfl hint_abs)
        nlinarith [abs_nonneg (x 0 + ∫ s in (0 : ℝ)..1, α s), abs_nonneg (x 0),
          sq_abs (x 0 + ∫ s in (0 : ℝ)..1, α s)]
      exact Real.exp_le_exp.mpr (by linarith)
  have hline : DifferentiableAt ℝ (fun r : ℝ ↦ valueFunction F A ℓ φ 1 (r • u) 0) 0 := by
    let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ r • u
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ valueFunction F A ℓ φ 1 x 0
    have hsm : DifferentiableAt ℝ g 0 := differentiableAt_id.smul_const u
    have hfd : DifferentiableAt ℝ f (g 0) := by simpa only [g, zero_smul] using hdiff
    exact hfd.comp 0 hsm
  have hunit0 : u 0 = 1 := by simp [u]
  have h_eq_near : ∀ r ∈ Ioo (-1 : ℝ) 1,
      valueFunction F A ℓ φ 1 (r • u) 0 = Real.exp (-(|r| + 1) ^ 2) := fun r hr ↦ by
    have hr0 : (r • u) 0 = r := by simp [hunit0]
    rw [h_val_eq (r • u) (by rw [hr0]; exact (abs_lt.mpr hr).le), hr0]
  have hr_deriv : HasDerivAt (fun r : ℝ ↦ Real.exp (-(r + 1) ^ 2)) (-2 * Real.exp (-1)) 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r + 1) 1 (0 : ℝ) := (hasDerivAt_id 0).add_const 1
    have h2 := HasDerivAt.pow h1 2
    have h3 := h2.neg.exp
    refine h3.congr_deriv ?_
    norm_num; ring
  have hl_deriv : HasDerivAt (fun r : ℝ ↦ Real.exp (-(-r + 1) ^ 2)) (2 * Real.exp (-1)) 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -r + 1) (-1) (0 : ℝ) := (hasDerivAt_id 0).neg.add_const 1
    have h2 := HasDerivAt.pow h1 2
    have h3 := h2.neg.exp
    refine h3.congr_deriv ?_
    norm_num; ring
  have hd_pos : HasDerivWithinAt (fun r : ℝ ↦ valueFunction F A ℓ φ 1 (r • u) 0)
      (-2 * Real.exp (-1)) (Ioi 0) 0 := by
    refine hr_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · have h_mem : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [nhdsWithin_le_nhds h_mem, self_mem_nhdsWithin] with r hr hr0
      rw [h_eq_near r hr, abs_of_pos (mem_Ioi.mp hr0)]
    · rw [h_eq_near 0 (by norm_num), abs_zero]
  have hd_neg : HasDerivWithinAt (fun r : ℝ ↦ valueFunction F A ℓ φ 1 (r • u) 0)
      (2 * Real.exp (-1)) (Iio 0) 0 := by
    refine hl_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · have h_mem : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [nhdsWithin_le_nhds h_mem, self_mem_nhdsWithin] with r hr hr0
      rw [h_eq_near r hr, abs_of_neg (mem_Iio.mp hr0)]
    · rw [h_eq_near 0 (by norm_num), abs_zero]; simp
  have heq1 := ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv (Ioi (0 : ℝ))
    hline.hasDerivAt.hasDerivWithinAt hd_pos).symm
  have heq2 := ((uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv (Iio (0 : ℝ))
    hline.hasDerivAt.hasDerivWithinAt hd_neg).symm
  linarith [Real.exp_pos (-1)]

end Witnesses

end Dynamics
