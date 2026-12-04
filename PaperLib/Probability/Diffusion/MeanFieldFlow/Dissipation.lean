/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.MeanFieldFlow.Flow

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.Density

/-!
# Proximal-Gibbs Densities, $W_1$ Gradient Bounds, and Entropy Dissipation

This module develops the entropy-dissipation identities and cross-Hessian $W_1$ upper bounds along
positive-time regular flows `PaperLib.ProbabilityTheory.IsRegularTimeAveragedFlow`:

1. **Proximal-Gibbs densities and relative Fisher information**: `proximalGibbsDensity`,
   `proximalGibbs_eq_withDensity`, `torusRelFisher`, and `klDiv_le_mul_torusRelFisher`.
2. **Interaction-gradient $W_1$ bound and regular-flow differentiation helpers**:
   `norm_torusGrad_signedInteractionStar_le`
   ($\Vert \nabla_{x_i} W_{ij} \star (\mu - \mu') \Vert_\infty \le
     c_{ij}\,\mathcal{W}_1(\mu, \mu')$),
   joint continuity of `proximalPotential` and its time derivative, and partition-function
   differentiation (`klDiv_withDensity_proximalRefMeasure_eq`,
   `hasDerivAt_partition_proximalRefMeasure`, `div_partition_proximalRefMeasure_eq`).
3. **Proximal entropy dissipation**: continuous differentiability of
   $t \mapsto \mathcal{H}(\nu_t^i \mid \rho_t^i)$ on $(0, \infty)$ with exact dissipation identity
   (`hasDerivAt_klDiv_proximalRefMeasure_nu`, `continuousOn_klDiv_proximalRefMeasure_nu`) and $W_1$
   dissipation upper bound (`deriv_klDiv_proximalRefMeasure_nu_le`).

## Main declarations

* `PaperLib.ProbabilityTheory.integral_withDensity_ofReal_mul`,
  `PaperLib.ProbabilityTheory.integral_density_eq_one`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_div_pos_of_continuous`,
  `PaperLib.ProbabilityTheory.proximalGibbsDensity`,
  `PaperLib.ProbabilityTheory.proximalGibbsDensity_def`,
  `PaperLib.ProbabilityTheory.proximalGibbsDensity_apply`,
  `PaperLib.ProbabilityTheory.proximalGibbsDensity_pos`,
  `PaperLib.ProbabilityTheory.proximalGibbsDensity_pos_of_continuous`,
  `PaperLib.ProbabilityTheory.isTorusContDiff_proximalGibbsDensity`,
  `PaperLib.ProbabilityTheory.continuous_proximalGibbsDensity`,
  `PaperLib.ProbabilityTheory.integral_proximalGibbsDensity_eq_one`,
  `PaperLib.ProbabilityTheory.proximalGibbs_eq_withDensity`.
* `PaperLib.ProbabilityTheory.torusRelFisher`, `PaperLib.ProbabilityTheory.torusRelFisher_def`,
  `PaperLib.ProbabilityTheory.torusRelFisher_self`,
  `PaperLib.ProbabilityTheory.torusRelFisher_nonneg`,
  `PaperLib.ProbabilityTheory.klDiv_le_mul_torusRelFisher`.
* `PaperLib.ProbabilityTheory.norm_torusGrad_signedInteractionStar_le`,
  `PaperLib.ProbabilityTheory.continuousOn_proximalPotential_prod`,
  `PaperLib.ProbabilityTheory.continuousOn_proximalPotentialDot_prod`,
  `PaperLib.ProbabilityTheory.klDiv_withDensity_proximalRefMeasure_eq`,
  `PaperLib.ProbabilityTheory.hasDerivAt_partition_proximalRefMeasure`,
  `PaperLib.ProbabilityTheory.div_partition_proximalRefMeasure_eq`,
  `PaperLib.ProbabilityTheory.integral_proximalPotentialDot_sub`.
* `PaperLib.ProbabilityTheory.proximalEntropyDissipationRHS`,
  `PaperLib.ProbabilityTheory.proximalEntropyDissipationRHS_def`,
  `PaperLib.ProbabilityTheory.hasDerivAt_klDiv_proximalRefMeasure_nu`,
  `PaperLib.ProbabilityTheory.continuousOn_klDiv_proximalRefMeasure_nu`,
  `PaperLib.ProbabilityTheory.deriv_klDiv_proximalRefMeasure_nu_le`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Proximal-Gibbs densities and relative Fisher information -/

section ProximalDensityAndFisher

variable {d : ℕ}

private lemma mem_Icc_of_continuous_torus {V : Dynamics.EuclideanTorus d → ℝ}
    (hV : Continuous V) : ∃ a b : ℝ, ∀ z, V z ∈ Icc a b := by
  obtain ⟨z₁, _, hz₁⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hV.continuousOn
  obtain ⟨z₂, _, hz₂⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hV.continuousOn
  exact ⟨V z₁, V z₂, fun z ↦ ⟨hz₁ (mem_univ z), hz₂ (mem_univ z)⟩⟩

private lemma integrable_torus_of_continuous {f : Dynamics.EuclideanTorus d → ℝ}
    (hf : Continuous f) : Integrable f (euclideanTorusHaar d) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Integrating a function against `(euclideanTorusHaar d).withDensity (ENNReal.ofReal ∘ g)`
reduces to multiplying by `g` against `euclideanTorusHaar d` when `0 ≤ g`. -/
theorem integral_withDensity_ofReal_mul {g V : Dynamics.EuclideanTorus d → ℝ}
    (hgm : AEStronglyMeasurable g (euclideanTorusHaar d)) (hg0 : ∀ z, 0 ≤ g z) :
    ∫ z, V z ∂((euclideanTorusHaar d).withDensity (ENNReal.ofReal ∘ g)) =
      ∫ z, V z * g z ∂euclideanTorusHaar d := by
  change ∫ z, V z ∂((euclideanTorusHaar d).withDensity fun w ↦ ENNReal.ofReal (g w)) = _
  rw [TauCeti.Probability.integral_withDensity_ofReal hgm.aemeasurable (.of_forall hg0)]
  exact integral_congr_ae (.of_forall fun z ↦ mul_comm (g z) (V z))

/-- A nonnegative integrable density defining a probability measure against `euclideanTorusHaar d`
has Haar integral `1`. -/
theorem integral_density_eq_one {g : Dynamics.EuclideanTorus d → ℝ}
    (hg0 : ∀ z, 0 ≤ g z) (hg_int : Integrable g (euclideanTorusHaar d))
    (hprob : IsProbabilityMeasure ((euclideanTorusHaar d).withDensity (ENNReal.ofReal ∘ g))) :
    ∫ z, g z ∂euclideanTorusHaar d = 1 := by
  have hm := TauCeti.Probability.measureReal_withDensity_ofReal (μ := euclideanTorusHaar d)
    (ρ := g) (s := Set.univ) (.of_forall hg0) MeasurableSet.univ hg_int.integrableOn.aemeasurable
  change ((euclideanTorusHaar d).withDensity (ENNReal.ofReal ∘ g)).real Set.univ = _ at hm
  rw [@probReal_univ _ _ _ hprob, setIntegral_univ] at hm
  exact hm.symm

/-- Positivity of the Gibbs partition integral $\int \exp(-V/\tau)\,dz$ for continuous `V`. -/
theorem integral_exp_neg_div_pos_of_continuous (τ : ℝ) {V : Dynamics.EuclideanTorus d → ℝ}
    (hV : Continuous V) :
    0 < ∫ z, Real.exp (-V z / τ) ∂euclideanTorusHaar d := by
  obtain ⟨a, b, hab⟩ := mem_Icc_of_continuous_torus hV
  exact integral_exp_pos
    (integrable_exp_neg_div_of_mem_Icc hV.aestronglyMeasurable (.of_forall hab))

/-- Smooth probability density of `proximalGibbs τ V` with respect to `euclideanTorusHaar d`. -/
@[expose] def proximalGibbsDensity (τ : ℝ) (V : Dynamics.EuclideanTorus d → ℝ)
    (z : Dynamics.EuclideanTorus d) : ℝ :=
  Real.exp (-V z / τ) / ∫ y, Real.exp (-V y / τ) ∂euclideanTorusHaar d

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.proximalGibbsDensity`. -/
lemma proximalGibbsDensity_def (τ : ℝ) (V : Dynamics.EuclideanTorus d → ℝ)
    (z : Dynamics.EuclideanTorus d) :
    proximalGibbsDensity τ V z =
      Real.exp (-V z / τ) / ∫ y, Real.exp (-V y / τ) ∂euclideanTorusHaar d := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.proximalGibbsDensity`. -/
@[simp, grind =]
lemma proximalGibbsDensity_apply (τ : ℝ) (V : Dynamics.EuclideanTorus d → ℝ)
    (z : Dynamics.EuclideanTorus d) :
    proximalGibbsDensity τ V z =
      Real.exp (-V z / τ) / ∫ y, Real.exp (-V y / τ) ∂euclideanTorusHaar d := rfl

/-- Strict positivity of `proximalGibbsDensity τ V` for bounded measurable `V`. -/
theorem proximalGibbsDensity_pos {τ : ℝ} {V : Dynamics.EuclideanTorus d → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V (euclideanTorusHaar d))
    (hV : ∀ᵐ z ∂euclideanTorusHaar d, V z ∈ Icc a b) (z : Dynamics.EuclideanTorus d) :
    0 < proximalGibbsDensity τ V z :=
  div_pos (Real.exp_pos _) (integral_exp_pos (integrable_exp_neg_div_of_mem_Icc hVm hV))

/-- Strict positivity of `proximalGibbsDensity τ V` for continuous `V`. -/
theorem proximalGibbsDensity_pos_of_continuous (τ : ℝ) {V : Dynamics.EuclideanTorus d → ℝ}
    (hV : Continuous V) (z : Dynamics.EuclideanTorus d) :
    0 < proximalGibbsDensity τ V z :=
  div_pos (Real.exp_pos _) (integral_exp_neg_div_pos_of_continuous τ hV)

/-- `proximalGibbsDensity τ V` is `C^m` whenever `V` is `C^m`. -/
theorem isTorusContDiff_proximalGibbsDensity {m : ℕ∞ω} {τ : ℝ}
    {V : Dynamics.EuclideanTorus d → ℝ} (hV : IsTorusContDiff m V) :
    IsTorusContDiff m (proximalGibbsDensity τ V) := by
  let Z : ℝ := ∫ y, Real.exp (-V y / τ) ∂euclideanTorusHaar d
  have heq : proximalGibbsDensity τ V = fun z ↦ Z⁻¹ * Real.exp (-τ⁻¹ * V z) := by
    ext z; simp only [proximalGibbsDensity_apply, Z, div_eq_inv_mul]; ring_nf
  rw [heq]
  exact ((hV.const_smul (-τ⁻¹)).exp).const_smul Z⁻¹

/-- Continuity of `proximalGibbsDensity τ V` when `V` is continuous. -/
theorem continuous_proximalGibbsDensity {τ : ℝ} {V : Dynamics.EuclideanTorus d → ℝ}
    (hV : Continuous V) : Continuous (proximalGibbsDensity τ V) :=
  (Real.continuous_exp.comp ((hV.neg).div_const τ)).div_const _

/-- Unit Haar integral of `proximalGibbsDensity τ V` for bounded measurable `V`. -/
theorem integral_proximalGibbsDensity_eq_one {τ : ℝ} {V : Dynamics.EuclideanTorus d → ℝ}
    {a b : ℝ} (hVm : AEStronglyMeasurable V (euclideanTorusHaar d))
    (hV : ∀ᵐ z ∂euclideanTorusHaar d, V z ∈ Icc a b) :
    ∫ z, proximalGibbsDensity τ V z ∂euclideanTorusHaar d = 1 := by
  simp_rw [proximalGibbsDensity_apply, div_eq_mul_inv, integral_mul_const]
  exact mul_inv_cancel₀ (integral_exp_pos (integrable_exp_neg_div_of_mem_Icc hVm hV)).ne'

/-- `proximalGibbs τ V` equals `withDensity (ENNReal.ofReal ∘ proximalGibbsDensity τ V)`. -/
theorem proximalGibbs_eq_withDensity (τ : ℝ) (V : Dynamics.EuclideanTorus d → ℝ) :
    proximalGibbs τ V =
      (euclideanTorusHaar d).withDensity (ENNReal.ofReal ∘ proximalGibbsDensity τ V) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [proximalGibbs_def, tilted_apply' _ _ hs, withDensity_apply _ hs]
  rfl

/-- **Relative Fisher information** $\mathcal{I}(p\,dx \mid q\,dx) = \int_{\mathbb{T}^d}
\Vert p^{-1}\nabla p - q^{-1}\nabla q \Vert_2^2 p\,dx$ for smooth positive densities `p, q`. -/
@[expose] def torusRelFisher (p q : Dynamics.EuclideanTorus d → ℝ) : ℝ :=
  ∫ z, ‖(p z)⁻¹ • torusGrad p z - (q z)⁻¹ • torusGrad q z‖ ^ 2 * p z ∂euclideanTorusHaar d

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.torusRelFisher`. -/
lemma torusRelFisher_def (p q : Dynamics.EuclideanTorus d → ℝ) :
    torusRelFisher p q =
      ∫ z, ‖(p z)⁻¹ • torusGrad p z - (q z)⁻¹ • torusGrad q z‖ ^ 2 * p z
        ∂euclideanTorusHaar d := rfl

/-- Relative Fisher information vanishes when `p = q`. -/
@[simp]
lemma torusRelFisher_self (p : Dynamics.EuclideanTorus d → ℝ) : torusRelFisher p p = 0 := by
  simp [torusRelFisher_def]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.torusRelFisher` for nonnegative `p`. -/
theorem torusRelFisher_nonneg {p q : Dynamics.EuclideanTorus d → ℝ} (hp : ∀ z, 0 ≤ p z) :
    0 ≤ torusRelFisher p q := by
  rw [torusRelFisher_def]
  exact integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hp z)

/-- **KL–Fisher inequality** via `PaperLib.ProbabilityTheory.torusRelFisher`: if `ρ = q · m`
satisfies `IsTorusLogSobolev ρ κ` with `q > 0` `C¹` and `ν = p · m` with `p > 0` `C¹`, then
`(klDiv ν ρ).toReal ≤ κ * torusRelFisher p q`. -/
theorem klDiv_le_mul_torusRelFisher {ρ ν : Measure (Dynamics.EuclideanTorus d)}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] {κ : ℝ}
    (hLSI : IsTorusLogSobolev ρ κ) {q p : Dynamics.EuclideanTorus d → ℝ}
    (hρ : ρ = (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (q z))
    (hq_cd : IsTorusContDiff 1 q) (hq_pos : ∀ z, 0 < q z)
    (hν : ν = (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (p z))
    (hp_cd : IsTorusContDiff 1 p) (hp_pos : ∀ z, 0 < p z) :
    (InformationTheory.klDiv ν ρ).toReal ≤ κ * torusRelFisher p q := by
  have hkl := hLSI.klDiv_le_of_density hρ hq_cd hq_pos hν hp_cd hp_pos
  have hlog : ∀ z, torusGrad (Real.log ∘ q) z = (q z)⁻¹ • torusGrad q z := fun z ↦
    torusGrad_log hq_cd (fun w ↦ (hq_pos w).ne') z
  simp_rw [hlog] at hkl
  rw [← torusRelFisher_def] at hkl
  have hnn : 0 ≤ κ * torusRelFisher p q := by
    cases d with
    | zero =>
      have hzero : torusRelFisher p q = 0 := by
        rw [torusRelFisher_def]
        refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
        have hz : ∀ u : EuclideanSpace ℝ (Fin 0), u = 0 := fun u ↦ Subsingleton.elim u 0
        simp [hz (torusGrad p z), hz (torusGrad q z)]
      simp [hzero]
    | succ m =>
      have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
      exact mul_nonneg hLSI.nonneg (torusRelFisher_nonneg fun z ↦ (hp_pos z).le)
  exact ENNReal.toReal_le_of_le_ofReal hnn hkl

end ProximalDensityAndFisher

/-! ### 2. Interaction-gradient $W_1$ bound and continuity/differentiation helpers -/

section W1GradientAndContinuity

variable {K : ℕ} {dims : Fin K → ℕ}

private lemma norm_grad_inner_pot_le (I : PairwiseInteraction K dims) {i j : Fin K}
    (hij : i ≠ j) (x : Dynamics.EuclideanTorus (dims i))
    (u : EuclideanSpace ℝ (Fin (dims i))) (hu_norm : ‖u‖ = 1) :
    let ψ : Dynamics.EuclideanTorus (dims j) → ℝ :=
      fun y ↦ inner ℝ u (torusGrad (fun w ↦ I.pot i j w y) x)
    IsTorusContDiff 1 ψ ∧ ∀ y, ‖torusGrad ψ y‖ ≤ interactionCrossLipConst I i j := by
  intro ψ
  obtain ⟨x₀, rfl⟩ := Dynamics.surjective_euclideanTorusMk (dims i) x
  let E₁ := EuclideanSpace ℝ (Fin (dims i))
  let E₂ := EuclideanSpace ℝ (Fin (dims j))
  let potLift : E₁ × E₂ → ℝ := fun p ↦
    I.pot i j (Dynamics.euclideanTorusMk (dims i) p.1) (Dynamics.euclideanTorusMk (dims j) p.2)
  let T_dual : (E₁ × E₂ →L[ℝ] ℝ) →L[ℝ] E₁ :=
    (toDual ℝ E₁).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip (ContinuousLinearMap.inl ℝ E₁ E₂))
  let G_lift : E₂ → E₁ := fun uⱼ ↦
    torusGrad (fun w ↦ I.pot i j w (Dynamics.euclideanTorusMk (dims j) uⱼ))
      (Dynamics.euclideanTorusMk (dims i) x₀)
  have hG_eq : G_lift = fun uⱼ ↦ T_dual (fderiv ℝ potLift (x₀, uⱼ)) := by
    ext1 uⱼ
    dsimp only [G_lift, T_dual]
    rw [torusGrad_mk]
    change (toDual ℝ E₁).symm _ = (toDual ℝ E₁).symm _
    congr 1
    refine ContinuousLinearMap.ext fun vᵢ ↦ ?_
    let g0 : E₁ → E₁ × E₂ := fun w ↦ (w, uⱼ)
    have hg0 : HasFDerivAt g0 (ContinuousLinearMap.inl ℝ E₁ E₂) x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const uⱼ x₀)
    have hcomp :=
      ((I.contDiff_pot i j hij).differentiable (by norm_num) (x₀, uⱼ)).hasFDerivAt.comp x₀ hg0
    change fderiv ℝ (potLift ∘ g0) x₀ vᵢ = _
    rw [hcomp.fderiv]; rfl
  have hG_cd : ContDiff ℝ 1 G_lift := by
    rw [hG_eq]
    exact T_dual.contDiff.comp (((I.contDiff_pot i j hij).fderiv_right (m := 1) le_rfl).comp
      (contDiff_const.prodMk contDiff_id))
  have hψ_cd : IsTorusContDiff 1 ψ := by
    rw [isTorusContDiff_iff]
    change ContDiff ℝ 1 (fun uⱼ ↦ (innerSL ℝ u) (G_lift uⱼ))
    exact (innerSL ℝ u).contDiff.comp hG_cd
  refine ⟨hψ_cd, fun y ↦ ?_⟩
  obtain ⟨y₀, rfl⟩ := Dynamics.surjective_euclideanTorusMk (dims j) y
  set w := torusGrad ψ (Dynamics.euclideanTorusMk (dims j) y₀)
  by_cases hw : w = 0
  · rw [hw, norm_zero]; exact interactionCrossLipConst_nonneg I i j
  · let z : E₂ := ‖w‖⁻¹ • w
    have hz_norm : ‖z‖ = 1 := by
      simp only [z, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
    have hw_eq : ‖w‖ = inner ℝ w z := by
      simp only [z, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
      field_simp [norm_ne_zero_iff.mpr hw]
    have hderiv : inner ℝ w z = fderiv ℝ (ψ ∘ Dynamics.euclideanTorusMk (dims j)) y₀ z := by
      dsimp only [w]; rw [torusGrad_mk, inner_gradient_left]
    have hfd : fderiv ℝ (ψ ∘ Dynamics.euclideanTorusMk (dims j)) y₀ =
        (innerSL ℝ u).comp (crossHessian I i j (Dynamics.euclideanTorusMk (dims i) x₀)
          (Dynamics.euclideanTorusMk (dims j) y₀)) := by
      have hcomp := (innerSL ℝ u).hasFDerivAt.comp y₀
        (hG_cd.differentiable one_ne_zero y₀).hasFDerivAt
      change fderiv ℝ ((innerSL ℝ u) ∘ G_lift) y₀ = _
      rw [hcomp.fderiv, crossHessian_mk]
    rw [hw_eq, hderiv, hfd, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    calc inner ℝ u _ ≤ |inner ℝ u _| := le_abs_self _
      _ ≤ ‖u‖ * ‖crossHessian I i j (Dynamics.euclideanTorusMk (dims i) x₀)
            (Dynamics.euclideanTorusMk (dims j) y₀) z‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (‖crossHessian I i j (Dynamics.euclideanTorusMk (dims i) x₀)
            (Dynamics.euclideanTorusMk (dims j) y₀)‖ * ‖z‖) := by
          rw [hu_norm]
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
      _ = ‖crossHessian I i j (Dynamics.euclideanTorusMk (dims i) x₀)
            (Dynamics.euclideanTorusMk (dims j) y₀)‖ := by rw [hz_norm, mul_one, one_mul]
      _ ≤ interactionCrossLipConst I i j := norm_crossHessian_le_interactionCrossLipConst I hij _ _

/-- **Cross-Hessian $W_1$ interaction-gradient bound** (`\label{lem:mff-proximal-dissipation}` (a)):
for `i ≠ j` and probability measures `μ, μ'` on $\mathbb{T}^{d_j}$,
$\Vert \nabla_{x_i} W_{ij} \star (\mu - \mu') \Vert_\infty \le c_{ij}\,\mathcal{W}_1(\mu, \mu')$. -/
theorem norm_torusGrad_signedInteractionStar_le (I : PairwiseInteraction K dims) {i j : Fin K}
    (hij : i ≠ j) (μ μ' : Measure (Dynamics.EuclideanTorus (dims j)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (x : Dynamics.EuclideanTorus (dims i)) :
    ‖torusGrad (signedInteractionStar (I.pot i j) μ μ') x‖ ≤
      interactionCrossLipConst I i j * (TauCeti.wassersteinEDist 1 μ μ').toReal := by
  set v := torusGrad (signedInteractionStar (I.pot i j) μ μ') x
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact mul_nonneg (interactionCrossLipConst_nonneg I i j) ENNReal.toReal_nonneg
  · let u : EuclideanSpace ℝ (Fin (dims i)) := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
    have hv_eq_inner : ‖v‖ = inner ℝ u v := by
      simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
      field_simp [norm_ne_zero_iff.mpr hv]
    have hgrad_sub : v = ∫ y, torusGrad (fun w ↦ I.pot i j w y) x ∂μ -
        ∫ y, torusGrad (fun w ↦ I.pot i j w y) x ∂μ' := by
      dsimp only [v]
      have hcd1 : IsTorusContDiff 1 (interactionStar (I.pot i j) μ) :=
        (isTorusContDiff_interactionStar I hij μ).of_le (by simp)
      have hcd2 : IsTorusContDiff 1 (interactionStar (I.pot i j) μ') :=
        (isTorusContDiff_interactionStar I hij μ').of_le (by simp)
      have hfn : signedInteractionStar (I.pot i j) μ μ' =
          fun z ↦ interactionStar (I.pot i j) μ z - interactionStar (I.pot i j) μ' z := by
        ext z; exact signedInteractionStar_apply _ _ _ _
      rw [hfn, torusGrad_sub hcd1 hcd2 x, torusGrad_interactionStar I hij μ x,
        torusGrad_interactionStar I hij μ' x]
    let g_pot : Dynamics.EuclideanTorus (dims j) → EuclideanSpace ℝ (Fin (dims i)) :=
      fun y ↦ torusGrad (fun w ↦ I.pot i j w y) x
    have hg_cont : Continuous g_pot :=
      (continuous_torusGrad_pot I hij).comp (continuous_const.prodMk continuous_id)
    have hg_int_μ : Integrable g_pot μ :=
      hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hg_int_μ' : Integrable g_pot μ' :=
      hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    let ψ : Dynamics.EuclideanTorus (dims j) → ℝ := fun y ↦ inner ℝ u (g_pot y)
    have hinner_eq : inner ℝ u v = ∫ y, ψ y ∂μ - ∫ y, ψ y ∂μ' := by
      rw [hgrad_sub, inner_sub_right]
      congr 1
      · rw [← innerSL_apply_apply (𝕜 := ℝ) u (∫ y, g_pot y ∂μ),
          ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ u) hg_int_μ]; rfl
      · rw [← innerSL_apply_apply (𝕜 := ℝ) u (∫ y, g_pot y ∂μ'),
          ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ u) hg_int_μ']; rfl
    obtain ⟨hψ_cd, hψ_grad⟩ := norm_grad_inner_pot_le I hij x u hu_norm
    calc ‖v‖ = |inner ℝ u v| := by rw [← hv_eq_inner, abs_of_nonneg (norm_nonneg _)]
      _ = |∫ y, ψ y ∂μ - ∫ y, ψ y ∂μ'| := by rw [hinner_eq]
      _ ≤ interactionCrossLipConst I i j * (TauCeti.wassersteinEDist 1 μ μ').toReal :=
          abs_integral_sub_integral_le_mul_wassersteinEDist_one hψ_cd hψ_grad

private lemma continuousOn_interactionStar_of_narrow {d₁ d₂ : ℕ}
    {W : Dynamics.EuclideanTorus d₁ → Dynamics.EuclideanTorus d₂ → ℝ}
    (hW : Continuous (Function.uncurry W))
    {μ : ℝ → Measure (Dynamics.EuclideanTorus d₂)}
    (hμ_prob : ∀ ⦃t : ℝ⦄, 0 ≤ t → IsProbabilityMeasure (μ t))
    (hμ_cont : ∀ φ : Dynamics.EuclideanTorus d₂ → ℝ, Continuous φ →
      ContinuousOn (fun t ↦ ∫ y, φ y ∂μ t) (Ici 0)) :
    ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus d₁ ↦ interactionStar W (μ q.1) q.2)
      (Ici 0 ×ˢ Set.univ) := by
  intro q₀ hq₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hW_ball⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hW) (ε / 3) (by positivity)
  have hcont_t : ContinuousWithinAt (fun t ↦ ∫ y, W q₀.2 y ∂μ t) (Ici 0) q₀.1 :=
    hμ_cont (fun y ↦ W q₀.2 y) (hW.comp (continuous_const.prodMk continuous_id)) q₀.1 hq₀.1
  obtain ⟨δ₂, hδ₂, ht_ball⟩ := Metric.continuousWithinAt_iff.mp hcont_t (ε / 3) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hdist ↦ ?_⟩
  have hq1_dist : dist q.1 q₀.1 < δ₂ :=
    (le_max_left _ _ |>.trans_lt hdist).trans_le (min_le_right _ _)
  have hq2_dist : dist q.2 q₀.2 < δ₁ :=
    (le_max_right _ _ |>.trans_lt hdist).trans_le (min_le_left _ _)
  have hprob : IsProbabilityMeasure (μ q.1) := hμ_prob hq.1
  have hint1 : Integrable (fun y ↦ W q.2 y) (μ q.1) :=
    (hW.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint2 : Integrable (fun y ↦ W q₀.2 y) (μ q.1) :=
    (hW.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hdiff1 : |∫ y, W q.2 y ∂μ q.1 - ∫ y, W q₀.2 y ∂μ q.1| ≤ ε / 3 := by
    rw [← integral_sub hint1 hint2]
    calc |∫ y, (W q.2 y - W q₀.2 y) ∂μ q.1|
        = ‖∫ y, (W q.2 y - W q₀.2 y) ∂μ q.1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖W q.2 y - W q₀.2 y‖ ∂μ q.1 := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, ε / 3 ∂μ q.1 := integral_mono (hint1.sub hint2).norm (integrable_const _) fun y ↦ by
          have hp_dist : dist (q.2, y) (q₀.2, y) < δ₁ := by simp [Prod.dist_eq, hq2_dist]
          exact (hW_ball hp_dist).le
      _ = ε / 3 := by simp
  have hdiff2 : |∫ y, W q₀.2 y ∂μ q.1 - ∫ y, W q₀.2 y ∂μ q₀.1| < ε / 3 :=
    Real.dist_eq _ _ ▸ ht_ball hq.1 hq1_dist
  rw [Real.dist_eq, interactionStar_apply, interactionStar_apply]
  calc |∫ y, W q.2 y ∂μ q.1 - ∫ y, W q₀.2 y ∂μ q₀.1|
      ≤ |∫ y, W q.2 y ∂μ q.1 - ∫ y, W q₀.2 y ∂μ q.1| +
          |∫ y, W q₀.2 y ∂μ q.1 - ∫ y, W q₀.2 y ∂μ q₀.1| := abs_sub_le _ _ _
    _ < ε / 3 + ε / 3 := add_lt_add_of_le_of_lt hdiff1 hdiff2
    _ < ε := by linarith

/-- Joint continuity on `[0, ∞) × 𝕋^{d_i}` of `(t, z) ↦ proximalPotential I νHat t i z` along
a weak time-averaged flow. -/
theorem continuousOn_proximalPotential_prod {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
    {ν νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))}
    (h : IsWeakTimeAveragedFlow I τ α ν νHat) (i : Fin K) :
    ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦
      proximalPotential I νHat q.1 i q.2) (Ici 0 ×ˢ Set.univ) := by
  classical
  have heq : (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ proximalPotential I νHat q.1 i q.2) =
      fun q ↦ ∑ j ∈ Finset.univ.erase i, interactionStar (I.pot i j) (νHat j q.1) q.2 := by
    ext q; exact proximalPotential_apply _ _ _ _ _
  rw [heq]
  exact continuousOn_finsetSum _ fun j hj ↦ continuousOn_interactionStar_of_narrow
    (continuous_pot I (Finset.ne_of_mem_erase hj).symm) (fun _ ht ↦ h.prob_νHat j ht)
    (h.narrow_cont_νHat j)

/-- Joint continuity on `[0, ∞) × 𝕋^{d_i}` of the time derivative
`(t, z) ↦ α t * ∑_{j ≠ i} signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z`. -/
theorem continuousOn_proximalPotentialDot_prod {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
    {ν νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))}
    (h : IsWeakTimeAveragedFlow I τ α ν νHat) (i : Fin K) :
    ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦
      α q.1 * ∑ j ∈ Finset.univ.erase i,
        signedInteractionStar (I.pot i j) (ν j q.1) (νHat j q.1) q.2) (Ici 0 ×ˢ Set.univ) := by
  classical
  refine (h.α_cont.comp
      (continuousOn_fst : ContinuousOn (Prod.fst : ℝ × Dynamics.EuclideanTorus (dims i) → ℝ)
        (Ici 0 ×ˢ Set.univ))
      (fun _ hq ↦ hq.1)).mul
    (continuousOn_finsetSum _ fun j hj ↦ ?_)
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have heq : (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦
        signedInteractionStar (I.pot i j) (ν j q.1) (νHat j q.1) q.2) =
      fun q ↦ interactionStar (I.pot i j) (ν j q.1) q.2 -
        interactionStar (I.pot i j) (νHat j q.1) q.2 := by
    ext q; exact signedInteractionStar_apply _ _ _ _
  rw [heq]
  exact (continuousOn_interactionStar_of_narrow (continuous_pot I hij)
      (fun _ ht ↦ h.prob_ν j ht) (h.narrow_cont_ν j)).sub
    (continuousOn_interactionStar_of_narrow (continuous_pot I hij)
      (fun _ ht ↦ h.prob_νHat j ht) (h.narrow_cont_νHat j))

private lemma hasDerivAt_τ_of_contDiffOn {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Ici 0))
    {t : ℝ} (ht : 0 < t) : HasDerivAt τ (deriv τ t) t := by
  have hc : ContDiffAt ℝ 1 τ t := hτ.contDiffAt (Ici_mem_nhds ht)
  exact (hc.differentiableAt one_ne_zero).hasDerivAt

private lemma continuousOn_deriv_τ {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Ici 0)) :
    ContinuousOn (deriv τ) (Ioi 0) := by
  have hcd : ContDiffOn ℝ 1 τ (Ioi 0) := hτ.mono Ioi_subset_Ici_self
  have hfc : ContinuousOn (fderivWithin ℝ τ (Ioi 0)) (Ioi 0) :=
    hcd.continuousOn_fderivWithin isOpen_Ioi.uniqueDiffOn le_rfl
  exact (hfc.clm_apply (continuousOn_const (c := (1 : ℝ)))).congr fun t ht ↦ by
    dsimp only
    rw [fderivWithin_of_isOpen isOpen_Ioi ht]
    rfl

private lemma compact_pos_min {E : Type*} [TopologicalSpace E] [CompactSpace E]
    {a b : ℝ} (hab : a ≤ b) {F : ℝ × E → ℝ}
    (hFc : ContinuousOn F (Icc a b ×ˢ Set.univ))
    (hFpos : ∀ t ∈ Icc a b, ∀ z : E, 0 < F (t, z)) (hne : Nonempty E) :
    ∃ c > 0, ∀ t ∈ Icc a b, ∀ z : E, c ≤ F (t, z) := by
  have hne' : (Icc a b ×ˢ (Set.univ : Set E)).Nonempty :=
    ⟨(a, Classical.arbitrary E), ⟨le_rfl, hab⟩, mem_univ _⟩
  obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn hne' hFc
  exact ⟨F q₀, hFpos q₀.1 hq₀.1 q₀.2, fun t ht z ↦ hmin ⟨ht, mem_univ z⟩⟩

private lemma compact_abs_max {E : Type*} [TopologicalSpace E] [CompactSpace E]
    {a b : ℝ} (hab : a ≤ b) {F : ℝ × E → ℝ}
    (hFc : ContinuousOn F (Icc a b ×ˢ Set.univ)) (hne : Nonempty E) :
    ∃ M ≥ 0, ∀ t ∈ Icc a b, ∀ z : E, |F (t, z)| ≤ M := by
  have hne' : (Icc a b ×ˢ (Set.univ : Set E)).Nonempty :=
    ⟨(a, Classical.arbitrary E), ⟨le_rfl, hab⟩, mem_univ _⟩
  obtain ⟨q₀, _, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn hne' hFc.abs
  exact ⟨|F q₀|, abs_nonneg _, fun t ht z ↦ hmax ⟨ht, mem_univ z⟩⟩

private lemma compact_interval_pos_min {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hfpos : ∀ t ∈ Icc a b, 0 < f t) :
    ∃ c > 0, ∀ t ∈ Icc a b, c ≤ f t := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩ hfc
  exact ⟨f t₀, hfpos t₀ ht₀, fun t ht ↦ hmin ht⟩

private lemma compact_interval_abs_max {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc a b)) :
    ∃ M ≥ 0, ∀ t ∈ Icc a b, |f t| ≤ M := by
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hfc.abs
  exact ⟨|f t₀|, abs_nonneg _, fun t ht ↦ hmax ht⟩

private lemma continuousOn_torusHaar_integral_Ioo {d : ℕ} {t₁ t₂ : ℝ}
    {F : ℝ → Dynamics.EuclideanTorus d → ℝ} {env : Dynamics.EuclideanTorus d → ℝ}
    (henv : Integrable env (euclideanTorusHaar d))
    (hmeas : ∀ s ∈ Ioo t₁ t₂, AEStronglyMeasurable (F s) (euclideanTorusHaar d))
    (hbnd : ∀ s ∈ Ioo t₁ t₂, ∀ z, |F s z| ≤ env z)
    (hca : ∀ s ∈ Ioo t₁ t₂, ∀ z, ContinuousAt (fun r ↦ F r z) s) :
    ContinuousOn (fun s ↦ ∫ z, F s z ∂euclideanTorusHaar d) (Ioo t₁ t₂) := by
  intro s hs
  refine (continuousAt_of_dominated (bound := env)
    (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) hmeas)
    (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ .of_forall fun z ↦
      (Real.norm_eq_abs _).symm ▸ hbnd r hr z)
    henv (.of_forall fun z ↦ hca s hs z)).continuousWithinAt

private lemma continuousOn_torusHaar_integral_Ioo_of_jointCont {d : ℕ} {t₁ t₂ : ℝ}
    {F : ℝ → Dynamics.EuclideanTorus d → ℝ} {B : ℝ}
    (hFc : ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus d ↦ F q.1 q.2) (Ioo t₁ t₂ ×ˢ Set.univ))
    (hbnd : ∀ s ∈ Ioo t₁ t₂, ∀ z, |F s z| ≤ B) :
    ContinuousOn (fun s ↦ ∫ z, F s z ∂euclideanTorusHaar d) (Ioo t₁ t₂) :=
  continuousOn_torusHaar_integral_Ioo (integrable_const (max B 0))
    (fun _r hr ↦ (hFc.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦
      ⟨hr, mem_univ _⟩).aestronglyMeasurable)
    (fun r hr z ↦ (hbnd r hr z).trans (le_max_left _ _))
    (fun _s hs z ↦ (hFc.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨hs, mem_univ z⟩)).comp (continuousAt_id.prodMk continuousAt_const))

private lemma hasDerivAt_torusHaar_integral_Ioo {d : ℕ} {t₁ t₂ : ℝ}
    {F F' : ℝ → Dynamics.EuclideanTorus d → ℝ} {env : Dynamics.EuclideanTorus d → ℝ}
    (henv : Integrable env (euclideanTorusHaar d))
    (hF_int : ∀ s ∈ Ioo t₁ t₂, Integrable (F s) (euclideanTorusHaar d))
    (hF_meas : ∀ s ∈ Ioo t₁ t₂, AEStronglyMeasurable (F s) (euclideanTorusHaar d))
    (hF'_meas : ∀ s ∈ Ioo t₁ t₂, AEStronglyMeasurable (F' s) (euclideanTorusHaar d))
    (hbnd : ∀ s ∈ Ioo t₁ t₂, ∀ z, |F' s z| ≤ env z)
    (hdiff : ∀ s ∈ Ioo t₁ t₂, ∀ z, HasDerivAt (fun r ↦ F r z) (F' s z) s) :
    ∀ s ∈ Ioo t₁ t₂, HasDerivAt (fun r ↦ ∫ z, F r z ∂euclideanTorusHaar d)
      (∫ z, F' s z ∂euclideanTorusHaar d) s := fun s hs ↦
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hs.1 hs.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) hF_meas) (hF_int s hs) (hF'_meas s hs)
    (.of_forall fun z r hr ↦ by rw [Real.norm_eq_abs]; exact hbnd r hr z)
    henv (.of_forall fun z r hr ↦ hdiff r hr z)).2

/-- Free-energy decomposition of `klDiv (withDensity g) (proximalRefMeasure I τ νHat t i)`
for `g` representing either `p i t` or `pHat i t`. -/
theorem klDiv_withDensity_proximalRefMeasure_eq {I : PairwiseInteraction K dims}
    {τ α : ℝ → ℝ} {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K) {t : ℝ} (ht : 0 < t)
    {g : Dynamics.EuclideanTorus (dims i) → ℝ}
    (hg_nonneg : ∀ z, 0 ≤ g z) (hg_int : Integrable g (euclideanTorusHaar (dims i)))
    (hglog_int : Integrable (fun z ↦ g z * Real.log (g z)) (euclideanTorusHaar (dims i)))
    (hmeas_eq : (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ g) =
      (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ p i t) ∨
      (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ g) =
      (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ pHat i t)) :
    (InformationTheory.klDiv
        ((euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ g))
        (proximalRefMeasure I τ
          (fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s))
          t i)).toReal =
      ∫ z, g z * Real.log (g z) ∂euclideanTorusHaar (dims i) +
        (τ t)⁻¹ * ∫ z, proximalPotential I (fun j s ↦
          (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)) t i z * g z
            ∂euclideanTorusHaar (dims i) +
        Real.log (∫ z, Real.exp (-proximalPotential I (fun j s ↦
          (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)) t i z / τ t)
          ∂euclideanTorusHaar (dims i)) := by
  let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)
  let μ := (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ g)
  have hprob_μ : IsProbabilityMeasure μ := by
    rcases hmeas_eq with heq | heq
    · change μ = _ at heq; rw [heq]; exact h.toWeak.prob_ν i ht.le
    · change μ = _ at heq; rw [heq]; exact h.toWeak.prob_νHat i ht.le
  let _ (j : Fin K) : IsProbabilityMeasure (νHat j t) := h.toWeak.prob_νHat j ht.le
  let V := proximalPotential I νHat t i
  have hV_cd : IsTorusContDiff 2 V := isTorusContDiff_multiInteraction I (fun _ ↦ inferInstance) i
  obtain ⟨a, b, hab⟩ := mem_Icc_of_continuous_torus hV_cd.continuous
  have hmass : ∫ z, g z ∂euclideanTorusHaar (dims i) = 1 :=
    integral_density_eq_one hg_nonneg hg_int hprob_μ
  have hkl_haar : (InformationTheory.klDiv μ (euclideanTorusHaar (dims i))).toReal =
      ∫ z, g z * Real.log (g z) ∂euclideanTorusHaar (dims i) := by
    have hent_nn : 0 ≤ (euclideanTorusHaar (dims i)).entropy g :=
      Measure.entropy_nonneg (.of_forall hg_nonneg) hg_int hglog_int
    have hent_eq : (euclideanTorusHaar (dims i)).entropy g =
        ∫ z, g z * Real.log (g z) ∂euclideanTorusHaar (dims i) := by
      rw [Measure.entropy_def, hmass, Real.log_one, mul_zero, sub_zero]
    change (InformationTheory.klDiv ((euclideanTorusHaar (dims i)).withDensity fun z ↦
      ENNReal.ofReal (g z)) (euclideanTorusHaar (dims i))).toReal = _
    rw [Measure.klDiv_withDensity_eq_ofReal_entropy (.of_forall hg_nonneg) hg_int hglog_int hmass,
      ENNReal.toReal_ofReal hent_nn, hent_eq]
  have hkl_ne : InformationTheory.klDiv μ (euclideanTorusHaar (dims i)) ≠ ⊤ := by
    change InformationTheory.klDiv ((euclideanTorusHaar (dims i)).withDensity fun z ↦
      ENNReal.ofReal (g z)) (euclideanTorusHaar (dims i)) ≠ ⊤
    rw [Measure.klDiv_withDensity_eq_ofReal_entropy (.of_forall hg_nonneg) hg_int hglog_int hmass]
    exact ENNReal.ofReal_ne_top
  have hτ_pos := h.toWeak.τ_pos ht.le
  have hfe := klDiv_proximalGibbs_eq_freeEnergy (μ := μ) hτ_pos
    hV_cd.continuous.aestronglyMeasurable (.of_forall hab) hkl_ne
  rw [proximalRefMeasure_apply]
  have hVμ : ∫ z, V z ∂μ = ∫ z, V z * g z ∂euclideanTorusHaar (dims i) :=
    integral_withDensity_ofReal_mul hg_int.aestronglyMeasurable hg_nonneg
  have hmul : τ t * (InformationTheory.klDiv μ (proximalGibbs (τ t) V)).toReal =
      τ t * (∫ z, g z * Real.log (g z) ∂euclideanTorusHaar (dims i) +
        (τ t)⁻¹ * ∫ z, V z * g z ∂euclideanTorusHaar (dims i) +
        Real.log (∫ z, Real.exp (-V z / τ t) ∂euclideanTorusHaar (dims i))) := by
    rw [← hfe, hkl_haar, hVμ]
    field_simp [hτ_pos.ne']; ring
  exact mul_left_cancel₀ hτ_pos.ne' hmul

/-- Continuous differentiability on `(t₁, t₂) ⊆ (0, ∞)` of the Gibbs partition function
$Z_t^i = \int \exp(-V_t^i(z)/\tau_t)\,dz$. -/
theorem hasDerivAt_partition_proximalRefMeasure {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
    {ν νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))}
    (h : IsWeakTimeAveragedFlow I τ α ν νHat) (hτ_cd : ContDiffOn ℝ 1 τ (Ici 0)) (i : Fin K)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) :
    let V : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦ proximalPotential I νHat s i z
    let VDot : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦
      α s * ∑ j ∈ Finset.univ.erase i,
        signedInteractionStar (I.pot i j) (ν j s) (νHat j s) z
    let Z : ℝ → ℝ := fun s ↦ ∫ z, Real.exp (-V s z / τ s) ∂euclideanTorusHaar (dims i)
    (∀ s ∈ Ioo t₁ t₂,
      HasDerivAt Z
        (∫ z, Real.exp (-V s z / τ s) *
          (-(VDot s z * τ s - V s z * deriv τ s) / τ s ^ 2) ∂euclideanTorusHaar (dims i)) s) ∧
    ContinuousOn (fun s ↦
      ∫ z, Real.exp (-V s z / τ s) *
        (-(VDot s z * τ s - V s z * deriv τ s) / τ s ^ 2) ∂euclideanTorusHaar (dims i))
      (Ioo t₁ t₂) ∧
    ContinuousOn Z (Ioo t₁ t₂) := by
  intro V VDot Z
  have hVc := continuousOn_proximalPotential_prod h i
  have hVDotc := continuousOn_proximalPotentialDot_prod h i
  have hsub_cc : Icc t₁ t₂ ×ˢ (Set.univ : Set (Dynamics.EuclideanTorus (dims i))) ⊆
      Ici 0 ×ˢ Set.univ :=
    Set.prod_mono_left fun _ hs ↦ ht₁.le.trans hs.1
  have hsub_oo : Ioo t₁ t₂ ×ˢ (Set.univ : Set (Dynamics.EuclideanTorus (dims i))) ⊆
      Ici 0 ×ˢ Set.univ :=
    Set.prod_mono_left fun _ hs ↦ ht₁.le.trans hs.1.le
  have hτ_cont : ContinuousOn τ (Icc t₁ t₂) := hτ_cd.continuousOn.mono fun _ hs ↦ ht₁.le.trans hs.1
  have hτ'_cont : ContinuousOn (deriv τ) (Icc t₁ t₂) :=
    (continuousOn_deriv_τ hτ_cd).mono fun _ hs ↦ ht₁.trans_le hs.1
  obtain ⟨τ_min, hτ_min_pos, hτ_min⟩ := compact_interval_pos_min ht₁₂.le hτ_cont
    fun s hs ↦ h.τ_pos (ht₁.le.trans hs.1)
  obtain ⟨τ_max, _, hτ_max⟩ := compact_interval_abs_max ht₁₂.le hτ_cont
  obtain ⟨τ'_max, _, hτ'_max⟩ := compact_interval_abs_max ht₁₂.le hτ'_cont
  obtain ⟨V_max, _, hV_max⟩ := compact_abs_max ht₁₂.le (hVc.mono hsub_cc) inferInstance
  obtain ⟨VDot_max, _, hVDot_max⟩ := compact_abs_max ht₁₂.le (hVDotc.mono hsub_cc) inferInstance
  let E_fun : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦ Real.exp (-V s z / τ s)
  have hE_cont : ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ E_fun q.1 q.2)
      (Icc t₁ t₂ ×ˢ Set.univ) :=
    Real.continuous_exp.comp_continuousOn <|
      ((hVc.mono hsub_cc).neg).div
        (hτ_cont.comp (continuousOn_fst : ContinuousOn Prod.fst (Icc t₁ t₂ ×ˢ Set.univ))
          (fun q hq ↦ hq.1))
        fun q hq ↦ (h.τ_pos (ht₁.le.trans hq.1.1)).ne'
  obtain ⟨E_max, _, hE_max⟩ := compact_abs_max ht₁₂.le hE_cont inferInstance
  let F' : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦
    Real.exp (-V s z / τ s) * (-(VDot s z * τ s - V s z * deriv τ s) / τ s ^ 2)
  let B : ℝ := E_max * ((VDot_max * τ_max + V_max * τ'_max) / τ_min ^ 2)
  have hB_bound : ∀ s ∈ Ioo t₁ t₂, ∀ z, |F' s z| ≤ B := fun s hs z ↦ by
    have hs_cc := Ioo_subset_Icc_self hs
    have h1 := hE_max s hs_cc z; have h2 := hVDot_max s hs_cc z; have h3 := hτ_max s hs_cc
    have h4 := hV_max s hs_cc z; have h5 := hτ'_max s hs_cc; have h6 := hτ_min s hs_cc
    have hnum : |-(VDot s z * τ s - V s z * deriv τ s)| ≤ VDot_max * τ_max + V_max * τ'_max := by
      rw [abs_neg]
      calc |VDot s z * τ s - V s z * deriv τ s|
          ≤ |VDot s z * τ s| + |V s z * deriv τ s| := abs_sub _ _
        _ = |VDot s z| * |τ s| + |V s z| * |deriv τ s| := by simp only [abs_mul]
        _ ≤ VDot_max * τ_max + V_max * τ'_max := by gcongr
    have hden : τ_min ^ 2 ≤ |τ s ^ 2| := by
      rw [abs_of_pos (sq_pos_of_pos (h.τ_pos (ht₁.le.trans hs_cc.1)))]
      exact pow_le_pow_left₀ hτ_min_pos.le h6 2
    dsimp only [F', B]
    rw [abs_mul, abs_div]
    exact mul_le_mul h1 (div_le_div₀ (by positivity) hnum (pow_pos hτ_min_pos 2) hden)
      (div_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  have hF'_cont_on : ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ F' q.1 q.2)
      (Ioo t₁ t₂ ×ˢ Set.univ) := by
    have hτ_oo := hτ_cont.mono Ioo_subset_Icc_self
    have hτ'_oo := hτ'_cont.mono Ioo_subset_Icc_self
    have hE_oo := hE_cont.mono (Set.prod_mono_left Ioo_subset_Icc_self)
    have hV_oo := hVc.mono hsub_oo
    have hVDot_oo := hVDotc.mono hsub_oo
    have hfst_oo : ContinuousOn (Prod.fst : ℝ × Dynamics.EuclideanTorus (dims i) → ℝ)
        (Ioo t₁ t₂ ×ˢ Set.univ) := continuousOn_fst
    refine hE_oo.mul (((hVDot_oo.mul (hτ_oo.comp hfst_oo fun _ hq ↦ hq.1)).sub
      (hV_oo.mul (hτ'_oo.comp hfst_oo fun _ hq ↦ hq.1))).neg.div
        ((hτ_oo.comp hfst_oo fun _ hq ↦ hq.1).pow 2)
        fun q hq ↦ pow_ne_zero 2 (h.τ_pos (ht₁.le.trans hq.1.1.le)).ne')
  refine ⟨hasDerivAt_torusHaar_integral_Ioo (integrable_const B)
    (fun s hs ↦ integrable_torus_of_continuous <| hE_cont.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨Ioo_subset_Icc_self hs, mem_univ _⟩)
    (fun r hr ↦ (hE_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦
      ⟨Ioo_subset_Icc_self hr, mem_univ _⟩).aestronglyMeasurable)
    (fun s hs ↦ (hF'_cont_on.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦
      ⟨hs, mem_univ _⟩).aestronglyMeasurable)
    hB_bound (fun r hr z ↦ ?_),
    continuousOn_torusHaar_integral_Ioo_of_jointCont hF'_cont_on hB_bound,
    continuousOn_torusHaar_integral_Ioo_of_jointCont
      (hE_cont.mono (Set.prod_mono_left Ioo_subset_Icc_self))
      fun r hr z ↦ hE_max r (Ioo_subset_Icc_self hr) z⟩
  have hr_pos : 0 < r := ht₁.trans hr.1
  have hVd := h.hasDerivAt_proximalPotential i hr_pos z
  have hτd := hasDerivAt_τ_of_contDiffOn hτ_cd hr_pos
  have hdiv : HasDerivAt (fun x ↦ -V x z / τ x)
      ((-(VDot r z * τ r - V r z * deriv τ r)) / τ r ^ 2) r := by
    have hnum := hVd.neg.div hτd (h.τ_pos hr_pos.le).ne'
    refine hnum.congr_deriv ?_
    dsimp only [V, VDot, Pi.neg_apply]; ring
  exact hdiv.exp

/-- Ratio formula for $Z_t^{-1} \partial_t Z_t$ in terms of expectations against `proximalGibbs`.
-/
theorem div_partition_proximalRefMeasure_eq {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
    {ν νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))}
    (h : IsWeakTimeAveragedFlow I τ α ν νHat) (i : Fin K) {t : ℝ} (ht : 0 < t) :
    let V := proximalPotential I νHat t i
    let VDot := fun z ↦ α t * ∑ j ∈ Finset.univ.erase i,
      signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z
    let Z := ∫ z, Real.exp (-V z / τ t) ∂euclideanTorusHaar (dims i)
    let q := proximalGibbsDensity (τ t) V
    (∫ z, Real.exp (-V z / τ t) *
      (-(VDot z * τ t - V z * deriv τ t) / τ t ^ 2) ∂euclideanTorusHaar (dims i)) / Z =
      -((τ t)⁻¹ * ∫ z, VDot z * q z ∂euclideanTorusHaar (dims i)) +
        (deriv τ t / τ t ^ 2) * ∫ z, V z * q z ∂euclideanTorusHaar (dims i) := by
  intro V VDot Z q
  have hprob_νHat : ∀ j, IsProbabilityMeasure (νHat j t) := fun j ↦ h.prob_νHat j ht.le
  have hV_cd : IsTorusContDiff 2 V := isTorusContDiff_multiInteraction I (fun _ ↦ inferInstance) i
  have hq_cd : IsTorusContDiff 2 q := isTorusContDiff_proximalGibbsDensity hV_cd
  obtain ⟨a, b, hab⟩ := mem_Icc_of_continuous_torus hV_cd.continuous
  have hZ_pos : 0 < Z := integral_exp_pos
    (integrable_exp_neg_div_of_mem_Icc hV_cd.continuous.aestronglyMeasurable (.of_forall hab))
  have hτ_pos := h.τ_pos ht.le
  have hVDot_cont : Continuous VDot :=
    (continuousOn_proximalPotentialDot_prod h i).comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht.le, mem_univ _⟩
  have hz1 : Integrable (fun z ↦ -((τ t)⁻¹ * (VDot z * q z))) (euclideanTorusHaar (dims i)) :=
    integrable_torus_of_continuous (continuous_const.mul (hVDot_cont.mul hq_cd.continuous)).neg
  have hz2 : Integrable (fun z ↦ (deriv τ t / τ t ^ 2) * (V z * q z))
      (euclideanTorusHaar (dims i)) :=
    integrable_torus_of_continuous (continuous_const.mul (hV_cd.continuous.mul hq_cd.continuous))
  rw [div_eq_inv_mul, ← integral_const_mul]
  rw [show (fun z ↦ Z⁻¹ * (Real.exp (-V z / τ t) *
        (-(VDot z * τ t - V z * deriv τ t) / τ t ^ 2))) =
      fun z ↦ -((τ t)⁻¹ * (VDot z * q z)) + (deriv τ t / τ t ^ 2) * (V z * q z) from by
    ext z; dsimp only [q, proximalGibbsDensity_apply, Z]; field_simp [hτ_pos.ne', hZ_pos.ne']; ring,
    integral_add hz1 hz2, integral_neg, integral_const_mul, integral_const_mul]

private lemma integrable_signedInteractionStar {I : PairwiseInteraction K dims}
    {ν νHat : ∀ j : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims j))} {t : ℝ}
    (hprob_ν : ∀ j, IsProbabilityMeasure (ν j t))
    (hprob_νHat : ∀ j, IsProbabilityMeasure (νHat j t))
    {i j : Fin K} (hij : i ≠ j) (μ : Measure (Dynamics.EuclideanTorus (dims i)))
    [IsFiniteMeasure μ] :
    Integrable (fun z ↦ signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z) μ := by
  have h1 : IsProbabilityMeasure (ν j t) := hprob_ν j
  have h2 : IsProbabilityMeasure (νHat j t) := hprob_νHat j
  have heq : signedInteractionStar (I.pot i j) (ν j t) (νHat j t) = fun z ↦
      interactionStar (I.pot i j) (ν j t) z - interactionStar (I.pot i j) (νHat j t) z := by
    ext z; exact signedInteractionStar_apply _ _ _ _
  rw [heq]
  exact ((isTorusContDiff_interactionStar I hij (ν j t)).continuous.sub
    (isTorusContDiff_interactionStar I hij (νHat j t)).continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)

/-- Decomposition of $\int \partial_t V_t^i\,d\mu - \int \partial_t V_t^i\,d\rho_t^i$ over
`j ≠ i`. -/
theorem integral_proximalPotentialDot_sub {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
    {ν νHat : ∀ j : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims j))}
    (h : IsWeakTimeAveragedFlow I τ α ν νHat) (i : Fin K) {t : ℝ} (ht : 0 < t)
    (μ : Measure (Dynamics.EuclideanTorus (dims i))) [IsFiniteMeasure μ] :
    let VDot := fun z ↦ α t * ∑ j ∈ Finset.univ.erase i,
      signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z
    ∫ z, VDot z ∂μ - ∫ z, VDot z ∂proximalRefMeasure I τ νHat t i =
      α t * ∑ j ∈ Finset.univ.erase i,
        (∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z ∂μ -
          ∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z
            ∂proximalRefMeasure I τ νHat t i) := by
  have hprob_ν : ∀ j, IsProbabilityMeasure (ν j t) := fun j ↦ h.prob_ν j ht.le
  have hprob_νHat : ∀ j, IsProbabilityMeasure (νHat j t) := fun j ↦ h.prob_νHat j ht.le
  have hprob_ρ : IsProbabilityMeasure (proximalRefMeasure I τ νHat t i) :=
    let _ (j : Fin K) := hprob_νHat j
    isProbabilityMeasure_proximalRefMeasure I τ (fun _ ↦ inferInstance) i
  have hint1 : ∀ j ∈ Finset.univ.erase i, Integrable
      (fun z ↦ signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z) μ := fun j hj ↦
    integrable_signedInteractionStar hprob_ν hprob_νHat (Finset.ne_of_mem_erase hj).symm μ
  have hint2 : ∀ j ∈ Finset.univ.erase i, Integrable
      (fun z ↦ signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z)
      (proximalRefMeasure I τ νHat t i) := fun j hj ↦
    integrable_signedInteractionStar hprob_ν hprob_νHat (Finset.ne_of_mem_erase hj).symm _
  dsimp only
  simp_rw [integral_const_mul, integral_finsetSum (Finset.univ.erase i) hint1,
    integral_finsetSum (Finset.univ.erase i) hint2, Finset.sum_sub_distrib, mul_sub]

end W1GradientAndContinuity

/-! ### 3. Proximal entropy dissipation along positive-time regular flows -/

section ProximalEntropyDissipation

variable {K : ℕ} {dims : Fin K → ℕ}

private lemma integral_pDot_eq_zero {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
    {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K) {t : ℝ} (ht : 0 < t) :
    ∫ z, pDot i t z ∂euclideanTorusHaar (dims i) = 0 := by
  let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)
  have hprob_νHat : ∀ j, IsProbabilityMeasure (νHat j t) := fun j ↦ h.toWeak.prob_νHat j ht.le
  have hV_cd : IsTorusContDiff 2 (proximalPotential I νHat t i) :=
    isTorusContDiff_multiInteraction I (fun _ ↦ inferInstance) i
  have hp_cd := h.p_contDiff i ht
  have hX_cd : IsTorusContDiff 1 (fun w ↦ p i t w •
      torusGrad (proximalPotential I νHat t i) w) :=
    (hp_cd.of_le (by simp)).smul (isTorusContDiff_torusGrad hV_cd (m := 1) (by norm_num))
  have hpDot_eq : ∀ z, pDot i t z = torusDiv (fun w ↦ p i t w •
      torusGrad (proximalPotential I νHat t i) w) z + τ t * euclideanTorusLaplacian (p i t) z :=
    h.pde i ht
  simp_rw [hpDot_eq]
  rw [integral_add (f := fun w ↦ torusDiv (fun u ↦ p i t u •
        torusGrad (proximalPotential I νHat t i) u) w)
      (g := fun w ↦ τ t * euclideanTorusLaplacian (p i t) w)
      (integrable_torus_of_continuous (continuous_torusDiv hX_cd))
      (integrable_torus_of_continuous
        (continuous_const.mul (continuous_euclideanTorusLaplacian hp_cd))),
    integral_torusDiv_eq_zero hX_cd, zero_add, integral_const_mul,
    integral_euclideanTorusLaplacian_eq_zero hp_cd, mul_zero]

private lemma torusDiv_add' {d : ℕ} {X Y : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)}
    (hX : IsTorusContDiff 1 X) (hY : IsTorusContDiff 1 Y) (z : Dynamics.EuclideanTorus d) :
    torusDiv (fun w ↦ X w + Y w) z = torusDiv X z + torusDiv Y z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  rw [torusDiv_mk, torusDiv_mk, torusDiv_mk]
  change ∑ i, (fderiv ℝ ((X ∘ Dynamics.euclideanTorusMk d) +
    (Y ∘ Dynamics.euclideanTorusMk d)) x (EuclideanSpace.single i 1)).ofLp i = _
  rw [((hX.differentiable one_ne_zero x).hasFDerivAt.add
    (hY.differentiable one_ne_zero x).hasFDerivAt).fderiv]; simp [Finset.sum_add_distrib]

private lemma torusDiv_const_smul' {d : ℕ} (c : ℝ)
    {X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)}
    (hX : IsTorusContDiff 1 X) (z : Dynamics.EuclideanTorus d) :
    torusDiv (fun w ↦ c • X w) z = c * torusDiv X z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z; rw [torusDiv_mk, torusDiv_mk]
  change ∑ i, (fderiv ℝ (c • (X ∘ Dynamics.euclideanTorusMk d)) x
    (EuclideanSpace.single i 1)).ofLp i = _
  rw [((hX.differentiable one_ne_zero x).hasFDerivAt.const_smul c).fderiv]; simp [Finset.mul_sum]

private lemma hasDerivAt_entropy_nu {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
    {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) :
    let E₁ : ℝ → ℝ := fun s ↦
      ∫ z, p i s z * Real.log (p i s z) ∂euclideanTorusHaar (dims i)
    let F₁' : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ :=
      fun s z ↦ pDot i s z * (Real.log (p i s z) + 1)
    (∀ s ∈ Ioo t₁ t₂, HasDerivAt E₁ (∫ z, F₁' s z ∂euclideanTorusHaar (dims i)) s) ∧
      ContinuousOn (fun s ↦ ∫ z, F₁' s z ∂euclideanTorusHaar (dims i)) (Ioo t₁ t₂) := by
  intro E₁ F₁'
  have hp_cc : ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ p i q.1 q.2)
      (Icc t₁ t₂ ×ˢ Set.univ) :=
    (h.p_cont i).mono (Set.prod_mono_left fun _ hs ↦ ht₁.trans_le hs.1)
  have hpDot_cc : ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ pDot i q.1 q.2)
      (Icc t₁ t₂ ×ˢ Set.univ) :=
    (h.pDot_cont i).mono (Set.prod_mono_left fun _ hs ↦ ht₁.trans_le hs.1)
  obtain ⟨p_min, hp_min_pos, hp_min⟩ := compact_pos_min ht₁₂.le hp_cc
    (fun s hs z ↦ h.p_pos i (ht₁.trans_le hs.1) z) inferInstance
  obtain ⟨p_max, _, hp_max⟩ := compact_abs_max ht₁₂.le hp_cc inferInstance
  obtain ⟨pDot_max, _, hpDot_max⟩ := compact_abs_max ht₁₂.le hpDot_cc inferInstance
  let B₁ : ℝ := pDot_max * (max |Real.log p_min| |Real.log p_max| + 1)
  have hB₁ : ∀ s ∈ Ioo t₁ t₂, ∀ z, |F₁' s z| ≤ B₁ := fun s hs z ↦ by
    have hs_cc := Ioo_subset_Icc_self hs
    have hlog : |Real.log (p i s z)| ≤ max |Real.log p_min| |Real.log p_max| := by
      rw [abs_le]
      exact ⟨(neg_le_neg (le_max_left _ _)).trans
          ((neg_abs_le _).trans (Real.log_le_log hp_min_pos (hp_min s hs_cc z))),
        (Real.log_le_log (h.p_pos i (ht₁.trans hs.1) z)
          ((le_abs_self _).trans (hp_max s hs_cc z))).trans
          ((le_abs_self _).trans (le_max_right _ _))⟩
    calc |F₁' s z| = |pDot i s z| * |Real.log (p i s z) + 1| := abs_mul _ _
      _ ≤ pDot_max * (|Real.log (p i s z)| + 1) := by
          gcongr
          · exact hpDot_max s hs_cc z
          · exact (abs_add_le (Real.log (p i s z)) 1).trans_eq (by rw [abs_one])
      _ ≤ B₁ := by dsimp only [B₁]; gcongr
  have hF₁'_oo : ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ F₁' q.1 q.2)
      (Ioo t₁ t₂ ×ˢ Set.univ) :=
    (hpDot_cc.mono (Set.prod_mono_left Ioo_subset_Icc_self)).mul
      (((Real.continuousOn_log.comp (hp_cc.mono (Set.prod_mono_left Ioo_subset_Icc_self))
        fun q hq ↦ (h.p_pos i (ht₁.trans hq.1.1) q.2).ne')).add continuousOn_const)
  refine ⟨hasDerivAt_torusHaar_integral_Ioo (integrable_const B₁)
    (fun s hs ↦ integrable_torus_of_continuous <| Real.continuous_mul_log.comp
      (h.p_contDiff i (ht₁.trans hs.1)).continuous)
    (fun r hr ↦ (Real.continuous_mul_log.comp
      (h.p_contDiff i (ht₁.trans hr.1)).continuous).aestronglyMeasurable)
    (fun s hs ↦ (hF₁'_oo.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦
      ⟨hs, mem_univ _⟩).aestronglyMeasurable)
    hB₁ (fun r hr z ↦ by
      have hr_pos := ht₁.trans hr.1
      have hpd := h.p_hasDerivAt i hr_pos z
      exact (hpd.mul (hpd.log (h.p_pos i hr_pos z).ne')).congr_deriv
        (by dsimp only [F₁']; field_simp [(h.p_pos i hr_pos z).ne'])),
    continuousOn_torusHaar_integral_Ioo_of_jointCont hF₁'_oo hB₁⟩

private lemma hasDerivAt_potential_nu {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
    {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) :
    let ν := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ p j s)
    let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)
    let V : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦ proximalPotential I νHat s i z
    let VDot : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦
      α s * ∑ j ∈ Finset.univ.erase i, signedInteractionStar (I.pot i j) (ν j s) (νHat j s) z
    let E₂ : ℝ → ℝ := fun s ↦ ∫ z, V s z * p i s z ∂euclideanTorusHaar (dims i)
    let F₂' : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ :=
      fun s z ↦ VDot s z * p i s z + V s z * pDot i s z
    (∀ s ∈ Ioo t₁ t₂, HasDerivAt E₂ (∫ z, F₂' s z ∂euclideanTorusHaar (dims i)) s) ∧
      ContinuousOn E₂ (Ioo t₁ t₂) ∧
      ContinuousOn (fun s ↦ ∫ z, F₂' s z ∂euclideanTorusHaar (dims i)) (Ioo t₁ t₂) := by
  intro ν νHat V VDot E₂ F₂'
  have hVc := continuousOn_proximalPotential_prod h.toWeak i
  have hVDotc := continuousOn_proximalPotentialDot_prod h.toWeak i
  have hsub_cc : Icc t₁ t₂ ×ˢ (Set.univ : Set (Dynamics.EuclideanTorus (dims i))) ⊆
      Ici 0 ×ˢ Set.univ :=
    Set.prod_mono_left fun _ hs ↦ ht₁.le.trans hs.1
  have hsub_oo : Ioo t₁ t₂ ×ˢ (Set.univ : Set (Dynamics.EuclideanTorus (dims i))) ⊆
      Ici 0 ×ˢ Set.univ :=
    Set.prod_mono_left fun _ hs ↦ ht₁.le.trans hs.1.le
  have hp_cc : ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ p i q.1 q.2)
      (Icc t₁ t₂ ×ˢ Set.univ) :=
    (h.p_cont i).mono (Set.prod_mono_left fun _ hs ↦ ht₁.trans_le hs.1)
  have hpDot_cc : ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ pDot i q.1 q.2)
      (Icc t₁ t₂ ×ˢ Set.univ) :=
    (h.pDot_cont i).mono (Set.prod_mono_left fun _ hs ↦ ht₁.trans_le hs.1)
  obtain ⟨p_max, hp_max_nn, hp_max⟩ := compact_abs_max ht₁₂.le hp_cc inferInstance
  obtain ⟨pDot_max, _, hpDot_max⟩ := compact_abs_max ht₁₂.le hpDot_cc inferInstance
  obtain ⟨V_max, hV_max_nn, hV_max⟩ := compact_abs_max ht₁₂.le (hVc.mono hsub_cc) inferInstance
  obtain ⟨VDot_max, _, hVDot_max⟩ := compact_abs_max ht₁₂.le (hVDotc.mono hsub_cc) inferInstance
  let B₂ : ℝ := VDot_max * p_max + V_max * pDot_max
  have hB₂ : ∀ s ∈ Ioo t₁ t₂, ∀ z, |F₂' s z| ≤ B₂ := fun s hs z ↦ by
    have hs_cc := Ioo_subset_Icc_self hs
    have h1 := hVDot_max s hs_cc z; have h2 := hp_max s hs_cc z
    have h3 := hV_max s hs_cc z; have h4 := hpDot_max s hs_cc z
    calc |F₂' s z| ≤ |VDot s z * p i s z| + |V s z * pDot i s z| := abs_add_le _ _
      _ = |VDot s z| * |p i s z| + |V s z| * |pDot i s z| := by simp only [abs_mul]
      _ ≤ B₂ := by dsimp only [B₂]; gcongr
  have hF₂'_oo : ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ F₂' q.1 q.2)
      (Ioo t₁ t₂ ×ˢ Set.univ) :=
    ((hVDotc.mono hsub_oo).mul (hp_cc.mono (Set.prod_mono_left Ioo_subset_Icc_self))).add
      ((hVc.mono hsub_oo).mul (hpDot_cc.mono (Set.prod_mono_left Ioo_subset_Icc_self)))
  have hE₂_oo : ContinuousOn
      (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ V q.1 q.2 * p i q.1 q.2)
      (Ioo t₁ t₂ ×ˢ Set.univ) :=
    (hVc.mono hsub_oo).mul (hp_cc.mono (Set.prod_mono_left Ioo_subset_Icc_self))
  refine ⟨hasDerivAt_torusHaar_integral_Ioo (integrable_const B₂)
    (fun s hs ↦ integrable_torus_of_continuous <| (hVc.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht₁.le.trans hs.1.le, mem_univ _⟩).mul
        (h.p_contDiff i (ht₁.trans hs.1)).continuous)
    (fun r hr ↦ ((hVc.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦
      ⟨ht₁.le.trans hr.1.le, mem_univ _⟩).mul
        (h.p_contDiff i (ht₁.trans hr.1)).continuous).aestronglyMeasurable)
    (fun s hs ↦ (hF₂'_oo.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦
      ⟨hs, mem_univ _⟩).aestronglyMeasurable)
    hB₂ (fun r hr z ↦ (h.toWeak.hasDerivAt_proximalPotential i (ht₁.trans hr.1) z).mul
      (h.p_hasDerivAt i (ht₁.trans hr.1) z)),
    continuousOn_torusHaar_integral_Ioo_of_jointCont hE₂_oo (B := V_max * p_max) fun r hr z ↦ by
      rw [abs_mul]
      exact mul_le_mul (hV_max r (Ioo_subset_Icc_self hr) z) (hp_max r (Ioo_subset_Icc_self hr) z)
        (abs_nonneg _) hV_max_nn,
    continuousOn_torusHaar_integral_Ioo_of_jointCont hF₂'_oo hB₂⟩

private lemma integral_log_p_add_inv_tau_V_mul_pDot {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
    {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K) {t : ℝ} (ht : 0 < t) :
    let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)
    let V := proximalPotential I νHat t i
    let q_t := proximalGibbsDensity (τ t) V
    ∫ z, (Real.log (p i t z) + (τ t)⁻¹ * V z) * pDot i t z ∂euclideanTorusHaar (dims i) =
      -(τ t * torusRelFisher (p i t) q_t) := by
  intro νHat V q_t
  have hτ_pos := h.toWeak.τ_pos ht.le
  let _ (j : Fin K) : IsProbabilityMeasure (νHat j t) := h.toWeak.prob_νHat j ht.le
  have hp_cd := h.p_contDiff i ht; have hp_pos := h.p_pos i ht
  have hV_cd : IsTorusContDiff 2 V := isTorusContDiff_multiInteraction I (fun _ ↦ inferInstance) i
  have hZt_pos : 0 < ∫ z, Real.exp (-V z / τ t) ∂euclideanTorusHaar (dims i) :=
    integral_exp_neg_div_pos_of_continuous (τ t) hV_cd.continuous
  let Z : ℝ := ∫ z, Real.exp (-V z / τ t) ∂euclideanTorusHaar (dims i)
  have hZ_pos : 0 < Z := hZt_pos
  let f : Dynamics.EuclideanTorus (dims i) → ℝ := fun z ↦ Real.log (p i t z) + (τ t)⁻¹ * V z
  have hf_cd : IsTorusContDiff 1 f := ((hp_cd.of_le (by simp)).log hp_pos).add
    ((isTorusContDiff_const 1 (τ t)⁻¹).mul (hV_cd.of_le (by simp)))
  let X : Dynamics.EuclideanTorus (dims i) → EuclideanSpace ℝ (Fin (dims i)) :=
    fun w ↦ p i t w • torusGrad V w + τ t • torusGrad (p i t) w
  have hX_cd : IsTorusContDiff 1 X :=
    ((hp_cd.of_le (by simp)).smul (isTorusContDiff_torusGrad hV_cd (m := 1) (by norm_num))).add
      ((isTorusContDiff_torusGrad hp_cd (m := 1) (by norm_num)).const_smul _)
  have hpDot_eq : ∀ z, pDot i t z = torusDiv X z := fun z ↦ by
    have hgrad_p := isTorusContDiff_torusGrad hp_cd (m := 1) (by norm_num)
    have hgrad_V := isTorusContDiff_torusGrad hV_cd (m := 1) (by norm_num)
    rw [h.pde i ht z, euclideanTorusLaplacian_eq_torusDiv_torusGrad hp_cd,
      ← torusDiv_const_smul' (τ t) hgrad_p]
    exact (torusDiv_add' ((hp_cd.of_le (by simp)).smul hgrad_V) (hgrad_p.const_smul _) z).symm
  have hgrad_q : ∀ z, (q_t z)⁻¹ • torusGrad q_t z = -(τ t)⁻¹ • torusGrad V z := fun z ↦ by
    have heq_q : q_t = Z⁻¹ • fun w ↦ Real.exp (-(τ t)⁻¹ * V w) := by
      ext w
      change Real.exp (-V w / τ t) / Z = Z⁻¹ * Real.exp (-(τ t)⁻¹ * V w)
      rw [div_eq_inv_mul, neg_div, div_eq_inv_mul, ← neg_mul]
    have harg_cd : IsTorusContDiff 1 (fun w ↦ -(τ t)⁻¹ * V w) :=
      (isTorusContDiff_const 1 (-(τ t)⁻¹)).mul (hV_cd.of_le (by simp))
    have hgrad_e : torusGrad q_t z = (Z⁻¹ * Real.exp (-V z / τ t) * -(τ t)⁻¹) •
        torusGrad V z := by
      rw [heq_q, torusGrad_smul, torusGrad_exp harg_cd,
        show (fun w ↦ -(τ t)⁻¹ * V w) = (-(τ t)⁻¹) • V from by ext w; simp,
        torusGrad_smul, smul_smul, smul_smul]
      congr 1; simp only [div_eq_inv_mul, neg_mul]; ring_nf
    rw [hgrad_e, smul_smul]; congr 1
    have hne : Real.exp (-V z / τ t) ≠ 0 := (Real.exp_pos _).ne'
    have hqt_eq : q_t z = Real.exp (-V z / τ t) / Z := rfl
    rw [hqt_eq]
    field_simp [hZ_pos.ne', hne, hτ_pos.ne']
  have hgrad_f : ∀ z, torusGrad f z =
      (p i t z)⁻¹ • torusGrad (p i t) z - (q_t z)⁻¹ • torusGrad q_t z := fun z ↦ by
    have hlog_add : torusGrad (fun w ↦ Real.log (p i t w) + (τ t)⁻¹ * V w) z =
        torusGrad (fun w ↦ Real.log (p i t w)) z + torusGrad (fun w ↦ (τ t)⁻¹ * V w) z :=
      torusGrad_add ((hp_cd.of_le (by simp)).log hp_pos)
        ((hV_cd.of_le (by simp)).const_smul _) z
    dsimp only [f]
    rw [hlog_add, torusGrad_log (hp_cd.of_le (by simp)) (fun w ↦ (hp_pos w).ne') z,
      torusGrad_const_smul, hgrad_q, neg_smul, sub_neg_eq_add]
  have hX_eq_f : ∀ z, X z = (τ t * p i t z) • torusGrad f z := fun z ↦ by
    rw [hgrad_f, hgrad_q, neg_smul, sub_neg_eq_add, smul_add, smul_smul, smul_smul]
    dsimp only [X]
    rw [show (τ t * p i t z) * (p i t z)⁻¹ = τ t by field_simp [(hp_pos z).ne'],
      show (τ t * p i t z) * (τ t)⁻¹ = p i t z by field_simp [hτ_pos.ne'], add_comm]
  have hibp := integral_mul_torusDiv_eq_neg_integral_inner_torusGrad hf_cd hX_cd
  simp_rw [hpDot_eq]
  change ∫ z, f z * torusDiv X z ∂euclideanTorusHaar (dims i) = _
  rw [hibp, torusRelFisher_def, ← integral_const_mul, neg_inj]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [hX_eq_f z, real_inner_smul_right, real_inner_self_eq_norm_sq, hgrad_f z]; ring

/-- Exact time derivative of $t \mapsto \mathcal{H}(\nu_t^i \mid \rho_t^i)$ along a regular
time-averaged flow: Fisher-information dissipation, cross-interaction drift variation, and
annealing temperature variation. -/
@[expose] def proximalEntropyDissipationRHS (I : PairwiseInteraction K dims)
    (τ α : ℝ → ℝ) (p pHat : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ)
    (i : Fin K) (t : ℝ) : ℝ :=
  let ν := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ p j s);
  let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s);
  (-(τ t * torusRelFisher (p i t)
      (proximalGibbsDensity (τ t) (proximalPotential I νHat t i))) +
    (α t / τ t) * ∑ j ∈ Finset.univ.erase i,
      (∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z ∂ν i t -
        ∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z
          ∂proximalRefMeasure I τ νHat t i)) +
    (deriv τ t / τ t ^ 2) *
      (∫ z, proximalPotential I νHat t i z ∂proximalRefMeasure I τ νHat t i -
        ∫ z, proximalPotential I νHat t i z ∂ν i t)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.proximalEntropyDissipationRHS`. -/
lemma proximalEntropyDissipationRHS_def (I : PairwiseInteraction K dims)
    (τ α : ℝ → ℝ) (p pHat : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ)
    (i : Fin K) (t : ℝ) :
    proximalEntropyDissipationRHS I τ α p pHat i t =
      (let ν := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ p j s);
      let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s);
      (-(τ t * torusRelFisher (p i t)
          (proximalGibbsDensity (τ t) (proximalPotential I νHat t i))) +
        (α t / τ t) * ∑ j ∈ Finset.univ.erase i,
          (∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z ∂ν i t -
            ∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z
              ∂proximalRefMeasure I τ νHat t i)) +
        (deriv τ t / τ t ^ 2) *
          (∫ z, proximalPotential I νHat t i z ∂proximalRefMeasure I τ νHat t i -
            ∫ z, proximalPotential I νHat t i z ∂ν i t)) := rfl

private lemma hasDerivAt_klDiv_proximalRefMeasure_nu_aux {I : PairwiseInteraction K dims}
    {τ α : ℝ → ℝ} {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) :
    let ν := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ p j s)
    let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)
    let G := fun t ↦ (InformationTheory.klDiv (ν i t) (proximalRefMeasure I τ νHat t i)).toReal
    (∀ t ∈ Ioo t₁ t₂, HasDerivAt G (proximalEntropyDissipationRHS I τ α p pHat i t) t) ∧
      ContinuousOn (proximalEntropyDissipationRHS I τ α p pHat i) (Ioo t₁ t₂) := by
  intro ν νHat G
  have hZ := hasDerivAt_partition_proximalRefMeasure h.toWeak h.τ_contDiff i ht₁ ht₁₂
  have hE₁ := hasDerivAt_entropy_nu h i ht₁ ht₁₂
  have hE₂ := hasDerivAt_potential_nu h i ht₁ ht₁₂
  let V : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦ proximalPotential I νHat s i z
  let VDot : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ := fun s z ↦
    α s * ∑ j ∈ Finset.univ.erase i, signedInteractionStar (I.pot i j) (ν j s) (νHat j s) z
  let Z : ℝ → ℝ := fun s ↦ ∫ z, Real.exp (-V s z / τ s) ∂euclideanTorusHaar (dims i)
  let E₁ : ℝ → ℝ := fun s ↦ ∫ z, p i s z * Real.log (p i s z) ∂euclideanTorusHaar (dims i)
  let F₁' : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ :=
    fun s z ↦ pDot i s z * (Real.log (p i s z) + 1)
  let E₂ : ℝ → ℝ := fun s ↦ ∫ z, V s z * p i s z ∂euclideanTorusHaar (dims i)
  let F₂' : ℝ → Dynamics.EuclideanTorus (dims i) → ℝ :=
    fun s z ↦ VDot s z * p i s z + V s z * pDot i s z
  have hVc := continuousOn_proximalPotential_prod h.toWeak i
  have hVDotc := continuousOn_proximalPotentialDot_prod h.toWeak i
  have hτ_cont : ContinuousOn τ (Icc t₁ t₂) :=
    h.τ_contDiff.continuousOn.mono fun _ hs ↦ ht₁.le.trans hs.1
  have hτ'_cont : ContinuousOn (deriv τ) (Icc t₁ t₂) :=
    (continuousOn_deriv_τ h.τ_contDiff).mono fun _ hs ↦ ht₁.trans_le hs.1
  have hG_eq : EqOn G (fun s ↦ E₁ s + (τ s)⁻¹ * E₂ s + Real.log (Z s)) (Ioo t₁ t₂) := fun s hs ↦
    klDiv_withDensity_proximalRefMeasure_eq h i (ht₁.trans hs.1)
      (fun z ↦ (h.p_pos i (ht₁.trans hs.1) z).le)
      (h.p_contDiff i (ht₁.trans hs.1)).integrable_euclideanTorusHaar
      (integrable_torus_of_continuous (Real.continuous_mul_log.comp
        (h.p_contDiff i (ht₁.trans hs.1)).continuous)) (Or.inl rfl)
  have hZ_pos : ∀ s ∈ Ioo t₁ t₂, 0 < Z s := fun s hs ↦ by
    let _ (j : Fin K) : IsProbabilityMeasure (νHat j s) :=
      h.toWeak.prob_νHat j (ht₁.trans hs.1).le
    exact integral_exp_neg_div_pos_of_continuous (τ s)
      (isTorusContDiff_multiInteraction I (fun _ ↦ inferInstance) i).continuous
  have h_raw_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt
      (fun s ↦ E₁ s + (τ s)⁻¹ * E₂ s + Real.log (Z s))
      ((∫ z, F₁' t z ∂euclideanTorusHaar (dims i)) +
        ((-(deriv τ t / τ t ^ 2)) * E₂ t + (τ t)⁻¹ * ∫ z, F₂' t z ∂euclideanTorusHaar (dims i)) +
        (∫ z, Real.exp (-V t z / τ t) * (-(VDot t z * τ t - V t z * deriv τ t) / τ t ^ 2)
          ∂euclideanTorusHaar (dims i)) / Z t) t :=
    fun t ht ↦ by
      have ht_pos := ht₁.trans ht.1
      have hτd :=
        (hasDerivAt_τ_of_contDiffOn h.τ_contDiff ht_pos).inv (h.toWeak.τ_pos ht_pos.le).ne'
      exact ((hE₁.1 t ht).add ((hτd.mul (hE₂.1 t ht)).congr_deriv
        (by simp only [Pi.inv_apply]; ring))).add ((hZ.1 t ht).log (hZ_pos t ht).ne')
  have h_eq_G' : ∀ t ∈ Ioo t₁ t₂,
      ((∫ z, F₁' t z ∂euclideanTorusHaar (dims i)) +
        ((-(deriv τ t / τ t ^ 2)) * E₂ t + (τ t)⁻¹ * ∫ z, F₂' t z ∂euclideanTorusHaar (dims i)) +
        (∫ z, Real.exp (-V t z / τ t) *
          (-(VDot t z * τ t - V t z * deriv τ t) / τ t ^ 2) ∂euclideanTorusHaar (dims i)) / Z t) =
      proximalEntropyDissipationRHS I τ α p pHat i t := fun t ht ↦ by
    have ht_pos := ht₁.trans ht.1
    let _ : IsProbabilityMeasure (ν i t) := h.toWeak.prob_ν i ht_pos.le
    let _ (j : Fin K) : IsProbabilityMeasure (νHat j t) := h.toWeak.prob_νHat j ht_pos.le
    have hp_cd := h.p_contDiff i ht_pos; have hp_pos := h.p_pos i ht_pos
    have hV_cd : IsTorusContDiff 2 (V t) :=
      isTorusContDiff_multiInteraction I (fun _ ↦ inferInstance) i
    let q_t := proximalGibbsDensity (τ t) (V t)
    have hq_cd : IsTorusContDiff 2 q_t := isTorusContDiff_proximalGibbsDensity hV_cd
    have hq_pos : ∀ z, 0 < q_t z := proximalGibbsDensity_pos_of_continuous (τ t) hV_cd.continuous
    have hint_logp : Integrable (fun z ↦ Real.log (p i t z) * pDot i t z)
        (euclideanTorusHaar (dims i)) := integrable_torus_of_continuous <|
      (continuousOn_log.comp_continuous hp_cd.continuous fun z ↦ (hp_pos z).ne').mul
        ((h.pDot_cont i).comp_continuous (continuous_const.prodMk continuous_id)
          fun _ ↦ ⟨ht_pos, mem_univ _⟩)
    have hint_pDot : Integrable (pDot i t) (euclideanTorusHaar (dims i)) :=
      integrable_torus_of_continuous ((h.pDot_cont i).comp_continuous
        (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht_pos, mem_univ _⟩)
    have hint_VpDot : Integrable (fun z ↦ (τ t)⁻¹ * V t z * pDot i t z)
        (euclideanTorusHaar (dims i)) := integrable_torus_of_continuous <|
      (continuous_const.mul hV_cd.continuous).mul ((h.pDot_cont i).comp_continuous
        (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht_pos, mem_univ _⟩)
    have hint_VDotp : Integrable (fun z ↦ (τ t)⁻¹ * (VDot t z * p i t z))
        (euclideanTorusHaar (dims i)) := integrable_torus_of_continuous <|
      continuous_const.mul ((hVDotc.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨ht_pos.le, mem_univ _⟩).mul hp_cd.continuous)
    have hE₁_eq : ∫ z, F₁' t z ∂euclideanTorusHaar (dims i) =
        ∫ z, Real.log (p i t z) * pDot i t z ∂euclideanTorusHaar (dims i) := by
      rw [show (fun z ↦ F₁' t z) = fun z ↦ Real.log (p i t z) * pDot i t z + pDot i t z from by
        ext z; dsimp only [F₁']; ring, integral_add hint_logp hint_pDot,
        integral_pDot_eq_zero h i ht_pos, add_zero]
    have hE₂_eq : (τ t)⁻¹ * ∫ z, F₂' t z ∂euclideanTorusHaar (dims i) =
        ∫ z, (τ t)⁻¹ * (VDot t z * p i t z) ∂euclideanTorusHaar (dims i) +
        ∫ z, (τ t)⁻¹ * V t z * pDot i t z ∂euclideanTorusHaar (dims i) := by
      rw [← integral_const_mul]
      simp_rw [show ∀ z, (τ t)⁻¹ * F₂' t z = (τ t)⁻¹ * (VDot t z * p i t z) +
        (τ t)⁻¹ * V t z * pDot i t z from fun z ↦ by dsimp only [F₂']; ring]
      exact integral_add hint_VDotp hint_VpDot
    have hV_int_ν : E₂ t = ∫ z, V t z ∂ν i t :=
      (integral_withDensity_ofReal_mul hp_cd.continuous.aestronglyMeasurable
        fun z ↦ (hp_pos z).le).symm
    have hV_int_ρ : ∫ z, V t z * q_t z ∂euclideanTorusHaar (dims i) =
        ∫ z, V t z ∂proximalRefMeasure I τ νHat t i := by
      rw [proximalRefMeasure_apply, proximalGibbs_eq_withDensity]
      exact (integral_withDensity_ofReal_mul hq_cd.continuous.aestronglyMeasurable
        fun z ↦ (hq_pos z).le).symm
    have hVDot_int_ν : ∫ z, VDot t z * p i t z ∂euclideanTorusHaar (dims i) =
        ∫ z, VDot t z ∂ν i t :=
      (integral_withDensity_ofReal_mul hp_cd.continuous.aestronglyMeasurable
        fun z ↦ (hp_pos z).le).symm
    have hVDot_int_ρ : ∫ z, VDot t z * q_t z ∂euclideanTorusHaar (dims i) =
        ∫ z, VDot t z ∂proximalRefMeasure I τ νHat t i := by
      rw [proximalRefMeasure_apply, proximalGibbs_eq_withDensity]
      exact (integral_withDensity_ofReal_mul hq_cd.continuous.aestronglyMeasurable
        fun z ↦ (hq_pos z).le).symm
    have hadd_f : ∫ z, Real.log (p i t z) * pDot i t z ∂euclideanTorusHaar (dims i) +
        ∫ z, (τ t)⁻¹ * V t z * pDot i t z ∂euclideanTorusHaar (dims i) =
        -(τ t * torusRelFisher (p i t) q_t) := by
      rw [← integral_add hint_logp hint_VpDot]
      simpa only [add_mul] using integral_log_p_add_inv_tau_V_mul_pDot h i ht_pos
    rw [hE₁_eq, hE₂_eq, div_partition_proximalRefMeasure_eq h.toWeak i ht_pos,
      integral_const_mul, hVDot_int_ν, hVDot_int_ρ, hV_int_ν, hV_int_ρ]
    calc (∫ z, Real.log (p i t z) * pDot i t z ∂euclideanTorusHaar (dims i)) +
          ((-(deriv τ t / τ t ^ 2)) * ∫ z, V t z ∂ν i t +
            ((τ t)⁻¹ * ∫ z, VDot t z ∂ν i t +
              ∫ z, (τ t)⁻¹ * V t z * pDot i t z ∂euclideanTorusHaar (dims i))) +
          (-((τ t)⁻¹ * ∫ z, VDot t z ∂proximalRefMeasure I τ νHat t i) +
            (deriv τ t / τ t ^ 2) * ∫ z, V t z ∂proximalRefMeasure I τ νHat t i)
        = (∫ z, Real.log (p i t z) * pDot i t z ∂euclideanTorusHaar (dims i) +
            ∫ z, (τ t)⁻¹ * V t z * pDot i t z ∂euclideanTorusHaar (dims i)) +
          (τ t)⁻¹ * (∫ z, VDot t z ∂ν i t - ∫ z, VDot t z ∂proximalRefMeasure I τ νHat t i) +
          (deriv τ t / τ t ^ 2) *
            (∫ z, V t z ∂proximalRefMeasure I τ νHat t i - ∫ z, V t z ∂ν i t) := by ring
      _ = proximalEntropyDissipationRHS I τ α p pHat i t := by
          rw [proximalEntropyDissipationRHS_def]
          dsimp only
          rw [hadd_f, integral_proximalPotentialDot_sub h.toWeak i ht_pos (ν i t)]
          ring
  refine ⟨fun t ht ↦ ((h_raw_deriv t ht).congr_deriv (h_eq_G' t ht)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hr ↦ hG_eq hr), ?_⟩
  have hτ_oo := hτ_cont.mono Ioo_subset_Icc_self
  have hτ'_oo := hτ'_cont.mono Ioo_subset_Icc_self
  have hraw_cont : ContinuousOn (fun t ↦
      (∫ z, F₁' t z ∂euclideanTorusHaar (dims i)) +
        ((-(deriv τ t / τ t ^ 2)) * E₂ t + (τ t)⁻¹ * ∫ z, F₂' t z ∂euclideanTorusHaar (dims i)) +
        (∫ z, Real.exp (-V t z / τ t) *
          (-(VDot t z * τ t - V t z * deriv τ t) / τ t ^ 2) ∂euclideanTorusHaar (dims i)) / Z t)
      (Ioo t₁ t₂) :=
    (hE₁.2.add (((hτ'_oo.div (hτ_oo.pow 2) fun t ht ↦ pow_ne_zero 2
      (h.toWeak.τ_pos (ht₁.trans ht.1).le).ne').neg.mul hE₂.2.1).add
      ((hτ_oo.inv₀ fun t ht ↦ (h.toWeak.τ_pos (ht₁.trans ht.1).le).ne').mul hE₂.2.2))).add
      (hZ.2.1.div hZ.2.2 fun s hs ↦ (hZ_pos s hs).ne')
  exact hraw_cont.congr fun t ht ↦ (h_eq_G' t ht).symm

/-- **Proximal entropy dissipation identity** (`\label{lem:mff-proximal-dissipation}` (b)):
for every `0 < t`, $t \mapsto \mathcal{H}(\nu_t^i \mid \rho_t^i)$ is differentiable at `t` with
exact derivative `proximalEntropyDissipationRHS I τ α p pHat i t`. -/
theorem hasDerivAt_klDiv_proximalRefMeasure_nu {I : PairwiseInteraction K dims}
    {τ α : ℝ → ℝ} {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K) {t : ℝ} (ht : 0 < t) :
    let ν := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ p j s)
    let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)
    HasDerivAt
      (fun s ↦ (InformationTheory.klDiv (ν i s) (proximalRefMeasure I τ νHat s i)).toReal)
      (proximalEntropyDissipationRHS I τ α p pHat i t) t :=
  (hasDerivAt_klDiv_proximalRefMeasure_nu_aux h i (half_pos ht)
    ((half_lt_self ht).trans (lt_two_mul_self ht))).1 t
    ⟨half_lt_self ht, lt_two_mul_self ht⟩

/-- Continuity on `(0, ∞)` of the derivative of $t \mapsto \mathcal{H}(\nu_t^i \mid \rho_t^i)$. -/
theorem continuousOn_klDiv_proximalRefMeasure_nu {I : PairwiseInteraction K dims}
    {τ α : ℝ → ℝ} {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K) :
    ContinuousOn (proximalEntropyDissipationRHS I τ α p pHat i) (Ioi 0) := fun t ht ↦
  ((hasDerivAt_klDiv_proximalRefMeasure_nu_aux h i (half_pos ht)
    ((half_lt_self ht).trans (lt_two_mul_self ht))).2 t
      ⟨half_lt_self ht, lt_two_mul_self ht⟩).continuousAt
    (Ioo_mem_nhds (half_lt_self ht) (lt_two_mul_self ht)) |>.continuousWithinAt

/-- **Proximal entropy dissipation $W_1$ upper bound** (`\label{lem:mff-proximal-dissipation}` (b)).
-/
theorem deriv_klDiv_proximalRefMeasure_nu_le {I : PairwiseInteraction K dims}
    {τ α : ℝ → ℝ} {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}
    (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K) {t : ℝ} (ht : 0 < t) :
    let ν := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ p j s)
    let νHat := fun j s ↦ (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)
    proximalEntropyDissipationRHS I τ α p pHat i t ≤ -(τ t * torusRelFisher (p i t)
        (proximalGibbsDensity (τ t) (proximalPotential I νHat t i))) +
      (α t / τ t) * ∑ j ∈ Finset.univ.erase i,
        interactionCrossLipConst I i j *
          (TauCeti.wassersteinEDist 1 (ν j t) (νHat j t)).toReal *
          (TauCeti.wassersteinEDist 1 (ν i t) (proximalRefMeasure I τ νHat t i)).toReal +
      (deriv τ t / τ t ^ 2) *
        (∫ z, proximalPotential I νHat t i z ∂proximalRefMeasure I τ νHat t i -
          ∫ z, proximalPotential I νHat t i z ∂ν i t) := by
  intro ν νHat
  have hτ_pos := h.toWeak.τ_pos ht.le
  have hα_nn := h.toWeak.α_nonneg ht.le
  let _ (j : Fin K) : IsProbabilityMeasure (ν j t) := h.toWeak.prob_ν j ht.le
  let _ (j : Fin K) : IsProbabilityMeasure (νHat j t) := h.toWeak.prob_νHat j ht.le
  let _ : IsProbabilityMeasure (proximalRefMeasure I τ νHat t i) :=
    isProbabilityMeasure_proximalRefMeasure I τ (fun _ ↦ inferInstance) i
  rw [proximalEntropyDissipationRHS_def]
  have hsum : ∑ j ∈ Finset.univ.erase i,
        (∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z ∂ν i t -
          ∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z
            ∂proximalRefMeasure I τ νHat t i) ≤
      ∑ j ∈ Finset.univ.erase i,
        interactionCrossLipConst I i j *
          (TauCeti.wassersteinEDist 1 (ν j t) (νHat j t)).toReal *
          (TauCeti.wassersteinEDist 1 (ν i t) (proximalRefMeasure I τ νHat t i)).toReal := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hij := (Finset.ne_of_mem_erase hj).symm
    let g := signedInteractionStar (I.pot i j) (ν j t) (νHat j t)
    have hg_cd : IsTorusContDiff 1 g :=
      ((isTorusContDiff_interactionStar I hij (ν j t)).sub
        (isTorusContDiff_interactionStar I hij (νHat j t))).of_le (by simp)
    exact (le_abs_self _).trans (abs_integral_sub_integral_le_mul_wassersteinEDist_one hg_cd
      (norm_torusGrad_signedInteractionStar_le I hij (ν j t) (νHat j t)))
  have hmul : (α t / τ t) * ∑ j ∈ Finset.univ.erase i,
        (∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z ∂ν i t -
          ∫ z, signedInteractionStar (I.pot i j) (ν j t) (νHat j t) z
            ∂proximalRefMeasure I τ νHat t i) ≤
      (α t / τ t) * ∑ j ∈ Finset.univ.erase i,
        interactionCrossLipConst I i j *
          (TauCeti.wassersteinEDist 1 (ν j t) (νHat j t)).toReal *
          (TauCeti.wassersteinEDist 1 (ν i t) (proximalRefMeasure I τ νHat t i)).toReal :=
    mul_le_mul_of_nonneg_left hsum (div_nonneg hα_nn hτ_pos.le)
  linarith

end ProximalEntropyDissipation

end PaperLib.ProbabilityTheory
