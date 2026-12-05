module

public import PaperLib.MeasureTheory.OptimalTransport.LinearDerivative.Basic
public import PaperLib.Probability.Control.MeanFieldControl.ProductLions
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Joint State–Control Wasserstein Marginals, Graph Laws, and Lions Calculus

2-Wasserstein and variational calculus for joint state–control laws
$\pi \in \mathcal{P}_2(E_1 \oplus_2 E_2)$ on `TauCeti.WassersteinSpace 2 (WithLp 2 (E₁ × E₂))` and
feedback graph laws $\Gamma(m, u) = (\mathrm{id}_{E_1}, u)_\# m$: marginals, second-moment
orthogonal splitting, $W_2$ graph-law stability, Lions and flat marginal chain rules, Dirac
disintegration, coupled density–policy Gâteaux variation, and concrete witnesses.

## Main declarations
- `jointFirstProj`, `jointSecondProj`, `wassersteinFst`, `wassersteinSnd`,
  `lipschitzWith_wassersteinFst`, `lipschitzWith_wassersteinSnd`, `wassersteinFst_dirac`,
  `wassersteinSnd_dirac`, `wassersteinIntegral_wassersteinFst`,
  `wassersteinIntegral_wassersteinSnd`, `wassersteinMomentSq_prod_eq_add`.
- `wassersteinGraphLaw`, `memLp_of_linearGrowth`, `wassersteinFst_wassersteinGraphLaw`,
  `wassersteinSnd_wassersteinGraphLaw`, `wassersteinIntegral_wassersteinGraphLaw`,
  `wassersteinGraphLaw_dirac`, `dist_wassersteinGraphLaw_of_lipschitz_le`,
  `dist_wassersteinGraphLaw_policy_le`.
- `lionsGradState`, `lionsGradControl`, `HasLionsDerivOnSpace.comp_wassersteinFst`,
  `HasLionsDerivOnSpace.comp_wassersteinSnd`, `HasLionsDerivOnSpace.comp_wassersteinMarginals_add`,
  `hasWassersteinLinearDeriv_comp_wassersteinFst`, `hasWassersteinLinearDeriv_comp_wassersteinSnd`,
  `hasWassersteinLinearDeriv_comp_wassersteinMarginals_add`, `graphDisintegrationEval`,
  `integral_dirac_control_eq_graphDisintegrationEval`.
- `hasDerivAt_integral_policy_density`, `hasLionsDerivOnSpace_sin_mul_cos_joint`,
  `exists_policy_variation_nonzero`, `not_hasLionsDerivOnSpace_abs_control_marginal`.

## References
- R. Carmona and F. Delarue, *Probabilistic Theory of Mean Field Games with Applications I:
  Mean Field FBSDEs, Control, and Games*, Probability Theory and Stochastic Modelling 83,
  Springer, 2018 (doi:10.1007/978-3-319-58920-6).
- R. Buckdahn, J. Li, S. Peng, and C. Rainer, "Mean-field stochastic differential equations and
  associated PDEs," *The Annals of Probability* 45(2):824–878, 2017 (doi:10.1214/15-aop1076).
- R. Carmona and F. Delarue, "Forward-backward stochastic differential equations and controlled
  McKean–Vlasov dynamics," *The Annals of Probability* 43(5):2647–2700, 2015
  (doi:10.1214/14-aop946).
-/

public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory
local notation "J(" E₁ ", " E₂ ")" => WithLp 2 (E₁ × E₂)
local notation "PJ(" E₁ ", " E₂ ")" => TauCeti.WassersteinSpace 2 (WithLp 2 (E₁ × E₂))

/-! ### Coordinate projections, 2-Wasserstein marginals, and second-moment decomposition -/
section Projections
/-- First (state) coordinate projection `E₁ ⊕₂ E₂ → E₁` on `WithLp 2 (E₁ × E₂)`. -/
@[expose] def jointFirstProj {E₁ E₂ : Type*} (z : J(E₁, E₂)) : E₁ := (WithLp.ofLp z).1

theorem jointFirstProj_def {E₁ E₂ : Type*} (z : J(E₁, E₂)) :
    jointFirstProj z = (WithLp.ofLp z).1 := rfl

@[simp, grind =] theorem jointFirstProj_toLp {E₁ E₂ : Type*} (p : E₁ × E₂) :
    jointFirstProj (WithLp.toLp 2 p) = p.1 := rfl

/-- Second (control) coordinate projection `E₁ ⊕₂ E₂ → E₂` on `WithLp 2 (E₁ × E₂)`. -/
@[expose] def jointSecondProj {E₁ E₂ : Type*} (z : J(E₁, E₂)) : E₂ := (WithLp.ofLp z).2

theorem jointSecondProj_def {E₁ E₂ : Type*} (z : J(E₁, E₂)) :
    jointSecondProj z = (WithLp.ofLp z).2 := rfl

@[simp, grind =] theorem jointSecondProj_toLp {E₁ E₂ : Type*} (p : E₁ × E₂) :
    jointSecondProj (WithLp.toLp 2 p) = p.2 := rfl

private lemma measurable_jointFirstProj {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂] :
    Measurable (jointFirstProj (E₁ := E₁) (E₂ := E₂)) :=
  measurable_fst.comp (WithLp.measurable_ofLp 2 (E₁ × E₂))

private lemma measurable_jointSecondProj {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂] :
    Measurable (jointSecondProj (E₁ := E₁) (E₂ := E₂)) :=
  measurable_snd.comp (WithLp.measurable_ofLp 2 (E₁ × E₂))

private lemma continuous_jointFirstProj {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] : Continuous (jointFirstProj (E₁ := E₁) (E₂ := E₂)) :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)

private lemma continuous_jointSecondProj {E₁ E₂ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] : Continuous (jointSecondProj (E₁ := E₁) (E₂ := E₂)) :=
  continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)

private lemma lipschitzWith_jointFirstProj {E₁ E₂ : Type*} [PseudoEMetricSpace E₁]
    [PseudoEMetricSpace E₂] : LipschitzWith 1 (jointFirstProj (E₁ := E₁) (E₂ := E₂)) :=
  fun x y ↦ by simpa [jointFirstProj] using WithLp.edist_fst_le x y

private lemma lipschitzWith_jointSecondProj {E₁ E₂ : Type*} [PseudoEMetricSpace E₁]
    [PseudoEMetricSpace E₂] : LipschitzWith 1 (jointSecondProj (E₁ := E₁) (E₂ := E₂)) :=
  fun x y ↦ by simpa [jointSecondProj] using WithLp.edist_snd_le x y
end Projections

section Marginals

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [MeasurableSpace E₁]
  [NormedAddCommGroup E₂] [MeasurableSpace E₂]

/-- First (state) marginal pushforward `(jointFirstProj)_# π` in `TauCeti.WassersteinSpace 2 E₁`. -/
@[expose] def wassersteinFst [BorelSpace E₁] (π : PJ(E₁, E₂)) : TauCeti.WassersteinSpace 2 E₁ :=
  TauCeti.WassersteinSpace.map (p := 2) (K := 1) jointFirstProj (fun _ ↦ measurable_edist_right)
    (show Measurable jointFirstProj from measurable_fst.comp (WithLp.measurable_ofLp 2 (E₁ × E₂)))
    (fun x y ↦ by simpa [jointFirstProj] using WithLp.edist_fst_le x y) π

theorem wassersteinFst_def [BorelSpace E₁] (π : PJ(E₁, E₂)) :
    ((wassersteinFst π : ProbabilityMeasure E₁) : Measure E₁) =
      ((π : ProbabilityMeasure J(E₁, E₂)) : Measure J(E₁, E₂)).map jointFirstProj :=
  (congrArg ProbabilityMeasure.toMeasure
    (TauCeti.WassersteinSpace.coe_map _ _ _ _ π)).trans (by simp [ProbabilityMeasure.toMeasure_map])

@[simp, grind =] theorem wassersteinFst_toMeasure [BorelSpace E₁] (π : PJ(E₁, E₂)) :
    ((wassersteinFst π : ProbabilityMeasure E₁) : Measure E₁) =
      ((π : ProbabilityMeasure J(E₁, E₂)) : Measure J(E₁, E₂)).map jointFirstProj :=
  wassersteinFst_def π

/-- Second (control) marginal pushforward `(jointSecondProj)_# π` in
`TauCeti.WassersteinSpace 2 E₂`. -/
@[expose] def wassersteinSnd [BorelSpace E₂] (π : PJ(E₁, E₂)) : TauCeti.WassersteinSpace 2 E₂ :=
  TauCeti.WassersteinSpace.map (p := 2) (K := 1) jointSecondProj (fun _ ↦ measurable_edist_right)
    (show Measurable jointSecondProj from measurable_snd.comp (WithLp.measurable_ofLp 2 (E₁ × E₂)))
    (fun x y ↦ by simpa [jointSecondProj] using WithLp.edist_snd_le x y) π

theorem wassersteinSnd_def [BorelSpace E₂] (π : PJ(E₁, E₂)) :
    ((wassersteinSnd π : ProbabilityMeasure E₂) : Measure E₂) =
      ((π : ProbabilityMeasure J(E₁, E₂)) : Measure J(E₁, E₂)).map jointSecondProj :=
  (congrArg ProbabilityMeasure.toMeasure
    (TauCeti.WassersteinSpace.coe_map _ _ _ _ π)).trans (by simp [ProbabilityMeasure.toMeasure_map])

@[simp, grind =] theorem wassersteinSnd_toMeasure [BorelSpace E₂] (π : PJ(E₁, E₂)) :
    ((wassersteinSnd π : ProbabilityMeasure E₂) : Measure E₂) =
      ((π : ProbabilityMeasure J(E₁, E₂)) : Measure J(E₁, E₂)).map jointSecondProj :=
  wassersteinSnd_def π

/-- Pushforward to the state marginal `wassersteinFst` is `1`-Lipschitz in 2-Wasserstein
distance. -/
theorem lipschitzWith_wassersteinFst [BorelSpace E₁] [SecondCountableTopology E₁]
    [CompleteSpace E₁] [BorelSpace E₂] [SecondCountableTopology E₂] [CompleteSpace E₂] :
    LipschitzWith 1 (wassersteinFst (E₁ := E₁) (E₂ := E₂)) := fun π₁ π₂ ↦ by
  simpa only [TauCeti.WassersteinSpace.edist_def, wassersteinFst_toMeasure] using
    TauCeti.wassersteinEDist_map_le_mul (p := 2) (K := 1) measurable_edist
      measurable_jointFirstProj lipschitzWith_jointFirstProj
      ((π₁ : ProbabilityMeasure J(E₁, E₂)) : Measure J(E₁, E₂))
      ((π₂ : ProbabilityMeasure J(E₁, E₂)) : Measure J(E₁, E₂))

/-- Pushforward to the control marginal `wassersteinSnd` is `1`-Lipschitz in 2-Wasserstein
distance. -/
theorem lipschitzWith_wassersteinSnd [BorelSpace E₁] [SecondCountableTopology E₁]
    [CompleteSpace E₁] [BorelSpace E₂] [SecondCountableTopology E₂] [CompleteSpace E₂] :
    LipschitzWith 1 (wassersteinSnd (E₁ := E₁) (E₂ := E₂)) := fun π₁ π₂ ↦ by
  simpa only [TauCeti.WassersteinSpace.edist_def, wassersteinSnd_toMeasure] using
    TauCeti.wassersteinEDist_map_le_mul (p := 2) (K := 1) measurable_edist
      measurable_jointSecondProj lipschitzWith_jointSecondProj
      ((π₁ : ProbabilityMeasure J(E₁, E₂)) : Measure J(E₁, E₂))
      ((π₂ : ProbabilityMeasure J(E₁, E₂)) : Measure J(E₁, E₂))

/-- The state marginal of `wassersteinDirac z` is `wassersteinDirac (jointFirstProj z)`. -/
@[simp, grind =] theorem wassersteinFst_dirac [BorelSpace E₁] [BorelSpace E₂]
    [SecondCountableTopologyEither E₁ E₂] (z : J(E₁, E₂)) :
    wassersteinFst (wassersteinDirac z) = wassersteinDirac (jointFirstProj z) :=
  TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
    rw [wassersteinFst_toMeasure, wassersteinDirac_toMeasure, wassersteinDirac_toMeasure,
      Measure.map_dirac' measurable_jointFirstProj]

/-- The control marginal of `wassersteinDirac z` is `wassersteinDirac (jointSecondProj z)`. -/
@[simp, grind =] theorem wassersteinSnd_dirac [BorelSpace E₁] [BorelSpace E₂]
    [SecondCountableTopologyEither E₁ E₂] (z : J(E₁, E₂)) :
    wassersteinSnd (wassersteinDirac z) = wassersteinDirac (jointSecondProj z) :=
  TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
    rw [wassersteinSnd_toMeasure, wassersteinDirac_toMeasure, wassersteinDirac_toMeasure,
      Measure.map_dirac' measurable_jointSecondProj]

/-- Change-of-variables formula for integrating `φ : E₁ → ℝ` against `wassersteinFst π`. -/
theorem wassersteinIntegral_wassersteinFst [BorelSpace E₁] (π : PJ(E₁, E₂)) {φ : E₁ → ℝ}
    (hφ : AEStronglyMeasurable φ ((wassersteinFst π : ProbabilityMeasure E₁) : Measure E₁)) :
    wassersteinIntegral (wassersteinFst π) φ =
      wassersteinIntegral π (fun z ↦ φ (jointFirstProj z)) := by
  rw [wassersteinIntegral_apply, wassersteinIntegral_apply, wassersteinFst_toMeasure]
  exact integral_map measurable_jointFirstProj.aemeasurable (wassersteinFst_toMeasure π ▸ hφ)

/-- Change-of-variables formula for integrating `ψ : E₂ → ℝ` against `wassersteinSnd π`. -/
theorem wassersteinIntegral_wassersteinSnd [BorelSpace E₂] (π : PJ(E₁, E₂)) {ψ : E₂ → ℝ}
    (hψ : AEStronglyMeasurable ψ ((wassersteinSnd π : ProbabilityMeasure E₂) : Measure E₂)) :
    wassersteinIntegral (wassersteinSnd π) ψ =
      wassersteinIntegral π (fun z ↦ ψ (jointSecondProj z)) := by
  rw [wassersteinIntegral_apply, wassersteinIntegral_apply, wassersteinSnd_toMeasure]
  exact integral_map measurable_jointSecondProj.aemeasurable (wassersteinSnd_toMeasure π ▸ hψ)

/-- Orthogonal decomposition of second moments on `WithLp 2 (E₁ × E₂)`: `M₂(π)` equals the sum of
the second moments of its state and control marginals. -/
theorem wassersteinMomentSq_prod_eq_add [BorelSpace E₁] [BorelSpace E₂] (π : PJ(E₁, E₂)) :
    wassersteinMomentSq π =
      wassersteinMomentSq (wassersteinFst π) + wassersteinMomentSq (wassersteinSnd π) := by
  have hsq₁ : Continuous (fun x : E₁ ↦ ‖x‖ ^ 2) := (continuous_pow 2).comp continuous_norm
  have hsq₂ : Continuous (fun u : E₂ ↦ ‖u‖ ^ 2) := (continuous_pow 2).comp continuous_norm
  have hint₁ : Integrable (fun z : J(E₁, E₂) ↦ ‖jointFirstProj z‖ ^ 2)
      ((π : ProbabilityMeasure J(E₁, E₂)) : Measure J(E₁, E₂)) := by
    have hm₁ := (memLp_norm_of_wassersteinSpace (wassersteinFst π)).integrable_sq
    rw [wassersteinFst_toMeasure] at hm₁
    exact (integrable_map_measure hsq₁.aestronglyMeasurable
      measurable_jointFirstProj.aemeasurable).1 hm₁
  have hint₂ : Integrable (fun z : J(E₁, E₂) ↦ ‖jointSecondProj z‖ ^ 2)
      ((π : ProbabilityMeasure J(E₁, E₂)) : Measure J(E₁, E₂)) := by
    have hm₂ := (memLp_norm_of_wassersteinSpace (wassersteinSnd π)).integrable_sq
    rw [wassersteinSnd_toMeasure] at hm₂
    exact (integrable_map_measure hsq₂.aestronglyMeasurable
      measurable_jointSecondProj.aemeasurable).1 hm₂
  rw [wassersteinMomentSq_apply, wassersteinMomentSq_apply, wassersteinMomentSq_apply,
    wassersteinIntegral_wassersteinFst π hsq₁.aestronglyMeasurable,
    wassersteinIntegral_wassersteinSnd π hsq₂.aestronglyMeasurable,
    wassersteinIntegral_apply, wassersteinIntegral_apply, wassersteinIntegral_apply,
    ← integral_add hint₁ hint₂]
  exact integral_congr_ae (.of_forall fun z ↦ WithLp.prod_norm_sq_eq_of_L2 z)

end Marginals

/-! ### Feedback graph laws and quantitative 2-Wasserstein stability -/

/-- Every `m`-a.e. strongly measurable policy `u : E₁ → E₂` with linear growth
`‖u x‖ ≤ C * (1 + ‖x‖)` belongs to `L²(m; E₂)` for any `m : TauCeti.WassersteinSpace 2 E₁`. -/
theorem memLp_of_linearGrowth {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [MeasurableSpace E₁]
    [BorelSpace E₁] [NormedAddCommGroup E₂] (m : TauCeti.WassersteinSpace 2 E₁) {u : E₁ → E₂}
    (hu_meas : AEStronglyMeasurable u ((m : ProbabilityMeasure E₁) : Measure E₁)) {C : ℝ}
    (hu_growth : ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖)) :
    MemLp u 2 ((m : ProbabilityMeasure E₁) : Measure E₁) :=
  (((memLp_const (1 : ℝ)).add (memLp_norm_of_wassersteinSpace m)).const_mul (max C 0)).mono'
    hu_meas (.of_forall fun x ↦ (hu_growth x).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))

section GraphLaw

private lemma aemeasurable_graphMap {E₁ E₂ : Type*} [MeasurableSpace E₁] [NormedAddCommGroup E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] {μ : Measure E₁} {u : E₁ → E₂}
    (hu : AEStronglyMeasurable u μ) :
    AEMeasurable (fun x : E₁ ↦ WithLp.toLp 2 (x, u x)) μ :=
  (WithLp.measurable_toLp 2 (E₁ × E₂)).comp_aemeasurable (aemeasurable_id.prodMk hu.aemeasurable)

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  [SecondCountableTopologyEither E₁ E₂]

/-- Feedback graph law `Γ(m, u) = (id, u)_# m` in `TauCeti.WassersteinSpace 2 (WithLp 2 (E₁ × E₂))`
for `m : TauCeti.WassersteinSpace 2 E₁` and `u ∈ L²(m; E₂)`. -/
@[expose] def wassersteinGraphLaw (m : TauCeti.WassersteinSpace 2 E₁) (u : E₁ → E₂)
    (hu : MemLp u 2 ((m : ProbabilityMeasure E₁) : Measure E₁)) : PJ(E₁, E₂) :=
  TauCeti.WassersteinSpace.mk
    (⟨((m : ProbabilityMeasure E₁) : Measure E₁).map (fun x ↦ WithLp.toLp 2 (x, u x)),
      (Measure.isProbabilityMeasure_map_iff
        ((WithLp.measurable_toLp 2 (E₁ × E₂)).comp_aemeasurable
          (aemeasurable_id.prodMk hu.aestronglyMeasurable.aemeasurable))).2
        inferInstance⟩ : ProbabilityMeasure J(E₁, E₂))
    (by
      set μ : Measure E₁ := ((m : ProbabilityMeasure E₁) : Measure E₁)
      have hgm : AEMeasurable (fun x : E₁ ↦ WithLp.toLp 2 (x, u x)) μ :=
        (WithLp.measurable_toLp 2 (E₁ × E₂)).comp_aemeasurable
          (aemeasurable_id.prodMk hu.aestronglyMeasurable.aemeasurable)
      rw [ProbabilityMeasure.coe_mk, TauCeti.hasFiniteMoment_map_iff_memLp_edist hgm 0]
      have hnorm_meas : AEStronglyMeasurable (fun x : E₁ ↦ ‖WithLp.toLp 2 (x, u x)‖) μ := by
        have hsq : AEStronglyMeasurable (fun x : E₁ ↦ Real.sqrt (‖x‖ ^ 2 + ‖u x‖ ^ 2)) μ :=
          Real.continuous_sqrt.comp_aestronglyMeasurable
            ((((continuous_pow 2).comp_aestronglyMeasurable
              (memLp_norm_of_wassersteinSpace m).aestronglyMeasurable)).add
              ((continuous_pow 2).comp_aestronglyMeasurable hu.norm.aestronglyMeasurable))
        exact hsq.congr (.of_forall fun x ↦
          (WithLp.prod_norm_eq_of_L2 (WithLp.toLp 2 (x, u x))).symm)
      have hnorm_lp : MemLp (fun x : E₁ ↦ ‖WithLp.toLp 2 (x, u x)‖) 2 μ :=
        ((memLp_norm_of_wassersteinSpace m).add hu.norm).mono' hnorm_meas (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact WithLp.prod_norm_le_norm_fst_add_norm_snd (WithLp.toLp 2 (x, u x)))
      exact (memLp_congr_eNorm hnorm_meas
        (measurable_edist_left.comp_aemeasurable hgm).aestronglyMeasurable
        (.of_forall fun x ↦ by dsimp only [Function.comp_apply]; rw [eNorm_norm, eNorm_eq_self,
          edist_zero_right])).1 hnorm_lp)

theorem wassersteinGraphLaw_def (m : TauCeti.WassersteinSpace 2 E₁) (u : E₁ → E₂)
    (hu : MemLp u 2 ((m : ProbabilityMeasure E₁) : Measure E₁)) :
    ((wassersteinGraphLaw m u hu : ProbabilityMeasure J(E₁, E₂)) : Measure J(E₁, E₂)) =
      ((m : ProbabilityMeasure E₁) : Measure E₁).map (fun x ↦ WithLp.toLp 2 (x, u x)) :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

@[simp, grind =] theorem wassersteinGraphLaw_toMeasure (m : TauCeti.WassersteinSpace 2 E₁)
    (u : E₁ → E₂) (hu : MemLp u 2 ((m : ProbabilityMeasure E₁) : Measure E₁)) :
    ((wassersteinGraphLaw m u hu : ProbabilityMeasure J(E₁, E₂)) : Measure J(E₁, E₂)) =
      ((m : ProbabilityMeasure E₁) : Measure E₁).map (fun x ↦ WithLp.toLp 2 (x, u x)) :=
  wassersteinGraphLaw_def m u hu

/-- The state marginal of `wassersteinGraphLaw m u hu` recovers `m`. -/
@[simp, grind =] theorem wassersteinFst_wassersteinGraphLaw (m : TauCeti.WassersteinSpace 2 E₁)
    (u : E₁ → E₂) (hu : MemLp u 2 ((m : ProbabilityMeasure E₁) : Measure E₁)) :
    wassersteinFst (wassersteinGraphLaw m u hu) = m :=
  TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
    rw [wassersteinFst_toMeasure, wassersteinGraphLaw_toMeasure,
      AEMeasurable.map_map_of_aemeasurable measurable_jointFirstProj.aemeasurable
        (aemeasurable_graphMap hu.aestronglyMeasurable)]; exact Measure.map_id

/-- The control marginal of `wassersteinGraphLaw m u hu` is the pushforward law of `u` under `m`. -/
@[simp, grind =] theorem wassersteinSnd_wassersteinGraphLaw (m : TauCeti.WassersteinSpace 2 E₁)
    (u : E₁ → E₂) (hu : MemLp u 2 ((m : ProbabilityMeasure E₁) : Measure E₁)) :
    wassersteinSnd (wassersteinGraphLaw m u hu) =
      wassersteinLaw ((m : ProbabilityMeasure E₁) : Measure E₁) u hu :=
  TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
    rw [wassersteinSnd_toMeasure, wassersteinGraphLaw_toMeasure, wassersteinLaw_toMeasure,
      AEMeasurable.map_map_of_aemeasurable measurable_jointSecondProj.aemeasurable
        (aemeasurable_graphMap hu.aestronglyMeasurable)]; rfl

/-- Change-of-variables formula for integrating `φ` against `wassersteinGraphLaw m u hu`. -/
theorem wassersteinIntegral_wassersteinGraphLaw (m : TauCeti.WassersteinSpace 2 E₁) (u : E₁ → E₂)
    (hu : MemLp u 2 ((m : ProbabilityMeasure E₁) : Measure E₁)) {φ : J(E₁, E₂) → ℝ}
    (hφ : AEStronglyMeasurable φ
      ((wassersteinGraphLaw m u hu : ProbabilityMeasure J(E₁, E₂)) : Measure J(E₁, E₂))) :
    wassersteinIntegral (wassersteinGraphLaw m u hu) φ =
      wassersteinIntegral m (fun x ↦ φ (WithLp.toLp 2 (x, u x))) := by
  rw [wassersteinIntegral_apply, wassersteinIntegral_apply, wassersteinGraphLaw_toMeasure]
  exact integral_map (aemeasurable_graphMap hu.aestronglyMeasurable)
    (wassersteinGraphLaw_toMeasure m u hu ▸ hφ)

/-- The feedback graph law over `wassersteinDirac x` is `wassersteinDirac (x, u x)`. -/
@[simp, grind =] theorem wassersteinGraphLaw_dirac (x : E₁) (u : E₁ → E₂)
    (hu : MemLp u 2 ((wassersteinDirac x : ProbabilityMeasure E₁) : Measure E₁)) :
    wassersteinGraphLaw (wassersteinDirac x) u hu =
      wassersteinDirac (WithLp.toLp 2 (x, u x)) :=
  TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
    rw [wassersteinGraphLaw_toMeasure, wassersteinDirac_toMeasure, wassersteinDirac_toMeasure,
      Measure.map_congr (ae_eq_dirac (fun y : E₁ ↦ WithLp.toLp 2 (y, u y)))]
    exact Measure.map_dirac' (f := Function.const E₁ (WithLp.toLp 2 (x, u x))) measurable_const x
end GraphLaw

section GraphLawStability

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [SecondCountableTopology E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  [SecondCountableTopology E₂] [CompleteSpace E₂]

/-- Quantitative 2-Wasserstein stability of `wassersteinGraphLaw` with respect to `m` for an
`L`-Lipschitz policy `u`: `dist (Γ(m₁, u)) (Γ(m₂, u)) ≤ √(1 + L²) * dist m₁ m₂`. -/
theorem dist_wassersteinGraphLaw_of_lipschitz_le
    (m₁ m₂ : TauCeti.WassersteinSpace 2 E₁) {L : ℝ≥0} {u : E₁ → E₂} (hu : LipschitzWith L u)
    (hu₁ : MemLp u 2 ((m₁ : ProbabilityMeasure E₁) : Measure E₁))
    (hu₂ : MemLp u 2 ((m₂ : ProbabilityMeasure E₁) : Measure E₁)) :
    dist (wassersteinGraphLaw m₁ u hu₁) (wassersteinGraphLaw m₂ u hu₂) ≤
      Real.sqrt (1 + (L : ℝ) ^ 2) * dist m₁ m₂ := by
  let g : E₁ → J(E₁, E₂) := fun x ↦ WithLp.toLp 2 (x, u x)
  let K : ℝ≥0 := ⟨Real.sqrt (1 + (L : ℝ) ^ 2), Real.sqrt_nonneg _⟩
  have hg_meas : Measurable g :=
    (WithLp.measurable_toLp 2 (E₁ × E₂)).comp (measurable_id.prodMk hu.continuous.measurable)
  have hg_lip : LipschitzWith K g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hsq : dist (g x) (g y) ^ 2 ≤ (1 + (L : ℝ) ^ 2) * dist x y ^ 2 := by
      have hu_sq : dist (u x) (u y) ^ 2 ≤ (L : ℝ) ^ 2 * dist x y ^ 2 :=
        (pow_le_pow_left₀ dist_nonneg (hu.dist_le_mul x y) 2).trans_eq (mul_pow _ _ 2)
      rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
      simpa [g, dist_eq_norm, add_mul, one_mul] using add_le_add_left hu_sq (dist x y ^ 2)
    calc dist (g x) (g y) = Real.sqrt (dist (g x) (g y) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt ((1 + (L : ℝ) ^ 2) * dist x y ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (K : ℝ) * dist x y := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]; rfl
  have heq : ∀ (m : TauCeti.WassersteinSpace 2 E₁)
      (hm : MemLp u 2 ((m : ProbabilityMeasure E₁) : Measure E₁)),
      wassersteinGraphLaw m u hm =
        TauCeti.WassersteinSpace.map (p := 2) g (fun _ ↦ measurable_edist_right) hg_meas hg_lip
          m := fun m hm ↦
    TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
      rw [wassersteinGraphLaw_toMeasure, TauCeti.WassersteinSpace.coe_map,
        ProbabilityMeasure.toMeasure_map]
  rw [heq m₁ hu₁, heq m₂ hu₂]
  exact (TauCeti.WassersteinSpace.lipschitzWith_map (p := 2) hg_meas hg_lip).dist_le_mul m₁ m₂

/-- Quantitative 2-Wasserstein stability of `wassersteinGraphLaw` with respect to the policy at
fixed state distribution `m`: `dist (Γ(m, u₁)) (Γ(m, u₂)) ≤ ‖u₁ - u₂‖_{L²(m)}`. -/
theorem dist_wassersteinGraphLaw_policy_le (m : TauCeti.WassersteinSpace 2 E₁) {u₁ u₂ : E₁ → E₂}
    (hu₁ : MemLp u₁ 2 ((m : ProbabilityMeasure E₁) : Measure E₁))
    (hu₂ : MemLp u₂ 2 ((m : ProbabilityMeasure E₁) : Measure E₁)) :
    dist (wassersteinGraphLaw m u₁ hu₁) (wassersteinGraphLaw m u₂ hu₂) ≤
      ‖hu₁.toLp u₁ - hu₂.toLp u₂‖ := by
  set μ : Measure E₁ := ((m : ProbabilityMeasure E₁) : Measure E₁)
  let g₁ : E₁ → J(E₁, E₂) := fun x ↦ WithLp.toLp 2 (x, u₁ x)
  let g₂ : E₁ → J(E₁, E₂) := fun x ↦ WithLp.toLp 2 (x, u₂ x)
  have hg₁ : AEStronglyMeasurable g₁ μ := (WithLp.prod_continuous_toLp 2 E₁ E₂)
    |>.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hu₁.aestronglyMeasurable)
  have hg₂ : AEStronglyMeasurable g₂ μ := (WithLp.prod_continuous_toLp 2 E₁ E₂)
    |>.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hu₂.aestronglyMeasurable)
  have hed : edist (wassersteinGraphLaw m u₁ hu₁) (wassersteinGraphLaw m u₂ hu₂) ≤
      edist (hu₁.toLp u₁) (hu₂.toLp u₂) := by
    rw [TauCeti.WassersteinSpace.edist_def, wassersteinGraphLaw_toMeasure,
      wassersteinGraphLaw_toMeasure]
    refine (TauCeti.wassersteinEDist_map_le_eLpNorm (p := 2) μ.isCoupling_diagonalCoupling hg₁
      hg₂).trans_eq ?_
    have hmeas : AEStronglyMeasurable (fun q : E₁ × E₁ ↦ edist (g₁ q.1) (g₂ q.2))
        μ.diagonalCoupling := continuous_edist.comp_aestronglyMeasurable₂
      (hg₁.comp_quasiMeasurePreserving
        μ.isCoupling_diagonalCoupling.measurePreserving_fst.quasiMeasurePreserving)
      (hg₂.comp_quasiMeasurePreserving
        μ.isCoupling_diagonalCoupling.measurePreserving_snd.quasiMeasurePreserving)
    rw [← eLpNorm_comp_measurePreserving hmeas μ.measurePreserving_diagonal]
    change eLpNorm (fun x : E₁ ↦ edist (g₁ x) (g₂ x)) 2 μ = edist (hu₁.toLp u₁) (hu₂.toLp u₂)
    rw [eDist_eq_eNorm_sub, Lp.eNorm_def]
    refine eLpNorm_congr_eNorm_ae (continuous_edist.comp_aestronglyMeasurable₂ hg₁ hg₂)
      (Lp.aestronglyMeasurable (hu₁.toLp u₁ - hu₂.toLp u₂)) ?_
    filter_upwards [Lp.coeFn_sub (hu₁.toLp u₁) (hu₂.toLp u₂),
      hu₁.coeFn_toLp, hu₂.coeFn_toLp] with x hx h1 h2
    rw [eNorm_eq_self, eDist_eq_eNorm_sub, hx, Pi.sub_apply, h1, h2]
    have hsub : g₁ x - g₂ x = WithLp.toLp 2 ((0 : E₁), u₁ x - u₂ x) :=
      (WithLp.ext_iff 2).2 (Prod.ext (sub_self x) rfl)
    rw [hsub, ← ofReal_norm, ← ofReal_norm, WithLp.norm_toLp_snd]
  rw [edist_dist, edist_dist, dist_eq_norm] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 hed

end GraphLawStability

/-! ### Product-space Lions gradient splitting, marginal chain rules, and disintegration -/

section LionsGradSplitting

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [MeasurableSpace E₁]
  [NormedAddCommGroup E₂] [MeasurableSpace E₂]

/-- State component `D_π^X f(π)(x, u) ∈ E₁` of a joint-law Lions gradient `df`. -/
@[expose] def lionsGradState (df : PJ(E₁, E₂) → J(E₁, E₂) → J(E₁, E₂))
    (π : PJ(E₁, E₂)) (x : E₁) (u : E₂) : E₁ := jointFirstProj (df π (WithLp.toLp 2 (x, u)))

theorem lionsGradState_def (df : PJ(E₁, E₂) → J(E₁, E₂) → J(E₁, E₂))
    (π : PJ(E₁, E₂)) (x : E₁) (u : E₂) :
    lionsGradState df π x u = jointFirstProj (df π (WithLp.toLp 2 (x, u))) := rfl

@[simp, grind =] theorem lionsGradState_apply (df : PJ(E₁, E₂) → J(E₁, E₂) → J(E₁, E₂))
    (π : PJ(E₁, E₂)) (x : E₁) (u : E₂) :
    lionsGradState df π x u = jointFirstProj (df π (WithLp.toLp 2 (x, u))) := rfl

/-- Control component `D_π^U f(π)(x, u) ∈ E₂` of a joint-law Lions gradient `df`. -/
@[expose] def lionsGradControl (df : PJ(E₁, E₂) → J(E₁, E₂) → J(E₁, E₂))
    (π : PJ(E₁, E₂)) (x : E₁) (u : E₂) : E₂ := jointSecondProj (df π (WithLp.toLp 2 (x, u)))

theorem lionsGradControl_def (df : PJ(E₁, E₂) → J(E₁, E₂) → J(E₁, E₂))
    (π : PJ(E₁, E₂)) (x : E₁) (u : E₂) :
    lionsGradControl df π x u = jointSecondProj (df π (WithLp.toLp 2 (x, u))) := rfl

@[simp, grind =] theorem lionsGradControl_apply (df : PJ(E₁, E₂) → J(E₁, E₂) → J(E₁, E₂))
    (π : PJ(E₁, E₂)) (x : E₁) (u : E₂) :
    lionsGradControl df π x u = jointSecondProj (df π (WithLp.toLp 2 (x, u))) := rfl

/-- Reconstruction of a joint-law Lions gradient from `(lionsGradState, lionsGradControl)`. -/
theorem toLp_lionsGradState_lionsGradControl (df : PJ(E₁, E₂) → J(E₁, E₂) → J(E₁, E₂))
    (π : PJ(E₁, E₂)) (x : E₁) (u : E₂) :
    WithLp.toLp 2 (lionsGradState df π x u, lionsGradControl df π x u) =
      df π (WithLp.toLp 2 (x, u)) := rfl
end LionsGradSplitting

section LionsChainRule
private lemma hasLionsDerivOnSpace_comp_clm {Ω Z G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    {P : Measure Ω} [IsProbabilityMeasure P] (L : Z →L[ℝ] G) (hL_meas : Measurable L) (ι : G → Z)
    (hι_mem : ∀ {g : Ω → G}, MemLp g 2 P → MemLp (fun ω ↦ ι (g ω)) 2 P)
    (hι_inner : ∀ y z, ⟪ι y, z⟫ = ⟪y, L z⟫)
    (proj : TauCeti.WassersteinSpace 2 Z → TauCeti.WassersteinSpace 2 G)
    (hproj : ∀ π : TauCeti.WassersteinSpace 2 Z,
      ((proj π : ProbabilityMeasure G) : Measure G) =
        ((π : ProbabilityMeasure Z) : Measure Z).map L)
    {F : TauCeti.WassersteinSpace 2 G → ℝ} {dF : TauCeti.WassersteinSpace 2 G → G → G}
    (hF : HasLionsDerivOnSpace P F dF) :
    HasLionsDerivOnSpace P (fun π ↦ F (proj π)) (fun π z ↦ ι (dF (proj π) (L z))) := by
  let T : Lp Z 2 P →L[ℝ] Lp G 2 P := L.compLpL 2 P
  have hlaw : ∀ θ' : Lp Z 2 P, wassersteinLawOfLp P (T θ') = proj (wassersteinLawOfLp P θ') :=
    fun θ' ↦ TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
      rw [wassersteinLawOfLp_toMeasure, hproj, wassersteinLawOfLp_toMeasure,
        AEMeasurable.map_map_of_aemeasurable hL_meas.aemeasurable
          (Lp.aestronglyMeasurable θ').aemeasurable]; exact Measure.map_congr (L.coeFn_compLpL θ')
  intro θ; obtain ⟨hm, hfd⟩ := hF (T θ)
  have hae : (fun ω ↦ dF (wassersteinLawOfLp P (T θ)) (T θ ω)) =ᵐ[P]
      (fun ω ↦ dF (proj (wassersteinLawOfLp P θ)) (L (θ ω))) := by
    rw [hlaw θ]; exact (L.coeFn_compLpL θ).mono fun ω hω ↦ congrArg (dF _) hω
  have hmem := hι_mem ((memLp_congr_ae hae).1 hm)
  refine ⟨hmem, ?_⟩
  have hcomp : HasFDerivAt (wassersteinLift P (fun π ↦ F (proj π)))
      ((innerSL ℝ (hm.toLp _)).comp T) θ := by
    have hlift : (fun θ' : Lp Z 2 P ↦ wassersteinLift P F (T θ')) =
        wassersteinLift P (fun π ↦ F (proj π)) := by ext θ'; simp [wassersteinLift_apply, hlaw θ']
    exact hlift ▸ hfd.comp θ T.hasFDerivAt
  refine hcomp.congr_fderiv ?_; ext η
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
    L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp, hae, L.coeFn_compLpL η, hmem.coeFn_toLp] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4, hι_inner]

variable {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  [SecondCountableTopologyEither E₁ E₂]

/-- Chain rule for the Lions `L`-derivative along the state marginal `wassersteinFst`. -/
theorem HasLionsDerivOnSpace.comp_wassersteinFst {P : Measure Ω} [IsProbabilityMeasure P]
    {F : TauCeti.WassersteinSpace 2 E₁ → ℝ} {dF : TauCeti.WassersteinSpace 2 E₁ → E₁ → E₁}
    (hF : HasLionsDerivOnSpace P F dF) :
    HasLionsDerivOnSpace P (fun π : PJ(E₁, E₂) ↦ F (wassersteinFst π))
      (fun π z ↦ WithLp.toLp 2 (dF (wassersteinFst π) (jointFirstProj z), 0)) :=
  hasLionsDerivOnSpace_comp_clm (WithLp.fstL 2 ℝ E₁ E₂) measurable_jointFirstProj
    (fun y ↦ WithLp.toLp 2 (y, 0)) (fun hg ↦ MemLp.of_fst_of_snd_prodLp ⟨hg, memLp_const 0⟩)
    (fun y z ↦ by simp [WithLp.prod_inner_apply]) wassersteinFst wassersteinFst_toMeasure hF

/-- Chain rule for the Lions `L`-derivative along the control marginal `wassersteinSnd`. -/
theorem HasLionsDerivOnSpace.comp_wassersteinSnd {P : Measure Ω} [IsProbabilityMeasure P]
    {G : TauCeti.WassersteinSpace 2 E₂ → ℝ} {dG : TauCeti.WassersteinSpace 2 E₂ → E₂ → E₂}
    (hG : HasLionsDerivOnSpace P G dG) :
    HasLionsDerivOnSpace P (fun π : PJ(E₁, E₂) ↦ G (wassersteinSnd π))
      (fun π z ↦ WithLp.toLp 2 (0, dG (wassersteinSnd π) (jointSecondProj z))) :=
  hasLionsDerivOnSpace_comp_clm (WithLp.sndL 2 ℝ E₁ E₂) measurable_jointSecondProj
    (fun y ↦ WithLp.toLp 2 (0, y)) (fun hg ↦ MemLp.of_fst_of_snd_prodLp ⟨memLp_const 0, hg⟩)
    (fun y z ↦ by simp [WithLp.prod_inner_apply]) wassersteinSnd wassersteinSnd_toMeasure hG

/-- Lions `L`-derivative of `π ↦ F (wassersteinFst π) + G (wassersteinSnd π)`. -/
theorem HasLionsDerivOnSpace.comp_wassersteinMarginals_add {P : Measure Ω} [IsProbabilityMeasure P]
    {F : TauCeti.WassersteinSpace 2 E₁ → ℝ} {dF : TauCeti.WassersteinSpace 2 E₁ → E₁ → E₁}
    {G : TauCeti.WassersteinSpace 2 E₂ → ℝ} {dG : TauCeti.WassersteinSpace 2 E₂ → E₂ → E₂}
    (hF : HasLionsDerivOnSpace P F dF) (hG : HasLionsDerivOnSpace P G dG) :
    HasLionsDerivOnSpace P (fun π : PJ(E₁, E₂) ↦ F (wassersteinFst π) + G (wassersteinSnd π))
      (fun π z ↦ WithLp.toLp 2 (dF (wassersteinFst π) (jointFirstProj z),
        dG (wassersteinSnd π) (jointSecondProj z))) := by
  have hsum := (hF.comp_wassersteinFst (E₂ := E₂)).add (hG.comp_wassersteinSnd (E₁ := E₁))
  have heq : (fun (π : PJ(E₁, E₂)) (z : J(E₁, E₂)) ↦
      WithLp.toLp 2 (dF (wassersteinFst π) (jointFirstProj z), (0 : E₂)) +
        WithLp.toLp 2 ((0 : E₁), dG (wassersteinSnd π) (jointSecondProj z))) =
      fun π z ↦ WithLp.toLp 2 (dF (wassersteinFst π) (jointFirstProj z),
        dG (wassersteinSnd π) (jointSecondProj z)) := by
    ext π z : 2; exact (WithLp.ext_iff 2).2 (Prod.ext (add_zero _) (zero_add _))
  rwa [heq] at hsum
end LionsChainRule

section LinearDerivChainRule
private lemma hasWassersteinLinearDeriv_comp_proj {Z G : Type*}
    [NormedAddCommGroup Z] [MeasurableSpace Z] [BorelSpace Z]
    [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] (p : Z → G) (hp : Measurable p)
    (proj : TauCeti.WassersteinSpace 2 Z → TauCeti.WassersteinSpace 2 G)
    (hproj : ∀ π : TauCeti.WassersteinSpace 2 Z,
      ((proj π : ProbabilityMeasure G) : Measure G) =
        ((π : ProbabilityMeasure Z) : Measure Z).map p)
    {F : TauCeti.WassersteinSpace 2 G → ℝ} {δF : TauCeti.WassersteinSpace 2 G → G → ℝ}
    (hF : MeasureTheory.HasWassersteinLinearDeriv F δF) :
    MeasureTheory.HasWassersteinLinearDeriv (fun π ↦ F (proj π))
      (fun π z ↦ δF (proj π) (p z)) := by
  have hconv : ∀ (s : ℝ) (π₀ π₁ : TauCeti.WassersteinSpace 2 Z),
      proj (MeasureTheory.wassersteinConvexComb s π₀ π₁) =
        MeasureTheory.wassersteinConvexComb s (proj π₀) (proj π₁) := fun s π₀ π₁ ↦
    TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
      rw [hproj, MeasureTheory.wassersteinConvexComb_toMeasure,
        MeasureTheory.wassersteinConvexComb_toMeasure, hproj, hproj, Measure.map_add _ _ hp,
        Measure.map_smul _ hp.aemeasurable, Measure.map_smul _ hp.aemeasurable]
  intro π₀ π₁; set μ₀ := proj π₀; set μ₁ := proj π₁
  have hint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun z ↦ δF (proj (MeasureTheory.wassersteinConvexComb s π₀ π₁)) (p z))
        ((π₀ : ProbabilityMeasure Z) : Measure Z) ∧
      Integrable (fun z ↦ δF (proj (MeasureTheory.wassersteinConvexComb s π₀ π₁)) (p z))
        ((π₁ : ProbabilityMeasure Z) : Measure Z) := fun s hs ↦ by
    rw [hconv]; have hl := hF.integrable_left μ₀ μ₁ hs; have hr := hF.integrable_right μ₀ μ₁ hs
    rw [hproj] at hl hr
    exact ⟨(integrable_map_measure hl.aestronglyMeasurable hp.aemeasurable).1 hl,
      (integrable_map_measure hr.aestronglyMeasurable hp.aemeasurable).1 hr⟩
  have heq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∫ z, δF (proj (MeasureTheory.wassersteinConvexComb s π₀ π₁)) (p z)
          ∂((π₁ : ProbabilityMeasure Z) : Measure Z) -
        ∫ z, δF (proj (MeasureTheory.wassersteinConvexComb s π₀ π₁)) (p z)
          ∂((π₀ : ProbabilityMeasure Z) : Measure Z)) =
      (∫ y, δF (MeasureTheory.wassersteinConvexComb s μ₀ μ₁) y
          ∂((μ₁ : ProbabilityMeasure G) : Measure G) -
        ∫ y, δF (MeasureTheory.wassersteinConvexComb s μ₀ μ₁) y
          ∂((μ₀ : ProbabilityMeasure G) : Measure G)) := fun s hs ↦ by
    rw [hconv]; have hl := hF.integrable_left μ₀ μ₁ hs; have hr := hF.integrable_right μ₀ μ₁ hs
    have hm₀ : ∫ y, δF (MeasureTheory.wassersteinConvexComb s μ₀ μ₁) y
        ∂((μ₀ : ProbabilityMeasure G) : Measure G) =
        ∫ z, δF (MeasureTheory.wassersteinConvexComb s μ₀ μ₁) (p z)
          ∂((π₀ : ProbabilityMeasure Z) : Measure Z) := by
      rw [hproj] at hl ⊢; exact integral_map hp.aemeasurable hl.aestronglyMeasurable
    have hm₁ : ∫ y, δF (MeasureTheory.wassersteinConvexComb s μ₀ μ₁) y
        ∂((μ₁ : ProbabilityMeasure G) : Measure G) =
        ∫ z, δF (MeasureTheory.wassersteinConvexComb s μ₀ μ₁) (p z)
          ∂((π₁ : ProbabilityMeasure Z) : Measure Z) := by
      rw [hproj] at hr ⊢; exact integral_map hp.aemeasurable hr.aestronglyMeasurable
    rw [hm₀, hm₁]
  refine ⟨hint, (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (hF.intervalIntegrable μ₀ μ₁)).congr_fun
      (fun s hs ↦ (heq s (Set.Ioc_subset_Icc_self hs)).symm) measurableSet_Ioc), ?_⟩
  rw [intervalIntegral.integral_congr
    (fun s hs ↦ heq s (by rwa [Set.uIcc_of_le zero_le_one] at hs))]
  exact (hF μ₀ μ₁).2.2

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopologyEither E₁ E₂]

/-- Chain rule for `MeasureTheory.HasWassersteinLinearDeriv` along `wassersteinFst`. -/
theorem hasWassersteinLinearDeriv_comp_wassersteinFst
    {F : TauCeti.WassersteinSpace 2 E₁ → ℝ} {δF : TauCeti.WassersteinSpace 2 E₁ → E₁ → ℝ}
    (hF : MeasureTheory.HasWassersteinLinearDeriv F δF) :
    MeasureTheory.HasWassersteinLinearDeriv (fun π : PJ(E₁, E₂) ↦ F (wassersteinFst π))
      (fun π z ↦ δF (wassersteinFst π) (jointFirstProj z)) :=
  hasWassersteinLinearDeriv_comp_proj (Z := J(E₁, E₂)) (G := E₁)
    jointFirstProj measurable_jointFirstProj wassersteinFst wassersteinFst_toMeasure hF

/-- Chain rule for `MeasureTheory.HasWassersteinLinearDeriv` along `wassersteinSnd`. -/
theorem hasWassersteinLinearDeriv_comp_wassersteinSnd
    {G : TauCeti.WassersteinSpace 2 E₂ → ℝ} {δG : TauCeti.WassersteinSpace 2 E₂ → E₂ → ℝ}
    (hG : MeasureTheory.HasWassersteinLinearDeriv G δG) :
    MeasureTheory.HasWassersteinLinearDeriv (fun π : PJ(E₁, E₂) ↦ G (wassersteinSnd π))
      (fun π z ↦ δG (wassersteinSnd π) (jointSecondProj z)) :=
  hasWassersteinLinearDeriv_comp_proj (Z := J(E₁, E₂)) (G := E₂)
    jointSecondProj measurable_jointSecondProj wassersteinSnd wassersteinSnd_toMeasure hG

/-- Wasserstein linear derivative of `π ↦ F (wassersteinFst π) + G (wassersteinSnd π)`. -/
theorem hasWassersteinLinearDeriv_comp_wassersteinMarginals_add
    {F : TauCeti.WassersteinSpace 2 E₁ → ℝ} {δF : TauCeti.WassersteinSpace 2 E₁ → E₁ → ℝ}
    {G : TauCeti.WassersteinSpace 2 E₂ → ℝ} {δG : TauCeti.WassersteinSpace 2 E₂ → E₂ → ℝ}
    (hF : MeasureTheory.HasWassersteinLinearDeriv F δF)
    (hG : MeasureTheory.HasWassersteinLinearDeriv G δG) :
    MeasureTheory.HasWassersteinLinearDeriv
      (fun π : PJ(E₁, E₂) ↦ F (wassersteinFst π) + G (wassersteinSnd π))
      (fun π z ↦ δF (wassersteinFst π) (jointFirstProj z) +
        δG (wassersteinSnd π) (jointSecondProj z)) :=
  (hasWassersteinLinearDeriv_comp_wassersteinFst hF).add
    (hasWassersteinLinearDeriv_comp_wassersteinSnd hG)
end LinearDerivChainRule

section Disintegration

/-- Pointwise evaluation `x ↦ ψ x (u x)` of a state–control integrand `ψ` along a policy `u`. -/
@[expose] def graphDisintegrationEval {E₁ E₂ V : Type*} (ψ : E₁ → E₂ → V) (u : E₁ → E₂)
    (x : E₁) : V :=
  ψ x (u x)

theorem graphDisintegrationEval_def {E₁ E₂ V : Type*} (ψ : E₁ → E₂ → V) (u : E₁ → E₂) (x : E₁) :
    graphDisintegrationEval ψ u x = ψ x (u x) := rfl

@[simp, grind =] theorem graphDisintegrationEval_apply {E₁ E₂ V : Type*}
    (ψ : E₁ → E₂ → V) (u : E₁ → E₂) (x : E₁) : graphDisintegrationEval ψ u x = ψ x (u x) := rfl

/-- Dirac kernel disintegration evaluation: `∫ a, ψ x a ∂δ_{u(x)} = ψ x (u x)`. -/
theorem integral_dirac_control_eq_graphDisintegrationEval {E₁ E₂ V : Type*} [MeasurableSpace E₂]
    [MeasurableSingletonClass E₂] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (ψ : E₁ → E₂ → V) (u : E₁ → E₂) (x : E₁) :
    ∫ a, ψ x a ∂Measure.dirac (u x) = graphDisintegrationEval ψ u x := by
  rw [integral_dirac, graphDisintegrationEval_apply]
end Disintegration

/-! ### Exact Gâteaux variation of coupled density–policy integrals -/

section GateauxPolicyDensity
/-- Exact Gâteaux variation at `θ = 0` of a coupled density–policy integral
`θ ↦ ∫ x, φ x (u₀ x + θ • du x) * (m₀ x + θ * dm x) ∂ν` on an arbitrary measure space `(X, ν)`. -/
theorem hasDerivAt_integral_policy_density {X E₂ : Type*} [MeasurableSpace X] (ν : Measure X)
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {φ : X → E₂ → ℝ} {dφ : X → E₂ → E₂}
    {u₀ du : X → E₂} {m₀ dm : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hφ_meas : ∀ θ ∈ Metric.ball (0 : ℝ) ε, AEStronglyMeasurable (fun x ↦ φ x (u₀ x + θ • du x)) ν)
    (hm₀_meas : AEStronglyMeasurable m₀ ν) (hdm_meas : AEStronglyMeasurable dm ν)
    (hφ_m₀_int : Integrable (fun x ↦ φ x (u₀ x) * m₀ x) ν)
    (hφ_dm_int : Integrable (fun x ↦ φ x (u₀ x) * dm x) ν)
    (hdφ : ∀ᵐ x ∂ν, ∀ θ ∈ Metric.ball (0 : ℝ) ε,
      HasFDerivAt (φ x) (innerSL ℝ (dφ x (u₀ x + θ • du x))) (u₀ x + θ • du x))
    (hdφ_meas : AEStronglyMeasurable (fun x ↦ ⟪dφ x (u₀ x), du x⟫) ν) {B : X → ℝ}
    (hdφ_bound : ∀ᵐ x ∂ν, ∀ θ ∈ Metric.ball (0 : ℝ) ε, ‖dφ x (u₀ x + θ • du x)‖ ≤ B x)
    (hBm₀_int : Integrable (fun x ↦ B x * ‖du x‖ * |m₀ x|) ν)
    (hBdm_int : Integrable (fun x ↦ B x * ‖du x‖ * |dm x|) ν) :
    HasDerivAt (fun θ : ℝ ↦ ∫ x, φ x (u₀ x + θ • du x) * (m₀ x + θ * dm x) ∂ν)
      ((∫ x, φ x (u₀ x) * dm x ∂ν) + ∫ x, ⟪dφ x (u₀ x), du x⟫ * m₀ x ∂ν) 0 := by
  let F : ℝ → X → ℝ := fun θ x ↦ φ x (u₀ x + θ • du x) * (m₀ x + θ * dm x)
  let F' : ℝ → X → ℝ := fun θ x ↦
    φ x (u₀ x + θ • du x) * dm x + ⟪dφ x (u₀ x + θ • du x), du x⟫ * (m₀ x + θ * dm x)
  let bound : X → ℝ := fun x ↦
    |φ x (u₀ x) * dm x| + B x * ‖du x‖ * |m₀ x| + 2 * ε * (B x * ‖du x‖ * |dm x|)
  have hs : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hε
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball_self hε
  have hF_meas : ∀ᶠ θ in 𝓝 (0 : ℝ), AEStronglyMeasurable (F θ) ν :=
    Eventually.mono hs fun θ hθ ↦ (hφ_meas θ hθ).mul (hm₀_meas.add (hdm_meas.const_mul θ))
  have hF0_int : Integrable (F 0) ν := by
    dsimp only [F]; simpa only [zero_smul, add_zero, zero_mul] using hφ_m₀_int
  have hF'0_meas : AEStronglyMeasurable (F' 0) ν :=
    (hφ_dm_int.aestronglyMeasurable.add (hdφ_meas.mul hm₀_meas)).congr
      (.of_forall fun _ ↦ by dsimp only [F', Pi.add_apply, Pi.mul_apply]; simp)
  have h_diff_and_bound : (∀ᵐ x ∂ν, ∀ θ ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt (fun s ↦ F s x) (F' θ x) θ) ∧
      (∀ᵐ x ∂ν, ∀ θ ∈ Metric.ball (0 : ℝ) ε, ‖F' θ x‖ ≤ bound x) := by
    refine ⟨hdφ.mono fun x hx θ hθ ↦ ?_, (hdφ.and hdφ_bound).mono fun x ⟨hx, hBx⟩ θ hθ ↦ ?_⟩
    · have hline : HasDerivAt (fun s : ℝ ↦ u₀ x + s • du x) (du x) θ := by
        simpa using ((hasDerivAt_id θ).smul_const (du x)).const_add (u₀ x)
      have h1 : HasDerivAt (fun s : ℝ ↦ φ x (u₀ x + s • du x))
          ⟪dφ x (u₀ x + θ • du x), du x⟫ θ := by
        simpa [Function.comp_def, innerSL_apply_apply] using (hx θ hθ).comp_hasDerivAt θ hline
      have h2 : HasDerivAt (fun s : ℝ ↦ m₀ x + s * dm x) (dm x) θ := by
        simpa using ((hasDerivAt_id θ).mul_const (dm x)).const_add (m₀ x)
      exact (h1.mul h2).congr_deriv (by dsimp only [F']; ring)
    · have hθ_abs : |θ| ≤ ε := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hθ).le
      have hBx0 : ‖dφ x (u₀ x)‖ ≤ B x := by simpa using hBx 0 h0_mem
      have hB_nn : 0 ≤ B x := (norm_nonneg _).trans hBx0
      have hg_deriv : ∀ s ∈ Metric.ball (0 : ℝ) ε,
          HasDerivWithinAt (fun t : ℝ ↦ φ x (u₀ x + t • du x))
            ⟪dφ x (u₀ x + s • du x), du x⟫ (Metric.ball 0 ε) s := fun s hs_mem ↦ by
        have hline : HasDerivAt (fun t : ℝ ↦ u₀ x + t • du x) (du x) s := by
          simpa using ((hasDerivAt_id s).smul_const (du x)).const_add (u₀ x)
        have h1 : HasDerivAt (fun t : ℝ ↦ φ x (u₀ x + t • du x))
            ⟪dφ x (u₀ x + s • du x), du x⟫ s := by
          simpa [Function.comp_def, innerSL_apply_apply] using
            (hx s hs_mem).comp_hasDerivAt s hline
        exact h1.hasDerivWithinAt
      have hg_bound : ∀ s ∈ Metric.ball (0 : ℝ) ε,
          ‖⟪dφ x (u₀ x + s • du x), du x⟫‖ ≤ B x * ‖du x‖ := fun s hs_mem ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hBx s hs_mem) (norm_nonneg _))
      have hmvt : |φ x (u₀ x + θ • du x) - φ x (u₀ x)| ≤ ε * (B x * ‖du x‖) := by
        have hsub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
          (convex_ball (0 : ℝ) ε) h0_mem hθ
        simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at hsub
        exact (hsub.trans (mul_le_mul_of_nonneg_left hθ_abs (by positivity))).trans_eq
          (mul_comm _ _)
      have hφ_θ : |φ x (u₀ x + θ • du x)| ≤ |φ x (u₀ x)| + ε * (B x * ‖du x‖) := by
        linarith [abs_sub_abs_le_abs_sub (φ x (u₀ x + θ • du x)) (φ x (u₀ x))]
      have ht₁ : |φ x (u₀ x + θ • du x) * dm x| ≤
          |φ x (u₀ x) * dm x| + ε * (B x * ‖du x‖ * |dm x|) := by
        rw [abs_mul, abs_mul]
        exact (mul_le_mul_of_nonneg_right hφ_θ (abs_nonneg _)).trans_eq (by ring)
      have ht₂ : |⟪dφ x (u₀ x + θ • du x), du x⟫ * (m₀ x + θ * dm x)| ≤
          B x * ‖du x‖ * |m₀ x| + ε * (B x * ‖du x‖ * |dm x|) := by
        rw [abs_mul]
        have hm_θ : |m₀ x + θ * dm x| ≤ |m₀ x| + ε * |dm x| := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hθ_abs (abs_nonneg _)
        have hin_θ : |⟪dφ x (u₀ x + θ • du x), du x⟫| ≤ B x * ‖du x‖ := by
          simpa [Real.norm_eq_abs] using hg_bound θ hθ
        exact (mul_le_mul hin_θ hm_θ (abs_nonneg _) (by positivity)).trans_eq (by ring)
      rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (by dsimp only [bound]; linarith)
  have hbound_int : Integrable bound ν :=
    (hφ_dm_int.abs.add hBm₀_int).add (hBdm_int.const_mul (2 * ε))
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF0_int hF'0_meas
    h_diff_and_bound.2 hbound_int h_diff_and_bound.1).2
  have hint_second : Integrable (fun x ↦ ⟪dφ x (u₀ x), du x⟫ * m₀ x) ν := by
    refine hBm₀_int.mono' (hdφ_meas.mul hm₀_meas) (hdφ_bound.mono fun x hBx ↦ ?_)
    have hBx0 : ‖dφ x (u₀ x)‖ ≤ B x := by simpa using hBx 0 h0_mem
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hBx0 (norm_nonneg _)))
      (abs_nonneg _)
  have hsplit : ∫ x, F' 0 x ∂ν =
      (∫ x, φ x (u₀ x) * dm x ∂ν) + ∫ x, ⟪dφ x (u₀ x), du x⟫ * m₀ x ∂ν := by
    rw [show F' 0 = fun x ↦ φ x (u₀ x) * dm x + ⟪dφ x (u₀ x), du x⟫ * m₀ x by ext x; simp [F'],
      integral_add hφ_dm_int hint_second]
  rwa [hsplit] at hmain
end GateauxPolicyDensity

/-! ### Concrete positive and negative witnesses on `P₂(ℝ ⊕₂ ℝ)` -/

section Witnesses
private lemma abs_sin_sub_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  simpa only [Real.norm_eq_abs, one_mul] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
      (fun z _ ↦ (Real.hasDerivAt_sin z).hasDerivWithinAt)
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one z)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)

private lemma abs_cos_sub_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  simpa only [Real.norm_eq_abs, one_mul] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
      (fun z _ ↦ (Real.hasDerivAt_cos z).hasDerivWithinAt)
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one z)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)

private lemma abs_taylor_of_lip_deriv {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf'_cont : Continuous f') (hf'_lip : ∀ a b, |f' a - f' b| ≤ |a - b|) (x h : ℝ) :
    |f (x + h) - f x - f' x * h| ≤ (1 / 2 : ℝ) * h ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ f (x + t * h) - f x - t * (f' x * h)
  let g' : ℝ → ℝ := fun t ↦ (f' (x + t * h) - f' x) * h
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t ↦
    (((hf (x + t * h)).comp t (((hasDerivAt_id t).mul_const h).const_add x)).sub_const (f x)
      |>.sub (by simpa using (hasDerivAt_id t).mul_const (f' x * h))).congr_deriv
      (by dsimp only [g']; ring)
  have hg'_cont : Continuous g' := ((hf'_cont.comp (continuous_const.add
    (continuous_id.mul continuous_const))).sub continuous_const).mul continuous_const
  have h01 : g 1 - g 0 = ∫ t in (0 : ℝ)..1, g' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) (fun t _ ↦ hg t)
      hg'_cont.continuousOn.intervalIntegrable).symm
  have hint_id : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
    have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ ↦ t * t / 2) (f' := fun t : ℝ ↦ t)
      (fun t _ ↦ (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const (2 : ℝ)).congr_deriv
        (by simp)) continuous_id.continuousOn.intervalIntegrable
    linarith
  rw [show f (x + h) - f x - f' x * h = g 1 - g 0 by simp [g], h01,
    intervalIntegral.integral_of_le zero_le_one]
  calc |∫ t in Set.Ioc (0 : ℝ) 1, g' t| ≤ ∫ t in Set.Ioc (0 : ℝ) 1, |g' t| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, h ^ 2 * t := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (((continuous_const (y := h ^ 2)).mul continuous_id).continuousOn.integrableOn_Icc
            |>.mono_set Set.Ioc_subset_Icc_self) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        dsimp only [g']; rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (hf'_lip _ _) (abs_nonneg _)).trans_eq (by
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1.le]; ring_nf; rw [sq_abs])
    _ = (1 / 2 : ℝ) * h ^ 2 := by
        rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
          hint_id]; ring

private lemma abs_sin_mul_cos_taylor_le (z h : J(ℝ, ℝ)) :
    |Real.sin (jointFirstProj (z + h)) * Real.cos (jointSecondProj (z + h)) -
      Real.sin (jointFirstProj z) * Real.cos (jointSecondProj z) -
      ⟪WithLp.toLp 2 (Real.cos (jointFirstProj z) * Real.cos (jointSecondProj z),
        -Real.sin (jointFirstProj z) * Real.sin (jointSecondProj z)), h⟫| ≤ ‖h‖ ^ 2 := by
  set x := jointFirstProj z; set u := jointSecondProj z
  set h₁ := jointFirstProj h; set h₂ := jointSecondProj h
  have hin : ⟪WithLp.toLp 2 (Real.cos x * Real.cos u, -Real.sin x * Real.sin u), h⟫ =
      Real.cos x * Real.cos u * h₁ - Real.sin x * Real.sin u * h₂ := by
    rw [WithLp.prod_inner_apply]
    change h₁ * (Real.cos x * Real.cos u) + h₂ * (-Real.sin x * Real.sin u) = _; ring
  rw [show jointFirstProj (z + h) = x + h₁ from rfl,
    show jointSecondProj (z + h) = u + h₂ from rfl, hin, WithLp.prod_norm_sq_eq_of_L2]
  change |Real.sin (x + h₁) * Real.cos (u + h₂) - Real.sin x * Real.cos u -
      (Real.cos x * Real.cos u * h₁ - Real.sin x * Real.sin u * h₂)| ≤ ‖h₁‖ ^ 2 + ‖h₂‖ ^ 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hsin_tay := abs_taylor_of_lip_deriv Real.hasDerivAt_sin Real.continuous_cos
    abs_cos_sub_le x h₁
  have hcos_tay : |Real.cos (u + h₂) - Real.cos u + Real.sin u * h₂| ≤ (1 / 2 : ℝ) * h₂ ^ 2 := by
    simpa [sub_neg_eq_add, neg_mul] using abs_taylor_of_lip_deriv Real.hasDerivAt_cos
      Real.continuous_sin.neg (fun a b ↦ by
        rw [show -Real.sin a - -Real.sin b = -(Real.sin a - Real.sin b) by ring, abs_neg]
        exact abs_sin_sub_le a b) u h₂
  have hb₁ : |(Real.sin (x + h₁) - Real.sin x - Real.cos x * h₁) * Real.cos u| ≤
      (1 / 2 : ℝ) * h₁ ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul hsin_tay (Real.abs_cos_le_one u) (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have hb₂ : |Real.sin x * (Real.cos (u + h₂) - Real.cos u + Real.sin u * h₂)| ≤
      (1 / 2 : ℝ) * h₂ ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one x) hcos_tay (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have hb₃ : |(Real.sin (x + h₁) - Real.sin x) * (Real.cos (u + h₂) - Real.cos u)| ≤
      (1 / 2 : ℝ) * (h₁ ^ 2 + h₂ ^ 2) := by
    rw [abs_mul]; have hs₁ := abs_sin_sub_le (x + h₁) x; have hc₂ := abs_cos_sub_le (u + h₂) u
    rw [add_sub_cancel_left] at hs₁ hc₂
    exact (mul_le_mul hs₁ hc₂ (abs_nonneg _) (abs_nonneg _)).trans
      (by nlinarith [sq_nonneg (|h₁| - |h₂|), sq_abs h₁, sq_abs h₂])
  rw [show Real.sin (x + h₁) * Real.cos (u + h₂) - Real.sin x * Real.cos u -
      (Real.cos x * Real.cos u * h₁ - Real.sin x * Real.sin u * h₂) =
      (Real.sin (x + h₁) - Real.sin x - Real.cos x * h₁) * Real.cos u +
      Real.sin x * (Real.cos (u + h₂) - Real.cos u + Real.sin u * h₂) +
      (Real.sin (x + h₁) - Real.sin x) * (Real.cos (u + h₂) - Real.cos u) by ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)

/-- Positive coupled joint Lions witness on `P₂(ℝ ⊕₂ ℝ)`: the coupled expectation
`π ↦ ∫ sin(x) * cos(u) dπ(x, u)` has Lions gradient `(cos(x) * cos(u), -sin(x) * sin(u))`. -/
theorem hasLionsDerivOnSpace_sin_mul_cos_joint {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    HasLionsDerivOnSpace P
      (fun π : PJ(ℝ, ℝ) ↦
        wassersteinIntegral π (fun z ↦ Real.sin (jointFirstProj z) * Real.cos (jointSecondProj z)))
      (fun _ z ↦ WithLp.toLp 2 (Real.cos (jointFirstProj z) * Real.cos (jointSecondProj z),
        -Real.sin (jointFirstProj z) * Real.sin (jointSecondProj z))) := by
  let Φ : J(ℝ, ℝ) → ℝ := fun z ↦ Real.sin (jointFirstProj z) * Real.cos (jointSecondProj z)
  let G : J(ℝ, ℝ) → J(ℝ, ℝ) := fun z ↦ WithLp.toLp 2
    (Real.cos (jointFirstProj z) * Real.cos (jointSecondProj z),
      -Real.sin (jointFirstProj z) * Real.sin (jointSecondProj z))
  have hΦ_cont : Continuous Φ := (Real.continuous_sin.comp continuous_jointFirstProj).mul
    (Real.continuous_cos.comp continuous_jointSecondProj)
  have hG_cont : Continuous G := (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
    (((Real.continuous_cos.comp continuous_jointFirstProj).mul
      (Real.continuous_cos.comp continuous_jointSecondProj)).prodMk
      (((Real.continuous_sin.comp continuous_jointFirstProj).neg).mul
        (Real.continuous_sin.comp continuous_jointSecondProj)))
  have hmul_le_one : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → ‖a * b‖ ≤ 1 := fun a b ha hb ↦ by
    rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have hΦ_bdd : ∀ z, ‖Φ z‖ ≤ 1 := fun _ ↦
    hmul_le_one _ _ (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
  have hG_bdd : ∀ z, ‖G z‖ ≤ 2 := fun z ↦ (WithLp.prod_norm_le_norm_fst_add_norm_snd (G z)).trans
    ((add_le_add (hmul_le_one _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
      (hmul_le_one _ _ (by rw [abs_neg]; exact Real.abs_sin_le_one _)
        (Real.abs_sin_le_one _))).trans_eq (by norm_num))
  intro θ
  have hmem : MemLp (fun ω ↦ G (θ ω)) 2 P := (memLp_const (2 : ℝ)).mono'
    (hG_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable θ)) (.of_forall fun _ ↦ hG_bdd _)
  refine ⟨hmem, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : Lp J(ℝ, ℝ) 2 P) hc] with η hη
  rw [Metric.mem_ball, dist_zero_right] at hη; simp only [wassersteinLift_apply]
  have hI1 : wassersteinIntegral (wassersteinLawOfLp P (θ + η)) Φ = ∫ ω, Φ (θ ω + η ω) ∂P := by
    rw [wassersteinIntegral_wassersteinLawOfLp P (θ + η) hΦ_cont.aestronglyMeasurable]
    exact integral_congr_ae ((Lp.coeFn_add θ η).mono fun ω hω ↦ congrArg Φ hω)
  have hI0 : wassersteinIntegral (wassersteinLawOfLp P θ) Φ = ∫ ω, Φ (θ ω) ∂P :=
    wassersteinIntegral_wassersteinLawOfLp P θ hΦ_cont.aestronglyMeasurable
  have hIin : innerSL ℝ (hmem.toLp _) η = ∫ ω, ⟪G (θ ω), η ω⟫ ∂P := by
    rw [innerSL_apply_apply, L2.inner_def]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hi1 : Integrable (fun ω ↦ Φ (θ ω + η ω)) P := (integrable_const (1 : ℝ)).mono'
    (hΦ_cont.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable θ).add
      (Lp.aestronglyMeasurable η))) (.of_forall fun _ ↦ hΦ_bdd _)
  have hi0 : Integrable (fun ω ↦ Φ (θ ω)) P := (integrable_const (1 : ℝ)).mono'
    (hΦ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable θ)) (.of_forall fun _ ↦ hΦ_bdd _)
  have hi_sub : Integrable (fun ω ↦ Φ (θ ω + η ω) - Φ (θ ω)) P := hi1.sub hi0
  have hi_in : Integrable (fun ω ↦ ⟪G (θ ω), η ω⟫) P := (L2.integrable_inner (hmem.toLp _) η).congr
    (hmem.coeFn_toLp.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hsq_eq : ∫ ω, ‖η ω‖ ^ 2 ∂P = ‖η‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq η, L2.inner_def]
    exact integral_congr_ae (.of_forall fun ω ↦ (real_inner_self_eq_norm_sq (η ω)).symm)
  rw [hI1, hI0, hIin, ← integral_sub hi1 hi0, ← integral_sub hi_sub hi_in, Real.norm_eq_abs]
  calc |∫ ω, (Φ (θ ω + η ω) - Φ (θ ω) - ⟪G (θ ω), η ω⟫) ∂P|
      ≤ ∫ ω, |Φ (θ ω + η ω) - Φ (θ ω) - ⟪G (θ ω), η ω⟫| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ‖η ω‖ ^ 2 ∂P := integral_mono (hi_sub.sub hi_in).abs (Lp.memLp η).norm.integrable_sq
          fun ω ↦ abs_sin_mul_cos_taylor_le (θ ω) (η ω)
    _ = ‖η‖ * ‖η‖ := by rw [hsq_eq, sq]
    _ ≤ c * ‖η‖ := mul_le_mul_of_nonneg_right hη.le (norm_nonneg η)

/-- Nonzero concrete witness for `hasDerivAt_integral_policy_density` on Lebesgue measure over
`[0, 1]`: for `φ(x, u) = u²`, the Gâteaux derivative at `θ = 0` equals `3 ≠ 0`. -/
theorem exists_policy_variation_nonzero :
    ∃ (φ : ℝ → ℝ → ℝ) (u₀ du m₀ dm : ℝ → ℝ) (c : ℝ), c ≠ 0 ∧ HasDerivAt (fun θ : ℝ ↦
      ∫ x in Set.Icc (0 : ℝ) 1, φ x (u₀ x + θ • du x) * (m₀ x + θ * dm x)) c 0 := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hd := hasDerivAt_integral_policy_density ν (φ := fun _ u : ℝ ↦ u ^ 2)
    (dφ := fun _ u : ℝ ↦ 2 * u) (u₀ := fun _ ↦ 1) (du := fun _ ↦ 1) (m₀ := fun _ ↦ 1)
    (dm := fun _ ↦ 1) (B := fun _ ↦ 4) zero_lt_one (fun _ _ ↦ aestronglyMeasurable_const)
    aestronglyMeasurable_const aestronglyMeasurable_const (integrable_const _) (integrable_const _)
    (.of_forall fun _ θ _ ↦ by
      set a : ℝ := (1 : ℝ) + θ • (1 : ℝ)
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * a) a :=
        (((hasDerivAt_id a).mul (hasDerivAt_id a)).congr_of_eventuallyEq
          (.of_forall fun y ↦ sq y)).congr_deriv (by dsimp; ring)
      refine hsq.hasFDerivAt.congr_fderiv ?_; ext; simp [innerSL_apply_apply, mul_comm])
    aestronglyMeasurable_const
    (.of_forall fun _ θ hθ ↦ by
      have hθ' : |θ| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hθ
      simp only [smul_eq_mul, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (1 : ℝ) θ, abs_of_pos (zero_lt_one : (0 : ℝ) < 1)])
    (integrable_const _) (integrable_const _)
  have hval : ((∫ _ : ℝ, (1 : ℝ) ^ 2 * 1 ∂ν) + ∫ _ : ℝ, ⟪(2 : ℝ) * 1, (1 : ℝ)⟫ * 1 ∂ν) = 3 := by
    have hν1 : ν.real Set.univ = 1 := by simp [ν, Measure.real, Real.volume_Icc]
    simp [hν1]; norm_num
  exact ⟨fun _ u ↦ u ^ 2, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 3, by norm_num, hval ▸ hd⟩

/-- Negative control-marginal witness on `P₂(ℝ ⊕₂ ℝ)`: `π ↦ ∫ |u| d(wassersteinSnd π)` fails
`HasLionsDerivOnSpace P` on every probability space `(Ω, P)`. -/
theorem not_hasLionsDerivOnSpace_abs_control_marginal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ ∃ df : PJ(ℝ, ℝ) → J(ℝ, ℝ) → J(ℝ, ℝ), HasLionsDerivOnSpace P
      (fun π : PJ(ℝ, ℝ) ↦ wassersteinIntegral (wassersteinSnd π) (fun u : ℝ ↦ |u|)) df := by
  rintro ⟨df, hdf⟩
  let e₂ : J(ℝ, ℝ) := WithLp.toLp 2 (0, 1); let η : Lp J(ℝ, ℝ) 2 P := (memLp_const e₂).toLp _
  let f : PJ(ℝ, ℝ) → ℝ := fun π ↦ wassersteinIntegral (wassersteinSnd π) (fun u : ℝ ↦ |u|)
  have heq : (fun ε : ℝ ↦ wassersteinLift P f ((0 : Lp J(ℝ, ℝ) 2 P) + ε • η)) =
      fun ε : ℝ ↦ |ε| := by
    ext ε; simp only [wassersteinLift_apply, zero_add, f]
    have hae : ((ε • η : Lp J(ℝ, ℝ) 2 P) : Ω → J(ℝ, ℝ)) =ᵐ[P] fun _ ↦ WithLp.toLp 2 (0, ε) := by
      filter_upwards [Lp.coeFn_smul ε η, (memLp_const e₂).coeFn_toLp] with ω h1 h2
      rw [h1, Pi.smul_apply, h2]; exact (WithLp.ext_iff 2).2 (Prod.ext (smul_zero ε) (mul_one ε))
    have hlaw : wassersteinLawOfLp P (ε • η) = wassersteinDirac (WithLp.toLp 2 ((0 : ℝ), ε)) := by
      rw [wassersteinLawOfLp_def, wassersteinLaw_congr_ae (Lp.memLp _) (memLp_const _) hae,
        wassersteinLaw_dirac]
    rw [hlaw, wassersteinSnd_dirac, jointSecondProj_toLp, wassersteinIntegral_dirac]
  have hl_full := (hdf.hasDerivAt_add_smul_zero 0 η).hasDerivWithinAt (s := Set.univ)
  have hl_pos : HasDerivWithinAt
      (fun ε : ℝ ↦ wassersteinLift P f ((0 : Lp J(ℝ, ℝ) 2 P) + ε • η)) 1 (Set.Ici 0) 0 := by
    rw [heq]; exact (hasDerivAt_id 0).hasDerivWithinAt.congr (fun ε hε ↦ abs_of_nonneg hε) (by simp)
  have hl_neg : HasDerivWithinAt
      (fun ε : ℝ ↦ wassersteinLift P f ((0 : Lp J(ℝ, ℝ) 2 P) + ε • η)) (-1) (Set.Iic 0) 0 := by
    rw [heq]; exact (hasDerivAt_id 0).neg.hasDerivWithinAt.congr (fun ε hε ↦ abs_of_nonpos hε)
      (by simp)
  have h1 : (1 : ℝ) = ∫ ω, ⟪df (wassersteinLawOfLp P 0) ((0 : Lp J(ℝ, ℝ) 2 P) ω), η ω⟫ ∂P := by
    simpa using (uniqueDiffWithinAt_Ici (0 : ℝ)).eq hl_pos (hl_full.mono (Set.subset_univ _))
  have h2 : (-1 : ℝ) = ∫ ω, ⟪df (wassersteinLawOfLp P 0) ((0 : Lp J(ℝ, ℝ) 2 P) ω), η ω⟫ ∂P := by
    simpa using (uniqueDiffWithinAt_Iic (0 : ℝ)).eq hl_neg (hl_full.mono (Set.subset_univ _))
  linarith
end Witnesses
end PaperLib.ProbabilityTheory
