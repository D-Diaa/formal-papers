module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Additive Model: Joint, Observation, and Overlap Measures

Reusable foundation for the finite-dimensional Gaussian additive observation model
$Y = \sqrt{\lambda}\, X + Z$ with prior $X \sim P_0$ and independent standard Gaussian noise
$Z \sim \mathcal{N}(0, I_n)$ on `EuclideanSpace ℝ (Fin n)`:

1. **Canonical model measures and predicate**: `ProbabilityTheory.gamJointMeasure`,
   `ProbabilityTheory.gamObsMeasure`, `ProbabilityTheory.gamOverlapMeasure`, and
   `ProbabilityTheory.IsGaussianAdditiveModel`, together with `_def`, `_apply`, `_iff`, and
   projection lemmas.
2. **Probability instances, marginals, and law identifications**: probability measure instances
   under `[IsProbabilityMeasure P₀]`, first-marginal preservation (`gamJointMeasure_fst`),
   zero-SNR product factorization and independence (`gamJointMeasure_zero`,
   `gamJointMeasure_snr_zero_indep`), and exact law transport from any abstract realization
   `IsGaussianAdditiveModel μ X Y Z P₀ lam` to `gamJointMeasure P₀ lam` and
   `gamObsMeasure P₀ lam`.
3. **Fubini disintegration, Gaussian prior closure, and overlap symmetry**: iterated-integral
   disintegration (`integral_gamJointMeasure`, `integral_gamJointMeasure_eq_multivariateGaussian`
   via `TauCeti.Probability.map_add_smul_multivariateGaussian`), the isotropic Gaussian prior law
   $\mathcal{N}(0, (\max(\lambda, 0) + 1) I_n)$ (`gamObsMeasure_multivariateGaussian_zero_one`),
   and swap/Fubini symmetry of `gamOverlapMeasure`.
4. **Positive and negative realization witnesses**: a nontrivial dimension-$1$ Gaussian model
   with $\mathrm{Cov}(X_0, Y_0) = 1$ and $\mathrm{Var}(Y_0) = 2$
   (`exists_nontrivial_gaussianAdditiveModel`), and impossibility of the dependent self-noise
   coupling $Z = X$ (`not_isGaussianAdditiveModel_self`,
   `exists_dependent_not_isGaussianAdditiveModel`).

## Main declarations

* `ProbabilityTheory.gamJointMeasure`, `ProbabilityTheory.gamObsMeasure`,
  `ProbabilityTheory.gamOverlapMeasure`, `ProbabilityTheory.IsGaussianAdditiveModel`.
* `ProbabilityTheory.isProbabilityMeasure_gamJointMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_gamObsMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_gamOverlapMeasure`.
* `ProbabilityTheory.gamJointMeasure_fst`, `ProbabilityTheory.gamJointMeasure_zero`,
  `ProbabilityTheory.gamObsMeasure_zero`, `ProbabilityTheory.gamJointMeasure_snr_zero_indep`.
* `ProbabilityTheory.IsGaussianAdditiveModel.map_prod_eq_gamJointMeasure`,
  `ProbabilityTheory.IsGaussianAdditiveModel.map_snd_eq_gamObsMeasure`,
  `ProbabilityTheory.IsGaussianAdditiveModel.map_fst_eq_prior`,
  `ProbabilityTheory.IsGaussianAdditiveModel.gamJointMeasure_fst_snd_law`.
* `ProbabilityTheory.integral_gamJointMeasure`,
  `ProbabilityTheory.integral_gamJointMeasure_eq_multivariateGaussian`,
  `ProbabilityTheory.gamObsMeasure_multivariateGaussian_zero_one`.
* `ProbabilityTheory.gamOverlapMeasure_symm`, `ProbabilityTheory.integral_gamOverlapMeasure`,
  `ProbabilityTheory.integral_gamOverlapMeasure_symm`.
* `ProbabilityTheory.exists_nontrivial_gaussianAdditiveModel`,
  `ProbabilityTheory.not_isGaussianAdditiveModel_self`,
  `ProbabilityTheory.exists_dependent_not_isGaussianAdditiveModel`.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped RealInnerProductSpace MatrixOrder ENNReal

namespace ProbabilityTheory

/-! ### 1. Canonical GAM Measures and Model Predicate -/

section Definitions

variable {n : ℕ}

/-- The canonical joint distribution of `(X, Y)` in the Gaussian additive model
$Y = \sqrt{\lambda}\, X + Z$ with signal prior `P₀` and independent noise
$Z \sim \mathcal{N}(0, I_n)$ on `EuclideanSpace ℝ (Fin n)`. -/
def gamJointMeasure (P₀ : Measure (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (P₀.prod (multivariateGaussian 0 1)).map
    (fun xz ↦ (xz.1, Real.sqrt lam • xz.1 + xz.2))

/-- Definitional unfolding of `ProbabilityTheory.gamJointMeasure`. -/
theorem gamJointMeasure_def (P₀ : Measure (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    gamJointMeasure P₀ lam =
      (P₀.prod (multivariateGaussian 0 1)).map
        (fun xz ↦ (xz.1, Real.sqrt lam • xz.1 + xz.2)) := by
  rfl

/-- Measure of a measurable set under `ProbabilityTheory.gamJointMeasure`. -/
theorem gamJointMeasure_apply (P₀ : Measure (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    {s : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    gamJointMeasure P₀ lam s =
      (P₀.prod (multivariateGaussian 0 1))
        ((fun xz ↦ (xz.1, Real.sqrt lam • xz.1 + xz.2)) ⁻¹' s) := by
  rw [gamJointMeasure_def, Measure.map_apply (by fun_prop) hs]

/-- The marginal observation law of $Y = \sqrt{\lambda}\, X + Z$ in the Gaussian additive model
with signal prior `P₀` and signal-to-noise parameter `lam`. -/
def gamObsMeasure (P₀ : Measure (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (gamJointMeasure P₀ lam).map Prod.snd

/-- Definitional unfolding of `ProbabilityTheory.gamObsMeasure`. -/
theorem gamObsMeasure_def (P₀ : Measure (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    gamObsMeasure P₀ lam = (gamJointMeasure P₀ lam).map Prod.snd := by
  rfl

/-- Measure of a measurable set under `ProbabilityTheory.gamObsMeasure`. -/
theorem gamObsMeasure_apply (P₀ : Measure (EuclideanSpace ℝ (Fin n))) (lam : ℝ)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    gamObsMeasure P₀ lam s = gamJointMeasure P₀ lam (Prod.snd ⁻¹' s) := by
  rw [gamObsMeasure_def, Measure.map_apply measurable_snd hs]

/-- Direct pushforward formula for `ProbabilityTheory.gamObsMeasure` from the product
`P₀.prod (multivariateGaussian 0 1)`. -/
theorem gamObsMeasure_eq_map_add (P₀ : Measure (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    gamObsMeasure P₀ lam =
      (P₀.prod (multivariateGaussian 0 1)).map (fun xz ↦ Real.sqrt lam • xz.1 + xz.2) := by
  rw [gamObsMeasure_def, gamJointMeasure_def, Measure.map_map measurable_snd (by fun_prop)]
  rfl

/-- The overlap law of the inner product `⟪X, X'⟫_ℝ` for two independent draws
`(X, X') ~ P₀ ⊗ P₀`. -/
def gamOverlapMeasure (P₀ : Measure (EuclideanSpace ℝ (Fin n))) : Measure ℝ :=
  (P₀.prod P₀).map (fun x ↦ @inner ℝ _ _ x.1 x.2)

/-- Definitional unfolding of `ProbabilityTheory.gamOverlapMeasure`. -/
theorem gamOverlapMeasure_def (P₀ : Measure (EuclideanSpace ℝ (Fin n))) :
    gamOverlapMeasure P₀ = (P₀.prod P₀).map (fun x ↦ @inner ℝ _ _ x.1 x.2) := by
  rfl

/-- Measure of a measurable set under `ProbabilityTheory.gamOverlapMeasure`. -/
theorem gamOverlapMeasure_apply (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    {s : Set ℝ} (hs : MeasurableSet s) :
    gamOverlapMeasure P₀ s = (P₀.prod P₀) ((fun x ↦ @inner ℝ _ _ x.1 x.2) ⁻¹' s) := by
  rw [gamOverlapMeasure_def, Measure.map_apply (by fun_prop) hs]

/-- Predicate expressing that `(X, Y, Z)` on `(Ω, μ)` realizes the Gaussian additive model
$Y = \sqrt{\lambda}\, X + Z$ with prior `P₀`, standard Gaussian noise `Z`, and `X ⟂ᵢ[μ] Z`. -/
def IsGaussianAdditiveModel {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (X Y Z : Ω → EuclideanSpace ℝ (Fin n)) (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (lam : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ Measurable X ∧ Measurable Z ∧ μ.map X = P₀ ∧
    μ.map Z = multivariateGaussian 0 1 ∧ IndepFun X Z μ ∧
    Y = fun ω ↦ Real.sqrt lam • X ω + Z ω

/-- Definitional unfolding of `ProbabilityTheory.IsGaussianAdditiveModel`. -/
theorem isGaussianAdditiveModel_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (X Y Z : Ω → EuclideanSpace ℝ (Fin n)) (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (lam : ℝ) :
    IsGaussianAdditiveModel μ X Y Z P₀ lam =
      (IsProbabilityMeasure μ ∧ Measurable X ∧ Measurable Z ∧ μ.map X = P₀ ∧
        μ.map Z = multivariateGaussian 0 1 ∧ IndepFun X Z μ ∧
        Y = fun ω ↦ Real.sqrt lam • X ω + Z ω) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsGaussianAdditiveModel`. -/
@[simp, grind =]
theorem isGaussianAdditiveModel_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (X Y Z : Ω → EuclideanSpace ℝ (Fin n)) (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (lam : ℝ) :
    IsGaussianAdditiveModel μ X Y Z P₀ lam ↔
      IsProbabilityMeasure μ ∧ Measurable X ∧ Measurable Z ∧ μ.map X = P₀ ∧
        μ.map Z = multivariateGaussian 0 1 ∧ IndepFun X Z μ ∧
        Y = fun ω ↦ Real.sqrt lam • X ω + Z ω := by
  rfl

end Definitions

/-! ### 2. Projections, Probability Instances, and Marginals -/

section MarginalsAndLaw

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
  {μ : Measure Ω} {X Y Z : Ω → EuclideanSpace ℝ (Fin n)}
  {P₀ : Measure (EuclideanSpace ℝ (Fin n))} {lam : ℝ}

/-- The ambient measure `μ` of a Gaussian additive model is a probability measure. -/
theorem IsGaussianAdditiveModel.isProbabilityMeasure
    (h : IsGaussianAdditiveModel μ X Y Z P₀ lam) : IsProbabilityMeasure μ :=
  (isGaussianAdditiveModel_iff _ _ _ _ _ _).mp h |>.1

/-- The signal `X` in a Gaussian additive model is measurable. -/
theorem IsGaussianAdditiveModel.measurable_X
    (h : IsGaussianAdditiveModel μ X Y Z P₀ lam) : Measurable X :=
  (isGaussianAdditiveModel_iff _ _ _ _ _ _).mp h |>.2.1

/-- The noise `Z` in a Gaussian additive model is measurable. -/
theorem IsGaussianAdditiveModel.measurable_Z
    (h : IsGaussianAdditiveModel μ X Y Z P₀ lam) : Measurable Z :=
  (isGaussianAdditiveModel_iff _ _ _ _ _ _).mp h |>.2.2.1

/-- The law of the signal `X` under `μ` equals `P₀`. -/
theorem IsGaussianAdditiveModel.map_X
    (h : IsGaussianAdditiveModel μ X Y Z P₀ lam) : μ.map X = P₀ :=
  (isGaussianAdditiveModel_iff _ _ _ _ _ _).mp h |>.2.2.2.1

/-- The law of the noise `Z` under `μ` equals `multivariateGaussian 0 1`. -/
theorem IsGaussianAdditiveModel.map_Z
    (h : IsGaussianAdditiveModel μ X Y Z P₀ lam) : μ.map Z = multivariateGaussian 0 1 :=
  (isGaussianAdditiveModel_iff _ _ _ _ _ _).mp h |>.2.2.2.2.1

/-- The signal `X` and noise `Z` are independent under `μ`. -/
theorem IsGaussianAdditiveModel.indepFun
    (h : IsGaussianAdditiveModel μ X Y Z P₀ lam) : IndepFun X Z μ :=
  (isGaussianAdditiveModel_iff _ _ _ _ _ _).mp h |>.2.2.2.2.2.1

/-- The observation `Y` satisfies `Y = fun ω ↦ Real.sqrt lam • X ω + Z ω`. -/
theorem IsGaussianAdditiveModel.eq_add
    (h : IsGaussianAdditiveModel μ X Y Z P₀ lam) :
    Y = fun ω ↦ Real.sqrt lam • X ω + Z ω :=
  (isGaussianAdditiveModel_iff _ _ _ _ _ _).mp h |>.2.2.2.2.2.2

/-- The observation `Y` in a Gaussian additive model is measurable. -/
theorem IsGaussianAdditiveModel.measurable_Y
    (h : IsGaussianAdditiveModel μ X Y Z P₀ lam) : Measurable Y := by
  rw [h.eq_add]
  have hX := h.measurable_X
  have hZ := h.measurable_Z
  fun_prop

/-- The prior measure `P₀` of any Gaussian additive model is a probability measure. -/
theorem IsGaussianAdditiveModel.isProbabilityMeasure_prior
    (h : IsGaussianAdditiveModel μ X Y Z P₀ lam) : IsProbabilityMeasure P₀ := by
  have := h.isProbabilityMeasure
  rw [← h.map_X]
  exact (Measure.isProbabilityMeasure_map_iff h.measurable_X.aemeasurable).mpr this

/-- `gamJointMeasure P₀ lam` is a probability measure whenever `P₀` is. -/
instance isProbabilityMeasure_gamJointMeasure (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P₀] (lam : ℝ) :
    IsProbabilityMeasure (gamJointMeasure P₀ lam) := by
  rw [gamJointMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `gamObsMeasure P₀ lam` is a probability measure whenever `P₀` is. -/
instance isProbabilityMeasure_gamObsMeasure (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P₀] (lam : ℝ) :
    IsProbabilityMeasure (gamObsMeasure P₀ lam) := by
  rw [gamObsMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance

/-- `gamOverlapMeasure P₀` is a probability measure whenever `P₀` is. -/
instance isProbabilityMeasure_gamOverlapMeasure (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P₀] :
    IsProbabilityMeasure (gamOverlapMeasure P₀) := by
  rw [gamOverlapMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Pushing `gamJointMeasure P₀ lam` forward along `Prod.fst` recovers the signal prior `P₀`. -/
@[simp]
theorem gamJointMeasure_fst (P₀ : Measure (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    (gamJointMeasure P₀ lam).map Prod.fst = P₀ := by
  rw [gamJointMeasure_def, Measure.map_map measurable_fst (by fun_prop)]
  change (P₀.prod (multivariateGaussian 0 1)).map Prod.fst = P₀
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- For `lam ≤ 0`, `gamJointMeasure P₀ lam` reduces to the product
`P₀.prod (multivariateGaussian 0 1)`. -/
theorem gamJointMeasure_zero (P₀ : Measure (EuclideanSpace ℝ (Fin n))) {lam : ℝ}
    (hlam : lam ≤ 0) :
    gamJointMeasure P₀ lam = P₀.prod (multivariateGaussian 0 1) := by
  rw [gamJointMeasure_def]
  have hsqrt : Real.sqrt lam = 0 := Real.sqrt_eq_zero'.mpr hlam
  simp [hsqrt]

/-- For `lam ≤ 0` and probability prior `P₀`, `gamObsMeasure P₀ lam` reduces to
`multivariateGaussian 0 1`. -/
theorem gamObsMeasure_zero (P₀ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P₀]
    {lam : ℝ} (hlam : lam ≤ 0) :
    gamObsMeasure P₀ lam = multivariateGaussian 0 1 := by
  rw [gamObsMeasure_def, gamJointMeasure_zero P₀ hlam, Measure.map_snd_prod, measure_univ,
    one_smul]

/-- At nonpositive signal-to-noise ratio `lam ≤ 0`, the coordinates `Prod.fst` and `Prod.snd`
are independent under `gamJointMeasure P₀ lam`. -/
theorem gamJointMeasure_indep_of_nonpos (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P₀] {lam : ℝ} (hlam : lam ≤ 0) :
    IndepFun
      (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n))
      Prod.snd (gamJointMeasure P₀ lam) := by
  rw [gamJointMeasure_zero P₀ hlam]
  exact indepFun_prod measurable_id measurable_id

/-- At zero signal-to-noise ratio `lam = 0`, `Prod.fst` and `Prod.snd` are independent under
`gamJointMeasure P₀ 0`. -/
theorem gamJointMeasure_snr_zero_indep (P₀ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P₀] :
    IndepFun
      (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n))
      Prod.snd (gamJointMeasure P₀ 0) :=
  gamJointMeasure_indep_of_nonpos P₀ le_rfl

/-- In any realization `IsGaussianAdditiveModel μ X Y Z P₀ lam`, the joint pushforward law of
`(X, Y)` under `μ` equals `gamJointMeasure P₀ lam`. -/
theorem IsGaussianAdditiveModel.map_prod_eq_gamJointMeasure
    (h : IsGaussianAdditiveModel μ X Y Z P₀ lam) :
    μ.map (fun ω ↦ (X ω, Y ω)) = gamJointMeasure P₀ lam := by
  have := h.isProbabilityMeasure
  have hX := h.measurable_X
  have hZ := h.measurable_Z
  have hcomp : (fun ω ↦ (X ω, Y ω)) =
      (fun xz ↦ (xz.1, Real.sqrt lam • xz.1 + xz.2)) ∘ (fun ω ↦ (X ω, Z ω)) := by
    ext ω <;> simp [h.eq_add]
  rw [hcomp, ← Measure.map_map (by fun_prop) (hX.prodMk hZ),
    h.indepFun.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable, h.map_X, h.map_Z,
    gamJointMeasure_def]

/-- In any realization `IsGaussianAdditiveModel μ X Y Z P₀ lam`, the pushforward law of `Y`
under `μ` equals `gamObsMeasure P₀ lam`. -/
theorem IsGaussianAdditiveModel.map_snd_eq_gamObsMeasure
    (h : IsGaussianAdditiveModel μ X Y Z P₀ lam) :
    μ.map Y = gamObsMeasure P₀ lam := by
  have hX := h.measurable_X
  have hY := h.measurable_Y
  have hcomp : Y = Prod.snd ∘ (fun ω ↦ (X ω, Y ω)) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (hX.prodMk hY),
    h.map_prod_eq_gamJointMeasure, gamObsMeasure_def]

/-- In any realization `IsGaussianAdditiveModel μ X Y Z P₀ lam`, the first marginal of
`μ.map (fun ω ↦ (X ω, Y ω))` equals the signal prior `P₀`. -/
theorem IsGaussianAdditiveModel.map_fst_eq_prior
    (h : IsGaussianAdditiveModel μ X Y Z P₀ lam) :
    (μ.map (fun ω ↦ (X ω, Y ω))).map Prod.fst = P₀ := by
  rw [h.map_prod_eq_gamJointMeasure, gamJointMeasure_fst]

/-- In any realization `IsGaussianAdditiveModel μ X Y Z P₀ lam`, the coordinate marginals of
`gamJointMeasure P₀ lam` match the laws of `X` and `Y` under `μ`. -/
theorem IsGaussianAdditiveModel.gamJointMeasure_fst_snd_law
    (h : IsGaussianAdditiveModel μ X Y Z P₀ lam) :
    (gamJointMeasure P₀ lam).map Prod.fst = μ.map X ∧
      (gamJointMeasure P₀ lam).map Prod.snd = μ.map Y :=
  ⟨by rw [gamJointMeasure_fst, h.map_X],
    by rw [← gamObsMeasure_def, h.map_snd_eq_gamObsMeasure]⟩

end MarginalsAndLaw

/-! ### 3. Disintegration, Gaussian Prior Law, and Overlap Symmetry -/

section IntegrationAndSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin n))} {lam : ℝ}

/-- Iterated-integral formula for `gamJointMeasure P₀ lam` in terms of `P₀` and the noise law
`multivariateGaussian 0 1`. -/
theorem integral_gamJointMeasure [SFinite P₀]
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → E}
    (hf : Integrable f (gamJointMeasure P₀ lam)) :
    ∫ xy, f xy ∂gamJointMeasure P₀ lam =
      ∫ x, (∫ z, f (x, Real.sqrt lam • x + z) ∂multivariateGaussian 0 1) ∂P₀ := by
  rw [gamJointMeasure_def] at hf ⊢
  have hf_comp :
      Integrable (fun xz ↦ f (xz.1, Real.sqrt lam • xz.1 + xz.2))
        (P₀.prod (multivariateGaussian 0 1)) :=
    hf.comp_measurable (by fun_prop)
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable, integral_prod _ hf_comp]

/-- Conditional-Gaussian disintegration of `gamJointMeasure P₀ lam`: integrating `f (x, y)`
against `gamJointMeasure P₀ lam` integrates `f (x, y)` over `y ~ N(√λ x, I_n)` and then over
`x ~ P₀`. -/
theorem integral_gamJointMeasure_eq_multivariateGaussian [SFinite P₀]
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → E}
    (hf : Integrable f (gamJointMeasure P₀ lam)) :
    ∫ xy, f xy ∂gamJointMeasure P₀ lam =
      ∫ x, (∫ y, f (x, y) ∂multivariateGaussian (Real.sqrt lam • x) 1) ∂P₀ := by
  rw [integral_gamJointMeasure hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hshift :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).map
          (fun z ↦ Real.sqrt lam • x + z) =
        multivariateGaussian (Real.sqrt lam • x) 1 := by
    simpa only [one_smul, smul_zero, add_zero, one_pow] using
      TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one (Real.sqrt lam • x) 1
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.addLeft (Real.sqrt lam • x)).toMeasurableEquiv
  rw [← hshift]
  exact (integral_map_equiv e (fun y ↦ f (x, y))).symm

/-- When the signal prior is standard Gaussian `multivariateGaussian 0 1`, the observation law
`gamObsMeasure (multivariateGaussian 0 1) lam` is the centered isotropic Gaussian with covariance
`(max lam 0 + 1) • 1`. -/
theorem gamObsMeasure_multivariateGaussian_zero_one (n : ℕ) (lam : ℝ) :
    gamObsMeasure (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) lam =
      multivariateGaussian 0 ((max lam 0 + 1) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hpos : ((max lam 0 + 1) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by linarith [le_max_right lam 0])
  apply Measure.ext_of_charFun
  ext t
  rw [gamObsMeasure_eq_map_add, charFun_apply,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
    charFun_multivariateGaussian hpos]
  have hsq : Real.sqrt lam ^ 2 = max lam 0 := by
    rcases le_total lam 0 with hlam | hlam
    · simp [Real.sqrt_eq_zero'.mpr hlam, max_eq_right hlam]
    · simp [Real.sq_sqrt hlam, max_eq_left hlam]
  have hprod :
      (∫ xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          cexp (⟪Real.sqrt lam • xz.1 + xz.2, t⟫ * I)
        ∂((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).prod
            (multivariateGaussian 0 1))) =
        (∫ x : EuclideanSpace ℝ (Fin n),
            cexp (⟪x, Real.sqrt lam • t⟫ * I) ∂multivariateGaussian 0 1) *
          (∫ z : EuclideanSpace ℝ (Fin n),
            cexp (⟪z, t⟫ * I) ∂multivariateGaussian 0 1) := by
    have hsplit :
        (fun xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          cexp (⟪Real.sqrt lam • xz.1 + xz.2, t⟫ * I)) =
        fun xz ↦
          cexp (⟪xz.1, Real.sqrt lam • t⟫ * I) * cexp (⟪xz.2, t⟫ * I) := by
      ext xz
      rw [inner_add_left, real_inner_smul_left, ← real_inner_smul_right, ofReal_add, add_mul,
        Complex.exp_add]
    rw [hsplit]
    exact integral_prod_mul
      (fun x ↦ cexp (⟪x, Real.sqrt lam • t⟫ * I))
      (fun z ↦ cexp (⟪z, t⟫ * I))
  dsimp only [Function.comp_def]
  rw [hprod, ← charFun_apply, ← charFun_apply, multivariateGaussian_zero_one,
    charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, ofReal_zero, zero_mul, zero_sub, norm_smul, Real.norm_eq_abs,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : t.ofLp ⬝ᵥ t.ofLp = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [hdot, ← ofReal_pow, mul_pow, sq_abs, hsq]
  push_cast
  ring

/-- For `0 ≤ lam`, `gamObsMeasure (multivariateGaussian 0 1) lam` is
`multivariateGaussian 0 ((lam + 1) • 1)`. -/
theorem gamObsMeasure_multivariateGaussian_zero_one_of_nonneg (n : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    gamObsMeasure (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) lam =
      multivariateGaussian 0 ((lam + 1) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [gamObsMeasure_multivariateGaussian_zero_one, max_eq_left hlam]

/-- Symmetry of the overlap inner-product law under swapping the two independent draws. -/
theorem gamOverlapMeasure_symm (P₀ : Measure (EuclideanSpace ℝ (Fin n))) :
    (P₀.prod P₀).map (fun x ↦ @inner ℝ _ _ x.2 x.1) = gamOverlapMeasure P₀ := by
  rw [gamOverlapMeasure_def]
  congr 1
  ext x
  exact real_inner_comm x.1 x.2

/-- Pushing the swapped product measure `(P₀.prod P₀).map Prod.swap` forward by the inner product
equals `gamOverlapMeasure P₀`. -/
theorem gamOverlapMeasure_map_swap (P₀ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite P₀] :
    ((P₀.prod P₀).map Prod.swap).map (fun x ↦ @inner ℝ _ _ x.1 x.2) = gamOverlapMeasure P₀ := by
  rw [Measure.prod_swap, gamOverlapMeasure_def]

/-- Fubini evaluation of integrals against `gamOverlapMeasure P₀`. -/
theorem integral_gamOverlapMeasure [SFinite P₀] {f : ℝ → E}
    (hf : Integrable f (gamOverlapMeasure P₀)) :
    ∫ r, f r ∂gamOverlapMeasure P₀ =
      ∫ x₁, (∫ x₂, f (@inner ℝ _ _ x₁ x₂) ∂P₀) ∂P₀ := by
  rw [gamOverlapMeasure_def] at hf ⊢
  have hf_comp : Integrable (fun x ↦ f (@inner ℝ _ _ x.1 x.2)) (P₀.prod P₀) :=
    hf.comp_measurable (by fun_prop)
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable, integral_prod _ hf_comp]

/-- Swapped Fubini order for integrals against `gamOverlapMeasure P₀`. -/
theorem integral_gamOverlapMeasure_symm [SFinite P₀] {f : ℝ → E}
    (hf : Integrable f (gamOverlapMeasure P₀)) :
    ∫ r, f r ∂gamOverlapMeasure P₀ =
      ∫ x₂, (∫ x₁, f (@inner ℝ _ _ x₁ x₂) ∂P₀) ∂P₀ := by
  rw [gamOverlapMeasure_def] at hf ⊢
  have hf_comp : Integrable (fun x ↦ f (@inner ℝ _ _ x.1 x.2)) (P₀.prod P₀) :=
    hf.comp_measurable (by fun_prop)
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable, integral_prod_symm _ hf_comp]

/-- If the prior `P₀` is invariant under negation, then the overlap distribution
`gamOverlapMeasure P₀` is invariant under negation as well. -/
theorem gamOverlapMeasure_map_neg (P₀ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite P₀]
    (hsym : P₀.map Neg.neg = P₀) :
    (gamOverlapMeasure P₀).map Neg.neg = gamOverlapMeasure P₀ := by
  rw [gamOverlapMeasure_def, Measure.map_map measurable_neg (by fun_prop)]
  have hmap :
      (P₀.prod P₀).map (Neg.neg ∘ fun x ↦ @inner ℝ _ _ x.1 x.2) =
        ((P₀.prod P₀).map (Prod.map Neg.neg id)).map (fun x ↦ @inner ℝ _ _ x.1 x.2) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext x
    simp [inner_neg_left]
  rw [hmap, ← Measure.map_prod_map P₀ P₀ measurable_neg measurable_id, Measure.map_id, hsym]

end IntegrationAndSymmetry

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

private lemma memLp_coord_zero_multivariateGaussian :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  have hproj : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) =
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) ∘ id := by
    ext x
    rfl
  rw [hproj]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp_memLp' IsGaussian.memLp_two_id

/-- Positive witness in dimension `1` at `lam = 1` with prior `P₀ = multivariateGaussian 0 1`:
there exists a genuine realization `(Ω, μ, X, Y, Z)` satisfying `IsGaussianAdditiveModel`,
having nontrivial observation law `μ.map Y = multivariateGaussian 0 ((2 : ℝ) • 1)`,
signal-observation covariance `cov[fun ω ↦ X ω 0, fun ω ↦ Y ω 0; μ] = 1`, and observation
coordinate variance `Var[fun ω ↦ Y ω 0; μ] = 2`. -/
theorem exists_nontrivial_gaussianAdditiveModel :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (X Y Z : Ω → EuclideanSpace ℝ (Fin 1)),
      IsGaussianAdditiveModel μ X Y Z (multivariateGaussian 0 1) 1 ∧
        μ.map Y = multivariateGaussian 0 ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
        cov[fun ω ↦ X ω 0, fun ω ↦ Y ω 0; μ] = 1 ∧
        Var[fun ω ↦ Y ω 0; μ] = 2 := by
  let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
  let Ω := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let μ : Measure Ω := P₀.prod P₀
  let X : Ω → EuclideanSpace ℝ (Fin 1) := Prod.fst
  let Z : Ω → EuclideanSpace ℝ (Fin 1) := Prod.snd
  let Y : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ Real.sqrt 1 • X ω + Z ω
  have hmodel : IsGaussianAdditiveModel μ X Y Z P₀ 1 := by
    rw [isGaussianAdditiveModel_iff]
    refine ⟨inferInstance, measurable_fst, measurable_snd, ?_, ?_, ?_, rfl⟩
    · dsimp only [μ, X]
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    · dsimp only [μ, Z, P₀]
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    · exact indepFun_prod measurable_id measurable_id
  have hY_law : μ.map Y = multivariateGaussian 0 ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hmodel.map_snd_eq_gamObsMeasure,
      gamObsMeasure_multivariateGaussian_zero_one_of_nonneg 1 zero_le_one]
    norm_num
  have hmemX : MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 2 P₀ :=
    memLp_coord_zero_multivariateGaussian
  have hX1 : MemLp (fun ω : Ω ↦ X ω 0) 2 μ := hmemX.comp_fst P₀
  have hZ1 : MemLp (fun ω : Ω ↦ Z ω 0) 2 μ := hmemX.comp_snd P₀
  have hY_coord : (fun ω : Ω ↦ Y ω 0) = (fun ω ↦ X ω 0) + (fun ω ↦ Z ω 0) := by
    ext ω
    simp [Y]
  have hcov_indep : cov[fun ω : Ω ↦ X ω 0, fun ω : Ω ↦ Z ω 0; μ] = 0 :=
    covariance_fst_snd_prod hmemX hmemX
  have hvarX : Var[fun ω : Ω ↦ X ω 0; μ] = 1 := by
    change Var[(fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘ Prod.fst; P₀.prod P₀] = 1
    rw [← variance_map (by fun_prop) measurable_fst.aemeasurable, Measure.map_fst_prod,
      measure_univ, one_smul]
    simpa using variance_eval_multivariateGaussian Matrix.PosSemidef.one (0 : Fin 1)
  have hvarZ : Var[fun ω : Ω ↦ Z ω 0; μ] = 1 := by
    change Var[(fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘ Prod.snd; P₀.prod P₀] = 1
    rw [← variance_map (by fun_prop) measurable_snd.aemeasurable, Measure.map_snd_prod,
      measure_univ, one_smul]
    simpa using variance_eval_multivariateGaussian Matrix.PosSemidef.one (0 : Fin 1)
  have hcov : cov[fun ω : Ω ↦ X ω 0, fun ω : Ω ↦ Y ω 0; μ] = 1 := by
    rw [hY_coord, covariance_add_right hX1 hX1 hZ1, hcov_indep, add_zero, covariance_self]
    · exact hvarX
    · exact hX1.aemeasurable
  have hvarY : Var[fun ω : Ω ↦ Y ω 0; μ] = 2 := by
    rw [hY_coord, ← covariance_self (hX1.add hZ1).aemeasurable]
    rw [covariance_add_left hX1 hZ1 (hX1.add hZ1),
      covariance_add_right hX1 hX1 hZ1, covariance_add_right hZ1 hX1 hZ1,
      covariance_comm (fun ω : Ω ↦ Z ω 0) (fun ω : Ω ↦ X ω 0), hcov_indep,
      covariance_self hX1.aemeasurable, covariance_self hZ1.aemeasurable, hvarX, hvarZ]
    norm_num
  exact ⟨Ω, inferInstance, μ, X, Y, Z, hmodel, hY_law, hcov, hvarY⟩

/-- Negative witness: a dependent self-noise pair `Z = X` with `X` distributed as
`multivariateGaussian 0 1` in dimension `1` cannot satisfy `IsGaussianAdditiveModel` for any
`μ`, `Y`, or `lam`, because self-independence `IndepFun X X μ` forces every measurable event to
have probability `0` or `1`. -/
theorem not_isGaussianAdditiveModel_self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : μ.map X = multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) (lam : ℝ) :
    ¬ IsGaussianAdditiveModel μ X Y X (multivariateGaussian 0 1) lam := by
  intro hmodel
  have := hmodel.isProbabilityMeasure
  let s : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0}
  let t : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 < 0}
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by fun_prop
  have hs_open : IsOpen s := isOpen_lt continuous_const hcoord
  have ht_open : IsOpen t := isOpen_lt hcoord continuous_const
  have hs_meas : MeasurableSet s := hs_open.measurableSet
  have hindep_eq :
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s =
        multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s *
          multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s := by
    have hmul := hmodel.indepFun.measure_inter_preimage_eq_mul s s hs_meas hs_meas
    rw [Set.inter_self, ← Measure.map_apply hmodel.measurable_X hs_meas, hX] at hmul
    exact hmul
  have hsupp : (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).support = Set.univ := by
    rw [multivariateGaussian_zero_one]
    exact TauCeti.Probability.support_stdGaussian (EuclideanSpace ℝ (Fin 1))
  let xPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let xNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -1)
  have hs_pos : 0 < multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s :=
    (Measure.mem_support_iff_forall xPos).mp (by rw [hsupp]; exact Set.mem_univ _) s
      (hs_open.mem_nhds (by simp [xPos, s]))
  have ht_pos : 0 < multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) t :=
    (Measure.mem_support_iff_forall xNeg).mp (by rw [hsupp]; exact Set.mem_univ _) t
      (ht_open.mem_nhds (by simp [xNeg, t]))
  have hdisj : Disjoint s t := Set.disjoint_left.mpr fun x hxs hxt ↦ by
    simp only [s, t, Set.mem_ofPred_eq] at hxs hxt
    exact lt_asymm hxs hxt
  have hsum_le :
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s +
          multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) t ≤ 1 := by
    rw [← measure_union hdisj ht_open.measurableSet]
    exact (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ)
  have hs_lt_one : multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s < 1 := by
    by_contra hge
    rw [not_lt] at hge
    have hsum_gt :
        1 < multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s +
          multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) t :=
      (ENNReal.lt_add_right ENNReal.one_ne_top ht_pos.ne').trans_le (add_le_add hge le_rfl)
    exact not_lt_of_ge hsum_le hsum_gt
  have hp_real :
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s).toReal =
        (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s).toReal *
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s).toReal := by
    conv_lhs => rw [hindep_eq]
    rw [ENNReal.toReal_mul]
  have hp_pos : 0 < (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s).toReal :=
    ENNReal.toReal_pos hs_pos.ne' (measure_ne_top _ _)
  have hp_lt_one : (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s).toReal < 1 := by
    have h := ENNReal.toReal_strict_mono ENNReal.one_ne_top hs_lt_one
    simpa using h
  nlinarith

/-- Concrete dimension-`1` negative witness on the canonical Gaussian space
`EuclideanSpace ℝ (Fin 1)` with `X = Z = id`. -/
theorem exists_dependent_not_isGaussianAdditiveModel :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (X Y : Ω → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure μ ∧ Measurable X ∧ μ.map X = multivariateGaussian 0 1 ∧
        Y = (fun ω ↦ Real.sqrt 1 • X ω + X ω) ∧
        ¬ IsGaussianAdditiveModel μ X Y X (multivariateGaussian 0 1) 1 := by
  refine ⟨EuclideanSpace ℝ (Fin 1), inferInstance, multivariateGaussian 0 1, id,
    fun x ↦ Real.sqrt 1 • x + x, inferInstance, measurable_id, Measure.map_id, rfl, ?_⟩
  exact not_isGaussianAdditiveModel_self Measure.map_id 1

end Witnesses

end ProbabilityTheory
