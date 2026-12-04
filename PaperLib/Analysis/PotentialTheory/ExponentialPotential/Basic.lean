module

public import PaperLib.Analysis.Fourier.MaternKernel
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Exponential Potential, Energy, Equilibrium Measures, and Maximum Diversity

General potential theory for the exponential (Matérn-$1/2$) kernel $K(x, y) = e^{-\|x - y\|}$ on
normed and finite-dimensional real inner product spaces: potential, energy, minimum energy,
maximum diversity (magnitude capacity), equilibrium measures, regularity and weak continuity,
strict positive definiteness, existence, uniqueness, variational characterizations, subsets,
scaling, isometry invariance, radial disintegration, discrete $h$-net bounds, and witnesses.

## Main declarations

* `expPotential`, `expPotentialScaled`, `expEnergyBilin`, `expEnergy`, `expEnergyScaled`,
  `minExpEnergy`, `maxDiversity`, `IsEquilibriumMeasure`, `radialLiftMeasure`.
* `lipschitzWith_expPotential`, `continuous_expPotential`, `expEnergyBilin_symm`,
  `continuous_expPotential_probabilityMeasure`, `continuous_expEnergy_probabilityMeasure_subtype`,
  `continuous_expEnergy_probabilityMeasure`.
* `expEnergyBilin_eq_integral_charFun`, `expEnergy_sub_eq_integral_charFun`,
  `expEnergy_sub_nonneg`, `expEnergy_sub_eq_zero_iff`, `expEnergy_strictConvex_combo`.
* `exists_isEquilibriumMeasure`, `isEquilibriumMeasure_unique`, `existsUnique_isEquilibriumMeasure`,
  `isEquilibriumMeasure_iff_forall_le_expPotential`, `expPotential_eq_expEnergy_on_support`,
  `isEquilibriumMeasure_iff_exists_const`, `eq_expEnergy_of_equilibrium_const`.
* `isEquilibriumMeasure_of_subset`, `maxDiversity_eq_of_subset`, `minExpEnergy_smul_eq`,
  `maxDiversity_smul_eq`, `map_isometryEquiv_eq_of_isEquilibriumMeasure`,
  `eq_radialLiftMeasure_of_linearIsometryEquiv_invariant`,
  `isEquilibriumMeasure_closedBall_eq_radialLiftMeasure`,
  `expPotential_eq_expEnergy_of_mem_support_map_norm`.
* `maxDiversity_le_exp_mul_maxDiversity_of_net`, `isEquilibriumMeasure_singleton`,
  `isEquilibriumMeasure_pair`, `not_isEquilibriumMeasure_pair_dirac`.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972
  (DOI: `10.1007/978-3-642-65183-0`).
* E. B. Saff and V. Totik, *Logarithmic Potentials with External Fields*, Springer, 1997
  (DOI: `10.1007/978-3-662-03329-6`).
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2004
  (DOI: `10.1017/cbo9780511617539`).
* I. J. Schoenberg, *Metric Spaces and Completely Monotone Functions*, Ann. of Math. 39 (1938),
  811–841 (DOI: `10.2307/1968466`).
* A. Alfonsi and A. Schied, *Capacitary Measures for Completely Monotone Kernels via Singular
  Control*, SIAM J. Control Optim. 51 (2013), 1758–1780 (DOI: `10.1137/120862223`).
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace PaperLib.ExponentialPotential

/-! ### Core definitions and basic evaluation API -/

section CoreDefs

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The **exponential (Matérn-1/2) potential** `U_μ(x) = ∫ y, exp (-‖x - y‖) ∂μ`. -/
def expPotential (μ : Measure E) (x : E) : ℝ := ∫ y, Real.exp (-‖x - y‖) ∂μ

theorem expPotential_def (μ : Measure E) (x : E) :
    expPotential μ x = ∫ y, Real.exp (-‖x - y‖) ∂μ := by rfl

/-- The **scaled exponential potential** `U_{t, μ}(x) = ∫ y, exp (-t * ‖x - y‖) ∂μ`. -/
def expPotentialScaled (t : ℝ) (μ : Measure E) (x : E) : ℝ := ∫ y, Real.exp (-t * ‖x - y‖) ∂μ

theorem expPotentialScaled_def (t : ℝ) (μ : Measure E) (x : E) :
    expPotentialScaled t μ x = ∫ y, Real.exp (-t * ‖x - y‖) ∂μ := by rfl

@[simp, grind =] theorem expPotentialScaled_one (μ : Measure E) (x : E) :
    expPotentialScaled 1 μ x = expPotential μ x := by
  simp [expPotentialScaled_def, expPotential_def]

@[simp, grind =] theorem expPotential_zero (x : E) :
    expPotential (0 : Measure E) x = 0 := by simp [expPotential_def]

@[simp, grind =] theorem expPotentialScaled_zero (t : ℝ) (x : E) :
    expPotentialScaled t (0 : Measure E) x = 0 := by simp [expPotentialScaled_def]

/-- The **bilinear exponential energy** `I(μ, ν) = ∫ x, expPotential ν x ∂μ`. -/
def expEnergyBilin (μ ν : Measure E) : ℝ := ∫ x, expPotential ν x ∂μ

theorem expEnergyBilin_def (μ ν : Measure E) :
    expEnergyBilin μ ν = ∫ x, expPotential ν x ∂μ := by rfl

/-- The **quadratic exponential energy** `I(μ) = I(μ, μ)`. -/
def expEnergy (μ : Measure E) : ℝ := expEnergyBilin μ μ

theorem expEnergy_def (μ : Measure E) : expEnergy μ = expEnergyBilin μ μ := by rfl

/-- The **scaled quadratic exponential energy** `I_t(μ) = ∫ x, expPotentialScaled t μ x ∂μ`. -/
def expEnergyScaled (t : ℝ) (μ : Measure E) : ℝ := ∫ x, expPotentialScaled t μ x ∂μ

theorem expEnergyScaled_def (t : ℝ) (μ : Measure E) :
    expEnergyScaled t μ = ∫ x, expPotentialScaled t μ x ∂μ := by rfl

@[simp, grind =] theorem expEnergyScaled_one (μ : Measure E) : expEnergyScaled 1 μ = expEnergy μ :=
  by simp [expEnergyScaled_def, expEnergy_def, expEnergyBilin_def]

@[simp, grind =] theorem expEnergyBilin_zero_left (ν : Measure E) :
    expEnergyBilin (0 : Measure E) ν = 0 := by simp [expEnergyBilin_def]

@[simp, grind =] theorem expEnergyBilin_zero_right (μ : Measure E) :
    expEnergyBilin μ (0 : Measure E) = 0 := by simp [expEnergyBilin_def]

@[simp, grind =] theorem expEnergy_zero : expEnergy (0 : Measure E) = 0 := by simp [expEnergy_def]

/-- The **minimum exponential energy** over probability measures supported on `K : Set E`. -/
def minExpEnergy (K : Set E) : ℝ :=
  sInf {I : ℝ | ∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ I = expEnergy μ}

theorem minExpEnergy_def (K : Set E) : minExpEnergy K =
    sInf {I : ℝ | ∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ I = expEnergy μ} := by rfl

/-- The **maximum diversity** (magnitude capacity) `D_max(K) = (minExpEnergy K)⁻¹`. -/
def maxDiversity (K : Set E) : ℝ := (minExpEnergy K)⁻¹

theorem maxDiversity_def (K : Set E) : maxDiversity K = (minExpEnergy K)⁻¹ := by rfl

/-- A measure `μ` is an **equilibrium probability measure** for the exponential kernel on
`K : Set E` if it is a probability measure with `μ Kᶜ = 0` minimizing `expEnergy`. -/
def IsEquilibriumMeasure (K : Set E) (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
    ∀ ν : Measure E, IsProbabilityMeasure ν → ν Kᶜ = 0 → expEnergy μ ≤ expEnergy ν

theorem isEquilibriumMeasure_iff (K : Set E) (μ : Measure E) : IsEquilibriumMeasure K μ ↔
    IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
      ∀ ν : Measure E, IsProbabilityMeasure ν → ν Kᶜ = 0 → expEnergy μ ≤ expEnergy ν := by rfl

theorem expPotential_nonneg (μ : Measure E) (x : E) : 0 ≤ expPotential μ x :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

theorem expEnergyBilin_nonneg (μ ν : Measure E) : 0 ≤ expEnergyBilin μ ν :=
  integral_nonneg fun x ↦ expPotential_nonneg ν x

theorem expEnergy_nonneg (μ : Measure E) : 0 ≤ expEnergy μ := expEnergyBilin_nonneg μ μ

theorem expPotential_smul (c : ℝ≥0∞) (μ : Measure E) (x : E) :
    expPotential (c • μ) x = c.toReal * expPotential μ x := by
  simp [expPotential_def, integral_smul_measure]

theorem expEnergyBilin_smul_left (c : ℝ≥0∞) (μ ν : Measure E) :
    expEnergyBilin (c • μ) ν = c.toReal * expEnergyBilin μ ν := by
  simp [expEnergyBilin_def, integral_smul_measure]

theorem expEnergyBilin_smul_right (c : ℝ≥0∞) (μ ν : Measure E) :
    expEnergyBilin μ (c • ν) = c.toReal * expEnergyBilin μ ν := by
  simp [expEnergyBilin_def, expPotential_smul, integral_const_mul]

/-- First-variation algebraic identity:
`I(ν) - I(μ) = (I(ν, ν) - 2 I(ν, μ) + I(μ, μ)) + 2 (I(ν, μ) - I(μ))`. -/
theorem expEnergy_sub_eq (μ ν : Measure E) :
    expEnergy ν - expEnergy μ =
      (expEnergyBilin ν ν - 2 * expEnergyBilin ν μ + expEnergyBilin μ μ) +
        2 * (expEnergyBilin ν μ - expEnergy μ) := by rw [expEnergy_def, expEnergy_def]; ring

private lemma bddBelow_energySet (K : Set E) :
    BddBelow {I : ℝ | ∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧ I = expEnergy μ} :=
  ⟨0, by rintro _ ⟨ν, _, _, rfl⟩; exact expEnergy_nonneg ν⟩

/-- If `μ` is an equilibrium measure on `K`, then `minExpEnergy K = expEnergy μ`. -/
theorem minExpEnergy_eq_of_isEquilibriumMeasure {K : Set E} {μ : Measure E}
    (hμ : IsEquilibriumMeasure K μ) : minExpEnergy K = expEnergy μ := by
  rw [minExpEnergy_def]
  exact le_antisymm (csInf_le (bddBelow_energySet K) ⟨μ, hμ.1, hμ.2.1, rfl⟩)
    (le_csInf ⟨expEnergy μ, μ, hμ.1, hμ.2.1, rfl⟩ fun _ ⟨ν, hν, hνK, h⟩ ↦ h ▸ hμ.2.2 ν hν hνK)

/-- If `μ` is an equilibrium measure on `K`, then `maxDiversity K = (expEnergy μ)⁻¹`. -/
theorem maxDiversity_eq_of_isEquilibriumMeasure {K : Set E} {μ : Measure E}
    (hμ : IsEquilibriumMeasure K μ) : maxDiversity K = (expEnergy μ)⁻¹ := by
  rw [maxDiversity_def, minExpEnergy_eq_of_isEquilibriumMeasure hμ]

/-- **Subset invariance**: if `μ` is an equilibrium measure on `K` and `K' ⊆ K` satisfies
`μ K'ᶜ = 0`, then `μ` is also an equilibrium measure on `K'`. -/
theorem isEquilibriumMeasure_of_subset {K K' : Set E} {μ : Measure E}
    (hμ : IsEquilibriumMeasure K μ) (hsub : K' ⊆ K) (hμK' : μ K'ᶜ = 0) :
    IsEquilibriumMeasure K' μ :=
  ⟨hμ.1, hμK', fun ν hν hνK' ↦
    hμ.2.2 ν hν (measure_mono_null (Set.compl_subset_compl.mpr hsub) hνK')⟩

/-- Subset invariance of `minExpEnergy`. -/
theorem minExpEnergy_eq_of_subset {K K' : Set E} {μ : Measure E}
    (hμ : IsEquilibriumMeasure K μ) (hsub : K' ⊆ K) (hμK' : μ K'ᶜ = 0) :
    minExpEnergy K' = minExpEnergy K := by
  rw [minExpEnergy_eq_of_isEquilibriumMeasure (isEquilibriumMeasure_of_subset hμ hsub hμK'),
    minExpEnergy_eq_of_isEquilibriumMeasure hμ]

/-- Subset invariance of `maxDiversity`. -/
theorem maxDiversity_eq_of_subset {K K' : Set E} {μ : Measure E}
    (hμ : IsEquilibriumMeasure K μ) (hsub : K' ⊆ K) (hμK' : μ K'ᶜ = 0) :
    maxDiversity K' = maxDiversity K := by
  rw [maxDiversity_def, maxDiversity_def, minExpEnergy_eq_of_subset hμ hsub hμK']

/-- Subset invariance in terms of topological support: `μ.support ⊆ K' ⊆ K` implies
`IsEquilibriumMeasure K' μ`. -/
theorem isEquilibriumMeasure_of_support_subset [HereditarilyLindelofSpace E]
    {K K' : Set E} {μ : Measure E} (hμ : IsEquilibriumMeasure K μ)
    (hsupp : μ.support ⊆ K') (hsub : K' ⊆ K) : IsEquilibriumMeasure K' μ :=
  isEquilibriumMeasure_of_subset hμ hsub
    (measure_mono_null (Set.compl_subset_compl.mpr hsupp) Measure.measure_compl_support)

end CoreDefs

section RadialLiftDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **radial lift** of a Borel measure `ν` on `ℝ` to `E`: pushforward of
`ν.prod (TauCeti.Probability.uniformSphereMeasure E)` along `(r, u) ↦ r • (u : E)`. -/
def radialLiftMeasure (ν : Measure ℝ) : Measure E :=
  (ν.prod (TauCeti.Probability.uniformSphereMeasure E)).map
    fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)

theorem radialLiftMeasure_def (ν : Measure ℝ) : radialLiftMeasure (E := E) ν =
    (ν.prod (TauCeti.Probability.uniformSphereMeasure E)).map
      fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E) := by rfl

/-- The radial lift of a finite Borel measure on `ℝ` is a finite measure on `E`. -/
instance isFiniteMeasure_radialLiftMeasure (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (radialLiftMeasure (E := E) ν) := by
  rw [radialLiftMeasure_def]; exact Measure.isFiniteMeasure_map _ _

/-- In positive dimension, the radial lift of a probability measure on `ℝ` is a probability
measure on `E`. -/
instance isProbabilityMeasure_radialLiftMeasure [Nontrivial E] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (radialLiftMeasure (E := E) ν) := by
  rw [radialLiftMeasure_def]; infer_instance

/-- Integration against `radialLiftMeasure ν` reduces to iterated integration over radius and the
uniform sphere measure. -/
theorem integral_radialLiftMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν : Measure ℝ} [SFinite ν] {f : E → F}
    (hf : Integrable (fun p : ℝ × sphere (0 : E) 1 ↦ f (p.1 • (p.2 : E)))
      (ν.prod (TauCeti.Probability.uniformSphereMeasure E)))
    (hfm : AEStronglyMeasurable f (radialLiftMeasure (E := E) ν)) :
    ∫ x, f x ∂radialLiftMeasure (E := E) ν =
      ∫ r, (∫ u : sphere (0 : E) 1, f (r • (u : E))
        ∂TauCeti.Probability.uniformSphereMeasure E) ∂ν := by
  have hφ : Measurable (fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) :=
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable
  rw [radialLiftMeasure_def, integral_map hφ.aemeasurable hfm]; exact integral_prod _ hf

/-- Every radial lift measure is invariant under every linear isometry `T : E ≃ₗᵢ[ℝ] E`. -/
theorem map_linearIsometryEquiv_radialLiftMeasure (T : E ≃ₗᵢ[ℝ] E) (ν : Measure ℝ) :
    (radialLiftMeasure (E := E) ν).map T = radialLiftMeasure (E := E) ν := by
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map T fun x hx ↦ by simpa using hx
  let φ : ℝ × sphere (0 : E) 1 → E := fun p ↦ p.1 • (p.2 : E)
  have hφ : Measurable φ :=
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable
  have hg : Measurable g := T.continuous.measurable.subtype_map _
  rw [radialLiftMeasure_def, Measure.map_map T.continuous.measurable hφ,
    show T ∘ φ = φ ∘ Prod.map id g by ext ⟨r, u⟩; simp [φ, g],
    ← Measure.map_map hφ (measurable_id.prodMap hg),
    ← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id, T.map_uniformSphereMeasure]

end RadialLiftDef

/-! ### Regularity, boundedness, bilinearity, symmetry, and weak continuity -/

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

private lemma dirac_compl_eq_zero {K : Set E} {x : E} (hx : x ∈ K) :
    Measure.dirac x Kᶜ = 0 :=
  measure_mono_null (s := Kᶜ) (t := {x}ᶜ) (fun _ hy hyeq ↦ hy (hyeq ▸ hx))
    (by rw [Measure.dirac_apply' x (measurableSet_singleton x).compl]; simp)

omit [NormedAddCommGroup E] [BorelSpace E] in
private lemma isFiniteMeasure_ofReal_smul (c : ℝ) (μ : Measure E) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

omit [NormedAddCommGroup E] [BorelSpace E] in
private lemma isProbabilityMeasure_convex_combo {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν) :=
  ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0, sub_add_cancel, ENNReal.ofReal_one]⟩

private def bcfOfRange01 (f : E → ℝ) (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : BoundedContinuousFunction E ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ 1 fun x y ↦ by
    change |f x - f y| ≤ 1; rw [abs_le]; constructor <;> linarith [h0 x, h0 y, h1 x, h1 y]

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hle : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    intro u v hu huv
    have h1 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by linarith [Real.add_one_le_exp (-(v - u))]
    have h4 : 0 ≤ 1 - Real.exp (-(v - u)) := by
      linarith [Real.exp_le_one_iff.mpr (show -(v - u) ≤ 0 by linarith)]
    rw [show Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
    exact (mul_le_of_le_one_left h4 (Real.exp_le_one_iff.mpr (by linarith))).trans (by linarith)
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]; exact hle ha hab
  · rw [abs_sub_comm, abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
      abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]; exact hle hb hba

@[simp, grind =] theorem expPotential_dirac (y x : E) :
    expPotential (Measure.dirac y) x = Real.exp (-‖x - y‖) := by
  rw [expPotential_def, integral_dirac]

@[simp, grind =] theorem expPotentialScaled_dirac (t : ℝ) (y x : E) :
    expPotentialScaled t (Measure.dirac y) x = Real.exp (-t * ‖x - y‖) := by
  rw [expPotentialScaled_def, integral_dirac]

@[simp, grind =] theorem expEnergyBilin_dirac (x y : E) :
    expEnergyBilin (Measure.dirac x) (Measure.dirac y) = Real.exp (-‖x - y‖) := by
  rw [expEnergyBilin_def, integral_dirac, expPotential_dirac]

@[simp, grind =] theorem expEnergy_dirac (x : E) : expEnergy (Measure.dirac x) = 1 := by
  simp [expEnergy_def]

private lemma integrable_exp_neg_norm_sub (μ : Measure E) [IsFiniteMeasure μ] (x : E) :
    Integrable (fun y ↦ Real.exp (-‖x - y‖)) μ :=
  Integrable.of_bound
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).norm.neg).aestronglyMeasurable 1
    (.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _)))

/-- Additivity of `expPotential` in the measure. -/
theorem expPotential_add (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (x : E) :
    expPotential (μ + ν) x = expPotential μ x + expPotential ν x :=
  integral_add_measure (integrable_exp_neg_norm_sub μ x) (integrable_exp_neg_norm_sub ν x)

/-- Upper bound `expPotential μ x ≤ μ.real Set.univ`. -/
theorem expPotential_le_measureReal_univ (μ : Measure E) [IsFiniteMeasure μ] (x : E) :
    expPotential μ x ≤ μ.real Set.univ :=
  (integral_mono (integrable_exp_neg_norm_sub μ x) (integrable_const 1) fun _ ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _))).trans_eq (by simp)

/-- For a probability measure `μ`, `expPotential μ x ≤ 1`. -/
theorem expPotential_le_one (μ : Measure E) [IsProbabilityMeasure μ] (x : E) :
    expPotential μ x ≤ 1 := by simpa using expPotential_le_measureReal_univ μ x

/-- Strict positivity of `expPotential μ` everywhere on `E` for nonzero finite `μ`. -/
theorem expPotential_pos (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ ≠ 0) (x : E) :
    0 < expPotential μ x := by
  rw [expPotential_def, integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_norm_sub μ x),
    show Function.support (fun y : E ↦ Real.exp (-‖x - y‖)) = Set.univ from
      Set.eq_univ_iff_forall.mpr fun _ ↦ (Real.exp_pos _).ne']
  exact Measure.measure_univ_pos.mpr hμ

/-- Pointwise Lipschitz bound
`|expPotential μ x₁ - expPotential μ x₂| ≤ μ.real Set.univ * ‖x₁ - x₂‖`. -/
theorem abs_expPotential_sub_le (μ : Measure E) [IsFiniteMeasure μ] (x₁ x₂ : E) :
    |expPotential μ x₁ - expPotential μ x₂| ≤ μ.real Set.univ * ‖x₁ - x₂‖ := by
  rw [expPotential_def, expPotential_def,
    ← integral_sub (integrable_exp_neg_norm_sub μ x₁) (integrable_exp_neg_norm_sub μ x₂)]
  calc |∫ y, (Real.exp (-‖x₁ - y‖) - Real.exp (-‖x₂ - y‖)) ∂μ|
      ≤ ∫ y, |Real.exp (-‖x₁ - y‖) - Real.exp (-‖x₂ - y‖)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _y : E, ‖x₁ - x₂‖ ∂μ :=
        integral_mono ((integrable_exp_neg_norm_sub μ x₁).sub
          (integrable_exp_neg_norm_sub μ x₂)).abs (integrable_const _) fun y ↦
          (abs_exp_neg_sub_exp_neg_le (norm_nonneg _) (norm_nonneg _)).trans
            (by simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x₁ - y) (x₂ - y))
    _ = μ.real Set.univ * ‖x₁ - x₂‖ := by simp [mul_comm]

/-- For every finite Borel measure `μ`, `expPotential μ` is `(μ univ).toNNReal`-Lipschitz. -/
theorem lipschitzWith_expPotential (μ : Measure E) [IsFiniteMeasure μ] :
    LipschitzWith (μ Set.univ).toNNReal (expPotential μ) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    simpa [Real.dist_eq, dist_eq_norm, Measure.real, ENNReal.toReal] using
      abs_expPotential_sub_le μ x₁ x₂

/-- For every finite Borel measure `μ`, `expPotential μ` is continuous on `E`. -/
theorem continuous_expPotential (μ : Measure E) [IsFiniteMeasure μ] :
    Continuous (expPotential μ) := (lipschitzWith_expPotential μ).continuous

/-- For any two finite Borel measures `μ, ν`, `expPotential ν` is `μ`-integrable. -/
theorem integrable_expPotential (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (expPotential ν) μ :=
  Integrable.of_bound (continuous_expPotential ν).aestronglyMeasurable (ν.real Set.univ)
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (expPotential_nonneg ν x)]
      exact expPotential_le_measureReal_univ ν x)

/-- Upper bound `expEnergyBilin μ ν ≤ μ.real Set.univ * ν.real Set.univ`. -/
theorem expEnergyBilin_le (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    expEnergyBilin μ ν ≤ μ.real Set.univ * ν.real Set.univ :=
  (integral_mono (integrable_expPotential μ ν) (integrable_const _)
    (expPotential_le_measureReal_univ ν)).trans_eq (by simp)

/-- For any probability measure `μ`, `expEnergy μ ≤ 1`. -/
theorem expEnergy_le_one (μ : Measure E) [IsProbabilityMeasure μ] : expEnergy μ ≤ 1 := by
  simpa [expEnergy_def] using expEnergyBilin_le μ μ

/-- Strict positivity of `expEnergy μ` for nonzero finite Borel `μ`. -/
theorem expEnergy_pos (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ ≠ 0) : 0 < expEnergy μ := by
  rw [expEnergy_def, expEnergyBilin_def,
    integral_pos_iff_support_of_nonneg (expPotential_nonneg μ) (integrable_expPotential μ μ),
    show Function.support (expPotential μ) = Set.univ from
      Set.eq_univ_iff_forall.mpr fun x ↦ (expPotential_pos μ hμ x).ne']
  exact Measure.measure_univ_pos.mpr hμ

/-- Left additivity of `expEnergyBilin`. -/
theorem expEnergyBilin_add_left (μ₁ μ₂ ν : Measure E)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν] :
    expEnergyBilin (μ₁ + μ₂) ν = expEnergyBilin μ₁ ν + expEnergyBilin μ₂ ν :=
  integral_add_measure (integrable_expPotential μ₁ ν) (integrable_expPotential μ₂ ν)

/-- Right additivity of `expEnergyBilin`. -/
theorem expEnergyBilin_add_right (μ ν₁ ν₂ : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    expEnergyBilin μ (ν₁ + ν₂) = expEnergyBilin μ ν₁ + expEnergyBilin μ ν₂ := by
  simp_rw [expEnergyBilin_def, expPotential_add]
  exact integral_add (integrable_expPotential μ ν₁) (integrable_expPotential μ ν₂)

/-- Symmetry of the bilinear exponential energy `I(μ, ν) = I(ν, μ)`. -/
theorem expEnergyBilin_symm [SecondCountableTopology E] (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : expEnergyBilin μ ν = expEnergyBilin ν μ := by
  have hint : Integrable (Function.uncurry fun x y : E ↦ Real.exp (-‖x - y‖)) (μ.prod ν) :=
    Integrable.of_bound (Real.continuous_exp.comp
      (continuous_fst.sub continuous_snd).norm.neg).aestronglyMeasurable 1 (.of_forall fun p ↦ by
        change |Real.exp (-‖p.1 - p.2‖)| ≤ 1
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _)))
  rw [expEnergyBilin_def, expEnergyBilin_def]; simp_rw [expPotential_def]
  rw [integral_integral_swap hint]
  exact integral_congr_ae (.of_forall fun y ↦
    integral_congr_ae (.of_forall fun x ↦ by simp only [norm_sub_rev]))

/-- Quadratic expansion of `expEnergy` on a convex combination of finite Borel measures. -/
theorem expEnergy_convex_combo [SecondCountableTopology E] (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    expEnergy (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν) =
      (1 - t) ^ 2 * expEnergy μ + 2 * t * (1 - t) * expEnergyBilin μ ν + t ^ 2 * expEnergy ν := by
  have := isFiniteMeasure_ofReal_smul (1 - t) μ
  have := isFiniteMeasure_ofReal_smul t ν
  rw [expEnergy_def, expEnergyBilin_add_left, expEnergyBilin_add_right, expEnergyBilin_add_right,
    expEnergyBilin_smul_left, expEnergyBilin_smul_right, expEnergyBilin_smul_left,
    expEnergyBilin_smul_right, expEnergyBilin_smul_left, expEnergyBilin_smul_right,
    expEnergyBilin_smul_left, expEnergyBilin_smul_right, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
    ENNReal.toReal_ofReal ht0, expEnergyBilin_symm ν μ, ← expEnergy_def μ, ← expEnergy_def ν]
  ring

/-- Weak continuity of `μ ↦ expPotential μ x` on `ProbabilityMeasure E`. -/
theorem continuous_expPotential_probabilityMeasure (x : E) :
    Continuous (fun μ : ProbabilityMeasure E ↦ expPotential (μ : Measure E) x) := by
  let f := bcfOfRange01 (fun y : E ↦ Real.exp (-‖x - y‖))
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).norm.neg)
    (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _)))
  simpa [expPotential_def, f, bcfOfRange01] using
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

private lemma eventually_uniform_expPotential_on_compact {K : Set E} (hK : IsCompact K)
    (μ : ProbabilityMeasure E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ν : ProbabilityMeasure E in 𝓝 μ, ∀ x ∈ K,
      |expPotential (ν : Measure E) x - expPotential (μ : Measure E) x| < ε := by
  obtain ⟨s, hscov⟩ := hK.elim_finite_subcover (fun c : E ↦ Metric.ball c (ε / 4))
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
  have hfin : ∀ᶠ ν : ProbabilityMeasure E in 𝓝 μ, ∀ c ∈ s,
      |expPotential (ν : Measure E) c - expPotential (μ : Measure E) c| < ε / 2 := by
    rw [Filter.eventually_all_finset]; intro c _
    filter_upwards [(continuous_expPotential_probabilityMeasure c).continuousAt
      (Metric.ball_mem_nhds _ (half_pos hε))] with ν hν using by
        simpa [Metric.mem_ball, Real.dist_eq] using hν
  filter_upwards [hfin] with ν hν x hxK
  obtain ⟨c, hcs, hxc⟩ := Set.mem_iUnion₂.mp (hscov hxK)
  have hxc_norm : ‖x - c‖ < ε / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hxc
  have h1 : |expPotential (ν : Measure E) x - expPotential (ν : Measure E) c| ≤ ‖x - c‖ := by
    simpa using abs_expPotential_sub_le (ν : Measure E) x c
  have h2 : |expPotential (μ : Measure E) c - expPotential (μ : Measure E) x| ≤ ‖x - c‖ := by
    simpa [norm_sub_rev] using abs_expPotential_sub_le (μ : Measure E) c x
  linarith [hν c hcs,
    abs_sub_le (expPotential (ν : Measure E) x) (expPotential (ν : Measure E) c)
      (expPotential (μ : Measure E) x),
    abs_sub_le (expPotential (ν : Measure E) c) (expPotential (μ : Measure E) c)
      (expPotential (μ : Measure E) x)]

private lemma expEnergy_sub_split (ν μ : Measure E) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    expEnergy ν - expEnergy μ = (∫ x, (expPotential ν x - expPotential μ x) ∂ν) +
      (∫ x, expPotential μ x ∂ν - ∫ x, expPotential μ x ∂μ) := by
  rw [expEnergy_def, expEnergy_def, expEnergyBilin_def, expEnergyBilin_def,
    integral_sub (integrable_expPotential ν ν) (integrable_expPotential ν μ)]; ring

private lemma eventually_integral_expPotential_near (μ₀ : ProbabilityMeasure E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ν : ProbabilityMeasure E in 𝓝 μ₀,
      |∫ x, expPotential (μ₀ : Measure E) x ∂(ν : Measure E) -
        ∫ x, expPotential (μ₀ : Measure E) x ∂(μ₀ : Measure E)| < δ := by
  let g := bcfOfRange01 (expPotential (μ₀ : Measure E)) (continuous_expPotential _)
    (expPotential_nonneg _) (expPotential_le_one _)
  filter_upwards [(ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousAt
    (Metric.ball_mem_nhds _ hδ)] with ν hν using by
      simpa [Metric.mem_ball, Real.dist_eq, g, bcfOfRange01] using hν

/-- Weak continuity of `expEnergy` on `ProbabilityMeasure K` for any compact `K : Set E`. -/
theorem continuous_expEnergy_probabilityMeasure_subtype {K : Set E} (hK : IsCompact K) :
    Continuous (fun μ : ProbabilityMeasure K ↦ expEnergy ((μ : Measure K).map Subtype.val)) := by
  rw [continuous_iff_continuousAt]; intro μ₀; rw [Metric.continuousAt_iff']; intro ε hε
  let ι : ProbabilityMeasure K → ProbabilityMeasure E := fun ν ↦ ν.map Subtype.val
  have hι : Continuous ι := ProbabilityMeasure.continuous_map continuous_subtype_val
  filter_upwards [
    hι.continuousAt (eventually_uniform_expPotential_on_compact hK (ι μ₀) (half_pos hε)),
    hι.continuousAt (eventually_integral_expPotential_near (ι μ₀) (half_pos hε))]
    with ν hν_unif hν_g
  change dist (expEnergy (ι ν : Measure E)) (expEnergy (ι μ₀ : Measure E)) < ε
  rw [Real.dist_eq, expEnergy_sub_split]
  have hae : ∀ᵐ x ∂(ι ν : Measure E), x ∈ K := mem_ae_iff.mpr <| by
    change ((ν : Measure K).map Subtype.val) Kᶜ = 0
    rw [Measure.map_apply continuous_subtype_val.measurable hK.isClosed.measurableSet.compl]; simp
  have hfirst : |∫ x, (expPotential (ι ν : Measure E) x - expPotential (ι μ₀ : Measure E) x)
      ∂(ι ν : Measure E)| ≤ ε / 2 :=
    (abs_integral_le_integral_abs).trans <|
      (integral_mono_ae ((integrable_expPotential _ _).sub (integrable_expPotential _ _)).abs
        (integrable_const _) (by filter_upwards [hae] with x hxK using (hν_unif x hxK).le)).trans_eq
        (by simp)
  have hsecond : |∫ x, expPotential (ι μ₀ : Measure E) x ∂(ι ν : Measure E) -
      ∫ x, expPotential (ι μ₀ : Measure E) x ∂(ι μ₀ : Measure E)| < ε / 2 := hν_g
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Weak continuity of `expEnergy` on `ProbabilityMeasure E` for every proper normed space `E`. -/
theorem continuous_expEnergy_probabilityMeasure [ProperSpace E] :
    Continuous (fun μ : ProbabilityMeasure E ↦ expEnergy (μ : Measure E)) := by
  rw [continuous_iff_continuousAt]; intro μ₀; rw [Metric.continuousAt_iff']; intro ε hε
  have htend : Tendsto (fun n : ℕ ↦ (μ₀ : Measure E) (closedBall (0 : E) n)) atTop
      (𝓝 ((μ₀ : Measure E) Set.univ)) := by
    rw [show Set.univ = ⋃ n : ℕ, closedBall (0 : E) n by ext x; simp]
    exact tendsto_measure_iUnion_atTop fun _ _ h ↦ closedBall_subset_closedBall (Nat.cast_le.mpr h)
  obtain ⟨N, hN⟩ := (htend.eventually (Ioi_mem_nhds (by
    rw [measure_univ]; exact ENNReal.ofReal_lt_one.mpr (by linarith : 1 - ε / 16 < 1)))).exists
  let R : ℝ := N; let B : Set E := closedBall (0 : E) (R + 1)
  let χ := bcfOfRange01 (fun x : E ↦ max 0 (min 1 (R + 1 - ‖x‖))) (by fun_prop)
    (fun _ ↦ le_max_left _ _) (fun _ ↦ max_le zero_le_one (min_le_left _ _))
  have hχ_ge : 1 - ε / 16 < ∫ x, χ x ∂(μ₀ : Measure E) := by
    have h1 : (μ₀ : Measure E).real (closedBall (0 : E) R) ≤ ∫ x, χ x ∂(μ₀ : Measure E) := by
      rw [← integral_indicator_one isClosed_closedBall.measurableSet]
      refine integral_mono ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (integrable_const 1).integrableOn) (χ.integrable _) fun x ↦ ?_
      by_cases hx : x ∈ closedBall (0 : E) R
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact (le_min le_rfl (by linarith [mem_closedBall_zero_iff.mp hx])).trans (le_max_right _ _)
      · rw [Set.indicator_of_notMem hx]; exact le_max_left _ _
    have h2 : 1 - ε / 16 < (μ₀ : Measure E).real (closedBall (0 : E) R) := by
      by_cases hε16 : 1 - ε / 16 ≤ 0
      · exact hε16.trans_lt (ENNReal.toReal_pos (bot_le.trans_lt hN).ne' (measure_ne_top _ _))
      · push Not at hε16
        have hlt' := ENNReal.toReal_strict_mono (measure_ne_top _ _) hN
        rwa [ENNReal.toReal_ofReal hε16.le] at hlt'
    linarith
  have hχ_ev : ∀ᶠ ν : ProbabilityMeasure E in 𝓝 μ₀, 1 - ε / 8 < ∫ x, χ x ∂(ν : Measure E) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction χ).continuousAt
      (Ioi_mem_nhds (by linarith))
  filter_upwards [hχ_ev,
    eventually_uniform_expPotential_on_compact (isCompact_closedBall (0 : E) (R + 1)) μ₀
      (by positivity : 0 < ε / 4),
    eventually_integral_expPotential_near μ₀ (by positivity : 0 < ε / 4)]
    with ν hν_χ hν_unif hν_g
  have htail : (ν : Measure E).real Bᶜ < ε / 8 := by
    have hle : ∫ x, χ x ∂(ν : Measure E) ≤ (ν : Measure E).real B := by
      rw [← integral_indicator_one isClosed_closedBall.measurableSet]
      refine integral_mono (χ.integrable _)
        ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
          (integrable_const 1).integrableOn) fun x ↦ ?_
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact max_le zero_le_one (min_le_left _ _)
      · rw [Set.indicator_of_notMem hx]
        exact max_le le_rfl ((min_le_right _ _).trans (by
          linarith [show R + 1 < ‖x‖ by simpa [B, mem_closedBall_zero_iff] using hx]))
    rw [measureReal_compl isClosed_closedBall.measurableSet, probReal_univ]; linarith
  rw [Real.dist_eq, expEnergy_sub_split]
  have hind : Integrable (Bᶜ.indicator fun _ : E ↦ (2 : ℝ)) (ν : Measure E) :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet.compl).mpr
      (integrable_const 2).integrableOn
  have hfirst : |∫ x, (expPotential (ν : Measure E) x - expPotential (μ₀ : Measure E) x)
      ∂(ν : Measure E)| ≤ ε / 4 + 2 * (ν : Measure E).real Bᶜ := by
    refine (abs_integral_le_integral_abs).trans <|
      (integral_mono (g := fun x ↦ ε / 4 + Bᶜ.indicator (fun _ : E ↦ (2 : ℝ)) x)
        ((integrable_expPotential _ _).sub (integrable_expPotential _ _)).abs
        ((integrable_const (ε / 4)).add hind) fun x ↦ ?_).trans_eq ?_
    · change |expPotential (ν : Measure E) x - expPotential (μ₀ : Measure E) x| ≤ _; dsimp only
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), add_zero]
        exact (hν_unif x hx).le
      · rw [Set.indicator_of_mem (Set.mem_compl hx)]
        have hbd : |expPotential (ν : Measure E) x - expPotential (μ₀ : Measure E) x| ≤ 2 := by
          rw [abs_le]; constructor <;>
            linarith [expPotential_le_one (ν : Measure E) x, expPotential_le_one (μ₀ : Measure E) x,
              expPotential_nonneg (ν : Measure E) x, expPotential_nonneg (μ₀ : Measure E) x]
        linarith
    · rw [integral_add (integrable_const (ε / 4)) hind, integral_const, probReal_univ, one_smul,
        integral_indicator_const _ isClosed_closedBall.measurableSet.compl, smul_eq_mul, mul_comm]
  exact (abs_add_le _ _).trans_lt (by linarith)

end Regularity

/-! ### Strict positive definiteness via the Matérn-1/2 spectral representation -/

section StrictPosDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma continuous_charFun_finite (μ : Measure E) [IsFiniteMeasure μ] :
    Continuous (charFun μ) :=
  continuous_of_dominated (F := fun ω x ↦ Complex.exp ((⟪x, ω⟫_ℝ : ℂ) * Complex.I))
    (bound := fun _ ↦ (1 : ℝ)) (fun _ ↦ by fun_prop)
    (fun _ ↦ .of_forall fun _ ↦ by simp [Complex.norm_exp_ofReal_mul_I])
    (integrable_const 1) (.of_forall fun _ ↦ by fun_prop)

/-- **Spectral (Parseval) representation of `expEnergyBilin`**: for finite Borel measures `μ, ν`,
`expEnergyBilin μ ν = ∫ ω, charFun μ ω * conj (charFun ν ω) * f_{d, 1/2, 1}(ω)`. -/
theorem expEnergyBilin_eq_integral_charFun (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ((expEnergyBilin μ ν : ℝ) : ℂ) =
      ∫ ω : E, charFun μ ω * conj (charFun ν ω) *
        (Real.maternSpectralDensity (Module.finrank ℝ E) (1 / 2) 1 ω : ℂ) := by
  set f : E → ℝ := Real.maternSpectralDensity (Module.finrank ℝ E) (1 / 2) 1
  have hf_int : Integrable f := Real.integrable_maternSpectralDensity (by positivity) one_pos
  have hf_pos : ∀ ω, 0 < f ω := Real.maternSpectralDensity_pos _ (by positivity) one_pos
  have hf_cont : Continuous f :=
    Real.continuous_maternSpectralDensity (E := E) (Module.finrank ℝ E) (1 / 2) one_pos
  have hkernel : ∀ x y : E,
      ((Real.exp (-‖x - y‖) : ℝ) : ℂ) =
        ∫ ω : E, Complex.exp ((⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
          conj (Complex.exp ((⟪y, ω⟫_ℝ : ℂ) * Complex.I)) * (f ω : ℂ) := fun x y ↦ by
    have h1 := Real.integral_cexp_inner_mul_maternSpectralDensity (E := E)
      (ν := 1 / 2) (a := 1) (by positivity) one_pos (x - y)
    rw [Real.maternCorrelation_one_half one_pos, neg_one_mul] at h1
    rw [← h1]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; congr 1
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
      inner_sub_right, real_inner_comm ω x, real_inner_comm ω y, Complex.ofReal_sub]
    congr 1; ring
  have hswap1 : ∀ x : E,
      (∫ y, (∫ ω : E, Complex.exp ((⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
          conj (Complex.exp ((⟪y, ω⟫_ℝ : ℂ) * Complex.I)) * (f ω : ℂ)) ∂ν) =
      ∫ ω : E, Complex.exp ((⟪x, ω⟫_ℝ : ℂ) * Complex.I) * conj (charFun ν ω) * (f ω : ℂ) :=
    fun x ↦ by
    have hint1 : Integrable (Function.uncurry fun y ω : E ↦
        Complex.exp ((⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
          conj (Complex.exp ((⟪y, ω⟫_ℝ : ℂ) * Complex.I)) * (f ω : ℂ)) (ν.prod volume) :=
      ((integrable_const (1 : ℝ)).mul_prod hf_int).mono'
        (by fun_prop : Continuous fun p : E × E ↦
          Complex.exp ((⟪x, p.2⟫_ℝ : ℂ) * Complex.I) *
            conj (Complex.exp ((⟪p.1, p.2⟫_ℝ : ℂ) * Complex.I)) * (f p.2 : ℂ)).aestronglyMeasurable
        (.of_forall fun p ↦ by
          change ‖Complex.exp ((⟪x, p.2⟫_ℝ : ℂ) * Complex.I) *
            conj (Complex.exp ((⟪p.1, p.2⟫_ℝ : ℂ) * Complex.I)) * (f p.2 : ℂ)‖ ≤ 1 * f p.2
          rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, RCLike.norm_conj,
            Complex.norm_exp_ofReal_mul_I, one_mul, one_mul, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (hf_pos p.2)])
    rw [integral_integral_swap hint1]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [integral_mul_const, integral_const_mul, integral_conj, ← charFun_apply])
  have hint2 : Integrable (Function.uncurry fun x ω : E ↦
      Complex.exp ((⟪x, ω⟫_ℝ : ℂ) * Complex.I) * conj (charFun ν ω) * (f ω : ℂ))
      (μ.prod volume) := by
    have := continuous_charFun_finite ν
    refine ((integrable_const (ν.real Set.univ)).mul_prod hf_int).mono'
      (by fun_prop : Continuous fun p : E × E ↦
        Complex.exp ((⟪p.1, p.2⟫_ℝ : ℂ) * Complex.I) *
          conj (charFun ν p.2) * (f p.2 : ℂ)).aestronglyMeasurable
      (.of_forall fun p ↦ by
        change ‖Complex.exp ((⟪p.1, p.2⟫_ℝ : ℂ) * Complex.I) *
          conj (charFun ν p.2) * (f p.2 : ℂ)‖ ≤ ν.real Set.univ * f p.2
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, RCLike.norm_conj,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hf_pos p.2)]
        exact mul_le_mul_of_nonneg_right (norm_charFun_le p.2) (hf_pos p.2).le)
  calc ((expEnergyBilin μ ν : ℝ) : ℂ)
      = ∫ x, ((expPotential ν x : ℝ) : ℂ) ∂μ := integral_complex_ofReal.symm
    _ = ∫ x, (∫ y, ((Real.exp (-‖x - y‖) : ℝ) : ℂ) ∂ν) ∂μ :=
        integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [expPotential_def, integral_complex_ofReal])
    _ = ∫ x, (∫ ω : E, Complex.exp ((⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
          conj (charFun ν ω) * (f ω : ℂ)) ∂μ :=
        integral_congr_ae (.of_forall fun x ↦ by dsimp only; simp_rw [hkernel, hswap1])
    _ = ∫ ω : E, (∫ x, Complex.exp ((⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
          conj (charFun ν ω) * (f ω : ℂ) ∂μ) := integral_integral_swap hint2
    _ = ∫ ω : E, charFun μ ω * conj (charFun ν ω) * (f ω : ℂ) :=
        integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only; rw [integral_mul_const, integral_mul_const, ← charFun_apply])

/-- **Spectral energy identity for `μ - ν`**:
`I(μ, μ) - 2 I(μ, ν) + I(ν, ν) = ∫ ω, ‖charFun μ ω - charFun ν ω‖² * f_{d, 1/2, 1}(ω)`. -/
theorem expEnergy_sub_eq_integral_charFun (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    expEnergyBilin μ μ - 2 * expEnergyBilin μ ν + expEnergyBilin ν ν =
      ∫ ω : E, ‖charFun μ ω - charFun ν ω‖ ^ 2 *
        Real.maternSpectralDensity (Module.finrank ℝ E) (1 / 2) 1 ω := by
  set f : E → ℝ := Real.maternSpectralDensity (Module.finrank ℝ E) (1 / 2) 1
  have hf_int : Integrable f := Real.integrable_maternSpectralDensity (by positivity) one_pos
  have hf_pos : ∀ ω, 0 < f ω := Real.maternSpectralDensity_pos _ (by positivity) one_pos
  have hf_cont : Continuous f :=
    Real.continuous_maternSpectralDensity (E := E) (Module.finrank ℝ E) (1 / 2) one_pos
  have hint : ∀ μ₁ μ₂ : Measure E, [IsFiniteMeasure μ₁] → [IsFiniteMeasure μ₂] →
      Integrable (fun ω : E ↦ charFun μ₁ ω * conj (charFun μ₂ ω) * (f ω : ℂ)) :=
    fun μ₁ μ₂ _ _ ↦ by
    have := continuous_charFun_finite μ₁; have := continuous_charFun_finite μ₂
    refine (hf_int.const_mul (μ₁.real Set.univ * μ₂.real Set.univ)).mono'
      (by fun_prop : Continuous fun ω : E ↦
        charFun μ₁ ω * conj (charFun μ₂ ω) * (f ω : ℂ)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hf_pos ω)]
    have hle := mul_le_mul (norm_charFun_le (μ := μ₁) ω) (norm_charFun_le (μ := μ₂) ω)
      (norm_nonneg _) measureReal_nonneg
    nlinarith [hf_pos ω]
  apply Complex.ofReal_injective; rw [← integral_complex_ofReal]
  have hi12 : Integrable (fun ω ↦ charFun μ ω * conj (charFun μ ω) * (f ω : ℂ) -
      charFun μ ω * conj (charFun ν ω) * (f ω : ℂ)) := (hint μ μ).sub (hint μ ν)
  have hi123 : Integrable (fun ω ↦ charFun μ ω * conj (charFun μ ω) * (f ω : ℂ) -
      charFun μ ω * conj (charFun ν ω) * (f ω : ℂ) -
      charFun ν ω * conj (charFun μ ω) * (f ω : ℂ)) := hi12.sub (hint ν μ)
  have hlhs : ((expEnergyBilin μ μ - 2 * expEnergyBilin μ ν + expEnergyBilin ν ν : ℝ) : ℂ) =
      ((expEnergyBilin μ μ : ℝ) : ℂ) - ((expEnergyBilin μ ν : ℝ) : ℂ) -
        ((expEnergyBilin ν μ : ℝ) : ℂ) + ((expEnergyBilin ν ν : ℝ) : ℂ) := by
    rw [expEnergyBilin_symm ν μ]; push_cast; ring
  rw [hlhs, expEnergyBilin_eq_integral_charFun μ μ, expEnergyBilin_eq_integral_charFun μ ν,
    expEnergyBilin_eq_integral_charFun ν μ, expEnergyBilin_eq_integral_charFun ν ν]
  change (∫ ω, charFun μ ω * conj (charFun μ ω) * (f ω : ℂ)) -
      (∫ ω, charFun μ ω * conj (charFun ν ω) * (f ω : ℂ)) -
      (∫ ω, charFun ν ω * conj (charFun μ ω) * (f ω : ℂ)) +
      (∫ ω, charFun ν ω * conj (charFun ν ω) * (f ω : ℂ)) = _
  rw [← integral_sub (hint μ μ) (hint μ ν), ← integral_sub hi12 (hint ν μ),
    ← integral_add hi123 (hint ν ν)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only; rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
  ring

/-- **Positive semidefiniteness** of the exponential energy on finite Borel measures. -/
theorem expEnergy_sub_nonneg (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ expEnergyBilin μ μ - 2 * expEnergyBilin μ ν + expEnergyBilin ν ν := by
  rw [expEnergy_sub_eq_integral_charFun]
  exact integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _)
    (Real.maternSpectralDensity_pos _ (by positivity) one_pos ω).le

/-- **Strict positive definiteness** of the exponential energy on finite Borel measures:
`I(μ, μ) - 2 I(μ, ν) + I(ν, ν) = 0 ↔ μ = ν`. -/
theorem expEnergy_sub_eq_zero_iff (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    expEnergyBilin μ μ - 2 * expEnergyBilin μ ν + expEnergyBilin ν ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, by rintro rfl; ring⟩
  rw [expEnergy_sub_eq_integral_charFun] at h
  set f : E → ℝ := Real.maternSpectralDensity (Module.finrank ℝ E) (1 / 2) 1
  set g : E → ℝ := fun ω ↦ ‖charFun μ ω - charFun ν ω‖ ^ 2 * f ω
  have hf_pos : ∀ ω, 0 < f ω := Real.maternSpectralDensity_pos _ (by positivity) one_pos
  have hf_int : Integrable f := Real.integrable_maternSpectralDensity (by positivity) one_pos
  have hf_cont : Continuous f :=
    Real.continuous_maternSpectralDensity (E := E) (Module.finrank ℝ E) (1 / 2) one_pos
  have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω ↦ mul_nonneg (sq_nonneg _) (hf_pos ω).le
  have hg_cont : Continuous g := by
    have := continuous_charFun_finite μ; have := continuous_charFun_finite ν; fun_prop
  have hg_int : Integrable g :=
    (hf_int.const_mul ((μ.real Set.univ + ν.real Set.univ) ^ 2)).mono'
      hg_cont.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg ω)]
        have hbd := (norm_sub_le (charFun μ ω) (charFun ν ω)).trans
          (add_le_add (norm_charFun_le ω) (norm_charFun_le ω))
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (hf_pos ω).le)
  have heq0 : ∀ ω, g ω = 0 := fun ω ↦ congrFun ((hg_cont.ae_eq_iff_eq volume continuous_const).mp
    ((integral_eq_zero_iff_of_nonneg_ae (.of_forall hg_nonneg) hg_int).mp h)) ω
  exact Measure.ext_of_charFun (funext fun ω ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (heq0 ω)).resolve_right (hf_pos ω).ne'))))

/-- Strict positivity of the energy quadratic form for distinct finite Borel measures `μ ≠ ν`. -/
theorem expEnergy_sub_pos_of_ne {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≠ ν) : 0 < expEnergyBilin μ μ - 2 * expEnergyBilin μ ν + expEnergyBilin ν ν :=
  lt_of_le_of_ne (expEnergy_sub_nonneg μ ν) (Ne.symm (mt (expEnergy_sub_eq_zero_iff μ ν).mp h))

/-- **Strict convexity of `expEnergy`** along convex combinations of distinct finite measures. -/
theorem expEnergy_strictConvex_combo {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≠ ν) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    expEnergy (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν) <
      (1 - t) * expEnergy μ + t * expEnergy ν := by
  rw [expEnergy_convex_combo μ ν ht0.le ht1.le]
  have hpos := expEnergy_sub_pos_of_ne h
  rw [← expEnergy_def μ, ← expEnergy_def ν] at hpos
  nlinarith [mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) hpos]

end StrictPosDef

/-! ### Existence, uniqueness, variational characterization, and scaling -/

section Equilibrium

section ExistenceAndMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- **Existence of an equilibrium probability measure** on every nonempty compact set `K`. -/
theorem exists_isEquilibriumMeasure {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ μ : Measure E, IsEquilibriumMeasure K μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK; have : Nonempty K := hKne.to_subtype
  obtain ⟨x₀, hx₀⟩ := hKne
  obtain ⟨μ₀, _, hμ₀_min⟩ := isCompact_univ.exists_isMinOn
    (⟨⟨Measure.dirac ⟨x₀, hx₀⟩, Measure.dirac.isProbabilityMeasure⟩, Set.mem_univ _⟩)
    (continuous_expEnergy_probabilityMeasure_subtype hK).continuousOn
  refine ⟨(μ₀ : Measure K).map Subtype.val, inferInstance, ?_, fun ν hν hνK ↦ ?_⟩
  · rw [Measure.map_apply continuous_subtype_val.measurable hK.isClosed.measurableSet.compl]; simp
  · let ν₀ : Measure K := Measure.comap Subtype.val ν
    have hν₀_map : ν₀.map Subtype.val = ν := by
      rw [map_comap_subtype_coe hK.isClosed.measurableSet,
        Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hνK)]
    have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨by
      rw [comap_subtype_coe_apply hK.isClosed.measurableSet, Set.image_univ, Subtype.range_coe]
      have hfull := measure_add_measure_compl hK.isClosed.measurableSet (μ := ν)
      rw [hνK, add_zero, measure_univ] at hfull; exact hfull⟩
    have hle : expEnergy ((μ₀ : Measure K).map Subtype.val) ≤ expEnergy (ν₀.map Subtype.val) :=
      hμ₀_min (Set.mem_univ (⟨ν₀, hν₀_prob⟩ : ProbabilityMeasure K))
    rwa [hν₀_map] at hle

/-- Diameter lower bound `exp (-diam K) ≤ minExpEnergy K` for every nonempty bounded set `K`. -/
theorem exp_neg_diam_le_minExpEnergy {K : Set E} (hK : Bornology.IsBounded K) (hKne : K.Nonempty) :
    Real.exp (-Metric.diam K) ≤ minExpEnergy K := by
  obtain ⟨x₀, hx₀⟩ := hKne
  rw [minExpEnergy_def]
  refine le_csInf ⟨expEnergy (Measure.dirac x₀), Measure.dirac x₀,
    Measure.dirac.isProbabilityMeasure, dirac_compl_eq_zero hx₀, rfl⟩ ?_
  rintro _ ⟨μ, hμ, hμK, rfl⟩
  have hae : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμK
  have hpot : ∀ x ∈ K, Real.exp (-Metric.diam K) ≤ expPotential μ x := fun x hx ↦
    (by simp : Real.exp (-Metric.diam K) = ∫ _y : E, Real.exp (-Metric.diam K) ∂μ).trans_le <|
      integral_mono_ae (integrable_const _) (integrable_exp_neg_norm_sub μ x) <| by
        filter_upwards [hae] with y hy using Real.exp_le_exp.mpr (neg_le_neg (by
          simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hK hx hy))
  exact (by simp : Real.exp (-Metric.diam K) = ∫ _x : E, Real.exp (-Metric.diam K) ∂μ).trans_le <|
    integral_mono_ae (integrable_const _) (integrable_expPotential μ μ) <| by
      filter_upwards [hae] with x hx using hpot x hx

/-- For every nonempty bounded set `K`, `0 < minExpEnergy K`. -/
theorem minExpEnergy_pos {K : Set E} (hK : Bornology.IsBounded K) (hKne : K.Nonempty) :
    0 < minExpEnergy K := (Real.exp_pos _).trans_le (exp_neg_diam_le_minExpEnergy hK hKne)

/-- For every nonempty set `K`, `minExpEnergy K ≤ 1`. -/
theorem minExpEnergy_le_one {K : Set E} (hKne : K.Nonempty) : minExpEnergy K ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := hKne
  rw [minExpEnergy_def]
  exact (csInf_le (bddBelow_energySet K) ⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure,
    dirac_compl_eq_zero hx₀, rfl⟩).trans_eq (expEnergy_dirac x₀)

/-- For every nonempty bounded set `K`, `0 < maxDiversity K`. -/
theorem maxDiversity_pos {K : Set E} (hK : Bornology.IsBounded K) (hKne : K.Nonempty) :
    0 < maxDiversity K := by rw [maxDiversity_def]; exact inv_pos.mpr (minExpEnergy_pos hK hKne)

/-- For every nonempty bounded set `K`, `1 ≤ maxDiversity K`. -/
theorem one_le_maxDiversity {K : Set E} (hK : Bornology.IsBounded K) (hKne : K.Nonempty) :
    1 ≤ maxDiversity K := by
  rw [maxDiversity_def]
  exact (one_le_inv₀ (minExpEnergy_pos hK hKne)).mpr (minExpEnergy_le_one hKne)

/-- Antitonicity of `minExpEnergy`. -/
theorem minExpEnergy_anti {K₁ K₂ : Set E} (hK₁ : K₁.Nonempty) (hsub : K₁ ⊆ K₂) :
    minExpEnergy K₂ ≤ minExpEnergy K₁ := by
  obtain ⟨x₀, hx₀⟩ := hK₁
  rw [minExpEnergy_def, minExpEnergy_def]
  refine csInf_le_csInf (bddBelow_energySet K₂)
    ⟨expEnergy (Measure.dirac x₀), Measure.dirac x₀,
      Measure.dirac.isProbabilityMeasure, dirac_compl_eq_zero hx₀, rfl⟩ ?_
  rintro _ ⟨μ, hμ, hμK₁, rfl⟩
  exact ⟨μ, hμ, measure_mono_null (Set.compl_subset_compl.mpr hsub) hμK₁, rfl⟩

/-- Monotonicity of `maxDiversity`: `K₁ ⊆ K₂` implies `maxDiversity K₁ ≤ maxDiversity K₂`. -/
theorem maxDiversity_mono {K₁ K₂ : Set E} (hK₁ : K₁.Nonempty) (hK₂ : Bornology.IsBounded K₂)
    (hsub : K₁ ⊆ K₂) : maxDiversity K₁ ≤ maxDiversity K₂ := by
  rw [maxDiversity_def, maxDiversity_def]
  exact inv_anti₀ (minExpEnergy_pos hK₂ (hK₁.mono hsub)) (minExpEnergy_anti hK₁ hsub)

/-- Contact equality on the topological support: if `μ` is a probability measure supported on `K`
satisfying `expEnergy μ ≤ expPotential μ x` for all `x ∈ K`, then
`expPotential μ x = expEnergy μ` for every `x ∈ μ.support`. -/
theorem expPotential_eq_expEnergy_on_support {K : Set E} {μ : Measure E}
    [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0)
    (hineq : ∀ x ∈ K, expEnergy μ ≤ expPotential μ x) :
    ∀ x ∈ μ.support, expPotential μ x = expEnergy μ := by
  let f : E → ℝ := fun y ↦ expPotential μ y - expEnergy μ
  have hf_int : Integrable f μ := (integrable_expPotential μ μ).sub (integrable_const _)
  have hf_ae : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae
    (by filter_upwards [mem_ae_iff.mpr hμK] with y hy using sub_nonneg.mpr (hineq y hy))
    hf_int).mp (by
      dsimp only [f]
      rw [integral_sub (integrable_expPotential μ μ) (integrable_const _), integral_const,
        probReal_univ, one_smul, ← expEnergyBilin_def, ← expEnergy_def, sub_self])
  intro x hx; by_contra hne
  have hpos : 0 < μ {y : E | f y ≠ 0} := (Measure.mem_support_iff_forall x).mp hx _
    ((isOpen_ne.preimage ((continuous_expPotential μ).sub continuous_const)).mem_nhds
      (sub_ne_zero.mpr hne))
  exact hpos.ne' (by simpa [Filter.EventuallyEq, ae_iff] using hf_ae)

end ExistenceAndMonotonicity

section UniquenessAndVariational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Uniqueness of the equilibrium measure** on any set `K : Set E`. -/
theorem isEquilibriumMeasure_unique {K : Set E} {μ₁ μ₂ : Measure E}
    (h₁ : IsEquilibriumMeasure K μ₁) (h₂ : IsEquilibriumMeasure K μ₂) : μ₁ = μ₂ := by
  have := h₁.1; have := h₂.1; by_contra hne
  let μmid : Measure E := ENNReal.ofReal (1 - 1 / 2) • μ₁ + ENNReal.ofReal (1 / 2) • μ₂
  have hstrict : expEnergy μmid < (1 - 1 / 2 : ℝ) * expEnergy μ₁ + (1 / 2 : ℝ) * expEnergy μ₂ :=
    expEnergy_strictConvex_combo hne (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have heq : expEnergy μ₁ = expEnergy μ₂ :=
    le_antisymm (h₁.2.2 μ₂ h₂.1 h₂.2.1) (h₂.2.2 μ₁ h₁.1 h₁.2.1)
  have hle : expEnergy μ₁ ≤ expEnergy μmid :=
    h₁.2.2 μmid (isProbabilityMeasure_convex_combo (by norm_num) (by norm_num))
      (by simp [μmid, h₁.2.1, h₂.2.1])
  linarith

/-- **Existence and uniqueness** of the equilibrium measure on every nonempty compact `K`. -/
theorem existsUnique_isEquilibriumMeasure {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃! μ : Measure E, IsEquilibriumMeasure K μ := by
  obtain ⟨μ, hμ⟩ := exists_isEquilibriumMeasure hK hKne
  exact ⟨μ, hμ, fun ν hν ↦ isEquilibriumMeasure_unique hν hμ⟩

/-- **First-variation characterization**: a probability measure `μ` supported on `K` is an
equilibrium measure on `K` iff `∀ x ∈ K, expEnergy μ ≤ expPotential μ x`. -/
theorem isEquilibriumMeasure_iff_forall_le_expPotential {K : Set E} {μ : Measure E}
    [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0) :
    IsEquilibriumMeasure K μ ↔ ∀ x ∈ K, expEnergy μ ≤ expPotential μ x := by
  constructor
  · intro hμ x hx; by_contra hlt; push Not at hlt
    set δ : ℝ := expEnergy μ - expPotential μ x
    have hδ : 0 < δ := sub_pos.mpr hlt
    set C : ℝ := |expEnergy μ - 2 * expPotential μ x + 1| + 1
    have hC : 0 < C := by positivity
    set t : ℝ := min (1 / 2) (δ / C)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ hC)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let μt : Measure E := ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Measure.dirac x
    have hopt : expEnergy μ ≤ expEnergy μt := hμ.2.2 μt
      (isProbabilityMeasure_convex_combo ht0.le ht1.le)
      (by simp [μt, hμK, dirac_compl_eq_zero hx])
    have hexp := expEnergy_convex_combo μ (Measure.dirac x) ht0.le ht1.le
    rw [show expEnergyBilin μ (Measure.dirac x) = expPotential μ x by
      rw [expEnergyBilin_symm, expEnergyBilin_def, integral_dirac], expEnergy_dirac] at hexp
    have htC : t * (expEnergy μ - 2 * expPotential μ x + 1) ≤ δ :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) ht0.le).trans
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le).trans_eq (div_mul_cancel₀ δ hC.ne'))
    have hneg : t * (-2 * δ + t * (expEnergy μ - 2 * expPotential μ x + 1)) < 0 :=
      mul_neg_of_pos_of_neg ht0 (by linarith)
    linarith [show expEnergy μt - expEnergy μ =
      t * (-2 * δ + t * (expEnergy μ - 2 * expPotential μ x + 1)) by
        rw [show expEnergy μt = _ from hexp]; dsimp only [δ]; ring]
  · intro hineq
    refine ⟨inferInstance, hμK, fun ν hν hνK ↦ ?_⟩
    have hvar := expEnergy_sub_eq μ ν; have hpd := expEnergy_sub_nonneg ν μ
    have hint : expEnergy μ ≤ expEnergyBilin ν μ :=
      (by simp : expEnergy μ = ∫ _x : E, expEnergy μ ∂ν).trans_le <|
        integral_mono_ae (integrable_const _) (integrable_expPotential ν μ) <| by
          filter_upwards [mem_ae_iff.mpr hνK] with x hx using hineq x hx
    linarith

omit [BorelSpace E] in
private lemma expEnergy_eq_of_eq_on_support {μ : Measure E} [IsProbabilityMeasure μ] {c : ℝ}
    (heq : ∀ x ∈ μ.support, expPotential μ x = c) : expEnergy μ = c := by
  rw [expEnergy_def, expEnergyBilin_def, integral_congr_ae (by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx using heq x hx)]
  simp

/-- **Constant-on-support characterization**: a probability measure `μ` supported on `K` is an
equilibrium measure iff `∃ c, (∀ x ∈ K, c ≤ expPotential μ x) ∧
(∀ x ∈ μ.support, expPotential μ x = c)`. -/
theorem isEquilibriumMeasure_iff_exists_const {K : Set E} {μ : Measure E}
    [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0) :
    IsEquilibriumMeasure K μ ↔
      ∃ c : ℝ, (∀ x ∈ K, c ≤ expPotential μ x) ∧ (∀ x ∈ μ.support, expPotential μ x = c) := by
  refine ⟨fun hμ ↦ ?_, fun ⟨c, hge, heq⟩ ↦ ?_⟩
  · have hineq := (isEquilibriumMeasure_iff_forall_le_expPotential hμK).mp hμ
    exact ⟨expEnergy μ, hineq, expPotential_eq_expEnergy_on_support hμK hineq⟩
  · rw [isEquilibriumMeasure_iff_forall_le_expPotential hμK, expEnergy_eq_of_eq_on_support heq]
    exact hge

/-- In the constant-on-support characterization, `c = expEnergy μ > 0`, `minExpEnergy K = c`, and
`maxDiversity K = c⁻¹`. -/
theorem eq_expEnergy_of_equilibrium_const {K : Set E} {μ : Measure E} {c : ℝ}
    [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0)
    (hge : ∀ x ∈ K, c ≤ expPotential μ x) (heq : ∀ x ∈ μ.support, expPotential μ x = c) :
    c = expEnergy μ ∧ 0 < c ∧ minExpEnergy K = c ∧ maxDiversity K = c⁻¹ := by
  have hμ := (isEquilibriumMeasure_iff_exists_const hμK).mpr ⟨c, hge, heq⟩
  have hc := expEnergy_eq_of_eq_on_support heq
  exact ⟨hc.symm, hc ▸ expEnergy_pos μ (IsProbabilityMeasure.ne_zero μ),
    by rw [minExpEnergy_eq_of_isEquilibriumMeasure hμ, hc],
    by rw [maxDiversity_eq_of_isEquilibriumMeasure hμ, hc]⟩

end UniquenessAndVariational

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Scaling identity: for `0 ≤ t`,
`expPotentialScaled t μ x = expPotential (μ.map (t • ·)) (t • x)`. -/
theorem expPotentialScaled_eq_expPotential_map_smul {t : ℝ} (ht : 0 ≤ t) (μ : Measure E) (x : E) :
    expPotentialScaled t μ x = expPotential (μ.map (t • ·)) (t • x) := by
  have hc : Continuous fun y : E ↦ Real.exp (-‖t • x - y‖) :=
    Real.continuous_exp.comp (continuous_const.sub continuous_id).norm.neg
  rw [expPotential_def, expPotentialScaled_def,
    integral_map (continuous_const_smul t).measurable.aemeasurable hc.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht, neg_mul])

/-- Scaling identity: for `0 ≤ t`, `expEnergyScaled t μ = expEnergy (μ.map (t • ·))`. -/
theorem expEnergyScaled_eq_expEnergy_map_smul {t : ℝ} (ht : 0 ≤ t) (μ : Measure E)
    [IsFiniteMeasure μ] : expEnergyScaled t μ = expEnergy (μ.map (t • ·)) := by
  have : IsFiniteMeasure (μ.map (t • ·)) := Measure.isFiniteMeasure_map _ _
  rw [expEnergy_def, expEnergyBilin_def, expEnergyScaled_def,
    integral_map (continuous_const_smul t).measurable.aemeasurable
      (continuous_expPotential _).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun x ↦ expPotentialScaled_eq_expPotential_map_smul ht μ x)

/-- Scaling identity for minimum energy: for `0 < t`, the infimum of `expEnergyScaled t` over
probability measures on `K` equals `minExpEnergy (t • K)`. -/
theorem minExpEnergy_smul_eq {t : ℝ} (ht : 0 < t) (K : Set E) :
    sInf {I : ℝ | ∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
      I = expEnergyScaled t μ} = minExpEnergy (t • K) := by
  let e : E ≃ᵐ E :=
    { toFun := (t • ·), invFun := (t⁻¹ • ·),
      left_inv := inv_smul_smul₀ ht.ne', right_inv := smul_inv_smul₀ ht.ne',
      measurable_toFun := (continuous_const_smul t).measurable,
      measurable_invFun := (continuous_const_smul t⁻¹).measurable }
  have himg : e '' K = t • K := rfl
  rw [minExpEnergy_def, ← himg]; congr 1; ext I; constructor
  · rintro ⟨μ, hμ, hμK, rfl⟩
    exact ⟨μ.map e, inferInstance, by rw [e.map_apply, Set.preimage_compl, e.preimage_image, hμK],
      expEnergyScaled_eq_expEnergy_map_smul ht.le μ⟩
  · rintro ⟨ν, hν, hνK, rfl⟩
    refine ⟨ν.map e.symm, inferInstance, ?_, ?_⟩
    · rw [e.symm.map_apply, Set.preimage_compl,
        show e.symm ⁻¹' K = e '' K from (e.toEquiv.image_eq_preimage_symm K).symm, hνK]
    · rw [expEnergyScaled_eq_expEnergy_map_smul ht.le (ν.map e.symm)]
      change expEnergy ν = expEnergy ((ν.map e.symm).map e)
      rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

/-- Scaling identity for maximum diversity: for `0 < t`, the reciprocal minimum scaled energy on
`K` equals `maxDiversity (t • K)`. -/
theorem maxDiversity_smul_eq {t : ℝ} (ht : 0 < t) (K : Set E) :
    (sInf {I : ℝ | ∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
      I = expEnergyScaled t μ})⁻¹ = maxDiversity (t • K) := by
  rw [minExpEnergy_smul_eq ht K, maxDiversity_def]

/-- Scaling specialization for centered closed balls `t • closedBall 0 R = closedBall 0 (t * R)`. -/
theorem maxDiversity_smul_closedBall {t R : ℝ} (ht : 0 < t) :
    (sInf {I : ℝ | ∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ (closedBall (0 : E) R)ᶜ = 0 ∧
      I = expEnergyScaled t μ})⁻¹ = maxDiversity (closedBall (0 : E) (t * R)) := by
  rw [maxDiversity_smul_eq ht, smul_closedBall' ht.ne' (0 : E) R, smul_zero,
    Real.norm_of_nonneg ht.le]

end Scaling

end Equilibrium

/-! ### Isometry invariance and radial disintegration -/

section IsometryAndRadial

section IsometryGeneral

variable {E : Type*} [NormedAddCommGroup E]

private lemma preimage_compl_image_isometry (T : E ≃ᵢ E) (K : Set E) :
    T ⁻¹' (T '' K)ᶜ = Kᶜ ∧ T.symm ⁻¹' Kᶜ = (T '' K)ᶜ :=
  ⟨by rw [Set.preimage_compl, T.injective.preimage_image],
   by rw [Set.preimage_compl,
        show T.symm ⁻¹' K = T '' K from (T.toEquiv.image_eq_preimage_symm K).symm]⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Invariance of `expPotential` under an isometric equivalence `T : E ≃ᵢ E`. -/
theorem expPotential_map_isometryEquiv (T : E ≃ᵢ E) (μ : Measure E) (x : E) :
    expPotential (μ.map T) (T x) = expPotential μ x := by
  have hc : Continuous fun y : E ↦ Real.exp (-‖T x - y‖) :=
    Real.continuous_exp.comp (continuous_const.sub continuous_id).norm.neg
  rw [expPotential_def, expPotential_def,
    integral_map T.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [show ‖T x - T y‖ = ‖x - y‖ by simpa [dist_eq_norm] using T.dist_eq x y])

/-- Invariance of `expEnergyBilin` under an isometric equivalence `T : E ≃ᵢ E`. -/
theorem expEnergyBilin_map_isometryEquiv (T : E ≃ᵢ E) (μ ν : Measure E) [IsFiniteMeasure ν] :
    expEnergyBilin (μ.map T) (ν.map T) = expEnergyBilin μ ν := by
  have : IsFiniteMeasure (ν.map T) := Measure.isFiniteMeasure_map _ _
  rw [expEnergyBilin_def, expEnergyBilin_def, integral_map T.continuous.measurable.aemeasurable
    (continuous_expPotential _).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun x ↦ expPotential_map_isometryEquiv T ν x)

/-- Invariance of `expEnergy` under an isometric equivalence `T : E ≃ᵢ E`. -/
theorem expEnergy_map_isometryEquiv (T : E ≃ᵢ E) (μ : Measure E) [IsFiniteMeasure μ] :
    expEnergy (μ.map T) = expEnergy μ := expEnergyBilin_map_isometryEquiv T μ μ

/-- Isometry invariance of `minExpEnergy`. -/
theorem minExpEnergy_image_isometryEquiv (T : E ≃ᵢ E) (K : Set E) :
    minExpEnergy (T '' K) = minExpEnergy K := by
  let e : E ≃ᵐ E := T.toHomeomorph.toMeasurableEquiv
  obtain ⟨hpre, hpre_inv⟩ := preimage_compl_image_isometry T K
  rw [minExpEnergy_def, minExpEnergy_def]; congr 1; ext I; constructor
  · rintro ⟨ν, hν, hνK, rfl⟩
    exact ⟨ν.map e.symm, inferInstance, by rw [e.symm.map_apply]; exact hpre_inv.symm ▸ hνK,
      (expEnergy_map_isometryEquiv T.symm ν).symm⟩
  · rintro ⟨μ, hμ, hμK, rfl⟩
    exact ⟨μ.map e, inferInstance, by rw [e.map_apply]; exact hpre.symm ▸ hμK,
      (expEnergy_map_isometryEquiv T μ).symm⟩

/-- Isometry invariance of `maxDiversity`. -/
theorem maxDiversity_image_isometryEquiv (T : E ≃ᵢ E) (K : Set E) :
    maxDiversity (T '' K) = maxDiversity K := by
  rw [maxDiversity_def, maxDiversity_def, minExpEnergy_image_isometryEquiv]

/-- Pushing an equilibrium measure on `K` forward along `T : E ≃ᵢ E` yields an equilibrium measure
on `T '' K`. -/
theorem isEquilibriumMeasure_map_isometryEquiv (T : E ≃ᵢ E) {K : Set E} {μ : Measure E}
    (hμ : IsEquilibriumMeasure K μ) : IsEquilibriumMeasure (T '' K) (μ.map T) := by
  have := hμ.1; let e : E ≃ᵐ E := T.toHomeomorph.toMeasurableEquiv
  obtain ⟨hpre, hpre_inv⟩ := preimage_compl_image_isometry T K
  refine ⟨inferInstance, ?_, fun ν hν hνK ↦ ?_⟩
  · change (μ.map e) (T '' K)ᶜ = 0; rw [e.map_apply]; exact hpre.symm ▸ hμ.2.1
  · have hνsymm : (ν.map T.symm) Kᶜ = 0 := by
      change (ν.map e.symm) Kᶜ = 0; rw [e.symm.map_apply]; exact hpre_inv.symm ▸ hνK
    rw [expEnergy_map_isometryEquiv T μ, ← expEnergy_map_isometryEquiv T.symm ν]
    exact hμ.2.2 (ν.map T.symm) inferInstance hνsymm

end IsometryGeneral

section RadialDisintegration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any isometry fixing `K` leaves the unique equilibrium measure of `K` invariant. -/
theorem map_isometryEquiv_eq_of_isEquilibriumMeasure (T : E ≃ᵢ E) {K : Set E} {μ : Measure E}
    (hTK : T '' K = K) (hμ : IsEquilibriumMeasure K μ) : μ.map T = μ :=
  isEquilibriumMeasure_unique (hTK ▸ isEquilibriumMeasure_map_isometryEquiv T hμ) hμ

/-- The equilibrium measure of `Metric.closedBall (0 : E) R` is invariant under every linear
isometry `T : E ≃ₗᵢ[ℝ] E`. -/
theorem map_linearIsometryEquiv_eq_of_isEquilibriumMeasure_closedBall (T : E ≃ₗᵢ[ℝ] E) {R : ℝ}
    {μ : Measure E} (hμ : IsEquilibriumMeasure (closedBall (0 : E) R) μ) : μ.map T = μ :=
  map_isometryEquiv_eq_of_isEquilibriumMeasure T.toIsometryEquiv (by
    ext x; simp only [Set.mem_image, mem_closedBall_zero_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa using hy,
      fun hx ↦ ⟨T.symm x, by simpa using hx, T.apply_symm_apply x⟩⟩) hμ

omit [FiniteDimensional ℝ E] in
/-- If `μ` is invariant under all linear isometries `T : E ≃ₗᵢ[ℝ] E`, then `expPotential μ` is
radial (depends only on `‖x‖`). -/
theorem expPotential_eq_of_norm_eq_of_linearIsometryEquiv_invariant {μ : Measure E}
    (hinv : ∀ T : E ≃ₗᵢ[ℝ] E, μ.map T = μ) {x₁ x₂ : E} (hnorm : ‖x₁‖ = ‖x₂‖) :
    expPotential μ x₁ = expPotential μ x₂ := by
  let T : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (x₁ - x₂))ᗮ.reflection
  calc expPotential μ x₁ = expPotential (μ.map T.toIsometryEquiv) (T x₁) :=
        (expPotential_map_isometryEquiv T.toIsometryEquiv μ x₁).symm
    _ = expPotential μ x₂ := by
        rw [Submodule.reflection_sub hnorm]; exact congrArg (expPotential · x₂) (hinv T)

omit [FiniteDimensional ℝ E] in
private lemma charFun_eq_of_norm_eq_of_linearIsometryEquiv_invariant {μ : Measure E}
    (hinv : ∀ T : E ≃ₗᵢ[ℝ] E, μ.map T = μ) {ξ₁ ξ₂ : E} (hnorm : ‖ξ₁‖ = ‖ξ₂‖) :
    charFun μ ξ₁ = charFun μ ξ₂ := by
  let T : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (ξ₁ - ξ₂))ᗮ.reflection
  have hT : T ξ₁ = ξ₂ := Submodule.reflection_sub hnorm
  symm
  calc charFun μ ξ₂ = charFun (μ.map T) ξ₂ := by rw [hinv T]
    _ = ∫ x, Complex.exp ((⟪T x, ξ₂⟫_ℝ : ℂ) * Complex.I) ∂μ := by
        rw [charFun_apply, integral_map T.continuous.measurable.aemeasurable (by fun_prop)]
    _ = charFun μ ξ₁ := integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [← hT, T.inner_map_map])

private lemma integral_sphere_cexp_inner_eq_of_norm_eq {v w : E} (hnorm : ‖v‖ = ‖w‖) :
    ∫ u : sphere (0 : E) 1, Complex.exp ((⟪v, (u : E)⟫_ℝ : ℂ) * Complex.I)
        ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ u : sphere (0 : E) 1, Complex.exp ((⟪w, (u : E)⟫_ℝ : ℂ) * Complex.I)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  set σ := TauCeti.Probability.uniformSphereMeasure E
  let S : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (v - w))ᗮ.reflection
  have hS : S v = w := Submodule.reflection_sub hnorm
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map S fun x hx ↦ by simpa using hx
  symm
  calc ∫ u, Complex.exp ((⟪w, (u : E)⟫_ℝ : ℂ) * Complex.I) ∂σ
      = ∫ u, Complex.exp ((⟪w, (u : E)⟫_ℝ : ℂ) * Complex.I) ∂(σ.map g) := by
          rw [S.map_uniformSphereMeasure]
    _ = ∫ u, Complex.exp ((⟪w, (g u : E)⟫_ℝ : ℂ) * Complex.I) ∂σ :=
          integral_map (S.continuous.measurable.subtype_map _).aemeasurable (by fun_prop)
    _ = ∫ u, Complex.exp ((⟪v, (u : E)⟫_ℝ : ℂ) * Complex.I) ∂σ :=
          integral_congr_ae (.of_forall fun u ↦ by
            dsimp only [g]; rw [Subtype.map_coe, ← hS, S.inner_map_map])

/-- **Radial disintegration theorem**: every finite Borel measure `μ` on a nontrivial
finite-dimensional real inner product space `E` invariant under all `T : E ≃ₗᵢ[ℝ] E` equals
`radialLiftMeasure (μ.map norm)`. -/
theorem eq_radialLiftMeasure_of_linearIsometryEquiv_invariant [Nontrivial E]
    (μ : Measure E) [IsFiniteMeasure μ] (hinv : ∀ T : E ≃ₗᵢ[ℝ] E, μ.map T = μ) :
    μ = radialLiftMeasure (E := E) (μ.map norm) := by
  set σ := TauCeti.Probability.uniformSphereMeasure E
  have : IsFiniteMeasure (μ.map norm) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hconst : ∀ u : sphere (0 : E) 1, charFun μ ξ = charFun μ (‖ξ‖ • (u : E)) := fun u ↦
    charFun_eq_of_norm_eq_of_linearIsometryEquiv_invariant hinv <| by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg ξ), norm_eq_of_mem_sphere u, mul_one]
  have hint_prod : Integrable (Function.uncurry fun (u : sphere (0 : E) 1) (x : E) ↦
      Complex.exp ((⟪x, ‖ξ‖ • (u : E)⟫_ℝ : ℂ) * Complex.I)) (σ.prod μ) :=
    Integrable.of_bound (by fun_prop : Continuous fun p : sphere (0 : E) 1 × E ↦
        Complex.exp ((⟪p.2, ‖ξ‖ • (p.1 : E)⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable 1
      (.of_forall fun p ↦ by
        change ‖Complex.exp ((⟪p.2, ‖ξ‖ • (p.1 : E)⟫_ℝ : ℂ) * Complex.I)‖ ≤ 1
        rw [Complex.norm_exp_ofReal_mul_I])
  have hint_rad : Integrable (fun p : ℝ × sphere (0 : E) 1 ↦
      Complex.exp ((⟪p.1 • (p.2 : E), ξ⟫_ℝ : ℂ) * Complex.I)) ((μ.map norm).prod σ) :=
    Integrable.of_bound (by fun_prop : Continuous fun p : ℝ × sphere (0 : E) 1 ↦
        Complex.exp ((⟪p.1 • (p.2 : E), ξ⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable 1
      (.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hrad_cont : Continuous fun r : ℝ ↦
      ∫ u : sphere (0 : E) 1, Complex.exp ((⟪r • (u : E), ξ⟫_ℝ : ℂ) * Complex.I) ∂σ :=
    continuous_of_dominated (F := fun (r : ℝ) (u : sphere (0 : E) 1) ↦
        Complex.exp ((⟪r • (u : E), ξ⟫_ℝ : ℂ) * Complex.I))
      (bound := fun _ ↦ (1 : ℝ)) (fun _ ↦ by fun_prop)
      (fun _ ↦ .of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      (integrable_const 1) (.of_forall fun _ ↦ by fun_prop)
  calc charFun μ ξ = ∫ _u : sphere (0 : E) 1, charFun μ ξ ∂σ := by simp
    _ = ∫ u : sphere (0 : E) 1, charFun μ (‖ξ‖ • (u : E)) ∂σ :=
        integral_congr_ae (.of_forall hconst)
    _ = ∫ x, (∫ u : sphere (0 : E) 1,
          Complex.exp ((⟪x, ‖ξ‖ • (u : E)⟫_ℝ : ℂ) * Complex.I) ∂σ) ∂μ := by
        simp_rw [charFun_apply]; exact integral_integral_swap hint_prod
    _ = ∫ x, (∫ u : sphere (0 : E) 1,
          Complex.exp ((⟪‖x‖ • (u : E), ξ⟫_ℝ : ℂ) * Complex.I) ∂σ) ∂μ :=
        integral_congr_ae (.of_forall fun x ↦ by
          have h1 : ∀ u : sphere (0 : E) 1, ⟪x, ‖ξ‖ • (u : E)⟫_ℝ = ⟪‖ξ‖ • x, (u : E)⟫_ℝ := fun u ↦
            by rw [inner_smul_right, inner_smul_left]; simp
          have h2 : ∀ u : sphere (0 : E) 1, ⟪‖x‖ • (u : E), ξ⟫_ℝ = ⟪‖x‖ • ξ, (u : E)⟫_ℝ := fun u ↦
            by rw [inner_smul_left, inner_smul_left, real_inner_comm (u : E) ξ]
          simp_rw [h1, h2]
          exact integral_sphere_cexp_inner_eq_of_norm_eq (by simp [norm_smul, mul_comm]))
    _ = ∫ r, (∫ u : sphere (0 : E) 1,
          Complex.exp ((⟪r • (u : E), ξ⟫_ℝ : ℂ) * Complex.I) ∂σ) ∂(μ.map norm) :=
        (integral_map continuous_norm.measurable.aemeasurable hrad_cont.aestronglyMeasurable).symm
    _ = charFun (radialLiftMeasure (E := E) (μ.map norm)) ξ := by
        rw [charFun_apply, integral_radialLiftMeasure hint_rad (by fun_prop)]

/-- The equilibrium measure `μ` of `Metric.closedBall (0 : E) R` disintegrates radially as
`μ = radialLiftMeasure (μ.map norm)`. -/
theorem isEquilibriumMeasure_closedBall_eq_radialLiftMeasure [Nontrivial E] {R : ℝ}
    {μ : Measure E} (hμ : IsEquilibriumMeasure (closedBall (0 : E) R) μ) :
    μ = radialLiftMeasure (E := E) (μ.map norm) :=
  have := hμ.1
  eq_radialLiftMeasure_of_linearIsometryEquiv_invariant μ fun T ↦
    map_linearIsometryEquiv_eq_of_isEquilibriumMeasure_closedBall T hμ

/-- If `r ∈ (μ.map norm).support` for the equilibrium measure `μ` of `closedBall (0 : E) R`, then
`expPotential μ x = expEnergy μ` for every `x` with `‖x‖ = r`. -/
theorem expPotential_eq_expEnergy_of_mem_support_map_norm {R : ℝ} {μ : Measure E}
    (hμ : IsEquilibriumMeasure (closedBall (0 : E) R) μ) {r : ℝ}
    (hr : r ∈ (μ.map norm).support) {x : E} (hx : ‖x‖ = r) : expPotential μ x = expEnergy μ := by
  have := hμ.1
  have hsupp_compact : IsCompact μ.support := (isCompact_closedBall (0 : E) R).of_isClosed_subset
    Measure.isClosed_support
    (Measure.support_subset_of_isClosed isClosed_closedBall (mem_ae_iff.mpr hμ.2.1))
  have hmap_supp : (μ.map norm).support = norm '' μ.support := by
    rw [Measure.support_map_eq_closure_image μ Measure.support_mem_ae continuous_norm,
      (hsupp_compact.image continuous_norm).isClosed.closure_eq]
  obtain ⟨y, hy_supp, hy_norm⟩ := hmap_supp ▸ hr
  rw [expPotential_eq_of_norm_eq_of_linearIsometryEquiv_invariant
    (fun T ↦ map_linearIsometryEquiv_eq_of_isEquilibriumMeasure_closedBall T hμ)
    (hx.trans hy_norm.symm)]
  exact expPotential_eq_expEnergy_on_support hμ.2.1
    ((isEquilibriumMeasure_iff_forall_le_expPotential hμ.2.1).mp hμ) y hy_supp

end RadialDisintegration

end IsometryAndRadial

/-! ### Discrete `h`-net approximation bound -/

section NetBound

variable {E : Type*} [NormedAddCommGroup E]

private def netProj (h : ℝ) (y₀ : E) : List E → E → E
  | [], _ => y₀
  | y :: ys, x => if ‖x - y‖ ≤ h then y else netProj h y₀ ys x

private lemma netProj_mem (h : ℝ) {F : Set E} {y₀ : E} (hy₀ : y₀ ∈ F) :
    ∀ {l : List E}, (∀ y ∈ l, y ∈ F) → ∀ x : E, netProj h y₀ l x ∈ F
  | [], _, _ => hy₀
  | y :: ys, hl, x => by
      dsimp only [netProj]; split_ifs
      · exact hl y (List.mem_cons_self ..)
      · exact netProj_mem h hy₀ (fun z hz ↦ hl z (List.mem_cons_of_mem y hz)) x

private lemma norm_sub_netProj_le (h : ℝ) (y₀ : E) :
    ∀ {l : List E} {x : E}, (∃ y ∈ l, ‖x - y‖ ≤ h) → ‖x - netProj h y₀ l x‖ ≤ h
  | [], _, ⟨_, hmem, _⟩ => by simp at hmem
  | y :: ys, x, ⟨z, hz, hxz⟩ => by
      dsimp only [netProj]; split_ifs with hxy
      · exact hxy
      · rcases List.mem_cons.mp hz with rfl | hzys
        · exact absurd hxz hxy
        · exact norm_sub_netProj_le h y₀ ⟨z, hzys, hxz⟩

variable [MeasurableSpace E] [BorelSpace E]

private lemma measurable_netProj (h : ℝ) (y₀ : E) (l : List E) : Measurable (netProj h y₀ l) := by
  induction l with
  | nil => exact measurable_const
  | cons y ys ih =>
      exact Measurable.ite
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
        measurable_const ih

/-- **Finite `h`-net bound for maximum diversity**: if `F ⊆ K` is a finite `h`-net of a nonempty
bounded set `K : Set E` (`∀ x ∈ K, ∃ y ∈ F, ‖x - y‖ ≤ h`), then
`maxDiversity F ≤ maxDiversity K ≤ exp (2 * h) * maxDiversity F`. -/
theorem maxDiversity_le_exp_mul_maxDiversity_of_net {K F : Set E} {h : ℝ}
    (hK : Bornology.IsBounded K) (hKne : K.Nonempty) (hF_fin : F.Finite) (hF_sub : F ⊆ K)
    (hnet : ∀ x ∈ K, ∃ y ∈ F, ‖x - y‖ ≤ h) :
    maxDiversity F ≤ maxDiversity K ∧ maxDiversity K ≤ Real.exp (2 * h) * maxDiversity F := by
  obtain ⟨x₀, hx₀⟩ := hKne; obtain ⟨y₀, hy₀F, _⟩ := hnet x₀ hx₀
  have hFne : F.Nonempty := ⟨y₀, hy₀F⟩
  refine ⟨maxDiversity_mono hFne hK hF_sub, ?_⟩
  let l : List E := hF_fin.toFinset.toList
  have hl_mem : ∀ y, y ∈ l ↔ y ∈ F := fun y ↦ by simp [l, hF_fin.mem_toFinset]
  let T : E → E := netProj h y₀ l
  have hT_meas : Measurable T := measurable_netProj h y₀ l
  have hT_mem : ∀ x, T x ∈ F := netProj_mem h hy₀F fun y hy ↦ (hl_mem y).mp hy
  have hT_dist : ∀ x ∈ K, ‖x - T x‖ ≤ h := fun x hx ↦
    let ⟨y, hyF, hxy⟩ := hnet x hx; norm_sub_netProj_le h y₀ ⟨y, (hl_mem y).mpr hyF, hxy⟩
  have henergy_le : minExpEnergy F ≤ Real.exp (2 * h) * minExpEnergy K := by
    rw [← div_le_iff₀' (Real.exp_pos _), minExpEnergy_def K]
    refine le_csInf ⟨expEnergy (Measure.dirac x₀), Measure.dirac x₀,
      Measure.dirac.isProbabilityMeasure, dirac_compl_eq_zero hx₀, rfl⟩ ?_
    rintro _ ⟨μ, hμ, hμK, rfl⟩; rw [div_le_iff₀' (Real.exp_pos _)]
    have hTF : (μ.map T) Fᶜ = 0 := by
      rw [Measure.map_apply hT_meas hF_fin.isClosed.measurableSet.compl,
        show T ⁻¹' Fᶜ = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun x (hx : T x ∉ F) ↦
          hx (hT_mem x), measure_empty]
    have hae : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμK
    have hker : ∀ x ∈ K, ∀ y ∈ K,
        Real.exp (-‖T x - T y‖) ≤ Real.exp (2 * h) * Real.exp (-‖x - y‖) := fun x hx y hy ↦ by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 : ‖x - y‖ ≤ ‖x - T x‖ + ‖(T x - T y) + (T y - y)‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - T x) ((T x - T y) + (T y - y))
      have h2 : ‖T y - y‖ ≤ h := by rw [norm_sub_rev]; exact hT_dist y hy
      linarith [norm_add_le (T x - T y) (T y - y), hT_dist x hx]
    have hpot_le : ∀ x ∈ K, expPotential (μ.map T) (T x) ≤ Real.exp (2 * h) * expPotential μ x :=
      fun x hx ↦ by
      have hc : Continuous fun z : E ↦ Real.exp (-‖T x - z‖) :=
        Real.continuous_exp.comp (continuous_const.sub continuous_id).norm.neg
      rw [expPotential_def, expPotential_def,
        integral_map hT_meas.aemeasurable hc.aestronglyMeasurable, ← integral_const_mul]
      refine integral_mono_ae (Integrable.of_bound (hc.measurable.comp hT_meas).aestronglyMeasurable
        1 (.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _))))
        ((integrable_exp_neg_norm_sub μ x).const_mul _) ?_
      filter_upwards [hae] with y hy using hker x hx y hy
    refine (csInf_le (bddBelow_energySet F) ⟨μ.map T, inferInstance, hTF, rfl⟩).trans ?_
    rw [expEnergy_def, expEnergyBilin_def, expEnergy_def, expEnergyBilin_def,
      integral_map hT_meas.aemeasurable (continuous_expPotential _).aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_mono_ae
      (Integrable.of_bound ((continuous_expPotential _).measurable.comp
        hT_meas).aestronglyMeasurable 1 (.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (expPotential_nonneg _ _)]
          exact expPotential_le_one _ _))
      ((integrable_expPotential μ μ).const_mul _) ?_
    filter_upwards [hae] with x hx using hpot_le x hx
  rw [maxDiversity_def, maxDiversity_def, inv_le_comm₀ (minExpEnergy_pos hK ⟨x₀, hx₀⟩)
    (mul_pos (Real.exp_pos _) (inv_pos.mpr (minExpEnergy_pos (hK.subset hF_sub) hFne)))]
  calc (Real.exp (2 * h) * (minExpEnergy F)⁻¹)⁻¹
      = (Real.exp (2 * h))⁻¹ * minExpEnergy F := by rw [mul_inv, inv_inv, mul_comm]
    _ ≤ (Real.exp (2 * h))⁻¹ * (Real.exp (2 * h) * minExpEnergy K) :=
        mul_le_mul_of_nonneg_left henergy_le (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = minExpEnergy K := inv_mul_cancel_left₀ (Real.exp_pos _).ne' _

end NetBound

/-! ### Non-vacuity and negative witnesses -/

section Witnesses

section SingletonAndNegative

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

private lemma pair_uniform_spec (v : E) :
    let μ : Measure E :=
      ENNReal.ofReal (1 / 2) • Measure.dirac (0 : E) + ENNReal.ofReal (1 / 2) • Measure.dirac v
    IsProbabilityMeasure μ ∧ μ ({0, v} : Set E)ᶜ = 0 ∧
      (∀ x : E, expPotential μ x = (Real.exp (-‖x‖) + Real.exp (-‖x - v‖)) / 2) ∧
      expEnergy μ = (1 + Real.exp (-‖v‖)) / 2 := by
  intro μ
  have := isFiniteMeasure_ofReal_smul (1 / 2) (Measure.dirac (0 : E))
  have := isFiniteMeasure_ofReal_smul (1 / 2) (Measure.dirac v)
  refine ⟨by
      have h := isProbabilityMeasure_convex_combo (μ := Measure.dirac (0 : E))
        (ν := Measure.dirac v) (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h,
    by simp [μ, dirac_compl_eq_zero (show (0 : E) ∈ ({0, v} : Set E) by simp),
        dirac_compl_eq_zero (show v ∈ ({0, v} : Set E) by simp)],
    fun x ↦ by
      rw [show μ = _ from rfl, expPotential_add, expPotential_smul, expPotential_smul,
        ENNReal.toReal_ofReal (by norm_num), expPotential_dirac, expPotential_dirac, sub_zero]
      ring,
    ?_⟩
  rw [expEnergy_def, expEnergyBilin_add_left, expEnergyBilin_add_right, expEnergyBilin_add_right,
    expEnergyBilin_smul_left, expEnergyBilin_smul_right, expEnergyBilin_smul_left,
    expEnergyBilin_smul_right, expEnergyBilin_smul_left, expEnergyBilin_smul_right,
    expEnergyBilin_smul_left, expEnergyBilin_smul_right, ENNReal.toReal_ofReal (by norm_num)]
  simp only [expEnergyBilin_dirac, sub_self, norm_zero, neg_zero, Real.exp_zero, zero_sub,
    norm_neg, sub_zero]; ring

/-- **Singleton witness**: `Measure.dirac x₀` is an equilibrium measure on `{x₀}`. -/
theorem isEquilibriumMeasure_singleton (x₀ : E) :
    IsEquilibriumMeasure ({x₀} : Set E) (Measure.dirac x₀) := by
  refine ⟨Measure.dirac.isProbabilityMeasure, dirac_compl_eq_zero (Set.mem_singleton x₀),
    fun ν hν hνK ↦ ?_⟩
  suffices hν_eq : ν = Measure.dirac x₀ by rw [hν_eq]
  ext s hs
  have h1 : ν (s ∩ {x₀}) = ν s := by
    have hcompl : ν (s \ {x₀}) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hνK
    simpa [hcompl] using measure_inter_add_sdiff s (measurableSet_singleton x₀) (μ := ν)
  rw [← h1, Measure.dirac_apply' x₀ hs]
  by_cases hx : x₀ ∈ s
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx), Set.indicator_of_mem hx,
      Pi.one_apply]
    simpa [hνK] using measure_add_measure_compl (measurableSet_singleton x₀) (μ := ν)
  · rw [Set.inter_singleton_eq_empty.mpr hx, measure_empty, Set.indicator_of_notMem hx]

@[simp] theorem minExpEnergy_singleton (x₀ : E) : minExpEnergy ({x₀} : Set E) = 1 := by
  rw [minExpEnergy_eq_of_isEquilibriumMeasure (isEquilibriumMeasure_singleton x₀), expEnergy_dirac]

@[simp] theorem maxDiversity_singleton (x₀ : E) : maxDiversity ({x₀} : Set E) = 1 := by
  rw [maxDiversity_def, minExpEnergy_singleton, inv_one]

/-- **Negative witness**: `Measure.dirac 0` is not an equilibrium on `{0, v}` for `v ≠ 0`. -/
theorem not_isEquilibriumMeasure_pair_dirac {v : E} (hv : v ≠ 0) :
    ¬ IsEquilibriumMeasure ({0, v} : Set E) (Measure.dirac (0 : E)) := by
  intro h; obtain ⟨hprob, hsupp, _, henergy⟩ := pair_uniform_spec v
  have hle := h.2.2 _ hprob hsupp; rw [expEnergy_dirac, henergy] at hle
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (norm_pos_iff.mpr hv))]

end SingletonAndNegative

section PairWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Two-point witness**: `(1/2) δ₀ + (1/2) δᵥ` is the unique equilibrium measure on `{0, v}`. -/
theorem isEquilibriumMeasure_pair (v : E) :
    IsEquilibriumMeasure ({0, v} : Set E)
      (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : E) +
        ENNReal.ofReal (1 / 2) • Measure.dirac v) := by
  obtain ⟨hprob, hsupp, hpot, henergy⟩ := pair_uniform_spec v
  rw [isEquilibriumMeasure_iff_forall_le_expPotential hsupp, henergy]
  intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx
  · rw [hpot 0]; simp
  · rw [Set.mem_singleton_iff.mp hx, hpot v]; simp [add_comm]

/-- Minimum exponential energy of `{0, v}` is `(1 + exp (-‖v‖)) / 2`. -/
theorem minExpEnergy_pair (v : E) : minExpEnergy ({0, v} : Set E) = (1 + Real.exp (-‖v‖)) / 2 := by
  rw [minExpEnergy_eq_of_isEquilibriumMeasure (isEquilibriumMeasure_pair v),
    (pair_uniform_spec v).2.2.2]

/-- Maximum diversity of `{0, v}` is `2 / (1 + exp (-‖v‖))`. -/
theorem maxDiversity_pair (v : E) : maxDiversity ({0, v} : Set E) = 2 / (1 + Real.exp (-‖v‖)) := by
  rw [maxDiversity_def, minExpEnergy_pair, inv_div]

end PairWitness

end Witnesses

end PaperLib.ExponentialPotential
