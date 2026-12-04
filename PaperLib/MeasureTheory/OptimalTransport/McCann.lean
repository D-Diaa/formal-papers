/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

import Mathlib.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Distributions.Beta.Cdf

/-!
# Spherical Uniform Distribution and McCann's Monotone Transport Theorem

This module develops the multivariate **spherical uniform distribution** (Hallin, del Barrio,
Cuesta-Albertos, and Matrán, 2021) on finite-dimensional real inner product spaces, proves
**McCann's (1995) existence and uniqueness theorem** for convex-gradient measure-preserving maps
without finite-moment assumptions on the source (or target) measure, and constructs the canonical
**center-outward distribution map**, all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Spherical uniform distribution (`ProbabilityTheory.sphericalUniformMeasure`)**:
   On any finite-dimensional real inner product space `E`, `sphericalUniformMeasure E` is the
   pushforward of `(volume.restrict (Set.Icc (0 : ℝ) 1)).prod (uniformSphereMeasure E)` along the
   polar map `(r, u) ↦ r • (u : E)`. We establish probability-measure status on `[Nontrivial E]`,
   almost-everywhere confinement to the open unit ball `Metric.ball 0 1`, `Lᵖ` integrability for
   all `p : ℝ≥0∞`, radial and directional marginals, absolute continuity with respect to additive
   Haar measures, orthogonal invariance (`LinearIsometryEquiv.map_sphericalUniformMeasure`),
   coincidence with `TauCeti.Probability.uniformBallMeasure 0 1` in dimension `1`
   (`sphericalUniformMeasure_eq_uniformBallMeasure_of_finrank_eq_one`), and strict separation from
   `uniformBallMeasure 0 1` in dimension `d ≥ 2` and specifically on `EuclideanSpace ℝ (Fin 2)` via
   radial expectations (`1 / 2` vs `2 / 3`, `sphericalUniformMeasure_ne_uniformBallMeasure_finTwo`).
2. **McCann's (1995) monotone rearrangement without moment assumptions**:
   - **Existence (`MeasureTheory.exists_convex_gradient_hasLaw_of_absolutelyContinuous` and
     `MeasureTheory.exists_convex_gradient_hasLaw_of_compact_support`)**: For any Borel probability
     measures `μ, ν` on `E` with `μ ≪ ρ` (`[ρ.IsAddHaarMeasure]`) and **zero** finite-moment
     assumptions on `μ` (and either arbitrary `ν` or compactly supported `ν` bounded `ν`-a.e. in
     norm by `R ≥ 0`), exhausting by open balls, extracting a tight coupling limit via
     `TauCeti.exists_isCoupling_tendsto_of_isTightMeasureSet`, preserving cyclical monotonicity of
     the support under narrow convergence, and applying Rockafellar's theorem together with
     `TauCeti.eq_graphPlan_gradient_of_ae_mem_subdifferential` yields a proper lower semicontinuous
     convex potential `u : E → EReal` (`∀ x, u x ≠ ⊥`) finite near `μ`-a.e. `x` whose gradient
     `∇ (fun x ↦ (u x).toReal)` is differentiable `μ`-a.e. and pushes `μ` to `ν` (and satisfies
     `‖∇ (fun x' ↦ (u x').toReal) x‖ ≤ R` `μ`-a.e. under target radius bound `R`).
   - **Uniqueness (`MeasureTheory.gradient_ae_eq_gradient_of_hasLaw_of_absolutelyContinuous`)**:
     For any finite Borel measure `μ` with `μ ≪ ρ` and any target `ν` (with **zero** moment
     assumptions on `μ` or `ν`), any two convex potentials `u, v : E → EReal` (`≠ ⊥`) finite and
     differentiable `μ`-a.e. whose gradients both have law `ν` under `μ` satisfy
     `∇ (fun x ↦ (u x).toReal) =ᵐ[μ] ∇ (fun x ↦ (v x).toReal)`, proved via Fenchel–Young sandwich
     inequalities and `ℚ`-sublevel measure comparison.
3. **Canonical center-outward distribution map (`MeasureTheory.centerOutwardMap`)**:
   Canonical convex-gradient transport map pushing any probability measure `μ ≪ ρ` on a nontrivial
   finite-dimensional inner product space `E` to `sphericalUniformMeasure E`, with `HasLaw`, open
   unit-ball confinement (`∀ᵐ x ∂μ, ‖centerOutwardMap μ x‖ < 1`), `μ`-a.e. uniqueness, quadratic
   optimality under `MemLp id 2 μ` (`isKantorovichOptimalTransportMap_centerOutwardMap`),
   the general univariate formula `centerOutwardMap μ =ᵐ[μ] fun x ↦ 2 * cdf μ x - 1` on `ℝ`
   (`centerOutwardMap_real_ae_eq_two_mul_cdf_sub_one`), and explicit `1D` (`Unif[0, 1]`)
   witnesses.

## Main definitions

- `ProbabilityTheory.sphericalUniformMeasure`: the spherical uniform distribution on the unit ball
  of a finite-dimensional real inner product space `E`.
- `MeasureTheory.centerOutwardPotential`: canonical proper lower semicontinuous convex potential
  pushing a Lebesgue-absolutely-continuous probability measure `μ` to `sphericalUniformMeasure E`.
- `MeasureTheory.centerOutwardMap`: canonical center-outward distribution map
  `∇ (fun x ↦ (centerOutwardPotential μ x).toReal)`.

## Main results

- `ProbabilityTheory.isProbabilityMeasure_sphericalUniformMeasure`,
  `ProbabilityTheory.ae_norm_lt_one_sphericalUniformMeasure`,
  `ProbabilityTheory.ae_mem_ball_zero_one_sphericalUniformMeasure`,
  `ProbabilityTheory.memLp_id_sphericalUniformMeasure`,
  `ProbabilityTheory.sphericalUniformMeasure_absolutelyContinuous`,
  `ProbabilityTheory.map_norm_sphericalUniformMeasure`,
  `ProbabilityTheory.integral_norm_sphericalUniformMeasure`,
  `LinearIsometryEquiv.map_sphericalUniformMeasure`,
  `ProbabilityTheory.sphericalUniformMeasure_eq_uniformBallMeasure_of_finrank_eq_one`,
  `ProbabilityTheory.sphericalUniformMeasure_ne_uniformBallMeasure_finTwo`.
- `MeasureTheory.exists_convex_gradient_hasLaw_of_absolutelyContinuous`,
  `MeasureTheory.exists_convex_gradient_hasLaw_of_compact_support`,
  `MeasureTheory.gradient_ae_eq_gradient_of_hasLaw_of_absolutelyContinuous`.
- `MeasureTheory.centerOutwardMap_hasLaw`, `MeasureTheory.map_centerOutwardMap`,
  `MeasureTheory.centerOutwardMap_ae_norm_lt_one`,
  `MeasureTheory.centerOutwardMap_ae_mem_ball`, `MeasureTheory.centerOutwardMap_ae_unique`,
  `MeasureTheory.isKantorovichOptimalTransportMap_centerOutwardMap`,
  `MeasureTheory.centerOutwardMap_real_ae_eq_two_mul_cdf_sub_one`,
  `MeasureTheory.centerOutwardMap_restrict_Icc_zero_one`.

## References

- Robert J. McCann (1995), *Existence and uniqueness of monotone measure-preserving maps*,
  Duke Mathematical Journal 80(2), 309–324, DOI `10.1215/s0012-7094-95-08013-2`.
- Marc Hallin, Eustasio del Barrio, Juan Cuesta-Albertos, and Carlos Matrán (2021),
  *Distribution and quantile functions, ranks and signs in dimension d: A measure transportation
  approach*, The Annals of Statistics 49(2), 1139–1165, DOI `10.1214/20-aos1996`.
- Yann Brenier (1991), *Polar factorization and monotone rearrangement of vector-valued
  functions*, Communications on Pure and Applied Mathematics 44(4), 375–417,
  DOI `10.1002/cpa.3160440402`.
- R. Tyrrell Rockafellar (1970), *Convex Analysis*, Princeton University Press,
  DOI `10.1515/9781400873173`.
- Cédric Villani (2003), *Topics in Optimal Transportation*, Graduate Studies in Mathematics 58,
  American Mathematical Society, DOI `10.1090/gsm/058`.
- Cédric Villani (2009), *Optimal Transport: Old and New*, Grundlehren der mathematischen
  Wissenschaften 338, Springer-Verlag, DOI `10.1007/978-3-540-71050-9`.

## Tags

optimal transport, McCann theorem, spherical uniform distribution, center-outward map,
convex potential
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology Gradient RealInnerProductSpace

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

/-! ### 1. The Spherical Uniform Distribution -/

section SphericalUniform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma isProbabilityMeasure_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma measurable_polar_smul :
    Measurable (fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) :=
  (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable

variable (E) in
/-- The **spherical uniform distribution** on the unit ball of a finite-dimensional real inner
product space `E`: the pushforward of `(volume.restrict (Set.Icc (0 : ℝ) 1)).prod
(uniformSphereMeasure E)` along the polar map `(r, u) ↦ r • (u : E)`. A random vector with law
`sphericalUniformMeasure E` has radius uniformly distributed on `[0, 1]` independent of its unit
direction uniformly distributed on `Metric.sphere (0 : E) 1`. -/
@[expose]
def sphericalUniformMeasure : Measure E :=
  ((volume.restrict (Icc (0 : ℝ) 1)).prod (uniformSphereMeasure E)).map
    (fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E))

variable (E) in
/-- Definitional equation for `ProbabilityTheory.sphericalUniformMeasure`. -/
theorem sphericalUniformMeasure_def :
    sphericalUniformMeasure E =
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (uniformSphereMeasure E)).map
        (fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) :=
  rfl

/-- In dimension zero (`Subsingleton E`), the unit sphere is empty and `sphericalUniformMeasure E`
is the zero measure. -/
@[simp]
theorem sphericalUniformMeasure_of_subsingleton [Subsingleton E] :
    sphericalUniformMeasure E = 0 := by
  have hzero : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
  simp [sphericalUniformMeasure_def, hzero]

/-- `sphericalUniformMeasure E` is always a finite measure. -/
instance isFiniteMeasure_sphericalUniformMeasure :
    IsFiniteMeasure (sphericalUniformMeasure E) := by
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  rw [sphericalUniformMeasure_def]
  exact Measure.isFiniteMeasure_map _ _

/-- In every positive dimension (`[Nontrivial E]`), `sphericalUniformMeasure E` is a probability
measure. -/
instance isProbabilityMeasure_sphericalUniformMeasure [Nontrivial E] :
    IsProbabilityMeasure (sphericalUniformMeasure E) := by
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  rw [sphericalUniformMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_polar_smul.aemeasurable).mpr inferInstance

/-- A vector drawn from `sphericalUniformMeasure E` has norm strictly less than `1` almost
everywhere. -/
theorem ae_norm_lt_one_sphericalUniformMeasure :
    ∀ᵐ x ∂sphericalUniformMeasure E, ‖x‖ < 1 := by
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  rw [sphericalUniformMeasure_def,
    ae_map_iff measurable_polar_smul.aemeasurable
      (measurableSet_lt measurable_norm measurable_const)]
  have hIoo : ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) 1)), r ∈ Ioo (0 : ℝ) 1 := by
    have h0 : (volume.restrict (Icc (0 : ℝ) 1)) {(0 : ℝ)} = 0 :=
      measure_mono_null (fun _ hx ↦ hx) (by simp)
    have h1 : (volume.restrict (Icc (0 : ℝ) 1)) {(1 : ℝ)} = 0 :=
      measure_mono_null (fun _ hx ↦ hx) (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      compl_mem_ae_iff.mpr h0, compl_mem_ae_iff.mpr h1] with r hr hr0 hr1
    exact ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), lt_of_le_of_ne hr.2 hr1⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hIoo] with p hp
  rw [norm_smul, Real.norm_of_nonneg hp.1.le, norm_eq_of_mem_sphere p.2, mul_one]
  exact hp.2

/-- A vector drawn from `sphericalUniformMeasure E` lies in the open unit ball `Metric.ball 0 1`
almost everywhere. -/
theorem ae_mem_ball_zero_one_sphericalUniformMeasure :
    ∀ᵐ x ∂sphericalUniformMeasure E, x ∈ ball (0 : E) 1 := by
  simpa only [mem_ball_zero_iff] using ae_norm_lt_one_sphericalUniformMeasure (E := E)

/-- A vector drawn from `sphericalUniformMeasure E` is nonzero almost everywhere. -/
theorem ae_ne_zero_sphericalUniformMeasure :
    ∀ᵐ x ∂sphericalUniformMeasure E, x ≠ 0 := by
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  rw [sphericalUniformMeasure_def]
  refine (ae_map_iff (p := fun x : E ↦ x ≠ 0) measurable_polar_smul.aemeasurable
    (measurableSet_singleton (0 : E)).compl).mpr ?_
  have hpos : ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) 1)), 0 < r := by
    have h0 : (volume.restrict (Icc (0 : ℝ) 1)) {(0 : ℝ)} = 0 :=
      measure_mono_null (fun _ hx ↦ hx) (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Icc, compl_mem_ae_iff.mpr h0] with r hr hr0
    exact lt_of_le_of_ne hr.1 (Ne.symm hr0)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpos] with p hp
  exact smul_ne_zero hp.ne' (ne_zero_of_mem_sphere one_ne_zero p.2)

/-- `sphericalUniformMeasure E` has finite moments of every order `p : ℝ≥0∞`. -/
theorem memLp_id_sphericalUniformMeasure (p : ℝ≥0∞) :
    MemLp id p (sphericalUniformMeasure E) :=
  .of_bound aestronglyMeasurable_id 1
    (ae_norm_lt_one_sphericalUniformMeasure.mono fun _ hx ↦ hx.le)

/-- `sphericalUniformMeasure E` is absolutely continuous with respect to Lebesgue measure `volume`.
In dimension `d ≥ 1`, its density on `ball 0 1 \ {0}` is proportional to `‖x‖ ^ (1 - d)`. -/
theorem sphericalUniformMeasure_absolutelyContinuous :
    sphericalUniformMeasure E ≪ (volume : Measure E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [sphericalUniformMeasure_of_subsingleton]
    exact Measure.AbsolutelyContinuous.zero _
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  refine Measure.AbsolutelyContinuous.mk fun s hsm hs ↦ ?_
  rw [sphericalUniformMeasure_def, Measure.map_apply measurable_polar_smul hsm,
    Measure.prod_apply (measurable_polar_smul hsm)]
  have hpol : ∫⁻ x : E, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(volume : Measure E) = 0 := by
    rw [lintegral_indicator_const hsm, one_mul]
    exact hs
  rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (f := s.indicator fun _ ↦ (1 : ℝ≥0∞)) (measurable_const.indicator hsm)] at hpol
  have hm_rad : Measurable fun u : sphere (0 : E) 1 ↦
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • (u : E)) := by
    refine Measurable.lintegral_prod_right'
      (f := fun p : sphere (0 : E) 1 × ℝ ↦
        ENNReal.ofReal (p.2 ^ (Module.finrank ℝ E - 1)) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 • (p.1 : E))) ?_
    exact (Measurable.ennreal_ofReal (by fun_prop)).mul
      ((measurable_const.indicator hsm).comp
        (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable)
  have hae_sph : ∀ᵐ (u : sphere (0 : E) 1) ∂(volume : Measure E).toSphere,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • (u : E))) = 0 :=
    (lintegral_eq_zero_iff hm_rad).mp hpol
  have hae_unif : ∀ᵐ (u : sphere (0 : E) 1) ∂uniformSphereMeasure E,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • (u : E))) = 0 := by
    rw [uniformSphereMeasure_def]
    exact (Measure.AbsolutelyContinuous.rfl.smul_left _).ae_le hae_sph
  have hprod_eq :
      ∫⁻ r in Icc (0 : ℝ) 1, uniformSphereMeasure E (Prod.mk r ⁻¹'
          ((fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) ⁻¹' s)) =
        ∫⁻ u : sphere (0 : E) 1, (volume.restrict (Icc (0 : ℝ) 1))
          {r : ℝ | r • (u : E) ∈ s} ∂uniformSphereMeasure E := by
    rw [← Measure.prod_apply (measurable_polar_smul hsm), ← Measure.prod_swap,
      Measure.map_apply measurable_swap (measurable_polar_smul hsm),
      Measure.prod_apply (measurable_swap (measurable_polar_smul hsm))]
    rfl
  rw [hprod_eq]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hae_unif] with u hu
  have hr_ae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • (u : E)) = 0 :=
    (lintegral_eq_zero_iff ((Measurable.ennreal_ofReal (by fun_prop)).mul
      ((measurable_const.indicator hsm).comp (by fun_prop)))).mp hu
  have hr_notMem : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r • (u : E) ∉ s := by
    filter_upwards [hr_ae, ae_restrict_mem measurableSet_Ioi] with r hr0 hrpos hmem
    have hpow : 0 < ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) :=
      ENNReal.ofReal_pos.mpr (pow_pos hrpos _)
    simp only [indicator_of_mem hmem, mul_one] at hr0
    exact hpow.ne' hr0
  have hr_Icc : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), r • (u : E) ∉ s := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hr_notMem
  simpa only [Pi.zero_apply, not_not] using ae_iff.mp hr_Icc

/-- On `[Nontrivial E]`, the radial pushforward `(sphericalUniformMeasure E).map (‖·‖)` is the
uniform probability measure `volume.restrict (Set.Icc (0 : ℝ) 1)` on `[0, 1]`. -/
@[simp, grind =]
theorem map_norm_sphericalUniformMeasure [Nontrivial E] :
    (sphericalUniformMeasure E).map (‖·‖) = volume.restrict (Icc (0 : ℝ) 1) := by
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  rw [sphericalUniformMeasure_def, Measure.map_map measurable_norm measurable_polar_smul]
  have hae : ((‖·‖) ∘ fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) =ᵐ[(volume.restrict
      (Icc (0 : ℝ) 1)).prod (uniformSphereMeasure E)] Prod.fst := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with p hp
    simp only [Function.comp_apply, norm_smul, Real.norm_of_nonneg hp.1,
      norm_eq_of_mem_sphere p.2, mul_one]
  rw [Measure.map_congr hae, Measure.map_fst_prod, measure_univ, one_smul]

/-- On `[Nontrivial E]`, the expected Euclidean norm under `sphericalUniformMeasure E` equals
`1 / 2` in every positive dimension. -/
theorem integral_norm_sphericalUniformMeasure [Nontrivial E] :
    ∫ x, ‖x‖ ∂sphericalUniformMeasure E = 1 / 2 := by
  have hm := map_norm_sphericalUniformMeasure (E := E)
  calc ∫ x, ‖x‖ ∂sphericalUniformMeasure E
      = ∫ r, r ∂(sphericalUniformMeasure E).map (‖·‖) :=
        (integral_map measurable_norm.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ r in Icc (0 : ℝ) 1, r := by rw [hm]
    _ = ∫ r in (0 : ℝ)..1, r := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          Measure.restrict_congr_set Ioc_ae_eq_Icc]
    _ = 1 / 2 := by
        rw [integral_id]
        norm_num

end SphericalUniform

end ProbabilityTheory

namespace LinearIsometryEquiv

open ProbabilityTheory TauCeti TauCeti.Probability

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Orthogonal / isometric invariance of the spherical uniform distribution.** Every linear
isometric equivalence `f : E ≃ₗᵢ[ℝ] F` maps `sphericalUniformMeasure E` to
`sphericalUniformMeasure F`. -/
@[simp, grind =]
theorem map_sphericalUniformMeasure (f : E ≃ₗᵢ[ℝ] F) :
    (sphericalUniformMeasure E).map f = sphericalUniformMeasure F := by
  set sf : sphere (0 : E) 1 → sphere (0 : F) 1 := Subtype.map f fun x hx ↦ by simpa using hx
  have hsf : Measurable sf := f.continuous.measurable.subtype_map _
  rw [sphericalUniformMeasure_def, sphericalUniformMeasure_def,
    Measure.map_map f.continuous.measurable ProbabilityTheory.measurable_polar_smul]
  have hcomp : (f ∘ fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) =
      (fun q : ℝ × sphere (0 : F) 1 ↦ q.1 • (q.2 : F)) ∘ Prod.map id sf := by
    funext ⟨r, u⟩
    simp [sf]
  have := ProbabilityTheory.isProbabilityMeasure_volume_restrict_Icc_zero_one
  rw [hcomp, ← Measure.map_map ProbabilityTheory.measurable_polar_smul
      (measurable_id.prodMap hsf),
    ← Measure.map_prod_map _ _ measurable_id hsf, Measure.map_id, f.map_uniformSphereMeasure]

end LinearIsometryEquiv

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

section DimensionComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `sphericalUniformMeasure E` is symmetric with respect to negation. -/
instance isNegInvariant_sphericalUniformMeasure :
    (sphericalUniformMeasure E).IsNegInvariant :=
  ⟨by
    simpa [Measure.neg_def] using
      (LinearIsometryEquiv.neg ℝ (E := E)).map_sphericalUniformMeasure⟩

/-- The mean of `sphericalUniformMeasure E` is `0`. -/
@[simp, grind =]
theorem integral_id_sphericalUniformMeasure :
    ∫ x, x ∂sphericalUniformMeasure E = 0 :=
  integral_eq_zero_of_odd (g := fun x : E ↦ x) fun _ ↦ rfl

private lemma betaMeasure_one_one_eq_restrict_Icc :
    betaMeasure 1 1 = volume.restrict (Icc (0 : ℝ) 1) := by
  have := isProbabilityMeasureBeta zero_lt_one zero_lt_one
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc_zero_one
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [← ofReal_cdf, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with ht | ht
  · have hempty : Iic t ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨hxt, hx0, -⟩; linarith
    rw [hempty, measure_empty, cdf_betaMeasure_eq zero_lt_one zero_lt_one,
      regularizedIncompleteBeta_eq_zero_of_nonpos one_ne_zero 1 ht.le, ENNReal.ofReal_zero]
  rcases lt_or_ge t 1 with ht1 | ht1
  · have hinter : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨hxt, hx0, _⟩ ↦ ⟨hx0, hxt⟩, fun ⟨hx0, hxt⟩ ↦ ⟨hxt, hx0, hxt.trans ht1.le⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero, cdf_betaMeasure_one_right zero_lt_one ⟨ht, ht1.le⟩,
      Real.rpow_one]
  · have hinter : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
      inter_eq_right.mpr fun x hx ↦ hx.2.trans ht1
    rw [hinter, Real.volume_Icc, sub_zero, cdf_betaMeasure_eq zero_lt_one zero_lt_one,
      regularizedIncompleteBeta_eq_one_of_one_le zero_le_one zero_lt_one ht1]

/-- **Univariate coincidence of spherical and ball uniform laws.** When `Module.finrank ℝ E = 1`,
`sphericalUniformMeasure E` coincides with `uniformBallMeasure (0 : E) 1`. -/
theorem sphericalUniformMeasure_eq_uniformBallMeasure_of_finrank_eq_one
    (hd : Module.finrank ℝ E = 1) :
    sphericalUniformMeasure E = uniformBallMeasure (0 : E) 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : sphere (0 : E) 1 :=
    ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  have hjoint := map_sphereDirection_prod_uniformBallMeasure e (0 : E) zero_lt_one
  simp only [sub_zero, div_one, hd, Nat.cast_one, betaMeasure_one_one_eq_restrict_Icc] at hjoint
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  let recon : sphere (0 : E) 1 × ℝ → E := fun q ↦ q.2 • (q.1 : E)
  have hrecon_meas : Measurable recon :=
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable
  have hmap := congrArg (Measure.map recon) hjoint
  have hswap : ((uniformSphereMeasure E).prod (volume.restrict (Icc (0 : ℝ) 1))).map recon =
      sphericalUniformMeasure E := by
    have hcomp : recon = (fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) ∘ Prod.swap := rfl
    rw [hcomp, ← Measure.map_map measurable_polar_smul measurable_swap, Measure.prod_swap,
      sphericalUniformMeasure_def]
  rw [hswap, Measure.map_map hrecon_meas ((measurable_sphereDirection e).prodMk measurable_norm)]
    at hmap
  have hae_id : (recon ∘ fun x : E ↦ (sphereDirection e x, ‖x‖)) =ᵐ[uniformBallMeasure (0 : E) 1]
      id := by
    have h0_null : (uniformBallMeasure (0 : E) 1) {(0 : E)} = 0 :=
      (uniformBallMeasure_absolutelyContinuous one_ne_zero) (by simp)
    filter_upwards [compl_mem_ae_iff.mpr h0_null] with x hx
    change ‖x‖ • (sphereDirection e x : E) = x
    have hx0 : x ≠ 0 := hx
    rw [coe_sphereDirection_of_ne_zero e hx0, NormedSpace.norm_smul_normalize]
  rw [Measure.map_congr hae_id, Measure.map_id] at hmap
  exact hmap.symm

/-- On `ℝ`, `sphericalUniformMeasure ℝ` equals `uniformBallMeasure (0 : ℝ) 1` (the uniform law on
`(-1, 1)`). -/
@[simp]
theorem sphericalUniformMeasure_real :
    sphericalUniformMeasure ℝ = uniformBallMeasure (0 : ℝ) 1 :=
  sphericalUniformMeasure_eq_uniformBallMeasure_of_finrank_eq_one (Module.finrank_self ℝ)

/-- For `r ≥ 0` on a nontrivial space `E` of dimension `d = Module.finrank ℝ E`, the expected
norm under `uniformBallMeasure (0 : E) r` equals `d * r / (d + 1)`. -/
theorem integral_norm_uniformBallMeasure [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    ∫ x, ‖x‖ ∂uniformBallMeasure (0 : E) r =
      (Module.finrank ℝ E : ℝ) * r / ((Module.finrank ℝ E : ℝ) + 1) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp
  set d := Module.finrank ℝ E
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hrad := map_norm_sub_div_uniformBallMeasure (0 : E) hrpos
  simp only [sub_zero] at hrad
  calc ∫ x, ‖x‖ ∂uniformBallMeasure (0 : E) r
      = ∫ t, r * t ∂(uniformBallMeasure (0 : E) r).map (fun x ↦ ‖x‖ / r) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
        congr 1; funext x; rw [mul_div_cancel₀ _ hrpos.ne']
    _ = r * ∫ t, t ∂betaMeasure d 1 := by rw [hrad, integral_const_mul]
    _ = (d : ℝ) * r / ((d : ℝ) + 1) := by
        rw [integral_id_betaMeasure hd zero_lt_one]
        ring

/-- In dimension `d ≥ 2`, `sphericalUniformMeasure E` differs strictly from
`uniformBallMeasure (0 : E) 1`, because their expected norms are `1 / 2` versus `d / (d + 1)`. -/
theorem sphericalUniformMeasure_ne_uniformBallMeasure_of_one_lt_finrank
    (hd : 1 < Module.finrank ℝ E) :
    sphericalUniformMeasure E ≠ uniformBallMeasure (0 : E) 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  intro heq
  have hint := congrArg (fun m : Measure E ↦ ∫ x, ‖x‖ ∂m) heq
  rw [integral_norm_sphericalUniformMeasure, integral_norm_uniformBallMeasure zero_le_one,
    mul_one] at hint
  have hd_gt : (1 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) + 1 := by linarith
  rw [div_eq_div_iff (by norm_num) hpos.ne'] at hint
  linarith

/-- **Dimension-2 separation witness**: on `EuclideanSpace ℝ (Fin 2)`, `sphericalUniformMeasure`
has radial expectation `1 / 2` whereas `uniformBallMeasure 0 1` has radial expectation `2 / 3`,
so the two distributions are distinct. -/
theorem sphericalUniformMeasure_ne_uniformBallMeasure_finTwo :
    sphericalUniformMeasure (EuclideanSpace ℝ (Fin 2)) ≠
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine sphericalUniformMeasure_ne_uniformBallMeasure_of_one_lt_finrank ?_
  rw [finrank_euclideanSpace_fin]
  omega

end DimensionComparison

end ProbabilityTheory

namespace MeasureTheory

/-! ### 2. McCann's (1995) Monotone Rearrangement Theorem (Zero Moment Assumptions) -/

section McCannTheorem

open TauCeti TauCeti.Probability

/-- Normalized ball-exhaustion sequence of a probability measure `μ` on a second-countable Borel
seminormed space: each `μs k` has bounded support (hence finite second moment) and converges
narrowly to `μ`. -/
private theorem exists_ball_truncation_tendsto_probabilityMeasure
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ] :
    ∃ μs : ℕ → ProbabilityMeasure E,
      (∀ k, MemLp id 2 (μs k : Measure E)) ∧
      Tendsto μs atTop (𝓝 ⟨μ, inferInstance⟩) := by
  have hball_tendsto :
      Tendsto (fun k : ℕ ↦ μ (ball (0 : E) (k + 1))) atTop (𝓝 (μ univ)) := by
    have hU : ⋃ k : ℕ, ball (0 : E) (k + 1) = univ := by
      ext x
      simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact ⟨k, by linarith⟩
    rw [← hU]
    exact tendsto_measure_iUnion_atTop fun a b hab ↦
      ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hab 1)
  rw [measure_univ] at hball_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hball_tendsto.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1)))
  have hpos : ∀ k : ℕ, 0 < μ (ball (0 : E) ((k + N : ℕ) + 1)) :=
    fun k ↦ hN (k + N) (Nat.le_add_left N k)
  let m : ℕ → Measure E := fun k ↦
    (μ (ball (0 : E) ((k + N : ℕ) + 1)))⁻¹ • μ.restrict (ball (0 : E) ((k + N : ℕ) + 1))
  have hm_prob : ∀ k, IsProbabilityMeasure (m k) := fun k ↦ by
    refine ⟨?_⟩
    simp only [m, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hpos k).ne' (measure_ne_top μ _)
  let μs : ℕ → ProbabilityMeasure E := fun k ↦ ⟨m k, hm_prob k⟩
  let μP : ProbabilityMeasure E := ⟨μ, inferInstance⟩
  have hmem2 : ∀ k, MemLp id 2 (μs k : Measure E) := fun k ↦ by
    have : IsProbabilityMeasure (m k) := hm_prob k
    refine MemLp.of_bound aestronglyMeasurable_id (((k + N : ℕ) : ℝ) + 1) ?_
    refine (Measure.AbsolutelyContinuous.rfl.smul_left _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (mem_ball_zero_iff.mp hx).le
  have hlim : Tendsto μs atTop (𝓝 μP) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hmass_toReal :
        Tendsto (fun k : ℕ ↦ (μ (ball (0 : E) ((k + N : ℕ) + 1))).toReal) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ μ (ball (0 : E) ((k + N : ℕ) + 1))) atTop (𝓝 1) :=
        hball_tendsto.comp (tendsto_add_atTop_nat N)
      simpa only [Function.comp_def, ENNReal.toReal_one] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
    have hrestr :
        Tendsto (fun k : ℕ ↦ ∫ x in ball (0 : E) ((k + N : ℕ) + 1), f x ∂μ)
          atTop (𝓝 (∫ x, f x ∂μ)) := by
      simp_rw [← integral_indicator measurableSet_ball]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun _ ↦ f.continuous.aestronglyMeasurable.indicator measurableSet_ball)
        (integrable_const _) (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · by_cases hx : x ∈ ball (0 : E) ((k + N : ℕ) + 1)
        · rw [indicator_of_mem hx]; exact f.norm_coe_le_norm x
        · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg f
      · obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
        refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
        have hx : x ∈ ball (0 : E) ((k + N : ℕ) + 1) := by
          rw [mem_ball_zero_iff]
          have hKk : (K : ℝ) ≤ ((k + N : ℕ) : ℝ) := by
            exact_mod_cast hk.trans (Nat.le_add_right k N)
          linarith
        rw [indicator_of_mem hx]
    have hcongr : (fun k : ℕ ↦ ∫ x, f x ∂(μs k : Measure E)) =
        fun k : ℕ ↦ (μ (ball (0 : E) ((k + N : ℕ) + 1))).toReal⁻¹ *
          ∫ x in ball (0 : E) ((k + N : ℕ) + 1), f x ∂μ := by
      funext k
      change ∫ x, f x ∂m k = _
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rw [hcongr]
    simpa [μP] using (hmass_toReal.inv₀ one_ne_zero).mul hrestr
  exact ⟨μs, hmem2, hlim⟩

/-- Narrow limits of probability couplings with `c`-cyclically monotone support preserve
`c`-cyclical monotonicity of the support whenever `c` is continuous. -/
private theorem isCyclicallyMonotone_support_of_tendsto_probabilityMeasure
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    [TopologicalSpace.PseudoMetrizableSpace (X × Y)]
    {c : X × Y → ℝ} (hc : Continuous c)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {πs : ι → ProbabilityMeasure (X × Y)} {π : ProbabilityMeasure (X × Y)}
    (htend : Tendsto πs l (𝓝 π))
    (hcm : ∀ᶠ i in l, IsCyclicallyMonotone c (πs i : Measure (X × Y)).support) :
    IsCyclicallyMonotone c (π : Measure (X × Y)).support := by
  rw [isCyclicallyMonotone_iff]
  intro m x y hmem σ
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {p : Fin m → X × Y |
      ∑ j : Fin m, c ((p j).1, (p (σ j)).2) < ∑ j : Fin m, c (p j)} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨I, V, hVopen, hVsub⟩ := isOpen_pi_iff.mp hopen (fun j ↦ (x j, y j)) hlt
  have hVpos : ∀ j ∈ I, 0 < (π : Measure (X × Y)) (V j) := fun j hj ↦
    (Measure.mem_support_iff_forall _).mp (hmem j) (V j)
      ((hVopen j hj).1.mem_nhds (hVopen j hj).2)
  have hev_j : ∀ j ∈ I, ∀ᶠ i in l, ∃ z ∈ (πs i : Measure (X × Y)).support, z ∈ V j := by
    intro j hj
    have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto htend (hVopen j hj).1
    have hev_pos : ∀ᶠ i in l, 0 < (πs i : Measure (X × Y)) (V j) :=
      eventually_lt_of_lt_liminf (lt_of_lt_of_le (hVpos j hj) hliminf)
    filter_upwards [hev_pos] with i hi
    by_contra hdisj
    push Not at hdisj
    have hsub : V j ⊆ ((πs i : Measure (X × Y)).support)ᶜ := fun z hz hzs ↦ hdisj z hzs hz
    have hsupp0 : (πs i : Measure (X × Y)) ((πs i : Measure (X × Y)).support)ᶜ = 0 :=
      Measure.measure_compl_support
    exact hi.ne' (measure_mono_null hsub hsupp0)
  have hev_all : ∀ᶠ i in l, ∀ j ∈ I, ∃ z ∈ (πs i : Measure (X × Y)).support, z ∈ V j :=
    (Finset.eventually_all I).mpr hev_j
  have hne : ∀ᶠ i in l, ((πs i : Measure (X × Y)).support).Nonempty := by
    filter_upwards with i
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h1 : (πs i : Measure (X × Y)) univ = 1 := measure_univ
    have h0 : (πs i : Measure (X × Y)) univ = 0 := by
      have := Measure.measure_compl_support (μ := (πs i : Measure (X × Y)))
      rwa [hempty, compl_empty] at this
    exact one_ne_zero (h1.symm.trans h0)
  obtain ⟨i, hi_cm, hi_all, z0, hz0⟩ := (hcm.and (hev_all.and hne)).exists
  let p : Fin m → X × Y := fun j ↦ if hj : j ∈ I then (hi_all j hj).choose else z0
  have hp_supp : ∀ j, p j ∈ (πs i : Measure (X × Y)).support := fun j ↦ by
    dsimp only [p]
    split_ifs with hj
    · exact (hi_all j hj).choose_spec.1
    · exact hz0
  have hp_mem : p ∈ Set.pi (I : Set (Fin m)) V := fun j hj ↦ by
    have hj' : j ∈ I := hj
    simp only [p, dite_eq_left hj']
    exact (hi_all j hj').choose_spec.2
  have hlt' : ∑ j : Fin m, c ((p j).1, (p (σ j)).2) < ∑ j : Fin m, c (p j) := hVsub hp_mem
  have hle := hi_cm.sum_le m (fun j ↦ (p j).1) (fun j ↦ (p j).2) hp_supp σ
  linarith

/-- Rational sublevel-set sandwich lemma: if `g (Tu x) ≤ f x ≤ g (Tv x)` on a full-measure Borel
set `X₁ ⊆ Ω` (`Tu x, Tv x ∈ Y₀`) and `Tu, Tv` push a finite measure `μ` to the same measure `ν`,
then `g (Tu x) = f x` holds for `μ`-almost every `x ∈ X₁`. -/
private theorem ae_eq_of_sandwich_of_hasLaw
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    {Tu Tv : X → Y} (hTu_meas : Measurable Tu) (hTv_meas : Measurable Tv)
    (huν : HasLaw Tu ν μ) (hvν : HasLaw Tv ν μ)
    {Ω X₁ : Set X} {Y₀ : Set Y} (hΩ_open : IsOpen Ω) (hX₁_meas : MeasurableSet X₁)
    (hY₀_meas : MeasurableSet Y₀) (hX₁_sub : X₁ ⊆ Ω ∩ (Tu ⁻¹' Y₀ ∩ Tv ⁻¹' Y₀))
    (hX₁_ae : X₁ ∈ ae μ) {f : X → ℝ} {g : Y → ℝ} (hf_cont : ContinuousOn f Ω)
    (hg_meas : Measurable g)
    (hleft : ∀ x ∈ X₁, g (Tu x) ≤ f x) (hright : ∀ x ∈ X₁, f x ≤ g (Tv x)) :
    ∀ᵐ x ∂μ, x ∈ X₁ ∧ g (Tu x) = f x := by
  set A : ℚ → Set X := fun q ↦ X₁ ∩ (Ω ∩ f ⁻¹' Iio (q : ℝ))
  set B : ℚ → Set Y := fun q ↦ Y₀ ∩ g ⁻¹' Iio (q : ℝ)
  have hA_meas : ∀ q : ℚ, MeasurableSet (A q) := fun q ↦
    hX₁_meas.inter (hf_cont.isOpen_inter_preimage hΩ_open isOpen_Iio).measurableSet
  have hB_meas : ∀ q : ℚ, MeasurableSet (B q) := fun q ↦
    hY₀_meas.inter (hg_meas measurableSet_Iio)
  have hdiff_null : ∀ q : ℚ, μ ((X₁ ∩ Tu ⁻¹' B q) \ A q) = 0 := fun q ↦ by
    have hsub_u : A q ⊆ X₁ ∩ Tu ⁻¹' B q := fun x hx ↦
      ⟨hx.1, (hX₁_sub hx.1).2.1, (hleft x hx.1).trans_lt hx.2.2⟩
    have hsub_v : X₁ ∩ Tv ⁻¹' B q ⊆ A q := fun x hx ↦
      ⟨hx.1, (hX₁_sub hx.1).1, (hright x hx.1).trans_lt hx.2.2⟩
    have hμTu : μ (X₁ ∩ Tu ⁻¹' B q) = ν (B q) := by
      rw [← huν.map_eq, Measure.map_apply hTu_meas (hB_meas q)]
      exact measure_congr (inter_ae_eq_right_of_ae_eq_univ (ae_eq_univ.mpr hX₁_ae))
    have hμTv : μ (X₁ ∩ Tv ⁻¹' B q) = ν (B q) := by
      rw [← hvν.map_eq, Measure.map_apply hTv_meas (hB_meas q)]
      exact measure_congr (inter_ae_eq_right_of_ae_eq_univ (ae_eq_univ.mpr hX₁_ae))
    have heq_meas : μ (A q) = μ (X₁ ∩ Tu ⁻¹' B q) :=
      le_antisymm (measure_mono hsub_u) (by rw [hμTu, ← hμTv]; exact measure_mono hsub_v)
    rw [measure_sdiff hsub_u (hA_meas q).nullMeasurableSet (measure_ne_top μ _), heq_meas,
      tsub_self]
  filter_upwards [hX₁_ae, compl_mem_ae_iff.mpr (measure_iUnion_null hdiff_null)] with x hx₁ hxbad
  refine ⟨hx₁, le_antisymm (hleft x hx₁) (not_lt.mp fun hstrict ↦ ?_)⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hstrict
  exact hxbad (mem_iUnion.mpr
    ⟨q, ⟨hx₁, (hX₁_sub hx₁).2.1, hq1⟩, fun hAq ↦ not_lt.mpr hq2.le hAq.2.2⟩)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} [ρ.IsAddHaarMeasure]
  {μ ν : Measure E}

/-- **McCann's (1995) existence theorem (unconditional target).** Let `μ` and `ν` be Borel
probability measures on a finite-dimensional real inner product space `E` with `μ` absolutely
continuous with respect to an additive Haar measure `ρ` (and **no** moment or support bounds on
either `μ` or `ν`). Then there exists a proper (`∀ x, u x ≠ ⊥` and `∃ x, u x ≠ ⊤`), lower
semicontinuous, convex potential `u : E → EReal`, finite on a neighborhood of `μ`-almost every `x`
with differentiable real representative there, whose gradient `∇ (fun x ↦ (u x).toReal)` pushes
`μ` forward to `ν`. -/
theorem exists_convex_gradient_hasLaw_of_absolutelyContinuous
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ ≪ ρ) :
    ∃ u : E → EReal,
      Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧
      LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧
      (∃ x, u x ≠ ⊤) ∧
      (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧
        DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x) ∧
      HasLaw (∇ fun x ↦ (u x).toReal) ν μ := by
  -- Step 1: Exhaust `μ` and `ν` by ball truncations and extract optimal couplings.
  obtain ⟨μs, hμs2, hμslim⟩ := exists_ball_truncation_tendsto_probabilityMeasure (μ := μ)
  obtain ⟨νs, hνs2, hνslim⟩ := exists_ball_truncation_tendsto_probabilityMeasure (μ := ν)
  have hex : ∀ k : ℕ, ∃ π : ProbabilityMeasure (E × E),
      IsCoupling (π : Measure (E × E)) (μs k : Measure E) (νs k : Measure E) ∧
      IsCyclicallyMonotone (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2)
        (π : Measure (E × E)).support := fun k ↦ by
    have hfin : transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (μs k : Measure E) (νs k : Measure E) ≠ ∞ := by
      have hprod := isCoupling_prod (μs k : Measure E) (νs k : Measure E)
      refine ne_top_of_le_ne_top ?_ (transportCost_le_lintegral hprod _)
      rw [hprod.lintegral_norm_sub_sq_div_two (hμs2 k) (hνs2 k)]
      exact ENNReal.ofReal_ne_top
    obtain ⟨σ, hσ⟩ := exists_isOptimalCoupling (μs k : Measure E) (νs k : Measure E)
      continuous_ofReal_norm_sub_sq_div_two.lowerSemicontinuous
    have hcm : IsCyclicallyMonotone (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2) σ.support :=
      (isCyclicallyMonotone_ofReal_iff fun _ ↦ by positivity).mp
        (hσ.isCyclicallyMonotone_support continuous_ofReal_norm_sub_sq_div_two hfin)
    exact ⟨⟨σ, hσ.toIsCoupling.isProbabilityMeasure⟩, hσ.toIsCoupling, hcm⟩
  choose πs hπs_coup hπs_cm using hex
  -- Step 2: Pass to a tight narrow cluster coupling `π` preserving `c`-cyclical monotonicity.
  have hμt : ∃ s ∈ (atTop : Filter ℕ), IsTightMeasureSet ((fun k ↦ (μs k : Measure E)) '' s) :=
    ⟨univ, univ_mem, by simpa only [image_univ] using isTightMeasureSet_range_of_tendsto hμslim⟩
  have hνt : ∃ s ∈ (atTop : Filter ℕ), IsTightMeasureSet ((fun k ↦ (νs k : Measure E)) '' s) :=
    ⟨univ, univ_mem, by simpa only [image_univ] using isTightMeasureSet_range_of_tendsto hνslim⟩
  obtain ⟨l'', π, hne'', _, htend, hπ_coup⟩ :=
    exists_isCoupling_tendsto_of_isTightMeasureSet hμt hνt hμslim hνslim
      (Eventually.of_forall hπs_coup)
  have hc_cont : Continuous (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2) :=
    ((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2
  have hπ_cm : IsCyclicallyMonotone (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2)
      (π : Measure (E × E)).support :=
    isCyclicallyMonotone_support_of_tendsto_probabilityMeasure (l := l'') hc_cont htend
      (Eventually.of_forall hπs_cm)
  -- Step 3: Apply Rockafellar's theorem to obtain a proper l.s.c. convex potential `u = g*`.
  obtain ⟨g, hg⟩ := hπ_cm.exists_fenchelConjugate_innerₗ_subset_subdifferential
  set u := fenchelConjugate (innerₗ E) g
  have hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} :=
    convex_epigraph_fenchelConjugate (innerₗ E) g
  have hlsc : LowerSemicontinuous u := lowerSemicontinuous_fenchelConjugate_innerₗ g
  have hsub : ∀ᵐ z ∂(π : Measure (E × E)), z.2 ∈ subdifferential (innerₗ E) u z.1 := by
    filter_upwards [(π : Measure (E × E)).support_mem_ae] with z hz using hg hz
  have : (ae (π : Measure (E × E))).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  obtain ⟨z₀, hz₀⟩ := hsub.exists
  have hbot : ∀ x, u x ≠ ⊥ := apply_ne_bot_of_mem_subdifferential (innerₗ E) hz₀
  have htop : ∃ x, u x ≠ ⊤ := ⟨z₀.1, ne_top_of_mem_subdifferential (innerₗ E) hz₀⟩
  -- Step 4: Identify `π` with the gradient graph plan of `u` via Haar absolute continuity.
  obtain ⟨hdiff, hgraph⟩ :=
    eq_graphPlan_gradient_of_ae_mem_subdifferential hπ_coup.fst_eq hμ hconv hlsc hsub
  have hT_meas : Measurable (∇ fun x ↦ (u x).toReal) := measurable_gradient _
  have hlaw : HasLaw (∇ fun x ↦ (u x).toReal) ν μ :=
    (isCoupling_graphPlan_iff hT_meas.aemeasurable).mp (hgraph ▸ hπ_coup)
  exact ⟨u, hconv, hlsc, hbot, htop, hdiff, hlaw⟩

/-- **McCann's (1995) existence theorem for bounded-support targets.** Given probability measures
`μ, ν` on a finite-dimensional real inner product space `E` with `μ ≪ ρ` (`[ρ.IsAddHaarMeasure]`,
no moment assumption on `μ`) and `‖y‖ ≤ R` for `ν`-almost every `y`, there exists a proper
(`∀ x, u x ≠ ⊥` and `∃ x, u x ≠ ⊤`), lower semicontinuous, convex potential `u : E → EReal` whose
gradient is differentiable `μ`-almost everywhere, pushes `μ` to `ν`, and satisfies
`‖∇ (fun x' ↦ (u x').toReal) x‖ ≤ R` for `μ`-almost every `x`. -/
theorem exists_convex_gradient_hasLaw_of_compact_support
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ ≪ ρ) {R : ℝ}
    (hνR : ∀ᵐ y ∂ν, ‖y‖ ≤ R) :
    ∃ u : E → EReal,
      Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧
      LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧
      (∃ x, u x ≠ ⊤) ∧
      (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧
        DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x) ∧
      HasLaw (∇ fun x ↦ (u x).toReal) ν μ ∧
      (∀ᵐ x ∂μ, ‖∇ (fun x' ↦ (u x').toReal) x‖ ≤ R) := by
  obtain ⟨u, hconv, hlsc, hbot, htop, hdiff, hlaw⟩ :=
    exists_convex_gradient_hasLaw_of_absolutelyContinuous (ν := ν) hμ
  have hbound : ∀ᵐ x ∂μ, ‖∇ (fun x' ↦ (u x').toReal) x‖ ≤ R := by
    have hm : MeasurableSet {y : E | ‖y‖ ≤ R} :=
      measurableSet_le measurable_norm measurable_const
    rw [← hlaw.map_eq] at hνR
    exact (ae_map_iff (measurable_gradient _).aemeasurable hm).mp hνR
  exact ⟨u, hconv, hlsc, hbot, htop, hdiff, hlaw, hbound⟩

/-- **McCann's (1995) uniqueness theorem (zero moment assumptions on `μ` and `ν`).** Let `μ` be a
finite Borel measure on a finite-dimensional real inner product space `E` with `μ ≪ ρ`
(`[ρ.IsAddHaarMeasure]`), and let `ν` be any measure on `E`. If `u, v : E → EReal` have convex
real epigraphs, never take `⊥`, are finite with differentiable real representatives at `μ`-almost
every point, and both gradients push `μ` forward to `ν`, then
`∇ (fun x ↦ (u x).toReal) =ᵐ[μ] ∇ (fun x ↦ (v x).toReal)`. -/
theorem gradient_ae_eq_gradient_of_hasLaw_of_absolutelyContinuous [IsFiniteMeasure μ]
    (hμ : μ ≪ ρ) {u v : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hubot : ∀ x, u x ≠ ⊥)
    (hudiff : ∀ᵐ x ∂μ, u x ≠ ⊤ ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x)
    (huν : HasLaw (∇ fun x ↦ (u x).toReal) ν μ)
    (hv : Convex ℝ {p : E × ℝ | v p.1 ≤ p.2}) (hvbot : ∀ x, v x ≠ ⊥)
    (hvdiff : ∀ᵐ x ∂μ, v x ≠ ⊤ ∧ DifferentiableAt ℝ (fun x' ↦ (v x').toReal) x)
    (hvν : HasLaw (∇ fun x ↦ (v x).toReal) ν μ) :
    (∇ fun x ↦ (u x).toReal) =ᵐ[μ] ∇ fun x ↦ (v x).toReal := by
  set Tu : E → E := ∇ fun x ↦ (u x).toReal
  set Tv : E → E := ∇ fun x ↦ (v x).toReal
  set uStar : E → EReal := fenchelConjugate (innerₗ E) u
  set vStar : E → EReal := fenchelConjugate (innerₗ E) v
  have hTu_meas : Measurable Tu := measurable_gradient _
  have hTv_meas : Measurable Tv := measurable_gradient _
  have huStar_meas : Measurable uStar :=
    (lowerSemicontinuous_fenchelConjugate_innerₗ u).measurable
  have hvStar_meas : Measurable vStar :=
    (lowerSemicontinuous_fenchelConjugate_innerₗ v).measurable
  -- Step 1: Both effective-domain boundaries are Haar-null, hence `μ`-null.
  set Ω : Set E := interior {x : E | u x ≠ ⊤} ∩ interior {x : E | v x ≠ ⊤}
  have hΩ_open : IsOpen Ω := isOpen_interior.inter isOpen_interior
  have hu_int : ∀ᵐ x ∂μ, x ∈ interior {x' : E | u x' ≠ ⊤} := by
    filter_upwards [hμ.ae_le (convex_setOf_ne_top hu).ae_mem_interior, hudiff] with x hx hux
      using hx hux.1
  have hv_int : ∀ᵐ x ∂μ, x ∈ interior {x' : E | v x' ≠ ⊤} := by
    filter_upwards [hμ.ae_le (convex_setOf_ne_top hv).ae_mem_interior, hvdiff] with x hx hvx
      using hx hvx.1
  have hgood_ae : ∀ᵐ x ∂μ, x ∈ Ω ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x ∧
      DifferentiableAt ℝ (fun x' ↦ (v x').toReal) x := by
    filter_upwards [hu_int, hv_int, hudiff, hvdiff] with x hxu hxv hdu hdv
      using ⟨⟨hxu, hxv⟩, hdu.2, hdv.2⟩
  -- Step 2: Extract a Borel subset `X₀ ⊆ Ω` of full `μ`-measure where both are differentiable.
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood_ae)
  set X₀ : Set E := Ω ∩ Nᶜ
  have hX₀_meas : MeasurableSet X₀ := hΩ_open.measurableSet.inter hN_meas.compl
  have hX₀_compl : μ X₀ᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null (ae_iff.mp (hu_int.and hv_int)) hN_null)
    rcases not_and_or.mp hx with hxΩ | hxN
    · exact Or.inl hxΩ
    · exact Or.inr (not_not.mp hxN)
  have hX₀_prop : ∀ x ∈ X₀, x ∈ Ω ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x ∧
      DifferentiableAt ℝ (fun x' ↦ (v x').toReal) x := fun x hx ↦ by
    by_contra hnot
    exact hx.2 (hN_sub hnot)
  -- Step 3: Restrict to `X₁ ⊆ X₀` mapping into `Y₀` where both conjugates are finite (`≠ ⊤`).
  set Y₀ : Set E := {y : E | uStar y ≠ ⊤ ∧ vStar y ≠ ⊤}
  have hY₀_meas : MeasurableSet Y₀ :=
    (huStar_meas (measurableSet_singleton ⊤).compl).inter
      (hvStar_meas (measurableSet_singleton ⊤).compl)
  have hY₀_compl : ν Y₀ᶜ = 0 := by
    have huY : ν (uStar ⁻¹' {⊤}) = 0 := by
      rw [← huν.map_eq, Measure.map_apply hTu_meas (huStar_meas (measurableSet_singleton ⊤))]
      refine measure_mono_null (t := X₀ᶜ) (fun x hx hx₀ ↦ ?_) hX₀_compl
      obtain ⟨⟨hxu, -⟩, hdu, -⟩ := hX₀_prop x hx₀
      have hmem := gradient_toReal_mem_subdifferential hu hubot (interior_subset hxu) hdu
      exact fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hmem hx
    have hvY : ν (vStar ⁻¹' {⊤}) = 0 := by
      rw [← hvν.map_eq, Measure.map_apply hTv_meas (hvStar_meas (measurableSet_singleton ⊤))]
      refine measure_mono_null (t := X₀ᶜ) (fun x hx hx₀ ↦ ?_) hX₀_compl
      obtain ⟨⟨-, hxv⟩, -, hdv⟩ := hX₀_prop x hx₀
      have hmem := gradient_toReal_mem_subdifferential hv hvbot (interior_subset hxv) hdv
      exact fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hmem hx
    refine measure_mono_null (fun y hy ↦ ?_) (measure_union_null huY hvY)
    simp only [Y₀, mem_compl_iff, mem_ofPred_eq, not_and_or, not_ne_iff] at hy
    exact hy
  set X₁ : Set E := X₀ ∩ (Tu ⁻¹' Y₀ ∩ Tv ⁻¹' Y₀)
  have hX₁_meas : MeasurableSet X₁ :=
    hX₀_meas.inter ((hTu_meas hY₀_meas).inter (hTv_meas hY₀_meas))
  have hTuY₀_null : μ (Tu ⁻¹' Y₀)ᶜ = 0 := by
    rw [← preimage_compl, ← Measure.map_apply hTu_meas hY₀_meas.compl, huν.map_eq]
    exact hY₀_compl
  have hTvY₀_null : μ (Tv ⁻¹' Y₀)ᶜ = 0 := by
    rw [← preimage_compl, ← Measure.map_apply hTv_meas hY₀_meas.compl, hvν.map_eq]
    exact hY₀_compl
  have hX₁_compl : μ X₁ᶜ = 0 := by
    have hcomp : X₁ᶜ = X₀ᶜ ∪ ((Tu ⁻¹' Y₀)ᶜ ∪ (Tv ⁻¹' Y₀)ᶜ) := by
      ext x; simp [X₁]
    rw [hcomp]
    exact measure_union_null hX₀_compl (measure_union_null hTuY₀_null hTvY₀_null)
  have hX₁_ae : X₁ ∈ ae μ := mem_ae_iff.mpr hX₁_compl
  -- Step 4: Define the real difference functions `f = v - u` and `g = u* - v*`.
  set f : E → ℝ := fun x ↦ (v x).toReal - (u x).toReal
  set g : E → ℝ := fun y ↦ (uStar y).toReal - (vStar y).toReal
  have hf_cont : ContinuousOn f Ω :=
    ((convexOn_toReal hv hvbot).continuousOn_interior.mono inter_subset_right).sub
      ((convexOn_toReal hu hubot).continuousOn_interior.mono inter_subset_left)
  have hg_meas : Measurable g := huStar_meas.ereal_toReal.sub hvStar_meas.ereal_toReal
  -- Step 5: Apply Fenchel-Young sandwich on `X₁` (`g (Tu x) ≤ f x ≤ g (Tv x)`) and `ℚ`-comparison.
  have hfy_left : ∀ x ∈ X₁, g (Tu x) ≤ f x := fun x hx ↦ by
    obtain ⟨⟨hxu, hxv⟩, hdu, -⟩ := hX₀_prop x hx.1
    have hmem_u := gradient_toReal_mem_subdifferential hu hubot (interior_subset hxu) hdu
    have heq_u := toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hmem_u
    have hle_v := le_toReal_add_toReal_fenchelConjugate (innerₗ E) (interior_subset hxv) hx.2.1.2
    simp only [innerₗ_apply_apply] at heq_u hle_v
    dsimp only [f, g, Tu, uStar, vStar] at heq_u hle_v ⊢
    linarith
  have hfy_right : ∀ x ∈ X₁, f x ≤ g (Tv x) := fun x hx ↦ by
    obtain ⟨⟨hxu, hxv⟩, -, hdv⟩ := hX₀_prop x hx.1
    have hmem_v := gradient_toReal_mem_subdifferential hv hvbot (interior_subset hxv) hdv
    have heq_v := toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hmem_v
    have hle_u := le_toReal_add_toReal_fenchelConjugate (innerₗ E) (interior_subset hxu) hx.2.2.1
    simp only [innerₗ_apply_apply] at heq_v hle_u
    dsimp only [f, g, Tv, uStar, vStar] at heq_v hle_u ⊢
    linarith
  have heq_imp_grad : ∀ x ∈ X₁, g (Tu x) = f x → Tu x = Tv x := fun x hx hgf ↦ by
    obtain ⟨⟨hxu, hxv⟩, hdu, hdv⟩ := hX₀_prop x hx.1
    have hux_top : u x ≠ ⊤ := interior_subset hxu
    have hvx_top : v x ≠ ⊤ := interior_subset hxv
    have hmem_u := gradient_toReal_mem_subdifferential hu hubot hux_top hdu
    have heq_u := toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hmem_u
    simp only [innerₗ_apply_apply] at heq_u
    have hv_eq : (v x).toReal + (vStar (Tu x)).toReal = ⟪x, Tu x⟫ := by
      dsimp only [f, g, Tu, uStar, vStar] at hgf heq_u ⊢
      linarith
    have hvStar_bot : vStar (Tu x) ≠ ⊥ := fenchelConjugate_ne_bot (innerₗ E) hvx_top (Tu x)
    have hmem_v : Tu x ∈ subdifferential (innerₗ E) v x := by
      rw [mem_subdifferential_iff_add_fenchelConjugate_eq]
      change v x + vStar (Tu x) = (innerₗ E x (Tu x) : EReal)
      rw [← EReal.coe_toReal hvx_top (hvbot x), ← EReal.coe_toReal hx.2.1.2 hvStar_bot,
        ← EReal.coe_add, innerₗ_apply_apply, hv_eq]
    exact (gradient_toReal_eq_of_mem_subdifferential hmem_v (mem_interior_iff_mem_nhds.mp hxv)
      hdv).symm
  filter_upwards [ae_eq_of_sandwich_of_hasLaw hTu_meas hTv_meas huν hvν hΩ_open hX₁_meas hY₀_meas
    (fun x hx ↦ ⟨(hX₀_prop x hx.1).1, hx.2⟩) hX₁_ae hf_cont hg_meas hfy_left hfy_right]
    with x ⟨hx₁, hgf⟩
  exact heq_imp_grad x hx₁ hgf

end McCannTheorem

/-! ### 3. The Canonical Center-Outward Distribution Map -/

section CenterOutward

open TauCeti TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma absolutelyContinuous_volume_of_isAddHaarMeasure {ρ μ : Measure E}
    [ρ.IsAddHaarMeasure] (hμ : μ ≪ ρ) : μ ≪ (volume : Measure E) :=
  hμ.trans (Measure.absolutelyContinuous_isAddHaarMeasure ρ (volume : Measure E))

/-- Canonical convex potential selected for `MeasureTheory.centerOutwardMap`: when `E` is
nontrivial and `μ` is a Lebesgue-absolutely-continuous probability measure on `E`, this is a proper
lower semicontinuous convex potential `u : E → EReal` whose gradient pushes `μ` to
`sphericalUniformMeasure E`; otherwise it defaults to `0`. -/
@[expose]
def centerOutwardPotential (μ : Measure E) : E → EReal := by
  classical
  exact if h : Nontrivial E ∧ IsProbabilityMeasure μ ∧ μ ≪ (volume : Measure E) then
    have : Nontrivial E := h.1
    have : IsProbabilityMeasure μ := h.2.1
    (exists_convex_gradient_hasLaw_of_compact_support (ν := sphericalUniformMeasure E) h.2.2
      (ae_norm_lt_one_sphericalUniformMeasure.mono fun _ hx ↦ hx.le)).choose
  else
    fun _ ↦ 0

/-- The **canonical center-outward distribution map** (Hallin, del Barrio, Cuesta-Albertos, and
Matrán, 2021) of a Borel measure `μ` on a finite-dimensional real inner product space `E`: the
gradient `∇ (fun x ↦ (centerOutwardPotential μ x).toReal)` pushing `μ` to
`ProbabilityTheory.sphericalUniformMeasure E` whenever `E` is nontrivial and `μ` is an absolutely
continuous probability measure (and defaulting to `0` otherwise). -/
@[expose]
def centerOutwardMap (μ : Measure E) : E → E :=
  ∇ fun x ↦ (centerOutwardPotential μ x).toReal

/-- Definitional equation for `MeasureTheory.centerOutwardMap`. -/
theorem centerOutwardMap_def (μ : Measure E) :
    centerOutwardMap μ = ∇ fun x ↦ (centerOutwardPotential μ x).toReal :=
  rfl

/-- `centerOutwardMap μ` is Borel measurable for every measure `μ`. -/
@[fun_prop]
theorem measurable_centerOutwardMap (μ : Measure E) :
    Measurable (centerOutwardMap μ) :=
  measurable_gradient _

/-- The real epigraph of `centerOutwardPotential μ` is convex for every `μ`. -/
theorem convex_epigraph_centerOutwardPotential (μ : Measure E) :
    Convex ℝ {p : E × ℝ | centerOutwardPotential μ p.1 ≤ p.2} := by
  classical
  unfold centerOutwardPotential
  split_ifs with h
  · have : Nontrivial E := h.1
    have : IsProbabilityMeasure μ := h.2.1
    exact (exists_convex_gradient_hasLaw_of_compact_support (ν := sphericalUniformMeasure E) h.2.2
      (ae_norm_lt_one_sphericalUniformMeasure.mono fun _ hx ↦ hx.le)).choose_spec.1
  · have hset : {p : E × ℝ | (0 : EReal) ≤ (p.2 : EReal)} =
        {p : E × ℝ | (0 : ℝ) ≤ LinearMap.snd ℝ E ℝ p} := by
      ext p; simp [EReal.coe_nonneg]
    rw [hset]
    exact convex_halfSpace_ge (LinearMap.snd ℝ E ℝ).isLinear 0

/-- `centerOutwardPotential μ` is lower semicontinuous for every `μ`. -/
theorem lowerSemicontinuous_centerOutwardPotential (μ : Measure E) :
    LowerSemicontinuous (centerOutwardPotential μ) := by
  classical
  unfold centerOutwardPotential
  split_ifs with h
  · have : Nontrivial E := h.1
    have : IsProbabilityMeasure μ := h.2.1
    exact (exists_convex_gradient_hasLaw_of_compact_support (ν := sphericalUniformMeasure E) h.2.2
      (ae_norm_lt_one_sphericalUniformMeasure.mono fun _ hx ↦ hx.le)).choose_spec.2.1
  · exact lowerSemicontinuous_const

/-- `centerOutwardPotential μ` never takes the value `⊥`. -/
theorem centerOutwardPotential_ne_bot (μ : Measure E) (x : E) :
    centerOutwardPotential μ x ≠ ⊥ := by
  classical
  unfold centerOutwardPotential
  split_ifs with h
  · have : Nontrivial E := h.1
    have : IsProbabilityMeasure μ := h.2.1
    exact (exists_convex_gradient_hasLaw_of_compact_support (ν := sphericalUniformMeasure E) h.2.2
      (ae_norm_lt_one_sphericalUniformMeasure.mono fun _ hx ↦ hx.le)).choose_spec.2.2.1 x
  · exact EReal.zero_ne_bot

section AbsolutelyContinuous

variable [Nontrivial E] {ρ : Measure E} [ρ.IsAddHaarMeasure] {μ : Measure E}
  [IsProbabilityMeasure μ]

private theorem centerOutwardPotential_spec_of_ac (hμ : μ ≪ (volume : Measure E)) :
    (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, centerOutwardPotential μ x' ≠ ⊤) ∧
      DifferentiableAt ℝ (fun x' ↦ (centerOutwardPotential μ x').toReal) x) ∧
    HasLaw (centerOutwardMap μ) (sphericalUniformMeasure E) μ := by
  classical
  have hcond : Nontrivial E ∧ IsProbabilityMeasure μ ∧ μ ≪ (volume : Measure E) :=
    ⟨‹_›, ‹_›, hμ⟩
  have heq : centerOutwardPotential μ =
      (exists_convex_gradient_hasLaw_of_compact_support (ν := sphericalUniformMeasure E) hμ
        (ae_norm_lt_one_sphericalUniformMeasure.mono fun _ hx ↦ hx.le)).choose := by
    unfold centerOutwardPotential
    exact dite_eq_left hcond
  obtain ⟨-, -, -, -, hdiff, hlaw, -⟩ :=
    (exists_convex_gradient_hasLaw_of_compact_support (ν := sphericalUniformMeasure E)
      hμ (ae_norm_lt_one_sphericalUniformMeasure.mono fun _ hx ↦ hx.le)).choose_spec
  rw [centerOutwardMap_def, heq]
  exact ⟨hdiff, hlaw⟩

/-- For any probability measure `μ ≪ ρ` on a nontrivial finite-dimensional inner product space `E`,
`centerOutwardPotential μ` is finite on a neighborhood of `μ`-almost every `x` with differentiable
real representative there. -/
theorem ae_differentiableAt_centerOutwardPotential (hμ : μ ≪ ρ) :
    ∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, centerOutwardPotential μ x' ≠ ⊤) ∧
      DifferentiableAt ℝ (fun x' ↦ (centerOutwardPotential μ x').toReal) x :=
  (centerOutwardPotential_spec_of_ac (absolutelyContinuous_volume_of_isAddHaarMeasure hμ)).1

/-- **Pushforward law of `centerOutwardMap`.** For any probability measure `μ ≪ ρ` on a nontrivial
finite-dimensional real inner product space `E` (with zero moment assumptions on `μ`),
`centerOutwardMap μ` pushes `μ` forward to `sphericalUniformMeasure E`. -/
theorem centerOutwardMap_hasLaw (hμ : μ ≪ ρ) :
    HasLaw (centerOutwardMap μ) (sphericalUniformMeasure E) μ :=
  (centerOutwardPotential_spec_of_ac (absolutelyContinuous_volume_of_isAddHaarMeasure hμ)).2

/-- Measure-pushforward form of `MeasureTheory.centerOutwardMap_hasLaw`. -/
theorem map_centerOutwardMap (hμ : μ ≪ ρ) :
    μ.map (centerOutwardMap μ) = sphericalUniformMeasure E :=
  (centerOutwardMap_hasLaw hμ).map_eq

/-- For `μ ≪ ρ`, `‖centerOutwardMap μ x‖ < 1` holds for `μ`-almost every `x`. -/
theorem centerOutwardMap_ae_norm_lt_one (hμ : μ ≪ ρ) :
    ∀ᵐ x ∂μ, ‖centerOutwardMap μ x‖ < 1 := by
  have hball := ae_norm_lt_one_sphericalUniformMeasure (E := E)
  rw [← map_centerOutwardMap hμ] at hball
  exact (ae_map_iff (measurable_centerOutwardMap μ).aemeasurable
    (measurableSet_lt measurable_norm measurable_const)).mp hball

/-- For `μ ≪ ρ`, `centerOutwardMap μ x ∈ Metric.ball 0 1` holds for `μ`-almost every `x`. -/
theorem centerOutwardMap_ae_mem_ball (hμ : μ ≪ ρ) :
    ∀ᵐ x ∂μ, centerOutwardMap μ x ∈ ball (0 : E) 1 := by
  simpa only [mem_ball_zero_iff] using centerOutwardMap_ae_norm_lt_one hμ

/-- **Almost-everywhere uniqueness of `centerOutwardMap`.** Any convex potential `u : E → EReal`
(`∀ x, u x ≠ ⊥`) finite and differentiable `μ`-almost everywhere whose gradient pushes `μ` to
`sphericalUniformMeasure E` satisfies `∇ (fun x ↦ (u x).toReal) =ᵐ[μ] centerOutwardMap μ`. -/
theorem centerOutwardMap_ae_unique (hμ : μ ≪ ρ) {u : E → EReal}
    (hu : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hubot : ∀ x, u x ≠ ⊥)
    (hudiff : ∀ᵐ x ∂μ, u x ≠ ⊤ ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x)
    (hu_law : HasLaw (∇ fun x ↦ (u x).toReal) (sphericalUniformMeasure E) μ) :
    (∇ fun x ↦ (u x).toReal) =ᵐ[μ] centerOutwardMap μ :=
  gradient_ae_eq_gradient_of_hasLaw_of_absolutelyContinuous hμ hu hubot hudiff hu_law
    (convex_epigraph_centerOutwardPotential μ) (centerOutwardPotential_ne_bot μ)
    ((ae_differentiableAt_centerOutwardPotential hμ).mono fun _ hx ↦ ⟨hx.1.self_of_nhds, hx.2⟩)
    (centerOutwardMap_hasLaw hμ)

/-- **Brenier–Kantorovich optimality bridge.** When `μ` additionally has finite second moment
(`MemLp id 2 μ`), `centerOutwardMap μ` is the quadratic Kantorovich optimal transport map from `μ`
to `sphericalUniformMeasure E` for the cost `‖x - y‖ ^ 2 / 2`. -/
theorem isKantorovichOptimalTransportMap_centerOutwardMap (hμ : μ ≪ ρ) (hμ2 : MemLp id 2 μ) :
    IsKantorovichOptimalTransportMap (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      μ (sphericalUniformMeasure E) (centerOutwardMap μ) :=
  isKantorovichOptimalTransportMap_gradient hμ2 (memLp_id_sphericalUniformMeasure 2)
    (convex_epigraph_centerOutwardPotential μ) (centerOutwardPotential_ne_bot μ)
    ((ae_differentiableAt_centerOutwardPotential hμ).mono fun _ hx ↦ ⟨hx.1.self_of_nhds, hx.2⟩)
    (centerOutwardMap_hasLaw hμ)

end AbsolutelyContinuous

end CenterOutward

/-! ### 4. One-Dimensional Formula (`2 * cdf μ - 1`) and Concrete Witnesses -/

section UnivariateWitnesses

open TauCeti TauCeti.Probability

private lemma map_two_mul_sub_one_restrict_Icc :
    (volume.restrict (Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ 2 * t - 1) =
      sphericalUniformMeasure ℝ := by
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have := isProbabilityMeasure_sphericalUniformMeasure (E := ℝ)
  rw [sphericalUniformMeasure_real]
  refine Measure.ext_of_Iic _ _ fun s ↦ ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, Measure.restrict_apply
    ((by fun_prop : Measurable fun t : ℝ ↦ 2 * t - 1) measurableSet_Iic),
    uniformBallMeasure_apply one_ne_zero]
  have hball : ball (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    rw [Real.ball_eq_Ioo]; norm_num
  have hpre : (fun t : ℝ ↦ 2 * t - 1) ⁻¹' Iic s = Iic ((s + 1) / 2) := by
    ext t; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith
  rw [hpre]
  have hvol_ball : (volume : Measure ℝ) (ball 0 1) = 2 := by
    rw [hball, Real.volume_Ioo]; norm_num
  rw [hvol_ball]
  rcases lt_or_ge s (-1) with hs | _hs
  · have h1 : Iic ((s + 1) / 2) ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨ht1, ht0, -⟩; linarith
    have h2 : ball (0 : ℝ) 1 ∩ Iic s = ∅ := by
      rw [hball]
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_empty_iff_false, iff_false]
      rintro ⟨⟨ht1, -⟩, hts⟩; linarith
    simp [h1, h2]
  rcases lt_or_ge s 1 with hs1 | hs1
  · have h1 : Iic ((s + 1) / 2) ∩ Icc (0 : ℝ) 1 = Icc 0 ((s + 1) / 2) := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨ht1, ht0, _⟩ ↦ ⟨ht0, ht1⟩, fun ⟨ht0, ht1⟩ ↦ ⟨ht1, ht0, by linarith⟩⟩
    have h2 : ball (0 : ℝ) 1 ∩ Iic s = Ioc (-1) s := by
      rw [hball]
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨⟨ht1, _⟩, hts⟩ ↦ ⟨ht1, hts⟩, fun ⟨ht1, hts⟩ ↦ ⟨⟨ht1, hts.trans_lt hs1⟩, hts⟩⟩
    rw [h1, h2, Real.volume_Icc, Real.volume_Ioc, sub_zero, sub_neg_eq_add,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_div_of_pos zero_lt_two]
  · have h1 : Iic ((s + 1) / 2) ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
      refine inter_eq_right.mpr fun t ht ↦ ?_
      rw [mem_Iic]
      linarith [ht.2]
    have h2 : ball (0 : ℝ) 1 ∩ Iic s = ball 0 1 := by
      refine inter_eq_left.mpr fun t ht ↦ ?_
      rw [hball] at ht
      rw [mem_Iic]
      linarith [ht.2]
    rw [h1, h2, hvol_ball, Real.volume_Icc, sub_zero, ENNReal.div_self two_ne_zero
      ENNReal.ofNat_ne_top]
    norm_num

/-- **Univariate center-outward formula (`F_± = 2 F - 1`).** For every Borel probability measure
`μ` on `ℝ` absolutely continuous with respect to an additive Haar measure `ρ` (with **zero**
moment assumptions on `μ`), `centerOutwardMap μ` equals `x ↦ 2 * ProbabilityTheory.cdf μ x - 1`
`μ`-almost everywhere. -/
theorem centerOutwardMap_real_ae_eq_two_mul_cdf_sub_one {ρ μ : Measure ℝ}
    [ρ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (hμ : μ ≪ ρ) :
    centerOutwardMap μ =ᵐ[μ] fun x : ℝ ↦ 2 * cdf μ x - 1 := by
  have hμ_vol : μ ≪ (volume : Measure ℝ) :=
    absolutelyContinuous_volume_of_isAddHaarMeasure hμ
  have : NullSingletonClass μ := ⟨fun x ↦ hμ_vol (by simp)⟩
  set g : ℝ → ℝ := fun t ↦ 2 * cdf μ t - 1
  have hg_cont : Continuous g := (continuous_const.mul μ.continuous_cdf_of_noAtoms).sub
    continuous_const
  have hg_mono : Monotone g := fun a b hab ↦ by linarith [monotone_cdf μ hab]
  set U : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  have hU_deriv : ∀ x : ℝ, HasDerivAt U (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_cont.continuousAt
  have hU_diff : Differentiable ℝ U := fun x ↦ (hU_deriv x).differentiableAt
  have hderiv_eq : deriv U = g := funext fun x ↦ (hU_deriv x).deriv
  have hU_grad : (∇ U) = g := by
    funext x
    rw [gradient_eq_deriv, hderiv_eq, starRingEnd_apply, star_trivial]
  have hU_conv : ConvexOn ℝ univ U :=
    (hderiv_eq.symm ▸ hg_mono).convexOn_univ_of_deriv hU_diff
  set u : ℝ → EReal := fun x ↦ (U x : EReal)
  have hu_epi : Convex ℝ {p : ℝ × ℝ | u p.1 ≤ p.2} := by
    simpa only [mem_univ, ite_true, u] using convexOn_iff_convex_epigraph_ite.mp hU_conv
  have hu_grad : (∇ fun x : ℝ ↦ (u x).toReal) = g := by
    simpa only [u, EReal.toReal_coe] using hU_grad
  have hcdf_map : μ.map (cdf μ) = volume.restrict (Icc (0 : ℝ) 1) :=
    μ.cdf_map_eq_volume_restrict
  have hg_map : μ.map g = sphericalUniformMeasure ℝ := by
    have hcomp : g = (fun t : ℝ ↦ 2 * t - 1) ∘ cdf μ := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (monotone_cdf μ).measurable, hcdf_map,
      map_two_mul_sub_one_restrict_Icc]
  have hlaw : HasLaw (∇ fun x : ℝ ↦ (u x).toReal) (sphericalUniformMeasure ℝ) μ :=
    ⟨hu_grad ▸ hg_cont.measurable.aemeasurable, hu_grad ▸ hg_map⟩
  have huniq := centerOutwardMap_ae_unique hμ hu_epi (fun x ↦ EReal.coe_ne_bot (U x))
    (.of_forall fun x ↦ ⟨EReal.coe_ne_top (U x), by
      simpa only [u, EReal.toReal_coe] using (hU_deriv x).differentiableAt⟩) hlaw
  exact (hu_grad ▸ huniq).symm

/-- **Explicit 1D center-outward witness on `Unif[0, 1]`.** For `μ = volume.restrict (Icc 0 1)` on
`ℝ`, `centerOutwardMap μ` agrees almost everywhere on `[0, 1]` with the affine map
`x ↦ 2 * x - 1`. -/
theorem centerOutwardMap_restrict_Icc_zero_one :
    centerOutwardMap (volume.restrict (Icc (0 : ℝ) 1)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x : ℝ ↦ 2 * x - 1 := by
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have hμ_ac : μ ≪ (volume : Measure ℝ) :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  filter_upwards [centerOutwardMap_real_ae_eq_two_mul_cdf_sub_one hμ_ac,
    ae_restrict_mem measurableSet_Icc] with x hx hx_mem
  rw [hx]
  have hcdf : cdf μ x = x := by
    rw [cdf_eq_real, Measure.real, Measure.restrict_apply measurableSet_Iic]
    have hinter : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 x := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨htx, ht0, _⟩ ↦ ⟨ht0, htx⟩, fun ⟨ht0, htx⟩ ↦ ⟨htx, ht0, htx.trans hx_mem.2⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hx_mem.1]
  rw [hcdf]

end UnivariateWitnesses

end MeasureTheory
