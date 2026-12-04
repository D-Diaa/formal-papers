/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ThickThin
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.VolumeRigidity

/-!
# Cusp Escape and Properness of the BCG Natural Map and Geodesic Homotopy

This module establishes the height-escape estimate at parabolic cusps and deduces topological
properness of the descended Besson–Courtois–Gallot (BCG) natural map and its geodesic straight-line
homotopy on finite-covolume hyperbolic quotient manifolds:

1. **Stereographic Null-Set Equivalence**
   (`TauCeti.volume_eq_zero_of_sphereProbMeasure_image_eq_zero`):
   via Tonelli's theorem and quasi-invariance of `sphereProbMeasure` under `lorentzUpperHorocycle`,
   a measurable subset `A ⊆ E` with `sphereProbMeasure (stereoToSphere '' A) = 0` has Lebesgue
   measure zero.
2. **BCG Cusp Height Escape** (`TauCeti.bcgMapUpperHalfSpace_height_tendsto_atTop`):
   for discrete torsion-free finite-covolume lattices `Γ₁, Γ₂` with `sphereInfinity` as a cusp,
   an isomorphism `φ : Γ₁ ≃* Γ₂` preserving `P_∞`, and a measurable a.e. `φ`-equivariant boundary
   map `f` with atomless pushforward, `height (bcgMapUpperHalfSpace f p) → ∞` uniformly as
   `height p → ∞`.
3. **Properness on Hyperbolic Quotients** (`TauCeti.isProperMap_descend_bcgMap`,
   `TauCeti.bcgGeodesicHomotopy`, `TauCeti.isProperMap_descend_geodesicHomotopy`):
   combining `exists_compact_core_and_horoballs`, `existsUnique_parabolicFixedPoint_of_iso`,
   `bcgMapUpperHalfSpace_height_tendsto_atTop`, and `horoball_geodesically_convex`, both the
   descended BCG map `bcgQuotientMap` and the descended geodesic straight-line homotopy
   `bcgGeodesicHomotopy` are proper (`IsProperMap`).
-/

@[expose] public section

open Bundle MeasureTheory Set Filter Function
open scoped ContDiff Manifold ENNReal InnerProductSpace Topology Pointwise

noncomputable section

namespace TauCeti

/-! ### 1. Stereographic Null-Set Lemma and Cusp Height Escape for `bcgMapUpperHalfSpace` -/

section CuspHeightEscape

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `stereoToSphere` maps measurable subsets of `E` to measurable subsets of `S(WithLp 2 (E × ℝ))`.
-/
private theorem measurableSet_stereoToSphere_image {A : Set E} (hA : MeasurableSet A) :
    MeasurableSet (stereoToSphere '' A) := by
  let V := WithLp 2 (E × ℝ)
  let invS : Metric.sphere (0 : V) 1 → E := fun θ ↦
    (1 - (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ (θ : V)).2)⁻¹ •
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ (θ : V)).1
  have hinvS_meas : Measurable invS :=
    ((measurable_const.sub (continuous_snd.measurable.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).continuous.measurable.comp
          measurable_subtype_coe))).inv).smul
      (continuous_fst.measurable.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).continuous.measurable.comp
          measurable_subtype_coe))
  have hinvS_left : ∀ z : E, invS (stereoToSphere z) = z := fun z ↦ by
    have hr : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
    change (1 - (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2))⁻¹ • ((2 / (1 + ‖z‖ ^ 2)) • z) = z
    rw [smul_smul]
    have hcoeff : (1 - (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2))⁻¹ * (2 / (1 + ‖z‖ ^ 2)) = 1 := by
      field_simp [hr]; ring
    rw [hcoeff, one_smul]
  have him_eq : stereoToSphere '' A =
      ({(sphereInfinity : Metric.sphere (0 : V) 1)}ᶜ) ∩ (invS ⁻¹' A) := by
    ext θ
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_preimage]
    constructor
    · rintro ⟨z, hzA, rfl⟩
      exact ⟨stereoToSphere_ne_sphereInfinity z, by rwa [hinvS_left z]⟩
    · rintro ⟨hne, hmem⟩
      obtain ⟨z, rfl⟩ := exists_stereoToSphere_eq hne
      rw [hinvS_left z] at hmem
      exact ⟨z, hmem, rfl⟩
  rw [him_eq]
  exact (measurableSet_singleton _).compl.inter (hinvS_meas hA)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `stereoToSphere : E → S(WithLp 2 (E × ℝ))` is continuous. -/
private theorem continuous_stereoToSphere : Continuous (stereoToSphere (E := E)) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun z : E ↦ (1 + ‖z‖ ^ 2 : ℝ)) :=
    continuous_const.add (continuous_norm.pow 2)
  have hne : ∀ z : E, (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := fun z ↦ by positivity
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
    (((continuous_const.div h1 hne).smul continuous_id).prodMk
      (((continuous_norm.pow 2).sub continuous_const).div h1 hne))

/-- `stereoToSphere : E → S(WithLp 2 (E × ℝ))` is a measurable embedding. -/
private theorem measurableEmbedding_stereoToSphere :
    MeasurableEmbedding (stereoToSphere (E := E)) where
  injective := stereoToSphere_injective
  measurable := continuous_stereoToSphere.measurable
  measurableSet_image' _ hA := measurableSet_stereoToSphere_image hA

/-- `sphereProbMeasure` assigns zero measure to `{sphereInfinity}` when `1 ≤ finrank ℝ E`. -/
private theorem sphereProbMeasure_singleton_sphereInfinity (hdim : 1 ≤ Module.finrank ℝ E) :
    sphereProbMeasure (WithLp 2 (E × ℝ)) {sphereInfinity (E := E)} = 0 := by
  let V := WithLp 2 (E × ℝ)
  have _ : Nontrivial V :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), by intro h; simpa using congrArg WithLp.ofLp h⟩⟩
  have _ : Nontrivial E := Module.finrank_pos_iff.mp hdim
  obtain ⟨C, _, hC⟩ := exists_visualMeasure_stereo_le (E := E)
  have hzero : sphereProbMeasure V (stereoToSphere '' {(0 : E)}) = 0 := by
    have h1 := hC (upperHalfSpaceBasePoint (E := E)) (measurableSet_singleton (0 : E))
    have hbp : cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)) = hyperboloidBasePoint V :=
      Subtype.ext cayleyToHyperboloid_basePoint
    rw [hbp, visualMeasure_basePoint, measure_singleton (0 : E), mul_zero] at h1
    exact le_antisymm h1 bot_le
  have hinv_map : (sphereProbMeasure V).map (lorentzUnitInversion (E := E) • ·) =
      sphereProbMeasure V := by
    rw [map_sphereProbMeasure_smul]
    have hd : ∀ θ : Metric.sphere (0 : V) 1,
        ((lorentzUnitInversion (E := E))⁻¹ (1, (θ : V))).1 = 1 := fun θ ↦ by
      rw [lorentzUnitInversion_inv, lorentzUnitInversion_apply]
    have hdens : (fun θ : Metric.sphere (0 : V) 1 ↦
        ENNReal.ofReal ((((lorentzUnitInversion (E := E))⁻¹ (1, (θ : V))).1) ^
          (-((Module.finrank ℝ V - 1 : ℕ) : ℝ)))) = (1 : Metric.sphere (0 : V) 1 → ℝ≥0∞) :=
      funext fun θ ↦ by rw [hd θ, Real.one_rpow, ENNReal.ofReal_one]; rfl
    rw [hdens, withDensity_one]
  have hpre : (fun θ : Metric.sphere (0 : V) 1 ↦ lorentzUnitInversion (E := E) • θ) ⁻¹'
      {sphereInfinity (E := E)} = stereoToSphere '' {(0 : E)} := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, exists_eq_left,
      stereoToSphere_zero]
    constructor
    · intro h
      have h1 := congrArg (lorentzUnitInversion (E := E) • ·) h
      rw [← mul_smul, lorentzUnitInversion_mul_self, one_smul,
        lorentzUnitInversion_smul_sphereInfinity] at h1
      exact h1.symm
    · rintro rfl; exact lorentzUnitInversion_smul_sphereZero
  rw [← hinv_map, Measure.map_apply (continuous_smul_sphere_const _).measurable
    (measurableSet_singleton _), hpre]
  exact hzero

/-- **Stereographic Null-Set Implication**: if `A ⊆ E` is measurable and
`sphereProbMeasure (stereoToSphere '' A) = 0`, then `volume A = 0`. -/
theorem volume_eq_zero_of_sphereProbMeasure_image_eq_zero {A : Set E} (hA : MeasurableSet A)
    (h0 : sphereProbMeasure (WithLp 2 (E × ℝ)) (stereoToSphere '' A) = 0) :
    (volume : Measure E) A = 0 := by
  let V := WithLp 2 (E × ℝ)
  have _ : Nontrivial V :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), by intro h; simpa using congrArg WithLp.ofLp h⟩⟩
  let μs : Measure E := (sphereProbMeasure V).comap (stereoToSphere (E := E))
  have hμs_apply : ∀ {B : Set E}, MeasurableSet B →
      μs B = sphereProbMeasure V (stereoToSphere '' B) := fun hB ↦
    measurableEmbedding_stereoToSphere.comap_apply _ _
  have hμs_fin : IsFiniteMeasure μs := by
    refine ⟨?_⟩
    rw [hμs_apply MeasurableSet.univ]
    exact (measure_mono (Set.subset_univ _)).trans_lt
      (by rw [measure_univ]; exact ENNReal.one_lt_top)
  have hμs_pos : μs Set.univ ≠ 0 := by
    rw [hμs_apply MeasurableSet.univ]
    intro hzero
    have hcomp : stereoToSphere '' (Set.univ : Set E) =
        ({sphereInfinity (E := E)} : Set (Metric.sphere (0 : V) 1))ᶜ := by
      ext θ
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ stereoToSphere_ne_sphereInfinity z, exists_stereoToSphere_eq⟩
    rw [hcomp] at hzero
    have hinf_one : sphereProbMeasure V {sphereInfinity (E := E)} = 1 := by
      have hadd := measure_add_measure_compl (μ := sphereProbMeasure V)
        (measurableSet_singleton (sphereInfinity (E := E)))
      rw [hzero, add_zero, measure_univ] at hadd; exact hadd
    have hzero_le : sphereProbMeasure V {sphereZero (E := E)} = 0 := by
      have hsub : ({sphereZero (E := E)} : Set (Metric.sphere (0 : V) 1)) ⊆
          {sphereInfinity (E := E)}ᶜ := by
        intro θ hθ; rw [Set.mem_singleton_iff] at hθ; subst hθ
        rw [Set.mem_compl_iff, Set.mem_singleton_iff, ← stereoToSphere_zero]
        exact stereoToSphere_ne_sphereInfinity 0
      exact measure_mono_null hsub hzero
    have hinv_map : (sphereProbMeasure V).map (lorentzUnitInversion (E := E) • ·) =
        sphereProbMeasure V := by
      rw [map_sphereProbMeasure_smul]
      have hd : ∀ θ : Metric.sphere (0 : V) 1,
          ((lorentzUnitInversion (E := E))⁻¹ (1, (θ : V))).1 = 1 := fun θ ↦ by
        rw [lorentzUnitInversion_inv, lorentzUnitInversion_apply]
      have hdens : (fun θ : Metric.sphere (0 : V) 1 ↦
          ENNReal.ofReal ((((lorentzUnitInversion (E := E))⁻¹ (1, (θ : V))).1) ^
            (-((Module.finrank ℝ V - 1 : ℕ) : ℝ)))) = (1 : Metric.sphere (0 : V) 1 → ℝ≥0∞) :=
        funext fun θ ↦ by rw [hd θ, Real.one_rpow, ENNReal.ofReal_one]; rfl
      rw [hdens, withDensity_one]
    have hpre : (fun θ : Metric.sphere (0 : V) 1 ↦ lorentzUnitInversion (E := E) • θ) ⁻¹'
        {sphereZero (E := E)} = {sphereInfinity (E := E)} := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        have h1 := congrArg (lorentzUnitInversion (E := E) • ·) h
        rw [← mul_smul, lorentzUnitInversion_mul_self, one_smul,
          lorentzUnitInversion_smul_sphereZero] at h1
        exact h1
      · rintro rfl; exact lorentzUnitInversion_smul_sphereInfinity
    have hcontra : (0 : ℝ≥0∞) = 1 := by
      rw [← hzero_le, ← hinv_map,
        Measure.map_apply (continuous_smul_sphere_const _).measurable (measurableSet_singleton _),
        hpre, hinf_one]
    exact zero_ne_one hcontra
  have hshift : ∀ x : E, μs ((fun y : E ↦ x + y) ⁻¹' A) = 0 := fun x ↦ by
    have hpre_meas : MeasurableSet ((fun y : E ↦ x + y) ⁻¹' A) :=
      hA.preimage (continuous_const.add continuous_id).measurable
    rw [hμs_apply hpre_meas]
    let g := lorentzUpperHorocycle x
    have him : stereoToSphere '' ((fun y : E ↦ x + y) ⁻¹' A) =
        (fun θ : Metric.sphere (0 : V) 1 ↦ g • θ) ⁻¹' (stereoToSphere '' A) := by
      ext θ
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hyA, rfl⟩
        refine ⟨x + y, hyA, ?_⟩
        dsimp only [g]
        rw [lorentzUpperHorocycle_eq_similarity, lorentzSimilarity_smul_stereoToSphere,
          LinearIsometryEquiv.coe_refl, id_eq, one_smul, add_comm]
      · rintro ⟨z, hzA, hgz⟩
        have hne : θ ≠ sphereInfinity := fun hinf ↦ by
          dsimp only [g] at hgz
          rw [hinf, lorentzUpperHorocycle_eq_similarity,
            lorentzSimilarity_smul_sphereInfinity] at hgz
          exact stereoToSphere_ne_sphereInfinity z hgz
        obtain ⟨y, rfl⟩ := exists_stereoToSphere_eq hne
        dsimp only [g] at hgz
        rw [lorentzUpperHorocycle_eq_similarity, lorentzSimilarity_smul_stereoToSphere,
          LinearIsometryEquiv.coe_refl, id_eq, one_smul, add_comm] at hgz
        exact ⟨y, stereoToSphere_injective hgz ▸ hzA, rfl⟩
    rw [him, ← Measure.map_apply (continuous_smul_sphere_const g).measurable
      (measurableSet_stereoToSphere_image hA), map_sphereProbMeasure_smul,
      withDensity_apply _ (measurableSet_stereoToSphere_image hA)]
    exact setLIntegral_measure_zero (stereoToSphere '' A) _ h0
  have hmeas_ind :
      Measurable (Function.uncurry fun x y : E ↦ A.indicator (1 : E → ℝ≥0∞) (x + y)) :=
    (measurable_one.indicator hA).comp (continuous_fst.add continuous_snd).measurable
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure E)) (ν := μs)
    hmeas_ind.aemeasurable
  have hlhs : ∫⁻ x : E, ∫⁻ y : E, A.indicator (1 : E → ℝ≥0∞) (x + y) ∂μs ∂volume = 0 := by
    have hinner : ∀ x : E, ∫⁻ y : E, A.indicator (1 : E → ℝ≥0∞) (x + y) ∂μs = 0 := fun x ↦ by
      have hfun : (fun y : E ↦ A.indicator (1 : E → ℝ≥0∞) (x + y)) =
          ((fun y : E ↦ x + y) ⁻¹' A).indicator (1 : E → ℝ≥0∞) := by
        ext y; by_cases h : x + y ∈ A <;> simp [Set.indicator, h]
      rw [hfun]
      exact (lintegral_indicator_one
        (hA.preimage (continuous_const.add continuous_id).measurable)).trans (hshift x)
    simp [hinner]
  have hrhs : ∫⁻ y : E, ∫⁻ x : E, A.indicator (1 : E → ℝ≥0∞) (x + y) ∂volume ∂μs =
      (volume : Measure E) A * μs Set.univ := by
    have hinner : ∀ y : E, ∫⁻ x : E, A.indicator (1 : E → ℝ≥0∞) (x + y) ∂volume =
        (volume : Measure E) A := fun y ↦ by
      have hfun : (fun x : E ↦ A.indicator (1 : E → ℝ≥0∞) (x + y)) =
          ((fun x : E ↦ x + y) ⁻¹' A).indicator (1 : E → ℝ≥0∞) := by
        ext x; by_cases h : x + y ∈ A <;> simp [Set.indicator, h]
      rw [hfun]
      exact (lintegral_indicator_one
        (hA.preimage (continuous_id.add continuous_const).measurable)).trans
          (measure_preimage_add_right volume y A)
    simp_rw [hinner]
    rw [lintegral_const]
  have hprod : (volume : Measure E) A * μs Set.univ = 0 := by
    rw [← hrhs, ← hswap, hlhs]
  exact (mul_eq_zero.mp hprod).resolve_right hμs_pos

/-- For a parabolic-preserving measurable equivariant boundary map `f` between finite-covolume
torsion-free lattices with cusps at `sphereInfinity`, the stereographic preimage of any closed
Euclidean ball `closedBall 0 r` has finite Lebesgue measure. -/
private theorem finite_volume_preimage_closedBall_of_equiv
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))}
    [DiscreteTopology Γ₁] [DiscreteTopology Γ₂]
    (hΓ₁_tf : IsTorsionFree Γ₁) (hΓ₂_tf : IsTorsionFree Γ₂)
    (hΓ₁_vol : HasFiniteCovolume Γ₁)
    (hξ₁ : IsParabolicFixedPoint Γ₁ (sphereInfinity (E := E)))
    (hξ₂ : IsParabolicFixedPoint Γ₂ (sphereInfinity (E := E)))
    (φ : Γ₁ ≃* Γ₂)
    (hφ_fix : ∀ γ : Γ₁, γ.1 • (sphereInfinity (E := E)) = sphereInfinity (E := E) ↔
      (φ γ).1 • (sphereInfinity (E := E)) = sphereInfinity (E := E))
    {f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hf : Measurable f)
    (hequiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure (WithLp 2 (E × ℝ))),
      f (γ.1 • θ) = (φ γ).1 • f θ)
    {r : ℝ} (_hr : 0 ≤ r) :
    (volume : Measure E)
      (stereoToSphere ⁻¹' (f ⁻¹' (stereoToSphere '' Metric.closedBall (0 : E) r))) < ⊤ := by
  let V := WithLp 2 (E × ℝ)
  have _ : Nontrivial V :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), by intro h; simpa using congrArg WithLp.ofLp h⟩⟩
  let P₁ := parabolicSubgroup Γ₁ (sphereInfinity (E := E))
  let P₂ := parabolicSubgroup Γ₂ (sphereInfinity (E := E))
  have hP₁ : P₁ ≤ lorentzEuclideanSubgroup :=
    parabolicSubgroup_sphereInfinity_le_euclidean hΓ₁_tf hξ₁
  have hP₂ : P₂ ≤ lorentzEuclideanSubgroup :=
    parabolicSubgroup_sphereInfinity_le_euclidean hΓ₂_tf hξ₂
  let B : Set E := Metric.closedBall (0 : E) r
  let B_sph : Set (Metric.sphere (0 : V) 1) := stereoToSphere '' B
  have hBsph_meas : MeasurableSet B_sph :=
    measurableSet_stereoToSphere_image Metric.isClosed_closedBall.measurableSet
  let K_cpt : Set (OrthochronousLorentz V) :=
    (lorentzUpperHorocycle '' Metric.closedBall (0 : E) (2 * r)) *
      (lorentzBaseStabilizer V : Set _)
  have hKcpt_comp : IsCompact K_cpt :=
    ((isCompact_closedBall (0 : E) (2 * r)).image continuous_lorentzUpperHorocycle).mul
      isCompact_lorentzBaseStabilizer
  let _ : DiscreteTopology P₂ :=
    Topology.IsEmbedding.discreteTopology (f := fun p : P₂ ↦ (⟨p.1, p.2.1⟩ : Γ₂))
      ((Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).mp
        Topology.IsEmbedding.subtypeVal)
  let F₂ : Set (OrthochronousLorentz V) := K_cpt ∩ (P₂ : Set _)
  have hF₂_fin : F₂.Finite := finite_inter_of_isCompact_discrete P₂ hKcpt_comp
  let K_mult : ℕ := hF₂_fin.toFinset.card
  have hP₂_mult : ∀ θ : Metric.sphere (0 : V) 1,
      (∑' q : P₂, B_sph.indicator (1 : Metric.sphere (0 : V) 1 → ℝ≥0∞) (q.1 • θ)) ≤ K_mult := by
    intro θ
    by_cases hex : ∃ q₁ : P₂, q₁.1 • θ ∈ B_sph
    · obtain ⟨q₁, y₁, hy₁B, hq₁_eq⟩ := hex
      let Sθ : Finset P₂ := hF₂_fin.toFinset.preimage (fun q : P₂ ↦ q.1 * q₁.1⁻¹) (by
        intro a _ b _ hab; exact Subtype.ext (mul_right_cancel hab))
      have hsupp : ∀ q : P₂, q ∉ Sθ →
          B_sph.indicator (1 : Metric.sphere (0 : V) 1 → ℝ≥0∞) (q.1 • θ) = 0 := by
        intro q hq_not
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨y₂, hy₂B, hq₂_eq⟩
        apply hq_not; exact Finset.mem_preimage.mpr (hF₂_fin.mem_toFinset.mpr (by
          have hrP₂ : q.1 * q₁.1⁻¹ ∈ P₂ := P₂.mul_mem q.2 (P₂.inv_mem q₁.2)
          refine ⟨?_, hrP₂⟩
          let g_r : lorentzEuclideanSubgroup (E := E) := ⟨q.1 * q₁.1⁻¹, hP₂ hrP₂⟩
          have hr_eq : g_r.1 • stereoToSphere y₁ = stereoToSphere y₂ := by
            dsimp only [g_r]; rw [hq₁_eq, mul_smul, inv_smul_smul, hq₂_eq]
          have hr_sim := coe_eq_lorentzSimilarity_euc g_r
          rw [hr_sim, lorentzSimilarity_smul_stereoToSphere, one_smul] at hr_eq
          have hy_eq : eucRot g_r y₁ + eucTrans g_r = y₂ := stereoToSphere_injective hr_eq
          have htrans_le : ‖eucTrans g_r‖ ≤ 2 * r := by
            have heq : eucTrans g_r = y₂ - eucRot g_r y₁ := by rw [← hy_eq]; abel
            rw [heq]
            have h1 : ‖y₂‖ ≤ r := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy₂B
            have h2 : ‖y₁‖ ≤ r := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hy₁B
            calc ‖y₂ - eucRot g_r y₁‖ ≤ ‖y₂‖ + ‖eucRot g_r y₁‖ := norm_sub_le _ _
              _ = ‖y₂‖ + ‖y₁‖ := by rw [LinearIsometryEquiv.norm_map]
              _ ≤ 2 * r := by linarith
          have hr_fac : g_r.1 = lorentzUpperHorocycle (eucTrans g_r) *
              lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId (eucRot g_r)) := by
            rw [hr_sim, lorentzUpperHorocycle_eq_similarity, ← lorentzSimilarity_one_zero,
              lorentzSimilarity_mul]; simp
          change g_r.1 ∈ K_cpt; rw [hr_fac]
          exact Set.mul_mem_mul ⟨eucTrans g_r, by simpa [Metric.mem_closedBall, dist_zero_right]
            using htrans_le, rfl⟩ (lorentzOfLinearIsometryEquiv_mem_baseStabilizer _)))
      rw [tsum_eq_sum hsupp]
      calc ∑ q ∈ Sθ, B_sph.indicator (1 : Metric.sphere (0 : V) 1 → ℝ≥0∞) (q.1 • θ)
          ≤ ∑ _q ∈ Sθ, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ Set.indicator_le_self' (fun _ _ ↦
            zero_le_one) _
        _ = (Sθ.card : ℝ≥0∞) := by simp
        _ ≤ (K_mult : ℝ≥0∞) := by
            have hle : Sθ.card ≤ hF₂_fin.toFinset.card :=
              Finset.card_le_card_of_injOn (fun q : P₂ ↦ q.1 * q₁.1⁻¹)
                (fun q hq ↦ (Finset.mem_preimage (f := fun q : P₂ ↦ q.1 * q₁.1⁻¹)).mp hq)
                (fun a _ b _ hab ↦ Subtype.ext (mul_right_cancel hab))
            exact_mod_cast hle
    · push Not at hex
      have h0 : ∀ q : P₂, B_sph.indicator (1 : Metric.sphere (0 : V) 1 → ℝ≥0∞) (q.1 • θ) = 0 :=
        fun q ↦ Set.indicator_of_notMem (hex q) _
      simp [h0]
  let A_R : Set E := stereoToSphere ⁻¹' (f ⁻¹' B_sph)
  have hAR_meas : MeasurableSet A_R :=
    (hBsph_meas.preimage hf).preimage continuous_stereoToSphere.measurable
  obtain ⟨Q₁, _, _, hQ₁_comp, _, _, hQ₁_cov, _, _, _⟩ :=
    cusp_cocompact_and_bounded_height hΓ₁_tf hΓ₁_vol hξ₁
  obtain ⟨hrot_P₁₀, g₁, _, hg₁_spec, _, hP₁₀_gen, _⟩ :=
    bieberbachAbelianSubgroup_isPureTranslation hΓ₁_tf hΓ₁_vol hξ₁
  let P₁₀ := bieberbachAbelianSubgroup P₁ hP₁
  have hP₁₀_le : P₁₀ ≤ P₁ := bieberbachAbelianSubgroup_le P₁ hP₁
  have _ : Countable P₁₀ := by
    let ψ : (Fin (Module.finrank ℝ E) → ℤ) → P₁₀ := fun c ↦
      ⟨(List.ofFn fun i : Fin (Module.finrank ℝ E) ↦ g₁ i ^ c i).prod,
        P₁₀.list_prod_mem fun x hx ↦ by
          rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
          exact P₁₀.zpow_mem (hg₁_spec i).1 (c i)⟩
    have hψ_surj : Function.Surjective ψ := fun ⟨γ, hγ⟩ ↦
      let ⟨c, hc⟩ := hP₁₀_gen γ hγ; ⟨c, Subtype.ext hc.symm⟩
    exact hψ_surj.countable
  have hQ₁_meas : MeasurableSet Q₁ := hQ₁_comp.isClosed.measurableSet
  have hQ₁_fin : (volume : Measure E) Q₁ < ⊤ := hQ₁_comp.measure_lt_top
  have hP₁₀_cov : ∀ v : E, ∃ p : P₁₀,
      v ∈ (fun w : E ↦ w + eucTrans ⟨p.1, hP₁ (hP₁₀_le p.2)⟩) '' Q₁ := fun v ↦ by
    obtain ⟨γ, hγQ⟩ := hQ₁_cov v
    have hrot1 : eucRot ⟨γ.1, hP₁ (hP₁₀_le γ.2)⟩ = 1 := hrot_P₁₀ γ.1 γ.2
    have hv_mem : v + eucTrans ⟨γ.1, hP₁ (hP₁₀_le γ.2)⟩ ∈ Q₁ := by
      simpa only [hrot1, LinearIsometryEquiv.coe_one, id_eq] using hγQ
    have hinv_trans : eucTrans ⟨γ.1⁻¹, hP₁ (hP₁₀_le (P₁₀.inv_mem γ.2))⟩ =
        -eucTrans ⟨γ.1, hP₁ (hP₁₀_le γ.2)⟩ := by
      have hsim := coe_eq_lorentzSimilarity_euc ⟨γ.1, hP₁ (hP₁₀_le γ.2)⟩
      have hinv_eq : (⟨γ.1⁻¹, hP₁ (hP₁₀_le (P₁₀.inv_mem γ.2))⟩ :
          lorentzEuclideanSubgroup (E := E)) =
          ⟨lorentzSimilarity 1 one_pos (LinearIsometryEquiv.refl ℝ E)
            (-eucTrans ⟨γ.1, hP₁ (hP₁₀_le γ.2)⟩), ⟨_, _, rfl⟩⟩ := by
        apply Subtype.ext
        change (⟨γ.1, hP₁ (hP₁₀_le γ.2)⟩ : lorentzEuclideanSubgroup (E := E)).1⁻¹ = _
        conv_lhs => rw [hsim, hrot1]
        rw [lorentzSimilarity_inv]
        change lorentzSimilarity (1⁻¹) _ (LinearIsometryEquiv.refl ℝ E).symm
          (-(1⁻¹ • (LinearIsometryEquiv.refl ℝ E).symm (eucTrans ⟨γ.1, hP₁ (hP₁₀_le γ.2)⟩))) = _
        simp only [inv_one, one_smul]; rfl
      rw [hinv_eq, eucTrans_lorentzSimilarity]
    refine ⟨⟨γ.1⁻¹, P₁₀.inv_mem γ.2⟩, v + eucTrans ⟨γ.1, hP₁ (hP₁₀_le γ.2)⟩, hv_mem, ?_⟩
    simp only [hinv_trans, add_neg_cancel_right]
  have hae_all : ∀ᵐ x ∂(volume : Measure E), ∀ p : P₁₀,
      f (p.1 • stereoToSphere x) = (φ ⟨p.1, (hP₁₀_le p.2).1⟩).1 • f (stereoToSphere x) :=
    ae_all_iff.mpr fun p ↦ by
      let N : Set (Metric.sphere (0 : V) 1) :=
        {θ | f (p.1 • θ) ≠ (φ ⟨p.1, (hP₁₀_le p.2).1⟩).1 • f θ}
      have hN_meas : MeasurableSet N :=
        (measurableSet_eq_fun (hf.comp (continuous_smul_sphere_const p.1).measurable)
          ((continuous_smul_sphere_const _).measurable.comp hf)).compl
      have hN0 : sphereProbMeasure V N = 0 := ae_iff.mp (hequiv ⟨p.1, (hP₁₀_le p.2).1⟩)
      exact ae_iff.mpr (volume_eq_zero_of_sphereProbMeasure_image_eq_zero
        (hN_meas.preimage continuous_stereoToSphere.measurable)
        (measure_mono_null (Set.image_preimage_subset stereoToSphere N) hN0))
  have hcov_set : A_R = ⋃ p : P₁₀, A_R ∩
      ((fun w : E ↦ w + eucTrans ⟨p.1, hP₁ (hP₁₀_le p.2)⟩) '' Q₁) := by
    ext v; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hv ↦ let ⟨p, hp⟩ := hP₁₀_cov v; ⟨p, hv, hp⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  have hterm : ∀ p : P₁₀,
      (volume : Measure E) (A_R ∩ ((fun w : E ↦ w + eucTrans ⟨p.1, hP₁ (hP₁₀_le p.2)⟩) '' Q₁)) =
        ∫⁻ x in Q₁, A_R.indicator (1 : E → ℝ≥0∞)
          (x + eucTrans ⟨p.1, hP₁ (hP₁₀_le p.2)⟩) ∂volume := fun p ↦ by
    let t := eucTrans ⟨p.1, hP₁ (hP₁₀_le p.2)⟩
    have hpre_eq : (fun x : E ↦ x + t) ⁻¹' (A_R ∩ ((fun w : E ↦ w + t) '' Q₁)) =
        Q₁ ∩ ((fun x : E ↦ x + t) ⁻¹' A_R) := by
      ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
      exact ⟨fun ⟨ha, w, hw, heq⟩ ↦ ⟨add_right_cancel heq ▸ hw, ha⟩,
        fun ⟨hx, ha⟩ ↦ ⟨ha, x, hx, rfl⟩⟩
    rw [← measure_preimage_add_right (volume : Measure E) t _, hpre_eq]
    have hfun : (fun x : E ↦ A_R.indicator (1 : E → ℝ≥0∞) (x + t)) =
        ((fun x : E ↦ x + t) ⁻¹' A_R).indicator (1 : E → ℝ≥0∞) := by
      ext x; by_cases h : x + t ∈ A_R <;> simp [Set.indicator, h]
    rw [hfun]
    have hm : MeasurableSet ((fun x : E ↦ x + t) ⁻¹' A_R) :=
      hAR_meas.preimage (continuous_id.add continuous_const).measurable
    rw [lintegral_indicator_one hm, Measure.restrict_apply hm, Set.inter_comm]
  have hsum_le : (volume : Measure E) A_R ≤ (K_mult : ℝ≥0∞) * (volume : Measure E) Q₁ := by
    calc (volume : Measure E) A_R
        = (volume : Measure E) (⋃ p : P₁₀, A_R ∩
            ((fun w : E ↦ w + eucTrans ⟨p.1, hP₁ (hP₁₀_le p.2)⟩) '' Q₁)) := by rw [← hcov_set]
      _ ≤ ∑' p : P₁₀, (volume : Measure E) (A_R ∩
            ((fun w : E ↦ w + eucTrans ⟨p.1, hP₁ (hP₁₀_le p.2)⟩) '' Q₁)) := measure_iUnion_le _
      _ = ∑' p : P₁₀, ∫⁻ x in Q₁, A_R.indicator (1 : E → ℝ≥0∞)
            (x + eucTrans ⟨p.1, hP₁ (hP₁₀_le p.2)⟩) ∂volume := by simp_rw [hterm]
      _ = ∫⁻ x in Q₁, ∑' p : P₁₀, A_R.indicator (1 : E → ℝ≥0∞)
            (x + eucTrans ⟨p.1, hP₁ (hP₁₀_le p.2)⟩) ∂volume := by
          rw [lintegral_tsum]
          intro p
          exact ((measurable_one.indicator hAR_meas).comp
            (continuous_id.add continuous_const).measurable).aemeasurable
      _ ≤ ∫⁻ _ in Q₁, (K_mult : ℝ≥0∞) ∂volume := by
          refine setLIntegral_mono_ae' hQ₁_meas ?_
          filter_upwards [hae_all] with x hx _
          let ι : P₁₀ → P₂ := fun p ↦
            ⟨(φ ⟨p.1, (hP₁₀_le p.2).1⟩).1, (φ ⟨p.1, (hP₁₀_le p.2).1⟩).2,
              (hφ_fix ⟨p.1, (hP₁₀_le p.2).1⟩).mp (hP₁₀_le p.2).2⟩
          have hι_inj : Function.Injective ι := fun p q hpq ↦ by
            have hval : (ι p).1 = (ι q).1 := congrArg (fun x : P₂ ↦ x.1) hpq
            have h1 : φ ⟨p.1, (hP₁₀_le p.2).1⟩ = φ ⟨q.1, (hP₁₀_le q.2).1⟩ := Subtype.ext hval
            exact Subtype.ext (congrArg (fun x : Γ₁ ↦ x.1) (φ.injective h1))
          have hterm_eq : ∀ p : P₁₀,
              A_R.indicator (1 : E → ℝ≥0∞) (x + eucTrans ⟨p.1, hP₁ (hP₁₀_le p.2)⟩) =
                B_sph.indicator (1 : Metric.sphere (0 : V) 1 → ℝ≥0∞)
                  ((ι p).1 • f (stereoToSphere x)) := fun p ↦ by
            have hp_smul : p.1 • stereoToSphere x =
                stereoToSphere (x + eucTrans ⟨p.1, hP₁ (hP₁₀_le p.2)⟩) := by
              have hsim := coe_eq_lorentzSimilarity_euc ⟨p.1, hP₁ (hP₁₀_le p.2)⟩
              have hrot := hrot_P₁₀ p.1 p.2
              change (⟨p.1, hP₁ (hP₁₀_le p.2)⟩ : lorentzEuclideanSubgroup (E := E)).1 •
                stereoToSphere x = _
              conv_lhs => rw [hsim, hrot]
              rw [lorentzSimilarity_smul_stereoToSphere, LinearIsometryEquiv.coe_one, id_eq,
                one_smul]
            have hiff : x + eucTrans ⟨p.1, hP₁ (hP₁₀_le p.2)⟩ ∈ A_R ↔
                (ι p).1 • f (stereoToSphere x) ∈ B_sph := by
              simp only [A_R, Set.mem_preimage, ← hp_smul, hx p]; rfl
            by_cases hmem : x + eucTrans ⟨p.1, hP₁ (hP₁₀_le p.2)⟩ ∈ A_R
            · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]; rfl
            · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem)]
          simp_rw [hterm_eq]
          exact (tsum_comp_le_tsum_of_injective hι_inj _).trans
            (hP₂_mult (f (stereoToSphere x)))
      _ = (K_mult : ℝ≥0∞) * (volume : Measure E) Q₁ := by rw [setLIntegral_const]
  exact hsum_le.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top K_mult) hQ₁_fin)

/-- **BCG Cusp Height Escape**: if `Γ₁, Γ₂ ≤ O⁺(WithLp 2 (E × ℝ))` are discrete torsion-free
finite-covolume subgroups with `sphereInfinity` as a cusp, `φ : Γ₁ ≃* Γ₂` preserves the stabilizer
of `sphereInfinity`, and `f : S(V) → S(V)` is measurable, a.e. `φ`-equivariant, with atomless
pushforward `Measure.map f (sphereProbMeasure V)`, then `height (bcgMapUpperHalfSpace f p) → ∞`
uniformly as `height p → ∞`. -/
theorem bcgMapUpperHalfSpace_height_tendsto_atTop
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {Γ₁ Γ₂ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))}
    [DiscreteTopology Γ₁] [DiscreteTopology Γ₂]
    (hΓ₁_tf : IsTorsionFree Γ₁) (hΓ₂_tf : IsTorsionFree Γ₂)
    (hΓ₁_vol : HasFiniteCovolume Γ₁) (hΓ₂_vol : HasFiniteCovolume Γ₂)
    (hξ₁ : IsParabolicFixedPoint Γ₁ (sphereInfinity (E := E)))
    (hξ₂ : IsParabolicFixedPoint Γ₂ (sphereInfinity (E := E)))
    (φ : Γ₁ ≃* Γ₂)
    (hφ_fix : ∀ γ : Γ₁, γ.1 • (sphereInfinity (E := E)) = sphereInfinity (E := E) ↔
      (φ γ).1 • (sphereInfinity (E := E)) = sphereInfinity (E := E))
    {f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hf : Measurable f)
    (hatomless : ∀ ξ, (Measure.map f (sphereProbMeasure (WithLp 2 (E × ℝ)))) {ξ} = 0)
    (hequiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure (WithLp 2 (E × ℝ))),
      f (γ.1 • θ) = (φ γ).1 • f θ) :
    ∀ R : ℝ, 0 < R → ∃ T : ℝ, 0 < T ∧
      ∀ p : UpperHalfSpace E, T < UpperHalfSpace.height p →
        R < UpperHalfSpace.height (bcgMapUpperHalfSpace f p) := by
  intro R hR
  let V := WithLp 2 (E × ℝ)
  have _ : Nontrivial V :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), by intro h; simpa using congrArg WithLp.ofLp h⟩⟩
  let P₁ := parabolicSubgroup Γ₁ (sphereInfinity (E := E))
  let P₂ := parabolicSubgroup Γ₂ (sphereInfinity (E := E))
  have hP₁ : P₁ ≤ lorentzEuclideanSubgroup :=
    parabolicSubgroup_sphereInfinity_le_euclidean hΓ₁_tf hξ₁
  have hP₂ : P₂ ≤ lorentzEuclideanSubgroup :=
    parabolicSubgroup_sphereInfinity_le_euclidean hΓ₂_tf hξ₂
  obtain ⟨Q₂, _, _, hQ₂_comp, _, _, hQ₂_cov, _, _, _⟩ :=
    cusp_cocompact_and_bounded_height hΓ₂_tf hΓ₂_vol hξ₂
  obtain ⟨D₀, hQ₂_sub⟩ := hQ₂_comp.isBounded.subset_closedBall (0 : E)
  let D : ℝ := max D₀ 0
  have hD_nn : 0 ≤ D := le_max_right D₀ 0
  have hQ₂_ball : Q₂ ⊆ Metric.closedBall (0 : E) D :=
    hQ₂_sub.trans (Metric.closedBall_subset_closedBall (le_max_left D₀ 0))
  let B : Set E := Metric.closedBall (0 : E) (D + 2 * R)
  let B_sph : Set (Metric.sphere (0 : V) 1) := stereoToSphere '' B
  have hBsph_meas : MeasurableSet B_sph :=
    measurableSet_stereoToSphere_image Metric.isClosed_closedBall.measurableSet
  let A_R : Set E := stereoToSphere ⁻¹' (f ⁻¹' B_sph)
  have hAR_meas : MeasurableSet A_R :=
    (hBsph_meas.preimage hf).preimage continuous_stereoToSphere.measurable
  have hAR_fin : (volume : Measure E) A_R < ⊤ :=
    finite_volume_preimage_closedBall_of_equiv hΓ₁_tf hΓ₂_tf hΓ₁_vol hξ₁ hξ₂ φ hφ_fix hf hequiv
      (by linarith)
  obtain ⟨C, hC_pos, hC_vis⟩ := exists_visualMeasure_stereo_le (E := E)
  let T : ℝ := 1 + 4 * C * (((volume : Measure E) A_R).toReal + 1)
  have hT_gt1 : 1 < T := by
    have hnn : 0 ≤ ((volume : Measure E) A_R).toReal := ENNReal.toReal_nonneg
    dsimp only [T]; nlinarith
  refine ⟨T, zero_lt_one.trans hT_gt1, fun p hp_ht ↦ ?_⟩
  by_contra hle; push Not at hle
  set q_img := bcgMapUpperHalfSpace f p
  set w : E := (q_img : WithLp 2 (E × ℝ)).fst
  set s : ℝ := UpperHalfSpace.height q_img
  have hnoatom : ∀ x : hyperboloid V, HasNoHeavyAtom ((visualMeasure x).map f) :=
    hasNoHeavyAtom_map_visualMeasure_of_noAtoms hf hatomless
  have hinf_zero :
      ((visualMeasure (cayleyToHyperboloid p)).map f) {sphereInfinity (E := E)} = 0 := by
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    have h0 : sphereProbMeasure V (f ⁻¹' {sphereInfinity (E := E)}) = 0 := by
      have h1 := hatomless (sphereInfinity (E := E))
      rwa [Measure.map_apply hf (measurableSet_singleton _)] at h1
    exact visualMeasure_absolutelyContinuous _ h0
  let _ : IsProbabilityMeasure ((visualMeasure (cayleyToHyperboloid p)).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have h38 : (3 / 8 : ℝ≥0∞) ≤ ((visualMeasure (cayleyToHyperboloid p)).map f)
      (stereoToSphere '' Metric.closedBall w (2 * s)) :=
    measure_stereoToSphere_closedBall_ge_of_barycenter (hnoatom _) hinf_zero q_img
      (cayleyToHyperboloid_bcgMapUpperHalfSpace f p).symm
  obtain ⟨γ₂, hγ₂Q⟩ := hQ₂_cov w
  have hγ₂P₂ : γ₂.1 ∈ P₂ := bieberbachAbelianSubgroup_le P₂ hP₂ γ₂.2
  have hsub_B : stereoToSphere '' Metric.closedBall w (2 * s) ⊆
      (fun θ : Metric.sphere (0 : V) 1 ↦ γ₂.1 • θ) ⁻¹' B_sph := by
    rintro _ ⟨z, hz, rfl⟩
    have hsim := coe_eq_lorentzSimilarity_euc ⟨γ₂.1, hP₂ hγ₂P₂⟩
    change γ₂.1 • stereoToSphere z ∈ B_sph
    have hsmul : γ₂.1 • stereoToSphere z =
        stereoToSphere (eucRot ⟨γ₂.1, hP₂ hγ₂P₂⟩ z + eucTrans ⟨γ₂.1, hP₂ hγ₂P₂⟩) := by
      change (⟨γ₂.1, hP₂ hγ₂P₂⟩ : lorentzEuclideanSubgroup (E := E)).1 • stereoToSphere z = _
      conv_lhs => rw [hsim]
      rw [lorentzSimilarity_smul_stereoToSphere, one_smul]
    rw [hsmul]
    refine ⟨_, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖eucRot ⟨γ₂.1, hP₂ hγ₂P₂⟩ w + eucTrans ⟨γ₂.1, hP₂ hγ₂P₂⟩‖ ≤ D := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hQ₂_ball hγ₂Q
    have h2 : ‖z - w‖ ≤ 2 * s := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hsplit : eucRot ⟨γ₂.1, hP₂ hγ₂P₂⟩ z + eucTrans ⟨γ₂.1, hP₂ hγ₂P₂⟩ =
        eucRot ⟨γ₂.1, hP₂ hγ₂P₂⟩ (z - w) +
          (eucRot ⟨γ₂.1, hP₂ hγ₂P₂⟩ w + eucTrans ⟨γ₂.1, hP₂ hγ₂P₂⟩) := by
      rw [map_sub]; abel
    rw [hsplit]
    calc ‖eucRot ⟨γ₂.1, hP₂ hγ₂P₂⟩ (z - w) +
            (eucRot ⟨γ₂.1, hP₂ hγ₂P₂⟩ w + eucTrans ⟨γ₂.1, hP₂ hγ₂P₂⟩)‖
        ≤ ‖eucRot ⟨γ₂.1, hP₂ hγ₂P₂⟩ (z - w)‖ +
            ‖eucRot ⟨γ₂.1, hP₂ hγ₂P₂⟩ w + eucTrans ⟨γ₂.1, hP₂ hγ₂P₂⟩‖ := norm_add_le _ _
      _ = ‖z - w‖ + ‖eucRot ⟨γ₂.1, hP₂ hγ₂P₂⟩ w + eucTrans ⟨γ₂.1, hP₂ hγ₂P₂⟩‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ D + 2 * R := by linarith
  let γ₁ : Γ₁ := φ.symm ⟨γ₂.1, hγ₂P₂.1⟩
  have hγ₁_eq : (φ γ₁).1 = γ₂.1 := congrArg Subtype.val (φ.apply_symm_apply _)
  have hγ₁P₁ : γ₁.1 ∈ P₁ := ⟨γ₁.2, (hφ_fix γ₁).mpr (by rw [hγ₁_eq]; exact hγ₂P₂.2)⟩
  let p' := lorentzToUpperHalfSpaceIsom γ₁.1 p
  have hp'_ht : UpperHalfSpace.height p' = UpperHalfSpace.height p := by
    have hsim := coe_eq_lorentzSimilarity_euc ⟨γ₁.1, hP₁ hγ₁P₁⟩
    have hmove : p' = UpperHalfSpace.similarity 1 one_pos (eucRot ⟨γ₁.1, hP₁ hγ₁P₁⟩)
        (eucTrans ⟨γ₁.1, hP₁ hγ₁P₁⟩) p := by
      dsimp only [p']; rw [lorentzToUpperHalfSpaceIsom_apply]
      change hyperboloidToUpperHalfSpace
        ((⟨γ₁.1, hP₁ hγ₁P₁⟩ : lorentzEuclideanSubgroup (E := E)).1 • cayleyToHyperboloid p) = _
      conv_lhs => rw [hsim]
      rw [← cayleyToHyperboloid_similarity, hyperboloidToUpperHalfSpace_cayley]
    rw [hmove, ← UpperHalfSpace.snd_coe]
    simp [UpperHalfSpace.coe_similarity_apply]
  have hae_eq : ∀ᵐ θ ∂(visualMeasure (cayleyToHyperboloid p)),
      γ₂.1 • f θ = f (γ₁.1 • θ) := by
    filter_upwards [visualMeasure_absolutelyContinuous _ (hequiv γ₁)] with θ hθ
    rw [hθ, hγ₁_eq]
  have hmeas_eq : visualMeasure (cayleyToHyperboloid p)
      (f ⁻¹' ((fun θ : Metric.sphere (0 : V) 1 ↦ γ₂.1 • θ) ⁻¹' B_sph)) =
      visualMeasure (cayleyToHyperboloid p') (f ⁻¹' B_sph) := by
    have h1 : visualMeasure (cayleyToHyperboloid p)
        (f ⁻¹' ((fun θ : Metric.sphere (0 : V) 1 ↦ γ₂.1 • θ) ⁻¹' B_sph)) =
        visualMeasure (cayleyToHyperboloid p)
          ((fun θ : Metric.sphere (0 : V) 1 ↦ γ₁.1 • θ) ⁻¹' (f ⁻¹' B_sph)) := by
      refine measure_congr ?_
      filter_upwards [hae_eq] with θ hθ
      simp only [Set.mem_preimage, hθ]
    rw [h1, ← Measure.map_apply (continuous_smul_sphere_const γ₁.1).measurable
      (hBsph_meas.preimage hf), map_visualMeasure_smul,
      ← cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom]
  have hvis_AR : visualMeasure (cayleyToHyperboloid p') (f ⁻¹' B_sph) =
      visualMeasure (cayleyToHyperboloid p') (stereoToSphere '' A_R) := by
    have hdiff : (f ⁻¹' B_sph) \ (stereoToSphere '' A_R) ⊆ {sphereInfinity (E := E)} := by
      intro θ ⟨hθ, hnot⟩
      by_contra hne
      obtain ⟨z, rfl⟩ := exists_stereoToSphere_eq hne
      exact hnot ⟨z, hθ, rfl⟩
    have hsub : stereoToSphere '' A_R ⊆ f ⁻¹' B_sph := Set.image_preimage_subset _ _
    have h0 :
        visualMeasure (cayleyToHyperboloid p') ((f ⁻¹' B_sph) \ (stereoToSphere '' A_R)) = 0 :=
      measure_mono_null hdiff (visualMeasure_absolutelyContinuous _
        (sphereProbMeasure_singleton_sphereInfinity hdim))
    have hunion : stereoToSphere '' A_R ∪ ((f ⁻¹' B_sph) \ (stereoToSphere '' A_R)) =
        f ⁻¹' B_sph := Set.union_sdiff_cancel hsub
    rw [← hunion]
    have hle1 : visualMeasure (cayleyToHyperboloid p')
        (stereoToSphere '' A_R ∪ ((f ⁻¹' B_sph) \ (stereoToSphere '' A_R))) ≤
        visualMeasure (cayleyToHyperboloid p') (stereoToSphere '' A_R) + 0 :=
      (measure_union_le _ _).trans (by rw [h0])
    exact le_antisymm (by simpa using hle1) (measure_mono Set.subset_union_left)
  let d := Module.finrank ℝ E
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hupper : (3 / 8 : ℝ≥0∞) ≤ ENNReal.ofReal (C * T⁻¹ ^ d) * (volume : Measure E) A_R := by
    have hstep1 : (3 / 8 : ℝ≥0∞) ≤ visualMeasure (cayleyToHyperboloid p') (stereoToSphere '' A_R) :=
      calc (3 / 8 : ℝ≥0∞)
          ≤ ((visualMeasure (cayleyToHyperboloid p)).map f)
              (stereoToSphere '' Metric.closedBall w (2 * s)) := h38
        _ ≤ ((visualMeasure (cayleyToHyperboloid p)).map f)
              ((fun θ : Metric.sphere (0 : V) 1 ↦ γ₂.1 • θ) ⁻¹' B_sph) := measure_mono hsub_B
        _ = visualMeasure (cayleyToHyperboloid p)
              (f ⁻¹' ((fun θ : Metric.sphere (0 : V) 1 ↦ γ₂.1 • θ) ⁻¹' B_sph)) :=
            Measure.map_apply hf (hBsph_meas.preimage (continuous_smul_sphere_const _).measurable)
        _ = visualMeasure (cayleyToHyperboloid p') (f ⁻¹' B_sph) := hmeas_eq
        _ = visualMeasure (cayleyToHyperboloid p') (stereoToSphere '' A_R) := hvis_AR
    have hstep2 := hC_vis p' hAR_meas
    rw [hp'_ht] at hstep2
    have hmono : C * (UpperHalfSpace.height p)⁻¹ ^ d ≤ C * T⁻¹ ^ d := by
      gcongr; exact inv_nonneg.mpr (UpperHalfSpace.height_pos p).le
    exact hstep1.trans (hstep2.trans (by gcongr))
  have hlt38 : ENNReal.ofReal (C * T⁻¹ ^ d) * (volume : Measure E) A_R < 3 / 8 := by
    have hpow : T⁻¹ ^ d ≤ T⁻¹ :=
      (pow_le_pow_of_le_one (inv_nonneg.mpr hT_pos.le) (inv_le_one_of_one_le₀ hT_gt1.le) hdim).trans
        (pow_one _).le
    have hreal : C * T⁻¹ ^ d * ((volume : Measure E) A_R).toReal < 3 / 8 := by
      have hnn : 0 ≤ ((volume : Measure E) A_R).toReal := ENNReal.toReal_nonneg
      have hdenom_pos : 0 < 4 * C * (((volume : Measure E) A_R).toReal + 1) := by positivity
      have h1 : C * T⁻¹ ^ d * ((volume : Measure E) A_R).toReal ≤
          C * T⁻¹ * ((volume : Measure E) A_R).toReal := by gcongr
      have h2 : T⁻¹ < (4 * C * (((volume : Measure E) A_R).toReal + 1))⁻¹ :=
        (inv_lt_inv₀ hT_pos hdenom_pos).mpr (by dsimp only [T]; linarith)
      have h3 : C * T⁻¹ * ((volume : Measure E) A_R).toReal ≤
          C * (4 * C * (((volume : Measure E) A_R).toReal + 1))⁻¹ *
            (((volume : Measure E) A_R).toReal + 1) := by gcongr; linarith
      have h4 : C * (4 * C * (((volume : Measure E) A_R).toReal + 1))⁻¹ *
          (((volume : Measure E) A_R).toReal + 1) = 1 / 4 := by
        have hA_ne : (((volume : Measure E) A_R).toReal + 1) ≠ 0 := by positivity
        field_simp [hC_pos.ne', hA_ne]
      linarith
    have hprod_eq : ENNReal.ofReal (C * T⁻¹ ^ d) * (volume : Measure E) A_R =
        ENNReal.ofReal (C * T⁻¹ ^ d * ((volume : Measure E) A_R).toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hAR_fin.ne]
      rw [← ENNReal.ofReal_mul (by positivity)]
    rw [hprod_eq, show (3 / 8 : ℝ≥0∞) = ENNReal.ofReal (3 / 8) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hreal
  exact not_lt_of_ge hupper hlt38

end CuspHeightEscape

/-! ### 2. Properness Criterion on Hyperbolic Quotients & BCG / Geodesic Homotopy Properness -/

section QuotientProperness

variable {d : ℕ}

local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "ModV" => WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
local notation "Sph" => Metric.sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) 1

/-- Embed a subgroup of `SO⁺(ModV)` into `O⁺(ModV)`. -/
def subgroupSOToO (Γ : Subgroup (SpecialOrthochronousLorentz ModV)) :
    Subgroup (OrthochronousLorentz ModV) :=
  Γ.map (specialOrthochronousLorentzSubgroup ModV).subtype

/-- Canonical group isomorphism `Γ ≃* subgroupSOToO Γ`. -/
def mulEquivSubgroupSOToO (Γ : Subgroup (SpecialOrthochronousLorentz ModV)) :
    Γ ≃* subgroupSOToO Γ where
  toFun γ := ⟨γ.1.1, ⟨γ.1, γ.2, rfl⟩⟩
  invFun δ := ⟨δ.2.choose, δ.2.choose_spec.1⟩
  left_inv γ := Subtype.ext (Subtype.ext (by
    exact (show (⟨γ.1.1, ⟨γ.1, γ.2, rfl⟩⟩ : subgroupSOToO Γ).2.choose.1 = γ.1.1 from
      (⟨γ.1.1, ⟨γ.1, γ.2, rfl⟩⟩ : subgroupSOToO Γ).2.choose_spec.2)))
  right_inv δ := Subtype.ext δ.2.choose_spec.2
  map_mul' _ _ := Subtype.ext rfl

@[simp] theorem coe_mulEquivSubgroupSOToO (Γ : Subgroup (SpecialOrthochronousLorentz ModV))
    (γ : Γ) : (mulEquivSubgroupSOToO Γ γ).1 = γ.1.1 := rfl

instance instDiscreteTopologySubgroupSOToO
    (Γ : Subgroup (SpecialOrthochronousLorentz ModV)) [DiscreteTopology Γ] :
    DiscreteTopology (subgroupSOToO Γ) := by
  let einv : subgroupSOToO Γ → Γ := (mulEquivSubgroupSOToO Γ).symm
  have hval_eq : ∀ δ : subgroupSOToO Γ, (einv δ).1.1 = δ.1 := fun δ ↦ δ.2.choose_spec.2
  have hcont_inv : Continuous einv := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hfun : (fun δ : subgroupSOToO Γ ↦ (einv δ).1.1) = Subtype.val := funext hval_eq
    change Continuous (fun δ : subgroupSOToO Γ ↦ (einv δ).1.1)
    rw [hfun]; exact continuous_subtype_val
  have he_inj : Function.Injective einv := (mulEquivSubgroupSOToO Γ).symm.injective
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hpre : einv ⁻¹' {einv x} = {x} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact he_inj.eq_iff
  rw [← hpre]
  exact (isOpen_discrete {einv x}).preimage hcont_inv

/-- Hyperbolic distance bounds the log-height ratio in `UpperHalfSpace E`. -/
private theorem abs_log_div_height_le_hyperboloidDist (p q : UpperHalfSpace Euc) :
    |Real.log (UpperHalfSpace.height p / UpperHalfSpace.height q)| ≤
      Hyperboloid.hyperboloidDist (cayleyToHyperboloid p) (cayleyToHyperboloid q) := by
  have hp : 0 < UpperHalfSpace.height p := UpperHalfSpace.height_pos p
  have hq : 0 < UpperHalfSpace.height q := UpperHalfSpace.height_pos q
  have hcosh_le : Real.cosh (Real.log (UpperHalfSpace.height p / UpperHalfSpace.height q)) ≤
      Real.cosh (Hyperboloid.hyperboloidDist (cayleyToHyperboloid p) (cayleyToHyperboloid q)) := by
    have h1 := cosh_hyperboloidDist_cayley_sub_one p q
    have h2 : Real.cosh (Real.log (UpperHalfSpace.height p / UpperHalfSpace.height q)) - 1 =
        (UpperHalfSpace.height p - UpperHalfSpace.height q) ^ 2 /
          (2 * UpperHalfSpace.height p * UpperHalfSpace.height q) := by
      rw [Real.cosh_eq, Real.exp_log (div_pos hp hq), Real.exp_neg, Real.exp_log (div_pos hp hq)]
      field_simp [hp.ne', hq.ne']; ring
    have h3 : (UpperHalfSpace.height p - UpperHalfSpace.height q) ^ 2 /
        (2 * UpperHalfSpace.height p * UpperHalfSpace.height q) ≤
        (‖(p : ModV).fst - (q : ModV).fst‖ ^ 2 +
          (UpperHalfSpace.height p - UpperHalfSpace.height q) ^ 2) /
          (2 * UpperHalfSpace.height p * UpperHalfSpace.height q) := by
      gcongr; linarith [sq_nonneg ‖(p : ModV).fst - (q : ModV).fst‖]
    linarith
  have h := Real.cosh_le_cosh.mp hcosh_le
  rwa [abs_of_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _)] at h

/-- If `height q > e * T` and `d(p, q) < 1`, then `height p > T`. -/
private theorem height_gt_of_hyperboloidDist_lt_one {T : ℝ} (_hT : 0 < T)
    {p q : UpperHalfSpace Euc}
    (hq : Real.exp 1 * T < UpperHalfSpace.height q)
    (hd : Hyperboloid.hyperboloidDist (cayleyToHyperboloid p) (cayleyToHyperboloid q) < 1) :
    T < UpperHalfSpace.height p := by
  have hp : 0 < UpperHalfSpace.height p := UpperHalfSpace.height_pos p
  have hq_pos : 0 < UpperHalfSpace.height q := UpperHalfSpace.height_pos q
  have hlog : Real.log (UpperHalfSpace.height q / UpperHalfSpace.height p) < 1 := by
    have h1 := abs_log_div_height_le_hyperboloidDist q p
    rw [Hyperboloid.hyperboloidDist_comm] at h1
    exact (le_abs_self _).trans_lt (h1.trans_lt hd)
  have hdiv : UpperHalfSpace.height q / UpperHalfSpace.height p < Real.exp 1 := by
    rwa [← Real.log_lt_iff_lt_exp (div_pos hq_pos hp)]
  have hmul : UpperHalfSpace.height q < Real.exp 1 * UpperHalfSpace.height p :=
    (div_lt_iff₀ hp).mp hdiv
  have h1 : Real.exp 1 * T < Real.exp 1 * UpperHalfSpace.height p := hq.trans hmul
  exact (mul_lt_mul_iff_right₀ (Real.exp_pos 1)).mp h1

/-- Every compact subset of `HyperbolicQuotient Γ` is disjoint from a sufficiently high
sub-horoball of every precisely invariant cusp horoball. -/
private theorem exists_disjoint_horoball_of_isCompact
    {Γ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Γ] [IsCancelSMul Γ (UpperHalfSpace Euc)]
    (hΓ_tf : IsTorsionFree (subgroupSOToO Γ))
    {ξ : Sph} (hξ : IsParabolicFixedPoint (subgroupSOToO Γ) ξ)
    {g : OrthochronousLorentz ModV} (hg : g • ξ = sphereInfinity (E := Euc))
    {T : ℝ} (hT : 0 < T)
    (hprec : ∀ γ ∈ subgroupSOToO Γ,
      (lorentzToUpperHalfSpaceIsom γ ''
          (lorentzToUpperHalfSpaceIsom g⁻¹ '' horoballAtInfinity T) ∩
        (lorentzToUpperHalfSpaceIsom g⁻¹ '' horoballAtInfinity T)).Nonempty →
      γ ∈ parabolicSubgroup (subgroupSOToO Γ) ξ)
    {C : Set (HyperbolicQuotient Γ)} (hC : IsCompact C) :
    ∃ R : ℝ, T ≤ R ∧
      Disjoint C (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace Euc)) ''
        (lorentzToUpperHalfSpaceIsom g⁻¹ '' horoballAtInfinity R)) := by
  let π₀ : UpperHalfSpace Euc → HyperbolicQuotient Γ :=
    Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace Euc))
  have hπ_open : IsOpenMap π₀ :=
    (isLocalDiffeomorph_quotientMk (G := Γ) (I := 𝓘(ℝ, ModV)) (n := ∞)).isOpenMap
  let H := lorentzToUpperHalfSpaceIsom g⁻¹ '' horoballAtInfinity T
  -- Height preservation under `parabolicSubgroup (subgroupSOToO Γ) ξ` conjugated by `g`
  have hht_pres : ∀ γ ∈ parabolicSubgroup (subgroupSOToO Γ) ξ, ∀ w : UpperHalfSpace Euc,
      UpperHalfSpace.height (lorentzToUpperHalfSpaceIsom g (lorentzToUpperHalfSpaceIsom γ w)) =
        UpperHalfSpace.height (lorentzToUpperHalfSpaceIsom g w) := by
    intro γ hγ w
    let Γ' := conjSubgroup g (subgroupSOToO Γ)
    let _ : DiscreteTopology Γ' := discreteTopology_conj g (subgroupSOToO Γ)
    have hΓ'_tf : IsTorsionFree Γ' := isTorsionFree_conj g hΓ_tf
    have hξ' : IsParabolicFixedPoint Γ' (sphereInfinity (E := Euc)) := by
      obtain ⟨p, hpΓ, hp_para, hp_fix⟩ := hξ
      refine ⟨g * p * g⁻¹, mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hpΓ),
        (isParabolic_conj g p).mpr hp_para, ?_⟩
      rw [← hg, mul_smul, mul_smul, inv_smul_smul, hp_fix]
    have hP' := parabolicSubgroup_sphereInfinity_le_euclidean hΓ'_tf hξ'
    have hγ'_mem : g * γ * g⁻¹ ∈ parabolicSubgroup Γ' (sphereInfinity (E := Euc)) :=
      ⟨mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hγ.1), by
        rw [← hg, mul_smul, mul_smul, inv_smul_smul, hγ.2]⟩
    have hsim := coe_eq_lorentzSimilarity_euc ⟨g * γ * g⁻¹, hP' hγ'_mem⟩
    have hmove : lorentzToUpperHalfSpaceIsom g (lorentzToUpperHalfSpaceIsom γ w) =
        UpperHalfSpace.similarity 1 one_pos (eucRot ⟨g * γ * g⁻¹, hP' hγ'_mem⟩)
          (eucTrans ⟨g * γ * g⁻¹, hP' hγ'_mem⟩) (lorentzToUpperHalfSpaceIsom g w) := by
      apply Function.LeftInverse.injective (hyperboloidToUpperHalfSpace_cayley (E := Euc))
      rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
        cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom, cayleyToHyperboloid_similarity,
        cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom]
      have h1 : g • (γ • cayleyToHyperboloid w) =
          (⟨g * γ * g⁻¹, hP' hγ'_mem⟩ : lorentzEuclideanSubgroup (E := Euc)).1 •
            (g • cayleyToHyperboloid w) := by simp [mul_smul]
      rw [h1]; conv_lhs => rw [hsim]
    rw [hmove, ← UpperHalfSpace.snd_coe]
    simp [UpperHalfSpace.coe_similarity_apply]
  -- Helper: from `x ∈ openHypBall w 1` and `π₀ (g⁻¹ • p) = π₀ x`, extract `γ : Γ` with
  -- `d(g • γ • w, p) < 1`
  have hdist_of_eq : ∀ {w x p : UpperHalfSpace Euc}, x ∈ openHypBall w 1 →
      π₀ (lorentzToUpperHalfSpaceIsom g⁻¹ p) = π₀ x →
      ∃ γ : Γ, Hyperboloid.hyperboloidDist
        (cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom g
          (lorentzToUpperHalfSpaceIsom γ.1.1 w)))
        (cayleyToHyperboloid p) < 1 := by
    intro w x p hx hπeq
    obtain ⟨γ, hγ_eq⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hπeq)
    refine ⟨γ, ?_⟩
    have hxeq : lorentzToUpperHalfSpaceIsom γ.1.1 x = lorentzToUpperHalfSpaceIsom g⁻¹ p := by
      simpa only [subgroupSpecialLorentz_smul_upperHalfSpace] using hγ_eq
    have hx' : Hyperboloid.hyperboloidDist (cayleyToHyperboloid w) (cayleyToHyperboloid x) < 1 :=
      hx
    rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
      cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
      ← OrthochronousLorentz.hyperboloidDist_smul (g * γ.1.1)⁻¹]
    have hR : (g * γ.1.1)⁻¹ • cayleyToHyperboloid p = cayleyToHyperboloid x := by
      have h1 := congrArg cayleyToHyperboloid hxeq
      rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
        cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom] at h1
      have h2 := congrArg (γ.1.1⁻¹ • ·) h1
      simpa only [mul_inv_rev, mul_smul, inv_smul_smul] using h2.symm
    rw [hR]; simpa only [mul_inv_rev, mul_smul, inv_smul_smul] using hx'
  -- For each `y ∈ C`, choose an open neighborhood `O y` disjoint from `π₀ '' (g⁻¹ '' horoball M y)`
  have hlocal : ∀ y : HyperbolicQuotient Γ, ∃ (O : Set (HyperbolicQuotient Γ)) (M : ℝ),
      IsOpen O ∧ y ∈ O ∧ T ≤ M ∧
      Disjoint O (π₀ '' (lorentzToUpperHalfSpaceIsom g⁻¹ '' horoballAtInfinity M)) := fun y ↦ by
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective y
    have hO_open : IsOpen (π₀ '' openHypBall w 1) := hπ_open _ (isOpen_openHypBall w 1)
    have hO_mem : π₀ w ∈ π₀ '' openHypBall w 1 :=
      ⟨w, by rw [mem_openHypBall_iff, Hyperboloid.hyperboloidDist_self]; exact zero_lt_one, rfl⟩
    by_cases hex : ∃ γ₀ ∈ subgroupSOToO Γ, lorentzToUpperHalfSpaceIsom γ₀ w ∈ H
    · obtain ⟨γ₀, hγ₀Γ, hγ₀H⟩ := hex
      let h_w : ℝ := UpperHalfSpace.height
        (lorentzToUpperHalfSpaceIsom g (lorentzToUpperHalfSpaceIsom γ₀ w))
      let M : ℝ := Real.exp 1 * (max T h_w + 1)
      have hM_ge : T ≤ M := by
        have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have h2 : T ≤ max T h_w + 1 := by linarith [le_max_left T h_w]
        nlinarith [hT]
      refine ⟨π₀ '' openHypBall w 1, M, hO_open, hO_mem, hM_ge, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨q, ⟨p, hpM, rfl⟩, hπeq⟩
      obtain ⟨γ, hd1⟩ := hdist_of_eq hx hπeq
      have hγ_mem : γ.1.1 ∈ subgroupSOToO Γ := ⟨γ.1, γ.2, rfl⟩
      have hp_gt1 : Real.exp 1 * T < UpperHalfSpace.height p :=
        (mul_lt_mul_of_pos_left (by linarith [le_max_left T h_w]) (Real.exp_pos 1)).trans hpM
      have hγw_gtT : T < UpperHalfSpace.height
          (lorentzToUpperHalfSpaceIsom g (lorentzToUpperHalfSpaceIsom γ.1.1 w)) :=
        height_gt_of_hyperboloidDist_lt_one hT hp_gt1 hd1
      have hγw_H : lorentzToUpperHalfSpaceIsom γ.1.1 w ∈ H :=
        ⟨lorentzToUpperHalfSpaceIsom g (lorentzToUpperHalfSpaceIsom γ.1.1 w), hγw_gtT, by
          simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]⟩
      have hprod_P : γ.1.1 * γ₀⁻¹ ∈ parabolicSubgroup (subgroupSOToO Γ) ξ :=
        hprec (γ.1.1 * γ₀⁻¹) ((subgroupSOToO Γ).mul_mem hγ_mem ((subgroupSOToO Γ).inv_mem hγ₀Γ))
          ⟨lorentzToUpperHalfSpaceIsom γ.1.1 w, ⟨lorentzToUpperHalfSpaceIsom γ₀ w, hγ₀H, by
            simp [lorentzToUpperHalfSpaceIsom_apply, mul_smul]⟩, hγw_H⟩
      have hht_eq : UpperHalfSpace.height
          (lorentzToUpperHalfSpaceIsom g (lorentzToUpperHalfSpaceIsom γ.1.1 w)) = h_w := by
        have hrew : lorentzToUpperHalfSpaceIsom γ.1.1 w =
            lorentzToUpperHalfSpaceIsom (γ.1.1 * γ₀⁻¹) (lorentzToUpperHalfSpaceIsom γ₀ w) := by
          simp [lorentzToUpperHalfSpaceIsom_apply, mul_smul]
        rw [hrew]; exact hht_pres _ hprod_P _
      have hgt_hw : max T h_w + 1 < UpperHalfSpace.height
          (lorentzToUpperHalfSpaceIsom g (lorentzToUpperHalfSpaceIsom γ.1.1 w)) :=
        height_gt_of_hyperboloidDist_lt_one (by linarith [le_max_left T h_w]) hpM hd1
      rw [hht_eq] at hgt_hw
      linarith [le_max_right T h_w]
    · push Not at hex
      let M : ℝ := Real.exp 1 * T + 1
      have hM_ge : T ≤ M := by nlinarith [Real.one_le_exp zero_le_one, hT]
      refine ⟨π₀ '' openHypBall w 1, M, hO_open, hO_mem, hM_ge, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨q, ⟨p, hpM, rfl⟩, hπeq⟩
      obtain ⟨γ, hd1⟩ := hdist_of_eq hx hπeq
      have hp_gt : Real.exp 1 * T < UpperHalfSpace.height p := by
        have hlt : Real.exp 1 * T < M := by dsimp only [M]; linarith
        exact hlt.trans hpM
      have hγw_gtT : T < UpperHalfSpace.height
          (lorentzToUpperHalfSpaceIsom g (lorentzToUpperHalfSpaceIsom γ.1.1 w)) :=
        height_gt_of_hyperboloidDist_lt_one hT hp_gt hd1
      exact hex γ.1.1 ⟨γ.1, γ.2, rfl⟩ ⟨_, hγw_gtT, by
        simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]⟩
  let O_of : HyperbolicQuotient Γ → Set (HyperbolicQuotient Γ) := fun y ↦ (hlocal y).choose
  let M_of : HyperbolicQuotient Γ → ℝ := fun y ↦ (hlocal y).choose_spec.choose
  have hO_open : ∀ y, IsOpen (O_of y) := fun y ↦ (hlocal y).choose_spec.choose_spec.1
  have hO_mem : ∀ y, y ∈ O_of y := fun y ↦ (hlocal y).choose_spec.choose_spec.2.1
  have hM_ge : ∀ y, T ≤ M_of y := fun y ↦ (hlocal y).choose_spec.choose_spec.2.2.1
  have hO_disj : ∀ y, Disjoint (O_of y)
      (π₀ '' (lorentzToUpperHalfSpaceIsom g⁻¹ '' horoballAtInfinity (M_of y))) :=
    fun y ↦ (hlocal y).choose_spec.choose_spec.2.2.2
  obtain ⟨s, hs_cov⟩ := hC.elim_finite_subcover O_of hO_open fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, hO_mem y⟩
  by_cases hs : s.Nonempty
  · let R : ℝ := s.sup' hs M_of
    obtain ⟨y₀, hy₀⟩ := hs
    refine ⟨R, (hM_ge y₀).trans (Finset.le_sup' M_of hy₀), ?_⟩
    rw [Set.disjoint_left]
    intro y hyC hyH
    rcases Set.mem_iUnion₂.mp (hs_cov hyC) with ⟨y₁, hy₁s, hyO⟩
    have hM_le : M_of y₁ ≤ R := Finset.le_sup' M_of hy₁s
    have hsub : horoballAtInfinity (E := Euc) R ⊆ horoballAtInfinity (M_of y₁) :=
      fun _ hp ↦ lt_of_le_of_lt hM_le hp
    exact Set.disjoint_left.mp (hO_disj y₁) hyO
      (Set.image_mono (Set.image_mono hsub) hyH)
  · have hC_empty : C = ∅ := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hs_cov
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hs_cov
      exact Set.subset_empty_iff.mp hs_cov
    exact ⟨T, le_rfl, hC_empty ▸ Set.empty_disjoint _⟩

/-- **General Cusp-Escape Properness Criterion**: if a continuous map
`Ψ : X × HyperbolicQuotient Γ₁ → HyperbolicQuotient Γ₂` (with `X` compact) lifts to
`Φ : X × UpperHalfSpace Euc → UpperHalfSpace Euc` and sends every cusp horoball of `Γ₁` uniformly
to arbitrary height inside a cusp horoball of `Γ₂`, then `Ψ` is proper. -/
private theorem isProperMap_of_cusp_height_escape
    [MeasurableSpace (UpperHalfSpace Euc)] [BorelSpace (UpperHalfSpace Euc)]
    (hd : 1 ≤ d)
    {Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ (UpperHalfSpace Euc)]
    [DiscreteTopology Γ₂] [IsCancelSMul Γ₂ (UpperHalfSpace Euc)]
    (hΓ₁_tf : IsTorsionFree (subgroupSOToO Γ₁)) (hΓ₂_tf : IsTorsionFree (subgroupSOToO Γ₂))
    (hΓ₁_vol : HasFiniteCovolume (subgroupSOToO Γ₁))
    (hΓ₂_vol : HasFiniteCovolume (subgroupSOToO Γ₂))
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (Φ : X × UpperHalfSpace Euc → UpperHalfSpace Euc)
    (Ψ : X × HyperbolicQuotient Γ₁ → HyperbolicQuotient Γ₂)
    (hΨ_cont : Continuous Ψ)
    (hdesc : ∀ (t : X) (p : UpperHalfSpace Euc),
      Ψ (t, Quotient.mk (MulAction.orbitRel Γ₁ (UpperHalfSpace Euc)) p) =
        Quotient.mk (MulAction.orbitRel Γ₂ (UpperHalfSpace Euc)) (Φ (t, p)))
    (hescape : ∀ (ξ₁ : Sph), IsParabolicFixedPoint (subgroupSOToO Γ₁) ξ₁ →
      ∀ (g₁ : OrthochronousLorentz ModV), g₁ • ξ₁ = sphereInfinity (E := Euc) →
      ∃ (ξ₂ : Sph) (g₂ : OrthochronousLorentz ModV),
        IsParabolicFixedPoint (subgroupSOToO Γ₂) ξ₂ ∧
        g₂ • ξ₂ = sphereInfinity (E := Euc) ∧
        ∀ R : ℝ, 0 < R → ∃ S : ℝ, 0 < S ∧
          ∀ (t : X) (p : UpperHalfSpace Euc), S < UpperHalfSpace.height p →
            R < UpperHalfSpace.height
              (lorentzToUpperHalfSpaceIsom g₂
                (Φ (t, lorentzToUpperHalfSpaceIsom g₁⁻¹ p)))) :
    IsProperMap Ψ := by
  have hdim : 1 ≤ Module.finrank ℝ Euc := by simpa [finrank_euclideanSpace_fin] using hd
  let π₁ : UpperHalfSpace Euc → HyperbolicQuotient Γ₁ :=
    Quotient.mk (MulAction.orbitRel Γ₁ (UpperHalfSpace Euc))
  let π₂ : UpperHalfSpace Euc → HyperbolicQuotient Γ₂ :=
    Quotient.mk (MulAction.orbitRel Γ₂ (UpperHalfSpace Euc))
  have hπ₁_cont : Continuous π₁ :=
    (isLocalDiffeomorph_quotientMk (G := Γ₁) (I := 𝓘(ℝ, ModV)) (n := ∞)).contMDiff.continuous
  let _ : LocallyCompactSpace (HyperbolicQuotient Γ₂) := ChartedSpace.locallyCompactSpace ModV _
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hΨ_cont, fun C hC ↦ ?_⟩
  obtain ⟨c₁, ξ₁, g₁, T₁, K₁, hξ₁_para, hg₁_spec, hT₁_pos, hK₁_comp, _, _, hexh₁, hcol₁⟩ :=
    exists_compact_core_and_horoballs hdim hΓ₁_tf hΓ₁_vol
  obtain ⟨c₂, ξ₂, g₂, T₂, _, hξ₂_para, hg₂_spec, hT₂_pos, _, hξ₂_uniq, hprec₂, _, _⟩ :=
    exists_compact_core_and_horoballs hdim hΓ₂_tf hΓ₂_vol
  have hR₂_ex : ∀ j : Fin c₂, ∃ R : ℝ, T₂ j ≤ R ∧
      Disjoint C (π₂ '' (lorentzToUpperHalfSpaceIsom (g₂ j)⁻¹ '' horoballAtInfinity R)) :=
    fun j ↦ exists_disjoint_horoball_of_isCompact hΓ₂_tf (hξ₂_para j) (hg₂_spec j) (hT₂_pos j)
      (fun γ hγ hne ↦ (hprec₂ j j γ hγ hne).2) hC
  let R₂ : Fin c₂ → ℝ := fun j ↦ (hR₂_ex j).choose
  have hR₂_ge : ∀ j, T₂ j ≤ R₂ j := fun j ↦ (hR₂_ex j).choose_spec.1
  have hR₂_disj : ∀ j,
      Disjoint C (π₂ '' (lorentzToUpperHalfSpaceIsom (g₂ j)⁻¹ '' horoballAtInfinity (R₂ j))) :=
    fun j ↦ (hR₂_ex j).choose_spec.2
  have hS₁_ex : ∀ i : Fin c₁, ∃ (S : ℝ) (K_col : Set (UpperHalfSpace Euc)),
      T₁ i ≤ S ∧ IsCompact K_col ∧
      (∀ (t : X) (p : UpperHalfSpace Euc), S < UpperHalfSpace.height p →
        Ψ (t, π₁ (lorentzToUpperHalfSpaceIsom (g₁ i)⁻¹ p)) ∉ C) ∧
      {p : UpperHalfSpace Euc | T₁ i ≤ UpperHalfSpace.height p ∧ UpperHalfSpace.height p ≤ S} ⊆
        ⋃ p ∈ parabolicSubgroup (conjSubgroup (g₁ i) (subgroupSOToO Γ₁))
            (sphereInfinity (E := Euc)),
          lorentzToUpperHalfSpaceIsom p '' K_col := fun i ↦ by
    obtain ⟨η, h_η, hη_para, hh_η, hesc_i⟩ := hescape (ξ₁ i) (hξ₁_para i) (g₁ i) (hg₁_spec i)
    obtain ⟨j, ⟨γ₀, hγ₀Γ₂, hγ₀_eq⟩, _⟩ := hξ₂_uniq η hη_para
    have hfix_inf : (g₂ j * γ₀⁻¹ * h_η⁻¹) • (sphereInfinity (E := Euc)) =
        sphereInfinity (E := Euc) := by
      conv_lhs => rw [← hh_η]
      rw [mul_smul, mul_smul, inv_smul_smul, ← hγ₀_eq, inv_smul_smul, hg₂_spec j]
    obtain ⟨c_sim, hc_sim, A_sim, b_sim, hsim_eq⟩ :=
      exists_lorentzSimilarity_of_smul_sphereInfinity hfix_inf
    have hR_pos : 0 < R₂ j / c_sim :=
      div_pos (lt_of_lt_of_le (hT₂_pos j) (hR₂_ge j)) hc_sim
    obtain ⟨S₀, hS₀_pos, hS₀_spec⟩ := hesc_i (R₂ j / c_sim) hR_pos
    let S : ℝ := max (T₁ i) S₀
    obtain ⟨K_col, hKcol_comp, hKcol_cov⟩ := hcol₁ i S (le_max_left _ _)
    refine ⟨S, K_col, le_max_left _ _, hKcol_comp, fun t p hpS hmemC ↦ ?_, hKcol_cov⟩
    have hpS₀ : S₀ < UpperHalfSpace.height p := lt_of_le_of_lt (le_max_right _ _) hpS
    have hgt := hS₀_spec t p hpS₀
    let q := Φ (t, lorentzToUpperHalfSpaceIsom (g₁ i)⁻¹ p)
    have hht_j : R₂ j < UpperHalfSpace.height (lorentzToUpperHalfSpaceIsom (g₂ j * γ₀⁻¹) q) := by
      have hmove : lorentzToUpperHalfSpaceIsom (g₂ j * γ₀⁻¹) q =
          UpperHalfSpace.similarity c_sim hc_sim A_sim b_sim
            (lorentzToUpperHalfSpaceIsom h_η q) := by
        apply Function.LeftInverse.injective (hyperboloidToUpperHalfSpace_cayley (E := Euc))
        rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom, cayleyToHyperboloid_similarity,
          cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom, ← hsim_eq]
        simp [mul_smul]
      rw [hmove, ← UpperHalfSpace.snd_coe]
      simp only [UpperHalfSpace.coe_similarity_apply]
      exact (div_lt_iff₀' hc_sim).mp hgt
    have hmem_hor : π₂ q ∈
        π₂ '' (lorentzToUpperHalfSpaceIsom (g₂ j)⁻¹ '' horoballAtInfinity (R₂ j)) := by
      obtain ⟨γ₀', hγ₀'_mem, hγ₀'_val⟩ := hγ₀Γ₂
      have hγ₀'_coe : γ₀'.1 = γ₀ := hγ₀'_val
      let γ₀_sub : Γ₂ := ⟨γ₀', hγ₀'_mem⟩
      refine ⟨lorentzToUpperHalfSpaceIsom (g₂ j)⁻¹ (lorentzToUpperHalfSpaceIsom (g₂ j * γ₀⁻¹) q),
        ⟨_, hht_j, rfl⟩, ?_⟩
      apply Quotient.sound
      refine MulAction.orbitRel_apply.mpr ⟨γ₀_sub⁻¹, ?_⟩
      dsimp only
      rw [subgroupSpecialLorentz_smul_upperHalfSpace]
      have hval : γ₀_sub⁻¹.1.1 = γ₀⁻¹ := by change γ₀'.1⁻¹ = γ₀⁻¹; rw [hγ₀'_coe]
      rw [hval]
      simp [lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace, mul_smul]
    rw [hdesc t (lorentzToUpperHalfSpaceIsom (g₁ i)⁻¹ p)] at hmemC
    exact Set.disjoint_left.mp (hR₂_disj j) hmemC hmem_hor
  let S₁ : Fin c₁ → ℝ := fun i ↦ (hS₁_ex i).choose
  let K_col : Fin c₁ → Set (UpperHalfSpace Euc) := fun i ↦ (hS₁_ex i).choose_spec.choose
  have hS₁_esc : ∀ i t p, S₁ i < UpperHalfSpace.height p →
      Ψ (t, π₁ (lorentzToUpperHalfSpaceIsom (g₁ i)⁻¹ p)) ∉ C :=
    fun i ↦ (hS₁_ex i).choose_spec.choose_spec.2.2.1
  have hKcol_comp : ∀ i, IsCompact (K_col i) :=
    fun i ↦ (hS₁_ex i).choose_spec.choose_spec.2.1
  have hKcol_cov : ∀ i,
      {p : UpperHalfSpace Euc | T₁ i ≤ UpperHalfSpace.height p ∧ UpperHalfSpace.height p ≤ S₁ i} ⊆
        ⋃ p ∈ parabolicSubgroup (conjSubgroup (g₁ i) (subgroupSOToO Γ₁))
            (sphereInfinity (E := Euc)),
          lorentzToUpperHalfSpaceIsom p '' K_col i :=
    fun i ↦ (hS₁_ex i).choose_spec.choose_spec.2.2.2
  let K_tot : Set (UpperHalfSpace Euc) :=
    K₁ ∪ ⋃ i : Fin c₁, lorentzToUpperHalfSpaceIsom (g₁ i)⁻¹ '' K_col i
  have hKtot_comp : IsCompact K_tot :=
    hK₁_comp.union (isCompact_iUnion fun i ↦
      (hKcol_comp i).image (lorentzToUpperHalfSpaceIsom (g₁ i)⁻¹).contMDiff_toFun.continuous)
  have hL_comp : IsCompact ((Set.univ : Set X) ×ˢ (π₁ '' K_tot)) :=
    isCompact_univ.prod (hKtot_comp.image hπ₁_cont)
  refine hL_comp.of_isClosed_subset (hC.isClosed.preimage hΨ_cont) ?_
  rintro ⟨t, y⟩ hy_pre
  refine ⟨Set.mem_univ t, ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  have hx_univ : x ∈ (Set.univ : Set (UpperHalfSpace Euc)) := Set.mem_univ x
  rw [hexh₁] at hx_univ
  rcases hx_univ with hxK | hxH
  · rcases Set.mem_iUnion.mp hxK with ⟨⟨γ, hγ⟩, z, hzK₁, rfl⟩
    obtain ⟨γ', hγ'_mem, hγ'_val⟩ := hγ
    have hγ'_coe : γ'.1 = γ := hγ'_val
    refine ⟨z, Or.inl hzK₁, ?_⟩
    apply Quotient.sound
    refine MulAction.orbitRel_apply.mpr ⟨⟨γ', hγ'_mem⟩⁻¹, ?_⟩
    dsimp only
    rw [subgroupSpecialLorentz_smul_upperHalfSpace]
    have hval : (⟨γ', hγ'_mem⟩⁻¹ : Γ₁).1.1 = γ⁻¹ := by change γ'.1⁻¹ = γ⁻¹; rw [hγ'_coe]
    rw [hval]
    simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]
  · rcases Set.mem_iUnion.mp hxH with ⟨i, hxHi⟩
    rcases Set.mem_iUnion.mp hxHi with ⟨⟨γ, hγ⟩, _, ⟨p, hpT, rfl⟩, rfl⟩
    obtain ⟨γ', hγ'_mem, hγ'_val⟩ := hγ
    have hγ'_coe : γ'.1 = γ := hγ'_val
    have hπ_eq : π₁ (lorentzToUpperHalfSpaceIsom γ (lorentzToUpperHalfSpaceIsom (g₁ i)⁻¹ p)) =
        π₁ (lorentzToUpperHalfSpaceIsom (g₁ i)⁻¹ p) := by
      apply Quotient.sound
      refine MulAction.orbitRel_apply.mpr ⟨⟨γ', hγ'_mem⟩, ?_⟩
      dsimp only
      rw [subgroupSpecialLorentz_smul_upperHalfSpace]
      change lorentzToUpperHalfSpaceIsom γ'.1 _ = _
      rw [hγ'_coe]
    have hp_le : UpperHalfSpace.height p ≤ S₁ i := by
      by_contra hgt; push Not at hgt
      have hmemC : Ψ (t, π₁ (lorentzToUpperHalfSpaceIsom (g₁ i)⁻¹ p)) ∈ C := by
        rw [← hπ_eq]; exact hy_pre
      exact hS₁_esc i t p hgt hmemC
    have hp_col := hKcol_cov i ⟨hpT.le, hp_le⟩
    rcases Set.mem_iUnion₂.mp hp_col with ⟨q, hqP, z, hzKcol, rfl⟩
    have hqΓ₁ : (g₁ i)⁻¹ * q * g₁ i ∈ subgroupSOToO Γ₁ := mem_conjSubgroup_iff.mp hqP.1
    obtain ⟨q', hq'_mem, hq'_val⟩ := hqΓ₁
    have hq'_coe : q'.1 = (g₁ i)⁻¹ * q * g₁ i := hq'_val
    refine ⟨lorentzToUpperHalfSpaceIsom (g₁ i)⁻¹ z,
      Or.inr (Set.mem_iUnion.mpr ⟨i, z, hzKcol, rfl⟩), ?_⟩
    change π₁ _ = π₁ _
    rw [hπ_eq]
    apply Quotient.sound
    refine MulAction.orbitRel_apply.mpr ⟨⟨q', hq'_mem⟩⁻¹, ?_⟩
    dsimp only
    rw [subgroupSpecialLorentz_smul_upperHalfSpace]
    have hval : (⟨q', hq'_mem⟩⁻¹ : Γ₁).1.1 = ((g₁ i)⁻¹ * q * g₁ i)⁻¹ := by
      change q'.1⁻¹ = _; rw [hq'_coe]
    rw [hval]
    simp [lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace, mul_smul]

/-- Conjugated height-escape helper for `bcgMapUpperHalfSpace` between arbitrary corresponding
cusp fixed points `ξ₁, ξ₂` conjugated to `sphereInfinity` by `h₁, h₂`. -/
private theorem bcgMapUpperHalfSpace_height_tendsto_atTop_conj
    [MeasurableSpace (UpperHalfSpace Euc)] [BorelSpace (UpperHalfSpace Euc)]
    (hd : 1 ≤ d)
    {Δ₁ Δ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Δ₁] [DiscreteTopology Δ₂]
    (hΔ₁_tf : IsTorsionFree (subgroupSOToO Δ₁)) (hΔ₂_tf : IsTorsionFree (subgroupSOToO Δ₂))
    (hΔ₁_vol : HasFiniteCovolume (subgroupSOToO Δ₁))
    (hΔ₂_vol : HasFiniteCovolume (subgroupSOToO Δ₂))
    (ψ : Δ₁ ≃* Δ₂) {u : Sph → Sph} (hu : Measurable u)
    (hu_atom : ∀ ξ, (Measure.map u (sphereProbMeasure ModV)) {ξ} = 0)
    (hu_eq : ∀ γ : Δ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), u (γ.1.1 • θ) = (ψ γ).1.1 • u θ)
    {ξ₁ ξ₂ : Sph} (hξ₁ : IsParabolicFixedPoint (subgroupSOToO Δ₁) ξ₁)
    (hξ₂ : IsParabolicFixedPoint (subgroupSOToO Δ₂) ξ₂)
    (hiff : ∀ γ : Δ₁, γ.1.1 • ξ₁ = ξ₁ ↔ (ψ γ).1.1 • ξ₂ = ξ₂)
    {h₁ h₂ : OrthochronousLorentz ModV}
    (hh₁ : h₁ • ξ₁ = sphereInfinity (E := Euc))
    (hh₂ : h₂ • ξ₂ = sphereInfinity (E := Euc))
    {R : ℝ} (hR : 0 < R) :
    ∃ S : ℝ, 0 < S ∧
      ∀ p : UpperHalfSpace Euc, S < UpperHalfSpace.height p →
        R < UpperHalfSpace.height
          (lorentzToUpperHalfSpaceIsom h₂
            (bcgMapUpperHalfSpace u (lorentzToUpperHalfSpaceIsom h₁⁻¹ p))) := by
  have hdim1 : 1 ≤ Module.finrank ℝ Euc := by simpa [finrank_euclideanSpace_fin] using hd
  let _ : Nontrivial ModV :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), by intro h; simpa using congrArg WithLp.ofLp h⟩⟩
  let Γ₁' := conjSubgroup h₁ (subgroupSOToO Δ₁)
  let Γ₂' := conjSubgroup h₂ (subgroupSOToO Δ₂)
  let _ : DiscreteTopology Γ₁' := discreteTopology_conj h₁ (subgroupSOToO Δ₁)
  let _ : DiscreteTopology Γ₂' := discreteTopology_conj h₂ (subgroupSOToO Δ₂)
  have hΓ₁'_tf : IsTorsionFree Γ₁' := isTorsionFree_conj h₁ hΔ₁_tf
  have hΓ₂'_tf : IsTorsionFree Γ₂' := isTorsionFree_conj h₂ hΔ₂_tf
  have hΓ₁'_vol : HasFiniteCovolume Γ₁' := hasFiniteCovolume_conj h₁ hΔ₁_vol
  have hΓ₂'_vol : HasFiniteCovolume Γ₂' := hasFiniteCovolume_conj h₂ hΔ₂_vol
  have hξ₁' : IsParabolicFixedPoint Γ₁' (sphereInfinity (E := Euc)) := by
    obtain ⟨p, hpΓ, hp_para, hp_fix⟩ := hξ₁
    refine ⟨h₁ * p * h₁⁻¹, mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hpΓ),
      (isParabolic_conj h₁ p).mpr hp_para, ?_⟩
    rw [← hh₁, mul_smul, mul_smul, inv_smul_smul, hp_fix]
  have hξ₂' : IsParabolicFixedPoint Γ₂' (sphereInfinity (E := Euc)) := by
    obtain ⟨p, hpΓ, hp_para, hp_fix⟩ := hξ₂
    refine ⟨h₂ * p * h₂⁻¹, mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using hpΓ),
      (isParabolic_conj h₂ p).mpr hp_para, ?_⟩
    rw [← hh₂, mul_smul, mul_smul, inv_smul_smul, hp_fix]
  let e₁ : Δ₁ ≃* Γ₁' :=
    { toFun := fun γ ↦ ⟨h₁ * γ.1.1 * h₁⁻¹, mem_conjSubgroup_iff.mpr
        (by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_assoc, inv_mul_cancel,
          mul_one]; exact ⟨γ.1, γ.2, rfl⟩)⟩
      invFun := fun δ ↦ (mulEquivSubgroupSOToO Δ₁).symm
        ⟨h₁⁻¹ * δ.1 * h₁, mem_conjSubgroup_iff.mp δ.2⟩
      left_inv := fun γ ↦ (mulEquivSubgroupSOToO Δ₁).injective (by
        rw [(mulEquivSubgroupSOToO Δ₁).apply_symm_apply]; exact Subtype.ext (by simp [mul_assoc]))
      right_inv := fun δ ↦ Subtype.ext (by
        change h₁ * ((mulEquivSubgroupSOToO Δ₁)
          ((mulEquivSubgroupSOToO Δ₁).symm ⟨h₁⁻¹ * δ.1 * h₁, _⟩)).1 * h₁⁻¹ = δ.1
        rw [(mulEquivSubgroupSOToO Δ₁).apply_symm_apply]; simp [mul_assoc])
      map_mul' := fun a b ↦ Subtype.ext (by simp [Subgroup.coe_mul, mul_assoc]) }
  let e₂ : Δ₂ ≃* Γ₂' :=
    { toFun := fun γ ↦ ⟨h₂ * γ.1.1 * h₂⁻¹, mem_conjSubgroup_iff.mpr
        (by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_assoc, inv_mul_cancel,
          mul_one]; exact ⟨γ.1, γ.2, rfl⟩)⟩
      invFun := fun δ ↦ (mulEquivSubgroupSOToO Δ₂).symm
        ⟨h₂⁻¹ * δ.1 * h₂, mem_conjSubgroup_iff.mp δ.2⟩
      left_inv := fun γ ↦ (mulEquivSubgroupSOToO Δ₂).injective (by
        rw [(mulEquivSubgroupSOToO Δ₂).apply_symm_apply]; exact Subtype.ext (by simp [mul_assoc]))
      right_inv := fun δ ↦ Subtype.ext (by
        change h₂ * ((mulEquivSubgroupSOToO Δ₂)
          ((mulEquivSubgroupSOToO Δ₂).symm ⟨h₂⁻¹ * δ.1 * h₂, _⟩)).1 * h₂⁻¹ = δ.1
        rw [(mulEquivSubgroupSOToO Δ₂).apply_symm_apply]; simp [mul_assoc])
      map_mul' := fun a b ↦ Subtype.ext (by simp [Subgroup.coe_mul, mul_assoc]) }
  let ψ' : Γ₁' ≃* Γ₂' := (e₁.symm.trans ψ).trans e₂
  have hψ'_fix : ∀ δ : Γ₁', δ.1 • (sphereInfinity (E := Euc)) = sphereInfinity (E := Euc) ↔
      (ψ' δ).1 • (sphereInfinity (E := Euc)) = sphereInfinity (E := Euc) := fun δ ↦ by
    let γ := e₁.symm δ
    have hδeq : δ.1 = h₁ * γ.1.1 * h₁⁻¹ := (congrArg Subtype.val (e₁.apply_symm_apply δ)).symm
    have hψeq : (ψ' δ).1 = h₂ * (ψ γ).1.1 * h₂⁻¹ := rfl
    have h1 : δ.1 • sphereInfinity (E := Euc) = sphereInfinity (E := Euc) ↔ γ.1.1 • ξ₁ = ξ₁ := by
      rw [hδeq, ← hh₁, mul_smul, mul_smul, inv_smul_smul]
      exact ⟨fun h ↦ MulAction.injective h₁ h, fun h ↦ congrArg (h₁ • ·) h⟩
    have h2 : (ψ' δ).1 • sphereInfinity (E := Euc) = sphereInfinity (E := Euc) ↔
        (ψ γ).1.1 • ξ₂ = ξ₂ := by
      rw [hψeq, ← hh₂, mul_smul, mul_smul, inv_smul_smul]
      exact ⟨fun h ↦ MulAction.injective h₂ h, fun h ↦ congrArg (h₂ • ·) h⟩
    rw [h1, h2]; exact hiff γ
  let u' : Sph → Sph := fun θ ↦ h₂ • u (h₁⁻¹ • θ)
  have hu' : Measurable u' :=
    (continuous_smul_sphere_const h₂).measurable.comp
      (hu.comp (continuous_smul_sphere_const h₁⁻¹).measurable)
  have hu'_atom : ∀ ζ : Sph, (Measure.map u' (sphereProbMeasure ModV)) {ζ} = 0 := fun ζ ↦ by
    rw [Measure.map_apply hu' (measurableSet_singleton ζ)]
    have hpre : u' ⁻¹' {ζ} = (fun θ : Sph ↦ h₁⁻¹ • θ) ⁻¹' (u ⁻¹' {h₂⁻¹ • ζ}) := by
      ext θ; simp only [u', Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h, inv_smul_smul], fun h ↦ by rw [h, smul_inv_smul]⟩
    rw [hpre, ← Measure.map_apply (continuous_smul_sphere_const h₁⁻¹).measurable
      ((measurableSet_singleton _).preimage hu), map_sphereProbMeasure_smul,
      withDensity_apply _ ((measurableSet_singleton _).preimage hu)]
    have h0 : sphereProbMeasure ModV (u ⁻¹' {h₂⁻¹ • ζ}) = 0 := by
      have h1 := hu_atom (h₂⁻¹ • ζ)
      rwa [Measure.map_apply hu (measurableSet_singleton _)] at h1
    exact setLIntegral_measure_zero (u ⁻¹' {h₂⁻¹ • ζ}) _ h0
  have hu'_eq : ∀ δ : Γ₁', ∀ᵐ θ ∂(sphereProbMeasure ModV),
      u' (δ.1 • θ) = (ψ' δ).1 • u' θ := fun δ ↦ by
    let γ := e₁.symm δ
    have hδeq : δ.1 = h₁ * γ.1.1 * h₁⁻¹ := (congrArg Subtype.val (e₁.apply_symm_apply δ)).symm
    have hψeq : (ψ' δ).1 = h₂ * (ψ γ).1.1 * h₂⁻¹ := rfl
    have hN : sphereProbMeasure ModV {θ : Sph | u (γ.1.1 • θ) ≠ (ψ γ).1.1 • u θ} = 0 :=
      ae_iff.mp (hu_eq γ)
    have hN_meas : MeasurableSet {θ : Sph | u (γ.1.1 • θ) ≠ (ψ γ).1.1 • u θ} :=
      (measurableSet_eq_fun (hu.comp (continuous_smul_sphere_const _).measurable)
        ((continuous_smul_sphere_const _).measurable.comp hu)).compl
    have hpre0 : sphereProbMeasure ModV
        ((fun θ : Sph ↦ h₁⁻¹ • θ) ⁻¹' {θ : Sph | u (γ.1.1 • θ) ≠ (ψ γ).1.1 • u θ}) = 0 := by
      rw [← Measure.map_apply (continuous_smul_sphere_const h₁⁻¹).measurable hN_meas,
        map_sphereProbMeasure_smul, withDensity_apply _ hN_meas]
      exact setLIntegral_measure_zero _ _ hN
    filter_upwards [ae_iff.mpr hpre0] with θ hθ
    have hθ' : u (γ.1.1 • (h₁⁻¹ • θ)) = (ψ γ).1.1 • u (h₁⁻¹ • θ) := hθ
    dsimp only [u']
    have hL : h₁⁻¹ • (δ.1 • θ) = γ.1.1 • (h₁⁻¹ • θ) := by rw [hδeq]; simp [mul_smul]
    have hR : (ψ' δ).1 • (h₂ • u (h₁⁻¹ • θ)) = h₂ • ((ψ γ).1.1 • u (h₁⁻¹ • θ)) := by
      rw [hψeq]; simp [mul_smul]
    rw [hL, hθ', hR]
  obtain ⟨S, hS_pos, hS_spec⟩ :=
    bcgMapUpperHalfSpace_height_tendsto_atTop hdim1 hΓ₁'_tf hΓ₂'_tf hΓ₁'_vol hΓ₂'_vol
      hξ₁' hξ₂' ψ' hψ'_fix hu' hu'_atom hu'_eq R hR
  refine ⟨S, hS_pos, fun p hpS ↦ ?_⟩
  have hbcg_eq : bcgMapUpperHalfSpace u' p =
      lorentzToUpperHalfSpaceIsom h₂
        (bcgMapUpperHalfSpace u (lorentzToUpperHalfSpaceIsom h₁⁻¹ p)) := by
    have hnoatom : ∀ x : hyperboloid ModV, HasNoHeavyAtom ((visualMeasure x).map u) :=
      hasNoHeavyAtom_map_visualMeasure_of_noAtoms hu hu_atom
    have hcomp : ((visualMeasure (cayleyToHyperboloid p)).map u') =
        (((visualMeasure (cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom h₁⁻¹ p))).map u).map
          (h₂ • ·)) := by
      rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom, ← map_visualMeasure_smul,
        Measure.map_map hu (continuous_smul_sphere_const h₁⁻¹).measurable,
        Measure.map_map (continuous_smul_sphere_const h₂).measurable
          (hu.comp (continuous_smul_sphere_const h₁⁻¹).measurable)]
      rfl
    apply Function.LeftInverse.injective (hyperboloidToUpperHalfSpace_cayley (E := Euc))
    rw [cayleyToHyperboloid_bcgMapUpperHalfSpace, cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
      cayleyToHyperboloid_bcgMapUpperHalfSpace, bcgMap_def, bcgMap_def, hcomp]
    let _ : IsProbabilityMeasure
        ((visualMeasure (cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom h₁⁻¹ p))).map u) :=
      (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
    exact barycenter_map_smul (hnoatom _) h₂
  rw [← hbcg_eq]
  exact hS_spec p hpS

/-- **Properness of the Descended BCG Natural Map**: in dimension `d ≥ 2`, the descended BCG
natural map `bcgQuotientMap φ hf hatomless hequiv : HyperbolicQuotient Γ₁ → HyperbolicQuotient Γ₂`
is a proper map (`IsProperMap`). -/
theorem isProperMap_descend_bcgMap
    [MeasurableSpace (UpperHalfSpace Euc)] [BorelSpace (UpperHalfSpace Euc)]
    (hd : 2 ≤ d)
    {Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ (UpperHalfSpace Euc)]
    [DiscreteTopology Γ₂] [IsCancelSMul Γ₂ (UpperHalfSpace Euc)]
    (hΓ₁_tf : IsTorsionFree (subgroupSOToO Γ₁)) (hΓ₂_tf : IsTorsionFree (subgroupSOToO Γ₂))
    (hΓ₁_vol : HasFiniteCovolume (subgroupSOToO Γ₁))
    (hΓ₂_vol : HasFiniteCovolume (subgroupSOToO Γ₂))
    (φ : Γ₁ ≃* Γ₂)
    {f : Sph → Sph} (hf : Measurable f)
    (hatomless : ∀ ξ, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (hequiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), f (γ.1.1 • θ) = (φ γ).1.1 • f θ) :
    IsProperMap (bcgQuotientMap φ hf hatomless hequiv) := by
  have hdim2 : 2 ≤ Module.finrank ℝ Euc := by simpa [finrank_euclideanSpace_fin] using hd
  let φO : subgroupSOToO Γ₁ ≃* subgroupSOToO Γ₂ :=
    ((mulEquivSubgroupSOToO Γ₁).symm.trans φ).trans (mulEquivSubgroupSOToO Γ₂)
  let Fbar := bcgQuotientMap φ hf hatomless hequiv
  have hFbar_cont : Continuous Fbar :=
    (contMDiff_bcgQuotientMap φ hf hatomless hequiv).continuous
  let Ψ : Unit × HyperbolicQuotient Γ₁ → HyperbolicQuotient Γ₂ := fun p ↦ Fbar p.2
  have hΨ_prop : IsProperMap Ψ := by
    refine isProperMap_of_cusp_height_escape (by omega) hΓ₁_tf hΓ₂_tf hΓ₁_vol hΓ₂_vol
      (fun p ↦ bcgMapUpperHalfSpace f p.2) Ψ (hFbar_cont.comp continuous_snd)
      (fun _ p ↦ bcgQuotientMap_mk φ hf hatomless hequiv p) fun ξ₁ hξ₁ g₁ hg₁ ↦ ?_
    obtain ⟨ξ₂, ⟨hξ₂, hξ₂_iff⟩, _⟩ :=
      existsUnique_parabolicFixedPoint_of_iso hdim2 hΓ₁_tf hΓ₂_tf hΓ₁_vol hΓ₂_vol φO hξ₁
    obtain ⟨g₂, hg₂⟩ := OrthochronousLorentz.exists_smul_sphere_eq ξ₂ (sphereInfinity (E := Euc))
    have hiff : ∀ γ : Γ₁, γ.1.1 • ξ₁ = ξ₁ ↔ (φ γ).1.1 • ξ₂ = ξ₂ := fun γ ↦ by
      simpa [φO] using hξ₂_iff (mulEquivSubgroupSOToO Γ₁ γ)
    refine ⟨ξ₂, g₂, hξ₂, hg₂, fun R hR ↦ ?_⟩
    obtain ⟨S, hS_pos, hS_spec⟩ := bcgMapUpperHalfSpace_height_tendsto_atTop_conj (by omega)
      hΓ₁_tf hΓ₂_tf hΓ₁_vol hΓ₂_vol φ hf hatomless hequiv hξ₁ hξ₂ hiff hg₁ hg₂ hR
    exact ⟨S, hS_pos, fun _ p hpS ↦ hS_spec p hpS⟩
  exact hΨ_prop.comp (Homeomorph.uniqueProd Unit (HyperbolicQuotient Γ₁)).symm.isProperMap

/-- The descended geodesic straight-line homotopy between `id` and `Fbar ∘ Gbar` on
`HyperbolicQuotient Γ₂`. -/
def bcgGeodesicHomotopy
    {Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ (UpperHalfSpace Euc)]
    [DiscreteTopology Γ₂] [IsCancelSMul Γ₂ (UpperHalfSpace Euc)]
    (φ : Γ₁ ≃* Γ₂)
    {f g : Sph → Sph} (hf : Measurable f)
    (hf_atomless : ∀ ξ, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (hf_equiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), f (γ.1.1 • θ) = (φ γ).1.1 • f θ)
    (hg : Measurable g)
    (hg_atomless : ∀ ξ, (Measure.map g (sphereProbMeasure ModV)) {ξ} = 0)
    (hg_equiv : ∀ γ : Γ₂, ∀ᵐ θ ∂(sphereProbMeasure ModV),
      g (γ.1.1 • θ) = (φ.symm γ).1.1 • g θ) :
    (ContinuousMap.id (HyperbolicQuotient Γ₂)).Homotopy
      ((⟨bcgQuotientMap φ hf hf_atomless hf_equiv,
          (contMDiff_bcgQuotientMap φ hf hf_atomless hf_equiv).continuous⟩ :
          C(HyperbolicQuotient Γ₁, HyperbolicQuotient Γ₂)).comp
        ⟨bcgQuotientMap φ.symm hg hg_atomless hg_equiv,
          (contMDiff_bcgQuotientMap φ.symm hg hg_atomless hg_equiv).continuous⟩) := by
  let π₂ : UpperHalfSpace Euc → HyperbolicQuotient Γ₂ :=
    Quotient.mk (MulAction.orbitRel Γ₂ (UpperHalfSpace Euc))
  let _ : Nontrivial ModV :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), by intro h; simpa using congrArg WithLp.ofLp h⟩⟩
  have hf_noatom : ∀ x : hyperboloid ModV, HasNoHeavyAtom ((visualMeasure x).map f) :=
    hasNoHeavyAtom_map_visualMeasure_of_noAtoms hf hf_atomless
  have hg_noatom : ∀ x : hyperboloid ModV, HasNoHeavyAtom ((visualMeasure x).map g) :=
    hasNoHeavyAtom_map_visualMeasure_of_noAtoms hg hg_atomless
  have hcomp_eq : ∀ (γ : Γ₂) (p : UpperHalfSpace Euc),
      bcgMapUpperHalfSpace f (bcgMapUpperHalfSpace g (γ • p)) =
        γ • bcgMapUpperHalfSpace f (bcgMapUpperHalfSpace g p) := fun γ p ↦ by
    rw [subgroupSpecialLorentz_smul_upperHalfSpace,
      bcgMapUpperHalfSpace_lorentz hg hg_noatom (hg_equiv γ),
      bcgMapUpperHalfSpace_lorentz hf hf_noatom (hf_equiv (φ.symm γ)),
      φ.apply_symm_apply γ, subgroupSpecialLorentz_smul_upperHalfSpace]
  let rawH : unitInterval → UpperHalfSpace Euc → HyperbolicQuotient Γ₂ := fun t p ↦
    π₂ (hypGeodesicInterp p (bcgMapUpperHalfSpace f (bcgMapUpperHalfSpace g p)) t)
  have hrawH_inv : ∀ (t : unitInterval) (p₁ p₂ : UpperHalfSpace Euc),
      MulAction.orbitRel Γ₂ (UpperHalfSpace Euc) p₁ p₂ → rawH t p₁ = rawH t p₂ := fun t _ p₂ hr ↦ by
    obtain ⟨γ, rfl⟩ := MulAction.orbitRel_apply.mp hr
    dsimp only [rawH]
    rw [hcomp_eq γ p₂, subgroupSpecialLorentz_smul_upperHalfSpace,
      subgroupSpecialLorentz_smul_upperHalfSpace, hypGeodesicInterp_lorentz]
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ, rfl⟩)
  let funH : unitInterval × HyperbolicQuotient Γ₂ → HyperbolicQuotient Γ₂ :=
    fun x ↦ Quotient.lift (rawH x.1) (hrawH_inv x.1) x.2
  have hcontH : Continuous funH := by
    have hπ₂_open : IsOpenQuotientMap π₂ :=
      { surjective := Quotient.mk_surjective
        continuous :=
          (isLocalDiffeomorph_quotientMk (G := Γ₂) (I := 𝓘(ℝ, ModV)) (n := ∞)).contMDiff.continuous
        isOpenMap :=
          (isLocalDiffeomorph_quotientMk (G := Γ₂) (I := 𝓘(ℝ, ModV)) (n := ∞)).isOpenMap }
    rw [← (IsOpenQuotientMap.id.prodMap hπ₂_open).continuous_comp_iff]
    let fg : UpperHalfSpace Euc → UpperHalfSpace Euc :=
      fun p ↦ bcgMapUpperHalfSpace f (bcgMapUpperHalfSpace g p)
    have hfg_cont : Continuous fg :=
      (contMDiff_bcgMapUpperHalfSpace hf hf_noatom).continuous.comp
        (contMDiff_bcgMapUpperHalfSpace hg hg_noatom).continuous
    have hcomp_fun : funH ∘ Prod.map id π₂ =
        π₂ ∘ (fun y : unitInterval × UpperHalfSpace Euc × UpperHalfSpace Euc ↦
          hypGeodesicInterp y.2.1 y.2.2 y.1) ∘
        (fun x : unitInterval × UpperHalfSpace Euc ↦ (x.1, (x.2, fg x.2))) := rfl
    rw [hcomp_fun]
    exact hπ₂_open.continuous.comp
      (continuous_hypGeodesicInterp.comp
        (continuous_fst.prodMk (continuous_snd.prodMk (hfg_cont.comp continuous_snd))))
  exact
    { toFun := funH, continuous_toFun := hcontH
      map_zero_left := fun y ↦ by
        obtain ⟨p, rfl⟩ := Quotient.mk_surjective y
        change π₂ (hypGeodesicInterp p _ 0) = π₂ p; rw [hypGeodesicInterp_zero]
      map_one_left := fun y ↦ by
        obtain ⟨p, rfl⟩ := Quotient.mk_surjective y
        change π₂ (hypGeodesicInterp p _ 1) =
          bcgQuotientMap φ hf hf_atomless hf_equiv
            (bcgQuotientMap φ.symm hg hg_atomless hg_equiv (π₂ p))
        rw [hypGeodesicInterp_one, bcgQuotientMap_mk, bcgQuotientMap_mk] }

@[simp] theorem bcgGeodesicHomotopy_apply_mk
    {Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ (UpperHalfSpace Euc)]
    [DiscreteTopology Γ₂] [IsCancelSMul Γ₂ (UpperHalfSpace Euc)]
    (φ : Γ₁ ≃* Γ₂)
    {f g : Sph → Sph} (hf : Measurable f)
    (hf_atomless : ∀ ξ, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (hf_equiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), f (γ.1.1 • θ) = (φ γ).1.1 • f θ)
    (hg : Measurable g)
    (hg_atomless : ∀ ξ, (Measure.map g (sphereProbMeasure ModV)) {ξ} = 0)
    (hg_equiv : ∀ γ : Γ₂, ∀ᵐ θ ∂(sphereProbMeasure ModV),
      g (γ.1.1 • θ) = (φ.symm γ).1.1 • g θ)
    (t : unitInterval) (p : UpperHalfSpace Euc) :
    bcgGeodesicHomotopy φ hf hf_atomless hf_equiv hg hg_atomless hg_equiv
        (t, Quotient.mk (MulAction.orbitRel Γ₂ (UpperHalfSpace Euc)) p) =
      Quotient.mk (MulAction.orbitRel Γ₂ (UpperHalfSpace Euc))
        (hypGeodesicInterp p (bcgMapUpperHalfSpace f (bcgMapUpperHalfSpace g p)) t) := rfl

/-- **Properness of the Descended Geodesic Homotopy**: in dimension `d ≥ 2`, the geodesic
straight-line homotopy `bcgGeodesicHomotopy` from `id` to `Fbar ∘ Gbar` on `HyperbolicQuotient Γ₂`
is a proper map (`IsProperMap`). -/
theorem isProperMap_descend_geodesicHomotopy
    [MeasurableSpace (UpperHalfSpace Euc)] [BorelSpace (UpperHalfSpace Euc)]
    (hd : 2 ≤ d)
    {Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ (UpperHalfSpace Euc)]
    [DiscreteTopology Γ₂] [IsCancelSMul Γ₂ (UpperHalfSpace Euc)]
    (hΓ₁_tf : IsTorsionFree (subgroupSOToO Γ₁)) (hΓ₂_tf : IsTorsionFree (subgroupSOToO Γ₂))
    (hΓ₁_vol : HasFiniteCovolume (subgroupSOToO Γ₁))
    (hΓ₂_vol : HasFiniteCovolume (subgroupSOToO Γ₂))
    (φ : Γ₁ ≃* Γ₂)
    {f g : Sph → Sph} (hf : Measurable f)
    (hf_atomless : ∀ ξ, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (hf_equiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), f (γ.1.1 • θ) = (φ γ).1.1 • f θ)
    (hg : Measurable g)
    (hg_atomless : ∀ ξ, (Measure.map g (sphereProbMeasure ModV)) {ξ} = 0)
    (hg_equiv : ∀ γ : Γ₂, ∀ᵐ θ ∂(sphereProbMeasure ModV),
      g (γ.1.1 • θ) = (φ.symm γ).1.1 • g θ) :
    IsProperMap (bcgGeodesicHomotopy φ hf hf_atomless hf_equiv hg hg_atomless hg_equiv) := by
  have hdim2 : 2 ≤ Module.finrank ℝ Euc := by simpa [finrank_euclideanSpace_fin] using hd
  let φO : subgroupSOToO Γ₁ ≃* subgroupSOToO Γ₂ :=
    ((mulEquivSubgroupSOToO Γ₁).symm.trans φ).trans (mulEquivSubgroupSOToO Γ₂)
  refine isProperMap_of_cusp_height_escape (by omega) hΓ₂_tf hΓ₂_tf hΓ₂_vol hΓ₂_vol
    (fun x : unitInterval × UpperHalfSpace Euc ↦
      hypGeodesicInterp x.2 (bcgMapUpperHalfSpace f (bcgMapUpperHalfSpace g x.2)) x.1)
    (bcgGeodesicHomotopy φ hf hf_atomless hf_equiv hg hg_atomless hg_equiv)
    (bcgGeodesicHomotopy φ hf hf_atomless hf_equiv hg hg_atomless hg_equiv).continuous
    (fun t p ↦ bcgGeodesicHomotopy_apply_mk φ hf hf_atomless hf_equiv hg hg_atomless hg_equiv t p)
    fun ξ₂ hξ₂ g₂ hg₂ ↦ ?_
  obtain ⟨ξ₁, ⟨hξ₁, hξ₁_iff⟩, _⟩ :=
    existsUnique_parabolicFixedPoint_of_iso hdim2 hΓ₂_tf hΓ₁_tf hΓ₂_vol hΓ₁_vol φO.symm hξ₂
  obtain ⟨g₁, hg₁⟩ := OrthochronousLorentz.exists_smul_sphere_eq ξ₁ (sphereInfinity (E := Euc))
  have hiff_g : ∀ γ : Γ₂, γ.1.1 • ξ₂ = ξ₂ ↔ (φ.symm γ).1.1 • ξ₁ = ξ₁ := fun γ ↦ by
    simpa [φO] using hξ₁_iff (mulEquivSubgroupSOToO Γ₂ γ)
  have hiff_f : ∀ γ : Γ₁, γ.1.1 • ξ₁ = ξ₁ ↔ (φ γ).1.1 • ξ₂ = ξ₂ := fun γ ↦ by
    have h := hiff_g (φ γ); rw [φ.symm_apply_apply] at h; exact h.symm
  refine ⟨ξ₂, g₂, hξ₂, hg₂, fun R hR ↦ ?_⟩
  obtain ⟨R', hR'_pos, hR'_spec⟩ := bcgMapUpperHalfSpace_height_tendsto_atTop_conj (by omega)
    hΓ₁_tf hΓ₂_tf hΓ₁_vol hΓ₂_vol φ hf hf_atomless hf_equiv hξ₁ hξ₂ hiff_f hg₁ hg₂ hR
  obtain ⟨S₀, hS₀_pos, hS₀_spec⟩ := bcgMapUpperHalfSpace_height_tendsto_atTop_conj (by omega)
    hΓ₂_tf hΓ₁_tf hΓ₂_vol hΓ₁_vol φ.symm hg hg_atomless hg_equiv hξ₂ hξ₁ hiff_g hg₂ hg₁ hR'_pos
  refine ⟨max S₀ R, lt_of_lt_of_le hS₀_pos (le_max_left _ _), fun t p hpS ↦ ?_⟩
  have hq₁ := hS₀_spec p (lt_of_le_of_lt (le_max_left _ _) hpS)
  have hq₂ : R < UpperHalfSpace.height (lorentzToUpperHalfSpaceIsom g₂ (bcgMapUpperHalfSpace f
      (bcgMapUpperHalfSpace g (lorentzToUpperHalfSpaceIsom g₂⁻¹ p)))) := by
    have h1 := hR'_spec (lorentzToUpperHalfSpaceIsom g₁
      (bcgMapUpperHalfSpace g (lorentzToUpperHalfSpaceIsom g₂⁻¹ p))) hq₁
    simpa only [lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace,
      ← mul_smul, inv_mul_cancel, one_smul, hyperboloidToUpperHalfSpace_cayley] using h1
  rw [← hypGeodesicInterp_lorentz,
    show lorentzToUpperHalfSpaceIsom g₂ (lorentzToUpperHalfSpaceIsom g₂⁻¹ p) = p by
      simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]]
  exact horoball_geodesically_convex hR (lt_of_le_of_lt (le_max_right _ _) hpS) hq₂ t

end QuotientProperness

end TauCeti
end
