module

public import PaperLib.Probability.Distributions.Elliptical
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Polar Factorization and Coordinate Projections of Spherically Symmetric Laws

Classical structural theory for spherically symmetric probability and finite Borel measures on
finite-dimensional real inner product spaces (Fang, Kotz, and Ng 1990, Sections 1.5 and 2.2):

1. **Right invariance and Haar orbit transitivity on `O(n)`**: `TauCeti.orthogonalGroupMeasure` is
   right-invariant on the compact orthogonal group, so the normalized Haar measure pushes every
   unit-sphere orbit `g ↦ g • u` forward to `TauCeti.Probability.uniformSphereMeasure`.
2. **Polar factorization**: every finite spherically symmetric measure `μ` on a positive-dimensional
   real inner product space `E` satisfies `μ = ((μ.map (‖·‖)).prod (uniformSphereMeasure E)).map
   (fun p ↦ p.1 • (p.2 : E))`, and conversely every radial-sphere product pushforward is
   spherically symmetric; in particular, finite spherically symmetric measures are uniquely
   determined by their radial norm distributions, and when `μ {0} = 0` the norm and unit
   direction `TauCeti.sphereDirection e` are independent with direction law
   `uniformSphereMeasure E`.
3. **Block projections and ball-beta densities**: projecting a spherically symmetric law in `ℝ^d`
   onto the first `m` coordinates (`1 ≤ m < d`) via `EuclideanSpace.take` factors into the
   product of the radius law, a `Beta(m / 2, (d - m) / 2)` scaling factor, and the uniform law
   on `S^{m-1}`; moreover, the `m`-dimensional projection of `uniformSphereMeasure` has Lebesgue
   density `ProbabilityTheory.ballBetaPDFReal d v =
   Γ(d/2) / (π^{m/2} Γ((d-m)/2)) (1 - ‖v‖^2)^{(d-m)/2 - 1}` on `‖v‖ < 1`.

## Main declarations

- `ProbabilityTheory.isMulRightInvariant_orthogonalGroupMeasure`,
  `ProbabilityTheory.map_toLinearIsometryEquiv_orthogonalGroupMeasure`: right Haar invariance and
  uniform-sphere orbit law for `TauCeti.orthogonalGroupMeasure`.
- `ProbabilityTheory.IsSphericallySymmetric.eq_map_prod_norm_uniformSphereMeasure`,
  `ProbabilityTheory.isSphericallySymmetric_map_prod_uniformSphereMeasure`,
  `ProbabilityTheory.IsSphericallySymmetric.eq_of_map_norm_eq`,
  `ProbabilityTheory.IsSphericallySymmetric.map_norm_prod_sphereDirection`,
  `ProbabilityTheory.IsSphericallySymmetric.map_sphereDirection`,
  `ProbabilityTheory.IsSphericallySymmetric.lintegral_eq_lintegral_prod_norm_uniformSphereMeasure`,
  `ProbabilityTheory.IsSphericallySymmetric.integral_eq_integral_prod_norm_uniformSphereMeasure`,
  `ProbabilityTheory.IsSphericallySymmetric.map_norm_sub_eq_of_norm_eq`,
  `ProbabilityTheory.IsSphericallySymmetric.map_sq_norm_sub_eq_of_norm_eq`: polar factorization,
  uniqueness from radial norm laws, radial-direction independence away from `0`, and distance-law
  invariance under equal-norm shifts.
- `ProbabilityTheory.ballBetaPDFReal`, `ProbabilityTheory.ballBetaPDF`,
  `ProbabilityTheory.isSphericallySymmetric_map_take_uniformSphereMeasure`,
  `ProbabilityTheory.map_take_uniformSphereMeasure_eq_prod`,
  `ProbabilityTheory.map_take_uniformSphereMeasure_eq_withDensity`,
  `ProbabilityTheory.IsSphericallySymmetric.map_take`,
  `ProbabilityTheory.IsSphericallySymmetric.map_inv_norm_smul_take`: block-projection
  factorization and exact Beta-type ball density.
- `ProbabilityTheory.eq_map_prod_norm_uniformSphereMeasure_uniformBall`,
  `ProbabilityTheory.ballBetaPDFReal_fin_three_fin_two`,
  `ProbabilityTheory.not_eq_map_prod_norm_uniformSphereMeasure_dirac`: non-degenerate ball witness,
  3D-to-2D hemisphere Jacobian witness, and non-symmetric Dirac negative witness.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Right Haar Invariance and Uniform-Sphere Orbits on `O(n)` -/

section OrthogonalHaar

/-- `TauCeti.orthogonalGroupMeasure n` is right-invariant on the compact orthogonal group
`Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem isMulRightInvariant_orthogonalGroupMeasure (n : ℕ) :
    (TauCeti.orthogonalGroupMeasure n).IsMulRightInvariant := by
  refine ⟨fun h ↦ ?_⟩
  let μ := TauCeti.orthogonalGroupMeasure n
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
    let _ : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
    TopologicalSpace.secondCountableTopology_induced _ _ Subtype.val
  have hfinite : IsFiniteMeasure (μ.map (· * h)) :=
    Measure.isFiniteMeasure_map μ (· * h)
  have hscalar : μ.map (· * h) = Measure.haarScalarFactor (μ.map (· * h)) μ • μ :=
    Measure.isMulLeftInvariant_eq_smul (μ.map (· * h)) μ
  have huniv : (μ.map (· * h)) Set.univ = μ Set.univ := by
    rw [Measure.map_apply (continuous_mul_const h).measurable MeasurableSet.univ, preimage_univ]
  have hmul :
      (Measure.haarScalarFactor (μ.map (· * h)) μ : ℝ≥0∞) * μ Set.univ = 1 * μ Set.univ := by
    have h' := congrArg (fun ν : Measure (Matrix.orthogonalGroup (Fin n) ℝ) ↦ ν Set.univ) hscalar
    simpa [huniv, smul_eq_mul] using h'.symm
  have hne0 : μ Set.univ ≠ 0 := by
    have hpos : 0 < TauCeti.orthogonalGroupVolume n := TauCeti.orthogonalGroupVolume_pos n
    rw [TauCeti.orthogonalGroupVolume_def, measureReal_def] at hpos
    intro h0
    rw [h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hc : (Measure.haarScalarFactor (μ.map (· * h)) μ : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj hne0 (measure_ne_top μ Set.univ)).1 hmul
  rw [hscalar, ENNReal.coe_eq_one.1 hc, one_smul]

/-- For every unit vector `u` in `EuclideanSpace ℝ (Fin (n + 1))`, the normalized Haar measure on
`O(n + 1)` pushes `g ↦ g • u` forward to `TauCeti.Probability.uniformSphereMeasure`. -/
theorem map_toLinearIsometryEquiv_orthogonalGroupMeasure (n : ℕ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ((TauCeti.orthogonalGroupMeasure (n + 1) Set.univ)⁻¹ •
        TauCeti.orthogonalGroupMeasure (n + 1)).map
      (fun g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↦
        (⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g (u : EuclideanSpace ℝ (Fin (n + 1))), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1))) := by
  have : (TauCeti.orthogonalGroupMeasure (n + 1)).IsMulRightInvariant :=
    isMulRightInvariant_orthogonalGroupMeasure (n + 1)
  obtain ⟨g₀, hg₀⟩ := TauCeti.orthogonalGroupLastColumn_surjective n u
  let orbit : Matrix.orthogonalGroup (Fin (n + 1)) ℝ →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun g ↦
    ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g (u : EuclideanSpace ℝ (Fin (n + 1))), by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩
  have horbit_eq : orbit = TauCeti.orthogonalGroupLastColumn n ∘ (· * g₀) := by
    ext1 g
    apply Subtype.ext
    simp only [orbit, Function.comp_apply, TauCeti.coe_orthogonalGroupLastColumn,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
    have hcoe := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      (p : EuclideanSpace ℝ (Fin (n + 1)))) hg₀
    rw [TauCeti.coe_orthogonalGroupLastColumn] at hcoe
    rw [hcoe]
  have hmeas_orbit : Measurable orbit := by
    refine Continuous.measurable (Continuous.subtype_mk ?_ _)
    simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  have hOn_ne0 : TauCeti.orthogonalGroupMeasure n Set.univ ≠ 0 := by
    have hpos : 0 < TauCeti.orthogonalGroupVolume n := TauCeti.orthogonalGroupVolume_pos n
    rw [TauCeti.orthogonalGroupVolume_def, measureReal_def] at hpos
    intro h0
    rw [h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hOn_top : TauCeti.orthogonalGroupMeasure n Set.univ ≠ ∞ := measure_ne_top _ _
  change ((TauCeti.orthogonalGroupMeasure (n + 1) Set.univ)⁻¹ •
      TauCeti.orthogonalGroupMeasure (n + 1)).map orbit = _
  rw [Measure.map_smul, horbit_eq,
    ← Measure.map_map (TauCeti.continuous_orthogonalGroupLastColumn n).measurable
      (continuous_mul_const g₀).measurable,
    map_mul_right_eq_self (TauCeti.orthogonalGroupMeasure (n + 1)) g₀,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure n,
    TauCeti.orthogonalGroupMeasure_univ_succ n, smul_smul,
    TauCeti.Probability.uniformSphereMeasure_def]
  · congr 1
    rw [ENNReal.mul_inv (Or.inr hOn_top) (Or.inl (measure_ne_top _ _)), mul_assoc,
      ENNReal.inv_mul_cancel hOn_ne0 hOn_top, mul_one]
  · exact hmeas_orbit.aemeasurable

end OrthogonalHaar

/-! ### 2. Polar Factorization of Spherically Symmetric Measures -/

section PolarFactorization

private lemma prod_norm_uniformSphere_measurable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) :=
  (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable

private lemma eq_map_prod_norm_uniformSphereMeasure_euclidean (n : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [IsFiniteMeasure μ]
    (hμ : IsSphericallySymmetric μ) :
    ((μ.map (‖·‖)).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))).map
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        p.1 • (p.2 : EuclideanSpace ℝ (Fin (n + 1)))) = μ := by
  let E' := EuclideanSpace ℝ (Fin (n + 1))
  let G := Matrix.orthogonalGroup (Fin (n + 1)) ℝ
  let cG : ℝ≥0∞ := (TauCeti.orthogonalGroupMeasure (n + 1) Set.univ)⁻¹
  let νG : Measure G := cG • TauCeti.orthogonalGroupMeasure (n + 1)
  have hOn1_ne0 : TauCeti.orthogonalGroupMeasure (n + 1) Set.univ ≠ 0 := by
    have hpos : 0 < TauCeti.orthogonalGroupVolume (n + 1) :=
      TauCeti.orthogonalGroupVolume_pos (n + 1)
    rw [TauCeti.orthogonalGroupVolume_def, measureReal_def] at hpos
    intro h0
    rw [h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hprobG : IsProbabilityMeasure νG := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hOn1_ne0 (measure_ne_top _ _)
  let act : G × E' → E' := fun p ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 p.2
  have hcont_act : Continuous act := by
    refine Continuous.congr ?_
      fun p ↦ (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply p.1 p.2).symm
    exact (PiLp.continuous_toLp 2 _).comp
      ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
        (continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i).comp continuous_snd))
  have hmeas_act : Measurable act := hcont_act.measurable
  ext s hs
  rw [Measure.map_apply prod_norm_uniformSphere_measurable hs]
  have hinv_g : ∀ g : G,
      ∫⁻ x : E', s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (act (g, x)) ∂μ = μ s := fun g ↦ by
    have hU := hμ (Matrix.UnitaryGroup.toLinearIsometryEquiv g)
    have hmap := lintegral_map ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs)
      (Matrix.UnitaryGroup.toLinearIsometryEquiv g).continuous.measurable (μ := μ)
    rw [hU, lintegral_indicator_fun_one hs] at hmap
    exact hmap.symm
  have hconst_s : μ s =
      ∫⁻ g : G, (∫⁻ x : E', s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (act (g, x)) ∂μ) ∂νG := by
    simp_rw [hinv_g, lintegral_const, hprobG.measure_univ, mul_one]
  have hswap : ∫⁻ g : G, (∫⁻ x : E', s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (act (g, x)) ∂μ) ∂νG =
      ∫⁻ x : E', (∫⁻ g : G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (act (g, x)) ∂νG) ∂μ :=
    lintegral_lintegral_swap
      (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp hmeas_act).aemeasurable
  have hfiber : ∀ x : E',
      ∫⁻ g : G, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (act (g, x)) ∂νG =
        ∫⁻ z : sphere (0 : E') 1, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖x‖ • (z : E'))
          ∂TauCeti.Probability.uniformSphereMeasure E' := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [act, map_zero, norm_zero, zero_smul, lintegral_const,
        hprobG.measure_univ, mul_one, measure_univ, mul_one]
    · let u : sphere (0 : E') 1 :=
        ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx)⟩
      let orbit : G → sphere (0 : E') 1 := fun g ↦
        ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g (u : E'), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩
      have horb_meas : Measurable orbit := by
        refine Continuous.measurable (Continuous.subtype_mk ?_ _)
        simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
        exact (PiLp.continuous_toLp 2 _).comp
          (continuous_subtype_val.matrix_mulVec continuous_const)
      have hact_x : ∀ g : G, act (g, x) = ‖x‖ • (orbit g : E') := fun g ↦ by
        simp only [act, orbit, u]
        rw [← LinearIsometryEquiv.map_smul, NormedSpace.norm_smul_normalize]
      simp_rw [hact_x]
      have hmap_ind := lintegral_map
        (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
          (continuous_const_smul ‖x‖ |>.comp continuous_subtype_val).measurable)
        horb_meas (μ := νG)
      rw [map_toLinearIsometryEquiv_orthogonalGroupMeasure n u] at hmap_ind
      exact hmap_ind.symm
  rw [hconst_s, hswap]
  simp_rw [hfiber]
  have hprod_eq : ((μ.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure E'))
      ((fun p : ℝ × sphere (0 : E') 1 ↦ p.1 • (p.2 : E')) ⁻¹' s) =
      ∫⁻ r : ℝ, (∫⁻ z : sphere (0 : E') 1, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • (z : E'))
        ∂TauCeti.Probability.uniformSphereMeasure E') ∂(μ.map (‖·‖)) := by
    rw [← lintegral_indicator_fun_one (prod_norm_uniformSphere_measurable hs)]
    have hind : ∀ p : ℝ × sphere (0 : E') 1,
        ((fun q : ℝ × sphere (0 : E') 1 ↦ q.1 • (q.2 : E')) ⁻¹' s).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) p =
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 • (p.2 : E')) := fun p ↦ by
      by_cases hp : p.1 • (p.2 : E') ∈ s <;> simp [hp]
    simp_rw [hind]
    exact MeasureTheory.lintegral_prod _
      (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
        prod_norm_uniformSphere_measurable).aemeasurable
  rw [hprod_eq, lintegral_map]
  · exact (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
      prod_norm_uniformSphere_measurable).lintegral_prod_right'
  · exact measurable_norm

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Polar factorization of spherically symmetric finite measures**: any finite spherically
symmetric measure `μ` on a positive-dimensional finite-dimensional real inner product space `E`
is the pushforward of `(μ.map (‖·‖)).prod (uniformSphereMeasure E)` under scalar multiplication
`(r, z) ↦ r • (z : E)`. -/
theorem IsSphericallySymmetric.eq_map_prod_norm_uniformSphereMeasure [Nontrivial E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : IsSphericallySymmetric μ) :
    ((μ.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure E)).map
      (fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) = μ := by
  have hd_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  let e₀ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (stdOrthonormalBasis ℝ E).repr
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    e₀.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hn))
  let μ' : Measure (EuclideanSpace ℝ (Fin (n + 1))) := μ.map e
  have hμ' : IsSphericallySymmetric μ' := fun U ↦ by
    let U' : E ≃ₗᵢ[ℝ] E := (e.trans U).trans e.symm
    have hcomp1 : (U : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) ∘ e =
        e ∘ U' := by
      ext1 x
      simp [U']
    rw [Measure.map_map U.continuous.measurable e.continuous.measurable, hcomp1,
      ← Measure.map_map e.continuous.measurable U'.continuous.measurable, hμ U']
  have hnorm : μ'.map (‖·‖) = μ.map (‖·‖) := by
    rw [Measure.map_map measurable_norm e.continuous.measurable]
    congr 1
    ext1 x
    simp
  have hsph : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).map
      (Subtype.map e.symm fun (x : EuclideanSpace ℝ (Fin (n + 1)))
        (hx : x ∈ sphere 0 1) ↦ show e.symm x ∈ sphere 0 1 by simpa using hx) =
      TauCeti.Probability.uniformSphereMeasure E :=
    e.symm.map_uniformSphereMeasure
  have heq' := eq_map_prod_norm_uniformSphereMeasure_euclidean n hμ'
  have he_inv : μ = μ'.map e.symm := by
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp
  have hmap_lhs : ((μ.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure E)).map
      (fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) =
      (((μ'.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure
        (EuclideanSpace ℝ (Fin (n + 1))))).map
        (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          p.1 • (p.2 : EuclideanSpace ℝ (Fin (n + 1))))).map e.symm := by
    have hprod_map : (μ'.map (‖·‖)).prod ((TauCeti.Probability.uniformSphereMeasure
        (EuclideanSpace ℝ (Fin (n + 1)))).map
        (Subtype.map e.symm fun (x : EuclideanSpace ℝ (Fin (n + 1)))
          (hx : x ∈ sphere 0 1) ↦ show e.symm x ∈ sphere 0 1 by simpa using hx)) =
        ((μ'.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure
          (EuclideanSpace ℝ (Fin (n + 1))))).map
          (Prod.map id (Subtype.map e.symm fun (x : EuclideanSpace ℝ (Fin (n + 1)))
            (hx : x ∈ sphere 0 1) ↦ show e.symm x ∈ sphere 0 1 by simpa using hx)) := by
      rw [← Measure.map_prod_map (μ'.map (‖·‖))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))
        measurable_id (e.symm.continuous.measurable.subtype_map _), Measure.map_id]
    rw [← hnorm, ← hsph, hprod_map, Measure.map_map prod_norm_uniformSphere_measurable
      (measurable_id.prodMap (e.symm.continuous.measurable.subtype_map _)),
      Measure.map_map e.symm.continuous.measurable prod_norm_uniformSphere_measurable]
    congr 1
    ext1 p
    simp
  rw [hmap_lhs, heq', ← he_inv]

/-- Any pushforward of a product `ρ.prod (uniformSphereMeasure E)` under `(r, z) ↦ r • (z : E)`
is spherically symmetric. -/
theorem isSphericallySymmetric_map_prod_uniformSphereMeasure (ρ : Measure ℝ) :
    IsSphericallySymmetric
      ((ρ.prod (TauCeti.Probability.uniformSphereMeasure E)).map
        (fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E))) := fun U ↦ by
  let gU : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  have hgU : Measurable gU := U.continuous.measurable.subtype_map _
  have hcomp : (U : E → E) ∘ (fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) =
      (fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) ∘ Prod.map id gU := by
    ext1 p
    simp [gU]
  rw [Measure.map_map U.continuous.measurable prod_norm_uniformSphere_measurable, hcomp,
    ← Measure.map_map prod_norm_uniformSphere_measurable (measurable_id.prodMap hgU),
    ← Measure.map_prod_map ρ (TauCeti.Probability.uniformSphereMeasure E) measurable_id hgU,
    Measure.map_id, U.map_uniformSphereMeasure]

/-- Two finite spherically symmetric measures on a positive-dimensional real inner product space
coincide whenever they have the same radial norm distribution. -/
theorem IsSphericallySymmetric.eq_of_map_norm_eq [Nontrivial E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : IsSphericallySymmetric μ)
    (hν : IsSphericallySymmetric ν) (hnorm : μ.map (‖·‖) = ν.map (‖·‖)) : μ = ν := by
  rw [← hμ.eq_map_prod_norm_uniformSphereMeasure, hnorm,
    hν.eq_map_prod_norm_uniformSphereMeasure]

/-- When a finite spherically symmetric measure `μ` assigns zero mass to the origin `0`, the
joint law of `(‖X‖, TauCeti.sphereDirection e X)` equals `(μ.map (‖·‖)).prod
(uniformSphereMeasure E)`. -/
theorem IsSphericallySymmetric.map_norm_prod_sphereDirection [Nontrivial E] {μ : Measure E}
    [IsFiniteMeasure μ] (hμ : IsSphericallySymmetric μ) (h0 : μ {0} = 0)
    (e : sphere (0 : E) 1) :
    μ.map (fun x : E ↦ (‖x‖, TauCeti.sphereDirection e x)) =
      (μ.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure E) := by
  have hmeas_dir : Measurable (TauCeti.sphereDirection e) := TauCeti.measurable_sphereDirection e
  have hmeas_pair : Measurable (fun x : E ↦ (‖x‖, TauCeti.sphereDirection e x)) :=
    measurable_norm.prodMk hmeas_dir
  nth_rewrite 1 [← hμ.eq_map_prod_norm_uniformSphereMeasure]
  rw [Measure.map_map hmeas_pair prod_norm_uniformSphere_measurable]
  have hnorm0 : (μ.map (‖·‖)) {0} = 0 := by
    rw [Measure.map_apply measurable_norm (measurableSet_singleton 0)]
    convert h0 using 2
    ext x
    simp
  have hae : ∀ᵐ p : ℝ × sphere (0 : E) 1
      ∂((μ.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure E)), 0 < p.1 := by
    have hnonneg : ∀ᵐ r ∂(μ.map (‖·‖)), 0 ≤ r := by
      rw [ae_iff, Measure.map_apply measurable_norm]
      · convert measure_empty (μ := μ) using 2
        ext x
        simp [norm_nonneg]
      · exact measurableSet_Ici.compl
    have hne : ∀ᵐ r ∂(μ.map (‖·‖)), r ≠ 0 := by
      rw [ae_iff]
      simpa using hnorm0
    have hpos : ∀ᵐ r ∂(μ.map (‖·‖)), 0 < r := by
      filter_upwards [hnonneg, hne] with r hr1 hr2
      exact lt_of_le_of_ne hr1 hr2.symm
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).2
      (by filter_upwards [hpos] with r hr; exact ae_of_all _ fun _ ↦ hr)
  have hcongr : (fun p : ℝ × sphere (0 : E) 1 ↦
      (‖p.1 • (p.2 : E)‖, TauCeti.sphereDirection e (p.1 • (p.2 : E)))) =ᵐ[
      (μ.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure E)] id := by
    filter_upwards [hae] with p hp
    simp [norm_smul, Real.norm_of_nonneg hp.le, norm_eq_of_mem_sphere,
      TauCeti.sphereDirection_smul_of_pos e hp]
  change ((μ.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure E)).map
    (fun p : ℝ × sphere (0 : E) 1 ↦
      (‖p.1 • (p.2 : E)‖, TauCeti.sphereDirection e (p.1 • (p.2 : E)))) = _
  rw [Measure.map_congr hcongr, Measure.map_id]

/-- For a spherically symmetric probability measure `μ` with `μ {0} = 0`, the unit direction
`TauCeti.sphereDirection e` has the uniform sphere law. -/
theorem IsSphericallySymmetric.map_sphereDirection [Nontrivial E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : IsSphericallySymmetric μ) (h0 : μ {0} = 0)
    (e : sphere (0 : E) 1) :
    μ.map (TauCeti.sphereDirection e) = TauCeti.Probability.uniformSphereMeasure E := by
  have h := congrArg (Measure.map Prod.snd) (hμ.map_norm_prod_sphereDirection h0 e)
  rw [Measure.map_map measurable_snd
      (measurable_norm.prodMk (TauCeti.measurable_sphereDirection e)),
    Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

/-- `HasLaw` version of radial-direction independence for a spherically symmetric random vector
with `μ {0} = 0`. -/
theorem IsSphericallySymmetric.indepFun_norm_sphereDirection [Nontrivial E] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    {μ : Measure E} [IsProbabilityMeasure μ] (hX : HasLaw X μ P)
    (hμ : IsSphericallySymmetric μ) (h0 : μ {0} = 0) (e : sphere (0 : E) 1) :
    IndepFun (fun ω ↦ ‖X ω‖) (fun ω ↦ TauCeti.sphereDirection e (X ω)) P := by
  have hnorm : HasLaw (fun ω ↦ ‖X ω‖) (μ.map (‖·‖)) P :=
    HasLaw.mk measurable_norm.aemeasurable rfl |>.comp hX
  have hdir : HasLaw (fun ω ↦ TauCeti.sphereDirection e (X ω))
      (TauCeti.Probability.uniformSphereMeasure E) P :=
    (HasLaw.mk (TauCeti.measurable_sphereDirection e).aemeasurable
      (hμ.map_sphereDirection h0 e)).comp hX
  refine (indepFun_iff_hasLaw_prodMk_prod hnorm hdir).2 ?_
  have hpair : HasLaw (fun x : E ↦ (‖x‖, TauCeti.sphereDirection e x))
      ((μ.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure E)) μ :=
    HasLaw.mk (measurable_norm.prodMk (TauCeti.measurable_sphereDirection e)).aemeasurable
      (hμ.map_norm_prod_sphereDirection h0 e)
  exact hpair.comp hX

/-- Lebesgue integral factorization along polar coordinates for a finite spherically symmetric
measure. -/
theorem IsSphericallySymmetric.lintegral_eq_lintegral_prod_norm_uniformSphereMeasure
    [Nontrivial E] {μ : Measure E} [IsFiniteMeasure μ] (hμ : IsSphericallySymmetric μ)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ =
      ∫⁻ p : ℝ × sphere (0 : E) 1, f (p.1 • (p.2 : E))
        ∂((μ.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure E)) := by
  nth_rewrite 1 [← hμ.eq_map_prod_norm_uniformSphereMeasure]
  exact lintegral_map hf prod_norm_uniformSphere_measurable

/-- Bochner integral factorization along polar coordinates for a finite spherically symmetric
measure. -/
theorem IsSphericallySymmetric.integral_eq_integral_prod_norm_uniformSphereMeasure
    [Nontrivial E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : IsSphericallySymmetric μ)
    {f : E → F} (hf : AEStronglyMeasurable f μ) :
    ∫ x, f x ∂μ =
      ∫ p : ℝ × sphere (0 : E) 1, f (p.1 • (p.2 : E))
        ∂((μ.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure E)) := by
  nth_rewrite 1 [← hμ.eq_map_prod_norm_uniformSphereMeasure]
  have hf' : AEStronglyMeasurable f (((μ.map (‖·‖)).prod
      (TauCeti.Probability.uniformSphereMeasure E)).map
      (fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E))) := by
    rwa [hμ.eq_map_prod_norm_uniformSphereMeasure]
  exact integral_map prod_norm_uniformSphere_measurable.aemeasurable hf'

end GeneralSpace

section InnerProductOnly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Under a spherically symmetric measure `μ`, the distribution of `‖x - u‖` depends on `u` only
through its norm `‖u‖`. -/
theorem IsSphericallySymmetric.map_norm_sub_eq_of_norm_eq {μ : Measure E}
    (hμ : IsSphericallySymmetric μ) {u v : E} (huv : ‖u‖ = ‖v‖) :
    μ.map (fun x ↦ ‖x - u‖) = μ.map (fun x ↦ ‖x - v‖) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq_of_norm_eq huv
  have hcomp : (fun x : E ↦ ‖x - v‖) ∘ U = fun x : E ↦ ‖x - u‖ := by
    ext1 x
    simp only [Function.comp_apply, ← hU, ← map_sub, U.norm_map]
  nth_rewrite 2 [← hμ U]
  rw [Measure.map_map (by fun_prop) U.continuous.measurable, hcomp]

/-- Under a spherically symmetric measure `μ`, the distribution of `‖x - u‖ ^ 2` depends on `u`
only through its norm `‖u‖`. -/
theorem IsSphericallySymmetric.map_sq_norm_sub_eq_of_norm_eq {μ : Measure E}
    (hμ : IsSphericallySymmetric μ) {u v : E} (huv : ‖u‖ = ‖v‖) :
    μ.map (fun x ↦ ‖x - u‖ ^ 2) = μ.map (fun x ↦ ‖x - v‖ ^ 2) := by
  have h := congrArg (Measure.map (fun r : ℝ ↦ r ^ 2)) (hμ.map_norm_sub_eq_of_norm_eq huv)
  rwa [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h

end InnerProductOnly

end PolarFactorization

/-! ### 3. Block Projections and Beta-Type Ball Density (Fang–Kotz–Ng §2.2) -/

section BlockProjections

/-- The Beta-type ball density on `EuclideanSpace ℝ ι` of ambient dimension `d`:
`Γ(d / 2) / (π^{m / 2} Γ((d - m) / 2)) * (1 - ‖v‖ ^ 2) ^ ((d - m) / 2 - 1)` for `‖v‖ < 1`,
and `0` outside the open unit ball (where `m = Fintype.card ι`). -/
def ballBetaPDFReal {ι : Type*} [Fintype ι] (d : ℕ) (v : EuclideanSpace ℝ ι) : ℝ :=
  let m : ℝ := Fintype.card ι
  if ‖v‖ < 1 then
    Real.Gamma ((d : ℝ) / 2) /
        (Real.pi ^ (m / 2) * Real.Gamma (((d : ℝ) - m) / 2)) *
      (1 - ‖v‖ ^ 2) ^ (((d : ℝ) - m) / 2 - 1)
  else 0

/-- Definitional expansion of `ProbabilityTheory.ballBetaPDFReal`. -/
theorem ballBetaPDFReal_def {ι : Type*} [Fintype ι] (d : ℕ) (v : EuclideanSpace ℝ ι) :
    ballBetaPDFReal d v =
      let m : ℝ := Fintype.card ι
      if ‖v‖ < 1 then
        Real.Gamma ((d : ℝ) / 2) /
            (Real.pi ^ (m / 2) * Real.Gamma (((d : ℝ) - m) / 2)) *
          (1 - ‖v‖ ^ 2) ^ (((d : ℝ) - m) / 2 - 1)
      else 0 := (rfl)

/-- Value of `ProbabilityTheory.ballBetaPDFReal` inside the open unit ball `‖v‖ < 1`. -/
theorem ballBetaPDFReal_of_norm_lt_one {ι : Type*} [Fintype ι] (d : ℕ)
    {v : EuclideanSpace ℝ ι} (hv : ‖v‖ < 1) :
    ballBetaPDFReal d v =
      Real.Gamma ((d : ℝ) / 2) /
          (Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
            Real.Gamma (((d : ℝ) - Fintype.card ι) / 2)) *
        (1 - ‖v‖ ^ 2) ^ (((d : ℝ) - Fintype.card ι) / 2 - 1) := by
  simp [ballBetaPDFReal_def, hv]

/-- `ProbabilityTheory.ballBetaPDFReal` vanishes for `1 ≤ ‖v‖`. -/
theorem ballBetaPDFReal_of_one_le_norm {ι : Type*} [Fintype ι] (d : ℕ)
    {v : EuclideanSpace ℝ ι} (hv : 1 ≤ ‖v‖) :
    ballBetaPDFReal d v = 0 := by
  simp [ballBetaPDFReal_def, not_lt.mpr hv]

/-- `ProbabilityTheory.ballBetaPDFReal d v` is nonnegative when `Fintype.card ι < d`. -/
theorem ballBetaPDFReal_nonneg {ι : Type*} [Fintype ι] {d : ℕ}
    (hmd : Fintype.card ι < d) (v : EuclideanSpace ℝ ι) :
    0 ≤ ballBetaPDFReal d v := by
  rw [ballBetaPDFReal_def]
  split_ifs with hv
  · have hm : (0 : ℝ) < (d : ℝ) - Fintype.card ι := by
      have : (Fintype.card ι : ℝ) < d := Nat.cast_lt.2 hmd
      linarith
    have hsq : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    positivity
  · exact le_rfl

/-- `ProbabilityTheory.ballBetaPDFReal d` is Borel measurable. -/
@[fun_prop]
theorem measurable_ballBetaPDFReal {ι : Type*} [Fintype ι] (d : ℕ) :
    Measurable (ballBetaPDFReal (ι := ι) d) := by
  refine Measurable.ite (measurableSet_lt measurable_norm measurable_const) ?_ measurable_const
  exact measurable_const.mul ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const _)

/-- Extended-nonnegative Beta-type ball density `ENNReal.ofReal ∘ ballBetaPDFReal d`. -/
def ballBetaPDF {ι : Type*} [Fintype ι] (d : ℕ) (v : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (ballBetaPDFReal d v)

/-- Definitional expansion of `ProbabilityTheory.ballBetaPDF`. -/
theorem ballBetaPDF_def {ι : Type*} [Fintype ι] (d : ℕ) (v : EuclideanSpace ℝ ι) :
    ballBetaPDF d v = ENNReal.ofReal (ballBetaPDFReal d v) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.ballBetaPDF`. -/
@[simp, grind =]
theorem ballBetaPDF_apply {ι : Type*} [Fintype ι] (d : ℕ) (v : EuclideanSpace ℝ ι) :
    ballBetaPDF d v = ENNReal.ofReal (ballBetaPDFReal d v) := (rfl)

/-- `ProbabilityTheory.ballBetaPDF d` is Borel measurable. -/
@[fun_prop]
theorem measurable_ballBetaPDF {ι : Type*} [Fintype ι] (d : ℕ) :
    Measurable (ballBetaPDF (ι := ι) d) :=
  (measurable_ballBetaPDFReal d).ennreal_ofReal

/-- Extend a linear isometric equivalence `U` on `EuclideanSpace ℝ (Fin m)` by the identity on the
complementary coordinates `m ≤ j` to a linear isometric equivalence on
`EuclideanSpace ℝ (Fin d)`. -/
private def extendIsoTake {m d : ℕ} (hm : m ≤ d)
    (U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let p : Fin d → Prop := fun j ↦ j.val < m
  let sc := EuclideanSpace.sumComplEquivProd ℝ p
  let f := EuclideanSpace.finCastLEEquiv ℝ hm
  { toFun := fun x ↦ sc.symm (f (U (f.symm (sc x).1)), (sc x).2)
    invFun := fun x ↦ sc.symm (f (U.symm (f.symm (sc x).1)), (sc x).2)
    left_inv := fun x ↦ by simp [sc, f]
    right_inv := fun x ↦ by simp [sc, f]
    map_add' := fun x y ↦ by
      simp only [sc.map_add, Prod.fst_add, f.symm.map_add, U.map_add, f.map_add, Prod.snd_add,
        ← Prod.mk_add_mk, sc.symm.map_add]
    map_smul' := fun c x ↦ by
      rw [sc.map_smul]
      change sc.symm (f (U (f.symm (c • (sc x).1))), c • (sc x).2) =
        c • sc.symm (f (U (f.symm (sc x).1)), (sc x).2)
      rw [f.symm.map_smul, U.map_smul, f.map_smul, ← Prod.smul_mk, sc.symm.map_smul]
    norm_map' := fun x ↦ by
      change ‖sc.symm (f (U (f.symm (sc x).1)), (sc x).2)‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← EuclideanSpace.norm_fst_sumComplEquivProd_sq_add_norm_snd_sq (p := p) x,
        ← EuclideanSpace.norm_fst_sumComplEquivProd_sq_add_norm_snd_sq (p := p)
          (sc.symm (f (U (f.symm (sc x).1)), (sc x).2))]
      simp [sc, f] }

private lemma take_extendIsoTake {m d : ℕ} (hm : m ≤ d)
    (U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace.take hm (extendIsoTake hm U x) = U (EuclideanSpace.take hm x) := by
  have h1 := EuclideanSpace.finCastLEEquiv_symm_fst_sumComplEquivProd hm (extendIsoTake hm U x)
  have h2 := EuclideanSpace.finCastLEEquiv_symm_fst_sumComplEquivProd hm x
  rw [← h1, ← h2]
  simp [extendIsoTake]

/-- Projecting the uniform sphere law on `EuclideanSpace ℝ (Fin d)` onto its first `m ≤ d`
coordinates via `EuclideanSpace.take` gives a spherically symmetric law. -/
theorem isSphericallySymmetric_map_take_uniformSphereMeasure {m d : ℕ} (hm : m ≤ d) :
    IsSphericallySymmetric
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          EuclideanSpace.take hm (u : EuclideanSpace ℝ (Fin d)))) := fun U ↦ by
  have htake : Measurable (EuclideanSpace.take (𝕜 := ℝ) hm) :=
    (EuclideanSpace.continuous_take hm).measurable
  have hcoe : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      EuclideanSpace.take hm (u : EuclideanSpace ℝ (Fin d))) :=
    htake.comp continuous_subtype_val.measurable
  let U' := extendIsoTake hm U
  have hcomp : (U : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) ∘
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        EuclideanSpace.take hm (u : EuclideanSpace ℝ (Fin d))) =
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        EuclideanSpace.take hm (u : EuclideanSpace ℝ (Fin d))) ∘
      Subtype.map U' (fun x hx ↦ by simpa using hx) := by
    ext1 u
    exact (take_extendIsoTake hm U (u : EuclideanSpace ℝ (Fin d))).symm
  rw [Measure.map_map U.continuous.measurable hcoe, hcomp,
    ← Measure.map_map hcoe (U'.continuous.measurable.subtype_map _),
    U'.map_uniformSphereMeasure]

private lemma norm_sq_take_eq_sum {m d : ℕ} (hm : m ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖EuclideanSpace.take hm x‖ ^ 2 =
      ∑ i ∈ (Finset.univ : Finset (Fin m)).image (Fin.castLEEmb hm), (x i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,
    Finset.sum_image (fun a _ b _ h ↦ (Fin.castLEEmb hm).injective h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.take_apply]
  rfl

/-- Polar factorization of the `m`-dimensional coordinate projection of `uniformSphereMeasure`:
for `1 ≤ m < d`, projecting a uniform point of the unit sphere in `ℝ^d` onto its first `m`
coordinates has the law of `√β_{m/2, (d - m)/2} • Z^{(m)}` with independent factors. -/
theorem map_take_uniformSphereMeasure_eq_prod {m d : ℕ} (hm0 : 0 < m) (hmd : m < d) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d))) =
      ((betaMeasure ((m : ℝ) / 2) (((d : ℝ) - m) / 2)).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)))).map
        (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
          Real.sqrt p.1 • (p.2 : EuclideanSpace ℝ (Fin m))) := by
  have : NeZero m := ⟨hm0.ne'⟩
  have : NeZero d := ⟨(lt_trans hm0 hmd).ne'⟩
  let ν := (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d)))
  have hν_symm : IsSphericallySymmetric ν :=
    isSphericallySymmetric_map_take_uniformSphereMeasure hmd.le
  let s : Finset (Fin d) := (Finset.univ : Finset (Fin m)).image (Fin.castLEEmb hmd.le)
  have hs_ne : s.Nonempty :=
    ⟨Fin.castLE hmd.le ⟨0, hm0⟩, Finset.mem_image.2 ⟨⟨0, hm0⟩, Finset.mem_univ _, rfl⟩⟩
  have hsc_ne : sᶜ.Nonempty := by
    refine ⟨⟨m, hmd⟩, ?_⟩
    simp only [s, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have hval := congrArg Fin.val hi
    have hlt : i.val < m := i.isLt
    change (Fin.castLE hmd.le i).val = m at hval
    rw [Fin.val_castLE] at hval
    omega
  have hs_card : s.card = m := by
    rw [Finset.card_image_of_injective _ (Fin.castLEEmb hmd.le).injective, Finset.card_fin]
  have hsc_card : sᶜ.card = d - m := by
    rw [Finset.card_compl, Fintype.card_fin, hs_card]
  have hnorm_sq : ν.map (fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖ ^ 2) =
      betaMeasure ((m : ℝ) / 2) (((d : ℝ) - m) / 2) := by
    have htake_meas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d))) :=
      (EuclideanSpace.continuous_take hmd.le).measurable.comp continuous_subtype_val.measurable
    rw [Measure.map_map (by fun_prop) htake_meas]
    have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ‖EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
        fun u ↦ ∑ i ∈ s, (u.val i) ^ 2 := by
      ext1 u
      exact norm_sq_take_eq_sum hmd.le (u : EuclideanSpace ℝ (Fin d))
    change (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ‖EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d))‖ ^ 2) = _
    rw [hfun, TauCeti.Probability.map_sum_sq_uniformSphereMeasure hs_ne hsc_ne, hs_card, hsc_card,
      Nat.cast_sub hmd.le]
  have hnorm : ν.map (‖·‖) =
      (betaMeasure ((m : ℝ) / 2) (((d : ℝ) - m) / 2)).map Real.sqrt := by
    rw [← hnorm_sq, Measure.map_map Real.continuous_sqrt.measurable (by fun_prop)]
    congr 1
    ext1 v
    simp [Real.sqrt_sq (norm_nonneg v)]
  have hpolar := hν_symm.eq_map_prod_norm_uniformSphereMeasure
  change ν = _
  rw [← hpolar, hnorm]
  have hprod_map : ((betaMeasure ((m : ℝ) / 2) (((d : ℝ) - m) / 2)).map Real.sqrt).prod
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))) =
      ((betaMeasure ((m : ℝ) / 2) (((d : ℝ) - m) / 2)).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)))).map
        (Prod.map Real.sqrt id) := by
    rw [← Measure.map_prod_map _ _ Real.continuous_sqrt.measurable measurable_id, Measure.map_id]
  rw [hprod_map, Measure.map_map prod_norm_uniformSphere_measurable
    (Real.continuous_sqrt.measurable.prodMap measurable_id)]
  rfl

private lemma ballBetaPDFReal_radial {m d : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ballBetaPDF (ι := Fin m) d v =
      (fun r : ℝ ↦ if r < 1 then
        ENNReal.ofReal (Real.Gamma ((d : ℝ) / 2) /
          (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((d : ℝ) - m) / 2)) *
          (1 - r ^ 2) ^ (((d : ℝ) - m) / 2 - 1)) else 0) ‖v‖ := by
  rw [ballBetaPDF_apply, ballBetaPDFReal_def, Fintype.card_fin]
  by_cases hv : ‖v‖ < 1 <;> simp [hv]

private lemma setLIntegral_ballBeta_radial {m d : ℕ} (hm0 : 0 < m) (hmd : m < d)
    {t : Set ℝ} (ht : MeasurableSet t) :
    ∫⁻ v : EuclideanSpace ℝ (Fin m), t.indicator (fun _ ↦ 1) (‖v‖ ^ 2) * ballBetaPDF d v =
      betaMeasure ((m : ℝ) / 2) (((d : ℝ) - m) / 2) t := by
  have : NeZero m := ⟨hm0.ne'⟩
  let C : ℝ := Real.Gamma ((d : ℝ) / 2) /
    (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((d : ℝ) - m) / 2))
  let ψ : ℝ → ℝ≥0∞ := fun r ↦
    if r < 1 then ENNReal.ofReal (C * (1 - r ^ 2) ^ (((d : ℝ) - m) / 2 - 1)) else 0
  have hC_pos : 0 < C := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (lt_trans hm0 hmd)
    have hm_lt : (m : ℝ) < d := Nat.cast_lt.2 hmd
    have hdm : (0 : ℝ) < (d : ℝ) - m := sub_pos.2 hm_lt
    positivity
  have hrad : ∀ v : EuclideanSpace ℝ (Fin m),
      t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖v‖ ^ 2) * ballBetaPDF d v =
        t.indicator (fun _ ↦ 1) (‖v‖ ^ 2) * ψ ‖v‖ := fun v ↦ by
    congr 1
    exact ballBetaPDFReal_radial v
  simp_rw [hrad]
  have hmeas_g : Measurable (fun v : EuclideanSpace ℝ (Fin m) ↦
      t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖v‖ ^ 2) * ψ ‖v‖) := by
    have hψ : Measurable ψ := Measurable.ite (measurableSet_lt measurable_id measurable_const)
      ((measurable_const.mul
        ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).ennreal_ofReal)
      measurable_const
    exact ((measurable_one.indicator ht).comp (measurable_norm.pow_const 2)).mul
      (hψ.comp measurable_norm)
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_g]
  have hinner : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) - 1)) *
        (t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖r • (u : EuclideanSpace ℝ (Fin m))‖ ^ 2) *
          ψ ‖r • (u : EuclideanSpace ℝ (Fin m))‖)) =
      ∫⁻ r in Ioo (0 : ℝ) 1, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r ^ 2) *
        ENNReal.ofReal (C * r ^ (m - 1) * (1 - r ^ 2) ^ (((d : ℝ) - m) / 2 - 1)) := fun u ↦ by
    have hsplit : ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) - 1)) *
          (t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (‖r • (u : EuclideanSpace ℝ (Fin m))‖ ^ 2) *
            ψ ‖r • (u : EuclideanSpace ℝ (Fin m))‖) =
        ∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator (fun r : ℝ ↦
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r ^ 2) *
            ENNReal.ofReal (C * r ^ (m - 1) * (1 - r ^ 2) ^ (((d : ℝ) - m) / 2 - 1))) r := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := mem_Ioi.1 hr
      have hnr : ‖r • (u : EuclideanSpace ℝ (Fin m))‖ = r := by
        simp [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere]
      rw [hnr, finrank_euclideanSpace_fin]
      by_cases hr1 : r < 1
      · have hmem : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hr1⟩
        simp only [Set.indicator_of_mem hmem, ψ, ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h)]
        rw [mul_left_comm, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
        congr 2
        ring
      · simp [ψ, hr1, show r ∉ Ioo (0 : ℝ) 1 from fun h ↦ hr1 h.2]
    rw [hsplit, setLIntegral_indicator measurableSet_Ioo, Set.inter_eq_left.2 Ioo_subset_Ioi_self]
  simp_rw [hinner]
  rw [lintegral_const, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  let a : ℝ := (m : ℝ) / 2
  let b : ℝ := ((d : ℝ) - m) / 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by
    have : (m : ℝ) < d := Nat.cast_lt.2 hmd
    dsimp [b]; linarith
  have hc_prod : (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * C * (1 / 2) =
      1 / beta a b := by
    dsimp [C, a, b, beta]
    have hpi : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hG1 : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hG2 : Real.Gamma (((d : ℝ) - m) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    have hG3 : Real.Gamma ((d : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.2 (lt_trans hm0 hmd)) two_pos)).ne'
    have hab_eq : (m : ℝ) / 2 + ((d : ℝ) - m) / 2 = (d : ℝ) / 2 := by ring
    rw [hab_eq]
    field_simp [hpi, hG1, hG2, hG3]
  let K : ℝ → ℝ := fun u ↦ (1 / beta a b) * (u ^ (a - 1) * (1 - u) ^ (b - 1))
  let F : ℝ → ℝ := fun r ↦
    (t.indicator (fun _ ↦ (1 : ℝ)) (r ^ 2)) *
      ((2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * C *
        r ^ (m - 1) * (1 - r ^ 2) ^ (((d : ℝ) - m) / 2 - 1))
  have hintK : IntegrableOn (fun u ↦ t.indicator (fun _ ↦ 1) u * K u) (Ioo 0 1) := by
    have hint0 : IntegrableOn K (Ioo 0 1) :=
      ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).2 ⟨ha, hb⟩).const_mul (1 / beta a b)
    refine hint0.mono' ?_ ?_
    · exact ((measurable_one.indicator ht).comp measurable_id).aestronglyMeasurable.mul
        ((measurable_const.mul ((measurable_id.pow_const _).mul
          ((measurable_const.sub measurable_id).pow_const _))).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hK_nn : 0 ≤ K u := by
        have h1 : 0 ≤ u := hu.1.le
        have h2 : 0 ≤ 1 - u := sub_nonneg.2 hu.2.le
        have hbp : 0 ≤ 1 / beta a b := one_div_nonneg.2 (beta_pos ha hb).le
        exact mul_nonneg hbp (mul_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _))
      by_cases hut : u ∈ t <;> simp [hut, Real.norm_of_nonneg hK_nn, hK_nn]
  have himg : (fun r : ℝ ↦ r ^ (2 : ℝ)) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
      exact ⟨Real.rpow_pos_of_pos hr0 2, Real.rpow_lt_one hr0.le hr1 (by norm_num)⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.2 hu0, (Real.sqrt_lt' one_pos).2 (by simpa using hu1)⟩,
        ?_⟩
      rw [Real.rpow_two, Real.sq_sqrt hu0.le]
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ x ^ (2 : ℝ)) (2 * r ^ ((2 : ℝ) - 1)) (Ioo 0 1) r :=
    fun r hr ↦ (Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ ↦ x ^ (2 : ℝ)) (Ioo 0 1) :=
    (Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0)).mono fun _ hr ↦ hr.1.le
  have hF_eq : ∀ r ∈ Ioo (0 : ℝ) 1, F r =
      |2 * r ^ ((2 : ℝ) - 1)| •
        (t.indicator (fun _ ↦ (1 : ℝ)) (r ^ (2 : ℝ)) * K (r ^ (2 : ℝ))) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    rw [abs_of_pos (by positivity), smul_eq_mul, Real.rpow_two,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    have hrpow : (r ^ 2) ^ (a - 1) = r ^ (m - 1 : ℕ) / r := by
      have h1 : (r ^ 2) ^ (a - 1) = (r ^ (2 : ℝ)) ^ (a - 1) := by rw [Real.rpow_two]
      rw [h1, ← Real.rpow_mul hr0.le, show (2 : ℝ) * (a - 1) = (m : ℝ) - 2 by dsimp [a]; ring,
        ← Real.rpow_natCast r (m - 1), Nat.cast_sub hm0, Nat.cast_one,
        eq_div_iff hr0.ne', ← Real.rpow_add_one hr0.ne']
      ring_nf
    dsimp [F, K]
    rw [hrpow]
    have hcoeff : 2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2) * C *
        (r ^ (m - 1) * (1 - r ^ 2) ^ (b - 1)) =
        2 * r * (1 / beta a b * (r ^ (m - 1) / r * (1 - r ^ 2) ^ (b - 1))) := by
      have hrne : r ≠ 0 := hr0.ne'
      calc 2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2) * C *
            (r ^ (m - 1) * (1 - r ^ 2) ^ (b - 1))
          = ((2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * C * (1 / 2)) *
              (2 * r * (r ^ (m - 1) / r * (1 - r ^ 2) ^ (b - 1))) := by
            field_simp [hrne]
        _ = (1 / beta a b) * (2 * r * (r ^ (m - 1) / r * (1 - r ^ 2) ^ (b - 1))) := by
            rw [hc_prod]
        _ = 2 * r * (1 / beta a b * (r ^ (m - 1) / r * (1 - r ^ 2) ^ (b - 1))) := by ring
    dsimp [b] at hcoeff ⊢
    calc t.indicator (fun _ ↦ 1) (r ^ 2) *
          (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2) * C *
            r ^ (m - 1) * (1 - r ^ 2) ^ (((d : ℝ) - m) / 2 - 1))
        = t.indicator (fun _ ↦ 1) (r ^ 2) *
          (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2) * C *
            (r ^ (m - 1) * (1 - r ^ 2) ^ (((d : ℝ) - m) / 2 - 1))) := by ring
      _ = t.indicator (fun _ ↦ 1) (r ^ 2) *
          (2 * r * (1 / beta a (((d : ℝ) - m) / 2) *
            (r ^ (m - 1) / r * (1 - r ^ 2) ^ (((d : ℝ) - m) / 2 - 1)))) := by rw [hcoeff]
      _ = 2 * r * (t.indicator (fun _ ↦ 1) (r ^ 2) *
          (1 / beta a (((d : ℝ) - m) / 2) *
            (r ^ (m - 1) / r * (1 - r ^ 2) ^ (((d : ℝ) - m) / 2 - 1)))) := by ring
  have hintF : IntegrableOn F (Ioo 0 1) := by
    have hsmul_int : IntegrableOn (fun r : ℝ ↦
        |2 * r ^ ((2 : ℝ) - 1)| •
          (t.indicator (fun _ ↦ (1 : ℝ)) (r ^ (2 : ℝ)) * K (r ^ (2 : ℝ)))) (Ioo 0 1) := by
      rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj
        (fun u ↦ t.indicator (fun _ ↦ 1) u * K u), himg]
      exact hintK
    exact hsmul_int.congr_fun (fun r hr ↦ (hF_eq r hr).symm) measurableSet_Ioo
  have hsub : ∫ r in Ioo (0 : ℝ) 1, F r =
      ∫ u in Ioo (0 : ℝ) 1, t.indicator (fun _ ↦ 1) u * K u := by
    have hmeas_g2 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hderiv hinj (fun u ↦ t.indicator (fun _ ↦ 1) u * K u)
    rw [himg] at hmeas_g2
    rw [hmeas_g2]
    exact setIntegral_congr_fun measurableSet_Ioo hF_eq
  have hF_nn : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 ≤ F r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hsq : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hbm : 0 ≤ (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) := by positivity
    have hind_nn : 0 ≤ t.indicator (fun _ ↦ (1 : ℝ)) (r ^ 2) :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    dsimp [F]
    positivity
  have hLHS_eq : ENNReal.ofReal (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) *
      ∫⁻ r in Ioo (0 : ℝ) 1, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r ^ 2) *
        ENNReal.ofReal (C * r ^ (m - 1) * (1 - r ^ 2) ^ (((d : ℝ) - m) / 2 - 1)) =
      ENNReal.ofReal (∫ r in Ioo (0 : ℝ) 1, F r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hintF hF_nn,
      ← lintegral_const_mul _ (by
        refine ((measurable_one.indicator ht).comp (measurable_id.pow_const 2)).mul ?_
        exact ((measurable_const.mul (measurable_id.pow_const _)).mul
          ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).ennreal_ofReal)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 ≤ r := hr.1.le
    have hsq : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hpi_nn : 0 ≤ 2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2) := by positivity
    by_cases hrt : r ^ 2 ∈ t
    · simp only [F, Set.indicator_of_mem hrt, one_mul]
      rw [← ENNReal.ofReal_mul hpi_nn]
      congr 1
      ring
    · simp [F, hrt]
  have hRHS_eq : betaMeasure a b t =
      ENNReal.ofReal (∫ u in Ioo (0 : ℝ) 1, t.indicator (fun _ ↦ 1) u * K u) := by
    have hbeta : betaMeasure a b = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun u ↦ ENNReal.ofReal (K u)) := by
      rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [betaPDF, betaPDFReal, ite_eq_left ⟨hu.1, hu.2⟩]
      congr 1
      dsimp [K]
      ring
    rw [hbeta, withDensity_apply _ ht, ← lintegral_indicator ht]
    have hK_nn : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        0 ≤ t.indicator (fun _ ↦ 1) u * K u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hbp : 0 ≤ 1 / beta a b := one_div_nonneg.2 (beta_pos ha hb).le
      have h1 : 0 ≤ u := hu.1.le
      have h2 : 0 ≤ 1 - u := sub_nonneg.2 hu.2.le
      have hK0 : 0 ≤ K u :=
        mul_nonneg hbp (mul_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _))
      exact mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) hK0
    rw [ofReal_integral_eq_lintegral_ofReal hintK hK_nn]
    congr 1
    ext1 u
    by_cases hu : u ∈ t <;> simp [hu]
  rw [mul_comm, hLHS_eq, hsub, ← hRHS_eq]

/-- For `1 ≤ m < d`, the `m`-dimensional coordinate projection of `uniformSphereMeasure` on `ℝ^d`
is absolutely continuous with respect to Lebesgue measure on `ℝ^m` with density
`ProbabilityTheory.ballBetaPDF d`. -/
theorem map_take_uniformSphereMeasure_eq_withDensity {m d : ℕ} (hm0 : 0 < m) (hmd : m < d) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d))) =
      (volume : Measure (EuclideanSpace ℝ (Fin m))).withDensity (ballBetaPDF d) := by
  have : NeZero m := ⟨hm0.ne'⟩
  have ha : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have hb : (0 : ℝ) < ((d : ℝ) - m) / 2 := by
    have : (m : ℝ) < d := Nat.cast_lt.2 hmd
    linarith
  have : IsProbabilityMeasure (betaMeasure ((m : ℝ) / 2) (((d : ℝ) - m) / 2)) :=
    isProbabilityMeasureBeta ha hb
  let ν₁ := (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d)))
  let ν₂ : Measure (EuclideanSpace ℝ (Fin m)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin m))).withDensity (ballBetaPDF d)
  have hν₂_sq : ν₂.map (fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖ ^ 2) =
      betaMeasure ((m : ℝ) / 2) (((d : ℝ) - m) / 2) := by
    ext t ht
    rw [Measure.map_apply (by fun_prop) ht,
      withDensity_apply _
        ((by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖ ^ 2) ht),
      ← lintegral_indicator
        ((by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖ ^ 2) ht)]
    have hind : ∀ v : EuclideanSpace ℝ (Fin m),
        (((fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖ ^ 2) ⁻¹' t).indicator
          (ballBetaPDF d) v) =
        t.indicator (fun _ ↦ 1) (‖v‖ ^ 2) * ballBetaPDF d v := fun v ↦ by
      by_cases hv : ‖v‖ ^ 2 ∈ t <;> simp [hv]
    simp_rw [hind]
    exact setLIntegral_ballBeta_radial hm0 hmd ht
  have hν₂_prob : IsProbabilityMeasure ν₂ := by
    refine ⟨?_⟩
    have huniv : ν₂ Set.univ = (ν₂.map (fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖ ^ 2)) Set.univ := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
    rw [huniv, hν₂_sq, measure_univ]
  have hν₂_symm : IsSphericallySymmetric ν₂ := fun U ↦ by
    ext s hs
    have hU : (volume : Measure (EuclideanSpace ℝ (Fin m))).map U = volume :=
      (U.measurePreserving).map_eq
    rw [Measure.map_apply U.continuous.measurable hs,
      withDensity_apply _ (U.continuous.measurable hs), withDensity_apply _ hs]
    nth_rewrite 2 [← hU]
    rw [setLIntegral_map hs (measurable_ballBetaPDF d) U.continuous.measurable]
    refine setLIntegral_congr_fun (U.continuous.measurable hs) fun v _ ↦ ?_
    simp [ballBetaPDF_apply, ballBetaPDFReal_def]
  have hν₁_symm : IsSphericallySymmetric ν₁ :=
    isSphericallySymmetric_map_take_uniformSphereMeasure hmd.le
  have hν₁_norm : ν₁.map (‖·‖) = ν₂.map (‖·‖) := by
    have htake_meas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d))) :=
      (EuclideanSpace.continuous_take hmd.le).measurable.comp continuous_subtype_val.measurable
    have hν₁_sq : ν₁.map (fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖ ^ 2) =
        betaMeasure ((m : ℝ) / 2) (((d : ℝ) - m) / 2) := by
      let s : Finset (Fin d) := (Finset.univ : Finset (Fin m)).image (Fin.castLEEmb hmd.le)
      have hs_ne : s.Nonempty :=
        ⟨Fin.castLE hmd.le ⟨0, hm0⟩, Finset.mem_image.2 ⟨⟨0, hm0⟩, Finset.mem_univ _, rfl⟩⟩
      have hsc_ne : sᶜ.Nonempty := by
        refine ⟨⟨m, hmd⟩, ?_⟩
        simp only [s, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi
        have hval := congrArg Fin.val hi
        have hlt : i.val < m := i.isLt
        change (Fin.castLE hmd.le i).val = m at hval
        rw [Fin.val_castLE] at hval
        omega
      have hs_card : s.card = m := by
        rw [Finset.card_image_of_injective _ (Fin.castLEEmb hmd.le).injective, Finset.card_fin]
      have hsc_card : sᶜ.card = d - m := by
        rw [Finset.card_compl, Fintype.card_fin, hs_card]
      rw [Measure.map_map (by fun_prop) htake_meas]
      have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ‖EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
          fun u ↦ ∑ i ∈ s, (u.val i) ^ 2 := by
        ext1 u
        exact norm_sq_take_eq_sum hmd.le (u : EuclideanSpace ℝ (Fin d))
      have : NeZero d := ⟨(lt_trans hm0 hmd).ne'⟩
      change (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
          (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            ‖EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d))‖ ^ 2) = _
      rw [hfun, TauCeti.Probability.map_sum_sq_uniformSphereMeasure hs_ne hsc_ne, hs_card,
        hsc_card, Nat.cast_sub hmd.le]
    have h1 : ν₁.map (‖·‖) = (ν₁.map (fun v ↦ ‖v‖ ^ 2)).map Real.sqrt := by
      rw [Measure.map_map Real.continuous_sqrt.measurable (by fun_prop)]
      congr 1
      ext1 v
      simp [Real.sqrt_sq (norm_nonneg v)]
    have h2 : ν₂.map (‖·‖) = (ν₂.map (fun v ↦ ‖v‖ ^ 2)).map Real.sqrt := by
      rw [Measure.map_map Real.continuous_sqrt.measurable (by fun_prop)]
      congr 1
      ext1 v
      simp [Real.sqrt_sq (norm_nonneg v)]
    rw [h1, h2, hν₁_sq, hν₂_sq]
  exact hν₁_symm.eq_of_map_norm_eq hν₂_symm hν₁_norm

/-- Block coordinate projection of a finite spherically symmetric measure `μ` on
`EuclideanSpace ℝ (Fin d)` onto the first `m` coordinates (`1 ≤ m < d`):
`μ.map EuclideanSpace.take` equals the pushforward of
`((μ.map (‖·‖)).prod (betaMeasure (m / 2) ((d - m) / 2))).prod (uniformSphereMeasure (ℝ^m))`
under `((r, b), z) ↦ (r * √b) • z`. -/
theorem IsSphericallySymmetric.map_take {m d : ℕ} (hm0 : 0 < m) (hmd : m < d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : IsSphericallySymmetric μ) :
    μ.map (EuclideanSpace.take (𝕜 := ℝ) hmd.le) =
      (((μ.map (‖·‖)).prod (betaMeasure ((m : ℝ) / 2) (((d : ℝ) - m) / 2))).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)))).map
        (fun p : (ℝ × ℝ) × sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
          (p.1.1 * Real.sqrt p.1.2) • (p.2 : EuclideanSpace ℝ (Fin m))) := by
  have : NeZero m := ⟨hm0.ne'⟩
  have : NeZero d := ⟨(lt_trans hm0 hmd).ne'⟩
  have ha : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have hb : (0 : ℝ) < ((d : ℝ) - m) / 2 := by
    have : (m : ℝ) < d := Nat.cast_lt.2 hmd
    linarith
  have : IsProbabilityMeasure (betaMeasure ((m : ℝ) / 2) (((d : ℝ) - m) / 2)) :=
    isProbabilityMeasureBeta ha hb
  let ρ := μ.map (‖·‖)
  let β := betaMeasure ((m : ℝ) / 2) (((d : ℝ) - m) / 2)
  let σm := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  let σd := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hmeas_lhs : Measurable (EuclideanSpace.take (𝕜 := ℝ) hmd.le) :=
    EuclideanSpace.continuous_take hmd.le |>.measurable
  have hmeas_rhs : Measurable
      (fun p : (ℝ × ℝ) × sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
        (p.1.1 * Real.sqrt p.1.2) • (p.2 : EuclideanSpace ℝ (Fin m))) :=
    ((continuous_fst.comp continuous_fst).mul
      (Real.continuous_sqrt.comp (continuous_snd.comp continuous_fst))).smul
      (continuous_subtype_val.comp continuous_snd) |>.measurable
  have hmeas_inner : Measurable
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
        Real.sqrt q.1 • (q.2 : EuclideanSpace ℝ (Fin m))) :=
    (Real.continuous_sqrt.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd) |>.measurable
  have hmeas_take_u : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d))) :=
    hmeas_lhs.comp continuous_subtype_val.measurable
  have hpre_eq : ∀ p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      EuclideanSpace.take hmd.le (p.1 • (p.2 : EuclideanSpace ℝ (Fin d))) =
        p.1 • EuclideanSpace.take hmd.le (p.2 : EuclideanSpace ℝ (Fin d)) := fun p ↦ by
    ext i
    simp [EuclideanSpace.take_apply]
  ext s hs
  rw [Measure.map_apply hmeas_lhs hs, Measure.map_apply hmeas_rhs hs]
  nth_rewrite 1 [← hμ.eq_map_prod_norm_uniformSphereMeasure]
  rw [Measure.map_apply prod_norm_uniformSphere_measurable
      (measurableSet_preimage hmeas_lhs hs),
    ← Set.preimage_comp,
    ← lintegral_indicator_fun_one
      (measurableSet_preimage (hmeas_lhs.comp prod_norm_uniformSphere_measurable) hs),
    ← lintegral_indicator_fun_one (measurableSet_preimage hmeas_rhs hs)]
  have hind1 : ∀ p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ((EuclideanSpace.take hmd.le ∘ fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        q.1 • (q.2 : EuclideanSpace ℝ (Fin d))) ⁻¹' s).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) p =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (p.1 • EuclideanSpace.take hmd.le (p.2 : EuclideanSpace ℝ (Fin d))) := fun p ↦ by
    by_cases hp : p.1 • EuclideanSpace.take hmd.le (p.2 : EuclideanSpace ℝ (Fin d)) ∈ s <;>
      simp [hp, hpre_eq p]
  have hind2 : ∀ p : (ℝ × ℝ) × sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      ((fun q : (ℝ × ℝ) × sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
        (q.1.1 * Real.sqrt q.1.2) • (q.2 : EuclideanSpace ℝ (Fin m))) ⁻¹' s).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) p =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          ((p.1.1 * Real.sqrt p.1.2) • (p.2 : EuclideanSpace ℝ (Fin m))) := fun p ↦ by
    by_cases hp : (p.1.1 * Real.sqrt p.1.2) • (p.2 : EuclideanSpace ℝ (Fin m)) ∈ s <;>
      simp [hp]
  simp_rw [hind1, hind2]
  rw [MeasureTheory.lintegral_prod
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (p.1 • EuclideanSpace.take hmd.le (p.2 : EuclideanSpace ℝ (Fin d))))
      ((((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
        (hmeas_lhs.comp prod_norm_uniformSphere_measurable)).aemeasurable.congr
        (ae_of_all _ fun p ↦ by simp [hpre_eq p])),
    MeasureTheory.lintegral_prod
      (fun p : (ℝ × ℝ) × sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          ((p.1.1 * Real.sqrt p.1.2) • (p.2 : EuclideanSpace ℝ (Fin m))))
      (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp hmeas_rhs).aemeasurable,
    MeasureTheory.lintegral_prod
      (fun q : ℝ × ℝ ↦ ∫⁻ z : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          ((q.1 * Real.sqrt q.2) • (z : EuclideanSpace ℝ (Fin m))) ∂σm)
      (AEMeasurable.lintegral_prod_right'
        (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp hmeas_rhs).aemeasurable)]
  congr 1
  ext1 r
  have hinner_lhs : ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      s.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (r • EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d))) ∂σd =
      ∫⁻ v : EuclideanSpace ℝ (Fin m), s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • v)
        ∂(σd.map fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d))) := by
    exact (lintegral_map
      (f := fun v : EuclideanSpace ℝ (Fin m) ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • v))
      (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp (measurable_const_smul r))
      hmeas_take_u).symm
  rw [hinner_lhs, map_take_uniformSphereMeasure_eq_prod hm0 hmd,
    lintegral_map
      (f := fun v : EuclideanSpace ℝ (Fin m) ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • v))
      (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp (measurable_const_smul r))
      hmeas_inner,
    MeasureTheory.lintegral_prod
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (r • (Real.sqrt q.1 • (q.2 : EuclideanSpace ℝ (Fin m)))))
      (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
        ((measurable_const_smul r).comp hmeas_inner)).aemeasurable]
  congr 1
  ext1 b
  congr 1
  ext1 z
  simp [mul_smul]

/-- For `1 ≤ m < d` and a spherically symmetric probability measure `μ` on
`EuclideanSpace ℝ (Fin d)` with `μ {0} = 0`, the normalized `m`-dimensional projection
`x ↦ ‖x‖⁻¹ • EuclideanSpace.take hmd.le x` has Lebesgue density
`ProbabilityTheory.ballBetaPDF d`. -/
theorem IsSphericallySymmetric.map_inv_norm_smul_take {m d : ℕ} (hm0 : 0 < m) (hmd : m < d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : IsSphericallySymmetric μ) (h0 : μ {0} = 0) :
    μ.map (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖⁻¹ • EuclideanSpace.take hmd.le x) =
      (volume : Measure (EuclideanSpace ℝ (Fin m))).withDensity (ballBetaPDF d) := by
  have : NeZero m := ⟨hm0.ne'⟩
  have : NeZero d := ⟨(lt_trans hm0 hmd).ne'⟩
  let e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single ⟨0, lt_trans hm0 hmd⟩ 1, by simp⟩
  have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖⁻¹ • EuclideanSpace.take hmd.le x) =ᵐ[μ]
      (fun x ↦ EuclideanSpace.take hmd.le (TauCeti.sphereDirection e x :
        EuclideanSpace ℝ (Fin d))) := by
    have hne0 : ∀ᵐ x ∂μ, x ≠ 0 := by
      rw [ae_iff]
      simpa using h0
    filter_upwards [hne0] with x hx
    rw [TauCeti.coe_sphereDirection_of_ne_zero e hx, NormedSpace.normalize]
    ext i
    simp [EuclideanSpace.take_apply]
  rw [Measure.map_congr hae]
  change μ.map ((fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d))) ∘ TauCeti.sphereDirection e) = _
  rw [← Measure.map_map
      (g := fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        EuclideanSpace.take hmd.le (u : EuclideanSpace ℝ (Fin d)))
      (f := TauCeti.sphereDirection e)
      ((EuclideanSpace.continuous_take hmd.le).measurable.comp continuous_subtype_val.measurable)
      (TauCeti.measurable_sphereDirection e),
    hμ.map_sphereDirection h0 e, map_take_uniformSphereMeasure_eq_withDensity hm0 hmd]

/-- Non-degenerate witness: the uniform probability measure on the centered ball `B(0, 2)` in `ℝ^3`
satisfies polar factorization. -/
theorem eq_map_prod_norm_uniformSphereMeasure_uniformBall :
    let μ := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 3)) 2
    ((μ.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))).map
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        p.1 • (p.2 : EuclideanSpace ℝ (Fin 3))) = μ := by
  let μ := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 3)) 2
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure (by norm_num)
  have hsymm : IsSphericallySymmetric μ := fun U ↦ by
    dsimp [μ]
    rw [LinearIsometryEquiv.map_uniformBallMeasure, map_zero]
  exact hsymm.eq_map_prod_norm_uniformSphereMeasure

/-- Concrete witness: for `d = 3` and `m = 2`, `ProbabilityTheory.ballBetaPDFReal 3 v` simplifies
on the open unit disk `‖v‖ < 1` to `(2 * Real.pi * Real.sqrt (1 - ‖v‖ ^ 2))⁻¹`. -/
theorem ballBetaPDFReal_fin_three_fin_two {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 1) :
    ballBetaPDFReal 3 v = (2 * Real.pi * Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ := by
  rw [ballBetaPDFReal_of_norm_lt_one 3 hv, Fintype.card_fin]
  simp only [Nat.cast_ofNat]
  have hG3 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hG1 : Real.Gamma (((3 : ℝ) - 2) / 2) = Real.sqrt Real.pi := by
    rw [show ((3 : ℝ) - 2) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  have hsq : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hrpow : (1 - ‖v‖ ^ 2) ^ (((3 : ℝ) - 2) / 2 - 1) = (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ := by
    rw [show ((3 : ℝ) - 2) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hsq.le,
      Real.sqrt_eq_rpow]
  rw [hG1, hG3, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, hrpow]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.2 Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs0 : Real.sqrt (1 - ‖v‖ ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hsq
  field_simp [hpi, hpi0, hs0]

/-- Negative witness: on `ℝ^2`, the point mass `Measure.dirac e₀` at the unit basis vector `e₀`
is not equal to its radial-sphere factorization, showing that spherical symmetry is essential. -/
theorem not_eq_map_prod_norm_uniformSphereMeasure_dirac :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let μ := Measure.dirac e₀
    ((μ.map (‖·‖)).prod (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))).map
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        p.1 • (p.2 : EuclideanSpace ℝ (Fin 2))) ≠ μ := by
  intro e₀ μ h
  have hmeas_eval := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ν {e₀}) h
  have hrhs : μ {e₀} = 1 := by simp [μ]
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hmap_norm : μ.map (‖·‖) = Measure.dirac 1 := by
    rw [Measure.map_dirac' measurable_norm, he0_norm]
  let u₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨e₀, mem_sphere_zero_iff_norm.2 he0_norm⟩
  have hlhs : ((μ.map (‖·‖)).prod
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))).map
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        p.1 • (p.2 : EuclideanSpace ℝ (Fin 2))) {e₀} = 0 := by
    rw [hmap_norm,
      Measure.map_apply prod_norm_uniformSphere_measurable (measurableSet_singleton e₀),
      Measure.dirac_prod,
      Measure.map_apply (f := Prod.mk (1 : ℝ))
        (measurable_const.prodMk measurable_id)
        (measurableSet_preimage prod_norm_uniformSphere_measurable (measurableSet_singleton e₀))]
    have hpre : (Prod.mk (1 : ℝ)) ⁻¹'
        ((fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          p.1 • (p.2 : EuclideanSpace ℝ (Fin 2))) ⁻¹' {e₀}) = {u₀} := by
      ext u
      simp [u₀, Subtype.ext_iff]
    rw [hpre, TauCeti.Probability.uniformSphereMeasure_singleton (by simp)]
  rw [hlhs, hrhs] at hmeas_eval
  exact zero_ne_one hmeas_eval

end BlockProjections

end ProbabilityTheory

