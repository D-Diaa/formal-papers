module

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Multipole
public import PaperLib.Analysis.PlanarElasticScattering.HerglotzWave
public import PaperLib.Analysis.PlanarElasticScattering.RellichLemma.Scalar
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol

import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.PlanarElasticScattering.AnalyticRegularity.Helmholtz
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Range Characterization of the 2D Scalar Herglotz Adjoint Operator

Kirsch–Grinberg range characterization `z ∈ D ↔ ϕ_z ∈ Range(H_k^*)` for the formal `L²` adjoint of
the two-dimensional scalar Herglotz wave operator on bounded regular open domains `D ⊆ ℝ²` with
connected complement:
1. **Herglotz adjoint operator & plane-wave test functions**: `Elasticity.planeWaveTest2D`,
   `Elasticity.scalarHerglotzAdjoint`, continuity in the angle variable, and the Fubini `L²`
   adjoint pairing identity `Elasticity.integral_conj_scalarHerglotzAdjoint_mul` against
   `Elasticity.scalarHerglotzWave`.
2. **Rotation-invariant ball average & interior characterization (`z ∈ D → ϕ_z ∈ Range(H_k^*)`)**:
   `Elasticity.ballBesselAvg2D`, rotational/translational reduction
   `Elasticity.scalarHerglotzAdjoint_indicator_ball`, positivity of the real part for small radii
   `Elasticity.ballBesselAvg2D_ne_zero_of_le`, and interior membership
   `Elasticity.planeWaveTest2D_mem_range_scalarHerglotzAdjoint_of_mem`.
3. **2D Helmholtz volume potential & exterior characterization (`ϕ_z ∈ Range(H_k^*) → z ∈ D`)**:
   `Elasticity.outgoingHelmholtzFundSol2D`, `Elasticity.helmholtzVolumePotential2D`, exterior `C²`
   and real-analytic regularity (`Elasticity.contDiffOn_helmholtzVolumePotential2D`,
   `Elasticity.analyticOnNhd_helmholtzVolumePotential2D`), homogeneous Helmholtz equation on
   `(closure D)ᶜ` (`Elasticity.helmholtz_helmholtzVolumePotential2D`), Sommerfeld/Rellich
   far-field decay (`Elasticity.tendsto_sqrt_norm_helmholtzVolumePotential2D_sub_fundSol`),
   exterior coincidence with the fundamental solution via Rellich's lemma and real-analytic
   continuation (`Elasticity.helmholtzVolumePotential2D_eq_fundSol_of_ae_eq`), logarithmic
   singularity blow-up versus uniform `L²` potential boundedness, and the full iff range theorem
   `Elasticity.planeWaveTest2D_mem_range_scalarHerglotzAdjoint_iff`.
4. **Concrete non-vacuity and sharpness witnesses**: positive interior witness at `0 ∈ B(0, 1)`,
   negative exterior witness at `(2, 0) ∉ B(0, 1)`, and sharpness witness at `k = 0`.

## Main declarations

- `Elasticity.planeWaveTest2D`, `Elasticity.scalarHerglotzAdjoint`,
  `Elasticity.integral_conj_scalarHerglotzAdjoint_mul`: 2D plane-wave test functions, formal
  Herglotz adjoint operator, and `L²` adjoint duality.
- `Elasticity.ballBesselAvg2D`, `Elasticity.scalarHerglotzAdjoint_indicator_ball`,
  `Elasticity.ballBesselAvg2D_ne_zero_of_le`,
  `Elasticity.planeWaveTest2D_mem_range_scalarHerglotzAdjoint_of_mem`: rotation-invariant disk
  average and interior range inclusion.
- `Elasticity.outgoingHelmholtzFundSol2D`, `Elasticity.helmholtzVolumePotential2D`,
  `Elasticity.contDiffOn_helmholtzVolumePotential2D`,
  `Elasticity.analyticOnNhd_helmholtzVolumePotential2D`,
  `Elasticity.helmholtz_helmholtzVolumePotential2D`,
  `Elasticity.tendsto_sqrt_norm_helmholtzVolumePotential2D_sub_fundSol`,
  `Elasticity.helmholtzVolumePotential2D_eq_fundSol_of_ae_eq`,
  `Elasticity.planeWaveTest2D_mem_range_scalarHerglotzAdjoint_iff`: 2D outgoing Helmholtz volume
  potential, exterior Rellich/analytic continuation, and the Kirsch–Grinberg iff range theorem.
- `Elasticity.planeWaveTest2D_mem_range_ball_zero_witness`,
  `Elasticity.planeWaveTest2D_not_mem_range_ball_two_witness`,
  `Elasticity.planeWaveTest2D_zero_waveNumber_witness`: non-vacuity and sharpness witnesses.
-/

@[expose] public section
namespace Elasticity
open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Real RealInnerProductSpace Topology
/-! ### 2D Herglotz Adjoint Operator and Plane-Wave Test Function -/
section AdjointAndPlaneWave
/-- Plane-wave test function `ϕ_z(θ) = exp(-i k ⟨d(θ), z⟩)` on `ℝ` for wavenumber `k ∈ ℝ` and
source point `z ∈ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planeWaveTest2D (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, z⟫_ℝ : ℂ))

/-- Definitional unfolding of `planeWaveTest2D`. -/
lemma planeWaveTest2D_def (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    planeWaveTest2D k z θ =
      Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, z⟫_ℝ : ℂ)) := rfl

/-- Unit modulus `‖planeWaveTest2D k z θ‖ = 1` for every `k`, `z`, and `θ`. -/
@[simp, grind =] lemma norm_planeWaveTest2D (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ‖planeWaveTest2D k z θ‖ = 1 := by
  rw [planeWaveTest2D_def,
    show -Complex.I * (k : ℂ) * (⟪unitCircleDir θ, z⟫_ℝ : ℂ) =
      ((-(k * ⟪unitCircleDir θ, z⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- At the origin `z = 0`, `planeWaveTest2D k 0 θ = 1`. -/
@[simp, grind =] lemma planeWaveTest2D_zero_pt (k : ℝ) (θ : ℝ) : planeWaveTest2D k 0 θ = 1 := by
  simp [planeWaveTest2D_def]

/-- At wavenumber `k = 0`, `planeWaveTest2D 0 z θ = 1`. -/
@[simp, grind =] lemma planeWaveTest2D_zero_waveNumber (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    planeWaveTest2D 0 z θ = 1 := by simp [planeWaveTest2D_def]

/-- Multiplicative translation law `ϕ_{z₁ + z₂}(θ) = ϕ_{z₁}(θ) ϕ_{z₂}(θ)`. -/
lemma planeWaveTest2D_add (k : ℝ) (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    planeWaveTest2D k (z₁ + z₂) θ = planeWaveTest2D k z₁ θ * planeWaveTest2D k z₂ θ := by
  rw [planeWaveTest2D_def, planeWaveTest2D_def, planeWaveTest2D_def, inner_add_right,
    Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Complex conjugation identity `star (planeWaveTest2D k z θ) = exp(i k ⟨d(θ), z⟩)`. -/
lemma star_planeWaveTest2D (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    star (planeWaveTest2D k z θ) =
      Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, z⟫_ℝ : ℂ)) := by
  rw [planeWaveTest2D_def, Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm]

/-- Continuity of `θ ↦ planeWaveTest2D k z θ` on `ℝ`. -/
lemma continuous_planeWaveTest2D (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    Continuous (planeWaveTest2D k z) :=
  Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (Continuous.inner continuous_unitCircleDir continuous_const)))

/-- Formal `L²` adjoint `(H_k^* φ)(θ) = ∫_{y ∈ D} exp(-i k ⟨d(θ), y⟩) φ(y) dy` of the 2D scalar
Herglotz wave operator on a domain `D ⊆ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def scalarHerglotzAdjoint (k : ℝ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (θ : ℝ) : ℂ :=
  ∫ y in D, Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, y⟫_ℝ : ℂ)) * φ y

/-- Definitional unfolding of `scalarHerglotzAdjoint`. -/
lemma scalarHerglotzAdjoint_def (k : ℝ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (θ : ℝ) :
    scalarHerglotzAdjoint k D φ θ =
      ∫ y in D, Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, y⟫_ℝ : ℂ)) * φ y := rfl

/-- The Herglotz adjoint applied to the zero density vanishes identically. -/
@[simp, grind =] lemma scalarHerglotzAdjoint_zero (k : ℝ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (θ : ℝ) : scalarHerglotzAdjoint k D (0 : EuclideanSpace ℝ (Fin 2) → ℂ) θ = 0 := by
  simp [scalarHerglotzAdjoint_def]

/-- The Herglotz adjoint over the empty domain vanishes identically. -/
@[simp, grind =] lemma scalarHerglotzAdjoint_empty (k : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (θ : ℝ) : scalarHerglotzAdjoint k ∅ φ θ = 0 := by simp [scalarHerglotzAdjoint_def]

/-- Continuity of `θ ↦ scalarHerglotzAdjoint k D φ θ` whenever `IntegrableOn φ D volume`. -/
lemma continuous_scalarHerglotzAdjoint (k : ℝ) {D : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IntegrableOn φ D volume) :
    Continuous (scalarHerglotzAdjoint k D φ) := by
  refine continuous_of_dominated (bound := fun y ↦ ‖φ y‖) (fun θ ↦ ?_)
    (fun θ ↦ .of_forall fun y ↦ ?_) hφ.norm (.of_forall fun y ↦ ?_)
  · exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (Continuous.inner continuous_const continuous_id))).cexp.aestronglyMeasurable).mul
      hφ.aestronglyMeasurable
  · rw [norm_mul, show Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, y⟫_ℝ : ℂ)) =
      planeWaveTest2D k y θ from rfl, norm_planeWaveTest2D, one_mul]
  · exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (Continuous.inner continuous_unitCircleDir continuous_const)))).mul continuous_const

/-- `L²((0, 2π])` vs `L²(D)` adjoint pairing identity between `scalarHerglotzAdjoint` and
`scalarHerglotzWave`, proved via Fubini's theorem (`MeasureTheory.integral_integral_swap`). -/
theorem integral_conj_scalarHerglotzAdjoint_mul {k : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_fin : volume D < ⊤)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IntegrableOn φ D volume)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Ioc 0 (2 * Real.pi)) volume) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), star (scalarHerglotzAdjoint k D φ θ) * g θ =
      ∫ y in D, star (φ y) * scalarHerglotzWave k g y := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hfin : IsFiniteMeasure (volume.restrict D) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hfin_Ioc : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun θ y ↦
    star (φ y) * (Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir θ, y⟫_ℝ : ℂ)) * g θ)
  have hphase_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (k : ℂ) * (⟪unitCircleDir p.1, p.2⟫_ℝ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (Continuous.inner (continuous_unitCircleDir.comp continuous_fst) continuous_snd)))
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict D)) := by
    refine (hg.norm.mul_prod hφ.norm).mono' (hφ.aestronglyMeasurable.star.comp_snd.mul
      (hphase_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_fst))
      (.of_forall fun ⟨θ, y⟩ ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, norm_star,
      show Complex.I * (k : ℂ) * (⟪unitCircleDir θ, y⟫_ℝ : ℂ) =
        ((k * ⟪unitCircleDir θ, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm ‖φ y‖]
  have hconj_eq : ∀ θ : ℝ, star (scalarHerglotzAdjoint k D φ θ) * g θ = ∫ y in D, F θ y :=
    fun θ ↦ by
      rw [scalarHerglotzAdjoint_def, Complex.star_def, ← integral_conj, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [F]
      rw [← Complex.star_def, star_mul,
        show star (Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, y⟫_ℝ : ℂ))) =
          star (planeWaveTest2D k y θ) from rfl, star_planeWaveTest2D]; ring
  rw [intervalIntegral.integral_of_le h2pi]; simp_rw [hconj_eq]; rw [integral_integral_swap hF_int]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [F]
  rw [integral_const_mul, scalarHerglotzWave_def, intervalIntegral.integral_of_le h2pi]

end AdjointAndPlaneWave

/-! ### Rotation-Invariant Ball Average and Interior Range Characterization -/

section InteriorRange

/-- Rotation-invariant ball average `∫_{w ∈ B(0, r)} exp(-i k w_0) dw` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ballBesselAvg2D (k r : ℝ) : ℂ :=
  ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
    Complex.exp (-Complex.I * (k : ℂ) * (w 0 : ℂ))

/-- Definitional unfolding of `ballBesselAvg2D`. -/
lemma ballBesselAvg2D_def (k r : ℝ) :
    ballBesselAvg2D k r =
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        Complex.exp (-Complex.I * (k : ℂ) * (w 0 : ℂ)) := rfl

private noncomputable def planarRotToAxis (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun w := planarRealVecMk
    (Real.cos θ * w 0 + Real.sin θ * w 1)
    (-Real.sin θ * w 0 + Real.cos θ * w 1)
  invFun u := planarRealVecMk
    (Real.cos θ * u 0 - Real.sin θ * u 1)
    (Real.sin θ * u 0 + Real.cos θ * u 1)
  map_add' x y := euclideanRealFinTwo_ext (by simp; ring) (by simp; ring)
  map_smul' c x := euclideanRealFinTwo_ext (by simp; ring) (by simp; ring)
  left_inv x := euclideanRealFinTwo_ext
    (by simp; linear_combination x 0 * Real.cos_sq_add_sin_sq θ)
    (by simp; linear_combination x 1 * Real.cos_sq_add_sin_sq θ)
  right_inv u := euclideanRealFinTwo_ext
    (by simp; linear_combination u 0 * Real.cos_sq_add_sin_sq θ)
    (by simp; linear_combination u 1 * Real.cos_sq_add_sin_sq θ)
  norm_map' x := by
    change ‖planarRealVecMk (Real.cos θ * x 0 + Real.sin θ * x 1)
      (-Real.sin θ * x 0 + Real.cos θ * x 1)‖ = ‖x‖
    have hsq : ‖planarRealVecMk (Real.cos θ * x 0 + Real.sin θ * x 1)
        (-Real.sin θ * x 0 + Real.cos θ * x 1)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_planarRealVecMk, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (planarRealVecMk (Real.cos θ * x 0 + Real.sin θ * x 1)
      (-Real.sin θ * x 0 + Real.cos θ * x 1)), norm_nonneg x]

private lemma planarRotToAxis_zero_apply (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planarRotToAxis θ w 0 = ⟪unitCircleDir θ, w⟫_ℝ := by
  rw [inner_unitCircleDir_eq]; rfl

/-- Exact disk evaluation of the 2D Herglotz adjoint on `Metric.ball z r`: translation `y = z + w`
and orthogonal rotational invariance factor `scalarHerglotzAdjoint k (Metric.ball z r) (fun _ ↦ 1)`
into `ballBesselAvg2D k r * planeWaveTest2D k z θ`. -/
theorem scalarHerglotzAdjoint_indicator_ball (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (θ : ℝ) :
    scalarHerglotzAdjoint k (Metric.ball z r) (fun _ ↦ 1) θ =
      ballBesselAvg2D k r * planeWaveTest2D k z θ := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
  have htrans : (∫ y in Metric.ball z r,
      Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, y⟫_ℝ : ℂ)) * 1) =
      ∫ w in B, Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, z + w⟫_ℝ : ℂ)) * 1 := by
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 2))) z
    have hpre : (fun w : EuclideanSpace ℝ (Fin 2) ↦ z + w) ⁻¹' Metric.ball z r = B := by
      ext w; simp [B, Metric.mem_ball, dist_eq_norm]
    rw [← hpre]
    exact (hmp.setIntegral_preimage_emb (Homeomorph.addLeft z).measurableEmbedding
      (fun y ↦ Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, y⟫_ℝ : ℂ)) * 1)
      (Metric.ball z r)).symm
  have hfactor : (∫ w in B,
      Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, z + w⟫_ℝ : ℂ)) * 1) =
      (∫ w in B, Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, w⟫_ℝ : ℂ))) *
        planeWaveTest2D k z θ := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
    rw [mul_one, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add,
      planeWaveTest2D_def, mul_comm]
  have hrot : (∫ w in B, Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, w⟫_ℝ : ℂ))) =
      ballBesselAvg2D k r := by
    have hmp := (planarRotToAxis θ).measurePreserving
    have hpre : (planarRotToAxis θ) ⁻¹' B = B := by ext w; simp [B, Metric.mem_ball, dist_eq_norm]
    simp_rw [← planarRotToAxis_zero_apply θ]
    rw [ballBesselAvg2D_def]
    change (∫ w in B, Complex.exp (-Complex.I * (k : ℂ) * (planarRotToAxis θ w 0 : ℂ))) =
      ∫ w in B, Complex.exp (-Complex.I * (k : ℂ) * (w 0 : ℂ))
    conv_lhs => rw [← hpre]
    exact hmp.setIntegral_preimage_emb (planarRotToAxis θ).toHomeomorph.measurableEmbedding
      (fun u ↦ Complex.exp (-Complex.I * (k : ℂ) * (u 0 : ℂ))) B
  rw [scalarHerglotzAdjoint_def, htrans, hfactor, hrot]

/-- For `0 < k` and `0 < r ≤ π / (3 * k)`, the real part of `ballBesselAvg2D k r` is strictly
positive, and in particular `ballBesselAvg2D k r ≠ 0`. -/
theorem ballBesselAvg2D_ne_zero_of_le {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hr_le : r ≤ Real.pi / (3 * k)) :
    0 < (ballBesselAvg2D k r).re ∧ ballBesselAvg2D k r ≠ 0 := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
  have hint : IntegrableOn (fun w : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * (k : ℂ) * (w 0 : ℂ))) B volume := by
    have hc : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-Complex.I * (k : ℂ) * (w 0 : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous)))
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)).mono_set
      Metric.ball_subset_closedBall
  have hre_point (w : EuclideanSpace ℝ (Fin 2)) :
      (Complex.exp (-Complex.I * (k : ℂ) * (w 0 : ℂ))).re = Real.cos (k * w 0) := by
    rw [show -Complex.I * (k : ℂ) * (w 0 : ℂ) = ((-(k * w 0) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hre_eq : (ballBesselAvg2D k r).re = ∫ w in B, Real.cos (k * w 0) := by
    rw [ballBesselAvg2D_def]
    have hcomm := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply, hre_point] at hcomm
    exact hcomm.symm
  have hcos_ge : ∀ w ∈ B, (1 / 2 : ℝ) ≤ (Complex.exp (-Complex.I * (k : ℂ) * (w 0 : ℂ))).re :=
    fun w hw ↦ by
      rw [hre_point]
      have hw_norm : ‖w‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hw
      have hw0_abs : |w 0| ≤ ‖w‖ := by
        have hsq : |w 0| ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
          nlinarith [sq_nonneg ‖w 1‖]
        nlinarith [abs_nonneg (w 0), norm_nonneg w]
      have habs : |k * w 0| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_pos hk]
        calc k * |w 0| ≤ k * ‖w‖ := mul_le_mul_of_nonneg_left hw0_abs hk.le
          _ ≤ k * r := mul_le_mul_of_nonneg_left hw_norm.le hk.le
          _ ≤ k * (Real.pi / (3 * k)) := mul_le_mul_of_nonneg_left hr_le hk.le
          _ = Real.pi / 3 := by field_simp [hk.ne']
      rw [← Real.cos_abs (k * w 0), ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs
  have hvol_pos : 0 < volume.real B := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne' measure_ball_lt_top.ne
  have hre_pos : 0 < (ballBesselAvg2D k r).re := by
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ)) B volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hint_re : IntegrableOn (fun w : EuclideanSpace ℝ (Fin 2) ↦
        (Complex.exp (-Complex.I * (k : ℂ) * (w 0 : ℂ))).re) B volume := hint.re
    have hmono := setIntegral_mono_on hconst_int hint_re measurableSet_ball hcos_ge
    rw [setIntegral_const, smul_eq_mul] at hmono
    rw [hre_eq]
    have hmono' : volume.real B * (1 / 2) ≤ ∫ w in B, Real.cos (k * w 0) := by
      simpa only [hre_point] using hmono
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hvol_pos]
  exact ⟨hre_pos, fun h0 ↦ by simp [h0] at hre_pos⟩

/-- **Interior Herglotz adjoint range inclusion (`z ∈ D → ϕ_z ∈ Range(H_k^*)`)**: if `0 < k`, `D`
is open, and `z ∈ D`, then there exists `φ : EuclideanSpace ℝ (Fin 2) → ℂ` supported in `D` with
`MemLp φ 2 (volume.restrict D)` and `scalarHerglotzAdjoint k D φ θ = planeWaveTest2D k z θ` for all
`θ : ℝ`. -/
theorem planeWaveTest2D_mem_range_scalarHerglotzAdjoint_of_mem {k : ℝ} (hk : 0 < k)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsOpen D) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ D) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℂ,
      Function.support φ ⊆ D ∧
      MemLp φ 2 (volume.restrict D) ∧
      ∀ θ : ℝ, scalarHerglotzAdjoint k D φ θ = planeWaveTest2D k z θ := by
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hD z hz
  let r : ℝ := min (δ / 2) (Real.pi / (3 * k))
  have hr_pos : 0 < r := lt_min (half_pos hδ) (div_pos Real.pi_pos (by positivity))
  have hr_sub : Metric.ball z r ⊆ D :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (half_lt_self hδ).le)).trans hball_sub
  let c : ℂ := ballBesselAvg2D k r
  have hc_ne : c ≠ 0 := (ballBesselAvg2D_ne_zero_of_le hk hr_pos (min_le_right _ _)).2
  let φ : EuclideanSpace ℝ (Fin 2) → ℂ := (Metric.ball z r).indicator (fun _ ↦ c⁻¹)
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro y hy
    rw [Function.mem_support] at hy
    by_contra hyD
    exact hy (Set.indicator_of_notMem (fun h ↦ hyD (hr_sub h)) _)
  · have hmeas_lt : (volume.restrict D) (Metric.ball z r) ≠ ⊤ :=
      ((Measure.restrict_apply_le D (Metric.ball z r)).trans_lt measure_ball_lt_top).ne
    have hball_meas : MeasurableSet (Metric.ball z r) := measurableSet_ball
    exact memLp_indicator_const 2 hball_meas.nullMeasurableSet c⁻¹ (Or.inr hmeas_lt)
  · intro θ
    rw [scalarHerglotzAdjoint_def]
    have heq_ind : (∫ y in D,
        Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, y⟫_ℝ : ℂ)) * φ y) =
        ∫ y in D, (Metric.ball z r).indicator
          (fun y ↦ Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, y⟫_ℝ : ℂ)) * 1 * c⁻¹)
          y := by
      refine setIntegral_congr_fun hD.measurableSet fun y _ ↦ ?_
      by_cases hyB : y ∈ Metric.ball z r <;> simp [φ, hyB]
    rw [heq_ind, setIntegral_indicator measurableSet_ball,
      inter_eq_self_of_subset_right hr_sub, integral_mul_const]
    have hadj := scalarHerglotzAdjoint_indicator_ball k z r θ
    rw [scalarHerglotzAdjoint_def] at hadj
    rw [hadj]
    change c * planeWaveTest2D k z θ * c⁻¹ = planeWaveTest2D k z θ
    rw [mul_right_comm, mul_inv_cancel₀ hc_ne, one_mul]

end InteriorRange

/-! ### 2D Helmholtz Volume Potential and Exterior Characterization -/

section VolumePotentialAndExterior

/-- Two-dimensional outgoing Helmholtz fundamental solution
`Φ_k(x, y) = (i / 4) H_0^{(1)}(k ‖x - y‖)` at wavenumber `k ∈ ℝ`. -/
noncomputable def outgoingHelmholtzFundSol2D (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖x - y‖)

/-- Definitional unfolding of `outgoingHelmholtzFundSol2D`. -/
lemma outgoingHelmholtzFundSol2D_def (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    outgoingHelmholtzFundSol2D k x y =
      (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖x - y‖) := rfl

/-- Bridge connecting `outgoingHelmholtzFundSol2D` to `outgoingHelmholtzMultipole 0 k`. -/
lemma outgoingHelmholtzFundSol2D_eq_multipole (k : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    outgoingHelmholtzFundSol2D k x y =
      (Complex.I / 4) * outgoingHelmholtzMultipole 0 k (x - y) := by
  simp [outgoingHelmholtzFundSol2D_def, outgoingHelmholtzMultipole_def]

/-- Two-dimensional Helmholtz volume potential
`(V_k φ)(x) = ∫_{y ∈ D} Φ_k(x, y) φ(y) dy` over a domain `D ⊆ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def helmholtzVolumePotential2D (k : ℝ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ y in D, outgoingHelmholtzFundSol2D k x y * φ y

/-- Definitional unfolding of `helmholtzVolumePotential2D`. -/
lemma helmholtzVolumePotential2D_def (k : ℝ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzVolumePotential2D k D φ x =
      ∫ y in D, outgoingHelmholtzFundSol2D k x y * φ y := rfl

private lemma contDiffAt_outgoingHelmholtzFundSol2D_prod {k : ℝ} (hk : 0 < k)
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hp : p.1 ≠ p.2) :
    ContDiffAt ℝ 4 (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      outgoingHelmholtzFundSol2D k q.1 q.2) p := by
  have hsub : ContDiffAt ℝ 4 (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      q.1 - q.2) p := (contDiff_fst.sub contDiff_snd).contDiffAt
  have hnorm : ContDiffAt ℝ 4 (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖q.1 - q.2‖) p :=
    (contDiffAt_norm ℝ (sub_ne_zero.mpr hp)).comp p hsub
  have hkr : 0 < k * ‖p.1 - p.2‖ := mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr hp))
  exact contDiffAt_const.mul (((Complex.contDiffAt_hankelH1Int 0 hkr).of_le (by simp)).comp p
    (contDiffAt_const.mul hnorm))

private lemma contDiffAt_outgoingHelmholtzFundSol2D_left {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    ContDiffAt ℝ 4 (fun z ↦ outgoingHelmholtzFundSol2D k z y) x := by
  have hsub : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - y) x :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have hnorm : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - y‖) x :=
    (contDiffAt_norm ℝ (sub_ne_zero.mpr hxy)).comp x hsub
  have hkr : 0 < k * ‖x - y‖ := mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  exact contDiffAt_const.mul (((Complex.contDiffAt_hankelH1Int 0 hkr).of_le (by simp)).comp x
    (contDiffAt_const.mul hnorm))

private lemma fderiv_comp_sub_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {x y : E}
    (hg : DifferentiableAt ℝ g (x - y)) :
    fderiv ℝ (fun z ↦ g (z - y)) x = fderiv ℝ g (x - y) := by
  have h1 : HasFDerivAt (fun z : E ↦ z - y) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const y
  exact (hg.hasFDerivAt.comp x h1).fderiv

private lemma planarScalarLaplacian_outgoingHelmholtzFundSol2D_add_sq_eq_zero {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    planarScalarLaplacian (fun z ↦ outgoingHelmholtzFundSol2D k z y) x +
      (k ^ 2 : ℂ) * outgoingHelmholtzFundSol2D k x y = 0 := by
  have hfun : (fun z ↦ outgoingHelmholtzFundSol2D k z y) =
      fun z ↦ (Complex.I / 4) * outgoingHelmholtzMultipole 0 k (z - y) :=
    funext fun z ↦ outgoingHelmholtzFundSol2D_eq_multipole k z y
  have hcd_mult : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ y →
      ContDiffAt ℝ 2 (outgoingHelmholtzMultipole 0 k) (z - y) := fun z hzy ↦
    (contDiffAt_outgoingHelmholtzMultipole 0 hk (sub_ne_zero.mpr hzy)).of_le (by norm_num)
  have hpart_eq (j : Fin 2) :
      EqOn (planarPartial j (fun z ↦ (Complex.I / 4) * outgoingHelmholtzMultipole 0 k (z - y)))
        (fun z ↦ (Complex.I / 4) * fderiv ℝ (outgoingHelmholtzMultipole 0 k) (z - y)
          (planarBasis j)) {z | z ≠ y} := fun z hzy ↦ by
    rw [planarPartial_const_mul, planarPartial_def,
      fderiv_comp_sub_const ((hcd_mult z hzy).differentiableAt (by norm_num))]
  have hopen_ne_y : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z ≠ y} :=
    (isClosed_eq continuous_id continuous_const).isOpen_compl
  have hbase := second_partials_outgoingHelmholtzMultipole_add_sq_eq_zero 0 hk (sub_ne_zero.mpr hxy)
  have hd_fderiv : ∀ j : Fin 2, DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ (outgoingHelmholtzMultipole 0 k) z (planarBasis j)) (x - y) := fun j ↦
    ((ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).differentiableAt.comp (x - y)
      (((hcd_mult x hxy).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
  have h00 : planarPartial 0 (planarPartial 0
      (fun z ↦ (Complex.I / 4) * outgoingHelmholtzMultipole 0 k (z - y))) x =
      (Complex.I / 4) * fderiv ℝ (fun z ↦ fderiv ℝ (outgoingHelmholtzMultipole 0 k) z
        (EuclideanSpace.single 0 1)) (x - y) (EuclideanSpace.single 0 1) := by
    rw [planarPartial_congr_nhds 0 ((hpart_eq 0).eventuallyEq_of_mem (hopen_ne_y.mem_nhds hxy)),
      planarPartial_const_mul, planarPartial_def, fderiv_comp_sub_const (hd_fderiv 0)]; rfl
  have h11 : planarPartial 1 (planarPartial 1
      (fun z ↦ (Complex.I / 4) * outgoingHelmholtzMultipole 0 k (z - y))) x =
      (Complex.I / 4) * fderiv ℝ (fun z ↦ fderiv ℝ (outgoingHelmholtzMultipole 0 k) z
        (EuclideanSpace.single 1 1)) (x - y) (EuclideanSpace.single 1 1) := by
    rw [planarPartial_congr_nhds 1 ((hpart_eq 1).eventuallyEq_of_mem (hopen_ne_y.mem_nhds hxy)),
      planarPartial_const_mul, planarPartial_def, fderiv_comp_sub_const (hd_fderiv 1)]; rfl
  rw [hfun, planarScalarLaplacian_def, h00, h11, outgoingHelmholtzFundSol2D_eq_multipole]
  linear_combination (Complex.I / 4) * hbase

private lemma integrableOn_of_memLp_bounded {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_bdd : Bornology.IsBounded D) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : MemLp φ 2 (volume.restrict D)) : IntegrableOn φ D volume := by
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD_bdd.measure_lt_top⟩
  exact hφ.integrable one_le_two

private lemma exterior_ball_disjoint_closure {D : Set (EuclideanSpace ℝ (Fin 2))}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ (closure D)ᶜ) :
    ∃ δ > 0, ∀ x ∈ Metric.closedBall x₀ δ, ∀ y ∈ closure D, x ≠ y := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x₀ hx₀
  refine ⟨r / 2, half_pos hr, fun x hx y hy hxy ↦ ?_⟩
  subst hxy
  exact hsub (Metric.closedBall_subset_ball (half_lt_self hr) hx) hy

private lemma ae_mem_closure_restrict {D : Set (EuclideanSpace ℝ (Fin 2))} :
    ∀ᵐ y ∂volume.restrict D, y ∈ closure D :=
  (Measure.absolutelyContinuous_of_le (Measure.restrict_mono subset_closure le_rfl))
    (ae_restrict_mem isClosed_closure.measurableSet)

private lemma integrable_mul_of_continuousOn_closure {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD_bdd : Bornology.IsBounded D) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : IntegrableOn φ D volume) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ContinuousOn f (closure D)) :
    Integrable (fun y ↦ f y * φ y) (volume.restrict D) := by
  have hK : IsCompact (closure D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hD_bdd.closure
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f (volume.restrict D) :=
    (hf.aestronglyMeasurable isClosed_closure.measurableSet).mono_set subset_closure
  refine (hφ.norm.const_mul (max M 0)).mono' (hmeas.mul hφ.aestronglyMeasurable) ?_
  filter_upwards [ae_mem_closure_restrict] with y hy
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right
    ((hM y hy).trans (le_max_left _ _)) (norm_nonneg _)

private lemma hasFDerivAt_setIntegral_of_smooth_kernel
    {G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ}
    (hG : ContDiffOn ℝ 2 G {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | q.1 ≠ q.2})
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IntegrableOn φ D volume)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ (closure D)ᶜ) :
    HasFDerivAt (fun x ↦ ∫ y in D, G (x, y) * φ y)
      (∫ y in D, ((fderiv ℝ G (x₀, y)).comp (ContinuousLinearMap.inl ℝ _ _)).smulRight (φ y)) x₀ ∧
      ∀ j : Fin 2, planarPartial j (fun x ↦ ∫ y in D, G (x, y) * φ y) x₀ =
        ∫ y in D, planarPartial j (fun z ↦ G (z, y)) x₀ * φ y := by
  let V2 := EuclideanSpace ℝ (Fin 2)
  let diagC : Set (V2 × V2) := {q | q.1 ≠ q.2}
  obtain ⟨δ, hδ, hne⟩ := exterior_ball_disjoint_closure hx₀
  let Kx := Metric.closedBall x₀ δ
  let Ky := closure D
  have hKx : IsCompact Kx := isCompact_closedBall x₀ δ
  have hKy : IsCompact Ky := Metric.isCompact_of_isClosed_isBounded isClosed_closure hD_bdd.closure
  have hopen_ne : IsOpen diagC := (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hfd_cont : ContinuousOn (fderiv ℝ G) diagC :=
    hG.continuousOn_fderiv_of_isOpen hopen_ne (by norm_num)
  let D1 : V2 × V2 → V2 →L[ℝ] ℂ := fun p ↦ (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ _ _)
  have hD1_cont : ContinuousOn D1 (Kx ×ˢ Ky) :=
    ((ContinuousLinearMap.compL ℝ V2 (V2 × V2) ℂ).flip
      (ContinuousLinearMap.inl ℝ _ _)).continuous.comp_continuousOn
      (hfd_cont.mono fun p hp ↦ hne p.1 hp.1 p.2 hp.2)
  obtain ⟨C₁, hC₁⟩ := (hKx.prod hKy).exists_bound_of_continuousOn hD1_cont
  let M₁ : ℝ := max C₁ 0
  have hF0_int : ∀ x ∈ Kx, Integrable (fun y ↦ φ y * G (x, y)) (volume.restrict D) := fun x hx ↦
    (integrable_mul_of_continuousOn_closure hD_bdd hφ
      (hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ hne x hx y hy)).congr (.of_forall fun y ↦ mul_comm _ _)
  have hF1_int : Integrable (fun y ↦ φ y • D1 (x₀, y)) (volume.restrict D) := by
    have hx₀_mem : x₀ ∈ Kx := Metric.mem_closedBall_self hδ.le
    have hc : ContinuousOn (fun y ↦ D1 (x₀, y)) Ky :=
      hD1_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx₀_mem, hy⟩
    have hmeas : AEStronglyMeasurable (fun y ↦ D1 (x₀, y)) (volume.restrict D) :=
      (hc.aestronglyMeasurable isClosed_closure.measurableSet).mono_set subset_closure
    refine (hφ.norm.const_mul M₁).mono' (hφ.aestronglyMeasurable.smul hmeas) ?_
    filter_upwards [ae_mem_closure_restrict] with y hy
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hC₁ (x₀, y) ⟨hx₀_mem, hy⟩).trans (le_max_left _ _)) (norm_nonneg _)
  have hGx_fd : ∀ {x y : V2}, (x, y) ∈ diagC → HasFDerivAt (fun z ↦ G (z, y)) (D1 (x, y)) x :=
    fun {x y} hp ↦ ((hG.differentiableOn (by norm_num) (x, y) hp).differentiableAt
      (hopen_ne.mem_nhds hp)).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict D) (s := Metric.ball x₀ δ)
    (F := fun x y ↦ φ y * G (x, y)) (F' := fun x y ↦ φ y • D1 (x, y))
    (bound := fun y ↦ M₁ * ‖φ y‖) (Metric.ball_mem_nhds x₀ hδ)
    (eventually_of_mem (Metric.ball_mem_nhds x₀ hδ) fun x hx ↦
      (hF0_int x (Metric.ball_subset_closedBall hx)).aestronglyMeasurable)
    (hF0_int x₀ (Metric.mem_closedBall_self hδ.le)) hF1_int.aestronglyMeasurable
    (by
      filter_upwards [ae_mem_closure_restrict] with y hy x hx
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hC₁ (x, y) ⟨Metric.ball_subset_closedBall hx, hy⟩).trans (le_max_left _ _))
        (norm_nonneg _))
    (hφ.norm.const_mul M₁)
    (by
      filter_upwards [ae_mem_closure_restrict] with y hy x hx
      exact (hGx_fd (hne x (Metric.ball_subset_closedBall hx) y hy)).const_smul (φ y))
  have hfun_eq : (fun x ↦ ∫ y in D, φ y * G (x, y)) = fun x ↦ ∫ y in D, G (x, y) * φ y :=
    funext fun x ↦ integral_congr_ae (.of_forall fun y ↦ mul_comm _ _)
  have hF1_eq : (fun y ↦ φ y • D1 (x₀, y)) =
      fun y ↦ ((fderiv ℝ G (x₀, y)).comp (ContinuousLinearMap.inl ℝ V2 V2)).smulRight (φ y) :=
    funext fun y ↦ by ext v; simp [D1, mul_comm]
  rw [hfun_eq] at hmain
  refine ⟨hF1_eq ▸ hmain, fun j ↦ ?_⟩
  rw [hmain.planarPartial j]
  let ev : (V2 →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (planarBasis j)
  calc ev (∫ y in D, φ y • D1 (x₀, y))
      = ∫ y in D, ev (φ y • D1 (x₀, y)) := (ev.integral_comp_comm hF1_int).symm
    _ = ∫ y in D, planarPartial j (fun z ↦ G (z, y)) x₀ * φ y := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_closure_restrict] with y hy
        rw [(hGx_fd (hne x₀ (Metric.mem_closedBall_self hδ.le) y hy)).planarPartial j]
        exact mul_comm (φ y) _

private lemma contDiffOn_planarPartial_prod {m : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ}
    (hG : ContDiffOn ℝ (m + 1) G
      {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | q.1 ≠ q.2})
    (j : Fin 2) :
    ContDiffOn ℝ m (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      planarPartial j (fun z ↦ G (z, p.2)) p.1)
      {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | q.1 ≠ q.2} := by
  let V2 := EuclideanSpace ℝ (Fin 2)
  have hopen_ne : IsOpen {q : V2 × V2 | q.1 ≠ q.2} :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have heq : EqOn (fun p : V2 × V2 ↦ planarPartial j (fun z ↦ G (z, p.2)) p.1)
      (fun p ↦ fderiv ℝ G p (ContinuousLinearMap.inl ℝ _ _ (planarBasis j)))
      {q | q.1 ≠ q.2} := fun p hp ↦ by
    have hGx : HasFDerivAt (fun z : V2 ↦ G (z, p.2))
        ((fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ V2 V2)) p.1 :=
      ((hG.differentiableOn (by norm_num) p hp).differentiableAt
        (hopen_ne.mem_nhds hp)).hasFDerivAt.comp p.1
        ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
    dsimp only; rw [hGx.planarPartial j]; rfl
  refine ContDiffOn.congr (fun p hp ↦ ?_) heq
  let L_ev : (V2 × V2 →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (ContinuousLinearMap.inl ℝ V2 V2 (planarBasis j))
  exact (L_ev.contDiff.contDiffAt.comp p
    ((hG.contDiffAt (hopen_ne.mem_nhds hp)).fderiv_right le_rfl)).contDiffWithinAt

/-- Exterior `C²` regularity of the 2D Helmholtz volume potential `helmholtzVolumePotential2D k D φ`
on `(closure D)ᶜ` for `0 < k`, bounded `D`, and `MemLp φ 2 (volume.restrict D)`. -/
theorem contDiffOn_helmholtzVolumePotential2D {k : ℝ} (hk : 0 < k)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : MemLp φ 2 (volume.restrict D)) :
    ContDiffOn ℝ 2 (helmholtzVolumePotential2D k D φ) (closure D)ᶜ := by
  let V2 := EuclideanSpace ℝ (Fin 2)
  let diagC : Set (V2 × V2) := {q | q.1 ≠ q.2}
  have hφ_int : IntegrableOn φ D volume := integrableOn_of_memLp_bounded hD_bdd hφ
  have hopen_ext : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  let G0 : V2 × V2 → ℂ := fun p ↦ outgoingHelmholtzFundSol2D k p.1 p.2
  have hG0_4 : ContDiffOn ℝ 4 G0 diagC := fun p hp ↦
    (contDiffAt_outgoingHelmholtzFundSol2D_prod hk hp).contDiffWithinAt
  have hG0 : ContDiffOn ℝ 2 G0 diagC := hG0_4.of_le (by norm_num)
  let G1 : Fin 2 → V2 × V2 → ℂ := fun j p ↦ planarPartial j (fun z ↦ G0 (z, p.2)) p.1
  have hG1_3 : ∀ j, ContDiffOn ℝ 3 (G1 j) diagC := fun j ↦ contDiffOn_planarPartial_prod hG0_4 j
  have hG1 : ∀ j, ContDiffOn ℝ 2 (G1 j) diagC := fun j ↦ (hG1_3 j).of_le (by norm_num)
  let G2 : Fin 2 → Fin 2 → V2 × V2 → ℂ := fun i j p ↦ planarPartial i (fun z ↦ G1 j (z, p.2)) p.1
  have hG2 : ∀ i j, ContDiffOn ℝ 2 (G2 i j) diagC := fun i j ↦
    contDiffOn_planarPartial_prod (hG1_3 j) i
  let L : Fin 2 → ℂ →L[ℝ] (V2 →L[ℝ] ℂ) :=
    fun j ↦ ContinuousLinearMap.smulRightL ℝ V2 ℂ (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hfderiv_decomp : ∀ (f : V2 → ℂ) (x : V2),
      fderiv ℝ f x = L 0 (planarPartial 0 f x) + L 1 (planarPartial 1 f x) := fun f x ↦ by
    ext v
    have hv : v = v 0 • planarBasis 0 + v 1 • planarBasis 1 :=
      euclideanRealFinTwo_ext (by simp) (by simp)
    conv_lhs => rw [hv]
    simp [L, planarPartial_def, map_add, map_smul, Complex.real_smul]; rfl
  have h1_cd1 : ∀ j : Fin 2, ContDiffOn ℝ 1 (fun x ↦ ∫ y in D, G1 j (x, y) * φ y) (closure D)ᶜ := by
    intro j
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hopen_ext]
    refine ⟨fun x hx ↦ (hasFDerivAt_setIntegral_of_smooth_kernel (hG1 j) hD_bdd hφ_int
      hx).1.differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
    rw [show (fderiv ℝ fun x ↦ ∫ y in D, G1 j (x, y) * φ y) =
        fun x ↦ L 0 (planarPartial 0 (fun z ↦ ∫ y in D, G1 j (z, y) * φ y) x) +
          L 1 (planarPartial 1 (fun z ↦ ∫ y in D, G1 j (z, y) * φ y) x) from
      funext (hfderiv_decomp _)]
    have hcont2 : ∀ i : Fin 2,
        ContinuousOn (planarPartial i (fun z ↦ ∫ y in D, G1 j (z, y) * φ y)) (closure D)ᶜ := by
      intro i
      have hraw : ContinuousOn (fun x ↦ ∫ y in D, G2 i j (x, y) * φ y) (closure D)ᶜ :=
        fun x hx ↦ (hasFDerivAt_setIntegral_of_smooth_kernel
          (hG2 i j) hD_bdd hφ_int hx).1.continuousAt.continuousWithinAt
      exact hraw.congr fun x hx ↦
        (hasFDerivAt_setIntegral_of_smooth_kernel (hG1 j) hD_bdd hφ_int hx).2 i
    exact contDiffOn_zero.mpr (((L 0).continuous.comp_continuousOn (hcont2 0)).add
      ((L 1).continuous.comp_continuousOn (hcont2 1)))
  rw [show helmholtzVolumePotential2D k D φ = fun x ↦ ∫ y in D, G0 (x, y) * φ y from rfl,
    show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen hopen_ext]
  refine ⟨fun x hx ↦ (hasFDerivAt_setIntegral_of_smooth_kernel hG0 hD_bdd hφ_int
    hx).1.differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [show (fderiv ℝ fun x ↦ ∫ y in D, G0 (x, y) * φ y) =
      fun x ↦ L 0 (planarPartial 0 (fun z ↦ ∫ y in D, G0 (z, y) * φ y) x) +
        L 1 (planarPartial 1 (fun z ↦ ∫ y in D, G0 (z, y) * φ y) x) from
    funext (hfderiv_decomp _)]
  have hpart_cd1 : ∀ j : Fin 2,
      ContDiffOn ℝ 1 (planarPartial j (fun z ↦ ∫ y in D, G0 (z, y) * φ y)) (closure D)ᶜ := fun j ↦
    (h1_cd1 j).congr fun x hx ↦
      (hasFDerivAt_setIntegral_of_smooth_kernel hG0 hD_bdd hφ_int hx).2 j
  exact ((L 0).contDiff.comp_contDiffOn (hpart_cd1 0)).add
    ((L 1).contDiff.comp_contDiffOn (hpart_cd1 1))

/-- Exterior Helmholtz PDE: for `0 < k`, bounded `D`, and `MemLp φ 2 (volume.restrict D)`, the
2D Helmholtz volume potential satisfies `Δ(V_k φ)(x) + k² (V_k φ)(x) = 0` at every
`x ∈ (closure D)ᶜ`. -/
theorem helmholtz_helmholtzVolumePotential2D {k : ℝ} (hk : 0 < k)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : MemLp φ 2 (volume.restrict D))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (closure D)ᶜ) :
    planarScalarLaplacian (helmholtzVolumePotential2D k D φ) x +
      (k ^ 2 : ℂ) * helmholtzVolumePotential2D k D φ x = 0 := by
  let V2 := EuclideanSpace ℝ (Fin 2)
  let diagC : Set (V2 × V2) := {q | q.1 ≠ q.2}
  have hφ_int : IntegrableOn φ D volume := integrableOn_of_memLp_bounded hD_bdd hφ
  obtain ⟨δ, hδ, hne⟩ := exterior_ball_disjoint_closure hx
  let G0 : V2 × V2 → ℂ := fun p ↦ outgoingHelmholtzFundSol2D k p.1 p.2
  have hG0_4 : ContDiffOn ℝ 4 G0 diagC := fun p hp ↦
    (contDiffAt_outgoingHelmholtzFundSol2D_prod hk hp).contDiffWithinAt
  have hG0 : ContDiffOn ℝ 2 G0 diagC := hG0_4.of_le (by norm_num)
  let G1 : Fin 2 → V2 × V2 → ℂ := fun j p ↦ planarPartial j (fun z ↦ G0 (z, p.2)) p.1
  have hG1_3 : ∀ j, ContDiffOn ℝ 3 (G1 j) diagC := fun j ↦ contDiffOn_planarPartial_prod hG0_4 j
  have hG1 : ∀ j, ContDiffOn ℝ 2 (G1 j) diagC := fun j ↦ (hG1_3 j).of_le (by norm_num)
  let G2 : Fin 2 → Fin 2 → V2 × V2 → ℂ := fun i j p ↦ planarPartial i (fun z ↦ G1 j (z, p.2)) p.1
  have hG2 : ∀ i j, ContDiffOn ℝ 2 (G2 i j) diagC := fun i j ↦
    contDiffOn_planarPartial_prod (hG1_3 j) i
  have h2nd : ∀ i j : Fin 2,
      planarPartial i (planarPartial j (helmholtzVolumePotential2D k D φ)) x =
        ∫ y in D, G2 i j (x, y) * φ y := fun i j ↦ by
    have heq1 : EqOn (planarPartial j (helmholtzVolumePotential2D k D φ))
        (fun z ↦ ∫ y in D, G1 j (z, y) * φ y) (closure D)ᶜ := fun z hz ↦
      (hasFDerivAt_setIntegral_of_smooth_kernel hG0 hD_bdd hφ_int hz).2 j
    rw [planarPartial_congr_nhds i (heq1.eventuallyEq_of_mem
      (isClosed_closure.isOpen_compl.mem_nhds hx))]
    exact (hasFDerivAt_setIntegral_of_smooth_kernel (hG1 j) hD_bdd hφ_int hx).2 i
  have hint_term (i j : Fin 2) : Integrable (fun y ↦ G2 i j (x, y) * φ y) (volume.restrict D) :=
    integrable_mul_of_continuousOn_closure hD_bdd hφ_int
      ((hG2 i j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ hne x (Metric.mem_closedBall_self hδ.le) y hy)
  have hint_0 : Integrable (fun y ↦ (k ^ 2 : ℂ) * G0 (x, y) * φ y) (volume.restrict D) :=
    integrable_mul_of_continuousOn_closure hD_bdd hφ_int
      (continuousOn_const.mul (hG0.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ hne x (Metric.mem_closedBall_self hδ.le) y hy))
  have hsum12 : (∫ y in D, G2 0 0 (x, y) * φ y) + (∫ y in D, G2 1 1 (x, y) * φ y) =
      ∫ y in D, (G2 0 0 (x, y) * φ y + G2 1 1 (x, y) * φ y) :=
    (integral_add (hint_term 0 0) (hint_term 1 1)).symm
  have hsum120 : (∫ y in D, (G2 0 0 (x, y) * φ y + G2 1 1 (x, y) * φ y)) +
      (∫ y in D, (k ^ 2 : ℂ) * G0 (x, y) * φ y) =
      ∫ y in D, ((G2 0 0 (x, y) * φ y + G2 1 1 (x, y) * φ y) +
        (k ^ 2 : ℂ) * G0 (x, y) * φ y) :=
    (integral_add ((hint_term 0 0).add (hint_term 1 1)) hint_0).symm
  rw [planarScalarLaplacian_def, h2nd 0 0, h2nd 1 1, helmholtzVolumePotential2D_def,
    ← integral_const_mul]
  change (∫ y in D, G2 0 0 (x, y) * φ y) + (∫ y in D, G2 1 1 (x, y) * φ y) +
    ∫ y in D, (k ^ 2 : ℂ) * (G0 (x, y) * φ y) = 0
  simp_rw [← mul_assoc]
  rw [hsum12, hsum120]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_mem_closure_restrict] with y hy
  have hpde : G2 0 0 (x, y) + G2 1 1 (x, y) + (k ^ 2 : ℂ) * G0 (x, y) = 0 := by
    simpa [G2, G1, G0, planarScalarLaplacian_def] using
      planarScalarLaplacian_outgoingHelmholtzFundSol2D_add_sq_eq_zero hk
        (hne x (Metric.mem_closedBall_self hδ.le) y hy)
  calc G2 0 0 (x, y) * φ y + G2 1 1 (x, y) * φ y + (k ^ 2 : ℂ) * G0 (x, y) * φ y
      = (G2 0 0 (x, y) + G2 1 1 (x, y) + (k ^ 2 : ℂ) * G0 (x, y)) * φ y := by ring
    _ = 0 * φ y := by rw [hpde]
    _ = 0 := zero_mul _

/-- Exterior real-analyticity of `helmholtzVolumePotential2D k D φ` on `(closure D)ᶜ` via
Petrowsky interior real-analyticity for weak 2D Helmholtz solutions. -/
theorem analyticOnNhd_helmholtzVolumePotential2D {k : ℝ} (hk : 0 < k)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : MemLp φ 2 (volume.restrict D)) :
    AnalyticOnNhd ℝ (helmholtzVolumePotential2D k D φ) (closure D)ᶜ := by
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(closure D)ᶜ, isClosed_closure.isOpen_compl⟩
  have hcd := contDiffOn_helmholtzVolumePotential2D hk hD_bdd hφ
  have hweak : IsWeakHelmholtzOn (k ^ 2) Ω (helmholtzVolumePotential2D k D φ) := by
    refine IsWeakHelmholtzOn.of_contDiffOn hcd fun x hx ↦ ?_
    rw [laplacian_eq_planarScalarLaplacian (hcd.contDiffAt (Ω.isOpen.mem_nhds hx)),
      Complex.real_smul, Complex.ofReal_pow]
    exact helmholtz_helmholtzVolumePotential2D hk hD_bdd hφ hx
  exact hweak.analyticOnNhd hcd.continuousOn

private lemma eq_of_ae_eq_Ioc_of_continuous {f₁ f₂ : ℝ → ℂ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (hae : f₁ =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] f₂)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) : f₁ θ = f₂ θ := by
  have hsub : Ioo (0 : ℝ) (2 * Real.pi) ⊆ Ioc 0 (2 * Real.pi) := Ioo_subset_Ioc_self
  have hae' : f₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))] f₂ :=
    ae_restrict_of_ae_restrict_of_subset hsub hae
  have heq_open := Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo hf₁.continuousOn hf₂.continuousOn
  have hclos : closure (Ioo (0 : ℝ) (2 * Real.pi)) = Icc 0 (2 * Real.pi) :=
    closure_Ioo (by positivity : (0 : ℝ) ≠ 2 * Real.pi)
  have hmem_clos : θ ∈ closure (Ioo (0 : ℝ) (2 * Real.pi)) := by rwa [hclos]
  exact Set.EqOn.closure heq_open hf₁ hf₂ hmem_clos

private lemma eq_forall_of_ae_eq_Ioc_of_periodic {f₁ f₂ : ℝ → ℂ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (hp₁ : Function.Periodic f₁ (2 * Real.pi))
    (hp₂ : Function.Periodic f₂ (2 * Real.pi))
    (hae : f₁ =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] f₂) (θ : ℝ) : f₁ θ = f₂ θ := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  let t : ℝ := θ / (2 * Real.pi)
  let m : ℤ := ⌊t⌋
  let θ₀ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
  have hθ₀_mem : θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have hfr0 : 0 ≤ Int.fract t := Int.fract_nonneg t
    have hfr1 : Int.fract t ≤ 1 := (Int.fract_lt_one t).le
    have hθ₀_eq : θ₀ = Int.fract t * (2 * Real.pi) := by
      dsimp only [θ₀, Int.fract, m, t]
      rw [sub_mul, div_mul_cancel₀ θ h2pi.ne']
    rw [hθ₀_eq]
    exact ⟨mul_nonneg hfr0 h2pi.le, mul_le_of_le_one_left h2pi.le hfr1⟩
  have h1 : f₁ θ = f₁ θ₀ := by
    have h := hp₁.int_mul m θ₀
    rwa [show θ₀ + (m : ℝ) * (2 * Real.pi) = θ by dsimp only [θ₀]; ring] at h
  have h2 : f₂ θ = f₂ θ₀ := by
    have h := hp₂.int_mul m θ₀
    rwa [show θ₀ + (m : ℝ) * (2 * Real.pi) = θ by dsimp only [θ₀]; ring] at h
  rw [h1, h2]
  exact eq_of_ae_eq_Ioc_of_continuous hf₁ hf₂ hae θ₀ hθ₀_mem

/-- **Far-field Sommerfeld/Rellich decay of `V_k φ - Φ_k(·, z)`**: if `0 < k`, `D` is bounded,
`MemLp φ 2 (volume.restrict D)`, and `(H_k^* φ)(θ) = ϕ_z(θ)` almost everywhere on `(0, 2π]`,
then `√‖x‖ * ‖helmholtzVolumePotential2D k D φ x - outgoingHelmholtzFundSol2D k x z‖ → 0`
along `Filter.cocompact (EuclideanSpace ℝ (Fin 2))`. -/
theorem tendsto_sqrt_norm_helmholtzVolumePotential2D_sub_fundSol {k : ℝ} (hk : 0 < k)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_bdd : Bornology.IsBounded D)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : MemLp φ 2 (volume.restrict D))
    {z : EuclideanSpace ℝ (Fin 2)}
    (hadj : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
      scalarHerglotzAdjoint k D φ θ = planeWaveTest2D k z θ) :
    Tendsto (fun x ↦ Real.sqrt ‖x‖ *
      ‖helmholtzVolumePotential2D k D φ x - outgoingHelmholtzFundSol2D k x z‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  let V2 := EuclideanSpace ℝ (Fin 2)
  have hφ_int : IntegrableOn φ D volume := integrableOn_of_memLp_bounded hD_bdd hφ
  have hadj_all : ∀ θ : ℝ, scalarHerglotzAdjoint k D φ θ = planeWaveTest2D k z θ :=
    eq_forall_of_ae_eq_Ioc_of_periodic (continuous_scalarHerglotzAdjoint k hφ_int)
      (continuous_planeWaveTest2D k z)
      (fun θ ↦ by simp [scalarHerglotzAdjoint_def, unitCircleDir_periodic θ])
      (fun θ ↦ by simp [planeWaveTest2D_def, unitCircleDir_periodic θ]) hadj
  obtain ⟨r₀, hr₀⟩ := (hD_bdd.union Bornology.isBounded_singleton).subset_closedBall (0 : V2)
  let rMax : ℝ := max r₀ 1
  have hrMax : 0 ≤ rMax := by positivity
  have hD_rm : ∀ y ∈ closure D, ‖y‖ ≤ rMax := fun y hy ↦ by
    have hsub_cb : closure D ⊆ Metric.closedBall 0 rMax :=
      closure_minimal (fun w hw ↦ Metric.closedBall_subset_closedBall (le_max_left _ _)
        (hr₀ (Or.inl hw))) isClosed_closedBall
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub_cb hy
  have hz_rm : ‖z‖ ≤ rMax := by
    have := hr₀ (Or.inr (mem_singleton z)); rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨R₀_raw, _, C, _, hff⟩ :=
    Complex.exists_norm_quarter_I_mul_hankelH2Int_zero_norm_sub_le hk hrMax
  let R₀ : ℝ := max R₀_raw (rMax + 1)
  let α : ℝ → ℂ := fun R ↦
    ((1 + Complex.I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
      Complex.exp (Complex.I * ((k * R : ℝ) : ℂ))
  have hker_bd : ∀ (R θ : ℝ) (y : V2), R₀ ≤ R → ‖y‖ ≤ rMax →
      ‖outgoingHelmholtzFundSol2D k (R • unitCircleDir θ) y - α R * planeWaveTest2D k y θ‖ ≤
        C * R ^ (-(3 / 2 : ℝ)) := by
    intro R θ y hR hy
    have hconj : outgoingHelmholtzFundSol2D k (R • unitCircleDir θ) y -
        α R * planeWaveTest2D k y θ =
        -star ((Complex.I / 4) * Complex.hankelH2Int 0 (k * ‖R • unitCircleDir θ - y‖) -
          ((-1 + Complex.I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) *
            Complex.exp (-Complex.I * ((k * R : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((k * ⟪unitCircleDir θ, y⟫_ℝ : ℝ) : ℂ))) := by
      have hI4 : star (Complex.I / 4 : ℂ) = -(Complex.I / 4) := by simp [neg_div]
      have hc1 : star ((-1 + Complex.I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ))) =
          -(1 + Complex.I) / (4 * (Real.sqrt (k * Real.pi * R) : ℂ)) := by simp; ring
      have he1 : star (Complex.exp (-Complex.I * ((k * R : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((k * R : ℝ) : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      have he2 : star (Complex.exp (Complex.I * ((k * ⟪unitCircleDir θ, y⟫_ℝ : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * (k : ℂ) * (⟪unitCircleDir θ, y⟫_ℝ : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm, mul_assoc]
      rw [star_sub, star_mul, star_mul, star_mul, Complex.star_hankelH2Int,
        outgoingHelmholtzFundSol2D_def, planeWaveTest2D_def, hI4, hc1, he1, he2]
      dsimp only [α]; ring
    rw [hconj, norm_neg, norm_star]
    exact hff R ((le_max_left _ _).trans hR) (unitCircleDir θ) y (norm_unitCircleDir θ) hy
  let Iφ : ℝ := ∫ y in D, ‖φ y‖
  let Ctot : ℝ := C * (Iφ + 1)
  have hmain_bd : ∀ x : V2, R₀ ≤ ‖x‖ →
      Real.sqrt ‖x‖ * ‖helmholtzVolumePotential2D k D φ x - outgoingHelmholtzFundSol2D k x z‖ ≤
        Ctot * ‖x‖⁻¹ := by
    intro x hxR
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by linarith [le_max_right R₀_raw (rMax + 1)]) hxR
    obtain ⟨θ, hθ⟩ := exists_polarPt x
    have hx_eq : x = ‖x‖ • unitCircleDir θ := by
      conv_lhs => rw [← hθ]
      exact euclideanRealFinTwo_ext (by simp) (by simp)
    have hα_int : α ‖x‖ * planeWaveTest2D k z θ =
        ∫ y in D, (α ‖x‖ * planeWaveTest2D k y θ) * φ y := by
      rw [← hadj_all θ, scalarHerglotzAdjoint_def, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only; rw [planeWaveTest2D_def]; ring
    have hx_ne_clos : ∀ y ∈ closure D, x ≠ y := fun y hy hxy ↦ by
      subst hxy; linarith [le_max_right R₀_raw (rMax + 1), hD_rm x hy]
    have hint1 : Integrable (fun y ↦ outgoingHelmholtzFundSol2D k x y * φ y)
        (volume.restrict D) :=
      integrable_mul_of_continuousOn_closure hD_bdd hφ_int fun y hy ↦
        ((contDiffAt_outgoingHelmholtzFundSol2D_prod hk (hx_ne_clos y hy)).continuousAt.comp
          (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    have hint2 : Integrable (fun y ↦ (α ‖x‖ * planeWaveTest2D k y θ) * φ y)
        (volume.restrict D) := by
      have hc : Continuous (fun y : V2 ↦ α ‖x‖ * planeWaveTest2D k y θ) :=
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (Continuous.inner continuous_const continuous_id))))
      refine (hφ_int.norm.const_mul ‖α ‖x‖‖).mono'
        (hc.aestronglyMeasurable.mul hφ.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
      rw [norm_mul, norm_mul, norm_planeWaveTest2D, mul_one]
    have hsub_int : ‖helmholtzVolumePotential2D k D φ x - α ‖x‖ * planeWaveTest2D k z θ‖ ≤
        (C * Iφ) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
      rw [helmholtzVolumePotential2D_def, hα_int, ← integral_sub hint1 hint2]
      calc ‖∫ y in D, (outgoingHelmholtzFundSol2D k x y * φ y -
              (α ‖x‖ * planeWaveTest2D k y θ) * φ y)‖
          ≤ ∫ y in D, ‖outgoingHelmholtzFundSol2D k x y * φ y -
              (α ‖x‖ * planeWaveTest2D k y θ) * φ y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in D, (C * ‖x‖ ^ (-(3 / 2 : ℝ))) * ‖φ y‖ := by
              refine integral_mono_ae (hint1.sub hint2).norm (hφ_int.norm.const_mul _) ?_
              filter_upwards [ae_mem_closure_restrict] with y hy
              rw [← sub_mul, norm_mul,
                show outgoingHelmholtzFundSol2D k x y =
                  outgoingHelmholtzFundSol2D k (‖x‖ • unitCircleDir θ) y by rw [← hx_eq]]
              exact mul_le_mul_of_nonneg_right
                (hker_bd ‖x‖ θ y hxR (hD_rm y hy)) (norm_nonneg _)
        _ = (C * Iφ) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by rw [integral_const_mul]; dsimp only [Iφ]; ring
    have hz_term : ‖α ‖x‖ * planeWaveTest2D k z θ - outgoingHelmholtzFundSol2D k x z‖ ≤
        C * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
      rw [norm_sub_rev,
        show outgoingHelmholtzFundSol2D k x z =
          outgoingHelmholtzFundSol2D k (‖x‖ • unitCircleDir θ) z by rw [← hx_eq]]
      exact hker_bd ‖x‖ θ z hxR hz_rm
    have htri : ‖helmholtzVolumePotential2D k D φ x - outgoingHelmholtzFundSol2D k x z‖ ≤
        Ctot * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (helmholtzVolumePotential2D k D φ x)
        (α ‖x‖ * planeWaveTest2D k z θ) (outgoingHelmholtzFundSol2D k x z)
      calc ‖helmholtzVolumePotential2D k D φ x - outgoingHelmholtzFundSol2D k x z‖
          ≤ (C * Iφ) * ‖x‖ ^ (-(3 / 2 : ℝ)) + C * ‖x‖ ^ (-(3 / 2 : ℝ)) := by linarith
        _ = Ctot * ‖x‖ ^ (-(3 / 2 : ℝ)) := by dsimp only [Ctot]; ring
    have hpow : Real.sqrt ‖x‖ * ‖x‖ ^ (-(3 / 2 : ℝ)) = ‖x‖⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos,
        show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    calc Real.sqrt ‖x‖ * ‖helmholtzVolumePotential2D k D φ x - outgoingHelmholtzFundSol2D k x z‖
        ≤ Real.sqrt ‖x‖ * (Ctot * ‖x‖ ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
      _ = Ctot * (Real.sqrt ‖x‖ * ‖x‖ ^ (-(3 / 2 : ℝ))) := by ring
      _ = Ctot * ‖x‖⁻¹ := by rw [hpow]
  rw [Metric.tendsto_nhds]; intro ε hε
  change {x | dist (Real.sqrt ‖x‖ *
    ‖helmholtzVolumePotential2D k D φ x - outgoingHelmholtzFundSol2D k x z‖) 0 < ε} ∈ cocompact V2
  rw [Filter.mem_cocompact]
  let R₁ : ℝ := max R₀ (Ctot / ε + 1)
  refine ⟨Metric.closedBall 0 R₁, isCompact_closedBall 0 R₁, fun x hx ↦ ?_⟩
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hxR₀ : R₀ ≤ ‖x‖ := (le_max_left _ _).trans hx.le
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by linarith [le_max_right R₀_raw (rMax + 1)]) hxR₀
  have hinv_lt : Ctot * ‖x‖⁻¹ < ε := by
    have hx_gt : Ctot / ε < ‖x‖ := lt_of_le_of_lt (by linarith [le_max_right R₀ (Ctot / ε + 1)]) hx
    rw [← div_eq_mul_inv, div_lt_iff₀ hx_pos]; have := (div_lt_iff₀ hε).mp hx_gt; linarith
  change dist (Real.sqrt ‖x‖ *
    ‖helmholtzVolumePotential2D k D φ x - outgoingHelmholtzFundSol2D k x z‖) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (hmain_bd x hxR₀).trans_lt hinv_lt

private lemma isConnected_polar_annulus {c : EuclideanSpace ℝ (Fin 2)} {S : Set ℝ}
    (hS_conv : Convex ℝ S) (hS_pos : S ⊆ Ioi 0) {r₀ : ℝ} (hr₀ : r₀ ∈ S) :
    IsConnected {x : EuclideanSpace ℝ (Fin 2) | ‖x - c‖ ∈ S} := by
  let V2 := EuclideanSpace ℝ (Fin 2)
  let B' := {x : V2 | ‖x - c‖ ∈ S}
  let p₀ := c + polarPt r₀ 0
  have hp₀_norm : ‖polarPt r₀ 0‖ = r₀ := norm_polarPt (hS_pos hr₀).le 0
  have hp₀_mem : p₀ ∈ B' := by
    change ‖p₀ - c‖ ∈ S; simpa [p₀, add_sub_cancel_left, hp₀_norm] using hr₀
  have hpath : IsPathConnected B' := by
    refine ⟨p₀, hp₀_mem, fun x hx ↦ ?_⟩
    let ρ : ℝ := ‖x - c‖
    have hρ_mem : ρ ∈ S := hx
    have hρ_pos : 0 < ρ := hS_pos hρ_mem
    obtain ⟨θ, hθ⟩ := exists_polarPt (x - c)
    let γ : ℝ → V2 := fun t ↦ if t ≤ 1 / 2 then c + polarPt ((1 - 2 * t) * r₀ + 2 * t * ρ) 0
      else c + polarPt ρ ((2 * t - 1) * θ)
    have hγ_cont : Continuous γ := by
      refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun t ht ↦ ?_
      · exact continuous_const.add (continuous_polarPt.comp
          ((((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const).add
            ((continuous_const.mul continuous_id).mul continuous_const)).prodMk continuous_const))
      · exact continuous_const.add (continuous_polarPt.comp
          (continuous_const.prodMk (((continuous_const.mul continuous_id).sub continuous_const).mul
            continuous_const)))
      · simp [ht]
    have hγ0 : γ 0 = p₀ := by dsimp only [γ, p₀]; rw [ite_eq_left_iff.mpr (by norm_num)]; norm_num
    have hγ1 : γ 1 = x := by
      dsimp only [γ, ρ]; rw [ite_eq_right_iff.mpr (by norm_num)]; norm_num [hθ]
    refine ⟨⟨⟨fun t : unitInterval ↦ γ t, hγ_cont.comp continuous_subtype_val⟩, hγ0, hγ1⟩,
      fun t ↦ ?_⟩
    let s : ℝ := (t : ℝ)
    change ‖γ s - c‖ ∈ S; dsimp only [γ]; split_ifs with hle
    · let R' : ℝ := (1 - 2 * s) * r₀ + 2 * s * ρ
      have hR'_mem : R' ∈ S := by
        simpa [R', smul_eq_mul] using
          hS_conv hr₀ hρ_mem (by linarith : 0 ≤ 1 - 2 * s) (mul_nonneg zero_le_two t.2.1) (by ring)
      rw [add_sub_cancel_left, norm_polarPt (hS_pos hR'_mem).le 0]; exact hR'_mem
    · rw [add_sub_cancel_left, norm_polarPt hρ_pos.le ((2 * s - 1) * θ)]; exact hρ_mem
  exact hpath.isConnected

private lemma isConnected_punctured_ball {z : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball z r \ {z}) := by
  have heq : Metric.ball z r \ {z} = {x : EuclideanSpace ℝ (Fin 2) | ‖x - z‖ ∈ Ioo 0 r} := by
    ext x; simp [Metric.mem_ball, dist_eq_norm, sub_eq_zero, and_comm]
  rw [heq]; exact isConnected_polar_annulus (convex_Ioo 0 r) Ioo_subset_Ioi_self
    ⟨half_pos hr, half_lt_self hr⟩

private lemma isConnected_sdiff_singleton_of_isOpen {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (z : EuclideanSpace ℝ (Fin 2)) :
    IsConnected (U \ {z}) := by
  let V2 := EuclideanSpace ℝ (Fin 2)
  by_cases hz : z ∈ U
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z hz
    let B' := Metric.ball z r \ {z}
    have hB'_sub : B' ⊆ U \ {z} := Set.sdiff_subset_sdiff_left hball
    have hB'_conn : IsConnected B' := isConnected_punctured_ball hr
    refine ⟨hB'_conn.nonempty.mono hB'_sub, fun A B hA hB hAB hAU hBU ↦ ?_⟩
    by_contra hno; rw [not_nonempty_iff_eq_empty] at hno
    have hB'_disj : B' ∩ (A ∩ B) = ∅ := eq_empty_of_subset_empty fun w hw ↦ by
      have : w ∈ (U \ {z}) ∩ (A ∩ B) := ⟨hB'_sub hw.1, hw.2⟩; rwa [hno] at this
    have hstep : ∀ {X Y : Set V2}, IsOpen X → IsOpen Y → U \ {z} ⊆ X ∪ Y →
        ((U \ {z}) ∩ X).Nonempty → ((U \ {z}) ∩ Y).Nonempty →
        (U \ {z}) ∩ (X ∩ Y) = ∅ → B' ∩ X = ∅ → False := by
      intro X Y hX hY hXY hXU hYU hXY_empty hB'X
      have hcov : U ⊆ (X \ {z}) ∪ (Y ∪ Metric.ball z r) := fun w hw ↦ by
        by_cases hwz : w = z
        · subst hwz; exact Or.inr (Or.inr (Metric.mem_ball_self hr))
        · rcases hXY ⟨hw, hwz⟩ with hwX | hwY
          · exact Or.inl ⟨hwX, hwz⟩
          · exact Or.inr (Or.inl hwY)
      obtain ⟨w₀, hw₀Uz, hw₀X⟩ := hXU
      obtain ⟨w, hwU, hwX', hwY'⟩ := hU_conn.isPreconnected (X \ {z}) (Y ∪ Metric.ball z r)
        (hX.sdiff isClosed_singleton) (hY.union Metric.isOpen_ball) hcov
        ⟨w₀, hw₀Uz.1, hw₀X, hw₀Uz.2⟩ ⟨z, hz, Or.inr (Metric.mem_ball_self hr)⟩
      have hw_not_ball : w ∉ Metric.ball z r := fun hw_ball ↦ by
        have : w ∈ B' ∩ X := ⟨⟨hw_ball, hwX'.2⟩, hwX'.1⟩; rwa [hB'X] at this
      have : w ∈ (U \ {z}) ∩ (X ∩ Y) := ⟨⟨hwU, hwX'.2⟩, hwX'.1, hwY'.resolve_right hw_not_ball⟩
      rwa [hXY_empty] at this
    have hB'_cases : B' ∩ A = ∅ ∨ B' ∩ B = ∅ := by
      by_contra hboth
      rw [not_or, ← ne_eq, ← ne_eq, ← nonempty_iff_ne_empty, ← nonempty_iff_ne_empty] at hboth
      obtain ⟨w, hw⟩ := hB'_conn.isPreconnected A B hA hB (hB'_sub.trans hAB) hboth.1 hboth.2
      rwa [hB'_disj] at hw
    rcases hB'_cases with hB'A | hB'B
    · exact False.elim (hstep hA hB hAB hAU hBU hno hB'A)
    · exact False.elim (hstep hB hA (by rwa [union_comm]) hBU hAU (by rwa [inter_comm B A]) hB'B)
  · rwa [Set.sdiff_singleton_eq_self hz]

/-- **Exterior uniqueness of the 2D Helmholtz volume potential**: if `0 < k`, `D` is bounded with
connected exterior `(closure D)ᶜ`, `MemLp φ 2 (volume.restrict D)`, and `(H_k^* φ)(θ) = ϕ_z(θ)`
almost everywhere on `(0, 2π]`, then `helmholtzVolumePotential2D k D φ x = Φ_k(x, z)` at every
`x ∈ (closure D)ᶜ \ {z}`. -/
theorem helmholtzVolumePotential2D_eq_fundSol_of_ae_eq {k : ℝ} (hk : 0 < k)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_bdd : Bornology.IsBounded D)
    (hD_compl_conn : IsConnected (closure D)ᶜ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : MemLp φ 2 (volume.restrict D))
    {z : EuclideanSpace ℝ (Fin 2)}
    (hadj : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
      scalarHerglotzAdjoint k D φ θ = planeWaveTest2D k z θ) :
    ∀ x ∈ (closure D)ᶜ \ {z},
      helmholtzVolumePotential2D k D φ x = outgoingHelmholtzFundSol2D k x z := by
  let V2 := EuclideanSpace ℝ (Fin 2)
  let v : V2 → ℂ := fun x ↦ helmholtzVolumePotential2D k D φ x - outgoingHelmholtzFundSol2D k x z
  let Ω : Set V2 := (closure D)ᶜ \ {z}
  have hΩ_open : IsOpen Ω := isClosed_closure.isOpen_compl.sdiff isClosed_singleton
  have hΩ_conn : IsConnected Ω :=
    isConnected_sdiff_singleton_of_isOpen isClosed_closure.isOpen_compl hD_compl_conn z
  have hv_cd : ContDiffOn ℝ 2 v Ω :=
    (contDiffOn_helmholtzVolumePotential2D hk hD_bdd hφ).mono Set.sdiff_subset |>.sub
      fun x hx ↦ ((contDiffAt_outgoingHelmholtzFundSol2D_left hk hx.2).of_le
        (by norm_num)).contDiffWithinAt
  have hv_helm : ∀ x ∈ Ω, planarScalarLaplacian v x + (k ^ 2 : ℂ) * v x = 0 := by
    intro x hx
    have hV_on : ∀ y ∈ Ω, ContDiffAt ℝ 2 (helmholtzVolumePotential2D k D φ) y := fun y hy ↦
      (contDiffOn_helmholtzVolumePotential2D hk hD_bdd hφ).contDiffAt
        (isClosed_closure.isOpen_compl.mem_nhds hy.1)
    have hΦ_on : ∀ y ∈ Ω, ContDiffAt ℝ 2 (fun w ↦ outgoingHelmholtzFundSol2D k w z) y := fun y hy ↦
      (contDiffAt_outgoingHelmholtzFundSol2D_left hk hy.2).of_le (by norm_num)
    have hp (j : Fin 2) :
        EqOn (planarPartial j v)
          (fun y ↦ planarPartial j (helmholtzVolumePotential2D k D φ) y -
            planarPartial j (fun w ↦ outgoingHelmholtzFundSol2D k w z) y) Ω := fun y hy ↦
      planarPartial_sub j ((hV_on y hy).differentiableAt (by norm_num))
        ((hΦ_on y hy).differentiableAt (by norm_num))
    have hpart_diff (f : V2 → ℂ) (hf : ContDiffAt ℝ 2 f x) (j : Fin 2) :
        DifferentiableAt ℝ (planarPartial j f) x := by
      rw [show planarPartial j f = fun y ↦ fderiv ℝ f y (planarBasis j) from
        funext fun y ↦ planarPartial_def j f y]
      exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    have h1 := helmholtz_helmholtzVolumePotential2D hk hD_bdd hφ hx.1
    have h2 := planarScalarLaplacian_outgoingHelmholtzFundSol2D_add_sq_eq_zero hk hx.2
    rw [planarScalarLaplacian_def,
      planarPartial_congr_nhds 0 ((hp 0).eventuallyEq_of_mem (hΩ_open.mem_nhds hx)),
      planarPartial_congr_nhds 1 ((hp 1).eventuallyEq_of_mem (hΩ_open.mem_nhds hx)),
      planarPartial_sub 0 (hpart_diff _ (hV_on x hx) 0) (hpart_diff _ (hΦ_on x hx) 0),
      planarPartial_sub 1 (hpart_diff _ (hV_on x hx) 1) (hpart_diff _ (hΦ_on x hx) 1)]
    rw [planarScalarLaplacian_def] at h1 h2; dsimp only [v]; linear_combination h1 - h2
  obtain ⟨r₀, hr₀⟩ := (hD_bdd.union Bornology.isBounded_singleton).subset_closedBall (0 : V2)
  let R₀ : ℝ := max r₀ 1
  have h_ann_sub : {x : V2 | R₀ < ‖x‖} ⊆ Ω := by
    intro x hx; change R₀ < ‖x‖ at hx
    refine ⟨fun hx_clos ↦ ?_, fun hxz ↦ ?_⟩
    · have hsub : closure D ⊆ Metric.closedBall 0 R₀ :=
        closure_minimal (fun w hw ↦ Metric.closedBall_subset_closedBall (le_max_left _ _)
          (hr₀ (Or.inl hw))) isClosed_closedBall
      have := hsub hx_clos; rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
    · subst hxz
      have := hr₀ (Or.inr (mem_singleton x)); rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith [le_max_left r₀ 1]
  have hv_ext_zero : ∀ x : V2, R₀ < ‖x‖ → v x = 0 :=
    eq_zero_exterior_of_helmholtz_of_sqrt_tendsto_zero hk (by positivity) (hv_cd.mono h_ann_sub)
      (fun x hx ↦ hv_helm x (h_ann_sub hx))
      (tendsto_sqrt_norm_helmholtzVolumePotential2D_sub_fundSol hk hD_bdd hφ hadj)
  let Ω_open : TopologicalSpace.Opens V2 := ⟨Ω, hΩ_open⟩
  have hweak : IsWeakHelmholtzOn (k ^ 2) Ω_open v := by
    refine IsWeakHelmholtzOn.of_contDiffOn hv_cd fun x hx ↦ ?_
    rw [laplacian_eq_planarScalarLaplacian (hv_cd.contDiffAt (hΩ_open.mem_nhds hx)),
      Complex.real_smul, Complex.ofReal_pow]
    exact hv_helm x hx
  have hv_an : AnalyticOnNhd ℝ v Ω := hweak.analyticOnNhd hv_cd.continuousOn
  let x₀ := polarPt (R₀ + 1) 0
  have hx₀_ann : x₀ ∈ {x : V2 | R₀ < ‖x‖} := by
    change R₀ < ‖x₀‖; rw [norm_polarPt (by positivity) 0]; linarith
  have hv_ev : v =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx₀_ann] with y hy
    exact hv_ext_zero y hy
  exact fun x hx ↦ sub_eq_zero.mp (hv_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hΩ_conn.isPreconnected (h_ann_sub hx₀_ann) hv_ev hx)

private lemma integrableOn_hankelH1Int_sq_closedBall {k : ℝ} (hk : 0 < k) (R : ℝ) :
    IntegrableOn (fun w : EuclideanSpace ℝ (Fin 2) ↦
      ‖Complex.hankelH1Int 0 (k * ‖w‖)‖ ^ 2) (Metric.closedBall 0 R) volume := by
  let V2 := EuclideanSpace ℝ (Fin 2)
  by_cases hR : R ≤ 0
  · have hvol : volume (Metric.closedBall (0 : V2) R) = 0 :=
      measure_mono_null (fun w hw ↦ mem_singleton_iff.mpr (norm_eq_zero.mp (le_antisymm
        ((by simpa [Metric.mem_closedBall, dist_zero_right] using hw : ‖w‖ ≤ R).trans hR)
        (norm_nonneg _)))) (measure_singleton 0)
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hvol]; exact integrable_zero_measure
  push Not at hR
  obtain ⟨CY, hCY, hY_log⟩ := Real.exists_abs_besselYInt_zero_le_log
  obtain ⟨CH, hCH, hH_inf⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  have hlog_sq_lim : Tendsto (fun t : ℝ ↦ t * (Real.log t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hsq := ((_root_.tendsto_log_mul_rpow_nhdsGT_zero
      (by norm_num : (0 : ℝ) < 1 / 2)).abs).pow 2
    rw [abs_zero, zero_pow two_ne_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [sq_abs, mul_pow, sq (t ^ (1 / 2 : ℝ)), ← Real.rpow_add ht, add_halves, Real.rpow_one,
      mul_comm]
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlog_sq_lim 1 zero_lt_one
  let δ₀ : ℝ := min δ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ zero_lt_one
  obtain ⟨tm, _, htm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨δ₀, left_mem_Icc.mpr (min_le_right _ _)⟩ : (Icc δ₀ 1).Nonempty)
    (continuousOn_id.mul ((Real.continuousOn_log.mono fun t (ht : t ∈ Icc δ₀ 1) ↦
      (hδ₀.trans_le ht.1).ne').pow 2))
  let B₁ : ℝ := max 1 (tm * (Real.log tm) ^ 2)
  let C_H2 : ℝ := max (2 * (1 + CY) ^ 2 * (1 + B₁)) (CH ^ 2)
  have hrad_bd : ∀ t : ℝ, 0 < t → t * ‖Complex.hankelH1Int 0 t‖ ^ 2 ≤ C_H2 := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have hJ : |Real.besselJ ((0 : ℤ) : ℝ) t| ≤ 1 := by simpa using Real.abs_besselJ_int_le_one 0 t
      have hH_le : ‖Complex.hankelH1Int 0 t‖ ≤ (1 + CY) * (1 + |Real.log t|) := by
        rw [Complex.hankelH1Int_def]
        have htri := ((norm_add_le ((Real.besselJ ((0 : ℤ) : ℝ) t : ℂ))
          (Complex.I * (Real.besselYInt 0 t : ℂ))).trans (by simp [Complex.norm_real])).trans
          (add_le_add hJ (hY_log t ht ht1))
        linarith [abs_nonneg (Real.log t)]
      have hsq_le : ‖Complex.hankelH1Int 0 t‖ ^ 2 ≤ 2 * (1 + CY) ^ 2 * (1 + (Real.log t) ^ 2) := by
        have h1 : ‖Complex.hankelH1Int 0 t‖ ^ 2 ≤ ((1 + CY) * (1 + |Real.log t|)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hH_le 2
        have h2 : (1 + |Real.log t|) ^ 2 ≤ 2 * (1 + (Real.log t) ^ 2) := by
          nlinarith [sq_nonneg (1 - |Real.log t|), sq_abs (Real.log t)]
        nlinarith [sq_nonneg (1 + CY), show ((1 + CY) * (1 + |Real.log t|)) ^ 2 =
          (1 + CY) ^ 2 * (1 + |Real.log t|) ^ 2 by ring]
      have ht_log_le : t * (Real.log t) ^ 2 ≤ B₁ := by
        by_cases htδ : t < δ₀
        · have h1 := hδ_bd ht (by
            simpa [Real.dist_eq, sub_zero, abs_of_pos ht] using htδ.trans_le (min_le_left _ _))
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ht.le (sq_nonneg _))] at h1
          exact h1.le.trans (le_max_left _ _)
        · push Not at htδ; exact (htm ⟨htδ, ht1⟩).trans (le_max_right _ _)
      have hmul : t * ‖Complex.hankelH1Int 0 t‖ ^ 2 ≤
          2 * (1 + CY) ^ 2 * (t + t * (Real.log t) ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hsq_le ht.le]
      exact (hmul.trans (by gcongr)).trans (le_max_left _ _)
    · push Not at ht1
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hH_inf t ht1.le) 2
      have hp : (t ^ (-(1 / 2 : ℝ))) ^ 2 = t⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num [Real.rpow_neg_one]
      have hsq : ‖Complex.hankelH1Int 0 t‖ ^ 2 ≤ CH ^ 2 * t⁻¹ := by
        nlinarith [show (CH * t ^ (-(1 / 2 : ℝ))) ^ 2 = CH ^ 2 * (t ^ (-(1 / 2 : ℝ))) ^ 2 by ring]
      calc t * ‖Complex.hankelH1Int 0 t‖ ^ 2 ≤ t * (CH ^ 2 * t⁻¹) :=
            mul_le_mul_of_nonneg_left hsq ht.le
        _ = CH ^ 2 := by field_simp [ht.ne']
        _ ≤ C_H2 := le_max_right _ _
  let f : V2 → ℝ := fun w ↦ ‖Complex.hankelH1Int 0 (k * ‖w‖)‖ ^ 2
  have hf_meas : Measurable f :=
    (measurable_of_continuousOn_compl_singleton (0 : V2) fun w hw ↦
      ((Complex.contDiffAt_hankelH1Int 0 (mul_pos hk (norm_pos_iff.mpr hw))).continuousAt.comp
        (f := fun u : V2 ↦ k * ‖u‖)
        (continuous_const.mul continuous_norm).continuousAt).continuousWithinAt).norm.pow_const 2
  rw [← integrable_indicator_iff measurableSet_closedBall,
    integrable_polar_euclideanFinTwo_iff (f := (Metric.closedBall 0 R).indicator f)]
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 • (Metric.closedBall (0 : V2) R).indicator f (polarVec2D p.1 p.2))
      (volume.restrict (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi)) :=
    (continuous_fst.measurable.smul ((hf_meas.indicator measurableSet_closedBall).comp
      measurable_polarVec2D)).aestronglyMeasurable
  have hmeas_dom : volume (Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioo_lt_top
  refine (((integrableOn_const (C := C_H2 / k) (hs := hmeas_dom.ne)).integrable_indicator
    (measurableSet_Ioc.prod measurableSet_Ioo)).restrict).mono' hm ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p ⟨hp1, hp2⟩
  rw [norm_smul, Real.norm_of_nonneg hp1.le]
  by_cases hpR : p.1 ≤ R
  · have hmem : polarVec2D p.1 p.2 ∈ Metric.closedBall (0 : V2) R := by
      simpa [Metric.mem_closedBall, dist_zero_right, norm_polarVec2D_of_nonneg hp1.le] using hpR
    rw [indicator_of_mem hmem,
      indicator_of_mem (s := Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi) ⟨⟨hp1, hpR⟩, hp2⟩]
    dsimp only [f]
    rw [norm_polarVec2D_of_nonneg hp1.le, Real.norm_of_nonneg (sq_nonneg _), le_div_iff₀ hk]
    calc p.1 * ‖Complex.hankelH1Int 0 (k * p.1)‖ ^ 2 * k
        = (k * p.1) * ‖Complex.hankelH1Int 0 (k * p.1)‖ ^ 2 := by ring
      _ ≤ C_H2 := hrad_bd (k * p.1) (mul_pos hk hp1)
  · have hnot : polarVec2D p.1 p.2 ∉ Metric.closedBall (0 : V2) R := by
      simpa [Metric.mem_closedBall, dist_zero_right, norm_polarVec2D_of_nonneg hp1.le] using hpR
    rw [indicator_of_notMem hnot, norm_zero, mul_zero]
    exact indicator_nonneg (fun _ _ ↦ by positivity) _

private lemma measurePreserving_sub_left_vec (u : EuclideanSpace ℝ (Fin 2)) :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 2) ↦ u - y) volume volume := by
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ u + x) ∘ Neg.neg) = fun y ↦ u - y :=
    funext fun y ↦ (sub_eq_add_neg u y).symm
  exact hcomp ▸ (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 2))) u).comp
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 2))))

private lemma tendsto_norm_outgoingHelmholtzFundSol2D_at_diag {k : ℝ} (hk : 0 < k)
    (z : EuclideanSpace ℝ (Fin 2))
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} (hne : ∀ n, x n ≠ z) (hlim : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n ↦ ‖outgoingHelmholtzFundSol2D k (x n) z‖) atTop atTop := by
  have hkr : Tendsto (fun n ↦ k * ‖x n - z‖) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [sub_self] using (hlim.sub_const z).norm.const_mul k,
      .of_forall fun n ↦ mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr (hne n)))⟩
  have hY_bot : Tendsto (fun t : ℝ ↦ Real.besselYInt 0 t) (𝓝[>] 0) atBot := by
    have hdiv : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).div_const 2,
        eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ half_pos ht⟩
    have hlog_bot : Tendsto (fun t : ℝ ↦ Real.log (t / 2) + Real.eulerMascheroniConstant)
        (𝓝[>] 0) atBot := (Real.tendsto_log_nhdsGT_zero.comp hdiv).atBot_add tendsto_const_nhds
    have hJ_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 / 2 ≤ Real.besselJ 0 t := by
      have hc := (Real.continuous_besselJ_natCast 0).tendsto 0
      simp only [Nat.cast_zero, Real.besselJ_zero_zero] at hc
      exact (hc.mono_left nhdsWithin_le_nhds).eventually (eventually_ge_nhds (by norm_num))
    have hdom : Tendsto (fun t : ℝ ↦ (1 / Real.pi) *
        (Real.log (t / 2) + Real.eulerMascheroniConstant) +
          -((1 / Real.pi) * Real.besselYSeriesNat 0 t)) (𝓝[>] 0) atBot :=
      (hlog_bot.const_mul_atBot (div_pos one_pos Real.pi_pos)).atBot_add
        (((tendsto_const_nhds.mul ((Real.continuous_besselYSeriesNat 0).tendsto 0)).mono_left
          nhdsWithin_le_nhds).neg)
    refine tendsto_atBot_mono' (𝓝[>] 0) ?_ hdom
    filter_upwards [self_mem_nhdsWithin, hJ_ev, tendsto_atBot.mp hlog_bot 0] with
      t (ht : 0 < t) hJt hLt
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Real.besselYInt_natCast,
      Real.besselYNat_of_pos 0 ht, Real.besselYSingularNat_zero, Nat.cast_zero]
    have hLJ := mul_le_mul_of_nonpos_left hJt hLt
    calc 2 / Real.pi * (Real.log (t / 2) + Real.eulerMascheroniConstant) * Real.besselJ 0 t
          - 1 / Real.pi * 0 - 1 / Real.pi * Real.besselYSeriesNat 0 t
        = 2 / Real.pi * ((Real.log (t / 2) + Real.eulerMascheroniConstant) *
            Real.besselJ 0 t) - 1 / Real.pi * Real.besselYSeriesNat 0 t := by ring
      _ ≤ 2 / Real.pi * ((Real.log (t / 2) + Real.eulerMascheroniConstant) * (1 / 2))
            - 1 / Real.pi * Real.besselYSeriesNat 0 t := by gcongr
      _ = 1 / Real.pi * (Real.log (t / 2) + Real.eulerMascheroniConstant) +
            -(1 / Real.pi * Real.besselYSeriesNat 0 t) := by ring
  refine tendsto_atTop_mono (fun n ↦ ?_)
    (((tendsto_abs_atBot_atTop.comp hY_bot).comp hkr).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 4))
  have hre : (outgoingHelmholtzFundSol2D k (x n) z).re =
      -(1 / 4 : ℝ) * Real.besselYInt 0 (k * ‖x n - z‖) := by
    rw [outgoingHelmholtzFundSol2D_def, Complex.hankelH1Int_def, Complex.div_ofNat]; simp
  exact (by rw [hre, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] :
      (1 / 4 : ℝ) * |Real.besselYInt 0 (k * ‖x n - z‖)| =
        |(outgoingHelmholtzFundSol2D k (x n) z).re|).trans_le (Complex.abs_re_le_norm _)

/-- **Kirsch–Grinberg 2D Herglotz Adjoint Range Characterization (`z ∈ D ↔ ϕ_z ∈ Range(H_k^*)`)**:
for `0 < k` and a bounded regular open domain `D ⊆ EuclideanSpace ℝ (Fin 2)`
(`interior (closure D) ⊆ D`) with connected complement `(closure D)ᶜ`, the plane-wave test function
`planeWaveTest2D k z` lies in the range of `scalarHerglotzAdjoint k D` on `L²(D)` if and only if
`z ∈ D`. -/
theorem planeWaveTest2D_mem_range_scalarHerglotzAdjoint_iff {k : ℝ} (hk : 0 < k)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_reg : interior (closure D) ⊆ D) (hD_compl_conn : IsConnected (closure D)ᶜ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ D ↔ ∃ φ : EuclideanSpace ℝ (Fin 2) → ℂ,
      MemLp φ 2 (volume.restrict D) ∧
      ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
        scalarHerglotzAdjoint k D φ θ = planeWaveTest2D k z θ := by
  let V2 := EuclideanSpace ℝ (Fin 2)
  refine ⟨fun hz ↦ ?_, fun ⟨φ, hφ, hadj⟩ ↦ ?_⟩
  · obtain ⟨φ, _, hφ, hadj⟩ := planeWaveTest2D_mem_range_scalarHerglotzAdjoint_of_mem hk hD_open hz
    exact ⟨φ, hφ, .of_forall hadj⟩
  · by_contra hzD
    have hz_clos : z ∈ closure ((closure D)ᶜ \ {z}) := by
      have hz_compl_clos : z ∈ closure (closure D)ᶜ := by
        rw [closure_compl]; exact fun hz_int ↦ hzD (hD_reg hz_int)
      rw [Metric.mem_closure_iff] at hz_compl_clos ⊢; intro ε hε
      obtain ⟨w, hw_compl, hw_dist⟩ := hz_compl_clos ε hε
      by_cases hwz : w = z
      · subst hwz
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl w hw_compl
        let δ : ℝ := min (r / 2) (ε / 2)
        have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hε)
        let y := w + polarPt δ 0
        have hy_norm : ‖polarPt δ 0‖ = δ := norm_polarPt hδ.le 0
        refine ⟨y, ⟨hball ?_, fun hyw ↦ ?_⟩, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]; dsimp only [y]; rw [add_sub_cancel_left, hy_norm]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
        · have h0 : polarPt δ 0 = 0 := by simpa [y] using hyw
          rw [h0, norm_zero] at hy_norm; linarith
        · rw [dist_comm, dist_eq_norm]; dsimp only [y]; rw [add_sub_cancel_left, hy_norm]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
      · exact ⟨w, ⟨hw_compl, hwz⟩, hw_dist⟩
    obtain ⟨x, hx_mem, hx_lim⟩ := mem_closure_iff_seq_limit.mp hz_clos
    have heq : ∀ n, helmholtzVolumePotential2D k D φ (x n) = outgoingHelmholtzFundSol2D k (x n) z :=
      fun n ↦ helmholtzVolumePotential2D_eq_fundSol_of_ae_eq hk hD_bdd hD_compl_conn hφ hadj
        (x n) (hx_mem n)
    obtain ⟨r₀, hr₀⟩ := hD_bdd.subset_closedBall (0 : V2)
    let rMax : ℝ := max r₀ 1
    let R_big : ℝ := ‖z‖ + 1 + rMax
    let M_V : ℝ := ∫ w in Metric.closedBall (0 : V2) R_big,
      (1 / 16 : ℝ) * ‖Complex.hankelH1Int 0 (k * ‖w‖)‖ ^ 2
    have hV_bd : ∀ u ∈ Metric.closedBall z 1,
        ‖helmholtzVolumePotential2D k D φ u‖ ≤ (1 / 2 : ℝ) * (M_V + ∫ y in D, ‖φ y‖ ^ 2) := by
      intro u hu
      have hu_norm : ‖u‖ ≤ ‖z‖ + 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hu
        have := norm_add_le (u - z) z; rw [sub_add_cancel] at this; linarith
      have hpre : (Homeomorph.subLeft u) ⁻¹' Metric.closedBall (0 : V2) R_big =
          Metric.closedBall u R_big := by
        ext y; simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      have hG_int_ball : IntegrableOn
          (fun y ↦ (1 / 16 : ℝ) * ‖Complex.hankelH1Int 0 (k * ‖u - y‖)‖ ^ 2)
          (Metric.closedBall u R_big) volume := by
        rw [← hpre]
        exact ((measurePreserving_sub_left_vec u).integrableOn_comp_preimage
          (Homeomorph.subLeft u).measurableEmbedding).mpr
          ((integrableOn_hankelH1Int_sq_closedBall hk R_big).const_mul (1 / 16 : ℝ))
      have hD_sub : D ⊆ Metric.closedBall u R_big := fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm']
        have hy_norm : ‖y‖ ≤ rMax :=
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hr₀ hy : ‖y‖ ≤ r₀).trans
            (le_max_left _ _)
        exact (norm_sub_le u y).trans (add_le_add hu_norm hy_norm)
      have hnorm_sq : ∀ y : V2, ‖outgoingHelmholtzFundSol2D k u y‖ ^ 2 =
          (1 / 16 : ℝ) * ‖Complex.hankelH1Int 0 (k * ‖u - y‖)‖ ^ 2 := fun y ↦ by
        rw [outgoingHelmholtzFundSol2D_def, norm_mul, norm_div, Complex.norm_I,
          Complex.norm_ofNat, mul_pow]; norm_num
      have hG_sq_int : IntegrableOn (fun y ↦ ‖outgoingHelmholtzFundSol2D k u y‖ ^ 2) D volume :=
        (hG_int_ball.mono_set hD_sub).congr_fun (fun y _ ↦ (hnorm_sq y).symm) hD_open.measurableSet
      have hφ_sq_int : IntegrableOn (fun y ↦ ‖φ y‖ ^ 2) D volume :=
        IntegrableOn.congr_fun (hφ.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
          (fun _ _ ↦ Real.rpow_two _) hD_open.measurableSet
      have hprod_int : IntegrableOn (fun y ↦ outgoingHelmholtzFundSol2D k u y * φ y) D volume := by
        refine ((hG_sq_int.add hφ_sq_int).const_mul (1 / 2 : ℝ)).mono' ?_ (.of_forall fun y ↦ ?_)
        · exact (measurable_const.mul (measurable_of_continuousOn_compl_singleton u fun y hy ↦
            ((Complex.contDiffAt_hankelH1Int 0
              (mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))))).continuousAt.comp
              (f := fun w : V2 ↦ k * ‖u - w‖) (continuous_const.mul
                (continuous_const.sub continuous_id).norm).continuousAt).continuousWithinAt))
            |>.aestronglyMeasurable.mul hφ.aestronglyMeasurable
        · rw [Pi.add_apply, norm_mul]
          nlinarith [sq_nonneg (‖outgoingHelmholtzFundSol2D k u y‖ - ‖φ y‖)]
      have hG_sq_le : ∫ y in D, ‖outgoingHelmholtzFundSol2D k u y‖ ^ 2 ≤ M_V := by
        have htrans : ∫ y in Metric.closedBall u R_big,
            (1 / 16 : ℝ) * ‖Complex.hankelH1Int 0 (k * ‖u - y‖)‖ ^ 2 = M_V := by
          rw [← hpre]
          exact (measurePreserving_sub_left_vec u).setIntegral_preimage_emb
            (Homeomorph.subLeft u).measurableEmbedding
            (fun w ↦ (1 / 16 : ℝ) * ‖Complex.hankelH1Int 0 (k * ‖w‖)‖ ^ 2)
            (Metric.closedBall 0 R_big)
        rw [setIntegral_congr_fun hD_open.measurableSet fun y _ ↦ hnorm_sq y, ← htrans]
        exact setIntegral_mono_set hG_int_ball (.of_forall fun _ ↦ by positivity)
          hD_sub.eventuallySubset
      calc ‖helmholtzVolumePotential2D k D φ u‖
          ≤ ∫ y in D, ‖outgoingHelmholtzFundSol2D k u y * φ y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in D, (1 / 2 : ℝ) * (‖outgoingHelmholtzFundSol2D k u y‖ ^ 2 + ‖φ y‖ ^ 2) := by
            refine setIntegral_mono_on hprod_int.norm
              ((hG_sq_int.add hφ_sq_int).const_mul (1 / 2 : ℝ))
              hD_open.measurableSet fun y _ ↦ ?_
            change ‖outgoingHelmholtzFundSol2D k u y * φ y‖ ≤
              (1 / 2 : ℝ) * (‖outgoingHelmholtzFundSol2D k u y‖ ^ 2 + ‖φ y‖ ^ 2)
            rw [norm_mul]; nlinarith [sq_nonneg (‖outgoingHelmholtzFundSol2D k u y‖ - ‖φ y‖)]
        _ = (1 / 2 : ℝ) * ((∫ y in D, ‖outgoingHelmholtzFundSol2D k u y‖ ^ 2) +
              ∫ y in D, ‖φ y‖ ^ 2) := by
            rw [integral_const_mul, integral_add hG_sq_int hφ_sq_int]
        _ ≤ (1 / 2 : ℝ) * (M_V + ∫ y in D, ‖φ y‖ ^ 2) := by gcongr
    have hblow := tendsto_norm_outgoingHelmholtzFundSol2D_at_diag hk z
      (fun n ↦ (hx_mem n).2) hx_lim
    let B_tot : ℝ := max ((1 / 2 : ℝ) * (M_V + ∫ y in D, ‖φ y‖ ^ 2)) 0 + 1
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hblow B_tot)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx_lim 1 zero_lt_one)
    have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
    have h3 := hV_bd (x (max N₁ N₂))
      (Metric.ball_subset_closedBall (hN₂ (max N₁ N₂) (le_max_right _ _)))
    rw [heq (max N₁ N₂)] at h3
    linarith [le_max_left ((1 / 2 : ℝ) * (M_V + ∫ y in D, ‖φ y‖ ^ 2)) 0]
end VolumePotentialAndExterior
/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/
section Witnesses

/-- Positive non-vacuity witness: for `k = 1`, `D = Metric.ball 0 1`, and `z = 0 ∈ D`, the constant
plane-wave test function `planeWaveTest2D 1 0 = 1` lies in the range of
`scalarHerglotzAdjoint 1 (Metric.ball 0 1)` with an explicit compactly supported `L²(D)` density. -/
theorem planeWaveTest2D_mem_range_ball_zero_witness :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℂ,
      Function.support φ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      MemLp φ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      ∀ θ : ℝ, scalarHerglotzAdjoint 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) φ θ =
        planeWaveTest2D 1 0 θ :=
  planeWaveTest2D_mem_range_scalarHerglotzAdjoint_of_mem zero_lt_one Metric.isOpen_ball
    (Metric.mem_ball_self zero_lt_one)

/-- Negative exterior witness: for `k = 1`, `D = Metric.ball 0 1`, and `z = (2, 0) ∉ D`, there is
no `φ ∈ L²(D)` with `(H_1^* φ)(θ) = ϕ_{(2, 0)}(θ)` almost everywhere on `(0, 2π]`. -/
theorem planeWaveTest2D_not_mem_range_ball_two_witness :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin 2) → ℂ,
      MemLp φ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
        scalarHerglotzAdjoint 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) φ θ =
          planeWaveTest2D 1 (planarRealVecMk 2 0) θ := by
  let V2 := EuclideanSpace ℝ (Fin 2)
  have hp₀_norm : ‖planarRealVecMk 2 0‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  have hD_reg : interior (closure (Metric.ball (0 : V2) 1)) ⊆ Metric.ball (0 : V2) 1 := by
    rw [closure_ball (0 : V2) one_ne_zero, interior_closedBall (0 : V2) one_ne_zero]
  have hD_compl_conn : IsConnected (closure (Metric.ball (0 : V2) 1))ᶜ := by
    rw [closure_ball (0 : V2) one_ne_zero, show (Metric.closedBall (0 : V2) 1)ᶜ =
      {x : V2 | ‖x - 0‖ ∈ Ioi 1} by ext x; simp [Metric.mem_closedBall, dist_zero_right]]
    exact isConnected_polar_annulus (convex_Ioi 1) (Ioi_subset_Ioi zero_le_one)
      (by norm_num : (2 : ℝ) ∈ Ioi 1)
  intro hmem
  have hzD : planarRealVecMk 2 0 ∈ Metric.ball (0 : V2) 1 :=
    (planeWaveTest2D_mem_range_scalarHerglotzAdjoint_iff zero_lt_one Metric.isOpen_ball
      Metric.isBounded_ball hD_reg hD_compl_conn _).mpr hmem
  simp [Metric.mem_ball, dist_zero_right, hp₀_norm] at hzD

/-- Sharpness of `0 < k` at `k = 0`: for `k = 0` and `D = Metric.ball 0 1`, the constant density
`φ = (volume.real (Metric.ball 0 1))⁻¹` satisfies `(H_0^* φ)(θ) = 1 = planeWaveTest2D 0 z θ` for
every point `z : EuclideanSpace ℝ (Fin 2)` (both inside and outside `D`). -/
theorem planeWaveTest2D_zero_waveNumber_witness (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℂ,
      MemLp φ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      ∀ θ : ℝ, scalarHerglotzAdjoint 0 (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) φ θ =
        planeWaveTest2D 0 z θ := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let c : ℂ := ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne).ne'
  refine ⟨fun _ ↦ c⁻¹, memLp_const c⁻¹, fun θ ↦ ?_⟩
  rw [scalarHerglotzAdjoint_def, planeWaveTest2D_zero_waveNumber]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, setIntegral_const]
  exact mul_inv_cancel₀ hc_ne

end Witnesses
end Elasticity
