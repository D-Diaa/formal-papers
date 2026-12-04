module

public import PaperLib.Geometry.Projective.OctonionicProjectiveMetric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Invariant Probability Measure and Zonal Integral on `𝕆ℙ²`

This module equips the octonionic projective plane `OctonionicProjectivePlane.CayleyPlane` (`𝕆ℙ²`)
with its scoped Borel measurable structure, constructs the unique `F₄`-invariant probability
measure `octonionicProjectiveMeasure` as the pushforward of the normalized density
`(11! / (3! π⁸)) (1 + ‖x‖² + ‖y‖²)⁻¹²` on the standard affine chart `𝕆 × 𝕆 ≃ ℝ¹⁶`, proves that
every generated Jordan automorphism in `IsGeneratedJordanAut` is measure-preserving, and
establishes the `(α = 7, β = 3)` zonal integral formula on `𝕆ℙ²`.
All results use only the standard Lean axioms.

## Main declarations

* `OctonionicProjectivePlane.instMeasurableSpaceCayleyPlane`,
  `OctonionicProjectivePlane.instBorelSpaceCayleyPlane`: scoped Borel structure on `CayleyPlane`.
* `OctonionicProjectivePlane.octPairEquiv`: `ℝ`-linear equivalence
  `EuclideanSpace ℝ (Fin 16) ≃ₗ[ℝ] DivisionOctonionReal × DivisionOctonionReal`.
* `OctonionicProjectivePlane.octChartMap`, `OctonionicProjectivePlane.octNormalizingConst`,
  `OctonionicProjectivePlane.octChartDensity`, `OctonionicProjectivePlane.octChartMeasure`.
* `OctonionicProjectivePlane.octonionicProjectiveMeasure`: invariant probability measure on `𝕆ℙ²`.
* `OctonionicProjectivePlane.instIsProbabilityMeasureOctonionicProjectiveMeasure`:
  `IsProbabilityMeasure octonionicProjectiveMeasure`.
* `OctonionicProjectivePlane.measurePreserving_toPlane_of_isGeneratedJordanAut`: every
  `Φ` satisfying `IsGeneratedJordanAut Φ` preserves `octonionicProjectiveMeasure`.
* `OctonionicProjectivePlane.map_octonionicDist_octonionicProjectiveMeasure`,
  `OctonionicProjectivePlane.lintegral_zonal_octonionicProjectiveMeasure`,
  `OctonionicProjectivePlane.integral_zonal_octonionicProjectiveMeasure`: radial distribution and
  `(α = 7, β = 3)` zonal integral formula on `𝕆ℙ²`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open TauCeti TauCeti.CompactAlbertAlgebra TauCeti.DivisionOctonionReal
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace OctonionicProjectivePlane

/-! ### Part 1: Scoped Borel Structure, Affine Chart Coordinates, and Measure -/

/-- Scoped Borel measurable space structure on `CayleyPlane`. -/
scoped instance instMeasurableSpaceCayleyPlane : MeasurableSpace CayleyPlane :=
  borel CayleyPlane

/-- Scoped `BorelSpace` instance on `CayleyPlane`. -/
scoped instance instBorelSpaceCayleyPlane : BorelSpace CayleyPlane :=
  ⟨rfl⟩

/-- `ℝ`-linear equivalence identifying `EuclideanSpace ℝ (Fin 16)` with
`DivisionOctonionReal × DivisionOctonionReal`. -/
def octPairEquiv : EuclideanSpace ℝ (Fin 16) ≃ₗ[ℝ] DivisionOctonionReal × DivisionOctonionReal where
  toFun v :=
    (linearIsometryEquivTuple.symm (WithLp.toLp 2 fun i : Fin 8 ↦ v ⟨i.1, by omega⟩),
     linearIsometryEquivTuple.symm (WithLp.toLp 2 fun i : Fin 8 ↦ v ⟨i.1 + 8, by omega⟩))
  invFun p := WithLp.toLp 2 fun k : Fin 16 ↦
    if h : k.1 < 8 then linearIsometryEquivTuple p.1 ⟨k.1, h⟩
    else linearIsometryEquivTuple p.2 ⟨k.1 - 8, by omega⟩
  map_add' u v := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]; rw [← map_add]; congr 1
    · simp only [Prod.snd_add]; rw [← map_add]; congr 1
  map_smul' r v := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, RingHom.id_apply]; rw [← _root_.map_smul]; congr 1
    · simp only [Prod.smul_snd, RingHom.id_apply]; rw [← _root_.map_smul]; congr 1
  left_inv v := by
    ext k
    change (if h : k.1 < 8 then linearIsometryEquivTuple (linearIsometryEquivTuple.symm _) ⟨k.1, h⟩
      else linearIsometryEquivTuple (linearIsometryEquivTuple.symm _) ⟨k.1 - 8, _⟩) = v k
    split_ifs with h
    · rw [linearIsometryEquivTuple.apply_symm_apply]
    · rw [linearIsometryEquivTuple.apply_symm_apply]
      change v ⟨k.1 - 8 + 8, _⟩ = v k
      have hk : (⟨k.1 - 8 + 8, by omega⟩ : Fin 16) = k := Fin.ext (by dsimp only; omega)
      rw [hk]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · apply linearIsometryEquivTuple.injective
      rw [linearIsometryEquivTuple.apply_symm_apply]
      ext i
      have hi : i.1 < 8 := i.2
      simp [hi]
    · apply linearIsometryEquivTuple.injective
      rw [linearIsometryEquivTuple.apply_symm_apply]
      ext i
      have hi : ¬ (i.1 + 8 < 8) := by omega
      simp [hi]

/-- Squared Euclidean norm of `v` equals the sum of squared octonion norms under `octPairEquiv`. -/
theorem norm_sq_octPairEquiv (v : EuclideanSpace ℝ (Fin 16)) :
    ‖v‖ ^ 2 = ‖(octPairEquiv v).1‖ ^ 2 + ‖(octPairEquiv v).2‖ ^ 2 := by
  have hv : ‖v‖ ^ 2 = ∑ k : Fin 16, v k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have h1 : ‖(octPairEquiv v).1‖ ^ 2 = ∑ i : Fin 8, v ⟨i.1, by omega⟩ ^ 2 := by
    have hnorm : ‖(octPairEquiv v).1‖ =
        ‖(WithLp.toLp 2 fun i : Fin 8 ↦ v ⟨i.1, by omega⟩ : EuclideanSpace ℝ (Fin 8))‖ :=
      linearIsometryEquivTuple.symm.norm_map _
    rw [hnorm, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have h2 : ‖(octPairEquiv v).2‖ ^ 2 = ∑ i : Fin 8, v ⟨i.1 + 8, by omega⟩ ^ 2 := by
    have hnorm : ‖(octPairEquiv v).2‖ =
        ‖(WithLp.toLp 2 fun i : Fin 8 ↦ v ⟨i.1 + 8, by omega⟩ : EuclideanSpace ℝ (Fin 8))‖ :=
      linearIsometryEquivTuple.symm.norm_map _
    rw [hnorm, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hv, h1, h2,
    show ∑ k : Fin 16, v k ^ 2 = ∑ k : Fin (8 + 8), v k ^ 2 from rfl,
    Fin.sum_univ_add]
  have hright : ∑ i : Fin 8, v (Fin.natAdd 8 i) ^ 2 = ∑ i : Fin 8, v ⟨i.1 + 8, by omega⟩ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi : (Fin.natAdd 8 i : Fin 16) = ⟨i.1 + 8, by omega⟩ :=
        Fin.ext (by simp [Fin.natAdd, Nat.add_comm])
      rw [hi]
  rw [hright]
  rfl

/-- Affine chart map from `EuclideanSpace ℝ (Fin 16)` into `CayleyPlane`. -/
def octChartMap (v : EuclideanSpace ℝ (Fin 16)) : CayleyPlane :=
  affineChartPoint (octPairEquiv v).1 (octPairEquiv v).2

/-- Definitional unfolding of `octChartMap`. -/
theorem octChartMap_def (v : EuclideanSpace ℝ (Fin 16)) :
    octChartMap v = affineChartPoint (octPairEquiv v).1 (octPairEquiv v).2 := by
  rw [octChartMap]

/-- `octChartMap 0` equals `basePoint`. -/
@[simp] theorem octChartMap_zero : octChartMap 0 = basePoint := by
  rw [octChartMap_def, map_zero]
  exact affineChartPoint_zero_zero

/-- Continuity of `octChartMap`. -/
theorem continuous_octChartMap : Continuous octChartMap :=
  continuous_affineChartPoint.comp octPairEquiv.toLinearMap.continuous_of_finiteDimensional

/-- Borel measurability of `octChartMap`. -/
theorem measurable_octChartMap : Measurable octChartMap :=
  continuous_octChartMap.measurable

/-- Normalizing constant `11! / (3! π⁸) = 6652800 / π⁸` for the affine-chart density on `ℝ¹⁶`. -/
def octNormalizingConst : ℝ :=
  6652800 / Real.pi ^ 8

/-- Definitional unfolding of `octNormalizingConst`. -/
theorem octNormalizingConst_def : octNormalizingConst = 6652800 / Real.pi ^ 8 := by
  rw [octNormalizingConst]

/-- Positivity of `octNormalizingConst`. -/
theorem octNormalizingConst_pos : 0 < octNormalizingConst := by
  rw [octNormalizingConst_def]; positivity

/-- Gamma-function expression `Γ(12) / (Γ(4) * π⁸)` for `octNormalizingConst`. -/
theorem octNormalizingConst_eq_gamma :
    octNormalizingConst = Real.Gamma 12 / (Real.Gamma 4 * Real.pi ^ 8) := by
  rw [octNormalizingConst_def, show (12 : ℝ) = (11 : ℕ) + 1 by norm_num,
    show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]; ring

/-- Numerical identity `2 * Γ(12) / (Γ(8) * Γ(4)) = 2640` for the zonal density constant. -/
theorem octZonalConst_eq :
    2 * Real.Gamma 12 / (Real.Gamma 8 * Real.Gamma 4) = 2640 := by
  rw [show (12 : ℝ) = (11 : ℕ) + 1 by norm_num, show (8 : ℝ) = (7 : ℕ) + 1 by norm_num,
    show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

/-- Radial density `(6652800 / π⁸) * (1 + ‖v‖²)⁻¹²` on `EuclideanSpace ℝ (Fin 16)`. -/
def octChartDensity (v : EuclideanSpace ℝ (Fin 16)) : ℝ :=
  octNormalizingConst * (1 + ‖v‖ ^ 2) ^ (-12 : ℝ)

/-- Definitional unfolding of `octChartDensity`. -/
theorem octChartDensity_def (v : EuclideanSpace ℝ (Fin 16)) :
    octChartDensity v = octNormalizingConst * (1 + ‖v‖ ^ 2) ^ (-12 : ℝ) := by
  rw [octChartDensity]

/-- Value of `octChartDensity` at the origin `0`. -/
@[simp] theorem octChartDensity_zero : octChartDensity 0 = octNormalizingConst := by
  rw [octChartDensity_def, norm_zero]
  norm_num

/-- Strict positivity of `octChartDensity v`. -/
theorem octChartDensity_pos (v : EuclideanSpace ℝ (Fin 16)) : 0 < octChartDensity v := by
  rw [octChartDensity_def]
  exact mul_pos octNormalizingConst_pos
    (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)) _)

/-- Continuity of `octChartDensity`. -/
theorem continuous_octChartDensity : Continuous octChartDensity := by
  have heq : octChartDensity = fun v ↦ octNormalizingConst * (1 + ‖v‖ ^ 2) ^ (-12 : ℝ) :=
    funext octChartDensity_def
  rw [heq]
  exact continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
    fun v ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')

/-- Normalized probability measure on `EuclideanSpace ℝ (Fin 16)` with density `octChartDensity`. -/
def octChartMeasure : Measure (EuclideanSpace ℝ (Fin 16)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 16))).withDensity
    fun v ↦ ENNReal.ofReal (octChartDensity v)

/-- Definitional unfolding of `octChartMeasure`. -/
theorem octChartMeasure_def :
    octChartMeasure = (volume : Measure (EuclideanSpace ℝ (Fin 16))).withDensity
      fun v ↦ ENNReal.ofReal (octChartDensity v) := by
  rw [octChartMeasure]

/-- The `F₄`-invariant probability measure on `CayleyPlane` (`𝕆ℙ²`), defined as the pushforward of
`octChartMeasure` along `octChartMap`. -/
def octonionicProjectiveMeasure : Measure CayleyPlane :=
  octChartMeasure.map octChartMap

/-- Definitional unfolding of `octonionicProjectiveMeasure`. -/
theorem octonionicProjectiveMeasure_def :
    octonionicProjectiveMeasure = octChartMeasure.map octChartMap := by
  rw [octonionicProjectiveMeasure]

/-! ### Part 2: Radial Pushforward at `basePoint` and Probability Normalization -/

/-- Fubini–Study distance from `basePoint` to an affine-chart point `octChartMap v` equals
`Real.arctan ‖v‖`. -/
theorem octonionicDist_basePoint_octChartMap (v : EuclideanSpace ℝ (Fin 16)) :
    octonionicDist basePoint (octChartMap v) = Real.arctan ‖v‖ := by
  rw [octChartMap_def, octonionicDist_basePoint_affineChartPoint,
    show 1 + ‖(octPairEquiv v).1‖ ^ 2 + ‖(octPairEquiv v).2‖ ^ 2 = 1 + ‖v‖ ^ 2 by
      linarith [norm_sq_octPairEquiv v]]
  have hcos : Real.cos (Real.arctan ‖v‖) = Real.sqrt (1 + ‖v‖ ^ 2)⁻¹ := by
    rw [Real.cos_arctan, Real.sqrt_inv, one_div]
  rw [← hcos, Real.arccos_cos (Real.arctan_nonneg.mpr (norm_nonneg v))
    (le_trans (Real.arctan_lt_pi_div_two ‖v‖).le (by linarith [Real.pi_pos]))]

/-- Exact Beta integral `∫₀^(π/2) sin¹⁵ θ cos⁷ θ dθ = 1 / 2640`. -/
theorem integral_sin_pow_15_mul_cos_pow_7 :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 15 * Real.cos θ ^ 7 = 1 / 2640 := by
  let P : ℝ → ℝ := fun t ↦
    -(t ^ 4 / 8 - 7 * t ^ 5 / 10 + 7 * t ^ 6 / 4 - 5 * t ^ 7 / 2 + 35 * t ^ 8 / 16 -
      7 * t ^ 9 / 6 + 7 * t ^ 10 / 20 - t ^ 11 / 22)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun θ ↦ P (Real.cos θ ^ 2)) (Real.sin θ ^ 15 * Real.cos θ ^ 7) θ := by
    intro θ _
    have hcos2 : HasDerivAt (fun x ↦ Real.cos x ^ 2) (2 * Real.cos θ * (-Real.sin θ)) θ := by
      simpa [pow_one] using (Real.hasDerivAt_cos θ).fun_pow 2
    have hP : HasDerivAt P (-((1 / 2 : ℝ) * (Real.cos θ ^ 2) ^ 3 * (1 - Real.cos θ ^ 2) ^ 7))
        (Real.cos θ ^ 2) := by
      have hd : ∀ n : ℕ, HasDerivAt (fun t : ℝ ↦ t ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (Real.cos θ ^ 2) ^ n) (Real.cos θ ^ 2) := fun n ↦ by
        simpa using (hasDerivAt_id (Real.cos θ ^ 2)).fun_pow (n + 1)
      have hpoly : HasDerivAt P
          (-(4 * (Real.cos θ ^ 2) ^ 3 / 8 - 35 * (Real.cos θ ^ 2) ^ 4 / 10 +
            42 * (Real.cos θ ^ 2) ^ 5 / 4 - 35 * (Real.cos θ ^ 2) ^ 6 / 2 +
            280 * (Real.cos θ ^ 2) ^ 7 / 16 - 63 * (Real.cos θ ^ 2) ^ 8 / 6 +
            70 * (Real.cos θ ^ 2) ^ 9 / 20 - 11 * (Real.cos θ ^ 2) ^ 10 / 22))
          (Real.cos θ ^ 2) := by
        dsimp only [P]
        convert (((((((hd 3).div_const 8).sub (((hd 4).const_mul 7).div_const 10)).add
          (((hd 5).const_mul 7).div_const 4)).sub (((hd 6).const_mul 5).div_const 2)).add
          (((hd 7).const_mul 35).div_const 16)).sub (((hd 8).const_mul 7).div_const 6)).add
          (((hd 9).const_mul 7).div_const 20) |>.sub ((hd 10).div_const 22) |>.neg using 1
        ring
      convert hpoly using 1; ring
    have hcomp := HasDerivAt.comp θ hP hcos2
    change HasDerivAt (fun θ ↦ P (Real.cos θ ^ 2)) _ θ at hcomp
    convert hcomp using 1
    have hsin2 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
    rw [hsin2]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))]
  simp only [P, Real.cos_pi_div_two, Real.cos_zero]
  norm_num

private theorem map_octonionicDist_basePoint_octonionicProjectiveMeasure :
    octonionicProjectiveMeasure.map (octonionicDist basePoint) =
      (volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))).withDensity
        fun θ ↦ ENNReal.ofReal ((2 * Real.Gamma 12 / (Real.Gamma 8 * Real.Gamma 4)) *
          Real.sin θ ^ 15 * Real.cos θ ^ 7) := by
  have hmeas_d : Measurable (octonionicDist basePoint) :=
    (continuous_octonionicDist.comp (continuous_const.prodMk continuous_id)).measurable
  have hmeas_dens : Measurable (fun v ↦ ENNReal.ofReal (octChartDensity v)) :=
    continuous_octChartDensity.measurable.ennreal_ofReal
  ext s hs
  rw [octonionicProjectiveMeasure_def, Measure.map_apply hmeas_d hs,
    Measure.map_apply measurable_octChartMap (hmeas_d hs),
    withDensity_apply _ hs, octChartMeasure_def,
    withDensity_apply _ (measurable_octChartMap (hmeas_d hs)),
    ← lintegral_indicator (measurable_octChartMap (hmeas_d hs))]
  have hind : ∀ v : EuclideanSpace ℝ (Fin 16),
      (octChartMap ⁻¹' (octonionicDist basePoint ⁻¹' s)).indicator
        (fun v ↦ ENNReal.ofReal (octChartDensity v)) v =
      (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Real.arctan ‖v‖)) *
        ENNReal.ofReal (octChartDensity v) := by
    intro v
    by_cases hv : Real.arctan ‖v‖ ∈ s
    · have hv' : v ∈ octChartMap ⁻¹' (octonionicDist basePoint ⁻¹' s) := by
        rw [Set.mem_preimage, Set.mem_preimage, octonionicDist_basePoint_octChartMap]; exact hv
      simp [Set.indicator_of_mem hv', Set.indicator_of_mem hv]
    · have hv' : v ∉ octChartMap ⁻¹' (octonionicDist basePoint ⁻¹' s) := by
        rw [Set.mem_preimage, Set.mem_preimage, octonionicDist_basePoint_octChartMap]; exact hv
      simp [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv]
  simp_rw [hind]
  have hmeas_f : Measurable (fun v : EuclideanSpace ℝ (Fin 16) ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Real.arctan ‖v‖) *
        ENNReal.ofReal (octChartDensity v)) :=
    ((measurable_const.indicator hs).comp (Real.continuous_arctan.measurable.comp
      continuous_norm.measurable)).mul hmeas_dens
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_f]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 16)) = 16 := by simp
  have hrad : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 16)) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal
          (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 16)) - 1)) *
        (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Real.arctan ‖r • (u : EuclideanSpace ℝ (Fin 16))‖) *
          ENNReal.ofReal (octChartDensity (r • (u : EuclideanSpace ℝ (Fin 16)))))) =
      ∫⁻ r in Ioi (0 : ℝ), s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Real.arctan r) *
        ENNReal.ofReal (octNormalizingConst * r ^ 15 * (1 + r ^ 2) ^ (-12 : ℝ)) := by
    intro u
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    have hu1 : ‖(u : EuclideanSpace ℝ (Fin 16))‖ = 1 := by simp
    have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin 16))‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hu1, mul_one]
    rw [octChartDensity_def, hfinrank, hnorm]
    simp only [Nat.reduceSub]
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (r ^ 15)), mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hr0.le 15)]
    congr 2; ring
  simp_rw [hrad]
  rw [lintegral_const, TauCeti.toSphere_volume_apply_univ, hfinrank]
  simp only [Nat.cast_ofNat]
  have hvolS : (2 * Real.pi ^ ((16 : ℝ) / 2) / Real.Gamma ((16 : ℝ) / 2)) =
      2 * Real.pi ^ 8 / 5040 := by
    rw [show (16 : ℝ) / 2 = (7 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hvolS]
  have htan_img : Real.tan '' Ioo (0 : ℝ) (Real.pi / 2) = Ioi (0 : ℝ) := by
    ext r
    constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      exact Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
    · intro hr
      refine ⟨Real.arctan r, ⟨Real.arctan_pos.mpr hr, Real.arctan_lt_pi_div_two r⟩,
        Real.tan_arctan r⟩
  have htan_deriv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt Real.tan (1 / Real.cos θ ^ 2) (Ioo 0 (Real.pi / 2)) θ := by
    intro θ hθ
    have hcos : Real.cos θ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'
    exact (Real.hasDerivAt_tan hcos).hasDerivWithinAt
  have htan_inj : InjOn Real.tan (Ioo (0 : ℝ) (Real.pi / 2)) := fun a ha b hb hab ↦ by
    have h1 := Real.arctan_tan (by linarith [ha.1, Real.pi_pos]) ha.2
    have h2 := Real.arctan_tan (by linarith [hb.1, Real.pi_pos]) hb.2
    rw [← h1, ← h2, hab]
  rw [← htan_img,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo htan_deriv htan_inj]
  have hmul_const : (2 * Real.pi ^ 8 / 5040) * octNormalizingConst =
      2 * Real.Gamma 12 / (Real.Gamma 8 * Real.Gamma 4) := by
    rw [octNormalizingConst_def, octZonalConst_eq]
    have hpi : Real.pi ^ 8 ≠ 0 := pow_ne_zero 8 Real.pi_pos.ne'
    field_simp [hpi]; norm_num
  rw [mul_comm _ (ENNReal.ofReal (2 * Real.pi ^ 8 / 5040)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator hs]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have harctan : Real.arctan (Real.tan θ) = θ :=
    Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) hθ.2
  rw [harctan]
  have h1tan : 1 + Real.tan θ ^ 2 = (Real.cos θ ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_pos.ne']; linarith [Real.cos_sq_add_sin_sq θ]
  have hrpow : (1 + Real.tan θ ^ 2) ^ (-12 : ℝ) = Real.cos θ ^ 24 := by
    rw [h1tan, show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, inv_pow, inv_inv, ← pow_mul]
  have hjac : |1 / Real.cos θ ^ 2| * (octNormalizingConst * Real.tan θ ^ 15 *
      (1 + Real.tan θ ^ 2) ^ (-12 : ℝ)) =
      octNormalizingConst * Real.sin θ ^ 15 * Real.cos θ ^ 7 := by
    rw [abs_of_pos (by positivity), hrpow, Real.tan_eq_sin_div_cos]
    field_simp [hcos_pos.ne']
  by_cases hθs : θ ∈ s
  · simp only [Set.indicator_of_mem hθs, one_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      mul_assoc, hjac, ← mul_assoc, ← mul_assoc, hmul_const]
  · simp [Set.indicator_of_notMem hθs]

/-- `octonionicProjectiveMeasure` is a probability measure on `CayleyPlane`. -/
instance instIsProbabilityMeasureOctonionicProjectiveMeasure :
    IsProbabilityMeasure octonionicProjectiveMeasure := by
  refine ⟨?_⟩
  have hmeas_d : Measurable (octonionicDist basePoint) :=
    (continuous_octonionicDist.comp (continuous_const.prodMk continuous_id)).measurable
  have huniv : octonionicProjectiveMeasure Set.univ =
      (octonionicProjectiveMeasure.map (octonionicDist basePoint)) Set.univ := by
    rw [Measure.map_apply hmeas_d MeasurableSet.univ, Set.preimage_univ]
  rw [huniv, map_octonionicDist_basePoint_octonionicProjectiveMeasure,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, octZonalConst_eq]
  have hnonneg : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      0 ≤ (2640 : ℝ) * Real.sin θ ^ 15 * Real.cos θ ^ 7 := fun θ hθ ↦ by
    have hsin := (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])).le
    have hcos := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).le
    positivity
  have hint : IntegrableOn (fun θ : ℝ ↦ (2640 : ℝ) * Real.sin θ ^ 15 * Real.cos θ ^ 7)
      (Ioo 0 (Real.pi / 2)) volume :=
    (show Continuous (fun θ : ℝ ↦ (2640 : ℝ) * Real.sin θ ^ 15 * Real.cos θ ^ 7) by
      fun_prop).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnonneg)),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  have hcalc : ∫ θ in (0 : ℝ)..(Real.pi / 2), (2640 : ℝ) * Real.sin θ ^ 15 * Real.cos θ ^ 7 =
    1 := by
    have hpull : (fun θ : ℝ ↦ (2640 : ℝ) * Real.sin θ ^ 15 * Real.cos θ ^ 7) =
        fun θ ↦ 2640 * (Real.sin θ ^ 15 * Real.cos θ ^ 7) := funext fun θ ↦ by ring
    rw [hpull, intervalIntegral.integral_const_mul, integral_sin_pow_15_mul_cos_pow_7]
    norm_num
  rw [hcalc, ENNReal.ofReal_one]

/-! ### Part 3: Jacobian Helpers and Invariance under `IsGeneratedJordanAut` -/

private theorem oct_one_ne_zero : (1 : DivisionOctonionReal) ≠ 0 := by
  intro h
  have htr := congrArg CayleyDickson.trace h
  norm_num [CayleyDickson.trace_one] at htr

private theorem oct_inv_ne_zero {x : DivisionOctonionReal} (hx : x ≠ 0) : x⁻¹ ≠ 0 := by
  intro h0
  have hm := CayleyDickson.mul_inv_cancel₀ hx
  rw [h0, mul_zero] at hm
  exact oct_one_ne_zero hm.symm

private theorem oct_inv_inv {x : DivisionOctonionReal} (hx : x ≠ 0) : (x⁻¹)⁻¹ = x := by
  have hl := CayleyDickson.inv_mul_cancel_left₀ (hx := oct_inv_ne_zero hx) (y := x)
  rw [CayleyDickson.inv_mul_cancel₀ hx, mul_one] at hl
  exact hl

private theorem norm_oct_star (z : DivisionOctonionReal) : ‖star z‖ = ‖z‖ := by
  rw [CayleyDickson.norm_eq_sqrt_normSq, CayleyDickson.norm_eq_sqrt_normSq,
    CayleyDickson.normSq_star]

private theorem abs_det_eq_pow_eight_of_norm_eq
    (A : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal)
    {c : ℝ} (hc : 0 < c) (hnorm : ∀ x, ‖A x‖ = c * ‖x‖) :
    |A.det| = c ^ 8 := by
  let U : DivisionOctonionReal →ₗᵢ[ℝ] DivisionOctonionReal :=
    { toLinearMap := c⁻¹ • A
      norm_map' := fun x ↦ by
        simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), hnorm,
          inv_mul_cancel_left₀ hc.ne'] }
  let e : OrthonormalBasis (Fin 8) ℝ DivisionOctonionReal :=
    (EuclideanSpace.basisFun (Fin 8) ℝ).map linearIsometryEquivTuple.symm
  let M : Matrix (Fin 8) (Fin 8) ℝ := LinearMap.toMatrix e.toBasis e.toBasis U.toLinearMap
  have hMTM : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, M, LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    have hinner := U.inner_map_map (e i) (e j)
    rw [← e.sum_inner_mul_inner (U (e i)) (U (e j))] at hinner
    simpa [orthonormal_iff_ite.mp e.orthonormal i j, real_inner_comm] using hinner
  have hdetU_sq : M.det ^ 2 = 1 := by
    calc M.det ^ 2 = M.det * M.det := sq _
      _ = Mᵀ.det * M.det := by rw [Matrix.det_transpose]
      _ = (Mᵀ * M).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hMTM, Matrix.det_one]
  have hdetU_abs : |U.toLinearMap.det| = 1 := by
    rw [← LinearMap.det_toMatrix e.toBasis U.toLinearMap]
    change |M.det| = 1
    rcases sq_eq_one_iff.mp hdetU_sq with h | h <;> simp [h]
  have hA : A = c • U.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    simp [U, smul_smul, mul_inv_cancel₀ hc.ne']
  rw [hA, LinearMap.det_smul, DivisionOctonionReal.finrank_eq_eight, abs_mul,
    abs_of_pos (pow_pos hc 8), hdetU_abs, mul_one]

private theorem det_block_lower_octPair
    (L : EuclideanSpace ℝ (Fin 16) →ₗ[ℝ] EuclideanSpace ℝ (Fin 16))
    (A C D : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal)
    (hL : ∀ x y, octPairEquiv (L (octPairEquiv.symm (x, y))) = (A x, C x + D y)) :
    L.det = A.det * D.det := by
  let e : Module.Basis (Fin 8) ℝ DivisionOctonionReal :=
    ((EuclideanSpace.basisFun (Fin 8) ℝ).map linearIsometryEquivTuple.symm).toBasis
  let bProd : Module.Basis (Fin 8 ⊕ Fin 8) ℝ (DivisionOctonionReal × DivisionOctonionReal) :=
    e.prod e
  let b : Module.Basis (Fin 8 ⊕ Fin 8) ℝ (EuclideanSpace ℝ (Fin 16)) :=
    bProd.map octPairEquiv.symm
  have hmat : LinearMap.toMatrix b b L =
      Matrix.fromBlocks (LinearMap.toMatrix e e A) 0
        (LinearMap.toMatrix e e C) (LinearMap.toMatrix e e D) := by
    ext (i | i) (j | j) <;>
      simp [b, bProd, LinearMap.toMatrix_apply, hL, Matrix.fromBlocks]
  rw [← LinearMap.det_toMatrix b L, hmat, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

private def octStarCLM : DivisionOctonionReal →L[ℝ] DivisionOctonionReal :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x ↦ CayleyDickson.star_smul x r }

private def octInvDeriv (x : DivisionOctonionReal) :
    DivisionOctonionReal →L[ℝ] DivisionOctonionReal :=
  (‖x‖ ^ 2)⁻¹ • octStarCLM - ((2 : ℝ) * (‖x‖ ^ 2)⁻¹ ^ 2) • ((innerSL ℝ x).smulRight (star x))

private theorem hasFDerivAt_octInv {x : DivisionOctonionReal} (hx : x ≠ 0) :
    HasFDerivAt (fun w : DivisionOctonionReal ↦ w⁻¹) (octInvDeriv x) x := by
  have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hnsq : HasFDerivAt (fun w : DivisionOctonionReal ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    dsimp only [id_eq] at h1
    have heq : (fun w : DivisionOctonionReal ↦ ⟪w, w⟫_ℝ) = fun w ↦ ‖w‖ ^ 2 :=
      funext fun w ↦ real_inner_self_eq_norm_sq w
    rw [heq] at h1
    convert h1 using 1
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [two_mul, real_inner_comm]
  have hinv_nsq : HasFDerivAt (fun w : DivisionOctonionReal ↦ (‖w‖ ^ 2)⁻¹)
      (-((‖x‖ ^ 2) ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ x)) x :=
    (hasDerivAt_inv hnx).comp_hasFDerivAt x hnsq
  have heq : (fun w : DivisionOctonionReal ↦ w⁻¹) = fun w ↦ (‖w‖ ^ 2)⁻¹ • octStarCLM w := by
    funext w
    rw [CayleyDickson.inv_def, CayleyDickson.norm_sq_eq_normSq]; rfl
  rw [heq]
  have hsmul := hinv_nsq.smul octStarCLM.hasFDerivAt
  have hder : (‖x‖ ^ 2)⁻¹ • octStarCLM +
      (-((‖x‖ ^ 2) ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ x)).smulRight (octStarCLM x) = octInvDeriv x := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp only [octInvDeriv, octStarCLM, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_smul, sub_eq_add_neg, ← neg_smul, smul_smul]
    congr 1; congr 1; rw [inv_pow]; ring
  rwa [hder] at hsmul

private theorem norm_octInvDeriv {x : DivisionOctonionReal} (hx : x ≠ 0)
    (h : DivisionOctonionReal) :
    ‖octInvDeriv x h‖ = (‖x‖ ^ 2)⁻¹ * ‖h‖ := by
  have hnx_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  set y : DivisionOctonionReal := h - (2 * ⟪x, h⟫_ℝ / ‖x‖ ^ 2) • x
  have hval : octInvDeriv x h = (‖x‖ ^ 2)⁻¹ • star y := by
    simp only [octInvDeriv, y, FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply, octStarCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      star_sub, CayleyDickson.star_smul, smul_sub, smul_smul]
    congr 2; field_simp [hnx_pos.ne']
  have hy_norm : ‖y‖ ^ 2 = ‖h‖ ^ 2 := by
    simp only [y, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      mul_pow, sq_abs, real_inner_comm h x]
    field_simp [hnx_pos.ne']; ring
  have hy : ‖y‖ = ‖h‖ := by nlinarith [norm_nonneg y, norm_nonneg h]
  rw [hval, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le), norm_oct_star, hy]

private theorem measurePreserving_of_chart_change {Φ : JordanAut}
    {U : Set (EuclideanSpace ℝ (Fin 16))} (hU_meas : MeasurableSet U)
    (hU_compl : volume Uᶜ = 0)
    {F : EuclideanSpace ℝ (Fin 16) → EuclideanSpace ℝ (Fin 16)}
    {F' : EuclideanSpace ℝ (Fin 16) → EuclideanSpace ℝ (Fin 16) →L[ℝ] EuclideanSpace ℝ (Fin 16)}
    (hF_deriv : ∀ v ∈ U, HasFDerivAt F (F' v) v)
    (hF_inj : InjOn F U)
    (hF_img_compl : volume (F '' U)ᶜ = 0)
    (hF_chart : ∀ v ∈ U, Φ.toPlane (octChartMap v) = octChartMap (F v))
    (hF_jac : ∀ v ∈ U, |(F' v).det| * octChartDensity (F v) = octChartDensity v) :
    MeasurePreserving Φ.toPlane octonionicProjectiveMeasure octonionicProjectiveMeasure := by
  have hmeas_Φ : Measurable Φ.toPlane := (continuous_toPlane Φ).measurable
  refine ⟨hmeas_Φ, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas_Φ hA, octonionicProjectiveMeasure_def,
    Measure.map_apply measurable_octChartMap (hmeas_Φ hA),
    Measure.map_apply measurable_octChartMap hA,
    octChartMeasure_def,
    withDensity_apply _ (measurable_octChartMap (hmeas_Φ hA)),
    withDensity_apply _ (measurable_octChartMap hA),
    ← lintegral_indicator (measurable_octChartMap (hmeas_Φ hA)),
    ← lintegral_indicator (measurable_octChartMap hA)]
  have hU_ae : ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin 16))), v ∈ U :=
    ae_iff.mpr hU_compl
  have hFU_ae : ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin 16))), w ∈ F '' U :=
    ae_iff.mpr hF_img_compl
  have hvolU : (volume : Measure (EuclideanSpace ℝ (Fin 16))).restrict U = volume :=
    Measure.restrict_eq_self_of_ae_mem hU_ae
  have hvolFU : (volume : Measure (EuclideanSpace ℝ (Fin 16))).restrict (F '' U) = volume :=
    Measure.restrict_eq_self_of_ae_mem hFU_ae
  have hlhs : ∫⁻ v, (octChartMap ⁻¹' (Φ.toPlane ⁻¹' A)).indicator
        (fun v ↦ ENNReal.ofReal (octChartDensity v)) v =
      ∫⁻ v in U, (octChartMap ⁻¹' (Φ.toPlane ⁻¹' A)).indicator
        (fun v ↦ ENNReal.ofReal (octChartDensity v)) v := by
    rw [hvolU]
  have hrhs : ∫⁻ w, (octChartMap ⁻¹' A).indicator
        (fun w ↦ ENNReal.ofReal (octChartDensity w)) w =
      ∫⁻ w in F '' U, (octChartMap ⁻¹' A).indicator
        (fun w ↦ ENNReal.ofReal (octChartDensity w)) w := by
    rw [hvolFU]
  rw [hlhs, hrhs, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU_meas
    (fun v hv ↦ (hF_deriv v hv).hasFDerivWithinAt) hF_inj]
  refine setLIntegral_congr_fun hU_meas fun v hv ↦ ?_
  have hmem : v ∈ octChartMap ⁻¹' (Φ.toPlane ⁻¹' A) ↔ F v ∈ octChartMap ⁻¹' A := by
    change Φ.toPlane (octChartMap v) ∈ A ↔ octChartMap (F v) ∈ A
    rw [hF_chart v hv]
  by_cases h : F v ∈ octChartMap ⁻¹' A
  · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h,
      ← ENNReal.ofReal_mul (abs_nonneg _), hF_jac v hv]
  · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h, mul_zero]

private theorem measurePreserving_of_linearIsometry {Φ : JordanAut}
    (U : EuclideanSpace ℝ (Fin 16) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 16))
    (hchart : ∀ v, Φ.toPlane (octChartMap v) = octChartMap (U v)) :
    MeasurePreserving Φ.toPlane octonionicProjectiveMeasure octonionicProjectiveMeasure := by
  have hmeas_Φ : Measurable Φ.toPlane := (continuous_toPlane Φ).measurable
  refine ⟨hmeas_Φ, ?_⟩
  have hU_chart : MeasurePreserving U octChartMeasure octChartMeasure := by
    refine ⟨U.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply U.continuous.measurable hs, octChartMeasure_def,
      withDensity_apply _ (U.continuous.measurable hs), withDensity_apply _ hs]
    have hmp := U.measurePreserving
    have hdens : ∀ v, ENNReal.ofReal (octChartDensity v) = ENNReal.ofReal (octChartDensity (U v)) :=
      fun v ↦ by simp only [octChartDensity_def, U.norm_map]
    calc ∫⁻ v in U ⁻¹' s, ENNReal.ofReal (octChartDensity v)
        = ∫⁻ v in U ⁻¹' s, ENNReal.ofReal (octChartDensity (U v)) :=
          setLIntegral_congr_fun (U.continuous.measurable hs) fun v _ ↦ hdens v
      _ = ∫⁻ w in s, ENNReal.ofReal (octChartDensity w) := by
          rw [← hmp.setLIntegral_comp_preimage_emb U.toHomeomorph.measurableEmbedding
            (fun w ↦ ENNReal.ofReal (octChartDensity w)) s]
  rw [octonionicProjectiveMeasure_def, Measure.map_map hmeas_Φ measurable_octChartMap]
  have hcomp : Φ.toPlane ∘ octChartMap = octChartMap ∘ U := funext hchart
  rw [hcomp, ← Measure.map_map measurable_octChartMap U.continuous.measurable, hU_chart.map_eq]

private def octPairLinearIsometry
    (M : (DivisionOctonionReal × DivisionOctonionReal) ≃ₗ[ℝ]
      (DivisionOctonionReal × DivisionOctonionReal))
    (hM : ∀ p, ‖(M p).1‖ ^ 2 + ‖(M p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :
    EuclideanSpace ℝ (Fin 16) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 16) :=
  let L := (octPairEquiv.trans M).trans octPairEquiv.symm
  { toLinearEquiv := L
    norm_map' := fun v ↦ by
      have hsq : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_sq_octPairEquiv, norm_sq_octPairEquiv]
        have hL : octPairEquiv (L v) = M (octPairEquiv v) := by simp [L]
        rw [hL]
        exact hM (octPairEquiv v)
      nlinarith [norm_nonneg (L v), norm_nonneg v] }

private theorem measurePreserving_triality0 (u : DivisionOctonionReal) (hu : ‖u‖ = 1) :
    MeasurePreserving (triality0 u hu).toPlane
      octonionicProjectiveMeasure octonionicProjectiveMeasure := by
  let M : (DivisionOctonionReal × DivisionOctonionReal) ≃ₗ[ℝ]
      (DivisionOctonionReal × DivisionOctonionReal) :=
    { toFun := fun p ↦ (p.1 * star u, p.2 * u)
      invFun := fun p ↦ (p.1 * u, p.2 * star u)
      map_add' := fun p q ↦ by simp [add_mul]
      map_smul' := fun r p ↦ by simp [smul_mul_assoc]
      left_inv := fun p ↦ by
        have hn : CayleyDickson.normSq u = 1 := by
          rw [← CayleyDickson.norm_sq_eq_normSq, hu, one_pow]
        exact Prod.ext (by simp [CayleyDickson.mul_star_mul_right, hn])
          (by simp [CayleyDickson.mul_mul_star_right, hn])
      right_inv := fun p ↦ by
        have hn : CayleyDickson.normSq u = 1 := by
          rw [← CayleyDickson.norm_sq_eq_normSq, hu, one_pow]
        exact Prod.ext (by simp [CayleyDickson.mul_mul_star_right, hn])
          (by simp [CayleyDickson.mul_star_mul_right, hn]) }
  let U := octPairLinearIsometry M fun p ↦ by simp [M, norm_mul, hu]
  refine measurePreserving_of_linearIsometry U fun v ↦ ?_
  set x := (octPairEquiv v).1
  set y := (octPairEquiv v).2
  have hU : octPairEquiv (U v) = (x * star u, y * u) := by
    simp [U, octPairLinearIsometry, M, x, y]
  have hpos : 0 < ((triality0 u hu).toPlane (octChartMap v)).1.diag 0 := by
    rw [JordanAut.toPlane_coe, triality0_diag, octChartMap_def]
    exact affineChartPoint_diag_zero_pos x y
  rw [eq_affineChartPoint_of_diag_zero_pos hpos]; rw [octChartMap_def (U v), hU]
  have hS_pos : 0 < 1 + ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
  congr 1
  · simp [octChartMap_def, affineChartPoint_offDiag, smul_mul_assoc, smul_smul,
      mul_inv_cancel₀ hS_pos.ne', x, y]
  · simp [octChartMap_def, affineChartPoint_offDiag, mul_smul_comm, CayleyDickson.star_smul,
      star_mul, star_star, smul_smul, mul_inv_cancel₀ hS_pos.ne', x, y]

private theorem measurePreserving_swap12Aut :
    MeasurePreserving swap12Aut.toPlane
      octonionicProjectiveMeasure octonionicProjectiveMeasure := by
  let U := octPairLinearIsometry
    (LinearEquiv.prodComm ℝ DivisionOctonionReal DivisionOctonionReal) fun p ↦ by
      simp [Prod.swap]; ring
  refine measurePreserving_of_linearIsometry U fun v ↦ ?_
  set x := (octPairEquiv v).1
  set y := (octPairEquiv v).2
  have hU : octPairEquiv (U v) = (y, x) := by simp [U, octPairLinearIsometry, Prod.swap, x, y]
  have hpos : 0 < (swap12Aut.toPlane (octChartMap v)).1.diag 0 := by
    rw [JordanAut.toPlane_coe, swap12Aut_diag, Matrix.cons_val_zero, octChartMap_def]
    exact affineChartPoint_diag_zero_pos x y
  rw [eq_affineChartPoint_of_diag_zero_pos hpos]; rw [octChartMap_def (U v), hU]
  have hS_pos : 0 < 1 + ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
  congr 1
  · simp [octChartMap_def, affineChartPoint_offDiag, CayleyDickson.star_smul, star_star,
      smul_smul, mul_inv_cancel₀ hS_pos.ne', x, y]
  · simp [octChartMap_def, affineChartPoint_offDiag, CayleyDickson.star_smul, star_star,
      smul_smul, mul_inv_cancel₀ hS_pos.ne', x, y]

private theorem volume_fst_eq_const (a : DivisionOctonionReal) :
    (volume : Measure (EuclideanSpace ℝ (Fin 16))) { v | (octPairEquiv v).1 = a } = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 16)) :=
    LinearMap.ker ((LinearMap.fst ℝ DivisionOctonionReal DivisionOctonionReal).comp
      octPairEquiv.toLinearMap)
  have hSne : S ≠ ⊤ := by
    intro htop
    have hmem : octPairEquiv.symm (1, 0) ∈ S := by rw [htop]; trivial
    exact oct_one_ne_zero (by simpa [S] using hmem)
  have h0 : (volume : Measure (EuclideanSpace ℝ (Fin 16))) (S : Set _) = 0 :=
    Measure.addHaar_submodule volume S hSne
  have hpre : { v : EuclideanSpace ℝ (Fin 16) | (octPairEquiv v).1 = a } =
      (fun v ↦ v + (-octPairEquiv.symm (a, 0))) ⁻¹' (S : Set _) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, S, LinearMap.mem_ker,
      LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, map_neg, octPairEquiv.apply_symm_apply,
      LinearMap.fst_apply]
    exact ⟨fun h ↦ by rw [h, add_neg_cancel], fun h ↦ eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])⟩
  rw [hpre, measure_preimage_add_right, h0]

private def invChartMap (v : EuclideanSpace ℝ (Fin 16)) : EuclideanSpace ℝ (Fin 16) :=
  octPairEquiv.symm ((octPairEquiv v).1⁻¹, (octPairEquiv v).1⁻¹ * (octPairEquiv v).2)

private theorem invChartMap_invol {v : EuclideanSpace ℝ (Fin 16)}
    (hv : (octPairEquiv v).1 ≠ 0) :
    invChartMap (invChartMap v) = v := by
  apply octPairEquiv.injective
  simp only [invChartMap, octPairEquiv.apply_symm_apply]
  refine Prod.ext (oct_inv_inv hv) ?_
  rw [oct_inv_inv hv]
  exact CayleyDickson.mul_inv_cancel_left₀ (hx := hv) (y := (octPairEquiv v).2)

private def invChartDeriv (v : EuclideanSpace ℝ (Fin 16)) :
    EuclideanSpace ℝ (Fin 16) →L[ℝ] EuclideanSpace ℝ (Fin 16) :=
  let x := (octPairEquiv v).1
  let y := (octPairEquiv v).2
  let E_to_P := octPairEquiv.toLinearMap.toContinuousLinearMap
  let P_to_E := octPairEquiv.symm.toLinearMap.toContinuousLinearMap
  let dxCLM := ContinuousLinearMap.fst ℝ DivisionOctonionReal DivisionOctonionReal
  let dyCLM := ContinuousLinearMap.snd ℝ DivisionOctonionReal DivisionOctonionReal
  P_to_E.comp (((octInvDeriv x).comp dxCLM).prod
    (((CayleyDickson.mulL.flip y).comp ((octInvDeriv x).comp dxCLM)) +
      ((CayleyDickson.mulL x⁻¹).comp dyCLM)) |>.comp E_to_P)

private theorem hasFDerivAt_invChartMap {v : EuclideanSpace ℝ (Fin 16)}
    (hv : (octPairEquiv v).1 ≠ 0) :
    HasFDerivAt invChartMap (invChartDeriv v) v := by
  let E_to_P := octPairEquiv.toLinearMap.toContinuousLinearMap
  let P_to_E := octPairEquiv.symm.toLinearMap.toContinuousLinearMap
  let dxCLM := ContinuousLinearMap.fst ℝ DivisionOctonionReal DivisionOctonionReal
  let dyCLM := ContinuousLinearMap.snd ℝ DivisionOctonionReal DivisionOctonionReal
  have hfst : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 16) ↦ (octPairEquiv w).1)
      (dxCLM.comp E_to_P) v :=
    dxCLM.hasFDerivAt.comp v E_to_P.hasFDerivAt
  have hsnd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 16) ↦ (octPairEquiv w).2)
      (dyCLM.comp E_to_P) v :=
    dyCLM.hasFDerivAt.comp v E_to_P.hasFDerivAt
  have hinv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 16) ↦ (octPairEquiv w).1⁻¹)
      ((octInvDeriv (octPairEquiv v).1).comp (dxCLM.comp E_to_P)) v :=
    (hasFDerivAt_octInv hv).comp v hfst
  have hmul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 16) ↦
      (octPairEquiv w).1⁻¹ * (octPairEquiv w).2)
      ((CayleyDickson.mulL.flip (octPairEquiv v).2).comp
          ((octInvDeriv (octPairEquiv v).1).comp (dxCLM.comp E_to_P)) +
        (CayleyDickson.mulL (octPairEquiv v).1⁻¹).comp (dyCLM.comp E_to_P)) v := by
    have hcomp := (CayleyDickson.mulL.isBoundedBilinearMap.hasFDerivAt
      ((octPairEquiv v).1⁻¹, (octPairEquiv v).2)).comp v (hinv.prodMk hsnd)
    have hfun : ((fun p : DivisionOctonionReal × DivisionOctonionReal ↦
          CayleyDickson.mulL p.1 p.2) ∘ fun w ↦ ((octPairEquiv w).1⁻¹, (octPairEquiv w).2)) =
        fun w ↦ (octPairEquiv w).1⁻¹ * (octPairEquiv w).2 :=
      funext fun w ↦ CayleyDickson.mulL_apply _ _
    rw [hfun] at hcomp
    have hder :
        ((CayleyDickson.mulL.isBoundedBilinearMap.deriv
            ((octPairEquiv v).1⁻¹, (octPairEquiv v).2)).comp
          (((octInvDeriv (octPairEquiv v).1).comp (dxCLM.comp E_to_P)).prod
            (dyCLM.comp E_to_P))) =
        ((CayleyDickson.mulL.flip (octPairEquiv v).2).comp
            ((octInvDeriv (octPairEquiv v).1).comp (dxCLM.comp E_to_P)) +
          (CayleyDickson.mulL (octPairEquiv v).1⁻¹).comp (dyCLM.comp E_to_P)) := by
      refine ContinuousLinearMap.ext fun h ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.flip_apply,
        IsBoundedBilinearMap.deriv_apply, CayleyDickson.mulL_apply]
      exact add_comm _ _
    rwa [hder] at hcomp
  have hpair := P_to_E.hasFDerivAt.comp v (hinv.prodMk hmul)
  have hfun2 : (P_to_E ∘ fun w ↦ ((octPairEquiv w).1⁻¹,
    (octPairEquiv w).1⁻¹ * (octPairEquiv w).2)) =
      invChartMap := rfl
  rw [hfun2] at hpair
  have hder2 : P_to_E.comp
      (((octInvDeriv (octPairEquiv v).1).comp
          ((ContinuousLinearMap.fst ℝ DivisionOctonionReal DivisionOctonionReal).comp E_to_P)).prod
        ((CayleyDickson.mulL.flip (octPairEquiv v).2).comp
            ((octInvDeriv (octPairEquiv v).1).comp
              ((ContinuousLinearMap.fst ℝ DivisionOctonionReal DivisionOctonionReal).comp E_to_P)) +
          (CayleyDickson.mulL (octPairEquiv v).1⁻¹).comp
            ((ContinuousLinearMap.snd ℝ DivisionOctonionReal DivisionOctonionReal).comp E_to_P))) =
      invChartDeriv v := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    rfl
  rwa [hder2] at hpair

private theorem abs_det_invChartDeriv {v : EuclideanSpace ℝ (Fin 16)}
    (hv : (octPairEquiv v).1 ≠ 0) :
    |(invChartDeriv v).det| = ‖(octPairEquiv v).1‖ ^ (-24 : ℝ) := by
  set x := (octPairEquiv v).1
  set y := (octPairEquiv v).2
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hv
  let A : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal := (octInvDeriv x).toLinearMap
  let C : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal :=
    ((CayleyDickson.mulL.flip y).comp (octInvDeriv x)).toLinearMap
  let D : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal :=
    (CayleyDickson.mulL x⁻¹).toLinearMap
  have hdet : (invChartDeriv v).det = A.det * D.det := by
    change (invChartDeriv v).toLinearMap.det = A.det * D.det
    refine det_block_lower_octPair (invChartDeriv v).toLinearMap A C D fun dx dy ↦ ?_
    simp [invChartDeriv, A, C, D, x, y]
  have hA : |A.det| = ((‖x‖ ^ 2)⁻¹) ^ 8 :=
    abs_det_eq_pow_eight_of_norm_eq A (by positivity) (norm_octInvDeriv hv)
  have hD : |D.det| = (‖x‖⁻¹) ^ 8 :=
    abs_det_eq_pow_eight_of_norm_eq D (by positivity) fun dy ↦ by
      simp [D, CayleyDickson.mulL_apply, norm_mul, CayleyDickson.norm_inv]
  rw [hdet, abs_mul, hA, hD, show (-24 : ℝ) = -((24 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hx_pos.le, Real.rpow_natCast]
  field_simp [hx_pos.ne']

private theorem measurePreserving_swap01Aut :
    MeasurePreserving swap01Aut.toPlane
      octonionicProjectiveMeasure octonionicProjectiveMeasure := by
  set U : Set (EuclideanSpace ℝ (Fin 16)) := { v | (octPairEquiv v).1 ≠ 0 }
  have hU_meas : MeasurableSet U :=
    (isClosed_eq (continuous_fst.comp octPairEquiv.toLinearMap.continuous_of_finiteDimensional)
      continuous_const).isOpen_compl.measurableSet
  have hU_compl : volume Uᶜ = 0 := by
    have heq : Uᶜ = { v : EuclideanSpace ℝ (Fin 16) | (octPairEquiv v).1 = 0 } := by
      ext v; simp [U]
    rw [heq]; exact volume_fst_eq_const 0
  have hF_inj : InjOn invChartMap U := fun v₁ hv₁ v₂ hv₂ h ↦ by
    rw [← invChartMap_invol hv₁, ← invChartMap_invol hv₂, h]
  have hF_img : invChartMap '' U = U := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      change (octPairEquiv (invChartMap w)).1 ≠ 0
      simpa [invChartMap] using oct_inv_ne_zero hw
    · intro hv
      have hmem : invChartMap v ∈ U := by
        change (octPairEquiv (invChartMap v)).1 ≠ 0
        simpa [invChartMap] using oct_inv_ne_zero hv
      exact ⟨invChartMap v, hmem, invChartMap_invol hv⟩
  refine measurePreserving_of_chart_change hU_meas hU_compl
    (fun v hv ↦ hasFDerivAt_invChartMap hv) hF_inj (by rw [hF_img]; exact hU_compl) ?_ ?_
  · intro v hv
    set x := (octPairEquiv v).1
    set y := (octPairEquiv v).2
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hv
    have hS_pos : 0 < 1 + ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
    have hpos : 0 < (swap01Aut.toPlane (octChartMap v)).1.diag 0 := by
      rw [JordanAut.toPlane_coe, swap01Aut_diag, Matrix.cons_val_zero, octChartMap_def,
        affineChartPoint_diag, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact div_pos (pow_pos hx_pos 2) hS_pos
    rw [eq_affineChartPoint_of_diag_zero_pos hpos]; rw [octChartMap_def (invChartMap v)]
    have hpair : octPairEquiv (invChartMap v) = (x⁻¹, x⁻¹ * y) := by simp [invChartMap, x, y]
    rw [hpair]
    congr 1
    · simp only [JordanAut.toPlane_coe, swap01Aut_diag, swap01Aut_offDiag, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, octChartMap_def,
        affineChartPoint_diag, affineChartPoint_offDiag, Matrix.cons_val_one,
        CayleyDickson.star_smul, smul_smul, CayleyDickson.inv_def,
        ← CayleyDickson.norm_sq_eq_normSq]
      congr 1; dsimp only [x, y]; field_simp [hS_pos.ne', hx_pos.ne']
    · simp only [JordanAut.toPlane_coe, swap01Aut_diag, swap01Aut_offDiag, Matrix.cons_val_zero,
        Matrix.cons_val_one, octChartMap_def, affineChartPoint_diag, affineChartPoint_offDiag,
        CayleyDickson.star_smul, star_star, smul_smul, CayleyDickson.inv_def,
        ← CayleyDickson.norm_sq_eq_normSq, smul_mul_assoc]
      congr 1; dsimp only [x, y]; field_simp [hS_pos.ne', hx_pos.ne']
  · intro v hv
    set x := (octPairEquiv v).1
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hv
    have hS_pos : 0 < 1 + ‖v‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    rw [abs_det_invChartDeriv hv, octChartDensity_def, octChartDensity_def]
    have hnormF : 1 + ‖invChartMap v‖ ^ 2 = ‖x‖ ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) := by
      rw [norm_sq_octPairEquiv (invChartMap v), norm_sq_octPairEquiv v]
      have hpair : octPairEquiv (invChartMap v) = (x⁻¹, x⁻¹ * (octPairEquiv v).2) := by
        simp [invChartMap, x]
      rw [hpair, norm_mul, CayleyDickson.norm_inv,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
      field_simp [hx_pos.ne']; ring
    rw [hnormF, Real.mul_rpow (Real.rpow_nonneg hx_pos.le _) hS_pos.le, ← Real.rpow_mul hx_pos.le,
      show (-2 : ℝ) * (-12 : ℝ) = 24 by norm_num]
    have hcancel : ‖x‖ ^ (-24 : ℝ) * ‖x‖ ^ (24 : ℝ) = 1 := by
      rw [← Real.rpow_add hx_pos]; simp
    calc ‖x‖ ^ (-24 : ℝ) * (octNormalizingConst * (‖x‖ ^ (24 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-12 : ℝ)))
        = (‖x‖ ^ (-24 : ℝ) * ‖x‖ ^ (24 : ℝ)) * (octNormalizingConst * (1 +
          ‖v‖ ^ 2) ^ (-12 : ℝ)) := by
          ring
      _ = octNormalizingConst * (1 + ‖v‖ ^ 2) ^ (-12 : ℝ) := by rw [hcancel, one_mul]

private theorem rot01_z_inv_mul {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    {x : DivisionOctonionReal} (hz : c • (1 : DivisionOctonionReal) - s • x ≠ 0) :
    (c • (1 : DivisionOctonionReal) - s • x)⁻¹ * (s • 1 + c • x) =
      (-(c / s)) • 1 + s⁻¹ • (c • 1 - s • x)⁻¹ := by
  set z : DivisionOctonionReal := c • 1 - s • x
  have hmul : s • (z * ((-(c / s)) • 1 + s⁻¹ • z⁻¹)) = s • (s • 1 + c • x) := by
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, CayleyDickson.mul_inv_cancel₀ hz,
      smul_add, smul_smul, smul_smul, mul_neg, mul_div_cancel₀ _ hs, mul_inv_cancel₀ hs, one_smul]
    simp only [z, smul_sub, smul_smul, smul_add]
    have h1 : (-c * c) • (1 : DivisionOctonionReal) + 1 = (s * s) • 1 := by
      nth_rw 2 [← one_smul ℝ (1 : DivisionOctonionReal)]
      rw [← add_smul]
      congr 1; nlinarith
    rw [sub_add_eq_add_sub, h1, sub_eq_add_neg, ← neg_smul, show -(-c * s) = s * c by ring]
  have hmul' : z * ((-(c / s)) • 1 + s⁻¹ • z⁻¹) = s • 1 + c • x :=
    smul_right_injective DivisionOctonionReal hs hmul
  rw [← hmul']
  exact CayleyDickson.inv_mul_cancel_left₀ (hx := hz) (y := (-(c / s)) • 1 + s⁻¹ • z⁻¹)

private theorem measurePreserving_rot01Aut (θ : ℝ) :
    MeasurePreserving (rot01Aut θ).toPlane
      octonionicProjectiveMeasure octonionicProjectiveMeasure := by
  set c := Real.cos θ
  set s := Real.sin θ
  have hc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  by_cases hs : s = 0
  · have hc_sq : c ^ 2 = 1 := by nlinarith
    have hc_abs : |c| = 1 := by rcases sq_eq_one_iff.mp hc_sq with h | h <;> simp [h]
    let M : (DivisionOctonionReal × DivisionOctonionReal) ≃ₗ[ℝ]
        (DivisionOctonionReal × DivisionOctonionReal) :=
      { toFun := fun p ↦ (p.1, c • p.2)
        invFun := fun p ↦ (p.1, c • p.2)
        map_add' := fun p q ↦ by simp [smul_add]
        map_smul' := fun r p ↦ Prod.ext rfl (smul_comm c r p.2)
        left_inv := fun p ↦ Prod.ext rfl (by dsimp only; rw [smul_smul, ← sq, hc_sq, one_smul])
        right_inv := fun p ↦ Prod.ext rfl (by dsimp only; rw [smul_smul, ← sq, hc_sq, one_smul]) }
    let U := octPairLinearIsometry M fun p ↦ by
      simp [M, norm_smul, Real.norm_eq_abs, hc_abs]
    refine measurePreserving_of_linearIsometry U fun v ↦ ?_
    set x := (octPairEquiv v).1
    set y := (octPairEquiv v).2
    have hU : octPairEquiv (U v) = (x, c • y) := by simp [U, octPairLinearIsometry, M, x, y]
    have hS_pos : 0 < 1 + ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
    have hpos : 0 < ((rot01Aut θ).toPlane (octChartMap v)).1.diag 0 := by
      rw [JordanAut.toPlane_coe, rot01Aut_diag, Matrix.cons_val_zero, octChartMap_def,
        affineChartPoint_diag, Matrix.cons_val_zero]
      simp only [c, s] at hs hc_sq
      rw [hs, hc_sq]
      simpa using div_pos one_pos hS_pos
    rw [eq_affineChartPoint_of_diag_zero_pos hpos]; rw [octChartMap_def (U v), hU]
    simp only [JordanAut.toPlane_coe, rot01Aut_diag, rot01Aut_offDiag, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      octChartMap_def, affineChartPoint_diag, affineChartPoint_offDiag]
    simp only [c, s] at hs hc_sq
    rw [hs, hc_sq]
    congr 1
    · dsimp only [x, y] at hS_pos ⊢
      simp only [mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_pow two_ne_zero, zero_smul,
        zero_add, one_div, inv_inv, smul_smul]
      rw [mul_inv_cancel₀ hS_pos.ne', one_smul]
    · dsimp only [c, x, y]
      simp only [mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_pow two_ne_zero, zero_smul,
        CayleyDickson.star_smul, star_star, one_div, inv_inv, smul_smul]
      congr 1; field_simp [hS_pos.ne']
  · let A₁_lin : EuclideanSpace ℝ (Fin 16) →L[ℝ] EuclideanSpace ℝ (Fin 16) :=
      LinearMap.toContinuousLinearMap
        (octPairEquiv.symm.toLinearMap.comp
          ((LinearMap.prod ((-s) • LinearMap.fst ℝ DivisionOctonionReal DivisionOctonionReal)
            (LinearMap.snd ℝ DivisionOctonionReal DivisionOctonionReal)).comp
            octPairEquiv.toLinearMap))
    let A₂_lin : EuclideanSpace ℝ (Fin 16) →L[ℝ] EuclideanSpace ℝ (Fin 16) :=
      LinearMap.toContinuousLinearMap
        (octPairEquiv.symm.toLinearMap.comp
          ((LinearMap.prod (s⁻¹ • LinearMap.fst ℝ DivisionOctonionReal DivisionOctonionReal)
            (LinearMap.snd ℝ DivisionOctonionReal DivisionOctonionReal)).comp
            octPairEquiv.toLinearMap))
    let b₁ : EuclideanSpace ℝ (Fin 16) := octPairEquiv.symm (c • (1 : DivisionOctonionReal), 0)
    let b₂ : EuclideanSpace ℝ (Fin 16) :=
      octPairEquiv.symm ((-(c / s)) • (1 : DivisionOctonionReal), 0)
    let A₁ : EuclideanSpace ℝ (Fin 16) → EuclideanSpace ℝ (Fin 16) := fun v ↦ b₁ + A₁_lin v
    let A₂ : EuclideanSpace ℝ (Fin 16) → EuclideanSpace ℝ (Fin 16) := fun v ↦ b₂ + A₂_lin v
    let F : EuclideanSpace ℝ (Fin 16) → EuclideanSpace ℝ (Fin 16) := fun v ↦ A₂ (invChartMap (A₁ v))
    let F' : EuclideanSpace ℝ (Fin 16) →
        EuclideanSpace ℝ (Fin 16) →L[ℝ] EuclideanSpace ℝ (Fin 16) :=
      fun v ↦ A₂_lin.comp ((invChartDeriv (A₁ v)).comp A₁_lin)
    have hA₁_pair : ∀ v, octPairEquiv (A₁ v) =
        (c • 1 - s • (octPairEquiv v).1, (octPairEquiv v).2) := fun v ↦ by
      simp [A₁, A₁_lin, b₁, sub_eq_add_neg, neg_smul]
    have hA₂_pair : ∀ u, octPairEquiv (A₂ u) =
        ((-(c / s)) • 1 + s⁻¹ • (octPairEquiv u).1, (octPairEquiv u).2) := fun u ↦ by
      simp [A₂, A₂_lin, b₂]
    set U : Set (EuclideanSpace ℝ (Fin 16)) :=
      { v | c • (1 : DivisionOctonionReal) - s • (octPairEquiv v).1 ≠ 0 }
    have hU_meas : MeasurableSet U := by
      have hfst : Continuous (fun v : EuclideanSpace ℝ (Fin 16) ↦ (octPairEquiv v).1) :=
        continuous_fst.comp octPairEquiv.toLinearMap.continuous_of_finiteDimensional
      have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 16) ↦
          c • (1 : DivisionOctonionReal) - s • (octPairEquiv v).1) :=
        continuous_const.sub (hfst.const_smul s)
      exact (isClosed_eq hcont continuous_const).isOpen_compl.measurableSet
    have hU_compl : volume Uᶜ = 0 := by
      have heq : Uᶜ = { v : EuclideanSpace ℝ (Fin 16) | (octPairEquiv v).1 = (c / s) • 1 } := by
        ext v
        simp only [U, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
        constructor
        · intro h
          have h1 : s • (octPairEquiv v).1 = c • (1 : DivisionOctonionReal) :=
            (sub_eq_zero.mp h).symm
          calc (octPairEquiv v).1 = s⁻¹ • (s • (octPairEquiv v).1) := by
                rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
            _ = (c / s) • 1 := by rw [h1, smul_smul, div_eq_inv_mul]
        · intro h
          rw [h, smul_smul, mul_div_cancel₀ _ hs, sub_self]
      rw [heq]; exact volume_fst_eq_const ((c / s) • 1)
    have hF_deriv : ∀ v ∈ U, HasFDerivAt F (F' v) v := fun v hv ↦ by
      have hA1_d : HasFDerivAt A₁ A₁_lin v := by
        have h := (hasFDerivAt_const b₁ v).add A₁_lin.hasFDerivAt
        rwa [zero_add] at h
      have hA2_d : HasFDerivAt A₂ A₂_lin (invChartMap (A₁ v)) := by
        have h := (hasFDerivAt_const b₂ (invChartMap (A₁ v))).add A₂_lin.hasFDerivAt
        rwa [zero_add] at h
      have hinv_d : HasFDerivAt invChartMap (invChartDeriv (A₁ v)) (A₁ v) :=
        hasFDerivAt_invChartMap (by rw [hA₁_pair]; exact hv)
      have hcomp : HasFDerivAt (fun v ↦ invChartMap (A₁ v))
          ((invChartDeriv (A₁ v)).comp A₁_lin) v := hinv_d.comp v hA1_d
      exact HasFDerivAt.comp (g := A₂) (f := fun v ↦ invChartMap (A₁ v)) v hA2_d hcomp
    have hA1_inj : Function.Injective A₁ := fun v₁ v₂ h ↦ by
      have hp := congrArg octPairEquiv h
      rw [hA₁_pair, hA₁_pair] at hp
      have hp12 := Prod.mk.inj hp
      have h1 : (octPairEquiv v₁).1 = (octPairEquiv v₂).1 :=
        smul_right_injective DivisionOctonionReal hs
          (by linear_combination (norm := module) -hp12.1)
      exact octPairEquiv.injective (Prod.ext h1 hp12.2)
    have hA2_inj : Function.Injective A₂ := fun u₁ u₂ h ↦ by
      have hp := congrArg octPairEquiv h
      rw [hA₂_pair, hA₂_pair] at hp
      have hp12 := Prod.mk.inj hp
      have h1 : (octPairEquiv u₁).1 = (octPairEquiv u₂).1 :=
        smul_right_injective DivisionOctonionReal (inv_ne_zero hs)
          (by linear_combination (norm := module) hp12.1)
      exact octPairEquiv.injective (Prod.ext h1 hp12.2)
    have hF_inj : InjOn F U := fun v₁ hv₁ v₂ hv₂ h ↦ by
      have hinv_eq := hA2_inj h
      have hne1 : (octPairEquiv (A₁ v₁)).1 ≠ 0 := by rw [hA₁_pair]; exact hv₁
      have hne2 : (octPairEquiv (A₁ v₂)).1 ≠ 0 := by rw [hA₁_pair]; exact hv₂
      exact hA1_inj (by rw [← invChartMap_invol hne1, ← invChartMap_invol hne2, hinv_eq])
    have hF_img : F '' U = { w : EuclideanSpace ℝ (Fin 16) |
        c • (1 : DivisionOctonionReal) + s • (octPairEquiv w).1 ≠ 0 } := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        change c • (1 : DivisionOctonionReal) + s • (octPairEquiv (F v)).1 ≠ 0
        simp only [F, hA₂_pair, invChartMap, octPairEquiv.apply_symm_apply, hA₁_pair]
        have hsimp : c • (1 : DivisionOctonionReal) +
            s • ((-(c / s)) • 1 + s⁻¹ • (c • 1 - s • (octPairEquiv v).1)⁻¹) =
            (c • 1 - s • (octPairEquiv v).1)⁻¹ := by
          rw [smul_add, smul_smul, smul_smul, mul_neg, mul_div_cancel₀ _ hs, mul_inv_cancel₀ hs,
            one_smul, neg_smul, add_neg_cancel_left]
        rw [hsimp]; exact oct_inv_ne_zero hv
      · intro hw
        set u : DivisionOctonionReal := c • 1 + s • (octPairEquiv w).1
        have hu_ne : u ≠ 0 := hw
        set v : EuclideanSpace ℝ (Fin 16) :=
          octPairEquiv.symm (s⁻¹ • (c • 1 - u⁻¹), u⁻¹ * (octPairEquiv w).2)
        have hA1v : octPairEquiv (A₁ v) = (u⁻¹, u⁻¹ * (octPairEquiv w).2) := by
          rw [hA₁_pair]
          simp only [v, octPairEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hs, one_smul,
            sub_sub_cancel]
        have hv_mem : v ∈ U := by
          change c • 1 - s • (octPairEquiv v).1 ≠ 0
          have hfst : c • 1 - s • (octPairEquiv v).1 = u⁻¹ := by
            have := congrArg Prod.fst (hA₁_pair v)
            rw [hA1v] at this
            exact this.symm
          rw [hfst]
          exact oct_inv_ne_zero hu_ne
        refine ⟨v, hv_mem, ?_⟩
        apply octPairEquiv.injective
        rw [hA₂_pair]
        simp only [invChartMap, octPairEquiv.apply_symm_apply, hA1v, oct_inv_inv hu_ne,
          CayleyDickson.mul_inv_cancel_left₀ (hx := hu_ne) (y := (octPairEquiv w).2)]
        refine Prod.ext ?_ rfl
        simp only [u, smul_add, smul_smul, inv_mul_cancel₀ hs, one_smul]
        rw [← add_assoc, ← add_smul, show -(c / s) + s⁻¹ * c = 0 by field_simp [hs]; ring,
          zero_smul, zero_add]
    have hF_img_compl : volume (F '' U)ᶜ = 0 := by
      rw [hF_img]
      have heq : { w : EuclideanSpace ℝ (Fin 16) |
            c • (1 : DivisionOctonionReal) + s • (octPairEquiv w).1 ≠ 0 }ᶜ =
          { w : EuclideanSpace ℝ (Fin 16) | (octPairEquiv w).1 = (-(c / s)) • 1 } := by
        ext w
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
        constructor
        · intro h
          have h1 : s • (octPairEquiv w).1 = (-c) • (1 : DivisionOctonionReal) := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h
          calc (octPairEquiv w).1 = s⁻¹ • (s • (octPairEquiv w).1) := by
                rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
            _ = (-(c / s)) • 1 := by rw [h1, smul_smul]; congr 1; field_simp [hs]
        · intro h
          rw [h, smul_smul, mul_neg, mul_div_cancel₀ _ hs, neg_smul, add_neg_cancel]
      rw [heq]; exact volume_fst_eq_const ((-(c / s)) • 1)
    have hdetA1A2 : |A₂_lin.det| * |A₁_lin.det| = 1 := by
      have h1 : A₁_lin.det = (-s) ^ 8 := by
        change A₁_lin.toLinearMap.det = (-s) ^ 8
        rw [det_block_lower_octPair A₁_lin.toLinearMap ((-s) • LinearMap.id) 0 LinearMap.id
          (fun x y ↦ by simp [A₁_lin]), LinearMap.det_smul, LinearMap.det_id,
          DivisionOctonionReal.finrank_eq_eight, mul_one, mul_one]
      have h2 : A₂_lin.det = (s⁻¹) ^ 8 := by
        change A₂_lin.toLinearMap.det = (s⁻¹) ^ 8
        rw [det_block_lower_octPair A₂_lin.toLinearMap (s⁻¹ • LinearMap.id) 0 LinearMap.id
          (fun x y ↦ by simp [A₂_lin]), LinearMap.det_smul, LinearMap.det_id,
          DivisionOctonionReal.finrank_eq_eight, mul_one, mul_one]
      rw [h1, h2, abs_pow, abs_pow, abs_inv, abs_neg, ← mul_pow,
        inv_mul_cancel₀ (abs_ne_zero.mpr hs), one_pow]
    refine measurePreserving_of_chart_change hU_meas hU_compl hF_deriv hF_inj hF_img_compl ?_ ?_
    · intro v hv
      set x := (octPairEquiv v).1
      set y := (octPairEquiv v).2
      set z : DivisionOctonionReal := c • 1 - s • x
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hv
      have hS_pos : 0 < 1 + ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
      have hz_norm : ‖z‖ ^ 2 = c ^ 2 + s ^ 2 * ‖x‖ ^ 2 - c * s * CayleyDickson.trace x := by
        have h1 : z * star z = ‖z‖ ^ 2 • (1 : DivisionOctonionReal) := by
          rw [CayleyDickson.self_mul_star, ← CayleyDickson.norm_sq_eq_normSq]
        have h2 : z * star z =
            (c ^ 2 + s ^ 2 * ‖x‖ ^ 2 - c * s * CayleyDickson.trace x) •
              (1 : DivisionOctonionReal) := by
          simp only [z, star_sub, CayleyDickson.star_smul, star_one, sub_mul, mul_sub,
            smul_mul_assoc, mul_smul_comm, one_mul, mul_one, CayleyDickson.self_mul_star,
            ← CayleyDickson.norm_sq_eq_normSq, smul_smul]
          have htr := CayleyDickson.self_add_star x
          linear_combination (norm := module) -(c * s) • htr
        have h3 := congrArg CayleyDickson.trace (h1.symm.trans h2)
        simp only [_root_.map_smul, CayleyDickson.trace_one, smul_eq_mul] at h3
        linarith
      have hdiag0 : ((rot01Aut θ).toPlane (octChartMap v)).1.diag 0 =
          ‖z‖ ^ 2 / (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        rw [JordanAut.toPlane_coe, rot01Aut_diag, Matrix.cons_val_zero, octChartMap_def,
          affineChartPoint_diag, affineChartPoint_offDiag, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, _root_.map_smul, smul_eq_mul, hz_norm]
        change c ^ 2 * (1 / (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) + s ^ 2 * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) -
          c * s * ((1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹ * CayleyDickson.trace x) =
          (c ^ 2 + s ^ 2 * ‖x‖ ^ 2 - c * s * CayleyDickson.trace x) / (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)
        field_simp [hS_pos.ne']
      have hpos : 0 < ((rot01Aut θ).toPlane (octChartMap v)).1.diag 0 := by
        rw [hdiag0]; exact div_pos (pow_pos hz_pos 2) hS_pos
      rw [eq_affineChartPoint_of_diag_zero_pos hpos]; rw [octChartMap_def (F v)]
      have hFpair : octPairEquiv (F v) = ((-(c / s)) • 1 + s⁻¹ • z⁻¹, z⁻¹ * y) := by
        simp [F, hA₂_pair, invChartMap, hA₁_pair, z, x, y]
      rw [hFpair]
      congr 1
      · rw [← rot01_z_inv_mul hc hs hv, hdiag0, JordanAut.toPlane_coe, rot01Aut_offDiag,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, octChartMap_def,
          affineChartPoint_diag, affineChartPoint_offDiag, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, CayleyDickson.star_smul, CayleyDickson.inv_def,
          ← CayleyDickson.norm_sq_eq_normSq]
        have hnum : star z * (s • (1 : DivisionOctonionReal) + c • x) =
            (c * s * (1 - ‖x‖ ^ 2)) • 1 + c ^ 2 • x - s ^ 2 • star x := by
          simp only [z, star_sub, CayleyDickson.star_smul, star_one, sub_mul, mul_add,
            smul_mul_assoc, mul_smul_comm, one_mul, mul_one, CayleyDickson.star_mul_self,
            ← CayleyDickson.norm_sq_eq_normSq, smul_smul]
          module
        rw [smul_mul_assoc, hnum]
        simp only [smul_add, smul_sub, smul_smul]
        congr 1 <;> [congr 1; skip] <;> congr 1 <;>
          (dsimp only [c, s, x, y, z]; field_simp [hS_pos.ne', hz_pos.ne'])
      · rw [hdiag0]
        simp only [JordanAut.toPlane_coe, rot01Aut_offDiag, Matrix.cons_val_one,
          Matrix.cons_val_zero, octChartMap_def, affineChartPoint_offDiag, star_sub,
          CayleyDickson.star_smul, star_mul, star_star, CayleyDickson.inv_def,
          ← CayleyDickson.norm_sq_eq_normSq, smul_mul_assoc]
        have hnum : star z * y = c • y - s • (star x * y) := by
          simp only [z, star_sub, CayleyDickson.star_smul, star_one, sub_mul, smul_mul_assoc,
            one_mul]
        rw [hnum]
        simp only [smul_sub, smul_smul]
        congr 1 <;> congr 1 <;> (dsimp only [c, s, x, y, z]; field_simp [hS_pos.ne', hz_pos.ne'])
    · intro v hv
      set x := (octPairEquiv v).1
      set y := (octPairEquiv v).2
      set z : DivisionOctonionReal := c • 1 - s • x
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hv
      have hS_pos : 0 < 1 + ‖v‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
      have hF'_det : |(F' v).det| = ‖z‖ ^ (-24 : ℝ) := by
        change |(A₂_lin.toLinearMap.comp ((invChartDeriv (A₁ v)).toLinearMap.comp
          A₁_lin.toLinearMap)).det| = ‖z‖ ^ (-24 : ℝ)
        rw [LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul]
        have hA1_ne : (octPairEquiv (A₁ v)).1 ≠ 0 := by rw [hA₁_pair]; exact hv
        have hinv_det : |(invChartDeriv (A₁ v)).toLinearMap.det| = ‖z‖ ^ (-24 : ℝ) := by
          simpa [hA₁_pair, z, x] using abs_det_invChartDeriv hA1_ne
        rw [hinv_det]
        calc |A₂_lin.toLinearMap.det| * (‖z‖ ^ (-24 : ℝ) * |A₁_lin.toLinearMap.det|)
            = (|A₂_lin.det| * |A₁_lin.det|) * ‖z‖ ^ (-24 : ℝ) := by ring
          _ = ‖z‖ ^ (-24 : ℝ) := by rw [hdetA1A2, one_mul]
      have hFpair : octPairEquiv (F v) = ((-(c / s)) • 1 + s⁻¹ • z⁻¹, z⁻¹ * y) := by
        simp [F, hA₂_pair, invChartMap, hA₁_pair, z, x, y]
      have hx'_eq : (octPairEquiv (F v)).1 = z⁻¹ * (s • (1 : DivisionOctonionReal) + c • x) := by
        rw [hFpair]; exact (rot01_z_inv_mul hc hs hv).symm
      have hy'_eq : (octPairEquiv (F v)).2 = z⁻¹ * y := by rw [hFpair]
      have hnorm_sum : ‖z‖ ^ 2 + ‖s • (1 : DivisionOctonionReal) + c • x‖ ^ 2 = 1 + ‖x‖ ^ 2 := by
        have h1 : z * star z + (s • 1 + c • x) * star (s • 1 + c • x) =
            (‖z‖ ^ 2 + ‖s • (1 : DivisionOctonionReal) + c • x‖ ^ 2) •
              (1 : DivisionOctonionReal) := by
          rw [CayleyDickson.self_mul_star, CayleyDickson.self_mul_star,
            ← CayleyDickson.norm_sq_eq_normSq, ← CayleyDickson.norm_sq_eq_normSq, ← add_smul]
        have h2 : z * star z + (s • 1 + c • x) * star (s • 1 + c • x) =
            (1 + ‖x‖ ^ 2) • (1 : DivisionOctonionReal) := by
          simp only [z, star_sub, star_add, CayleyDickson.star_smul, star_one, sub_mul, add_mul,
            mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            CayleyDickson.self_mul_star, ← CayleyDickson.norm_sq_eq_normSq, smul_smul]
          linear_combination (norm := module) hc • (1 : DivisionOctonionReal) +
            (hc * ‖x‖ ^ 2) • (1 : DivisionOctonionReal)
        have h3 := congrArg CayleyDickson.trace (h1.symm.trans h2)
        simp only [_root_.map_smul, CayleyDickson.trace_one, smul_eq_mul] at h3
        linarith
      have hnormF : 1 + ‖F v‖ ^ 2 = ‖z‖ ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) := by
        rw [norm_sq_octPairEquiv (F v), norm_sq_octPairEquiv v, hx'_eq, hy'_eq,
          norm_mul, norm_mul, CayleyDickson.norm_inv,
          show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz_pos.le, Real.rpow_natCast]
        field_simp [hz_pos.ne']
        linear_combination hnorm_sum
      rw [hF'_det, octChartDensity_def, octChartDensity_def, hnormF,
        Real.mul_rpow (Real.rpow_nonneg hz_pos.le _) hS_pos.le, ← Real.rpow_mul hz_pos.le,
        show (-2 : ℝ) * (-12 : ℝ) = 24 by norm_num]
      have hcancel : ‖z‖ ^ (-24 : ℝ) * ‖z‖ ^ (24 : ℝ) = 1 := by
        rw [← Real.rpow_add hz_pos]; simp
      calc ‖z‖ ^ (-24 : ℝ) * (octNormalizingConst * (‖z‖ ^ (24 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-12 : ℝ)))
          = (‖z‖ ^ (-24 : ℝ) * ‖z‖ ^ (24 : ℝ)) * (octNormalizingConst * (1 +
            ‖v‖ ^ 2) ^ (-12 : ℝ)) := by
            ring
        _ = octNormalizingConst * (1 + ‖v‖ ^ 2) ^ (-12 : ℝ) := by rw [hcancel, one_mul]

/-- **Invariance of `octonionicProjectiveMeasure`**: every generated Jordan automorphism in
`IsGeneratedJordanAut` preserves `octonionicProjectiveMeasure`. -/
theorem measurePreserving_toPlane_of_isGeneratedJordanAut {Φ : JordanAut}
    (hΦ : IsGeneratedJordanAut Φ) :
    MeasurePreserving Φ.toPlane octonionicProjectiveMeasure octonionicProjectiveMeasure := by
  induction hΦ with
  | id =>
    have heq : JordanAut.id.toPlane = id := funext JordanAut.toPlane_id
    rw [heq]; exact MeasurePreserving.id octonionicProjectiveMeasure
  | cycle =>
    rw [← swap12Aut_comp_swap01Aut]
    have hcomp : (swap12Aut.comp swap01Aut).toPlane = swap12Aut.toPlane ∘ swap01Aut.toPlane :=
      funext fun P ↦ JordanAut.toPlane_comp swap12Aut swap01Aut P
    rw [hcomp]
    exact measurePreserving_swap12Aut.comp measurePreserving_swap01Aut
  | swap01 => exact measurePreserving_swap01Aut
  | rot01 θ => exact measurePreserving_rot01Aut θ
  | triality0 u hu => exact measurePreserving_triality0 u hu
  | @comp Ψ Φ _ _ ihΨ ihΦ =>
    have hcomp : (Ψ.comp Φ).toPlane = Ψ.toPlane ∘ Φ.toPlane :=
      funext fun P ↦ JordanAut.toPlane_comp Ψ Φ P
    rw [hcomp]; exact ihΨ.comp ihΦ
  | @symm Φ _ ih =>
    refine ⟨(continuous_toPlane Φ.symm).measurable, ?_⟩
    calc octonionicProjectiveMeasure.map Φ.symm.toPlane
        = (octonionicProjectiveMeasure.map Φ.toPlane).map Φ.symm.toPlane := by rw [ih.map_eq]
      _ = octonionicProjectiveMeasure.map (Φ.symm.toPlane ∘ Φ.toPlane) :=
          Measure.map_map (continuous_toPlane Φ.symm).measurable (continuous_toPlane Φ).measurable
      _ = octonionicProjectiveMeasure.map id := by
          congr 1; funext P; exact Φ.toPlane_symm_apply P
      _ = octonionicProjectiveMeasure := Measure.map_id

/-! ### Part 4: Zonal Distribution and `(α = 7, β = 3)` Zonal Integral Formula -/

/-- The radial distribution of `octonionicDist Q` under `octonionicProjectiveMeasure` is
independent of `Q : CayleyPlane` and equals `(2 Γ(12) / (Γ(8) Γ(4))) sin¹⁵ θ cos⁷ θ dθ` on
`(0, π / 2)`. -/
theorem map_octonionicDist_octonionicProjectiveMeasure (Q : CayleyPlane) :
    octonionicProjectiveMeasure.map (octonionicDist Q) =
      (volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))).withDensity
        fun θ ↦ ENNReal.ofReal ((2 * Real.Gamma 12 / (Real.Gamma 8 * Real.Gamma 4)) *
          Real.sin θ ^ 15 * Real.cos θ ^ 7) := by
  obtain ⟨Φ, hΦ, hQ⟩ := exists_generatedJordanAut_toPlane_eq_basePoint Q
  have hmp := measurePreserving_toPlane_of_isGeneratedJordanAut hΦ
  have hmeas_d : Measurable (octonionicDist basePoint) :=
    (continuous_octonionicDist.comp (continuous_const.prodMk continuous_id)).measurable
  have hcomp : octonionicDist Q = octonionicDist basePoint ∘ Φ.toPlane := by
    funext P
    rw [Function.comp_apply, ← hQ, octonionicDist_toPlane]
  rw [hcomp, ← Measure.map_map hmeas_d (continuous_toPlane Φ).measurable, hmp.map_eq]
  exact map_octonionicDist_basePoint_octonionicProjectiveMeasure

/-- Lebesgue zonal integral formula on `𝕆ℙ²` for any measurable `g : ℝ → ℝ≥0∞`. -/
theorem lintegral_zonal_octonionicProjectiveMeasure (Q : CayleyPlane) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ P, g (octonionicDist Q P) ∂octonionicProjectiveMeasure =
      ENNReal.ofReal (2 * Real.Gamma 12 / (Real.Gamma 8 * Real.Gamma 4)) *
        ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          g θ * ENNReal.ofReal (Real.sin θ ^ 15 * Real.cos θ ^ 7) := by
  have hmeas_d : Measurable (octonionicDist Q) :=
    (continuous_octonionicDist.comp (continuous_const.prodMk continuous_id)).measurable
  rw [← lintegral_map hg hmeas_d, map_octonionicDist_octonionicProjectiveMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hc_pos : 0 ≤ 2 * Real.Gamma 12 / (Real.Gamma 8 * Real.Gamma 4) := by
    rw [octZonalConst_eq]; norm_num
  rw [Pi.mul_apply, mul_assoc (2 * Real.Gamma 12 / (Real.Gamma 8 * Real.Gamma 4)),
    ENNReal.ofReal_mul hc_pos]
  ring

/-- **Zonal integral formula on `𝕆ℙ²`** (`α = 7, β = 3`, real dimension `16`): for any
`Q : CayleyPlane` and any `f : ℝ → ℝ` continuous on `[0, π / 2]`, the integral of
`P ↦ f (octonionicDist Q P)` against `octonionicProjectiveMeasure` equals
`(2 * Γ(12) / (Γ(8) * Γ(4))) * ∫ θ in 0..(π / 2), f θ * sin θ ^ 15 * cos θ ^ 7`. -/
theorem integral_zonal_octonionicProjectiveMeasure (Q : CayleyPlane) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 (Real.pi / 2))) :
    ∫ P, f (octonionicDist Q P) ∂octonionicProjectiveMeasure =
      (2 * Real.Gamma 12 / (Real.Gamma 8 * Real.Gamma 4)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ * Real.sin θ ^ 15 * Real.cos θ ^ 7 := by
  have hmeas_d : AEMeasurable (octonionicDist Q) octonionicProjectiveMeasure :=
    (continuous_octonionicDist.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
  have hf_ae : AEStronglyMeasurable f (octonionicProjectiveMeasure.map (octonionicDist Q)) := by
    rw [map_octonionicDist_octonionicProjectiveMeasure]
    have h1 : AEStronglyMeasurable f (volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))) :=
      (hf.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    exact h1.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← integral_map hmeas_d hf_ae, map_octonionicDist_octonionicProjectiveMeasure,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with θ hθ
  rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
  have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hnonneg : 0 ≤ (2 * Real.Gamma 12 / (Real.Gamma 8 * Real.Gamma 4)) *
      Real.sin θ ^ 15 * Real.cos θ ^ 7 := by
    rw [octZonalConst_eq]; positivity
  rw [ENNReal.toReal_ofReal hnonneg, smul_eq_mul]
  ring

end OctonionicProjectivePlane

end
