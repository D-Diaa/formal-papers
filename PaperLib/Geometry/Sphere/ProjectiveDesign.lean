module

public import PaperLib.Analysis.EquiangularTightFrame.HyperbolicPaired
public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Projective $t$-Designs on the Unit Sphere and Mutually Unbiased Bases

On a finite-dimensional real inner product space `E` of dimension `d`, the directional even moments
of the normalized uniform sphere probability measure `TauCeti.Probability.uniformSphereMeasure E`
satisfy
`∫ u : S(E), ⟪x, u⟫^(2k) dσ(u) = projDesignConst d k * ‖x‖^(2k)`,
where `projDesignConst d k = (∏ i < k, (2i + 1)) / (∏ i < k, (d + 2i))`.

A nonempty finite family `u : ι → E` of unit vectors is a **projective `t`-design**
(`InnerProductGeometry.IsProjectiveDesign u t`) if its empirical directional `2k`-th moments match
the uniform sphere expectation for all `1 ≤ k ≤ t` and all `x : E`. We develop:

1. **Projective design constants** (`InnerProductGeometry.projDesignConst`): definition,
   recurrence, positivity, and closed forms at `k = 0, 1, 2`.
2. **Coordinate-free uniform sphere directional moments**
   (`InnerProductGeometry.integral_inner_pow_two_mul_uniformSphereMeasure`): exact evaluation in
   any nontrivial finite-dimensional real inner product space via `Beta` moments (`d ≥ 2`) and the
   Rademacher law (`d = 1`), plus integrability on the unit sphere.
3. **Projective `t`-designs, polynomial cubature, and Sidelnikov–Welch**
   (`InnerProductGeometry.IsProjectiveDesign`,
   `InnerProductGeometry.projDesignConst_le_average_inner_pow`,
   `InnerProductGeometry.isProjectiveDesign_tfae`,
   `InnerProductGeometry.isProjectiveDesign_tfae_of_orthonormalBasis`): invariance under linear
   isometric equivalences, low-order cubature, the Sidelnikov–Welch lower bound via the
   multinomial feature embedding, and the `TFAE` equivalence between polynomial cubature on
   degree-`2k` homogeneous polynomials (`k ≤ t`), directional moment equality, and equality in the
   Sidelnikov–Welch bound.
4. **Real mutually unbiased bases** (`InnerProductGeometry.AreUnbiased`,
   `InnerProductGeometry.IsMutuallyUnbiasedBases`,
   `InnerProductGeometry.IsMutuallyUnbiasedBases.isProjectiveDesign_two`): `d / 2 + 1` mutually
   unbiased orthonormal bases in an even-dimensional space `E` (`0 < d`) form a projective
   `2`-design.
5. **Non-vacuity and sharpness witnesses** on `EuclideanSpace ℝ (Fin 2)` and
   `EuclideanSpace ℝ (Fin 0)`: a pair of mutually unbiased bases forming a projective `2`-design,
   the standard basis forming a projective `1`-design but failing to be a projective `2`-design,
   and failure of `AreUnbiased` in dimension `0`.
6. **Canonical upstream bridges**: equivalence between projective `t`-designs and antipodal
   spherical `(2 * t)`-designs (`Quadrature.IsSphericalDesign`), and between `AreUnbiased` /
   `IsMutuallyUnbiasedBases` and column families of `Matrix.IsMutuallyUnbiased`.

## Main declarations

* `InnerProductGeometry.projDesignConst`
* `InnerProductGeometry.integrable_inner_pow_uniformSphereMeasure`
* `InnerProductGeometry.integrable_eval_sphere_uniformSphereMeasure`
* `InnerProductGeometry.integral_inner_pow_two_mul_uniformSphereMeasure`
* `InnerProductGeometry.IsProjectiveDesign`
* `InnerProductGeometry.IsProjectiveDesign.average_inner_mul_inner_eq`
* `InnerProductGeometry.IsProjectiveDesign.average_inner_mul_inner_sq_eq`
* `InnerProductGeometry.IsProjectiveDesign.average_eval_eq_integral_uniformSphereMeasure`
* `InnerProductGeometry.projDesignConst_le_average_inner_pow`
* `InnerProductGeometry.isProjectiveDesign_tfae`
* `InnerProductGeometry.isProjectiveDesign_tfae_of_orthonormalBasis`
* `InnerProductGeometry.AreUnbiased`, `InnerProductGeometry.IsMutuallyUnbiasedBases`
* `InnerProductGeometry.IsMutuallyUnbiasedBases.isProjectiveDesign_two`
* `InnerProductGeometry.mubPairFinTwo`,
  `InnerProductGeometry.isProjectiveDesign_two_mubPairFinTwo`,
  `InnerProductGeometry.isProjectiveDesign_one_stdBasisFinTwo`,
  `InnerProductGeometry.not_isProjectiveDesign_two_stdBasisFinTwo`,
  `InnerProductGeometry.not_areUnbiased_finZero`
* `InnerProductGeometry.isProjectiveDesign_of_isSphericalDesign`,
  `InnerProductGeometry.antipodalSphereFamily`,
  `InnerProductGeometry.isSphericalDesign_antipodal_iff_isProjectiveDesign`
* `InnerProductGeometry.areUnbiased_frameCol_iff_isMutuallyUnbiased`,
  `InnerProductGeometry.isMutuallyUnbiasedBases_frameCol_of_isMutuallyUnbiased`,
  `InnerProductGeometry.isMutuallyUnbiasedBases_frameCol_iff`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Module
open scoped InnerProductSpace RealInnerProductSpace BigOperators

namespace InnerProductGeometry

/-! ### Section 1: Projective design constants -/

section DesignConst

/-- The projective `k`-design constant in ambient dimension `d`:
`projDesignConst d k = (∏ i < k, (2i + 1)) / (∏ i < k, (d + 2i))`,
equal to the uniform sphere expectation `∫_{S(E)} ⟪x, u⟫^(2k) dσ(u)` when `‖x‖ = 1` and
`dim E = d ≥ 1`. Totalized to `0` at `d = 0, k ≥ 1` and `1` at `k = 0`. -/
def projDesignConst (d k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1)) /
    (∏ i ∈ Finset.range k, ((d : ℝ) + 2 * (i : ℝ)))

/-- Definitional unfolding of `InnerProductGeometry.projDesignConst`. -/
theorem projDesignConst_def (d k : ℕ) :
    projDesignConst d k =
      (∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1)) /
        (∏ i ∈ Finset.range k, ((d : ℝ) + 2 * (i : ℝ))) :=
  rfl

/-- At `k = 0`, `projDesignConst d 0 = 1` for every `d`. -/
@[simp, grind =]
theorem projDesignConst_zero (d : ℕ) : projDesignConst d 0 = 1 := by
  simp [projDesignConst_def]

/-- At `k = 1`, `projDesignConst d 1 = 1 / d`. -/
theorem projDesignConst_one (d : ℕ) : projDesignConst d 1 = 1 / (d : ℝ) := by
  simp [projDesignConst_def]

/-- At `k = 2`, `projDesignConst d 2 = 3 / (d * (d + 2))`. -/
theorem projDesignConst_two (d : ℕ) :
    projDesignConst d 2 = 3 / ((d : ℝ) * ((d : ℝ) + 2)) := by
  rw [projDesignConst_def, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ]
  norm_num [Finset.range_zero]

/-- Recurrence for `projDesignConst d (k + 1)`. -/
theorem projDesignConst_succ (d k : ℕ) :
    projDesignConst d (k + 1) =
      projDesignConst d k * ((2 * (k : ℝ) + 1) / ((d : ℝ) + 2 * (k : ℝ))) := by
  simp only [projDesignConst_def, Finset.prod_range_succ, div_mul_div_comm]

/-- In positive ambient dimension `0 < d`, `projDesignConst d k` is strictly positive. -/
theorem projDesignConst_pos {d : ℕ} (hd : 0 < d) (k : ℕ) : 0 < projDesignConst d k := by
  rw [projDesignConst_def]
  refine div_pos (Finset.prod_pos fun i _ ↦ by positivity)
    (Finset.prod_pos fun i _ ↦ ?_)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  positivity

/-- For all `d, k : ℕ`, `projDesignConst d k` is nonnegative. -/
theorem projDesignConst_nonneg (d k : ℕ) : 0 ≤ projDesignConst d k := by
  rw [projDesignConst_def]
  exact div_nonneg (Finset.prod_nonneg fun i _ ↦ by positivity)
    (Finset.prod_nonneg fun i _ ↦ by positivity)

/-- In dimension `d = 1`, `projDesignConst 1 k = 1` for every `k`. -/
@[simp]
theorem projDesignConst_one_left (k : ℕ) : projDesignConst 1 k = 1 := by
  rw [projDesignConst_def]
  have hprod : (∏ i ∈ Finset.range k, ((1 : ℝ) + 2 * (i : ℝ))) =
      ∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [Nat.cast_one, hprod, div_self]
  exact (Finset.prod_pos fun i _ ↦ by positivity).ne'

/-- For every `d, k : ℕ`, `projDesignConst d k ≤ 1`. -/
theorem projDesignConst_le_one (d k : ℕ) : projDesignConst d k ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · cases k with
    | zero => simp
    | succ k =>
      have h0 : ∏ i ∈ Finset.range (k + 1), (((0 : ℕ) : ℝ) + 2 * (i : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)
      rw [projDesignConst_def, h0, div_zero]
      exact zero_le_one
  · rw [projDesignConst_def, div_le_one (Finset.prod_pos fun i _ ↦ by
      have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      positivity)]
    have hprod : ∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1) ≤
        ∏ i ∈ Finset.range k, ((d : ℝ) + 2 * (i : ℝ)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        exact mul_le_mul ih (by linarith) (by positivity) (by positivity)
    exact hprod

end DesignConst

/-! ### Section 2: Coordinate-free uniform sphere directional moments -/

section SphereMoments

open TauCeti.Probability

/-- Any natural power of a real linear observable `u ↦ ⟪x, (u : E)⟫_ℝ ^ n` is integrable
under `uniformSphereMeasure E`. -/
theorem integrable_inner_pow_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x : E) (n : ℕ) :
    Integrable (fun u : _root_.Metric.sphere (0 : E) 1 ↦ ⟪x, (u : E)⟫_ℝ ^ n)
      (uniformSphereMeasure E) := by
  have hcont : Continuous (fun u : _root_.Metric.sphere (0 : E) 1 ↦ ⟪x, (u : E)⟫_ℝ ^ n) := by
    fun_prop
  exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma continuous_eval_sphere (d : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      MvPolynomial.eval ((u : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) p) := by
  have heval : (fun u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      MvPolynomial.eval ((u : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) p) =
      fun u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ∑ m ∈ p.support,
        p.coeff m * ∏ i : Fin d, (u : EuclideanSpace ℝ (Fin d)) i ^ m i := by
    funext u
    exact MvPolynomial.eval_eq' _ p
  rw [heval]
  fun_prop

/-- Polynomial evaluation on the Euclidean unit sphere is integrable under
`uniformSphereMeasure (EuclideanSpace ℝ (Fin d))`. -/
theorem integrable_eval_sphere_uniformSphereMeasure {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Integrable (fun u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        MvPolynomial.eval ((u : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) p)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  (continuous_eval_sphere d p).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **Coordinate-free directional even-moment formula** on the unit sphere: for any nontrivial
finite-dimensional real inner product space `E`, vector `x : E`, and `k : ℕ`,
`∫ u : S(E), ⟪x, u⟫^(2k) dσ(u) = projDesignConst (finrank ℝ E) k * ‖x‖^(2k)`. -/
theorem integral_inner_pow_two_mul_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] (x : E) (k : ℕ) :
    ∫ u : _root_.Metric.sphere (0 : E) 1, ⟪x, (u : E)⟫_ℝ ^ (2 * k) ∂uniformSphereMeasure E =
      InnerProductGeometry.projDesignConst (Module.finrank ℝ E) k * ‖x‖ ^ (2 * k) := by
  set d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  by_cases hd1 : d = 1
  · rw [hd1, InnerProductGeometry.projDesignConst_one_left, one_mul]
    have hmap := map_inner_uniformSphereMeasure_eq_map_rademacher_of_finrank_eq_one hd1 x
    have hf : AEStronglyMeasurable (fun y : ℝ ↦ y ^ (2 * k))
        ((uniformSphereMeasure E).map
          (fun u : _root_.Metric.sphere (0 : E) 1 ↦ ⟪x, (u : E)⟫_ℝ)) :=
      (continuous_pow (2 * k)).aestronglyMeasurable
    have hint := integral_map (μ := uniformSphereMeasure E)
      (by fun_prop : Measurable
        fun u : _root_.Metric.sphere (0 : E) 1 ↦ ⟪x, (u : E)⟫_ℝ).aemeasurable
      hf
    have hrad := integral_map (μ := rademacherMeasure)
      (by fun_prop : Measurable fun y : ℝ ↦ ‖x‖ * y).aemeasurable
      ((continuous_pow (2 * k)).aestronglyMeasurable)
    rw [← hint, hmap, hrad]
    have hpow : ∀ y : ℝ, (‖x‖ * y) ^ (2 * k) = ‖x‖ ^ (2 * k) * (y ^ 2) ^ k := fun y ↦ by
      rw [mul_pow, pow_mul y 2 k]
    simp_rw [hpow, integral_const_mul]
    have hy2 : ∫ y : ℝ, (y ^ 2) ^ k ∂rademacherMeasure = 1 := by
      rw [integral_rademacherMeasure]
      norm_num
    rw [hy2, mul_one]
  · have hd2 : 2 ≤ d := by omega
    have hα : (0 : ℝ) < 1 / 2 := by norm_num
    have hβ : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
      have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    have hmap := map_sq_inner_uniformSphereMeasure hd2 x
    have hf : AEStronglyMeasurable (fun y : ℝ ↦ y ^ k)
        ((uniformSphereMeasure E).map
          (fun u : _root_.Metric.sphere (0 : E) 1 ↦ ⟪x, (u : E)⟫_ℝ ^ 2)) :=
      (continuous_pow k).aestronglyMeasurable
    have hint := integral_map (μ := uniformSphereMeasure E)
      (by fun_prop : Measurable
        fun u : _root_.Metric.sphere (0 : E) 1 ↦ ⟪x, (u : E)⟫_ℝ ^ 2).aemeasurable hf
    have hbeta := integral_map (μ := betaMeasure (1 / 2) (((d : ℝ) - 1) / 2))
      (by fun_prop : Measurable fun y : ℝ ↦ ‖x‖ ^ 2 * y).aemeasurable
      ((continuous_pow k).aestronglyMeasurable)
    have hlhs : ∫ u : _root_.Metric.sphere (0 : E) 1,
          ⟪x, (u : E)⟫_ℝ ^ (2 * k) ∂uniformSphereMeasure E =
        ∫ u : _root_.Metric.sphere (0 : E) 1,
          (⟪x, (u : E)⟫_ℝ ^ 2) ^ k ∂uniformSphereMeasure E :=
      integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [pow_mul])
    rw [hlhs, ← hint, hmap, hbeta]
    simp_rw [mul_pow, ← pow_mul, integral_const_mul,
      integral_pow_betaMeasure_eq_prod hα hβ k]
    rw [mul_comm (‖x‖ ^ (2 * k))]
    congr 1
    rw [InnerProductGeometry.projDesignConst_def, Finset.prod_div_distrib]
    have hnum : (∏ i ∈ Finset.range k, ((1 / 2 : ℝ) + (i : ℝ))) =
        (∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1)) / (2 : ℝ) ^ k := by
      calc ∏ i ∈ Finset.range k, ((1 / 2 : ℝ) + (i : ℝ))
        _ = ∏ i ∈ Finset.range k, ((2 * (i : ℝ) + 1) / 2) :=
          Finset.prod_congr rfl fun i _ ↦ by ring
        _ = (∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1)) / (2 : ℝ) ^ k := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    have hden : (∏ i ∈ Finset.range k, ((1 / 2 : ℝ) + ((d : ℝ) - 1) / 2 + (i : ℝ))) =
        (∏ i ∈ Finset.range k, ((d : ℝ) + 2 * (i : ℝ))) / (2 : ℝ) ^ k := by
      calc ∏ i ∈ Finset.range k, ((1 / 2 : ℝ) + ((d : ℝ) - 1) / 2 + (i : ℝ))
        _ = ∏ i ∈ Finset.range k, (((d : ℝ) + 2 * (i : ℝ)) / 2) :=
          Finset.prod_congr rfl fun i _ ↦ by ring
        _ = (∏ i ∈ Finset.range k, ((d : ℝ) + 2 * (i : ℝ))) / (2 : ℝ) ^ k := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    rw [hnum, hden, div_div_div_cancel_right₀ (by positivity)]

end SphereMoments

/-! ### Section 3: Projective `t`-designs, polynomial cubature, and Sidelnikov–Welch -/

section ProjectiveDesign

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- A finite family `u : ι → E` of unit vectors is a **projective `t`-design** if `ι` is
nonempty, each `u l` lies on `sphere (0 : E) 1`, and its empirical directional `2k`-th moments
equal `projDesignConst (finrank ℝ E) k * ‖x‖ ^ (2 * k)` for all `1 ≤ k ≤ t` and `x : E`. -/
def IsProjectiveDesign (u : ι → E) (t : ℕ) : Prop :=
  Nonempty ι ∧ (∀ l, u l ∈ Metric.sphere (0 : E) 1) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ t → ∀ x : E,
      (∑ l : ι, ⟪x, u l⟫_ℝ ^ (2 * k)) / (Fintype.card ι : ℝ) =
        projDesignConst (Module.finrank ℝ E) k * ‖x‖ ^ (2 * k)

/-- Definitional unfolding of `InnerProductGeometry.IsProjectiveDesign`. -/
theorem isProjectiveDesign_def (u : ι → E) (t : ℕ) :
    IsProjectiveDesign u t =
      (Nonempty ι ∧ (∀ l, u l ∈ Metric.sphere (0 : E) 1) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ t → ∀ x : E,
          (∑ l : ι, ⟪x, u l⟫_ℝ ^ (2 * k)) / (Fintype.card ι : ℝ) =
            projDesignConst (Module.finrank ℝ E) k * ‖x‖ ^ (2 * k)) :=
  rfl

/-- Characterization of `InnerProductGeometry.IsProjectiveDesign`. -/
@[simp, grind =]
theorem isProjectiveDesign_iff {u : ι → E} {t : ℕ} :
    IsProjectiveDesign u t ↔
      Nonempty ι ∧ (∀ l, u l ∈ Metric.sphere (0 : E) 1) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ t → ∀ x : E,
          (∑ l : ι, ⟪x, u l⟫_ℝ ^ (2 * k)) / (Fintype.card ι : ℝ) =
            projDesignConst (Module.finrank ℝ E) k * ‖x‖ ^ (2 * k) :=
  Iff.rfl

/-- Every projective `t`-design has a nonempty index set. -/
theorem IsProjectiveDesign.nonempty {u : ι → E} {t : ℕ} (hu : IsProjectiveDesign u t) :
    Nonempty ι :=
  hu.1

/-- Every vector of a projective `t`-design lies on the unit sphere `sphere (0 : E) 1`. -/
theorem IsProjectiveDesign.mem_sphere {u : ι → E} {t : ℕ} (hu : IsProjectiveDesign u t) (l : ι) :
    u l ∈ Metric.sphere (0 : E) 1 :=
  hu.2.1 l

/-- Every vector of a projective `t`-design has unit norm. -/
theorem IsProjectiveDesign.norm_eq_one {u : ι → E} {t : ℕ} (hu : IsProjectiveDesign u t) (l : ι) :
    ‖u l‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (hu.mem_sphere l)

/-- Any ambient space supporting a projective `t`-design is nontrivial. -/
theorem IsProjectiveDesign.nontrivial {u : ι → E} {t : ℕ} (hu : IsProjectiveDesign u t) :
    Nontrivial E := by
  obtain ⟨l⟩ := hu.nonempty
  refine ⟨⟨u l, 0, ?_⟩⟩
  intro h
  have h1 := hu.norm_eq_one l
  rw [h, norm_zero] at h1
  norm_num at h1

/-- Any ambient space supporting a projective `t`-design has positive dimension. -/
theorem IsProjectiveDesign.finrank_pos [FiniteDimensional ℝ E] {u : ι → E} {t : ℕ}
    (hu : IsProjectiveDesign u t) : 0 < Module.finrank ℝ E := by
  have := hu.nontrivial
  exact Module.finrank_pos

/-- Downward monotonicity of projective `t`-designs in the strength parameter `t`. -/
theorem IsProjectiveDesign.mono {u : ι → E} {t t' : ℕ} (hu : IsProjectiveDesign u t)
    (ht : t' ≤ t) : IsProjectiveDesign u t' :=
  ⟨hu.1, hu.2.1, fun k hk1 hk2 x ↦ hu.2.2 k hk1 (hk2.trans ht) x⟩

/-- Any nonempty finite family of unit vectors is a projective `0`-design. -/
theorem isProjectiveDesign_zero [Nonempty ι] {u : ι → E}
    (hu : ∀ l, u l ∈ Metric.sphere (0 : E) 1) : IsProjectiveDesign u 0 :=
  ⟨inferInstance, hu, fun k hk1 hk2 ↦ by omega⟩

/-- Linear isometric equivalences preserve projective `t`-designs. -/
theorem IsProjectiveDesign.map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {u : ι → E} {t : ℕ}
    (hu : IsProjectiveDesign u t) (f : E ≃ₗᵢ[ℝ] F) :
    IsProjectiveDesign (fun l ↦ f (u l)) t := by
  refine ⟨hu.1, fun l ↦ ?_, fun k hk1 hk2 y ↦ ?_⟩
  · rw [mem_sphere_zero_iff_norm, f.norm_map, hu.norm_eq_one l]
  · have hinner : ∀ l : ι, ⟪y, f (u l)⟫_ℝ = ⟪f.symm y, u l⟫_ℝ := fun l ↦ by
      rw [← f.inner_map_map (f.symm y) (u l), f.apply_symm_apply]
    simp_rw [hinner]
    rw [hu.2.2 k hk1 hk2 (f.symm y), f.toLinearEquiv.finrank_eq, f.symm.norm_map]

/-- Reindexing along a bijection preserves projective `t`-designs. -/
theorem IsProjectiveDesign.comp_equiv {κ : Type*} [Fintype κ] {u : ι → E} {t : ℕ}
    (hu : IsProjectiveDesign u t) (e : κ ≃ ι) :
    IsProjectiveDesign (u ∘ e) t := by
  have : Nonempty ι := hu.1
  refine ⟨⟨e.symm (Classical.arbitrary ι)⟩, fun k ↦ hu.2.1 (e k), fun k hk1 hk2 x ↦ ?_⟩
  rw [Fintype.card_congr e]
  simpa only [Function.comp_apply] using
    (congrArg (· / (Fintype.card ι : ℝ)) (e.sum_comp fun l ↦ ⟪x, u l⟫_ℝ ^ (2 * k))).trans
      (hu.2.2 k hk1 hk2 x)

/-- **Bilinear cubature** for projective `t`-designs with `1 ≤ t`:
`(∑ l, ⟪a, u l⟫ * ⟪x, u l⟫) / |ι| = ⟪a, x⟫ / finrank ℝ E`. -/
theorem IsProjectiveDesign.average_inner_mul_inner_eq {u : ι → E} {t : ℕ}
    (hu : IsProjectiveDesign u t) (ht : 1 ≤ t) (a x : E) :
    (∑ l : ι, ⟪a, u l⟫_ℝ * ⟪x, u l⟫_ℝ) / (Fintype.card ι : ℝ) =
      ⟪a, x⟫_ℝ / (Module.finrank ℝ E : ℝ) := by
  have h1 := hu.2.2 1 le_rfl ht
  have hp : ∀ l : ι, 4 * (⟪a, u l⟫_ℝ * ⟪x, u l⟫_ℝ) =
      ⟪a + x, u l⟫_ℝ ^ (2 * 1) - ⟪a - x, u l⟫_ℝ ^ (2 * 1) := fun l ↦ by
    rw [inner_add_left, inner_sub_left, mul_one]
    ring
  have hsum : 4 * ((∑ l : ι, ⟪a, u l⟫_ℝ * ⟪x, u l⟫_ℝ) / (Fintype.card ι : ℝ)) =
      (∑ l : ι, ⟪a + x, u l⟫_ℝ ^ (2 * 1)) / (Fintype.card ι : ℝ) -
        (∑ l : ι, ⟪a - x, u l⟫_ℝ ^ (2 * 1)) / (Fintype.card ι : ℝ) := by
    rw [mul_div_assoc', Finset.mul_sum]
    simp_rw [hp, Finset.sum_sub_distrib, sub_div]
  rw [h1 (a + x), h1 (a - x), projDesignConst_one, pow_mul, pow_one, pow_mul, pow_one,
    norm_add_sq_real, norm_sub_sq_real] at hsum
  have h4 : 4 * ((∑ l : ι, ⟪a, u l⟫_ℝ * ⟪x, u l⟫_ℝ) / (Fintype.card ι : ℝ)) =
      4 * (⟪a, x⟫_ℝ / (Module.finrank ℝ E : ℝ)) := by
    calc 4 * ((∑ l : ι, ⟪a, u l⟫_ℝ * ⟪x, u l⟫_ℝ) / (Fintype.card ι : ℝ))
      _ = 1 / (Module.finrank ℝ E : ℝ) * (‖a‖ ^ 2 + 2 * ⟪a, x⟫_ℝ + ‖x‖ ^ 2) -
            1 / (Module.finrank ℝ E : ℝ) * (‖a‖ ^ 2 - 2 * ⟪a, x⟫_ℝ + ‖x‖ ^ 2) := hsum
      _ = 4 * (⟪a, x⟫_ℝ / (Module.finrank ℝ E : ℝ)) := by ring
  linarith

/-- **Closed-form biquadratic cubature** for projective `t`-designs with `2 ≤ t`:
`(∑ l, (⟪a, u l⟫ * ⟪x, u l⟫)^2) / |ι| = (‖a‖^2 * ‖x‖^2 + 2 * ⟪a, x⟫^2) / (d * (d + 2))`. -/
theorem IsProjectiveDesign.average_inner_mul_inner_sq_eq_formula {u : ι → E} {t : ℕ}
    (hu : IsProjectiveDesign u t) (ht : 2 ≤ t) (a x : E) :
    (∑ l : ι, (⟪a, u l⟫_ℝ * ⟪x, u l⟫_ℝ) ^ 2) / (Fintype.card ι : ℝ) =
      (‖a‖ ^ 2 * ‖x‖ ^ 2 + 2 * ⟪a, x⟫_ℝ ^ 2) /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
  have h2 := hu.2.2 2 (by omega) ht
  have hp : ∀ l : ι, 12 * (⟪a, u l⟫_ℝ * ⟪x, u l⟫_ℝ) ^ 2 =
      ⟪a + x, u l⟫_ℝ ^ (2 * 2) + ⟪a - x, u l⟫_ℝ ^ (2 * 2) -
        2 * ⟪a, u l⟫_ℝ ^ (2 * 2) - 2 * ⟪x, u l⟫_ℝ ^ (2 * 2) := fun l ↦ by
    rw [inner_add_left, inner_sub_left]
    ring
  have hsum : 12 * ((∑ l : ι, (⟪a, u l⟫_ℝ * ⟪x, u l⟫_ℝ) ^ 2) / (Fintype.card ι : ℝ)) =
      (∑ l : ι, ⟪a + x, u l⟫_ℝ ^ (2 * 2)) / (Fintype.card ι : ℝ) +
        (∑ l : ι, ⟪a - x, u l⟫_ℝ ^ (2 * 2)) / (Fintype.card ι : ℝ) -
        2 * ((∑ l : ι, ⟪a, u l⟫_ℝ ^ (2 * 2)) / (Fintype.card ι : ℝ)) -
        2 * ((∑ l : ι, ⟪x, u l⟫_ℝ ^ (2 * 2)) / (Fintype.card ι : ℝ)) := by
    rw [mul_div_assoc', Finset.mul_sum]
    simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sub_div, add_div, mul_div_assoc']
  rw [h2 (a + x), h2 (a - x), h2 a, h2 x, projDesignConst_two] at hsum
  have hpow4 : ∀ y : E, ‖y‖ ^ (2 * 2) = (‖y‖ ^ 2) ^ 2 := fun y ↦ by ring
  rw [hpow4 (a + x), hpow4 (a - x), hpow4 a, hpow4 x, norm_add_sq_real, norm_sub_sq_real] at hsum
  have h12 : 12 * ((∑ l : ι, (⟪a, u l⟫_ℝ * ⟪x, u l⟫_ℝ) ^ 2) / (Fintype.card ι : ℝ)) =
      12 * ((‖a‖ ^ 2 * ‖x‖ ^ 2 + 2 * ⟪a, x⟫_ℝ ^ 2) /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2))) := by
    calc 12 * ((∑ l : ι, (⟪a, u l⟫_ℝ * ⟪x, u l⟫_ℝ) ^ 2) / (Fintype.card ι : ℝ))
      _ = 3 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) *
            ((‖a‖ ^ 2 + 2 * ⟪a, x⟫_ℝ + ‖x‖ ^ 2) ^ 2 +
             (‖a‖ ^ 2 - 2 * ⟪a, x⟫_ℝ + ‖x‖ ^ 2) ^ 2 -
             2 * (‖a‖ ^ 2) ^ 2 - 2 * (‖x‖ ^ 2) ^ 2) := by
          rw [hsum]; ring
      _ = 12 * ((‖a‖ ^ 2 * ‖x‖ ^ 2 + 2 * ⟪a, x⟫_ℝ ^ 2) /
            ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2))) := by ring
  linarith

/-- **Biquadratic cubature** comparing a projective `t`-design (`2 ≤ t`) to the uniform sphere
integral `∫ v : S(E), (⟪a, v⟫ * ⟪x, v⟫)^2 dσ(v)`. -/
theorem IsProjectiveDesign.average_inner_mul_inner_sq_eq [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : ι → E} {t : ℕ} (hu : IsProjectiveDesign u t)
    (ht : 2 ≤ t) (a x : E) :
    (∑ l : ι, (⟪a, u l⟫_ℝ * ⟪x, u l⟫_ℝ) ^ 2) / (Fintype.card ι : ℝ) =
      ∫ v : _root_.Metric.sphere (0 : E) 1, (⟪a, (v : E)⟫_ℝ * ⟪x, (v : E)⟫_ℝ) ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  have : Nontrivial E := hu.nontrivial
  have hint : ∀ y : E, Integrable (fun v : _root_.Metric.sphere (0 : E) 1 ↦ ⟪y, (v : E)⟫_ℝ ^ 4)
      (TauCeti.Probability.uniformSphereMeasure E) :=
    fun y ↦ integrable_inner_pow_uniformSphereMeasure y 4
  have hpol : ∀ v : _root_.Metric.sphere (0 : E) 1,
      12 * (⟪a, (v : E)⟫_ℝ * ⟪x, (v : E)⟫_ℝ) ^ 2 =
        ⟪a + x, (v : E)⟫_ℝ ^ 4 + ⟪a - x, (v : E)⟫_ℝ ^ 4 -
          2 * ⟪a, (v : E)⟫_ℝ ^ 4 - 2 * ⟪x, (v : E)⟫_ℝ ^ 4 := fun v ↦ by
    rw [inner_add_left, inner_sub_left]; ring
  have hrhs : 12 * ∫ v : _root_.Metric.sphere (0 : E) 1,
        (⟪a, (v : E)⟫_ℝ * ⟪x, (v : E)⟫_ℝ) ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E =
      projDesignConst (Module.finrank ℝ E) 2 *
        (‖a + x‖ ^ 4 + ‖a - x‖ ^ 4 - 2 * ‖a‖ ^ 4 - 2 * ‖x‖ ^ 4) := by
    rw [← integral_const_mul]
    simp_rw [hpol]
    rw [integral_sub, integral_sub, integral_add (hint (a + x)) (hint (a - x))]
    · simp_rw [integral_const_mul, show (4 : ℕ) = 2 * 2 by rfl,
        integral_inner_pow_two_mul_uniformSphereMeasure]
      ring
    · exact (hint (a + x)).add (hint (a - x))
    · exact (hint a).const_mul 2
    · exact ((hint (a + x)).add (hint (a - x))).sub ((hint a).const_mul 2)
    · exact (hint x).const_mul 2
  have h12 : 12 * ∫ v : _root_.Metric.sphere (0 : E) 1,
        (⟪a, (v : E)⟫_ℝ * ⟪x, (v : E)⟫_ℝ) ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E =
      12 * ((‖a‖ ^ 2 * ‖x‖ ^ 2 + 2 * ⟪a, x⟫_ℝ ^ 2) /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2))) := by
    rw [hrhs, projDesignConst_two, show ‖a + x‖ ^ 4 = (‖a + x‖ ^ 2) ^ 2 by ring,
      show ‖a - x‖ ^ 4 = (‖a - x‖ ^ 2) ^ 2 by ring, show ‖a‖ ^ 4 = (‖a‖ ^ 2) ^ 2 by ring,
      show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, norm_add_sq_real, norm_sub_sq_real]
    ring
  have hrhs' : ∫ v : _root_.Metric.sphere (0 : E) 1, (⟪a, (v : E)⟫_ℝ * ⟪x, (v : E)⟫_ℝ) ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E =
      (‖a‖ ^ 2 * ‖x‖ ^ 2 + 2 * ⟪a, x⟫_ℝ ^ 2) /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
    linarith
  rw [hu.average_inner_mul_inner_sq_eq_formula ht a x, hrhs']

/-- **Homogeneous polynomial cubature** on `EuclideanSpace ℝ (Fin d)`: a projective `t`-design
averages every homogeneous polynomial of degree `2 * k` (`k ≤ t`) to its integral against
`uniformSphereMeasure`. -/
theorem IsProjectiveDesign.average_eval_eq_integral_uniformSphereMeasure {d : ℕ}
    {u : ι → EuclideanSpace ℝ (Fin d)} {t : ℕ} (hu : IsProjectiveDesign u t)
    {k : ℕ} (hk : k ≤ t) {p : MvPolynomial (Fin d) ℝ} (hp : p.IsHomogeneous (2 * k)) :
    (∑ l : ι, MvPolynomial.eval (u l : Fin d → ℝ) p) / (Fintype.card ι : ℝ) =
      ∫ v : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        MvPolynomial.eval ((v : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) p
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty ι := hu.nonempty
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := hu.nontrivial
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [mul_zero] at hp
      rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
      have hev : ∀ y : Fin d → ℝ, MvPolynomial.eval y p = p.coeff 0 := fun y ↦ by
        conv_lhs => rw [hp]
        exact MvPolynomial.eval_C _
      simp_rw [hev, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, integral_const,
        probReal_univ, one_smul]
      have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hcard]
    · let Φ : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun q ↦ (∑ l : ι, MvPolynomial.eval (u l : Fin d → ℝ) q) / (Fintype.card ι : ℝ)
          map_add' := fun q₁ q₂ ↦ by
            simp only [map_add, Finset.sum_add_distrib, add_div]
          map_smul' := fun r q ↦ by
            simp only [smul_eq_mul, RingHom.id_apply, MvPolynomial.smul_eq_C_mul, map_mul,
              MvPolynomial.eval_C, ← Finset.mul_sum, mul_div_assoc'] }
      let Ψ : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun q ↦ ∫ v : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            MvPolynomial.eval ((v : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) q
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
          map_add' := fun q₁ q₂ ↦ by
            simp only [map_add]
            exact integral_add (integrable_eval_sphere_uniformSphereMeasure q₁)
              (integrable_eval_sphere_uniformSphereMeasure q₂)
          map_smul' := fun r q ↦ by
            simp only [smul_eq_mul, RingHom.id_apply, MvPolynomial.smul_eq_C_mul, map_mul,
              MvPolynomial.eval_C]
            exact integral_const_mul r _ }
      have hspan : Submodule.span ℝ ((fun x : Fin d → ℝ ↦
            (∑ i : Fin d, x i • MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (2 * k)) '' Set.univ) =
          MvPolynomial.homogeneousSubmodule (Fin d) ℝ (2 * k) :=
        TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule Set.univ
          (fun q hq ↦ MvPolynomial.funext fun x ↦ hq x trivial) (2 * k)
      have hmem : p ∈ Submodule.span ℝ ((fun x : Fin d → ℝ ↦
            (∑ i : Fin d, x i • MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (2 * k)) ''
              Set.univ) := by
        rw [hspan, MvPolynomial.mem_homogeneousSubmodule]
        exact hp
      change Φ p = Ψ p
      refine Submodule.span_induction ?_ (by simp) (fun q₁ q₂ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
        (fun r q _ hq ↦ by simp [hq]) hmem
      rintro _ ⟨x, -, rfl⟩
      let x' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
      have hev : ∀ y : EuclideanSpace ℝ (Fin d),
          MvPolynomial.eval (y : Fin d → ℝ)
            ((∑ i : Fin d, x i • MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (2 * k)) =
            ⟪x', y⟫_ℝ ^ (2 * k) := fun y ↦ by
        simp only [map_pow, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, x']
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact mul_comm (x i) (y i)
      change Φ _ = Ψ _
      dsimp only [Φ, Ψ, LinearMap.coe_mk, AddHom.coe_mk]
      have hΦ : (∑ l : ι, MvPolynomial.eval (u l : Fin d → ℝ)
            ((∑ i : Fin d, x i • MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (2 * k))) =
          ∑ l : ι, ⟪x', u l⟫_ℝ ^ (2 * k) :=
        Finset.sum_congr rfl fun l _ ↦ hev (u l)
      have hΨ : (∫ v : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            MvPolynomial.eval ((v : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ)
              ((∑ i : Fin d, x i • MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (2 * k))
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
          ∫ v : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ⟪x', (v : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ (2 * k)
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
        integral_congr_ae (ae_of_all _ fun v ↦ hev (v : EuclideanSpace ℝ (Fin d)))
      rw [hΦ, hΨ, hu.2.2 k hkpos hk x',
        integral_inner_pow_two_mul_uniformSphereMeasure x' k]

/-- **Coordinate-free polynomial cubature** via an orthonormal basis `b`: a projective
`t`-design in `E` averages every homogeneous polynomial of degree `2 * k` (`k ≤ t`) composed
with `b.repr` to its uniform sphere integral on `E`. -/
theorem IsProjectiveDesign.average_eval_basis_eq_integral
    {d : ℕ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis (Fin d) ℝ E) {u : ι → E} {t : ℕ} (hu : IsProjectiveDesign u t)
    {k : ℕ} (hk : k ≤ t) {p : MvPolynomial (Fin d) ℝ} (hp : p.IsHomogeneous (2 * k)) :
    (∑ l : ι, MvPolynomial.eval (b.repr (u l) : Fin d → ℝ) p) / (Fintype.card ι : ℝ) =
      ∫ v : _root_.Metric.sphere (0 : E) 1,
        MvPolynomial.eval (b.repr (v : E) : Fin d → ℝ) p
          ∂TauCeti.Probability.uniformSphereMeasure E := by
  have hub := (hu.map_linearIsometryEquiv b.repr).average_eval_eq_integral_uniformSphereMeasure
    hk hp
  let g : _root_.Metric.sphere (0 : E) 1 → _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map b.repr fun x hx ↦ by simpa using hx
  have hg : Measurable g := b.repr.continuous.measurable.subtype_map _
  rw [hub, ← b.repr.map_uniformSphereMeasure, integral_map hg.aemeasurable
    (continuous_eval_sphere d p).aestronglyMeasurable]
  rfl

/-! #### Multinomial feature embedding and the Sidelnikov–Welch theorem -/

private lemma sum_pow_eq_sum_finsuppAntidiag_real {d : ℕ} (a : Fin d → ℝ) (n : ℕ) :
    (∑ i : Fin d, a i) ^ n =
      ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag n,
        (α.multinomial : ℝ) * ∏ i : Fin d, a i ^ α i := by
  let p : MvPolynomial (Fin d) ℝ := (∑ i : Fin d, a i • MvPolynomial.X i) ^ n
  have hp : p.IsHomogeneous n :=
    (MvPolynomial.mem_homogeneousSubmodule n p).mp
      (TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule a n)
  have h1 : MvPolynomial.eval (fun _ : Fin d ↦ (1 : ℝ)) p = (∑ i : Fin d, a i) ^ n := by
    simp [p]
  have h2 : MvPolynomial.eval (fun _ : Fin d ↦ (1 : ℝ)) p =
      ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag n,
        p.coeff α * ∏ i : Fin d, (1 : ℝ) ^ α i :=
    hp.aeval_eq_sum_finsuppAntidiag (R := ℝ) (S := ℝ) (fun _ : Fin d ↦ (1 : ℝ))
  simp only [one_pow, Finset.prod_const_one, mul_one] at h2
  rw [← h1, h2]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : α.sum (fun _ m ↦ m) = n := by
    simpa [Finsupp.sum_fintype] using (Finset.mem_finsuppAntidiag.mp hα).1
  rw [MvPolynomial.coeff_linearCombination_X_pow_of_fintype, ite_eq_left hdeg,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

private noncomputable def multinomialFeature (d k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ ↥((Finset.univ : Finset (Fin d)).finsuppAntidiag (2 * k)) :=
  WithLp.toLp 2 fun α ↦ Real.sqrt (α.1.multinomial : ℝ) * ∏ i : Fin d, x i ^ α.1 i

private lemma continuous_multinomialFeature (d k : ℕ) : Continuous (multinomialFeature d k) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
  fun_prop

private lemma inner_multinomialFeature (d k : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪multinomialFeature d k x, multinomialFeature d k y⟫_ℝ = ⟪x, y⟫_ℝ ^ (2 * k) := by
  rw [PiLp.inner_apply]
  have hterm : ∀ α : ↥((Finset.univ : Finset (Fin d)).finsuppAntidiag (2 * k)),
      ⟪multinomialFeature d k x α, multinomialFeature d k y α⟫_ℝ =
        (α.1.multinomial : ℝ) * ∏ i : Fin d, (x i * y i) ^ α.1 i := fun α ↦ by
    simp only [multinomialFeature, RCLike.inner_apply, conj_trivial]
    calc (Real.sqrt (α.1.multinomial : ℝ) * ∏ i : Fin d, y i ^ α.1 i) *
          (Real.sqrt (α.1.multinomial : ℝ) * ∏ i : Fin d, x i ^ α.1 i)
      _ = (Real.sqrt (α.1.multinomial : ℝ) * Real.sqrt (α.1.multinomial : ℝ)) *
            ((∏ i : Fin d, x i ^ α.1 i) * ∏ i : Fin d, y i ^ α.1 i) := by ring
      _ = (α.1.multinomial : ℝ) * ∏ i : Fin d, (x i * y i) ^ α.1 i := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _), ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow]
  simp_rw [hterm]
  rw [Finset.sum_coe_sort ((Finset.univ : Finset (Fin d)).finsuppAntidiag (2 * k))
      (fun α ↦ (α.multinomial : ℝ) * ∏ i : Fin d, (x i * y i) ^ α i),
    ← sum_pow_eq_sum_finsuppAntidiag_real (fun i ↦ x i * y i) (2 * k), PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial, mul_comm (y _)]

private lemma norm_sq_multinomialFeature_sub_eq {d : ℕ} [NeZero d] [Nonempty ι]
    {u : ι → EuclideanSpace ℝ (Fin d)} (hu : ∀ l, ‖u l‖ = 1) (k : ℕ) :
    ‖((Fintype.card ι : ℝ)⁻¹ • ∑ l : ι, multinomialFeature d k (u l)) -
        (∫ v : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          multinomialFeature d k (v : EuclideanSpace ℝ (Fin d))
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))‖ ^ 2 =
      (∑ l : ι, ∑ l' : ι, ⟪u l, u l'⟫_ℝ ^ (2 * k)) / ((Fintype.card ι : ℝ) ^ 2) -
        projDesignConst d k := by
  let S := _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let W := multinomialFeature d k
  let Wu := (Fintype.card ι : ℝ)⁻¹ • ∑ l : ι, W (u l)
  let Wσ := ∫ v : S, W (v : EuclideanSpace ℝ (Fin d)) ∂σ
  have hInt : Integrable (fun v : S ↦ W (v : EuclideanSpace ℝ (Fin d))) σ :=
    ((continuous_multinomialFeature d k).comp
      continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hWσ : ∀ x : EuclideanSpace ℝ (Fin d), ⟪W x, Wσ⟫_ℝ = projDesignConst d k * ‖x‖ ^ (2 * k) := by
    intro x
    rw [← integral_inner hInt (W x)]
    dsimp only [S, σ, W]
    simp_rw [inner_multinomialFeature]
    simpa only [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)] using
      integral_inner_pow_two_mul_uniformSphereMeasure x k
  have hWu_Wσ : ⟪Wu, Wσ⟫_ℝ = projDesignConst d k := by
    simp only [Wu, real_inner_smul_left, sum_inner]
    have hterm : ∀ l : ι, ⟪W (u l), Wσ⟫_ℝ = projDesignConst d k := fun l ↦ by
      rw [hWσ (u l), hu l, one_pow, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcard]
  have hWσ_Wu : ⟪Wσ, Wu⟫_ℝ = projDesignConst d k := by
    rw [real_inner_comm, hWu_Wσ]
  have hWσ_Wσ : ⟪Wσ, Wσ⟫_ℝ = projDesignConst d k := by
    rw [← integral_inner hInt Wσ]
    have hterm : ∀ v : S, ⟪Wσ, W (v : EuclideanSpace ℝ (Fin d))⟫_ℝ = projDesignConst d k := by
      intro v
      rw [real_inner_comm, hWσ (v : EuclideanSpace ℝ (Fin d)), norm_eq_of_mem_sphere v,
        one_pow, mul_one]
    simp_rw [hterm, integral_const, probReal_univ, one_smul]
  have hWu_Wu : ⟪Wu, Wu⟫_ℝ =
      (∑ l : ι, ∑ l' : ι, ⟪u l, u l'⟫_ℝ ^ (2 * k)) / ((Fintype.card ι : ℝ) ^ 2) := by
    simp only [Wu, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
    dsimp only [W]
    simp_rw [inner_multinomialFeature, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  have hmain : ‖Wu - Wσ‖ ^ 2 =
      (∑ l : ι, ∑ l' : ι, ⟪u l, u l'⟫_ℝ ^ (2 * k)) / ((Fintype.card ι : ℝ) ^ 2) -
        projDesignConst d k := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      hWu_Wu, hWu_Wσ, hWσ_Wu, hWσ_Wσ]
    ring
  exact hmain

/-- **Sidelnikov–Welch inequality**: for any nonempty finite family `u : ι → E` of unit vectors
in a finite-dimensional real inner product space `E` and any `k : ℕ`,
`projDesignConst (finrank ℝ E) k ≤ (∑ l, ∑ l', ⟪u l, u l'⟫ ^ (2 * k)) / |ι|^2`. -/
theorem projDesignConst_le_average_inner_pow [FiniteDimensional ℝ E] [Nonempty ι]
    {u : ι → E} (hu : ∀ l, ‖u l‖ = 1) (k : ℕ) :
    projDesignConst (Module.finrank ℝ E) k ≤
      (∑ l : ι, ∑ l' : ι, ⟪u l, u l'⟫_ℝ ^ (2 * k)) / ((Fintype.card ι : ℝ) ^ 2) := by
  have hnt : Nontrivial E := by
    obtain ⟨l⟩ := ‹Nonempty ι›
    refine ⟨⟨u l, 0, fun h ↦ ?_⟩⟩
    have h1 := hu l
    rw [h, norm_zero] at h1
    norm_num at h1
  have : NeZero (Module.finrank ℝ E) := ⟨(Module.finrank_pos (R := ℝ) (M := E)).ne'⟩
  let b := stdOrthonormalBasis ℝ E
  have hnorm : ∀ l : ι, ‖b.repr (u l)‖ = 1 := fun l ↦ by rw [b.repr.norm_map, hu l]
  have hsq := norm_sq_multinomialFeature_sub_eq hnorm k
  have hnonneg : 0 ≤ (∑ l : ι, ∑ l' : ι, ⟪b.repr (u l), b.repr (u l')⟫_ℝ ^ (2 * k)) /
      ((Fintype.card ι : ℝ) ^ 2) - projDesignConst (Module.finrank ℝ E) k := by
    rw [← hsq]
    exact sq_nonneg _
  simp_rw [b.repr.inner_map_map] at hnonneg
  linarith

/-- **TFAE characterization of projective `t`-designs** on `EuclideanSpace ℝ (Fin d)` (`d ≠ 0`):
(a) cubature on all degree-`2k` homogeneous polynomials (`k ≤ t`),
(b) the projective `t`-design directional-moment identity, and
(c) equality in the Sidelnikov–Welch bound for `1 ≤ k ≤ t`. -/
theorem isProjectiveDesign_tfae {d : ℕ} [NeZero d] [Nonempty ι]
    {u : ι → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ l, u l ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℕ) :
    List.TFAE
      [ ∀ k ≤ t, ∀ p : MvPolynomial (Fin d) ℝ, p.IsHomogeneous (2 * k) →
          (∑ l : ι, MvPolynomial.eval (u l : Fin d → ℝ) p) / (Fintype.card ι : ℝ) =
            ∫ v : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              MvPolynomial.eval ((v : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) p
                ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)),
        IsProjectiveDesign u t,
        ∀ k : ℕ, 1 ≤ k → k ≤ t →
          (∑ l : ι, ∑ l' : ι, ⟪u l, u l'⟫_ℝ ^ (2 * k)) / ((Fintype.card ι : ℝ) ^ 2) =
            projDesignConst d k ] := by
  have hun : ∀ l, ‖u l‖ = 1 := fun l ↦ mem_sphere_zero_iff_norm.mp (hu l)
  tfae_have 2 → 1 := fun hdes k hk p hp ↦
    hdes.average_eval_eq_integral_uniformSphereMeasure hk hp
  tfae_have 1 → 2 := fun hpoly ↦ by
    refine ⟨inferInstance, hu, fun k hk1 hk2 x ↦ ?_⟩
    let p : MvPolynomial (Fin d) ℝ := (∑ i : Fin d, x i • MvPolynomial.X i) ^ (2 * k)
    have hp : p.IsHomogeneous (2 * k) :=
      (MvPolynomial.mem_homogeneousSubmodule (2 * k) p).mp
        (TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule (x : Fin d → ℝ) (2 * k))
    have hev : ∀ y : EuclideanSpace ℝ (Fin d),
        MvPolynomial.eval (y : Fin d → ℝ) p = ⟪x, y⟫_ℝ ^ (2 * k) := fun y ↦ by
      simp only [p, map_pow, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact mul_comm (x i) (y i)
    have hpoly' := hpoly k hk2 p hp
    simp_rw [hev] at hpoly'
    rw [hpoly', integral_inner_pow_two_mul_uniformSphereMeasure x k,
      finrank_euclideanSpace_fin]
  tfae_have 2 → 3 := fun hdes k hk1 hk2 ↦ by
    have hinner : ∀ l' : ι, (∑ l : ι, ⟪u l, u l'⟫_ℝ ^ (2 * k)) / (Fintype.card ι : ℝ) =
        projDesignConst d k := fun l' ↦ by
      have hcomm : ∀ l : ι, ⟪u l, u l'⟫_ℝ = ⟪u l', u l⟫_ℝ := fun l ↦ real_inner_comm _ _
      simp_rw [hcomm]
      have h := hdes.2.2 k hk1 hk2 (u l')
      rw [finrank_euclideanSpace_fin, hun l', one_pow, mul_one] at h
      exact h
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc (∑ l : ι, ∑ l' : ι, ⟪u l, u l'⟫_ℝ ^ (2 * k)) / ((Fintype.card ι : ℝ) ^ 2)
      _ = (∑ l' : ι, (∑ l : ι, ⟪u l, u l'⟫_ℝ ^ (2 * k)) / (Fintype.card ι : ℝ)) /
            (Fintype.card ι : ℝ) := by
          rw [Finset.sum_comm, ← Finset.sum_div, div_div, sq]
      _ = (∑ _l' : ι, projDesignConst d k) / (Fintype.card ι : ℝ) := by
          simp_rw [hinner]
      _ = projDesignConst d k := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]
  tfae_have 3 → 2 := fun hsw ↦ by
    refine ⟨inferInstance, hu, fun k hk1 hk2 x ↦ ?_⟩
    rw [finrank_euclideanSpace_fin]
    have hsq := norm_sq_multinomialFeature_sub_eq hun k
    rw [hsw k hk1 hk2, sub_self, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq
    let S := _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
    have hInt : Integrable (fun v : S ↦ multinomialFeature d k (v : EuclideanSpace ℝ (Fin d))) σ :=
      ((continuous_multinomialFeature d k).comp
        continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hcongr := congrArg (fun z ↦ ⟪multinomialFeature d k x, z⟫_ℝ) hsq
    simp only [inner_smul_right, inner_sum, inner_multinomialFeature] at hcongr
    rw [← integral_inner hInt (multinomialFeature d k x)] at hcongr
    dsimp only [S, σ] at hcongr
    simp_rw [inner_multinomialFeature] at hcongr
    rw [integral_inner_pow_two_mul_uniformSphereMeasure x k,
      finrank_euclideanSpace_fin] at hcongr
    simpa only [div_eq_inv_mul] using hcongr
  tfae_finish

/-- **Basis-independent TFAE characterization of projective `t`-designs** via any orthonormal
basis `b : OrthonormalBasis (Fin d) ℝ E` (`d ≠ 0`). -/
theorem isProjectiveDesign_tfae_of_orthonormalBasis {d : ℕ} [NeZero d] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nonempty ι] (b : OrthonormalBasis (Fin d) ℝ E)
    {u : ι → E} (hu : ∀ l, u l ∈ _root_.Metric.sphere (0 : E) 1) (t : ℕ) :
    List.TFAE
      [ ∀ k ≤ t, ∀ p : MvPolynomial (Fin d) ℝ, p.IsHomogeneous (2 * k) →
          (∑ l : ι, MvPolynomial.eval (b.repr (u l) : Fin d → ℝ) p) / (Fintype.card ι : ℝ) =
            ∫ v : _root_.Metric.sphere (0 : E) 1,
              MvPolynomial.eval (b.repr (v : E) : Fin d → ℝ) p
                ∂TauCeti.Probability.uniformSphereMeasure E,
        IsProjectiveDesign u t,
        ∀ k : ℕ, 1 ≤ k → k ≤ t →
          (∑ l : ι, ∑ l' : ι, ⟪u l, u l'⟫_ℝ ^ (2 * k)) / ((Fintype.card ι : ℝ) ^ 2) =
            projDesignConst (Module.finrank ℝ E) k ] := by
  have hfin : Module.finrank ℝ E = d :=
    b.repr.toLinearEquiv.finrank_eq.trans (finrank_euclideanSpace_fin)
  have hu' : ∀ l, b.repr (u l) ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun l ↦ by
      rw [mem_sphere_zero_iff_norm, b.repr.norm_map, ← mem_sphere_zero_iff_norm]
      exact hu l
  have htfae := isProjectiveDesign_tfae hu' t
  let g : _root_.Metric.sphere (0 : E) 1 → _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map b.repr fun x hx ↦ by simpa using hx
  have hg : Measurable g := b.repr.continuous.measurable.subtype_map _
  have hpoly_iff :
      (∀ k ≤ t, ∀ p : MvPolynomial (Fin d) ℝ, p.IsHomogeneous (2 * k) →
          (∑ l : ι, MvPolynomial.eval (b.repr (u l) : Fin d → ℝ) p) / (Fintype.card ι : ℝ) =
            ∫ v : _root_.Metric.sphere (0 : E) 1,
              MvPolynomial.eval (b.repr (v : E) : Fin d → ℝ) p
                ∂TauCeti.Probability.uniformSphereMeasure E) ↔
      (∀ k ≤ t, ∀ p : MvPolynomial (Fin d) ℝ, p.IsHomogeneous (2 * k) →
          (∑ l : ι, MvPolynomial.eval (b.repr (u l) : Fin d → ℝ) p) / (Fintype.card ι : ℝ) =
            ∫ v : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              MvPolynomial.eval ((v : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) p
                ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
    refine forall₄_congr fun k _ p _ ↦ ?_
    have heq := integral_map (μ := TauCeti.Probability.uniformSphereMeasure E)
      hg.aemeasurable (continuous_eval_sphere d p).aestronglyMeasurable
    rw [b.repr.map_uniformSphereMeasure] at heq
    rw [heq]
    rfl
  have hdes_iff : IsProjectiveDesign u t ↔ IsProjectiveDesign (fun l ↦ b.repr (u l)) t :=
    ⟨fun h ↦ h.map_linearIsometryEquiv b.repr, fun h ↦ by
      simpa only [LinearIsometryEquiv.symm_apply_apply] using h.map_linearIsometryEquiv b.repr.symm⟩
  have hsw_iff :
      (∀ k : ℕ, 1 ≤ k → k ≤ t →
          (∑ l : ι, ∑ l' : ι, ⟪u l, u l'⟫_ℝ ^ (2 * k)) / ((Fintype.card ι : ℝ) ^ 2) =
            projDesignConst (Module.finrank ℝ E) k) ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ t →
          (∑ l : ι, ∑ l' : ι, ⟪b.repr (u l), b.repr (u l')⟫_ℝ ^ (2 * k)) /
            ((Fintype.card ι : ℝ) ^ 2) = projDesignConst d k) := by
    simp_rw [b.repr.inner_map_map, hfin]
  have h12 := hpoly_iff.trans (htfae.out 1 2)
  have h23 := (htfae.out 2 3).trans hsw_iff.symm
  tfae_have 1 ↔ 2 := h12.trans hdes_iff.symm
  tfae_have 2 ↔ 3 := hdes_iff.trans h23
  tfae_finish

/-- Purely algebraic Sidelnikov–Welch characterization of projective `t`-designs on any
finite-dimensional real inner product space `E`, requiring no `MeasurableSpace` instance. -/
theorem isProjectiveDesign_iff_average_inner_pow [FiniteDimensional ℝ E] {u : ι → E} {t : ℕ} :
    IsProjectiveDesign u t ↔
      Nonempty ι ∧ (∀ l, u l ∈ _root_.Metric.sphere (0 : E) 1) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ t →
          (∑ l : ι, ∑ l' : ι, ⟪u l, u l'⟫_ℝ ^ (2 * k)) / ((Fintype.card ι : ℝ) ^ 2) =
            projDesignConst (Module.finrank ℝ E) k := by
  constructor
  · intro hu
    have : Nonempty ι := hu.nonempty
    have : Nontrivial E := hu.nontrivial
    have : NeZero (Module.finrank ℝ E) := ⟨(Module.finrank_pos (R := ℝ) (M := E)).ne'⟩
    let b := stdOrthonormalBasis ℝ E
    refine ⟨hu.nonempty, hu.mem_sphere, ?_⟩
    have h := (isProjectiveDesign_tfae (u := fun l ↦ b.repr (u l))
      (fun l ↦ by rw [mem_sphere_zero_iff_norm, b.repr.norm_map]; exact hu.norm_eq_one l)
      t).out 2 3
    have h' := h.mp (hu.map_linearIsometryEquiv b.repr)
    simpa only [b.repr.inner_map_map] using h'
  · rintro ⟨hne, hus, hsw⟩
    have : Nonempty ι := hne
    have hnt : Nontrivial E := by
      obtain ⟨l⟩ := hne
      refine ⟨⟨u l, 0, fun h ↦ ?_⟩⟩
      have h1 := mem_sphere_zero_iff_norm.mp (hus l)
      rw [h, norm_zero] at h1
      norm_num at h1
    have : NeZero (Module.finrank ℝ E) := ⟨(Module.finrank_pos (R := ℝ) (M := E)).ne'⟩
    let b := stdOrthonormalBasis ℝ E
    have h := (isProjectiveDesign_tfae (u := fun l ↦ b.repr (u l))
      (fun l ↦ by
        rw [mem_sphere_zero_iff_norm, b.repr.norm_map]
        exact mem_sphere_zero_iff_norm.mp (hus l))
      t).out 3 2
    have h' := h.mp (by simpa only [b.repr.inner_map_map] using hsw)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using h'.map_linearIsometryEquiv b.repr.symm

end ProjectiveDesign

/-! ### Section 4: Real mutually unbiased bases and projective `2`-designs -/

section MutuallyUnbiasedBases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two indexed families `x : ι → E` and `y : κ → E` are **unbiased** if `0 < finrank ℝ E`
and `⟪x i, y j⟫_ℝ ^ 2 = (finrank ℝ E : ℝ)⁻¹` for all `i : ι` and `j : κ`. -/
def AreUnbiased {ι κ : Type*} (x : ι → E) (y : κ → E) : Prop :=
  0 < Module.finrank ℝ E ∧ ∀ i j, ⟪x i, y j⟫_ℝ ^ 2 = (Module.finrank ℝ E : ℝ)⁻¹

/-- Definitional unfolding of `InnerProductGeometry.AreUnbiased`. -/
theorem areUnbiased_def {ι κ : Type*} (x : ι → E) (y : κ → E) :
    AreUnbiased x y =
      (0 < Module.finrank ℝ E ∧ ∀ i j, ⟪x i, y j⟫_ℝ ^ 2 = (Module.finrank ℝ E : ℝ)⁻¹) :=
  rfl

/-- Characterization of `InnerProductGeometry.AreUnbiased`. -/
@[simp, grind =]
theorem areUnbiased_iff {ι κ : Type*} {x : ι → E} {y : κ → E} :
    AreUnbiased x y ↔
      0 < Module.finrank ℝ E ∧ ∀ i j, ⟪x i, y j⟫_ℝ ^ 2 = (Module.finrank ℝ E : ℝ)⁻¹ :=
  Iff.rfl

/-- Any space carrying unbiased families has positive dimension. -/
theorem AreUnbiased.finrank_pos {ι κ : Type*} {x : ι → E} {y : κ → E} (h : AreUnbiased x y) :
    0 < Module.finrank ℝ E :=
  h.1

/-- Unbiasedness is symmetric. -/
theorem AreUnbiased.symm {ι κ : Type*} {x : ι → E} {y : κ → E} (h : AreUnbiased x y) :
    AreUnbiased y x :=
  ⟨h.1, fun j i ↦ by rw [real_inner_comm]; exact h.2 i j⟩

/-- Linear isometric equivalences preserve unbiased pairs of families. -/
theorem AreUnbiased.map_linearIsometryEquiv {F ι κ : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {x : ι → E} {y : κ → E}
    (h : AreUnbiased x y) (f : E ≃ₗᵢ[ℝ] F) :
    AreUnbiased (fun i ↦ f (x i)) (fun j ↦ f (y j)) := by
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [← f.toLinearEquiv.finrank_eq]
    exact h.1
  · rw [f.inner_map_map, ← f.toLinearEquiv.finrank_eq]
    exact h.2 i j

/-- A collection `u : β → ι → E` is a system of **mutually unbiased bases** if each `u b` is
orthonormal in `E` and any two distinct `u b`, `u b'` are unbiased. -/
def IsMutuallyUnbiasedBases {β ι : Type*} (u : β → ι → E) : Prop :=
  (∀ b, Orthonormal ℝ (u b)) ∧ Pairwise (fun b b' ↦ AreUnbiased (u b) (u b'))

/-- Definitional unfolding of `InnerProductGeometry.IsMutuallyUnbiasedBases`. -/
theorem isMutuallyUnbiasedBases_def {β ι : Type*} (u : β → ι → E) :
    IsMutuallyUnbiasedBases u =
      ((∀ b, Orthonormal ℝ (u b)) ∧ Pairwise (fun b b' ↦ AreUnbiased (u b) (u b'))) :=
  rfl

/-- Characterization of `InnerProductGeometry.IsMutuallyUnbiasedBases`. -/
@[simp, grind =]
theorem isMutuallyUnbiasedBases_iff {β ι : Type*} {u : β → ι → E} :
    IsMutuallyUnbiasedBases u ↔
      (∀ b, Orthonormal ℝ (u b)) ∧ Pairwise (fun b b' ↦ AreUnbiased (u b) (u b')) :=
  Iff.rfl

/-- Each constituent family of a system of mutually unbiased bases is orthonormal. -/
theorem IsMutuallyUnbiasedBases.orthonormal {β ι : Type*} {u : β → ι → E}
    (hu : IsMutuallyUnbiasedBases u) (b : β) : Orthonormal ℝ (u b) :=
  hu.1 b

/-- Distinct constituent families of a system of mutually unbiased bases are unbiased. -/
theorem IsMutuallyUnbiasedBases.areUnbiased {β ι : Type*} {u : β → ι → E}
    (hu : IsMutuallyUnbiasedBases u) {b b' : β} (hb : b ≠ b') : AreUnbiased (u b) (u b') :=
  hu.2 hb

/-- Linear isometric equivalences preserve systems of mutually unbiased bases. -/
theorem IsMutuallyUnbiasedBases.map_linearIsometryEquiv {F β ι : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {u : β → ι → E}
    (hu : IsMutuallyUnbiasedBases u) (f : E ≃ₗᵢ[ℝ] F) :
    IsMutuallyUnbiasedBases (fun b i ↦ f (u b i)) :=
  ⟨fun b ↦ (hu.orthonormal b).comp_linearIsometry f.toLinearIsometry,
    fun _ _ hb ↦ (hu.areUnbiased hb).map_linearIsometryEquiv f⟩

/-- In an even-dimensional nontrivial real inner product space `E` of dimension `d`, a system of
`d / 2 + 1` mutually unbiased orthonormal bases forms a projective `2`-design. -/
theorem IsMutuallyUnbiasedBases.isProjectiveDesign_two [FiniteDimensional ℝ E] [Nontrivial E]
    {β ι : Type*} [Fintype β] [Fintype ι] {u : β → ι → E}
    (heven : Even (Module.finrank ℝ E))
    (hcard_ι : Fintype.card ι = Module.finrank ℝ E)
    (hcard_β : Fintype.card β = Module.finrank ℝ E / 2 + 1)
    (hu : IsMutuallyUnbiasedBases u) :
    IsProjectiveDesign (Function.uncurry u) 2 := by
  classical
  set d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_even : 2 * (d / 2) = d := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  have hus : ∀ p : β × ι, Function.uncurry u p ∈ _root_.Metric.sphere (0 : E) 1 := fun p ↦ by
    rw [mem_sphere_zero_iff_norm, Function.uncurry_apply_pair]
    exact (hu.orthonormal p.1).1 p.2
  rw [isProjectiveDesign_iff_average_inner_pow]
  refine ⟨inferInstance, hus, fun k hk1 hk2 ↦ ?_⟩
  have hdiag : ∀ b : β,
      ∑ i : ι, ∑ i' : ι, ⟪u b i, u b i'⟫_ℝ ^ (2 * k) = (d : ℝ) := fun b ↦ by
    have hinner : ∀ i i' : ι, ⟪u b i, u b i'⟫_ℝ ^ (2 * k) = if i = i' then (1 : ℝ) else 0 := by
      intro i i'
      rw [(orthonormal_iff_ite.mp (hu.orthonormal b)) i i']
      split_ifs
      · exact one_pow _
      · exact zero_pow (by omega)
    simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, hcard_ι]
  have hoff : ∀ b b' : β, b ≠ b' →
      ∑ i : ι, ∑ i' : ι, ⟪u b i, u b' i'⟫_ℝ ^ (2 * k) =
        (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ k := fun b b' hbb' ↦ by
    have hinner : ∀ i i' : ι, ⟪u b i, u b' i'⟫_ℝ ^ (2 * k) = ((d : ℝ)⁻¹) ^ k := fun i i' ↦ by
      rw [pow_mul, (hu.areUnbiased hbb').2 i i']
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_ι]
    ring
  have hsplit :
      ∑ p : β × ι, ∑ p' : β × ι, ⟪Function.uncurry u p, Function.uncurry u p'⟫_ℝ ^ (2 * k) =
        ∑ b : β, ∑ b' : β, ∑ i : ι, ∑ i' : ι, ⟪u b i, u b' i'⟫_ℝ ^ (2 * k) := by
    calc ∑ p : β × ι, ∑ p' : β × ι, ⟪Function.uncurry u p, Function.uncurry u p'⟫_ℝ ^ (2 * k)
      _ = ∑ b : β, ∑ i : ι, ∑ b' : β, ∑ i' : ι, ⟪u b i, u b' i'⟫_ℝ ^ (2 * k) := by
          simp_rw [Fintype.sum_prod_type, Function.uncurry_apply_pair]
      _ = ∑ b : β, ∑ b' : β, ∑ i : ι, ∑ i' : ι, ⟪u b i, u b' i'⟫_ℝ ^ (2 * k) := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
  have hinner_b : ∀ b : β,
      (∑ b' : β, ∑ i : ι, ∑ i' : ι, ⟪u b i, u b' i'⟫_ℝ ^ (2 * k)) =
        (d : ℝ) + ((d / 2 : ℕ) : ℝ) * ((d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ k) := fun b ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hdiag b]
    have hrest : ∑ b' ∈ Finset.univ.erase b,
        ∑ i : ι, ∑ i' : ι, ⟪u b i, u b' i'⟫_ℝ ^ (2 * k) =
        ∑ _b' ∈ Finset.univ.erase b, ((d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ k) :=
      Finset.sum_congr rfl fun b' hb' ↦ hoff b b' (Finset.ne_of_mem_erase hb').symm
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ, hcard_β, Nat.add_sub_cancel, nsmul_eq_mul]
  have htotal :
      ∑ p : β × ι, ∑ p' : β × ι, ⟪Function.uncurry u p, Function.uncurry u p'⟫_ℝ ^ (2 * k) =
        (((d / 2 : ℕ) : ℝ) + 1) *
          ((d : ℝ) + ((d / 2 : ℕ) : ℝ) * ((d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ k)) := by
    rw [hsplit]
    simp_rw [hinner_b, Finset.sum_const, Finset.card_univ, hcard_β, nsmul_eq_mul]
    push_cast
    ring
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hhalf : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hd_even
  have hcard_prod : (Fintype.card (β × ι) : ℝ) = (((d / 2 : ℕ) : ℝ) + 1) * (d : ℝ) := by
    rw [Fintype.card_prod, hcard_β, hcard_ι]
    push_cast
    ring
  have hden_ne : (((d / 2 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  rw [htotal, hcard_prod, show Module.finrank ℝ E = d from rfl]
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · rw [projDesignConst_one, pow_one]
    field_simp [hd_ne, hden_ne]
    ring
  · rw [projDesignConst_two]
    field_simp [hd_ne, hden_ne]
    rw [← hhalf]
    ring

end MutuallyUnbiasedBases

/-! ### Section 5: Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Standard basis `{e₀, e₁}` of `EuclideanSpace ℝ (Fin 2)`. -/
def stdBasisFinTwo : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[0, 1]

/-- Hadamard-rotated orthonormal basis `{(e₀ + e₁)/√2, (e₀ - e₁)/√2}` of
`EuclideanSpace ℝ (Fin 2)`. -/
def hadamardBasisFinTwo : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1 / √2, 1 / √2]
  | 1 => !₂[1 / √2, -(1 / √2)]

/-- Pair of mutually unbiased orthonormal bases in `EuclideanSpace ℝ (Fin 2)`. -/
def mubPairFinTwo : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => stdBasisFinTwo
  | 1 => hadamardBasisFinTwo

private lemma orthonormal_stdBasisFinTwo : Orthonormal ℝ stdBasisFinTwo := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [stdBasisFinTwo, RCLike.inner_apply]

private lemma orthonormal_hadamardBasisFinTwo : Orthonormal ℝ hadamardBasisFinTwo := by
  rw [orthonormal_iff_ite]
  intro i j
  have hinv2 : (√2)⁻¹ * (√2)⁻¹ = (2⁻¹ : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [hadamardBasisFinTwo, RCLike.inner_apply, hinv2]
  all_goals norm_num

/-- **Positive witness** for `AreUnbiased`: the standard basis and Hadamard basis in `ℝ²` are
unbiased. -/
theorem areUnbiased_std_hadamard_finTwo :
    AreUnbiased stdBasisFinTwo hadamardBasisFinTwo := by
  refine ⟨by rw [finrank_euclideanSpace_fin]; norm_num, fun i j ↦ ?_⟩
  rw [finrank_euclideanSpace_fin, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [stdBasisFinTwo, hadamardBasisFinTwo, RCLike.inner_apply]

/-- **Negative witness** for `AreUnbiased`: the standard basis of `ℝ²` is not unbiased to
itself. -/
theorem not_areUnbiased_self_stdBasisFinTwo :
    ¬ AreUnbiased stdBasisFinTwo stdBasisFinTwo := by
  intro h
  have h00 := h.2 0 0
  rw [finrank_euclideanSpace_fin, PiLp.inner_apply, Fin.sum_univ_two] at h00
  simp [stdBasisFinTwo] at h00

/-- **Dimension-zero negative witness** for `AreUnbiased`: no families in
`EuclideanSpace ℝ (Fin 0)` are unbiased since `Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0`. -/
theorem not_areUnbiased_finZero :
    ¬ AreUnbiased (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 0)))
      (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 0))) := by
  intro h
  have hpos := h.finrank_pos
  rw [finrank_euclideanSpace_fin] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- **Positive witness** for `IsMutuallyUnbiasedBases`: `mubPairFinTwo` is a pair of mutually
unbiased bases in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMutuallyUnbiasedBases_mubPairFinTwo : IsMutuallyUnbiasedBases mubPairFinTwo := by
  refine ⟨fun b ↦ ?_, fun b b' hbb' ↦ ?_⟩
  · fin_cases b
    · exact orthonormal_stdBasisFinTwo
    · exact orthonormal_hadamardBasisFinTwo
  · fin_cases b <;> fin_cases b'
    · exact (hbb' rfl).elim
    · exact areUnbiased_std_hadamard_finTwo
    · exact areUnbiased_std_hadamard_finTwo.symm
    · exact (hbb' rfl).elim

/-- **Positive witness** for `IsProjectiveDesign`: concatenating the standard and Hadamard bases
in `EuclideanSpace ℝ (Fin 2)` yields a projective `2`-design. -/
theorem isProjectiveDesign_two_mubPairFinTwo :
    IsProjectiveDesign (Function.uncurry mubPairFinTwo) 2 :=
  isMutuallyUnbiasedBases_mubPairFinTwo.isProjectiveDesign_two
    (by rw [finrank_euclideanSpace_fin]; exact ⟨1, rfl⟩)
    (by simp) (by simp)

/-- **Positive witness** for `IsProjectiveDesign` at `t = 1`: the standard basis of
`EuclideanSpace ℝ (Fin 2)` forms a projective `1`-design. -/
theorem isProjectiveDesign_one_stdBasisFinTwo : IsProjectiveDesign stdBasisFinTwo 1 := by
  refine ⟨⟨0⟩, fun l ↦ ?_, fun k hk1 hk2 x ↦ ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    exact orthonormal_stdBasisFinTwo.1 l
  · obtain rfl : k = 1 := by omega
    rw [finrank_euclideanSpace_fin, projDesignConst_one, Fintype.card_fin, Fin.sum_univ_two,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp [stdBasisFinTwo, RCLike.inner_apply]
    ring

/-- **Negative sharpness witness** for `IsProjectiveDesign`: the standard basis of
`EuclideanSpace ℝ (Fin 2)` fails to be a projective `2`-design. -/
theorem not_isProjectiveDesign_two_stdBasisFinTwo : ¬ IsProjectiveDesign stdBasisFinTwo 2 := by
  intro h
  have h2 := h.2.2 2 (by omega) le_rfl (stdBasisFinTwo 0)
  rw [finrank_euclideanSpace_fin, projDesignConst_two, Fintype.card_fin, Fin.sum_univ_two,
    orthonormal_stdBasisFinTwo.1 0, PiLp.inner_apply, Fin.sum_univ_two,
    PiLp.inner_apply, Fin.sum_univ_two] at h2
  simp [stdBasisFinTwo, RCLike.inner_apply] at h2
  norm_num at h2

end Witnesses

/-! ### Section 6: Bridges to spherical designs and matrix mutual unbiasedness -/

section Bridges

/-- Every spherical `(2 * t)`-design `x : Fin N → Quadrature.UnitSphere d` yields a projective
`t`-design in `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem isProjectiveDesign_of_isSphericalDesign {d t N : ℕ} {x : Fin N → Quadrature.UnitSphere d}
    (hx : Quadrature.IsSphericalDesign d (2 * t) x) :
    IsProjectiveDesign (fun i ↦ (x i : EuclideanSpace ℝ (Fin (d + 1)))) t := by
  rw [Quadrature.isSphericalDesign_iff] at hx
  refine ⟨Fin.pos_iff_nonempty.mp (by omega), fun i ↦ (x i).2, fun k hk1 hk2 z ↦ ?_⟩
  let P : MvPolynomial (Fin (d + 1)) ℝ := (∑ j : Fin (d + 1), z j • MvPolynomial.X j) ^ (2 * k)
  have hP_hom : P.IsHomogeneous (2 * k) :=
    (MvPolynomial.mem_homogeneousSubmodule (2 * k) P).mp
      (TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule (z : Fin (d + 1) → ℝ) (2 * k))
  have hev : ∀ y : EuclideanSpace ℝ (Fin (d + 1)),
      MvPolynomial.eval (fun j ↦ y j) P = ⟪z, y⟫_ℝ ^ (2 * k) := fun y ↦ by
    simp only [P, map_pow, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (z j) (y j)
  have hquad := hx.2 P (hP_hom.totalDegree_le.trans (by omega))
  simp_rw [MvPolynomial.sphereEval_apply, hev, Quadrature.sphereProbMeasure_def] at hquad
  rw [integral_inner_pow_two_mul_uniformSphereMeasure z k] at hquad
  rw [div_eq_inv_mul, Fintype.card_fin, ← hquad]

private def negUnitSphere {d : ℕ} (y : Quadrature.UnitSphere d) : Quadrature.UnitSphere d :=
  ⟨-(y : EuclideanSpace ℝ (Fin (d + 1))),
    mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, mem_sphere_zero_iff_norm.mp y.2])⟩

/-- Antipodal doubling of a point family `u : Fin N → Quadrature.UnitSphere d`, indexed by
`Fin (2 * N)` (`u i` for `i < N` and `-u (i - N)` for `N ≤ i`). -/
def antipodalSphereFamily {d N : ℕ} (u : Fin N → Quadrature.UnitSphere d)
    (i : Fin (2 * N)) : Quadrature.UnitSphere d :=
  if h : (i : ℕ) < N then u ⟨i, h⟩
  else ⟨-(u ⟨(i : ℕ) - N, by omega⟩ : EuclideanSpace ℝ (Fin (d + 1))),
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_neg, mem_sphere_zero_iff_norm.mp (u ⟨(i : ℕ) - N, by omega⟩).2])⟩

/-- Definitional unfolding of `InnerProductGeometry.antipodalSphereFamily`. -/
theorem antipodalSphereFamily_def {d N : ℕ} (u : Fin N → Quadrature.UnitSphere d)
    (i : Fin (2 * N)) :
    antipodalSphereFamily u i =
      if h : (i : ℕ) < N then u ⟨i, h⟩
      else ⟨-(u ⟨(i : ℕ) - N, by omega⟩ : EuclideanSpace ℝ (Fin (d + 1))),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_neg, mem_sphere_zero_iff_norm.mp (u ⟨(i : ℕ) - N, by omega⟩).2])⟩ :=
  rfl

private lemma sum_antipodalSphereFamily {d N : ℕ} (u : Fin N → Quadrature.UnitSphere d)
    (f : Quadrature.UnitSphere d → ℝ) :
    ∑ i : Fin (2 * N), f (antipodalSphereFamily u i) =
      ∑ j : Fin N, (f (u j) + f (negUnitSphere (u j))) := by
  let e : Fin N ⊕ Fin N ≃ Fin (2 * N) := finSumFinEquiv.trans (finCongr (two_mul N).symm)
  rw [← e.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : antipodalSphereFamily u (e (Sum.inl j)) = u j := by
    have hlt : ((e (Sum.inl j) : Fin (2 * N)) : ℕ) < N := by simp [e, finCongr_apply]
    rw [antipodalSphereFamily_def, dite_eq_left hlt]
    congr 1
  have h2 : antipodalSphereFamily u (e (Sum.inr j)) = negUnitSphere (u j) := by
    have hnot : ¬ ((e (Sum.inr j) : Fin (2 * N)) : ℕ) < N := by simp [e, finCongr_apply]
    rw [antipodalSphereFamily_def, dite_eq_right hnot]
    apply Subtype.ext
    change -(u ⟨((e (Sum.inr j) : Fin (2 * N)) : ℕ) - N, _⟩ :
      EuclideanSpace ℝ (Fin (d + 1))) = -(u j : EuclideanSpace ℝ (Fin (d + 1)))
    congr 2; ext; simp [e, finCongr_apply]
  rw [h1, h2]

private lemma integrable_sphereEval {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℝ) :
    Integrable (MvPolynomial.sphereEval P) (Quadrature.sphereProbMeasure d) := by
  rw [Quadrature.sphereProbMeasure_def]
  exact (integrable_eval_sphere_uniformSphereMeasure P).congr
    (ae_of_all _ fun v ↦ (MvPolynomial.sphereEval_apply P v).symm)

/-- A finite family `u : Fin N → Quadrature.UnitSphere d` is a projective `t`-design in
`EuclideanSpace ℝ (Fin (d + 1))` if and only if its antipodal double `antipodalSphereFamily u` is
a spherical `(2 * t)`-design on `Quadrature.UnitSphere d`. -/
theorem isSphericalDesign_antipodal_iff_isProjectiveDesign {d N : ℕ}
    (u : Fin N → Quadrature.UnitSphere d) (t : ℕ) :
    Quadrature.IsSphericalDesign d (2 * t) (antipodalSphereFamily u) ↔
      IsProjectiveDesign (fun i ↦ (u i : EuclideanSpace ℝ (Fin (d + 1)))) t := by
  constructor
  · intro hx
    have hanti := isProjectiveDesign_of_isSphericalDesign hx
    have hN : 1 ≤ N := by
      have := (Quadrature.isSphericalDesign_iff d (2 * t) _).mp hx |>.1; omega
    refine ⟨Fin.pos_iff_nonempty.mp hN, fun j ↦ (u j).2, fun k hk1 hk2 z ↦ ?_⟩
    have hmom := hanti.2.2 k hk1 hk2 z
    have heven : ∀ j : Fin N,
        ⟪z, (negUnitSphere (u j) : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ^ (2 * k) =
          ⟪z, (u j : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ^ (2 * k) := fun j ↦ by
      change ⟪z, -(u j : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ^ (2 * k) = _
      rw [inner_neg_right, (even_two_mul k).neg_pow]
    have hsum := sum_antipodalSphereFamily u
      (fun y ↦ ⟪z, (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ^ (2 * k))
    simp_rw [heven, ← two_mul, ← Finset.mul_sum] at hsum
    rw [hsum, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
      mul_div_mul_left _ _ two_ne_zero] at hmom
    simpa [Fintype.card_fin] using hmom
  · intro hu
    obtain ⟨i₀⟩ := hu.nonempty
    have hN : 1 ≤ N := i₀.pos
    rw [Quadrature.isSphericalDesign_iff]
    refine ⟨by omega, fun P hP ↦ ?_⟩
    have hterm : ∀ m ∈ Finset.range (P.totalDegree + 1),
        ∫ y, MvPolynomial.sphereEval (MvPolynomial.homogeneousComponent m P) y
            ∂Quadrature.sphereProbMeasure d =
          ((2 * N : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 * N),
            MvPolynomial.sphereEval (MvPolynomial.homogeneousComponent m P)
              (antipodalSphereFamily u i) := by
      intro m hm
      have hm_le : m ≤ 2 * t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hP
      set Q := MvPolynomial.homogeneousComponent m P
      have hQ : Q.IsHomogeneous m := MvPolynomial.homogeneousComponent_isHomogeneous m P
      have hneg : ∀ y : Quadrature.UnitSphere d,
          MvPolynomial.sphereEval Q (negUnitSphere y) =
            (-1 : ℝ) ^ m * MvPolynomial.sphereEval Q y := fun y ↦ by
        rw [MvPolynomial.sphereEval_apply, MvPolynomial.sphereEval_apply]
        have hcoord : (fun i : Fin (d + 1) ↦ (negUnitSphere y).1 i) =
            (-1 : ℝ) • fun i : Fin (d + 1) ↦ y.1 i :=
          funext fun i ↦ neg_eq_neg_one_mul (y.1 i)
        rw [hcoord, hQ.eval_smul]
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have hk : k ≤ t := by omega
        have hcub := hu.average_eval_eq_integral_uniformSphereMeasure hk hQ
        have hneg1 : ∀ y : Quadrature.UnitSphere d,
            MvPolynomial.sphereEval Q (negUnitSphere y) = MvPolynomial.sphereEval Q y :=
          fun y ↦ by rw [hneg y, (even_two_mul k).neg_one_pow, one_mul]
        have hev_u : ∀ j : Fin N, MvPolynomial.sphereEval Q (u j) =
            MvPolynomial.eval (u j : Fin (d + 1) → ℝ) Q :=
          fun j ↦ MvPolynomial.sphereEval_apply Q (u j)
        rw [sum_antipodalSphereFamily]
        simp_rw [hneg1, hev_u, ← two_mul, ← Finset.mul_sum]
        have hint_eq : ∫ y : Quadrature.UnitSphere d, MvPolynomial.sphereEval Q y
              ∂Quadrature.sphereProbMeasure d =
            ∫ y : Quadrature.UnitSphere d, MvPolynomial.eval (y : Fin (d + 1) → ℝ) Q
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
          rw [Quadrature.sphereProbMeasure_def]
          exact integral_congr_ae (ae_of_all _ fun y ↦ MvPolynomial.sphereEval_apply Q y)
        rw [hint_eq, ← hcub, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hN_ne]
      · have hneg1 : ∀ y : Quadrature.UnitSphere d,
            MvPolynomial.sphereEval Q (negUnitSphere y) = -MvPolynomial.sphereEval Q y :=
          fun y ↦ by rw [hneg y, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul]
        have hrhs : ∑ i : Fin (2 * N),
            MvPolynomial.sphereEval Q (antipodalSphereFamily u i) = 0 := by
          rw [sum_antipodalSphereFamily]; simp_rw [hneg1, add_neg_cancel, Finset.sum_const_zero]
        have hantip : (Quadrature.sphereProbMeasure d).map negUnitSphere =
            Quadrature.sphereProbMeasure d := by
          rw [Quadrature.sphereProbMeasure_def]
          exact (LinearIsometryEquiv.neg ℝ
            (E := EuclideanSpace ℝ (Fin (d + 1)))).map_uniformSphereMeasure
        have hmeas : AEMeasurable negUnitSphere (Quadrature.sphereProbMeasure d) :=
          (continuous_subtype_val.neg.subtype_mk _).measurable.aemeasurable
        have hmap := integral_map hmeas
          (by rw [hantip]; exact (integrable_sphereEval Q).aestronglyMeasurable)
        rw [hantip] at hmap
        have hlhs_eq : ∫ y, MvPolynomial.sphereEval Q y ∂Quadrature.sphereProbMeasure d =
            -(∫ y, MvPolynomial.sphereEval Q y ∂Quadrature.sphereProbMeasure d) := by
          conv_lhs => rw [hmap]
          rw [← integral_neg]
          exact integral_congr_ae (ae_of_all _ hneg1)
        have hlhs : ∫ y, MvPolynomial.sphereEval Q y ∂Quadrature.sphereProbMeasure d = 0 := by
          linarith
        rw [hlhs, hrhs, mul_zero]
    have hP_eq : ∀ y : Quadrature.UnitSphere d, MvPolynomial.sphereEval P y =
        ∑ m ∈ Finset.range (P.totalDegree + 1),
          MvPolynomial.sphereEval (MvPolynomial.homogeneousComponent m P) y := fun y ↦ by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
      simp [map_sum]
    simp_rw [hP_eq]
    rw [integral_finsetSum _ fun m _ ↦ integrable_sphereEval _, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl hterm

/-- Column families of two real matrices `Φ : Matrix I J₁ ℝ` and `Ψ : Matrix I J₂ ℝ` are
unbiased if and only if `0 < Fintype.card I` and `Φ, Ψ` are mutually unbiased with
cross-coherence `Real.sqrt (Fintype.card I : ℝ)⁻¹`. -/
theorem areUnbiased_frameCol_iff_isMutuallyUnbiased {I J₁ J₂ : Type*} [Fintype I]
    (Φ : Matrix I J₁ ℝ) (Ψ : Matrix I J₂ ℝ) :
    AreUnbiased (Matrix.frameCol Φ) (Matrix.frameCol Ψ) ↔
      0 < Fintype.card I ∧
        Matrix.IsMutuallyUnbiased Φ Ψ (Real.sqrt (Fintype.card I : ℝ)⁻¹) := by
  rw [areUnbiased_iff, Matrix.isMutuallyUnbiased_iff, finrank_euclideanSpace]
  refine and_congr_right fun _ ↦ ?_
  have hnonneg : 0 ≤ (Fintype.card I : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  refine ⟨fun h ↦ ⟨Real.sqrt_nonneg _, fun j₁ j₂ ↦ ?_⟩, fun ⟨_, h⟩ j₁ j₂ ↦ ?_⟩
  · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, h j₁ j₂]
  · have hj := h j₁ j₂; rw [Real.norm_eq_abs] at hj; rw [← sq_abs, hj, Real.sq_sqrt hnonneg]

/-- If `0 < Fintype.card I` and a family of matrices `A : β → Matrix I J ℝ` has orthonormal
columns and is pairwise `Matrix.IsMutuallyUnbiased` with cross-coherence
`Real.sqrt (Fintype.card I : ℝ)⁻¹`, then their column families form mutually unbiased bases in
`EuclideanSpace ℝ I`. -/
theorem isMutuallyUnbiasedBases_frameCol_of_isMutuallyUnbiased {β I J : Type*} [Fintype I]
    (hI : 0 < Fintype.card I) {A : β → Matrix I J ℝ}
    (horth : ∀ b, Orthonormal ℝ (Matrix.frameCol (A b)))
    (hmub : Pairwise fun b b' ↦
      Matrix.IsMutuallyUnbiased (A b) (A b') (Real.sqrt (Fintype.card I : ℝ)⁻¹)) :
    IsMutuallyUnbiasedBases (fun b ↦ Matrix.frameCol (A b)) :=
  ⟨horth, fun _ _ hbb' ↦ (areUnbiased_frameCol_iff_isMutuallyUnbiased _ _).mpr ⟨hI, hmub hbb'⟩⟩

/-- When `β` is nontrivial, the column families of `A : β → Matrix I J ℝ` form mutually unbiased
bases in `EuclideanSpace ℝ I` if and only if `0 < Fintype.card I`, each `A b` has orthonormal
columns, and distinct matrices `A b`, `A b'` are mutually unbiased with cross-coherence
`Real.sqrt (Fintype.card I : ℝ)⁻¹`. -/
theorem isMutuallyUnbiasedBases_frameCol_iff {β I J : Type*} [Fintype I] [Nontrivial β]
    (A : β → Matrix I J ℝ) :
    IsMutuallyUnbiasedBases (fun b ↦ Matrix.frameCol (A b)) ↔
      0 < Fintype.card I ∧ (∀ b, Orthonormal ℝ (Matrix.frameCol (A b))) ∧
        Pairwise fun b b' ↦
          Matrix.IsMutuallyUnbiased (A b) (A b') (Real.sqrt (Fintype.card I : ℝ)⁻¹) := by
  refine ⟨fun hu ↦ ?_, fun ⟨hI, horth, hmub⟩ ↦
    isMutuallyUnbiasedBases_frameCol_of_isMutuallyUnbiased hI horth hmub⟩
  obtain ⟨b, b', hbb'⟩ := exists_pair_ne β
  exact ⟨((areUnbiased_frameCol_iff_isMutuallyUnbiased (A b) (A b')).mp (hu.areUnbiased hbb')).1,
    hu.orthonormal, fun _ _ hne ↦
    ((areUnbiased_frameCol_iff_isMutuallyUnbiased _ _).mp (hu.areUnbiased hne)).2⟩

end Bridges

end InnerProductGeometry
