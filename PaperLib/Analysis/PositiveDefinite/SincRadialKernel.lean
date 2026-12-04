module

public import PaperLib.Analysis.Matrix.SincKernel
public import PaperLib.Geometry.Sphere.ZonalIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.PositiveDefinite.AddGroup
public import TauCeti.Analysis.PositiveDefinite.FourierAtom

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.Bochner.BochnerTheorem

/-!
# Three-Dimensional Radial Sinc Kernels and Isotropic Correlation Matrices

On any finite-dimensional real inner product space `E` of dimension at most `3`, the radial
normalized cardinal sine kernel `(x, y) ↦ PaperLib.Real.normalizedSinc (c * dist x y)` is positive
semidefinite for every scale `c : ℝ`. The proof realizes
`v ↦ PaperLib.Real.normalizedSinc (c * ‖v‖)` in dimension `3` as the Fourier-convention transform
of the uniform measure on the sphere of radius `|c| / 2` via zonal integration on `S² ⊆ ℝ³`,
invokes Bochner's converse theorem (`TauCeti`), and pulls positive definiteness back to
`finrank ℝ E ≤ 3` along a linear isometric embedding into `ℝ³`.

## Main declarations

* `Real.integral_fourierAtom_uniformSphereMeasure_finrank_three`: Bochner sphere representation
  of `(PaperLib.Real.normalizedSinc (c * ‖v‖) : ℂ)` in ambient dimension `3`.
* `Real.isPositiveDefiniteSub_normalizedSinc_norm`: positive definiteness of
  `v ↦ (PaperLib.Real.normalizedSinc (c * ‖v‖) : ℂ)` for `Module.finrank ℝ E ≤ 3`.
* `Matrix.radialSincKernel`, `Matrix.radialSincMatrix`, `Matrix.radialSincMatrixC`,
  `Matrix.isSymm_radialSincMatrix`, `Matrix.isHermitian_radialSincMatrix`,
  `Matrix.isHermitian_radialSincMatrixC`, `Matrix.radialSincMatrix_diag`,
  `Matrix.radialSincMatrixC_diag`, `Matrix.trace_radialSincMatrix`,
  `Matrix.trace_radialSincMatrixC`: real and complex radial sinc kernel matrices and basic symmetry,
  diagonal, and trace identities.
* `Matrix.posSemidef_radialSincMatrixC`, `Matrix.posSemidef_radialSincMatrix`,
  `Matrix.posSemidef_radialSincMatrixC_euclideanSpace`,
  `Matrix.posSemidef_radialSincMatrix_euclideanSpace`: positive semidefiniteness of radial sinc
  matrices for arbitrary finite or infinite node configurations in dimension `≤ 3`.
-/

public section

noncomputable section

open MeasureTheory Metric Real TauCeti TauCeti.Probability
open scoped ComplexOrder Matrix RealInnerProductSpace

namespace Real

/-! ### Bochner Spectral Sphere Representation in Dimension 3 -/

/-- In any 3-dimensional real inner product space `E`,
`(PaperLib.Real.normalizedSinc (c * ‖v‖) : ℂ)` is the Fourier-convention transform of the rescaled
uniform probability measure on the unit sphere `Metric.sphere (0 : E) 1`. -/
theorem integral_fourierAtom_uniformSphereMeasure_finrank_three {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : Module.finrank ℝ E = 3) (c : ℝ) (v : E) :
    (PaperLib.Real.normalizedSinc (c * ‖v‖) : ℂ) =
      ∫ q, fourierAtom v q
        ∂((uniformSphereMeasure E).map fun y : sphere (0 : E) 1 ↦ (c / 2) • (y : E)) := by
  have hmeas : Measurable (fun y : sphere (0 : E) 1 ↦ (c / 2) • (y : E)) := by
    fun_prop
  have hint_eq :
      (∫ q, fourierAtom v q
          ∂((uniformSphereMeasure E).map fun y : sphere (0 : E) 1 ↦ (c / 2) • (y : E))) =
        ∫ y : sphere (0 : E) 1, fourierAtom v ((c / 2) • (y : E)) ∂uniformSphereMeasure E := by
    refine integral_map hmeas.aemeasurable ?_
    exact (continuous_fourierAtom v).aestronglyMeasurable
  rw [hint_eq]
  by_cases hv : v = 0
  · subst hv
    have hfin : 0 < Module.finrank ℝ E := by omega
    have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin
    simp [Measure.real_def]
  · let x : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    have hv_eq : v = ‖v‖ • (x : E) := by
      dsimp [x]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
    let g : ℝ → ℂ := fun τ ↦ Complex.exp (-Complex.I * Real.pi * (c * ‖v‖) * τ)
    have hfun : (fun y : sphere (0 : E) 1 ↦ fourierAtom v ((c / 2) • (y : E))) =
        fun y : sphere (0 : E) 1 ↦ g ⟪(x : E), (y : E)⟫ := by
      ext y
      rw [fourierAtom_apply, hv_eq, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (y : E) (x : E)]
      dsimp [g]
      congr 1
      push_cast
      ring
    rw [hfun]
    have hd2 : 2 ≤ Module.finrank ℝ E := by omega
    have hg_meas : AEStronglyMeasurable g ((uniformSphereMeasure E).map
        (fun y : sphere (0 : E) 1 ↦ ⟪(x : E), (y : E)⟫)) := by
      have hcont : Continuous g := by fun_prop
      exact hcont.aestronglyMeasurable
    rw [Metric.integral_zonal_uniformSphereMeasure_height hd2 x hg_meas, hd]
    norm_num only [Nat.reduceSub, Nat.cast_ofNat, div_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, sub_self, Real.rpow_zero]
    rw [Metric.sphericalZonalDensityConst_two]
    have hconst_pow :
        (∫ τ in (-1 : ℝ)..1, (1 : ℝ) • g τ) = ∫ τ in (-1 : ℝ)..1, g τ := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp
    rw [hconst_pow, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    have hneg :
        (∫ τ in (-1 : ℝ)..1, g τ) =
          ∫ τ in (-1 : ℝ)..1, Complex.exp (Complex.I * Real.pi * (c * ‖v‖) * τ) := by
      simpa [g, mul_neg, neg_mul] using
        (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) g).symm
    have hexp := PaperLib.Real.normalizedSinc_eq_integral_exp (c * ‖v‖)
    push_cast at hexp
    rw [hneg, hexp]

private lemma isPositiveDefiniteSub_normalizedSinc_norm_euclideanThree (c : ℝ) :
    IsPositiveDefiniteSub
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ (PaperLib.Real.normalizedSinc (c * ‖v‖) : ℂ)) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
      fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (c / 2) • (y : EuclideanSpace ℝ (Fin 3))
  have hmeas : Measurable (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (c / 2) • (y : EuclideanSpace ℝ (Fin 3))) := by
    fun_prop
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have hd3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hrep : ∀ v : EuclideanSpace ℝ (Fin 3),
      (PaperLib.Real.normalizedSinc (c * ‖v‖) : ℂ) = ∫ q, fourierAtom v q ∂μ :=
    fun v ↦ integral_fourierAtom_uniformSphereMeasure_finrank_three hd3 c v
  exact (continuous_and_isPositiveDefiniteSub_of_integral_fourierAtom_eq μ hrep).2

private def padEuclideanToThree (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →+ EuclideanSpace ℝ (Fin 3) where
  toFun := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ if h : j.val < d then x ⟨j.val, h⟩ else 0
  map_zero' := by
    ext j
    simp only [PiLp.zero_apply]
    split_ifs <;> rfl
  map_add' := fun x y ↦ by
    ext j
    simp only [PiLp.add_apply]
    split_ifs <;> simp

private lemma norm_padEuclideanToThree {d : ℕ} (hd : d ≤ 3) (x : EuclideanSpace ℝ (Fin d)) :
    ‖padEuclideanToThree d x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  dsimp [padEuclideanToThree]
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp [Fin.sum_univ_three, Fin.sum_univ_two]
  · simp [Fin.sum_univ_three]

private lemma exists_addMonoidHom_isometry_to_euclideanThree {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E ≤ 3) :
    ∃ φ : E →+ EuclideanSpace ℝ (Fin 3), ∀ v : E, ‖φ v‖ = ‖v‖ := by
  let b := stdOrthonormalBasis ℝ E
  refine ⟨(padEuclideanToThree (Module.finrank ℝ E)).comp
    b.repr.toLinearMap.toAddMonoidHom, fun v ↦ ?_⟩
  change ‖padEuclideanToThree (Module.finrank ℝ E) (b.repr v)‖ = ‖v‖
  rw [norm_padEuclideanToThree hd, b.repr.norm_map]

/-- On any finite-dimensional real inner product space `E` with `Module.finrank ℝ E ≤ 3` and any
bandwidth scale `c : ℝ`, the radial normalized sinc function
`v ↦ (PaperLib.Real.normalizedSinc (c * ‖v‖) : ℂ)` is positive definite in the subtraction sense
(`TauCeti.IsPositiveDefiniteSub`). -/
theorem isPositiveDefiniteSub_normalizedSinc_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E ≤ 3) (c : ℝ) :
    IsPositiveDefiniteSub fun v : E ↦ (PaperLib.Real.normalizedSinc (c * ‖v‖) : ℂ) := by
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_isometry_to_euclideanThree hd
  have hcomp := (isPositiveDefiniteSub_normalizedSinc_norm_euclideanThree c).comp_addMonoidHom φ
  simpa only [hφ] using hcomp

end Real

namespace Matrix

/-! ### Radial Sinc Kernel and Real/Complex Correlation Matrices -/

/-- The radial normalized sinc kernel
`radialSincKernel E c x y = PaperLib.Real.normalizedSinc (c * dist x y)` on a pseudometric space `E`
with spatial scaling `c : ℝ`. -/
def radialSincKernel (E : Type*) [PseudoMetricSpace E] (c : ℝ) (x y : E) : ℝ :=
  PaperLib.Real.normalizedSinc (c * dist x y)

/-- Definitional unfolding of `Matrix.radialSincKernel`. -/
theorem radialSincKernel_def {E : Type*} [PseudoMetricSpace E] (c : ℝ) (x y : E) :
    radialSincKernel E c x y = PaperLib.Real.normalizedSinc (c * dist x y) := by rfl

/-- Evaluating `Matrix.radialSincKernel` on the diagonal `x = y` gives `1`. -/
@[simp, grind =]
theorem radialSincKernel_self {E : Type*} [PseudoMetricSpace E] (c : ℝ) (x : E) :
    radialSincKernel E c x x = 1 := by
  simp [radialSincKernel_def]

/-- Symmetry of `Matrix.radialSincKernel`:
`radialSincKernel E c y x = radialSincKernel E c x y`. -/
theorem radialSincKernel_symm {E : Type*} [PseudoMetricSpace E] (c : ℝ) (x y : E) :
    radialSincKernel E c y x = radialSincKernel E c x y := by
  rw [radialSincKernel_def, radialSincKernel_def, dist_comm]

/-- Global modulus bound `|radialSincKernel E c x y| ≤ 1`. -/
theorem abs_radialSincKernel_le_one {E : Type*} [PseudoMetricSpace E] (c : ℝ) (x y : E) :
    |radialSincKernel E c x y| ≤ 1 :=
  PaperLib.Real.abs_normalizedSinc_le_one _

/-- Real radial sinc correlation matrix associated with spatial positions `u : ι → E` and scale
`c : ℝ`, with entries `(i, j) ↦ PaperLib.Real.normalizedSinc (c * dist (u i) (u j))`. -/
def radialSincMatrix {ι : Type*} {E : Type*} [PseudoMetricSpace E] (u : ι → E) (c : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ radialSincKernel E c (u i) (u j)

/-- Definitional unfolding of `Matrix.radialSincMatrix`. -/
theorem radialSincMatrix_def {ι : Type*} {E : Type*} [PseudoMetricSpace E] (u : ι → E) (c : ℝ) :
    radialSincMatrix u c = Matrix.of fun i j ↦ radialSincKernel E c (u i) (u j) := by rfl

/-- Entrywise evaluation of `Matrix.radialSincMatrix`. -/
@[simp, grind =]
theorem radialSincMatrix_apply {ι : Type*} {E : Type*} [PseudoMetricSpace E] (u : ι → E) (c : ℝ)
    (i j : ι) :
    radialSincMatrix u c i j = radialSincKernel E c (u i) (u j) := by rfl

/-- Complex lift of `Matrix.radialSincMatrix u c` into `Matrix ι ι ℂ`. -/
def radialSincMatrixC {ι : Type*} {E : Type*} [PseudoMetricSpace E] (u : ι → E) (c : ℝ) :
    Matrix ι ι ℂ :=
  (radialSincMatrix u c).map Complex.ofReal

/-- Definitional unfolding of `Matrix.radialSincMatrixC`. -/
theorem radialSincMatrixC_def {ι : Type*} {E : Type*} [PseudoMetricSpace E] (u : ι → E) (c : ℝ) :
    radialSincMatrixC u c = (radialSincMatrix u c).map Complex.ofReal := by rfl

/-- Entrywise evaluation of `Matrix.radialSincMatrixC`. -/
@[simp, grind =]
theorem radialSincMatrixC_apply {ι : Type*} {E : Type*} [PseudoMetricSpace E] (u : ι → E) (c : ℝ)
    (i j : ι) :
    radialSincMatrixC u c i j = (radialSincKernel E c (u i) (u j) : ℂ) := by rfl

/-- `Matrix.radialSincMatrix u c` is symmetric for any node configuration `u` and scale `c`. -/
theorem isSymm_radialSincMatrix {ι : Type*} {E : Type*} [PseudoMetricSpace E] (u : ι → E)
    (c : ℝ) :
    (radialSincMatrix u c).IsSymm := by
  ext i j
  simp [radialSincKernel_symm]

/-- `Matrix.radialSincMatrix u c` is Hermitian for any node configuration `u` and scale `c`. -/
theorem isHermitian_radialSincMatrix {ι : Type*} {E : Type*} [PseudoMetricSpace E] (u : ι → E)
    (c : ℝ) :
    (radialSincMatrix u c).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_radialSincMatrix u c)

/-- `Matrix.radialSincMatrixC u c` is Hermitian for any node configuration `u` and scale `c`. -/
theorem isHermitian_radialSincMatrixC {ι : Type*} {E : Type*} [PseudoMetricSpace E] (u : ι → E)
    (c : ℝ) :
    (radialSincMatrixC u c).IsHermitian := by
  ext i j
  simp [radialSincKernel_symm]

/-- Every diagonal entry of `Matrix.radialSincMatrix u c` equals `1`. -/
theorem radialSincMatrix_diag {ι : Type*} {E : Type*} [PseudoMetricSpace E] (u : ι → E) (c : ℝ)
    (i : ι) :
    radialSincMatrix u c i i = 1 := by
  simp

/-- Every diagonal entry of `Matrix.radialSincMatrixC u c` equals `1`. -/
theorem radialSincMatrixC_diag {ι : Type*} {E : Type*} [PseudoMetricSpace E] (u : ι → E) (c : ℝ)
    (i : ι) :
    radialSincMatrixC u c i i = 1 := by
  simp

/-- The trace of `Matrix.radialSincMatrix u c` equals `Fintype.card ι`. -/
@[simp]
theorem trace_radialSincMatrix {ι : Type*} [Fintype ι] {E : Type*} [PseudoMetricSpace E]
    (u : ι → E) (c : ℝ) :
    Matrix.trace (radialSincMatrix u c) = Fintype.card ι := by
  simp [Matrix.trace]

/-- The trace of `Matrix.radialSincMatrixC u c` equals `Fintype.card ι`. -/
@[simp]
theorem trace_radialSincMatrixC {ι : Type*} [Fintype ι] {E : Type*} [PseudoMetricSpace E]
    (u : ι → E) (c : ℝ) :
    Matrix.trace (radialSincMatrixC u c) = Fintype.card ι := by
  simp [Matrix.trace]

/-- For any finite-dimensional real inner product space `E` with `Module.finrank ℝ E ≤ 3`, any
node family `u : ι → E`, and any scale `c : ℝ`, `Matrix.radialSincMatrixC u c` is positive
semidefinite. -/
theorem posSemidef_radialSincMatrixC {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E ≤ 3)
    (u : ι → E) (c : ℝ) :
    (radialSincMatrixC u c).PosSemidef := by
  have hpsd := (Real.isPositiveDefiniteSub_normalizedSinc_norm hd c).posSemidef.submatrix u
  have heq :
      Matrix.submatrix
          (Matrix.of fun a b : E ↦ (PaperLib.Real.normalizedSinc (c * ‖a - b‖) : ℂ)) u u =
        radialSincMatrixC u c := by
    ext i j
    simp [radialSincKernel_def, dist_eq_norm]
  exact heq ▸ hpsd

/-- For any finite-dimensional real inner product space `E` with `Module.finrank ℝ E ≤ 3`, any
node family `u : ι → E`, and any scale `c : ℝ`, `Matrix.radialSincMatrix u c` is positive
semidefinite. -/
theorem posSemidef_radialSincMatrix {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E ≤ 3)
    (u : ι → E) (c : ℝ) :
    (radialSincMatrix u c).PosSemidef := by
  refine ⟨isHermitian_radialSincMatrix u c, fun x ↦ ?_⟩
  have hC := (posSemidef_radialSincMatrixC hd u c).2 (x.mapRange Complex.ofReal rfl)
  have hsum :
      ((x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * radialSincMatrix u c i j * xj : ℝ) : ℂ) =
        (x.mapRange Complex.ofReal rfl).sum fun i xi ↦
          (x.mapRange Complex.ofReal rfl).sum fun j xj ↦
            star xi * radialSincMatrixC u c i j * xj := by
    simp only [Finsupp.sum, Finsupp.support_mapRange_of_injective _ _ Complex.ofReal_injective,
      Finsupp.mapRange_apply, radialSincMatrixC_apply, radialSincMatrix_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal, star_trivial]
  rw [← hsum] at hC
  exact RCLike.ofReal_nonneg.mp hC

/-- Complex radial sinc matrices on `EuclideanSpace ℝ (Fin d)` for `d ≤ 3` are positive
semidefinite for any node family `u : ι → EuclideanSpace ℝ (Fin d)` and scale `c : ℝ`. -/
theorem posSemidef_radialSincMatrixC_euclideanSpace {ι : Type*} {d : ℕ} (hd : d ≤ 3)
    (u : ι → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    (radialSincMatrixC u c).PosSemidef :=
  posSemidef_radialSincMatrixC (by simpa using hd) u c

/-- Real radial sinc matrices on `EuclideanSpace ℝ (Fin d)` for `d ≤ 3` are positive
semidefinite for any node family `u : ι → EuclideanSpace ℝ (Fin d)` and scale `c : ℝ`. -/
theorem posSemidef_radialSincMatrix_euclideanSpace {ι : Type*} {d : ℕ} (hd : d ≤ 3)
    (u : ι → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    (radialSincMatrix u c).PosSemidef :=
  posSemidef_radialSincMatrix (by simpa using hd) u c

end Matrix

end
