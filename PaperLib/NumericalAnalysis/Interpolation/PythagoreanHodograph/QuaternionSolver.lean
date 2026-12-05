module

public import PaperLib.Algebra.Quaternion.SpatialRotation

/-!
# Spatial Hodograph Quadratic Quaternion Calculus and Farouki's Solver

This module develops the quaternionic algebraic calculus for spatial Pythagorean-hodograph (PH)
curves on `ℍ[ℝ]` (`Quaternion ℝ`) and `EuclideanSpace ℝ (Fin 3)`, building on the scalar–vector
decomposition and $\mathrm{SO}(3)$ rotation machinery in
`PaperLib.Algebra.Quaternion.SpatialRotation`:

1. **Canonical imaginary basis and phase exponential** (`PaperLib.NumericalAnalysis.quatI`,
   `PaperLib.NumericalAnalysis.quatE₀`, `PaperLib.NumericalAnalysis.quatE₁`,
   `PaperLib.NumericalAnalysis.quatE₂`, `PaperLib.NumericalAnalysis.quatExpI`):
   the distinguished pure unit quaternion $\mathbf{i} = \langle 0, 1, 0, 0 \rangle$, standard
   orthonormal basis of $\mathbb{R}^3$, and the unit-circle phase exponential
   $\exp(\mathbf{i}\theta) = \cos\theta + \mathbf{i}\sin\theta$ commuting with $\mathbf{i}$.
2. **Spatial hodograph quadratic and symmetric bilinear operators**
   (`PaperLib.NumericalAnalysis.quatQuad`, `PaperLib.NumericalAnalysis.quatQuadVec`,
   `PaperLib.NumericalAnalysis.quatSymProd`, `PaperLib.NumericalAnalysis.quatSymProdVec`):
   the quadratic map $X \mapsto X \mathbf{i} X^*$ and its polarization
   $(X, Y) \mapsto X \mathbf{i} Y^* + Y \mathbf{i} X^*$, pure-vector preservation, norm identity
   $\|\mathrm{vec}(X \mathbf{i} X^*)\| = \|X\|^2$, bilinearity, right phase-shift invariance
   under $\exp(\mathbf{i}\theta)$, and left rotation equivariance under `Quaternion.rotateVec`.
3. **Farouki's quadratic quaternion equation solver**
   (`PaperLib.NumericalAnalysis.quatQuadSolveUnit`, `PaperLib.NumericalAnalysis.quatQuadSolve`,
   `PaperLib.NumericalAnalysis.rotToE₀`):
   closed-form one-parameter family solving $V \mathbf{i} V^* = \mathbf{r}$ away from the
   negative $\mathbf{e}_0$-ray, unit-quaternion alignment to $\mathbf{e}_0$ (totalized across
   the antipodal ray via $\pi$-rotation about $\mathbf{e}_1$), and the complete solution
   characterization `quatQuadVec_eq_iff`.
4. **Concrete nontrivial witnesses**:
   explicit evaluation of `quatQuadSolve` on the Pythagorean quadruple vector $(3, 4, 12)$ (norm
   $13$) and nontrivial phase-shift invariance checks.

## Main declarations

* `PaperLib.NumericalAnalysis.quatI`, `PaperLib.NumericalAnalysis.quatE₀`,
  `PaperLib.NumericalAnalysis.quatE₁`, `PaperLib.NumericalAnalysis.quatE₂`,
  `PaperLib.NumericalAnalysis.quatE₀_def`, `PaperLib.NumericalAnalysis.quatE₁_def`,
  `PaperLib.NumericalAnalysis.quatE₂_def`, `PaperLib.NumericalAnalysis.quatExpI`: canonical
  imaginary unit, standard basis of `EuclideanSpace ℝ (Fin 3)` (with explicit definitions), and
  phase exponential `cos θ + i sin θ`.
* `PaperLib.NumericalAnalysis.quatQuad`, `PaperLib.NumericalAnalysis.quatQuadVec`,
  `PaperLib.NumericalAnalysis.quatSymProd`, `PaperLib.NumericalAnalysis.quatSymProdVec`: spatial
  hodograph quadratic map and symmetric bilinear polarization, with pure-vector preservation
  (`re_quatQuad`, `re_quatSymProd`), norm law (`norm_quatQuadVec`), bilinearity, phase-shift
  invariance (`quatQuad_mul_quatExpI`, `quatSymProd_mul_quatExpI`), and rotation equivariance
  (`quatQuadVec_mul_left`, `quatSymProdVec_mul_left`).
* `PaperLib.NumericalAnalysis.quatQuadSolveUnit`, `PaperLib.NumericalAnalysis.quatQuadSolve`,
  `PaperLib.NumericalAnalysis.quatQuadVec_quatQuadSolve`,
  `PaperLib.NumericalAnalysis.quatQuadVec_eq_iff`: Farouki's parametric solver for
  $V \mathbf{i} V^* = \mathbf{r}$ and exact solution-fiber characterization.
* `PaperLib.NumericalAnalysis.rotToE₀`,
  `PaperLib.NumericalAnalysis.exists_unit_quat_rotateVec_eq_smul_e₀`: unit-quaternion rotation to
  the `quatE₀` axis on the non-antipodal locus and globally on `EuclideanSpace ℝ (Fin 3)`.
* `PaperLib.NumericalAnalysis.quatQuadVec_quatQuadSolve_three_four_twelve`: concrete
  Pythagorean-quadruple nontriviality witness.

## References

* R. T. Farouki, *Pythagorean-Hodograph Curves: Algebra and Geometry Inseparable*,
  Springer-Verlag, Berlin, 2008. DOI `10.1007/978-3-540-73398-0`.
* H. I. Choi, D. S. Lee, and H. P. Moon, *Clifford Algebra, Spin Representation, and Rational
  Parameterization of Curves and Surfaces*, Advances in Computational Mathematics (2002).
  DOI `10.1023/a:1015294029079`.
* R. T. Farouki, C. Giannelli, C. Manni, and A. Sestini, *Identification of spatial PH quintic
  Hermite interpolants with near-optimal shape measures*, Computer Aided Geometric Design **25**
  (2008), no. 4–5, 274–297. DOI `10.1016/j.cagd.2007.09.007`.
-/

public section

open scoped Quaternion RealInnerProductSpace

namespace PaperLib.NumericalAnalysis

/-! ### 1. Canonical unit imaginary basis quaternion and phase exponential -/

section BasisAndPhase

private lemma inner_euclidean_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

private lemma norm_sq_euclidean_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclidean_fin3]; ring

private lemma norm_std_basis {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_sq_euclidean_fin3]; simpa using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))]

/-- Canonical unit imaginary basis quaternion `i = ⟨0, 1, 0, 0⟩ : ℍ[ℝ]`. -/
def quatI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- Explicit definition of `quatI`. -/
theorem quatI_def : quatI = ⟨0, 1, 0, 0⟩ := by rfl

@[simp, grind =] theorem re_quatI : quatI.re = 0 := by rfl

@[simp, grind =] theorem imI_quatI : quatI.imI = 1 := by rfl

@[simp, grind =] theorem imJ_quatI : quatI.imJ = 0 := by rfl

@[simp, grind =] theorem imK_quatI : quatI.imK = 0 := by rfl

/-- First standard unit vector `(1, 0, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
def quatE₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]

/-- Second standard unit vector `(0, 1, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
def quatE₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]

/-- Third standard unit vector `(0, 0, 1)` in `EuclideanSpace ℝ (Fin 3)`. -/
def quatE₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]

/-- Explicit definition of `quatE₀`. -/
theorem quatE₀_def : quatE₀ = WithLp.toLp 2 ![1, 0, 0] := by rfl

/-- Explicit definition of `quatE₁`. -/
theorem quatE₁_def : quatE₁ = WithLp.toLp 2 ![0, 1, 0] := by rfl

/-- Explicit definition of `quatE₂`. -/
theorem quatE₂_def : quatE₂ = WithLp.toLp 2 ![0, 0, 1] := by rfl

@[simp, grind =] theorem quatE₀_zero : quatE₀ 0 = 1 := by rfl

@[simp, grind =] theorem quatE₀_one : quatE₀ 1 = 0 := by rfl

@[simp, grind =] theorem quatE₀_two : quatE₀ 2 = 0 := by rfl

@[simp, grind =] theorem quatE₁_zero : quatE₁ 0 = 0 := by rfl

@[simp, grind =] theorem quatE₁_one : quatE₁ 1 = 1 := by rfl

@[simp, grind =] theorem quatE₁_two : quatE₁ 2 = 0 := by rfl

@[simp, grind =] theorem quatE₂_zero : quatE₂ 0 = 0 := by rfl

@[simp, grind =] theorem quatE₂_one : quatE₂ 1 = 0 := by rfl

@[simp, grind =] theorem quatE₂_two : quatE₂ 2 = 1 := by rfl

@[simp, grind =] theorem vecPart_quatI : quatI.vecPart = quatE₀ := by
  ext i; fin_cases i <;> simp [Quaternion.vecPart_def, quatI_def, quatE₀_def]

@[simp, grind =] theorem ofVec_quatE₀ : Quaternion.ofVec quatE₀ = quatI := by
  ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, quatE₀_def, quatI_def]

@[simp, grind =] theorem norm_quatE₀ : ‖quatE₀‖ = 1 := by
  rw [quatE₀_def]; exact norm_std_basis (by norm_num)

@[simp, grind =] theorem norm_quatE₁ : ‖quatE₁‖ = 1 := by
  rw [quatE₁_def]; exact norm_std_basis (by norm_num)

@[simp, grind =] theorem norm_quatE₂ : ‖quatE₂‖ = 1 := by
  rw [quatE₂_def]; exact norm_std_basis (by norm_num)

/-- The first standard basis vector `quatE₀` is nonzero. -/
theorem quatE₀_ne_zero : quatE₀ ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  simp at h0

/-- The second standard basis vector `quatE₁` is nonzero. -/
theorem quatE₁_ne_zero : quatE₁ ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  simp at h1

/-- The third standard basis vector `quatE₂` is nonzero. -/
theorem quatE₂_ne_zero : quatE₂ ≠ 0 := fun h ↦ by
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  simp at h2

/-- Square of the canonical imaginary unit quaternion: `quatI * quatI = -1`. -/
theorem quatI_sq : quatI * quatI = -1 := by
  ext <;> simp [quatI_def]

/-- Conjugate of the canonical imaginary unit quaternion: `star quatI = -quatI`. -/
@[simp, grind =] theorem star_quatI : star quatI = -quatI := by
  ext <;> simp [quatI_def]

/-- Reduced norm of the canonical imaginary unit quaternion: `Quaternion.normSq quatI = 1`. -/
@[simp, grind =] theorem normSq_quatI : Quaternion.normSq quatI = 1 := by
  rw [Quaternion.normSq_def']; simp [quatI_def]

/-- Norm of the canonical imaginary unit quaternion: `‖quatI‖ = 1`. -/
@[simp, grind =] theorem norm_quatI : ‖quatI‖ = 1 := by
  have hsq : ‖quatI‖ * ‖quatI‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, normSq_quatI]
  nlinarith [norm_nonneg quatI]

/-- Complex-slice phase exponential `cos θ + i sin θ` in `ℍ[ℝ]`. -/
noncomputable def quatExpI (θ : ℝ) : ℍ[ℝ] :=
  Quaternion.mkVec (Real.cos θ) (Real.sin θ • quatE₀)

/-- Explicit definition of `quatExpI`. -/
theorem quatExpI_def (θ : ℝ) :
    quatExpI θ = Quaternion.mkVec (Real.cos θ) (Real.sin θ • quatE₀) := by rfl

@[simp, grind =] theorem re_quatExpI (θ : ℝ) : (quatExpI θ).re = Real.cos θ := by
  rw [quatExpI_def, Quaternion.re_mkVec]

@[simp, grind =] theorem imI_quatExpI (θ : ℝ) : (quatExpI θ).imI = Real.sin θ := by
  simp [quatExpI_def, Quaternion.mkVec_def]

@[simp, grind =] theorem imJ_quatExpI (θ : ℝ) : (quatExpI θ).imJ = 0 := by
  simp [quatExpI_def, Quaternion.mkVec_def]

@[simp, grind =] theorem imK_quatExpI (θ : ℝ) : (quatExpI θ).imK = 0 := by
  simp [quatExpI_def, Quaternion.mkVec_def]

@[simp, grind =] theorem vecPart_quatExpI (θ : ℝ) :
    (quatExpI θ).vecPart = Real.sin θ • quatE₀ := by
  rw [quatExpI_def, Quaternion.vecPart_mkVec]

/-- Identification of `quatExpI θ` as the axis–angle quaternion about `quatE₀`. -/
theorem quatExpI_eq_axisAngleQuat (θ : ℝ) :
    quatExpI θ = Quaternion.axisAngleQuat quatE₀ θ := by
  rw [quatExpI_def, Quaternion.axisAngleQuat_def]

/-- Scalar-plus-imaginary decomposition `quatExpI θ = cos θ + sin θ • quatI`. -/
theorem quatExpI_eq_coe_add_smul (θ : ℝ) :
    quatExpI θ = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • quatI := by
  ext <;> simp

/-- Phase exponential at `0`: `quatExpI 0 = 1`. -/
@[simp, grind =] theorem quatExpI_zero : quatExpI 0 = 1 := by
  ext <;> simp

/-- Exponential addition law: `quatExpI (θ + φ) = quatExpI θ * quatExpI φ`. -/
theorem quatExpI_add (θ φ : ℝ) : quatExpI (θ + φ) = quatExpI θ * quatExpI φ := by
  rw [quatExpI_eq_axisAngleQuat, quatExpI_eq_axisAngleQuat, quatExpI_eq_axisAngleQuat,
    Quaternion.axisAngleQuat_add norm_quatE₀]

/-- Conjugate of the phase exponential: `star (quatExpI θ) = quatExpI (-θ)`. -/
@[simp, grind =] theorem star_quatExpI (θ : ℝ) : star (quatExpI θ) = quatExpI (-θ) := by
  ext <;> simp [Real.cos_neg, Real.sin_neg]

/-- Reduced norm of the phase exponential: `Quaternion.normSq (quatExpI θ) = 1`. -/
@[simp, grind =] theorem normSq_quatExpI (θ : ℝ) : Quaternion.normSq (quatExpI θ) = 1 := by
  rw [quatExpI_eq_axisAngleQuat]
  exact Quaternion.normSq_axisAngleQuat norm_quatE₀ θ

/-- Norm of the phase exponential: `‖quatExpI θ‖ = 1`. -/
@[simp, grind =] theorem norm_quatExpI (θ : ℝ) : ‖quatExpI θ‖ = 1 := by
  have hsq : ‖quatExpI θ‖ * ‖quatExpI θ‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, normSq_quatExpI]
  nlinarith [norm_nonneg (quatExpI θ)]

/-- `quatExpI θ` commutes with `quatI`. -/
theorem quatExpI_mul_quatI_comm (θ : ℝ) : quatExpI θ * quatI = quatI * quatExpI θ := by
  ext <;> simp

/-- Unitary cancellation: `quatExpI θ * star (quatExpI θ) = 1`. -/
theorem quatExpI_mul_star (θ : ℝ) : quatExpI θ * star (quatExpI θ) = 1 := by
  rw [Quaternion.self_mul_star, normSq_quatExpI, Quaternion.coe_one]

/-- Unitary cancellation: `star (quatExpI θ) * quatExpI θ = 1`. -/
theorem star_mul_quatExpI (θ : ℝ) : star (quatExpI θ) * quatExpI θ = 1 := by
  rw [Quaternion.star_mul_self, normSq_quatExpI, Quaternion.coe_one]

/-- Conjugation by `quatExpI θ` fixes `quatI`:
`quatExpI θ * quatI * star (quatExpI θ) = quatI`. -/
theorem quatExpI_mul_quatI_mul_star (θ : ℝ) :
    quatExpI θ * quatI * star (quatExpI θ) = quatI := by
  rw [quatExpI_mul_quatI_comm, mul_assoc, quatExpI_mul_star, mul_one]

end BasisAndPhase

/-! ### 2. Spatial hodograph quadratic and symmetric bilinear operators -/

section HodographOperators

/-- Spatial hodograph quadratic operator `X ↦ X * quatI * star X` on `ℍ[ℝ]`. -/
def quatQuad (X : ℍ[ℝ]) : ℍ[ℝ] := X * quatI * star X

/-- Vector part of the spatial hodograph quadratic operator `X ↦ (X * quatI * star X).vecPart`. -/
noncomputable def quatQuadVec (X : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  (quatQuad X).vecPart

/-- Symmetric bilinear polarization `(X, Y) ↦ X * quatI * star Y + Y * quatI * star X`
on `ℍ[ℝ]`. -/
def quatSymProd (X Y : ℍ[ℝ]) : ℍ[ℝ] := X * quatI * star Y + Y * quatI * star X

/-- Vector part of the symmetric bilinear hodograph product `quatSymProd X Y`. -/
noncomputable def quatSymProdVec (X Y : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  (quatSymProd X Y).vecPart

/-- Explicit definition of `quatQuad`. -/
theorem quatQuad_def (X : ℍ[ℝ]) : quatQuad X = X * quatI * star X := by rfl

/-- Explicit definition of `quatQuadVec`. -/
theorem quatQuadVec_def (X : ℍ[ℝ]) : quatQuadVec X = (quatQuad X).vecPart := by rfl

/-- Explicit definition of `quatSymProd`. -/
theorem quatSymProd_def (X Y : ℍ[ℝ]) :
    quatSymProd X Y = X * quatI * star Y + Y * quatI * star X := by rfl

/-- Explicit definition of `quatSymProdVec`. -/
theorem quatSymProdVec_def (X Y : ℍ[ℝ]) :
    quatSymProdVec X Y = (quatSymProd X Y).vecPart := by rfl

/-- Identification of `quatQuad X` with conjugation of `Quaternion.ofVec quatE₀` via
`Quaternion.rotateVec`. -/
theorem quatQuad_eq_ofVec_rotateVec (X : ℍ[ℝ]) :
    quatQuad X = Quaternion.ofVec (Quaternion.rotateVec X quatE₀) := by
  rw [quatQuad_def, Quaternion.ofVec_rotateVec, ofVec_quatE₀]

/-- `quatQuadVec X` equals `Quaternion.rotateVec X quatE₀`. -/
theorem quatQuadVec_eq_rotateVec (X : ℍ[ℝ]) :
    quatQuadVec X = Quaternion.rotateVec X quatE₀ := by
  rw [quatQuadVec_def, quatQuad_eq_ofVec_rotateVec, Quaternion.vecPart_ofVec]

/-- The hodograph quadratic image `quatQuad X` is always a pure quaternion (`re = 0`). -/
@[simp, grind =] theorem re_quatQuad (X : ℍ[ℝ]) : (quatQuad X).re = 0 := by
  rw [quatQuad_eq_ofVec_rotateVec, Quaternion.re_ofVec]

/-- The symmetric hodograph product `quatSymProd X Y` is always a pure quaternion (`re = 0`). -/
@[simp, grind =] theorem re_quatSymProd (X Y : ℍ[ℝ]) : (quatSymProd X Y).re = 0 := by
  have hstar : star (X * quatI * star Y) = -(Y * quatI * star X) := by
    simp only [star_mul, star_star, star_quatI, mul_neg, neg_mul, mul_assoc]
  have hre : (X * quatI * star Y).re = -(Y * quatI * star X).re := by
    calc (X * quatI * star Y).re
        = (star (X * quatI * star Y)).re := (Quaternion.re_star _).symm
      _ = (-(Y * quatI * star X)).re := by rw [hstar]
      _ = -(Y * quatI * star X).re := Quaternion.re_neg _
  rw [quatSymProd_def, Quaternion.re_add, hre, neg_add_cancel]

/-- Re-embedding `quatQuadVec X` as a pure quaternion recovers `quatQuad X`. -/
@[simp, grind =] theorem ofVec_quatQuadVec (X : ℍ[ℝ]) :
    Quaternion.ofVec (quatQuadVec X) = quatQuad X := by
  rw [quatQuadVec_eq_rotateVec, quatQuad_eq_ofVec_rotateVec]

/-- Re-embedding `quatSymProdVec X Y` as a pure quaternion recovers `quatSymProd X Y`. -/
@[simp, grind =] theorem ofVec_quatSymProdVec (X Y : ℍ[ℝ]) :
    Quaternion.ofVec (quatSymProdVec X Y) = quatSymProd X Y := by
  rw [quatSymProdVec_def]
  have hmk : Quaternion.ofVec (quatSymProd X Y).vecPart =
      Quaternion.mkVec (quatSymProd X Y).re (quatSymProd X Y).vecPart := by
    rw [Quaternion.ofVec_def, re_quatSymProd]
  exact hmk.trans (Quaternion.mkVec_re_vecPart (quatSymProd X Y))

/-- Reduced norm of `quatQuad X`: `normSq (quatQuad X) = normSq X ^ 2`. -/
theorem normSq_quatQuad (X : ℍ[ℝ]) :
    Quaternion.normSq (quatQuad X) = Quaternion.normSq X ^ 2 := by
  rw [quatQuad_def, map_mul, map_mul, normSq_quatI, Quaternion.normSq_star, mul_one, sq]

/-- Quaternion norm of `quatQuad X`: `‖quatQuad X‖ = ‖X‖ ^ 2`. -/
theorem norm_quatQuad (X : ℍ[ℝ]) : ‖quatQuad X‖ = ‖X‖ ^ 2 := by
  rw [quatQuad_def, norm_mul, norm_mul, norm_quatI, Quaternion.norm_star, mul_one, sq]

/-- Euclidean norm of the hodograph vector `quatQuadVec X`: `‖quatQuadVec X‖ = ‖X‖ ^ 2`. -/
theorem norm_quatQuadVec (X : ℍ[ℝ]) : ‖quatQuadVec X‖ = ‖X‖ ^ 2 := by
  have hsq : ‖quatQuadVec X‖ ^ 2 = (‖X‖ ^ 2) ^ 2 := by
    rw [← Quaternion.normSq_ofVec, ofVec_quatQuadVec, normSq_quatQuad,
      Quaternion.normSq_eq_norm_mul_self]; ring
  nlinarith [norm_nonneg (quatQuadVec X), sq_nonneg ‖X‖]

/-- Euclidean norm of `quatQuadVec X` equals the reduced norm `Quaternion.normSq X`. -/
theorem norm_quatQuadVec_eq_normSq (X : ℍ[ℝ]) : ‖quatQuadVec X‖ = Quaternion.normSq X := by
  rw [norm_quatQuadVec, Quaternion.normSq_eq_norm_mul_self, sq]

/-- Symmetry of `quatSymProd`: `quatSymProd X Y = quatSymProd Y X`. -/
theorem quatSymProd_comm (X Y : ℍ[ℝ]) : quatSymProd X Y = quatSymProd Y X := by
  rw [quatSymProd_def, quatSymProd_def, add_comm]

/-- Symmetry of `quatSymProdVec`: `quatSymProdVec X Y = quatSymProdVec Y X`. -/
theorem quatSymProdVec_comm (X Y : ℍ[ℝ]) : quatSymProdVec X Y = quatSymProdVec Y X := by
  rw [quatSymProdVec_def, quatSymProdVec_def, quatSymProd_comm]

/-- Diagonal evaluation: `quatSymProd X X = (2 : ℝ) • quatQuad X`. -/
theorem quatSymProd_self (X : ℍ[ℝ]) : quatSymProd X X = (2 : ℝ) • quatQuad X := by
  rw [quatSymProd_def, quatQuad_def, two_smul]

/-- Diagonal evaluation on vector parts: `quatSymProdVec X X = (2 : ℝ) • quatQuadVec X`. -/
theorem quatSymProdVec_self (X : ℍ[ℝ]) : quatSymProdVec X X = (2 : ℝ) • quatQuadVec X := by
  rw [quatSymProdVec_def, quatSymProd_self, Quaternion.vecPart_smul, quatQuadVec_def]

@[simp, grind =] theorem quatQuad_zero : quatQuad 0 = 0 := by
  simp [quatQuad_def]

@[simp, grind =] theorem quatQuadVec_zero : quatQuadVec 0 = 0 := by
  simp [quatQuadVec_def]

@[simp, grind =] theorem quatSymProd_zero_left (Y : ℍ[ℝ]) : quatSymProd 0 Y = 0 := by
  simp [quatSymProd_def]

@[simp, grind =] theorem quatSymProd_zero_right (X : ℍ[ℝ]) : quatSymProd X 0 = 0 := by
  simp [quatSymProd_def]

@[simp, grind =] theorem quatSymProdVec_zero_left (Y : ℍ[ℝ]) : quatSymProdVec 0 Y = 0 := by
  simp [quatSymProdVec_def]

@[simp, grind =] theorem quatSymProdVec_zero_right (X : ℍ[ℝ]) : quatSymProdVec X 0 = 0 := by
  simp [quatSymProdVec_def]

/-- Left additivity of `quatSymProd`. -/
theorem quatSymProd_add_left (X₁ X₂ Y : ℍ[ℝ]) :
    quatSymProd (X₁ + X₂) Y = quatSymProd X₁ Y + quatSymProd X₂ Y := by
  simp only [quatSymProd_def, add_mul, mul_add, star_add]; abel

/-- Right additivity of `quatSymProd`. -/
theorem quatSymProd_add_right (X Y₁ Y₂ : ℍ[ℝ]) :
    quatSymProd X (Y₁ + Y₂) = quatSymProd X Y₁ + quatSymProd X Y₂ := by
  rw [quatSymProd_comm, quatSymProd_add_left, quatSymProd_comm Y₁ X, quatSymProd_comm Y₂ X]

/-- Left homogeneity of `quatSymProd` under real scalar multiplication. -/
theorem quatSymProd_smul_left (c : ℝ) (X Y : ℍ[ℝ]) :
    quatSymProd (c • X) Y = c • quatSymProd X Y := by
  simp only [quatSymProd_def, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_add]

/-- Right homogeneity of `quatSymProd` under real scalar multiplication. -/
theorem quatSymProd_smul_right (c : ℝ) (X Y : ℍ[ℝ]) :
    quatSymProd X (c • Y) = c • quatSymProd X Y := by
  rw [quatSymProd_comm, quatSymProd_smul_left, quatSymProd_comm]

/-- Left negation of `quatSymProd`. -/
theorem quatSymProd_neg_left (X Y : ℍ[ℝ]) : quatSymProd (-X) Y = -quatSymProd X Y := by
  simpa using quatSymProd_smul_left (-1) X Y

/-- Right negation of `quatSymProd`. -/
theorem quatSymProd_neg_right (X Y : ℍ[ℝ]) : quatSymProd X (-Y) = -quatSymProd X Y := by
  simpa using quatSymProd_smul_right (-1) X Y

/-- Left subtraction of `quatSymProd`. -/
theorem quatSymProd_sub_left (X₁ X₂ Y : ℍ[ℝ]) :
    quatSymProd (X₁ - X₂) Y = quatSymProd X₁ Y - quatSymProd X₂ Y := by
  rw [sub_eq_add_neg, quatSymProd_add_left, quatSymProd_neg_left, ← sub_eq_add_neg]

/-- Right subtraction of `quatSymProd`. -/
theorem quatSymProd_sub_right (X Y₁ Y₂ : ℍ[ℝ]) :
    quatSymProd X (Y₁ - Y₂) = quatSymProd X Y₁ - quatSymProd X Y₂ := by
  rw [sub_eq_add_neg, quatSymProd_add_right, quatSymProd_neg_right, ← sub_eq_add_neg]

/-- Left additivity of `quatSymProdVec`. -/
theorem quatSymProdVec_add_left (X₁ X₂ Y : ℍ[ℝ]) :
    quatSymProdVec (X₁ + X₂) Y = quatSymProdVec X₁ Y + quatSymProdVec X₂ Y := by
  rw [quatSymProdVec_def, quatSymProd_add_left, Quaternion.vecPart_add]; rfl

/-- Right additivity of `quatSymProdVec`. -/
theorem quatSymProdVec_add_right (X Y₁ Y₂ : ℍ[ℝ]) :
    quatSymProdVec X (Y₁ + Y₂) = quatSymProdVec X Y₁ + quatSymProdVec X Y₂ := by
  rw [quatSymProdVec_def, quatSymProd_add_right, Quaternion.vecPart_add]; rfl

/-- Left homogeneity of `quatSymProdVec` under real scalar multiplication. -/
theorem quatSymProdVec_smul_left (c : ℝ) (X Y : ℍ[ℝ]) :
    quatSymProdVec (c • X) Y = c • quatSymProdVec X Y := by
  rw [quatSymProdVec_def, quatSymProd_smul_left, Quaternion.vecPart_smul]; rfl

/-- Right homogeneity of `quatSymProdVec` under real scalar multiplication. -/
theorem quatSymProdVec_smul_right (c : ℝ) (X Y : ℍ[ℝ]) :
    quatSymProdVec X (c • Y) = c • quatSymProdVec X Y := by
  rw [quatSymProdVec_def, quatSymProd_smul_right, Quaternion.vecPart_smul]; rfl

/-- Left negation of `quatSymProdVec`. -/
theorem quatSymProdVec_neg_left (X Y : ℍ[ℝ]) : quatSymProdVec (-X) Y = -quatSymProdVec X Y := by
  rw [quatSymProdVec_def, quatSymProd_neg_left, Quaternion.vecPart_neg]; rfl

/-- Right negation of `quatSymProdVec`. -/
theorem quatSymProdVec_neg_right (X Y : ℍ[ℝ]) : quatSymProdVec X (-Y) = -quatSymProdVec X Y := by
  rw [quatSymProdVec_def, quatSymProd_neg_right, Quaternion.vecPart_neg]; rfl

/-- Left subtraction of `quatSymProdVec`. -/
theorem quatSymProdVec_sub_left (X₁ X₂ Y : ℍ[ℝ]) :
    quatSymProdVec (X₁ - X₂) Y = quatSymProdVec X₁ Y - quatSymProdVec X₂ Y := by
  rw [sub_eq_add_neg, quatSymProdVec_add_left, quatSymProdVec_neg_left, ← sub_eq_add_neg]

/-- Right subtraction of `quatSymProdVec`. -/
theorem quatSymProdVec_sub_right (X Y₁ Y₂ : ℍ[ℝ]) :
    quatSymProdVec X (Y₁ - Y₂) = quatSymProdVec X Y₁ - quatSymProdVec X Y₂ := by
  rw [sub_eq_add_neg, quatSymProdVec_add_right, quatSymProdVec_neg_right, ← sub_eq_add_neg]

/-- Quadratic expansion of `quatQuad (X + Y)` in terms of `quatSymProd X Y`. -/
theorem quatQuad_add (X Y : ℍ[ℝ]) :
    quatQuad (X + Y) = quatQuad X + quatSymProd X Y + quatQuad Y := by
  simp only [quatQuad_def, quatSymProd_def, add_mul, mul_add, star_add]; abel

/-- Quadratic expansion of `quatQuad (X - Y)` in terms of `quatSymProd X Y`. -/
theorem quatQuad_sub (X Y : ℍ[ℝ]) :
    quatQuad (X - Y) = quatQuad X - quatSymProd X Y + quatQuad Y := by
  simp only [quatQuad_def, quatSymProd_def, sub_mul, mul_sub, star_sub]; abel

/-- Quadratic homogeneity of `quatQuad` under real scalar multiplication. -/
theorem quatQuad_smul (c : ℝ) (X : ℍ[ℝ]) : quatQuad (c • X) = (c ^ 2) • quatQuad X := by
  simp only [quatQuad_def, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]

/-- Sign invariance of `quatQuad`: `quatQuad (-X) = quatQuad X`. -/
@[simp, grind =] theorem quatQuad_neg (X : ℍ[ℝ]) : quatQuad (-X) = quatQuad X := by
  simp [quatQuad_def]

/-- Quadratic expansion of `quatQuadVec (X + Y)` in terms of `quatSymProdVec X Y`. -/
theorem quatQuadVec_add (X Y : ℍ[ℝ]) :
    quatQuadVec (X + Y) = quatQuadVec X + quatSymProdVec X Y + quatQuadVec Y := by
  rw [quatQuadVec_def, quatQuad_add, Quaternion.vecPart_add, Quaternion.vecPart_add]; rfl

/-- Quadratic expansion of `quatQuadVec (X - Y)` in terms of `quatSymProdVec X Y`. -/
theorem quatQuadVec_sub (X Y : ℍ[ℝ]) :
    quatQuadVec (X - Y) = quatQuadVec X - quatSymProdVec X Y + quatQuadVec Y := by
  rw [quatQuadVec_def, quatQuad_sub, sub_eq_add_neg, Quaternion.vecPart_add,
    Quaternion.vecPart_add, Quaternion.vecPart_neg, ← sub_eq_add_neg]; rfl

/-- Quadratic homogeneity of `quatQuadVec` under real scalar multiplication. -/
theorem quatQuadVec_smul (c : ℝ) (X : ℍ[ℝ]) :
    quatQuadVec (c • X) = (c ^ 2) • quatQuadVec X := by
  rw [quatQuadVec_def, quatQuad_smul, Quaternion.vecPart_smul]; rfl

/-- Sign invariance of `quatQuadVec`: `quatQuadVec (-X) = quatQuadVec X`. -/
@[simp, grind =] theorem quatQuadVec_neg (X : ℍ[ℝ]) : quatQuadVec (-X) = quatQuadVec X := by
  rw [quatQuadVec_def, quatQuad_neg, quatQuadVec_def]

/-- Phase-shift invariance of `quatQuad` under right multiplication by `quatExpI θ`. -/
@[simp, grind =] theorem quatQuad_mul_quatExpI (X : ℍ[ℝ]) (θ : ℝ) :
    quatQuad (X * quatExpI θ) = quatQuad X := by
  rw [quatQuad_def, quatQuad_def, star_mul]
  calc X * quatExpI θ * quatI * (star (quatExpI θ) * star X)
      = X * (quatExpI θ * quatI * star (quatExpI θ)) * star X := by simp only [mul_assoc]
    _ = X * quatI * star X := by rw [quatExpI_mul_quatI_mul_star]

/-- Phase-shift invariance of `quatQuadVec` under right multiplication by `quatExpI θ`. -/
@[simp, grind =] theorem quatQuadVec_mul_quatExpI (X : ℍ[ℝ]) (θ : ℝ) :
    quatQuadVec (X * quatExpI θ) = quatQuadVec X := by
  rw [quatQuadVec_def, quatQuad_mul_quatExpI, quatQuadVec_def]

/-- Phase-shift invariance of `quatSymProd` under common right multiplication by `quatExpI θ`. -/
@[simp, grind =] theorem quatSymProd_mul_quatExpI (X Y : ℍ[ℝ]) (θ : ℝ) :
    quatSymProd (X * quatExpI θ) (Y * quatExpI θ) = quatSymProd X Y := by
  have hterm (A B : ℍ[ℝ]) :
      (A * quatExpI θ) * quatI * star (B * quatExpI θ) = A * quatI * star B := by
    rw [star_mul]
    calc A * quatExpI θ * quatI * (star (quatExpI θ) * star B)
        = A * (quatExpI θ * quatI * star (quatExpI θ)) * star B := by simp only [mul_assoc]
      _ = A * quatI * star B := by rw [quatExpI_mul_quatI_mul_star]
  rw [quatSymProd_def, quatSymProd_def, hterm X Y, hterm Y X]

/-- Phase-shift invariance of `quatSymProdVec` under common right multiplication by
`quatExpI θ`. -/
@[simp, grind =] theorem quatSymProdVec_mul_quatExpI (X Y : ℍ[ℝ]) (θ : ℝ) :
    quatSymProdVec (X * quatExpI θ) (Y * quatExpI θ) = quatSymProdVec X Y := by
  rw [quatSymProdVec_def, quatSymProd_mul_quatExpI, quatSymProdVec_def]

/-- Conjugation equivariance of `quatQuad` under left multiplication. -/
theorem quatQuad_mul_left (q X : ℍ[ℝ]) : quatQuad (q * X) = q * quatQuad X * star q := by
  rw [quatQuad_def, quatQuad_def, star_mul]; simp only [mul_assoc]

/-- Conjugation equivariance of `quatSymProd` under left multiplication. -/
theorem quatSymProd_mul_left (q X Y : ℍ[ℝ]) :
    quatSymProd (q * X) (q * Y) = q * quatSymProd X Y * star q := by
  rw [quatSymProd_def, quatSymProd_def, star_mul, star_mul, mul_add, add_mul]
  simp only [mul_assoc]

/-- Rotation equivariance of `quatQuadVec` under left multiplication:
when `Quaternion.normSq q = 1`, `Quaternion.rotateVec q` is a proper 3D rotation. -/
theorem quatQuadVec_mul_left (q X : ℍ[ℝ]) :
    quatQuadVec (q * X) = Quaternion.rotateVec q (quatQuadVec X) := by
  rw [quatQuadVec_eq_rotateVec, quatQuadVec_eq_rotateVec, Quaternion.rotateVec_mul]

/-- Rotation equivariance of `quatSymProdVec` under left multiplication:
when `Quaternion.normSq q = 1`, `Quaternion.rotateVec q` is a proper 3D rotation. -/
theorem quatSymProdVec_mul_left (q X Y : ℍ[ℝ]) :
    quatSymProdVec (q * X) (q * Y) = Quaternion.rotateVec q (quatSymProdVec X Y) := by
  apply Quaternion.ofVec_inj.mp
  rw [ofVec_quatSymProdVec, Quaternion.ofVec_rotateVec, ofVec_quatSymProdVec,
    quatSymProd_mul_left]

/-- Inner-product invariance of `quatQuadVec` under left multiplication by a unit quaternion. -/
theorem inner_quatQuadVec_mul_left {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) (X Y : ℍ[ℝ]) :
    ⟪quatQuadVec (q * X), quatQuadVec (q * Y)⟫ = ⟪quatQuadVec X, quatQuadVec Y⟫ := by
  rw [quatQuadVec_mul_left, quatQuadVec_mul_left, Quaternion.inner_rotateVec hq]

/-- Euclidean norm invariance of `quatQuadVec` under left multiplication by a unit quaternion. -/
theorem norm_quatQuadVec_mul_left {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) (X : ℍ[ℝ]) :
    ‖quatQuadVec (q * X)‖ = ‖quatQuadVec X‖ := by
  rw [quatQuadVec_mul_left, Quaternion.norm_rotateVec hq]

end HodographOperators

/-! ### 3. Farouki's quadratic quaternion equation solver and axis alignment -/

section QuadraticSolver

private lemma ofVec_mul_ofVec_mul_star (u v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.ofVec u * Quaternion.ofVec v * star (Quaternion.ofVec u) =
      (2 * ⟪u, v⟫) • Quaternion.ofVec u - (‖u‖ ^ 2) • Quaternion.ofVec v := by
  simp only [Quaternion.ofVec_def, Quaternion.mkVec_def]
  rw [inner_euclidean_fin3, norm_sq_euclidean_fin3]
  ext <;> simp <;> ring

private lemma add_quatE₀_ne_zero_iff (d : EuclideanSpace ℝ (Fin 3)) :
    d + quatE₀ ≠ 0 ↔ d ≠ -quatE₀ := by
  rw [ne_eq, ne_eq, add_eq_zero_iff_eq_neg]

private lemma one_add_inner_quatE₀_ne_zero {d : EuclideanSpace ℝ (Fin 3)}
    (hd : ‖d‖ = 1) (hanti : d ≠ -quatE₀) : 1 + ⟪d, quatE₀⟫ ≠ 0 := by
  have hne : d + quatE₀ ≠ 0 := (add_quatE₀_ne_zero_iff d).mpr hanti
  have hpos : 0 < ‖d + quatE₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsq : ‖d + quatE₀‖ ^ 2 = 2 * (1 + ⟪d, quatE₀⟫) := by
    rw [norm_add_sq_real, hd, norm_quatE₀]; ring
  linarith

private lemma exists_cos_sin_eq_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have h1a : 1 - a ^ 2 = b ^ 2 := by linarith
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos a, Real.cos_arccos ha1 ha2, ?_⟩
    rw [Real.sin_arccos, h1a, Real.sqrt_sq hb]
  · refine ⟨-Real.arccos a, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos ha1 ha2]
    · rw [Real.sin_neg, Real.sin_arccos, h1a, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hb),
        neg_neg]

/-- Normalized one-parameter unit solution to `V * quatI * star V = Quaternion.ofVec d` for a
unit vector `d ≠ -quatE₀`:
`quatQuadSolveUnit d θ = (‖d + quatE₀‖⁻¹ • Quaternion.ofVec (d + quatE₀)) * quatExpI θ`. -/
noncomputable def quatQuadSolveUnit (d : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : ℍ[ℝ] :=
  (‖d + quatE₀‖⁻¹ • Quaternion.ofVec (d + quatE₀)) * quatExpI θ

/-- Explicit definition of `quatQuadSolveUnit`. -/
theorem quatQuadSolveUnit_def (d : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatQuadSolveUnit d θ =
      (‖d + quatE₀‖⁻¹ • Quaternion.ofVec (d + quatE₀)) * quatExpI θ := by rfl

/-- Farouki's closed-form one-parameter solver for `V * quatI * star V = Quaternion.ofVec r`:
`quatQuadSolve r θ = Real.sqrt ‖r‖ • quatQuadSolveUnit (‖r‖⁻¹ • r) θ`. -/
noncomputable def quatQuadSolve (r : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : ℍ[ℝ] :=
  Real.sqrt ‖r‖ • quatQuadSolveUnit (‖r‖⁻¹ • r) θ

/-- Explicit definition of `quatQuadSolve`. -/
theorem quatQuadSolve_def (r : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatQuadSolve r θ = Real.sqrt ‖r‖ • quatQuadSolveUnit (‖r‖⁻¹ • r) θ := by rfl

/-- Base-ray evaluation of `quatQuadSolveUnit` at phase `θ = 0`. -/
@[simp, grind =] theorem quatQuadSolveUnit_zero (d : EuclideanSpace ℝ (Fin 3)) :
    quatQuadSolveUnit d 0 = ‖d + quatE₀‖⁻¹ • Quaternion.ofVec (d + quatE₀) := by
  rw [quatQuadSolveUnit_def, quatExpI_zero, mul_one]

/-- Evaluation of `quatQuadSolve` at `r = 0` vanishes for every phase `θ`. -/
@[simp, grind =] theorem quatQuadSolve_zero (θ : ℝ) : quatQuadSolve 0 θ = 0 := by
  rw [quatQuadSolve_def, norm_zero, Real.sqrt_zero, zero_smul]

/-- Evaluation of `quatQuadSolve` at phase `θ = 0`. -/
theorem quatQuadSolve_angle_zero (r : EuclideanSpace ℝ (Fin 3)) :
    quatQuadSolve r 0 =
      Real.sqrt ‖r‖ • (‖‖r‖⁻¹ • r + quatE₀‖⁻¹ • Quaternion.ofVec (‖r‖⁻¹ • r + quatE₀)) := by
  rw [quatQuadSolve_def, quatQuadSolveUnit_zero]

/-- Phase-shift law for `quatQuadSolveUnit`:
`quatQuadSolveUnit d (θ + φ) = quatQuadSolveUnit d θ * quatExpI φ`. -/
theorem quatQuadSolveUnit_phaseShift (d : EuclideanSpace ℝ (Fin 3)) (θ φ : ℝ) :
    quatQuadSolveUnit d (θ + φ) = quatQuadSolveUnit d θ * quatExpI φ := by
  rw [quatQuadSolveUnit_def, quatQuadSolveUnit_def, quatExpI_add, mul_assoc]

/-- Phase-shift law for `quatQuadSolve`:
`quatQuadSolve r (θ + φ) = quatQuadSolve r θ * quatExpI φ`. -/
theorem quatQuadSolve_phaseShift (r : EuclideanSpace ℝ (Fin 3)) (θ φ : ℝ) :
    quatQuadSolve r (θ + φ) = quatQuadSolve r θ * quatExpI φ := by
  rw [quatQuadSolve_def, quatQuadSolve_def, quatQuadSolveUnit_phaseShift, smul_mul_assoc]

/-- Whenever `d ≠ -quatE₀`, `quatQuadSolveUnit d θ` is a unit quaternion (`normSq = 1`). -/
theorem normSq_quatQuadSolveUnit {d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ -quatE₀) (θ : ℝ) :
    Quaternion.normSq (quatQuadSolveUnit d θ) = 1 := by
  have hne : d + quatE₀ ≠ 0 := (add_quatE₀_ne_zero_iff d).mpr hd
  have hnorm_ne : ‖d + quatE₀‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [quatQuadSolveUnit_def, map_mul, normSq_quatExpI, mul_one, Quaternion.normSq_smul,
    Quaternion.normSq_ofVec, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_ne)]

/-- Whenever `d ≠ -quatE₀`, `‖quatQuadSolveUnit d θ‖ = 1`. -/
theorem norm_quatQuadSolveUnit {d : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ -quatE₀) (θ : ℝ) :
    ‖quatQuadSolveUnit d θ‖ = 1 := by
  have hsq : ‖quatQuadSolveUnit d θ‖ * ‖quatQuadSolveUnit d θ‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, normSq_quatQuadSolveUnit hd θ]
  nlinarith [norm_nonneg (quatQuadSolveUnit d θ)]

/-- Whenever `‖r‖⁻¹ • r ≠ -quatE₀`, `Quaternion.normSq (quatQuadSolve r θ) = ‖r‖`. -/
theorem normSq_quatQuadSolve {r : EuclideanSpace ℝ (Fin 3)} (hr : ‖r‖⁻¹ • r ≠ -quatE₀)
    (θ : ℝ) : Quaternion.normSq (quatQuadSolve r θ) = ‖r‖ := by
  rw [quatQuadSolve_def, Quaternion.normSq_smul, normSq_quatQuadSolveUnit hr θ, mul_one,
    Real.sq_sqrt (norm_nonneg r)]

/-- Whenever `‖r‖⁻¹ • r ≠ -quatE₀`, `‖quatQuadSolve r θ‖ = Real.sqrt ‖r‖`. -/
theorem norm_quatQuadSolve {r : EuclideanSpace ℝ (Fin 3)} (hr : ‖r‖⁻¹ • r ≠ -quatE₀) (θ : ℝ) :
    ‖quatQuadSolve r θ‖ = Real.sqrt ‖r‖ := by
  rw [quatQuadSolve_def, norm_smul, norm_quatQuadSolveUnit hr θ, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Unit quadratic solver identity: for `‖d‖ = 1` and `d ≠ -quatE₀`,
`quatQuad (quatQuadSolveUnit d θ) = Quaternion.ofVec d`. -/
theorem quatQuad_quatQuadSolveUnit {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1)
    (hanti : d ≠ -quatE₀) (θ : ℝ) :
    quatQuad (quatQuadSolveUnit d θ) = Quaternion.ofVec d := by
  have hne : d + quatE₀ ≠ 0 := (add_quatE₀_ne_zero_iff d).mpr hanti
  have hnorm_sq : ‖d + quatE₀‖ ^ 2 = 2 * (1 + ⟪d, quatE₀⟫) := by
    rw [norm_add_sq_real, hd, norm_quatE₀]; ring
  have hinner : 2 * ⟪d + quatE₀, quatE₀⟫ = ‖d + quatE₀‖ ^ 2 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, norm_quatE₀, hnorm_sq]; ring
  have hbase : quatQuad (Quaternion.ofVec (d + quatE₀)) =
      (‖d + quatE₀‖ ^ 2) • Quaternion.ofVec d := by
    rw [quatQuad_def, ← ofVec_quatE₀, ofVec_mul_ofVec_mul_star, hinner,
      Quaternion.ofVec_add, ofVec_quatE₀, ← smul_sub, add_sub_cancel_right, Quaternion.ofVec_def]
  rw [quatQuadSolveUnit_def, quatQuad_mul_quatExpI, quatQuad_smul, hbase, smul_smul, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)), one_smul]

/-- Unit quadratic vector solver identity: for `‖d‖ = 1` and `d ≠ -quatE₀`,
`quatQuadVec (quatQuadSolveUnit d θ) = d`. -/
theorem quatQuadVec_quatQuadSolveUnit {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1)
    (hanti : d ≠ -quatE₀) (θ : ℝ) :
    quatQuadVec (quatQuadSolveUnit d θ) = d := by
  rw [quatQuadVec_def, quatQuad_quatQuadSolveUnit hd hanti θ, Quaternion.vecPart_ofVec]

/-- Farouki's quadratic quaternion equation: if `r ≠ 0` and `‖r‖⁻¹ • r ≠ -quatE₀`, then
`quatQuad (quatQuadSolve r θ) = Quaternion.ofVec r`. -/
theorem quatQuad_quatQuadSolve {r : EuclideanSpace ℝ (Fin 3)} (hr0 : r ≠ 0)
    (hr : ‖r‖⁻¹ • r ≠ -quatE₀) (θ : ℝ) :
    quatQuad (quatQuadSolve r θ) = Quaternion.ofVec r := by
  have hnr : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr0
  have hd : ‖‖r‖⁻¹ • r‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r)),
      inv_mul_cancel₀ hnr]
  rw [quatQuadSolve_def, quatQuad_smul, quatQuad_quatQuadSolveUnit hd hr θ,
    Real.sq_sqrt (norm_nonneg r), ← Quaternion.ofVec_smul, smul_smul, mul_inv_cancel₀ hnr,
    one_smul]

/-- Main solver theorem: if `r ≠ 0` and `‖r‖⁻¹ • r ≠ -quatE₀`, then
`quatQuadVec (quatQuadSolve r θ) = r`. -/
theorem quatQuadVec_quatQuadSolve {r : EuclideanSpace ℝ (Fin 3)} (hr0 : r ≠ 0)
    (hr : ‖r‖⁻¹ • r ≠ -quatE₀) (θ : ℝ) :
    quatQuadVec (quatQuadSolve r θ) = r := by
  rw [quatQuadVec_def, quatQuad_quatQuadSolve hr0 hr θ, Quaternion.vecPart_ofVec]

/-- Shortest-arc unit quaternion rotating `v : EuclideanSpace ℝ (Fin 3)` onto the positive
`quatE₀`-ray when `v ≠ 0` and `‖v‖⁻¹ • v ≠ -quatE₀`. -/
noncomputable def rotToE₀ (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  Quaternion.arcQuat (‖v‖⁻¹ • v) quatE₀

/-- Explicit definition of `rotToE₀`. -/
theorem rotToE₀_def (v : EuclideanSpace ℝ (Fin 3)) :
    rotToE₀ v = Quaternion.arcQuat (‖v‖⁻¹ • v) quatE₀ := by rfl

/-- When `v ≠ 0` and `‖v‖⁻¹ • v ≠ -quatE₀`, `rotToE₀ v` is a unit quaternion (`normSq = 1`). -/
theorem normSq_rotToE₀ {v : EuclideanSpace ℝ (Fin 3)} (hv0 : v ≠ 0)
    (hv : ‖v‖⁻¹ • v ≠ -quatE₀) : Quaternion.normSq (rotToE₀ v) = 1 := by
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hd : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hnv]
  exact Quaternion.normSq_arcQuat hd norm_quatE₀ (by
    intro h
    have h0 := one_add_inner_quatE₀_ne_zero hd hv
    rw [h] at h0; norm_num at h0)

/-- When `v ≠ 0` and `‖v‖⁻¹ • v ≠ -quatE₀`, `‖rotToE₀ v‖ = 1`. -/
theorem norm_rotToE₀ {v : EuclideanSpace ℝ (Fin 3)} (hv0 : v ≠ 0)
    (hv : ‖v‖⁻¹ • v ≠ -quatE₀) : ‖rotToE₀ v‖ = 1 := by
  have hsq : ‖rotToE₀ v‖ * ‖rotToE₀ v‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, normSq_rotToE₀ hv0 hv]
  nlinarith [norm_nonneg (rotToE₀ v)]

/-- When `v ≠ 0` and `‖v‖⁻¹ • v ≠ -quatE₀`, `rotToE₀ v` rotates `‖v‖⁻¹ • v` to `quatE₀`. -/
theorem rotateVec_rotToE₀_unit {v : EuclideanSpace ℝ (Fin 3)} (hv0 : v ≠ 0)
    (hv : ‖v‖⁻¹ • v ≠ -quatE₀) :
    Quaternion.rotateVec (rotToE₀ v) (‖v‖⁻¹ • v) = quatE₀ := by
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hd : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hnv]
  exact Quaternion.rotateVec_arcQuat hd norm_quatE₀ (by
    intro h
    have h0 := one_add_inner_quatE₀_ne_zero hd hv
    rw [h] at h0; norm_num at h0)

/-- When `v ≠ 0` and `‖v‖⁻¹ • v ≠ -quatE₀`, `rotToE₀ v` rotates `v` to `‖v‖ • quatE₀`. -/
theorem rotateVec_rotToE₀ {v : EuclideanSpace ℝ (Fin 3)} (hv0 : v ≠ 0)
    (hv : ‖v‖⁻¹ • v ≠ -quatE₀) :
    Quaternion.rotateVec (rotToE₀ v) v = ‖v‖ • quatE₀ := by
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  calc Quaternion.rotateVec (rotToE₀ v) v
      = Quaternion.rotateVec (rotToE₀ v) (‖v‖ • (‖v‖⁻¹ • v)) := by
        rw [smul_smul, mul_inv_cancel₀ hnv, one_smul]
    _ = ‖v‖ • Quaternion.rotateVec (rotToE₀ v) (‖v‖⁻¹ • v) := Quaternion.rotateVec_smul _ _ _
    _ = ‖v‖ • quatE₀ := by rw [rotateVec_rotToE₀_unit hv0 hv]

/-- Global axis-alignment theorem: for every `v : EuclideanSpace ℝ (Fin 3)`, there exists a unit
quaternion `q` (`Quaternion.normSq q = 1`) rotating `v` to `‖v‖ • quatE₀` (using rotation by
`π` about `quatE₁` when `v ≠ 0` and `‖v‖⁻¹ • v = -quatE₀`). -/
theorem exists_unit_quat_rotateVec_eq_smul_e₀ (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ Quaternion.rotateVec q v = ‖v‖ • quatE₀ := by
  by_cases hv0 : v = 0
  · subst hv0
    refine ⟨1, Quaternion.normSq.map_one, ?_⟩
    simp
  · by_cases hanti : ‖v‖⁻¹ • v = -quatE₀
    · refine ⟨Quaternion.axisAngleQuat quatE₁ (Real.pi / 2),
        Quaternion.normSq_axisAngleQuat norm_quatE₁ (Real.pi / 2), ?_⟩
      have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
      have hv_eq : v = (-‖v‖) • quatE₀ := by
        calc v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hnv, one_smul]
          _ = ‖v‖ • (-quatE₀) := by rw [hanti]
          _ = (-‖v‖) • quatE₀ := by rw [smul_neg, neg_smul]
      have hrot_e0 :
          Quaternion.rotateVec (Quaternion.axisAngleQuat quatE₁ (Real.pi / 2)) quatE₀ =
            -quatE₀ := by
        rw [Quaternion.rotateVec_axisAngleQuat norm_quatE₁ (Real.pi / 2) quatE₀,
          show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
        have hinner : ⟪quatE₁, quatE₀⟫ = 0 := by rw [inner_euclidean_fin3]; norm_num
        rw [hinner]
        simp
      calc Quaternion.rotateVec (Quaternion.axisAngleQuat quatE₁ (Real.pi / 2)) v
          = Quaternion.rotateVec (Quaternion.axisAngleQuat quatE₁ (Real.pi / 2))
              ((-‖v‖) • quatE₀) := by conv_lhs => rw [hv_eq]
        _ = (-‖v‖) • Quaternion.rotateVec
              (Quaternion.axisAngleQuat quatE₁ (Real.pi / 2)) quatE₀ :=
            Quaternion.rotateVec_smul _ _ _
        _ = (-‖v‖) • (-quatE₀) := by rw [hrot_e0]
        _ = ‖v‖ • quatE₀ := by rw [smul_neg, neg_smul, neg_neg]
    · exact ⟨rotToE₀ v, normSq_rotToE₀ hv0 hanti, rotateVec_rotToE₀ hv0 hanti⟩

/-- Complete solution-fiber characterization for Farouki's quadratic quaternion equation:
for any `V : ℍ[ℝ]` and `r ≠ 0` with `‖r‖⁻¹ • r ≠ -quatE₀`,
`quatQuadVec V = r ↔ ∃ θ : ℝ, V = quatQuadSolve r θ`. -/
theorem quatQuadVec_eq_iff {V : ℍ[ℝ]} {r : EuclideanSpace ℝ (Fin 3)}
    (hr0 : r ≠ 0) (hr : ‖r‖⁻¹ • r ≠ -quatE₀) :
    quatQuadVec V = r ↔ ∃ θ : ℝ, V = quatQuadSolve r θ := by
  constructor
  · intro hV
    set d : EuclideanSpace ℝ (Fin 3) := ‖r‖⁻¹ • r
    set u : ℍ[ℝ] := quatQuadSolveUnit d 0
    have hnr : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr0
    have hnr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have hd : ‖d‖ = 1 := by
      rw [show d = ‖r‖⁻¹ • r from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg r)), inv_mul_cancel₀ hnr]
    have hu_norm : Quaternion.normSq u = 1 := normSq_quatQuadSolveUnit hr 0
    have hu_star : star u * u = 1 := by
      rw [Quaternion.star_mul_self, hu_norm, Quaternion.coe_one]
    have hu_mul_star : u * star u = 1 := by
      rw [Quaternion.self_mul_star, hu_norm, Quaternion.coe_one]
    have hu_quad : u * quatI * star u = Quaternion.ofVec d := by
      simpa [u, quatQuad_def] using quatQuad_quatQuadSolveUnit hd hr 0
    have hV_quad : V * quatI * star V = Quaternion.ofVec r := by
      rw [← quatQuad_def, ← ofVec_quatQuadVec, hV]
    have hV_normSq : Quaternion.normSq V = ‖r‖ := by
      rw [← norm_quatQuadVec_eq_normSq, hV]
    set s : ℝ := Real.sqrt ‖r‖
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hnr_pos
    have hs_sq : s ^ 2 = ‖r‖ := Real.sq_sqrt hnr_pos.le
    set W : ℍ[ℝ] := s⁻¹ • (star u * V)
    have hW_normSq : Quaternion.normSq W = 1 := by
      rw [show W = s⁻¹ • (star u * V) from rfl, Quaternion.normSq_smul, map_mul,
        Quaternion.normSq_star, hu_norm, one_mul, hV_normSq, inv_pow, hs_sq, inv_mul_cancel₀ hnr]
    have hW_conj : W * quatI * star W = quatI := by
      have hr_eq : r = ‖r‖ • d := by
        rw [show d = ‖r‖⁻¹ • r from rfl, smul_smul, mul_inv_cancel₀ hnr, one_smul]
      have hmid : star u * (V * quatI * star V) * u = ‖r‖ • quatI := by
        rw [hV_quad]
        conv_lhs => rw [hr_eq]
        rw [Quaternion.ofVec_smul, ← hu_quad, mul_smul_comm, smul_mul_assoc]
        congr 1
        calc star u * (u * quatI * star u) * u
            = (star u * u) * quatI * (star u * u) := by simp only [mul_assoc]
          _ = quatI := by rw [hu_star, one_mul, mul_one]
      rw [show W = s⁻¹ • (star u * V) from rfl, Quaternion.star_smul, star_mul, star_star,
        smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, ← sq, inv_pow, hs_sq]
      have hassoc : (star u * V) * quatI * (star V * u) = star u * (V * quatI * star V) * u := by
        simp only [mul_assoc]
      rw [hassoc, hmid, smul_smul, inv_mul_cancel₀ hnr, one_smul]
    have hW_comm : W * quatI = quatI * W := by
      have hW_star : star W * W = 1 := by
        rw [Quaternion.star_mul_self, hW_normSq, Quaternion.coe_one]
      calc W * quatI = (W * quatI) * (star W * W) := by rw [hW_star, mul_one]
        _ = (W * quatI * star W) * W := by simp only [mul_assoc]
        _ = quatI * W := by rw [hW_conj]
    have hWJ : W.imJ = 0 := by
      have hk := congrArg QuaternionAlgebra.imK hW_comm
      simp [quatI_def] at hk; linarith
    have hWK : W.imK = 0 := by
      have hj := congrArg QuaternionAlgebra.imJ hW_comm
      simp [quatI_def] at hj; linarith
    have hW_sq : W.re ^ 2 + W.imI ^ 2 = 1 := by
      rw [Quaternion.normSq_def', hWJ, hWK] at hW_normSq
      simpa using hW_normSq
    obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hW_sq
    have hW_eq : W = quatExpI θ := by
      ext <;> simp [hcos, hsin, hWJ, hWK]
    refine ⟨θ, ?_⟩
    rw [quatQuadSolve_def, show ‖r‖⁻¹ • r = d from rfl,
      show quatQuadSolveUnit d θ = quatQuadSolveUnit d (0 + θ) by rw [zero_add],
      quatQuadSolveUnit_phaseShift, show quatQuadSolveUnit d 0 = u from rfl, ← hW_eq]
    rw [show W = s⁻¹ • (star u * V) from rfl, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hs_pos.ne', one_smul, ← mul_assoc, hu_mul_star, one_mul]
  · rintro ⟨θ, rfl⟩
    exact quatQuadVec_quatQuadSolve hr0 hr θ

/-- Linear solver for the symmetric hodograph equation `quatSymProd X A = (2 : ℝ) • ofVec d`:
when `A ≠ 0`, setting `X = -(normSq A)⁻¹ • ((a + ofVec d) * A * quatI)` satisfies
`quatSymProd X A = (2 : ℝ) • Quaternion.ofVec d` for every free scalar `a : ℝ`. -/
theorem quatSymProd_eq_two_smul_ofVec {A : ℍ[ℝ]} (hA : A ≠ 0) (a : ℝ)
    (d : EuclideanSpace ℝ (Fin 3)) :
    quatSymProd (-(Quaternion.normSq A)⁻¹ • (((a : ℍ[ℝ]) + Quaternion.ofVec d) * A * quatI)) A =
      (2 : ℝ) • Quaternion.ofVec d := by
  have hns : Quaternion.normSq A ≠ 0 := Quaternion.normSq_ne_zero.mpr hA
  have hAA : A * star A = ((Quaternion.normSq A : ℝ) : ℍ[ℝ]) := Quaternion.self_mul_star A
  have h1 :
      (-(Quaternion.normSq A)⁻¹ • (((a : ℍ[ℝ]) + Quaternion.ofVec d) * A * quatI)) *
          quatI * star A = (a : ℍ[ℝ]) + Quaternion.ofVec d := by
    rw [neg_smul, neg_mul, neg_mul, smul_mul_assoc, smul_mul_assoc]
    have hmul : (((a : ℍ[ℝ]) + Quaternion.ofVec d) * A * quatI) * quatI * star A =
        -(Quaternion.normSq A • ((a : ℍ[ℝ]) + Quaternion.ofVec d)) := by
      calc (((a : ℍ[ℝ]) + Quaternion.ofVec d) * A * quatI) * quatI * star A
          = ((a : ℍ[ℝ]) + Quaternion.ofVec d) * A * (quatI * quatI) * star A := by
            simp only [mul_assoc]
        _ = -(((a : ℍ[ℝ]) + Quaternion.ofVec d) * (A * star A)) := by
            rw [quatI_sq]; simp only [mul_neg, mul_one, neg_mul, mul_assoc]
        _ = -(Quaternion.normSq A • ((a : ℍ[ℝ]) + Quaternion.ofVec d)) := by
            rw [hAA, Quaternion.mul_coe_eq_smul]
    rw [hmul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hns, one_smul]
  have h2 :
      A * quatI *
          star (-(Quaternion.normSq A)⁻¹ • (((a : ℍ[ℝ]) + Quaternion.ofVec d) * A * quatI)) =
        -(a : ℍ[ℝ]) + Quaternion.ofVec d := by
    rw [neg_smul, star_neg, Quaternion.star_smul, star_mul, star_mul, star_quatI, star_add,
      Quaternion.star_coe, Quaternion.star_ofVec, mul_neg, mul_smul_comm, ← sub_eq_add_neg,
      ← mul_assoc (-quatI)]
    have hmul : A * quatI * (-quatI * star A * ((a : ℍ[ℝ]) - Quaternion.ofVec d)) =
        Quaternion.normSq A • ((a : ℍ[ℝ]) - Quaternion.ofVec d) := by
      calc A * quatI * (-quatI * star A * ((a : ℍ[ℝ]) - Quaternion.ofVec d))
          = -(A * (quatI * quatI) * star A * ((a : ℍ[ℝ]) - Quaternion.ofVec d)) := by
            simp only [neg_mul, mul_neg, mul_assoc]
        _ = (A * star A) * ((a : ℍ[ℝ]) - Quaternion.ofVec d) := by
            rw [quatI_sq]; simp only [mul_neg, mul_one, neg_mul, neg_neg]
        _ = Quaternion.normSq A • ((a : ℍ[ℝ]) - Quaternion.ofVec d) := by
            rw [hAA, Quaternion.coe_mul_eq_smul]
    rw [hmul, smul_smul, inv_mul_cancel₀ hns, one_smul]; abel
  rw [quatSymProd_def, h1, h2, two_smul]; abel

/-- Vector-part linear solver for `quatSymProdVec X A = (2 : ℝ) • d` when `A ≠ 0`. -/
theorem quatSymProdVec_eq_two_smul {A : ℍ[ℝ]} (hA : A ≠ 0) (a : ℝ)
    (d : EuclideanSpace ℝ (Fin 3)) :
    quatSymProdVec
        (-(Quaternion.normSq A)⁻¹ • (((a : ℍ[ℝ]) + Quaternion.ofVec d) * A * quatI)) A =
      (2 : ℝ) • d := by
  rw [quatSymProdVec_def, quatSymProd_eq_two_smul_ofVec hA a d, Quaternion.vecPart_smul,
    Quaternion.vecPart_ofVec]

end QuadraticSolver

/-! ### 4. Concrete nontriviality and phase-invariance witnesses -/

section Witnesses

/-- Concrete Pythagorean-quadruple witness: for `r = (3, 4, 12)` (`‖r‖ = 13`) and every phase
`θ : ℝ`, `quatQuadSolve r θ` solves `quatQuadVec V = r`, has reduced norm `13`, and has
quaternion norm `Real.sqrt 13`. -/
theorem quatQuadVec_quatQuadSolve_three_four_twelve (θ : ℝ) :
    let r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 4, 12]
    quatQuadVec (quatQuadSolve r θ) = r ∧
      Quaternion.normSq (quatQuadSolve r θ) = 13 ∧
      ‖quatQuadSolve r θ‖ = Real.sqrt 13 := by
  intro r
  have hr0 : r ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [r] at h0
  have hnorm_sq : ‖r‖ ^ 2 = 13 ^ 2 := by
    rw [norm_sq_euclidean_fin3]; norm_num [r]
  have hnorm : ‖r‖ = 13 := by nlinarith [norm_nonneg r]
  have hanti : ‖r‖⁻¹ • r ≠ -quatE₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [r, hnorm] at h0
    norm_num at h0
  exact ⟨quatQuadVec_quatQuadSolve hr0 hanti θ,
    by rw [normSq_quatQuadSolve hanti θ, hnorm],
    by rw [norm_quatQuadSolve hanti θ, hnorm]⟩

/-- Concrete nontrivial phase-invariance witness: right multiplication by `quatExpI (π / 2)`
moves the pre-image quaternion `X = ⟨1, 0, 1, 0⟩` while preserving `quatQuad`, `quatQuadVec`,
and `quatSymProdVec`. -/
private theorem quatQuad_phase_invariance_witness :
    let X : ℍ[ℝ] := ⟨1, 0, 1, 0⟩
    let Y : ℍ[ℝ] := ⟨0, 1, 1, 2⟩
    let θ : ℝ := Real.pi / 2
    X * quatExpI θ ≠ X ∧
      quatQuad (X * quatExpI θ) = quatQuad X ∧
      quatQuadVec (X * quatExpI θ) = quatQuadVec X ∧
      quatSymProdVec (X * quatExpI θ) (Y * quatExpI θ) = quatSymProdVec X Y := by
  intro X Y θ
  refine ⟨fun h ↦ ?_, quatQuad_mul_quatExpI X θ, quatQuadVec_mul_quatExpI X θ,
    quatSymProdVec_mul_quatExpI X Y θ⟩
  have hre := congrArg QuaternionAlgebra.re h
  simp [X, θ] at hre

end Witnesses

end PaperLib.NumericalAnalysis
