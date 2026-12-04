module

public import PaperLib.Geometry.Affine.Galilean.Basic

/-!
# Galilean Scalar Product, Norm, Unit Vectors, and Cross Product

This module develops the piecewise Galilean scalar product, Galilean norm, unit vectors, and
Galilean cross product on three-dimensional Galilean space $\mathbb{G}_3$:

- The piecewise Galilean scalar product `PaperLib.GalileanSpace.galileanInner`, Galilean norm
  `PaperLib.GalileanSpace.galileanNorm`, unit Galilean vectors
  `PaperLib.GalileanSpace.IsUnitGalileanVec`, isometric restriction to `EuclideanSpace ℝ (Fin 2)`
  on `PaperLib.GalileanSpace.isotropicSubmodule`, unconditional Galilean Cauchy–Schwarz
  (`PaperLib.GalileanSpace.abs_galileanInner_le_mul_galileanNorm`), and a counterexample to global
  additivity (`PaperLib.GalileanSpace.galileanInner_e₁_add_e₂_e₂_ne`).
- The piecewise Galilean cross product `PaperLib.GalileanSpace.galileanCross`, anticommutativity,
  scalar homogeneity, explicit coordinate and basis formulas, squared-norm Lagrange and mixed
  identities (`PaperLib.GalileanSpace.galileanNorm_galileanCross_sq_of_isotropic`,
  `PaperLib.GalileanSpace.galileanNorm_galileanCross_sq_of_nonIsotropic_of_isotropic`),
  unconditional left and right Galilean orthogonality, and a counterexample to global additivity
  (`PaperLib.GalileanSpace.galileanCross_e₁_add_e₂_e₃_ne`).

## Main definitions

- `PaperLib.GalileanSpace.galileanInner`, `PaperLib.GalileanSpace.galileanNorm`,
  `PaperLib.GalileanSpace.IsUnitGalileanVec`: piecewise Galilean scalar product, Galilean norm,
  and unit Galilean vectors.
- `PaperLib.GalileanSpace.galileanCross`: piecewise Galilean cross product on $\mathbb{G}_3$.

## Main results

- `PaperLib.GalileanSpace.galileanInner_comm`,
  `PaperLib.GalileanSpace.galileanInner_self_nonneg`,
  `PaperLib.GalileanSpace.galileanInner_self_eq_zero_iff`,
  `PaperLib.GalileanSpace.inner_isotropicLinearEquivEuclidean2`,
  `PaperLib.GalileanSpace.galileanInner_e₁_add_e₂_e₂_ne`: symmetry, positive definiteness,
  Euclidean restriction, and failure of global additivity for the Galilean scalar product.
- `PaperLib.GalileanSpace.norm_isotropicLinearEquivEuclidean2`,
  `PaperLib.GalileanSpace.abs_galileanInner_le_mul_galileanNorm`,
  `PaperLib.GalileanSpace.isUnitGalileanVec_inv_galileanNorm_smul`: Euclidean norm
  identification, unconditional Galilean Cauchy–Schwarz inequality, and normalization.
- `PaperLib.GalileanSpace.galileanCross_anticomm`,
  `PaperLib.GalileanSpace.galileanNorm_galileanCross_sq_of_isotropic`,
  `PaperLib.GalileanSpace.galileanNorm_galileanCross_sq_of_nonIsotropic_of_isotropic`,
  `PaperLib.GalileanSpace.galileanInner_galileanCross_left`,
  `PaperLib.GalileanSpace.galileanInner_galileanCross_right`,
  `PaperLib.GalileanSpace.galileanCross_e₁_add_e₂_e₃_ne`: anticommutativity, squared-norm
  identities, unconditional orthogonality, and failure of global additivity for the cross
  product.

## References

- I. M. Yaglom, *A Simple Non-Euclidean Geometry and Its Physical Basis*, Springer, 1979,
  DOI: `10.1007/978-1-4612-6135-3`.
- H. Sachs, *Isotrope Geometrie des Raumes*, Vieweg, 1990, DOI: `10.1007/978-3-322-83785-1`.
- B. Divjak and Ž. Milin Šipuš, *Special curves on ruled surfaces in Galilean and
  pseudo-Galilean spaces*, Acta Math. Hungar., DOI: `10.1023/a:1022821824927`.
-/

public section

namespace PaperLib.GalileanSpace

section GalileanScalarProduct

open scoped RealInnerProductSpace

/-- The *Galilean scalar product* $\langle X, Y \rangle_{\mathbb{G}}$ on $\mathbb{G}_3$, equal to
$X_1 Y_1 + X_2 Y_2$ when both $X$ and $Y$ are isotropic ($X_0 = Y_0 = 0$) and to $X_0 Y_0$
whenever $X_0 \neq 0$ or $Y_0 \neq 0$. -/
@[expose] noncomputable def galileanInner (X Y : Fin 3 → ℝ) : ℝ :=
  if X 0 = 0 ∧ Y 0 = 0 then X 1 * Y 1 + X 2 * Y 2 else X 0 * Y 0

/-- Definitional formula for `PaperLib.GalileanSpace.galileanInner`. -/
lemma galileanInner_def (X Y : Fin 3 → ℝ) :
    galileanInner X Y = if X 0 = 0 ∧ Y 0 = 0 then X 1 * Y 1 + X 2 * Y 2 else X 0 * Y 0 :=
  rfl

/-- Formula for `PaperLib.GalileanSpace.galileanInner` when both arguments are isotropic. -/
lemma galileanInner_of_isotropic {X Y : Fin 3 → ℝ} (hX : X 0 = 0) (hY : Y 0 = 0) :
    galileanInner X Y = X 1 * Y 1 + X 2 * Y 2 :=
  ite_eq_left ⟨hX, hY⟩

/-- Formula for `PaperLib.GalileanSpace.galileanInner` when at least one argument is
non-isotropic. -/
lemma galileanInner_of_or_ne_zero {X Y : Fin 3 → ℝ} (h : X 0 ≠ 0 ∨ Y 0 ≠ 0) :
    galileanInner X Y = X 0 * Y 0 :=
  ite_eq_right fun ⟨hX, hY⟩ ↦ h.elim (absurd hX) (absurd hY)

/-- Formula for `PaperLib.GalileanSpace.galileanInner` when the first argument is
non-isotropic. -/
lemma galileanInner_of_nonIsotropic_left {X : Fin 3 → ℝ} (hX : X 0 ≠ 0) (Y : Fin 3 → ℝ) :
    galileanInner X Y = X 0 * Y 0 :=
  galileanInner_of_or_ne_zero (Or.inl hX)

/-- Formula for `PaperLib.GalileanSpace.galileanInner` when the second argument is
non-isotropic. -/
lemma galileanInner_of_nonIsotropic_right (X : Fin 3 → ℝ) {Y : Fin 3 → ℝ} (hY : Y 0 ≠ 0) :
    galileanInner X Y = X 0 * Y 0 :=
  galileanInner_of_or_ne_zero (Or.inr hY)

/-- Explicit Galilean scalar product of two isotropic coordinate triples. -/
@[simp, grind =]
lemma galileanInner_vec3_isotropic (y₁ z₁ y₂ z₂ : ℝ) :
    galileanInner (vec3 0 y₁ z₁) (vec3 0 y₂ z₂) = y₁ * y₂ + z₁ * z₂ :=
  galileanInner_of_isotropic rfl rfl

/-- Piecewise formula for the Galilean self-pairing $\langle X, X \rangle_{\mathbb{G}}$. -/
lemma galileanInner_self (X : Fin 3 → ℝ) :
    galileanInner X X = if X 0 = 0 then X 1 ^ 2 + X 2 ^ 2 else X 0 ^ 2 := by
  by_cases hX : X 0 = 0
  · rw [ite_eq_left hX, galileanInner_of_isotropic hX hX]
    ring
  · rw [ite_eq_right hX, galileanInner_of_nonIsotropic_left hX X]
    ring

/-- Symmetry of the Galilean scalar product:
$\langle X, Y \rangle_{\mathbb{G}} = \langle Y, X \rangle_{\mathbb{G}}$. -/
theorem galileanInner_comm (X Y : Fin 3 → ℝ) : galileanInner X Y = galileanInner Y X := by
  by_cases h : X 0 = 0 ∧ Y 0 = 0
  · rw [galileanInner_of_isotropic h.1 h.2, galileanInner_of_isotropic h.2 h.1]
    ring
  · have h₁ : X 0 ≠ 0 ∨ Y 0 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h hc
    rw [galileanInner_of_or_ne_zero h₁, galileanInner_of_or_ne_zero h₁.symm, mul_comm]

/-- Left zero annihilation for `PaperLib.GalileanSpace.galileanInner`. -/
@[simp, grind =]
lemma galileanInner_zero_left (Y : Fin 3 → ℝ) : galileanInner 0 Y = 0 := by
  by_cases hY : Y 0 = 0
  · rw [galileanInner_of_isotropic rfl hY]
    simp
  · rw [galileanInner_of_nonIsotropic_right 0 hY]
    simp

/-- Right zero annihilation for `PaperLib.GalileanSpace.galileanInner`. -/
@[simp, grind =]
lemma galileanInner_zero_right (X : Fin 3 → ℝ) : galileanInner X 0 = 0 := by
  rw [galileanInner_comm, galileanInner_zero_left]

/-- Nonnegativity of the Galilean self-pairing: $0 \le \langle X, X \rangle_{\mathbb{G}}$. -/
theorem galileanInner_self_nonneg (X : Fin 3 → ℝ) : 0 ≤ galileanInner X X := by
  rw [galileanInner_self]
  by_cases hX : X 0 = 0
  · rw [ite_eq_left hX]
    positivity
  · rw [ite_eq_right hX]
    positivity

/-- Positive-definiteness of the Galilean self-pairing:
$\langle X, X \rangle_{\mathbb{G}} = 0 \iff X = 0$. -/
@[simp, grind =]
theorem galileanInner_self_eq_zero_iff (X : Fin 3 → ℝ) :
    galileanInner X X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [galileanInner_self] at h
    by_cases hX : X 0 = 0
    · rw [ite_eq_left hX] at h
      have h1 : X 1 = 0 := by nlinarith [sq_nonneg (X 1), sq_nonneg (X 2)]
      have h2 : X 2 = 0 := by nlinarith [sq_nonneg (X 1), sq_nonneg (X 2)]
      rw [eq_vec3 X, hX, h1, h2, vec3_zero_zero_zero]
    · rw [ite_eq_right hX, sq_eq_zero_iff] at h
      exact absurd h hX
  · rintro rfl
    exact galileanInner_zero_left 0

/-- Left scalar homogeneity of the Galilean scalar product:
$\langle c X, Y \rangle_{\mathbb{G}} = c \langle X, Y \rangle_{\mathbb{G}}$ for all
$c \in \mathbb{R}$ and $X, Y \in \mathbb{G}_3$. -/
theorem galileanInner_smul_left (c : ℝ) (X Y : Fin 3 → ℝ) :
    galileanInner (c • X) Y = c * galileanInner X Y := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases h : X 0 = 0 ∧ Y 0 = 0
    · have hcX : (c • X) 0 = 0 := by simp [h.1]
      rw [galileanInner_of_isotropic hcX h.2, galileanInner_of_isotropic h.1 h.2]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · have h₁ : X 0 ≠ 0 ∨ Y 0 ≠ 0 := by
        by_contra hc'
        push Not at hc'
        exact h hc'
      have h₂ : (c • X) 0 ≠ 0 ∨ Y 0 ≠ 0 :=
        h₁.imp (fun hX ↦ by simp [hc, hX]) id
      rw [galileanInner_of_or_ne_zero h₂, galileanInner_of_or_ne_zero h₁]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Right scalar homogeneity of the Galilean scalar product:
$\langle X, c Y \rangle_{\mathbb{G}} = c \langle X, Y \rangle_{\mathbb{G}}$ for all
$c \in \mathbb{R}$ and $X, Y \in \mathbb{G}_3$. -/
theorem galileanInner_smul_right (c : ℝ) (X Y : Fin 3 → ℝ) :
    galileanInner X (c • Y) = c * galileanInner X Y := by
  rw [galileanInner_comm X (c • Y), galileanInner_smul_left, galileanInner_comm Y X]

/-- Common-factor quadratic homogeneity of the Galilean scalar product:
$\langle c X, c Y \rangle_{\mathbb{G}} = c^2 \langle X, Y \rangle_{\mathbb{G}}$. -/
theorem galileanInner_smul_same (c : ℝ) (X Y : Fin 3 → ℝ) :
    galileanInner (c • X) (c • Y) = c ^ 2 * galileanInner X Y := by
  rw [galileanInner_smul_left, galileanInner_smul_right]
  ring

/-- Simultaneous negation invariance of `PaperLib.GalileanSpace.galileanInner`. -/
@[simp, grind =]
lemma galileanInner_neg_neg (X Y : Fin 3 → ℝ) :
    galileanInner (-X) (-Y) = galileanInner X Y := by
  simpa using galileanInner_smul_same (-1) X Y

/-- Left additivity of `PaperLib.GalileanSpace.galileanInner` when all three vectors are
isotropic. -/
lemma galileanInner_add_left_of_isotropic {X Y Z : Fin 3 → ℝ}
    (hX : X 0 = 0) (hY : Y 0 = 0) (hZ : Z 0 = 0) :
    galileanInner (X + Y) Z = galileanInner X Z + galileanInner Y Z := by
  have hXY : (X + Y) 0 = 0 := by simp [hX, hY]
  rw [galileanInner_of_isotropic hXY hZ, galileanInner_of_isotropic hX hZ,
    galileanInner_of_isotropic hY hZ]
  simp only [Pi.add_apply]
  ring

/-- Right additivity of `PaperLib.GalileanSpace.galileanInner` when all three vectors are
isotropic. -/
lemma galileanInner_add_right_of_isotropic {X Y Z : Fin 3 → ℝ}
    (hX : X 0 = 0) (hY : Y 0 = 0) (hZ : Z 0 = 0) :
    galileanInner X (Y + Z) = galileanInner X Y + galileanInner X Z := by
  rw [galileanInner_comm X (Y + Z), galileanInner_add_left_of_isotropic hY hZ hX,
    galileanInner_comm Y X, galileanInner_comm Z X]

/-- On `PaperLib.GalileanSpace.isotropicSubmodule`, the Galilean scalar product coincides with the
standard two-dimensional Euclidean inner product under
`PaperLib.GalileanSpace.isotropicLinearEquivEuclidean2`. -/
theorem inner_isotropicLinearEquivEuclidean2 (u v : isotropicSubmodule) :
    ⟪isotropicLinearEquivEuclidean2 u, isotropicLinearEquivEuclidean2 v⟫ =
      galileanInner u.1 v.1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue,
    isotropicLinearEquivEuclidean2_apply_zero, isotropicLinearEquivEuclidean2_apply_one]
  exact (galileanInner_of_isotropic u.2 v.2).symm

/-- Explicit counterexample showing that `PaperLib.GalileanSpace.galileanInner` is not globally
additive in its first argument: $\langle e_1 + e_2, e_2 \rangle_{\mathbb{G}} = 0 \neq 1 =
\langle e_1, e_2 \rangle_{\mathbb{G}} + \langle e_2, e_2 \rangle_{\mathbb{G}}$. -/
theorem galileanInner_e₁_add_e₂_e₂_ne :
    galileanInner (e₁ + e₂) e₂ ≠ galileanInner e₁ e₂ + galileanInner e₂ e₂ := by
  have h1 : galileanInner (e₁ + e₂) e₂ = 0 := by
    rw [galileanInner_of_nonIsotropic_left (by simp)]
    simp
  have h2 : galileanInner e₁ e₂ = 0 := by
    rw [galileanInner_of_nonIsotropic_left isNonIsotropicVec_e₁]
    simp
  have h3 : galileanInner e₂ e₂ = 1 := by
    rw [galileanInner_of_isotropic isIsotropicVec_e₂ isIsotropicVec_e₂]
    norm_num
  rw [h1, h2, h3]
  norm_num

end GalileanScalarProduct

section GalileanNormAndUnitVectors

open scoped RealInnerProductSpace

/-- The *Galilean norm* $\|X\|_{\mathbb{G}} := \sqrt{\langle X, X \rangle_{\mathbb{G}}}$ on
$\mathbb{G}_3$. -/
@[expose] noncomputable def galileanNorm (X : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (galileanInner X X)

/-- Definitional formula for `PaperLib.GalileanSpace.galileanNorm`. -/
lemma galileanNorm_def (X : Fin 3 → ℝ) : galileanNorm X = Real.sqrt (galileanInner X X) :=
  rfl

/-- Explicit piecewise formula for the Galilean norm: $\|X\|_{\mathbb{G}} = \sqrt{X_1^2 + X_2^2}$
when $X$ is isotropic and $\|X\|_{\mathbb{G}} = |X_0|$ when $X$ is non-isotropic. -/
theorem galileanNorm_eq_ite (X : Fin 3 → ℝ) :
    galileanNorm X = if X 0 = 0 then Real.sqrt (X 1 ^ 2 + X 2 ^ 2) else |X 0| := by
  rw [galileanNorm_def, galileanInner_self]
  by_cases hX : X 0 = 0
  · rw [ite_eq_left hX, ite_eq_left hX]
  · rw [ite_eq_right hX, ite_eq_right hX, Real.sqrt_sq_eq_abs]

/-- Formula for `PaperLib.GalileanSpace.galileanNorm` on an isotropic vector ($X_0 = 0$). -/
lemma galileanNorm_of_isotropic {X : Fin 3 → ℝ} (hX : X 0 = 0) :
    galileanNorm X = Real.sqrt (X 1 ^ 2 + X 2 ^ 2) := by
  rw [galileanNorm_eq_ite, ite_eq_left hX]

/-- Formula for `PaperLib.GalileanSpace.galileanNorm` on a non-isotropic vector
($X_0 \neq 0$). -/
lemma galileanNorm_of_nonIsotropic {X : Fin 3 → ℝ} (hX : X 0 ≠ 0) :
    galileanNorm X = |X 0| := by
  rw [galileanNorm_eq_ite, ite_eq_right hX]

/-- Explicit Galilean norm of an isotropic coordinate triple `(0, y, z)`. -/
@[simp, grind =]
lemma galileanNorm_vec3_isotropic (y z : ℝ) :
    galileanNorm (vec3 0 y z) = Real.sqrt (y ^ 2 + z ^ 2) :=
  galileanNorm_of_isotropic rfl

/-- Squaring `PaperLib.GalileanSpace.galileanNorm` recovers the Galilean self-pairing. -/
lemma galileanNorm_sq (X : Fin 3 → ℝ) : galileanNorm X ^ 2 = galileanInner X X :=
  Real.sq_sqrt (galileanInner_self_nonneg X)

/-- Nonnegativity of the Galilean norm: $0 \le \|X\|_{\mathbb{G}}$. -/
lemma galileanNorm_nonneg (X : Fin 3 → ℝ) : 0 ≤ galileanNorm X :=
  Real.sqrt_nonneg _

/-- The Galilean norm vanishes if and only if the vector is zero:
$\|X\|_{\mathbb{G}} = 0 \iff X = 0$. -/
@[simp, grind =]
theorem galileanNorm_eq_zero_iff (X : Fin 3 → ℝ) : galileanNorm X = 0 ↔ X = 0 := by
  rw [galileanNorm_def, Real.sqrt_eq_zero (galileanInner_self_nonneg X),
    galileanInner_self_eq_zero_iff]

/-- The Galilean norm of the zero vector is zero. -/
@[simp, grind =]
lemma galileanNorm_zero : galileanNorm 0 = 0 :=
  (galileanNorm_eq_zero_iff 0).mpr rfl

/-- The Galilean norm is strictly positive if and only if the vector is nonzero. -/
lemma galileanNorm_pos_iff {X : Fin 3 → ℝ} : 0 < galileanNorm X ↔ X ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun h ↦ lt_of_le_of_ne (galileanNorm_nonneg X)
    (Ne.symm ((galileanNorm_eq_zero_iff X).not.mpr h))⟩
  rw [h0, galileanNorm_zero] at h
  exact lt_irrefl 0 h

/-- Absolute homogeneity of the Galilean norm:
$\|c X\|_{\mathbb{G}} = |c| \, \|X\|_{\mathbb{G}}$. -/
theorem galileanNorm_smul (c : ℝ) (X : Fin 3 → ℝ) :
    galileanNorm (c • X) = |c| * galileanNorm X := by
  rw [galileanNorm_def, galileanInner_smul_same, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← galileanNorm_def]

/-- Negation invariance of `PaperLib.GalileanSpace.galileanNorm`. -/
@[simp, grind =]
lemma galileanNorm_neg (X : Fin 3 → ℝ) : galileanNorm (-X) = galileanNorm X := by
  simpa using galileanNorm_smul (-1) X

/-- On `PaperLib.GalileanSpace.isotropicSubmodule`, the Galilean norm coincides with the
Euclidean $L^2$ norm under `PaperLib.GalileanSpace.isotropicLinearEquivEuclidean2`. -/
theorem norm_isotropicLinearEquivEuclidean2 (u : isotropicSubmodule) :
    ‖isotropicLinearEquivEuclidean2 u‖ = galileanNorm u.1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_isotropicLinearEquivEuclidean2, galileanNorm_def]

/-- Unconditional Galilean Cauchy–Schwarz inequality:
$|\langle X, Y \rangle_{\mathbb{G}}| \le \|X\|_{\mathbb{G}} \, \|Y\|_{\mathbb{G}}$ for all
$X, Y \in \mathbb{G}_3$. -/
theorem abs_galileanInner_le_mul_galileanNorm (X Y : Fin 3 → ℝ) :
    |galileanInner X Y| ≤ galileanNorm X * galileanNorm Y := by
  by_cases hX : X 0 = 0
  · by_cases hY : Y 0 = 0
    · let u : isotropicSubmodule := ⟨X, hX⟩
      let v : isotropicSubmodule := ⟨Y, hY⟩
      rw [← inner_isotropicLinearEquivEuclidean2 u v, ← norm_isotropicLinearEquivEuclidean2 u,
        ← norm_isotropicLinearEquivEuclidean2 v]
      exact abs_real_inner_le_norm _ _
    · rw [galileanInner_of_nonIsotropic_right X hY, hX, zero_mul, abs_zero]
      exact mul_nonneg (galileanNorm_nonneg X) (galileanNorm_nonneg Y)
  · by_cases hY : Y 0 = 0
    · rw [galileanInner_of_nonIsotropic_left hX Y, hY, mul_zero, abs_zero]
      exact mul_nonneg (galileanNorm_nonneg X) (galileanNorm_nonneg Y)
    · rw [galileanInner_of_nonIsotropic_left hX Y, galileanNorm_of_nonIsotropic hX,
        galileanNorm_of_nonIsotropic hY, abs_mul]

/-- A vector $X \in \mathbb{G}_3$ is a *unit Galilean vector* if $\|X\|_{\mathbb{G}} = 1$. -/
@[expose] def IsUnitGalileanVec (X : Fin 3 → ℝ) : Prop :=
  galileanNorm X = 1

/-- Definitional equality for `PaperLib.GalileanSpace.IsUnitGalileanVec`. -/
lemma isUnitGalileanVec_def (X : Fin 3 → ℝ) : IsUnitGalileanVec X = (galileanNorm X = 1) :=
  rfl

/-- Unfolding equivalence for `PaperLib.GalileanSpace.IsUnitGalileanVec`. -/
@[simp, grind =]
lemma isUnitGalileanVec_iff (X : Fin 3 → ℝ) : IsUnitGalileanVec X ↔ galileanNorm X = 1 :=
  Iff.rfl

/-- A vector is a unit Galilean vector if and only if its Galilean self-pairing equals $1$. -/
lemma isUnitGalileanVec_iff_galileanInner_self (X : Fin 3 → ℝ) :
    IsUnitGalileanVec X ↔ galileanInner X X = 1 := by
  rw [isUnitGalileanVec_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← galileanNorm_sq, h, one_pow]
  · rw [galileanNorm_def, h, Real.sqrt_one]

/-- A non-isotropic vector $X \in \mathbb{G}_3$ is a unit Galilean vector if and only if
$X_0 = 1$ or $X_0 = -1$. -/
theorem isUnitGalileanVec_of_nonIsotropic_iff {X : Fin 3 → ℝ} (hX : X 0 ≠ 0) :
    IsUnitGalileanVec X ↔ X 0 = 1 ∨ X 0 = -1 := by
  rw [isUnitGalileanVec_iff, galileanNorm_of_nonIsotropic hX, abs_eq (by norm_num)]

/-- An isotropic vector $X \in \mathbb{G}_3$ is a unit Galilean vector if and only if
$X_1^2 + X_2^2 = 1$. -/
theorem isUnitGalileanVec_of_isotropic_iff {X : Fin 3 → ℝ} (hX : X 0 = 0) :
    IsUnitGalileanVec X ↔ X 1 ^ 2 + X 2 ^ 2 = 1 := by
  rw [isUnitGalileanVec_iff_galileanInner_self, galileanInner_of_isotropic hX hX]
  ring_nf

/-- Every unit Galilean vector is nonzero. -/
lemma IsUnitGalileanVec.ne_zero {X : Fin 3 → ℝ} (hX : IsUnitGalileanVec X) : X ≠ 0 := by
  intro h0
  rw [isUnitGalileanVec_iff, h0, galileanNorm_zero] at hX
  norm_num at hX

/-- The first standard basis vector $e_1$ is a unit Galilean vector. -/
lemma isUnitGalileanVec_e₁ : IsUnitGalileanVec e₁ :=
  (isUnitGalileanVec_of_nonIsotropic_iff isNonIsotropicVec_e₁).mpr (Or.inl rfl)

/-- The second standard basis vector $e_2$ is a unit Galilean vector. -/
lemma isUnitGalileanVec_e₂ : IsUnitGalileanVec e₂ := by
  rw [isUnitGalileanVec_of_isotropic_iff isIsotropicVec_e₂]
  norm_num

/-- The third standard basis vector $e_3$ is a unit Galilean vector. -/
lemma isUnitGalileanVec_e₃ : IsUnitGalileanVec e₃ := by
  rw [isUnitGalileanVec_of_isotropic_iff isIsotropicVec_e₃]
  norm_num

/-- The zero vector is not a unit Galilean vector. -/
lemma not_isUnitGalileanVec_zero : ¬ IsUnitGalileanVec 0 :=
  fun h ↦ h.ne_zero rfl

/-- Normalizing any nonzero vector $X \in \mathbb{G}_3$ by $\|X\|_{\mathbb{G}}^{-1}$ produces a
unit Galilean vector. -/
theorem isUnitGalileanVec_inv_galileanNorm_smul {X : Fin 3 → ℝ} (hX : X ≠ 0) :
    IsUnitGalileanVec ((galileanNorm X)⁻¹ • X) := by
  have hpos : 0 < galileanNorm X := galileanNorm_pos_iff.mpr hX
  rw [isUnitGalileanVec_iff, galileanNorm_smul, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- Positive witness for `PaperLib.GalileanSpace.IsUnitGalileanVec`. -/
lemma exists_isUnitGalileanVec : ∃ X : Fin 3 → ℝ, IsUnitGalileanVec X :=
  ⟨e₁, isUnitGalileanVec_e₁⟩

/-- Negative witness for `PaperLib.GalileanSpace.IsUnitGalileanVec`. -/
lemma exists_not_isUnitGalileanVec : ∃ X : Fin 3 → ℝ, ¬ IsUnitGalileanVec X :=
  ⟨0, not_isUnitGalileanVec_zero⟩

end GalileanNormAndUnitVectors

section GalileanCrossProduct

/-- The *Galilean cross product* $X \times_{\mathbb{G}} Y$ on $\mathbb{G}_3$, equal to
$(X_1 Y_2 - X_2 Y_1, 0, 0)$ when both $X$ and $Y$ are isotropic ($X_0 = Y_0 = 0$) and to
$(0, X_2 Y_0 - X_0 Y_2, X_0 Y_1 - X_1 Y_0)$ whenever $X_0 \neq 0$ or $Y_0 \neq 0$. -/
@[expose] noncomputable def galileanCross (X Y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if X 0 = 0 ∧ Y 0 = 0 then
    vec3 (X 1 * Y 2 - X 2 * Y 1) 0 0
  else
    vec3 0 (X 2 * Y 0 - X 0 * Y 2) (X 0 * Y 1 - X 1 * Y 0)

/-- Definitional formula for `PaperLib.GalileanSpace.galileanCross`. -/
lemma galileanCross_def (X Y : Fin 3 → ℝ) :
    galileanCross X Y =
      if X 0 = 0 ∧ Y 0 = 0 then
        vec3 (X 1 * Y 2 - X 2 * Y 1) 0 0
      else
        vec3 0 (X 2 * Y 0 - X 0 * Y 2) (X 0 * Y 1 - X 1 * Y 0) :=
  rfl

/-- Formula for `PaperLib.GalileanSpace.galileanCross` when both factors are isotropic. -/
lemma galileanCross_of_isotropic {X Y : Fin 3 → ℝ} (hX : X 0 = 0) (hY : Y 0 = 0) :
    galileanCross X Y = vec3 (X 1 * Y 2 - X 2 * Y 1) 0 0 :=
  ite_eq_left ⟨hX, hY⟩

/-- Formula for `PaperLib.GalileanSpace.galileanCross` when at least one factor is
non-isotropic. -/
lemma galileanCross_of_or_ne_zero {X Y : Fin 3 → ℝ} (h : X 0 ≠ 0 ∨ Y 0 ≠ 0) :
    galileanCross X Y = vec3 0 (X 2 * Y 0 - X 0 * Y 2) (X 0 * Y 1 - X 1 * Y 0) :=
  ite_eq_right fun ⟨hX, hY⟩ ↦ h.elim (absurd hX) (absurd hY)

/-- Formula for `PaperLib.GalileanSpace.galileanCross` when the left factor is non-isotropic. -/
lemma galileanCross_of_nonIsotropic_left {X : Fin 3 → ℝ} (hX : X 0 ≠ 0) (Y : Fin 3 → ℝ) :
    galileanCross X Y = vec3 0 (X 2 * Y 0 - X 0 * Y 2) (X 0 * Y 1 - X 1 * Y 0) :=
  galileanCross_of_or_ne_zero (Or.inl hX)

/-- Formula for `PaperLib.GalileanSpace.galileanCross` when the right factor is non-isotropic. -/
lemma galileanCross_of_nonIsotropic_right (X : Fin 3 → ℝ) {Y : Fin 3 → ℝ} (hY : Y 0 ≠ 0) :
    galileanCross X Y = vec3 0 (X 2 * Y 0 - X 0 * Y 2) (X 0 * Y 1 - X 1 * Y 0) :=
  galileanCross_of_or_ne_zero (Or.inr hY)

/-- Explicit formula for the Galilean cross product of two isotropic coordinate triples
$(0, u_1, u_2)$ and $(0, v_1, v_2)$. -/
@[simp, grind =]
lemma galileanCross_vec3_isotropic (u₁ u₂ v₁ v₂ : ℝ) :
    galileanCross (vec3 0 u₁ u₂) (vec3 0 v₁ v₂) = vec3 (u₁ * v₂ - u₂ * v₁) 0 0 :=
  galileanCross_of_isotropic rfl rfl

/-- Explicit formula for $V \times_{\mathbb{G}} (1, y', z')$, holding uniformly for all
$V \in \mathbb{G}_3$. -/
@[simp, grind =]
lemma galileanCross_vec3_one_right (V : Fin 3 → ℝ) (y' z' : ℝ) :
    galileanCross V (vec3 1 y' z') = vec3 0 (V 2 - V 0 * z') (V 0 * y' - V 1) := by
  rw [galileanCross_of_nonIsotropic_right V (by simp)]
  simp

/-- Explicit formula for $V \times_{\mathbb{G}} (0, n_1, n_2)$ when $V \in \mathbb{G}_3$ is
non-isotropic ($V_0 \neq 0$). -/
lemma galileanCross_vec3_zero_right_of_nonIsotropic {V : Fin 3 → ℝ} (hV : V 0 ≠ 0)
    (n₁ n₂ : ℝ) :
    galileanCross V (vec3 0 n₁ n₂) = vec3 0 (-V 0 * n₂) (V 0 * n₁) := by
  rw [galileanCross_of_nonIsotropic_left hV]
  ext i
  fin_cases i <;> simp

/-- Anticommutativity of the Galilean cross product:
$X \times_{\mathbb{G}} Y = -(Y \times_{\mathbb{G}} X)$. -/
theorem galileanCross_anticomm (X Y : Fin 3 → ℝ) :
    galileanCross X Y = -galileanCross Y X := by
  by_cases h : X 0 = 0 ∧ Y 0 = 0
  · rw [galileanCross_of_isotropic h.1 h.2, galileanCross_of_isotropic h.2 h.1, vec3_neg,
      neg_zero]
    congr 1
    ring
  · have h₁ : X 0 ≠ 0 ∨ Y 0 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h hc
    rw [galileanCross_of_or_ne_zero h₁, galileanCross_of_or_ne_zero h₁.symm, vec3_neg, neg_zero]
    ext i
    fin_cases i <;> simp <;> ring

/-- Self-annihilation of the Galilean cross product: $X \times_{\mathbb{G}} X = 0$. -/
@[simp, grind =]
theorem galileanCross_self (X : Fin 3 → ℝ) : galileanCross X X = 0 := by
  by_cases hX : X 0 = 0
  · rw [galileanCross_of_isotropic hX hX]
    simp [mul_comm]
  · rw [galileanCross_of_nonIsotropic_left hX]
    simp [mul_comm]

/-- Left zero annihilation for `PaperLib.GalileanSpace.galileanCross`. -/
@[simp, grind =]
lemma galileanCross_zero_left (Y : Fin 3 → ℝ) : galileanCross 0 Y = 0 := by
  by_cases hY : Y 0 = 0
  · rw [galileanCross_of_isotropic rfl hY]
    simp
  · rw [galileanCross_of_nonIsotropic_right 0 hY]
    simp

/-- Right zero annihilation for `PaperLib.GalileanSpace.galileanCross`. -/
@[simp, grind =]
lemma galileanCross_zero_right (X : Fin 3 → ℝ) : galileanCross X 0 = 0 := by
  rw [galileanCross_anticomm, galileanCross_zero_left, neg_zero]

/-- Left scalar homogeneity of the Galilean cross product:
$(c X) \times_{\mathbb{G}} Y = c (X \times_{\mathbb{G}} Y)$ for all $c \in \mathbb{R}$. -/
theorem galileanCross_smul_left (c : ℝ) (X Y : Fin 3 → ℝ) :
    galileanCross (c • X) Y = c • galileanCross X Y := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases h : X 0 = 0 ∧ Y 0 = 0
    · have hcX : (c • X) 0 = 0 := by simp [h.1]
      rw [galileanCross_of_isotropic hcX h.2, galileanCross_of_isotropic h.1 h.2, vec3_smul]
      ext i
      (fin_cases i <;> simp); ring
    · have h₁ : X 0 ≠ 0 ∨ Y 0 ≠ 0 := by
        by_contra hc'
        push Not at hc'
        exact h hc'
      have h₂ : (c • X) 0 ≠ 0 ∨ Y 0 ≠ 0 :=
        h₁.imp (fun hX ↦ by simp [hc, hX]) id
      rw [galileanCross_of_or_ne_zero h₂, galileanCross_of_or_ne_zero h₁, vec3_smul]
      ext i
      fin_cases i <;> simp <;> ring

/-- Right scalar homogeneity of the Galilean cross product:
$X \times_{\mathbb{G}} (c Y) = c (X \times_{\mathbb{G}} Y)$ for all $c \in \mathbb{R}$. -/
theorem galileanCross_smul_right (c : ℝ) (X Y : Fin 3 → ℝ) :
    galileanCross X (c • Y) = c • galileanCross X Y := by
  rw [galileanCross_anticomm, galileanCross_smul_left, ← smul_neg, ← galileanCross_anticomm]

/-- Left negation rule for `PaperLib.GalileanSpace.galileanCross`. -/
@[simp, grind =]
lemma galileanCross_neg_left (X Y : Fin 3 → ℝ) :
    galileanCross (-X) Y = -galileanCross X Y := by
  simpa using galileanCross_smul_left (-1) X Y

/-- Right negation rule for `PaperLib.GalileanSpace.galileanCross`. -/
@[simp, grind =]
lemma galileanCross_neg_right (X Y : Fin 3 → ℝ) :
    galileanCross X (-Y) = -galileanCross X Y := by
  simpa using galileanCross_smul_right (-1) X Y

/-- Galilean cross product $e_1 \times_{\mathbb{G}} e_2 = e_3$. -/
lemma galileanCross_e₁_e₂ : galileanCross e₁ e₂ = e₃ := by
  rw [galileanCross_of_nonIsotropic_left isNonIsotropicVec_e₁]
  ext i
  fin_cases i <;> simp

/-- Galilean cross product $e_1 \times_{\mathbb{G}} e_3 = -e_2$. -/
lemma galileanCross_e₁_e₃ : galileanCross e₁ e₃ = -e₂ := by
  rw [galileanCross_of_nonIsotropic_left isNonIsotropicVec_e₁]
  ext i
  fin_cases i <;> simp

/-- Galilean cross product $e_2 \times_{\mathbb{G}} e_3 = e_1$. -/
lemma galileanCross_e₂_e₃ : galileanCross e₂ e₃ = e₁ := by
  rw [galileanCross_of_isotropic isIsotropicVec_e₂ isIsotropicVec_e₃]
  ext i
  fin_cases i <;> simp

/-- Explicit counterexample showing that `PaperLib.GalileanSpace.galileanCross` is not globally
additive in its first argument: $(e_1 + e_2) \times_{\mathbb{G}} e_3 = -e_2 \neq -e_2 + e_1 =
e_1 \times_{\mathbb{G}} e_3 + e_2 \times_{\mathbb{G}} e_3$. -/
theorem galileanCross_e₁_add_e₂_e₃_ne :
    galileanCross (e₁ + e₂) e₃ ≠ galileanCross e₁ e₃ + galileanCross e₂ e₃ := by
  have h1 : galileanCross (e₁ + e₂) e₃ = -e₂ := by
    rw [galileanCross_of_nonIsotropic_left (by simp)]
    ext i
    fin_cases i <;> simp
  rw [h1, galileanCross_e₁_e₃, galileanCross_e₂_e₃]
  intro hEq
  have h0 := congrFun hEq 0
  simp at h0

/-- Lagrange identity for the squared Galilean norm of the cross product of two isotropic vectors:
$\|X \times_{\mathbb{G}} Y\|_{\mathbb{G}}^2 =
\|X\|_{\mathbb{G}}^2 \, \|Y\|_{\mathbb{G}}^2 - \langle X, Y \rangle_{\mathbb{G}}^2$ whenever
$X_0 = 0$ and $Y_0 = 0$. -/
theorem galileanNorm_galileanCross_sq_of_isotropic {X Y : Fin 3 → ℝ}
    (hX : X 0 = 0) (hY : Y 0 = 0) :
    galileanNorm (galileanCross X Y) ^ 2 =
      galileanNorm X ^ 2 * galileanNorm Y ^ 2 - galileanInner X Y ^ 2 := by
  rw [galileanCross_of_isotropic hX hY, galileanNorm_sq, galileanNorm_sq, galileanNorm_sq,
    galileanInner_of_isotropic hX hX, galileanInner_of_isotropic hY hY,
    galileanInner_of_isotropic hX hY, galileanInner_self]
  by_cases hd : (vec3 (X 1 * Y 2 - X 2 * Y 1) 0 0) 0 = 0
  · rw [ite_eq_left hd]
    rw [vec3_zero] at hd
    simp only [vec3_one, vec3_two]
    nlinarith [hd]
  · rw [ite_eq_right hd, vec3_zero]
    ring

/-- Squared Galilean norm of the cross product of a non-isotropic vector $X$ ($X_0 \neq 0$) with
an isotropic vector $Y$ ($Y_0 = 0$):
$\|X \times_{\mathbb{G}} Y\|_{\mathbb{G}}^2 = \|X\|_{\mathbb{G}}^2 \, \|Y\|_{\mathbb{G}}^2$. -/
theorem galileanNorm_galileanCross_sq_of_nonIsotropic_of_isotropic {X Y : Fin 3 → ℝ}
    (hX : X 0 ≠ 0) (hY : Y 0 = 0) :
    galileanNorm (galileanCross X Y) ^ 2 = galileanNorm X ^ 2 * galileanNorm Y ^ 2 := by
  rw [galileanCross_of_nonIsotropic_left hX Y, galileanNorm_sq, galileanNorm_sq, galileanNorm_sq,
    galileanInner_vec3_isotropic, galileanInner_of_nonIsotropic_left hX X,
    galileanInner_of_isotropic hY hY, hY]
  ring

/-- Unconditional Galilean orthogonality of $X \times_{\mathbb{G}} Y$ to its first factor $X$:
$\langle X \times_{\mathbb{G}} Y, X \rangle_{\mathbb{G}} = 0$ for all $X, Y \in \mathbb{G}_3$. -/
@[simp, grind =]
theorem galileanInner_galileanCross_left (X Y : Fin 3 → ℝ) :
    galileanInner (galileanCross X Y) X = 0 := by
  by_cases h : X 0 = 0 ∧ Y 0 = 0
  · rw [galileanCross_of_isotropic h.1 h.2]
    by_cases hd : X 1 * Y 2 - X 2 * Y 1 = 0
    · rw [galileanInner_of_isotropic (by simp [hd]) h.1]
      simp
    · rw [galileanInner_of_nonIsotropic_left (by simp [hd]), h.1, mul_zero]
  · have h₁ : X 0 ≠ 0 ∨ Y 0 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h hc
    rw [galileanCross_of_or_ne_zero h₁]
    by_cases hX : X 0 = 0
    · rw [galileanInner_of_isotropic rfl hX]
      simp only [vec3_one, vec3_two, hX, zero_mul, sub_zero, zero_sub]
      ring
    · rw [galileanInner_of_nonIsotropic_right _ hX]
      simp

/-- Unconditional Galilean orthogonality of $X \times_{\mathbb{G}} Y$ to its second factor $Y$:
$\langle X \times_{\mathbb{G}} Y, Y \rangle_{\mathbb{G}} = 0$ for all $X, Y \in \mathbb{G}_3$. -/
@[simp, grind =]
theorem galileanInner_galileanCross_right (X Y : Fin 3 → ℝ) :
    galileanInner (galileanCross X Y) Y = 0 := by
  have h : galileanInner (-galileanCross Y X) Y = galileanInner (galileanCross (-Y) (-X)) (-Y) := by
    rw [galileanCross_neg_left, galileanCross_neg_right, neg_neg, ← galileanInner_neg_neg, neg_neg]
  rw [galileanCross_anticomm, h, galileanInner_galileanCross_left]

/-- Symmetric left-factor Galilean orthogonality
$\langle X, X \times_{\mathbb{G}} Y \rangle_{\mathbb{G}} = 0$. -/
@[simp, grind =]
lemma galileanInner_left_galileanCross (X Y : Fin 3 → ℝ) :
    galileanInner X (galileanCross X Y) = 0 := by
  rw [galileanInner_comm, galileanInner_galileanCross_left]

/-- Symmetric right-factor Galilean orthogonality
$\langle Y, X \times_{\mathbb{G}} Y \rangle_{\mathbb{G}} = 0$. -/
@[simp, grind =]
lemma galileanInner_right_galileanCross (X Y : Fin 3 → ℝ) :
    galileanInner Y (galileanCross X Y) = 0 := by
  rw [galileanInner_comm, galileanInner_galileanCross_right]

end GalileanCrossProduct

end PaperLib.GalileanSpace
