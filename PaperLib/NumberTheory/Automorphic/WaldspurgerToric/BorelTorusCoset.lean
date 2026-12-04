module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Borel-Torus Double-Coset Geometry and Principal Series Carriers

Upper-triangular Borel subgroup $B(F) \le \mathrm{GL}_2(F)$, regular-representation quadratic
torus embeddings $(F[\sqrt{d}])^\times \hookrightarrow \mathrm{GL}_2(F)$, exact nonsplit
Bruhat-Iwasawa factorization $g = b \cdot T_d(z)$, single-orbit flag equivalence
$E^\times / F^\times \xrightarrow{\sim} B(F) \backslash \mathrm{GL}_2(F)$, and the algebraic
principal series representation `Automorphic.PrincipalToric.PrincipalSeriesSpace` with its finite
toric-translate basis expansion.

## Main declarations

- `Automorphic.PrincipalToric.upperTriMat`, `Automorphic.PrincipalToric.upperTriGL2`,
  `Automorphic.PrincipalToric.upperBorelSubgroup`, `Automorphic.PrincipalToric.scalarCenterSubgroup`
- `Automorphic.PrincipalToric.toricMat`, `Automorphic.PrincipalToric.toricAlgHom`,
  `Automorphic.PrincipalToric.toricUnitHom`, `Automorphic.PrincipalToric.baseFieldUnitHom`
- `Automorphic.PrincipalToric.upperBorelSubgroup_inf_toricUnitHom_range`,
  `Automorphic.PrincipalToric.iwasawaTorusPart`, `Automorphic.PrincipalToric.iwasawaBorelPart`,
  `Automorphic.PrincipalToric.exists_borel_mul_toricUnitHom`,
  `Automorphic.PrincipalToric.borel_mul_toricUnitHom_eq_iff`
- `Automorphic.PrincipalToric.BorelCoset`, `Automorphic.PrincipalToric.ToricQuotient`,
  `Automorphic.PrincipalToric.toricCosetEquiv`
- `Automorphic.PrincipalToric.PrincipalSeriesSpace`,
  `Automorphic.PrincipalToric.FullPrincipalSeriesSpace`,
  `Automorphic.PrincipalToric.principalSeriesFiniteEquiv`,
  `Automorphic.PrincipalToric.unitBorelSection`,
  `Automorphic.PrincipalToric.principalSeries_eq_sum_toric_translates`
-/

@[expose] public noncomputable section

open Matrix Finset

namespace Automorphic.PrincipalToric

section BorelAndTorusGeometry

variable {F : Type*} [Field F]

/-- The $2 \times 2$ upper-triangular matrix $\begin{pmatrix} a & u \\ 0 & b \end{pmatrix}$ over a
field $F$. -/
def upperTriMat (a b u : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![a, u], ![0, b]]

/-- Top-left entry of `Automorphic.PrincipalToric.upperTriMat`. -/
@[simp]
lemma upperTriMat_zero_zero (a b u : F) : upperTriMat a b u 0 0 = a := rfl

/-- Top-right entry of `Automorphic.PrincipalToric.upperTriMat`. -/
@[simp]
lemma upperTriMat_zero_one (a b u : F) : upperTriMat a b u 0 1 = u := rfl

/-- Bottom-left entry of `Automorphic.PrincipalToric.upperTriMat`. -/
@[simp]
lemma upperTriMat_one_zero (a b u : F) : upperTriMat a b u 1 0 = 0 := rfl

/-- Bottom-right entry of `Automorphic.PrincipalToric.upperTriMat`. -/
@[simp]
lemma upperTriMat_one_one (a b u : F) : upperTriMat a b u 1 1 = b := rfl

private lemma upperTriMat_mul (a₁ b₁ u₁ a₂ b₂ u₂ : F) :
    upperTriMat a₁ b₁ u₁ * upperTriMat a₂ b₂ u₂ =
      upperTriMat (a₁ * a₂) (b₁ * b₂) (a₁ * u₂ + u₁ * b₂) := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma upperTriMat_one : upperTriMat (1 : F) 1 0 = 1 := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals rfl

/-- Invertible upper-triangular element $\begin{pmatrix} a & u \\ 0 & b \end{pmatrix} \in
\mathrm{GL}_2(F)$ attached to diagonal units $a, b \in F^\times$ and unipotent coordinate
$u \in F$. -/
def upperTriGL2 (a b : Fˣ) (u : F) : GL (Fin 2) F where
  val := upperTriMat (a : F) (b : F) u
  inv := upperTriMat ((a⁻¹ : Fˣ) : F) ((b⁻¹ : Fˣ) : F) (-(((a⁻¹ : Fˣ) : F) * u * ((b⁻¹ : Fˣ) : F)))
  val_inv := by
    rw [upperTriMat_mul]
    have ha : (a : F) * ((a⁻¹ : Fˣ) : F) = 1 := Units.mul_inv a
    have hb : (b : F) * ((b⁻¹ : Fˣ) : F) = 1 := Units.mul_inv b
    have hu : (a : F) * -(((a⁻¹ : Fˣ) : F) * u * ((b⁻¹ : Fˣ) : F)) + u * ((b⁻¹ : Fˣ) : F) = 0 := by
      calc
        (a : F) * -(((a⁻¹ : Fˣ) : F) * u * ((b⁻¹ : Fˣ) : F)) + u * ((b⁻¹ : Fˣ) : F)
            = -(((a : F) * ((a⁻¹ : Fˣ) : F)) * (u * ((b⁻¹ : Fˣ) : F))) +
                u * ((b⁻¹ : Fˣ) : F) := by ring
        _ = 0 := by rw [ha, one_mul, neg_add_cancel]
    rw [ha, hb, hu, upperTriMat_one]
  inv_val := by
    rw [upperTriMat_mul]
    have ha : ((a⁻¹ : Fˣ) : F) * (a : F) = 1 := Units.inv_mul a
    have hb : ((b⁻¹ : Fˣ) : F) * (b : F) = 1 := Units.inv_mul b
    have hu : ((a⁻¹ : Fˣ) : F) * u + -(((a⁻¹ : Fˣ) : F) * u * ((b⁻¹ : Fˣ) : F)) * (b : F) = 0 := by
      calc
        ((a⁻¹ : Fˣ) : F) * u + -(((a⁻¹ : Fˣ) : F) * u * ((b⁻¹ : Fˣ) : F)) * (b : F)
            = ((a⁻¹ : Fˣ) : F) * u -
                (((a⁻¹ : Fˣ) : F) * u) * (((b⁻¹ : Fˣ) : F) * (b : F)) := by ring
        _ = 0 := by rw [hb, mul_one, sub_self]
    rw [ha, hb, hu, upperTriMat_one]

/-- Multiplication law for `Automorphic.PrincipalToric.upperTriGL2`. -/
lemma upperTriGL2_mul (a₁ b₁ : Fˣ) (u₁ : F) (a₂ b₂ : Fˣ) (u₂ : F) :
    upperTriGL2 a₁ b₁ u₁ * upperTriGL2 a₂ b₂ u₂ =
      upperTriGL2 (a₁ * a₂) (b₁ * b₂) ((a₁ : F) * u₂ + u₁ * (b₂ : F)) := by
  ext i j
  change (upperTriMat (a₁ : F) (b₁ : F) u₁ * upperTriMat (a₂ : F) (b₂ : F) u₂) i j = _
  rw [upperTriMat_mul]
  rfl

/-- Scalar matrix in $\mathrm{GL}_2(F)$ realized as `upperTriGL2 c c 0`. -/
lemma upperTriGL2_scalar (c : Fˣ) :
    upperTriGL2 c c 0 = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp [upperTriGL2]

variable (F) in
/-- Standard upper-triangular Borel subgroup $B(F) = \{g \in \mathrm{GL}_2(F) \mid g_{10} = 0\}$. -/
def upperBorelSubgroup : Subgroup (GL (Fin 2) F) where
  carrier := {g : GL (Fin 2) F | g 1 0 = 0}
  one_mem' := rfl
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change (g₁.val * g₂.val) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change g₁ 1 0 * g₂ 0 0 + g₁ 1 1 * g₂ 1 0 = 0
    rw [hg₁, hg₂, zero_mul, mul_zero, add_zero]
  inv_mem' {g} hg := by
    have hmul : (g.val * (g⁻¹).val) 1 0 = (1 : Matrix (Fin 2) (Fin 2) F) 1 0 := by
      rw [Units.mul_inv]
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hmul
    change g 1 0 * (g⁻¹) 0 0 + g 1 1 * (g⁻¹) 1 0 = 0 at hmul
    rw [hg, zero_mul, zero_add] at hmul
    have hdet : g.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
    rw [Matrix.det_fin_two] at hdet
    change g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 at hdet
    rw [hg, mul_zero, sub_zero] at hdet
    exact (mul_eq_zero.mp hmul).resolve_left (right_ne_zero_of_mul hdet)

/-- Membership criterion for `Automorphic.PrincipalToric.upperBorelSubgroup`. -/
lemma mem_upperBorelSubgroup_iff (g : GL (Fin 2) F) :
    g ∈ upperBorelSubgroup F ↔ g 1 0 = 0 := Iff.rfl

/-- Every `upperTriGL2 a b u` belongs to `upperBorelSubgroup F`. -/
lemma upperTriGL2_mem_upperBorelSubgroup (a b : Fˣ) (u : F) :
    upperTriGL2 a b u ∈ upperBorelSubgroup F := rfl

/-- Decomposition of an element of `upperBorelSubgroup F` as `upperTriGL2 a b u`. -/
lemma eq_upperTriGL2_of_mem_upperBorelSubgroup {g : GL (Fin 2) F}
    (hg : g ∈ upperBorelSubgroup F) :
    ∃ (a b : Fˣ) (u : F),
      (a : F) = g 0 0 ∧ (b : F) = g 1 1 ∧ u = g 0 1 ∧ g = upperTriGL2 a b u := by
  have hg10 : g 1 0 = 0 := (mem_upperBorelSubgroup_iff g).mp hg
  have hdet : g.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_fin_two] at hdet
  change g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 at hdet
  rw [hg10, mul_zero, sub_zero] at hdet
  refine ⟨Units.mk0 (g 0 0) (left_ne_zero_of_mul hdet),
    Units.mk0 (g 1 1) (right_ne_zero_of_mul hdet), g 0 1, rfl, rfl, rfl, ?_⟩
  ext i j
  fin_cases i
  · fin_cases j
    all_goals rfl
  · fin_cases j
    · exact hg10
    · rfl

variable (F) in
/-- Scalar center subgroup $Z(F) = \{c I_2 \mid c \in F^\times\} \le \mathrm{GL}_2(F)$. -/
def scalarCenterSubgroup : Subgroup (GL (Fin 2) F) :=
  (Matrix.GeneralLinearGroup.scalar (Fin 2)).range

/-- Regular-representation $2 \times 2$ matrix $\begin{pmatrix} x & d y \\ y & x \end{pmatrix}$ of
$x + y \omega \in F[\omega]/(\omega^2 - d)$. -/
def toricMat (d x y : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![x, d * y], ![y, x]]

/-- Top-left entry of `Automorphic.PrincipalToric.toricMat`. -/
@[simp]
lemma toricMat_zero_zero (d x y : F) : toricMat d x y 0 0 = x := rfl

/-- Top-right entry of `Automorphic.PrincipalToric.toricMat`. -/
@[simp]
lemma toricMat_zero_one (d x y : F) : toricMat d x y 0 1 = d * y := rfl

/-- Bottom-left entry of `Automorphic.PrincipalToric.toricMat`. -/
@[simp]
lemma toricMat_one_zero (d x y : F) : toricMat d x y 1 0 = y := rfl

/-- Bottom-right entry of `Automorphic.PrincipalToric.toricMat`. -/
@[simp]
lemma toricMat_one_one (d x y : F) : toricMat d x y 1 1 = x := rfl

/-- Regular-representation $F$-algebra embedding $F[\sqrt{d}] \hookrightarrow \mathrm{M}_2(F)$
sending $\langle x, y \rangle \mapsto \begin{pmatrix} x & d y \\ y & x \end{pmatrix}$. -/
def toricAlgHom (d : F) : QuadraticAlgebra F d 0 →ₐ[F] Matrix (Fin 2) (Fin 2) F where
  toFun z := toricMat d z.re z.im
  map_one' := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · exact mul_zero d
    · fin_cases j
      all_goals rfl
  map_mul' z₁ z₂ := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring
  map_zero' := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · exact mul_zero d
    · fin_cases j
      all_goals rfl
  map_add' z₁ z₂ := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [mul_add]
  commutes' c := by
    ext i j
    fin_cases i
    · fin_cases j
      · change (algebraMap F (QuadraticAlgebra F d 0) c).re = c
        simp
      · change d * (algebraMap F (QuadraticAlgebra F d 0) c).im = 0
        simp
    · fin_cases j
      · change (algebraMap F (QuadraticAlgebra F d 0) c).im = 0
        simp
      · change (algebraMap F (QuadraticAlgebra F d 0) c).re = c
        simp

/-- Determinant of `toricAlgHom d z` equals the quadratic norm $x^2 - d y^2$. -/
lemma det_toricAlgHom (d : F) (z : QuadraticAlgebra F d 0) :
    (toricAlgHom d z).det = QuadraticAlgebra.norm z := by
  rw [Matrix.det_fin_two, QuadraticAlgebra.norm_def]
  change z.re * z.re - d * z.im * z.im = z.re * z.re + 0 * z.re * z.im - d * z.im * z.im
  ring

/-- Injectivity of `Automorphic.PrincipalToric.toricAlgHom` for any $d \in F$. -/
theorem toricAlgHom_injective (d : F) : Function.Injective (toricAlgHom d) := by
  intro z₁ z₂ h
  exact QuadraticAlgebra.ext (congr_fun (congr_fun h 0) 0) (congr_fun (congr_fun h 1) 0)

/-- Canonical torus embedding $(F[\sqrt{d}])^\times \to \mathrm{GL}_2(F)$ sending a unit
$z = \langle x, y \rangle$ to $\begin{pmatrix} x & d y \\ y & x \end{pmatrix}$ with explicit
inverse `toricAlgHom d (↑(z⁻¹))`. -/
def toricUnitHom (d : F) : (QuadraticAlgebra F d 0)ˣ →* GL (Fin 2) F :=
  Units.map (toricAlgHom d).toMonoidHom

/-- Underlying matrix of `(toricUnitHom d z)⁻¹` in terms of `z⁻¹`. -/
lemma coe_inv_toricUnitHom (d : F) (z : (QuadraticAlgebra F d 0)ˣ) :
    (((toricUnitHom d z)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      toricMat d ((z⁻¹ : (QuadraticAlgebra F d 0)ˣ) : QuadraticAlgebra F d 0).re
        ((z⁻¹ : (QuadraticAlgebra F d 0)ˣ) : QuadraticAlgebra F d 0).im := rfl

/-- Canonical base-field unit inclusion $F^\times \hookrightarrow (F[\sqrt{d}])^\times$. -/
def baseFieldUnitHom (d : F) : Fˣ →* (QuadraticAlgebra F d 0)ˣ :=
  Units.map (algebraMap F (QuadraticAlgebra F d 0)).toMonoidHom

/-- Compatibility of `toricUnitHom` and `baseFieldUnitHom` with scalar matrices in
$\mathrm{GL}_2(F)$. -/
lemma toricUnitHom_baseFieldUnitHom (d : F) (c : Fˣ) :
    toricUnitHom d (baseFieldUnitHom d c) = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp [toricUnitHom, baseFieldUnitHom, toricAlgHom]

/-- Injectivity of `Automorphic.PrincipalToric.toricUnitHom` for every $d \in F$. -/
theorem toricUnitHom_injective (d : F) : Function.Injective (toricUnitHom d) := by
  intro z₁ z₂ h
  exact Units.ext (toricAlgHom_injective d (congr_arg Units.val h))

/-- Exact intersection identity $B(F) \cap T_d(F) = Z(F)$ inside $\mathrm{GL}_2(F)$. -/
theorem upperBorelSubgroup_inf_toricUnitHom_range (d : F) :
    upperBorelSubgroup F ⊓ (toricUnitHom d).range = scalarCenterSubgroup F := by
  ext g
  constructor
  · rintro ⟨hgB, z, rfl⟩
    have him : (z : QuadraticAlgebra F d 0).im = 0 := hgB
    have hnorm : IsUnit (QuadraticAlgebra.norm (z : QuadraticAlgebra F d 0)) :=
      (QuadraticAlgebra.isUnit_iff_norm_isUnit).mp z.isUnit
    rw [QuadraticAlgebra.norm_def, him] at hnorm
    have hre_sq : IsUnit ((z : QuadraticAlgebra F d 0).re * (z : QuadraticAlgebra F d 0).re) := by
      simpa using hnorm
    let c : Fˣ := Units.mk0 (z : QuadraticAlgebra F d 0).re (left_ne_zero_of_mul hre_sq.ne_zero)
    have hz : z = baseFieldUnitHom d c := Units.ext (QuadraticAlgebra.ext rfl him)
    rw [hz, toricUnitHom_baseFieldUnitHom]
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    refine ⟨?_, baseFieldUnitHom d c, toricUnitHom_baseFieldUnitHom d c⟩
    rw [← upperTriGL2_scalar]
    exact upperTriGL2_mem_upperBorelSubgroup c c 0

/-- Anisotropic norm non-vanishing: when $d$ is not a square in $F$, $x^2 - d y^2 = 0$ holds if and
only if $x = 0$ and $y = 0$. -/
lemma sq_sub_mul_sq_eq_zero_iff {d : F} (hd : ¬ IsSquare d) (x y : F) :
    x ^ 2 - d * y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    by_cases hy : y = 0
    · have hx : x ^ 2 = 0 := by
        calc
          x ^ 2 = x ^ 2 - d * 0 ^ 2 := by ring
          _ = x ^ 2 - d * y ^ 2 := by rw [hy]
          _ = 0 := h
      exact ⟨sq_eq_zero_iff.mp hx, hy⟩
    · exfalso
      apply hd
      refine ⟨x / y, ?_⟩
      calc
        d = (d * y ^ 2) / y ^ 2 := (mul_div_cancel_right₀ d (pow_ne_zero 2 hy)).symm
        _ = x ^ 2 / y ^ 2 := by rw [sub_eq_zero.mp h]
        _ = (x / y) * (x / y) := by ring
  · rintro ⟨rfl, rfl⟩
    ring

private lemma bottom_row_norm_ne_zero {d : F} (hd : ¬ IsSquare d) (g : GL (Fin 2) F) :
    g 1 1 ^ 2 - d * g 1 0 ^ 2 ≠ 0 := by
  intro hnorm
  rcases (sq_sub_mul_sq_eq_zero_iff hd (g 1 1) (g 1 0)).mp hnorm with ⟨h11, h10⟩
  have hdet : g.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_fin_two] at hdet
  change g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 at hdet
  rw [h11, h10, mul_zero, mul_zero, sub_self] at hdet
  exact hdet rfl

/-- Bottom-row quadratic torus factor $\langle g_{11}, g_{10} \rangle \in (F[\sqrt{d}])^\times$ of
an arbitrary $g \in \mathrm{GL}_2(F)$ when $d$ is nonsquare in $F$. -/
def iwasawaTorusPart {d : F} (hd : ¬ IsSquare d) (g : GL (Fin 2) F) :
    (QuadraticAlgebra F d 0)ˣ where
  val := ⟨g 1 1, g 1 0⟩
  inv := ⟨g 1 1 / (g 1 1 ^ 2 - d * g 1 0 ^ 2), -(g 1 0 / (g 1 1 ^ 2 - d * g 1 0 ^ 2))⟩
  val_inv := by
    have hN : g 1 1 ^ 2 - d * g 1 0 ^ 2 ≠ 0 := bottom_row_norm_ne_zero hd g
    apply QuadraticAlgebra.ext
    · change g 1 1 * (g 1 1 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) +
        d * g 1 0 * -(g 1 0 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) = 1
      calc
        g 1 1 * (g 1 1 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) +
            d * g 1 0 * -(g 1 0 / (g 1 1 ^ 2 - d * g 1 0 ^ 2))
            = (g 1 1 ^ 2 - d * g 1 0 ^ 2) / (g 1 1 ^ 2 - d * g 1 0 ^ 2) := by ring
        _ = 1 := div_self hN
    · change g 1 1 * -(g 1 0 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) +
        g 1 0 * (g 1 1 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) +
        0 * g 1 0 * -(g 1 0 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) = 0
      ring
  inv_val := by
    have hN : g 1 1 ^ 2 - d * g 1 0 ^ 2 ≠ 0 := bottom_row_norm_ne_zero hd g
    apply QuadraticAlgebra.ext
    · change (g 1 1 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) * g 1 1 +
        d * -(g 1 0 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) * g 1 0 = 1
      calc
        (g 1 1 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) * g 1 1 +
            d * -(g 1 0 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) * g 1 0
            = (g 1 1 ^ 2 - d * g 1 0 ^ 2) / (g 1 1 ^ 2 - d * g 1 0 ^ 2) := by ring
        _ = 1 := div_self hN
    · change (g 1 1 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) * g 1 0 +
        -(g 1 0 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) * g 1 1 +
        0 * -(g 1 0 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) * g 1 0 = 0
      ring

/-- Normalized upper-triangular Borel factor $g \cdot T_d(z_g)^{-1} \in B(F)$ in the nonsplit
Bruhat-Iwasawa decomposition. -/
def iwasawaBorelPart {d : F} (hd : ¬ IsSquare d) (g : GL (Fin 2) F) : GL (Fin 2) F :=
  g * (toricUnitHom d (iwasawaTorusPart hd g))⁻¹

/-- The factor `iwasawaBorelPart hd g` lies in `upperBorelSubgroup F` and has bottom-right entry
equal to $1$. -/
lemma iwasawaBorelPart_mem_and_one_one {d : F} (hd : ¬ IsSquare d) (g : GL (Fin 2) F) :
    iwasawaBorelPart hd g ∈ upperBorelSubgroup F ∧ iwasawaBorelPart hd g 1 1 = 1 := by
  have hN : g 1 1 ^ 2 - d * g 1 0 ^ 2 ≠ 0 := bottom_row_norm_ne_zero hd g
  constructor
  · rw [mem_upperBorelSubgroup_iff]
    change (g.val * ((toricUnitHom d (iwasawaTorusPart hd g))⁻¹).val) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, coe_inv_toricUnitHom]
    change g 1 0 * (g 1 1 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) +
      g 1 1 * -(g 1 0 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) = 0
    ring
  · change (g.val * ((toricUnitHom d (iwasawaTorusPart hd g))⁻¹).val) 1 1 = 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, coe_inv_toricUnitHom]
    change g 1 0 * (d * -(g 1 0 / (g 1 1 ^ 2 - d * g 1 0 ^ 2))) +
      g 1 1 * (g 1 1 / (g 1 1 ^ 2 - d * g 1 0 ^ 2)) = 1
    calc
      g 1 0 * (d * -(g 1 0 / (g 1 1 ^ 2 - d * g 1 0 ^ 2))) +
          g 1 1 * (g 1 1 / (g 1 1 ^ 2 - d * g 1 0 ^ 2))
          = (g 1 1 ^ 2 - d * g 1 0 ^ 2) / (g 1 1 ^ 2 - d * g 1 0 ^ 2) := by ring
      _ = 1 := div_self hN

/-- **Nonsplit Bruhat-Iwasawa Factorization**: when $d \in F$ is not a square, every
$g \in \mathrm{GL}_2(F)$ factors as $g = b \cdot T_d(z)$ with $b \in B(F)$ and
$z \in (F[\sqrt{d}])^\times$. -/
theorem exists_borel_mul_toricUnitHom {d : F} (hd : ¬ IsSquare d) (g : GL (Fin 2) F) :
    ∃ b ∈ upperBorelSubgroup F, ∃ z : (QuadraticAlgebra F d 0)ˣ,
      g = b * toricUnitHom d z :=
  ⟨iwasawaBorelPart hd g, (iwasawaBorelPart_mem_and_one_one hd g).1,
    iwasawaTorusPart hd g, by simp [iwasawaBorelPart]⟩

/-- **Uniqueness up to $F^\times$ of Borel-Torus Factorizations**: for any $d \in F$,
$b_1, b_2 \in B(F)$, and $z_1, z_2 \in (F[\sqrt{d}])^\times$, one has
$b_1 T_d(z_1) = b_2 T_d(z_2)$ if and only if $(b_2, z_2) = (b_1 (c I_2)^{-1}, c z_1)$ for some
$c \in F^\times$. -/
theorem borel_mul_toricUnitHom_eq_iff (d : F)
    {b₁ b₂ : GL (Fin 2) F} (hb₁ : b₁ ∈ upperBorelSubgroup F) (hb₂ : b₂ ∈ upperBorelSubgroup F)
    (z₁ z₂ : (QuadraticAlgebra F d 0)ˣ) :
    b₁ * toricUnitHom d z₁ = b₂ * toricUnitHom d z₂ ↔
      ∃ c : Fˣ,
        b₂ = b₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ ∧
        z₂ = baseFieldUnitHom d c * z₁ := by
  constructor
  · intro h
    have heq : b₂⁻¹ * b₁ = toricUnitHom d (z₂ * z₁⁻¹) := by
      rw [map_mul, map_inv]
      calc
        b₂⁻¹ * b₁ = b₂⁻¹ * (b₁ * toricUnitHom d z₁) * (toricUnitHom d z₁)⁻¹ := by group
        _ = b₂⁻¹ * (b₂ * toricUnitHom d z₂) * (toricUnitHom d z₁)⁻¹ := by rw [h]
        _ = toricUnitHom d z₂ * (toricUnitHom d z₁)⁻¹ := by group
    have hmem : b₂⁻¹ * b₁ ∈ upperBorelSubgroup F ⊓ (toricUnitHom d).range :=
      ⟨(upperBorelSubgroup F).mul_mem ((upperBorelSubgroup F).inv_mem hb₂) hb₁,
        z₂ * z₁⁻¹, heq.symm⟩
    rw [upperBorelSubgroup_inf_toricUnitHom_range] at hmem
    rcases hmem with ⟨c, hc⟩
    refine ⟨c, ?_, ?_⟩
    · calc
        b₂ = b₁ * (b₂⁻¹ * b₁)⁻¹ := by group
        _ = b₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ := by rw [hc]
    · have htor : toricUnitHom d (z₂ * z₁⁻¹) = toricUnitHom d (baseFieldUnitHom d c) := by
        rw [← heq, ← hc, toricUnitHom_baseFieldUnitHom]
      have hz := toricUnitHom_injective d htor
      calc
        z₂ = (z₂ * z₁⁻¹) * z₁ := by group
        _ = baseFieldUnitHom d c * z₁ := by rw [hz]
  · rintro ⟨c, rfl, rfl⟩
    rw [map_mul, toricUnitHom_baseFieldUnitHom]
    group

variable (F) in
/-- Right-coset equivalence relation $g_1 \sim g_2 \iff \exists b \in B(F),\, g_1 = b g_2$ on
$\mathrm{GL}_2(F)$. -/
def borelRightSetoid : Setoid (GL (Fin 2) F) where
  r g₁ g₂ := ∃ b ∈ upperBorelSubgroup F, g₁ = b * g₂
  iseqv := {
    refl := fun g ↦ ⟨1, (upperBorelSubgroup F).one_mem, (one_mul g).symm⟩
    symm := by
      rintro g₁ g₂ ⟨b, hb, rfl⟩
      exact ⟨b⁻¹, (upperBorelSubgroup F).inv_mem hb, by group⟩
    trans := by
      rintro g₁ g₂ g₃ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
      exact ⟨b₁ * b₂, (upperBorelSubgroup F).mul_mem hb₁ hb₂, (mul_assoc b₁ b₂ g₃).symm⟩
  }

variable (F) in
/-- Right-coset flag space $B(F) \backslash \mathrm{GL}_2(F) \cong \mathbb{P}^1(F)$. -/
abbrev BorelCoset : Type _ :=
  Quotient (borelRightSetoid F)

/-- Canonical right-coset projection $\mathrm{GL}_2(F) \twoheadrightarrow
B(F) \backslash \mathrm{GL}_2(F)$. -/
def borelCosetMk (g : GL (Fin 2) F) : BorelCoset F :=
  Quotient.mk (borelRightSetoid F) g

/-- Exact equality criterion for `borelCosetMk`. -/
lemma borelCosetMk_eq_iff (g₁ g₂ : GL (Fin 2) F) :
    borelCosetMk g₁ = borelCosetMk g₂ ↔
      ∃ b ∈ upperBorelSubgroup F, g₁ = b * g₂ :=
  Quotient.eq

/-- Right-multiplication permutation of $g_0 \in \mathrm{GL}_2(F)$ on $B(F) \backslash
\mathrm{GL}_2(F)$. -/
def borelCosetEquiv (g₀ : GL (Fin 2) F) : BorelCoset F ≃ BorelCoset F where
  toFun := Quotient.lift (fun x ↦ borelCosetMk (x * g₀)) (by
    rintro x₁ x₂ ⟨b, hb, rfl⟩
    exact Quotient.sound ⟨b, hb, mul_assoc b x₂ g₀⟩)
  invFun := Quotient.lift (fun x ↦ borelCosetMk (x * g₀⁻¹)) (by
    rintro x₁ x₂ ⟨b, hb, rfl⟩
    exact Quotient.sound ⟨b, hb, mul_assoc b x₂ g₀⁻¹⟩)
  left_inv x := Quotient.inductionOn x fun g ↦ by
    change borelCosetMk (g * g₀ * g₀⁻¹) = borelCosetMk g
    rw [mul_inv_cancel_right]
  right_inv x := Quotient.inductionOn x fun g ↦ by
    change borelCosetMk (g * g₀⁻¹ * g₀) = borelCosetMk g
    rw [inv_mul_cancel_right]

/-- Action of `borelCosetEquiv` on coset representatives. -/
@[simp]
lemma borelCosetEquiv_mk (g₀ x : GL (Fin 2) F) :
    borelCosetEquiv g₀ (borelCosetMk x) = borelCosetMk (x * g₀) := rfl

variable (F) in
/-- Projective torus equivalence relation $z_1 \sim z_2 \iff \exists c \in F^\times,\, z_1 = c z_2$
on $(F[\sqrt{d}])^\times$. -/
def toricQuotSetoid (d : F) : Setoid (QuadraticAlgebra F d 0)ˣ where
  r z₁ z₂ := ∃ c : Fˣ, z₁ = baseFieldUnitHom d c * z₂
  iseqv := {
    refl := fun z ↦ ⟨1, by simp⟩
    symm := by
      rintro z₁ z₂ ⟨c, rfl⟩
      refine ⟨c⁻¹, ?_⟩
      rw [map_inv]
      group
    trans := by
      rintro z₁ z₂ z₃ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ * c₂, by rw [map_mul, mul_assoc]⟩
  }

variable (F) in
/-- Projective quadratic torus $E^\times / F^\times = (F[\sqrt{d}])^\times / F^\times$. -/
abbrev ToricQuotient (d : F) : Type _ :=
  Quotient (toricQuotSetoid F d)

/-- Canonical projection $(F[\sqrt{d}])^\times \twoheadrightarrow E^\times / F^\times$. -/
def toricQuotMk {d : F} (z : (QuadraticAlgebra F d 0)ˣ) : ToricQuotient F d :=
  Quotient.mk (toricQuotSetoid F d) z

/-- Equality criterion in `ToricQuotient F d`. -/
lemma toricQuotMk_eq_iff {d : F} (z₁ z₂ : (QuadraticAlgebra F d 0)ˣ) :
    toricQuotMk z₁ = toricQuotMk z₂ ↔ ∃ c : Fˣ, z₁ = baseFieldUnitHom d c * z₂ :=
  Quotient.eq

/-- Right-translation permutation of $z_0 \in E^\times$ on $E^\times / F^\times$. -/
def toricQuotMulRight {d : F} (z₀ : (QuadraticAlgebra F d 0)ˣ) :
    ToricQuotient F d ≃ ToricQuotient F d where
  toFun := Quotient.lift (fun z ↦ toricQuotMk (z * z₀)) (by
    rintro z₁ z₂ ⟨c, rfl⟩
    exact Quotient.sound ⟨c, mul_assoc (baseFieldUnitHom d c) z₂ z₀⟩)
  invFun := Quotient.lift (fun z ↦ toricQuotMk (z * z₀⁻¹)) (by
    rintro z₁ z₂ ⟨c, rfl⟩
    exact Quotient.sound ⟨c, mul_assoc (baseFieldUnitHom d c) z₂ z₀⁻¹⟩)
  left_inv q := Quotient.inductionOn q fun z ↦ by
    change toricQuotMk (z * z₀ * z₀⁻¹) = toricQuotMk z
    rw [mul_inv_cancel_right]
  right_inv q := Quotient.inductionOn q fun z ↦ by
    change toricQuotMk (z * z₀⁻¹ * z₀) = toricQuotMk z
    rw [inv_mul_cancel_right]

/-- Action of `toricQuotMulRight` on coset representatives. -/
@[simp]
lemma toricQuotMulRight_mk {d : F} (z₀ z : (QuadraticAlgebra F d 0)ˣ) :
    toricQuotMulRight z₀ (toricQuotMk z) = toricQuotMk (z * z₀) := rfl

/-- **Single-Orbit Toric Flag Equivalence**: when $d \in F$ is not a square, the torus orbit map
$z \mapsto B(F) T_d(z)$ induces an $E^\times$-equivariant bijection
$E^\times / F^\times \xrightarrow{\sim} B(F) \backslash \mathrm{GL}_2(F)$. -/
def toricCosetEquiv {d : F} (hd : ¬ IsSquare d) :
    ToricQuotient F d ≃ BorelCoset F where
  toFun := Quotient.lift (fun z ↦ borelCosetMk (toricUnitHom d z)) (by
    rintro z₁ z₂ ⟨c, rfl⟩
    apply (borelCosetMk_eq_iff _ _).mpr
    refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c, ?_, ?_⟩
    · rw [← upperTriGL2_scalar]
      exact upperTriGL2_mem_upperBorelSubgroup c c 0
    · rw [map_mul, toricUnitHom_baseFieldUnitHom])
  invFun := Quotient.lift (fun g ↦ toricQuotMk (iwasawaTorusPart hd g)) (by
    rintro g₁ g₂ ⟨b, hb, rfl⟩
    have hg₂ : g₂ = iwasawaBorelPart hd g₂ * toricUnitHom d (iwasawaTorusPart hd g₂) := by
      simp [iwasawaBorelPart]
    have hg₁ : b * g₂ = iwasawaBorelPart hd (b * g₂) *
        toricUnitHom d (iwasawaTorusPart hd (b * g₂)) := by
      simp [iwasawaBorelPart]
    have hfac : iwasawaBorelPart hd (b * g₂) * toricUnitHom d (iwasawaTorusPart hd (b * g₂)) =
        (b * iwasawaBorelPart hd g₂) * toricUnitHom d (iwasawaTorusPart hd g₂) := by
      rw [← hg₁, mul_assoc, ← hg₂]
    have hb_prod : b * iwasawaBorelPart hd g₂ ∈ upperBorelSubgroup F :=
      (upperBorelSubgroup F).mul_mem hb (iwasawaBorelPart_mem_and_one_one hd g₂).1
    rcases (borel_mul_toricUnitHom_eq_iff d
      (iwasawaBorelPart_mem_and_one_one hd (b * g₂)).1 hb_prod
      (iwasawaTorusPart hd (b * g₂)) (iwasawaTorusPart hd g₂)).mp hfac with ⟨c, _, hz⟩
    apply (toricQuotMk_eq_iff _ _).mpr
    refine ⟨c⁻¹, ?_⟩
    rw [hz, map_inv]
    group)
  left_inv q := Quotient.inductionOn q fun z ↦ by
    change toricQuotMk (iwasawaTorusPart hd (toricUnitHom d z)) = toricQuotMk z
    exact (toricQuotMk_eq_iff _ _).mpr ⟨1, by
      rw [map_one, one_mul]
      exact Units.ext rfl⟩
  right_inv x := Quotient.inductionOn x fun g ↦ by
    change borelCosetMk (toricUnitHom d (iwasawaTorusPart hd g)) = borelCosetMk g
    exact (borelCosetMk_eq_iff _ _).mpr ⟨(iwasawaBorelPart hd g)⁻¹,
      (upperBorelSubgroup F).inv_mem (iwasawaBorelPart_mem_and_one_one hd g).1, by
        simp [iwasawaBorelPart]⟩

/-- Evaluation of `toricCosetEquiv` on `toricQuotMk z`. -/
@[simp]
lemma toricCosetEquiv_mk {d : F} (hd : ¬ IsSquare d) (z : (QuadraticAlgebra F d 0)ˣ) :
    toricCosetEquiv hd (toricQuotMk z) = borelCosetMk (toricUnitHom d z) := rfl

end BorelAndTorusGeometry

section PrincipalSeriesAndMultiplicityOne

variable {F C : Type*} [Field F] [Field C]

variable (F C) in
/-- Algebraic principal series representation $\mathrm{Ind}_{B(F)}^{\mathrm{GL}_2(F)}(\mu_1, \mu_2)$
over an arbitrary field $F$ with coefficients in a field $C$: functions $f : \mathrm{GL}_2(F) \to C$
satisfying left Borel covariance whose support on right cosets $B(F) \backslash \mathrm{GL}_2(F)$ is
finite. -/
structure PrincipalSeriesSpace (μ₁ μ₂ : Fˣ →* Cˣ) where
  /-- Underlying function on $\mathrm{GL}_2(F)$. -/
  toFun : GL (Fin 2) F → C
  /-- Left covariance under the upper-triangular Borel subgroup $B(F)$. -/
  borel_covariant' : ∀ (a b : Fˣ) (u : F) (g : GL (Fin 2) F),
    toFun (upperTriGL2 a b u * g) = (μ₁ a : C) * (μ₂ b : C) * toFun g
  /-- Finiteness of support in the right-coset space $B(F) \backslash \mathrm{GL}_2(F)$. -/
  finite_cosetSupport' :
    {x : BorelCoset F | ∃ g : GL (Fin 2) F, borelCosetMk g = x ∧ toFun g ≠ 0}.Finite

/-- Function extensionality for `PrincipalSeriesSpace`. -/
lemma PrincipalSeriesSpace.ext {μ₁ μ₂ : Fˣ →* Cˣ}
    {f₁ f₂ : PrincipalSeriesSpace F C μ₁ μ₂} (h : ∀ g, f₁.toFun g = f₂.toFun g) :
    f₁ = f₂ := by
  cases f₁
  cases f₂
  congr
  exact funext h

section PrincipalSeriesInstances

variable (μ₁ μ₂ : Fˣ →* Cˣ)

instance : Zero (PrincipalSeriesSpace F C μ₁ μ₂) where
  zero := ⟨0, fun _ _ _ _ ↦ by simp,
    Set.Finite.subset Set.finite_empty fun _ ⟨_, _, hg⟩ ↦ False.elim (hg rfl)⟩

instance : Add (PrincipalSeriesSpace F C μ₁ μ₂) where
  add f₁ f₂ := ⟨f₁.toFun + f₂.toFun,
    fun a b u g ↦ by
      change f₁.toFun (upperTriGL2 a b u * g) + f₂.toFun (upperTriGL2 a b u * g) =
        (μ₁ a : C) * (μ₂ b : C) * (f₁.toFun g + f₂.toFun g)
      rw [f₁.borel_covariant', f₂.borel_covariant', mul_add],
    (f₁.finite_cosetSupport'.union f₂.finite_cosetSupport').subset (by
      rintro x ⟨g, rfl, hne⟩
      change f₁.toFun g + f₂.toFun g ≠ 0 at hne
      by_cases h₁ : f₁.toFun g = 0
      · exact Or.inr ⟨g, rfl, fun h₂ ↦ hne (by rw [h₁, h₂, add_zero])⟩
      · exact Or.inl ⟨g, rfl, h₁⟩)⟩

instance : Neg (PrincipalSeriesSpace F C μ₁ μ₂) where
  neg f := ⟨-f.toFun,
    fun a b u g ↦ by
      change -f.toFun (upperTriGL2 a b u * g) = (μ₁ a : C) * (μ₂ b : C) * (-f.toFun g)
      rw [f.borel_covariant', mul_neg],
    f.finite_cosetSupport'.subset fun _ ⟨g, hgx, hne⟩ ↦ ⟨g, hgx, neg_ne_zero.mp hne⟩⟩

instance : Sub (PrincipalSeriesSpace F C μ₁ μ₂) where
  sub f₁ f₂ := ⟨f₁.toFun - f₂.toFun,
    fun a b u g ↦ by
      change f₁.toFun (upperTriGL2 a b u * g) - f₂.toFun (upperTriGL2 a b u * g) =
        (μ₁ a : C) * (μ₂ b : C) * (f₁.toFun g - f₂.toFun g)
      rw [f₁.borel_covariant', f₂.borel_covariant', mul_sub],
    (f₁.finite_cosetSupport'.union f₂.finite_cosetSupport').subset (by
      rintro x ⟨g, rfl, hne⟩
      change f₁.toFun g - f₂.toFun g ≠ 0 at hne
      by_cases h₁ : f₁.toFun g = 0
      · exact Or.inr ⟨g, rfl, fun h₂ ↦ hne (by rw [h₁, h₂, sub_self])⟩
      · exact Or.inl ⟨g, rfl, h₁⟩)⟩

instance : SMul C (PrincipalSeriesSpace F C μ₁ μ₂) where
  smul r f := ⟨r • f.toFun,
    fun a b u g ↦ by
      change r * f.toFun (upperTriGL2 a b u * g) = (μ₁ a : C) * (μ₂ b : C) * (r * f.toFun g)
      rw [f.borel_covariant']
      ring,
    f.finite_cosetSupport'.subset fun _ ⟨g, hgx, hne⟩ ↦ ⟨g, hgx, right_ne_zero_of_mul hne⟩⟩

instance : AddCommGroup (PrincipalSeriesSpace F C μ₁ μ₂) where
  add_assoc _ _ _ := PrincipalSeriesSpace.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := PrincipalSeriesSpace.ext fun _ ↦ zero_add _
  add_zero _ := PrincipalSeriesSpace.ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := PrincipalSeriesSpace.ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := PrincipalSeriesSpace.ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := PrincipalSeriesSpace.ext fun _ ↦ sub_eq_add_neg _ _

instance : Module C (PrincipalSeriesSpace F C μ₁ μ₂) where
  one_smul _ := PrincipalSeriesSpace.ext fun _ ↦ one_mul _
  mul_smul _ _ _ := PrincipalSeriesSpace.ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := PrincipalSeriesSpace.ext fun _ ↦ mul_zero _
  smul_add _ _ _ := PrincipalSeriesSpace.ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := PrincipalSeriesSpace.ext fun _ ↦ add_mul _ _ _
  zero_smul _ := PrincipalSeriesSpace.ext fun _ ↦ zero_mul _

instance : SMul (GL (Fin 2) F) (PrincipalSeriesSpace F C μ₁ μ₂) where
  smul g₀ f := ⟨fun x ↦ f.toFun (x * g₀),
    fun a b u g ↦ by rw [mul_assoc, f.borel_covariant'],
    (f.finite_cosetSupport'.image (borelCosetEquiv g₀⁻¹)).subset (by
      rintro x ⟨g, rfl, hne⟩
      refine ⟨borelCosetMk (g * g₀), ⟨g * g₀, rfl, hne⟩, ?_⟩
      change borelCosetMk (g * g₀ * g₀⁻¹) = borelCosetMk g
      rw [mul_inv_cancel_right])⟩

instance : DistribMulAction (GL (Fin 2) F) (PrincipalSeriesSpace F C μ₁ μ₂) where
  one_smul f := PrincipalSeriesSpace.ext fun x ↦ by
    change f.toFun (x * 1) = f.toFun x
    rw [mul_one]
  mul_smul g₁ g₂ f := PrincipalSeriesSpace.ext fun x ↦ by
    change f.toFun (x * (g₁ * g₂)) = f.toFun (x * g₁ * g₂)
    rw [mul_assoc]
  smul_zero _ := PrincipalSeriesSpace.ext fun _ ↦ rfl
  smul_add _ _ _ := PrincipalSeriesSpace.ext fun _ ↦ rfl

instance : SMulCommClass (GL (Fin 2) F) C (PrincipalSeriesSpace F C μ₁ μ₂) where
  smul_comm _ _ _ := PrincipalSeriesSpace.ext fun _ ↦ rfl

end PrincipalSeriesInstances

variable (F C) in
/-- Full (unrestricted-support) Borel-covariant $C$-submodule of $\mathrm{GL}_2(F) \to C$. -/
def FullPrincipalSeriesSpace (μ₁ μ₂ : Fˣ →* Cˣ) :
    Submodule C (GL (Fin 2) F → C) where
  carrier := {f | ∀ (a b : Fˣ) (u : F) (g : GL (Fin 2) F),
    f (upperTriGL2 a b u * g) = (μ₁ a : C) * (μ₂ b : C) * f g}
  add_mem' h₁ h₂ a b u g := by
    simp only [Pi.add_apply, h₁ a b u g, h₂ a b u g, mul_add]
  zero_mem' _ _ _ _ := by simp
  smul_mem' r _ h a b u g := by
    simp only [Pi.smul_apply, smul_eq_mul, h a b u g]
    ring

variable (F C) in
/-- Over a finite field $F$, `PrincipalSeriesSpace` is canonically $C$-linearly isomorphic to the
full Borel-covariant function space `FullPrincipalSeriesSpace`. -/
def principalSeriesFiniteEquiv [Finite F] (μ₁ μ₂ : Fˣ →* Cˣ) :
    PrincipalSeriesSpace F C μ₁ μ₂ ≃ₗ[C] FullPrincipalSeriesSpace F C μ₁ μ₂ where
  toFun f := ⟨f.toFun, f.borel_covariant'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f.1, f.2, by
    have _ : Finite (BorelCoset F) := Quotient.finite (borelRightSetoid F)
    exact Set.toFinite _⟩
  left_inv _ := PrincipalSeriesSpace.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

/-- Evaluation of zero in `PrincipalSeriesSpace`. -/
@[simp]
lemma PrincipalSeriesSpace.toFun_zero (μ₁ μ₂ : Fˣ →* Cˣ) (g : GL (Fin 2) F) :
    (0 : PrincipalSeriesSpace F C μ₁ μ₂).toFun g = 0 := rfl

/-- Evaluation of addition in `PrincipalSeriesSpace`. -/
@[simp]
lemma PrincipalSeriesSpace.toFun_add {μ₁ μ₂ : Fˣ →* Cˣ}
    (f₁ f₂ : PrincipalSeriesSpace F C μ₁ μ₂) (g : GL (Fin 2) F) :
    (f₁ + f₂).toFun g = f₁.toFun g + f₂.toFun g := rfl

/-- Evaluation of subtraction in `PrincipalSeriesSpace`. -/
@[simp]
lemma PrincipalSeriesSpace.toFun_sub {μ₁ μ₂ : Fˣ →* Cˣ}
    (f₁ f₂ : PrincipalSeriesSpace F C μ₁ μ₂) (g : GL (Fin 2) F) :
    (f₁ - f₂).toFun g = f₁.toFun g - f₂.toFun g := rfl

/-- Evaluation of scalar multiplication by $C$ in `PrincipalSeriesSpace`. -/
@[simp]
lemma PrincipalSeriesSpace.toFun_smul_field {μ₁ μ₂ : Fˣ →* Cˣ}
    (r : C) (f : PrincipalSeriesSpace F C μ₁ μ₂) (g : GL (Fin 2) F) :
    (r • f).toFun g = r * f.toFun g := rfl

/-- Evaluation of right $\mathrm{GL}_2(F)$-translation in `PrincipalSeriesSpace`. -/
@[simp]
lemma PrincipalSeriesSpace.toFun_smul_gl {μ₁ μ₂ : Fˣ →* Cˣ}
    (g₀ : GL (Fin 2) F) (f : PrincipalSeriesSpace F C μ₁ μ₂) (g : GL (Fin 2) F) :
    (g₀ • f).toFun g = f.toFun (g * g₀) := rfl

/-- Evaluation of a finite sum in `PrincipalSeriesSpace`. -/
lemma PrincipalSeriesSpace.toFun_sum {ι : Type*} {μ₁ μ₂ : Fˣ →* Cˣ}
    (s : Finset ι) (v : ι → PrincipalSeriesSpace F C μ₁ μ₂) (g : GL (Fin 2) F) :
    (∑ i ∈ s, v i).toFun g = ∑ i ∈ s, (v i).toFun g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PrincipalSeriesSpace.toFun_add, ih]

/-- Central character action on `PrincipalSeriesSpace`: a scalar matrix $c I_2$ acts by
$\mu_1(c) \mu_2(c)$. -/
lemma scalar_smul_principalSeries {μ₁ μ₂ : Fˣ →* Cˣ} (c : Fˣ)
    (f : PrincipalSeriesSpace F C μ₁ μ₂) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) c • f = ((μ₁ c * μ₂ c : Cˣ) : C) • f := by
  apply PrincipalSeriesSpace.ext
  intro g
  change f.toFun (g * Matrix.GeneralLinearGroup.scalar (Fin 2) c) =
    ((μ₁ c : C) * (μ₂ c : C)) * f.toFun g
  rw [← Matrix.GeneralLinearGroup.scalar_commute c g, ← upperTriGL2_scalar, f.borel_covariant']

/-- Both diagonal entries of an upper-triangular invertible matrix in $B(F)$ are nonzero. -/
lemma borel_diag_ne_zero {g : GL (Fin 2) F} (hg : g 1 0 = 0) :
    g 0 0 ≠ 0 ∧ g 1 1 ≠ 0 := by
  have hd := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_fin_two] at hd
  change g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 at hd
  rw [hg, mul_zero, sub_zero] at hd
  exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩

/-- Identity-coset indicator section in `PrincipalSeriesSpace F C μ₁ μ₂`, equal to
$\mu_1(g_{00})\mu_2(g_{11})$ on $B(F)$ and $0$ outside $B(F)$. -/
def unitBorelSection (μ₁ μ₂ : Fˣ →* Cˣ) : PrincipalSeriesSpace F C μ₁ μ₂ where
  toFun g := by
    classical
    exact if hg : g 1 0 = 0 then
      (μ₁ (Units.mk0 (g 0 0) (borel_diag_ne_zero hg).1) : C) *
        (μ₂ (Units.mk0 (g 1 1) (borel_diag_ne_zero hg).2) : C)
    else 0
  borel_covariant' a b u g := by
    classical
    have h10 : (upperTriGL2 a b u * g) 1 0 = (b : F) * g 1 0 := by
      change (upperTriMat (a : F) (b : F) u * g.val) 1 0 = (b : F) * g 1 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp
    by_cases hg : g 1 0 = 0
    · have hbg : (upperTriGL2 a b u * g) 1 0 = 0 := by rw [h10, hg, mul_zero]
      simp only [hg, hbg, ↓reduceDIte]
      have h00 : (upperTriGL2 a b u * g) 0 0 = (a : F) * g 0 0 := by
        change (upperTriMat (a : F) (b : F) u * g.val) 0 0 = (a : F) * g 0 0
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        change (a : F) * g 0 0 + u * g 1 0 = (a : F) * g 0 0
        rw [hg, mul_zero, add_zero]
      have h11 : (upperTriGL2 a b u * g) 1 1 = (b : F) * g 1 1 := by
        change (upperTriMat (a : F) (b : F) u * g.val) 1 1 = (b : F) * g 1 1
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp
      have hu00 : Units.mk0 ((upperTriGL2 a b u * g) 0 0) (borel_diag_ne_zero hbg).1 =
          a * Units.mk0 (g 0 0) (borel_diag_ne_zero hg).1 := Units.ext h00
      have hu11 : Units.mk0 ((upperTriGL2 a b u * g) 1 1) (borel_diag_ne_zero hbg).2 =
          b * Units.mk0 (g 1 1) (borel_diag_ne_zero hg).2 := Units.ext h11
      rw [hu00, hu11, map_mul, map_mul]
      simp only [Units.val_mul]
      ring
    · have hbg : (upperTriGL2 a b u * g) 1 0 ≠ 0 := by
        rw [h10]
        exact mul_ne_zero b.ne_zero hg
      simp only [hg, hbg, ↓reduceDIte, mul_zero]
  finite_cosetSupport' := by
    classical
    refine (Set.finite_singleton (borelCosetMk 1)).subset ?_
    rintro x ⟨g, rfl, hne⟩
    by_cases hg10 : g 1 0 = 0
    · exact Set.mem_singleton_iff.mpr ((borelCosetMk_eq_iff g 1).mpr ⟨g, hg10, (mul_one g).symm⟩)
    · simp only [hg10, ↓reduceDIte, ne_eq, not_true_eq_false] at hne

/-- Evaluation of `unitBorelSection` at the identity of $\mathrm{GL}_2(F)$. -/
lemma unitBorelSection_one (μ₁ μ₂ : Fˣ →* Cˣ) :
    (unitBorelSection μ₁ μ₂).toFun 1 = 1 := by
  classical
  unfold unitBorelSection
  dsimp only
  split_ifs with h10
  · have hu0 : Units.mk0 ((1 : GL (Fin 2) F) 0 0) one_ne_zero = 1 := Units.ext rfl
    have hu1 : Units.mk0 ((1 : GL (Fin 2) F) 1 1) one_ne_zero = 1 := Units.ext rfl
    rw [hu0, hu1, map_one, map_one, Units.val_one, mul_one]
  · exfalso
    exact h10 rfl

/-- Vanishing of `unitBorelSection` outside `upperBorelSubgroup F`. -/
lemma unitBorelSection_eq_zero_of_not_mem (μ₁ μ₂ : Fˣ →* Cˣ) {g : GL (Fin 2) F}
    (hg : g ∉ upperBorelSubgroup F) :
    (unitBorelSection μ₁ μ₂).toFun g = 0 := by
  classical
  unfold unitBorelSection
  dsimp only
  split_ifs with h10
  · exfalso
    exact hg h10
  · rfl

/-- Value of `unitBorelSection` on `upperTriGL2 a b u`. -/
lemma unitBorelSection_upperTriGL2 (μ₁ μ₂ : Fˣ →* Cˣ) (a b : Fˣ) (u : F) :
    (unitBorelSection μ₁ μ₂).toFun (upperTriGL2 a b u) = (μ₁ a : C) * (μ₂ b : C) := by
  have h := (unitBorelSection μ₁ μ₂).borel_covariant' a b u 1
  rwa [mul_one, unitBorelSection_one, mul_one] at h

/-- Finiteness of the projective-torus support of any element of `PrincipalSeriesSpace` when $d$ is
nonsquare in $F$. -/
lemma finite_toricSupport {d : F} (hd : ¬ IsSquare d) {μ₁ μ₂ : Fˣ →* Cˣ}
    (f : PrincipalSeriesSpace F C μ₁ μ₂) :
    {q : ToricQuotient F d | f.toFun (toricUnitHom d (Quotient.out q)) ≠ 0}.Finite := by
  refine (f.finite_cosetSupport'.preimage (toricCosetEquiv hd).injective.injOn).subset ?_
  intro q hq
  change ∃ g : GL (Fin 2) F, borelCosetMk g = toricCosetEquiv hd q ∧ f.toFun g ≠ 0
  refine ⟨toricUnitHom d (Quotient.out q), ?_, hq⟩
  have hq_out : toricQuotMk (Quotient.out q) = q := Quotient.out_eq q
  conv_rhs => rw [← hq_out]
  rw [toricCosetEquiv_mk]

/-- Finite basis expansion of any $f \in \mathrm{PrincipalSeriesSpace}\;F\;C\;\mu_1\;\mu_2$ into
$T_d$-translates of `unitBorelSection` when $d$ is nonsquare in $F$. -/
lemma principalSeries_eq_sum_toric_translates {d : F} (hd : ¬ IsSquare d)
    {μ₁ μ₂ : Fˣ →* Cˣ} (f : PrincipalSeriesSpace F C μ₁ μ₂) :
    f = ∑ q ∈ (finite_toricSupport hd f).toFinset,
      f.toFun (toricUnitHom d (Quotient.out q)) •
        ((toricUnitHom d (Quotient.out q))⁻¹ • unitBorelSection μ₁ μ₂) := by
  classical
  apply PrincipalSeriesSpace.ext
  intro g
  rw [PrincipalSeriesSpace.toFun_sum]
  rcases exists_borel_mul_toricUnitHom hd g with ⟨b, hb, z, rfl⟩
  rcases eq_upperTriGL2_of_mem_upperBorelSubgroup hb with ⟨a, b', u, _, _, _, rfl⟩
  let q₀ : ToricQuotient F d := toricQuotMk z
  have hq₀_out : toricQuotMk (Quotient.out q₀) = toricQuotMk z := Quotient.out_eq q₀
  rcases (toricQuotMk_eq_iff (Quotient.out q₀) z).mp hq₀_out with ⟨cInv, hcInv⟩
  let c : Fˣ := cInv⁻¹
  have hz_eq : z = baseFieldUnitHom d c * Quotient.out q₀ := by
    rw [hcInv, map_inv]
    group
  have hterm_zero : ∀ q ∈ (finite_toricSupport hd f).toFinset, q ≠ q₀ →
      (f.toFun (toricUnitHom d (Quotient.out q)) •
        ((toricUnitHom d (Quotient.out q))⁻¹ • unitBorelSection μ₁ μ₂)).toFun
          (upperTriGL2 a b' u * toricUnitHom d z) = 0 := by
    intro q _ hne
    simp only [PrincipalSeriesSpace.toFun_smul_field, PrincipalSeriesSpace.toFun_smul_gl]
    have hnotmem : upperTriGL2 a b' u * toricUnitHom d z *
        (toricUnitHom d (Quotient.out q))⁻¹ ∉ upperBorelSubgroup F := by
      intro hmem
      have htor_mem : toricUnitHom d (z * (Quotient.out q)⁻¹) ∈
          upperBorelSubgroup F ⊓ (toricUnitHom d).range := by
        refine ⟨?_, z * (Quotient.out q)⁻¹, rfl⟩
        have heq : toricUnitHom d (z * (Quotient.out q)⁻¹) =
            (upperTriGL2 a b' u)⁻¹ * (upperTriGL2 a b' u * toricUnitHom d z *
              (toricUnitHom d (Quotient.out q))⁻¹) := by
          rw [map_mul, map_inv]
          group
        rw [heq]
        exact (upperBorelSubgroup F).mul_mem
          ((upperBorelSubgroup F).inv_mem (upperTriGL2_mem_upperBorelSubgroup a b' u)) hmem
      rw [upperBorelSubgroup_inf_toricUnitHom_range] at htor_mem
      rcases htor_mem with ⟨c', hc'⟩
      rw [← toricUnitHom_baseFieldUnitHom d c'] at hc'
      have hz' := toricUnitHom_injective d hc'.symm
      apply hne
      have hmk : toricQuotMk z = toricQuotMk (Quotient.out q) :=
        (toricQuotMk_eq_iff _ _).mpr ⟨c', by
          calc
            z = (z * (Quotient.out q)⁻¹) * Quotient.out q := by group
            _ = baseFieldUnitHom d c' * Quotient.out q := by rw [hz']⟩
      exact (Quotient.out_eq q).symm.trans hmk.symm
    rw [unitBorelSection_eq_zero_of_not_mem μ₁ μ₂ hnotmem, mul_zero]
  by_cases hmem₀ : q₀ ∈ (finite_toricSupport hd f).toFinset
  · rw [Finset.sum_eq_single q₀ (fun q hq hne ↦ hterm_zero q hq hne)
      (fun hnot ↦ False.elim (hnot hmem₀))]
    simp only [PrincipalSeriesSpace.toFun_smul_field, PrincipalSeriesSpace.toFun_smul_gl]
    have hprod : upperTriGL2 a b' u * toricUnitHom d z *
        (toricUnitHom d (Quotient.out q₀))⁻¹ =
          upperTriGL2 (a * c) (b' * c) ((a : F) * 0 + u * (c : F)) := by
      rw [hz_eq, map_mul, mul_assoc (upperTriGL2 a b' u), mul_inv_cancel_right,
        toricUnitHom_baseFieldUnitHom, ← upperTriGL2_scalar, upperTriGL2_mul]
    rw [hprod, unitBorelSection_upperTriGL2, hz_eq, map_mul, toricUnitHom_baseFieldUnitHom,
      ← upperTriGL2_scalar, ← mul_assoc, upperTriGL2_mul, f.borel_covariant']
    simp only [map_mul, Units.val_mul]
    ring
  · rw [Finset.sum_eq_zero (fun q hq ↦ hterm_zero q hq (fun h ↦ hmem₀ (h ▸ hq)))]
    have hf₀ : f.toFun (toricUnitHom d (Quotient.out q₀)) = 0 := by
      by_contra hne
      exact hmem₀ ((Set.Finite.mem_toFinset (finite_toricSupport hd f)).mpr hne)
    rw [hz_eq, map_mul, toricUnitHom_baseFieldUnitHom, ← upperTriGL2_scalar, ← mul_assoc,
      upperTriGL2_mul, f.borel_covariant', hf₀, mul_zero]

/-- Concrete unramified rational identity-coset section in `PrincipalSeriesSpace ℚ ℚ 1 1`. -/
def ratIdentityBorelSection : PrincipalSeriesSpace ℚ ℚ 1 1 := unitBorelSection 1 1

/-- Concrete Gaussian-torus translated section in `PrincipalSeriesSpace ℚ ℚ 1 1`. -/
def ratGaussTorusBorelSection : PrincipalSeriesSpace ℚ ℚ 1 1 :=
  toricUnitHom (-1 : ℚ)
    ⟨⟨0, 1⟩, ⟨0, -1⟩,
      QuadraticAlgebra.ext (by norm_num) (by norm_num),
      QuadraticAlgebra.ext (by norm_num) (by norm_num)⟩ •
    unitBorelSection 1 1

end PrincipalSeriesAndMultiplicityOne

end Automorphic.PrincipalToric
