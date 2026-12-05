module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

/-!
# Ternary Lorentzian Orthogonal Group, Conrad Reflections, and Parabolic Berggren Operators

Algebraic and geometric infrastructure for the ternary Pythagorean quadratic form
$Q(x, y, z) = x^2 + y^2 - z^2$ over commutative rings, integral domains, and fields, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Pythagorean quadratic form, bilinear pairing, Gram matrix, and matrix orthogonal group**:
   `PaperLib.QuadraticForm.pythagoreanForm`, `PaperLib.QuadraticForm.pythagoreanBilin`,
   `PaperLib.Matrix.pythagoreanGram`, and `PaperLib.Matrix.pythagoreanOrthogonalGroup R ≤ GL₃(R)`
   with its coordinate action and bundled multiplicative equivalence
   `PaperLib.QuadraticForm.pythagoreanOrthogonalGroupEquiv` to
   `TauCeti.QuadraticMap.orthogonalGroup`.
2. **Gram-matrix criterion and coordinate involutions**: characterization of
   `PaperLib.Matrix.pythagoreanOrthogonalGroup R` by $A^T G A = G$ whenever $2$ is regular on $R$
   (paired with a counterexample over $\mathbb{Z}/2\mathbb{Z}$), explicit constructors
   `PaperLib.Matrix.glOfPythagoreanGram`, `PaperLib.Matrix.pythagoreanOrthogonalOfForm`, and
   `PaperLib.Matrix.pythagoreanOrthogonalOfGram`, coordinate sign matrices
   `PaperLib.Matrix.pythagoreanSignU`, and the leg-swap involution
   `PaperLib.Matrix.pythagoreanPermXY`.
3. **Conrad's reflection over fields and integral domains**: Lorentzian reflections
   `PaperLib.Matrix.pythagoreanReflectionVec` and `PaperLib.Matrix.pythagoreanReflectionMatrix`
   over fields, order-$2$ orthogonal bundling `PaperLib.Matrix.pythagoreanReflectionOrthogonal`,
   and unique integrality descent to `PaperLib.Matrix.pythagoreanOrthogonalGroup D` over an
   integral domain $D$ when $Q(w) \in \{\pm 1, \pm 2\}$ (paired with sharpness at $Q(w) = 3$ over
   $\mathbb{Z}$).
4. **Parabolic reflections, parabolic Berggren matrices, and hyperbolic boosts**: ring-polymorphic
   parabolic reflections $R_f$ (`PaperLib.Matrix.parabolicReflMatrix`) satisfying
   $R_a R_b = R_{a - b} R_0$ and $R_a R_0 R_b = R_{a + b}$, parabolic Berggren operators
   $M_f = R_f U_1$ (`PaperLib.Matrix.parabolicBerggrenMatrix`) with inverses $M_f^{-1} = U_1 R_f$,
   and algebra-lifted hyperbolic boosts $T_c$ (`PaperLib.Matrix.algebraPythagoreanBoostMatrix`).

## Main definitions

* `PaperLib.QuadraticForm.pythagoreanForm`, `PaperLib.QuadraticForm.pythagoreanBilin`,
  `PaperLib.Matrix.pythagoreanGram`, `PaperLib.Matrix.pythagoreanOrthogonalGroup`,
  `PaperLib.QuadraticForm.pythagoreanOrthogonalGroupEquiv`.
* `PaperLib.Matrix.glOfPythagoreanGram`, `PaperLib.Matrix.pythagoreanOrthogonalOfForm`,
  `PaperLib.Matrix.pythagoreanOrthogonalOfGram`, `PaperLib.Matrix.pythagoreanSignU`,
  `PaperLib.Matrix.pythagoreanSignUOrthogonal`, `PaperLib.Matrix.pythagoreanPermXY`,
  `PaperLib.Matrix.pythagoreanPermXYOrthogonal`.
* `PaperLib.Matrix.pythagoreanReflectionVec`, `PaperLib.Matrix.pythagoreanReflectionMatrix`,
  `PaperLib.Matrix.pythagoreanReflectionOrthogonal`.
* `PaperLib.Matrix.parabolicReflMatrix`, `PaperLib.Matrix.parabolicReflOrthogonal`,
  `PaperLib.Matrix.parabolicBerggrenMatrix`, `PaperLib.Matrix.parabolicBerggrenInvMatrix`,
  `PaperLib.Matrix.parabolicBerggrenOrthogonal`, `PaperLib.Matrix.pythagoreanBoostMatrix`,
  `PaperLib.Matrix.algebraPythagoreanBoostMatrix`,
  `PaperLib.Matrix.algebraPythagoreanBoostOrthogonal`.

## Main results

* `PaperLib.Matrix.mem_pythagoreanOrthogonalGroup_iff_gram`,
  `PaperLib.Matrix.exists_mem_pythagoreanOrthogonalGroup_gram_ne_zmod_two`.
* `PaperLib.Matrix.existsUnique_pythagoreanOrthogonalGroup_map_eq_reflection`,
  `PaperLib.Matrix.not_exists_pythagoreanOrthogonalGroup_int_reflection_two_zero_one`.
* `PaperLib.Matrix.parabolicReflMatrix_mul`, `PaperLib.Matrix.parabolicReflMatrix_mul_zero_mul`,
  `PaperLib.Matrix.parabolicBerggrenMatrix_mul_inv`,
  `PaperLib.Matrix.parabolicBerggrenInvMatrix_mul`,
  `PaperLib.Matrix.algebraPythagoreanBoostMatrix_mul`.

## References

* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959,
  DOI `10.1007/978-3-642-62035-5`.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer, 1993,
  DOI `10.1007/978-3-662-02945-9`.
* A. Hall, *232. Genealogy of Pythagorean Triads*, The Mathematical Gazette, 1970,
  DOI `10.2307/3613860`.
* D. Romik, *The dynamics of Pythagorean Triples*, Transactions of the American Mathematical
  Society, 2008, DOI `10.1090/s0002-9947-08-04467-x`.
-/

public section

open scoped Matrix

namespace PaperLib

/-! ### Section 1: Pythagorean Quadratic Form, Bilinear Pairing, and Orthogonal Group -/

namespace QuadraticForm

section CommRing

variable (R : Type*) [CommRing R]

/-- The ternary Pythagorean quadratic form $Q(x, y, z) = x^2 + y^2 - z^2$ on $R^3$, defined as the
diagonal weighted sum of squares with weights $(1, 1, -1)$. -/
def pythagoreanForm : QuadraticForm R (Fin 3 → R) :=
  QuadraticMap.weightedSumSquares R ![(1 : R), 1, -1]

/-- Defining equation for `PaperLib.QuadraticForm.pythagoreanForm`. -/
theorem pythagoreanForm_def :
    pythagoreanForm R = QuadraticMap.weightedSumSquares R ![(1 : R), 1, -1] := by rfl

variable {R}

@[simp, grind =]
theorem pythagoreanForm_apply (v : Fin 3 → R) :
    pythagoreanForm R v = v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 := by
  simp only [pythagoreanForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_eq_mul]
  ring

/-- A vector $v \in R^3$ is isotropic for `PaperLib.QuadraticForm.pythagoreanForm` if and only if
$v_0^2 + v_1^2 = v_2^2$. -/
theorem pythagoreanForm_eq_zero_iff (v : Fin 3 → R) :
    pythagoreanForm R v = 0 ↔ v 0 ^ 2 + v 1 ^ 2 = v 2 ^ 2 := by
  rw [pythagoreanForm_apply, sub_eq_zero]

/-- Ring homomorphisms commute with `PaperLib.QuadraticForm.pythagoreanForm`. -/
theorem pythagoreanForm_comp_ringHom {S : Type*} [CommRing S] (f : R →+* S) (v : Fin 3 → R) :
    pythagoreanForm S (f ∘ v) = f (pythagoreanForm R v) := by simp

variable (R) in
/-- The Lorentzian symmetric bilinear pairing $\langle x, y \rangle = x_0 y_0 + x_1 y_1 - x_2 y_2$
associated with `PaperLib.QuadraticForm.pythagoreanForm` on $R^3$. -/
def pythagoreanBilin (x y : Fin 3 → R) : R := x 0 * y 0 + x 1 * y 1 - x 2 * y 2

/-- Defining formula for `PaperLib.QuadraticForm.pythagoreanBilin`. -/
theorem pythagoreanBilin_def (x y : Fin 3 → R) :
    pythagoreanBilin R x y = x 0 * y 0 + x 1 * y 1 - x 2 * y 2 := by rfl

@[simp] theorem pythagoreanBilin_self (x : Fin 3 → R) :
    pythagoreanBilin R x x = pythagoreanForm R x := by
  rw [pythagoreanBilin_def, pythagoreanForm_apply]; ring

/-- Symmetry of `PaperLib.QuadraticForm.pythagoreanBilin`. -/
theorem pythagoreanBilin_comm (x y : Fin 3 → R) :
    pythagoreanBilin R x y = pythagoreanBilin R y x := by
  rw [pythagoreanBilin_def, pythagoreanBilin_def]; ring

@[simp] theorem pythagoreanBilin_zero_left (y : Fin 3 → R) : pythagoreanBilin R 0 y = 0 := by
  simp [pythagoreanBilin_def]

@[simp] theorem pythagoreanBilin_zero_right (x : Fin 3 → R) : pythagoreanBilin R x 0 = 0 := by
  simp [pythagoreanBilin_def]

/-- Left additivity of `PaperLib.QuadraticForm.pythagoreanBilin`. -/
theorem pythagoreanBilin_add_left (x₁ x₂ y : Fin 3 → R) :
    pythagoreanBilin R (x₁ + x₂) y = pythagoreanBilin R x₁ y + pythagoreanBilin R x₂ y := by
  simp only [pythagoreanBilin_def, Pi.add_apply]; ring

/-- Right additivity of `PaperLib.QuadraticForm.pythagoreanBilin`. -/
theorem pythagoreanBilin_add_right (x y₁ y₂ : Fin 3 → R) :
    pythagoreanBilin R x (y₁ + y₂) = pythagoreanBilin R x y₁ + pythagoreanBilin R x y₂ := by
  simp only [pythagoreanBilin_def, Pi.add_apply]; ring

@[simp] theorem pythagoreanBilin_neg_left (x y : Fin 3 → R) :
    pythagoreanBilin R (-x) y = -pythagoreanBilin R x y := by
  simp only [pythagoreanBilin_def, Pi.neg_apply]; ring

@[simp] theorem pythagoreanBilin_neg_right (x y : Fin 3 → R) :
    pythagoreanBilin R x (-y) = -pythagoreanBilin R x y := by
  simp only [pythagoreanBilin_def, Pi.neg_apply]; ring

/-- Left subtraction linearity of `PaperLib.QuadraticForm.pythagoreanBilin`. -/
theorem pythagoreanBilin_sub_left (x₁ x₂ y : Fin 3 → R) :
    pythagoreanBilin R (x₁ - x₂) y = pythagoreanBilin R x₁ y - pythagoreanBilin R x₂ y := by
  simp only [pythagoreanBilin_def, Pi.sub_apply]; ring

/-- Right subtraction linearity of `PaperLib.QuadraticForm.pythagoreanBilin`. -/
theorem pythagoreanBilin_sub_right (x y₁ y₂ : Fin 3 → R) :
    pythagoreanBilin R x (y₁ - y₂) = pythagoreanBilin R x y₁ - pythagoreanBilin R x y₂ := by
  simp only [pythagoreanBilin_def, Pi.sub_apply]; ring

@[simp] theorem pythagoreanBilin_smul_left (c : R) (x y : Fin 3 → R) :
    pythagoreanBilin R (c • x) y = c * pythagoreanBilin R x y := by
  simp only [pythagoreanBilin_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem pythagoreanBilin_smul_right (c : R) (x y : Fin 3 → R) :
    pythagoreanBilin R x (c • y) = c * pythagoreanBilin R x y := by
  simp only [pythagoreanBilin_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Polarization identity $2 \langle x, y \rangle = Q(x + y) - Q(x) - Q(y)$ over any commutative
ring. -/
theorem two_mul_pythagoreanBilin (x y : Fin 3 → R) :
    2 * pythagoreanBilin R x y =
      pythagoreanForm R (x + y) - pythagoreanForm R x - pythagoreanForm R y := by
  simp only [pythagoreanBilin_def, pythagoreanForm_apply, Pi.add_apply]; ring

/-- Compatibility with `QuadraticMap.polar`: the un-halved polar form of
`PaperLib.QuadraticForm.pythagoreanForm R` equals twice `PaperLib.QuadraticForm.pythagoreanBilin
R`. -/
theorem polar_pythagoreanForm (x y : Fin 3 → R) :
    QuadraticMap.polar (pythagoreanForm R) x y = 2 * pythagoreanBilin R x y := by
  rw [QuadraticMap.polar, two_mul_pythagoreanBilin]

end CommRing

section Field

variable {F : Type*} [Field F] [NeZero (2 : F)]

/-- Over a field of characteristic different from $2$, `PaperLib.QuadraticForm.pythagoreanBilin` is
half the polarization of `PaperLib.QuadraticForm.pythagoreanForm`. -/
theorem pythagoreanBilin_eq_half_polar (x y : Fin 3 → F) :
    pythagoreanBilin F x y =
      (pythagoreanForm F (x + y) - pythagoreanForm F x - pythagoreanForm F y) / 2 := by
  rw [← two_mul_pythagoreanBilin, mul_div_cancel_left₀ _ (NeZero.ne (2 : F))]

end Field

end QuadraticForm

namespace Matrix

section GramAndOrthogonalGroup

variable (R : Type*) [CommRing R]

/-- The diagonal Gram matrix $\mathrm{diag}(1, 1, -1)$ of `PaperLib.QuadraticForm.pythagoreanForm`.
-/
def pythagoreanGram : Matrix (Fin 3) (Fin 3) R := Matrix.diagonal ![(1 : R), 1, -1]

/-- Defining formula for `PaperLib.Matrix.pythagoreanGram`. -/
theorem pythagoreanGram_def : pythagoreanGram R = Matrix.diagonal ![(1 : R), 1, -1] := by rfl

variable {R}

@[simp] theorem pythagoreanGram_transpose : (pythagoreanGram R)ᵀ = pythagoreanGram R := by
  rw [pythagoreanGram_def, Matrix.diagonal_transpose]

@[simp] theorem pythagoreanGram_mul_self : pythagoreanGram R * pythagoreanGram R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pythagoreanGram_def]

@[simp] theorem det_pythagoreanGram : (pythagoreanGram R).det = -1 := by
  simp [pythagoreanGram_def, Fin.prod_univ_three]

@[simp] theorem map_pythagoreanGram {S : Type*} [CommRing S] (f : R →+* S) :
    (pythagoreanGram R).map f = pythagoreanGram S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pythagoreanGram_def]

/-- Coordinate evaluation of `PaperLib.Matrix.pythagoreanGram` on $v \in R^3$. -/
theorem pythagoreanGram_mulVec (v : Fin 3 → R) :
    pythagoreanGram R *ᵥ v = ![v 0, v 1, -v 2] := by
  ext i; fin_cases i <;> simp [pythagoreanGram_def, Matrix.mulVec_diagonal]

@[simp] theorem dotProduct_pythagoreanGram_mulVec (x y : Fin 3 → R) :
    x ⬝ᵥ (pythagoreanGram R *ᵥ y) = QuadraticForm.pythagoreanBilin R x y := by
  rw [pythagoreanGram_mulVec, QuadraticForm.pythagoreanBilin_def]
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

variable (R) in
/-- The matrix orthogonal group $O_Q(R) \le \mathrm{GL}_3(R)$ consisting of invertible $3 \times 3$
matrices over $R$ preserving `PaperLib.QuadraticForm.pythagoreanForm`. -/
def pythagoreanOrthogonalGroup : Subgroup (Matrix.GeneralLinearGroup (Fin 3) R) where
  carrier := { A : Matrix.GeneralLinearGroup (Fin 3) R |
    ∀ v : Fin 3 → R,
      QuadraticForm.pythagoreanForm R ((A : Matrix (Fin 3) (Fin 3) R) *ᵥ v) =
        QuadraticForm.pythagoreanForm R v }
  one_mem' v := by simp
  mul_mem' {A B} hA hB v := by
    change QuadraticForm.pythagoreanForm R (((A * B : Matrix.GeneralLinearGroup (Fin 3) R) :
      Matrix (Fin 3) (Fin 3) R) *ᵥ v) = QuadraticForm.pythagoreanForm R v
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hA, hB]
  inv_mem' {A} hA v := by
    have hv : ((A : Matrix (Fin 3) (Fin 3) R) *ᵥ
        (((A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) *ᵥ v)) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    simpa only [hv] using (hA (((A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) :
      Matrix (Fin 3) (Fin 3) R) *ᵥ v)).symm

/-- Membership in `PaperLib.Matrix.pythagoreanOrthogonalGroup R` is preservation of
`PaperLib.QuadraticForm.pythagoreanForm R`. -/
@[grind =]
theorem mem_pythagoreanOrthogonalGroup_iff {A : Matrix.GeneralLinearGroup (Fin 3) R} :
    A ∈ pythagoreanOrthogonalGroup R ↔
      ∀ v : Fin 3 → R,
        QuadraticForm.pythagoreanForm R ((A : Matrix (Fin 3) (Fin 3) R) *ᵥ v) =
          QuadraticForm.pythagoreanForm R v := Iff.rfl

@[simp] theorem pythagoreanOrthogonalGroup_smul (g : pythagoreanOrthogonalGroup R)
    (v : Fin 3 → R) :
    g • v = ((g : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) *ᵥ v := by rfl

/-- Action of `PaperLib.Matrix.pythagoreanOrthogonalGroup R` preserves
`PaperLib.QuadraticForm.pythagoreanForm R`. -/
theorem pythagoreanForm_pythagoreanOrthogonalGroup_smul
    (g : pythagoreanOrthogonalGroup R) (v : Fin 3 → R) :
    QuadraticForm.pythagoreanForm R (g • v) = QuadraticForm.pythagoreanForm R v := g.2 v

end GramAndOrthogonalGroup

end Matrix

namespace QuadraticForm

section EquivTauCeti

variable (R : Type*) [CommRing R]

/-- Bundled multiplicative isomorphism identifying `TauCeti.QuadraticMap.orthogonalGroup` of
`PaperLib.QuadraticForm.pythagoreanForm R` with the matrix subgroup
`PaperLib.Matrix.pythagoreanOrthogonalGroup R` via `QuadraticMap.orthogonalToGeneralLinear`. -/
def pythagoreanOrthogonalGroupEquiv :
    TauCeti.QuadraticMap.orthogonalGroup (pythagoreanForm R) ≃*
      Matrix.pythagoreanOrthogonalGroup R where
  toFun g :=
    ⟨QuadraticMap.orthogonalToGeneralLinear (pythagoreanForm R) g, fun v ↦ by
      rw [QuadraticMap.coe_orthogonalToGeneralLinear, LinearMap.toMatrix'_mulVec,
        LinearEquiv.coe_coe]
      exact TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp g.2 v⟩
  invFun A :=
    ⟨LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fin 3 → R)
        (TauCeti.matrixGeneralLinearEquiv A.1),
      TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun v ↦ by
        rw [TauCeti.matrixGeneralLinearEquiv_apply]; exact A.2 v⟩
  left_inv g := by
    apply Subtype.ext; ext v i
    change ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fin 3 → R)
      (TauCeti.matrixGeneralLinearEquiv
        (QuadraticMap.orthogonalToGeneralLinear (pythagoreanForm R) g))) v) i =
      ((g : (Fin 3 → R) ≃ₗ[R] (Fin 3 → R)) v) i
    rw [TauCeti.matrixGeneralLinearEquiv_apply, QuadraticMap.coe_orthogonalToGeneralLinear,
      LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
  right_inv A := by
    apply Subtype.ext; ext i j
    rw [QuadraticMap.orthogonalToGeneralLinear_apply, TauCeti.matrixGeneralLinearEquiv_apply,
      Matrix.mulVec_single_one, Matrix.col_apply]
  map_mul' g₁ g₂ := Subtype.ext (map_mul _ g₁ g₂)

variable {R}

@[simp] theorem coe_pythagoreanOrthogonalGroupEquiv_apply
    (g : TauCeti.QuadraticMap.orthogonalGroup (pythagoreanForm R)) :
    (pythagoreanOrthogonalGroupEquiv R g : Matrix.GeneralLinearGroup (Fin 3) R) =
      QuadraticMap.orthogonalToGeneralLinear (pythagoreanForm R) g := by rfl

/-- Scalar action of `PaperLib.QuadraticForm.pythagoreanOrthogonalGroupEquiv R g` agrees with linear
isometry evaluation. -/
theorem pythagoreanOrthogonalGroupEquiv_apply_smul
    (g : TauCeti.QuadraticMap.orthogonalGroup (pythagoreanForm R)) (v : Fin 3 → R) :
    pythagoreanOrthogonalGroupEquiv R g • v = (g : (Fin 3 → R) ≃ₗ[R] (Fin 3 → R)) v := by
  rw [Matrix.pythagoreanOrthogonalGroup_smul, coe_pythagoreanOrthogonalGroupEquiv_apply,
    QuadraticMap.coe_orthogonalToGeneralLinear, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]

@[simp] theorem pythagoreanOrthogonalGroupEquiv_symm_apply_apply
    (A : Matrix.pythagoreanOrthogonalGroup R) (v : Fin 3 → R) :
    ((pythagoreanOrthogonalGroupEquiv R).symm A : (Fin 3 → R) ≃ₗ[R] (Fin 3 → R)) v =
      ((A : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) *ᵥ v := by
  simp [pythagoreanOrthogonalGroupEquiv, TauCeti.matrixGeneralLinearEquiv_apply]

end EquivTauCeti

end QuadraticForm

/-! ### Section 2: Gram-Matrix Criterion and Coordinate Involutions -/

namespace Matrix

section GramCriterion

variable {R : Type*} [CommRing R]

private lemma bilinear_mulVec_eq_dotProduct_gram (M : Matrix (Fin 3) (Fin 3) R)
    (x y : Fin 3 → R) :
    QuadraticForm.pythagoreanBilin R (M *ᵥ x) (M *ᵥ y) =
      x ⬝ᵥ ((Mᵀ * pythagoreanGram R * M) *ᵥ y) := by
  calc
    QuadraticForm.pythagoreanBilin R (M *ᵥ x) (M *ᵥ y)
        = (M *ᵥ x) ⬝ᵥ (pythagoreanGram R *ᵥ (M *ᵥ y)) :=
          (dotProduct_pythagoreanGram_mulVec _ _).symm
    _ = (x ᵥ* Mᵀ) ⬝ᵥ (pythagoreanGram R *ᵥ (M *ᵥ y)) := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = x ⬝ᵥ (Mᵀ *ᵥ (pythagoreanGram R *ᵥ (M *ᵥ y))) :=
          (Matrix.dotProduct_mulVec x Mᵀ _).symm
    _ = x ⬝ᵥ ((Mᵀ * pythagoreanGram R * M) *ᵥ y) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Over any commutative ring, a $3 \times 3$ matrix $M$ preserves
`PaperLib.QuadraticForm.pythagoreanBilin` if and only if $M^T G M = G$. -/
theorem pythagoreanBilin_mulVec_iff_gram {M : Matrix (Fin 3) (Fin 3) R} :
    (∀ x y : Fin 3 → R,
      QuadraticForm.pythagoreanBilin R (M *ᵥ x) (M *ᵥ y) =
        QuadraticForm.pythagoreanBilin R x y) ↔
      Mᵀ * pythagoreanGram R * M = pythagoreanGram R := by
  refine ⟨fun h ↦ ?_, fun h x y ↦ ?_⟩
  · ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    rw [bilinear_mulVec_eq_dotProduct_gram, ← dotProduct_pythagoreanGram_mulVec] at hij
    simpa [Matrix.mulVec_single_one] using hij
  · rw [bilinear_mulVec_eq_dotProduct_gram, h, dotProduct_pythagoreanGram_mulVec]

/-- Over any commutative ring, if $M^T G M = G$ then $M$ preserves
`PaperLib.QuadraticForm.pythagoreanForm`. -/
theorem pythagoreanForm_mulVec_of_gram {M : Matrix (Fin 3) (Fin 3) R}
    (hM : Mᵀ * pythagoreanGram R * M = pythagoreanGram R) (v : Fin 3 → R) :
    QuadraticForm.pythagoreanForm R (M *ᵥ v) = QuadraticForm.pythagoreanForm R v := by
  rw [← QuadraticForm.pythagoreanBilin_self, ← QuadraticForm.pythagoreanBilin_self v]
  exact pythagoreanBilin_mulVec_iff_gram.mpr hM v v

/-- Over any commutative ring, an invertible matrix satisfying $A^T G A = G$ belongs to
`PaperLib.Matrix.pythagoreanOrthogonalGroup R`. -/
theorem mem_pythagoreanOrthogonalGroup_of_gram {A : Matrix.GeneralLinearGroup (Fin 3) R}
    (hA : (A : Matrix (Fin 3) (Fin 3) R)ᵀ * pythagoreanGram R * (A : Matrix (Fin 3) (Fin 3) R) =
      pythagoreanGram R) :
    A ∈ pythagoreanOrthogonalGroup R := pythagoreanForm_mulVec_of_gram hA

/-- When $2$ acts regularly on $R$, every matrix in `PaperLib.Matrix.pythagoreanOrthogonalGroup R`
satisfies the Gram identity $A^T G A = G$. -/
theorem gram_of_mem_pythagoreanOrthogonalGroup (h2 : IsSMulRegular R (2 : R))
    {A : Matrix.GeneralLinearGroup (Fin 3) R} (hA : A ∈ pythagoreanOrthogonalGroup R) :
    (A : Matrix (Fin 3) (Fin 3) R)ᵀ * pythagoreanGram R * (A : Matrix (Fin 3) (Fin 3) R) =
      pythagoreanGram R := by
  apply pythagoreanBilin_mulVec_iff_gram.mp
  intro x y; apply h2
  change 2 * QuadraticForm.pythagoreanBilin R ((A : Matrix (Fin 3) (Fin 3) R) *ᵥ x)
      ((A : Matrix (Fin 3) (Fin 3) R) *ᵥ y) = 2 * QuadraticForm.pythagoreanBilin R x y
  rw [QuadraticForm.two_mul_pythagoreanBilin, QuadraticForm.two_mul_pythagoreanBilin,
    ← Matrix.mulVec_add, hA (x + y), hA x, hA y]

/-- When $2$ is regular on $R$, membership in `PaperLib.Matrix.pythagoreanOrthogonalGroup R` is
equivalent to the Gram-matrix equation $A^T G A = G$. -/
theorem mem_pythagoreanOrthogonalGroup_iff_gram (h2 : IsSMulRegular R (2 : R))
    {A : Matrix.GeneralLinearGroup (Fin 3) R} :
    A ∈ pythagoreanOrthogonalGroup R ↔
      (A : Matrix (Fin 3) (Fin 3) R)ᵀ * pythagoreanGram R * (A : Matrix (Fin 3) (Fin 3) R) =
        pythagoreanGram R :=
  ⟨gram_of_mem_pythagoreanOrthogonalGroup h2, mem_pythagoreanOrthogonalGroup_of_gram⟩

/-- Over an integral domain of characteristic different from $2$, membership in
`PaperLib.Matrix.pythagoreanOrthogonalGroup R` is equivalent to $A^T G A = G$. -/
theorem mem_pythagoreanOrthogonalGroup_iff_gram_of_neZero [IsDomain R] [NeZero (2 : R)]
    {A : Matrix.GeneralLinearGroup (Fin 3) R} :
    A ∈ pythagoreanOrthogonalGroup R ↔
      (A : Matrix (Fin 3) (Fin 3) R)ᵀ * pythagoreanGram R * (A : Matrix (Fin 3) (Fin 3) R) =
        pythagoreanGram R :=
  mem_pythagoreanOrthogonalGroup_iff_gram (IsSMulRegular.of_ne_zero (NeZero.ne (2 : R)))

/-- Sharpness of $2$-regularity in `PaperLib.Matrix.mem_pythagoreanOrthogonalGroup_iff_gram`: over
$\mathbb{Z}/2\mathbb{Z}$, there exists an element of `PaperLib.Matrix.pythagoreanOrthogonalGroup
(ZMod 2)` whose Gram product $A^T G A$ differs from $G$. -/
theorem exists_mem_pythagoreanOrthogonalGroup_gram_ne_zmod_two :
    ∃ A : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2),
      A ∈ pythagoreanOrthogonalGroup (ZMod 2) ∧
        (A : Matrix (Fin 3) (Fin 3) (ZMod 2))ᵀ * pythagoreanGram (ZMod 2) *
          (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) ≠ pythagoreanGram (ZMod 2) := by
  let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1]]
  have hMM : M * M = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨⟨M, M, hMM, hMM⟩, ?_, ?_⟩
  · intro v
    have hchar : ∀ a : ZMod 2, a ^ 2 = a := by decide
    change QuadraticForm.pythagoreanForm (ZMod 2) (M *ᵥ v) =
      QuadraticForm.pythagoreanForm (ZMod 2) v
    simp only [QuadraticForm.pythagoreanForm_apply, hchar, M, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have htwo : (2 : ZMod 2) = 0 := rfl
    linear_combination (v 0 - v 0) * htwo
  · intro hgram
    have h01 : (Mᵀ * pythagoreanGram (ZMod 2) * M) 0 1 = pythagoreanGram (ZMod 2) 0 1 :=
      congrArg (fun X ↦ X 0 1) hgram
    revert h01; decide

/-- Left inverse identity $(G M^T G) M = I_3$ from $M^T G M = G$ over any commutative ring. -/
theorem mul_left_inv_of_pythagoreanGram {M : Matrix (Fin 3) (Fin 3) R}
    (hM : Mᵀ * pythagoreanGram R * M = pythagoreanGram R) :
    (pythagoreanGram R * Mᵀ * pythagoreanGram R) * M = 1 := by
  calc
    (pythagoreanGram R * Mᵀ * pythagoreanGram R) * M =
        pythagoreanGram R * (Mᵀ * pythagoreanGram R * M) := by simp only [Matrix.mul_assoc]
    _ = pythagoreanGram R * pythagoreanGram R := by rw [hM]
    _ = 1 := pythagoreanGram_mul_self

/-- Right inverse identity $M (G M^T G) = I_3$ from $M^T G M = G$ over any commutative ring. -/
theorem mul_right_inv_of_pythagoreanGram {M : Matrix (Fin 3) (Fin 3) R}
    (hM : Mᵀ * pythagoreanGram R * M = pythagoreanGram R) :
    M * (pythagoreanGram R * Mᵀ * pythagoreanGram R) = 1 :=
  mul_eq_one_comm.mp (mul_left_inv_of_pythagoreanGram hM)

/-- Construct an element of `Matrix.GeneralLinearGroup (Fin 3) R` from a matrix $M$ satisfying
$M^T G M = G$, with explicit inverse $G M^T G$. -/
def glOfPythagoreanGram {M : Matrix (Fin 3) (Fin 3) R}
    (hM : Mᵀ * pythagoreanGram R * M = pythagoreanGram R) :
    Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨M, pythagoreanGram R * Mᵀ * pythagoreanGram R,
    mul_right_inv_of_pythagoreanGram hM, mul_left_inv_of_pythagoreanGram hM⟩

@[simp] theorem coe_glOfPythagoreanGram {M : Matrix (Fin 3) (Fin 3) R}
    (hM : Mᵀ * pythagoreanGram R * M = pythagoreanGram R) :
    ((glOfPythagoreanGram hM : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      M := by rfl

/-- Matrix coercion of the inverse of `PaperLib.Matrix.glOfPythagoreanGram`. -/
theorem coe_glOfPythagoreanGram_inv {M : Matrix (Fin 3) (Fin 3) R}
    (hM : Mᵀ * pythagoreanGram R * M = pythagoreanGram R) :
    (((glOfPythagoreanGram hM)⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) :
      Matrix (Fin 3) (Fin 3) R) = pythagoreanGram R * Mᵀ * pythagoreanGram R := by rfl

/-- Bundle a matrix $M$ satisfying $M^T G M = G$ together with an explicit quadratic-preservation
proof into `PaperLib.Matrix.pythagoreanOrthogonalGroup R`. -/
def pythagoreanOrthogonalOfForm {M : Matrix (Fin 3) (Fin 3) R}
    (hM : Mᵀ * pythagoreanGram R * M = pythagoreanGram R)
    (hQ : ∀ v : Fin 3 → R,
      QuadraticForm.pythagoreanForm R (M *ᵥ v) = QuadraticForm.pythagoreanForm R v) :
    pythagoreanOrthogonalGroup R := ⟨glOfPythagoreanGram hM, hQ⟩

@[simp] theorem coe_pythagoreanOrthogonalOfForm {M : Matrix (Fin 3) (Fin 3) R}
    (hM : Mᵀ * pythagoreanGram R * M = pythagoreanGram R)
    (hQ : ∀ v : Fin 3 → R,
      QuadraticForm.pythagoreanForm R (M *ᵥ v) = QuadraticForm.pythagoreanForm R v) :
    (pythagoreanOrthogonalOfForm hM hQ : Matrix.GeneralLinearGroup (Fin 3) R) =
      glOfPythagoreanGram hM := by rfl

/-- Construct an element of `PaperLib.Matrix.pythagoreanOrthogonalGroup R` directly from $M^T G M =
G$ over any commutative ring. -/
def pythagoreanOrthogonalOfGram {M : Matrix (Fin 3) (Fin 3) R}
    (hM : Mᵀ * pythagoreanGram R * M = pythagoreanGram R) : pythagoreanOrthogonalGroup R :=
  pythagoreanOrthogonalOfForm hM (pythagoreanForm_mulVec_of_gram hM)

@[simp] theorem coe_pythagoreanOrthogonalOfGram {M : Matrix (Fin 3) (Fin 3) R}
    (hM : Mᵀ * pythagoreanGram R * M = pythagoreanGram R) :
    (pythagoreanOrthogonalOfGram hM : Matrix.GeneralLinearGroup (Fin 3) R) =
      glOfPythagoreanGram hM := by rfl

end GramCriterion

section Involutions

variable (R : Type*) [CommRing R]

/-- Conrad's three coordinate sign matrices $U_1, U_2, U_3$ indexed by `Fin 3`:
$0 \mapsto \mathrm{diag}(1, -1, 1)$, $1 \mapsto \mathrm{diag}(-1, -1, 1)$, and
$2 \mapsto \mathrm{diag}(-1, 1, 1)$. -/
def pythagoreanSignU : Fin 3 → Matrix (Fin 3) (Fin 3) R
  | 0 => Matrix.diagonal ![(1 : R), -1, 1]
  | 1 => Matrix.diagonal ![(-1 : R), -1, 1]
  | 2 => Matrix.diagonal ![(-1 : R), 1, 1]

/-- Evaluation of `PaperLib.Matrix.pythagoreanSignU` at $0$. -/
theorem pythagoreanSignU_zero : pythagoreanSignU R 0 = Matrix.diagonal ![(1 : R), -1, 1] := by rfl

/-- Evaluation of `PaperLib.Matrix.pythagoreanSignU` at $1$. -/
theorem pythagoreanSignU_one : pythagoreanSignU R 1 = Matrix.diagonal ![(-1 : R), -1, 1] := by rfl

/-- Evaluation of `PaperLib.Matrix.pythagoreanSignU` at $2$. -/
theorem pythagoreanSignU_two : pythagoreanSignU R 2 = Matrix.diagonal ![(-1 : R), 1, 1] := by rfl

variable {R}

@[simp] theorem pythagoreanSignU_transpose (d : Fin 3) :
    (pythagoreanSignU R d)ᵀ = pythagoreanSignU R d := by fin_cases d <;> simp [pythagoreanSignU]

@[simp] theorem pythagoreanSignU_mul_self (d : Fin 3) :
    pythagoreanSignU R d * pythagoreanSignU R d = 1 := by
  fin_cases d <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pythagoreanSignU])

@[simp] theorem pythagoreanSignU_inv (d : Fin 3) :
    (pythagoreanSignU R d)⁻¹ = pythagoreanSignU R d :=
  Matrix.inv_eq_right_inv (pythagoreanSignU_mul_self d)

/-- Each coordinate sign matrix `PaperLib.Matrix.pythagoreanSignU R d` preserves
`PaperLib.Matrix.pythagoreanGram`. -/
theorem pythagoreanSignU_gram (d : Fin 3) :
    (pythagoreanSignU R d)ᵀ * pythagoreanGram R * pythagoreanSignU R d = pythagoreanGram R := by
  fin_cases d <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [pythagoreanSignU, pythagoreanGram_def])

@[simp] theorem map_pythagoreanSignU {S : Type*} [CommRing S] (f : R →+* S) (d : Fin 3) :
    (pythagoreanSignU R d).map f = pythagoreanSignU S d := by
  fin_cases d <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pythagoreanSignU])

/-- Coordinate action of `PaperLib.Matrix.pythagoreanSignU R 0`. -/
theorem pythagoreanSignU_zero_mulVec (v : Fin 3 → R) :
    pythagoreanSignU R 0 *ᵥ v = ![v 0, -v 1, v 2] := by
  ext i; fin_cases i <;> simp [pythagoreanSignU, Matrix.mulVec_diagonal]

/-- Coordinate action of `PaperLib.Matrix.pythagoreanSignU R 1`. -/
theorem pythagoreanSignU_one_mulVec (v : Fin 3 → R) :
    pythagoreanSignU R 1 *ᵥ v = ![-v 0, -v 1, v 2] := by
  ext i; fin_cases i <;> simp [pythagoreanSignU, Matrix.mulVec_diagonal]

/-- Coordinate action of `PaperLib.Matrix.pythagoreanSignU R 2`. -/
theorem pythagoreanSignU_two_mulVec (v : Fin 3 → R) :
    pythagoreanSignU R 2 *ᵥ v = ![-v 0, v 1, v 2] := by
  ext i; fin_cases i <;> simp [pythagoreanSignU, Matrix.mulVec_diagonal]

variable (R) in
/-- `PaperLib.Matrix.pythagoreanSignU` bundled in `Matrix.GeneralLinearGroup (Fin 3) R`. -/
def pythagoreanSignUGL (d : Fin 3) : Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨pythagoreanSignU R d, pythagoreanSignU R d,
    pythagoreanSignU_mul_self d, pythagoreanSignU_mul_self d⟩

@[simp] theorem coe_pythagoreanSignUGL (d : Fin 3) :
    ((pythagoreanSignUGL R d : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      pythagoreanSignU R d := by rfl

@[simp] theorem pythagoreanSignUGL_mul_self (d : Fin 3) :
    pythagoreanSignUGL R d * pythagoreanSignUGL R d = 1 := Units.ext (pythagoreanSignU_mul_self d)

@[simp] theorem pythagoreanSignUGL_inv (d : Fin 3) :
    (pythagoreanSignUGL R d)⁻¹ = pythagoreanSignUGL R d :=
  inv_eq_of_mul_eq_one_right (pythagoreanSignUGL_mul_self d)

variable (R) in
/-- `PaperLib.Matrix.pythagoreanSignU` bundled in `PaperLib.Matrix.pythagoreanOrthogonalGroup R`. -/
def pythagoreanSignUOrthogonal (d : Fin 3) : pythagoreanOrthogonalGroup R :=
  ⟨pythagoreanSignUGL R d, pythagoreanForm_mulVec_of_gram (pythagoreanSignU_gram d)⟩

@[simp] theorem coe_pythagoreanSignUOrthogonal (d : Fin 3) :
    (pythagoreanSignUOrthogonal R d : Matrix.GeneralLinearGroup (Fin 3) R) =
      pythagoreanSignUGL R d := by rfl

@[simp] theorem pythagoreanSignUOrthogonal_mul_self (d : Fin 3) :
    pythagoreanSignUOrthogonal R d * pythagoreanSignUOrthogonal R d = 1 :=
  Subtype.ext (pythagoreanSignUGL_mul_self d)

@[simp] theorem pythagoreanSignUOrthogonal_inv (d : Fin 3) :
    (pythagoreanSignUOrthogonal R d)⁻¹ = pythagoreanSignUOrthogonal R d :=
  inv_eq_of_mul_eq_one_right (pythagoreanSignUOrthogonal_mul_self d)

variable (R) in
/-- The leg-swapping permutation matrix $P_{xy}$ sending $(x, y, z) \mapsto (y, x, z)$. -/
def pythagoreanPermXY : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]

/-- Defining formula for `PaperLib.Matrix.pythagoreanPermXY`. -/
theorem pythagoreanPermXY_def :
    pythagoreanPermXY R = Matrix.of ![![(0 : R), 1, 0], ![1, 0, 0], ![0, 0, 1]] := by rfl

@[simp] theorem pythagoreanPermXY_transpose : (pythagoreanPermXY R)ᵀ = pythagoreanPermXY R := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem pythagoreanPermXY_mul_self : pythagoreanPermXY R * pythagoreanPermXY R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pythagoreanPermXY, Matrix.mul_apply, Fin.sum_univ_three]

@[simp] theorem det_pythagoreanPermXY : (pythagoreanPermXY R).det = -1 := by
  simp [pythagoreanPermXY, Matrix.det_fin_three]

@[simp] theorem pythagoreanPermXY_inv : (pythagoreanPermXY R)⁻¹ = pythagoreanPermXY R :=
  Matrix.inv_eq_right_inv pythagoreanPermXY_mul_self

/-- Coordinate action of `PaperLib.Matrix.pythagoreanPermXY`. -/
theorem pythagoreanPermXY_mulVec (v : Fin 3 → R) :
    pythagoreanPermXY R *ᵥ v = ![v 1, v 0, v 2] := by
  ext i; fin_cases i <;> simp [pythagoreanPermXY, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `PaperLib.Matrix.pythagoreanPermXY` preserves `PaperLib.Matrix.pythagoreanGram`. -/
theorem pythagoreanPermXY_gram :
    (pythagoreanPermXY R)ᵀ * pythagoreanGram R * pythagoreanPermXY R = pythagoreanGram R := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pythagoreanPermXY, pythagoreanGram_def, Matrix.mul_apply, Fin.sum_univ_three]

@[simp] theorem map_pythagoreanPermXY {S : Type*} [CommRing S] (f : R →+* S) :
    (pythagoreanPermXY R).map f = pythagoreanPermXY S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pythagoreanPermXY]

/-- Conjugating $U_3 = \mathrm{diag}(-1, 1, 1)$ by $P_{xy}$ yields
$U_1 = \mathrm{diag}(1, -1, 1)$. -/
theorem pythagoreanPermXY_mul_signU_two_mul :
    pythagoreanPermXY R * pythagoreanSignU R 2 * pythagoreanPermXY R = pythagoreanSignU R 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pythagoreanPermXY, pythagoreanSignU, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.vecMul_diagonal]

/-- Conjugating $U_1 = \mathrm{diag}(1, -1, 1)$ by $P_{xy}$ yields
$U_3 = \mathrm{diag}(-1, 1, 1)$. -/
theorem pythagoreanPermXY_mul_signU_zero_mul :
    pythagoreanPermXY R * pythagoreanSignU R 0 * pythagoreanPermXY R = pythagoreanSignU R 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pythagoreanPermXY, pythagoreanSignU, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.vecMul_diagonal]

variable (R) in
/-- `PaperLib.Matrix.pythagoreanPermXY` bundled in `Matrix.GeneralLinearGroup (Fin 3) R`. -/
def pythagoreanPermXYGL : Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨pythagoreanPermXY R, pythagoreanPermXY R, pythagoreanPermXY_mul_self, pythagoreanPermXY_mul_self⟩

@[simp] theorem coe_pythagoreanPermXYGL :
    ((pythagoreanPermXYGL R : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      pythagoreanPermXY R := by rfl

@[simp] theorem pythagoreanPermXYGL_mul_self : pythagoreanPermXYGL R * pythagoreanPermXYGL R = 1 :=
  Units.ext pythagoreanPermXY_mul_self

@[simp] theorem pythagoreanPermXYGL_inv : (pythagoreanPermXYGL R)⁻¹ = pythagoreanPermXYGL R :=
  inv_eq_of_mul_eq_one_right pythagoreanPermXYGL_mul_self

variable (R) in
/-- `PaperLib.Matrix.pythagoreanPermXY` bundled in `PaperLib.Matrix.pythagoreanOrthogonalGroup R`.
-/
def pythagoreanPermXYOrthogonal : pythagoreanOrthogonalGroup R :=
  ⟨pythagoreanPermXYGL R, pythagoreanForm_mulVec_of_gram pythagoreanPermXY_gram⟩

@[simp] theorem coe_pythagoreanPermXYOrthogonal :
    (pythagoreanPermXYOrthogonal R : Matrix.GeneralLinearGroup (Fin 3) R) =
      pythagoreanPermXYGL R := by rfl

@[simp] theorem pythagoreanPermXYOrthogonal_mul_self :
    pythagoreanPermXYOrthogonal R * pythagoreanPermXYOrthogonal R = 1 :=
  Subtype.ext pythagoreanPermXYGL_mul_self

@[simp] theorem pythagoreanPermXYOrthogonal_inv :
    (pythagoreanPermXYOrthogonal R)⁻¹ = pythagoreanPermXYOrthogonal R :=
  inv_eq_of_mul_eq_one_right pythagoreanPermXYOrthogonal_mul_self

end Involutions

/-! ### Section 3: Conrad's Reflection over Fields and Integral Domains -/

section ReflectionField

variable {F : Type*} [Field F]

/-- Conrad's reflection formula $R_w(x) = x - \frac{2 \langle x, w \rangle}{Q(w)} w$ on $F^3$. -/
def pythagoreanReflectionVec (w x : Fin 3 → F) : Fin 3 → F :=
  x - (2 * QuadraticForm.pythagoreanBilin F x w / QuadraticForm.pythagoreanForm F w) • w

/-- Defining formula for `PaperLib.Matrix.pythagoreanReflectionVec`. -/
theorem pythagoreanReflectionVec_def (w x : Fin 3 → F) :
    pythagoreanReflectionVec w x =
      x - (2 * QuadraticForm.pythagoreanBilin F x w / QuadraticForm.pythagoreanForm F w) • w := by
        rfl

/-- `PaperLib.Matrix.pythagoreanReflectionVec` sends an anisotropic vector $w$ to $-w$. -/
theorem pythagoreanReflectionVec_self {w : Fin 3 → F}
    (hw : QuadraticForm.pythagoreanForm F w ≠ 0) :
    pythagoreanReflectionVec w w = -w := by
  rw [pythagoreanReflectionVec_def, QuadraticForm.pythagoreanBilin_self,
    mul_div_cancel_right₀ _ hw]
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]; ring

variable (F) in
/-- Standard-basis $3 \times 3$ matrix of `PaperLib.Matrix.pythagoreanReflectionVec w`. -/
def pythagoreanReflectionMatrix (w : Fin 3 → F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j ↦ pythagoreanReflectionVec w (Pi.single j 1) i

/-- Defining formula for `PaperLib.Matrix.pythagoreanReflectionMatrix`. -/
theorem pythagoreanReflectionMatrix_def (w : Fin 3 → F) :
    pythagoreanReflectionMatrix F w =
      Matrix.of fun i j ↦ pythagoreanReflectionVec w (Pi.single j 1) i := by rfl

/-- Explicit $(i, j)$-entry formula for `PaperLib.Matrix.pythagoreanReflectionMatrix`. -/
theorem pythagoreanReflectionMatrix_apply (w : Fin 3 → F) (i j : Fin 3) :
    pythagoreanReflectionMatrix F w i j =
      (1 : Matrix (Fin 3) (Fin 3) F) i j -
        (2 * (pythagoreanGram F *ᵥ w) j / QuadraticForm.pythagoreanForm F w) * w i := by
  rw [pythagoreanReflectionMatrix_def, Matrix.of_apply, pythagoreanReflectionVec_def,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← dotProduct_pythagoreanGram_mulVec]
  have h1 : (Pi.single j (1 : F) : Fin 3 → F) i = (1 : Matrix (Fin 3) (Fin 3) F) i j := by
    fin_cases i <;> fin_cases j <;> simp
  have h2 : (Pi.single j (1 : F) : Fin 3 → F) ⬝ᵥ (pythagoreanGram F *ᵥ w) =
      (pythagoreanGram F *ᵥ w) j := by simp
  rw [h1, h2]

@[simp] theorem pythagoreanReflectionMatrix_mulVec (w x : Fin 3 → F) :
    pythagoreanReflectionMatrix F w *ᵥ x = pythagoreanReflectionVec w x := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [pythagoreanReflectionMatrix_def, Matrix.of_apply, pythagoreanReflectionVec_def,
    QuadraticForm.pythagoreanBilin_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.single_eq_same,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, one_mul, div_eq_mul_inv] <;>
    ring

/-- For an anisotropic vector $w$, `PaperLib.Matrix.pythagoreanReflectionMatrix F w` is an
involution. -/
theorem pythagoreanReflectionMatrix_mul_self {w : Fin 3 → F}
    (hw : QuadraticForm.pythagoreanForm F w ≠ 0) :
    pythagoreanReflectionMatrix F w * pythagoreanReflectionMatrix F w = 1 := by
  rw [Matrix.ext_iff_mulVec]; intro x
  rw [← Matrix.mulVec_mulVec, pythagoreanReflectionMatrix_mulVec,
    pythagoreanReflectionMatrix_mulVec, Matrix.one_mulVec]
  set c : F := 2 * QuadraticForm.pythagoreanBilin F x w / QuadraticForm.pythagoreanForm F w
  have hc : c * QuadraticForm.pythagoreanForm F w = 2 * QuadraticForm.pythagoreanBilin F x w :=
    div_mul_cancel₀ _ hw
  rw [pythagoreanReflectionVec_def, pythagoreanReflectionVec_def,
    QuadraticForm.pythagoreanBilin_sub_left, QuadraticForm.pythagoreanBilin_smul_left,
    QuadraticForm.pythagoreanBilin_self, hc]
  have hcoeff :
      2 * (QuadraticForm.pythagoreanBilin F x w - 2 * QuadraticForm.pythagoreanBilin F x w) /
        QuadraticForm.pythagoreanForm F w = -c := by
    rw [show 2 * (QuadraticForm.pythagoreanBilin F x w -
      2 * QuadraticForm.pythagoreanBilin F x w) =
      -(2 * QuadraticForm.pythagoreanBilin F x w) by ring, neg_div]
  rw [hcoeff]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- For an anisotropic vector $w$, `PaperLib.Matrix.pythagoreanReflectionMatrix F w` preserves
`PaperLib.QuadraticForm.pythagoreanForm`. -/
theorem pythagoreanForm_pythagoreanReflectionMatrix_mulVec {w : Fin 3 → F}
    (hw : QuadraticForm.pythagoreanForm F w ≠ 0) (x : Fin 3 → F) :
    QuadraticForm.pythagoreanForm F (pythagoreanReflectionMatrix F w *ᵥ x) =
      QuadraticForm.pythagoreanForm F x := by
  rw [pythagoreanReflectionMatrix_mulVec, pythagoreanReflectionVec_def]
  set c : F := 2 * QuadraticForm.pythagoreanBilin F x w / QuadraticForm.pythagoreanForm F w
  have hc : c * QuadraticForm.pythagoreanForm F w = 2 * QuadraticForm.pythagoreanBilin F x w :=
    div_mul_cancel₀ _ hw
  have hexp :
      QuadraticForm.pythagoreanForm F (x - c • w) =
        QuadraticForm.pythagoreanForm F x - 2 * c * QuadraticForm.pythagoreanBilin F x w +
          c * (c * QuadraticForm.pythagoreanForm F w) := by
    simp only [QuadraticForm.pythagoreanForm_apply, QuadraticForm.pythagoreanBilin_def,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hexp, hc]; ring

/-- `PaperLib.Matrix.pythagoreanReflectionMatrix` bundled in `Matrix.GeneralLinearGroup (Fin 3) F`
for an anisotropic vector $w$. -/
def pythagoreanReflectionGL {w : Fin 3 → F}
    (hw : QuadraticForm.pythagoreanForm F w ≠ 0) : Matrix.GeneralLinearGroup (Fin 3) F :=
  ⟨pythagoreanReflectionMatrix F w, pythagoreanReflectionMatrix F w,
    pythagoreanReflectionMatrix_mul_self hw, pythagoreanReflectionMatrix_mul_self hw⟩

@[simp] theorem coe_pythagoreanReflectionGL {w : Fin 3 → F}
    (hw : QuadraticForm.pythagoreanForm F w ≠ 0) :
    ((pythagoreanReflectionGL hw : Matrix.GeneralLinearGroup (Fin 3) F) :
      Matrix (Fin 3) (Fin 3) F) = pythagoreanReflectionMatrix F w := by rfl

/-- `PaperLib.Matrix.pythagoreanReflectionMatrix` bundled in
`PaperLib.Matrix.pythagoreanOrthogonalGroup F` for an anisotropic vector $w$. -/
def pythagoreanReflectionOrthogonal {w : Fin 3 → F}
    (hw : QuadraticForm.pythagoreanForm F w ≠ 0) : pythagoreanOrthogonalGroup F :=
  ⟨pythagoreanReflectionGL hw, pythagoreanForm_pythagoreanReflectionMatrix_mulVec hw⟩

@[simp] theorem coe_pythagoreanReflectionOrthogonal {w : Fin 3 → F}
    (hw : QuadraticForm.pythagoreanForm F w ≠ 0) :
    (pythagoreanReflectionOrthogonal hw : Matrix.GeneralLinearGroup (Fin 3) F) =
      pythagoreanReflectionGL hw := by rfl

@[simp] theorem pythagoreanReflectionOrthogonal_mul_self {w : Fin 3 → F}
    (hw : QuadraticForm.pythagoreanForm F w ≠ 0) :
    pythagoreanReflectionOrthogonal hw * pythagoreanReflectionOrthogonal hw = 1 :=
  Subtype.ext (Units.ext (pythagoreanReflectionMatrix_mul_self hw))

@[simp] theorem pythagoreanReflectionOrthogonal_inv {w : Fin 3 → F}
    (hw : QuadraticForm.pythagoreanForm F w ≠ 0) :
    (pythagoreanReflectionOrthogonal hw)⁻¹ = pythagoreanReflectionOrthogonal hw :=
  inv_eq_of_mul_eq_one_right (pythagoreanReflectionOrthogonal_mul_self hw)

/-- Over a field of characteristic different from $2$,
`PaperLib.Matrix.pythagoreanReflectionOrthogonal hw` is nontrivial, hence has exact order $2$ in
`PaperLib.Matrix.pythagoreanOrthogonalGroup F`. -/
theorem pythagoreanReflectionOrthogonal_ne_one [NeZero (2 : F)] {w : Fin 3 → F}
    (hw : QuadraticForm.pythagoreanForm F w ≠ 0) :
    pythagoreanReflectionOrthogonal hw ≠ 1 := by
  intro h1
  have hact : (pythagoreanReflectionOrthogonal hw : pythagoreanOrthogonalGroup F) • w =
      (1 : pythagoreanOrthogonalGroup F) • w := congrArg (· • w) h1
  rw [one_smul, pythagoreanOrthogonalGroup_smul, coe_pythagoreanReflectionOrthogonal,
    coe_pythagoreanReflectionGL, pythagoreanReflectionMatrix_mulVec,
    pythagoreanReflectionVec_self hw] at hact
  have hw0 : w = 0 := by
    ext i; have hi := congrFun hact i; simp only [Pi.neg_apply] at hi
    have h2w : (2 : F) * w i = 0 := by linear_combination -hi
    exact (mul_eq_zero.mp h2w).resolve_left (NeZero.ne (2 : F))
  exact hw (by simp [hw0])

end ReflectionField

section ReflectionIntegrality

variable {D : Type*} [CommRing D] [IsDomain D] [NeZero (2 : D)]
variable {F : Type*} [Field F] [Algebra D F] [IsFractionRing D F]

/-- Conrad's integrality criterion: if $D$ is an integral domain with $2 \neq 0$, $F$ is its
fraction field, and $w \in D^3$ satisfies $Q(w) \in \{1, -1, 2, -2\}$, then there exists a unique
$A \in O_Q(D)$ whose image over $F$ is `PaperLib.Matrix.pythagoreanReflectionMatrix F (algebraMap D
F ∘ w)`. -/
theorem existsUnique_pythagoreanOrthogonalGroup_map_eq_reflection {w : Fin 3 → D}
    (hw : QuadraticForm.pythagoreanForm D w ∈ ({1, -1, 2, -2} : Set D)) :
    ∃! A : pythagoreanOrthogonalGroup D,
      ((A : Matrix.GeneralLinearGroup (Fin 3) D) : Matrix (Fin 3) (Fin 3) D).map (algebraMap D F) =
        pythagoreanReflectionMatrix F (algebraMap D F ∘ w) := by
  have hinj : Function.Injective (algebraMap D F) := IsFractionRing.injective D F
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap D F) 2]
    exact fun h0 ↦ NeZero.ne (2 : D) (hinj (h0.trans (map_zero _).symm))
  have hQF_eq : QuadraticForm.pythagoreanForm F (algebraMap D F ∘ w) =
      algebraMap D F (QuadraticForm.pythagoreanForm D w) :=
    QuadraticForm.pythagoreanForm_comp_ringHom (algebraMap D F) w
  have hQF_ne : QuadraticForm.pythagoreanForm F (algebraMap D F ∘ w) ≠ 0 := by
    rw [hQF_eq]; intro h0
    have hQD0 : QuadraticForm.pythagoreanForm D w = 0 := hinj (h0.trans (map_zero _).symm)
    rcases hw with h1 | hm1 | h2 | hm2
    · exact one_ne_zero (h1.symm.trans hQD0)
    · exact neg_ne_zero.mpr one_ne_zero (hm1.symm.trans hQD0)
    · exact NeZero.ne (2 : D) (h2.symm.trans hQD0)
    · exact neg_ne_zero.mpr (NeZero.ne (2 : D)) (hm2.symm.trans hQD0)
  have hgram_j : ∀ j : Fin 3,
      (pythagoreanGram F *ᵥ (algebraMap D F ∘ w)) j =
        algebraMap D F ((pythagoreanGram D *ᵥ w) j) := by
    intro j; fin_cases j <;> simp [pythagoreanGram_mulVec]
  have hex_scale : ∃ s : D, ∀ j : Fin 3,
      2 * (pythagoreanGram F *ᵥ (algebraMap D F ∘ w)) j /
          QuadraticForm.pythagoreanForm F (algebraMap D F ∘ w) =
        algebraMap D F (s * (pythagoreanGram D *ᵥ w) j) := by
    rcases hw with h1 | hm1 | h2 | hm2
    · exact ⟨2, fun j ↦ by rw [hQF_eq, h1, map_one, div_one, hgram_j, map_mul, map_ofNat]⟩
    · exact ⟨-2, fun j ↦ by
        rw [hQF_eq, hm1, map_neg, map_one, div_neg, div_one, hgram_j, map_mul, map_neg, map_ofNat,
          neg_mul]⟩
    · exact ⟨1, fun j ↦ by
        rw [hQF_eq, h2, map_ofNat, mul_div_cancel_left₀ _ h2F, hgram_j, one_mul]⟩
    · exact ⟨-1, fun j ↦ by
        rw [hQF_eq, hm2, map_neg, map_ofNat, div_neg, mul_div_cancel_left₀ _ h2F, hgram_j,
          neg_one_mul, map_neg]⟩
  obtain ⟨s, hs⟩ := hex_scale
  let M : Matrix (Fin 3) (Fin 3) D :=
    Matrix.of fun i j ↦ (1 : Matrix (Fin 3) (Fin 3) D) i j - s * (pythagoreanGram D *ᵥ w) j * w i
  have hM_map : M.map (algebraMap D F) = pythagoreanReflectionMatrix F (algebraMap D F ∘ w) := by
    ext i j; rw [Matrix.map_apply, pythagoreanReflectionMatrix_apply, hs j]
    have h1ij : algebraMap D F ((1 : Matrix (Fin 3) (Fin 3) D) i j) =
        (1 : Matrix (Fin 3) (Fin 3) F) i j := by fin_cases i <;> fin_cases j <;> simp
    simp only [M, Matrix.of_apply, map_sub, map_mul, Function.comp_apply, h1ij]
  have hMM : M * M = 1 := by
    have hF :
        (M * M).map (algebraMap D F) = (1 : Matrix (Fin 3) (Fin 3) D).map (algebraMap D F) := by
      rw [Matrix.map_mul, hM_map, pythagoreanReflectionMatrix_mul_self hQF_ne,
        Matrix.map_one (algebraMap D F) (map_zero _) (map_one _)]
    ext i j; exact hinj (by simpa only [Matrix.map_apply] using congrArg (fun X ↦ X i j) hF)
  have hMQ : ∀ v : Fin 3 → D,
      QuadraticForm.pythagoreanForm D (M *ᵥ v) = QuadraticForm.pythagoreanForm D v := by
    intro v; apply hinj
    rw [← QuadraticForm.pythagoreanForm_comp_ringHom (algebraMap D F),
      ← QuadraticForm.pythagoreanForm_comp_ringHom (algebraMap D F) v]
    have hmv : (algebraMap D F ∘ (M *ᵥ v)) = M.map (algebraMap D F) *ᵥ (algebraMap D F ∘ v) := by
      ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hmv, hM_map, pythagoreanForm_pythagoreanReflectionMatrix_mulVec hQF_ne]
  refine ⟨⟨⟨M, M, hMM, hMM⟩, hMQ⟩, hM_map, fun A hA ↦ ?_⟩
  apply Subtype.ext; apply Units.ext; ext i j; apply hinj
  simpa only [Matrix.map_apply] using congrArg (fun X ↦ X i j) (hA.trans hM_map.symm)

/-- Sharpness of $Q(w) \in \{\pm 1, \pm 2\}$ in
`PaperLib.Matrix.existsUnique_pythagoreanOrthogonalGroup_map_eq_reflection`: for $w = (2, 0, 1) \in
\mathbb{Z}^3$ with $Q(w) = 3$, the rational reflection $R_w$ does not descend to
`PaperLib.Matrix.pythagoreanOrthogonalGroup ℤ`. -/
theorem not_exists_pythagoreanOrthogonalGroup_int_reflection_two_zero_one :
    ¬ ∃ A : pythagoreanOrthogonalGroup ℤ,
      ((A : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ).map
        (Int.castRingHom ℚ) =
        pythagoreanReflectionMatrix ℚ (Int.castRingHom ℚ ∘ ![(2 : ℤ), 0, 1]) := by
  rintro ⟨A, hA⟩
  have h00 := congrArg (fun X ↦ X 0 0) hA
  simp only [Matrix.map_apply, Int.coe_castRingHom, pythagoreanReflectionMatrix_apply,
    pythagoreanGram_mulVec, QuadraticForm.pythagoreanForm_apply, Function.comp_apply,
    Matrix.one_apply_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h00
  norm_num at h00
  set m : ℤ := ((A : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 0 0
  have hm3 : (3 : ℚ) * (m : ℚ) = -5 := by linarith
  have hm_int : 3 * m = -5 := by exact_mod_cast hm3
  omega

end ReflectionIntegrality

/-! ### Section 4: Parabolic Reflections, Parabolic Berggren Matrices, and Hyperbolic Boosts -/

section ParabolicAndBoost

variable (R : Type*) [CommRing R]

/-- The parabolic reflection matrix $R_f \in M_3(R)$ associated with a parameter $f \in R$. -/
def parabolicReflMatrix (f : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of
    ![![-1, -2 * f, 2 * f],
      ![-2 * f, -2 * f ^ 2 + 1, 2 * f ^ 2],
      ![-2 * f, -2 * f ^ 2, 2 * f ^ 2 + 1]]

/-- Defining formula for `PaperLib.Matrix.parabolicReflMatrix`. -/
theorem parabolicReflMatrix_def (f : R) :
    parabolicReflMatrix R f =
      Matrix.of
        ![![-1, -2 * f, 2 * f],
          ![-2 * f, -2 * f ^ 2 + 1, 2 * f ^ 2],
          ![-2 * f, -2 * f ^ 2, 2 * f ^ 2 + 1]] := by rfl

/-- Over any field $F$, `PaperLib.Matrix.parabolicReflMatrix F f` coincides with Conrad's
reflection in $w = (1, f, f)$. -/
theorem parabolicReflMatrix_eq_reflection {F : Type*} [Field F] (f : F) :
    parabolicReflMatrix F f = pythagoreanReflectionMatrix F ![1, f, f] := by
  have hQ : QuadraticForm.pythagoreanForm F ![1, f, f] = 1 := by simp
  ext i j; rw [pythagoreanReflectionMatrix_apply, hQ, div_one]
  fin_cases i <;> fin_cases j <;>
    simp only [parabolicReflMatrix, pythagoreanGram_mulVec, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.one_apply, Fin.reduceEq,
      ↓reduceIte] <;>
    ring

variable {R}

@[simp] theorem parabolicReflMatrix_zero : parabolicReflMatrix R 0 = pythagoreanSignU R 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parabolicReflMatrix, pythagoreanSignU]

/-- `PaperLib.Matrix.parabolicReflMatrix R f` preserves `PaperLib.Matrix.pythagoreanGram`. -/
theorem parabolicReflMatrix_gram (f : R) :
    (parabolicReflMatrix R f)ᵀ * pythagoreanGram R * parabolicReflMatrix R f =
      pythagoreanGram R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [parabolicReflMatrix, pythagoreanGram_def, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.transpose_apply, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte] <;>
    ring

@[simp] theorem parabolicReflMatrix_mul_self (f : R) :
    parabolicReflMatrix R f * parabolicReflMatrix R f = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [parabolicReflMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.one_apply, Fin.reduceEq,
      ↓reduceIte] <;>
    ring

@[simp] theorem det_parabolicReflMatrix (f : R) : (parabolicReflMatrix R f).det = -1 := by
  simp only [parabolicReflMatrix, Matrix.det_fin_three, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

@[simp] theorem parabolicReflMatrix_inv (f : R) :
    (parabolicReflMatrix R f)⁻¹ = parabolicReflMatrix R f :=
  Matrix.inv_eq_right_inv (parabolicReflMatrix_mul_self f)

@[simp] theorem map_parabolicReflMatrix {S : Type*} [CommRing S] (φ : R →+* S) (f : R) :
    (parabolicReflMatrix R f).map φ = parabolicReflMatrix S (φ f) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parabolicReflMatrix, map_ofNat]

/-- Explicit coordinate action of `PaperLib.Matrix.parabolicReflMatrix R f` on $v \in R^3$. -/
theorem parabolicReflMatrix_mulVec (f : R) (v : Fin 3 → R) :
    parabolicReflMatrix R f *ᵥ v =
      ![-v 0 + 2 * f * (v 2 - v 1),
        -2 * f * v 0 + 2 * f ^ 2 * (v 2 - v 1) + v 1,
        -2 * f * v 0 + 2 * f ^ 2 * (v 2 - v 1) + v 2] := by
  ext i
  fin_cases i <;>
    simp only [parabolicReflMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

@[simp] theorem parabolicReflMatrix_mulVec_zero_one_one (f : R) :
    parabolicReflMatrix R f *ᵥ ![(0 : R), 1, 1] = ![0, 1, 1] := by
  rw [parabolicReflMatrix_mulVec]; ext i; fin_cases i <;> simp

/-- Parabolic translation identity $R_a R_b = R_{a - b} R_0$. -/
theorem parabolicReflMatrix_mul (a b : R) :
    parabolicReflMatrix R a * parabolicReflMatrix R b =
      parabolicReflMatrix R (a - b) * parabolicReflMatrix R 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [parabolicReflMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

/-- Additive composition identity $R_a R_0 R_b = R_{a + b}$ for parabolic reflections. -/
theorem parabolicReflMatrix_mul_zero_mul (a b : R) :
    parabolicReflMatrix R a * parabolicReflMatrix R 0 * parabolicReflMatrix R b =
      parabolicReflMatrix R (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [parabolicReflMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

variable (R) in
/-- `PaperLib.Matrix.parabolicReflMatrix` bundled in `Matrix.GeneralLinearGroup (Fin 3) R`. -/
def parabolicReflGL (f : R) : Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨parabolicReflMatrix R f, parabolicReflMatrix R f,
    parabolicReflMatrix_mul_self f, parabolicReflMatrix_mul_self f⟩

@[simp] theorem coe_parabolicReflGL (f : R) :
    ((parabolicReflGL R f : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      parabolicReflMatrix R f := by rfl

@[simp] theorem parabolicReflGL_mul_self (f : R) : parabolicReflGL R f * parabolicReflGL R f = 1 :=
  Units.ext (parabolicReflMatrix_mul_self f)

@[simp] theorem parabolicReflGL_inv (f : R) : (parabolicReflGL R f)⁻¹ = parabolicReflGL R f :=
  inv_eq_of_mul_eq_one_right (parabolicReflGL_mul_self f)

variable (R) in
/-- `PaperLib.Matrix.parabolicReflMatrix` bundled in `PaperLib.Matrix.pythagoreanOrthogonalGroup
R`. -/
def parabolicReflOrthogonal (f : R) : pythagoreanOrthogonalGroup R :=
  ⟨parabolicReflGL R f, pythagoreanForm_mulVec_of_gram (parabolicReflMatrix_gram f)⟩

@[simp] theorem coe_parabolicReflOrthogonal (f : R) :
    (parabolicReflOrthogonal R f : Matrix.GeneralLinearGroup (Fin 3) R) = parabolicReflGL R f :=
  by rfl

@[simp] theorem parabolicReflOrthogonal_mul_self (f : R) :
    parabolicReflOrthogonal R f * parabolicReflOrthogonal R f = 1 :=
  Subtype.ext (parabolicReflGL_mul_self f)

@[simp] theorem parabolicReflOrthogonal_inv (f : R) :
    (parabolicReflOrthogonal R f)⁻¹ = parabolicReflOrthogonal R f :=
  inv_eq_of_mul_eq_one_right (parabolicReflOrthogonal_mul_self f)

variable (R) in
/-- The parabolic Berggren matrix $M_f = R_f U_1 \in M_3(R)$ associated with $f \in R$. -/
def parabolicBerggrenMatrix (f : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of
    ![![-1, 2 * f, 2 * f],
      ![-2 * f, 2 * f ^ 2 - 1, 2 * f ^ 2],
      ![-2 * f, 2 * f ^ 2, 2 * f ^ 2 + 1]]

/-- Defining formula for `PaperLib.Matrix.parabolicBerggrenMatrix`. -/
theorem parabolicBerggrenMatrix_def (f : R) :
    parabolicBerggrenMatrix R f =
      Matrix.of
        ![![-1, 2 * f, 2 * f],
          ![-2 * f, 2 * f ^ 2 - 1, 2 * f ^ 2],
          ![-2 * f, 2 * f ^ 2, 2 * f ^ 2 + 1]] := by rfl

/-- Factorization $M_f = R_f U_1$ of `PaperLib.Matrix.parabolicBerggrenMatrix`. -/
theorem parabolicBerggrenMatrix_eq_mul_signU0 (f : R) :
    parabolicBerggrenMatrix R f = parabolicReflMatrix R f * pythagoreanSignU R 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [parabolicBerggrenMatrix, parabolicReflMatrix, pythagoreanSignU, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte] <;>
    ring

variable (R) in
/-- Explicit inverse matrix $M_f^{-1} = U_1 R_f$ of `PaperLib.Matrix.parabolicBerggrenMatrix`. -/
def parabolicBerggrenInvMatrix (f : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of
    ![![-1, -2 * f, 2 * f],
      ![2 * f, 2 * f ^ 2 - 1, -2 * f ^ 2],
      ![-2 * f, -2 * f ^ 2, 2 * f ^ 2 + 1]]

/-- Defining formula for `PaperLib.Matrix.parabolicBerggrenInvMatrix`. -/
theorem parabolicBerggrenInvMatrix_def (f : R) :
    parabolicBerggrenInvMatrix R f =
      Matrix.of
        ![![-1, -2 * f, 2 * f],
          ![2 * f, 2 * f ^ 2 - 1, -2 * f ^ 2],
          ![-2 * f, -2 * f ^ 2, 2 * f ^ 2 + 1]] := by rfl

/-- Factorization $M_f^{-1} = U_1 R_f$ of `PaperLib.Matrix.parabolicBerggrenInvMatrix`. -/
theorem parabolicBerggrenInvMatrix_eq_signU0_mul (f : R) :
    parabolicBerggrenInvMatrix R f = pythagoreanSignU R 0 * parabolicReflMatrix R f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [parabolicBerggrenInvMatrix, parabolicReflMatrix, pythagoreanSignU, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte] <;>
    ring

@[simp] theorem parabolicBerggrenMatrix_mul_inv (f : R) :
    parabolicBerggrenMatrix R f * parabolicBerggrenInvMatrix R f = 1 := by
  rw [parabolicBerggrenMatrix_eq_mul_signU0, parabolicBerggrenInvMatrix_eq_signU0_mul]
  calc
    (parabolicReflMatrix R f * pythagoreanSignU R 0) *
        (pythagoreanSignU R 0 * parabolicReflMatrix R f) =
        parabolicReflMatrix R f * (pythagoreanSignU R 0 * pythagoreanSignU R 0) *
          parabolicReflMatrix R f := by simp only [Matrix.mul_assoc]
    _ = 1 := by simp

@[simp] theorem parabolicBerggrenInvMatrix_mul (f : R) :
    parabolicBerggrenInvMatrix R f * parabolicBerggrenMatrix R f = 1 := by
  rw [parabolicBerggrenMatrix_eq_mul_signU0, parabolicBerggrenInvMatrix_eq_signU0_mul]
  calc
    (pythagoreanSignU R 0 * parabolicReflMatrix R f) *
        (parabolicReflMatrix R f * pythagoreanSignU R 0) =
        pythagoreanSignU R 0 * (parabolicReflMatrix R f * parabolicReflMatrix R f) *
          pythagoreanSignU R 0 := by simp only [Matrix.mul_assoc]
    _ = 1 := by simp

@[simp] theorem det_parabolicBerggrenMatrix (f : R) : (parabolicBerggrenMatrix R f).det = 1 := by
  rw [parabolicBerggrenMatrix_eq_mul_signU0, Matrix.det_mul, det_parabolicReflMatrix]
  simp [pythagoreanSignU, Fin.prod_univ_three]

@[simp] theorem parabolicBerggrenMatrix_inv (f : R) :
    (parabolicBerggrenMatrix R f)⁻¹ = parabolicBerggrenInvMatrix R f :=
  Matrix.inv_eq_right_inv (parabolicBerggrenMatrix_mul_inv f)

/-- `PaperLib.Matrix.parabolicBerggrenMatrix R f` preserves `PaperLib.Matrix.pythagoreanGram`. -/
theorem parabolicBerggrenMatrix_gram (f : R) :
    (parabolicBerggrenMatrix R f)ᵀ * pythagoreanGram R * parabolicBerggrenMatrix R f =
      pythagoreanGram R := by
  rw [parabolicBerggrenMatrix_eq_mul_signU0, Matrix.transpose_mul, pythagoreanSignU_transpose]
  calc
    pythagoreanSignU R 0 * (parabolicReflMatrix R f)ᵀ * pythagoreanGram R *
        (parabolicReflMatrix R f * pythagoreanSignU R 0)
      = pythagoreanSignU R 0 *
          ((parabolicReflMatrix R f)ᵀ * pythagoreanGram R * parabolicReflMatrix R f) *
          pythagoreanSignU R 0 := by simp only [Matrix.mul_assoc]
    _ = pythagoreanSignU R 0 * pythagoreanGram R * pythagoreanSignU R 0 := by
          rw [parabolicReflMatrix_gram]
    _ = pythagoreanGram R := by
          simpa only [pythagoreanSignU_transpose] using pythagoreanSignU_gram 0

@[simp] theorem map_parabolicBerggrenMatrix {S : Type*} [CommRing S] (φ : R →+* S) (f : R) :
    (parabolicBerggrenMatrix R f).map φ = parabolicBerggrenMatrix S (φ f) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parabolicBerggrenMatrix, map_ofNat]

@[simp] theorem map_parabolicBerggrenInvMatrix {S : Type*} [CommRing S] (φ : R →+* S) (f : R) :
    (parabolicBerggrenInvMatrix R f).map φ = parabolicBerggrenInvMatrix S (φ f) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parabolicBerggrenInvMatrix, map_ofNat]

/-- Explicit coordinate action of `PaperLib.Matrix.parabolicBerggrenMatrix R f` on $v \in R^3$. -/
theorem parabolicBerggrenMatrix_mulVec (f : R) (v : Fin 3 → R) :
    parabolicBerggrenMatrix R f *ᵥ v =
      ![-v 0 + 2 * f * (v 2 + v 1),
        -2 * f * v 0 + 2 * f ^ 2 * (v 2 + v 1) - v 1,
        -2 * f * v 0 + 2 * f ^ 2 * (v 2 + v 1) + v 2] := by
  rw [parabolicBerggrenMatrix_eq_mul_signU0, ← Matrix.mulVec_mulVec, pythagoreanSignU_zero_mulVec,
    parabolicReflMatrix_mulVec]
  ext i; fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)

/-- Explicit coordinate action of `PaperLib.Matrix.parabolicBerggrenInvMatrix R f` on $v \in R^3$.
-/
theorem parabolicBerggrenInvMatrix_mulVec (f : R) (v : Fin 3 → R) :
    parabolicBerggrenInvMatrix R f *ᵥ v =
      ![-v 0 + 2 * f * (v 2 - v 1),
        2 * f * v 0 - 2 * f ^ 2 * (v 2 - v 1) - v 1,
        -2 * f * v 0 + 2 * f ^ 2 * (v 2 - v 1) + v 2] := by
  rw [parabolicBerggrenInvMatrix_eq_signU0_mul, ← Matrix.mulVec_mulVec, parabolicReflMatrix_mulVec,
    pythagoreanSignU_zero_mulVec]
  ext i
  (fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons])
  ring

variable (R) in
/-- `PaperLib.Matrix.parabolicBerggrenMatrix` bundled in `Matrix.GeneralLinearGroup (Fin 3) R`. -/
def parabolicBerggrenGL (f : R) : Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨parabolicBerggrenMatrix R f, parabolicBerggrenInvMatrix R f,
    parabolicBerggrenMatrix_mul_inv f, parabolicBerggrenInvMatrix_mul f⟩

@[simp] theorem coe_parabolicBerggrenGL (f : R) :
    ((parabolicBerggrenGL R f : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      parabolicBerggrenMatrix R f := by rfl

/-- Matrix coercion of the inverse of `PaperLib.Matrix.parabolicBerggrenGL`. -/
theorem coe_parabolicBerggrenGL_inv (f : R) :
    (((parabolicBerggrenGL R f)⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) :
      Matrix (Fin 3) (Fin 3) R) = parabolicBerggrenInvMatrix R f := by rfl

variable (R) in
/-- `PaperLib.Matrix.parabolicBerggrenMatrix` bundled in
`PaperLib.Matrix.pythagoreanOrthogonalGroup R`. -/
def parabolicBerggrenOrthogonal (f : R) : pythagoreanOrthogonalGroup R :=
  ⟨parabolicBerggrenGL R f, pythagoreanForm_mulVec_of_gram (parabolicBerggrenMatrix_gram f)⟩

@[simp] theorem coe_parabolicBerggrenOrthogonal (f : R) :
    (parabolicBerggrenOrthogonal R f : Matrix.GeneralLinearGroup (Fin 3) R) =
      parabolicBerggrenGL R f := by rfl

/-- `GL₃(R)` coercion of the inverse of `PaperLib.Matrix.parabolicBerggrenOrthogonal`. -/
theorem coe_parabolicBerggrenOrthogonal_inv (f : R) :
    (((parabolicBerggrenOrthogonal R f)⁻¹ : pythagoreanOrthogonalGroup R) :
      Matrix.GeneralLinearGroup (Fin 3) R) = (parabolicBerggrenGL R f)⁻¹ := by rfl

end ParabolicAndBoost

section Boost

variable (K : Type*) [Field K]

/-- The hyperbolic boost matrix $T_c \in M_3(K)$ associated with $c \in K^\times$. -/
def pythagoreanBoostMatrix (c : Kˣ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of
    ![![1, 0, 0],
      ![0, ((c : K) + ↑c⁻¹) / 2, ((c : K) - ↑c⁻¹) / 2],
      ![0, ((c : K) - ↑c⁻¹) / 2, ((c : K) + ↑c⁻¹) / 2]]

/-- Defining formula for `PaperLib.Matrix.pythagoreanBoostMatrix`. -/
theorem pythagoreanBoostMatrix_def (c : Kˣ) :
    pythagoreanBoostMatrix K c =
      Matrix.of
        ![![1, 0, 0],
          ![0, ((c : K) + ↑c⁻¹) / 2, ((c : K) - ↑c⁻¹) / 2],
          ![0, ((c : K) - ↑c⁻¹) / 2, ((c : K) + ↑c⁻¹) / 2]] := by rfl

variable {K}

section BoostCharNeTwo

variable [NeZero (2 : K)]

@[simp] theorem pythagoreanBoostMatrix_one : pythagoreanBoostMatrix K 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pythagoreanBoostMatrix]

/-- Multiplicativity $T_a T_b = T_{a b}$ of hyperbolic boosts when $\mathrm{char}(K) \neq 2$. -/
theorem pythagoreanBoostMatrix_mul (a b : Kˣ) :
    pythagoreanBoostMatrix K a * pythagoreanBoostMatrix K b = pythagoreanBoostMatrix K (a * b) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pythagoreanBoostMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Units.val_mul,
      Units.val_inv_eq_inv_val] <;>
    (field_simp; ring)

@[simp] theorem pythagoreanBoostMatrix_mul_inv (c : Kˣ) :
    pythagoreanBoostMatrix K c * pythagoreanBoostMatrix K c⁻¹ = 1 := by
  rw [pythagoreanBoostMatrix_mul, mul_inv_cancel, pythagoreanBoostMatrix_one]

@[simp] theorem pythagoreanBoostMatrix_inv_mul (c : Kˣ) :
    pythagoreanBoostMatrix K c⁻¹ * pythagoreanBoostMatrix K c = 1 := by
  rw [pythagoreanBoostMatrix_mul, inv_mul_cancel, pythagoreanBoostMatrix_one]

@[simp] theorem det_pythagoreanBoostMatrix (c : Kˣ) : (pythagoreanBoostMatrix K c).det = 1 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  simp only [pythagoreanBoostMatrix, Matrix.det_fin_three, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Units.val_inv_eq_inv_val]
  field_simp; ring

/-- `PaperLib.Matrix.pythagoreanBoostMatrix K c` preserves `PaperLib.Matrix.pythagoreanGram` when
$\mathrm{char}(K) \neq 2$. -/
theorem pythagoreanBoostMatrix_gram (c : Kˣ) :
    (pythagoreanBoostMatrix K c)ᵀ * pythagoreanGram K * pythagoreanBoostMatrix K c =
      pythagoreanGram K := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pythagoreanBoostMatrix, pythagoreanGram_def, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.transpose_apply, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte, Units.val_inv_eq_inv_val] <;>
    (field_simp; ring)

@[simp] theorem pythagoreanBoostMatrix_mulVec_zero_one_one (c : Kˣ) :
    pythagoreanBoostMatrix K c *ᵥ ![(0 : K), 1, 1] = ![0, (c : K), (c : K)] := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  ext i
  fin_cases i <;>
    simp only [pythagoreanBoostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Units.val_inv_eq_inv_val] <;>
    (field_simp; ring)

end BoostCharNeTwo

/-- Image of `PaperLib.Matrix.pythagoreanBoostMatrix K c` in $M_3(S)$ for any $K$-algebra $S$. -/
def algebraPythagoreanBoostMatrix (S : Type*) [CommRing S] [Algebra K S] (c : Kˣ) :
    Matrix (Fin 3) (Fin 3) S :=
  (pythagoreanBoostMatrix K c).map (algebraMap K S)

/-- Defining formula for `PaperLib.Matrix.algebraPythagoreanBoostMatrix`. -/
theorem algebraPythagoreanBoostMatrix_def (S : Type*) [CommRing S] [Algebra K S] (c : Kˣ) :
    algebraPythagoreanBoostMatrix S c = (pythagoreanBoostMatrix K c).map (algebraMap K S) := by rfl

section AlgebraBoostCharNeTwo

variable [NeZero (2 : K)] (S : Type*) [CommRing S] [Algebra K S]

@[simp] theorem algebraPythagoreanBoostMatrix_one :
    algebraPythagoreanBoostMatrix S (1 : Kˣ) = 1 := by
  rw [algebraPythagoreanBoostMatrix_def, pythagoreanBoostMatrix_one,
    Matrix.map_one (algebraMap K S) (map_zero _) (map_one _)]

/-- Multiplicativity of `PaperLib.Matrix.algebraPythagoreanBoostMatrix` in $M_3(S)$. -/
theorem algebraPythagoreanBoostMatrix_mul (a b : Kˣ) :
    algebraPythagoreanBoostMatrix S a * algebraPythagoreanBoostMatrix S b =
      algebraPythagoreanBoostMatrix S (a * b) := by
  rw [algebraPythagoreanBoostMatrix_def, algebraPythagoreanBoostMatrix_def,
    algebraPythagoreanBoostMatrix_def, ← Matrix.map_mul, pythagoreanBoostMatrix_mul]

@[simp] theorem algebraPythagoreanBoostMatrix_mul_inv (c : Kˣ) :
    algebraPythagoreanBoostMatrix S c * algebraPythagoreanBoostMatrix S c⁻¹ = 1 := by
  rw [algebraPythagoreanBoostMatrix_mul, mul_inv_cancel, algebraPythagoreanBoostMatrix_one]

@[simp] theorem algebraPythagoreanBoostMatrix_inv_mul (c : Kˣ) :
    algebraPythagoreanBoostMatrix S c⁻¹ * algebraPythagoreanBoostMatrix S c = 1 := by
  rw [algebraPythagoreanBoostMatrix_mul, inv_mul_cancel, algebraPythagoreanBoostMatrix_one]

@[simp] theorem algebraPythagoreanBoostMatrix_inv (c : Kˣ) :
    (algebraPythagoreanBoostMatrix S c)⁻¹ = algebraPythagoreanBoostMatrix S c⁻¹ :=
  Matrix.inv_eq_right_inv (algebraPythagoreanBoostMatrix_mul_inv S c)

@[simp] theorem det_algebraPythagoreanBoostMatrix (c : Kˣ) :
    (algebraPythagoreanBoostMatrix S c).det = 1 := by
  rw [algebraPythagoreanBoostMatrix_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    det_pythagoreanBoostMatrix, map_one]

/-- `PaperLib.Matrix.algebraPythagoreanBoostMatrix S c` preserves `PaperLib.Matrix.pythagoreanGram
S`. -/
theorem algebraPythagoreanBoostMatrix_gram (c : Kˣ) :
    (algebraPythagoreanBoostMatrix S c)ᵀ * pythagoreanGram S * algebraPythagoreanBoostMatrix S c =
      pythagoreanGram S := by
  rw [algebraPythagoreanBoostMatrix_def, ← Matrix.transpose_map,
    ← map_pythagoreanGram (algebraMap K S), ← Matrix.map_mul, ← Matrix.map_mul,
    pythagoreanBoostMatrix_gram]

/-- Action of `PaperLib.Matrix.algebraPythagoreanBoostMatrix S c` on the isotropic vector $(0, 1,
1)$. -/
@[simp] theorem algebraPythagoreanBoostMatrix_mulVec_zero_one_one (c : Kˣ) :
    algebraPythagoreanBoostMatrix S c *ᵥ ![(0 : S), 1, 1] =
      ![0, algebraMap K S c, algebraMap K S c] := by
  ext i
  have hi := congrArg (algebraMap K S) (congrFun (pythagoreanBoostMatrix_mulVec_zero_one_one c) i)
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
  rw [algebraPythagoreanBoostMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simpa [map_add, map_mul] using hi

/-- `PaperLib.Matrix.algebraPythagoreanBoostMatrix` bundled in `Matrix.GeneralLinearGroup (Fin 3)
S`. -/
def algebraPythagoreanBoostGL (c : Kˣ) : Matrix.GeneralLinearGroup (Fin 3) S :=
  ⟨algebraPythagoreanBoostMatrix S c, algebraPythagoreanBoostMatrix S c⁻¹,
    algebraPythagoreanBoostMatrix_mul_inv S c, algebraPythagoreanBoostMatrix_inv_mul S c⟩

@[simp] theorem coe_algebraPythagoreanBoostGL (c : Kˣ) :
    ((algebraPythagoreanBoostGL S c : Matrix.GeneralLinearGroup (Fin 3) S) :
      Matrix (Fin 3) (Fin 3) S) = algebraPythagoreanBoostMatrix S c := by rfl

@[simp] theorem algebraPythagoreanBoostGL_one : algebraPythagoreanBoostGL S (1 : Kˣ) = 1 :=
  Units.ext (algebraPythagoreanBoostMatrix_one S)

/-- Multiplicativity of `PaperLib.Matrix.algebraPythagoreanBoostGL`. -/
theorem algebraPythagoreanBoostGL_mul (a b : Kˣ) :
    algebraPythagoreanBoostGL S a * algebraPythagoreanBoostGL S b =
      algebraPythagoreanBoostGL S (a * b) :=
  Units.ext (algebraPythagoreanBoostMatrix_mul S a b)

@[simp] theorem algebraPythagoreanBoostGL_inv (c : Kˣ) :
    (algebraPythagoreanBoostGL S c)⁻¹ = algebraPythagoreanBoostGL S c⁻¹ := Units.ext rfl

/-- `PaperLib.Matrix.algebraPythagoreanBoostMatrix` bundled in
`PaperLib.Matrix.pythagoreanOrthogonalGroup S`. -/
def algebraPythagoreanBoostOrthogonal (c : Kˣ) : pythagoreanOrthogonalGroup S :=
  ⟨algebraPythagoreanBoostGL S c,
    pythagoreanForm_mulVec_of_gram (algebraPythagoreanBoostMatrix_gram S c)⟩

@[simp] theorem coe_algebraPythagoreanBoostOrthogonal (c : Kˣ) :
    (algebraPythagoreanBoostOrthogonal S c : Matrix.GeneralLinearGroup (Fin 3) S) =
      algebraPythagoreanBoostGL S c := by rfl

@[simp] theorem algebraPythagoreanBoostOrthogonal_one :
    algebraPythagoreanBoostOrthogonal S (1 : Kˣ) = 1 :=
  Subtype.ext (algebraPythagoreanBoostGL_one S)

/-- Multiplicativity of `PaperLib.Matrix.algebraPythagoreanBoostOrthogonal`. -/
theorem algebraPythagoreanBoostOrthogonal_mul (a b : Kˣ) :
    algebraPythagoreanBoostOrthogonal S a * algebraPythagoreanBoostOrthogonal S b =
      algebraPythagoreanBoostOrthogonal S (a * b) :=
  Subtype.ext (algebraPythagoreanBoostGL_mul S a b)

@[simp] theorem algebraPythagoreanBoostOrthogonal_inv (c : Kˣ) :
    (algebraPythagoreanBoostOrthogonal S c)⁻¹ = algebraPythagoreanBoostOrthogonal S c⁻¹ :=
  Subtype.ext (algebraPythagoreanBoostGL_inv S c)

end AlgebraBoostCharNeTwo

end Boost

end Matrix

end PaperLib
