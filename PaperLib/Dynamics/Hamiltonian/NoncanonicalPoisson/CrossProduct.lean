module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Three-Dimensional Cross-Product Poisson Operators, Helicity, and Jacobi Equivalence

Under standard Lean axioms, coordinate vector calculus and algebraic–analytic theory for
skew-symmetric
$3 \times 3$ operator fields on $\mathbb{R}^3$ (`Fin 3 → ℝ`), reusing the hat map
`TauCeti.crossProductMatrix`.

## Main declarations

- **Axial vector inversion**: `PaperLib.Dynamics.skewAxialVec`,
  `PaperLib.Dynamics.skewAxialVec_crossProductMatrix`,
  `PaperLib.Dynamics.crossProductMatrix_injective`,
  `PaperLib.Dynamics.eq_skewAxialVec_of_eq_crossProductMatrix`,
  `PaperLib.Dynamics.crossProductMatrix_skewAxialVec_of_transpose_eq_neg`,
  `PaperLib.Dynamics.crossProductMatrix_skewAxialVec_iff`,
  `PaperLib.Dynamics.crossProductMatrix_mulVec_self`,
  `PaperLib.Dynamics.crossProduct_apply_zero`, `PaperLib.Dynamics.crossProduct_apply_one`,
  `PaperLib.Dynamics.crossProduct_apply_two`.
- **3D operator fields**: `PaperLib.Dynamics.crossProductOperatorField`,
  `PaperLib.Dynamics.crossHamiltonianVec`,
  `PaperLib.Dynamics.crossBracket`, `PaperLib.Dynamics.skewOperatorAxialField`,
  `PaperLib.Dynamics.isSkewSymmetricOperatorField_crossProductOperatorField`,
  `PaperLib.Dynamics.isKernelField_crossProductOperatorField_self`,
  `PaperLib.Dynamics.noncanonicalHamiltonianVec_crossProductOperatorField`,
  `PaperLib.Dynamics.noncanonicalBracket_crossProductOperatorField`,
  `PaperLib.Dynamics.dotProduct_crossHamiltonianVec_self`,
  `PaperLib.Dynamics.dotProduct_grad_crossHamiltonianVec`,
  `PaperLib.Dynamics.IsSkewSymmetricOperatorField.eq_crossProductOperatorField`,
  `PaperLib.Dynamics.eq_skewOperatorAxialField_of_eq_crossProductOperatorField`,
`PaperLib.Dynamics.IsSkewSymmetricOperatorField.noncanonicalHamiltonianVec_eq_crossHamiltonianVec`.
- **Curl, helicity, and Frobenius condition**: `PaperLib.Dynamics.curl3D`,
  `PaperLib.Dynamics.curl3D_grad_eq_zero`,
  `PaperLib.Dynamics.curl3D_smul`, `PaperLib.Dynamics.curl3D_smul_grad`,
  `PaperLib.Dynamics.helicityDensity`,
  `PaperLib.Dynamics.SatisfiesFrobeniusHelicity`,
  `PaperLib.Dynamics.helicityDensity_smul_grad_eq_zero`,
  `PaperLib.Dynamics.satisfiesFrobeniusHelicity_smul_grad`.
- **Divergence & Liouville density**: `PaperLib.Dynamics.divergence_crossProduct`,
  `PaperLib.Dynamics.divergence_crossProduct_grad_eq_zero`,
  `PaperLib.Dynamics.inv_smul_crossHamiltonianVec_of_smul_grad`,
  `PaperLib.Dynamics.divergence_inv_smul_crossHamiltonianVec_eq_zero`,
  `PaperLib.Dynamics.isInvariantMeasureDensity_inv_crossHamiltonianVec_of_smul_grad`.
- **Jacobi–helicity equivalence**:
  `PaperLib.Dynamics.crossBracket_jacobi_eq_neg_helicity_mul_triple`,
  `PaperLib.Dynamics.jacobiator_crossProductOperatorField_eq_neg_helicity_mul_triple`,
  `PaperLib.Dynamics.jacobiator_crossProductOperatorField_coord`,
  `PaperLib.Dynamics.satisfiesJacobiIdentity_crossProductOperatorField_iff_helicity`,
  `PaperLib.Dynamics.isPoissonOperatorField_crossProductOperatorField_iff_helicity`,
  `PaperLib.Dynamics.IsSkewSymmetricOperatorField.isPoissonOperatorField_iff_helicity`.
- **3D witnesses**: `PaperLib.Dynamics.rigidBodyCasimir`, `PaperLib.Dynamics.rigidBodyKernelField`,
  `PaperLib.Dynamics.isPoissonOperatorField_rigidBody`,
  `PaperLib.Dynamics.isCasimirInvariant_rigidBodyCasimir`,
  `PaperLib.Dynamics.isInvariantMeasureDensity_one_rigidBody`,
  `PaperLib.Dynamics.contactHelicityField`,
  `PaperLib.Dynamics.helicityDensity_contactHelicityField`,
  `PaperLib.Dynamics.jacobiator_contactHelicityField_coord_eq_neg_two`,
  `PaperLib.Dynamics.not_isPoissonOperatorField_contactHelicityField`,
  `PaperLib.Dynamics.dotProduct_contactHelicityField_crossHamiltonianVec_eq_zero`.
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix Topology

/-! ### Axial vector inverse of `TauCeti.crossProductMatrix` -/

section AxialVector

variable {R : Type*} [CommRing R]

/-- Coordinate projections of the 3D cross product `a ⨯₃ b`. -/
@[simp, grind =] theorem crossProduct_apply_zero (a b : Fin 3 → R) :
    (a ⨯₃ b) 0 = a 1 * b 2 - a 2 * b 1 := by rfl

@[simp, grind =] theorem crossProduct_apply_one (a b : Fin 3 → R) :
    (a ⨯₃ b) 1 = a 2 * b 0 - a 0 * b 2 := by rfl

@[simp, grind =] theorem crossProduct_apply_two (a b : Fin 3 → R) :
    (a ⨯₃ b) 2 = a 0 * b 1 - a 1 * b 0 := by rfl

/-- Axial vector extracted from a $3 \times 3$ matrix `A`, inverting `TauCeti.crossProductMatrix`:
`[-A 1 2, A 0 2, -A 0 1]`. -/
@[expose]
def skewAxialVec (A : Matrix (Fin 3) (Fin 3) R) : Fin 3 → R := ![-A 1 2, A 0 2, -A 0 1]

theorem skewAxialVec_def (A : Matrix (Fin 3) (Fin 3) R) :
    skewAxialVec A = ![-A 1 2, A 0 2, -A 0 1] := by rfl

@[simp, grind =] theorem skewAxialVec_zero (A : Matrix (Fin 3) (Fin 3) R) :
    skewAxialVec A 0 = -A 1 2 := by rfl

@[simp, grind =] theorem skewAxialVec_one (A : Matrix (Fin 3) (Fin 3) R) :
    skewAxialVec A 1 = A 0 2 := by rfl

@[simp, grind =] theorem skewAxialVec_two (A : Matrix (Fin 3) (Fin 3) R) :
    skewAxialVec A 2 = -A 0 1 := by rfl

/-- `PaperLib.Dynamics.skewAxialVec` sends zero to zero, commutes with negation, and is additive. -/
@[simp] theorem skewAxialVec_zero_matrix : skewAxialVec (0 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem skewAxialVec_neg (A : Matrix (Fin 3) (Fin 3) R) :
    skewAxialVec (-A) = -skewAxialVec A := by ext i; fin_cases i <;> simp

theorem skewAxialVec_add (A B : Matrix (Fin 3) (Fin 3) R) :
    skewAxialVec (A + B) = skewAxialVec A + skewAxialVec B := by
  ext i; fin_cases i <;> simp <;> ring

/-- `PaperLib.Dynamics.skewAxialVec` is left-inverse to `TauCeti.crossProductMatrix R` over any
commutative ring. -/
@[simp, grind =] theorem skewAxialVec_crossProductMatrix (w : Fin 3 → R) :
    skewAxialVec (TauCeti.crossProductMatrix R w) = w := by
  ext i; fin_cases i <;> simp [TauCeti.crossProductMatrix_apply]

/-- `TauCeti.crossProductMatrix R` is injective over any commutative ring `R`. -/
theorem crossProductMatrix_injective : Function.Injective (TauCeti.crossProductMatrix R) :=
  Function.LeftInverse.injective skewAxialVec_crossProductMatrix

/-- Uniqueness of the axial vector representing a $3 \times 3$ matrix `A`. -/
theorem eq_skewAxialVec_of_eq_crossProductMatrix {A : Matrix (Fin 3) (Fin 3) R} {w : Fin 3 → R}
    (h : A = TauCeti.crossProductMatrix R w) : w = skewAxialVec A := by
  rw [h, skewAxialVec_crossProductMatrix]

/-- Every vector lies in the kernel of its own hat matrix over any commutative ring. -/
theorem crossProductMatrix_mulVec_self (w : Fin 3 → R) :
    (TauCeti.crossProductMatrix R w).mulVec w = 0 := by
  rw [TauCeti.crossProductMatrix_mulVec, cross_self]

/-- Every skew-symmetric $3 \times 3$ matrix over a characteristic-zero commutative domain is the
hat matrix of its axial vector. -/
theorem crossProductMatrix_skewAxialVec_of_transpose_eq_neg [IsDomain R] [CharZero R]
    {A : Matrix (Fin 3) (Fin 3) R} (hA : A.transpose = -A) :
    A = TauCeti.crossProductMatrix R (skewAxialVec A) := by
  have hanti : ∀ i j : Fin 3, A j i = -A i j := fun i j ↦ by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA i) j
  have hdiag : ∀ i : Fin 3, A i i = 0 := fun i ↦ by
    have h2 : (2 : R) * A i i = 0 := by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (hanti i i)
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [TauCeti.crossProductMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hdiag 0, hdiag 1, hdiag 2, hanti 0 1, hanti 0 2, hanti 1 2]

/-- Over a characteristic-zero commutative domain, a $3 \times 3$ matrix is skew-symmetric iff it
equals the hat matrix of its axial vector. -/
theorem crossProductMatrix_skewAxialVec_iff [IsDomain R] [CharZero R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    A.transpose = -A ↔ A = TauCeti.crossProductMatrix R (skewAxialVec A) :=
  ⟨crossProductMatrix_skewAxialVec_of_transpose_eq_neg, fun h ↦ by
    conv_lhs => rw [h]
    conv_rhs => rw [h]
    exact TauCeti.transpose_crossProductMatrix (skewAxialVec A)⟩

end AxialVector

/-! ### 3D cross-product operator fields and axial vector representation -/

section CrossOperatorFields

/-- The $3 \times 3$ skew-symmetric operator field associated to `w` via the hat map:
$J_w(x) = \widehat{w(x)}$. -/
@[expose]
def crossProductOperatorField (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ (w x)

theorem crossProductOperatorField_def (w : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    crossProductOperatorField w = fun x ↦ TauCeti.crossProductMatrix ℝ (w x) := by rfl

@[simp, grind =] theorem crossProductOperatorField_apply (w : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : crossProductOperatorField w x = TauCeti.crossProductMatrix ℝ (w x) := by rfl

/-- The 3D cross-product Hamiltonian vector field $X_{w, H}(x) = w(x) \times \nabla H(x)$. -/
@[expose]
noncomputable def crossHamiltonianVec (w : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (H : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := w x ⨯₃ grad H x

theorem crossHamiltonianVec_def (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (H : (Fin 3 → ℝ) → ℝ) :
    crossHamiltonianVec w H = fun x ↦ w x ⨯₃ grad H x := by rfl

@[simp, grind =] theorem crossHamiltonianVec_apply (w : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (H : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : crossHamiltonianVec w H x = w x ⨯₃ grad H x := by rfl

/-- The 3D cross-product bracket $\{f, g\}_w(x) = \nabla f(x) \cdot (w(x) \times \nabla g(x))$. -/
@[expose]
noncomputable def crossBracket (w : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (f g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ := dotProduct (grad f x) (w x ⨯₃ grad g x)

theorem crossBracket_def (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (f g : (Fin 3 → ℝ) → ℝ) :
    crossBracket w f g = fun x ↦ dotProduct (grad f x) (w x ⨯₃ grad g x) := by rfl

theorem crossBracket_apply (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (f g : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) : crossBracket w f g x = dotProduct (grad f x) (w x ⨯₃ grad g x) := by rfl

/-- The pointwise axial vector field extracted from a $3 \times 3$ operator field `J`. -/
@[expose]
def skewOperatorAxialField (J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ := skewAxialVec (J x)

theorem skewOperatorAxialField_def (J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    skewOperatorAxialField J = fun x ↦ skewAxialVec (J x) := by rfl

@[simp, grind =] theorem skewOperatorAxialField_apply
    (J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    skewOperatorAxialField J x = skewAxialVec (J x) := by rfl

/-- Every `crossProductOperatorField w` is pointwise skew-symmetric. -/
theorem isSkewSymmetricOperatorField_crossProductOperatorField (w : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    IsSkewSymmetricOperatorField (crossProductOperatorField w) :=
  fun x ↦ TauCeti.transpose_crossProductMatrix (w x)

/-- Every vector field `w` is a kernel field of its own cross-product operator field. -/
theorem isKernelField_crossProductOperatorField_self (w : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    IsKernelField (crossProductOperatorField w) w := fun x ↦ crossProductMatrix_mulVec_self (w x)

/-- `noncanonicalHamiltonianVec` of `crossProductOperatorField w` equals `crossHamiltonianVec`. -/
theorem noncanonicalHamiltonianVec_crossProductOperatorField (w : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (H : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    noncanonicalHamiltonianVec (crossProductOperatorField w) H x = crossHamiltonianVec w H x := by
  rw [noncanonicalHamiltonianVec_def, crossProductOperatorField_apply,
    TauCeti.crossProductMatrix_mulVec, crossHamiltonianVec_apply]

/-- `noncanonicalBracket` of `crossProductOperatorField w` equals `crossBracket w f g`. -/
theorem noncanonicalBracket_crossProductOperatorField (w : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (f g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    noncanonicalBracket (crossProductOperatorField w) f g x = crossBracket w f g x := by
  rw [noncanonicalBracket_apply, crossProductOperatorField_apply,
    TauCeti.crossProductMatrix_mulVec, crossBracket_apply]

/-- Antisymmetry of `PaperLib.Dynamics.crossBracket`. -/
theorem crossBracket_swap (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (f g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    crossBracket w f g x = -crossBracket w g f x := by
  rw [← noncanonicalBracket_crossProductOperatorField,
    ← noncanonicalBracket_crossProductOperatorField]
  exact (isSkewSymmetricOperatorField_crossProductOperatorField w).noncanonicalBracket_swap f g x

/-- Every observable commutes with itself under `PaperLib.Dynamics.crossBracket`. -/
theorem crossBracket_self (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    crossBracket w f f x = 0 := by
  rw [← noncanonicalBracket_crossProductOperatorField]
  exact (isSkewSymmetricOperatorField_crossProductOperatorField w).noncanonicalBracket_self f x

/-- Topological orthogonality constraint: `w x` is always orthogonal to $w(x) \times \nabla H(x)$,
independently of the Jacobi identity. -/
theorem dotProduct_crossHamiltonianVec_self (w : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (H : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    dotProduct (w x) (crossHamiltonianVec w H x) = 0 := dot_self_cross (w x) (grad H x)

/-- Energy conservation: `grad H x` is always orthogonal to $w(x) \times \nabla H(x)$. -/
theorem dotProduct_grad_crossHamiltonianVec (w : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (H : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    dotProduct (grad H x) (crossHamiltonianVec w H x) = 0 := dot_cross_self (w x) (grad H x)

/-- Every skew-symmetric $3 \times 3$ operator field `J` equals the cross-product operator field
of its axial vector field `skewOperatorAxialField J`. -/
theorem IsSkewSymmetricOperatorField.eq_crossProductOperatorField
    {J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (hJ : IsSkewSymmetricOperatorField J) :
    J = crossProductOperatorField (skewOperatorAxialField J) :=
  funext fun x ↦ crossProductMatrix_skewAxialVec_of_transpose_eq_neg (hJ x)

/-- Uniqueness of the axial vector field representing a $3 \times 3$ operator field `J`. -/
theorem eq_skewOperatorAxialField_of_eq_crossProductOperatorField
    {J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {w : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (h : J = crossProductOperatorField w) : w = skewOperatorAxialField J :=
  funext fun x ↦ eq_skewAxialVec_of_eq_crossProductMatrix (congrFun h x)

/-- Every skew-symmetric $3 \times 3$ Hamiltonian vector field has the cross-product form
$J(x)\,\nabla H(x) = w_J(x) \times \nabla H(x)$. -/
theorem IsSkewSymmetricOperatorField.noncanonicalHamiltonianVec_eq_crossHamiltonianVec
    {J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (hJ : IsSkewSymmetricOperatorField J)
    (H : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    noncanonicalHamiltonianVec J H x = crossHamiltonianVec (skewOperatorAxialField J) H x := by
  conv_lhs => rw [hJ.eq_crossProductOperatorField]
  exact noncanonicalHamiltonianVec_crossProductOperatorField (skewOperatorAxialField J) H x

end CrossOperatorFields

/-! ### 3D curl, helicity density, and Frobenius condition -/

section CurlAndHelicity

/-- The 3D coordinate curl of `F : (Fin 3 → ℝ) → Fin 3 → ℝ` at `x`:
$(\partial_1 F_2 - \partial_2 F_1,\; \partial_2 F_0 - \partial_0 F_2,\;
\partial_0 F_1 - \partial_1 F_0)$. -/
@[expose]
noncomputable def curl3D (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![partialDeriv 1 (fun y ↦ F y 2) x - partialDeriv 2 (fun y ↦ F y 1) x,
    partialDeriv 2 (fun y ↦ F y 0) x - partialDeriv 0 (fun y ↦ F y 2) x,
    partialDeriv 0 (fun y ↦ F y 1) x - partialDeriv 1 (fun y ↦ F y 0) x]

theorem curl3D_def (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    curl3D F x =
      ![partialDeriv 1 (fun y ↦ F y 2) x - partialDeriv 2 (fun y ↦ F y 1) x,
        partialDeriv 2 (fun y ↦ F y 0) x - partialDeriv 0 (fun y ↦ F y 2) x,
        partialDeriv 0 (fun y ↦ F y 1) x - partialDeriv 1 (fun y ↦ F y 0) x] := by rfl

@[simp, grind =] theorem curl3D_apply_zero (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    curl3D F x 0 = partialDeriv 1 (fun y ↦ F y 2) x - partialDeriv 2 (fun y ↦ F y 1) x := by rfl

@[simp, grind =] theorem curl3D_apply_one (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    curl3D F x 1 = partialDeriv 2 (fun y ↦ F y 0) x - partialDeriv 0 (fun y ↦ F y 2) x := by rfl

@[simp, grind =] theorem curl3D_apply_two (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    curl3D F x 2 = partialDeriv 0 (fun y ↦ F y 1) x - partialDeriv 1 (fun y ↦ F y 0) x := by rfl

/-- `PaperLib.Dynamics.curl3D` depends only on the germ of `F` at `x`. -/
theorem curl3D_congr_eventuallyEq {F G : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (h : F =ᶠ[𝓝 x] G) : curl3D F x = curl3D G x := by
  have hc : ∀ i : Fin 3, (fun y ↦ F y i) =ᶠ[𝓝 x] (fun y ↦ G y i) :=
    fun i ↦ h.mono fun _ hy ↦ congrFun hy i
  funext k; match k with
  | 0 => simp only [curl3D_apply_zero, partialDeriv_congr_eventuallyEq 1 (hc 2),
      partialDeriv_congr_eventuallyEq 2 (hc 1)]
  | 1 => simp only [curl3D_apply_one, partialDeriv_congr_eventuallyEq 2 (hc 0),
      partialDeriv_congr_eventuallyEq 0 (hc 2)]
  | 2 => simp only [curl3D_apply_two, partialDeriv_congr_eventuallyEq 0 (hc 1),
      partialDeriv_congr_eventuallyEq 1 (hc 0)]

/-- The curl of a constant vector field vanishes. -/
@[simp] theorem curl3D_const (c : Fin 3 → ℝ) (x : Fin 3 → ℝ) : curl3D (fun _ ↦ c) x = 0 := by
  ext i; fin_cases i <;> simp

/-- The curl of a gradient of a `C^2` scalar function vanishes at `x`. -/
theorem curl3D_grad_eq_zero {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    curl3D (grad f) x = 0 := by
  funext i; match i with
  | 0 => exact sub_eq_zero.mpr (partialDeriv_comm hf 1 2)
  | 1 => exact sub_eq_zero.mpr (partialDeriv_comm hf 2 0)
  | 2 => exact sub_eq_zero.mpr (partialDeriv_comm hf 0 1)

/-- Product rule for curl: $\nabla \times (\lambda F) = (\nabla \lambda) \times F +
\lambda (\nabla \times F)$ at a point of differentiability. -/
theorem curl3D_smul {lam : (Fin 3 → ℝ) → ℝ} {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hlam : DifferentiableAt ℝ lam x) (hF : DifferentiableAt ℝ F x) :
    curl3D (fun y ↦ lam y • F y) x = grad lam x ⨯₃ F x + lam x • curl3D F x := by
  have hFi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ F y i) x := differentiableAt_pi.mp hF
  have hpair : ∀ (a b : Fin 3),
      partialDeriv a (fun y ↦ lam y * F y b) x - partialDeriv b (fun y ↦ lam y * F y a) x =
        (partialDeriv a lam x * F x b - partialDeriv b lam x * F x a) +
          lam x * (partialDeriv a (fun y ↦ F y b) x - partialDeriv b (fun y ↦ F y a) x) :=
    fun a b ↦ by rw [partialDeriv_mul a hlam (hFi b), partialDeriv_mul b hlam (hFi a)]; ring
  funext i; match i with
  | 0 => exact hpair 1 2
  | 1 => exact hpair 2 0
  | 2 => exact hpair 0 1

/-- Curl of a scaled gradient: $\nabla \times (\lambda \nabla C) = (\nabla \lambda) \times
\nabla C$ when `lam` is differentiable and `C` is `C^2` at `x`. -/
theorem curl3D_smul_grad {lam C : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hlam : DifferentiableAt ℝ lam x) (hC : ContDiffAt ℝ 2 C x) :
    curl3D (fun y ↦ lam y • grad C y) x = grad lam x ⨯₃ grad C x := by
  have hgrad : DifferentiableAt ℝ (grad C) x :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_partialDeriv hC i
  rw [curl3D_smul hlam hgrad, curl3D_grad_eq_zero hC, smul_zero, add_zero]

/-- The helicity density $w(x) \cdot (\nabla \times w)(x)$ of a 3D vector field `w` at `x`. -/
@[expose]
noncomputable def helicityDensity (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct (w x) (curl3D w x)

theorem helicityDensity_def (w : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    helicityDensity w = fun x ↦ dotProduct (w x) (curl3D w x) := by rfl

theorem helicityDensity_apply (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    helicityDensity w x = dotProduct (w x) (curl3D w x) := by rfl

/-- Predicate stating that `w` satisfies the Frobenius zero-helicity integrability condition
$w(x) \cdot (\nabla \times w)(x) = 0$ everywhere on $\mathbb{R}^3$. -/
@[expose]
def SatisfiesFrobeniusHelicity (w : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ x, helicityDensity w x = 0

theorem satisfiesFrobeniusHelicity_def (w : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    SatisfiesFrobeniusHelicity w = (∀ x, helicityDensity w x = 0) := by rfl

@[grind =] theorem satisfiesFrobeniusHelicity_iff {w : (Fin 3 → ℝ) → Fin 3 → ℝ} :
    SatisfiesFrobeniusHelicity w ↔ ∀ x, helicityDensity w x = 0 := by rfl

/-- Every locally scaled gradient field $\lambda \nabla C$ has vanishing helicity density at `x`. -/
theorem helicityDensity_smul_grad_eq_zero {lam C : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hlam : DifferentiableAt ℝ lam x) (hC : ContDiffAt ℝ 2 C x) :
    helicityDensity (fun y ↦ lam y • grad C y) x = 0 := by
  rw [helicityDensity_apply, curl3D_smul_grad hlam hC, smul_dotProduct, dot_cross_self, smul_zero]

/-- Every globally scaled gradient field $\lambda \nabla C$ with differentiable $\lambda$ and
`C^2` scalar $C$ satisfies the Frobenius zero-helicity condition. -/
theorem satisfiesFrobeniusHelicity_smul_grad {lam C : (Fin 3 → ℝ) → ℝ}
    (hlam : Differentiable ℝ lam) (hC : ContDiff ℝ 2 C) :
    SatisfiesFrobeniusHelicity (fun y ↦ lam y • grad C y) :=
  fun x ↦ helicityDensity_smul_grad_eq_zero (hlam x) (hC.contDiffAt (x := x))

end CurlAndHelicity

/-! ### 3D divergence of cross products and inverse integrating-factor Liouville theorem -/

section DivergenceAndMeasure

/-- Vector-calculus identity: $\nabla \cdot (F \times G) = G \cdot (\nabla \times F) -
F \cdot (\nabla \times G)$ for differentiable 3D vector fields `F`, `G` at `x`. -/
theorem divergence_crossProduct {F G : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y ↦ F y ⨯₃ G y) x =
      dotProduct (G x) (curl3D F x) - dotProduct (F x) (curl3D G x) := by
  have hFi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ F y i) x := differentiableAt_pi.mp hF
  have hGi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ G y i) x := differentiableAt_pi.mp hG
  have hstep : ∀ (k i j : Fin 3),
      partialDeriv k (fun y ↦ F y i * G y j - F y j * G y i) x =
        partialDeriv k (fun y ↦ F y i) x * G x j + F x i * partialDeriv k (fun y ↦ G y j) x -
          (partialDeriv k (fun y ↦ F y j) x * G x i +
            F x j * partialDeriv k (fun y ↦ G y i) x) := fun k i j ↦ by
    rw [partialDeriv_sub k ((hFi i).fun_mul (hGi j)) ((hFi j).fun_mul (hGi i)),
      partialDeriv_mul k (hFi i) (hGi j), partialDeriv_mul k (hFi j) (hGi i)]
  rw [divergence_def, Fin.sum_univ_three]
  change partialDeriv 0 (fun y ↦ F y 1 * G y 2 - F y 2 * G y 1) x +
      partialDeriv 1 (fun y ↦ F y 2 * G y 0 - F y 0 * G y 2) x +
      partialDeriv 2 (fun y ↦ F y 0 * G y 1 - F y 1 * G y 0) x = _
  rw [hstep 0 1 2, hstep 1 2 0, hstep 2 0 1]
  simp only [dotProduct, Fin.sum_univ_three, curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
  ring

/-- Every cross product of two `C^2` gradients $\nabla C \times \nabla H$ is divergence-free. -/
theorem divergence_crossProduct_grad_eq_zero {C H : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hC : ContDiffAt ℝ 2 C x) (hH : ContDiffAt ℝ 2 H x) :
    divergence (fun y ↦ grad C y ⨯₃ grad H y) x = 0 := by
  have hFC : DifferentiableAt ℝ (grad C) x :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_partialDeriv hC i
  have hFH : DifferentiableAt ℝ (grad H) x :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_partialDeriv hH i
  rw [divergence_crossProduct hFC hFH, curl3D_grad_eq_zero hC, curl3D_grad_eq_zero hH,
    dotProduct_zero, dotProduct_zero, sub_self]

/-- Pointwise rescaling by the inverse integrating factor: when $w(x) = \lambda(x) \nabla C(x)$
with $\lambda(x) \neq 0$,
$\lambda(x)^{-1}(w(x) \times \nabla H(x)) = \nabla C(x) \times \nabla H(x)$. -/
theorem inv_smul_crossHamiltonianVec_of_smul_grad {w : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {lam C H : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hw : w x = lam x • grad C x) (hlam : lam x ≠ 0) :
    (lam x)⁻¹ • crossHamiltonianVec w H x = grad C x ⨯₃ grad H x := by
  rw [crossHamiltonianVec_apply, hw, LinearMap.map_smul₂, inv_smul_smul₀ hlam]

/-- If $w = \lambda \nabla C$ with non-vanishing $\lambda$, then $\lambda^{-1} (w \times \nabla H)$
is divergence-free wherever `C` and `H` are `C^2` (`lam` need not be differentiable). -/
theorem divergence_inv_smul_crossHamiltonianVec_eq_zero {w : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {lam C H : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hw : ∀ y, w y = lam y • grad C y) (hlam : ∀ y, lam y ≠ 0)
    (hC : ContDiffAt ℝ 2 C x) (hH : ContDiffAt ℝ 2 H x) :
    divergence (fun y ↦ (lam y)⁻¹ • crossHamiltonianVec w H y) x = 0 := by
  have heq : (fun y ↦ (lam y)⁻¹ • crossHamiltonianVec w H y) =
      fun y ↦ grad C y ⨯₃ grad H y :=
    funext fun y ↦ inv_smul_crossHamiltonianVec_of_smul_grad (hw y) (hlam y)
  rw [heq]; exact divergence_crossProduct_grad_eq_zero hC hH

/-- Inverse integrating-factor Liouville theorem in 3D: when $w = \lambda \nabla C$ with
$\lambda$ everywhere nonzero and `C`, `H` both `C^2`, $\lambda^{-1}$ is an invariant measure
density for `crossHamiltonianVec w H`. -/
theorem isInvariantMeasureDensity_inv_crossHamiltonianVec_of_smul_grad
    {w : (Fin 3 → ℝ) → Fin 3 → ℝ} {lam C H : (Fin 3 → ℝ) → ℝ}
    (hw : ∀ x, w x = lam x • grad C x) (hlam : ∀ x, lam x ≠ 0)
    (hC : ContDiff ℝ 2 C) (hH : ContDiff ℝ 2 H) :
    IsInvariantMeasureDensity (crossHamiltonianVec w H) (fun x ↦ (lam x)⁻¹) :=
  fun x ↦ divergence_inv_smul_crossHamiltonianVec_eq_zero hw hlam (hC.contDiffAt (x := x))
    (hH.contDiffAt (x := x))

end DivergenceAndMeasure

/-! ### 3D Jacobi identity–helicity equivalence -/

section JacobiHelicityEquivalence

private lemma dotProduct_cross_eq_cross_dotProduct (u v z : Fin 3 → ℝ) :
    dotProduct u (v ⨯₃ z) = dotProduct (u ⨯₃ v) z := by
  rw [triple_product_permutation, triple_product_permutation, dotProduct_comm]

private lemma crossBracket_eq_neg_dotProduct_cross (w : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (b c : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) :
    crossBracket w b c y = -dotProduct (w y) (grad b y ⨯₃ grad c y) := by
  rw [crossBracket_apply, triple_product_permutation, ← cross_anticomm, dotProduct_neg]

private lemma partialDeriv_crossBracket_split {w : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {b c : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hw : DifferentiableAt ℝ w x)
    (hb : ContDiffAt ℝ 2 b x) (hc : ContDiffAt ℝ 2 c x) (k : Fin 3) :
    partialDeriv k (crossBracket w b c) x =
      -(dotProduct (fun i ↦ partialDeriv k (fun y ↦ w y i) x) (grad b x ⨯₃ grad c x))
      - dotProduct (fun i ↦ partialDeriv k (partialDeriv i b) x) (grad c x ⨯₃ w x)
      + dotProduct (fun i ↦ partialDeriv k (partialDeriv i c) x) (grad b x ⨯₃ w x) := by
  have hwi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ w y i) x := differentiableAt_pi.mp hw
  have hbi : ∀ i : Fin 3, DifferentiableAt ℝ (partialDeriv i b) x :=
    fun i ↦ differentiableAt_partialDeriv hb i
  have hci : ∀ i : Fin 3, DifferentiableAt ℝ (partialDeriv i c) x :=
    fun i ↦ differentiableAt_partialDeriv hc i
  have hfn : crossBracket w b c = fun y ↦
      -(w y 0 * (partialDeriv 1 b y * partialDeriv 2 c y -
          partialDeriv 2 b y * partialDeriv 1 c y) +
        w y 1 * (partialDeriv 2 b y * partialDeriv 0 c y -
          partialDeriv 0 b y * partialDeriv 2 c y) +
        w y 2 * (partialDeriv 0 b y * partialDeriv 1 c y -
          partialDeriv 1 b y * partialDeriv 0 c y)) := funext fun y ↦ by
    rw [crossBracket_eq_neg_dotProduct_cross, dotProduct, Fin.sum_univ_three]; rfl
  have hterm : ∀ i p q : Fin 3, DifferentiableAt ℝ
      (fun y ↦ w y i * (partialDeriv p b y * partialDeriv q c y -
        partialDeriv q b y * partialDeriv p c y)) x := fun i p q ↦
    (hwi i).fun_mul (((hbi p).fun_mul (hci q)).fun_sub ((hbi q).fun_mul (hci p)))
  have hderiv : ∀ i p q : Fin 3,
      partialDeriv k (fun y ↦ w y i * (partialDeriv p b y * partialDeriv q c y -
        partialDeriv q b y * partialDeriv p c y)) x =
        partialDeriv k (fun y ↦ w y i) x *
          (partialDeriv p b x * partialDeriv q c x - partialDeriv q b x * partialDeriv p c x) +
        w x i * (partialDeriv k (partialDeriv p b) x * partialDeriv q c x +
          partialDeriv p b x * partialDeriv k (partialDeriv q c) x -
          (partialDeriv k (partialDeriv q b) x * partialDeriv p c x +
            partialDeriv q b x * partialDeriv k (partialDeriv p c) x)) := fun i p q ↦ by
    rw [partialDeriv_mul k (hwi i) (((hbi p).fun_mul (hci q)).fun_sub ((hbi q).fun_mul (hci p))),
      partialDeriv_sub k ((hbi p).fun_mul (hci q)) ((hbi q).fun_mul (hci p)),
      partialDeriv_mul k (hbi p) (hci q), partialDeriv_mul k (hbi q) (hci p)]
  rw [hfn, partialDeriv_neg,
    partialDeriv_add k ((hterm 0 1 2).fun_add (hterm 1 2 0)) (hterm 2 0 1),
    partialDeriv_add k (hterm 0 1 2) (hterm 1 2 0),
    hderiv 0 1 2, hderiv 1 2 0, hderiv 2 0 1]
  simp only [dotProduct, Fin.sum_univ_three, crossProduct_apply_zero, crossProduct_apply_one,
    crossProduct_apply_two, grad_apply]
  ring

private lemma jacobi_var_algebra (M : Matrix (Fin 3) (Fin 3) ℝ) (W a b c : Fin 3 → ℝ) :
    -(dotProduct (a ⨯₃ W) (M.transpose.mulVec (b ⨯₃ c)) +
      dotProduct (b ⨯₃ W) (M.transpose.mulVec (c ⨯₃ a)) +
      dotProduct (c ⨯₃ W) (M.transpose.mulVec (a ⨯₃ b))) =
      -(dotProduct W ![M 2 1 - M 1 2, M 0 2 - M 2 0, M 1 0 - M 0 1]) *
        dotProduct a (b ⨯₃ c) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three,
    crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma hessian_pair_cancel {u v : Fin 3 → ℝ} {b : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hb : ContDiffAt ℝ 2 b x) :
    (∑ k : Fin 3, u k * dotProduct (fun i ↦ partialDeriv k (partialDeriv i b) x) v) -
      (∑ k : Fin 3, v k * dotProduct (fun i ↦ partialDeriv k (partialDeriv i b) x) u) = 0 := by
  have h1 : ∀ p q : Fin 3 → ℝ,
      (∑ k : Fin 3, p k * dotProduct (fun i ↦ partialDeriv k (partialDeriv i b) x) q) =
        ∑ k : Fin 3, ∑ i : Fin 3, p k * partialDeriv k (partialDeriv i b) x * q i := fun p q ↦ by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1 u v, h1 v u]; conv_lhs => enter [2]; rw [Finset.sum_comm]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [partialDeriv_comm hb k i]; ring

/-- Fundamental 3D Jacobiator–helicity identity: for `w` differentiable at `x` and `f, g, h` of
class `C^2` at `x`, the Jacobiator of `crossBracket w` equals `-helicityDensity w x` times the
scalar triple product $\nabla f(x) \cdot (\nabla g(x) \times \nabla h(x))$. -/
theorem crossBracket_jacobi_eq_neg_helicity_mul_triple {w : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {f g h : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hw : DifferentiableAt ℝ w x)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    crossBracket w f (crossBracket w g h) x +
      crossBracket w g (crossBracket w h f) x +
      crossBracket w h (crossBracket w f g) x =
      -(helicityDensity w x) * dotProduct (grad f x) (grad g x ⨯₃ grad h x) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := coordJacobianMatrix w x
  have hexp : ∀ a b c : (Fin 3 → ℝ) → ℝ, ContDiffAt ℝ 2 b x → ContDiffAt ℝ 2 c x →
      crossBracket w a (crossBracket w b c) x =
        -dotProduct (grad a x ⨯₃ w x) (M.transpose.mulVec (grad b x ⨯₃ grad c x))
        - (∑ k : Fin 3, (grad a x ⨯₃ w x) k *
            dotProduct (fun i ↦ partialDeriv k (partialDeriv i b) x) (grad c x ⨯₃ w x))
        + (∑ k : Fin 3, (grad a x ⨯₃ w x) k *
            dotProduct (fun i ↦ partialDeriv k (partialDeriv i c) x) (grad b x ⨯₃ w x)) := by
    intro a b c hb hc
    rw [crossBracket_apply, dotProduct_cross_eq_cross_dotProduct]
    have hsplit : ∀ k : Fin 3, grad (crossBracket w b c) x k =
        -(M.transpose.mulVec (grad b x ⨯₃ grad c x) k)
        - dotProduct (fun i ↦ partialDeriv k (partialDeriv i b) x) (grad c x ⨯₃ w x)
        + dotProduct (fun i ↦ partialDeriv k (partialDeriv i c) x) (grad b x ⨯₃ w x) :=
      fun k ↦ by rw [grad_apply, partialDeriv_crossBracket_split hw hb hc k]; rfl
    have hsum : dotProduct (grad a x ⨯₃ w x) (grad (crossBracket w b c) x) =
        ∑ k : Fin 3, ((grad a x ⨯₃ w x) k * -(M.transpose.mulVec (grad b x ⨯₃ grad c x) k)
          - (grad a x ⨯₃ w x) k *
              dotProduct (fun i ↦ partialDeriv k (partialDeriv i b) x) (grad c x ⨯₃ w x)
          + (grad a x ⨯₃ w x) k *
              dotProduct (fun i ↦ partialDeriv k (partialDeriv i c) x) (grad b x ⨯₃ w x)) := by
      rw [dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hsplit k]; ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [mul_neg, Finset.sum_neg_distrib]; rfl
  rw [hexp f g h hg hh, hexp g h f hh hf, hexp h f g hf hg]
  have hf0 := hessian_pair_cancel (u := grad g x ⨯₃ w x) (v := grad h x ⨯₃ w x) hf
  have hg0 := hessian_pair_cancel (u := grad h x ⨯₃ w x) (v := grad f x ⨯₃ w x) hg
  have hh0 := hessian_pair_cancel (u := grad f x ⨯₃ w x) (v := grad g x ⨯₃ w x) hh
  have halg := jacobi_var_algebra M (w x) (grad f x) (grad g x) (grad h x)
  have hhel : dotProduct (w x) ![M 2 1 - M 1 2, M 0 2 - M 2 0, M 1 0 - M 0 1] =
      helicityDensity w x := by rfl
  rw [hhel] at halg; linarith

/-- Operator-field form of the 3D Jacobiator–helicity identity. -/
theorem jacobiator_crossProductOperatorField_eq_neg_helicity_mul_triple
    {w : (Fin 3 → ℝ) → Fin 3 → ℝ} {f g h : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hw : DifferentiableAt ℝ w x) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hh : ContDiffAt ℝ 2 h x) :
    jacobiator (crossProductOperatorField w) f g h x =
      -(helicityDensity w x) * dotProduct (grad f x) (grad g x ⨯₃ grad h x) := by
  have hbc : ∀ a b : (Fin 3 → ℝ) → ℝ,
      noncanonicalBracket (crossProductOperatorField w) a b = crossBracket w a b :=
    fun a b ↦ funext fun y ↦ noncanonicalBracket_crossProductOperatorField w a b y
  rw [jacobiator_apply, hbc g h, hbc h f, hbc f g,
    noncanonicalBracket_crossProductOperatorField,
    noncanonicalBracket_crossProductOperatorField,
    noncanonicalBracket_crossProductOperatorField]
  exact crossBracket_jacobi_eq_neg_helicity_mul_triple hw hf hg hh

/-- On the three coordinate projections `x ↦ x 0`, `x ↦ x 1`, `x ↦ x 2`, the Jacobiator of
`crossProductOperatorField w` equals `-helicityDensity w x`. -/
theorem jacobiator_crossProductOperatorField_coord {w : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hw : DifferentiableAt ℝ w x) :
    jacobiator (crossProductOperatorField w) (fun y ↦ y 0) (fun y ↦ y 1) (fun y ↦ y 2) x =
      -helicityDensity w x := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ ↦ y i) x :=
    fun i ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).contDiffAt
  rw [jacobiator_crossProductOperatorField_eq_neg_helicity_mul_triple hw (hc 0) (hc 1) (hc 2),
    grad_coord, grad_coord, grad_coord]
  have htriple : dotProduct (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ)
      (Pi.single 1 (1 : ℝ) ⨯₃ Pi.single 2 (1 : ℝ)) = 1 := by
    simp [dotProduct, Pi.single_apply]
  rw [htriple, mul_one]

/-- A differentiable 3D cross-product operator field satisfies the Jacobi identity iff its axial
vector field satisfies the Frobenius zero-helicity condition $w \cdot (\nabla \times w) = 0$. -/
theorem satisfiesJacobiIdentity_crossProductOperatorField_iff_helicity
    {w : (Fin 3 → ℝ) → Fin 3 → ℝ} (hw : Differentiable ℝ w) :
    SatisfiesJacobiIdentity (crossProductOperatorField w) ↔ SatisfiesFrobeniusHelicity w := by
  constructor
  · intro hJac x
    have h0 := hJac (fun y ↦ y 0) (fun y ↦ y 1) (fun y ↦ y 2)
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0) (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1)
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2) x
    rw [jacobiator_crossProductOperatorField_coord (hw x), neg_eq_zero] at h0; exact h0
  · intro hFrob f g h hf hg hh x
    rw [jacobiator_crossProductOperatorField_eq_neg_helicity_mul_triple (hw x)
      (hf.contDiffAt (x := x)) (hg.contDiffAt (x := x)) (hh.contDiffAt (x := x)),
      hFrob x, neg_zero, zero_mul]

/-- A differentiable 3D cross-product operator field is a Poisson operator field iff its axial
vector field satisfies the Frobenius zero-helicity condition. -/
theorem isPoissonOperatorField_crossProductOperatorField_iff_helicity
    {w : (Fin 3 → ℝ) → Fin 3 → ℝ} (hw : Differentiable ℝ w) :
    IsPoissonOperatorField (crossProductOperatorField w) ↔ SatisfiesFrobeniusHelicity w := by
  rw [isPoissonOperatorField_iff,
    and_iff_right (isSkewSymmetricOperatorField_crossProductOperatorField w)]
  exact satisfiesJacobiIdentity_crossProductOperatorField_iff_helicity hw

/-- Any skew-symmetric $3 \times 3$ operator field whose axial vector field is differentiable is a
Poisson operator field iff its axial vector field satisfies the Frobenius condition. -/
theorem IsSkewSymmetricOperatorField.isPoissonOperatorField_iff_helicity
    {J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (hJ : IsSkewSymmetricOperatorField J)
    (hw : Differentiable ℝ (skewOperatorAxialField J)) :
    IsPoissonOperatorField J ↔ SatisfiesFrobeniusHelicity (skewOperatorAxialField J) := by
  conv_lhs => rw [hJ.eq_crossProductOperatorField]
  exact isPoissonOperatorField_crossProductOperatorField_iff_helicity hw

end JacobiHelicityEquivalence

/-! ### Concrete 3D positive and negative witnesses -/

section Witnesses

/-- The rigid-body Casimir invariant $C(x) = \frac{1}{2}(x_0^2 + x_1^2 + x_2^2)$ for the Euler
top Lie–Poisson structure on $\mathbb{R}^3 \cong \mathfrak{so}(3)^*$. -/
@[expose]
noncomputable def rigidBodyCasimir (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

theorem rigidBodyCasimir_def (x : Fin 3 → ℝ) :
    rigidBodyCasimir x = (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by rfl

/-- The radial axial vector field $w(x) = x$ of the Euler rigid-body Lie–Poisson bracket. -/
@[expose]
def rigidBodyKernelField (x : Fin 3 → ℝ) : Fin 3 → ℝ := x

theorem rigidBodyKernelField_def (x : Fin 3 → ℝ) : rigidBodyKernelField x = x := by rfl

/-- `PaperLib.Dynamics.rigidBodyCasimir` is of class `C^2` on $\mathbb{R}^3$. -/
theorem contDiff_rigidBodyCasimir : ContDiff ℝ 2 rigidBodyCasimir := by
  have hc : ∀ i : Fin 3, ContDiff ℝ 2 (fun x : Fin 3 → ℝ ↦ x i ^ 2) :=
    fun i ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).pow 2
  exact contDiff_const.mul (((hc 0).add (hc 1)).add (hc 2))

/-- `PaperLib.Dynamics.rigidBodyKernelField` is differentiable on $\mathbb{R}^3$. -/
theorem differentiable_rigidBodyKernelField : Differentiable ℝ rigidBodyKernelField :=
  differentiable_id

/-- The gradient of `PaperLib.Dynamics.rigidBodyCasimir` is
`PaperLib.Dynamics.rigidBodyKernelField`. -/
theorem grad_rigidBodyCasimir (x : Fin 3 → ℝ) :
    grad rigidBodyCasimir x = rigidBodyKernelField x := by
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y i) x :=
    fun i ↦ differentiableAt_apply i x
  have hpow : ∀ i : Fin 3, (fun y : Fin 3 → ℝ ↦ y i ^ 2) = fun y ↦ y i * y i :=
    fun i ↦ funext fun y ↦ sq (y i)
  have hd2 : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y i ^ 2) x :=
    fun i ↦ hpow i ▸ (hd i).fun_mul (hd i)
  have hsq : ∀ (k i : Fin 3),
      partialDeriv k (fun y : Fin 3 → ℝ ↦ y i ^ 2) x = if k = i then 2 * x i else 0 := by
    intro k i; rw [hpow i, partialDeriv_mul k (hd i) (hd i)]
    by_cases hki : k = i
    · subst hki; rw [partialDeriv_coord_self]; simp; ring
    · rw [partialDeriv_coord_of_ne hki]; simp [hki]
  ext k; rw [grad_apply]
  change partialDeriv k (fun y : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) x = x k
  rw [partialDeriv_const_mul, partialDeriv_add k ((hd2 0).fun_add (hd2 1)) (hd2 2),
    partialDeriv_add k (hd2 0) (hd2 1), hsq k 0, hsq k 1, hsq k 2]
  fin_cases k <;> simp

/-- The curl and helicity density of `PaperLib.Dynamics.rigidBodyKernelField` vanish identically. -/
theorem curl3D_rigidBodyKernelField (x : Fin 3 → ℝ) : curl3D rigidBodyKernelField x = 0 := by
  rw [show rigidBodyKernelField = grad rigidBodyCasimir from funext fun y ↦
    (grad_rigidBodyCasimir y).symm]
  exact curl3D_grad_eq_zero (contDiff_rigidBodyCasimir.contDiffAt (x := x))

theorem helicityDensity_rigidBodyKernelField (x : Fin 3 → ℝ) :
    helicityDensity rigidBodyKernelField x = 0 := by
  rw [helicityDensity_apply, curl3D_rigidBodyKernelField, dotProduct_zero]

theorem satisfiesFrobeniusHelicity_rigidBodyKernelField :
    SatisfiesFrobeniusHelicity rigidBodyKernelField := helicityDensity_rigidBodyKernelField

/-- The Euler rigid-body operator field satisfies the Jacobi identity and is Poisson. -/
theorem satisfiesJacobiIdentity_rigidBody :
    SatisfiesJacobiIdentity (crossProductOperatorField rigidBodyKernelField) :=
  (satisfiesJacobiIdentity_crossProductOperatorField_iff_helicity
    differentiable_rigidBodyKernelField).mpr satisfiesFrobeniusHelicity_rigidBodyKernelField

theorem isPoissonOperatorField_rigidBody :
    IsPoissonOperatorField (crossProductOperatorField rigidBodyKernelField) :=
  (isPoissonOperatorField_crossProductOperatorField_iff_helicity
    differentiable_rigidBodyKernelField).mpr satisfiesFrobeniusHelicity_rigidBodyKernelField

/-- `PaperLib.Dynamics.rigidBodyCasimir` is a Casimir invariant of the rigid-body Poisson operator.
-/
theorem isCasimirInvariant_rigidBodyCasimir :
    IsCasimirInvariant (crossProductOperatorField rigidBodyKernelField) rigidBodyCasimir := by
  refine (isSkewSymmetricOperatorField_crossProductOperatorField
    rigidBodyKernelField).isCasimirInvariant_of_grad_isKernelField fun x ↦ ?_
  rw [grad_rigidBodyCasimir]; exact isKernelField_crossProductOperatorField_self _ x

/-- For every `C^2` Hamiltonian `H`, the constant density `1` is an invariant measure density
for the Euler rigid-body flow $x \times \nabla H(x)$. -/
theorem isInvariantMeasureDensity_one_rigidBody {H : (Fin 3 → ℝ) → ℝ} (hH : ContDiff ℝ 2 H) :
    IsInvariantMeasureDensity (crossHamiltonianVec rigidBodyKernelField H) (fun _ ↦ 1) := by
  rw [show (fun _ : Fin 3 → ℝ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)⁻¹ from funext fun _ ↦ inv_one.symm]
  exact isInvariantMeasureDensity_inv_crossHamiltonianVec_of_smul_grad
    (lam := fun _ ↦ 1) (C := rigidBodyCasimir)
    (fun x ↦ by rw [one_smul, grad_rigidBodyCasimir]) (fun _ ↦ one_ne_zero)
    contDiff_rigidBodyCasimir hH

/-- The standard contact-type non-integrable helicity field $w(x) = (-x_1, x_0, 1)$ on
$\mathbb{R}^3$, which has constant nonzero helicity density $2$. -/
@[expose]
def contactHelicityField (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![-x 1, x 0, 1]

theorem contactHelicityField_def (x : Fin 3 → ℝ) :
    contactHelicityField x = ![-x 1, x 0, 1] := by rfl

@[simp, grind =] theorem contactHelicityField_zero (x : Fin 3 → ℝ) :
    contactHelicityField x 0 = -x 1 := by rfl

@[simp, grind =] theorem contactHelicityField_one (x : Fin 3 → ℝ) :
    contactHelicityField x 1 = x 0 := by rfl

@[simp, grind =] theorem contactHelicityField_two (x : Fin 3 → ℝ) :
    contactHelicityField x 2 = 1 := by rfl

/-- `PaperLib.Dynamics.contactHelicityField` is differentiable everywhere on $\mathbb{R}^3$. -/
theorem differentiable_contactHelicityField : Differentiable ℝ contactHelicityField := fun x ↦
  differentiableAt_pi.mpr fun i ↦ match i with
    | 0 => (differentiableAt_apply 1 x).neg
    | 1 => differentiableAt_apply 0 x
    | 2 => differentiableAt_const (1 : ℝ)

/-- The curl of `PaperLib.Dynamics.contactHelicityField` is the constant vector `![0, 0, 2]`. -/
theorem curl3D_contactHelicityField (x : Fin 3 → ℝ) :
    curl3D contactHelicityField x = ![0, 0, 2] := by
  funext i; match i with
  | 0 =>
    change partialDeriv 1 (fun _ : Fin 3 → ℝ ↦ (1 : ℝ)) x -
        partialDeriv 2 (fun y : Fin 3 → ℝ ↦ y 0) x = 0
    rw [partialDeriv_const, partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 0), sub_self]
  | 1 =>
    change partialDeriv 2 (fun y : Fin 3 → ℝ ↦ -y 1) x -
        partialDeriv 0 (fun _ : Fin 3 → ℝ ↦ (1 : ℝ)) x = 0
    rw [partialDeriv_neg, partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 1),
      partialDeriv_const, neg_zero, sub_self]
  | 2 =>
    change partialDeriv 0 (fun y : Fin 3 → ℝ ↦ y 0) x -
        partialDeriv 1 (fun y : Fin 3 → ℝ ↦ -y 1) x = 2
    rw [partialDeriv_coord_self, partialDeriv_neg, partialDeriv_coord_self]; norm_num

/-- The helicity density of `PaperLib.Dynamics.contactHelicityField` is identically `2`. -/
theorem helicityDensity_contactHelicityField (x : Fin 3 → ℝ) :
    helicityDensity contactHelicityField x = 2 := by
  rw [helicityDensity_apply, curl3D_contactHelicityField, dotProduct, Fin.sum_univ_three]
  simp only [contactHelicityField_zero, contactHelicityField_one, contactHelicityField_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `PaperLib.Dynamics.contactHelicityField` fails the Frobenius zero-helicity condition. -/
theorem not_satisfiesFrobeniusHelicity_contactHelicityField :
    ¬ SatisfiesFrobeniusHelicity contactHelicityField := fun h ↦ by
  have h0 := h 0; rw [helicityDensity_contactHelicityField] at h0; norm_num at h0

/-- The coordinate Jacobiator of `contactHelicityField` is identically `-2`. -/
theorem jacobiator_contactHelicityField_coord_eq_neg_two (x : Fin 3 → ℝ) :
    jacobiator (crossProductOperatorField contactHelicityField)
      (fun y ↦ y 0) (fun y ↦ y 1) (fun y ↦ y 2) x = -2 := by
  rw [jacobiator_crossProductOperatorField_coord (differentiable_contactHelicityField x),
    helicityDensity_contactHelicityField]

/-- `crossProductOperatorField contactHelicityField` fails Jacobi and is not Poisson. -/
theorem not_satisfiesJacobiIdentity_contactHelicityField :
    ¬ SatisfiesJacobiIdentity (crossProductOperatorField contactHelicityField) := fun h ↦
  not_satisfiesFrobeniusHelicity_contactHelicityField
    ((satisfiesJacobiIdentity_crossProductOperatorField_iff_helicity
      differentiable_contactHelicityField).mp h)

theorem not_isPoissonOperatorField_contactHelicityField :
    ¬ IsPoissonOperatorField (crossProductOperatorField contactHelicityField) := fun h ↦
  not_satisfiesJacobiIdentity_contactHelicityField h.2

/-- Even without the Jacobi identity, the topological orthogonality constraint
$w(x) \cdot (w(x) \times \nabla H(x)) = 0$ still holds for `contactHelicityField`. -/
theorem dotProduct_contactHelicityField_crossHamiltonianVec_eq_zero
    (H : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    dotProduct (contactHelicityField x) (crossHamiltonianVec contactHelicityField H x) = 0 :=
  dotProduct_crossHamiltonianVec_self contactHelicityField H x

/-- Non-vacuity and non-tautology witnesses for `PaperLib.Dynamics.SatisfiesFrobeniusHelicity`. -/
theorem exists_satisfiesFrobeniusHelicity_ne_zero :
    ∃ w : (Fin 3 → ℝ) → Fin 3 → ℝ, SatisfiesFrobeniusHelicity w ∧ ∃ x, w x ≠ 0 :=
  ⟨rigidBodyKernelField, satisfiesFrobeniusHelicity_rigidBodyKernelField,
    Pi.single 0 1, fun h ↦ by have h0 := congrFun h 0; simp [rigidBodyKernelField_def] at h0⟩

theorem exists_not_satisfiesFrobeniusHelicity :
    ∃ w : (Fin 3 → ℝ) → Fin 3 → ℝ, Differentiable ℝ w ∧ ¬ SatisfiesFrobeniusHelicity w :=
  ⟨contactHelicityField, differentiable_contactHelicityField,
    not_satisfiesFrobeniusHelicity_contactHelicityField⟩

end Witnesses

end PaperLib.Dynamics
