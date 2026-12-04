module

public import PaperLib.Algebra.AlbertAlgebra.CubicNorm
public import PaperLib.Algebra.NonAssociative.Jordan.Basic
public import PaperLib.Algebra.NonAssociative.Jordan.Peirce
public import PaperLib.Algebra.NonAssociative.Jordan.SpinFactor
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.LinearCombination

/-!
# Compatible Cubic Jordan Algebras and Three-by-Three Matrix Cubic Norms

Compatible cubic Jordan algebras over commutative rings, Springer's multiplication construction,
the degree-three Cayley--Hamilton equation, Jordan invertibility, rank-one Peirce projections, and
the canonical degree-three matrix cubic norm structure:

1. **Compatible cubic Jordan algebras (`CubicJordan.IsCubicJordan`)**: when `2` is invertible in
   `R`, any `CubicNorm` structure induces a unital commutative Jordan `R`-algebra (`springerMul`,
   `mkNonAssocCommRing`, `mkSMulCommClass`, `mkIsScalarTower`, `mkIsCubicJordan`,
   `IsCubicJordan.toIsCommJordan`) whose McCrimmon quadratic operator agrees with `springerQuadOp`
   (`quadOp_eq_springerQuadOp`).
2. **Degree-$3$ Cayley--Hamilton identity and sharp Jordan invertibility**: every element in a
   compatible cubic Jordan algebra with `Invertible (2 : R)` obeys
   $x \circ (x \circ x) = T(x) (x \circ x) - S(x) x + N(x) 1$ (`mul_mul_self`), and Jordan
   invertibility is equivalent to `IsUnit (norm R x)` with unique Jordan inverse $N(x)^{-1} x^\#$
   (`isJordanInverse_iff_eq_inv_smul_adjoint`, `isJordanInvertible_iff_isUnit_norm`), valid across
   all characteristics $\ne 2$ (including characteristic `3`).
3. **Compatible-Jordan rank-one idempotents**: when `2` is invertible in `R`, rank-one idempotents
   satisfy $e \circ e = e \land T(e) = 1 \land S(e) = 0$ (`isRankOneIdempotent_iff_mul_self_eq`,
   `IsRankOneIdempotent.isIdempotentElem`) and act via $U_e(x) = T(e \circ x) e$
   (`quadOp_eq_trace_mul_smul_of_isRankOneIdempotent`).
4. **Degree-$3$ matrix cubic norm (`Matrix (Fin 3) (Fin 3) R`)**: characteristic-free `CubicNorm`
   instances on `Matrix (Fin 3) (Fin 3) R` and `(Matrix (Fin 3) (Fin 3) R)ˢʸᵐ`, associative
   envelope identities (`adjugate_fin_three_eq_mul_self_sub`, `freudenthalProd_matrix_apply`,
   `springerQuadOp_matrix_apply`, `mul_freudenthalProd_matrix_add`,
   `freudenthalProd_matrix_mul_add`), compatible `IsCubicJordan` structure when `2` is invertible,
   and `[Nontrivial R]` positive and negative separation witnesses.

## Main declarations

- `CubicJordan.IsCubicJordan`, `CubicJordan.isCubicJordan_iff`, `CubicJordan.springerMul`,
  `CubicJordan.mkNonAssocCommRing`, `CubicJordan.mkSMulCommClass`, `CubicJordan.mkIsScalarTower`,
  `CubicJordan.mkIsCubicJordan`, `CubicJordan.two_smul_mul`, `CubicJordan.mul_eq_springerMul`
- `CubicJordan.mul_self_eq`, `CubicJordan.adjoint_eq_mul_self_sub`,
  `CubicJordan.trace_mul_eq_traceForm`, `CubicJordan.trace_mul_assoc`, `CubicJordan.mul_adjoint`,
  `CubicJordan.mul_mul_self`, `CubicJordan.IsCubicJordan.toIsCommJordan`,
  `CubicJordan.quadOp_eq_springerQuadOp`, `CubicJordan.quadOp_apply_eq`,
  `CubicJordan.adjoint_quadOp`, `CubicJordan.quadOp_quadOp_adjoint`,
  `CubicJordan.isJordanInverse_iff_eq_inv_smul_adjoint`,
  `CubicJordan.isJordanInvertible_iff_isUnit_norm`
- `CubicJordan.isRankOneIdempotent_iff_mul_self_eq`,
  `CubicJordan.IsRankOneIdempotent.isIdempotentElem`,
  `CubicJordan.quadOp_eq_trace_mul_smul_of_isRankOneIdempotent`
- `CubicJordan.adjugate_fin_three_eq_mul_self_sub`, `CubicJordan.matrixTraceForm`,
  `CubicJordan.instCubicNormMatrixFinThree`, `CubicJordan.freudenthalProd_matrix_apply`,
  `CubicJordan.springerQuadOp_matrix_apply`, `CubicJordan.mul_freudenthalProd_matrix_add`,
  `CubicJordan.freudenthalProd_matrix_mul_add`, `CubicJordan.symAlgMatrixTraceForm`,
  `CubicJordan.instCubicNormSymAlgMatrixFinThree`, `CubicJordan.instInvertibleTwoMatrix`,
  `CubicJordan.instIsCubicJordanSymAlgMatrixFinThree`
-/

public section

namespace CubicJordan

/-! ### 1. Compatible cubic Jordan algebras and Springer's multiplication construction -/

/-- A commutative unital `R`-algebra `J` equipped with a `CubicNorm R J` structure is a compatible
cubic Jordan algebra if twice its product satisfies Springer's linearization formula
$2 (x \circ y) = x \times y + T(x) y + T(y) x - (T(x) T(y) - T(x, y)) 1$. -/
class IsCubicJordan (R J : Type*) [CommRing R] [NonAssocCommRing J] [Module R J]
    [SMulCommClass R J J] [IsScalarTower R J J] [CubicNorm R J] : Prop where
  /-- Springer's linearized multiplication law for $2 (x \circ y)$. -/
  two_smul_mul (x y : J) :
    (2 : R) • (x * y) = freudenthalProd R x y + trace R x • y + trace R y • x -
      (trace R x * trace R y - traceForm R x y) • (1 : J)

/-- Unpacking characterization of `CubicJordan.IsCubicJordan`. -/
theorem isCubicJordan_iff (R J : Type*) [CommRing R] [NonAssocCommRing J] [Module R J]
    [SMulCommClass R J J] [IsScalarTower R J J] [CubicNorm R J] :
    IsCubicJordan R J ↔ ∀ x y : J, (2 : R) • (x * y) =
      freudenthalProd R x y + trace R x • y + trace R y • x -
        (trace R x * trace R y - traceForm R x y) • (1 : J) :=
  ⟨fun h ↦ h.two_smul_mul, fun h ↦ ⟨h⟩⟩

section ConstructFromCubicNorm

variable (R : Type*) {J : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup J] [One J]
  [Module R J] [CubicNorm R J]

/-- The canonical commutative Jordan product induced by a `CubicNorm R J` structure when `2` is
invertible in `R`:
$x \circ y = 2^{-1} (x \times y + T(x) y + T(y) x - (T(x) T(y) - T(x, y)) 1)$. -/
def springerMul (x y : J) : J :=
  ⅟(2 : R) • (freudenthalProd R x y + trace R x • y + trace R y • x -
    (trace R x * trace R y - traceForm R x y) • (1 : J))

/-- Definitional unfolding of `CubicJordan.springerMul`. -/
theorem springerMul_def (x y : J) :
    springerMul R x y = ⅟(2 : R) • (freudenthalProd R x y + trace R x • y + trace R y • x -
      (trace R x * trace R y - traceForm R x y) • (1 : J)) := by rfl

/-- Symmetry $x \circ y = y \circ x$ of `CubicJordan.springerMul`. -/
theorem springerMul_comm (x y : J) : springerMul R x y = springerMul R y x := by
  rw [springerMul_def, springerMul_def, freudenthalProd_comm R x y, traceForm_comm R x y]
  congr 1; rw [mul_comm (trace R x) (trace R y)]; abel

/-- Left unit identity $1 \circ x = x$ for `CubicJordan.springerMul`. -/
@[simp, grind =]
theorem springerMul_one_left (x : J) : springerMul R 1 x = x := by
  have h2 : (⅟(2 : R) * 2) • x = x := by rw [invOf_mul_self, one_smul]
  rw [springerMul_def, one_freudenthalProd, trace_one, trace_apply]
  linear_combination (norm := module) h2

/-- Right unit identity $x \circ 1 = x$ for `CubicJordan.springerMul`. -/
@[simp, grind =] theorem springerMul_one_right (x : J) : springerMul R x 1 = x := by
  rw [springerMul_comm R x 1, springerMul_one_left]

/-- Left distributivity $x \circ (y + z) = x \circ y + x \circ z$ of `springerMul`. -/
@[simp, grind =]
theorem springerMul_left_distrib (x y z : J) :
    springerMul R x (y + z) = springerMul R x y + springerMul R x z := by
  simp only [springerMul_def, freudenthalProd_add_right, map_add]; module

/-- Right distributivity $(x + y) \circ z = x \circ z + y \circ z$ of `springerMul`. -/
@[simp, grind =]
theorem springerMul_right_distrib (x y z : J) :
    springerMul R (x + y) z = springerMul R x z + springerMul R y z := by
  rw [springerMul_comm R (x + y) z, springerMul_left_distrib,
    springerMul_comm R z x, springerMul_comm R z y]

/-- Left zero annihilation $0 \circ x = 0$ for `CubicJordan.springerMul`. -/
@[simp, grind =] theorem springerMul_zero_left (x : J) : springerMul R 0 x = 0 := by
  simp only [springerMul_def, freudenthalProd_zero_left, map_zero, LinearMap.zero_apply,
    zero_smul, smul_zero, zero_mul, sub_zero, add_zero]

/-- Right zero annihilation $x \circ 0 = 0$ for `CubicJordan.springerMul`. -/
@[simp, grind =] theorem springerMul_zero_right (x : J) : springerMul R x 0 = 0 := by
  rw [springerMul_comm R x 0, springerMul_zero_left]

end ConstructFromCubicNorm

section MkInstances

/-- Endows any pointed `R`-module `(J, 1)` carrying `[CubicNorm R J]` with its Springer
`NonAssocCommRing` structure via `CubicJordan.springerMul` when `Invertible (2 : R)`. -/
@[expose, instance_reducible]
def mkNonAssocCommRing (R J : Type*) [CommRing R] [Invertible (2 : R)] [AddCommGroup J] [One J]
    [Module R J] [CubicNorm R J] : NonAssocCommRing J :=
  { (inferInstance : AddCommGroup J), (inferInstance : One J) with
    mul := springerMul R
    left_distrib := springerMul_left_distrib R
    right_distrib := springerMul_right_distrib R
    zero_mul := springerMul_zero_left R
    mul_zero := springerMul_zero_right R
    one_mul := springerMul_one_left R
    mul_one := springerMul_one_right R
    mul_comm := springerMul_comm R }

/-- Scalar multiplication commutes with the multiplication of `mkNonAssocCommRing R J`. -/
theorem mkSMulCommClass (R J : Type*) [CommRing R] [Invertible (2 : R)] [AddCommGroup J] [One J]
    [Module R J] [CubicNorm R J] :
    @SMulCommClass R J J _ (@SMul.mk J J (mkNonAssocCommRing R J).mul) := by
  refine @SMulCommClass.mk R J J _ (@SMul.mk J J (mkNonAssocCommRing R J).mul) (fun r x y ↦ ?_)
  change r • springerMul R x y = springerMul R x (r • y)
  simp only [springerMul_def, freudenthalProd_smul_right, map_smul, smul_eq_mul]; module

/-- Scalar multiplication forms a scalar tower with `mkNonAssocCommRing R J`. -/
theorem mkIsScalarTower (R J : Type*) [CommRing R] [Invertible (2 : R)] [AddCommGroup J] [One J]
    [Module R J] [CubicNorm R J] :
    @IsScalarTower R J J _ (@SMul.mk J J (mkNonAssocCommRing R J).mul) _ := by
  refine @IsScalarTower.mk R J J _ (@SMul.mk J J (mkNonAssocCommRing R J).mul) _ (fun r x y ↦ ?_)
  change springerMul R (r • x) y = r • springerMul R x y
  simp only [springerMul_def, freudenthalProd_smul_left, map_smul, LinearMap.smul_apply,
    smul_eq_mul]; module

/-- The algebra constructed by `mkNonAssocCommRing R J` satisfies `IsCubicJordan R J`. -/
theorem mkIsCubicJordan (R J : Type*) [CommRing R] [Invertible (2 : R)] [AddCommGroup J] [One J]
    [hp : Module R J] [CubicNorm R J] :
    @IsCubicJordan R J _ (mkNonAssocCommRing R J) hp (mkSMulCommClass R J)
      (mkIsScalarTower R J) _ := by
  refine @IsCubicJordan.mk R J _ (mkNonAssocCommRing R J) hp (mkSMulCommClass R J)
    (mkIsScalarTower R J) _ (fun x y ↦ ?_)
  change (2 : R) • springerMul R x y = _
  rw [springerMul_def, smul_smul, mul_invOf_self, one_smul]

end MkInstances

/-! ### 2. Cayley--Hamilton identity, Jordan law, and sharp Jordan invertibility -/

section TwoCancelHelpers

private lemma eq_of_two_smul_eq (R : Type*) {J : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup J] [Module R J] {x y : J} (h : (2 : R) • x = (2 : R) • y) : x = y := by
  simpa only [smul_smul, invOf_mul_self, one_smul] using congrArg (⅟(2 : R) • ·) h

private lemma eq_of_two_mul_eq (R : Type*) [CommRing R] [Invertible (2 : R)] {a b : R}
    (h : (2 : R) * a = (2 : R) * b) : a = b := by
  simpa only [← mul_assoc, invOf_mul_self, one_mul] using congrArg (⅟(2 : R) * ·) h

end TwoCancelHelpers

section CubicJordanTheory

variable (R : Type*) {J : Type*} [CommRing R] [NonAssocCommRing J] [Module R J]
  [SMulCommClass R J J] [IsScalarTower R J J] [CubicNorm R J] [IsCubicJordan R J]

/-- Twice the Jordan product in a compatible cubic Jordan algebra. -/
theorem two_smul_mul (x y : J) :
    (2 : R) • (x * y) = freudenthalProd R x y + trace R x • y + trace R y • x -
      (trace R x * trace R y - traceForm R x y) • (1 : J) :=
  IsCubicJordan.two_smul_mul x y

variable [Invertible (2 : R)]

/-- Explicit formula for the Jordan product $x \circ y$ when `2` is invertible in `R`. -/
theorem mul_eq_invOf_two_smul (x y : J) :
    x * y = ⅟(2 : R) • (freudenthalProd R x y + trace R x • y + trace R y • x -
      (trace R x * trace R y - traceForm R x y) • (1 : J)) := by
  rw [← two_smul_mul R x y, smul_smul, invOf_mul_self, one_smul]

/-- Every compatible cubic Jordan product coincides with `springerMul R` when `2` is invertible. -/
theorem mul_eq_springerMul (x y : J) : x * y = springerMul R x y := mul_eq_invOf_two_smul R x y

/-- Jordan square formula $x \circ x = x^\# + T(x) x - S(x) 1$. -/
theorem mul_self_eq (x : J) : x * x = adjoint R x + trace R x • x - spur R x • (1 : J) := by
  refine eq_of_two_smul_eq R ?_
  have h1 := two_smul_mul R x x
  rw [freudenthalProd_self] at h1; rw [h1]
  linear_combination (norm := module) (two_mul_spur R x) • (1 : J)

/-- Expression of the adjoint via the Jordan square: $x^\# = x \circ x - T(x) x + S(x) 1$. -/
theorem adjoint_eq_mul_self_sub (x : J) :
    adjoint R x = x * x - trace R x • x + spur R x • (1 : J) := by
  linear_combination (norm := abel) -(mul_self_eq R x)

/-- Compatibility $T(x \circ y) = T(x, y)$ between `trace` of the Jordan product and `traceForm`. -/
@[simp, grind =]
theorem trace_mul_eq_traceForm (x y : J) : trace R (x * y) = traceForm R x y := by
  refine eq_of_two_mul_eq R ?_
  have h := congrArg (trace R) (two_smul_mul R x y)
  rw [map_smul, smul_eq_mul, map_sub, map_add, map_add, map_smul, map_smul, map_smul,
    trace_freudenthalProd, trace_one, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  linear_combination h

/-- Associativity $T((x \circ y) \circ z) = T(x \circ (y \circ z))$ of `CubicJordan.trace`. -/
theorem trace_mul_assoc (x y z : J) : trace R (x * y * z) = trace R (x * (y * z)) := by
  refine eq_of_two_mul_eq R ?_
  have h1 : trace R (((2 : R) • (x * y)) * z) = (2 : R) * trace R (x * y * z) := by
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
  have h2 : trace R (x * ((2 : R) • (y * z))) = (2 : R) * trace R (x * (y * z)) := by
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  rw [two_smul_mul R x y, sub_mul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, one_mul] at h1
  rw [two_smul_mul R y z, mul_sub, mul_add, mul_add, mul_smul_comm, mul_smul_comm,
    mul_smul_comm, mul_one] at h2
  simp only [map_sub, map_add, map_smul, smul_eq_mul, trace_mul_eq_traceForm] at h1 h2
  rw [trace_mul_eq_traceForm, trace_mul_eq_traceForm]
  linear_combination -h1 + h2 + traceForm_freudenthalProd_assoc R x y z

/-- Adjoint multiplication identity $x \circ x^\# = N(x) 1$. -/
@[simp, grind =]
theorem mul_adjoint (x : J) : x * adjoint R x = norm R x • (1 : J) := by
  refine eq_of_two_smul_eq R ?_
  rw [two_smul_mul R x (adjoint R x), freudenthalProd_adjoint_self, trace_adjoint,
    traceForm_self_adjoint]; module

/-- Commuted adjoint multiplication identity $x^\# \circ x = N(x) 1$. -/
@[simp, grind =]
theorem adjoint_mul (x : J) : adjoint R x * x = norm R x • (1 : J) := by rw [mul_comm, mul_adjoint]

/-- **Degree-$3$ Cayley--Hamilton cubic equation**: every element `x : J` satisfies
$x \circ (x \circ x) = T(x) (x \circ x) - S(x) x + N(x) 1$. -/
theorem mul_mul_self (x : J) :
    x * (x * x) = trace R x • (x * x) - spur R x • x + norm R x • (1 : J) := by
  have h := congrArg (x * ·) (adjoint_eq_mul_self_sub R x)
  rw [mul_adjoint, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_one] at h
  linear_combination (norm := module) -h

/-- Linearized degree-$3$ cubic equation at `(x, y)`:
$y \circ (x \circ x) + 2 x \circ (x \circ y) = T(y) (x \circ x) + 2 T(x) (x \circ y) -
(T(x) T(y) - T(x \circ y)) x - S(x) y + T(x^\# \circ y) 1$. -/
theorem mul_mul_self_add_two_smul_mul_mul (x y : J) :
    y * (x * x) + (2 : R) • (x * (x * y)) =
      trace R y • (x * x) + (2 * trace R x) • (x * y) -
        (trace R x * trace R y - trace R (x * y)) • x - spur R x • y +
        trace R (adjoint R x * y) • (1 : J) := by
  refine eq_of_two_smul_eq R ?_
  have h1 := mul_mul_self R (x + y)
  have h2 := mul_mul_self R (x - y)
  have hn := norm_add_sub_norm_sub R x y
  rw [spur_add, ← trace_mul_eq_traceForm] at h1
  rw [spur_sub, ← trace_mul_eq_traceForm] at h2
  rw [← trace_mul_eq_traceForm] at hn
  simp only [add_mul, mul_add, sub_mul, mul_sub, mul_comm y x, map_add, map_sub] at h1 h2
  linear_combination (norm := module) h1 - h2 - (2 : R) • mul_mul_self R y + hn • (1 : J)

include R in
/-- **Every compatible cubic Jordan algebra over a ring with `Invertible (2 : R)` is a commutative
Jordan algebra** (`IsCommJordan J`):
$(x \circ y) \circ (x \circ x) = x \circ (y \circ (x \circ x))$. -/
theorem IsCubicJordan.toIsCommJordan : IsCommJordan J where
  lmul_comm_rmul_rmul x y := by
    have hL := mul_mul_self_add_two_smul_mul_mul R x (x * y)
    have hM := congrArg (x * ·) (mul_mul_self_add_two_smul_mul_mul R x y)
    simp only [mul_add, mul_sub, mul_smul_comm, mul_one] at hM
    have hC := mul_mul_self R x
    have hA1 := trace_mul_assoc R x x y
    have hAdj : trace R (adjoint R x * y) =
        trace R (x * x * y) - trace R x * trace R (x * y) + spur R x * trace R y := by
      rw [adjoint_eq_mul_self_sub R x, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc,
        one_mul, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hAdjXY : trace R (adjoint R x * (x * y)) = norm R x * trace R y := by
      rw [← trace_mul_assoc R, adjoint_mul, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
    rw [hAdjXY] at hL; rw [hAdj] at hM
    linear_combination (norm := module) hL - hM - trace R y • hC - hA1 • x

/-- McCrimmon's quadratic operator `CommJordan.quadOp R x` coincides with Springer's
characteristic-free operator `CubicJordan.springerQuadOp R x`. -/
theorem quadOp_eq_springerQuadOp (x : J) : CommJordan.quadOp R x = springerQuadOp R x := by
  ext y
  rw [CommJordan.quadOp_apply, springerQuadOp_apply]
  have hlin := mul_mul_self_add_two_smul_mul_mul R x y
  rw [mul_comm y (x * x)] at hlin
  refine eq_of_two_smul_eq R ?_
  have hadj_xy : freudenthalProd R (adjoint R x) y =
      (2 : R) • (adjoint R x * y) - spur R x • y - trace R y • adjoint R x +
        (spur R x * trace R y - trace R (adjoint R x * y)) • (1 : J) := by
    have h := two_smul_mul R (adjoint R x) y
    rw [trace_adjoint, ← trace_mul_eq_traceForm] at h
    linear_combination (norm := module) -h
  rw [trace_mul_eq_traceForm, trace_mul_eq_traceForm] at hlin
  rw [hadj_xy, trace_mul_eq_traceForm]
  have hadj_mul : (2 : R) • (adjoint R x * y) =
      (2 : R) • (x * x * y) - (2 * trace R x) • (x * y) + (2 * spur R x) • y := by
    have h := congrArg (fun z ↦ (2 : R) • (z * y)) (adjoint_eq_mul_self_sub R x)
    simp only [add_mul, sub_mul, smul_mul_assoc, one_mul] at h
    linear_combination (norm := module) h
  linear_combination (norm := module)
    (2 : R) • hlin + (2 * trace R y) • mul_self_eq R x + (2 : R) • hadj_mul

/-- Elementwise formula $U_x(y) = T(x, y) x - x^\# \times y$ for `CommJordan.quadOp`. -/
theorem quadOp_apply_eq (x y : J) :
    CommJordan.quadOp R x y = traceForm R x y • x - freudenthalProd R (adjoint R x) y := by
  rw [quadOp_eq_springerQuadOp, springerQuadOp_apply]

/-- Adjoint equivariance $(U_x(y))^\# = U_{x^\#}(y^\#)$ for `CommJordan.quadOp`. -/
theorem adjoint_quadOp (x y : J) :
    adjoint R (CommJordan.quadOp R x y) = CommJordan.quadOp R (adjoint R x) (adjoint R y) := by
  rw [quadOp_eq_springerQuadOp, quadOp_eq_springerQuadOp, adjoint_springerQuadOp]

/-- Characteristic-$\ne 2$ norm identity $3 N(U_x(y)) = 3 (N(x)^2 N(y))$ for `CommJordan.quadOp`. -/
theorem three_mul_norm_quadOp (x y : J) :
    3 * norm R (CommJordan.quadOp R x y) = 3 * (norm R x ^ 2 * norm R y) := by
  rw [quadOp_eq_springerQuadOp, three_mul_norm_springerQuadOp]

/-- When both `2` and `3` are invertible in `R`, $N(U_x(y)) = N(x)^2 N(y)$. -/
theorem norm_quadOp [Invertible (3 : R)] (x y : J) :
    norm R (CommJordan.quadOp R x y) = norm R x ^ 2 * norm R y := by
  simpa only [← mul_assoc, invOf_mul_self, one_mul] using
    congrArg (⅟(3 : R) * ·) (three_mul_norm_quadOp R x y)

/-- Composition of `CommJordan.quadOp` at `x` and `x^#`: $U_x(U_{x^\#}(z)) = N(x)^2 z$. -/
theorem quadOp_quadOp_adjoint (x z : J) :
    CommJordan.quadOp R x (CommJordan.quadOp R (adjoint R x) z) = norm R x ^ 2 • z := by
  rw [quadOp_eq_springerQuadOp, quadOp_eq_springerQuadOp, springerQuadOp_springerQuadOp_adjoint]

private lemma quadOp_mul_self_adjoint (x : J) :
    CommJordan.quadOp R x (adjoint R x * adjoint R x) = norm R x ^ 2 • (1 : J) := by
  rw [mul_self_eq R (adjoint R x), adjoint_adjoint, spur_adjoint, map_sub, map_add,
    map_smul, map_smul, map_smul, quadOp_eq_springerQuadOp, springerQuadOp_apply R x x,
    freudenthalProd_comm R (adjoint R x) x, freudenthalProd_adjoint_self,
    springerQuadOp_adjoint R x, springerQuadOp_apply_one R x, trace_adjoint]
  linear_combination (norm := module) (norm R x * two_mul_spur R x) • x

/-- **Sharp Jordan inverse characterization** in a compatible cubic Jordan algebra over any
commutative ring `R` with `Invertible (2 : R)` (including characteristic `3`): `y` is a Jordan
inverse of `x` if and only if `norm R x` is a unit in `R` and
`y = (h.unit⁻¹ : R) • adjoint R x`. -/
theorem isJordanInverse_iff_eq_inv_smul_adjoint (x y : J) :
    CommJordan.IsJordanInverse R x y ↔
      ∃ h : IsUnit (norm R x), y = (↑h.unit⁻¹ : R) • adjoint R x := by
  rw [CommJordan.isJordanInverse_iff]
  constructor
  · rintro ⟨hy1, hy2⟩
    have hkey : norm R x ^ 2 • CommJordan.quadOp R x (adjoint R (adjoint R (y * y))) = 1 := by
      have ha1 : CommJordan.quadOp R (adjoint R x) (adjoint R (y * y)) = 1 := by
        rw [← adjoint_quadOp R x (y * y), hy2, adjoint_one]
      have ha2 : CommJordan.quadOp R (adjoint R (adjoint R x))
          (adjoint R (adjoint R (y * y))) = 1 := by
        rw [← adjoint_quadOp R (adjoint R x) (adjoint R (y * y)), ha1, adjoint_one]
      rwa [adjoint_adjoint, CommJordan.quadOp_smul, LinearMap.smul_apply] at ha2
    have hnorm1 : (1 : R) =
        (norm R x ^ 2) ^ 3 * norm R (CommJordan.quadOp R x (adjoint R (adjoint R (y * y)))) := by
      rw [← norm_one R (J := J), ← hkey, norm_smul]
    have hunit : IsUnit (norm R x) :=
      IsUnit.of_mul_eq_one
        (norm R x ^ 5 * norm R (CommJordan.quadOp R x (adjoint R (adjoint R (y * y)))))
        (by linear_combination -hnorm1)
    refine ⟨hunit, ?_⟩
    have hinj : CommJordan.quadOp R (adjoint R x) (CommJordan.quadOp R x y) =
        CommJordan.quadOp R (adjoint R x) x := congrArg (CommJordan.quadOp R (adjoint R x)) hy1
    rw [quadOp_eq_springerQuadOp, quadOp_eq_springerQuadOp, springerQuadOp_adjoint_springerQuadOp,
      springerQuadOp_adjoint_left] at hinj
    have hcancel2 := congrArg ((↑(hunit.pow 2).unit⁻¹ : R) • ·) hinj
    have hu2 : (↑(hunit.pow 2).unit⁻¹ : R) * norm R x ^ 2 = 1 := (hunit.pow 2).val_inv_mul
    have hu1 : (↑(hunit.pow 2).unit⁻¹ : R) * norm R x = (↑hunit.unit⁻¹ : R) :=
      hunit.mul_left_cancel (by
        calc
          norm R x * ((↑(hunit.pow 2).unit⁻¹ : R) * norm R x) =
              (↑(hunit.pow 2).unit⁻¹ : R) * norm R x ^ 2 := by ring
          _ = norm R x * (↑hunit.unit⁻¹ : R) := hu2.trans hunit.mul_val_inv.symm)
    simpa only [smul_smul, hu2, one_smul, hu1] using hcancel2
  · rintro ⟨hunit, rfl⟩
    set u := hunit.unit
    have hinv_mul : (↑u⁻¹ : R) * norm R x = 1 := u.inv_mul
    have hinv_sq : (↑u⁻¹ : R) ^ 2 * norm R x ^ 2 = 1 := by
      calc (↑u⁻¹ : R) ^ 2 * norm R x ^ 2 = ((↑u⁻¹ : R) * norm R x) ^ 2 := by ring
        _ = 1 := by rw [hinv_mul, one_pow]
    refine ⟨?_, ?_⟩
    · rw [map_smul, quadOp_eq_springerQuadOp, springerQuadOp_adjoint, smul_smul, hinv_mul,
        one_smul]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, map_smul, quadOp_mul_self_adjoint,
        smul_smul, hinv_sq, one_smul]

/-- **Sharp Jordan invertibility criterion**: in a compatible cubic Jordan algebra over any
commutative ring `R` with `Invertible (2 : R)` (including characteristic `3`), an element `x : J`
is Jordan-invertible if and only if its cubic norm `norm R x` is a unit in `R`. -/
theorem isJordanInvertible_iff_isUnit_norm (x : J) :
    CommJordan.IsJordanInvertible R x ↔ IsUnit (norm R x) := by
  rw [CommJordan.isJordanInvertible_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ ((isJordanInverse_iff_eq_inv_smul_adjoint R x y).mp hy).1,
    fun hunit ↦ ⟨(↑hunit.unit⁻¹ : R) • adjoint R x,
      (isJordanInverse_iff_eq_inv_smul_adjoint R x _).mpr ⟨hunit, rfl⟩⟩⟩

end CubicJordanTheory

/-! ### 3. Rank-one idempotents in compatible cubic Jordan algebras -/

section RankOneCompatible

variable (R : Type*) {J : Type*} [CommRing R] [NonAssocCommRing J] [Module R J]
  [SMulCommClass R J J] [IsScalarTower R J J] [CubicNorm R J] [IsCubicJordan R J]
  [Invertible (2 : R)]

/-- When `2` is invertible in `R`, `e` is a rank-one idempotent ($e^\# = 0, T(e) = 1$) if and only
if $e \circ e = e$, $T(e) = 1$, and $S(e) = 0$. -/
theorem isRankOneIdempotent_iff_mul_self_eq (e : J) :
    IsRankOneIdempotent R e ↔ e * e = e ∧ trace R e = 1 ∧ spur R e = 0 := by
  rw [isRankOneIdempotent_iff]
  constructor
  · rintro ⟨headj, hetr⟩
    have hspur : spur R e = 0 := by rw [spur_def, headj, map_zero]
    refine ⟨?_, hetr, hspur⟩
    rw [mul_self_eq R e, headj, hetr, hspur, zero_add, one_smul, zero_smul, sub_zero]
  · rintro ⟨hee, hetr, hspur⟩
    refine ⟨?_, hetr⟩
    rw [adjoint_eq_mul_self_sub R e, hee, hetr, hspur, one_smul, zero_smul, sub_self, zero_add]

/-- For a rank-one idempotent `e`, the Peirce $1$-projection $U_e$ acts by
$U_e(x) = T(e \circ x) e$, exhibiting $J_1(e) = R \cdot e$. -/
theorem quadOp_eq_trace_mul_smul_of_isRankOneIdempotent {e : J}
    (he : IsRankOneIdempotent R e) (x : J) :
    CommJordan.quadOp R e x = trace R (e * x) • e := by
  rw [quadOp_apply_eq, ((isRankOneIdempotent_iff R e).mp he).1, freudenthalProd_zero_left,
    sub_zero, trace_mul_eq_traceForm]

end RankOneCompatible

section RankOneIdempotentElem

variable {R J : Type*} [CommRing R] [NonAssocCommRing J] [Module R J]
  [SMulCommClass R J J] [IsScalarTower R J J] [CubicNorm R J] [IsCubicJordan R J]
  [Invertible (2 : R)]

/-- Every rank-one idempotent is an idempotent element in the Jordan product ($e \circ e = e$). -/
theorem IsRankOneIdempotent.isIdempotentElem {e : J}
    (he : IsRankOneIdempotent R e) : IsIdempotentElem e :=
  ((isRankOneIdempotent_iff_mul_self_eq R e).mp he).1

end RankOneIdempotentElem

/-! ### 4. Degree-three matrix cubic norm structure and associative-envelope identities -/

section MatrixFinThree

private lemma matrix_one_freudenthal {R : Type*} [CommRing R] (X : Matrix (Fin 3) (Fin 3) R) :
    (1 + X).adjugate - (1 : Matrix (Fin 3) (Fin 3) R).adjugate - X.adjugate =
      X.trace • (1 : Matrix (Fin 3) (Fin 3) R) - X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ↓reduceIte] <;> ring

private lemma matrix_mul_freudenthal_add {R : Type*} [CommRing R]
    (X Y : Matrix (Fin 3) (Fin 3) R) :
    X * ((X + Y).adjugate - X.adjugate - Y.adjugate) + Y * X.adjugate =
      (X.adjugate * Y).trace • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> ring

/-- Explicit $3 \times 3$ matrix adjugate formula in terms of the matrix square, trace, and
adjugate trace: $X^{\mathrm{adj}} = X^2 - \mathrm{tr}(X) X + \mathrm{tr}(X^{\mathrm{adj}}) I_3$. -/
theorem adjugate_fin_three_eq_mul_self_sub {R : Type*} [CommRing R]
    (X : Matrix (Fin 3) (Fin 3) R) :
    X.adjugate = X * X - X.trace • X + X.adjugate.trace • (1 : Matrix (Fin 3) (Fin 3) R) := by
  have h1 := matrix_mul_freudenthal_add X 1
  have h2 : (X + 1).adjugate - X.adjugate - (1 : Matrix (Fin 3) (Fin 3) R).adjugate =
      X.trace • (1 : Matrix (Fin 3) (Fin 3) R) - X := by
    rw [add_comm X 1, sub_right_comm]; exact matrix_one_freudenthal X
  rw [h2, mul_sub, Matrix.mul_smul, mul_one, one_mul, mul_one] at h1
  linear_combination (norm := module) h1

/-- Symmetric bilinear trace pairing $(X, Y) \mapsto \mathrm{tr}(X Y)$ on $3 \times 3$ matrices. -/
def matrixTraceForm (R : Type*) [CommRing R] : LinearMap.BilinForm R (Matrix (Fin 3) (Fin 3) R) :=
  LinearMap.mk₂ R (fun X Y ↦ (X * Y).trace)
    (fun X Y Z ↦ by rw [add_mul, Matrix.trace_add])
    (fun r X Y ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun X Y Z ↦ by rw [mul_add, Matrix.trace_add])
    (fun r X Y ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

/-- Definitional unfolding of `CubicJordan.matrixTraceForm`. -/
theorem matrixTraceForm_def (R : Type*) [CommRing R] :
    matrixTraceForm R = LinearMap.mk₂ R (fun X Y ↦ (X * Y).trace)
      (fun X Y Z ↦ by rw [add_mul, Matrix.trace_add])
      (fun r X Y ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
      (fun X Y Z ↦ by rw [mul_add, Matrix.trace_add])
      (fun r X Y ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]) := by rfl

/-- Evaluation of `CubicJordan.matrixTraceForm` as $\mathrm{tr}(X Y)$. -/
@[simp, grind =]
theorem matrixTraceForm_apply {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    matrixTraceForm R X Y = (X * Y).trace := by rfl

private lemma matrix_trace_adjugate_add {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    (X + Y).adjugate.trace =
      X.adjugate.trace + Y.adjugate.trace + X.trace * Y.trace - (X * Y).trace := by
  simp only [Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.add_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

private lemma matrix_det_add_fin_three {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    (X + Y).det = X.det + (X.adjugate * Y).trace + (X * Y.adjugate).trace + Y.det := by
  simp only [Matrix.det_fin_three, Matrix.adjugate_fin_three, Matrix.trace_fin_three,
    Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]; ring

private lemma matrix_freudenthal_eq {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    (X + Y).adjugate - X.adjugate - Y.adjugate =
      X * Y + Y * X - X.trace • Y - Y.trace • X +
        (X.trace * Y.trace - (X * Y).trace) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [adjugate_fin_three_eq_mul_self_sub (X + Y), adjugate_fin_three_eq_mul_self_sub X,
    adjugate_fin_three_eq_mul_self_sub Y, matrix_trace_adjugate_add X Y, add_mul, mul_add,
    mul_add, Matrix.trace_add]; module

private lemma matrix_freudenthal_add_left {R : Type*} [CommRing R]
    (X Y Z : Matrix (Fin 3) (Fin 3) R) :
    (X + Y + Z).adjugate - (X + Y).adjugate - Z.adjugate =
      ((X + Z).adjugate - X.adjugate - Z.adjugate) +
        ((Y + Z).adjugate - Y.adjugate - Z.adjugate) := by
  rw [matrix_freudenthal_eq (X + Y) Z, matrix_freudenthal_eq X Z, matrix_freudenthal_eq Y Z,
    add_mul, mul_add, Matrix.trace_add, Matrix.trace_add]; module

private lemma matrix_freudenthal_smul_left {R : Type*} [CommRing R]
    (r : R) (X Y : Matrix (Fin 3) (Fin 3) R) :
    (r • X + Y).adjugate - (r • X).adjugate - Y.adjugate =
      r • ((X + Y).adjugate - X.adjugate - Y.adjugate) := by
  rw [matrix_freudenthal_eq (r • X) Y, matrix_freudenthal_eq X Y, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; module

private lemma matrix_freudenthal_mul_add {R : Type*} [CommRing R]
    (X Y : Matrix (Fin 3) (Fin 3) R) :
    ((X + Y).adjugate - X.adjugate - Y.adjugate) * X + X.adjugate * Y =
      (X.adjugate * Y).trace • (1 : Matrix (Fin 3) (Fin 3) R) := by
  have h := congrArg Matrix.transpose (matrix_mul_freudenthal_add X.transpose Y.transpose)
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_transpose,
    ← Matrix.adjugate_transpose] at h
  rw [← Matrix.transpose_add, ← Matrix.adjugate_transpose, Matrix.transpose_transpose] at h
  rwa [← Matrix.trace_transpose (X.adjugate * Y), Matrix.transpose_mul, Matrix.trace_mul_comm]

private lemma matrix_mul_self_eq {R : Type*} [CommRing R] (X : Matrix (Fin 3) (Fin 3) R) :
    X * X = X.adjugate + X.trace • X - X.adjugate.trace • (1 : Matrix (Fin 3) (Fin 3) R) := by
  linear_combination (norm := abel) -(adjugate_fin_three_eq_mul_self_sub X)

private lemma matrix_mul_freudenthal_mul {R : Type*} [CommRing R]
    (X Y : Matrix (Fin 3) (Fin 3) R) :
    X * ((X + Y).adjugate - X.adjugate - Y.adjugate) * X =
      (X.adjugate * Y).trace • X - X.det • Y := by
  rw [eq_sub_of_add_eq (matrix_mul_freudenthal_add X Y), sub_mul, Matrix.smul_mul, one_mul,
    mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, mul_one]

private lemma matrix_freudenthal_adjugate_left {R : Type*} [CommRing R]
    (X Y : Matrix (Fin 3) (Fin 3) R) :
    (X.adjugate + Y).adjugate - X.adjugate.adjugate - Y.adjugate =
      (X * Y).trace • X - X * Y * X := by
  have h1 := matrix_mul_freudenthal_add X Y
  rw [matrix_freudenthal_eq X Y] at h1
  simp only [mul_add, mul_sub, Matrix.mul_smul, mul_one, ← mul_assoc] at h1
  rw [matrix_mul_self_eq X] at h1
  simp only [add_mul, sub_mul, Matrix.smul_mul, one_mul] at h1
  rw [matrix_freudenthal_eq X.adjugate Y]
  linear_combination (norm := module) h1

private lemma matrix_adjugate_freudenthal_self {R : Type*} [CommRing R]
    (X Y : Matrix (Fin 3) (Fin 3) R) :
    (X.adjugate + ((X + Y).adjugate - X.adjugate - Y.adjugate)).adjugate -
        X.adjugate.adjugate - ((X + Y).adjugate - X.adjugate - Y.adjugate).adjugate =
      X.det • Y + (X.adjugate * Y).trace • X := by
  set Z := (X + Y).adjugate - X.adjugate - Y.adjugate
  have htr : (X * Z).trace = 2 * (X.adjugate * Y).trace := by
    rw [eq_sub_of_add_eq (matrix_mul_freudenthal_add X Y), Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul,
      Matrix.trace_mul_comm Y X.adjugate]; ring
  rw [matrix_freudenthal_adjugate_left X Z, htr, matrix_mul_freudenthal_mul X Y]; module

private lemma matrix_freudenthal_adjugate_self {R : Type*} [CommRing R]
    (X Y : Matrix (Fin 3) (Fin 3) R) :
    (X + ((X.adjugate + Y).adjugate - X.adjugate.adjugate - Y.adjugate)).adjugate -
        X.adjugate - ((X.adjugate + Y).adjugate - X.adjugate.adjugate - Y.adjugate).adjugate =
      X.det • Y + (X * Y).trace • X.adjugate := by
  have hsq := matrix_mul_self_eq X
  have htr_sq : (X * X).trace = X.trace * X.trace - 2 * X.adjugate.trace := by
    have ht := congrArg Matrix.trace hsq
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, smul_eq_mul] at ht
    linear_combination ht
  have hcub : X * X * X = X.det • (1 : Matrix (Fin 3) (Fin 3) R) + X.trace • (X * X) -
      X.adjugate.trace • X := by
    have h := congrArg (X * ·) (adjugate_fin_three_eq_mul_self_sub X)
    rw [Matrix.mul_adjugate, mul_add, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one,
      ← mul_assoc] at h
    linear_combination (norm := module) -h
  have hXZX2 : X * ((X + Y).adjugate - X.adjugate - Y.adjugate) * X =
      X * X * Y * X + X * Y * X * X - X.trace • (X * Y * X) - Y.trace • (X * X * X) +
        (X.trace * Y.trace - (X * Y).trace) • (X * X) := by
    rw [matrix_freudenthal_eq X Y]
    simp only [mul_add, mul_sub, add_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, ← mul_assoc]
  have htr2 : (X * Y * X).trace =
      (X.adjugate * Y).trace + X.trace * (X * Y).trace - X.adjugate.trace * Y.trace := by
    rw [Matrix.trace_mul_comm (X * Y) X, ← mul_assoc, hsq, sub_mul, add_mul, Matrix.smul_mul,
      Matrix.smul_mul, one_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have htr3 : (X * (X * Y * X)).trace =
      X.det * Y.trace + X.trace * (X * Y * X).trace - X.adjugate.trace * (X * Y).trace := by
    rw [Matrix.trace_mul_comm X (X * Y * X), Matrix.trace_mul_comm (X * Y * X) X, ← mul_assoc,
      ← mul_assoc, Matrix.trace_mul_comm (X * X * Y) X, ← mul_assoc, ← mul_assoc, hcub, sub_mul,
      add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      one_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Matrix.trace_mul_comm (X * Y) X, ← mul_assoc]
  rw [matrix_freudenthal_adjugate_left X Y, matrix_freudenthal_eq X _]
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul]
  rw [htr3, htr2, htr_sq, show X * (X * Y * X) = X * X * Y * X by simp only [mul_assoc]]
  linear_combination (norm := module)
    hXZX2 - matrix_mul_freudenthal_mul X Y - Y.trace • hcub + (X * Y).trace • hsq

private lemma matrix_adjugate_freudenthal_add {R : Type*} [CommRing R]
    (X Y : Matrix (Fin 3) (Fin 3) R) :
    ((X + Y).adjugate - X.adjugate - Y.adjugate).adjugate +
        ((X.adjugate + Y.adjugate).adjugate - X.adjugate.adjugate - Y.adjugate.adjugate) =
      (X.adjugate * Y).trace • Y + (X * Y.adjugate).trace • X := by
  rw [matrix_freudenthal_eq X Y, matrix_freudenthal_adjugate_left X Y.adjugate]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.adjugate_fin_three, Matrix.trace_fin_three, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> ring

/-- Canonical `CubicNorm` structure on $3 \times 3$ matrices `Matrix (Fin 3) (Fin 3) R` over any
commutative ring `R`, with `norm := Matrix.det`, `adjoint := Matrix.adjugate`, and
`traceForm X Y := Matrix.trace (X * Y)`. -/
instance instCubicNormMatrixFinThree (R : Type*) [CommRing R] :
    CubicNorm R (Matrix (Fin 3) (Fin 3) R) where
  norm := Matrix.det
  adjoint := Matrix.adjugate
  traceForm := matrixTraceForm R
  norm_one := Matrix.det_one
  norm_smul r X := by simp [Fintype.card_fin]
  adjoint_one := Matrix.adjugate_one
  adjoint_smul r X := by simpa [Fintype.card_fin] using Matrix.adjugate_smul r X
  freudenthal_add_left X Y Z := by exact matrix_freudenthal_add_left X Y Z
  freudenthal_smul_left r X Y := by exact matrix_freudenthal_smul_left r X Y
  traceForm_symm X Y := by rw [matrixTraceForm_apply, matrixTraceForm_apply, Matrix.trace_mul_comm]
  traceForm_one_one := by
    rw [matrixTraceForm_apply, one_mul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  one_freudenthal X := by rw [matrix_one_freudenthal X, matrixTraceForm_apply, one_mul]
  norm_add X Y := by exact matrix_det_add_fin_three X Y
  traceForm_adjoint_self X := by
    rw [matrixTraceForm_apply, Matrix.adjugate_mul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_comm]
  norm_adjoint X := by simpa [Fintype.card_fin] using Matrix.det_adjugate X
  adjoint_adjoint X := by simpa [Fintype.card_fin, pow_one] using Matrix.adjugate_adjugate' X
  adjoint_freudenthal_self X Y := by exact matrix_adjugate_freudenthal_self X Y
  freudenthal_adjoint_self X Y := by exact matrix_freudenthal_adjugate_self X Y
  adjoint_freudenthal_add X Y := by exact matrix_adjugate_freudenthal_add X Y

/-- On `Matrix (Fin 3) (Fin 3) R`, `CubicJordan.norm` evaluates to `Matrix.det`. -/
@[simp, grind =] theorem norm_matrix_eq_det {R : Type*} [CommRing R]
    (X : Matrix (Fin 3) (Fin 3) R) : norm R X = X.det := by rw [norm_def]; rfl

/-- On `Matrix (Fin 3) (Fin 3) R`, `CubicJordan.adjoint` evaluates to `Matrix.adjugate`. -/
@[simp, grind =] theorem adjoint_matrix_eq_adjugate {R : Type*} [CommRing R]
    (X : Matrix (Fin 3) (Fin 3) R) : adjoint R X = X.adjugate := by rw [adjoint_def]; rfl

/-- On `Matrix (Fin 3) (Fin 3) R`, `CubicJordan.traceForm` evaluates to $\mathrm{tr}(X Y)$. -/
@[simp, grind =] theorem traceForm_matrix_apply {R : Type*} [CommRing R]
    (X Y : Matrix (Fin 3) (Fin 3) R) : traceForm R X Y = (X * Y).trace := by
  rw [traceForm_def]; exact matrixTraceForm_apply X Y

/-- On `Matrix (Fin 3) (Fin 3) R`, `CubicJordan.trace` evaluates to `Matrix.trace`. -/
@[simp, grind =] theorem trace_matrix_apply {R : Type*} [CommRing R]
    (X : Matrix (Fin 3) (Fin 3) R) : trace R X = X.trace := by
  rw [trace_apply, traceForm_matrix_apply, one_mul]

/-- On `Matrix (Fin 3) (Fin 3) R`, `CubicJordan.spur` evaluates to
$\mathrm{tr}(X^{\mathrm{adj}})$. -/
@[simp, grind =] theorem spur_matrix_apply {R : Type*} [CommRing R]
    (X : Matrix (Fin 3) (Fin 3) R) : spur R X = X.adjugate.trace := by
  rw [spur_def, adjoint_matrix_eq_adjugate, traceForm_matrix_apply, one_mul]

/-- Explicit associative-envelope formula for the Freudenthal cross product on $M_3(R)$ over any
commutative ring `R`:
$X \times Y = X Y + Y X - \mathrm{tr}(X) Y - \mathrm{tr}(Y) X +
(\mathrm{tr}(X)\mathrm{tr}(Y) - \mathrm{tr}(X Y)) I_3$. -/
theorem freudenthalProd_matrix_apply {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    freudenthalProd R X Y = X * Y + Y * X - X.trace • Y - Y.trace • X +
      (X.trace * Y.trace - (X * Y).trace) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [freudenthalProd_def, adjoint_matrix_eq_adjugate, adjoint_matrix_eq_adjugate,
    adjoint_matrix_eq_adjugate, matrix_freudenthal_eq]

/-- Over any commutative ring `R` (without assuming `2` is invertible), Springer's quadratic
operator on $M_3(R)$ acts by the associative sandwich $U_X(Y) = X Y X$. -/
theorem springerQuadOp_matrix_apply {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    springerQuadOp R X Y = X * Y * X := by
  rw [springerQuadOp_apply, traceForm_matrix_apply, adjoint_matrix_eq_adjugate,
    freudenthalProd_def, adjoint_matrix_eq_adjugate, adjoint_matrix_eq_adjugate,
    adjoint_matrix_eq_adjugate, matrix_freudenthal_adjugate_left]; abel

/-- Left associative-envelope polarization of $X X^{\mathrm{adj}} = \det(X) I_3$ on $M_3(R)$ over
any commutative ring `R`:
$X (X \times Y) + Y X^{\mathrm{adj}} = \mathrm{tr}(X^{\mathrm{adj}} Y) I_3$. -/
theorem mul_freudenthalProd_matrix_add {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    X * freudenthalProd R X Y + Y * X.adjugate =
      (X.adjugate * Y).trace • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [freudenthalProd_def, adjoint_matrix_eq_adjugate, adjoint_matrix_eq_adjugate,
    adjoint_matrix_eq_adjugate]; exact matrix_mul_freudenthal_add X Y

/-- Right associative-envelope polarization of $X^{\mathrm{adj}} X = \det(X) I_3$ on $M_3(R)$ over
any commutative ring `R`:
$(X \times Y) X + X^{\mathrm{adj}} Y = \mathrm{tr}(X^{\mathrm{adj}} Y) I_3$. -/
theorem freudenthalProd_matrix_mul_add {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    freudenthalProd R X Y * X + X.adjugate * Y =
      (X.adjugate * Y).trace • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [freudenthalProd_def, adjoint_matrix_eq_adjugate, adjoint_matrix_eq_adjugate,
    adjoint_matrix_eq_adjugate]; exact matrix_freudenthal_mul_add X Y

/-- Symmetric bilinear trace pairing $(X, Y) \mapsto \mathrm{tr}(X Y)$ on the symmetrized matrix
carrier `(Matrix (Fin 3) (Fin 3) R)ˢʸᵐ`. -/
def symAlgMatrixTraceForm (R : Type*) [CommRing R] :
    LinearMap.BilinForm R (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ :=
  LinearMap.mk₂ R (fun X Y ↦ (SymAlg.unsym X * SymAlg.unsym Y).trace)
    (fun X Y Z ↦ by simp only [SymAlg.unsym_add, add_mul, Matrix.trace_add])
    (fun r X Y ↦ by simp only [SymAlg.unsym_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun X Y Z ↦ by simp only [SymAlg.unsym_add, mul_add, Matrix.trace_add])
    (fun r X Y ↦ by simp only [SymAlg.unsym_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

/-- Definitional unfolding of `CubicJordan.symAlgMatrixTraceForm`. -/
theorem symAlgMatrixTraceForm_def (R : Type*) [CommRing R] :
    symAlgMatrixTraceForm R = LinearMap.mk₂ R (fun X Y ↦ (SymAlg.unsym X * SymAlg.unsym Y).trace)
      (fun X Y Z ↦ by simp only [SymAlg.unsym_add, add_mul, Matrix.trace_add])
      (fun r X Y ↦ by
        simp only [SymAlg.unsym_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
      (fun X Y Z ↦ by simp only [SymAlg.unsym_add, mul_add, Matrix.trace_add])
      (fun r X Y ↦ by
        simp only [SymAlg.unsym_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]) := by rfl

/-- Evaluation of `symAlgMatrixTraceForm` as $\mathrm{tr}(\mathrm{unsym}(X)\,\mathrm{unsym}(Y))$. -/
@[simp, grind =] theorem symAlgMatrixTraceForm_apply {R : Type*} [CommRing R]
    (X Y : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ) :
    symAlgMatrixTraceForm R X Y = (SymAlg.unsym X * SymAlg.unsym Y).trace := by rfl

/-- Canonical `CubicNorm` structure on the symmetrized $3 \times 3$ matrix carrier
`(Matrix (Fin 3) (Fin 3) R)ˢʸᵐ` over any commutative ring `R`, transported from
`instCubicNormMatrixFinThree R` along `SymAlg.sym` / `SymAlg.unsym`. -/
instance instCubicNormSymAlgMatrixFinThree (R : Type*) [CommRing R] :
    CubicNorm R (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ where
  norm X := (SymAlg.unsym X).det
  adjoint X := SymAlg.sym (SymAlg.unsym X).adjugate
  traceForm := symAlgMatrixTraceForm R
  norm_one := by simp
  norm_smul r X := by simp [Fintype.card_fin]
  adjoint_one := by simp
  adjoint_smul r X := SymAlg.unsym_injective <| by
    simpa [Fintype.card_fin] using Matrix.adjugate_smul r (SymAlg.unsym X)
  freudenthal_add_left X Y Z := SymAlg.unsym_injective <| by
    simpa only [SymAlg.unsym_sub, SymAlg.unsym_add, SymAlg.unsym_sym] using
      matrix_freudenthal_add_left (SymAlg.unsym X) (SymAlg.unsym Y) (SymAlg.unsym Z)
  freudenthal_smul_left r X Y := SymAlg.unsym_injective <| by
    simpa only [SymAlg.unsym_sub, SymAlg.unsym_add, SymAlg.unsym_smul, SymAlg.unsym_sym] using
      matrix_freudenthal_smul_left r (SymAlg.unsym X) (SymAlg.unsym Y)
  traceForm_symm X Y := by
    rw [symAlgMatrixTraceForm_apply, symAlgMatrixTraceForm_apply, Matrix.trace_mul_comm]
  traceForm_one_one := by
    rw [symAlgMatrixTraceForm_apply, SymAlg.unsym_one, one_mul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat]
  one_freudenthal X := SymAlg.unsym_injective <| by
    simpa only [SymAlg.unsym_sub, SymAlg.unsym_add, SymAlg.unsym_smul, SymAlg.unsym_one,
      SymAlg.unsym_sym, symAlgMatrixTraceForm_apply, one_mul] using
      matrix_one_freudenthal (SymAlg.unsym X)
  norm_add X Y := by exact matrix_det_add_fin_three (SymAlg.unsym X) (SymAlg.unsym Y)
  traceForm_adjoint_self X := by
    rw [symAlgMatrixTraceForm_apply, SymAlg.unsym_sym, Matrix.adjugate_mul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_comm]
  norm_adjoint X := by simpa [Fintype.card_fin] using Matrix.det_adjugate (SymAlg.unsym X)
  adjoint_adjoint X := SymAlg.unsym_injective <| by
    simpa [Fintype.card_fin, pow_one] using Matrix.adjugate_adjugate' (SymAlg.unsym X)
  adjoint_freudenthal_self X Y := SymAlg.unsym_injective <| by
    simpa only [SymAlg.unsym_sub, SymAlg.unsym_add, SymAlg.unsym_smul, SymAlg.unsym_sym,
      symAlgMatrixTraceForm_apply] using
      matrix_adjugate_freudenthal_self (SymAlg.unsym X) (SymAlg.unsym Y)
  freudenthal_adjoint_self X Y := SymAlg.unsym_injective <| by
    simpa only [SymAlg.unsym_sub, SymAlg.unsym_add, SymAlg.unsym_smul, SymAlg.unsym_sym,
      symAlgMatrixTraceForm_apply] using
      matrix_freudenthal_adjugate_self (SymAlg.unsym X) (SymAlg.unsym Y)
  adjoint_freudenthal_add X Y := SymAlg.unsym_injective <| by
    simpa only [SymAlg.unsym_sub, SymAlg.unsym_add, SymAlg.unsym_smul, SymAlg.unsym_sym,
      symAlgMatrixTraceForm_apply] using
      matrix_adjugate_freudenthal_add (SymAlg.unsym X) (SymAlg.unsym Y)

/-- On `(Matrix (Fin 3) (Fin 3) R)ˢʸᵐ`, `CubicJordan.norm` evaluates to
$\det(\mathrm{unsym}(X))$. -/
@[simp, grind =] theorem norm_symAlg_matrix {R : Type*} [CommRing R]
    (X : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ) : norm R X = (SymAlg.unsym X).det := by rw [norm_def]; rfl

/-- On `(Matrix (Fin 3) (Fin 3) R)ˢʸᵐ`, `CubicJordan.adjoint` evaluates to
`SymAlg.sym (SymAlg.unsym X).adjugate`. -/
@[simp, grind =] theorem adjoint_symAlg_matrix {R : Type*} [CommRing R]
    (X : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ) : adjoint R X = SymAlg.sym (SymAlg.unsym X).adjugate := by
  rw [adjoint_def]; rfl

/-- On `(Matrix (Fin 3) (Fin 3) R)ˢʸᵐ`, `CubicJordan.traceForm` evaluates to
$\mathrm{tr}(\mathrm{unsym}(X)\,\mathrm{unsym}(Y))$. -/
@[simp, grind =] theorem traceForm_symAlg_matrix_apply {R : Type*} [CommRing R]
    (X Y : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ) :
    traceForm R X Y = (SymAlg.unsym X * SymAlg.unsym Y).trace := by
  rw [traceForm_def]; exact symAlgMatrixTraceForm_apply X Y

/-- On `(Matrix (Fin 3) (Fin 3) R)ˢʸᵐ`, `CubicJordan.trace` evaluates to
`(SymAlg.unsym X).trace`. -/
@[simp, grind =] theorem trace_symAlg_matrix_apply {R : Type*} [CommRing R]
    (X : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ) : trace R X = (SymAlg.unsym X).trace := by
  rw [trace_apply, traceForm_symAlg_matrix_apply, SymAlg.unsym_one, one_mul]

/-- Invertibility of `(2 : R)` induces `Invertible (2 : Matrix n n R)` via scalar diagonal
matrices. -/
scoped instance instInvertibleTwoMatrix {R n : Type*} [CommRing R] [Invertible (2 : R)] [Fintype n]
    [DecidableEq n] : Invertible (2 : Matrix n n R) where
  invOf := ⅟(2 : R) • (1 : Matrix n n R)
  invOf_mul_self := by
    rw [show (2 : Matrix n n R) = (2 : R) • 1 by rw [← one_add_one_eq_two, two_smul],
      Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, invOf_mul_self, one_smul]
  mul_invOf_self := by
    rw [show (2 : Matrix n n R) = (2 : R) • 1 by rw [← one_add_one_eq_two, two_smul],
      Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_invOf_self, one_smul]

/-- When `2` is invertible in `R`, the symmetrized $3 \times 3$ matrix Jordan algebra
`(Matrix (Fin 3) (Fin 3) R)ˢʸᵐ` is a compatible cubic Jordan algebra (`IsCubicJordan`). -/
instance instIsCubicJordanSymAlgMatrixFinThree (R : Type*) [CommRing R] [Invertible (2 : R)] :
    IsCubicJordan R (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ where
  two_smul_mul X Y := SymAlg.unsym_injective <| by
    have hmul : (2 : R) • SymAlg.unsym (X * Y) =
        SymAlg.unsym X * SymAlg.unsym Y + SymAlg.unsym Y * SymAlg.unsym X := by
      rw [SymAlg.unsym_mul]
      change (2 : R) • ((⅟(2 : R) • (1 : Matrix (Fin 3) (Fin 3) R)) *
        (SymAlg.unsym X * SymAlg.unsym Y + SymAlg.unsym Y * SymAlg.unsym X)) = _
      rw [Matrix.smul_mul, one_mul, smul_smul, mul_invOf_self, one_smul]
    rw [SymAlg.unsym_smul, hmul]
    simp only [freudenthalProd_def, SymAlg.unsym_sub, SymAlg.unsym_add, SymAlg.unsym_smul,
      SymAlg.unsym_one, adjoint_symAlg_matrix, SymAlg.unsym_sym, trace_symAlg_matrix_apply,
      traceForm_symAlg_matrix_apply]
    rw [matrix_freudenthal_eq (SymAlg.unsym X) (SymAlg.unsym Y)]; module

/-! ### 5. Nontrivial positive and negative separation witnesses -/

/-- The elementary matrix $E_{0,0} = \mathrm{single}(0, 0, 1)$ is a rank-one idempotent in
`Matrix (Fin 3) (Fin 3) R`. -/
theorem isRankOneIdempotent_matrix_single_zero (R : Type*) [CommRing R] :
    IsRankOneIdempotent R (Matrix.single 0 0 1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [isRankOneIdempotent_iff, adjoint_matrix_eq_adjugate, trace_matrix_apply]
  refine ⟨?_, by simp⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two, Fin.succAbove, Fin.lt_def]

/-- Over any commutative ring `R`, `Matrix (Fin 3) (Fin 3) R` admits a rank-one idempotent. -/
theorem exists_isRankOneIdempotent_matrix (R : Type*) [CommRing R] :
    ∃ E : Matrix (Fin 3) (Fin 3) R, IsRankOneIdempotent R E :=
  ⟨Matrix.single 0 0 1, isRankOneIdempotent_matrix_single_zero R⟩

/-- Over any nontrivial commutative ring `R`, `1` is not a Freudenthal white point in $M_3(R)$. -/
theorem not_isFreudenthalPoint_one_matrix (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsFreudenthalPoint R (1 : Matrix (Fin 3) (Fin 3) R) := not_isFreudenthalPoint_one R

/-- Over any nontrivial commutative ring `R`, $M_3(R)$ contains non-white-point elements. -/
theorem exists_not_isFreudenthalPoint_matrix (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ X : Matrix (Fin 3) (Fin 3) R, ¬ IsFreudenthalPoint R X :=
  ⟨1, not_isFreudenthalPoint_one_matrix R⟩

/-- Over any nontrivial commutative ring `R`, $M_3(R)$ contains non-rank-one-idempotent elements. -/
theorem exists_not_isRankOneIdempotent_matrix (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ X : Matrix (Fin 3) (Fin 3) R, ¬ IsRankOneIdempotent R X :=
  ⟨1, not_isRankOneIdempotent_one R⟩

/-- Over any nontrivial commutative ring `R`, the rank-two diagonal projection
$E_{0,0} + E_{1,1}$ has non-vanishing adjugate $E_{2,2} \ne 0$ and zero determinant, separating
rank-two elements ($X^\# \ne 0, N(X) = 0$) from Freudenthal white points ($X^\# = 0, N(X) = 0$). -/
theorem exists_norm_eq_zero_not_isFreudenthalPoint_matrix (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ X : Matrix (Fin 3) (Fin 3) R, norm R X = 0 ∧ ¬ IsFreudenthalPoint R X := by
  refine ⟨Matrix.single 0 0 1 + Matrix.single 1 1 1,
    by simp [norm_matrix_eq_det, Matrix.det_fin_three], ?_⟩
  rw [isFreudenthalPoint_iff, adjoint_matrix_eq_adjugate]
  rintro ⟨hadj, -⟩
  have h22 : (Matrix.single 0 0 (1 : R) + Matrix.single 1 1 1 :
      Matrix (Fin 3) (Fin 3) R).adjugate 2 2 = 0 := by rw [hadj]; rfl
  simp [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two, Fin.succAbove,
    Fin.lt_def] at h22
  norm_num at h22

/-- Over any nontrivial commutative ring `R`, `0` is a Freudenthal white point that is not a
rank-one idempotent, separating `IsFreudenthalPoint` from `IsRankOneIdempotent`. -/
theorem exists_isFreudenthalPoint_not_isRankOneIdempotent_matrix
    (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ X : Matrix (Fin 3) (Fin 3) R, IsFreudenthalPoint R X ∧ ¬ IsRankOneIdempotent R X :=
  ⟨0, isFreudenthalPoint_zero R, not_isRankOneIdempotent_zero R⟩

/-- Over any commutative ring `R` with `Invertible (2 : R)`, `(Matrix (Fin 3) (Fin 3) R)ˢʸᵐ`
contains Jordan-invertible elements (for instance `1`). -/
theorem exists_isJordanInvertible_symAlg_matrix (R : Type*) [CommRing R] [Invertible (2 : R)] :
    ∃ X : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ, CommJordan.IsJordanInvertible R X :=
  ⟨1, (isJordanInvertible_iff_isUnit_norm R 1).mpr (by rw [norm_one]; exact isUnit_one)⟩

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`, the rank-two element
`SymAlg.sym (E_{0,0} + E_{1,1})` has nonzero adjoint yet is not Jordan-invertible. -/
theorem exists_not_isJordanInvertible_symAlg_matrix (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] :
    ∃ X : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ,
      adjoint R X ≠ 0 ∧ ¬ CommJordan.IsJordanInvertible R X := by
  obtain ⟨M, hM_norm, hM_not_fp⟩ := exists_norm_eq_zero_not_isFreudenthalPoint_matrix R
  refine ⟨SymAlg.sym M, fun hadj ↦ hM_not_fp <| (isFreudenthalPoint_iff R M).mpr ⟨?_, hM_norm⟩, ?_⟩
  · rw [adjoint_matrix_eq_adjugate]
    simpa only [adjoint_symAlg_matrix, SymAlg.unsym_sym, SymAlg.unsym_zero] using
      congrArg SymAlg.unsym hadj
  · rw [isJordanInvertible_iff_isUnit_norm, norm_symAlg_matrix, SymAlg.unsym_sym,
      ← norm_matrix_eq_det, hM_norm]
    exact not_isUnit_zero

end MatrixFinThree

end CubicJordan
