module

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Springer--McCrimmon Cubic Norm Structures and Freudenthal White Points

Characteristic-free axiomatic theory of Springer--McCrimmon cubic norm structures, Freudenthal
cross products, Springer quadratic operators, Zariski-generic polarization over
$\mathbb{Q}$-algebras, Freudenthal white points, and characteristic-free rank-one idempotents:

1. **Cubic norm structures (`CubicJordan.CubicNorm`)**: over any commutative ring `R`, a cubic
   norm structure on a pointed `R`-module `(J, 1)` packages a degree-$3$ norm `norm : J → R`, a
   quadratic adjoint map `adjoint : J → J`, and a symmetric bilinear trace pairing
   `traceForm : LinearMap.BilinForm R J` obeying the Freudenthal--McCrimmon basepoint, directional
   derivative, and iterated adjoint identities without invertibility hypotheses on `2` or `3`.
2. **Polarization, quadratic spur, and Springer quadratic operator**: we construct the symmetric
   `R`-bilinear Freudenthal cross product `freudenthalProd` (`freudenthalBilin`), the linear
   `trace`, the quadratic `spur`, associativity `traceForm_freudenthalProd_assoc`, the spur laws
   `two_mul_spur`, `spur_add`, and `spur_adjoint`, and Springer's quadratic representation
   `springerQuadOp` satisfying $(U_x(y))^\# = U_{x^\#}(y^\#)$, $U_x(U_{x^\#}(z)) = N(x)^2 z$, and
   $3 N(U_x(y)) = 3 N(x)^2 N(y)$.
3. **Zariski-generic polarization over $\mathbb{Q}$-algebra domains**: over a torsion-free module
   over an integral domain `D` carrying `[Algebra ℚ D]`, Euler's identity and $(u^\#)^\# = N(u) u$
   imply $N(x^\#) = N(x)^2$ (`domain_norm_adjoint`) and all three polarized cross-product laws
   (`domain_adjoint_freudenthal_self`, `domain_adjoint_freudenthal_add`,
   `domain_freudenthal_adjoint_self`), together with universal polynomial-transfer principles
   (`universal_cubicNorm_identities`, `universal_norm_springerQuadOp`) descending these identities
   and $N(U_A(B)) = N(A)^2 N(B)$ to arbitrary commutative rings.
4. **Freudenthal white points and rank-one idempotents**: we define `IsFreudenthalPoint`
   ($x^\# = 0 \land N(x) = 0$) and `IsRankOneIdempotent` ($e^\# = 0 \land T(e) = 1$), proving
   scalar closure, cross-product stability (`isFreudenthalPoint_freudenthalProd`,
   `IsFreudenthalPoint.freudenthalProd`), incidence orthogonality
   (`traceForm_freudenthalProd_self_left`, `traceForm_freudenthalProd_self_right`), and
   `IsRankOneIdempotent.isFreudenthalPoint` across all characteristics (including `2` and `3`).

## Main declarations

- `CubicJordan.CubicNorm`, `CubicJordan.norm`, `CubicJordan.adjoint`, `CubicJordan.traceForm`,
  `CubicJordan.freudenthalProd`, `CubicJordan.freudenthalBilin`, `CubicJordan.trace`,
  `CubicJordan.spur`, `CubicJordan.springerQuadOp`
- `CubicJordan.traceForm_freudenthalProd_assoc`, `CubicJordan.trace_freudenthalProd`,
  `CubicJordan.two_mul_spur`, `CubicJordan.spur_add`, `CubicJordan.spur_adjoint`,
  `CubicJordan.freudenthalProd_adjoint_self`
- `CubicJordan.springerQuadOp_apply_one`, `CubicJordan.springerQuadOp_adjoint_left`,
  `CubicJordan.adjoint_springerQuadOp`, `CubicJordan.traceForm_springerQuadOp_comm`,
  `CubicJordan.springerQuadOp_springerQuadOp_adjoint`,
  `CubicJordan.springerQuadOp_adjoint_springerQuadOp`, `CubicJordan.three_mul_norm_springerQuadOp`
- `CubicJordan.domain_norm_adjoint`, `CubicJordan.domain_adjoint_freudenthal_self`,
  `CubicJordan.domain_adjoint_freudenthal_add`, `CubicJordan.domain_freudenthal_adjoint_self`,
  `CubicJordan.universal_cubicNorm_identities`, `CubicJordan.universal_norm_springerQuadOp`
- `CubicJordan.IsFreudenthalPoint`, `CubicJordan.isFreudenthalPoint_freudenthalProd`,
  `CubicJordan.IsFreudenthalPoint.freudenthalProd`,
  `CubicJordan.traceForm_freudenthalProd_self_left`,
  `CubicJordan.traceForm_freudenthalProd_self_right`
- `CubicJordan.IsRankOneIdempotent`, `CubicJordan.IsRankOneIdempotent.isFreudenthalPoint`
-/

public section

namespace CubicJordan

/-! ### 1. Cubic norm structures and core operators -/

/-- A Springer--McCrimmon cubic norm structure on a pointed `R`-module `(J, 1)` over a commutative
ring `R`, consisting of a cubic norm `norm : J → R`, a quadratic adjoint map `adjoint : J → J`,
and a symmetric bilinear trace pairing `traceForm : LinearMap.BilinForm R J` obeying the
characteristic-free Freudenthal--McCrimmon identities. -/
class CubicNorm (R J : Type*) [CommRing R] [AddCommGroup J] [One J] [Module R J] where
  /-- The cubic norm map $N : J \to R$. -/
  norm : J → R
  /-- The quadratic adjoint (sharp) map $x \mapsto x^\#$ on `J`. -/
  adjoint : J → J
  /-- The symmetric bilinear trace pairing $T : J \times J \to R$. -/
  traceForm : LinearMap.BilinForm R J
  /-- Normalization $N(1) = 1$ at the basepoint. -/
  norm_one : norm 1 = 1
  /-- Cubic homogeneity $N(r x) = r^3 N(x)$. -/
  norm_smul (r : R) (x : J) : norm (r • x) = r ^ 3 * norm x
  /-- Normalization $1^\# = 1$ at the basepoint. -/
  adjoint_one : adjoint 1 = 1
  /-- Quadratic homogeneity $(r x)^\# = r ^ 2 x^\#$. -/
  adjoint_smul (r : R) (x : J) : adjoint (r • x) = r ^ 2 • adjoint x
  /-- Left additivity of $(x, y) \mapsto (x + y)^\# - x^\# - y^\#$. -/
  freudenthal_add_left (x y z : J) :
    adjoint (x + y + z) - adjoint (x + y) - adjoint z =
      (adjoint (x + z) - adjoint x - adjoint z) + (adjoint (y + z) - adjoint y - adjoint z)
  /-- Left `R`-linearity of $(x, y) \mapsto (x + y)^\# - x^\# - y^\#$. -/
  freudenthal_smul_left (r : R) (x y : J) :
    adjoint (r • x + y) - adjoint (r • x) - adjoint y =
      r • (adjoint (x + y) - adjoint x - adjoint y)
  /-- Symmetry $T(x, y) = T(y, x)$ of the bilinear trace pairing. -/
  traceForm_symm (x y : J) : traceForm x y = traceForm y x
  /-- Degree-$3$ trace normalization $T(1, 1) = 3$. -/
  traceForm_one_one : traceForm 1 1 = 3
  /-- Basepoint cross-product law $1 \times x = T(1, x) 1 - x$. -/
  one_freudenthal (x : J) :
    adjoint (1 + x) - adjoint 1 - adjoint x = traceForm 1 x • (1 : J) - x
  /-- Cubic expansion $N(x + y) = N(x) + T(x^\#, y) + T(x, y^\#) + N(y)$. -/
  norm_add (x y : J) :
    norm (x + y) = norm x + traceForm (adjoint x) y + traceForm x (adjoint y) + norm y
  /-- Euler's degree-$3$ identity $T(x^\#, x) = 3 N(x)$. -/
  traceForm_adjoint_self (x : J) : traceForm (adjoint x) x = 3 * norm x
  /-- Norm of the adjoint $N(x^\#) = N(x)^2$. -/
  norm_adjoint (x : J) : norm (adjoint x) = norm x ^ 2
  /-- Iterated adjoint law $(x^\#)^\# = N(x) x$. -/
  adjoint_adjoint (x : J) : adjoint (adjoint x) = norm x • x
  /-- First polarized adjoint identity $x^\# \times (x \times y) = N(x) y + T(x^\#, y) x$. -/
  adjoint_freudenthal_self (x y : J) :
    adjoint (adjoint x + (adjoint (x + y) - adjoint x - adjoint y)) -
        adjoint (adjoint x) - adjoint (adjoint (x + y) - adjoint x - adjoint y) =
      norm x • y + traceForm (adjoint x) y • x
  /-- Dual polarized adjoint identity $x \times (x^\# \times y) = N(x) y + T(x, y) x^\#$. -/
  freudenthal_adjoint_self (x y : J) :
    adjoint (x + (adjoint (adjoint x + y) - adjoint (adjoint x) - adjoint y)) -
        adjoint x - adjoint (adjoint (adjoint x + y) - adjoint (adjoint x) - adjoint y) =
      norm x • y + traceForm x y • adjoint x
  /-- Polarized adjoint sum law
  $(x \times y)^\# + x^\# \times y^\# = T(x^\#, y) y + T(x, y^\#) x$. -/
  adjoint_freudenthal_add (x y : J) :
    adjoint (adjoint (x + y) - adjoint x - adjoint y) +
        (adjoint (adjoint x + adjoint y) - adjoint (adjoint x) - adjoint (adjoint y)) =
      traceForm (adjoint x) y • y + traceForm x (adjoint y) • x

section CoreDefs

variable (R : Type*) {J : Type*} [CommRing R] [AddCommGroup J] [One J] [Module R J]
  [CubicNorm R J]

/-- The cubic norm $N(x) \in R$ of an element `x : J` with explicit scalar ring `R`. -/
def norm (x : J) : R := CubicNorm.norm (R := R) x

/-- Definitional unfolding of `CubicJordan.norm`. -/
theorem norm_def (x : J) : norm R x = CubicNorm.norm (R := R) x := by rfl

/-- The quadratic adjoint $x^\# \in J$ of an element `x : J` with explicit scalar ring `R`. -/
def adjoint (x : J) : J := CubicNorm.adjoint (R := R) x

/-- Definitional unfolding of `CubicJordan.adjoint`. -/
theorem adjoint_def (x : J) : adjoint R x = CubicNorm.adjoint (R := R) x := by rfl

/-- The symmetric bilinear trace form $T : J \times J \to R$ with explicit scalar ring `R`. -/
def traceForm : LinearMap.BilinForm R J := CubicNorm.traceForm (R := R) (J := J)

/-- Definitional unfolding of `CubicJordan.traceForm`. -/
theorem traceForm_def : traceForm R (J := J) = CubicNorm.traceForm (R := R) (J := J) := by rfl

/-- Normalization $N(1) = 1$ of `CubicJordan.norm` at the basepoint. -/
@[simp, grind =] theorem norm_one : norm R (1 : J) = 1 := CubicNorm.norm_one

/-- Cubic homogeneity $N(r x) = r^3 N(x)$ of `CubicJordan.norm`. -/
@[simp, grind =]
theorem norm_smul (r : R) (x : J) : norm R (r • x) = r ^ 3 * norm R x :=
  CubicNorm.norm_smul r x

/-- Normalization $1^\# = 1$ of `CubicJordan.adjoint` at the basepoint. -/
@[simp, grind =] theorem adjoint_one : adjoint R (1 : J) = 1 := CubicNorm.adjoint_one

/-- Quadratic homogeneity $(r x)^\# = r^2 x^\#$ of `CubicJordan.adjoint`. -/
@[simp, grind =]
theorem adjoint_smul (r : R) (x : J) : adjoint R (r • x) = r ^ 2 • adjoint R x :=
  CubicNorm.adjoint_smul r x

/-- Symmetry $T(x, y) = T(y, x)$ of `CubicJordan.traceForm`. -/
theorem traceForm_comm (x y : J) : traceForm R x y = traceForm R y x :=
  CubicNorm.traceForm_symm x y

/-- Degree-$3$ trace pairing normalization $T(1, 1) = 3$. -/
@[grind =]
theorem traceForm_one_one : traceForm R (1 : J) (1 : J) = 3 := CubicNorm.traceForm_one_one

/-- Cubic expansion of `CubicJordan.norm` on a sum `x + y`. -/
theorem norm_add (x y : J) :
    norm R (x + y) =
      norm R x + traceForm R (adjoint R x) y + traceForm R x (adjoint R y) + norm R y :=
  CubicNorm.norm_add x y

/-- Euler's degree-$3$ identity $T(x^\#, x) = 3 N(x)$. -/
@[simp, grind =]
theorem traceForm_adjoint_self (x : J) : traceForm R (adjoint R x) x = 3 * norm R x :=
  CubicNorm.traceForm_adjoint_self x

/-- Symmetric form of Euler's identity: $T(x, x^\#) = 3 N(x)$. -/
@[simp, grind =]
theorem traceForm_self_adjoint (x : J) : traceForm R x (adjoint R x) = 3 * norm R x := by
  rw [traceForm_comm, traceForm_adjoint_self]

/-- Norm of the quadratic adjoint: $N(x^\#) = N(x)^2$. -/
@[simp, grind =]
theorem norm_adjoint (x : J) : norm R (adjoint R x) = norm R x ^ 2 := CubicNorm.norm_adjoint x

/-- Iterated adjoint law $(x^\#)^\# = N(x) x$. -/
@[simp, grind =]
theorem adjoint_adjoint (x : J) : adjoint R (adjoint R x) = norm R x • x :=
  CubicNorm.adjoint_adjoint x

/-- Vanishing $N(0) = 0$ of `CubicJordan.norm` at zero. -/
@[simp, grind =]
theorem norm_zero : norm R (0 : J) = 0 := by
  simpa only [zero_smul, zero_pow (by positivity : 3 ≠ 0), zero_mul] using norm_smul R 0 (0 : J)

/-- Vanishing $0^\# = 0$ of `CubicJordan.adjoint` at zero. -/
@[simp, grind =]
theorem adjoint_zero : adjoint R (0 : J) = 0 := by
  simpa only [zero_smul, zero_pow (by positivity : 2 ≠ 0)] using adjoint_smul R 0 (0 : J)

/-- Even parity $(-x)^\# = x^\#$ of `CubicJordan.adjoint`. -/
@[simp, grind =]
theorem adjoint_neg (x : J) : adjoint R (-x) = adjoint R x := by
  rw [← neg_one_smul R x, adjoint_smul]; norm_num

/-- Odd parity $N(-x) = -N(x)$ of `CubicJordan.norm`. -/
@[simp, grind =]
theorem norm_neg (x : J) : norm R (-x) = -norm R x := by
  rw [← neg_one_smul R x, norm_smul]; ring

/-- The polarized Freudenthal cross product $x \times y \coloneqq (x + y)^\# - x^\# - y^\#$. -/
def freudenthalProd (x y : J) : J := adjoint R (x + y) - adjoint R x - adjoint R y

/-- Definitional unfolding of `CubicJordan.freudenthalProd`. -/
theorem freudenthalProd_def (x y : J) :
    freudenthalProd R x y = adjoint R (x + y) - adjoint R x - adjoint R y := by rfl

/-- Expansion $(x + y)^\# = x^\# + x \times y + y^\#$ of the adjoint of a sum. -/
theorem adjoint_add (x y : J) :
    adjoint R (x + y) = adjoint R x + freudenthalProd R x y + adjoint R y := by
  rw [freudenthalProd_def]; abel

/-- Symmetry $x \times y = y \times x$ of the Freudenthal cross product. -/
theorem freudenthalProd_comm (x y : J) : freudenthalProd R x y = freudenthalProd R y x := by
  rw [freudenthalProd_def, freudenthalProd_def, add_comm x y]; abel

/-- Left additivity $(x + y) \times z = x \times z + y \times z$ of `freudenthalProd`. -/
@[simp, grind =]
theorem freudenthalProd_add_left (x y z : J) :
    freudenthalProd R (x + y) z = freudenthalProd R x z + freudenthalProd R y z :=
  CubicNorm.freudenthal_add_left x y z

/-- Left `R`-homogeneity $(r x) \times y = r (x \times y)$ of `freudenthalProd`. -/
@[simp, grind =]
theorem freudenthalProd_smul_left (r : R) (x y : J) :
    freudenthalProd R (r • x) y = r • freudenthalProd R x y :=
  CubicNorm.freudenthal_smul_left r x y

/-- Right additivity $x \times (y + z) = x \times y + x \times z$ of `freudenthalProd`. -/
@[simp, grind =]
theorem freudenthalProd_add_right (x y z : J) :
    freudenthalProd R x (y + z) = freudenthalProd R x y + freudenthalProd R x z := by
  rw [freudenthalProd_comm, freudenthalProd_add_left, freudenthalProd_comm R y x,
    freudenthalProd_comm R z x]

/-- Right `R`-homogeneity $x \times (r y) = r (x \times y)$ of `freudenthalProd`. -/
@[simp, grind =]
theorem freudenthalProd_smul_right (r : R) (x y : J) :
    freudenthalProd R x (r • y) = r • freudenthalProd R x y := by
  rw [freudenthalProd_comm, freudenthalProd_smul_left, freudenthalProd_comm R y x]

/-- Bundled `R`-bilinear map $(x, y) \mapsto x \times y$ representing `freudenthalProd`. -/
def freudenthalBilin : J →ₗ[R] J →ₗ[R] J :=
  LinearMap.mk₂ R (freudenthalProd R) (freudenthalProd_add_left R) (freudenthalProd_smul_left R)
    (freudenthalProd_add_right R) (freudenthalProd_smul_right R)

/-- Definitional unfolding of `CubicJordan.freudenthalBilin`. -/
theorem freudenthalBilin_def :
    freudenthalBilin R (J := J) =
      LinearMap.mk₂ R (freudenthalProd R) (freudenthalProd_add_left R)
        (freudenthalProd_smul_left R) (freudenthalProd_add_right R)
        (freudenthalProd_smul_right R) := by rfl

/-- Evaluation of `CubicJordan.freudenthalBilin` as `CubicJordan.freudenthalProd`. -/
@[simp, grind =]
theorem freudenthalBilin_apply (x y : J) : freudenthalBilin R x y = freudenthalProd R x y := by rfl

/-- Left annihilation $0 \times x = 0$ of `CubicJordan.freudenthalProd`. -/
@[simp, grind =]
theorem freudenthalProd_zero_left (x : J) : freudenthalProd R 0 x = 0 := by
  rw [← freudenthalBilin_apply, map_zero, LinearMap.zero_apply]

/-- Right annihilation $x \times 0 = 0$ of `CubicJordan.freudenthalProd`. -/
@[simp, grind =]
theorem freudenthalProd_zero_right (x : J) : freudenthalProd R x 0 = 0 :=
  map_zero (freudenthalBilin R x)

/-- Left negation law $(-x) \times y = -(x \times y)$ for `CubicJordan.freudenthalProd`. -/
@[simp, grind =]
theorem freudenthalProd_neg_left (x y : J) :
    freudenthalProd R (-x) y = -freudenthalProd R x y := by
  rw [← freudenthalBilin_apply, map_neg, LinearMap.neg_apply, freudenthalBilin_apply]

/-- Right negation law $x \times (-y) = -(x \times y)$ for `CubicJordan.freudenthalProd`. -/
@[simp, grind =]
theorem freudenthalProd_neg_right (x y : J) :
    freudenthalProd R x (-y) = -freudenthalProd R x y := map_neg (freudenthalBilin R x) y

/-- Left subtraction law $(x - y) \times z = x \times z - y \times z$ for `freudenthalProd`. -/
@[simp, grind =]
theorem freudenthalProd_sub_left (x y z : J) :
    freudenthalProd R (x - y) z = freudenthalProd R x z - freudenthalProd R y z := by
  rw [← freudenthalBilin_apply, map_sub, LinearMap.sub_apply, freudenthalBilin_apply,
    freudenthalBilin_apply]

/-- Right subtraction law $x \times (y - z) = x \times y - x \times z$ for `freudenthalProd`. -/
@[simp, grind =]
theorem freudenthalProd_sub_right (x y z : J) :
    freudenthalProd R x (y - z) = freudenthalProd R x y - freudenthalProd R x z :=
  map_sub (freudenthalBilin R x) y z

/-- Diagonal value $x \times x = 2 x^\#$ of the Freudenthal cross product. -/
@[simp, grind =]
theorem freudenthalProd_self (x : J) : freudenthalProd R x x = (2 : R) • adjoint R x := by
  have h2 : x + x = (2 : R) • x := (two_smul R x).symm
  rw [freudenthalProd_def, h2, adjoint_smul]; module

/-- Expansion $(x - y)^\# = x^\# - x \times y + y^\#$ of the adjoint of a difference. -/
theorem adjoint_sub (x y : J) :
    adjoint R (x - y) = adjoint R x - freudenthalProd R x y + adjoint R y := by
  rw [sub_eq_add_neg, adjoint_add, freudenthalProd_neg_right, adjoint_neg]; abel

/-- Linear trace functional $T(x) \coloneqq T(1, x)$ on `J`. -/
def trace : J →ₗ[R] R := traceForm R (1 : J)

/-- Definitional unfolding of `CubicJordan.trace`. -/
theorem trace_def : trace R (J := J) = traceForm R (1 : J) := by rfl

/-- Evaluation of `CubicJordan.trace` as $T(1, x)$. -/
theorem trace_apply (x : J) : trace R x = traceForm R 1 x := by rfl

/-- Reduction $T(1, x) = T(x)$ of `CubicJordan.traceForm` to `CubicJordan.trace`. -/
@[simp, grind =]
theorem traceForm_one_left (x : J) : traceForm R 1 x = trace R x := by rfl

/-- Reduction $T(x, 1) = T(x)$ of `CubicJordan.traceForm` to `CubicJordan.trace`. -/
@[simp, grind =]
theorem traceForm_one_right (x : J) : traceForm R x 1 = trace R x := by
  rw [traceForm_comm, traceForm_one_left]

/-- Degree-$3$ trace normalization $T(1) = 3$. -/
@[simp, grind =] theorem trace_one : trace R (1 : J) = 3 := traceForm_one_one R

/-- Left basepoint cross-product law $1 \times x = T(x) 1 - x$. -/
@[simp, grind =]
theorem one_freudenthalProd (x : J) : freudenthalProd R 1 x = trace R x • (1 : J) - x :=
  CubicNorm.one_freudenthal x

/-- Right basepoint cross-product law $x \times 1 = T(x) 1 - x$. -/
@[simp, grind =]
theorem freudenthalProd_one (x : J) : freudenthalProd R x 1 = trace R x • (1 : J) - x := by
  rw [freudenthalProd_comm, one_freudenthalProd]

/-- The quadratic spur $S(x) \coloneqq T(x^\#) = T(1, x^\#)$ on `J`. -/
def spur (x : J) : R := traceForm R 1 (adjoint R x)

/-- Definitional unfolding of `CubicJordan.spur`. -/
theorem spur_def (x : J) : spur R x = traceForm R 1 (adjoint R x) := by rfl

/-- Representation $S(x) = T(x^\#)$ of the spur via `CubicJordan.trace`. -/
theorem trace_adjoint (x : J) : trace R (adjoint R x) = spur R x := by rfl

/-- Vanishing $S(0) = 0$ of `CubicJordan.spur` at zero. -/
@[simp, grind =]
theorem spur_zero : spur R (0 : J) = 0 := by rw [spur_def, adjoint_zero, map_zero]

/-- Normalization $S(1) = 3$ of `CubicJordan.spur` at the basepoint. -/
@[simp, grind =]
theorem spur_one : spur R (1 : J) = 3 := by rw [spur_def, adjoint_one, traceForm_one_one]

/-- Quadratic homogeneity $S(r x) = r^2 S(x)$ of `CubicJordan.spur`. -/
@[simp, grind =]
theorem spur_smul (r : R) (x : J) : spur R (r • x) = r ^ 2 * spur R x := by
  rw [spur_def, adjoint_smul, map_smul, smul_eq_mul, spur_def]

/-- Even parity $S(-x) = S(x)$ of `CubicJordan.spur`. -/
@[simp, grind =]
theorem spur_neg (x : J) : spur R (-x) = spur R x := by rw [spur_def, adjoint_neg, spur_def]

/-- Springer's quadratic representation $U_x(y) \coloneqq T(x, y) x - x^\# \times y \in
\mathrm{End}_R(J)$, defined characteristic-freely over any commutative ring `R`. -/
def springerQuadOp (x : J) : Module.End R J :=
  (traceForm R x).smulRight x - freudenthalBilin R (adjoint R x)

/-- Definitional unfolding of `CubicJordan.springerQuadOp`. -/
theorem springerQuadOp_def (x : J) :
    springerQuadOp R x = (traceForm R x).smulRight x - freudenthalBilin R (adjoint R x) := by rfl

/-- Explicit action $U_x(y) = T(x, y) x - x^\# \times y$ of `CubicJordan.springerQuadOp`. -/
@[simp, grind =]
theorem springerQuadOp_apply (x y : J) :
    springerQuadOp R x y = traceForm R x y • x - freudenthalProd R (adjoint R x) y := by rfl

/-- Vanishing $U_0 = 0$ of `CubicJordan.springerQuadOp` at zero. -/
@[simp, grind =]
theorem springerQuadOp_zero : springerQuadOp R (0 : J) = 0 := by ext y; simp

/-- Even parity $U_{-x} = U_x$ of `CubicJordan.springerQuadOp`. -/
@[simp, grind =]
theorem springerQuadOp_neg (x : J) : springerQuadOp R (-x) = springerQuadOp R x := by
  ext y
  simp only [springerQuadOp_apply, map_neg, LinearMap.neg_apply, neg_smul, smul_neg, neg_neg,
    adjoint_neg]

/-- Quadratic homogeneity $U_{r x} = r^2 U_x$ of `springerQuadOp`. -/
theorem springerQuadOp_smul (r : R) (x : J) :
    springerQuadOp R (r • x) = r ^ 2 • springerQuadOp R x := by
  ext y
  simp only [springerQuadOp_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, adjoint_smul,
    freudenthalProd_smul_left]
  module

end CoreDefs

/-! ### 2. Polarization, spur identities, Springer calculus, and Zariski-generic helpers -/

section Polarization

variable (R : Type*) {J : Type*} [CommRing R] [AddCommGroup J] [One J] [Module R J]
  [CubicNorm R J]

/-- First polarized adjoint identity $x^\# \times (x \times y) = N(x) y + T(x^\#, y) x$. -/
theorem adjoint_freudenthalProd_self (x y : J) :
    freudenthalProd R (adjoint R x) (freudenthalProd R x y) =
      norm R x • y + traceForm R (adjoint R x) y • x :=
  CubicNorm.adjoint_freudenthal_self x y

/-- Dual polarized adjoint identity $x \times (x^\# \times y) = N(x) y + T(x, y) x^\#$. -/
theorem freudenthalProd_adjoint_rel (x y : J) :
    freudenthalProd R x (freudenthalProd R (adjoint R x) y) =
      norm R x • y + traceForm R x y • adjoint R x :=
  CubicNorm.freudenthal_adjoint_self x y

/-- Quadratic polarized adjoint identity
$(x \times y)^\# + x^\# \times y^\# = T(x^\#, y) y + T(x, y^\#) x$. -/
theorem adjoint_freudenthalProd_add (x y : J) :
    adjoint R (freudenthalProd R x y) + freudenthalProd R (adjoint R x) (adjoint R y) =
      traceForm R (adjoint R x) y • y + traceForm R x (adjoint R y) • x :=
  CubicNorm.adjoint_freudenthal_add x y

/-- Associativity $T(x \times y, z) = T(x, y \times z)$ of `traceForm` with `freudenthalProd`,
derived from associativity of addition inside `norm`. -/
theorem traceForm_freudenthalProd_assoc (x y z : J) :
    traceForm R (freudenthalProd R x y) z = traceForm R x (freudenthalProd R y z) := by
  have h1 : norm R (x + y + z) = norm R (x + (y + z)) := by rw [add_assoc]
  rw [norm_add R (x + y) z, norm_add R x y, adjoint_add R x y,
    norm_add R x (y + z), norm_add R y z, adjoint_add R y z] at h1
  simp only [map_add, LinearMap.add_apply] at h1
  linear_combination h1

/-- Trace of the Freudenthal cross product: $T(x \times y) = T(x) T(y) - T(x, y)$. -/
theorem trace_freudenthalProd (x y : J) :
    trace R (freudenthalProd R x y) = trace R x * trace R y - traceForm R x y := by
  rw [trace_apply, traceForm_comm, traceForm_freudenthalProd_assoc R x y 1,
    freudenthalProd_one, map_sub, map_smul, smul_eq_mul, traceForm_one_right]
  ring

/-- Characteristic-free quadratic spur identity $2 S(x) = T(x)^2 - T(x, x)$. -/
theorem two_mul_spur (x : J) : 2 * spur R x = trace R x ^ 2 - traceForm R x x := by
  have h := trace_freudenthalProd R x x
  rw [freudenthalProd_self, map_smul, smul_eq_mul, trace_adjoint] at h
  linear_combination h

/-- Polarization of the spur on a sum: $S(x + y) = S(x) + S(y) + T(x) T(y) - T(x, y)$. -/
theorem spur_add (x y : J) :
    spur R (x + y) = spur R x + spur R y + (trace R x * trace R y - traceForm R x y) := by
  rw [spur_def, adjoint_add, map_add, map_add, ← spur_def, ← spur_def, ← trace_apply,
    trace_freudenthalProd]
  ring

/-- Polarization of the spur on a difference: $S(x - y) = S(x) + S(y) - (T(x) T(y) - T(x, y))$. -/
theorem spur_sub (x y : J) :
    spur R (x - y) = spur R x + spur R y - (trace R x * trace R y - traceForm R x y) := by
  rw [spur_def, adjoint_sub, map_add, map_sub, ← spur_def, ← spur_def, ← trace_apply,
    trace_freudenthalProd]
  ring

/-- Spur of the adjoint: $S(x^\#) = N(x) T(x)$. -/
theorem spur_adjoint (x : J) : spur R (adjoint R x) = norm R x * trace R x := by
  rw [spur_def, adjoint_adjoint, map_smul, smul_eq_mul, trace_apply]

/-- Directional difference of the cubic norm:
$N(x + y) - N(x - y) - 2 N(y) = 2 T(x^\#, y)$. -/
theorem norm_add_sub_norm_sub (x y : J) :
    norm R (x + y) - norm R (x - y) - 2 * norm R y = 2 * traceForm R (adjoint R x) y := by
  have h1 := norm_add R x y
  have h2 := norm_add R x (-y)
  rw [← sub_eq_add_neg, map_neg, adjoint_neg, norm_neg] at h2
  linear_combination h1 - h2

/-- Cross product of an element with its adjoint:
$x \times x^\# = (T(x) S(x) - N(x)) 1 - S(x) x - T(x) x^\#$. -/
theorem freudenthalProd_adjoint_self (x : J) :
    freudenthalProd R x (adjoint R x) =
      (trace R x * spur R x - norm R x) • (1 : J) - spur R x • x - trace R x • adjoint R x := by
  have h := freudenthalProd_adjoint_rel R x 1
  rw [freudenthalProd_one, freudenthalProd_sub_right, freudenthalProd_smul_right,
    freudenthalProd_one, trace_adjoint, traceForm_one_right, smul_sub, smul_smul] at h
  linear_combination (norm := module) -h

/-- Basepoint normalization $U_1 = 1$ of `CubicJordan.springerQuadOp`. -/
@[simp, grind =]
theorem springerQuadOp_one : springerQuadOp R (1 : J) = 1 := by
  ext y; rw [springerQuadOp_apply, adjoint_one, one_freudenthalProd, trace_apply]; module

/-- Action of Springer's quadratic operator on the basepoint:
$U_x(1) = x^\# + T(x) x - S(x) 1$. -/
theorem springerQuadOp_apply_one (x : J) :
    springerQuadOp R x 1 = adjoint R x + trace R x • x - spur R x • (1 : J) := by
  rw [springerQuadOp_apply, traceForm_one_right, freudenthalProd_one, trace_adjoint]; module

/-- Action of `springerQuadOp R x` on `adjoint R x`: $U_x(x^\#) = N(x) x$. -/
@[grind =]
theorem springerQuadOp_adjoint (x : J) : springerQuadOp R x (adjoint R x) = norm R x • x := by
  rw [springerQuadOp_apply, freudenthalProd_self, adjoint_adjoint, traceForm_self_adjoint]; module

/-- Action of `springerQuadOp R (adjoint R x)` on `x`: $U_{x^\#}(x) = N(x) x^\#$. -/
theorem springerQuadOp_adjoint_left (x : J) :
    springerQuadOp R (adjoint R x) x = norm R x • adjoint R x := by
  rw [springerQuadOp_apply, traceForm_adjoint_self, adjoint_adjoint, freudenthalProd_smul_left,
    freudenthalProd_self]
  module

/-- Self-adjointness $T(U_x(u), v) = T(u, U_x(v))$ of `springerQuadOp` with respect to
`traceForm`. -/
theorem traceForm_springerQuadOp_comm (x u v : J) :
    traceForm R (springerQuadOp R x u) v = traceForm R u (springerQuadOp R x v) := by
  simp only [springerQuadOp_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [freudenthalProd_comm R (adjoint R x) u, traceForm_freudenthalProd_assoc,
    traceForm_comm R x u, traceForm_comm R x v]
  ring

/-- Adjoint equivariance $(U_x(y))^\# = U_{x^\#}(y^\#)$ of Springer's quadratic representation. -/
theorem adjoint_springerQuadOp (x y : J) :
    adjoint R (springerQuadOp R x y) = springerQuadOp R (adjoint R x) (adjoint R y) := by
  rw [springerQuadOp_apply, adjoint_sub, adjoint_smul, freudenthalProd_smul_left]
  have h1 := freudenthalProd_adjoint_rel R x y
  have h2 := adjoint_freudenthalProd_add R (adjoint R x) y
  rw [adjoint_adjoint, map_smul, LinearMap.smul_apply, smul_eq_mul,
    freudenthalProd_smul_left] at h2
  rw [springerQuadOp_apply, adjoint_adjoint, freudenthalProd_smul_left]
  linear_combination (norm := module) -traceForm R x y • h1 + h2

/-- Composition of Springer's quadratic operator at `x` and `x^#`:
$U_x(U_{x^\#}(z)) = N(x)^2 z$. -/
theorem springerQuadOp_springerQuadOp_adjoint (x z : J) :
    springerQuadOp R x (springerQuadOp R (adjoint R x) z) = norm R x ^ 2 • z := by
  rw [springerQuadOp_apply R (adjoint R x) z, adjoint_adjoint, freudenthalProd_smul_left,
    springerQuadOp_apply R x _, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    freudenthalProd_sub_right, freudenthalProd_smul_right, freudenthalProd_smul_right,
    adjoint_freudenthalProd_self R x z, traceForm_self_adjoint]
  have htf : traceForm R x (freudenthalProd R x z) = 2 * traceForm R (adjoint R x) z := by
    rw [freudenthalProd_comm R x z, ← traceForm_freudenthalProd_assoc R x z x,
      traceForm_comm R (freudenthalProd R x z) x,
      ← traceForm_freudenthalProd_assoc R x x z,
      freudenthalProd_self, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [htf, freudenthalProd_self, adjoint_adjoint]
  module

/-- Dual composition of Springer's quadratic operator at `x^#` and `x`:
$U_{x^\#}(U_x(z)) = N(x)^2 z$. -/
theorem springerQuadOp_adjoint_springerQuadOp (x z : J) :
    springerQuadOp R (adjoint R x) (springerQuadOp R x z) = norm R x ^ 2 • z := by
  rw [springerQuadOp_apply R x z, springerQuadOp_apply R (adjoint R x) _,
    map_sub, map_smul, smul_eq_mul, adjoint_adjoint,
    freudenthalProd_sub_right, freudenthalProd_smul_left, freudenthalProd_smul_left,
    freudenthalProd_smul_right, freudenthalProd_adjoint_rel R x z, traceForm_adjoint_self]
  have htf : traceForm R (adjoint R x) (freudenthalProd R (adjoint R x) z) =
      2 * norm R x * traceForm R x z := by
    rw [freudenthalProd_comm R (adjoint R x) z,
      ← traceForm_freudenthalProd_assoc R (adjoint R x) z (adjoint R x),
      traceForm_comm R (freudenthalProd R (adjoint R x) z) (adjoint R x),
      ← traceForm_freudenthalProd_assoc R (adjoint R x) (adjoint R x) z,
      freudenthalProd_self, adjoint_adjoint, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [htf, freudenthalProd_self]
  module

/-- Characteristic-free norm identity $3 N(U_x(y)) = 3 (N(x)^2 N(y))$ for Springer's quadratic
operator, valid over every commutative ring `R` (including characteristic `2` and `3`). -/
theorem three_mul_norm_springerQuadOp (x y : J) :
    3 * norm R (springerQuadOp R x y) = 3 * (norm R x ^ 2 * norm R y) := by
  calc
    3 * norm R (springerQuadOp R x y) =
        traceForm R (adjoint R (springerQuadOp R x y)) (springerQuadOp R x y) :=
      (traceForm_adjoint_self R (springerQuadOp R x y)).symm
    _ = traceForm R (springerQuadOp R x (springerQuadOp R (adjoint R x) (adjoint R y))) y := by
      rw [adjoint_springerQuadOp, traceForm_comm, traceForm_springerQuadOp_comm, traceForm_comm]
    _ = 3 * (norm R x ^ 2 * norm R y) := by
      rw [springerQuadOp_springerQuadOp_adjoint, map_smul, LinearMap.smul_apply, smul_eq_mul,
        traceForm_adjoint_self]
      ring

end Polarization

section ZariskiPolarization

private lemma domain_rat_ne_zero (D : Type*) [CommRing D] [IsDomain D] [Algebra ℚ D]
    {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ D q ≠ 0 := by
  intro h
  have h1 : algebraMap ℚ D (q * q⁻¹) = 0 := by rw [map_mul, h, zero_mul]
  rw [mul_inv_cancel₀ hq, map_one] at h1
  exact one_ne_zero h1

/-- Over any integral domain `D` of characteristic zero (`[Algebra ℚ D]`), Euler's identity
$T(u^\#, u) = 3 N(u)$, symmetry of `tf`, and $(u^\#)^\# = N(u) u$ imply $N(x^\#) = N(x)^2$. -/
theorem domain_norm_adjoint {D J : Type*} [CommRing D] [IsDomain D] [Algebra ℚ D]
    [AddCommGroup J] [Module D J]
    {N : J → D} {adj : J → J} {tf : LinearMap.BilinForm D J}
    (htf_symm : ∀ x y : J, tf x y = tf y x)
    (htf_adj_self : ∀ u : J, tf (adj u) u = 3 * N u)
    (hadj_adj : ∀ u : J, adj (adj u) = N u • u)
    (x : J) :
    N (adj x) = N x ^ 2 := by
  have h1 := htf_adj_self (adj x)
  rw [hadj_adj x, map_smul, LinearMap.smul_apply, smul_eq_mul, htf_symm x (adj x),
    htf_adj_self x] at h1
  have h3 : (algebraMap ℚ D 3) * N (adj x) = (algebraMap ℚ D 3) * N x ^ 2 := by
    rw [map_ofNat]; linear_combination -h1
  exact mul_left_cancel₀ (domain_rat_ne_zero D (q := 3) (by norm_num)) h3

variable {D J : Type*} [CommRing D] [IsDomain D] [Algebra ℚ D]
  [AddCommGroup J] [Module D J] [Module.IsTorsionFree D J]

private lemma domain_cubic_coeff_zero {c₁ c₂ c₃ : J}
    (h : ∀ q : ℚ,
      (algebraMap ℚ D q) • c₁ + (algebraMap ℚ D q) ^ 2 • c₂ +
        (algebraMap ℚ D q) ^ 3 • c₃ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hp : c₁ + c₂ + c₃ = 0 := by
    have hp0 := h 1; rw [map_one] at hp0; linear_combination (norm := module) hp0
  have hm : -c₁ + c₂ - c₃ = 0 := by
    have hm0 := h (-1); rw [map_neg, map_one] at hm0; linear_combination (norm := module) hm0
  have h2 : (2 : D) • c₁ + (4 : D) • c₂ + (8 : D) • c₃ = 0 := by
    have h20 := h 2; rw [map_ofNat] at h20; linear_combination (norm := module) h20
  have hc2 : (algebraMap ℚ D 2) • c₂ = 0 := by
    rw [map_ofNat]; linear_combination (norm := module) hp + hm
  have hc2_zero : c₂ = 0 :=
    (smul_eq_zero_iff_right (domain_rat_ne_zero D (q := 2) (by norm_num))).mp hc2
  have hc1 : (algebraMap ℚ D 6) • c₁ = 0 := by
    rw [map_ofNat]; linear_combination (norm := module) (8 : D) • hp - h2 - (4 : D) • hc2_zero
  exact ⟨(smul_eq_zero_iff_right (domain_rat_ne_zero D (q := 6) (by norm_num))).mp hc1,
    hc2_zero⟩

private lemma domain_freudenthal_polar_pair
    {N : J → D} {adj : J → J} {tf : LinearMap.BilinForm D J}
    (hadj_smul : ∀ (r : D) (u : J), adj (r • u) = r ^ 2 • adj u)
    (hfp_add_left : ∀ x y z : J,
      adj (x + y + z) - adj (x + y) - adj z =
        (adj (x + z) - adj x - adj z) + (adj (y + z) - adj y - adj z))
    (hfp_smul_left : ∀ (r : D) (x y : J),
      adj (r • x + y) - adj (r • x) - adj y = r • (adj (x + y) - adj x - adj y))
    (hN_smul : ∀ (r : D) (u : J), N (r • u) = r ^ 3 * N u)
    (hN_add : ∀ x y : J, N (x + y) = N x + tf (adj x) y + tf x (adj y) + N y)
    (hadj_adj : ∀ u : J, adj (adj u) = N u • u)
    (x y : J) :
    (adj (adj x + (adj (x + y) - adj x - adj y)) - adj (adj x) -
        adj (adj (x + y) - adj x - adj y) = N x • y + tf (adj x) y • x) ∧
      (adj (adj (x + y) - adj x - adj y) +
          (adj (adj x + adj y) - adj (adj x) - adj (adj y)) =
        tf (adj x) y • y + tf x (adj y) • x) := by
  let fp : J → J → J := fun u v ↦ adj (u + v) - adj u - adj v
  have hfp_comm : ∀ u v : J, fp u v = fp v u := fun u v ↦ by
    dsimp only [fp]; rw [add_comm u v]; abel
  have hfp_add_l : ∀ u v w : J, fp (u + v) w = fp u w + fp v w := hfp_add_left
  have hfp_smul_l : ∀ (r : D) (u v : J), fp (r • u) v = r • fp u v := hfp_smul_left
  have hfp_smul_r : ∀ (r : D) (u v : J), fp u (r • v) = r • fp u v := fun r u v ↦ by
    rw [hfp_comm, hfp_smul_l, hfp_comm v u]
  have hadj_sum : ∀ u v : J, adj (u + v) = adj u + fp u v + adj v := fun u v ↦ by
    dsimp only [fp]; abel
  have hpoly : ∀ q : ℚ,
      (algebraMap ℚ D q) • (fp (adj x) (fp x y) - (N x • y + tf (adj x) y • x)) +
        (algebraMap ℚ D q) ^ 2 •
          (adj (fp x y) + fp (adj x) (adj y) - (tf (adj x) y • y + tf x (adj y) • x)) +
        (algebraMap ℚ D q) ^ 3 •
          (fp (fp x y) (adj y) - (tf x (adj y) • y + N y • x)) = 0 := by
    intro q
    set t : D := algebraMap ℚ D q
    have hlhs : adj (adj (x + t • y)) =
        N x • x + t • fp (adj x) (fp x y) +
          t ^ 2 • (adj (fp x y) + fp (adj x) (adj y)) +
          t ^ 3 • fp (fp x y) (adj y) + t ^ 4 • (N y • y) := by
      rw [hadj_sum x (t • y), hfp_smul_r, hadj_smul,
        hadj_sum (adj x + t • fp x y) (t ^ 2 • adj y),
        hadj_sum (adj x) (t • fp x y),
        hfp_add_l (adj x) (t • fp x y) (t ^ 2 • adj y),
        hfp_smul_r, hfp_smul_r, hfp_smul_l, hfp_smul_r,
        hadj_smul, hadj_smul, hadj_adj x, hadj_adj y]
      module
    have hrhs : adj (adj (x + t • y)) =
        N x • x + t • (N x • y + tf (adj x) y • x) +
          t ^ 2 • (tf (adj x) y • y + tf x (adj y) • x) +
          t ^ 3 • (tf x (adj y) • y + N y • x) + t ^ 4 • (N y • y) := by
      rw [hadj_adj (x + t • y), hN_add x (t • y), map_smul, hadj_smul, map_smul,
        hN_smul, smul_eq_mul, smul_eq_mul]
      module
    linear_combination (norm := module) hlhs.symm.trans hrhs
  obtain ⟨hc1, hc2⟩ := domain_cubic_coeff_zero hpoly
  exact ⟨sub_eq_zero.mp hc1, sub_eq_zero.mp hc2⟩

/-- Over a torsion-free module `J` over a `ℚ`-algebra domain `D`, the degree-$1$ polarization of
$(u^\#)^\# = N(u) u$ along $x + t y$ yields $x^\# \times (x \times y) = N(x) y + T(x^\#, y) x$. -/
theorem domain_adjoint_freudenthal_self
    {N : J → D} {adj : J → J} {tf : LinearMap.BilinForm D J}
    (hadj_smul : ∀ (r : D) (u : J), adj (r • u) = r ^ 2 • adj u)
    (hfp_add_left : ∀ x y z : J,
      adj (x + y + z) - adj (x + y) - adj z =
        (adj (x + z) - adj x - adj z) + (adj (y + z) - adj y - adj z))
    (hfp_smul_left : ∀ (r : D) (x y : J),
      adj (r • x + y) - adj (r • x) - adj y = r • (adj (x + y) - adj x - adj y))
    (hN_smul : ∀ (r : D) (u : J), N (r • u) = r ^ 3 * N u)
    (hN_add : ∀ x y : J, N (x + y) = N x + tf (adj x) y + tf x (adj y) + N y)
    (hadj_adj : ∀ u : J, adj (adj u) = N u • u)
    (x y : J) :
    adj (adj x + (adj (x + y) - adj x - adj y)) - adj (adj x) -
        adj (adj (x + y) - adj x - adj y) =
      N x • y + tf (adj x) y • x :=
  (domain_freudenthal_polar_pair hadj_smul hfp_add_left hfp_smul_left
    hN_smul hN_add hadj_adj x y).1

/-- Over a torsion-free module `J` over a `ℚ`-algebra domain `D`, the degree-$2$ polarization of
$(u^\#)^\# = N(u) u$ along $x + t y$ yields
$(x \times y)^\# + x^\# \times y^\# = T(x^\#, y) y + T(x, y^\#) x$. -/
theorem domain_adjoint_freudenthal_add
    {N : J → D} {adj : J → J} {tf : LinearMap.BilinForm D J}
    (hadj_smul : ∀ (r : D) (u : J), adj (r • u) = r ^ 2 • adj u)
    (hfp_add_left : ∀ x y z : J,
      adj (x + y + z) - adj (x + y) - adj z =
        (adj (x + z) - adj x - adj z) + (adj (y + z) - adj y - adj z))
    (hfp_smul_left : ∀ (r : D) (x y : J),
      adj (r • x + y) - adj (r • x) - adj y = r • (adj (x + y) - adj x - adj y))
    (hN_smul : ∀ (r : D) (u : J), N (r • u) = r ^ 3 * N u)
    (hN_add : ∀ x y : J, N (x + y) = N x + tf (adj x) y + tf x (adj y) + N y)
    (hadj_adj : ∀ u : J, adj (adj u) = N u • u)
    (x y : J) :
    adj (adj (x + y) - adj x - adj y) +
        (adj (adj x + adj y) - adj (adj x) - adj (adj y)) =
      tf (adj x) y • y + tf x (adj y) • x :=
  (domain_freudenthal_polar_pair hadj_smul hfp_add_left hfp_smul_left
    hN_smul hN_add hadj_adj x y).2

/-- Over a torsion-free module `J` over a `ℚ`-algebra domain `D`, substituting `adj x` into
`domain_adjoint_freudenthal_self` and cancelling `N x ≠ 0` yields
$x \times (x^\# \times y) = N(x) y + T(x, y) x^\#$. -/
theorem domain_freudenthal_adjoint_self
    {N : J → D} {adj : J → J} {tf : LinearMap.BilinForm D J}
    (hadj_smul : ∀ (r : D) (u : J), adj (r • u) = r ^ 2 • adj u)
    (hfp_add_left : ∀ x y z : J,
      adj (x + y + z) - adj (x + y) - adj z =
        (adj (x + z) - adj x - adj z) + (adj (y + z) - adj y - adj z))
    (hfp_smul_left : ∀ (r : D) (x y : J),
      adj (r • x + y) - adj (r • x) - adj y = r • (adj (x + y) - adj x - adj y))
    (htf_symm : ∀ x y : J, tf x y = tf y x)
    (hN_smul : ∀ (r : D) (u : J), N (r • u) = r ^ 3 * N u)
    (hN_add : ∀ x y : J, N (x + y) = N x + tf (adj x) y + tf x (adj y) + N y)
    (htf_adj_self : ∀ u : J, tf (adj u) u = 3 * N u)
    (hadj_adj : ∀ u : J, adj (adj u) = N u • u)
    {x : J} (hNx : N x ≠ 0) (y : J) :
    adj (x + (adj (adj x + y) - adj (adj x) - adj y)) - adj x -
        adj (adj (adj x + y) - adj (adj x) - adj y) =
      N x • y + tf x y • adj x := by
  set z : J := adj (adj x + y) - adj (adj x) - adj y
  have hself : adj (adj (adj x) + z) - adj (adj (adj x)) - adj z =
      N (adj x) • y + tf (adj (adj x)) y • adj x :=
    domain_adjoint_freudenthal_self hadj_smul hfp_add_left hfp_smul_left
      hN_smul hN_add hadj_adj (adj x) y
  have hNadj := domain_norm_adjoint htf_symm htf_adj_self hadj_adj x
  rw [hadj_adj x, hNadj, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hfp_smul_left (N x) x z] at hself
  refine smul_right_injective J hNx ?_
  dsimp only; rw [hself]; module

end ZariskiPolarization

section UniversalTransfer

/-- **Universal polynomial-transfer principle for the four derived cubic norm identities**: given a
universal ring `P` embedding into a `ℚ`-algebra integral domain `Q` via an injective ring
homomorphism `ι : P →+* Q`, an injective semilinear map `mapQ : JP →+ JQ` into a torsion-free
`Q`-module `JQ` satisfying the basic cubic-norm axioms, a generic pair `(genA, genB)` with
`NP genA ≠ 0`, and a compatible family of specialization maps `mapR φ : JP →+ JR` hitting every
pair `(A, B)` in `JR`, all four derived cubic-norm identities ($N(A^\#) = N(A)^2$ and the three
polarized Freudenthal adjoint laws) descend to `JR` over an arbitrary commutative ring `R`. -/
theorem universal_cubicNorm_identities
    {P Q JP JQ R JR : Type*}
    [CommRing P] [CommRing Q] [IsDomain Q] [Algebra ℚ Q]
    [AddCommGroup JP] [Module P JP]
    [AddCommGroup JQ] [Module Q JQ] [Module.IsTorsionFree Q JQ]
    [CommRing R] [AddCommGroup JR] [Module R JR]
    {ι : P →+* Q} (hι : Function.Injective ι)
    {NP : JP → P} {adjP : JP → JP} {tfP : LinearMap.BilinForm P JP}
    {NQ : JQ → Q} {adjQ : JQ → JQ} {tfQ : LinearMap.BilinForm Q JQ}
    {NR : JR → R} {adjR : JR → JR} {tfR : LinearMap.BilinForm R JR}
    (mapQ : JP →+ JQ) (hmapQ_inj : Function.Injective mapQ)
    (hmapQ_smul : ∀ (r : P) (x : JP), mapQ (r • x) = ι r • mapQ x)
    (hmapQ_N : ∀ x : JP, NQ (mapQ x) = ι (NP x))
    (hmapQ_adj : ∀ x : JP, adjQ (mapQ x) = mapQ (adjP x))
    (hmapQ_tf : ∀ x y : JP, tfQ (mapQ x) (mapQ y) = ι (tfP x y))
    (hadjQ_smul : ∀ (r : Q) (x : JQ), adjQ (r • x) = r ^ 2 • adjQ x)
    (hfpQ_add_left : ∀ x y z : JQ,
      adjQ (x + y + z) - adjQ (x + y) - adjQ z =
        (adjQ (x + z) - adjQ x - adjQ z) + (adjQ (y + z) - adjQ y - adjQ z))
    (hfpQ_smul_left : ∀ (r : Q) (x y : JQ),
      adjQ (r • x + y) - adjQ (r • x) - adjQ y = r • (adjQ (x + y) - adjQ x - adjQ y))
    (htfQ_symm : ∀ x y : JQ, tfQ x y = tfQ y x)
    (hNQ_smul : ∀ (r : Q) (x : JQ), NQ (r • x) = r ^ 3 * NQ x)
    (hNQ_add : ∀ x y : JQ, NQ (x + y) = NQ x + tfQ (adjQ x) y + tfQ x (adjQ y) + NQ y)
    (htfQ_adj_self : ∀ x : JQ, tfQ (adjQ x) x = 3 * NQ x)
    (hadjQ_adj : ∀ x : JQ, adjQ (adjQ x) = NQ x • x)
    (genA genB : JP) (hgenA : NP genA ≠ 0)
    (mapR : (P →+* R) → JP →+ JR)
    (hmapR_smul : ∀ (φ : P →+* R) (r : P) (x : JP), mapR φ (r • x) = φ r • mapR φ x)
    (hmapR_N : ∀ (φ : P →+* R) (x : JP), NR (mapR φ x) = φ (NP x))
    (hmapR_adj : ∀ (φ : P →+* R) (x : JP), adjR (mapR φ x) = mapR φ (adjP x))
    (hmapR_tf : ∀ (φ : P →+* R) (x y : JP), tfR (mapR φ x) (mapR φ y) = φ (tfP x y))
    (heval : ∀ A B : JR, ∃ φ : P →+* R, mapR φ genA = A ∧ mapR φ genB = B) :
    (∀ A : JR, NR (adjR A) = NR A ^ 2) ∧
    (∀ A B : JR,
      adjR (adjR A + (adjR (A + B) - adjR A - adjR B)) - adjR (adjR A) -
          adjR (adjR (A + B) - adjR A - adjR B) =
        NR A • B + tfR (adjR A) B • A) ∧
    (∀ A B : JR,
      adjR (A + (adjR (adjR A + B) - adjR (adjR A) - adjR B)) - adjR A -
          adjR (adjR (adjR A + B) - adjR (adjR A) - adjR B) =
        NR A • B + tfR A B • adjR A) ∧
    (∀ A B : JR,
      adjR (adjR (A + B) - adjR A - adjR B) +
          (adjR (adjR A + adjR B) - adjR (adjR A) - adjR (adjR B)) =
        tfR (adjR A) B • B + tfR A (adjR B) • A) := by
  have hmapQ_fp : ∀ x y : JP,
      mapQ (adjP (x + y) - adjP x - adjP y) =
        adjQ (mapQ x + mapQ y) - adjQ (mapQ x) - adjQ (mapQ y) := fun x y ↦ by
    rw [map_sub, map_sub, ← hmapQ_adj, ← hmapQ_adj, ← hmapQ_adj, map_add]
  have hmapR_fp : ∀ (φ : P →+* R) (x y : JP),
      mapR φ (adjP (x + y) - adjP x - adjP y) =
        adjR (mapR φ x + mapR φ y) - adjR (mapR φ x) - adjR (mapR φ y) := fun φ x y ↦ by
    rw [map_sub, map_sub, ← hmapR_adj, ← hmapR_adj, ← hmapR_adj, map_add]
  have hNQ_genA : NQ (mapQ genA) ≠ 0 := by
    rw [hmapQ_N]
    exact fun h ↦ hgenA (hι (h.trans (map_zero ι).symm))
  have h1P : NP (adjP genA) = NP genA ^ 2 := hι <| by
    have hD := domain_norm_adjoint htfQ_symm htfQ_adj_self hadjQ_adj (mapQ genA)
    rw [map_pow, ← hmapQ_N, ← hmapQ_N, ← hmapQ_adj, hD]
  have h2P :
      adjP (adjP genA + (adjP (genA + genB) - adjP genA - adjP genB)) - adjP (adjP genA) -
          adjP (adjP (genA + genB) - adjP genA - adjP genB) =
        NP genA • genB + tfP (adjP genA) genB • genA := hmapQ_inj <| by
    have hD := domain_adjoint_freudenthal_self hadjQ_smul hfpQ_add_left hfpQ_smul_left
      hNQ_smul hNQ_add hadjQ_adj (mapQ genA) (mapQ genB)
    rw [hmapQ_fp, ← hmapQ_adj, hmapQ_fp, map_add, hmapQ_smul, hmapQ_smul, ← hmapQ_N,
      ← hmapQ_tf, ← hmapQ_adj, hD]
  have h3P :
      adjP (genA + (adjP (adjP genA + genB) - adjP (adjP genA) - adjP genB)) - adjP genA -
          adjP (adjP (adjP genA + genB) - adjP (adjP genA) - adjP genB) =
        NP genA • genB + tfP genA genB • adjP genA := hmapQ_inj <| by
    have hD := domain_freudenthal_adjoint_self hadjQ_smul hfpQ_add_left hfpQ_smul_left
      htfQ_symm hNQ_smul hNQ_add htfQ_adj_self hadjQ_adj hNQ_genA (mapQ genB)
    rw [hmapQ_fp, hmapQ_fp, ← hmapQ_adj, map_add, hmapQ_smul, hmapQ_smul, ← hmapQ_N,
      ← hmapQ_tf, ← hmapQ_adj, hD]
  have h4P :
      adjP (adjP (genA + genB) - adjP genA - adjP genB) +
          (adjP (adjP genA + adjP genB) - adjP (adjP genA) - adjP (adjP genB)) =
        tfP (adjP genA) genB • genB + tfP genA (adjP genB) • genA := hmapQ_inj <| by
    have hD := domain_adjoint_freudenthal_add hadjQ_smul hfpQ_add_left hfpQ_smul_left
      hNQ_smul hNQ_add hadjQ_adj (mapQ genA) (mapQ genB)
    rw [map_add, ← hmapQ_adj, hmapQ_fp, hmapQ_fp, ← hmapQ_adj, ← hmapQ_adj, map_add,
      hmapQ_smul, hmapQ_smul, ← hmapQ_tf, ← hmapQ_tf, ← hmapQ_adj, ← hmapQ_adj, hD]
  refine ⟨fun A ↦ ?_, fun A B ↦ ?_, fun A B ↦ ?_, fun A B ↦ ?_⟩
  · obtain ⟨φ, hA, -⟩ := heval A 0
    have hR := congrArg φ h1P
    rwa [map_pow, ← hmapR_N, ← hmapR_N, ← hmapR_adj, hA] at hR
  · obtain ⟨φ, hA, hB⟩ := heval A B
    have hR := congrArg (mapR φ) h2P
    rwa [hmapR_fp, ← hmapR_adj, hmapR_fp, map_add, hmapR_smul, hmapR_smul, ← hmapR_N,
      ← hmapR_tf, ← hmapR_adj, hA, hB] at hR
  · obtain ⟨φ, hA, hB⟩ := heval A B
    have hR := congrArg (mapR φ) h3P
    rwa [hmapR_fp, hmapR_fp, ← hmapR_adj, map_add, hmapR_smul, hmapR_smul, ← hmapR_N,
      ← hmapR_tf, ← hmapR_adj, hA, hB] at hR
  · obtain ⟨φ, hA, hB⟩ := heval A B
    have hR := congrArg (mapR φ) h4P
    rwa [map_add, ← hmapR_adj, hmapR_fp, hmapR_fp, ← hmapR_adj, ← hmapR_adj, map_add,
      hmapR_smul, hmapR_smul, ← hmapR_tf, ← hmapR_tf, ← hmapR_adj, ← hmapR_adj,
      hA, hB] at hR

/-- **Universal norm multiplicativity of Springer's quadratic operator**: cancelling `3` in a
`ℚ`-algebra integral domain `Q` from `three_mul_norm_springerQuadOp` and descending along an
injective ring homomorphism `ι : P →+* Q` and a universal specialization family `mapR` proves
$N(U_A(B)) = N(A)^2 N(B)$ over an arbitrary commutative ring `R` (including characteristic `2`
and `3`). -/
theorem universal_norm_springerQuadOp
    {P Q JP JQ R JR : Type*}
    [CommRing P] [CommRing Q] [IsDomain Q] [Algebra ℚ Q]
    [AddCommGroup JP] [One JP] [Module P JP] [CubicNorm P JP]
    [AddCommGroup JQ] [One JQ] [Module Q JQ] [CubicNorm Q JQ]
    [CommRing R] [AddCommGroup JR] [One JR] [Module R JR] [CubicNorm R JR]
    {ι : P →+* Q} (hι : Function.Injective ι)
    (mapQ : JP →+ JQ)
    (hmapQ_N : ∀ x : JP, norm Q (mapQ x) = ι (norm P x))
    (hmapQ_U : ∀ x y : JP,
      springerQuadOp Q (mapQ x) (mapQ y) = mapQ (springerQuadOp P x y))
    (genA genB : JP)
    (mapR : (P →+* R) → JP →+ JR)
    (hmapR_N : ∀ (φ : P →+* R) (x : JP), norm R (mapR φ x) = φ (norm P x))
    (hmapR_U : ∀ (φ : P →+* R) (x y : JP),
      springerQuadOp R (mapR φ x) (mapR φ y) = mapR φ (springerQuadOp P x y))
    (heval : ∀ A B : JR, ∃ φ : P →+* R, mapR φ genA = A ∧ mapR φ genB = B)
    (A B : JR) :
    norm R (springerQuadOp R A B) = norm R A ^ 2 * norm R B := by
  have h3 : (3 : Q) ≠ 0 := by
    simpa only [map_ofNat] using domain_rat_ne_zero Q (q := 3) (by norm_num)
  have hQ : norm Q (springerQuadOp Q (mapQ genA) (mapQ genB)) =
      norm Q (mapQ genA) ^ 2 * norm Q (mapQ genB) :=
    mul_left_cancel₀ h3 (three_mul_norm_springerQuadOp Q (mapQ genA) (mapQ genB))
  have hP : norm P (springerQuadOp P genA genB) = norm P genA ^ 2 * norm P genB := hι <| by
    rw [map_mul, map_pow, ← hmapQ_N, ← hmapQ_N, ← hmapQ_N, ← hmapQ_U, hQ]
  obtain ⟨φ, hA, hB⟩ := heval A B
  have hR := congrArg φ hP
  rwa [map_mul, map_pow, ← hmapR_N, ← hmapR_N, ← hmapR_N, ← hmapR_U, hA, hB] at hR

end UniversalTransfer

/-! ### 3. Freudenthal white points and characteristic-free rank-one idempotents -/

section WhitePoints

variable (R : Type*) {J : Type*} [CommRing R] [AddCommGroup J] [One J] [Module R J]
  [CubicNorm R J]

/-- An element `x : J` is a Freudenthal white point (rank $\le 1$ element) if $x^\# = 0$ and
$N(x) = 0$. (In characteristic $3$, $x^\# = 0$ only forces $3 N(x) = 0$, so $N(x) = 0$ is
required explicitly.) -/
def IsFreudenthalPoint (x : J) : Prop := adjoint R x = 0 ∧ norm R x = 0

/-- Definitional unfolding of `CubicJordan.IsFreudenthalPoint`. -/
theorem isFreudenthalPoint_def (x : J) :
    IsFreudenthalPoint R x = (adjoint R x = 0 ∧ norm R x = 0) := by rfl

/-- Characterization of `IsFreudenthalPoint R x` as $x^\# = 0 \land N(x) = 0$. -/
@[simp, grind =]
theorem isFreudenthalPoint_iff (x : J) :
    IsFreudenthalPoint R x ↔ adjoint R x = 0 ∧ norm R x = 0 := by rfl

/-- Zero is a Freudenthal white point. -/
theorem isFreudenthalPoint_zero : IsFreudenthalPoint R (0 : J) := by simp

/-- Over any nontrivial commutative ring `R`, the basepoint `1 : J` is not a Freudenthal white
point. -/
theorem not_isFreudenthalPoint_one [Nontrivial R] : ¬ IsFreudenthalPoint R (1 : J) := by
  rw [isFreudenthalPoint_iff, norm_one]
  rintro ⟨-, h10⟩
  exact one_ne_zero h10

/-- If `x` is a Freudenthal white point and $T(x, y^\#) = 0$, then $x \times y$ is also a
Freudenthal white point. -/
theorem isFreudenthalPoint_freudenthalProd {x y : J}
    (hx : IsFreudenthalPoint R x) (hxy : traceForm R x (adjoint R y) = 0) :
    IsFreudenthalPoint R (freudenthalProd R x y) := by
  obtain ⟨hx_adj, hx_norm⟩ := (isFreudenthalPoint_iff R x).mp hx
  rw [isFreudenthalPoint_iff]
  have hadj : adjoint R (freudenthalProd R x y) = 0 := by
    have h := adjoint_freudenthalProd_add R x y
    rw [hx_adj, freudenthalProd_zero_left, add_zero, map_zero, LinearMap.zero_apply, zero_smul,
      zero_add, hxy, zero_smul] at h
    exact h
  have hnorm : norm R (freudenthalProd R x y) = 0 := by
    have hn1 := norm_add R x y
    rw [hx_norm, hx_adj, map_zero, LinearMap.zero_apply, zero_add, zero_add, hxy, zero_add] at hn1
    have hn2 : norm R (adjoint R (x + y)) = norm R y ^ 2 := by rw [norm_adjoint, hn1]
    have hexp : adjoint R (x + y) = freudenthalProd R x y + adjoint R y := by
      rw [adjoint_add, hx_adj, zero_add]
    rw [hexp, norm_add, hadj, map_zero, LinearMap.zero_apply, add_zero, norm_adjoint,
      adjoint_adjoint] at hn2
    have hperp : traceForm R (freudenthalProd R x y) (norm R y • y) = 0 := by
      rw [map_smul, smul_eq_mul, traceForm_freudenthalProd_assoc, freudenthalProd_self,
        map_smul, smul_eq_mul, hxy, mul_zero, mul_zero]
    rw [hperp, add_zero] at hn2
    linear_combination hn2
  exact ⟨hadj, hnorm⟩

/-- Left incidence orthogonality $T(x \times z, x) = 0$ for a Freudenthal white point `x`. -/
theorem traceForm_freudenthalProd_self_left {x : J} (hx : IsFreudenthalPoint R x) (z : J) :
    traceForm R (freudenthalProd R x z) x = 0 := by
  rw [freudenthalProd_comm, traceForm_freudenthalProd_assoc, freudenthalProd_self,
    ((isFreudenthalPoint_iff R x).mp hx).1, smul_zero, map_zero]

/-- Right incidence orthogonality $T(x, x \times z) = 0$ for a Freudenthal white point `x`. -/
theorem traceForm_freudenthalProd_self_right {x : J} (hx : IsFreudenthalPoint R x) (z : J) :
    traceForm R x (freudenthalProd R x z) = 0 := by
  rw [traceForm_comm, traceForm_freudenthalProd_self_left R hx z]

end WhitePoints

section WhitePointsClosure

variable {R J : Type*} [CommRing R] [AddCommGroup J] [One J] [Module R J] [CubicNorm R J]

/-- Scalar multiples of a Freudenthal white point are Freudenthal white points. -/
theorem IsFreudenthalPoint.smul {x : J} (hx : IsFreudenthalPoint R x) (r : R) :
    IsFreudenthalPoint R (r • x) := by
  rw [isFreudenthalPoint_iff] at hx ⊢
  rw [adjoint_smul, hx.1, smul_zero, norm_smul, hx.2, mul_zero]
  exact ⟨rfl, rfl⟩

/-- Negation preserves Freudenthal white points. -/
theorem IsFreudenthalPoint.neg {x : J} (hx : IsFreudenthalPoint R x) :
    IsFreudenthalPoint R (-x) := by
  simpa only [neg_one_smul] using hx.smul (-1 : R)

/-- The Freudenthal cross product $x \times y$ of any two Freudenthal white points `x` and `y` is
again a Freudenthal white point. -/
theorem IsFreudenthalPoint.freudenthalProd {x y : J}
    (hx : IsFreudenthalPoint R x) (hy : IsFreudenthalPoint R y) :
    IsFreudenthalPoint R (CubicJordan.freudenthalProd R x y) := by
  refine isFreudenthalPoint_freudenthalProd R hx ?_
  rw [((isFreudenthalPoint_iff R y).mp hy).1, map_zero]

end WhitePointsClosure

section RankOneIdempotents

variable (R : Type*) {J : Type*} [CommRing R] [AddCommGroup J] [One J] [Module R J]
  [CubicNorm R J]

/-- An element `e : J` is a rank-one (primitive) idempotent of a cubic norm structure if
$e^\# = 0$ and $T(e) = 1$. -/
def IsRankOneIdempotent (e : J) : Prop := adjoint R e = 0 ∧ trace R e = 1

/-- Definitional unfolding of `CubicJordan.IsRankOneIdempotent`. -/
theorem isRankOneIdempotent_def (e : J) :
    IsRankOneIdempotent R e = (adjoint R e = 0 ∧ trace R e = 1) := by rfl

/-- Characterization of `IsRankOneIdempotent R e` as $e^\# = 0 \land T(e) = 1$. -/
@[simp, grind =]
theorem isRankOneIdempotent_iff (e : J) :
    IsRankOneIdempotent R e ↔ adjoint R e = 0 ∧ trace R e = 1 := by rfl

/-- Over any nontrivial commutative ring `R`, `0 : J` is not a rank-one idempotent. -/
theorem not_isRankOneIdempotent_zero [Nontrivial R] : ¬ IsRankOneIdempotent R (0 : J) := by
  rw [isRankOneIdempotent_iff, map_zero]
  rintro ⟨-, h01⟩
  exact zero_ne_one h01

end RankOneIdempotents

section RankOneIdempotentBridge

variable {R J : Type*} [CommRing R] [AddCommGroup J] [One J] [Module R J] [CubicNorm R J]

/-- Every rank-one idempotent is a Freudenthal white point ($e^\# = 0$ and $N(e) = 0$, valid even
in characteristic `2` and `3`). -/
theorem IsRankOneIdempotent.isFreudenthalPoint {e : J}
    (he : IsRankOneIdempotent R e) : IsFreudenthalPoint R e := by
  obtain ⟨headj, hetr⟩ := (isRankOneIdempotent_iff R e).mp he
  rw [isFreudenthalPoint_iff]
  refine ⟨headj, ?_⟩
  have h := freudenthalProd_adjoint_rel R e e
  rw [headj, freudenthalProd_zero_left, freudenthalProd_zero_right, smul_zero, add_zero] at h
  have htr := congrArg (trace R) h.symm
  rwa [map_smul, map_zero, hetr, smul_eq_mul, mul_one] at htr

end RankOneIdempotentBridge

section RankOneNotOne

variable (R : Type*) {J : Type*} [CommRing R] [Nontrivial R] [AddCommGroup J] [One J] [Module R J]
  [CubicNorm R J]

/-- Over any nontrivial commutative ring `R`, the basepoint `1 : J` is not a rank-one idempotent. -/
theorem not_isRankOneIdempotent_one : ¬ IsRankOneIdempotent R (1 : J) :=
  fun h ↦ not_isFreudenthalPoint_one R h.isFreudenthalPoint

end RankOneNotOne

end CubicJordan
