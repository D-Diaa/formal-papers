module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Data.Matrix.Basis

/-!
# Color Lie Superalgebras and Commutation Factors

General theory of $\Gamma$-graded color Lie algebras ($\varepsilon$-Lie algebras / color Lie
superalgebras) over a commutative ring `R`, specializing canonically to the $\mathbb{Z}/2\mathbb{Z}$
Koszul sign bicharacter and the $\mathbb{Z}_2^2 = \mathrm{ZMod}\,2 \times \mathrm{ZMod}\,2$
dot-product commutation factor $(-1)^{a_1 b_1 + a_2 b_2}$.

## Main declarations

- `CommutationFactor`: symmetric `ℤˣ`-valued bicharacter `ε : Γ → Γ → ℤˣ` on an additive
  commutative group `Γ`, with canonical instances `CommutationFactor.trivial`,
  `CommutationFactor.zmod2`, and `CommutationFactor.zmod2Prod`.
- `ColorLieAlgebra.colorBracket`: generalized commutator/anticommutator
  `x * y - ε a b • (y * x)` on any ring `A`, with graded skew-symmetry, graded Leibniz
  identities, cyclic and Leibniz graded Jacobi identities, and grading closure.
- `ColorLieAlgebra`: typeclass for `Γ`-graded color Lie algebras over a commutative ring `R`,
  with `ColorLieAlgebra.bracket_swap`, `ColorLieAlgebra.bracket_jacobi_cyclic`,
  `ColorLieAlgebra.bracket_eq_zero_comm_of_mem`, `ColorLieAlgebra.ofGradedAlgebra`,
  `ColorLieAlgebra.ofLieSuperalgebra`, and `ColorLieAlgebra.centerSubmodule`.
- `ColorLieAlgebra.shiftMatrixSubmodule`, `ColorLieAlgebra.shiftMatrixGradedAlgebra`:
  canonical $\Gamma$-grading on `Matrix Γ Γ R` by shift degree `i - j = a`, providing a concrete
  nontrivial $\mathbb{Z}_2^2$-graded color Lie superalgebra witness over any nontrivial commutative
  ring `R` exhibiting both nonzero commutator and nonzero anticommutator brackets.
-/

@[expose] public section

/-! ### Commutation factors -/

/-- A `ℤˣ`-valued commutation factor (symmetric multiplicative bicharacter) on an additive
commutative group `Γ`: a map `ε : Γ → Γ → ℤˣ` that is additive-to-multiplicative in both arguments
and satisfies `ε a b = ε b a` (equivalently `ε a b * ε b a = 1`, since `u * u = 1` in `ℤˣ`). -/
@[ext]
structure CommutationFactor (Γ : Type*) [AddCommGroup Γ] where
  /-- The underlying `ℤˣ`-valued pairing `Γ → Γ → ℤˣ`. -/
  toFun : Γ → Γ → ℤˣ
  /-- Multiplicativity in the left argument: `ε (a + b) c = ε a c * ε b c`. -/
  mul_left : ∀ a b c : Γ, toFun (a + b) c = toFun a c * toFun b c
  /-- Multiplicativity in the right argument: `ε a (b + c) = ε a b * ε a c`. -/
  mul_right : ∀ a b c : Γ, toFun a (b + c) = toFun a b * toFun a c
  /-- Symmetry: `ε a b = ε b a`. -/
  symm : ∀ a b : Γ, toFun a b = toFun b a

namespace CommutationFactor

section Basic
variable {Γ : Type*} [AddCommGroup Γ]

/-- Coercion of a `CommutationFactor Γ` to a binary function `Γ → Γ → ℤˣ`. -/
instance instCoeFun : CoeFun (CommutationFactor Γ) (fun _ ↦ Γ → Γ → ℤˣ) where
  coe := CommutationFactor.toFun

/-- Evaluating the coerced function equals `toFun`. -/
@[simp] theorem coe_mk (f : Γ → Γ → ℤˣ) (hl hr hs) (a b : Γ) :
    (CommutationFactor.mk f hl hr hs) a b = f a b := rfl

/-- Left additivity-to-multiplicativity for a commutation factor. -/
@[simp, grind =] theorem map_add_left (ε : CommutationFactor Γ) (a b c : Γ) :
    ε (a + b) c = ε a c * ε b c := ε.mul_left a b c

/-- Right additivity-to-multiplicativity for a commutation factor. -/
@[simp, grind =] theorem map_add_right (ε : CommutationFactor Γ) (a b c : Γ) :
    ε a (b + c) = ε a b * ε a c := ε.mul_right a b c

/-- Symmetry of a commutation factor applied to `a, b : Γ`. -/
theorem symm_apply (ε : CommutationFactor Γ) (a b : Γ) : ε a b = ε b a := ε.symm a b

/-- Multiplying a commutation factor value by itself yields `1`. -/
@[grind =] theorem mul_self (ε : CommutationFactor Γ) (a b : Γ) : ε a b * ε a b = 1 :=
  Int.units_mul_self (ε a b)

/-- Skew-involutivity: `ε a b * ε b a = 1`. -/
@[simp, grind =] theorem mul_symm (ε : CommutationFactor Γ) (a b : Γ) : ε a b * ε b a = 1 := by
  rw [ε.symm_apply b a, ε.mul_self]

/-- Every commutation factor evaluates to `1` when its left argument is `0`. -/
@[simp, grind =] theorem map_zero_left (ε : CommutationFactor Γ) (b : Γ) : ε 0 b = 1 := by
  have h : ε 0 b = ε 0 b * ε 0 b := by simpa only [zero_add] using ε.mul_left 0 0 b
  rwa [ε.mul_self] at h

/-- Every commutation factor evaluates to `1` when its right argument is `0`. -/
@[simp, grind =] theorem map_zero_right (ε : CommutationFactor Γ) (a : Γ) : ε a 0 = 1 := by
  rw [ε.symm_apply, ε.map_zero_left]

/-- Negating the left argument leaves a `ℤˣ`-valued commutation factor unchanged. -/
@[simp, grind =] theorem map_neg_left (ε : CommutationFactor Γ) (a b : Γ) : ε (-a) b = ε a b := by
  have h : ε (-a) b * ε a b = 1 := by rw [← ε.map_add_left, neg_add_cancel, ε.map_zero_left]
  calc ε (-a) b = ε (-a) b * 1 := (mul_one _).symm
    _ = ε (-a) b * (ε a b * ε a b) := by rw [ε.mul_self]
    _ = (ε (-a) b * ε a b) * ε a b := (mul_assoc _ _ _).symm
    _ = ε a b := by rw [h, one_mul]

/-- Negating the right argument leaves a `ℤˣ`-valued commutation factor unchanged. -/
@[simp, grind =] theorem map_neg_right (ε : CommutationFactor Γ) (a b : Γ) : ε a (-b) = ε a b := by
  rw [ε.symm_apply, ε.map_neg_left, ε.symm_apply]

end Basic

/-! ### Canonical commutation factors -/

/-- The trivial commutation factor `ε a b = 1` on any additive commutative group `Γ`. -/
def trivial (Γ : Type*) [AddCommGroup Γ] : CommutationFactor Γ where
  toFun _ _ := 1
  mul_left _ _ _ := (mul_one 1).symm
  mul_right _ _ _ := (mul_one 1).symm
  symm _ _ := rfl

/-- Definitional unfolding of `CommutationFactor.trivial`. -/
theorem trivial_def (Γ : Type*) [AddCommGroup Γ] (a b : Γ) : trivial Γ a b = 1 := rfl

/-- Pointwise evaluation of the trivial commutation factor. -/
@[simp, grind =] theorem trivial_apply (Γ : Type*) [AddCommGroup Γ] (a b : Γ) :
    trivial Γ a b = 1 := rfl

/-- The standard Koszul sign commutation factor `ε i j = Superalgebra.koszulSign i j` on
`ZMod 2`. -/
def zmod2 : CommutationFactor (ZMod 2) where
  toFun := Superalgebra.koszulSign
  mul_left := Superalgebra.koszulSign_add_left
  mul_right := Superalgebra.koszulSign_add_right
  symm := Superalgebra.koszulSign_comm

/-- Definitional unfolding of `CommutationFactor.zmod2`. -/
theorem zmod2_def (i j : ZMod 2) : zmod2 i j = Superalgebra.koszulSign i j := rfl

/-- Pointwise evaluation of `CommutationFactor.zmod2`. -/
@[simp, grind =] theorem zmod2_apply (i j : ZMod 2) : zmod2 i j = Superalgebra.koszulSign i j := rfl

/-- The canonical dot-product commutation factor
`ε (a₁, a₂) (b₁, b₂) = (-1)^(a₁*b₁ + a₂*b₂)` on `ZMod 2 × ZMod 2`. -/
def zmod2Prod : CommutationFactor (ZMod 2 × ZMod 2) where
  toFun a b := Superalgebra.koszulSign a.1 b.1 * Superalgebra.koszulSign a.2 b.2
  mul_left a b c := by
    simp only [Prod.fst_add, Prod.snd_add, Superalgebra.koszulSign_add_left]
    ac_rfl
  mul_right a b c := by
    simp only [Prod.fst_add, Prod.snd_add, Superalgebra.koszulSign_add_right]
    ac_rfl
  symm a b := by rw [Superalgebra.koszulSign_comm a.1 b.1, Superalgebra.koszulSign_comm a.2 b.2]

/-- Definitional unfolding of `CommutationFactor.zmod2Prod`. -/
theorem zmod2Prod_def (a b : ZMod 2 × ZMod 2) :
    zmod2Prod a b = Superalgebra.koszulSign a.1 b.1 * Superalgebra.koszulSign a.2 b.2 := rfl

/-- Pointwise evaluation of `CommutationFactor.zmod2Prod`. -/
@[simp, grind =] theorem zmod2Prod_apply (a b : ZMod 2 × ZMod 2) :
    zmod2Prod a b = Superalgebra.koszulSign a.1 b.1 * Superalgebra.koszulSign a.2 b.2 := rfl

/-- Explicit evaluation of `zmod2Prod` on `(0, 0)` in the left argument. -/
theorem zmod2Prod_zero_zero_left (b : ZMod 2 × ZMod 2) : zmod2Prod (0, 0) b = 1 := by simp

/-- Explicit evaluation of `zmod2Prod` on `(0, 0)` in the right argument. -/
theorem zmod2Prod_zero_zero_right (a : ZMod 2 × ZMod 2) : zmod2Prod a (0, 0) = 1 := by simp

/-- Explicit evaluation of `zmod2Prod` at `((1, 0), (1, 0))`. -/
theorem zmod2Prod_one_zero_one_zero : zmod2Prod (1, 0) (1, 0) = -1 := by simp

/-- Explicit evaluation of `zmod2Prod` at `((1, 0), (0, 1))`. -/
theorem zmod2Prod_one_zero_zero_one : zmod2Prod (1, 0) (0, 1) = 1 := by simp

/-- Explicit evaluation of `zmod2Prod` at `((1, 0), (1, 1))`. -/
theorem zmod2Prod_one_zero_one_one : zmod2Prod (1, 0) (1, 1) = -1 := by simp

/-- Explicit evaluation of `zmod2Prod` at `((0, 1), (1, 0))`. -/
theorem zmod2Prod_zero_one_one_zero : zmod2Prod (0, 1) (1, 0) = 1 := by simp

/-- Explicit evaluation of `zmod2Prod` at `((0, 1), (0, 1))`. -/
theorem zmod2Prod_zero_one_zero_one : zmod2Prod (0, 1) (0, 1) = -1 := by simp

/-- Explicit evaluation of `zmod2Prod` at `((0, 1), (1, 1))`. -/
theorem zmod2Prod_zero_one_one_one : zmod2Prod (0, 1) (1, 1) = -1 := by simp

/-- Explicit evaluation of `zmod2Prod` at `((1, 1), (1, 0))`. -/
theorem zmod2Prod_one_one_one_zero : zmod2Prod (1, 1) (1, 0) = -1 := by simp

/-- Explicit evaluation of `zmod2Prod` at `((1, 1), (0, 1))`. -/
theorem zmod2Prod_one_one_zero_one : zmod2Prod (1, 1) (0, 1) = -1 := by simp

/-- Explicit evaluation of `zmod2Prod` at `((1, 1), (1, 1))`. -/
theorem zmod2Prod_one_one_one_one : zmod2Prod (1, 1) (1, 1) = 1 := by simp

end CommutationFactor

/-! ### Color Lie algebras and color brackets -/

/-- A `Γ`-graded color Lie algebra (or `ε`-Lie algebra / color Lie superalgebra) over a commutative
ring `R` on an internally `Γ`-graded `R`-module `(L, ℒ)` consists of an `R`-bilinear bracket
preserving the `Γ`-grading and satisfying `ε`-graded skew-symmetry and the `ε`-graded Jacobi
identity. -/
class ColorLieAlgebra (R : Type*) {Γ L : Type*} [CommRing R] [AddCommGroup Γ] [DecidableEq Γ]
    [AddCommGroup L] [Module R L] (ε : CommutationFactor Γ)
    (ℒ : Γ → Submodule R L) [DirectSum.Decomposition ℒ] where
  /-- The `R`-bilinear color Lie bracket `[[·, ·]] : L →ₗ[R] L →ₗ[R] L`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- The bracket maps `ℒ a × ℒ b` into `ℒ (a + b)`. -/
  bracket_mem_grading : ∀ ⦃a b : Γ⦄ ⦃x y : L⦄, x ∈ ℒ a → y ∈ ℒ b → bracket x y ∈ ℒ (a + b)
  /-- Graded skew-symmetry: `[[x, y]] = -(ε a b • [[y, x]])` for `x ∈ ℒ a`, `y ∈ ℒ b`. -/
  bracket_skew :
    ∀ ⦃a b : Γ⦄ ⦃x y : L⦄, x ∈ ℒ a → y ∈ ℒ b →
      bracket x y = -(ε a b • bracket y x)
  /-- Graded Jacobi identity:
  `[[x, [[y, z]]]] = [[[[x, y]], z]] + ε a b • [[y, [[x, z]]]]` for `x ∈ ℒ a`, `y ∈ ℒ b`. -/
  bracket_jacobi :
    ∀ ⦃a b : Γ⦄ ⦃x y : L⦄ (z : L), x ∈ ℒ a → y ∈ ℒ b →
      bracket x (bracket y z) =
        bracket (bracket x y) z + ε a b • bracket y (bracket x z)

namespace ColorLieAlgebra

private lemma units_smul_mul_assoc {A : Type*} [Ring A] (u : ℤˣ) (x y : A) :
    (u • x) * y = u • (x * y) := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma mul_units_smul_comm {A : Type*} [Ring A] (u : ℤˣ) (x y : A) :
    x * (u • y) = u • (x * y) := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-! ### Generalized color commutator on associative rings -/

section ColorBracket
variable {Γ A : Type*} [AddCommGroup Γ] [Ring A]

/-- The `ε`-color bracket `x * y - ε a b • (y * x)` of ring elements `x, y : A` assigned degrees
`a, b : Γ`. -/
def colorBracket (ε : CommutationFactor Γ) (a b : Γ) (x y : A) : A := x * y - ε a b • (y * x)

/-- Definitional unfolding of `colorBracket ε a b x y`. -/
theorem colorBracket_def (ε : CommutationFactor Γ) (a b : Γ) (x y : A) :
    colorBracket ε a b x y = x * y - ε a b • (y * x) := rfl

/-- When `ε a b = 1`, `colorBracket ε a b x y` is the commutator `x * y - y * x`. -/
theorem colorBracket_eq_commutator {ε : CommutationFactor Γ} {a b : Γ} (h : ε a b = 1) (x y : A) :
    colorBracket ε a b x y = x * y - y * x := by rw [colorBracket_def, h, one_smul]

/-- When `ε a b = -1`, `colorBracket ε a b x y` is the anticommutator `x * y + y * x`. -/
theorem colorBracket_eq_anticommutator {ε : CommutationFactor Γ} {a b : Γ} (h : ε a b = -1)
    (x y : A) : colorBracket ε a b x y = x * y + y * x := by
  rw [colorBracket_def, h, Units.neg_smul, one_smul, sub_neg_eq_add]

/-- The color bracket vanishes when its left argument is `0`. -/
@[simp, grind =] theorem colorBracket_zero_arg_left (ε : CommutationFactor Γ) (a b : Γ) (y : A) :
    colorBracket ε a b (0 : A) y = 0 := by simp [colorBracket_def]

/-- The color bracket vanishes when its right argument is `0`. -/
@[simp, grind =] theorem colorBracket_zero_arg_right (ε : CommutationFactor Γ) (a b : Γ) (x : A) :
    colorBracket ε a b x (0 : A) = 0 := by simp [colorBracket_def]

/-- Left additivity of `colorBracket` for fixed degrees `a, b : Γ`. -/
theorem colorBracket_add_left (ε : CommutationFactor Γ) (a b : Γ) (x₁ x₂ y : A) :
    colorBracket ε a b (x₁ + x₂) y = colorBracket ε a b x₁ y + colorBracket ε a b x₂ y := by
  rw [colorBracket_def, colorBracket_def, colorBracket_def, add_mul, mul_add, smul_add]; abel

/-- Right additivity of `colorBracket` for fixed degrees `a, b : Γ`. -/
theorem colorBracket_add_right (ε : CommutationFactor Γ) (a b : Γ) (x y₁ y₂ : A) :
    colorBracket ε a b x (y₁ + y₂) = colorBracket ε a b x y₁ + colorBracket ε a b x y₂ := by
  rw [colorBracket_def, colorBracket_def, colorBracket_def, mul_add, add_mul, smul_add]; abel

/-- Left negation law for `colorBracket`. -/
theorem colorBracket_neg_left (ε : CommutationFactor Γ) (a b : Γ) (x y : A) :
    colorBracket ε a b (-x) y = -colorBracket ε a b x y := by
  rw [colorBracket_def, colorBracket_def, neg_mul, mul_neg, smul_neg]; abel

/-- Right negation law for `colorBracket`. -/
theorem colorBracket_neg_right (ε : CommutationFactor Γ) (a b : Γ) (x y : A) :
    colorBracket ε a b x (-y) = -colorBracket ε a b x y := by
  rw [colorBracket_def, colorBracket_def, mul_neg, neg_mul, smul_neg]; abel

/-- Left subtraction law for `colorBracket`. -/
theorem colorBracket_sub_left (ε : CommutationFactor Γ) (a b : Γ) (x₁ x₂ y : A) :
    colorBracket ε a b (x₁ - x₂) y = colorBracket ε a b x₁ y - colorBracket ε a b x₂ y := by
  rw [sub_eq_add_neg, colorBracket_add_left, colorBracket_neg_left, ← sub_eq_add_neg]

/-- Right subtraction law for `colorBracket`. -/
theorem colorBracket_sub_right (ε : CommutationFactor Γ) (a b : Γ) (x y₁ y₂ : A) :
    colorBracket ε a b x (y₁ - y₂) = colorBracket ε a b x y₁ - colorBracket ε a b x y₂ := by
  rw [sub_eq_add_neg, colorBracket_add_right, colorBracket_neg_right, ← sub_eq_add_neg]

private lemma colorBracket_units_smul_right (ε : CommutationFactor Γ) (a b : Γ) (u : ℤˣ)
    (x y : A) : colorBracket ε a b x (u • y) = u • colorBracket ε a b x y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [colorBracket_neg_right]

/-- Graded skew-symmetry of `colorBracket`: `[[x, y]] = -(ε a b • [[y, x]])`. -/
theorem colorBracket_skew (ε : CommutationFactor Γ) (a b : Γ) (x y : A) :
    colorBracket ε a b x y = -(ε a b • colorBracket ε b a y x) := by
  rw [colorBracket_def, colorBracket_def, smul_sub, smul_smul, ε.mul_symm, one_smul, neg_sub]

/-- Graded Leibniz identity for `colorBracket` in its right argument. -/
theorem colorBracket_mul_right (ε : CommutationFactor Γ) (a b c : Γ) (x y z : A) :
    colorBracket ε a (b + c) x (y * z) =
      colorBracket ε a b x y * z + ε a b • (y * colorBracket ε a c x z) := by
  rw [colorBracket_def, colorBracket_def, colorBracket_def, ε.map_add_right, sub_mul,
    units_smul_mul_assoc, mul_sub, mul_units_smul_comm, smul_sub, smul_smul, mul_assoc, mul_assoc,
    mul_assoc]
  abel

/-- Graded Leibniz identity for `colorBracket` in its left argument. -/
theorem colorBracket_mul_left (ε : CommutationFactor Γ) (a b c : Γ) (x y z : A) :
    colorBracket ε (a + b) c (x * y) z =
      x * colorBracket ε b c y z + ε b c • (colorBracket ε a c x z * y) := by
  rw [colorBracket_def, colorBracket_def, colorBracket_def, ε.map_add_left, mul_sub,
    mul_units_smul_comm, sub_mul, units_smul_mul_assoc, smul_sub, smul_smul, mul_comm (ε b c),
    mul_assoc, mul_assoc, mul_assoc]
  abel

/-- Cyclic graded Jacobi identity for `colorBracket` on any associative ring `A`. -/
theorem colorBracket_jacobi (ε : CommutationFactor Γ) (a b c : Γ) (x y z : A) :
    ε a c • colorBracket ε a (b + c) x (colorBracket ε b c y z) +
      ε b a • colorBracket ε b (c + a) y (colorBracket ε c a z x) +
      ε c b • colorBracket ε c (a + b) z (colorBracket ε a b x y) = 0 := by
  have expand : ∀ (p q r : Γ) (u v w : A),
      ε p r • colorBracket ε p (q + r) u (colorBracket ε q r v w) =
        ε p r • (u * (v * w)) - (ε p r * ε q r) • (u * (w * v)) -
          ε p q • ((v * w) * u) + (ε p q * ε q r) • ((w * v) * u) := by
    intro p q r u v w
    rw [colorBracket_def, colorBracket_def, mul_sub, mul_units_smul_comm, sub_mul,
      units_smul_mul_assoc, ε.map_add_right]
    simp only [smul_sub, smul_smul]
    have hp1 : ε p r * (ε p q * ε p r) = ε p q := by rw [mul_left_comm, ε.mul_self, mul_one]
    have hp2 : ε p r * (ε p q * ε p r * ε q r) = ε p q * ε q r := by rw [← mul_assoc, hp1]
    rw [hp1, hp2]; abel
  rw [expand a b c x y z, expand b c a y z x, expand c a b z x y]
  simp only [mul_assoc, ε.symm_apply b a, ε.symm_apply c a, ε.symm_apply c b,
    mul_comm (ε b c) (ε a c), mul_comm (ε a c) (ε a b), mul_comm (ε a b) (ε b c)]
  abel

/-- Leibniz form of the graded Jacobi identity for `colorBracket` on any associative ring `A`. -/
theorem colorBracket_jacobi_left (ε : CommutationFactor Γ) (a b c : Γ) (x y z : A) :
    colorBracket ε a (b + c) x (colorBracket ε b c y z) =
      colorBracket ε (a + b) c (colorBracket ε a b x y) z +
        ε a b • colorBracket ε b (a + c) y (colorBracket ε a c x z) := by
  have hcyc := congrArg (fun w ↦ ε a c • w) (colorBracket_jacobi ε a b c x y z)
  simp only [smul_add, smul_zero, smul_smul, ε.mul_self, one_smul] at hcyc
  have h2 : (ε a c * ε b a) • colorBracket ε b (c + a) y (colorBracket ε c a z x) =
      -(ε a b • colorBracket ε b (a + c) y (colorBracket ε a c x z)) := by
    rw [colorBracket_skew ε c a z x, add_comm c a, colorBracket_neg_right,
      colorBracket_units_smul_right, smul_neg, smul_smul, ε.symm_apply c a, ε.symm_apply b a,
      mul_right_comm, ε.mul_self, one_mul]
  have h3 : (ε a c * ε c b) • colorBracket ε c (a + b) z (colorBracket ε a b x y) =
      -colorBracket ε (a + b) c (colorBracket ε a b x y) z := by
    rw [colorBracket_skew ε c (a + b) z (colorBracket ε a b x y), smul_neg, smul_smul,
      ε.map_add_right, ε.symm_apply c a, ← mul_assoc, mul_right_comm (ε a c), ε.mul_self,
      one_mul, ε.mul_self, one_smul]
  rw [h2, h3] at hcyc
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hcyc)

end ColorBracket

section ColorBracketSMul
variable {R Γ A : Type*} [CommSemiring R] [AddCommGroup Γ] [Ring A] [Algebra R A]

/-- Left `R`-linearity of `colorBracket` on an `R`-algebra `A`. -/
theorem colorBracket_smul_left (ε : CommutationFactor Γ) (a b : Γ) (r : R) (x y : A) :
    colorBracket ε a b (r • x) y = r • colorBracket ε a b x y := by
  rw [colorBracket_def, colorBracket_def, smul_mul_assoc, mul_smul_comm]
  rcases Int.units_eq_one_or (ε a b) with h | h <;> simp [h, smul_sub]

/-- Right `R`-linearity of `colorBracket` on an `R`-algebra `A`. -/
theorem colorBracket_smul_right (ε : CommutationFactor Γ) (a b : Γ) (r : R) (x y : A) :
    colorBracket ε a b x (r • y) = r • colorBracket ε a b x y := by
  rw [colorBracket_def, colorBracket_def, mul_smul_comm, smul_mul_assoc]
  rcases Int.units_eq_one_or (ε a b) with h | h <;> simp [h, smul_sub]

end ColorBracketSMul

section ColorBracketMem

/-- In a `Γ`-graded ring whose homogeneous pieces are additive subgroups, the color bracket of
homogeneous elements of degrees `a` and `b` lies in the homogeneous piece of degree `a + b`. -/
theorem colorBracket_mem {Γ A σ : Type*} [AddCommGroup Γ] [Ring A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : Γ → σ} [SetLike.GradedMul 𝒜] (ε : CommutationFactor Γ)
    {a b : Γ} {x y : A} (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    colorBracket ε a b x y ∈ 𝒜 (a + b) := by
  rw [colorBracket_def]
  have hxy : x * y ∈ 𝒜 (a + b) := SetLike.mul_mem_graded hx hy
  have hyx : y * x ∈ 𝒜 (a + b) := add_comm b a ▸ SetLike.mul_mem_graded hy hx
  rcases Int.units_eq_one_or (ε a b) with h | h
  · rw [h, one_smul]; exact sub_mem hxy hyx
  · rw [h, Units.neg_smul, one_smul, sub_neg_eq_add]; exact add_mem hxy hyx

end ColorBracketMem

/-! ### Core color Lie algebra identities -/

section CoreIdentities
variable {R Γ L : Type*} [CommRing R] [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup L]
  [Module R L]
variable (ε : CommutationFactor Γ) (ℒ : Γ → Submodule R L) [DirectSum.Decomposition ℒ]
  [ColorLieAlgebra R ε ℒ]

/-- Swapping arguments in the color Lie bracket and scaling by `ε a b` negates the bracket. -/
theorem bracket_swap {a b : Γ} {x y : L} (hx : x ∈ ℒ a) (hy : y ∈ ℒ b) :
    ε a b • bracket ε ℒ y x = -bracket ε ℒ x y := by
  rw [bracket_skew (ε := ε) (ℒ := ℒ) hx hy, neg_neg]

/-- Left-nested form of the graded Jacobi identity for a color Lie algebra. -/
theorem bracket_bracket_left {a b : Γ} {x y : L} (z : L) (hx : x ∈ ℒ a) (hy : y ∈ ℒ b) :
    bracket ε ℒ (bracket ε ℒ x y) z =
      bracket ε ℒ x (bracket ε ℒ y z) - ε a b • bracket ε ℒ y (bracket ε ℒ x z) :=
  eq_sub_of_add_eq (bracket_jacobi (ε := ε) (ℒ := ℒ) z hx hy).symm

/-- Cyclic graded Jacobi identity on homogeneous elements of a color Lie algebra:
`ε a c • [[x, [[y, z]]]] + ε b a • [[y, [[z, x]]]] + ε c b • [[z, [[x, y]]]] = 0`. -/
theorem bracket_jacobi_cyclic {a b c : Γ} {x y z : L}
    (hx : x ∈ ℒ a) (hy : y ∈ ℒ b) (hz : z ∈ ℒ c) :
    ε a c • bracket ε ℒ x (bracket ε ℒ y z) +
      ε b a • bracket ε ℒ y (bracket ε ℒ z x) +
      ε c b • bracket ε ℒ z (bracket ε ℒ x y) = 0 := by
  have h1 : ε a c • bracket ε ℒ x (bracket ε ℒ y z) =
      ε a c • bracket ε ℒ (bracket ε ℒ x y) z +
        (ε a c * ε a b) • bracket ε ℒ y (bracket ε ℒ x z) := by
    rw [bracket_jacobi (ε := ε) (ℒ := ℒ) z hx hy, smul_add, smul_smul]
  have h2 : ε a c • bracket ε ℒ (bracket ε ℒ x y) z =
      -(ε c b • bracket ε ℒ z (bracket ε ℒ x y)) := by
    rw [bracket_skew (ε := ε) (ℒ := ℒ) (bracket_mem_grading (ε := ε) (ℒ := ℒ) hx hy) hz,
      smul_neg, smul_smul, ε.map_add_left, ← mul_assoc, ε.mul_self, one_mul, ε.symm_apply b c]
  have h3 : (ε a c * ε a b) • bracket ε ℒ y (bracket ε ℒ x z) =
      -(ε b a • bracket ε ℒ y (bracket ε ℒ z x)) := by
    rw [bracket_skew (ε := ε) (ℒ := ℒ) hx hz, map_neg, map_units_smul, smul_neg, smul_smul,
      mul_right_comm, ε.mul_self, one_mul, ε.symm_apply a b]
  rw [h1, h2, h3]; abel

/-- On homogeneous elements, vanishing of the color Lie bracket is symmetric in its arguments. -/
theorem bracket_eq_zero_comm_of_mem {a b : Γ} {x y : L} (hx : x ∈ ℒ a) (hy : y ∈ ℒ b) :
    bracket ε ℒ x y = 0 ↔ bracket ε ℒ y x = 0 :=
  ⟨fun h ↦ by rw [bracket_skew (ε := ε) (ℒ := ℒ) hy hx, h, smul_zero, neg_zero],
   fun h ↦ by rw [bracket_skew (ε := ε) (ℒ := ℒ) hx hy, h, smul_zero, neg_zero]⟩

/-! ### Color center -/

/-- The color center `{x : L | ∀ y : L, bracket ε ℒ x y = 0}` of a color Lie algebra. -/
def centerSubmodule : Submodule R L where
  carrier := {x : L | ∀ y : L, bracket ε ℒ x y = 0}
  zero_mem' _ := by simp
  add_mem' hx₁ hx₂ y := by rw [map_add, LinearMap.add_apply, hx₁ y, hx₂ y, add_zero]
  smul_mem' r _ hx y := by rw [map_smul, LinearMap.smul_apply, hx y, smul_zero]

/-- Membership in `centerSubmodule ε ℒ` is equivalent to annihilating all elements under the
color Lie bracket. -/
@[simp, grind =] theorem mem_centerSubmodule_iff {x : L} :
    x ∈ centerSubmodule ε ℒ ↔ ∀ y : L, bracket ε ℒ x y = 0 := Iff.rfl

/-- Every homogeneous component of a central element lies in the color center. -/
theorem decompose_mem_centerSubmodule {x : L} (hx : x ∈ centerSubmodule ε ℒ) (a : Γ) :
    (DirectSum.decompose ℒ x a : L) ∈ centerSubmodule ε ℒ := by
  classical
  rw [mem_centerSubmodule_iff]
  intro y
  induction y using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | @homogeneous b w =>
    have h0 : bracket ε ℒ x (w : L) = 0 := hx (w : L)
    have hsum : ∑ i ∈ (DirectSum.decompose ℒ x).support,
        bracket ε ℒ (DirectSum.decompose ℒ x i : L) (w : L) = 0 := by
      have hdecomp : ∑ i ∈ (DirectSum.decompose ℒ x).support,
          (DirectSum.decompose ℒ x i : L) = x := by
        have hlinv : DirectSum.coeAddMonoidHom ℒ (DirectSum.decompose ℒ x) = x :=
          (DirectSum.decompose ℒ).left_inv x
        rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at hlinv
        exact hlinv
      have hlin : (∑ i ∈ (DirectSum.decompose ℒ x).support,
          bracket ε ℒ (DirectSum.decompose ℒ x i : L) (w : L)) =
          (LinearMap.flip (bracket ε ℒ) (w : L))
            (∑ i ∈ (DirectSum.decompose ℒ x).support, (DirectSum.decompose ℒ x i : L)) := by
        simp [map_sum, LinearMap.flip_apply]
      rw [hlin, hdecomp, LinearMap.flip_apply, h0]
    have hproj := congrArg (fun z ↦ (DirectSum.decomposeLinearEquiv ℒ z (a + b) : L)) hsum
    simp only [map_zero, DirectSum.zero_apply, Submodule.coe_zero] at hproj
    have hsum_proj : (DirectSum.decomposeLinearEquiv ℒ
          (∑ i ∈ (DirectSum.decompose ℒ x).support,
            bracket ε ℒ (DirectSum.decompose ℒ x i : L) (w : L)) (a + b) : L) =
        ∑ i ∈ (DirectSum.decompose ℒ x).support,
          (DirectSum.decomposeLinearEquiv ℒ
            (bracket ε ℒ (DirectSum.decompose ℒ x i : L) (w : L)) (a + b) : L) := by
      rw [map_sum]
      change (((∑ i ∈ (DirectSum.decompose ℒ x).support,
        DirectSum.decomposeLinearEquiv ℒ
          (bracket ε ℒ (DirectSum.decompose ℒ x i : L) (w : L))) (a + b) : ↥(ℒ (a + b))) : L) = _
      rw [DirectSum.sum_apply, Submodule.coe_sum]
    have hterm : ∀ i : Γ,
        (DirectSum.decomposeLinearEquiv ℒ
          (bracket ε ℒ (DirectSum.decompose ℒ x i : L) (w : L)) (a + b) : L) =
          if i = a then bracket ε ℒ (DirectSum.decompose ℒ x a : L) (w : L) else 0 := fun i ↦ by
      have hmem := bracket_mem_grading (ε := ε) (ℒ := ℒ) (DirectSum.decompose ℒ x i).2 w.2
      change (DirectSum.decompose ℒ
          (bracket ε ℒ (DirectSum.decompose ℒ x i : L) (w : L)) (a + b) : L) = _
      by_cases hia : i = a
      · subst hia; simp [DirectSum.decompose_of_mem_same ℒ hmem]
      · simp [hia, DirectSum.decompose_of_mem_ne ℒ hmem (fun heq ↦ hia (add_right_cancel heq))]
    have hsimp : ∑ i ∈ (DirectSum.decompose ℒ x).support,
        (DirectSum.decomposeLinearEquiv ℒ
          (bracket ε ℒ (DirectSum.decompose ℒ x i : L) (w : L)) (a + b) : L) =
        bracket ε ℒ (DirectSum.decompose ℒ x a : L) (w : L) := by
      have h1 : ∀ i ∈ (DirectSum.decompose ℒ x).support,
          (DirectSum.decomposeLinearEquiv ℒ
            (bracket ε ℒ (DirectSum.decompose ℒ x i : L) (w : L)) (a + b) : L) =
            if i = a then bracket ε ℒ (DirectSum.decompose ℒ x a : L) (w : L) else 0 :=
        fun i _ ↦ hterm i
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      split_ifs with ha
      · rfl
      · have hxa : (DirectSum.decompose ℒ x a : L) = 0 := by
          have : DirectSum.decompose ℒ x a = 0 := by simpa [DFinsupp.notMem_support_iff] using ha
          rw [this, Submodule.coe_zero]
        rw [hxa, map_zero, LinearMap.zero_apply]
    exact hsimp.symm.trans (hsum_proj.symm.trans hproj)
  | add y₁ y₂ hy₁ hy₂ => rw [map_add, hy₁, hy₂, add_zero]

end CoreIdentities

/-! ### Canonical color Lie algebra constructions -/

section OfGradedAlgebra
variable {R Γ A : Type*} [CommRing R] [AddCommGroup Γ] [DecidableEq Γ] [Ring A] [Algebra R A]

/-- Canonical `R`-linear row map `y ↦ colorBracket ε a b x y` on homogeneous `x ∈ 𝒜 a`. -/
noncomputable def gradedColorBracketRow (ε : CommutationFactor Γ)
    (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜] (a : Γ) (x : ↥(𝒜 a)) : A →ₗ[R] A :=
  (DirectSum.toModule R Γ A fun b ↦
    ({ toFun := fun y ↦ colorBracket ε a b (x : A) (y : A)
       map_add' := fun y₁ y₂ ↦ by
         simpa only [Submodule.coe_add] using colorBracket_add_right ε a b (x : A) (y₁ : A) (y₂ : A)
       map_smul' := fun r y ↦ by
         simpa only [Submodule.coe_smul, RingHom.id_apply] using
           colorBracket_smul_right ε a b r (x : A) (y : A) } : ↥(𝒜 b) →ₗ[R] A)).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

private lemma gradedColorBracketRow_apply_of_mem (ε : CommutationFactor Γ)
    (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜] (a : Γ) (x : ↥(𝒜 a)) {b : Γ} {y : A}
    (hy : y ∈ 𝒜 b) : gradedColorBracketRow ε 𝒜 a x y = colorBracket ε a b (x : A) y := by
  have h1 : gradedColorBracketRow ε 𝒜 a x y =
      (DirectSum.toModule R Γ A fun c ↦
        ({ toFun := fun z ↦ colorBracket ε a c (x : A) (z : A)
           map_add' := fun y₁ y₂ ↦ by
             simpa only [Submodule.coe_add] using
               colorBracket_add_right ε a c (x : A) (y₁ : A) (y₂ : A)
           map_smul' := fun r y ↦ by
             simpa only [Submodule.coe_smul, RingHom.id_apply] using
               colorBracket_smul_right ε a c r (x : A) (y : A) } : ↥(𝒜 c) →ₗ[R] A))
        ((DirectSum.decomposeLinearEquiv 𝒜) y) := rfl
  rw [h1, DirectSum.decomposeLinearEquiv_apply_coe 𝒜 b ⟨y, hy⟩, DirectSum.toModule_lof]; rfl

private lemma gradedColorBracketRow_add (ε : CommutationFactor Γ) (𝒜 : Γ → Submodule R A)
    [DirectSum.Decomposition 𝒜] (a : Γ) (x₁ x₂ : ↥(𝒜 a)) :
    gradedColorBracketRow ε 𝒜 a (x₁ + x₂) =
      gradedColorBracketRow ε 𝒜 a x₁ + gradedColorBracketRow ε 𝒜 a x₂ := by
  refine DirectSum.decompose_lhom_ext 𝒜 fun b ↦ LinearMap.ext fun y ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.coe_subtype]
  rw [gradedColorBracketRow_apply_of_mem ε 𝒜 a (x₁ + x₂) y.2,
    gradedColorBracketRow_apply_of_mem ε 𝒜 a x₁ y.2,
    gradedColorBracketRow_apply_of_mem ε 𝒜 a x₂ y.2, Submodule.coe_add, colorBracket_add_left]

private lemma gradedColorBracketRow_smul (ε : CommutationFactor Γ) (𝒜 : Γ → Submodule R A)
    [DirectSum.Decomposition 𝒜] (a : Γ) (r : R) (x : ↥(𝒜 a)) :
    gradedColorBracketRow ε 𝒜 a (r • x) = r • gradedColorBracketRow ε 𝒜 a x := by
  refine DirectSum.decompose_lhom_ext 𝒜 fun b ↦ LinearMap.ext fun y ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.coe_subtype]
  rw [gradedColorBracketRow_apply_of_mem ε 𝒜 a (r • x) y.2,
    gradedColorBracketRow_apply_of_mem ε 𝒜 a x y.2, Submodule.coe_smul, colorBracket_smul_left]

/-- Canonical `R`-bilinear color bracket extending `colorBracket ε` on homogeneous components of
an internally `Γ`-graded `R`-algebra `(A, 𝒜)`. -/
noncomputable def gradedColorBracket (ε : CommutationFactor Γ) (𝒜 : Γ → Submodule R A)
    [DirectSum.Decomposition 𝒜] : A →ₗ[R] A →ₗ[R] A :=
  (DirectSum.toModule R Γ (A →ₗ[R] A) fun a ↦
    ({ toFun := fun x ↦ gradedColorBracketRow ε 𝒜 a x
       map_add' := fun x₁ x₂ ↦ by exact gradedColorBracketRow_add ε 𝒜 a x₁ x₂
       map_smul' := fun r x ↦ by
         simpa only [RingHom.id_apply] using gradedColorBracketRow_smul ε 𝒜 a r x } :
      ↥(𝒜 a) →ₗ[R] (A →ₗ[R] A))).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

/-- On homogeneous elements `x ∈ 𝒜 a` and `y ∈ 𝒜 b`, `gradedColorBracket ε 𝒜 x y` equals
`colorBracket ε a b x y`. -/
theorem gradedColorBracket_apply_of_mem (ε : CommutationFactor Γ)
    (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜] {a b : Γ} {x y : A}
    (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    gradedColorBracket ε 𝒜 x y = colorBracket ε a b x y := by
  have h1 : gradedColorBracket ε 𝒜 x = gradedColorBracketRow ε 𝒜 a ⟨x, hx⟩ := by
    rw [gradedColorBracket, LinearMap.comp_apply, LinearEquiv.coe_coe,
      DirectSum.decomposeLinearEquiv_apply_coe 𝒜 a ⟨x, hx⟩, DirectSum.toModule_lof]; rfl
  rw [h1]; exact gradedColorBracketRow_apply_of_mem ε 𝒜 a ⟨x, hx⟩ hy

/-- Every associative `Γ`-graded `R`-algebra `(A, 𝒜)` carries a canonical color Lie algebra
structure for any commutation factor `ε : CommutationFactor Γ`, extending `colorBracket ε`
bilinearly via `DirectSum.decomposeLinearEquiv 𝒜`. -/
@[instance_reducible] noncomputable def ofGradedAlgebra (ε : CommutationFactor Γ)
    (𝒜 : Γ → Submodule R A) [GradedAlgebra 𝒜] : ColorLieAlgebra R ε 𝒜 where
  bracket := gradedColorBracket ε 𝒜
  bracket_mem_grading := fun {a b x y} hx hy ↦ by
    rw [gradedColorBracket_apply_of_mem ε 𝒜 hx hy]; exact colorBracket_mem ε hx hy
  bracket_skew := fun {a b x y} hx hy ↦ by
    rw [gradedColorBracket_apply_of_mem ε 𝒜 hx hy, gradedColorBracket_apply_of_mem ε 𝒜 hy hx]
    exact colorBracket_skew ε a b x y
  bracket_jacobi := fun {a b x y} z hx hy ↦ by
    induction z using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous c w =>
      have hxy : gradedColorBracket ε 𝒜 x y ∈ 𝒜 (a + b) := by
        rw [gradedColorBracket_apply_of_mem ε 𝒜 hx hy]; exact colorBracket_mem ε hx hy
      have hyw : gradedColorBracket ε 𝒜 y w ∈ 𝒜 (b + c) := by
        rw [gradedColorBracket_apply_of_mem ε 𝒜 hy w.2]; exact colorBracket_mem ε hy w.2
      have hxw : gradedColorBracket ε 𝒜 x w ∈ 𝒜 (a + c) := by
        rw [gradedColorBracket_apply_of_mem ε 𝒜 hx w.2]; exact colorBracket_mem ε hx w.2
      rw [gradedColorBracket_apply_of_mem ε 𝒜 hx hyw,
        gradedColorBracket_apply_of_mem ε 𝒜 hy w.2,
        gradedColorBracket_apply_of_mem ε 𝒜 hxy w.2,
        gradedColorBracket_apply_of_mem ε 𝒜 hx hy,
        gradedColorBracket_apply_of_mem ε 𝒜 hy hxw,
        gradedColorBracket_apply_of_mem ε 𝒜 hx w.2]
      exact colorBracket_jacobi_left ε a b c x y w
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, smul_add, hz₁, hz₂]; abel

/-- Definitional unfolding of `(ofGradedAlgebra ε 𝒜).bracket` as `gradedColorBracket ε 𝒜`. -/
@[simp, grind =] theorem ofGradedAlgebra_bracket (ε : CommutationFactor Γ)
    (𝒜 : Γ → Submodule R A) [GradedAlgebra 𝒜] :
    (ofGradedAlgebra ε 𝒜).bracket = gradedColorBracket ε 𝒜 := rfl

/-- On homogeneous elements `x ∈ 𝒜 a` and `y ∈ 𝒜 b`, `(ofGradedAlgebra ε 𝒜).bracket x y` equals
`colorBracket ε a b x y`. -/
theorem ofGradedAlgebra_bracket_of_mem (ε : CommutationFactor Γ) (𝒜 : Γ → Submodule R A)
    [GradedAlgebra 𝒜] {a b : Γ} {x y : A} (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    (ofGradedAlgebra ε 𝒜).bracket x y = colorBracket ε a b x y :=
  gradedColorBracket_apply_of_mem ε 𝒜 hx hy

end OfGradedAlgebra

section OfLieSuperalgebra
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Every `LieSuperalgebra R ℒ` canonically defines a `ColorLieAlgebra` for the Koszul sign
commutation factor `CommutationFactor.zmod2` with the same bracket. -/
@[instance_reducible] def ofLieSuperalgebra (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    ColorLieAlgebra R CommutationFactor.zmod2 ℒ where
  bracket := LieSuperalgebra.bracket ℒ
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦ LieSuperalgebra.bracket_mem_grading (ℒ := ℒ) hx hy
  bracket_skew := fun {_ _ _ _} hx hy ↦ LieSuperalgebra.bracket_skew (ℒ := ℒ) hx hy
  bracket_jacobi := fun {_ _ _ _} z hx hy ↦ LieSuperalgebra.bracket_jacobi (ℒ := ℒ) z hx hy

/-- The color Lie bracket induced by a `LieSuperalgebra` coincides with its superbracket. -/
@[simp, grind =] theorem ofLieSuperalgebra_bracket (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    (ofLieSuperalgebra ℒ).bracket = LieSuperalgebra.bracket ℒ := rfl

end OfLieSuperalgebra

/-! ### Canonical `Γ`-grading on shift matrices and nontrivial `ZMod 2 × ZMod 2` witnesses -/

section ShiftMatrixGrading
variable (R Γ : Type*) [CommRing R] [AddCommGroup Γ]

/-- The degree-`a` submodule of `Matrix Γ Γ R` consisting of matrices supported on pairs `(i, j)`
with `i - j = a`. -/
def shiftMatrixSubmodule (a : Γ) : Submodule R (Matrix Γ Γ R) where
  carrier := {M : Matrix Γ Γ R | ∀ i j : Γ, i - j ≠ a → M i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hM hN i j hij := by simp [hM i j hij, hN i j hij]
  smul_mem' r _ hM i j hij := by simp [hM i j hij]

/-- Definitional unfolding of `shiftMatrixSubmodule R Γ a`. -/
theorem shiftMatrixSubmodule_def (a : Γ) :
    (shiftMatrixSubmodule R Γ a : Set (Matrix Γ Γ R)) =
      {M : Matrix Γ Γ R | ∀ i j : Γ, i - j ≠ a → M i j = 0} := rfl

/-- Membership in `shiftMatrixSubmodule R Γ a` means all entries off the diagonal `i - j = a`
vanish. -/
@[simp, grind =] theorem mem_shiftMatrixSubmodule_iff {a : Γ} {M : Matrix Γ Γ R} :
    M ∈ shiftMatrixSubmodule R Γ a ↔ ∀ i j : Γ, i - j ≠ a → M i j = 0 := Iff.rfl

section DecidableShiftMatrix
variable [DecidableEq Γ]

/-- The elementary matrix `Matrix.single i j r` lies in `shiftMatrixSubmodule R Γ (i - j)`. -/
theorem single_mem_shiftMatrixSubmodule (i j : Γ) (r : R) :
    Matrix.single i j r ∈ shiftMatrixSubmodule R Γ (i - j) := by
  intro i' j' hij'
  by_cases hi : i = i'
  · subst hi; exact Matrix.single_apply_of_col_ne i i (fun (h : j = j') ↦ hij' (h ▸ rfl)) r
  · exact Matrix.single_apply_of_row_ne hi j j' r

/-- The degree-`a` shift-diagonal projection `M ↦ fun i j ↦ if i - j = a then M i j else 0`. -/
def shiftMatrixProj (a : Γ) : Matrix Γ Γ R →ₗ[R] ↥(shiftMatrixSubmodule R Γ a) where
  toFun M := ⟨Matrix.of fun i j ↦ if i - j = a then M i j else 0, fun i j hij ↦ by simp [hij]⟩
  map_add' M N := Subtype.ext <| Matrix.ext fun i j ↦ by
    dsimp only [Matrix.of_apply, Matrix.add_apply, Submodule.coe_add]; split_ifs <;> simp
  map_smul' r M := Subtype.ext <| Matrix.ext fun i j ↦ by
    dsimp only [Matrix.of_apply, Matrix.smul_apply, Submodule.coe_smul, RingHom.id_apply]
    split_ifs <;> simp

/-- Entrywise evaluation of `shiftMatrixProj R Γ a M`. -/
@[simp, grind =] theorem coe_shiftMatrixProj_apply (a : Γ) (M : Matrix Γ Γ R) (i j : Γ) :
    ((shiftMatrixProj R Γ a M : Matrix Γ Γ R) i j) = if i - j = a then M i j else 0 := rfl

section FintypeShiftMatrix
variable [Fintype Γ]

/-- `shiftMatrixSubmodule R Γ` is closed under matrix identity and matrix multiplication. -/
instance instGradedMonoidShiftMatrixSubmodule :
    SetLike.GradedMonoid (shiftMatrixSubmodule R Γ) where
  one_mem := fun i j hij ↦ by
    have hne : i ≠ j := fun h ↦ hij (by rw [h, sub_self])
    simp [hne]
  mul_mem := fun a b M N hM hN i j hij ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : i - k = a
    · have h2 : k - j ≠ b := fun h2 ↦ hij (by rw [← h1, ← h2, sub_add_sub_cancel])
      rw [hN k j h2, mul_zero]
    · rw [hM i k h1, zero_mul]

/-- The direct-sum decomposition linear map for `shiftMatrixSubmodule R Γ`. -/
def shiftMatrixDecompose :
    Matrix Γ Γ R →ₗ[R] DirectSum Γ (fun a ↦ ↥(shiftMatrixSubmodule R Γ a)) :=
  ∑ a : Γ, (DirectSum.lof R Γ (fun g ↦ ↥(shiftMatrixSubmodule R Γ g)) a).comp
    (shiftMatrixProj R Γ a)

/-- Entrywise evaluation of the `b`-th component of `shiftMatrixDecompose R Γ M`. -/
@[simp] theorem shiftMatrixDecompose_apply (M : Matrix Γ Γ R) (b : Γ) :
    (shiftMatrixDecompose R Γ M b : Matrix Γ Γ R) = (shiftMatrixProj R Γ b M : Matrix Γ Γ R) := by
  classical
  have hsum : shiftMatrixDecompose R Γ M =
      ∑ a : Γ, (DirectSum.lof R Γ (fun g ↦ ↥(shiftMatrixSubmodule R Γ g)) a)
        (shiftMatrixProj R Γ a M) := by
    simp only [shiftMatrixDecompose, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [hsum, DirectSum.sum_apply, Submodule.coe_sum]
  have hterm : ∀ a : Γ,
      (((DirectSum.lof R Γ (fun g ↦ ↥(shiftMatrixSubmodule R Γ g)) a)
        (shiftMatrixProj R Γ a M) b : ↥(shiftMatrixSubmodule R Γ b)) : Matrix Γ Γ R) =
        if a = b then (shiftMatrixProj R Γ b M : Matrix Γ Γ R) else 0 := fun a ↦ by
    by_cases hab : a = b
    · subst hab; simp [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · simp [hab, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne a b _ (fun h ↦ hab h.symm)]
  rw [Finset.sum_congr rfl (fun a _ ↦ hterm a), Finset.sum_ite_eq']; simp

/-- Computable internal `GradedAlgebra` structure on `Matrix Γ Γ R` indexed by shift degrees in a
finite additive commutative group `Γ`. -/
@[instance_reducible] def shiftMatrixGradedAlgebra :
    GradedAlgebra (shiftMatrixSubmodule R Γ) where
  decompose' := shiftMatrixDecompose R Γ
  left_inv M := Matrix.ext fun i j ↦ by
    change (DirectSum.coeLinearMap (shiftMatrixSubmodule R Γ)
      (shiftMatrixDecompose R Γ M)) i j = M i j
    simp only [shiftMatrixDecompose, LinearMap.sum_apply, map_sum, LinearMap.comp_apply,
      DirectSum.coeLinearMap_lof, Matrix.sum_apply, coe_shiftMatrixProj_apply]
    rw [Finset.sum_ite_eq]; simp
  right_inv x := DirectSum.ext fun b ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
    refine DirectSum.induction_on x ?_ (fun a m ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
    · simp only [map_zero, DirectSum.zero_apply, Submodule.coe_zero, Matrix.zero_apply]
    · rw [DirectSum.coeAddMonoidHom_of, shiftMatrixDecompose_apply]
      by_cases hba : b = a
      · subst hba; rw [DirectSum.of_eq_same, coe_shiftMatrixProj_apply]
        split_ifs with hij
        · rfl
        · exact (m.2 i j hij).symm
      · rw [DirectSum.of_eq_of_ne a b _ hba, Submodule.coe_zero,
          Matrix.zero_apply, coe_shiftMatrixProj_apply]
        split_ifs with hij
        · exact m.2 i j (hij ▸ hba)
        · rfl
    · rw [map_add, map_add, DirectSum.add_apply, Submodule.coe_add, Matrix.add_apply]
      change ((shiftMatrixDecompose R Γ (DirectSum.coeAddMonoidHom _ x₁) b :
          ↥(shiftMatrixSubmodule R Γ b)) : Matrix Γ Γ R) i j +
        ((shiftMatrixDecompose R Γ (DirectSum.coeAddMonoidHom _ x₂) b :
          ↥(shiftMatrixSubmodule R Γ b)) : Matrix Γ Γ R) i j =
        (x₁ b : Matrix Γ Γ R) i j + (x₂ b : Matrix Γ Γ R) i j
      rw [hx₁, hx₂]

end FintypeShiftMatrix

end DecidableShiftMatrix

end ShiftMatrixGrading

section Witnesses
variable (R : Type*) [CommRing R]

/-- The canonical `ZMod 2 × ZMod 2`-graded associative matrix algebra `Matrix (ZMod 2 × ZMod 2)
(ZMod 2 × ZMod 2) R` carries a color Lie superalgebra structure for
`CommutationFactor.zmod2Prod`. -/
@[instance_reducible] noncomputable def zmod2ProdMatrixColorLieAlgebra :
    let _ := shiftMatrixGradedAlgebra R (ZMod 2 × ZMod 2)
    ColorLieAlgebra R CommutationFactor.zmod2Prod
      (shiftMatrixSubmodule R (ZMod 2 × ZMod 2)) :=
  let _ := shiftMatrixGradedAlgebra R (ZMod 2 × ZMod 2)
  ofGradedAlgebra CommutationFactor.zmod2Prod (shiftMatrixSubmodule R (ZMod 2 × ZMod 2))

/-- Over any nontrivial commutative ring `R`, all four homogeneous subspaces of
`shiftMatrixSubmodule R (ZMod 2 × ZMod 2)` are nontrivial. -/
theorem shiftMatrixSubmodule_zmod2Prod_nontrivial [Nontrivial R] (a : ZMod 2 × ZMod 2) :
    ∃ M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) R,
      M ∈ shiftMatrixSubmodule R (ZMod 2 × ZMod 2) a ∧ M ≠ 0 := by
  refine ⟨Matrix.single a ((0 : ZMod 2), (0 : ZMod 2)) (1 : R), ?_, fun h ↦ ?_⟩
  · have hmem := single_mem_shiftMatrixSubmodule R (ZMod 2 × ZMod 2) a (0, 0) (1 : R)
    have hsub : a - ((0 : ZMod 2), (0 : ZMod 2)) = a := sub_zero a
    rwa [hsub] at hmem
  · have h1 : Matrix.single a ((0 : ZMod 2), (0 : ZMod 2)) (1 : R) a ((0 : ZMod 2), (0 : ZMod 2)) =
        (0 : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) R) a ((0 : ZMod 2), (0 : ZMod 2)) :=
      congrFun (congrFun h a) (0, 0)
    rw [Matrix.single_apply_same, Matrix.zero_apply] at h1; exact one_ne_zero h1

/-- Over any nontrivial commutative ring `R`, `zmod2ProdMatrixColorLieAlgebra R` has a nonzero
anticommutator bracket of degree `((1, 0), (1, 0))` (where `ε (1, 0) (1, 0) = -1`). -/
theorem zmod2ProdMatrixColorLieAlgebra_anticommutator_ne_zero [Nontrivial R] :
    let _ := shiftMatrixGradedAlgebra R (ZMod 2 × ZMod 2)
    let x : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) R := Matrix.single (1, 0) (0, 0) 1
    let y : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) R := Matrix.single (0, 0) (1, 0) 1
    x ∈ shiftMatrixSubmodule R (ZMod 2 × ZMod 2) (1, 0) ∧
      y ∈ shiftMatrixSubmodule R (ZMod 2 × ZMod 2) (1, 0) ∧
      (zmod2ProdMatrixColorLieAlgebra R).bracket x y ≠ 0 := by
  let _ := shiftMatrixGradedAlgebra R (ZMod 2 × ZMod 2)
  let x : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) R := Matrix.single (1, 0) (0, 0) 1
  let y : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) R := Matrix.single (0, 0) (1, 0) 1
  have hx : x ∈ shiftMatrixSubmodule R (ZMod 2 × ZMod 2) (1, 0) := by
    simpa using single_mem_shiftMatrixSubmodule R (ZMod 2 × ZMod 2) (1, 0) (0, 0) (1 : R)
  have hy : y ∈ shiftMatrixSubmodule R (ZMod 2 × ZMod 2) (1, 0) := by
    have h01 : ((0, 0) : ZMod 2 × ZMod 2) - (1, 0) = (1, 0) := by decide
    have h := single_mem_shiftMatrixSubmodule R (ZMod 2 × ZMod 2) (0, 0) (1, 0) (1 : R)
    rwa [h01] at h
  refine ⟨hx, hy, fun h ↦ ?_⟩
  have hbr : (zmod2ProdMatrixColorLieAlgebra R).bracket x y = x * y + y * x := by
    rw [zmod2ProdMatrixColorLieAlgebra, ofGradedAlgebra_bracket_of_mem _ _ hx hy,
      colorBracket_eq_anticommutator CommutationFactor.zmod2Prod_one_zero_one_zero]
  have h0 : (x * y + y * x) (1, 0) (1, 0) = 0 := by rw [← hbr, h]; rfl
  have hxy : x * y = Matrix.single (1, 0) (1, 0) (1 : R) := by simp [x, y]
  have hyx : y * x = Matrix.single (0, 0) (0, 0) (1 : R) := by simp [x, y]
  rw [hxy, hyx, Matrix.add_apply, Matrix.single_apply_same,
    Matrix.single_apply_of_row_ne (by decide : ((0, 0) : ZMod 2 × ZMod 2) ≠ (1, 0)),
    add_zero] at h0
  exact one_ne_zero h0

/-- Over any nontrivial commutative ring `R`, `zmod2ProdMatrixColorLieAlgebra R` has a nonzero
commutator bracket of degree `((1, 0), (0, 1))` (where `ε (1, 0) (0, 1) = 1`). -/
theorem zmod2ProdMatrixColorLieAlgebra_commutator_ne_zero [Nontrivial R] :
    let _ := shiftMatrixGradedAlgebra R (ZMod 2 × ZMod 2)
    let x : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) R := Matrix.single (1, 0) (0, 0) 1
    let y : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) R := Matrix.single (0, 0) (0, 1) 1
    x ∈ shiftMatrixSubmodule R (ZMod 2 × ZMod 2) (1, 0) ∧
      y ∈ shiftMatrixSubmodule R (ZMod 2 × ZMod 2) (0, 1) ∧
      (zmod2ProdMatrixColorLieAlgebra R).bracket x y ≠ 0 := by
  let _ := shiftMatrixGradedAlgebra R (ZMod 2 × ZMod 2)
  let x : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) R := Matrix.single (1, 0) (0, 0) 1
  let y : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) R := Matrix.single (0, 0) (0, 1) 1
  have hx : x ∈ shiftMatrixSubmodule R (ZMod 2 × ZMod 2) (1, 0) := by
    simpa using single_mem_shiftMatrixSubmodule R (ZMod 2 × ZMod 2) (1, 0) (0, 0) (1 : R)
  have hy : y ∈ shiftMatrixSubmodule R (ZMod 2 × ZMod 2) (0, 1) := by
    have h01 : ((0, 0) : ZMod 2 × ZMod 2) - (0, 1) = (0, 1) := by decide
    have h := single_mem_shiftMatrixSubmodule R (ZMod 2 × ZMod 2) (0, 0) (0, 1) (1 : R)
    rwa [h01] at h
  refine ⟨hx, hy, fun h ↦ ?_⟩
  have hbr : (zmod2ProdMatrixColorLieAlgebra R).bracket x y = x * y - y * x := by
    rw [zmod2ProdMatrixColorLieAlgebra, ofGradedAlgebra_bracket_of_mem _ _ hx hy,
      colorBracket_eq_commutator CommutationFactor.zmod2Prod_one_zero_zero_one]
  have h0 : (x * y - y * x) (1, 0) (0, 1) = 0 := by rw [← hbr, h]; rfl
  have hxy : x * y = Matrix.single (1, 0) (0, 1) (1 : R) := by simp [x, y]
  have hyx : y * x = 0 := by simp [x, y]
  rw [hxy, hyx, sub_zero, Matrix.single_apply_same] at h0; exact one_ne_zero h0

end Witnesses

end ColorLieAlgebra
