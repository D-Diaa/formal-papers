module

public import PaperLib.Algebra.NonAssociative.ColorHomAlgebra.Basic

import Mathlib.Tactic.Abel

/-!
# Transposed Hom-Poisson and Hom-Poisson Color Hom-Algebras

This module develops transposed Hom-Poisson color Hom-algebras and Hom-Poisson color
Hom-algebras over a commutative ring $R$, graded by an abelian group $\Gamma$ with respect to
a commutation factor $\varepsilon : \Gamma \times \Gamma \to R^{\times}$:

1. **Core structures**:
   - `PaperLib.ColorHom.TransposedHomPoisson`: an $\varepsilon$-commutative Hom-associative color
     algebra coupled with a Hom-Lie color algebra sharing the twist $\alpha$ and satisfying the
     transposed Hom-$\varepsilon$-Leibniz identity
     $2\alpha(z) \cdot [x, y] = [z \cdot x, \alpha(y)] + \varepsilon(z, x)[\alpha(x), z \cdot y]$.
   - `PaperLib.ColorHom.HomPoisson`: an $\varepsilon$-commutative Hom-associative color algebra
     coupled with a Hom-Lie color algebra sharing $\alpha$ and satisfying the
     Hom-$\varepsilon$-Leibniz identity
     $[\alpha(x), y \cdot z] = \varepsilon(x, y)\alpha(y) \cdot [x, z] +
     \varepsilon(x + y, z)\alpha(z) \cdot [x, y]$.
2. **Projections and multiplicativity**:
   - `PaperLib.ColorHom.TransposedHomPoisson.toCommHomAssociative`, `toHomLie`,
     `IsMultiplicative`, `isMultiplicative_def`, and `@[simp]` projection lemmas.
   - `PaperLib.ColorHom.HomPoisson.toCommHomAssociative`, `toHomLie`, `IsMultiplicative`,
     `isMultiplicative_def`, and `@[simp]` projection lemmas.
3. **Equivalent Leibniz formulation**:
   - `PaperLib.ColorHom.HomPoisson.leibniz_left` and
     `PaperLib.ColorHom.homPoisson_leibniz_of_leibniz_left`: equivalence between the left-hand
     and right-hand Hom-$\varepsilon$-Leibniz identities.

## Main declarations

- `PaperLib.ColorHom.TransposedHomPoisson`, `PaperLib.ColorHom.HomPoisson`.
- `PaperLib.ColorHom.TransposedHomPoisson.toCommHomAssociative`,
  `PaperLib.ColorHom.TransposedHomPoisson.toHomLie`,
  `PaperLib.ColorHom.TransposedHomPoisson.IsMultiplicative`,
  `PaperLib.ColorHom.TransposedHomPoisson.isMultiplicative_def`.
- `PaperLib.ColorHom.HomPoisson.toCommHomAssociative`,
  `PaperLib.ColorHom.HomPoisson.toHomLie`,
  `PaperLib.ColorHom.HomPoisson.IsMultiplicative`,
  `PaperLib.ColorHom.HomPoisson.isMultiplicative_def`.
- `PaperLib.ColorHom.HomPoisson.leibniz_left`,
  `PaperLib.ColorHom.homPoisson_leibniz_of_leibniz_left`.
-/

public section

namespace PaperLib.ColorHom

/-! ### 1. Transposed Hom-Poisson and Hom-Poisson color Hom-algebras -/

section CoreDefs

variable (R Γ A : Type*) [CommRing R] [AddCommGroup Γ] [AddCommGroup A] [Module R A]
variable (𝒜 : Γ → Submodule R A) (ε : Γ → Γ → Rˣ)

/-- A transposed Hom-Poisson color Hom-algebra `(A, ·, [·, ·], ε, α)` combines an
`ε`-commutative Hom-associative algebra `(A, ·)` and a Hom-Lie algebra `(A, [·, ·])` sharing
`α` and satisfying the transposed Hom-`ε`-Leibniz identity
`2 α(z) · [x, y] = [z · x, α(y)] + ε(z, x) [α(x), z · y]`. -/
@[ext]
structure TransposedHomPoisson where
  /-- The `ε`-commutative Hom-associative multiplication `·`. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- The Hom-Lie bracket `[·, ·]`. -/
  bracket : A →ₗ[R] A →ₗ[R] A
  /-- The shared even linear twisting map `α`. -/
  twist : Module.End R A
  /-- Evenness of `mul`. -/
  mul_even : IsEvenBilinearMap 𝒜 𝒜 𝒜 mul
  /-- Evenness of `bracket`. -/
  bracket_even : IsEvenBilinearMap 𝒜 𝒜 𝒜 bracket
  /-- Evenness of `twist`. -/
  twist_even : IsEvenLinearMap 𝒜 𝒜 twist
  /-- Hom-associativity of `mul`. -/
  hom_assoc : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    mul (twist x) (mul y z) = mul (mul x y) (twist z)
  /-- `ε`-commutativity of `mul`. -/
  mul_comm : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → mul x y = ε i j • mul y x
  /-- `ε`-skew-symmetry of `bracket`. -/
  bracket_skew : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
    bracket x y = -(ε i j • bracket y x)
  /-- Cyclic `ε`-Hom-Jacobi identity for `bracket`. -/
  hom_jacobi : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    ε k i • bracket (twist x) (bracket y z) +
      ε i j • bracket (twist y) (bracket z x) +
      ε j k • bracket (twist z) (bracket x y) = 0
  /-- Transposed Hom-`ε`-Leibniz identity:
  `(2 : R) • (α(z) · [x, y]) = [z · x, α(y)] + ε(z, x) • [α(x), z · y]`. -/
  transposed_leibniz : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    (2 : R) • mul (twist z) (bracket x y) =
      bracket (mul z x) (twist y) + ε k i • bracket (twist x) (mul z y)

/-- A Hom-Poisson color Hom-algebra `(A, ·, [·, ·], ε, α)` combines an `ε`-commutative
Hom-associative product `·` and a Hom-Lie bracket `[·, ·]` sharing `α` and satisfying the
Hom-`ε`-Leibniz identity
`[α x, y · z] = ε(x, y) α(y) · [x, z] + ε(x + y, z) α(z) · [x, y]`. -/
@[ext]
structure HomPoisson where
  /-- The `ε`-commutative Hom-associative multiplication `·`. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- The Hom-Lie bracket `[·, ·]`. -/
  bracket : A →ₗ[R] A →ₗ[R] A
  /-- The shared even linear twisting map `α`. -/
  twist : Module.End R A
  /-- Evenness of `mul`. -/
  mul_even : IsEvenBilinearMap 𝒜 𝒜 𝒜 mul
  /-- Evenness of `bracket`. -/
  bracket_even : IsEvenBilinearMap 𝒜 𝒜 𝒜 bracket
  /-- Evenness of `twist`. -/
  twist_even : IsEvenLinearMap 𝒜 𝒜 twist
  /-- Hom-associativity of `mul`. -/
  hom_assoc : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    mul (twist x) (mul y z) = mul (mul x y) (twist z)
  /-- `ε`-commutativity of `mul`. -/
  mul_comm : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → mul x y = ε i j • mul y x
  /-- `ε`-skew-symmetry of `bracket`. -/
  bracket_skew : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
    bracket x y = -(ε i j • bracket y x)
  /-- Cyclic `ε`-Hom-Jacobi identity for `bracket`. -/
  hom_jacobi : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    ε k i • bracket (twist x) (bracket y z) +
      ε i j • bracket (twist y) (bracket z x) +
      ε j k • bracket (twist z) (bracket x y) = 0
  /-- Hom-`ε`-Leibniz identity:
  `[α(x), y · z] = ε(x, y) α(y) · [x, z] + ε(x + y, z) α(z) · [x, y]`. -/
  leibniz : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
    bracket (twist x) (mul y z) =
      ε i j • mul (twist y) (bracket x z) + ε (i + j) k • mul (twist z) (bracket x y)

end CoreDefs

/-! ### 2. Projections and multiplicativity predicates -/

section Projections

variable {R Γ A : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup A] [Module R A]
variable {𝒜 : Γ → Submodule R A} {ε : Γ → Γ → Rˣ}

/-- View a transposed Hom-Poisson color algebra as an `ε`-commutative Hom-associative
algebra. -/
def TransposedHomPoisson.toCommHomAssociative
    (T : TransposedHomPoisson R Γ A 𝒜 ε) : CommHomAssociative R Γ A 𝒜 ε where
  mul := T.mul
  twist := T.twist
  mul_even := T.mul_even
  twist_even := T.twist_even
  hom_assoc := T.hom_assoc
  mul_comm := T.mul_comm

/-- Multiplication in `T.toCommHomAssociative` coincides with `T.mul`. -/
@[simp]
theorem TransposedHomPoisson.toCommHomAssociative_mul
    (T : TransposedHomPoisson R Γ A 𝒜 ε) :
    T.toCommHomAssociative.mul = T.mul := by rfl

/-- Twisting map of `T.toCommHomAssociative` coincides with `T.twist`. -/
@[simp]
theorem TransposedHomPoisson.toCommHomAssociative_twist
    (T : TransposedHomPoisson R Γ A 𝒜 ε) :
    T.toCommHomAssociative.twist = T.twist := by rfl

/-- View a transposed Hom-Poisson color algebra as a Hom-Lie color algebra. -/
def TransposedHomPoisson.toHomLie
    (T : TransposedHomPoisson R Γ A 𝒜 ε) : HomLie R Γ A 𝒜 ε where
  bracket := T.bracket
  twist := T.twist
  bracket_even := T.bracket_even
  twist_even := T.twist_even
  bracket_skew := T.bracket_skew
  hom_jacobi := T.hom_jacobi

/-- Bracket in `T.toHomLie` coincides with `T.bracket`. -/
@[simp]
theorem TransposedHomPoisson.toHomLie_bracket
    (T : TransposedHomPoisson R Γ A 𝒜 ε) :
    T.toHomLie.bracket = T.bracket := by rfl

/-- Twisting map of `T.toHomLie` coincides with `T.twist`. -/
@[simp]
theorem TransposedHomPoisson.toHomLie_twist
    (T : TransposedHomPoisson R Γ A 𝒜 ε) :
    T.toHomLie.twist = T.twist := by rfl

/-- Multiplicativity of a transposed Hom-Poisson color Hom-algebra. -/
@[expose]
def TransposedHomPoisson.IsMultiplicative (T : TransposedHomPoisson R Γ A 𝒜 ε) : Prop :=
  (∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
      T.twist (T.mul x y) = T.mul (T.twist x) (T.twist y)) ∧
    (∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
      T.twist (T.bracket x y) = T.bracket (T.twist x) (T.twist y))

/-- Definitional unfolding of `TransposedHomPoisson.IsMultiplicative`. -/
theorem TransposedHomPoisson.isMultiplicative_def (T : TransposedHomPoisson R Γ A 𝒜 ε) :
    T.IsMultiplicative =
      ((∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
          T.twist (T.mul x y) = T.mul (T.twist x) (T.twist y)) ∧
        (∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
          T.twist (T.bracket x y) = T.bracket (T.twist x) (T.twist y))) := rfl

/-- View a Hom-Poisson color algebra as an `ε`-commutative Hom-associative algebra. -/
def HomPoisson.toCommHomAssociative
    (P : HomPoisson R Γ A 𝒜 ε) : CommHomAssociative R Γ A 𝒜 ε where
  mul := P.mul
  twist := P.twist
  mul_even := P.mul_even
  twist_even := P.twist_even
  hom_assoc := P.hom_assoc
  mul_comm := P.mul_comm

/-- Multiplication in `P.toCommHomAssociative` coincides with `P.mul`. -/
@[simp]
theorem HomPoisson.toCommHomAssociative_mul
    (P : HomPoisson R Γ A 𝒜 ε) :
    P.toCommHomAssociative.mul = P.mul := by rfl

/-- Twisting map of `P.toCommHomAssociative` coincides with `P.twist`. -/
@[simp]
theorem HomPoisson.toCommHomAssociative_twist
    (P : HomPoisson R Γ A 𝒜 ε) :
    P.toCommHomAssociative.twist = P.twist := by rfl

/-- View a Hom-Poisson color algebra as a Hom-Lie color algebra. -/
def HomPoisson.toHomLie
    (P : HomPoisson R Γ A 𝒜 ε) : HomLie R Γ A 𝒜 ε where
  bracket := P.bracket
  twist := P.twist
  bracket_even := P.bracket_even
  twist_even := P.twist_even
  bracket_skew := P.bracket_skew
  hom_jacobi := P.hom_jacobi

/-- Bracket in `P.toHomLie` coincides with `P.bracket`. -/
@[simp]
theorem HomPoisson.toHomLie_bracket
    (P : HomPoisson R Γ A 𝒜 ε) :
    P.toHomLie.bracket = P.bracket := by rfl

/-- Twisting map of `P.toHomLie` coincides with `P.twist`. -/
@[simp]
theorem HomPoisson.toHomLie_twist
    (P : HomPoisson R Γ A 𝒜 ε) :
    P.toHomLie.twist = P.twist := by rfl

/-- Multiplicativity of a Hom-Poisson color Hom-algebra. -/
@[expose]
def HomPoisson.IsMultiplicative (P : HomPoisson R Γ A 𝒜 ε) : Prop :=
  (∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
      P.twist (P.mul x y) = P.mul (P.twist x) (P.twist y)) ∧
    (∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
      P.twist (P.bracket x y) = P.bracket (P.twist x) (P.twist y))

/-- Definitional unfolding of `HomPoisson.IsMultiplicative`. -/
theorem HomPoisson.isMultiplicative_def (P : HomPoisson R Γ A 𝒜 ε) :
    P.IsMultiplicative =
      ((∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
          P.twist (P.mul x y) = P.mul (P.twist x) (P.twist y)) ∧
        (∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j →
          P.twist (P.bracket x y) = P.bracket (P.twist x) (P.twist y))) := rfl

end Projections

/-! ### 3. Equivalence of left-hand and right-hand Hom-Leibniz identities -/

section Leibniz

variable {R Γ A : Type*} [CommRing R] [AddCommGroup Γ] [AddCommGroup A] [Module R A]
variable {𝒜 : Γ → Submodule R A} {ε : Γ → Γ → Rˣ}

/-- Equivalent right-hand Leibniz formulation for a Hom-Poisson color Hom-algebra:
`[x · y, α(z)] = ε(y, z) [x, z] · α(y) + α(x) · [y, z]`. -/
theorem HomPoisson.leibniz_left [IsSkewInvolutiveBicharacter ε]
    (P : HomPoisson R Γ A 𝒜 ε) {i j k : Γ} {x y z : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hz : z ∈ 𝒜 k) :
    P.bracket (P.mul x y) (P.twist z) =
      ε j k • P.mul (P.bracket x z) (P.twist y) + P.mul (P.twist x) (P.bracket y z) := by
  have h1 : P.bracket (P.mul x y) (P.twist z) =
      -(ε (i + j) k • P.bracket (P.twist z) (P.mul x y)) :=
    P.bracket_skew (P.mul_even hx hy) (P.twist_even hz)
  have h2 : P.bracket (P.twist z) (P.mul x y) =
      ε k i • P.mul (P.twist x) (P.bracket z y) +
        ε (k + i) j • P.mul (P.twist y) (P.bracket z x) :=
    P.leibniz hz hx hy
  have hmy : P.mul (P.twist y) (P.bracket z x) =
      ε j (k + i) • P.mul (P.bracket z x) (P.twist y) :=
    P.mul_comm (P.twist_even hy) (P.bracket_even hz hx)
  have hzy : P.bracket z y = -(ε k j • P.bracket y z) := P.bracket_skew hz hy
  have hzx : P.bracket z x = -(ε k i • P.bracket x z) := P.bracket_skew hz hx
  rw [h1, h2, hmy, hzy, hzx]
  simp only [map_neg, LinearMap.neg_apply, LinearMap.map_smul_of_tower,
    LinearMap.smul_apply, smul_add, smul_neg, neg_add, neg_neg, smul_smul]
  have c1 : ε (i + j) k * (ε k i * ε k j) = 1 := by
    simp only [eps_add_left ε]
    calc
      _ = (ε i k * ε k i) * (ε j k * ε k j) := by ac_rfl
      _ = 1 * 1 := by rw [eps_mul_swap, eps_mul_swap]
      _ = 1 := mul_one 1
  have c2 : ε (i + j) k * (ε (k + i) j * (ε j (k + i) * ε k i)) = ε j k := by
    simp only [eps_add_left ε, eps_add_right ε]
    calc
      _ = (ε i k * ε k i) * (ε j k * ε k j) * (ε i j * ε j i) * ε j k := by ac_rfl
      _ = 1 * 1 * 1 * ε j k := by rw [eps_mul_swap, eps_mul_swap, eps_mul_swap]
      _ = ε j k := by rw [one_mul, one_mul, one_mul]
  rw [c1, one_smul, c2, add_comm]

/-- Converse direction: if the right-hand Leibniz identity holds for a Hom-Lie color algebra
coupled with an `ε`-commutative Hom-associative algebra sharing `twist`, then the left-hand
Hom-`ε`-Leibniz identity holds. -/
theorem homPoisson_leibniz_of_leibniz_left [IsSkewInvolutiveBicharacter ε]
    {mul br : A →ₗ[R] A →ₗ[R] A} {tw : Module.End R A}
    (hmul_even : IsEvenBilinearMap 𝒜 𝒜 𝒜 mul)
    (hbr_even : IsEvenBilinearMap 𝒜 𝒜 𝒜 br)
    (htw_even : IsEvenLinearMap 𝒜 𝒜 tw)
    (hmul_comm : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → mul x y = ε i j • mul y x)
    (hbr_skew : ∀ ⦃i j : Γ⦄ ⦃x y : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → br x y = -(ε i j • br y x))
    (hright : ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
      br (mul x y) (tw z) = ε j k • mul (br x z) (tw y) + mul (tw x) (br y z)) :
    ∀ ⦃i j k : Γ⦄ ⦃x y z : A⦄, x ∈ 𝒜 i → y ∈ 𝒜 j → z ∈ 𝒜 k →
      br (tw x) (mul y z) =
        ε i j • mul (tw y) (br x z) + ε (i + j) k • mul (tw z) (br x y) := by
  intro i j k x y z hx hy hz
  have h1 : br (tw x) (mul y z) = -(ε i (j + k) • br (mul y z) (tw x)) :=
    hbr_skew (htw_even hx) (hmul_even hy hz)
  have h2 := hright hy hz hx
  have hmy : mul (br y x) (tw z) = ε (j + i) k • mul (tw z) (br y x) :=
    hmul_comm (hbr_even hy hx) (htw_even hz)
  have hb_yx : br y x = -(ε j i • br x y) := hbr_skew hy hx
  have hb_zx : br z x = -(ε k i • br x z) := hbr_skew hz hx
  rw [h1, h2, hmy, hb_yx, hb_zx]
  simp only [map_neg, LinearMap.map_smul_of_tower, smul_add, smul_neg, neg_add, neg_neg,
    smul_smul]
  have coeff1 : ε i (j + k) * (ε k i * (ε (j + i) k * ε j i)) = ε (i + j) k := by
    simp only [eps_add_left ε, eps_add_right ε]
    calc
      _ = (ε i j * ε j i) * (ε i k * ε k i) * (ε i k * ε j k) := by ac_rfl
      _ = 1 * 1 * (ε i k * ε j k) := by rw [eps_mul_swap, eps_mul_swap]
      _ = ε i k * ε j k := by rw [one_mul, one_mul]
  have coeff2 : ε i (j + k) * ε k i = ε i j := by
    simp only [eps_add_right ε]
    calc
      _ = ε i j * (ε i k * ε k i) := by ac_rfl
      _ = ε i j * 1 := by rw [eps_mul_swap]
      _ = ε i j := mul_one _
  rw [coeff1, coeff2, add_comm]

end Leibniz

end PaperLib.ColorHom
