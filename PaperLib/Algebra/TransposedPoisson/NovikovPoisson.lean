module

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.TransposedPoisson.Basic

/-!
# Novikov Algebras, Novikov--Poisson Algebras, and Transposed Poisson Twists

Coordinate-free theory of left Novikov algebras and Novikov--Poisson algebras over a commutative
ring `R`, following X. Xu (1997) and Bai--Bai--Guo--Wu. A left Novikov multiplication
`mul : A →ₗ[R] A →ₗ[R] A` is left-symmetric and right-commutative (`(x · y) · z = (x · z) · y`);
together with a commutative associative product `*` on `A`, it forms a Novikov--Poisson algebra
when `x * (y · z) = (x * y) · z` and `x · (y * z) = (x · y) * z + y * (x · z)`.

## Main declarations

- `LinearMap.IsLeftNovikov`, `LinearMap.isLeftNovikov_def`, `LinearMap.isLeftNovikov_iff`,
  `LinearMap.IsLeftNovikov.isLieAdmissible`
- `LinearMap.IsNovikovPoisson`, `LinearMap.isNovikovPoisson_def`, `LinearMap.isNovikovPoisson_iff`,
  `LinearMap.IsNovikovPoisson.isTransposedPoissonBracket_commBracket`
- `Derivation.novikovMul`, `Derivation.isLeftNovikov_novikovMul`,
  `Derivation.isNovikovPoisson_novikovMul`
- `LinearMap.twistMul`, `LinearMap.IsNovikovPoisson.twistMul_isNovikovPoisson`,
  `LinearMap.IsNovikovPoisson.isTransposedPoissonBracket_twist`
- `Polynomial.isNovikovPoisson_novikovMul_derivative'`
-/

public section

namespace LinearMap

/-! ### 1. Left Novikov bilinear products -/

section LeftNovikov

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- An `R`-bilinear multiplication `mul` is *left Novikov* if it is left-symmetric and
right-commutative: `(x · y) · z = (x · z) · y` for all `x, y, z`. -/
@[expose] def IsLeftNovikov (mul : U →ₗ[R] U →ₗ[R] U) : Prop :=
  mul.IsLeftSymmetric ∧ ∀ x y z : U, mul (mul x y) z = mul (mul x z) y

/-- Definitional unfolding of `LinearMap.IsLeftNovikov`. -/
theorem isLeftNovikov_def (mul : U →ₗ[R] U →ₗ[R] U) :
    mul.IsLeftNovikov =
      (mul.IsLeftSymmetric ∧ ∀ x y z : U, mul (mul x y) z = mul (mul x z) y) := rfl

/-- Characterization of `LinearMap.IsLeftNovikov`. -/
@[simp, grind =] theorem isLeftNovikov_iff {mul : U →ₗ[R] U →ₗ[R] U} :
    mul.IsLeftNovikov ↔ mul.IsLeftSymmetric ∧ ∀ x y z : U, mul (mul x y) z = mul (mul x z) y :=
  Iff.rfl

/-- Every left Novikov product is left-symmetric. -/
theorem IsLeftNovikov.isLeftSymmetric {mul : U →ₗ[R] U →ₗ[R] U} (h : mul.IsLeftNovikov) :
    mul.IsLeftSymmetric := h.1

/-- Right commutativity `(x · y) · z = (x · z) · y` of a left Novikov product. -/
theorem IsLeftNovikov.right_comm {mul : U →ₗ[R] U →ₗ[R] U} (h : mul.IsLeftNovikov) (x y z : U) :
    mul (mul x y) z = mul (mul x z) y := h.2 x y z

/-- Every left Novikov product is Lie-admissible. -/
theorem IsLeftNovikov.isLieAdmissible {mul : U →ₗ[R] U →ₗ[R] U} (h : mul.IsLeftNovikov) :
    mul.IsLieAdmissible := h.1.isLieAdmissible

/-- The zero bilinear map is left Novikov. -/
theorem isLeftNovikov_zero : (0 : U →ₗ[R] U →ₗ[R] U).IsLeftNovikov :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩

end LeftNovikov

/-! ### 2. Novikov--Poisson algebras and left-multiplication twists -/

section NovikovPoisson

variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]

/-- A bilinear product `mul : A →ₗ[R] A →ₗ[R] A` together with the commutative associative product
`*` on `A` forms a *Novikov--Poisson* structure if `mul` is left Novikov and satisfies
`x * (y · z) = (x * y) · z` and `x · (y * z) = (x · y) * z + y * (x · z)`. -/
@[expose] def IsNovikovPoisson (mul : A →ₗ[R] A →ₗ[R] A) : Prop :=
  mul.IsLeftNovikov ∧
    (∀ x y z : A, x * mul y z = mul (x * y) z) ∧
    (∀ x y z : A, mul x (y * z) = mul x y * z + y * mul x z)

/-- Definitional unfolding of `LinearMap.IsNovikovPoisson`. -/
theorem isNovikovPoisson_def (mul : A →ₗ[R] A →ₗ[R] A) :
    mul.IsNovikovPoisson =
      (mul.IsLeftNovikov ∧
        (∀ x y z : A, x * mul y z = mul (x * y) z) ∧
        (∀ x y z : A, mul x (y * z) = mul x y * z + y * mul x z)) := rfl

/-- Characterization of `LinearMap.IsNovikovPoisson`. -/
@[simp, grind =] theorem isNovikovPoisson_iff {mul : A →ₗ[R] A →ₗ[R] A} :
    mul.IsNovikovPoisson ↔
      mul.IsLeftNovikov ∧
        (∀ x y z : A, x * mul y z = mul (x * y) z) ∧
        (∀ x y z : A, mul x (y * z) = mul x y * z + y * mul x z) := Iff.rfl

/-- Underlying left Novikov property of a Novikov--Poisson structure. -/
theorem IsNovikovPoisson.isLeftNovikov {mul : A →ₗ[R] A →ₗ[R] A} (h : mul.IsNovikovPoisson) :
    mul.IsLeftNovikov := h.1

/-- Left-module compatibility `x * (y · z) = (x * y) · z` of a Novikov--Poisson algebra. -/
theorem IsNovikovPoisson.mul_left_compat {mul : A →ₗ[R] A →ₗ[R] A} (h : mul.IsNovikovPoisson)
    (x y z : A) : x * mul y z = mul (x * y) z := h.2.1 x y z

/-- Right-Leibniz compatibility `x · (y * z) = (x · y) * z + y * (x · z)` of a Novikov--Poisson
algebra. -/
theorem IsNovikovPoisson.mul_right_leibniz {mul : A →ₗ[R] A →ₗ[R] A} (h : mul.IsNovikovPoisson)
    (x y z : A) : mul x (y * z) = mul x y * z + y * mul x z := h.2.2 x y z

/-- The zero product on a commutative associative algebra is Novikov--Poisson. -/
theorem isNovikovPoisson_zero : (0 : A →ₗ[R] A →ₗ[R] A).IsNovikovPoisson :=
  ⟨isLeftNovikov_zero, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Twist a bilinear product `mul` by `u : A`: `(twistMul u mul) x y = u * mul x y`. -/
@[expose] def twistMul [SMulCommClass R A A] (u : A) (mul : A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ u * mul x y)
    (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply, mul_add])
    (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply, mul_smul_comm])
    (fun x y₁ y₂ ↦ by simp only [map_add, mul_add])
    (fun r x y ↦ by simp only [map_smul, mul_smul_comm])

/-- Definitional unfolding of `LinearMap.twistMul`. -/
theorem twistMul_def [SMulCommClass R A A] (u : A) (mul : A →ₗ[R] A →ₗ[R] A) :
    twistMul u mul = LinearMap.mk₂ R (fun x y ↦ u * mul x y)
      (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply, mul_add])
      (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply, mul_smul_comm])
      (fun x y₁ y₂ ↦ by simp only [map_add, mul_add])
      (fun r x y ↦ by simp only [map_smul, mul_smul_comm]) := rfl

/-- Evaluation of `LinearMap.twistMul` at `x, y`. -/
@[simp, grind =] theorem twistMul_apply [SMulCommClass R A A] (u : A) (mul : A →ₗ[R] A →ₗ[R] A)
    (x y : A) : twistMul u mul x y = u * mul x y := rfl

/-- The commutator bracket of `twistMul u mul` equals `rescaleBracket u (commBracket mul)`. -/
theorem commBracket_twistMul [SMulCommClass R A A] (u : A) (mul : A →ₗ[R] A →ₗ[R] A) :
    commBracket (twistMul u mul) = rescaleBracket u (commBracket mul) := by
  ext x y; simp only [commBracket_apply, twistMul_apply, rescaleBracket_apply, mul_sub]

private lemma novikovPoisson_mul_swap {mul : A →ₗ[R] A →ₗ[R] A} (h : mul.IsNovikovPoisson)
    (x y z : A) : mul x z * y = mul y z * x := by
  calc mul x z * y = y * mul x z := mul_comm _ _
    _ = mul (y * x) z := h.mul_left_compat y x z
    _ = mul (x * y) z := by rw [mul_comm y x]
    _ = x * mul y z := (h.mul_left_compat x y z).symm
    _ = mul y z * x := mul_comm _ _

/-- Twisting the Novikov product of a Novikov--Poisson algebra by any `u : A` via
`a ·_u b = u * (a · b)` preserves the Novikov--Poisson structure (Xu; Bai--Bai--Guo--Wu). -/
theorem IsNovikovPoisson.twistMul_isNovikovPoisson [SMulCommClass R A A]
    {mul : A →ₗ[R] A →ₗ[R] A} (h : mul.IsNovikovPoisson) (u : A) :
    (twistMul u mul).IsNovikovPoisson := by
  refine ⟨⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · have hswap : mul a u * mul b c = mul b u * mul a c := by
      calc mul a u * mul b c = mul b c * mul a u := mul_comm _ _
        _ = mul (mul b c * a) u := h.mul_left_compat (mul b c) a u
        _ = mul (a * mul b c) u := by rw [mul_comm (mul b c) a]
        _ = mul (mul (a * b) c) u := by rw [h.mul_left_compat a b c]
        _ = mul (mul (a * b) u) c := h.isLeftNovikov.right_comm (a * b) c u
        _ = mul (a * mul b u) c := by rw [← h.mul_left_compat a b u]
        _ = mul (mul b u * a) c := by rw [mul_comm a (mul b u)]
        _ = mul b u * mul a c := (h.mul_left_compat (mul b u) a c).symm
    have hass0 := h.isLeftNovikov.isLeftSymmetric a b c
    simp only [mulAssociator_apply] at hass0
    have hass : u * u * mul (mul a b) c - u * u * mul a (mul b c) =
        u * u * mul (mul b a) c - u * u * mul b (mul a c) := by
      rw [← mul_sub, ← mul_sub, hass0]
    simp only [mulAssociator_apply, twistMul_apply]
    rw [← h.mul_left_compat u (mul a b) c, ← h.mul_left_compat u (mul b a) c,
      h.mul_right_leibniz a u (mul b c), h.mul_right_leibniz b u (mul a c),
      mul_add, mul_add, hswap, ← mul_assoc u u, ← mul_assoc u u, ← mul_assoc u u,
      ← mul_assoc u u]
    calc u * u * mul (mul a b) c - (u * (mul b u * mul a c) + u * u * mul a (mul b c))
        = (u * u * mul (mul a b) c - u * u * mul a (mul b c)) - u * (mul b u * mul a c) := by abel
      _ = (u * u * mul (mul b a) c - u * u * mul b (mul a c)) - u * (mul b u * mul a c) := by
          rw [hass]
      _ = u * u * mul (mul b a) c - (u * (mul b u * mul a c) + u * u * mul b (mul a c)) := by abel
  · simp only [twistMul_apply]
    rw [← h.mul_left_compat u (mul a b) c, ← h.mul_left_compat u (mul a c) b,
      h.isLeftNovikov.right_comm a b c]
  · simp only [twistMul_apply]
    calc a * (u * mul b c) = u * (a * mul b c) := mul_left_comm a u (mul b c)
      _ = u * mul (a * b) c := by rw [h.mul_left_compat a b c]
  · simp only [twistMul_apply]
    rw [h.mul_right_leibniz a b c, mul_add, mul_assoc u (mul a b) c, mul_left_comm u b (mul a c)]

/-- The commutator bracket `[x, y] = x · y - y · x` of any Novikov--Poisson algebra is a
transposed Poisson bracket with respect to `*` (Xu; Bai--Bai--Guo--Wu). -/
theorem IsNovikovPoisson.isTransposedPoissonBracket_commBracket {mul : A →ₗ[R] A →ₗ[R] A}
    (h : mul.IsNovikovPoisson) : (commBracket mul).IsTransposedPoissonBracket := by
  refine ⟨⟨fun x ↦ commBracket_self mul x, h.isLeftNovikov.isLieAdmissible⟩, fun x y z ↦ ?_⟩
  simp only [commBracket_apply]
  rw [← h.mul_left_compat z x y, ← h.mul_left_compat z y x, h.mul_right_leibniz y z x,
    h.mul_right_leibniz x z y, novikovPoisson_mul_swap h x y z, two_nsmul, mul_sub]
  abel

/-- For any Novikov--Poisson algebra `(A, *, mul)` and any `u, v : A`, the doubly twisted bracket
`[x, y]_u = u * (x · y - y · x)` is a transposed Poisson bracket with respect to the twisted
commutative associative product `x *_v y = v * (x * y)` (Bai--Bai--Guo--Wu). -/
theorem IsNovikovPoisson.isTransposedPoissonBracket_twist [SMulCommClass R A A]
    {mul : A →ₗ[R] A →ₗ[R] A} (h : mul.IsNovikovPoisson) (u v : A) :
    (∀ x : A, commBracket (twistMul u mul) x x = 0) ∧
      (∀ x y z : A,
        commBracket (twistMul u mul) x (commBracket (twistMul u mul) y z) +
          commBracket (twistMul u mul) y (commBracket (twistMul u mul) z x) +
          commBracket (twistMul u mul) z (commBracket (twistMul u mul) x y) = 0) ∧
      ∀ x y z : A,
        (2 : ℕ) • (v * (z * commBracket (twistMul u mul) x y)) =
          commBracket (twistMul u mul) (v * (z * x)) y +
            commBracket (twistMul u mul) x (v * (z * y)) := by
  have hu := (h.twistMul_isNovikovPoisson u).isTransposedPoissonBracket_commBracket
  refine ⟨fun x ↦ hu.apply_self x, fun x y z ↦ hu.jacobi x y z, fun x y z ↦ ?_⟩
  have htl := hu.transposedLeibniz x y z
  calc (2 : ℕ) • (v * (z * commBracket (twistMul u mul) x y))
      = v * ((2 : ℕ) • (z * commBracket (twistMul u mul) x y)) := by
          rw [two_nsmul, two_nsmul, mul_add]
    _ = v * (commBracket (twistMul u mul) (z * x) y + commBracket (twistMul u mul) x (z * y)) := by
          rw [htl]
    _ = commBracket (twistMul u mul) (v * (z * x)) y +
          commBracket (twistMul u mul) x (v * (z * y)) := by
          simp only [commBracket_apply, twistMul_apply, mul_add, mul_sub]
          rw [mul_left_comm v u (mul (z * x) y), mul_left_comm v u (mul y (z * x)),
            mul_left_comm v u (mul x (z * y)), mul_left_comm v u (mul (z * y) x),
            ← h.mul_left_compat v (z * x) y, ← h.mul_left_compat v (z * y) x,
            h.mul_right_leibniz y v (z * x), h.mul_right_leibniz x v (z * y),
            mul_left_comm (mul x v) z y, mul_left_comm (mul y v) z x,
            novikovPoisson_mul_swap h x y v,
            mul_add u, mul_add u]
          abel

end NovikovPoisson

end LinearMap

/-! ### 3. Novikov--Poisson structure induced by a derivation -/

namespace Derivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The left Novikov multiplication `a · b = a * D b` induced by a derivation `D : Derivation R A A`
on a commutative associative algebra `A` (Xu 1997). -/
@[expose] def novikovMul (D : Derivation R A A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.wronskianPreLie D.toLinearMap

/-- Definitional unfolding of `Derivation.novikovMul`. -/
theorem novikovMul_def (D : Derivation R A A) :
    D.novikovMul = LinearMap.wronskianPreLie D.toLinearMap := rfl

/-- Evaluation of `Derivation.novikovMul` at `a, b`. -/
@[simp, grind =] theorem novikovMul_apply (D : Derivation R A A) (a b : A) :
    D.novikovMul a b = a * D b := rfl

/-- The commutator bracket of `D.novikovMul` is `D.transposedBracket`. -/
theorem commBracket_novikovMul (D : Derivation R A A) :
    LinearMap.commBracket D.novikovMul = D.transposedBracket :=
  D.commBracket_transposedPreLie

/-- For any derivation `D` on a commutative associative algebra `A`, `D.novikovMul` is a left
Novikov product. -/
theorem isLeftNovikov_novikovMul (D : Derivation R A A) : D.novikovMul.IsLeftNovikov :=
  ⟨D.isPreLieCom_transposedPreLie.1, fun a b c ↦ by simp only [novikovMul_apply]; ring⟩

/-- For any derivation `D` on a commutative associative algebra `A`, `(A, *, D.novikovMul)` is a
Novikov--Poisson algebra (Xu 1997). -/
theorem isNovikovPoisson_novikovMul (D : Derivation R A A) : D.novikovMul.IsNovikovPoisson := by
  refine ⟨D.isLeftNovikov_novikovMul, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · simp only [novikovMul_apply]; ring
  · simp only [novikovMul_apply, Derivation.leibniz]; ring

end Derivation

namespace Polynomial

/-- The standard polynomial algebra `R[X]` with `x · y = x * y'` is a non-trivial
Novikov--Poisson algebra over any commutative ring `R`. -/
theorem isNovikovPoisson_novikovMul_derivative' (R : Type*) [CommRing R] :
    (Polynomial.derivative' (R := R)).novikovMul.IsNovikovPoisson :=
  (Polynomial.derivative' (R := R)).isNovikovPoisson_novikovMul

end Polynomial
