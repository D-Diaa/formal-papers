module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Matrix Algebras, Reducibility Ideals, and Ribet-Style Extension Lattices

Develops two-block generalized matrix algebras (GMAs) of arbitrary block ranks $(d_1, d_2)$ over a
commutative ring $A$, total reducibility ideals, polarized conjugate-self-dual anti-involutions,
and the Bellaiche-Chenevier Ribet-style extension lattice construction in group cohomology and
local unramified Selmer subspaces, following J. Bellaiche and G. Chenevier (2009, *Asterisque*
324, Chapters 1 and 7-9, Theorem 1.5.5, Proposition 1.5.9) and J. Bellaiche and G. Chenevier
(2011, *Compos. Math.* 147, 1337-1352), together with three closed non-scalar ground realizations
in block types $(2, 2)$, $(2, 3)$, and $(3, 2)$ and three sharpness counterexamples.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.GmaReducibExtens
section GmaStructure
/-- An element of a two-block generalized matrix algebra of block sizes `(d₁, d₂)` over `A`. -/
structure GmaElem (d₁ d₂ : ℕ) (A B₀ C₀ : Type*) where
  /-- Upper-left `d₁ × d₁` diagonal block with entries in `A`. -/
  ul : Matrix (Fin d₁) (Fin d₁) A
  /-- Upper-right `d₁ × d₂` off-diagonal block with entries in `B₀`. -/
  ur : Matrix (Fin d₁) (Fin d₂) B₀
  /-- Lower-left `d₂ × d₁` off-diagonal block with entries in `C₀`. -/
  ll : Matrix (Fin d₂) (Fin d₁) C₀
  /-- Lower-right `d₂ × d₂` diagonal block with entries in `A`. -/
  lr : Matrix (Fin d₂) (Fin d₂) A

/-- Componentwise extensionality for `GmaElem`. -/
theorem gmaElem_ext {d₁ d₂ : ℕ} {A B₀ C₀ : Type*} {x y : GmaElem d₁ d₂ A B₀ C₀}
    (h₁ : x.ul = y.ul) (h₂ : x.ur = y.ur) (h₃ : x.ll = y.ll) (h₄ : x.lr = y.lr) : x = y := by
  rcases x with ⟨_, _, _, _⟩
  rcases y with ⟨_, _, _, _⟩
  simp only at h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

/-- Componentwise additive commutative group structure on `GmaElem`. -/
scoped instance instAddCommGroupGmaElem {d₁ d₂ : ℕ} {A B₀ C₀ : Type*}
    [AddCommGroup A] [AddCommGroup B₀] [AddCommGroup C₀] :
    AddCommGroup (GmaElem d₁ d₂ A B₀ C₀) :=
  { zero := ⟨0, 0, 0, 0⟩, add := fun x y => ⟨x.ul + y.ul, x.ur + y.ur, x.ll + y.ll, x.lr + y.lr⟩,
    neg := fun x => ⟨-x.ul, -x.ur, -x.ll, -x.lr⟩,
    sub := fun x y => ⟨x.ul - y.ul, x.ur - y.ur, x.ll - y.ll, x.lr - y.lr⟩,
    nsmul := fun n x => ⟨n • x.ul, n • x.ur, n • x.ll, n • x.lr⟩,
    zsmul := fun n x => ⟨n • x.ul, n • x.ur, n • x.ll, n • x.lr⟩,
    add_assoc := fun x y z => gmaElem_ext (add_assoc x.ul y.ul z.ul) (add_assoc x.ur y.ur z.ur)
      (add_assoc x.ll y.ll z.ll) (add_assoc x.lr y.lr z.lr),
    zero_add := fun x => gmaElem_ext (zero_add x.ul) (zero_add x.ur) (zero_add x.ll)
      (zero_add x.lr),
    add_zero := fun x => gmaElem_ext (add_zero x.ul) (add_zero x.ur) (add_zero x.ll)
      (add_zero x.lr),
    neg_add_cancel := fun x => gmaElem_ext (neg_add_cancel x.ul) (neg_add_cancel x.ur)
      (neg_add_cancel x.ll) (neg_add_cancel x.lr),
    add_comm := fun x y => gmaElem_ext (add_comm x.ul y.ul) (add_comm x.ur y.ur)
      (add_comm x.ll y.ll) (add_comm x.lr y.lr),
    sub_eq_add_neg := fun x y => gmaElem_ext (sub_eq_add_neg x.ul y.ul) (sub_eq_add_neg x.ur y.ur)
      (sub_eq_add_neg x.ll y.ll) (sub_eq_add_neg x.lr y.lr),
    nsmul_zero := fun x => gmaElem_ext (zero_smul ℕ x.ul) (zero_smul ℕ x.ur)
      (zero_smul ℕ x.ll) (zero_smul ℕ x.lr),
    nsmul_succ := fun n x => gmaElem_ext (succ_nsmul x.ul n) (succ_nsmul x.ur n)
      (succ_nsmul x.ll n) (succ_nsmul x.lr n),
    zsmul_zero' := fun x => gmaElem_ext (zero_smul ℤ x.ul) (zero_smul ℤ x.ur)
      (zero_smul ℤ x.ll) (zero_smul ℤ x.lr),
    zsmul_succ' := fun n x => gmaElem_ext (SubNegMonoid.zsmul_succ' n x.ul)
      (SubNegMonoid.zsmul_succ' n x.ur) (SubNegMonoid.zsmul_succ' n x.ll)
      (SubNegMonoid.zsmul_succ' n x.lr),
    zsmul_neg' := fun n x => gmaElem_ext (SubNegMonoid.zsmul_neg' n x.ul)
      (SubNegMonoid.zsmul_neg' n x.ur) (SubNegMonoid.zsmul_neg' n x.ll)
      (SubNegMonoid.zsmul_neg' n x.lr) }
variable {d₁ d₂ : ℕ} {A B₀ C₀ : Type*} [CommRing A] [AddCommGroup B₀] [Module A B₀]
  [AddCommGroup C₀] [Module A C₀]

/-- Componentwise `A`-module structure on `GmaElem`. -/
scoped instance instModuleGmaElem : Module A (GmaElem d₁ d₂ A B₀ C₀) :=
  { smul := fun r x => ⟨r • x.ul, r • x.ur, r • x.ll, r • x.lr⟩,
    one_smul := fun _ => gmaElem_ext (one_smul _ _) (one_smul _ _) (one_smul _ _) (one_smul _ _),
    mul_smul := fun r s x => gmaElem_ext (mul_smul r s x.ul) (mul_smul r s x.ur)
      (mul_smul r s x.ll) (mul_smul r s x.lr),
    smul_zero := fun r => gmaElem_ext (smul_zero r) (smul_zero r) (smul_zero r) (smul_zero r),
    smul_add := fun r x y => gmaElem_ext (smul_add r x.ul y.ul) (smul_add r x.ur y.ur)
      (smul_add r x.ll y.ll) (smul_add r x.lr y.lr),
    add_smul := fun r s x => gmaElem_ext (add_smul r s x.ul) (add_smul r s x.ur)
      (add_smul r s x.ll) (add_smul r s x.lr),
    zero_smul := fun _ => gmaElem_ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)
      (zero_smul _ _) }

/-- Diagonal block projections of `0`, addition, and scalar multiplication on `GmaElem`. -/
@[scoped simp]
theorem gmaElem_linear_blocks (r : A) (x y : GmaElem d₁ d₂ A B₀ C₀) :
    (0 : GmaElem d₁ d₂ A B₀ C₀).ul = 0 ∧ (0 : GmaElem d₁ d₂ A B₀ C₀).lr = 0 ∧
    (r • x + y).ul = r • x.ul + y.ul ∧ (r • x + y).lr = r • x.lr + y.lr := ⟨rfl, rfl, rfl, rfl⟩

/-- Upper-left `d₁ × d₁` contraction matrix along `φ : B₀ →ₗ[A] C₀ →ₗ[A] A`. -/
def pairUL (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (b : Matrix (Fin d₁) (Fin d₂) B₀)
    (c : Matrix (Fin d₂) (Fin d₁) C₀) : Matrix (Fin d₁) (Fin d₁) A :=
  Matrix.of fun i k => ∑ j : Fin d₂, φ (b i j) (c j k)

/-- Lower-right `d₂ × d₂` contraction matrix along `φ : B₀ →ₗ[A] C₀ →ₗ[A] A`. -/
def pairLR (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (c : Matrix (Fin d₂) (Fin d₁) C₀)
    (b : Matrix (Fin d₁) (Fin d₂) B₀) : Matrix (Fin d₂) (Fin d₂) A :=
  Matrix.of fun i k => ∑ j : Fin d₁, φ (b j k) (c i j)

/-- Traces of `pairUL φ b c` and `pairLR φ c b` coincide unconditionally by double-sum swap. -/
theorem trace_pairUL_eq_trace_pairLR (φ : B₀ →ₗ[A] C₀ →ₗ[A] A)
    (b : Matrix (Fin d₁) (Fin d₂) B₀) (c : Matrix (Fin d₂) (Fin d₁) C₀) :
    (pairUL φ b c).trace = (pairLR φ c b).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, pairUL, pairLR, Matrix.of_apply]
  exact Finset.sum_comm
end GmaStructure
section GmaUnits
/-- Multiplicative identity element of a `(d₁, d₂)`-block generalized matrix algebra. -/
def gmaOne (d₁ d₂ : ℕ) (A B₀ C₀ : Type*) [CommRing A] [Zero B₀] [Zero C₀] :
    GmaElem d₁ d₂ A B₀ C₀ := ⟨1, 0, 0, 1⟩

/-- First orthogonal Peirce idempotent `e₁ = diag(I_{d₁}, 0)` of a `(d₁, d₂)`-block GMA. -/
def gmaIdemLeft (d₁ d₂ : ℕ) (A B₀ C₀ : Type*) [CommRing A] [Zero B₀] [Zero C₀] :
    GmaElem d₁ d₂ A B₀ C₀ := ⟨1, 0, 0, 0⟩

/-- Second orthogonal Peirce idempotent `e₂ = diag(0, I_{d₂})` of a `(d₁, d₂)`-block GMA. -/
def gmaIdemRight (d₁ d₂ : ℕ) (A B₀ C₀ : Type*) [CommRing A] [Zero B₀] [Zero C₀] :
    GmaElem d₁ d₂ A B₀ C₀ := ⟨0, 0, 0, 1⟩
end GmaUnits
section GmaAlgebra
variable {d₁ d₂ : ℕ} {A B₀ C₀ : Type*} [CommRing A] [AddCommGroup B₀] [Module A B₀]
  [AddCommGroup C₀] [Module A C₀]

/-- Block multiplication on `GmaElem d₁ d₂ A B₀ C₀` induced by an `A`-bilinear pairing `φ`. -/
def gmaMul (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (x y : GmaElem d₁ d₂ A B₀ C₀) :
    GmaElem d₁ d₂ A B₀ C₀ where
  ul := x.ul * y.ul + pairUL φ x.ur y.ll
  ur := Matrix.of fun i j =>
    (∑ k : Fin d₁, x.ul i k • y.ur k j) + (∑ k : Fin d₂, y.lr k j • x.ur i k)
  ll := Matrix.of fun i j =>
    (∑ k : Fin d₁, y.ul k j • x.ll i k) + (∑ k : Fin d₂, x.lr i k • y.ll k j)
  lr := pairLR φ x.ll y.ur + x.lr * y.lr

/-- Bellaiche-Chenevier GMA associativity compatibility on `φ : B₀ →ₗ[A] C₀ →ₗ[A] A`. -/
def IsGmaAssociative (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) : Prop :=
  (∀ (b b' : B₀) (c : C₀), φ b c • b' = φ b' c • b) ∧
  (∀ (c c' : C₀) (b : B₀), φ b c • c' = φ b c' • c)
end GmaAlgebra
/-- The two Peirce idempotents sum to `gmaOne`. -/
theorem gmaIdemLeft_add_gmaIdemRight (d₁ d₂ : ℕ) (A B₀ C₀ : Type*)
    [CommRing A] [AddCommGroup B₀] [AddCommGroup C₀] :
    gmaIdemLeft d₁ d₂ A B₀ C₀ + gmaIdemRight d₁ d₂ A B₀ C₀ = gmaOne d₁ d₂ A B₀ C₀ :=
  gmaElem_ext (add_zero 1) (add_zero 0) (add_zero 0) (zero_add 1)
section GmaAlgebra
variable {d₁ d₂ : ℕ} {A B₀ C₀ : Type*} [CommRing A] [AddCommGroup B₀] [Module A B₀]
  [AddCommGroup C₀] [Module A C₀]

/-- Left multiplicative identity law for `gmaOne`. -/
@[scoped simp]
theorem gmaOne_gmaMul (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (x : GmaElem d₁ d₂ A B₀ C₀) :
    gmaMul φ (gmaOne d₁ d₂ A B₀ C₀) x = x :=
  gmaElem_ext
    (Matrix.ext fun _ _ => by simp only [gmaMul, gmaOne, one_mul, pairUL, Matrix.zero_apply,
      map_zero, LinearMap.zero_apply, Finset.sum_const_zero, Matrix.add_apply, Matrix.of_apply,
      add_zero])
    (Matrix.ext fun _ _ => by simp only [gmaMul, gmaOne, Matrix.of_apply, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.zero_apply, smul_zero, Finset.sum_const_zero, add_zero])
    (Matrix.ext fun _ _ => by simp only [gmaMul, gmaOne, Matrix.of_apply, Matrix.zero_apply,
      smul_zero, Finset.sum_const_zero, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, zero_add])
    (Matrix.ext fun _ _ => by simp only [gmaMul, gmaOne, pairLR, Matrix.zero_apply, map_zero,
      Finset.sum_const_zero, one_mul, Matrix.add_apply, Matrix.of_apply, zero_add])

/-- Right multiplicative identity law for `gmaOne`. -/
@[scoped simp]
theorem gmaMul_gmaOne (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (x : GmaElem d₁ d₂ A B₀ C₀) :
    gmaMul φ x (gmaOne d₁ d₂ A B₀ C₀) = x :=
  gmaElem_ext
    (Matrix.ext fun _ _ => by simp only [gmaMul, gmaOne, mul_one, pairUL, Matrix.zero_apply,
      map_zero, Finset.sum_const_zero, Matrix.add_apply, Matrix.of_apply, add_zero])
    (Matrix.ext fun _ _ => by simp only [gmaMul, gmaOne, Matrix.of_apply, Matrix.zero_apply,
      smul_zero, Finset.sum_const_zero, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add])
    (Matrix.ext fun _ _ => by simp only [gmaMul, gmaOne, Matrix.of_apply, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.zero_apply, smul_zero, Finset.sum_const_zero, add_zero])
    (Matrix.ext fun _ _ => by simp only [gmaMul, gmaOne, pairLR, Matrix.zero_apply, map_zero,
      LinearMap.zero_apply, Finset.sum_const_zero, mul_one, Matrix.add_apply, Matrix.of_apply,
      zero_add])

private theorem gmaMul_blockDiag (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (a₁ a₂ : Matrix (Fin d₁) (Fin d₁) A)
    (r₁ r₂ : Matrix (Fin d₂) (Fin d₂) A) :
    gmaMul φ ⟨a₁, 0, 0, r₁⟩ ⟨a₂, 0, 0, r₂⟩ = ⟨a₁ * a₂, 0, 0, r₁ * r₂⟩ :=
  gmaElem_ext
    (Matrix.ext fun _ _ => by simp only [gmaMul, pairUL, Matrix.zero_apply, map_zero,
      Finset.sum_const_zero, Matrix.add_apply, Matrix.of_apply, add_zero])
    (Matrix.ext fun _ _ => by simp only [gmaMul, Matrix.of_apply, Matrix.zero_apply, smul_zero,
      Finset.sum_const_zero, add_zero])
    (Matrix.ext fun _ _ => by simp only [gmaMul, Matrix.of_apply, Matrix.zero_apply, smul_zero,
      Finset.sum_const_zero, add_zero])
    (Matrix.ext fun _ _ => by simp only [gmaMul, pairLR, Matrix.zero_apply, map_zero,
      Finset.sum_const_zero, Matrix.add_apply, Matrix.of_apply, zero_add])

/-- Peirce idempotent and orthogonality relations for `gmaIdemLeft` and `gmaIdemRight`. -/
theorem gmaIdem_orthogonality (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) :
    gmaMul φ (gmaIdemLeft d₁ d₂ A B₀ C₀) (gmaIdemLeft d₁ d₂ A B₀ C₀) =
      gmaIdemLeft d₁ d₂ A B₀ C₀ ∧
    gmaMul φ (gmaIdemRight d₁ d₂ A B₀ C₀) (gmaIdemRight d₁ d₂ A B₀ C₀) =
      gmaIdemRight d₁ d₂ A B₀ C₀ ∧
    gmaMul φ (gmaIdemLeft d₁ d₂ A B₀ C₀) (gmaIdemRight d₁ d₂ A B₀ C₀) = 0 ∧
    gmaMul φ (gmaIdemRight d₁ d₂ A B₀ C₀) (gmaIdemLeft d₁ d₂ A B₀ C₀) = 0 :=
  ⟨by simp only [gmaIdemLeft, gmaMul_blockDiag, mul_one, mul_zero],
    by simp only [gmaIdemRight, gmaMul_blockDiag, mul_zero, mul_one],
    (gmaMul_blockDiag φ 1 0 0 1).trans (gmaElem_ext (mul_zero 1) rfl rfl (zero_mul 1)),
    (gmaMul_blockDiag φ 0 1 1 0).trans (gmaElem_ext (zero_mul 1) rfl rfl (mul_zero 1))⟩

omit [Module A B₀] [Module A C₀] in
private theorem gmaAdd_blocks (x y : GmaElem d₁ d₂ A B₀ C₀) :
    (x + y).ul = x.ul + y.ul ∧ (x + y).ur = x.ur + y.ur ∧
    (x + y).ll = x.ll + y.ll ∧ (x + y).lr = x.lr + y.lr := ⟨rfl, rfl, rfl, rfl⟩

/-- Two-sided distributivity of `gmaMul` over addition. -/
theorem gmaMul_distrib (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (x y z : GmaElem d₁ d₂ A B₀ C₀) :
    gmaMul φ x (y + z) = gmaMul φ x y + gmaMul φ x z ∧
    gmaMul φ (x + y) z = gmaMul φ x z + gmaMul φ y z := by
  refine ⟨gmaElem_ext (Matrix.ext fun _ _ => ?_) (Matrix.ext fun _ _ => ?_)
    (Matrix.ext fun _ _ => ?_) (Matrix.ext fun _ _ => ?_),
    gmaElem_ext (Matrix.ext fun _ _ => ?_) (Matrix.ext fun _ _ => ?_)
    (Matrix.ext fun _ _ => ?_) (Matrix.ext fun _ _ => ?_)⟩
  all_goals simp only [(gmaAdd_blocks _ _).1, (gmaAdd_blocks _ _).2.1, (gmaAdd_blocks _ _).2.2.1,
    (gmaAdd_blocks _ _).2.2.2, gmaMul, pairUL, pairLR, mul_add, add_mul, smul_add, add_smul,
    Matrix.add_apply, Matrix.of_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  all_goals abel

private theorem pair_left_smul_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (r : ι₁ → ι₂ → A) (b : ι₁ → ι₂ → B₀) (c : ι₂ → C₀) :
    ∑ j : ι₂, φ (∑ k : ι₁, r k j • b k j) (c j) =
      ∑ k : ι₁, ∑ j : ι₂, r k j * φ (b k j) (c j) := by
  rw [← Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

private theorem pair_right_smul_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (r : ι₁ → ι₂ → A) (b : ι₂ → B₀) (c : ι₁ → ι₂ → C₀) :
    ∑ j : ι₂, φ (b j) (∑ k : ι₁, r k j • c k j) =
      ∑ k : ι₁, ∑ j : ι₂, r k j * φ (b j) (c k j) := by
  rw [← Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]

/-- Full block associativity of `gmaMul` under `IsGmaAssociative φ`. -/
theorem gmaMul_assoc {φ : B₀ →ₗ[A] C₀ →ₗ[A] A} (hφ : IsGmaAssociative φ)
    (x y z : GmaElem d₁ d₂ A B₀ C₀) :
    gmaMul φ (gmaMul φ x y) z = gmaMul φ x (gmaMul φ y z) := by
  rcases hφ with ⟨hB, hC⟩
  refine gmaElem_ext (Matrix.ext fun i m => ?_) (Matrix.ext fun i m => ?_)
    (Matrix.ext fun i m => ?_) (Matrix.ext fun i m => ?_)
  · have e1 : (pairUL φ x.ur y.ll * z.ul) i m = ∑ k, ∑ j, z.ul k m * φ (x.ur i j) (y.ll j k) := by
      simp only [Matrix.mul_apply, pairUL, Matrix.of_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have e2 : (x.ul * pairUL φ y.ur z.ll) i m = ∑ k, ∑ j, x.ul i k * φ (y.ur k j) (z.ll j m) := by
      simp only [Matrix.mul_apply, pairUL, Matrix.of_apply, Finset.mul_sum]
    have e3 : pairUL φ (gmaMul φ x y).ur z.ll i m =
        (∑ k, ∑ j, x.ul i k * φ (y.ur k j) (z.ll j m)) +
        ∑ k, ∑ j, y.lr k j * φ (x.ur i k) (z.ll j m) := by
      simp only [gmaMul, pairUL, Matrix.of_apply, map_add, LinearMap.add_apply,
        Finset.sum_add_distrib]
      rw [pair_left_smul_sum φ (fun k _ => x.ul i k) (fun k j => y.ur k j) (fun j => z.ll j m),
        pair_left_smul_sum φ (fun k j => y.lr k j) (fun k _ => x.ur i k) (fun j => z.ll j m)]
    have e4 : pairUL φ x.ur (gmaMul φ y z).ll i m =
        (∑ k, ∑ j, z.ul k m * φ (x.ur i j) (y.ll j k)) +
        ∑ k, ∑ j, y.lr j k * φ (x.ur i j) (z.ll k m) := by
      simp only [gmaMul, pairUL, Matrix.of_apply, map_add, Finset.sum_add_distrib]
      rw [pair_right_smul_sum φ (fun k _ => z.ul k m) (fun j => x.ur i j) (fun k j => y.ll j k),
        pair_right_smul_sum φ (fun k j => y.lr j k) (fun j => x.ur i j) (fun k _ => z.ll k m)]
    change ((x.ul * y.ul + pairUL φ x.ur y.ll) * z.ul + pairUL φ (gmaMul φ x y).ur z.ll) i m =
      (x.ul * (y.ul * z.ul + pairUL φ y.ur z.ll) + pairUL φ x.ur (gmaMul φ y z).ll) i m
    simp only [add_mul, mul_add, Matrix.add_apply, Matrix.mul_assoc, e1, e2, e3, e4]
    rw [Finset.sum_comm (f := fun k j => y.lr j k * φ (x.ur i j) (z.ll k m))]
    abel
  · simp only [gmaMul, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, pairUL, pairLR,
      add_smul, smul_add, Finset.sum_add_distrib]
    have u1 : (∑ k, (∑ l, x.ul i l * y.ul l k) • z.ur k m) =
        ∑ l, x.ul i l • ∑ k, y.ul l k • z.ur k m := by
      simp only [Finset.sum_smul, mul_smul, Finset.smul_sum]
      exact Finset.sum_comm
    have u2 : (∑ k, z.lr k m • ∑ l, x.ul i l • y.ur l k) =
        ∑ l, x.ul i l • ∑ k, z.lr k m • y.ur l k := by
      simp only [Finset.smul_sum]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)
    have u3 : (∑ k, z.lr k m • ∑ l, y.lr l k • x.ur i l) =
        ∑ l, (∑ k, y.lr l k * z.lr k m) • x.ur i l := by
      simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by rw [mul_comm])
    have u4 : (∑ k, (∑ j, φ (x.ur i j) (y.ll j k)) • z.ur k m) =
        ∑ j, (∑ k, φ (z.ur k m) (y.ll j k)) • x.ur i j := by
      simp only [Finset.sum_smul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => hB (x.ur i j) (z.ur k m) (y.ll j k))
    rw [u1, u2, u3, u4]
    abel
  · simp only [gmaMul, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, pairUL, pairLR,
      add_smul, smul_add, Finset.sum_add_distrib]
    have v1 : (∑ k, z.ul k m • ∑ l, y.ul l k • x.ll i l) =
        ∑ l, (∑ k, y.ul l k * z.ul k m) • x.ll i l := by
      simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by rw [mul_comm])
    have v2 : (∑ k, z.ul k m • ∑ l, x.lr i l • y.ll l k) =
        ∑ l, x.lr i l • ∑ k, z.ul k m • y.ll l k := by
      simp only [Finset.smul_sum]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)
    have v3 : (∑ k, (∑ l, x.lr i l * y.lr l k) • z.ll k m) =
        ∑ l, x.lr i l • ∑ k, y.lr l k • z.ll k m := by
      simp only [Finset.sum_smul, mul_smul, Finset.smul_sum]
      exact Finset.sum_comm
    have v4 : (∑ k, (∑ l, φ (y.ur l k) (x.ll i l)) • z.ll k m) =
        ∑ l, (∑ k, φ (y.ur l k) (z.ll k m)) • x.ll i l := by
      simp only [Finset.sum_smul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun k _ => hC (x.ll i l) (z.ll k m) (y.ur l k))
    rw [v1, v2, v3, v4]
    abel
  · have w1 : (pairLR φ x.ll y.ur * z.lr) i m = ∑ k, ∑ j, z.lr k m * φ (y.ur j k) (x.ll i j) := by
      simp only [Matrix.mul_apply, pairLR, Matrix.of_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have w2 : (x.lr * pairLR φ y.ll z.ur) i m = ∑ k, ∑ j, x.lr i k * φ (z.ur j m) (y.ll k j) := by
      simp only [Matrix.mul_apply, pairLR, Matrix.of_apply, Finset.mul_sum]
    have w3 : pairLR φ (gmaMul φ x y).ll z.ur i m =
        (∑ k, ∑ j, y.ul k j * φ (z.ur j m) (x.ll i k)) +
        ∑ k, ∑ j, x.lr i k * φ (z.ur j m) (y.ll k j) := by
      simp only [gmaMul, pairLR, Matrix.of_apply, map_add, Finset.sum_add_distrib]
      rw [pair_right_smul_sum φ (fun k j => y.ul k j) (fun j => z.ur j m) (fun k _ => x.ll i k),
        pair_right_smul_sum φ (fun k _ => x.lr i k) (fun j => z.ur j m) (fun k j => y.ll k j)]
    have w4 : pairLR φ x.ll (gmaMul φ y z).ur i m =
        (∑ k, ∑ j, y.ul j k * φ (z.ur k m) (x.ll i j)) +
        ∑ k, ∑ j, z.lr k m * φ (y.ur j k) (x.ll i j) := by
      simp only [gmaMul, pairLR, Matrix.of_apply, map_add, LinearMap.add_apply,
        Finset.sum_add_distrib]
      rw [pair_left_smul_sum φ (fun k j => y.ul j k) (fun k _ => z.ur k m) (fun j => x.ll i j),
        pair_left_smul_sum φ (fun k _ => z.lr k m) (fun k j => y.ur j k) (fun j => x.ll i j)]
    change (pairLR φ (gmaMul φ x y).ll z.ur + (pairLR φ x.ll y.ur + x.lr * y.lr) * z.lr) i m =
      (pairLR φ x.ll (gmaMul φ y z).ur + x.lr * (pairLR φ y.ll z.ur + y.lr * z.lr)) i m
    simp only [add_mul, mul_add, Matrix.add_apply, Matrix.mul_assoc, w1, w2, w3, w4]
    rw [Finset.sum_comm (f := fun k j => y.ul j k * φ (z.ur k m) (x.ll i j))]
    abel
end GmaAlgebra
section GmaTraceDef
/-- Canonical trace on `GmaElem` given by the sum of the diagonal block traces. -/
def gmaTrace {d₁ d₂ : ℕ} {A B₀ C₀ : Type*} [AddCommMonoid A] (x : GmaElem d₁ d₂ A B₀ C₀) : A :=
  x.ul.trace + x.lr.trace
end GmaTraceDef
section GmaStructure
variable {d₁ d₂ : ℕ} {A B₀ C₀ : Type*} [CommRing A] [AddCommGroup B₀] [Module A B₀]
  [AddCommGroup C₀] [Module A C₀]

/-- `gmaTrace` is `A`-linear on `GmaElem`. -/
theorem gmaTrace_linear (r : A) (x y : GmaElem d₁ d₂ A B₀ C₀) :
    gmaTrace (r • x + y) = r * gmaTrace x + gmaTrace y := by
  simp only [gmaTrace, gmaElem_linear_blocks, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Unconditional trace symmetry `gmaTrace (gmaMul φ x y) = gmaTrace (gmaMul φ y x)`. -/
theorem gmaTrace_gmaMul_comm (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (x y : GmaElem d₁ d₂ A B₀ C₀) :
    gmaTrace (gmaMul φ x y) = gmaTrace (gmaMul φ y x) := by
  simp only [gmaTrace, gmaMul, Matrix.trace_add]
  rw [Matrix.trace_mul_comm x.ul y.ul, Matrix.trace_mul_comm x.lr y.lr,
    trace_pairUL_eq_trace_pairLR φ x.ur y.ll, trace_pairUL_eq_trace_pairLR φ y.ur x.ll]
  abel

/-- Ambient `(d₁ + d₂) × (d₁ + d₂)` block matrix realization along `ιB` and `ιC`. -/
def gmaToBlockMatrix (ιB : B₀ →ₗ[A] A) (ιC : C₀ →ₗ[A] A) (x : GmaElem d₁ d₂ A B₀ C₀) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) A :=
  Matrix.fromBlocks x.ul (x.ur.map ιB) (x.ll.map ιC) x.lr

/-- Multiplicativity of `gmaToBlockMatrix` when `φ b c = ιB b * ιC c`. -/
theorem gmaToBlockMatrix_gmaMul (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (ιB : B₀ →ₗ[A] A) (ιC : C₀ →ₗ[A] A)
    (hfac : ∀ (b : B₀) (c : C₀), φ b c = ιB b * ιC c) (x y : GmaElem d₁ d₂ A B₀ C₀) :
    gmaToBlockMatrix ιB ιC (gmaMul φ x y) =
      gmaToBlockMatrix ιB ιC x * gmaToBlockMatrix ιB ιC y := by
  simp only [gmaToBlockMatrix, Matrix.fromBlocks_multiply, gmaMul]
  congr 1
  · exact Matrix.ext fun _ _ => by
      simp only [Matrix.add_apply, pairUL, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
        hfac]
  · refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.of_apply, map_add, map_sum, map_smul, smul_eq_mul,
      Matrix.add_apply, Matrix.mul_apply]
    rw [show (∑ k, y.lr k j * ιB (x.ur i k)) = ∑ k, ιB (x.ur i k) * y.lr k j from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  · refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.of_apply, map_add, map_sum, map_smul, smul_eq_mul,
      Matrix.add_apply, Matrix.mul_apply]
    rw [show (∑ k, y.ul k j * ιC (x.ll i k)) = ∑ k, ιC (x.ll i k) * y.ul k j from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, add_comm]
  · refine Matrix.ext fun i k => ?_
    simp only [Matrix.add_apply, pairLR, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, hfac]
    rw [show (∑ j, ιB (y.ur j k) * ιC (x.ll i j)) = ∑ j, ιC (x.ll i j) * ιB (y.ur j k) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]

/-- Determinant and characteristic polynomial factorization for upper-triangular GMA elements. -/
theorem det_charpoly_blockMatrix_of_ll_zero (ιB : B₀ →ₗ[A] A) (ιC : C₀ →ₗ[A] A)
    (x : GmaElem d₁ d₂ A B₀ C₀) (hll : x.ll = 0) :
    (gmaToBlockMatrix ιB ιC x).det = x.ul.det * x.lr.det ∧
    (gmaToBlockMatrix ιB ιC x).charpoly = x.ul.charpoly * x.lr.charpoly := by
  have hmap : x.ll.map ιC = 0 := hll ▸ Matrix.map_zero ιC (map_zero ιC)
  simp only [gmaToBlockMatrix, hmap]
  exact ⟨Matrix.det_fromBlocks_zero₂₁ x.ul (x.ur.map ιB) x.lr,
    Matrix.charpoly_fromBlocks_zero₂₁ x.ul (x.ur.map ιB) x.lr⟩

/-- Canonical `A`-bilinear GMA pairing `I₁₂ →ₗ[A] I₂₁ →ₗ[A] A` given by ideal multiplication. -/
def idealGmaPairing (I₁₂ I₂₁ : Ideal A) : I₁₂ →ₗ[A] I₂₁ →ₗ[A] A :=
  LinearMap.mk₂ A (fun b c => b.val * c.val) (fun b₁ b₂ c => add_mul b₁.val b₂.val c.val)
    (fun r b c => mul_assoc r b.val c.val) (fun b c₁ c₂ => mul_add b.val c₁.val c₂.val)
    (fun r b c => mul_left_comm b.val r c.val)

/-- Every ideal multiplication pairing `idealGmaPairing I₁₂ I₂₁` satisfies `IsGmaAssociative`. -/
theorem isGmaAssociative_idealGmaPairing (I₁₂ I₂₁ : Ideal A) :
    IsGmaAssociative (idealGmaPairing I₁₂ I₂₁) :=
  ⟨fun b b' c => Subtype.ext (show b.val * c.val * b'.val = b'.val * c.val * b.val by ring),
    fun c c' b => Subtype.ext (show b.val * c.val * c'.val = b.val * c'.val * c.val by ring)⟩
end GmaStructure
section ReducibilityAndPolarization
variable {d₁ d₂ : ℕ} {A B₀ C₀ : Type*} [CommRing A] [AddCommGroup B₀] [Module A B₀]
  [AddCommGroup C₀] [Module A C₀]

/-- The total reducibility ideal `I = B₀ · C₀` in `A` generated by all pairing values `φ b c`. -/
def reducibilityIdeal (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) : Ideal A :=
  Ideal.span (Set.range fun p : B₀ × C₀ => φ p.1 p.2)

/-- Every pairing value `φ b c` belongs to `reducibilityIdeal φ`. -/
theorem apply_mem_reducibilityIdeal (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (b : B₀) (c : C₀) :
    φ b c ∈ reducibilityIdeal φ := Ideal.subset_span ⟨(b, c), rfl⟩

/-- Every entry of `pairUL φ b c` and `pairLR φ c b` lies in `reducibilityIdeal φ`. -/
theorem pair_entries_mem_reducibilityIdeal (φ : B₀ →ₗ[A] C₀ →ₗ[A] A)
    (b : Matrix (Fin d₁) (Fin d₂) B₀) (c : Matrix (Fin d₂) (Fin d₁) C₀) :
    (∀ (i k : Fin d₁), pairUL φ b c i k ∈ reducibilityIdeal φ) ∧
    (∀ (i k : Fin d₂), pairLR φ c b i k ∈ reducibilityIdeal φ) :=
  ⟨fun i k => by
      simp only [pairUL, Matrix.of_apply]
      exact Submodule.sum_mem (reducibilityIdeal φ) fun j _ =>
        apply_mem_reducibilityIdeal φ (b i j) (c j k),
    fun i k => by
      simp only [pairLR, Matrix.of_apply]
      exact Submodule.sum_mem (reducibilityIdeal φ) fun j _ =>
        apply_mem_reducibilityIdeal φ (b j k) (c i j)⟩

/-- For ideal-pair GMAs, `reducibilityIdeal (idealGmaPairing I₁₂ I₂₁) = I₁₂ * I₂₁`. -/
theorem reducibilityIdeal_idealGmaPairing (I₁₂ I₂₁ : Ideal A) :
    reducibilityIdeal (idealGmaPairing I₁₂ I₂₁) = I₁₂ * I₂₁ := by
  refine le_antisymm ?_ (Ideal.mul_le.mpr fun r hr s hs =>
    apply_mem_reducibilityIdeal (idealGmaPairing I₁₂ I₂₁) ⟨r, hr⟩ ⟨s, hs⟩)
  rw [reducibilityIdeal, Ideal.span_le]
  rintro _ ⟨⟨b, c⟩, rfl⟩
  exact Ideal.mul_mem_mul b.prop c.prop

/-- Over a reduced ring `A`, any nonzero ideal `I ≠ ⊥` yields `⊥ < reducibilityIdeal`. -/
theorem bot_lt_reducibilityIdeal_of_isReduced [IsReduced A] {I : Ideal A} (hI : I ≠ ⊥) :
    ⊥ < reducibilityIdeal (idealGmaPairing I I) := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hmem : x * x ∈ reducibilityIdeal (idealGmaPairing I I) :=
    apply_mem_reducibilityIdeal (idealGmaPairing I I) ⟨x, hxI⟩ ⟨x, hxI⟩
  rw [hbot, Ideal.mem_bot, ← sq] at hmem
  exact hx0 (eq_zero_of_pow_eq_zero hmem)

/-- If a single pairing value `φ b₀ c₀` is a unit in `A`, then `reducibilityIdeal φ = ⊤`. -/
theorem reducibilityIdeal_eq_top_of_isUnit (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) {b₀ : B₀} {c₀ : C₀}
    (hu : IsUnit (φ b₀ c₀)) : reducibilityIdeal φ = ⊤ :=
  Ideal.eq_top_of_isUnit_mem (reducibilityIdeal φ) (apply_mem_reducibilityIdeal φ b₀ c₀) hu

/-- Upper-left matrix projection modulo `reducibilityIdeal φ`. -/
def ulQuotProj (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (x : GmaElem d₁ d₂ A B₀ C₀) :
    Matrix (Fin d₁) (Fin d₁) (A ⧸ reducibilityIdeal φ) :=
  x.ul.map (Ideal.Quotient.mk (reducibilityIdeal φ))

/-- Lower-right matrix projection modulo `reducibilityIdeal φ`. -/
def lrQuotProj (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (x : GmaElem d₁ d₂ A B₀ C₀) :
    Matrix (Fin d₂) (Fin d₂) (A ⧸ reducibilityIdeal φ) :=
  x.lr.map (Ideal.Quotient.mk (reducibilityIdeal φ))

/-- Modulo `reducibilityIdeal φ`, `ulQuotProj` and `lrQuotProj` are multiplicative homomorphisms. -/
theorem quotProj_gmaMul (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (x y : GmaElem d₁ d₂ A B₀ C₀) :
    ulQuotProj φ (gmaMul φ x y) = ulQuotProj φ x * ulQuotProj φ y ∧
    lrQuotProj φ (gmaMul φ x y) = lrQuotProj φ x * lrQuotProj φ y := by
  let qk := Ideal.Quotient.mk (reducibilityIdeal φ)
  have hz₁ : (pairUL φ x.ur y.ll).map qk = 0 := Matrix.ext fun i k =>
    Ideal.Quotient.eq_zero_iff_mem.mpr ((pair_entries_mem_reducibilityIdeal φ x.ur y.ll).1 i k)
  have hz₂ : (pairLR φ x.ll y.ur).map qk = 0 := Matrix.ext fun i k =>
    Ideal.Quotient.eq_zero_iff_mem.mpr ((pair_entries_mem_reducibilityIdeal φ y.ur x.ll).2 i k)
  refine ⟨?_, ?_⟩
  · change (x.ul * y.ul + pairUL φ x.ur y.ll).map qk = x.ul.map qk * y.ul.map qk
    rw [show (x.ul * y.ul + pairUL φ x.ur y.ll).map qk =
      (x.ul * y.ul).map qk + (pairUL φ x.ur y.ll).map qk from Matrix.ext fun _ _ => map_add qk _ _,
      hz₁, add_zero, Matrix.map_mul]
  · change (pairLR φ x.ll y.ur + x.lr * y.lr).map qk = x.lr.map qk * y.lr.map qk
    rw [show (pairLR φ x.ll y.ur + x.lr * y.lr).map qk =
      (pairLR φ x.ll y.ur).map qk + (x.lr * y.lr).map qk from Matrix.ext fun _ _ => map_add qk _ _,
      hz₂, zero_add, Matrix.map_mul]

/-- Reduced determinant modulo `reducibilityIdeal φ`, factoring through the two diagonal blocks. -/
def gmaRedDet (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (x : GmaElem d₁ d₂ A B₀ C₀) : A ⧸ reducibilityIdeal φ :=
  (ulQuotProj φ x).det * (lrQuotProj φ x).det

/-- Reduced characteristic polynomial modulo `reducibilityIdeal φ`. -/
noncomputable def gmaRedCharpoly (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (x : GmaElem d₁ d₂ A B₀ C₀) :
    Polynomial (A ⧸ reducibilityIdeal φ) :=
  (ulQuotProj φ x).charpoly * (lrQuotProj φ x).charpoly

/-- Multiplicativity of `gmaRedDet` and block-diagonal characteristic polynomial congruence. -/
theorem gmaRedDet_gmaMul_and_charpoly (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (x y : GmaElem d₁ d₂ A B₀ C₀) :
    gmaRedDet φ (gmaMul φ x y) = gmaRedDet φ x * gmaRedDet φ y ∧
    (Matrix.fromBlocks (ulQuotProj φ x) 0 0 (lrQuotProj φ x)).charpoly = gmaRedCharpoly φ x := by
  rcases quotProj_gmaMul φ x y with ⟨h₁, h₂⟩
  refine ⟨?_, Matrix.charpoly_fromBlocks_zero₂₁ (ulQuotProj φ x) 0 (lrQuotProj φ x)⟩
  simp only [gmaRedDet, h₁, h₂, Matrix.det_mul]
  ring

/-- Block-transpose map on `GmaElem` induced by `(τ, θBC, θCB)`; becomes an anti-involution under
`IsPolarizedCompatible`. -/
def gmaAntiInvolution (τ : A →+* A) (θBC : B₀ →+ C₀) (θCB : C₀ →+ B₀)
    (x : GmaElem d₁ d₂ A B₀ C₀) : GmaElem d₁ d₂ A B₀ C₀ :=
  ⟨x.ul.transpose.map τ, x.ll.transpose.map θCB, x.ur.transpose.map θBC, x.lr.transpose.map τ⟩

/-- Compatibility conditions making `(τ, θBC, θCB)` a polarized GMA anti-involution. -/
def IsPolarizedCompatible (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (τ : A →+* A)
    (θBC : B₀ →+ C₀) (θCB : C₀ →+ B₀) : Prop :=
  Function.Involutive τ ∧ (∀ b : B₀, θCB (θBC b) = b) ∧ (∀ c : C₀, θBC (θCB c) = c) ∧
  ((∀ (a : A) (b : B₀), θBC (a • b) = τ a • θBC b) ∧
    (∀ (a : A) (c : C₀), θCB (a • c) = τ a • θCB c) ∧
    ∀ (b : B₀) (c : C₀), φ (θCB c) (θBC b) = τ (φ b c))

/-- Every symmetric ideal GMA `idealGmaPairing I I` satisfies `IsPolarizedCompatible`. -/
theorem isPolarizedCompatible_idealGmaPairing (I : Ideal A) :
    IsPolarizedCompatible (idealGmaPairing I I) (RingHom.id A) (AddMonoidHom.id I)
      (AddMonoidHom.id I) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun b c => mul_comm c.val b.val⟩

/-- Under `IsPolarizedCompatible`, `gmaAntiInvolution` is involutive and anti-multiplicative. -/
theorem gmaAntiInvolution_involutive_and_gmaMul {φ : B₀ →ₗ[A] C₀ →ₗ[A] A} {τ : A →+* A}
    {θBC : B₀ →+ C₀} {θCB : C₀ →+ B₀} (hpol : IsPolarizedCompatible φ τ θBC θCB)
    (x y : GmaElem d₁ d₂ A B₀ C₀) :
    gmaAntiInvolution τ θBC θCB (gmaAntiInvolution τ θBC θCB x) = x ∧
    gmaAntiInvolution τ θBC θCB (gmaMul φ x y) =
      gmaMul φ (gmaAntiInvolution τ θBC θCB y) (gmaAntiInvolution τ θBC θCB x) := by
  rcases hpol with ⟨hτ, hCB, hBC, hsmBC, hsmCB, hpair⟩
  refine ⟨gmaElem_ext (Matrix.ext fun i j => hτ (x.ul i j))
    (Matrix.ext fun i j => hCB (x.ur i j)) (Matrix.ext fun i j => hBC (x.ll i j))
    (Matrix.ext fun i j => hτ (x.lr i j)),
    gmaElem_ext (Matrix.ext fun i k => ?_) (Matrix.ext fun i j => ?_)
      (Matrix.ext fun i j => ?_) (Matrix.ext fun i k => ?_)⟩
  · simp only [gmaAntiInvolution, gmaMul, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.mul_apply, pairUL, Matrix.of_apply, map_add, map_sum, map_mul]
    exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
      (Finset.sum_congr rfl fun j _ => (hpair (x.ur k j) (y.ll j i)).symm)
  · simp only [gmaAntiInvolution, gmaMul, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.of_apply, map_add, map_sum, hsmCB]
  · simp only [gmaAntiInvolution, gmaMul, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.of_apply, map_add, map_sum, hsmBC, add_comm]
  · simp only [gmaAntiInvolution, gmaMul, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.mul_apply, pairLR, Matrix.of_apply, map_add, map_sum, map_mul]
    exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun j _ => (hpair (y.ur j i) (x.ll k j)).symm)
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- Polarized invariance `Ideal.map τ (reducibilityIdeal φ) = reducibilityIdeal φ`. -/
theorem reducibilityIdeal_map_of_polarized {φ : B₀ →ₗ[A] C₀ →ₗ[A] A} {τ : A →+* A}
    {θBC : B₀ →+ C₀} {θCB : C₀ →+ B₀} (hpol : IsPolarizedCompatible φ τ θBC θCB) :
    Ideal.map τ (reducibilityIdeal φ) = reducibilityIdeal φ := by
  rcases hpol with ⟨hτ, _, _, _, _, hpair⟩
  have hle : Ideal.map τ (reducibilityIdeal φ) ≤ reducibilityIdeal φ :=
    Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr fun _ ⟨p, hp⟩ =>
      hp ▸ (hpair p.1 p.2 ▸ apply_mem_reducibilityIdeal φ (θCB p.2) (θBC p.1) :
        τ (φ p.1 p.2) ∈ reducibilityIdeal φ))
  exact le_antisymm hle fun r hr =>
    hτ r ▸ Ideal.mem_map_of_mem τ (hle (Ideal.mem_map_of_mem τ hr))
end ReducibilityAndPolarization
section TwistedExtensionCohomology
variable {G k ι : Type*} [Group G] [Field k] {d₁ d₂ : ℕ}
  (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) k)
  (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) k)

/-- Twisted conjugation action `(g • X) = ρ₁(g) X ρ₂(g)⁻¹` on `Matrix (Fin d₁) (Fin d₂) k`. -/
def twistedConj (g : G) (X : Matrix (Fin d₁) (Fin d₂) k) : Matrix (Fin d₁) (Fin d₂) k :=
  (ρ₁ g).val * X * ((ρ₂ g)⁻¹).val

/-- Group action law `twistedConj ρ₁ ρ₂ (g * h) X = twistedConj ρ₁ ρ₂ g (twistedConj ρ₁ ρ₂ h X)`. -/
theorem twistedConj_mul (g h : G) (X : Matrix (Fin d₁) (Fin d₂) k) :
    twistedConj ρ₁ ρ₂ (g * h) X = twistedConj ρ₁ ρ₂ g (twistedConj ρ₁ ρ₂ h X) := by
  simp only [twistedConj, map_mul, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

/-- The `k`-vector space `Z¹(G, Hom(ρ₂, ρ₁))` of twisted 1-cocycles. -/
def cocycleSubmodule : Submodule k (G → Matrix (Fin d₁) (Fin d₂) k) where
  carrier := {u | ∀ g h : G, u (g * h) = u g + (ρ₁ g).val * u h * ((ρ₂ g)⁻¹).val}
  zero_mem' _ _ := by simp only [Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  add_mem' {u v} hu hv g h := by
    simp only [Pi.add_apply, hu g h, hv g h, Matrix.mul_add, Matrix.add_mul]
    abel
  smul_mem' _ {u} hu g h := by
    simp only [Pi.smul_apply, hu g h, smul_add, Matrix.mul_smul, Matrix.smul_mul]

/-- The `k`-linear coboundary operator `M ↦ (g ↦ ρ₁(g) M ρ₂(g)⁻¹ - M)`. -/
def coboundaryMap : Matrix (Fin d₁) (Fin d₂) k →ₗ[k] (G → Matrix (Fin d₁) (Fin d₂) k) where
  toFun M g := (ρ₁ g).val * M * ((ρ₂ g)⁻¹).val - M
  map_add' _ _ := funext fun _ => Matrix.ext fun _ _ => by
    simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul, Matrix.sub_apply, Matrix.add_apply]
    abel
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Every coboundary `coboundaryMap ρ₁ ρ₂ M` lies in `cocycleSubmodule ρ₁ ρ₂`. -/
theorem coboundaryMap_mem_cocycleSubmodule (M : Matrix (Fin d₁) (Fin d₂) k) :
    coboundaryMap ρ₁ ρ₂ M ∈ cocycleSubmodule ρ₁ ρ₂ := fun g h => by
  simp only [coboundaryMap, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_inv_rev, Units.val_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- The `k`-submodule `B¹(G, Hom(ρ₂, ρ₁))` of 1-coboundaries. -/
def coboundarySubmodule : Submodule k (G → Matrix (Fin d₁) (Fin d₂) k) :=
  LinearMap.range (coboundaryMap ρ₁ ρ₂)

/-- Inclusion `B¹(G, Hom(ρ₂, ρ₁)) ≤ Z¹(G, Hom(ρ₂, ρ₁))`. -/
theorem coboundarySubmodule_le_cocycleSubmodule :
    coboundarySubmodule ρ₁ ρ₂ ≤ cocycleSubmodule ρ₁ ρ₂ :=
  fun _ ⟨M, hM⟩ => hM ▸ coboundaryMap_mem_cocycleSubmodule ρ₁ ρ₂ M

/-- Pullback of `coboundarySubmodule` inside `cocycleSubmodule`. -/
def coboundaryInCocycle : Submodule k (cocycleSubmodule ρ₁ ρ₂) :=
  (coboundarySubmodule ρ₁ ρ₂).comap (cocycleSubmodule ρ₁ ρ₂).subtype

/-- First Galois / group extension cohomology space `H¹(G, Hom(ρ₂, ρ₁)) = Z¹ / B¹`. -/
structure ExtCohomology where
  /-- Underlying quotient class in `Z¹ ⧸ B¹`. -/
  quotVal : (cocycleSubmodule ρ₁ ρ₂) ⧸ (coboundaryInCocycle ρ₁ ρ₂)

/-- Additive group structure on `ExtCohomology ρ₁ ρ₂`. -/
scoped instance instAddCommGroupExtCohomology : AddCommGroup (ExtCohomology ρ₁ ρ₂) where
  zero := ⟨0⟩
  add x y := ⟨x.quotVal + y.quotVal⟩
  neg x := ⟨-x.quotVal⟩
  sub x y := ⟨x.quotVal - y.quotVal⟩
  nsmul n x := ⟨n • x.quotVal⟩
  zsmul n x := ⟨n • x.quotVal⟩
  add_assoc x y z := congrArg ExtCohomology.mk (add_assoc x.quotVal y.quotVal z.quotVal)
  zero_add x := congrArg ExtCohomology.mk (zero_add x.quotVal)
  add_zero x := congrArg ExtCohomology.mk (add_zero x.quotVal)
  neg_add_cancel x := congrArg ExtCohomology.mk (neg_add_cancel x.quotVal)
  add_comm x y := congrArg ExtCohomology.mk (add_comm x.quotVal y.quotVal)
  sub_eq_add_neg x y := congrArg ExtCohomology.mk (sub_eq_add_neg x.quotVal y.quotVal)
  nsmul_zero x := congrArg ExtCohomology.mk (zero_smul ℕ x.quotVal)
  nsmul_succ n x := congrArg ExtCohomology.mk (succ_nsmul x.quotVal n)
  zsmul_zero' x := congrArg ExtCohomology.mk (zero_smul ℤ x.quotVal)
  zsmul_succ' n x := congrArg ExtCohomology.mk (SubNegMonoid.zsmul_succ' n x.quotVal)
  zsmul_neg' n x := congrArg ExtCohomology.mk (SubNegMonoid.zsmul_neg' n x.quotVal)

/-- `k`-vector space structure on `ExtCohomology ρ₁ ρ₂`. -/
scoped instance instModuleExtCohomology : Module k (ExtCohomology ρ₁ ρ₂) where
  smul c x := ⟨c • x.quotVal⟩
  one_smul x := congrArg ExtCohomology.mk (one_smul k x.quotVal)
  mul_smul c d x := congrArg ExtCohomology.mk (mul_smul c d x.quotVal)
  smul_zero c := congrArg ExtCohomology.mk (smul_zero c)
  smul_add c x y := congrArg ExtCohomology.mk (smul_add c x.quotVal y.quotVal)
  add_smul c d x := congrArg ExtCohomology.mk (add_smul c d x.quotVal)
  zero_smul x := congrArg ExtCohomology.mk (zero_smul k x.quotVal)

/-- Canonical `k`-linear equivalence between `(Z¹ ⧸ B¹)` and `ExtCohomology ρ₁ ρ₂`. -/
def extQuotEquiv :
    ((cocycleSubmodule ρ₁ ρ₂) ⧸ (coboundaryInCocycle ρ₁ ρ₂)) ≃ₗ[k] ExtCohomology ρ₁ ρ₂ :=
  { toFun := ExtCohomology.mk, invFun := ExtCohomology.quotVal, left_inv := fun _ => rfl,
    right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Bijectivity of `extQuotEquiv ρ₁ ρ₂`. -/
theorem bijective_extQuotEquiv : Function.Bijective (extQuotEquiv ρ₁ ρ₂) :=
  (extQuotEquiv ρ₁ ρ₂).bijective

/-- Finite-dimensionality of `ExtCohomology ρ₁ ρ₂` when `cocycleSubmodule ρ₁ ρ₂` is finite. -/
scoped instance instModuleFiniteExtCohomology [Module.Finite k (cocycleSubmodule ρ₁ ρ₂)] :
    Module.Finite k (ExtCohomology ρ₁ ρ₂) :=
  Module.Finite.equiv (extQuotEquiv ρ₁ ρ₂)

/-- Canonical `k`-linear cohomology class projection `Z¹(G, Hom(ρ₂, ρ₁)) →ₗ[k] ExtCohomology`. -/
def extClass : cocycleSubmodule ρ₁ ρ₂ →ₗ[k] ExtCohomology ρ₁ ρ₂ :=
  (extQuotEquiv ρ₁ ρ₂).toLinearMap.comp (Submodule.mkQ (coboundaryInCocycle ρ₁ ρ₂))

/-- Surjectivity of `extClass ρ₁ ρ₂` onto `ExtCohomology ρ₁ ρ₂`. -/
theorem extClass_surjective : Function.Surjective (extClass ρ₁ ρ₂) :=
  (extQuotEquiv ρ₁ ρ₂).surjective.comp (Submodule.mkQ_surjective (coboundaryInCocycle ρ₁ ρ₂))

/-- Disjointness / multiplicity-freeness condition `Hom_{k[G]}(ρ₂, ρ₁) = 0`. -/
def IsIntertwiningFree : Prop :=
  ∀ M : Matrix (Fin d₁) (Fin d₂) k, (∀ g : G, (ρ₁ g).val * M = M * (ρ₂ g).val) → M = 0

/-- Equivalence between `Function.Injective (coboundaryMap ρ₁ ρ₂)` and `IsIntertwiningFree`. -/
theorem injective_coboundaryMap_iff :
    Function.Injective (coboundaryMap ρ₁ ρ₂) ↔ IsIntertwiningFree ρ₁ ρ₂ := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun hinj M hM => hinj M ?_, fun hfree M hM => hfree M fun g => ?_⟩
  · ext g i j
    have hg : (ρ₁ g).val * M * ((ρ₂ g)⁻¹).val = M := by
      rw [hM g, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    simp only [coboundaryMap, LinearMap.coe_mk, AddHom.coe_mk, hg, sub_self, Pi.zero_apply]
  · have hg : (ρ₁ g).val * M * ((ρ₂ g)⁻¹).val = M := sub_eq_zero.mp (congr_fun hM g)
    calc (ρ₁ g).val * M
        = ((ρ₁ g).val * M * ((ρ₂ g)⁻¹).val) * (ρ₂ g).val := by
          rw [Matrix.mul_assoc ((ρ₁ g).val * M), Units.inv_mul, Matrix.mul_one]
      _ = M * (ρ₂ g).val := by rw [hg]

/-- Exact dimension formula `finrank ExtCohomology + d₁ * d₂ = finrank Z¹` under disjointness. -/
theorem finrank_extCohomology_add_mul [Module.Finite k (cocycleSubmodule ρ₁ ρ₂)]
    (hfree : IsIntertwiningFree ρ₁ ρ₂) :
    Module.finrank k (ExtCohomology ρ₁ ρ₂) + d₁ * d₂ =
      Module.finrank k (cocycleSubmodule ρ₁ ρ₂) := by
  have hinj := (injective_coboundaryMap_iff ρ₁ ρ₂).mpr hfree
  let toCob : Matrix (Fin d₁) (Fin d₂) k →ₗ[k] coboundaryInCocycle ρ₁ ρ₂ :=
    { toFun := fun M => ⟨⟨coboundaryMap ρ₁ ρ₂ M, coboundaryMap_mem_cocycleSubmodule ρ₁ ρ₂ M⟩,
        ⟨M, rfl⟩⟩
      map_add' := fun M N => Subtype.ext (Subtype.ext (map_add (coboundaryMap ρ₁ ρ₂) M N))
      map_smul' := fun c M => Subtype.ext (Subtype.ext (map_smul (coboundaryMap ρ₁ ρ₂) c M)) }
  have hbij : Function.Bijective toCob :=
    ⟨fun _ _ hMN => hinj (congr_arg (fun x : coboundaryInCocycle ρ₁ ρ₂ => x.val.val) hMN),
      fun y => Exists.elim y.prop fun M hM => ⟨M, Subtype.ext (Subtype.ext hM)⟩⟩
  have hdim : Module.finrank k (coboundaryInCocycle ρ₁ ρ₂) = d₁ * d₂ := by
    rw [← (LinearEquiv.ofBijective toCob hbij).finrank_eq, Module.finrank_matrix,
      Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin]
  rw [← (extQuotEquiv ρ₁ ρ₂).finrank_eq, ← hdim]
  exact Submodule.finrank_quotient_add_finrank (coboundaryInCocycle ρ₁ ρ₂)

/-- Subspace of twisted 1-cocycles vanishing identically on every subgroup `inertia v`. -/
def selCocycleSubmodule (inertia : ι → Subgroup G) : Submodule k (cocycleSubmodule ρ₁ ρ₂) where
  carrier := {z | ∀ (v : ι) {h : G}, h ∈ inertia v → z.val h = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {_ _} hz₁ hz₂ v {_} hh := (congr_arg₂ (· + ·) (hz₁ v hh) (hz₂ v hh)).trans (add_zero 0)
  smul_mem' c {_} hz v {_} hh := (congr_arg (c • ·) (hz v hh)).trans (smul_zero c)

/-- Subspace of `ExtCohomology ρ₁ ρ₂` consisting of classes represented by a global 1-cocycle
vanishing identically on every subgroup `inertia v`. -/
def selExtSubmodule (inertia : ι → Subgroup G) : Submodule k (ExtCohomology ρ₁ ρ₂) :=
  Submodule.map (extClass ρ₁ ρ₂) (selCocycleSubmodule ρ₁ ρ₂ inertia)
variable {ρ₁ ρ₂}
/-- Every twisted 1-cocycle vanishes at `1 : G`. -/
theorem cocycle_apply_one {u : G → Matrix (Fin d₁) (Fin d₂) k}
    (hu : u ∈ cocycleSubmodule ρ₁ ρ₂) : u 1 = 0 := by
  have h := hu 1 1
  simp only [mul_one, map_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one] at h
  exact right_eq_add.mp h

/-- A cocycle represents `0` in `ExtCohomology` iff it belongs to `coboundarySubmodule`. -/
theorem extClass_eq_zero_iff (z : cocycleSubmodule ρ₁ ρ₂) :
    extClass ρ₁ ρ₂ z = 0 ↔ z.val ∈ coboundarySubmodule ρ₁ ρ₂ := by
  rw [extClass, LinearMap.comp_apply, LinearEquiv.coe_coe,
    map_eq_zero_iff _ (extQuotEquiv _ _).injective]
  exact Submodule.Quotient.mk_eq_zero (coboundaryInCocycle ρ₁ ρ₂)

/-- Any cocycle vanishing on all local inertia subgroups projects into `selExtSubmodule`. -/
theorem extClass_mem_selExtSubmodule {inertia : ι → Subgroup G} (z : cocycleSubmodule ρ₁ ρ₂)
    (hunram : ∀ (v : ι) {h : G}, h ∈ inertia v → z.val h = 0) :
    z ∈ selCocycleSubmodule ρ₁ ρ₂ inertia ∧ extClass ρ₁ ρ₂ z ∈ selExtSubmodule ρ₁ ρ₂ inertia :=
  ⟨hunram, ⟨z, hunram, rfl⟩⟩
end TwistedExtensionCohomology
section BellaicheChenevierExtensionTheorem
variable {G A B₀ C₀ k ι : Type*} [Group G] [CommRing A] [AddCommGroup B₀] [Module A B₀]
  [AddCommGroup C₀] [Module A C₀] [Field k] {d₁ d₂ : ℕ}

/-- Predicate that `ρ : G → GmaElem d₁ d₂ A B₀ C₀` is a unital multiplicative GMA representation. -/
def IsGmaRepresentation (φ : B₀ →ₗ[A] C₀ →ₗ[A] A) (ρ : G → GmaElem d₁ d₂ A B₀ C₀) : Prop :=
  ρ 1 = gmaOne d₁ d₂ A B₀ C₀ ∧ ∀ g h : G, ρ (g * h) = gmaMul φ (ρ g) (ρ h)
variable {φ : B₀ →ₗ[A] C₀ →ₗ[A] A} {π : A →+* k} {ρ : G → GmaElem d₁ d₂ A B₀ C₀}
  {ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) k}
  {ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) k}
/-- Canonical residual `GL_{d₁}(k)` and `GL_{d₂}(k)` representations when `I ≤ ker π`. -/
theorem exists_residual_gl_of_gmaRepresentation (hρ : IsGmaRepresentation φ ρ)
    (hI : reducibilityIdeal φ ≤ RingHom.ker π) :
    ∃ (ρ₁' : G →* Matrix.GeneralLinearGroup (Fin d₁) k)
      (ρ₂' : G →* Matrix.GeneralLinearGroup (Fin d₂) k),
      (∀ g : G, (ρ₁' g).val = (ρ g).ul.map π) ∧ (∀ g : G, (ρ₂' g).val = (ρ g).lr.map π) := by
  rcases hρ with ⟨h1, hmul⟩
  have hul_mul : ∀ g h : G, (ρ (g * h)).ul.map π = (ρ g).ul.map π * (ρ h).ul.map π := fun g h => by
    have hz : (pairUL φ (ρ g).ur (ρ h).ll).map π = 0 := Matrix.ext fun i m =>
      hI ((pair_entries_mem_reducibilityIdeal φ (ρ g).ur (ρ h).ll).1 i m)
    rw [hmul g h, gmaMul, show ((ρ g).ul * (ρ h).ul + pairUL φ (ρ g).ur (ρ h).ll).map π =
      ((ρ g).ul * (ρ h).ul).map π + (pairUL φ (ρ g).ur (ρ h).ll).map π from
      Matrix.ext fun _ _ => map_add π _ _, hz, add_zero, Matrix.map_mul]
  have hlr_mul : ∀ g h : G, (ρ (g * h)).lr.map π = (ρ g).lr.map π * (ρ h).lr.map π := fun g h => by
    have hz : (pairLR φ (ρ g).ll (ρ h).ur).map π = 0 := Matrix.ext fun i m =>
      hI ((pair_entries_mem_reducibilityIdeal φ (ρ h).ur (ρ g).ll).2 i m)
    rw [hmul g h, gmaMul, show (pairLR φ (ρ g).ll (ρ h).ur + (ρ g).lr * (ρ h).lr).map π =
      (pairLR φ (ρ g).ll (ρ h).ur).map π + ((ρ g).lr * (ρ h).lr).map π from
      Matrix.ext fun _ _ => map_add π _ _, hz, zero_add, Matrix.map_mul]
  have hul_one : (ρ 1).ul.map π = 1 := by rw [h1, gmaOne, ← RingHom.mapMatrix_apply, map_one]
  have hlr_one : (ρ 1).lr.map π = 1 := by rw [h1, gmaOne, ← RingHom.mapMatrix_apply, map_one]
  exact ⟨{
      toFun := fun g => ⟨(ρ g).ul.map π, (ρ g⁻¹).ul.map π,
        by rw [← hul_mul, mul_inv_cancel, hul_one], by rw [← hul_mul, inv_mul_cancel, hul_one]⟩
      map_one' := Units.ext hul_one
      map_mul' := fun g h => Units.ext (hul_mul g h) },
    { toFun := fun g => ⟨(ρ g).lr.map π, (ρ g⁻¹).lr.map π,
        by rw [← hlr_mul, mul_inv_cancel, hlr_one], by rw [← hlr_mul, inv_mul_cancel, hlr_one]⟩
      map_one' := Units.ext hlr_one
      map_mul' := fun g h => Units.ext (hlr_mul g h) }, fun _ => rfl, fun _ => rfl⟩

/-- Any `π`-semilinear quotient `q : B₀ →ₛₗ[π] k` annihilates `I • B₀` when `I ≤ ker π`. -/
theorem semilinear_apply_pairing_smul_eq_zero (hI : reducibilityIdeal φ ≤ RingHom.ker π)
    (q : B₀ →ₛₗ[π] k) (b b' : B₀) (c : C₀) : q (φ b c • b') = 0 := by
  rw [map_smulₛₗ, show π (φ b c) = 0 from hI (apply_mem_reducibilityIdeal φ b c), zero_smul]

/-- Projected `(1, 2)`-block map `u_q(g) = q_*(ρ₁₂(g)) ρ₂(g)⁻¹` attached to `(ρ, ρ₂, q)`. -/
def gmaProjCocycle (ρ : G → GmaElem d₁ d₂ A B₀ C₀)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) k) (q : B₀ →ₛₗ[π] k) (g : G) :
    Matrix (Fin d₁) (Fin d₂) k :=
  ((ρ g).ur.map q) * ((ρ₂ g)⁻¹).val

/-- The projected `(1, 2)`-block map `gmaProjCocycle ρ ρ₂ q` satisfies the twisted 1-cocycle
identity and belongs to `cocycleSubmodule ρ₁ ρ₂`. -/
theorem gmaProjCocycle_mem_cocycleSubmodule (hρ : IsGmaRepresentation φ ρ)
    (hρ₁ : ∀ g : G, (ρ₁ g).val = (ρ g).ul.map π) (hρ₂ : ∀ g : G, (ρ₂ g).val = (ρ g).lr.map π)
    (q : B₀ →ₛₗ[π] k) : gmaProjCocycle ρ ρ₂ q ∈ cocycleSubmodule ρ₁ ρ₂ := fun g h => by
  have hur : ((ρ (g * h)).ur).map q =
      (ρ₁ g).val * ((ρ h).ur.map q) + ((ρ g).ur.map q) * (ρ₂ h).val := by
    rw [hρ.2 g h, hρ₁ g, hρ₂ h]
    refine Matrix.ext fun i j => ?_
    simp only [gmaMul, Matrix.map_apply, Matrix.of_apply, map_add, map_sum, map_smulₛₗ,
      smul_eq_mul, Matrix.add_apply, Matrix.mul_apply]
    rw [show (∑ m, π ((ρ h).lr m j) * q ((ρ g).ur i m)) = ∑ m, q ((ρ g).ur i m) * π ((ρ h).lr m j)
      from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  simp only [gmaProjCocycle, hur, map_mul, mul_inv_rev, Units.val_mul, Matrix.add_mul,
    Matrix.mul_assoc]
  rw [show (ρ₂ h).val * (((ρ₂ h)⁻¹).val * ((ρ₂ g)⁻¹).val) = ((ρ₂ g)⁻¹).val by
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul], add_comm]

omit [AddCommGroup C₀] [Module A C₀] in
/-- Exact coboundary splitting characterization for `[u_q]` in `ExtCohomology ρ₁ ρ₂`. -/
theorem extClass_gmaProjCocycle_eq_zero_iff {q : B₀ →ₛₗ[π] k}
    (hmem : gmaProjCocycle ρ ρ₂ q ∈ cocycleSubmodule ρ₁ ρ₂) :
    extClass ρ₁ ρ₂ ⟨gmaProjCocycle ρ ρ₂ q, hmem⟩ = 0 ↔
      ∃ M : Matrix (Fin d₁) (Fin d₂) k,
        ∀ g : G, (ρ g).ur.map q = (ρ₁ g).val * M - M * (ρ₂ g).val := by
  rw [extClass_eq_zero_iff]
  refine ⟨fun ⟨M, hM⟩ => ⟨M, fun g => ?_⟩, fun ⟨M, hM⟩ => ⟨M, funext fun g => ?_⟩⟩
  · have hg : (ρ₁ g).val * M * ((ρ₂ g)⁻¹).val - M = ((ρ g).ur.map q) * ((ρ₂ g)⁻¹).val :=
      congr_fun hM g
    calc (ρ g).ur.map q
        = (((ρ g).ur.map q) * ((ρ₂ g)⁻¹).val) * (ρ₂ g).val := by
          rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      _ = ((ρ₁ g).val * M * ((ρ₂ g)⁻¹).val - M) * (ρ₂ g).val := by rw [← hg]
      _ = (ρ₁ g).val * M - M * (ρ₂ g).val := by
          rw [Matrix.sub_mul, Matrix.mul_assoc ((ρ₁ g).val * M), Units.inv_mul, Matrix.mul_one]
  · simp only [coboundaryMap, LinearMap.coe_mk, AddHom.coe_mk, gmaProjCocycle, hM g,
      Matrix.sub_mul, Matrix.mul_assoc M, Units.mul_inv, Matrix.mul_one]

omit [AddCommGroup C₀] [Module A C₀] in
/-- If `g₀ : G` has row `i₀` of `ρ₁(g₀)` equal to `μ • e_{i₀}` and column `j₀` of `ρ₂(g₀)⁻¹`
equal to `μ⁻¹ • e_{j₀}` (`μ ≠ 0`) with `(u_q g₀) i₀ j₀ ≠ 0`, then `[u_q] ≠ 0` in
`ExtCohomology ρ₁ ρ₂`. -/
theorem extClass_proj_ne_zero_of_eigen_corner {q : B₀ →ₛₗ[π] k}
    (hmem : gmaProjCocycle ρ ρ₂ q ∈ cocycleSubmodule ρ₁ ρ₂) {g₀ : G} {i₀ : Fin d₁} {j₀ : Fin d₂}
    {μ : k} (hμ : μ ≠ 0) (hrow : ∀ l : Fin d₁, (ρ₁ g₀).val i₀ l = if l = i₀ then μ else 0)
    (hcol : ∀ m : Fin d₂, ((ρ₂ g₀)⁻¹).val m j₀ = if m = j₀ then μ⁻¹ else 0)
    (hne : gmaProjCocycle ρ ρ₂ q g₀ i₀ j₀ ≠ 0) :
    extClass ρ₁ ρ₂ ⟨gmaProjCocycle ρ ρ₂ q, hmem⟩ ≠ 0 := fun hzero => by
  rcases (extClass_eq_zero_iff _).mp hzero with ⟨M, hM⟩
  have hg := congr_fun (congr_fun (congr_fun hM g₀) i₀) j₀
  have hcob : coboundaryMap ρ₁ ρ₂ M g₀ i₀ j₀ = 0 := by
    simp only [coboundaryMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.mul_apply,
      hrow, hcol, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite,
      mul_zero]
    rw [mul_right_comm, mul_inv_cancel₀ hμ, one_mul, sub_self]
  exact hne (hcob ▸ hg).symm

/-- Given a supplied element `g₀ ∈ ker ρ₁ ∩ ker ρ₂` with `(ρ g₀).ur.map q ≠ 0`, if
`(ρ h).ur.map q = 0` for all `v` and `h ∈ inertia v`, then `[u_q]` is a nonzero class in
`selExtSubmodule ρ₁ ρ₂ inertia`, whence `1 ≤ Module.rank k (selExtSubmodule ρ₁ ρ₂ inertia)`. -/
theorem selExt_rank_and_finrank_pos_of_gma_ker {inertia : ι → Subgroup G} {q : B₀ →ₛₗ[π] k}
    (hρ : IsGmaRepresentation φ ρ) (hρ₁ : ∀ g : G, (ρ₁ g).val = (ρ g).ul.map π)
    (hρ₂ : ∀ g : G, (ρ₂ g).val = (ρ g).lr.map π) {g₀ : G} (hg₁ : (ρ₁ g₀).val = 1)
    (hg₂ : (ρ₂ g₀).val = 1) (hg_ur : (ρ g₀).ur.map q ≠ 0)
    (hunram : ∀ (v : ι) {h : G}, h ∈ inertia v → (ρ h).ur.map q = 0) :
    extClass ρ₁ ρ₂ ⟨gmaProjCocycle ρ ρ₂ q, gmaProjCocycle_mem_cocycleSubmodule hρ hρ₁ hρ₂ q⟩ ∈
      selExtSubmodule ρ₁ ρ₂ inertia ∧
    extClass ρ₁ ρ₂ ⟨gmaProjCocycle ρ ρ₂ q, gmaProjCocycle_mem_cocycleSubmodule hρ hρ₁ hρ₂ q⟩ ≠ 0 ∧
    1 ≤ Module.rank k (selExtSubmodule ρ₁ ρ₂ inertia) := by
  let hmem := gmaProjCocycle_mem_cocycleSubmodule hρ hρ₁ hρ₂ q
  have hu₂ : ρ₂ g₀ = 1 := Units.ext hg₂
  have hinv₂ : ((ρ₂ g₀)⁻¹).val = 1 := by rw [hu₂, inv_one, Units.val_one]
  have hu_g0 : gmaProjCocycle ρ ρ₂ q g₀ = (ρ g₀).ur.map q := by
    simp only [gmaProjCocycle, hinv₂, Matrix.mul_one]
  have hex : ∃ i₀ j₀, gmaProjCocycle ρ ρ₂ q g₀ i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg_ur (hu_g0 ▸ Matrix.ext hall)
  rcases hex with ⟨i₀, j₀, hij⟩
  have hne : extClass ρ₁ ρ₂ ⟨gmaProjCocycle ρ ρ₂ q, hmem⟩ ≠ 0 :=
    extClass_proj_ne_zero_of_eigen_corner hmem one_ne_zero
      (fun l => by simp only [hg₁, Matrix.one_apply, @eq_comm _ i₀ l])
      (fun m => by rw [hinv₂, inv_one, Matrix.one_apply]) hij
  have hsel : extClass ρ₁ ρ₂ ⟨gmaProjCocycle ρ ρ₂ q, hmem⟩ ∈ selExtSubmodule ρ₁ ρ₂ inertia :=
    (extClass_mem_selExtSubmodule ⟨gmaProjCocycle ρ ρ₂ q, hmem⟩ fun v _ hh => by
      change ((ρ _).ur.map q) * ((ρ₂ _)⁻¹).val = 0
      rw [hunram v hh, Matrix.zero_mul]).2
  have hpos : 0 < Module.rank k (selExtSubmodule ρ₁ ρ₂ inertia) :=
    rank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hsel⟩, fun h0 => hne (congr_arg Subtype.val h0)⟩
  exact ⟨hsel, hne, Cardinal.one_le_iff_pos.mpr hpos⟩

/-- Finite-dimensional Selmer rank lower bound `1 ≤ Module.finrank k (selExtSubmodule)`. -/
theorem one_le_finrank_selExt_of_ne_zero {inertia : ι → Subgroup G}
    [Module.Finite k (selExtSubmodule ρ₁ ρ₂ inertia)] {c : ExtCohomology ρ₁ ρ₂}
    (hc : c ∈ selExtSubmodule ρ₁ ρ₂ inertia) (hne : c ≠ 0) :
    1 ≤ Module.finrank k (selExtSubmodule ρ₁ ρ₂ inertia) :=
  Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨c, hc⟩, fun h0 => hne (congr_arg Subtype.val h0)⟩)

end BellaicheChenevierExtensionTheorem

section GroundRealizations

/-- Primality witness for `3`, providing the field structure on `ZMod 3`. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- **Ground Realization 1**: `ℤ`-bilinear pairing `φ(b, c) = 3 * b * c`. -/
def intS3Pairing : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun b c => 3 * b * c) (fun _ _ _ => by ring)
    (fun r b c => show 3 * (r * b) * c = r * (3 * b * c) by ring) (fun _ _ _ => by ring)
    (fun r b c => show 3 * b * (r * c) = r * (3 * b * c) by ring)

/-- Closed `(2, 2)`-block GMA representation of `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)` on `ℤ`. -/
def intS3GmaRep (g : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) : GmaElem 2 2 ℤ ℤ ℤ where
  ul := Matrix.of ![![(![1, 1, -2] : Fin 3 → ℤ) (g.1⁻¹ 0), 0],
    ![0, if g.2 0 = 0 then 1 else -1]]
  ur := Matrix.of ![![(![0, 1, -1] : Fin 3 → ℤ) (g.1⁻¹ 0), 0], ![0, 0]]
  ll := Matrix.of ![![if g.1⁻¹ 1 = 2 ∧ g.1⁻¹ 0 ≠ 2 then -1
    else if g.1⁻¹ 1 ≠ 2 ∧ g.1⁻¹ 0 = 2 then 1 else 0, 0], ![0, 0]]
  lr := Matrix.of ![![(![0, 1, -1] : Fin 3 → ℤ) (g.1⁻¹ 1) -
      (![0, 1, -1] : Fin 3 → ℤ) (g.1⁻¹ 0), 0],
    ![0, (Equiv.Perm.sign g.1 : ℤ) * (if g.2 0 = 0 then 1 else -1)]]

/-- First residual `GL_2(ZMod 3)` representation of `intS3GmaRep`. -/
def intS3ResRepLeft :
    (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) where
  toFun g := ⟨Matrix.of ![![1, 0], ![0, if g.2 0 = 0 then 1 else -1]],
    Matrix.of ![![1, 0], ![0, if g.2 0 = 0 then 1 else -1]],
    (show ∀ τ : Equiv.Perm (Fin 2), Matrix.of ![![(1 : ZMod 3), 0], ![0, if τ 0 = 0 then 1 else -1]]
      * Matrix.of ![![1, 0], ![0, if τ 0 = 0 then 1 else -1]] = 1 by decide) g.2,
    (show ∀ τ : Equiv.Perm (Fin 2), Matrix.of ![![(1 : ZMod 3), 0], ![0, if τ 0 = 0 then 1 else -1]]
      * Matrix.of ![![1, 0], ![0, if τ 0 = 0 then 1 else -1]] = 1 by decide) g.2⟩
  map_one' := Units.ext (by decide)
  map_mul' g h := Units.ext ((show ∀ a b : Equiv.Perm (Fin 2),
    Matrix.of ![![(1 : ZMod 3), 0], ![0, if (a * b) 0 = 0 then 1 else -1]] =
    Matrix.of ![![1, 0], ![0, if a 0 = 0 then 1 else -1]] *
    Matrix.of ![![1, 0], ![0, if b 0 = 0 then 1 else -1]] by decide) g.2 h.2)

/-- Second residual `GL_2(ZMod 3)` representation of `intS3GmaRep`. -/
def intS3ResRepRight :
    (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  let F : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2) → Matrix (Fin 2) (Fin 2) (ZMod 3) := fun g =>
    Matrix.of ![![(![0, 1, -1] : Fin 3 → ZMod 3) (g.1⁻¹ 1) -
        (![0, 1, -1] : Fin 3 → ZMod 3) (g.1⁻¹ 0), 0],
      ![0, ((Equiv.Perm.sign g.1 : ℤ) : ZMod 3) * (if g.2 0 = 0 then 1 else -1)]]
  have hsq : ∀ g, F g * F g = 1 := by
    dsimp only [F]
    clear F
    decide
  have hmul : ∀ a b, F (a * b) = F a * F b := by
    clear hsq
    dsimp only [F]
    clear F
    decide
  { toFun := fun g => ⟨F g, F g, hsq g, hsq g⟩,
    map_one' := Units.ext (by
      change F 1 = 1
      clear hsq hmul
      dsimp only [F]
      clear F
      decide),
    map_mul' := fun g h => Units.ext (hmul g h) }

/-- Canonical mod-3 semilinear projection `ℤ →ₛₗ[Int.castRingHom (ZMod 3)] ZMod 3`. -/
def intModThreeProj : ℤ →ₛₗ[Int.castRingHom (ZMod 3)] ZMod 3 :=
  { toFun := fun n => (n : ZMod 3), map_add' := Int.cast_add,
    map_smul' := fun _ _ => by simp only [smul_eq_mul, Int.cast_mul, Int.coe_castRingHom] }

/-- Order-4 local inertia subgroup family `{h | h.1 0 = 0}` inside `S₃ × S₂`. -/
def intS3Inertia (_ : Fin 2) : Subgroup (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) where
  carrier := {h | h.1 0 = 0}
  one_mem' := rfl
  mul_mem' {x _} hx hy := (congr_arg x.1 hy).trans hx
  inv_mem' {x} hx := x.1.injective ((Equiv.apply_symm_apply x.1 0).trans hx.symm)

/-- Closed verification of **Ground Realization 1** (`intS3GmaRep` over `ℤ` mod `3`). -/
theorem intS3GmaRep_ground_selmer_pos :
    ⊥ < reducibilityIdeal intS3Pairing ∧ reducibilityIdeal intS3Pairing < ⊤ ∧
    IsGmaRepresentation intS3Pairing intS3GmaRep ∧
    1 ≤ Module.finrank (ZMod 3)
      (selExtSubmodule intS3ResRepLeft intS3ResRepRight intS3Inertia) := by
  have hbot : ⊥ < reducibilityIdeal intS3Pairing := bot_lt_iff_ne_bot.mpr fun hb => by
    have hm := apply_mem_reducibilityIdeal intS3Pairing 1 1
    rw [hb, Ideal.mem_bot] at hm
    norm_num [intS3Pairing] at hm
  have hle3 : reducibilityIdeal intS3Pairing ≤ Ideal.span {(3 : ℤ)} :=
    Ideal.span_le.mpr fun _ ⟨p, hp⟩ => hp ▸ Ideal.mem_span_singleton.mpr
      ⟨p.1 * p.2, show 3 * p.1 * p.2 = 3 * (p.1 * p.2) by ring⟩
  have htop : reducibilityIdeal intS3Pairing < ⊤ := lt_top_iff_ne_top.mpr fun ht => by
    have h1 : (1 : ℤ) ∈ Ideal.span {(3 : ℤ)} := hle3 (ht.symm ▸ Submodule.mem_top)
    rcases Ideal.mem_span_singleton.mp h1 with ⟨k, hk⟩
    omega
  have hrep : IsGmaRepresentation intS3Pairing intS3GmaRep :=
    ⟨gmaElem_ext (by decide) (by decide) (by decide) (by decide), fun g h => gmaElem_ext
      ((show ∀ a b, (intS3GmaRep (a * b)).ul = (gmaMul intS3Pairing (intS3GmaRep a)
        (intS3GmaRep b)).ul by decide) g h)
      ((show ∀ a b, (intS3GmaRep (a * b)).ur = (gmaMul intS3Pairing (intS3GmaRep a)
        (intS3GmaRep b)).ur by decide) g h)
      ((show ∀ a b, (intS3GmaRep (a * b)).ll = (gmaMul intS3Pairing (intS3GmaRep a)
        (intS3GmaRep b)).ll by decide) g h)
      ((show ∀ a b, (intS3GmaRep (a * b)).lr = (gmaMul intS3Pairing (intS3GmaRep a)
        (intS3GmaRep b)).lr by decide) g h)⟩
  have hρ₁ : ∀ g, (intS3ResRepLeft g).val = (intS3GmaRep g).ul.map (Int.castRingHom (ZMod 3)) :=
    by decide
  have hρ₂ : ∀ g, (intS3ResRepRight g).val = (intS3GmaRep g).lr.map (Int.castRingHom (ZMod 3)) :=
    by decide
  let g₀ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2) := (Equiv.swap 0 1 * Equiv.swap 1 2, 1)
  have hgur : (intS3GmaRep g₀).ur.map intModThreeProj ≠ 0 :=
    fun h0 => absurd (congr_fun (congr_fun h0 0) 0) (by decide)
  have hunram : ∀ (v : Fin 2) {h : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)},
      h ∈ intS3Inertia v → (intS3GmaRep h).ur.map intModThreeProj = 0 := fun _ h hh =>
    (show ∀ x : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2),
      x.1 0 = 0 → (intS3GmaRep x).ur.map intModThreeProj = 0 by decide) h hh
  have hmain := selExt_rank_and_finrank_pos_of_gma_ker hrep hρ₁ hρ₂ (by decide) (by decide)
    hgur hunram
  exact ⟨hbot, htop, hrep, one_le_finrank_selExt_of_ne_zero hmain.1 hmain.2.1⟩

/-- Associativity, intertwining disjointness, and non-scalarity of Ground Realization 1. -/
theorem intS3GmaRep_associative_and_nonscalar :
    IsGmaAssociative intS3Pairing ∧ IsIntertwiningFree intS3ResRepLeft intS3ResRepRight ∧
    (∃ g, ∀ c : ZMod 3, (intS3ResRepLeft g).val ≠ Matrix.scalar (Fin 2) c) ∧
    (∃ g, ∀ c : ZMod 3, (intS3ResRepRight g).val ≠ Matrix.scalar (Fin 2) c) := by
  refine ⟨⟨fun b b' c => show 3 * b * c * b' = 3 * b' * c * b by ring,
      fun c c' b => show 3 * b * c * c' = 3 * b * c' * c by ring⟩, fun M hM => ?_,
    ⟨(1, Equiv.swap 0 1), fun c hc =>
      absurd ((congr_fun (congr_fun hc 0) 0).trans (congr_fun (congr_fun hc 1) 1).symm)
        (by decide)⟩,
    ⟨(1, Equiv.swap 0 1), fun c hc =>
      absurd ((congr_fun (congr_fun hc 0) 0).trans (congr_fun (congr_fun hc 1) 1).symm)
        (by decide)⟩⟩
  have h1 : (intS3ResRepLeft (Equiv.swap 1 2, 1)).val = 1 := by decide
  have h2 : (intS3ResRepRight (Equiv.swap 1 2, 1)).val = -1 := by decide
  have ht := hM (Equiv.swap 1 2, 1)
  rw [h1, h2, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one] at ht
  exact Matrix.ext fun i j => (show ∀ x : ZMod 3, x = -x → x = 0 by decide) (M i j)
    (congr_fun (congr_fun ht i) j)

/-- **Ground Realization 2**: `ℚ[X]`-bilinear pairing `φ(b, c) = X * b * c` over `Polynomial ℚ`. -/
noncomputable def polyQPairing :
    Polynomial ℚ →ₗ[Polynomial ℚ] Polynomial ℚ →ₗ[Polynomial ℚ] Polynomial ℚ :=
  LinearMap.mk₂ (Polynomial ℚ) (fun b c => Polynomial.X * b * c) (fun _ _ _ => by ring)
    (fun r b c => show Polynomial.X * (r * b) * c = r * (Polynomial.X * b * c) by ring)
    (fun _ _ _ => by ring)
    (fun r b c => show Polynomial.X * b * (r * c) = r * (Polynomial.X * b * c) by ring)

/-- Closed `(2, 3)`-block GMA family on `Multiplicative ℤ × Equiv.Perm (Fin 3)` over `ℚ[X]`. -/
noncomputable def polyQGmaRep (g : Multiplicative ℤ × Equiv.Perm (Fin 3)) :
    GmaElem 2 3 (Polynomial ℚ) (Polynomial ℚ) (Polynomial ℚ) where
  ul := Matrix.diagonal fun i : Fin 2 =>
    if i = 0 then 1 + ((Multiplicative.toAdd g.1 : ℤ) : Polynomial ℚ) * Polynomial.X
    else ((Equiv.Perm.sign g.2 : ℤ) : Polynomial ℚ)
  ur := Matrix.of fun i j =>
    if i = 0 then if j = 0 then ((Multiplicative.toAdd g.1 : ℤ) : Polynomial ℚ) else 0 else 0
  ll := Matrix.of fun i j => if i = 0 then
    if j = 0 then -((Multiplicative.toAdd g.1 : ℤ) : Polynomial ℚ) * Polynomial.X else 0 else 0
  lr := Matrix.diagonal fun j : Fin 3 =>
    if j = 0 then 1 - ((Multiplicative.toAdd g.1 : ℤ) : Polynomial ℚ) * Polynomial.X
    else if j = 1 then ((Equiv.Perm.sign g.2 : ℤ) : Polynomial ℚ) else 1

/-- First residual `GL_2(ℚ)` representation of `polyQGmaRep` at `X = 0`. -/
def polyQResRepLeft :
    (Multiplicative ℤ × Equiv.Perm (Fin 3)) →* Matrix.GeneralLinearGroup (Fin 2) ℚ where
  toFun g :=
    let d : Fin 2 → ℚ := fun i => if i = 0 then 1 else ((Equiv.Perm.sign g.2 : ℤ) : ℚ)
    have h : Matrix.diagonal d * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congr_arg Matrix.diagonal (funext fun i => ?_)
      simp only [d]
      split_ifs
      all_goals simp only [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        Int.cast_one, one_mul]
    ⟨Matrix.diagonal d, Matrix.diagonal d, h, h⟩
  map_one' := Units.ext (by
    change Matrix.diagonal _ = 1
    rw [← Matrix.diagonal_one]
    exact congr_arg Matrix.diagonal (funext fun _ =>
      by simp only [Prod.snd_one, map_one, Units.val_one, Int.cast_one, ite_self]))
  map_mul' g h := Units.ext (by
    simp only [Units.val_mul, Matrix.diagonal_mul_diagonal]
    exact congr_arg Matrix.diagonal (funext fun _ => by
      simp only [Prod.snd_mul, map_mul, Units.val_mul, Int.cast_mul]
      split_ifs
      all_goals ring))

/-- Second residual `GL_3(ℚ)` representation of `polyQGmaRep` at `X = 0`. -/
def polyQResRepRight :
    (Multiplicative ℤ × Equiv.Perm (Fin 3)) →* Matrix.GeneralLinearGroup (Fin 3) ℚ where
  toFun g :=
    let d : Fin 3 → ℚ := fun j =>
      if j = 0 then 1 else if j = 1 then ((Equiv.Perm.sign g.2 : ℤ) : ℚ) else 1
    have h : Matrix.diagonal d * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congr_arg Matrix.diagonal (funext fun j => ?_)
      simp only [d]
      split_ifs
      all_goals simp only [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        Int.cast_one, one_mul]
    ⟨Matrix.diagonal d, Matrix.diagonal d, h, h⟩
  map_one' := Units.ext (by
    change Matrix.diagonal _ = 1
    rw [← Matrix.diagonal_one]
    exact congr_arg Matrix.diagonal (funext fun _ =>
      by simp only [Prod.snd_one, map_one, Units.val_one, Int.cast_one, ite_self]))
  map_mul' g h := Units.ext (by
    simp only [Units.val_mul, Matrix.diagonal_mul_diagonal]
    exact congr_arg Matrix.diagonal (funext fun _ => by
      simp only [Prod.snd_mul, map_mul, Units.val_mul, Int.cast_mul]
      split_ifs
      all_goals ring))

/-- Specialization semilinear projection `Polynomial ℚ →ₛₗ[evalRingHom 0] ℚ` at `X = 0`. -/
noncomputable def polyEvalZeroProj : Polynomial ℚ →ₛₗ[Polynomial.evalRingHom (0 : ℚ)] ℚ :=
  { toFun := fun p => p.eval 0, map_add' := fun _ _ => Polynomial.eval_add,
    map_smul' := fun _ _ => by simp only [smul_eq_mul, Polynomial.eval_mul,
      Polynomial.coe_evalRingHom] }

/-- Local inertia subgroup family `{1} × Equiv.Perm (Fin 3)` for `polyQGmaRep`. -/
def polyQInertia (_ : Fin 2) : Subgroup (Multiplicative ℤ × Equiv.Perm (Fin 3)) :=
  MonoidHom.range (MonoidHom.inr (Multiplicative ℤ) (Equiv.Perm (Fin 3)))

/-- Closed verification of **Ground Realization 2** (`polyQGmaRep` over `Polynomial ℚ`). -/
theorem polyQGmaRep_ground_selmer_pos :
    ⊥ < reducibilityIdeal polyQPairing ∧ reducibilityIdeal polyQPairing < ⊤ ∧
    IsGmaRepresentation polyQPairing polyQGmaRep ∧
    1 ≤ Module.rank ℚ (selExtSubmodule polyQResRepLeft polyQResRepRight polyQInertia) := by
  have hbot : ⊥ < reducibilityIdeal polyQPairing := bot_lt_iff_ne_bot.mpr fun hb => by
    have hm : Polynomial.X * 1 * 1 ∈ reducibilityIdeal polyQPairing :=
      apply_mem_reducibilityIdeal polyQPairing 1 1
    rw [mul_one, mul_one, hb, Ideal.mem_bot] at hm
    exact Polynomial.X_ne_zero hm
  have hleX : reducibilityIdeal polyQPairing ≤ Ideal.span {Polynomial.X} :=
    Ideal.span_le.mpr fun _ ⟨p, hp⟩ => hp ▸ Ideal.mem_span_singleton.mpr
      ⟨p.1 * p.2, show Polynomial.X * p.1 * p.2 = Polynomial.X * (p.1 * p.2) by ring⟩
  have htop : reducibilityIdeal polyQPairing < ⊤ := lt_top_iff_ne_top.mpr fun ht => by
    have h1 : (1 : Polynomial ℚ) ∈ Ideal.span {Polynomial.X} := hleX (ht.symm ▸ Submodule.mem_top)
    rcases Ideal.mem_span_singleton.mp h1 with ⟨q, hq⟩
    have hev := congr_arg (Polynomial.eval 0) hq
    simp only [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev
    norm_num at hev
  have hrep : IsGmaRepresentation polyQPairing polyQGmaRep := by
    refine ⟨gmaElem_ext
      (Matrix.ext fun _ _ => by simp only [polyQGmaRep, gmaOne, Matrix.diagonal_apply,
        Matrix.one_apply, Prod.fst_one, Prod.snd_one, toAdd_one, Int.cast_zero, zero_mul, add_zero,
        map_one, Units.val_one, Int.cast_one, ite_self])
      (Matrix.ext fun _ _ => by simp only [polyQGmaRep, gmaOne, Prod.fst_one, toAdd_one,
        Int.cast_zero, ite_self, Matrix.of_apply, Matrix.zero_apply])
      (Matrix.ext fun _ _ => by simp only [polyQGmaRep, gmaOne, Prod.fst_one, toAdd_one,
        Int.cast_zero, neg_zero, zero_mul, ite_self, Matrix.of_apply, Matrix.zero_apply])
      (Matrix.ext fun _ _ => by simp only [polyQGmaRep, gmaOne, Matrix.diagonal_apply,
        Matrix.one_apply, Prod.fst_one, Prod.snd_one, toAdd_one, Int.cast_zero, zero_mul, sub_zero,
        map_one, Units.val_one, Int.cast_one, ite_self]),
      fun g h => gmaElem_ext (Matrix.ext fun i k => ?_) (Matrix.ext fun i j => ?_)
        (Matrix.ext fun i j => ?_) (Matrix.ext fun i k => ?_)⟩
    · by_cases hik : i = k
      · subst hik
        simp only [polyQGmaRep, gmaMul, pairUL, polyQPairing, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.of_apply, LinearMap.mk₂_apply,
          Fin.sum_univ_three, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, Prod.fst_mul, Prod.snd_mul,
          toAdd_mul, Int.cast_add, map_mul, Units.val_mul, Int.cast_mul]
        split_ifs
        all_goals ring
      · simp only [polyQGmaRep, gmaMul, pairUL, polyQPairing, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply_ne _ hik, Matrix.add_apply, Matrix.of_apply, LinearMap.mk₂_apply,
          Fin.sum_univ_three, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, zero_add]
        split_ifs with hi hk
        · exact False.elim (hik (hi.trans hk.symm))
        all_goals ring
    · simp only [polyQGmaRep, gmaMul, Matrix.diagonal_apply, smul_eq_mul, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.of_apply,
        Prod.fst_mul, toAdd_mul, Int.cast_add]
      split_ifs
      all_goals ring
    · simp only [polyQGmaRep, gmaMul, Matrix.diagonal_apply, smul_eq_mul, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.of_apply,
        Prod.fst_mul, toAdd_mul, Int.cast_add]
      split_ifs
      all_goals ring
    · by_cases hik : i = k
      · subst hik
        simp only [polyQGmaRep, gmaMul, pairLR, polyQPairing, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.of_apply, LinearMap.mk₂_apply,
          Fin.sum_univ_two, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
          Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, map_mul, Units.val_mul, Int.cast_mul]
        split_ifs
        all_goals ring
      · simp only [polyQGmaRep, gmaMul, pairLR, polyQPairing, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply_ne _ hik, Matrix.add_apply, Matrix.of_apply, LinearMap.mk₂_apply,
          Fin.sum_univ_two, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, add_zero]
        split_ifs with hk hi
        · exact False.elim (hik (hi.trans hk.symm))
        all_goals ring
  have hρ₁ : ∀ g, (polyQResRepLeft g).val =
      (polyQGmaRep g).ul.map (Polynomial.evalRingHom (0 : ℚ)) := fun g =>
    Matrix.ext fun i j => by
      simp only [polyQResRepLeft, polyQGmaRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_apply,
        Matrix.diagonal_apply, Polynomial.coe_evalRingHom, apply_ite (Polynomial.eval (0 : ℚ)),
        Polynomial.eval_zero, Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_intCast, Polynomial.eval_X, mul_zero, add_zero]
  have hρ₂ : ∀ g, (polyQResRepRight g).val =
      (polyQGmaRep g).lr.map (Polynomial.evalRingHom (0 : ℚ)) := fun g =>
    Matrix.ext fun i j => by
      simp only [polyQResRepRight, polyQGmaRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_apply,
        Matrix.diagonal_apply, Polynomial.coe_evalRingHom, apply_ite (Polynomial.eval (0 : ℚ)),
        Polynomial.eval_zero, Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_intCast, Polynomial.eval_X, mul_zero, sub_zero]
  let g₀ : Multiplicative ℤ × Equiv.Perm (Fin 3) := (Multiplicative.ofAdd 1, 1)
  have hg₁ : (polyQResRepLeft g₀).val = 1 := congr_arg Units.val (map_one polyQResRepLeft)
  have hg₂ : (polyQResRepRight g₀).val = 1 := congr_arg Units.val (map_one polyQResRepRight)
  have hgur : (polyQGmaRep g₀).ur.map polyEvalZeroProj ≠ 0 := fun h0 => by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp only [g₀, polyQGmaRep, polyEvalZeroProj, toAdd_ofAdd, Int.cast_one, ↓reduceIte,
      Matrix.map_apply, Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_one,
      Matrix.zero_apply, one_ne_zero] at h00
  have hunram : ∀ (v : Fin 2) {h : Multiplicative ℤ × Equiv.Perm (Fin 3)},
      h ∈ polyQInertia v → (polyQGmaRep h).ur.map polyEvalZeroProj = 0 := by
    rintro _ _ ⟨_, rfl⟩
    exact Matrix.ext fun _ _ => by
      simp only [MonoidHom.inr_apply, polyQGmaRep, polyEvalZeroProj, toAdd_one, Int.cast_zero,
        ite_self, Matrix.map_apply, Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Polynomial.eval_zero, Matrix.zero_apply]
  exact ⟨hbot, htop, hrep,
    (selExt_rank_and_finrank_pos_of_gma_ker hrep hρ₁ hρ₂ hg₁ hg₂ hgur hunram).2.2⟩

/-- **Ground Realization 3**: semisimple product ring pairing on `ZMod 5 × ZMod 3`. -/
def prodFieldPairing :
    (ZMod 5 × ZMod 3) →ₗ[ZMod 5 × ZMod 3] (ZMod 5 × ZMod 3) →ₗ[ZMod 5 × ZMod 3]
      (ZMod 5 × ZMod 3) :=
  LinearMap.mk₂ (ZMod 5 × ZMod 3) (fun b c => (b.1 * c.1, 0))
    (fun b₁ b₂ c => Prod.ext (add_mul b₁.1 b₂.1 c.1) (add_zero 0).symm)
    (fun r b c => Prod.ext (mul_assoc r.1 b.1 c.1) (mul_zero r.2).symm)
    (fun b c₁ c₂ => Prod.ext (mul_add b.1 c₁.1 c₂.1) (add_zero 0).symm)
    (fun r b c => Prod.ext (mul_left_comm b.1 r.1 c.1) (mul_zero r.2).symm)

/-- Closed `(3, 2)`-block GMA representation on `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)` over
`ZMod 5 × ZMod 3`. -/
def prodFieldGmaRep (g : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) :
    GmaElem 3 2 (ZMod 5 × ZMod 3) (ZMod 5 × ZMod 3) (ZMod 5 × ZMod 3) where
  ul := Matrix.of ![![((intS3GmaRep g).ul 0 0 : ZMod 5 × ZMod 3), 0, 0],
    ![0, ((intS3GmaRep g).ul 1 1 : ZMod 5 × ZMod 3), 0], ![0, 0, 1]]
  ur := Matrix.of ![![((intS3GmaRep g).ur 0 0 : ZMod 5 × ZMod 3), 0], ![0, 0], ![0, 0]]
  ll := Matrix.of ![![(3 * ((intS3GmaRep g).ll 0 0 : ZMod 5),
      ((intS3GmaRep g).ll 0 0 : ZMod 3)), 0, 0], ![0, 0, 0]]
  lr := Matrix.of ![![((intS3GmaRep g).lr 0 0 : ZMod 5 × ZMod 3), 0],
    ![0, ((intS3GmaRep g).lr 1 1 : ZMod 5 × ZMod 3)]]

/-- First residual `GL_3(ZMod 3)` representation of `prodFieldGmaRep` along `RingHom.snd`. -/
def prodFieldResRepLeft :
    (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) →* Matrix.GeneralLinearGroup (Fin 3) (ZMod 3) where
  toFun g := ⟨Matrix.of ![![1, 0, 0], ![0, (intS3ResRepLeft g).val 1 1, 0], ![0, 0, 1]],
    Matrix.of ![![1, 0, 0], ![0, (intS3ResRepLeft g).val 1 1, 0], ![0, 0, 1]],
    (show ∀ x, Matrix.of ![![1, 0, 0], ![0, (intS3ResRepLeft x).val 1 1, 0], ![0, 0, 1]] *
      Matrix.of ![![1, 0, 0], ![0, (intS3ResRepLeft x).val 1 1, 0], ![0, 0, 1]] = 1 by decide) g,
    (show ∀ x, Matrix.of ![![1, 0, 0], ![0, (intS3ResRepLeft x).val 1 1, 0], ![0, 0, 1]] *
      Matrix.of ![![1, 0, 0], ![0, (intS3ResRepLeft x).val 1 1, 0], ![0, 0, 1]] = 1 by decide) g⟩
  map_one' := Units.ext (by decide)
  map_mul' g h := Units.ext ((show ∀ a b,
    Matrix.of ![![1, 0, 0], ![0, (intS3ResRepLeft (a * b)).val 1 1, 0], ![0, 0, 1]] =
    Matrix.of ![![1, 0, 0], ![0, (intS3ResRepLeft a).val 1 1, 0], ![0, 0, 1]] *
    Matrix.of ![![1, 0, 0], ![0, (intS3ResRepLeft b).val 1 1, 0], ![0, 0, 1]] by decide) g h)

/-- Second projection semilinear map `ZMod 5 × ZMod 3 →ₛₗ[RingHom.snd] ZMod 3`. -/
def prodFieldSndProj : (ZMod 5 × ZMod 3) →ₛₗ[RingHom.snd (ZMod 5) (ZMod 3)] ZMod 3 :=
  { toFun := Prod.snd, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Closed verification of **Ground Realization 3** (`prodFieldGmaRep` in block rank `(3, 2)`). -/
theorem prodFieldGmaRep_ground_selmer_pos :
    ⊥ < reducibilityIdeal prodFieldPairing ∧ reducibilityIdeal prodFieldPairing < ⊤ ∧
    IsGmaRepresentation prodFieldPairing prodFieldGmaRep ∧
    1 ≤ Module.finrank (ZMod 3)
      (selExtSubmodule prodFieldResRepLeft intS3ResRepRight intS3Inertia) := by
  have hbot : ⊥ < reducibilityIdeal prodFieldPairing := bot_lt_iff_ne_bot.mpr fun hb => by
    have hm := apply_mem_reducibilityIdeal prodFieldPairing (1, 0) (1, 0)
    rw [hb, Ideal.mem_bot] at hm
    exact absurd hm (by decide)
  have hker : reducibilityIdeal prodFieldPairing ≤ RingHom.ker (RingHom.snd (ZMod 5) (ZMod 3)) :=
    Ideal.span_le.mpr fun _ ⟨_, hp⟩ => hp ▸ rfl
  have htop : reducibilityIdeal prodFieldPairing < ⊤ := lt_top_iff_ne_top.mpr fun ht => by
    have h1 : ((1 : ZMod 5), (1 : ZMod 3)) ∈ RingHom.ker (RingHom.snd (ZMod 5) (ZMod 3)) :=
      hker (ht.symm ▸ Submodule.mem_top)
    exact one_ne_zero h1
  have hrep : IsGmaRepresentation prodFieldPairing prodFieldGmaRep :=
    ⟨gmaElem_ext (by decide) (by decide) (by decide) (by decide), fun g h => gmaElem_ext
      ((show ∀ a b, (prodFieldGmaRep (a * b)).ul = (gmaMul prodFieldPairing (prodFieldGmaRep a)
        (prodFieldGmaRep b)).ul by decide) g h)
      ((show ∀ a b, (prodFieldGmaRep (a * b)).ur = (gmaMul prodFieldPairing (prodFieldGmaRep a)
        (prodFieldGmaRep b)).ur by decide) g h)
      ((show ∀ a b, (prodFieldGmaRep (a * b)).ll = (gmaMul prodFieldPairing (prodFieldGmaRep a)
        (prodFieldGmaRep b)).ll by decide) g h)
      ((show ∀ a b, (prodFieldGmaRep (a * b)).lr = (gmaMul prodFieldPairing (prodFieldGmaRep a)
        (prodFieldGmaRep b)).lr by decide) g h)⟩
  have hρ₁ : ∀ g, (prodFieldResRepLeft g).val =
      (prodFieldGmaRep g).ul.map (RingHom.snd (ZMod 5) (ZMod 3)) := by decide
  have hρ₂ : ∀ g, (intS3ResRepRight g).val =
      (prodFieldGmaRep g).lr.map (RingHom.snd (ZMod 5) (ZMod 3)) := by decide
  let g₀ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2) := (Equiv.swap 0 1 * Equiv.swap 1 2, 1)
  have hgur : (prodFieldGmaRep g₀).ur.map prodFieldSndProj ≠ 0 :=
    fun h0 => absurd (congr_fun (congr_fun h0 0) 0) (by decide)
  have hunram : ∀ (v : Fin 2) {h : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)},
      h ∈ intS3Inertia v → (prodFieldGmaRep h).ur.map prodFieldSndProj = 0 := fun _ h hh =>
    (show ∀ x : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2),
      x.1 0 = 0 → (prodFieldGmaRep x).ur.map prodFieldSndProj = 0 by decide) h hh
  have hmain := selExt_rank_and_finrank_pos_of_gma_ker hrep hρ₁ hρ₂ (by decide) (by decide)
    hgur hunram
  exact ⟨hbot, htop, hrep, one_le_finrank_selExt_of_ne_zero hmain.1 hmain.2.1⟩

/-- Surjectivity of the three ground semilinear projections `intModThreeProj`, `polyEvalZeroProj`,
and `prodFieldSndProj`. -/
theorem ground_projections_surjective :
    Function.Surjective intModThreeProj ∧ Function.Surjective polyEvalZeroProj ∧
    Function.Surjective prodFieldSndProj :=
  ⟨fun y => ⟨y.val, ZMod.natCast_zmod_val y⟩, fun q => ⟨Polynomial.C q, Polynomial.eval_C⟩,
    fun y => ⟨(0, y), rfl⟩⟩

end GroundRealizations

section SharpnessCounterexamples

/-- Full matrix algebra multiplication pairing `A →ₗ[A] A →ₗ[A] A` (`B₀ = C₀ = A`). -/
def fullMulPairing (A : Type*) [CommRing A] : A →ₗ[A] A →ₗ[A] A := LinearMap.mul A A

/-- **Sharpness Counterexample 1 (Improper Reducibility Ideal `I = ⊤`)**:
For `fullMulPairing A`, `reducibilityIdeal = ⊤` and `A ⧸ I` is subsingleton. -/
theorem fullMulPairing_ideal_eq_top (A : Type*) [CommRing A] :
    reducibilityIdeal (fullMulPairing A) = ⊤ ∧
    Subsingleton (A ⧸ reducibilityIdeal (fullMulPairing A)) := by
  have htop : reducibilityIdeal (fullMulPairing A) = ⊤ :=
    reducibilityIdeal_eq_top_of_isUnit (fullMulPairing A) (b₀ := 1) (c₀ := 1) (by
      simp only [fullMulPairing, LinearMap.mul_apply', mul_one, isUnit_one])
  exact ⟨htop, htop ▸ Ideal.Quotient.subsingleton_iff.mpr rfl⟩

/-- Over any commutative ring `A`, no maximal ideal contains `reducibilityIdeal = ⊤`. -/
theorem not_exists_maximal_ge_fullMulPairing (A : Type*) [CommRing A] :
    ¬ ∃ m : Ideal A, m.IsMaximal ∧ reducibilityIdeal (fullMulPairing A) ≤ m :=
  fun ⟨_, hm, hle⟩ => hm.ne_top (top_le_iff.mp ((fullMulPairing_ideal_eq_top A).1 ▸ hle))

/-- Nilpotent ideal `(ε)` inside `DualNumber k = k[ε]/(ε²)`. -/
def dualEpsIdeal (k : Type*) [Field k] : Ideal (DualNumber k) := Ideal.span {DualNumber.eps}

/-- **Sharpness Counterexample 2 (Non-Reduced Nilpotent Ring `DualNumber k`)**:
`DualNumber k` is not reduced because `ε ≠ 0` satisfies `ε² = 0`. -/
theorem not_isReduced_dualNumber (k : Type*) [Field k] : ¬ IsReduced (DualNumber k) := fun _ => by
  have hsq : (DualNumber.eps : DualNumber k) ^ 2 = 0 := by rw [sq, DualNumber.eps_mul_eps]
  exact one_ne_zero (congr_arg TrivSqZeroExt.snd (eq_zero_of_pow_eq_zero hsq))

/-- Nontriviality of `dualEpsIdeal k` alongside vanishing reducibility ideal `⊥`. -/
theorem reducibilityIdeal_dualEpsIdeal_eq_bot (k : Type*) [Field k] :
    Nontrivial (dualEpsIdeal k) ∧
    reducibilityIdeal (idealGmaPairing (dualEpsIdeal k) (dualEpsIdeal k)) = ⊥ := by
  have heps_ne : (DualNumber.eps : DualNumber k) ≠ 0 := fun hz =>
    one_ne_zero (congr_arg TrivSqZeroExt.snd hz)
  refine ⟨⟨⟨0, Submodule.zero_mem _⟩, ⟨DualNumber.eps, Ideal.subset_span rfl⟩,
    fun h => heps_ne (congr_arg Subtype.val h).symm⟩, ?_⟩
  rw [reducibilityIdeal_idealGmaPairing, dualEpsIdeal, Ideal.span_mul_span]
  simp only [Set.singleton_mul_singleton, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]

/-- Inner unipotent conjugation `[[1, -M], [0, 1]] · diag(ρ₁, ρ₂) · [[1, M], [0, 1]]`. -/
def conjSplitGmaRep {G k : Type*} [Group G] [Field k] {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) k)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) k)
    (M : Matrix (Fin d₁) (Fin d₂) k) (g : G) : GmaElem d₁ d₂ k k k :=
  ⟨(ρ₁ g).val, (ρ₁ g).val * M - M * (ρ₂ g).val, 0, (ρ₂ g).val⟩

/-- **Sharpness Counterexample 3 (Inner-Conjugation Coboundary Collapse)**: projected cocycle equals
`coboundaryMap ρ₁ ρ₂ M` and vanishes in `ExtCohomology ρ₁ ρ₂`. -/
theorem extClass_conjSplitGmaRep_eq_zero {G k : Type*} [Group G] [Field k] {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) k)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) k) (M : Matrix (Fin d₁) (Fin d₂) k) :
    IsGmaRepresentation 0 (conjSplitGmaRep ρ₁ ρ₂ M) ∧
    gmaProjCocycle (conjSplitGmaRep ρ₁ ρ₂ M) ρ₂ LinearMap.id = coboundaryMap ρ₁ ρ₂ M ∧
    ∀ (hmem : gmaProjCocycle (conjSplitGmaRep ρ₁ ρ₂ M) ρ₂ LinearMap.id ∈ cocycleSubmodule ρ₁ ρ₂),
      extClass ρ₁ ρ₂ ⟨gmaProjCocycle (conjSplitGmaRep ρ₁ ρ₂ M) ρ₂ LinearMap.id, hmem⟩ = 0 := by
  have hcoc : gmaProjCocycle (conjSplitGmaRep ρ₁ ρ₂ M) ρ₂ LinearMap.id = coboundaryMap ρ₁ ρ₂ M :=
    funext fun g => by
      simp only [gmaProjCocycle, conjSplitGmaRep, LinearMap.id_coe, Matrix.map_id, coboundaryMap,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_mul, Matrix.mul_assoc, Units.mul_inv,
        Matrix.mul_one]
  refine ⟨⟨gmaElem_ext (by simp only [conjSplitGmaRep, map_one, Units.val_one, gmaOne])
    (by simp only [conjSplitGmaRep, map_one, Units.val_one, Matrix.one_mul, Matrix.mul_one,
      sub_self, gmaOne]) rfl (by simp only [conjSplitGmaRep, map_one, Units.val_one, gmaOne]),
    fun g h => gmaElem_ext
      (Matrix.ext fun _ _ => by simp only [conjSplitGmaRep, gmaMul, pairUL, map_mul, Units.val_mul,
        LinearMap.zero_apply, Finset.sum_const_zero, Matrix.add_apply, Matrix.of_apply, add_zero])
      (Matrix.ext fun i j => ?_)
      (Matrix.ext fun _ _ => by simp only [conjSplitGmaRep, gmaMul, Matrix.of_apply,
        Matrix.zero_apply, smul_zero, Finset.sum_const_zero, add_zero])
      (Matrix.ext fun _ _ => by simp only [conjSplitGmaRep, gmaMul, pairLR, map_mul, Units.val_mul,
        LinearMap.zero_apply, Finset.sum_const_zero, Matrix.add_apply, Matrix.of_apply,
        zero_add])⟩, hcoc, fun _ => (extClass_eq_zero_iff _).mpr ⟨M, hcoc.symm⟩⟩
  have hb : (conjSplitGmaRep ρ₁ ρ₂ M (g * h)).ur =
      (ρ₁ g).val * (conjSplitGmaRep ρ₁ ρ₂ M h).ur +
      (conjSplitGmaRep ρ₁ ρ₂ M g).ur * (ρ₂ h).val := by
    simp only [conjSplitGmaRep, map_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  rw [hb]
  simp only [conjSplitGmaRep, gmaMul, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
    smul_eq_mul]
  rw [show ∑ m, (ρ₂ h).val m j * ((ρ₁ g).val * M - M * (ρ₂ g).val) i m =
    ∑ m, ((ρ₁ g).val * M - M * (ρ₂ g).val) i m * (ρ₂ h).val m j from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _]

/-- Concrete `(2, 2)` realization where `conjSplitGmaRep` has nonzero `(1, 2)`-block yet lies in
`coboundarySubmodule`. -/
theorem exists_ur_ne_zero_conjSplit_coboundary :
    ∃ (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (g₀ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)),
      (conjSplitGmaRep intS3ResRepLeft intS3ResRepRight M g₀).ur ≠ 0 ∧
      gmaProjCocycle (conjSplitGmaRep intS3ResRepLeft intS3ResRepRight M) intS3ResRepRight
        LinearMap.id ∈ coboundarySubmodule intS3ResRepLeft intS3ResRepRight := by
  refine ⟨1, (Equiv.swap 1 2, 1), fun h0 => absurd (congr_fun (congr_fun h0 0) 0) (by decide), ?_⟩
  rw [(extClass_conjSplitGmaRep_eq_zero intS3ResRepLeft intS3ResRepRight 1).2.1]
  exact ⟨1, rfl⟩

end SharpnessCounterexamples

end NumberTheory.GaloisRepresentations.GmaReducibExtens
