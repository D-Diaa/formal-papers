module

public import PaperLib.Algebra.Lie.Frobenius.Basic
public import Mathlib.RingTheory.LaurentSeries
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Polynomial and Formal Power-Series Deformations of Frobenius Lie Algebras

This module formalizes parameterized Lie brackets, single- and multi-parameter polynomial
deformations, and formal power-series / Laurent-series deformations of Lie algebras, establishing
upper semicontinuity of the Lie algebra index and stability of the Frobenius property under
polynomial and formal deformations.

## Main declarations

* **Parameterized Lie brackets**: `LieAlgebra.IsLieBracket`, `LieAlgebra.OfLieBracket`,
  `LieAlgebra.OfLieBracket.linearEquiv`, `LieAlgebra.OfLieBracket.pullDual`,
  `LieAlgebra.det_fromBlocks_symplectic`, `LieAlgebra.det_sumElim_eq_one_of_darboux`.
* **Polynomial & multi-parameter semicontinuity**: `LieAlgebra.polyBracketEval`,
  `LieAlgebra.darbouxGramDetPoly`, `LieAlgebra.darbouxGramDetPoly_eval_zero`,
  `LieAlgebra.darbouxGramDetPoly_ne_zero`, `LieAlgebra.finite_setOf_darbouxGramDetPoly_eq_zero`,
  `LieAlgebra.ncard_setOf_darbouxGramDetPoly_eq_zero_le`,
  `LieAlgebra.functionalIndex_le_of_darbouxGramDetPoly_ne_zero`,
  `LieAlgebra.index_le_of_darbouxGramDetPoly_ne_zero`,
  `LieAlgebra.exists_darbouxGramDetPoly_index_le`,
  `LieAlgebra.isFrobenius_of_darbouxGramDetPoly_ne_zero`,
  `LieAlgebra.exists_darbouxGramDetPoly_isFrobenius`,
  `LieAlgebra.mvPolyBracketEval`, `LieAlgebra.darbouxGramDetMvPoly`,
  `LieAlgebra.index_le_of_darbouxGramDetMvPoly_ne_zero`,
  `LieAlgebra.exists_darbouxGramDetMvPoly_index_le`,
  `LieAlgebra.isFrobenius_of_darbouxGramDetMvPoly_ne_zero`.
* **Formal power-series & Laurent-series deformations**: `FormalSeriesModule`,
  `FormalSeriesModule.basis`, `FormalSeriesModule.formalBracket`,
  `LieAlgebra.IsFormalDeformation`, `LieAlgebra.FormalDeformation`,
  `LieAlgebra.FormalDeformation.isUnit_det_kirillovForm_iff`,
  `LieAlgebra.FormalDeformation.isFrobeniusFunctional_iff`,
  `LieAlgebra.FormalDeformation.isFrobenius_iff`,
  `LieAlgebra.FormalDeformation.isFrobenius`,
  `LieAlgebra.FormalDeformation.laurentExtension`,
  `LieAlgebra.FormalDeformation.finrank_laurentExtension`,
  `LieAlgebra.FormalDeformation.index_laurentExtension_le`,
  `LieAlgebra.FormalDeformation.isFrobenius_laurentExtension`.
-/

@[expose] public section

open scoped Matrix Polynomial PowerSeries LaurentSeries TensorProduct
open Module (Dual Basis finrank)
open LinearMap (BilinForm)

/-! ### Part 1: Parameterized Lie Brackets and Symplectic Darboux Determinants -/

namespace LieAlgebra

section ParameterizedBracket

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Predicate asserting that an `R`-bilinear map `μ : V →ₗ[R] V →ₗ[R] V` satisfies the Lie
bracket axioms: alternating (`μ x x = 0`) and cyclic Jacobi identity. -/
def IsLieBracket (μ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  (∀ x : V, μ x x = 0) ∧ ∀ x y z : V, μ x (μ y z) + μ y (μ z x) + μ z (μ x y) = 0

/-- Definitional unfolding of `LieAlgebra.IsLieBracket`. -/
theorem isLieBracket_def (μ : V →ₗ[R] V →ₗ[R] V) :
    IsLieBracket μ =
      ((∀ x : V, μ x x = 0) ∧ ∀ x y z : V, μ x (μ y z) + μ y (μ z x) + μ z (μ x y) = 0) :=
  rfl

/-- Characterization of `LieAlgebra.IsLieBracket`. -/
@[simp, grind =] theorem isLieBracket_iff (μ : V →ₗ[R] V →ₗ[R] V) :
    IsLieBracket μ ↔
      (∀ x : V, μ x x = 0) ∧ ∀ x y z : V, μ x (μ y z) + μ y (μ z x) + μ z (μ x y) = 0 :=
  Iff.rfl

/-- Skew-symmetry `μ y x = -μ x y` for any Lie bracket `μ`. -/
theorem IsLieBracket.skew {μ : V →ₗ[R] V →ₗ[R] V} (hμ : IsLieBracket μ) (x y : V) :
    μ y x = -μ x y := by
  have h := hμ.1 (x + y)
  simp only [map_add, LinearMap.add_apply, hμ.1 x, hμ.1 y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (add_comm (μ x y) (μ y x) ▸ h)

/-- Leibniz identity `μ x (μ y z) = μ (μ x y) z + μ y (μ x z)` for any Lie bracket `μ`. -/
theorem IsLieBracket.leibniz {μ : V →ₗ[R] V →ₗ[R] V} (hμ : IsLieBracket μ) (x y z : V) :
    μ x (μ y z) = μ (μ x y) z + μ y (μ x z) := by
  have h := hμ.2 x y z
  rw [hμ.skew x z, map_neg, hμ.skew (μ x y) z] at h
  exact eq_of_sub_eq_zero (by rw [← h]; abel)

/-- The zero bilinear map is a Lie bracket (the abelian Lie algebra). -/
theorem isLieBracket_zero : IsLieBracket (0 : V →ₗ[R] V →ₗ[R] V) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- The Lie bracket of an existing `LieAlgebra R L` satisfies `IsLieBracket`. -/
theorem isLieBracket_ad {L : Type*} [LieRing L] [LieAlgebra R L] :
    IsLieBracket (LieAlgebra.ad R L : L →ₗ[R] L →ₗ[R] L) :=
  ⟨fun x ↦ lie_self x, fun x y z ↦ by
    change ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0
    rw [leibniz_lie x y z, ← lie_skew ⁅x, y⁆ z, ← lie_skew z x, lie_neg]
    abel⟩

/-- Negative witness for `IsLieBracket`: ring multiplication on any nontrivial commutative ring `R`
is not alternating (`1 * 1 = 1 ≠ 0`) and hence fails `IsLieBracket`. -/
theorem not_isLieBracket_mul [Nontrivial R] : ¬ IsLieBracket (LinearMap.mul R R) :=
  fun h ↦ one_ne_zero (α := R) (by simpa using h.1 (1 : R))

/-- Type synonym equipping an `R`-module `V` with the Lie algebra structure determined by a
Lie bracket `μ : V →ₗ[R] V →ₗ[R] V` (`hμ : IsLieBracket μ`). -/
structure OfLieBracket {μ : V →ₗ[R] V →ₗ[R] V} (hμ : IsLieBracket μ) where
  /-- The underlying vector in `V`. -/
  toVal : V

namespace OfLieBracket

variable {μ : V →ₗ[R] V →ₗ[R] V} {hμ : IsLieBracket μ}

/-- Extensionality for `OfLieBracket hμ`. -/
@[ext] theorem ext {x y : OfLieBracket hμ} (h : x.toVal = y.toVal) : x = y := by
  cases x; cases y; congr

/-- Constructor `V → OfLieBracket hμ`. -/
def ofVal (v : V) : OfLieBracket hμ := ⟨v⟩

@[simp, grind =] theorem toVal_ofVal (v : V) : (ofVal (hμ := hμ) v).toVal = v := rfl

@[simp, grind =] theorem ofVal_toVal (x : OfLieBracket hμ) : ofVal x.toVal = x := rfl

/-- Underlying set equivalence `OfLieBracket hμ ≃ V`. -/
def toValEquiv (hμ : IsLieBracket μ) : OfLieBracket hμ ≃ V where
  toFun x := x.toVal
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Additive group structure on `OfLieBracket hμ` transported from `V`. -/
instance instAddCommGroup : AddCommGroup (OfLieBracket hμ) :=
  (toValEquiv hμ).addCommGroup

@[simp] theorem toVal_zero : (0 : OfLieBracket hμ).toVal = 0 := rfl

@[simp] theorem toVal_add (x y : OfLieBracket hμ) : (x + y).toVal = x.toVal + y.toVal := rfl

@[simp] theorem toVal_neg (x : OfLieBracket hμ) : (-x).toVal = -x.toVal := rfl

@[simp] theorem toVal_sub (x y : OfLieBracket hμ) : (x - y).toVal = x.toVal - y.toVal := rfl

/-- `R`-module structure on `OfLieBracket hμ` transported from `V`. -/
instance instModule : Module R (OfLieBracket hμ) :=
  { toValEquiv hμ with map_add' _ _ := rfl : OfLieBracket hμ ≃+ V }.module R

@[simp] theorem toVal_smul (c : R) (x : OfLieBracket hμ) : (c • x).toVal = c • x.toVal := rfl

/-- Lie bracket operation on `OfLieBracket hμ` given by `μ`. -/
instance instBracket : Bracket (OfLieBracket hμ) (OfLieBracket hμ) :=
  ⟨fun x y ↦ ⟨μ x.toVal y.toVal⟩⟩

@[simp, grind =] theorem toVal_bracket (x y : OfLieBracket hμ) :
    ⁅x, y⁆.toVal = μ x.toVal y.toVal := rfl

/-- `LieRing` structure on `OfLieBracket hμ` induced by `hμ : IsLieBracket μ`. -/
instance instLieRing : LieRing (OfLieBracket hμ) where
  add_lie x y z := ext (by simp)
  lie_add x y z := ext (by simp)
  lie_self x := ext (hμ.1 x.toVal)
  leibniz_lie x y z := ext (hμ.leibniz x.toVal y.toVal z.toVal)

/-- `LieAlgebra R` structure on `OfLieBracket hμ` induced by `R`-bilinearity of `μ`. -/
instance instLieAlgebra : LieAlgebra R (OfLieBracket hμ) where
  lie_smul c x y := ext (by simp)

/-- Canonical `R`-linear equivalence `OfLieBracket hμ ≃ₗ[R] V`. -/
def linearEquiv (hμ : IsLieBracket μ) : OfLieBracket hμ ≃ₗ[R] V where
  toFun x := x.toVal
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem linearEquiv_apply (x : OfLieBracket hμ) :
    linearEquiv hμ x = x.toVal := rfl

@[simp, grind =] theorem linearEquiv_symm_apply (v : V) :
    (linearEquiv hμ).symm v = ⟨v⟩ := rfl

/-- Finite generation of `OfLieBracket hμ` over `R` inherited from `V`. -/
instance instFinite [Module.Finite R V] : Module.Finite R (OfLieBracket hμ) :=
  Module.Finite.equiv (linearEquiv hμ).symm

/-- Dimension equality `finrank R (OfLieBracket hμ) = finrank R V`. -/
theorem finrank_eq : finrank R (OfLieBracket hμ) = finrank R V :=
  (linearEquiv hμ).finrank_eq

/-- Pullback of a functional `F : Dual R V` to `Dual R (OfLieBracket hμ)`. -/
def pullDual (hμ : IsLieBracket μ) (F : Dual R V) : Dual R (OfLieBracket hμ) :=
  F.comp (linearEquiv hμ).toLinearMap

@[simp, grind =] theorem pullDual_apply (F : Dual R V) (x : OfLieBracket hμ) :
    pullDual hμ F x = F x.toVal := rfl

theorem kirillovForm_pullDual_apply (F : Dual R V) (x y : OfLieBracket hμ) :
    (pullDual hμ F).kirillovForm x y = F (μ x.toVal y.toVal) := by
  rw [Dual.kirillovForm_apply, pullDual_apply, toVal_bracket]

end OfLieBracket

/-- For any commutative ring `R` and `m : ℕ`, the `(2 * m) × (2 * m)` standard symplectic block
matrix `Matrix.fromBlocks 0 1 (-1) 0` has determinant `1`. -/
theorem det_fromBlocks_symplectic (m : ℕ) :
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R)
      (1 : Matrix (Fin m) (Fin m) R) (-1) 0).det = 1 := by
  let L₁ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin m) R) (-1) 1
  let U₁ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin m) (Fin m) R) 0 1
  have hfac :
      Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin m) (Fin m) R) (-1) 0 =
        L₁ * U₁ * L₁ := by
    simp [L₁, U₁, Matrix.fromBlocks_multiply]
  have hL : L₁.det = 1 := by simp [L₁]
  have hU : U₁.det = 1 := by simp [U₁]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, hL, hU, mul_one, mul_one]

/-- If `B : BilinForm R M` is alternating and `x, y : Fin m → M` satisfy the Darboux relations
`B (x i) (y j) = if i = j then 1 else 0`, `B (x i) (x j) = 0`, `B (y i) (y j) = 0`, then the
`(2 * m) × (2 * m)` Gram matrix of `Sum.elim x y` under `B` has determinant `1`. -/
theorem det_sumElim_eq_one_of_darboux {M : Type*} [AddCommGroup M] [Module R M]
    {B : BilinForm R M} (hB : B.IsAlt) {m : ℕ} (x y : Fin m → M)
    (hxy : ∀ i j, B (x i) (y j) = if i = j then 1 else 0)
    (hxx : ∀ i j, B (x i) (x j) = 0)
    (hyy : ∀ i j, B (y i) (y j) = 0) :
    Matrix.det (Matrix.of fun a b : Fin m ⊕ Fin m ↦ B (Sum.elim x y a) (Sum.elim x y b)) = 1 := by
  have heq : (Matrix.of fun a b : Fin m ⊕ Fin m ↦ B (Sum.elim x y a) (Sum.elim x y b)) =
      Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R)
        (1 : Matrix (Fin m) (Fin m) R) (-1) 0 := by
    ext (i | i) (j | j)
    · exact hxx i j
    · exact (hxy i j).trans Matrix.one_apply.symm
    · simp only [Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁,
        Matrix.neg_apply, ← hB.neg_eq (x j) (y i), hxy j i, Matrix.one_apply, eq_comm]
    · exact hyy i j
  rw [heq, det_fromBlocks_symplectic]

end ParameterizedBracket

/-! ### Part 2: Polynomial and Multi-Parameter Deformation Upper Semicontinuity -/

section PolynomialDeformation

variable {R K V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Evaluate a polynomial family of bilinear maps `μ : ℕ →₀ (V →ₗ[R] V →ₗ[R] V)` at `t : R`:
`∑ k ∈ μ.support, t ^ k • μ k`. -/
noncomputable def polyBracketEval (μ : ℕ →₀ (V →ₗ[R] V →ₗ[R] V)) (t : R) :
    V →ₗ[R] V →ₗ[R] V :=
  μ.sum fun k b ↦ t ^ k • b

/-- Definitional unfolding of `LieAlgebra.polyBracketEval`. -/
theorem polyBracketEval_def (μ : ℕ →₀ (V →ₗ[R] V →ₗ[R] V)) (t : R) :
    polyBracketEval μ t = μ.sum fun k b ↦ t ^ k • b := rfl

@[simp, grind =] theorem polyBracketEval_apply (μ : ℕ →₀ (V →ₗ[R] V →ₗ[R] V)) (t : R) (x y : V) :
    polyBracketEval μ t x y = ∑ k ∈ μ.support, t ^ k • μ k x y := by
  simp [polyBracketEval, Finsupp.sum, LinearMap.sum_apply]

@[simp] theorem polyBracketEval_zero (μ : ℕ →₀ (V →ₗ[R] V →ₗ[R] V)) :
    polyBracketEval μ (0 : R) = μ 0 := by
  ext x y
  rw [polyBracketEval_apply]
  by_cases h0 : (0 : ℕ) ∈ μ.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [zero_pow hk]
    · intro h; exact (h h0).elim
  · rw [Finsupp.notMem_support_iff.mp h0, LinearMap.zero_apply, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : k ≠ 0 := fun h ↦ h0 (h ▸ hk)
    simp [zero_pow hk0]

/-- The Darboux Gram polynomial matrix for a polynomial family `μ`, functional `F : Dual R V`,
and tuple `w : ι → V`: entry `(a, b)` is `∑ k ∈ μ.support, C (F (μ k (w a) (w b))) * X ^ k`. -/
noncomputable def darbouxGramPolyMatrix {ι : Type*} (μ : ℕ →₀ (V →ₗ[R] V →ₗ[R] V))
    (F : Dual R V) (w : ι → V) : Matrix ι ι R[X] :=
  Matrix.of fun a b ↦ ∑ k ∈ μ.support, Polynomial.C (F (μ k (w a) (w b))) * Polynomial.X ^ k

/-- The Darboux Gram determinant polynomial `det (darbouxGramPolyMatrix μ F w) ∈ R[X]`. -/
noncomputable def darbouxGramDetPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℕ →₀ (V →ₗ[R] V →ₗ[R] V)) (F : Dual R V) (w : ι → V) : R[X] :=
  (darbouxGramPolyMatrix μ F w).det

/-- Definitional unfolding of `LieAlgebra.darbouxGramDetPoly`. -/
theorem darbouxGramDetPoly_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℕ →₀ (V →ₗ[R] V →ₗ[R] V)) (F : Dual R V) (w : ι → V) :
    darbouxGramDetPoly μ F w = (darbouxGramPolyMatrix μ F w).det := rfl

/-- Evaluating `darbouxGramDetPoly μ F w` at `t : R` yields
`det (F (polyBracketEval μ t (w a) (w b)))`. -/
theorem eval_darbouxGramDetPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℕ →₀ (V →ₗ[R] V →ₗ[R] V)) (F : Dual R V) (w : ι → V) (t : R) :
    (darbouxGramDetPoly μ F w).eval t =
      (Matrix.of fun a b ↦ F (polyBracketEval μ t (w a) (w b))).det := by
  rw [darbouxGramDetPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext a b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, darbouxGramPolyMatrix, Matrix.of_apply,
    Matrix.of_apply, map_sum, polyBracketEval_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
    map_smul, smul_eq_mul, mul_comm]

/-- For a Darboux tuple `(x, y)` of `(μ 0, F)`, `darbouxGramDetPoly μ F (Sum.elim x y)` evaluates
to `1` at `t = 0`. -/
theorem darbouxGramDetPoly_eval_zero (μ : ℕ →₀ (V →ₗ[R] V →ₗ[R] V)) (h₀ : IsLieBracket (μ 0))
    (F : Dual R V) {m : ℕ} (x y : Fin m → V)
    (hxy : ∀ i j, F (μ 0 (x i) (y j)) = if i = j then 1 else 0)
    (hxx : ∀ i j, F (μ 0 (x i) (x j)) = 0)
    (hyy : ∀ i j, F (μ 0 (y i) (y j)) = 0) :
    (darbouxGramDetPoly μ F (Sum.elim x y)).eval 0 = 1 := by
  rw [eval_darbouxGramDetPoly]
  have hmat : (Matrix.of fun a b : Fin m ⊕ Fin m ↦
      F (polyBracketEval μ 0 (Sum.elim x y a) (Sum.elim x y b))) =
      Matrix.of fun a b : Fin m ⊕ Fin m ↦
        (OfLieBracket.pullDual h₀ F).kirillovForm
          (Sum.elim (OfLieBracket.ofVal ∘ x) (OfLieBracket.ofVal ∘ y) a)
          (Sum.elim (OfLieBracket.ofVal ∘ x) (OfLieBracket.ofVal ∘ y) b) := by
    ext (i | i) (j | j) <;> simp
  rw [hmat]
  exact det_sumElim_eq_one_of_darboux (OfLieBracket.pullDual h₀ F).isAlt_kirillovForm
    (OfLieBracket.ofVal ∘ x) (OfLieBracket.ofVal ∘ y)
    (fun i j ↦ by simpa using hxy i j)
    (fun i j ↦ by simpa using hxx i j)
    (fun i j ↦ by simpa using hyy i j)

/-- Over a nontrivial commutative ring `R`, the Darboux Gram determinant polynomial is nonzero. -/
theorem darbouxGramDetPoly_ne_zero [Nontrivial R] (μ : ℕ →₀ (V →ₗ[R] V →ₗ[R] V))
    (h₀ : IsLieBracket (μ 0)) (F : Dual R V) {m : ℕ} (x y : Fin m → V)
    (hxy : ∀ i j, F (μ 0 (x i) (y j)) = if i = j then 1 else 0)
    (hxx : ∀ i j, F (μ 0 (x i) (x j)) = 0)
    (hyy : ∀ i j, F (μ 0 (y i) (y j)) = 0) :
    darbouxGramDetPoly μ F (Sum.elim x y) ≠ 0 := by
  intro h0
  have hev := darbouxGramDetPoly_eval_zero μ h₀ F x y hxy hxx hyy
  rw [h0, Polynomial.eval_zero] at hev
  exact zero_ne_one hev

section FieldPolyRoots
variable [Field K] [Module K V]

/-- The zero locus `{t : K | (darbouxGramDetPoly μ F (Sum.elim x y)).eval t = 0}` is finite. -/
theorem finite_setOf_darbouxGramDetPoly_eq_zero (μ : ℕ →₀ (V →ₗ[K] V →ₗ[K] V))
    (h₀ : IsLieBracket (μ 0)) (F : Dual K V) {m : ℕ} (x y : Fin m → V)
    (hxy : ∀ i j, F (μ 0 (x i) (y j)) = if i = j then 1 else 0)
    (hxx : ∀ i j, F (μ 0 (x i) (x j)) = 0)
    (hyy : ∀ i j, F (μ 0 (y i) (y j)) = 0) :
    {t : K | (darbouxGramDetPoly μ F (Sum.elim x y)).eval t = 0}.Finite :=
  Polynomial.finite_setOfPred_isRoot (darbouxGramDetPoly_ne_zero μ h₀ F x y hxy hxx hyy)

/-- The number of roots of `darbouxGramDetPoly` in `K` is at most its `natDegree`. -/
theorem ncard_setOf_darbouxGramDetPoly_eq_zero_le (μ : ℕ →₀ (V →ₗ[K] V →ₗ[K] V))
    (h₀ : IsLieBracket (μ 0)) (F : Dual K V) {m : ℕ} (x y : Fin m → V)
    (hxy : ∀ i j, F (μ 0 (x i) (y j)) = if i = j then 1 else 0)
    (hxx : ∀ i j, F (μ 0 (x i) (x j)) = 0)
    (hyy : ∀ i j, F (μ 0 (y i) (y j)) = 0) :
    {t : K | (darbouxGramDetPoly μ F (Sum.elim x y)).eval t = 0}.ncard ≤
      (darbouxGramDetPoly μ F (Sum.elim x y)).natDegree := by
  classical
  set P := darbouxGramDetPoly μ F (Sum.elim x y)
  have hP0 : P ≠ 0 := darbouxGramDetPoly_ne_zero μ h₀ F x y hxy hxx hyy
  have hfin : {t : K | P.eval t = 0}.Finite := Polynomial.finite_setOfPred_isRoot hP0
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hsub : hfin.toFinset.val ≤ P.roots := by
    rw [Multiset.le_iff_subset hfin.toFinset.nodup]
    intro t ht
    have ht' : t ∈ hfin.toFinset := ht
    rw [Set.Finite.mem_toFinset] at ht'
    exact (Polynomial.mem_roots hP0).mpr ht'
  exact (Multiset.card_le_card hsub).trans (Polynomial.card_roots' P)

end FieldPolyRoots

section FieldPoly
variable [Field K] [Module K V] [FiniteDimensional K V]

/-- **Polynomial deformation upper semicontinuity (functional index)**: whenever
`darbouxGramDetPoly μ F w` does not vanish at `t` and `polyBracketEval μ t` is a Lie bracket,
`functionalIndex (pullDual ht F) ≤ functionalIndex (pullDual h₀ F)`. -/
theorem functionalIndex_le_functionalIndex_of_darbouxGramDetPoly_ne_zero
    (μ : ℕ →₀ (V →ₗ[K] V →ₗ[K] V)) (h₀ : IsLieBracket (μ 0)) (F : Dual K V)
    {m : ℕ} (w : Fin m ⊕ Fin m → V)
    (hdim : 2 * m + functionalIndex (OfLieBracket.pullDual h₀ F) = finrank K V)
    {t : K} (ht : IsLieBracket (polyBracketEval μ t))
    (hdet : (darbouxGramDetPoly μ F w).eval t ≠ 0) :
    functionalIndex (OfLieBracket.pullDual ht F) ≤
      functionalIndex (OfLieBracket.pullDual h₀ F) := by
  rw [eval_darbouxGramDetPoly] at hdet
  have hcard := card_add_functionalIndex_le_of_isUnit_gram_det (OfLieBracket.pullDual ht F)
    (OfLieBracket.ofVal ∘ w) (by simpa using hdet.isUnit)
  rw [Fintype.card_sum, Fintype.card_fin, OfLieBracket.finrank_eq] at hcard
  omega

/-- **Polynomial deformation upper semicontinuity (index functional)**: for an index functional
`hF : IsIndexFunctional (pullDual h₀ F)`, whenever `darbouxGramDetPoly μ F w` does not vanish at `t`
and `polyBracketEval μ t` is a Lie bracket,
`functionalIndex (pullDual ht F) ≤ index K (OfLieBracket h₀)`. -/
theorem functionalIndex_le_of_darbouxGramDetPoly_ne_zero (μ : ℕ →₀ (V →ₗ[K] V →ₗ[K] V))
    (h₀ : IsLieBracket (μ 0)) (F : Dual K V) (hF : IsIndexFunctional (OfLieBracket.pullDual h₀ F))
    {m : ℕ} (w : Fin m ⊕ Fin m → V)
    (hdim : 2 * m + functionalIndex (OfLieBracket.pullDual h₀ F) = finrank K V)
    {t : K} (ht : IsLieBracket (polyBracketEval μ t))
    (hdet : (darbouxGramDetPoly μ F w).eval t ≠ 0) :
    functionalIndex (OfLieBracket.pullDual ht F) ≤ index K (OfLieBracket h₀) := by
  rw [← (isIndexFunctional_def _).mp hF]
  exact functionalIndex_le_functionalIndex_of_darbouxGramDetPoly_ne_zero μ h₀ F w hdim ht hdet

/-- **Polynomial deformation upper semicontinuity (Lie algebra index)**: for any `t : K` outside
the finite zero locus of `darbouxGramDetPoly`,
`index K (OfLieBracket ht) ≤ index K (OfLieBracket h₀)`. -/
theorem index_le_of_darbouxGramDetPoly_ne_zero (μ : ℕ →₀ (V →ₗ[K] V →ₗ[K] V))
    (h₀ : IsLieBracket (μ 0)) (F : Dual K V) (hF : IsIndexFunctional (OfLieBracket.pullDual h₀ F))
    {m : ℕ} (w : Fin m ⊕ Fin m → V)
    (hdim : 2 * m + functionalIndex (OfLieBracket.pullDual h₀ F) = finrank K V)
    {t : K} (ht : IsLieBracket (polyBracketEval μ t))
    (hdet : (darbouxGramDetPoly μ F w).eval t ≠ 0) :
    index K (OfLieBracket ht) ≤ index K (OfLieBracket h₀) :=
  (index_le_functionalIndex (OfLieBracket.pullDual ht F)).trans
    (functionalIndex_le_of_darbouxGramDetPoly_ne_zero μ h₀ F hF w hdim ht hdet)

/-- Existence of a Darboux Gram determinant polynomial `P ∈ K[X]` with `P(0) = 1`, `P ≠ 0`,
and `index K (OfLieBracket ht) ≤ index K (OfLieBracket h₀)` whenever `P(t) ≠ 0`. -/
theorem exists_darbouxGramDetPoly_index_le (μ : ℕ →₀ (V →ₗ[K] V →ₗ[K] V))
    (h₀ : IsLieBracket (μ 0)) :
    ∃ P : K[X], P.eval 0 = 1 ∧ P ≠ 0 ∧ {t : K | P.eval t = 0}.Finite ∧
      ∀ (t : K) (ht : IsLieBracket (polyBracketEval μ t)), P.eval t ≠ 0 →
        index K (OfLieBracket ht) ≤ index K (OfLieBracket h₀) := by
  obtain ⟨F₀, hF₀⟩ := exists_functionalIndex_eq_index (K := K) (L := OfLieBracket h₀)
  let F : Dual K V := F₀.comp (OfLieBracket.linearEquiv h₀).symm.toLinearMap
  have hF_pull : OfLieBracket.pullDual h₀ F = F₀ := by
    ext x; simp [F, OfLieBracket.pullDual]
  have hF_idx : IsIndexFunctional (OfLieBracket.pullDual h₀ F) := by
    rw [isIndexFunctional_def, hF_pull]; exact hF₀
  obtain ⟨m, _, x₀, y₀, _, _, _, hdim, hxy, hxx, hyy⟩ :=
    exists_darboux_decomposition (OfLieBracket.pullDual h₀ F)
  let x : Fin m → V := fun i ↦ (x₀ i).toVal
  let y : Fin m → V := fun i ↦ (y₀ i).toVal
  have hxy' : ∀ i j, F (μ 0 (x i) (y j)) = if i = j then 1 else 0 := fun i j ↦ by
    simpa [x, y] using hxy i j
  have hxx' : ∀ i j, F (μ 0 (x i) (x j)) = 0 := fun i j ↦ by simpa [x] using hxx i j
  have hyy' : ∀ i j, F (μ 0 (y i) (y j)) = 0 := fun i j ↦ by simpa [y] using hyy i j
  rw [OfLieBracket.finrank_eq (hμ := h₀)] at hdim
  refine ⟨darbouxGramDetPoly μ F (Sum.elim x y),
    darbouxGramDetPoly_eval_zero μ h₀ F x y hxy' hxx' hyy',
    darbouxGramDetPoly_ne_zero μ h₀ F x y hxy' hxx' hyy',
    finite_setOf_darbouxGramDetPoly_eq_zero μ h₀ F x y hxy' hxx' hyy',
    fun t ht hne ↦
      index_le_of_darbouxGramDetPoly_ne_zero μ h₀ F hF_idx (Sum.elim x y) hdim ht hne⟩

/-- **Polynomial deformation stability of the Frobenius property**: whenever `2 * m = finrank K V`,
`polyBracketEval μ t` is a Lie bracket, and `darbouxGramDetPoly μ F w` does not vanish at `t`,
`OfLieBracket ht` is Frobenius. -/
theorem isFrobenius_of_darbouxGramDetPoly_ne_zero (μ : ℕ →₀ (V →ₗ[K] V →ₗ[K] V))
    (F : Dual K V) {m : ℕ} (w : Fin m ⊕ Fin m → V) (hdim : 2 * m = finrank K V)
    {t : K} (ht : IsLieBracket (polyBracketEval μ t))
    (hdet : (darbouxGramDetPoly μ F w).eval t ≠ 0) :
    IsFrobenius K (OfLieBracket ht) := by
  rw [eval_darbouxGramDetPoly] at hdet
  have hcard := card_add_functionalIndex_le_of_isUnit_gram_det (OfLieBracket.pullDual ht F)
    (OfLieBracket.ofVal ∘ w) (by simpa using hdet.isUnit)
  rw [Fintype.card_sum, Fintype.card_fin, OfLieBracket.finrank_eq] at hcard
  exact ⟨OfLieBracket.pullDual ht F,
    (isFrobeniusFunctional_iff_functionalIndex_eq_zero _).mpr (by omega)⟩

/-- **Polynomial deformation stability of the Frobenius property**: if `OfLieBracket h₀` is
Frobenius, there exists a nonzero polynomial `P ∈ K[X]` with `P(0) = 1` and finite zero locus such
that `OfLieBracket ht` is Frobenius whenever `P(t) ≠ 0`. -/
theorem exists_darbouxGramDetPoly_isFrobenius (μ : ℕ →₀ (V →ₗ[K] V →ₗ[K] V))
    (h₀ : IsLieBracket (μ 0)) (hfrob : IsFrobenius K (OfLieBracket h₀)) :
    ∃ P : K[X], P.eval 0 = 1 ∧ P ≠ 0 ∧ {t : K | P.eval t = 0}.Finite ∧
      ∀ (t : K) (ht : IsLieBracket (polyBracketEval μ t)), P.eval t ≠ 0 →
        IsFrobenius K (OfLieBracket ht) := by
  obtain ⟨P, h0, hne, hfin, hle⟩ := exists_darbouxGramDetPoly_index_le μ h₀
  refine ⟨P, h0, hne, hfin, fun t ht hPt ↦ ?_⟩
  rw [isFrobenius_iff_index_eq_zero] at hfrob ⊢
  exact Nat.eq_zero_of_le_zero (hfrob ▸ hle t ht hPt)

end FieldPoly

section MvPolynomialDeformation

variable {σ : Type*}

/-- Evaluate a multi-parameter polynomial family `μ : (σ →₀ ℕ) →₀ (V →ₗ[R] V →ₗ[R] V)` at
`t : σ → R`: `∑ α ∈ μ.support, (∏ s ∈ α.support, t s ^ α s) • μ α`. -/
noncomputable def mvPolyBracketEval (μ : (σ →₀ ℕ) →₀ (V →ₗ[R] V →ₗ[R] V)) (t : σ → R) :
    V →ₗ[R] V →ₗ[R] V :=
  μ.sum fun α b ↦ (α.prod fun s e ↦ t s ^ e) • b

/-- Definitional unfolding of `LieAlgebra.mvPolyBracketEval`. -/
theorem mvPolyBracketEval_def (μ : (σ →₀ ℕ) →₀ (V →ₗ[R] V →ₗ[R] V)) (t : σ → R) :
    mvPolyBracketEval μ t = μ.sum fun α b ↦ (α.prod fun s e ↦ t s ^ e) • b := rfl

@[simp, grind =] theorem mvPolyBracketEval_apply (μ : (σ →₀ ℕ) →₀ (V →ₗ[R] V →ₗ[R] V))
    (t : σ → R) (x y : V) :
    mvPolyBracketEval μ t x y = ∑ α ∈ μ.support, (α.prod fun s e ↦ t s ^ e) • μ α x y := by
  simp [mvPolyBracketEval, Finsupp.sum, LinearMap.sum_apply]

@[simp] theorem mvPolyBracketEval_zero (μ : (σ →₀ ℕ) →₀ (V →ₗ[R] V →ₗ[R] V)) :
    mvPolyBracketEval μ (0 : σ → R) = μ 0 := by
  classical
  ext x y
  rw [mvPolyBracketEval_apply]
  have hprod : ∀ α : σ →₀ ℕ, (α.prod fun s e ↦ (0 : R) ^ e) = if α = 0 then 1 else 0 := by
    intro α
    by_cases hα : α = 0
    · simp [hα]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hα h).elim]
      obtain ⟨s, hs⟩ : ∃ s, α s ≠ 0 := by
        by_contra hall; push Not at hall; exact hα (Finsupp.ext hall)
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs) (zero_pow hs)
  by_cases h0 : (0 : σ →₀ ℕ) ∈ μ.support
  · rw [Finset.sum_eq_single 0]
    · simp [hprod]
    · intro α _ hα; simp [hprod α, hα]
    · intro h; exact (h h0).elim
  · rw [Finsupp.notMem_support_iff.mp h0, LinearMap.zero_apply, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hα0 : α ≠ 0 := fun h ↦ h0 (h ▸ hα)
    simp [hprod α, hα0]

/-- The Darboux Gram multivariate polynomial matrix in `Matrix ι ι (MvPolynomial σ R)`. -/
noncomputable def darbouxGramMvPolyMatrix {ι : Type*}
    (μ : (σ →₀ ℕ) →₀ (V →ₗ[R] V →ₗ[R] V)) (F : Dual R V) (w : ι → V) :
    Matrix ι ι (MvPolynomial σ R) :=
  Matrix.of fun a b ↦ ∑ α ∈ μ.support, MvPolynomial.monomial α (F (μ α (w a) (w b)))

/-- The Darboux Gram determinant multivariate polynomial in `MvPolynomial σ R`. -/
noncomputable def darbouxGramDetMvPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : (σ →₀ ℕ) →₀ (V →ₗ[R] V →ₗ[R] V)) (F : Dual R V) (w : ι → V) : MvPolynomial σ R :=
  (darbouxGramMvPolyMatrix μ F w).det

/-- Definitional unfolding of `LieAlgebra.darbouxGramDetMvPoly`. -/
theorem darbouxGramDetMvPoly_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : (σ →₀ ℕ) →₀ (V →ₗ[R] V →ₗ[R] V)) (F : Dual R V) (w : ι → V) :
    darbouxGramDetMvPoly μ F w = (darbouxGramMvPolyMatrix μ F w).det := rfl

/-- Evaluating `darbouxGramDetMvPoly μ F w` at `t : σ → R` recovers the Gram determinant. -/
theorem eval_darbouxGramDetMvPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : (σ →₀ ℕ) →₀ (V →ₗ[R] V →ₗ[R] V)) (F : Dual R V) (w : ι → V) (t : σ → R) :
    MvPolynomial.eval t (darbouxGramDetMvPoly μ F w) =
      (Matrix.of fun a b ↦ F (mvPolyBracketEval μ t (w a) (w b))).det := by
  rw [darbouxGramDetMvPoly_def, RingHom.map_det]
  congr 1; ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, darbouxGramMvPolyMatrix, Matrix.of_apply,
    map_sum, MvPolynomial.eval_monomial, mvPolyBracketEval_apply, map_smul, smul_eq_mul, mul_comm]

/-- For a Darboux tuple `(x, y)` of `(μ 0, F)`, `darbouxGramDetMvPoly` evaluates to `1` at `0`. -/
theorem darbouxGramDetMvPoly_eval_zero (μ : (σ →₀ ℕ) →₀ (V →ₗ[R] V →ₗ[R] V))
    (h₀ : IsLieBracket (μ 0)) (F : Dual R V) {m : ℕ} (x y : Fin m → V)
    (hxy : ∀ i j, F (μ 0 (x i) (y j)) = if i = j then 1 else 0)
    (hxx : ∀ i j, F (μ 0 (x i) (x j)) = 0)
    (hyy : ∀ i j, F (μ 0 (y i) (y j)) = 0) :
    MvPolynomial.eval (0 : σ → R) (darbouxGramDetMvPoly μ F (Sum.elim x y)) = 1 := by
  rw [eval_darbouxGramDetMvPoly]
  have hmat : (Matrix.of fun a b : Fin m ⊕ Fin m ↦
      F (mvPolyBracketEval μ 0 (Sum.elim x y a) (Sum.elim x y b))) =
      Matrix.of fun a b : Fin m ⊕ Fin m ↦
        (OfLieBracket.pullDual h₀ F).kirillovForm
          (Sum.elim (OfLieBracket.ofVal ∘ x) (OfLieBracket.ofVal ∘ y) a)
          (Sum.elim (OfLieBracket.ofVal ∘ x) (OfLieBracket.ofVal ∘ y) b) := by
    ext (i | i) (j | j) <;> simp
  rw [hmat]
  exact det_sumElim_eq_one_of_darboux (OfLieBracket.pullDual h₀ F).isAlt_kirillovForm
    (OfLieBracket.ofVal ∘ x) (OfLieBracket.ofVal ∘ y)
    (fun i j ↦ by simpa using hxy i j)
    (fun i j ↦ by simpa using hxx i j)
    (fun i j ↦ by simpa using hyy i j)

/-- Over a nontrivial commutative ring `R`, `darbouxGramDetMvPoly` is nonzero. -/
theorem darbouxGramDetMvPoly_ne_zero [Nontrivial R] (μ : (σ →₀ ℕ) →₀ (V →ₗ[R] V →ₗ[R] V))
    (h₀ : IsLieBracket (μ 0)) (F : Dual R V) {m : ℕ} (x y : Fin m → V)
    (hxy : ∀ i j, F (μ 0 (x i) (y j)) = if i = j then 1 else 0)
    (hxx : ∀ i j, F (μ 0 (x i) (x j)) = 0)
    (hyy : ∀ i j, F (μ 0 (y i) (y j)) = 0) :
    darbouxGramDetMvPoly μ F (Sum.elim x y) ≠ 0 := by
  intro h0
  have hev := darbouxGramDetMvPoly_eval_zero μ h₀ F x y hxy hxx hyy
  rw [h0, map_zero] at hev
  exact zero_ne_one hev

/-- **Multi-parameter Zariski-open upper semicontinuity**: whenever `MvPolynomial.eval t P ≠ 0`
and `mvPolyBracketEval μ t` is a Lie bracket,
`index K (OfLieBracket ht) ≤ index K (OfLieBracket h₀)`. -/
theorem index_le_of_darbouxGramDetMvPoly_ne_zero [Field K] [Module K V] [FiniteDimensional K V]
    (μ : (σ →₀ ℕ) →₀ (V →ₗ[K] V →ₗ[K] V)) (h₀ : IsLieBracket (μ 0)) (F : Dual K V)
    {m : ℕ} (w : Fin m ⊕ Fin m → V)
    (hdim : 2 * m + index K (OfLieBracket h₀) = finrank K V)
    {t : σ → K} (ht : IsLieBracket (mvPolyBracketEval μ t))
    (hdet : MvPolynomial.eval t (darbouxGramDetMvPoly μ F w) ≠ 0) :
    index K (OfLieBracket ht) ≤ index K (OfLieBracket h₀) := by
  rw [eval_darbouxGramDetMvPoly] at hdet
  have hcard := card_add_functionalIndex_le_of_isUnit_gram_det (OfLieBracket.pullDual ht F)
    (OfLieBracket.ofVal ∘ w) (by simpa using hdet.isUnit)
  rw [Fintype.card_sum, Fintype.card_fin, OfLieBracket.finrank_eq] at hcard
  have hidx := index_le_functionalIndex (OfLieBracket.pullDual ht F)
  omega

/-- Existence of a multivariate Darboux Gram determinant polynomial `P ∈ MvPolynomial σ K` with
`eval 0 P = 1`, `P ≠ 0`, and `index K (OfLieBracket ht) ≤ index K (OfLieBracket h₀)` on the
Zariski-open locus `eval t P ≠ 0`. -/
theorem exists_darbouxGramDetMvPoly_index_le [Field K] [Module K V] [FiniteDimensional K V]
    (μ : (σ →₀ ℕ) →₀ (V →ₗ[K] V →ₗ[K] V)) (h₀ : IsLieBracket (μ 0)) :
    ∃ P : MvPolynomial σ K, MvPolynomial.eval (0 : σ → K) P = 1 ∧ P ≠ 0 ∧
      ∀ (t : σ → K) (ht : IsLieBracket (mvPolyBracketEval μ t)), MvPolynomial.eval t P ≠ 0 →
        index K (OfLieBracket ht) ≤ index K (OfLieBracket h₀) := by
  obtain ⟨F₀, hF₀⟩ := exists_functionalIndex_eq_index (K := K) (L := OfLieBracket h₀)
  let F : Dual K V := F₀.comp (OfLieBracket.linearEquiv h₀).symm.toLinearMap
  have hF_pull : OfLieBracket.pullDual h₀ F = F₀ := by
    ext x; simp [F, OfLieBracket.pullDual]
  obtain ⟨m, _, x₀, y₀, _, _, _, hdim, hxy, hxx, hyy⟩ :=
    exists_darboux_decomposition (OfLieBracket.pullDual h₀ F)
  let x : Fin m → V := fun i ↦ (x₀ i).toVal
  let y : Fin m → V := fun i ↦ (y₀ i).toVal
  have hxy' : ∀ i j, F (μ 0 (x i) (y j)) = if i = j then 1 else 0 := fun i j ↦ by
    simpa [x, y] using hxy i j
  have hxx' : ∀ i j, F (μ 0 (x i) (x j)) = 0 := fun i j ↦ by simpa [x] using hxx i j
  have hyy' : ∀ i j, F (μ 0 (y i) (y j)) = 0 := fun i j ↦ by simpa [y] using hyy i j
  have hdim' : 2 * m + index K (OfLieBracket h₀) = finrank K V := by
    rw [← hF₀, ← hF_pull, ← OfLieBracket.finrank_eq (hμ := h₀)]; exact hdim
  refine ⟨darbouxGramDetMvPoly μ F (Sum.elim x y),
    darbouxGramDetMvPoly_eval_zero μ h₀ F x y hxy' hxx' hyy',
    darbouxGramDetMvPoly_ne_zero μ h₀ F x y hxy' hxx' hyy',
    fun t ht hne ↦ index_le_of_darbouxGramDetMvPoly_ne_zero μ h₀ F (Sum.elim x y) hdim' ht hne⟩

/-- **Multi-parameter polynomial stability of the Frobenius property**: whenever
`2 * m = finrank K V`, `mvPolyBracketEval μ t` is a Lie bracket, and
`darbouxGramDetMvPoly μ F w` does not vanish at `t`, `OfLieBracket ht` is Frobenius. -/
theorem isFrobenius_of_darbouxGramDetMvPoly_ne_zero [Field K] [Module K V] [FiniteDimensional K V]
    (μ : (σ →₀ ℕ) →₀ (V →ₗ[K] V →ₗ[K] V)) (F : Dual K V)
    {m : ℕ} (w : Fin m ⊕ Fin m → V) (hdim : 2 * m = finrank K V)
    {t : σ → K} (ht : IsLieBracket (mvPolyBracketEval μ t))
    (hdet : MvPolynomial.eval t (darbouxGramDetMvPoly μ F w) ≠ 0) :
    IsFrobenius K (OfLieBracket ht) := by
  rw [eval_darbouxGramDetMvPoly] at hdet
  have hcard := card_add_functionalIndex_le_of_isUnit_gram_det (OfLieBracket.pullDual ht F)
    (OfLieBracket.ofVal ∘ w) (by simpa using hdet.isUnit)
  rw [Fintype.card_sum, Fintype.card_fin, OfLieBracket.finrank_eq] at hcard
  exact ⟨OfLieBracket.pullDual ht F,
    (isFrobeniusFunctional_iff_functionalIndex_eq_zero _).mpr (by omega)⟩

end MvPolynomialDeformation

end PolynomialDeformation

end LieAlgebra

/-! ### Part 3: Formal Power-Series Deformations over `R⟦X⟧` and `LaurentSeries K` -/

/-- The `R⟦X⟧`-module of formal power series `∑_{n ≥ 0} x_n X^n` with coefficients in an
`R`-module `M`, equipped with Cauchy-product scalar multiplication. -/
structure FormalSeriesModule (R M : Type*) where
  /-- The `n`-th coefficient in `M`. -/
  coeff : ℕ → M

namespace FormalSeriesModule

section BasicStructure

variable {R M : Type*}

/-- Extensionality of formal series by coefficients. -/
@[ext] theorem ext {x y : FormalSeriesModule R M} (h : ∀ n, x.coeff n = y.coeff n) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)

/-- Underlying sequence equivalence `FormalSeriesModule R M ≃ (ℕ → M)`. -/
def coeffEquiv : FormalSeriesModule R M ≃ (ℕ → M) where
  toFun x := x.coeff
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

end BasicStructure

section AddGroupStructure

variable {R M : Type*} [AddCommGroup M]

/-- Coefficientwise additive group structure on `FormalSeriesModule R M`. -/
instance instAddCommGroup : AddCommGroup (FormalSeriesModule R M) :=
  coeffEquiv.addCommGroup

@[simp] theorem coeff_zero (n : ℕ) : (0 : FormalSeriesModule R M).coeff n = 0 := rfl

@[simp] theorem coeff_add (x y : FormalSeriesModule R M) (n : ℕ) :
    (x + y).coeff n = x.coeff n + y.coeff n := rfl

@[simp] theorem coeff_neg (x : FormalSeriesModule R M) (n : ℕ) : (-x).coeff n = -x.coeff n := rfl

@[simp] theorem coeff_sub (x y : FormalSeriesModule R M) (n : ℕ) :
    (x - y).coeff n = x.coeff n - y.coeff n := rfl

@[simp] theorem coeff_sum {α : Type*} (s : Finset α) (f : α → FormalSeriesModule R M) (n : ℕ) :
    (∑ a ∈ s, f a).coeff n = ∑ a ∈ s, (f a).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- Monomial inclusion `m ↦ m X^k` into `FormalSeriesModule R M`. -/
def single (k : ℕ) (m : M) : FormalSeriesModule R M :=
  ⟨fun n ↦ if n = k then m else 0⟩

/-- Definitional unfolding of `FormalSeriesModule.single`. -/
theorem single_def (k : ℕ) (m : M) :
    single (R := R) k m = ⟨fun n ↦ if n = k then m else 0⟩ := rfl

@[simp, grind =] theorem coeff_single (k : ℕ) (m : M) (n : ℕ) :
    (single (R := R) k m).coeff n = if n = k then m else 0 := rfl

end AddGroupStructure

section ModuleStructure

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Coefficientwise `R`-module structure on `FormalSeriesModule R M`. -/
instance instModuleBase : Module R (FormalSeriesModule R M) :=
  { coeffEquiv with map_add' _ _ := rfl : FormalSeriesModule R M ≃+ (ℕ → M) }.module R

@[simp] theorem coeff_smul_base (c : R) (x : FormalSeriesModule R M) (n : ℕ) :
    (c • x).coeff n = c • x.coeff n := rfl

/-- Cauchy-product scalar action of `R⟦X⟧` on `FormalSeriesModule R M`. -/
noncomputable instance instSMulPowerSeries : SMul R⟦X⟧ (FormalSeriesModule R M) where
  smul φ x := ⟨fun n ↦
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff ij.1 φ • x.coeff ij.2⟩

@[simp, grind =] theorem coeff_smul (φ : R⟦X⟧) (x : FormalSeriesModule R M) (n : ℕ) :
    (φ • x).coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff ij.1 φ • x.coeff ij.2 := rfl

/-- `R⟦X⟧`-module structure on `FormalSeriesModule R M` via the Cauchy product. -/
noncomputable instance instModulePowerSeries : Module R⟦X⟧ (FormalSeriesModule R M) where
  one_smul x := ext fun n ↦ by
    rw [coeff_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [PowerSeries.coeff_one, hk]
    · simp
  mul_smul φ ψ x := ext fun n ↦ by
    simp only [coeff_smul, PowerSeries.coeff_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n
      fun a b c ↦ PowerSeries.coeff a φ • PowerSeries.coeff b ψ • x.coeff c
  smul_zero φ := ext fun n ↦ by simp
  smul_add φ x y := ext fun n ↦ by simp [smul_add, Finset.sum_add_distrib]
  add_smul φ ψ x := ext fun n ↦ by simp [add_smul, Finset.sum_add_distrib]
  zero_smul x := ext fun n ↦ by simp

/-- Compatibility of the base `R`-action and the `R⟦X⟧`-action on `FormalSeriesModule R M`. -/
instance instIsScalarTower : IsScalarTower R R⟦X⟧ (FormalSeriesModule R M) where
  smul_assoc c φ x := ext fun n ↦ by
    rw [Algebra.smul_def, PowerSeries.algebraMap_eq, mul_smul, coeff_smul, coeff_smul_base,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [PowerSeries.coeff_C, hk]
    · simp

/-- Constant-term `R`-linear inclusion `M →ₗ[R] FormalSeriesModule R M`. -/
def inl : M →ₗ[R] FormalSeriesModule R M where
  toFun m := single 0 m
  map_add' x y := ext fun n ↦ by by_cases hn : n = 0 <;> simp [hn]
  map_smul' c x := ext fun n ↦ by by_cases hn : n = 0 <;> simp [hn]

@[simp, grind =] theorem coeff_inl (m : M) (n : ℕ) :
    (inl (R := R) m).coeff n = if n = 0 then m else 0 := rfl

/-- Constant-term `R`-linear projection `FormalSeriesModule R M →ₗ[R] M`. -/
def constantTerm : FormalSeriesModule R M →ₗ[R] M where
  toFun x := x.coeff 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem constantTerm_apply (x : FormalSeriesModule R M) :
    constantTerm x = x.coeff 0 := rfl

theorem constantTerm_inl (m : M) : constantTerm (inl (R := R) m) = m := by simp

theorem constantTerm_smul (φ : R⟦X⟧) (x : FormalSeriesModule R M) :
    constantTerm (φ • x) = PowerSeries.constantCoeff φ • constantTerm x := by
  rw [constantTerm_apply, coeff_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

/-- Scalar multiplication of `inl m` by `φ : R⟦X⟧` has `n`-th coefficient `coeff n φ • m`. -/
theorem coeff_smul_inl (φ : R⟦X⟧) (m : M) (n : ℕ) :
    (φ • inl (R := R) m).coeff n = PowerSeries.coeff n φ • m := by
  rw [coeff_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hnk : n - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
    simp [hnk]
  · simp

/-- Degree-`N` polynomial truncation `∑ k ∈ range (N + 1), X ^ k • inl (x.coeff k)`. -/
noncomputable def trunc (N : ℕ) (x : FormalSeriesModule R M) : FormalSeriesModule R M :=
  ∑ k ∈ Finset.range (N + 1), (PowerSeries.X : R⟦X⟧) ^ k • inl (x.coeff k)

/-- Definitional unfolding of `FormalSeriesModule.trunc`. -/
theorem trunc_def (N : ℕ) (x : FormalSeriesModule R M) :
    trunc N x = ∑ k ∈ Finset.range (N + 1), (PowerSeries.X : R⟦X⟧) ^ k • inl (x.coeff k) := rfl

/-- `trunc N x` agrees with `x` in all degrees `n ≤ N`. -/
theorem coeff_trunc_of_le {N n : ℕ} (hn : n ≤ N) (x : FormalSeriesModule R M) :
    (trunc N x).coeff n = x.coeff n := by
  rw [trunc_def, coeff_sum, Finset.sum_eq_single n]
  · rw [coeff_smul_inl]; simp [PowerSeries.coeff_X_pow]
  · intro k _ hkn; rw [coeff_smul_inl]; simp [PowerSeries.coeff_X_pow, hkn.symm]
  · intro hn'; exact (hn' (Finset.mem_range.mpr (by omega))).elim

/-- Lift of a sequence of `R`-linear maps `φ : ℕ → (M →ₗ[R] N)` to an `R⟦X⟧`-linear map
`FormalSeriesModule R M →ₗ[R⟦X⟧] FormalSeriesModule R N` via Cauchy convolution. -/
noncomputable def seriesLinearMap (φ : ℕ → (M →ₗ[R] N)) :
    FormalSeriesModule R M →ₗ[R⟦X⟧] FormalSeriesModule R N where
  toFun x := ⟨fun n ↦ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, φ ij.1 (x.coeff ij.2)⟩
  map_add' _ _ := ext fun _ ↦ by simp [Finset.sum_add_distrib]
  map_smul' ψ x := ext fun n ↦ by
    simp only [coeff_smul, RingHom.id_apply]
    simp_rw [map_sum, map_smul, Finset.smul_sum]
    let G : ℕ → ℕ → ℕ → N := fun k p c ↦ PowerSeries.coeff k ψ • φ p (x.coeff c)
    change (∑ pq ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ kc ∈ Finset.HasAntidiagonal.antidiagonal pq.2, G kc.1 pq.1 kc.2) =
      ∑ km ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ pc ∈ Finset.HasAntidiagonal.antidiagonal km.2, G km.1 pc.1 pc.2
    rw [← Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n (fun p k c ↦ G k p c)]
    refine (Finset.sum_congr rfl fun pk_c _ ↦ ?_).trans
      (Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n (fun k p c ↦ G k p c))
    exact Finset.Nat.sum_antidiagonal_swap (n := pk_c.1) (f := fun kp ↦ G kp.1 kp.2 pk_c.2)

@[simp, grind =] theorem coeff_seriesLinearMap (φ : ℕ → (M →ₗ[R] N))
    (x : FormalSeriesModule R M) (n : ℕ) :
    (seriesLinearMap φ x).coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, φ ij.1 (x.coeff ij.2) := rfl

theorem coeff_seriesLinearMap_inl (φ : ℕ → (M →ₗ[R] N)) (m : M) (n : ℕ) :
    (seriesLinearMap φ (inl m)).coeff n = φ n m := by
  rw [coeff_seriesLinearMap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hnk : n - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
    simp [hnk]
  · simp

/-- Lift of an `R`-linear functional `F₀ : Dual R M` to `Dual R⟦X⟧ (FormalSeriesModule R M)`. -/
noncomputable def liftDual (F₀ : Dual R M) : Dual R⟦X⟧ (FormalSeriesModule R M) where
  toFun x := PowerSeries.mk fun n ↦ F₀ (x.coeff n)
  map_add' _ _ := by ext n; simp
  map_smul' _ _ := by ext n; simp [PowerSeries.coeff_mul, smul_eq_mul]

@[simp, grind =] theorem coeff_liftDual (F₀ : Dual R M) (x : FormalSeriesModule R M) (n : ℕ) :
    PowerSeries.coeff n (liftDual F₀ x) = F₀ (x.coeff n) := by
  simp [liftDual]

/-- Constant-term functional `Dual R M` attached to any `Ft : Dual R⟦X⟧ (FormalSeriesModule R M)`:
`m ↦ constantCoeff (Ft (inl m))`. -/
noncomputable def specializeDual (Ft : Dual R⟦X⟧ (FormalSeriesModule R M)) : Dual R M where
  toFun m := PowerSeries.constantCoeff (Ft (inl m))
  map_add' _ _ := by simp
  map_smul' c x := by
    have h : (inl (c • x) : FormalSeriesModule R M) = PowerSeries.C c • inl x := by
      ext n; rw [coeff_smul_inl]; by_cases hn : n = 0 <;> simp [hn, PowerSeries.coeff_C]
    rw [h, map_smul, smul_eq_mul, map_mul, PowerSeries.constantCoeff_C, RingHom.id_apply,
      smul_eq_mul]

@[simp, grind =] theorem specializeDual_apply (Ft : Dual R⟦X⟧ (FormalSeriesModule R M)) (m : M) :
    specializeDual Ft m = PowerSeries.constantCoeff (Ft (inl m)) := rfl

@[simp] theorem specializeDual_liftDual (F₀ : Dual R M) :
    specializeDual (liftDual F₀) = F₀ := by
  ext m; simp [← PowerSeries.coeff_zero_eq_constantCoeff]

/-- Canonical `R⟦X⟧`-basis of `FormalSeriesModule R M` lifted from a finite `R`-basis `b` of `M`. -/
noncomputable def basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R M) :
    Basis ι R⟦X⟧ (FormalSeriesModule R M) :=
  Basis.ofEquivFun
    { toFun x i := PowerSeries.mk fun n ↦ b.repr (x.coeff n) i
      invFun c := ∑ i : ι, c i • inl (b i)
      left_inv x := ext fun n ↦ by
        simp only [coeff_sum, coeff_smul_inl, PowerSeries.coeff_mk, b.sum_repr]
      right_inv c := by
        ext i n
        simp only [PowerSeries.coeff_mk, coeff_sum, coeff_smul_inl]
        simp [Finsupp.single_apply]
      map_add' _ _ := by ext i n; simp
      map_smul' _ _ := by
        ext i n
        simp [PowerSeries.coeff_mul, map_sum, map_smul, smul_eq_mul] }

@[simp, grind =] theorem basis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R M) (i : ι) :
    basis b i = inl (b i) := by
  simp only [basis, Basis.coe_ofEquivFun, LinearEquiv.coe_symm_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Cauchy-product `R⟦X⟧`-bilinear lift of a sequence of `R`-bilinear maps
`μ : ℕ → (M →ₗ[R] M →ₗ[R] M)` to `FormalSeriesModule R M`. -/
noncomputable def formalBracket (μ : ℕ → (M →ₗ[R] M →ₗ[R] M)) :
    FormalSeriesModule R M →ₗ[R⟦X⟧] FormalSeriesModule R M →ₗ[R⟦X⟧] FormalSeriesModule R M where
  toFun x := seriesLinearMap fun p ↦ ∑ ia ∈ Finset.HasAntidiagonal.antidiagonal p,
    μ ia.1 (x.coeff ia.2)
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ ext fun n ↦ by
    change (∑ pb ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ ia ∈ Finset.HasAntidiagonal.antidiagonal pb.1,
          μ ia.1 (x₁.coeff ia.2 + x₂.coeff ia.2)) (y.coeff pb.2)) =
      (∑ pb ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ ia ∈ Finset.HasAntidiagonal.antidiagonal pb.1, μ ia.1 (x₁.coeff ia.2)) (y.coeff pb.2)) +
      ∑ pb ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ ia ∈ Finset.HasAntidiagonal.antidiagonal pb.1, μ ia.1 (x₂.coeff ia.2)) (y.coeff pb.2)
    simp [map_add, LinearMap.sum_apply, Finset.sum_add_distrib]
  map_smul' φ x := LinearMap.ext fun y ↦ ext fun n ↦ by
    change (∑ pb ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ ia ∈ Finset.HasAntidiagonal.antidiagonal pb.1,
          μ ia.1 ((φ • x).coeff ia.2)) (y.coeff pb.2)) =
      ((RingHom.id R⟦X⟧ φ) • seriesLinearMap (fun p ↦
        ∑ ia ∈ Finset.HasAntidiagonal.antidiagonal p, μ ia.1 (x.coeff ia.2)) y).coeff n
    simp only [RingHom.id_apply, coeff_smul, coeff_seriesLinearMap, LinearMap.sum_apply]
    simp_rw [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
    let G : ℕ → ℕ → ℕ → ℕ → M := fun k i a b ↦
      PowerSeries.coeff k φ • μ i (x.coeff a) (y.coeff b)
    change (∑ pb ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ ia ∈ Finset.HasAntidiagonal.antidiagonal pb.1,
          ∑ ka ∈ Finset.HasAntidiagonal.antidiagonal ia.2, G ka.1 ia.1 ka.2 pb.2) =
      ∑ km ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ pb ∈ Finset.HasAntidiagonal.antidiagonal km.2,
          ∑ ia ∈ Finset.HasAntidiagonal.antidiagonal pb.1, G km.1 ia.1 ia.2 pb.2
    have h1 : ∀ p b : ℕ,
        (∑ ia ∈ Finset.HasAntidiagonal.antidiagonal p,
          ∑ ka ∈ Finset.HasAntidiagonal.antidiagonal ia.2, G ka.1 ia.1 ka.2 b) =
        ∑ kr ∈ Finset.HasAntidiagonal.antidiagonal p,
          ∑ ia ∈ Finset.HasAntidiagonal.antidiagonal kr.2, G kr.1 ia.1 ia.2 b := fun p b ↦ by
      rw [← Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst p (fun i k a ↦ G k i a b)]
      refine (Finset.sum_congr rfl fun ik_a _ ↦ ?_).trans
        (Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst p (fun k i a ↦ G k i a b))
      exact Finset.Nat.sum_antidiagonal_swap (n := ik_a.1) (f := fun ki ↦ G ki.1 ki.2 ik_a.2 b)
    simp_rw [h1]
    exact Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n
      fun k r b ↦ ∑ ia ∈ Finset.HasAntidiagonal.antidiagonal r, G k ia.1 ia.2 b

@[simp, grind =] theorem coeff_formalBracket (μ : ℕ → (M →ₗ[R] M →ₗ[R] M))
    (x y : FormalSeriesModule R M) (n : ℕ) :
    (formalBracket μ x y).coeff n =
      ∑ pb ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ ia ∈ Finset.HasAntidiagonal.antidiagonal pb.1,
          μ ia.1 (x.coeff ia.2) (y.coeff pb.2) := by
  change (∑ pb ∈ Finset.HasAntidiagonal.antidiagonal n,
      (∑ ia ∈ Finset.HasAntidiagonal.antidiagonal pb.1, μ ia.1 (x.coeff ia.2)) (y.coeff pb.2)) = _
  simp [LinearMap.sum_apply]

theorem coeff_formalBracket_inl (μ : ℕ → (M →ₗ[R] M →ₗ[R] M)) (x y : M) (n : ℕ) :
    (formalBracket μ (inl x) (inl y)).coeff n = μ n x y := by
  rw [coeff_formalBracket, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single n]
  · rw [Nat.sub_self, coeff_inl, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single n]
    · simp
    · intro k hk hkn
      have hnk : n - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
      simp [hnk]
    · simp
  · intro k hk hkn
    have hnk : n - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
    simp [hnk]
  · simp

/-- In degree `n ≤ N`, `formalBracket μ x y` depends only on coefficients of `x` and `y` in
degrees `≤ N`. -/
theorem coeff_formalBracket_congr_of_le {μ : ℕ → (M →ₗ[R] M →ₗ[R] M)}
    {x x' y y' : FormalSeriesModule R M} {N n : ℕ} (hn : n ≤ N)
    (hx : ∀ k ≤ N, x.coeff k = x'.coeff k) (hy : ∀ k ≤ N, y.coeff k = y'.coeff k) :
    (formalBracket μ x y).coeff n = (formalBracket μ x' y').coeff n := by
  simp only [coeff_formalBracket]
  refine Finset.sum_congr rfl fun pb hpb ↦ Finset.sum_congr rfl fun ia hia ↦ ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hpb
  have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hia
  rw [hx ia.2 (by omega), hy pb.2 (by omega)]

end ModuleStructure

end FormalSeriesModule

namespace LieAlgebra

section FormalPowerSeriesDeformation

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Predicate asserting that `μ : ℕ → (L →ₗ[R] L →ₗ[R] L)` defines a formal power-series
deformation of the Lie algebra `L`: `μ 0 = ad R L`, every `μ n` is alternating, and `μ` satisfies
the Cauchy-product formal Jacobi identity. -/
structure IsFormalDeformation (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) : Prop where
  /-- Degree-zero term equals the undeformed Lie bracket `ad R L`. -/
  zero_eq : μ 0 = ad R L
  /-- Every coefficient `μ n` is alternating. -/
  alt : ∀ (n : ℕ) (x : L), μ n x x = 0
  /-- Cauchy-product formal Jacobi identity in every degree `n`. -/
  jacobi : ∀ (n : ℕ) (x y z : L),
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      (μ ij.1 x (μ ij.2 y z) + μ ij.1 y (μ ij.2 z x) + μ ij.1 z (μ ij.2 x y)) = 0

/-- Characterization of `LieAlgebra.IsFormalDeformation`. -/
theorem isFormalDeformation_iff (μ : ℕ → (L →ₗ[R] L →ₗ[R] L)) :
    IsFormalDeformation μ ↔
      μ 0 = ad R L ∧ (∀ (n : ℕ) (x : L), μ n x x = 0) ∧
        ∀ (n : ℕ) (x y z : L),
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            (μ ij.1 x (μ ij.2 y z) + μ ij.1 y (μ ij.2 z x) + μ ij.1 z (μ ij.2 x y)) = 0 :=
  ⟨fun h ↦ ⟨h.zero_eq, h.alt, h.jacobi⟩, fun ⟨h0, ha, hj⟩ ↦ ⟨h0, ha, hj⟩⟩

/-- Skew-symmetry `μ n y x = -μ n x y` of each coefficient of a formal deformation. -/
theorem IsFormalDeformation.skew {μ : ℕ → (L →ₗ[R] L →ₗ[R] L)} (hμ : IsFormalDeformation μ)
    (n : ℕ) (x y : L) : μ n y x = -μ n x y := by
  have h := hμ.alt n (x + y)
  simp only [map_add, LinearMap.add_apply, hμ.alt n x, hμ.alt n y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (add_comm (μ n x y) (μ n y x) ▸ h)

/-- The trivial (undeformed) formal bracket series `0 ↦ ad R L`, `n + 1 ↦ 0`. -/
def trivialFormalSeries : ℕ → (L →ₗ[R] L →ₗ[R] L) :=
  fun n ↦ if n = 0 then ad R L else 0

@[simp] theorem trivialFormalSeries_zero : trivialFormalSeries (R := R) (L := L) 0 = ad R L := rfl

@[simp] theorem trivialFormalSeries_succ (n : ℕ) :
    trivialFormalSeries (R := R) (L := L) (n + 1) = 0 := rfl

/-- `trivialFormalSeries` satisfies `IsFormalDeformation`. -/
theorem isFormalDeformation_trivialFormalSeries :
    IsFormalDeformation (trivialFormalSeries (R := R) (L := L)) where
  zero_eq := rfl
  alt n x := by cases n <;> simp
  jacobi n x y z := by
    cases n with
    | zero =>
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one]
      exact (isLieBracket_ad (R := R) (L := L)).2 x y z
    | succ n =>
      refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      cases a with
      | zero => cases b with | zero => omega | succ b => simp
      | succ a => simp

/-- Negative witness for `IsFormalDeformation`: on the `1`-dimensional abelian Lie algebra over any
nontrivial commutative ring `R`, placing ring multiplication in degree `1` preserves `μ 0 = ad`
but violates the alternating axiom (`μ 1 (ofVal 1) (ofVal 1) ≠ 0`). -/
theorem not_isFormalDeformation_mul_degree_one [Nontrivial R] :
    let h0 := isLieBracket_zero (R := R) (V := R)
    let e := OfLieBracket.linearEquiv h0
    let mul₁ : OfLieBracket h0 →ₗ[R] OfLieBracket h0 →ₗ[R] OfLieBracket h0 :=
      { toFun x := e.symm.toLinearMap.comp ((LinearMap.mul R R (e x)).comp e.toLinearMap)
        map_add' x y := by ext z; simp [e]
        map_smul' c x := by ext z; simp [e, mul_assoc] }
    ¬ IsFormalDeformation (fun n : ℕ ↦ if n = 0 then ad R (OfLieBracket h0) else mul₁) := by
  intro h0 e mul₁ hdef
  have h1 := congrArg OfLieBracket.toVal (hdef.alt 1 (OfLieBracket.ofVal (1 : R)))
  simp [mul₁, e] at h1

/-- If `hμ : IsFormalDeformation μ`, then `FormalSeriesModule.formalBracket μ` is an
`R⟦X⟧`-Lie bracket on `FormalSeriesModule R L`. -/
theorem IsFormalDeformation.isLieBracket_formalBracket {μ : ℕ → (L →ₗ[R] L →ₗ[R] L)}
    (hμ : IsFormalDeformation μ) :
    IsLieBracket (FormalSeriesModule.formalBracket μ) := by
  set B := FormalSeriesModule.formalBracket μ
  have hinl_alt : ∀ u : L, B (FormalSeriesModule.inl u) (FormalSeriesModule.inl u) = 0 :=
    fun u ↦ FormalSeriesModule.ext fun n ↦ by
      rw [FormalSeriesModule.coeff_formalBracket_inl, hμ.alt, FormalSeriesModule.coeff_zero]
  have hinl_skew : ∀ u v : L,
      B (FormalSeriesModule.inl u) (FormalSeriesModule.inl v) +
        B (FormalSeriesModule.inl v) (FormalSeriesModule.inl u) = 0 := fun u v ↦
    FormalSeriesModule.ext fun n ↦ by
      rw [FormalSeriesModule.coeff_add, FormalSeriesModule.coeff_formalBracket_inl,
        FormalSeriesModule.coeff_formalBracket_inl, hμ.skew n u v, add_neg_cancel,
        FormalSeriesModule.coeff_zero]
  have hinl_jac : ∀ u v w : L,
      B (FormalSeriesModule.inl u) (B (FormalSeriesModule.inl v) (FormalSeriesModule.inl w)) +
      B (FormalSeriesModule.inl v) (B (FormalSeriesModule.inl w) (FormalSeriesModule.inl u)) +
      B (FormalSeriesModule.inl w) (B (FormalSeriesModule.inl u) (FormalSeriesModule.inl v)) = 0 :=
    fun u v w ↦ FormalSeriesModule.ext fun n ↦ by
      have hterm : ∀ x y z : L,
          (B (FormalSeriesModule.inl x)
            (B (FormalSeriesModule.inl y) (FormalSeriesModule.inl z))).coeff n =
            ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 x (μ ij.2 y z) := fun x y z ↦ by
        rw [FormalSeriesModule.coeff_formalBracket]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [FormalSeriesModule.coeff_formalBracket_inl,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single ij.1]
        · simp
        · intro k hk hki
          have hnk : ij.1 - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
          simp [hnk]
        · simp
      simp only [FormalSeriesModule.coeff_add, hterm, FormalSeriesModule.coeff_zero,
        ← Finset.sum_add_distrib]
      exact hμ.jacobi n u v w
  have htrunc_alt : ∀ (m : ℕ) (x : FormalSeriesModule R L),
      B (∑ k ∈ Finset.range m, (PowerSeries.X : R⟦X⟧) ^ k • FormalSeriesModule.inl (x.coeff k))
        (∑ k ∈ Finset.range m, (PowerSeries.X : R⟦X⟧) ^ k • FormalSeriesModule.inl (x.coeff k)) =
        0 := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      simp only [map_add, LinearMap.add_apply, ih, zero_add, map_smul, LinearMap.smul_apply,
        hinl_alt, smul_zero, add_zero, ← smul_add]
      rw [map_sum, map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
      simp only [map_smul, LinearMap.smul_apply, ← smul_add, hinl_skew, smul_zero]
  have htrunc_jac : ∀ (n : ℕ) (x y z : FormalSeriesModule R L),
      B (FormalSeriesModule.trunc n x)
        (B (FormalSeriesModule.trunc n y) (FormalSeriesModule.trunc n z)) +
      B (FormalSeriesModule.trunc n y)
        (B (FormalSeriesModule.trunc n z) (FormalSeriesModule.trunc n x)) +
      B (FormalSeriesModule.trunc n z)
        (B (FormalSeriesModule.trunc n x) (FormalSeriesModule.trunc n y)) = 0 := by
    intro n x y z
    let s := Finset.range (n + 1)
    have htriple : ∀ a b c : FormalSeriesModule R L,
        B (FormalSeriesModule.trunc n a)
          (B (FormalSeriesModule.trunc n b) (FormalSeriesModule.trunc n c)) =
          ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
            ((PowerSeries.X : R⟦X⟧) ^ i * (PowerSeries.X ^ j * PowerSeries.X ^ k)) •
              B (FormalSeriesModule.inl (a.coeff i))
                (B (FormalSeriesModule.inl (b.coeff j)) (FormalSeriesModule.inl (c.coeff k))) := by
      intro a b c
      simp only [FormalSeriesModule.trunc, s]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, map_sum B, LinearMap.sum_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, map_sum, map_smul, map_sum, Finset.smul_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_smul, smul_smul]
    rw [htriple x y z, htriple y z x, htriple z x y]
    have hrot1 :
        (∑ j ∈ s, ∑ k ∈ s, ∑ i ∈ s,
          ((PowerSeries.X : R⟦X⟧) ^ j * (PowerSeries.X ^ k * PowerSeries.X ^ i)) •
            B (FormalSeriesModule.inl (y.coeff j))
              (B (FormalSeriesModule.inl (z.coeff k)) (FormalSeriesModule.inl (x.coeff i)))) =
        ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
          ((PowerSeries.X : R⟦X⟧) ^ i * (PowerSeries.X ^ j * PowerSeries.X ^ k)) •
            B (FormalSeriesModule.inl (y.coeff j))
              (B (FormalSeriesModule.inl (z.coeff k)) (FormalSeriesModule.inl (x.coeff i))) := by
      refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; ring
    have hrot2 :
        (∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s,
          ((PowerSeries.X : R⟦X⟧) ^ k * (PowerSeries.X ^ i * PowerSeries.X ^ j)) •
            B (FormalSeriesModule.inl (z.coeff k))
              (B (FormalSeriesModule.inl (x.coeff i)) (FormalSeriesModule.inl (y.coeff j)))) =
        ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
          ((PowerSeries.X : R⟦X⟧) ^ i * (PowerSeries.X ^ j * PowerSeries.X ^ k)) •
            B (FormalSeriesModule.inl (z.coeff k))
              (B (FormalSeriesModule.inl (x.coeff i)) (FormalSeriesModule.inl (y.coeff j))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; ring
    rw [hrot1, hrot2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← smul_add, ← smul_add, hinl_jac, smul_zero]
  refine ⟨fun x ↦ FormalSeriesModule.ext fun n ↦ ?_,
    fun x y z ↦ FormalSeriesModule.ext fun n ↦ ?_⟩
  · rw [FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
      (fun k hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk x).symm)
      (fun k hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk x).symm)]
    exact congrArg (fun s ↦ s.coeff n) (htrunc_alt (n + 1) x)
  · have hterm : ∀ a b c : FormalSeriesModule R L,
        (B a (B b c)).coeff n =
          (B (FormalSeriesModule.trunc n a)
            (B (FormalSeriesModule.trunc n b) (FormalSeriesModule.trunc n c))).coeff n :=
      fun a b c ↦ FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
        (fun k hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk a).symm)
        (fun k hk ↦ FormalSeriesModule.coeff_formalBracket_congr_of_le (N := n) hk
          (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj b).symm)
          (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj c).symm))
    simp only [B, FormalSeriesModule.coeff_add]
    rw [hterm x y z, hterm y z x, hterm z x y]
    exact congrArg (fun s ↦ s.coeff n) (htrunc_jac n x y z)


/-- The `R⟦X⟧`-Lie algebra attached to a formal deformation `hμ : IsFormalDeformation μ`,
realized canonically as `OfLieBracket hμ.isLieBracket_formalBracket`. -/
abbrev FormalDeformation {μ : ℕ → (L →ₗ[R] L →ₗ[R] L)} (hμ : IsFormalDeformation μ) :=
  OfLieBracket hμ.isLieBracket_formalBracket

namespace FormalDeformation

variable {μ : ℕ → (L →ₗ[R] L →ₗ[R] L)} {hμ : IsFormalDeformation μ}

/-- Underlying formal series in `FormalSeriesModule R L`. -/
abbrev toSeries (x : FormalDeformation hμ) : FormalSeriesModule R L := x.toVal

/-- Canonical `R⟦X⟧`-linear equivalence `FormalDeformation hμ ≃ₗ[R⟦X⟧] FormalSeriesModule R L`. -/
noncomputable def linearEquivSeries (hμ : IsFormalDeformation μ) :
    FormalDeformation hμ ≃ₗ[R⟦X⟧] FormalSeriesModule R L :=
  OfLieBracket.linearEquiv hμ.isLieBracket_formalBracket

@[simp, grind =] theorem linearEquivSeries_apply (x : FormalDeformation hμ) :
    linearEquivSeries hμ x = x.toVal := rfl

@[simp, grind =] theorem linearEquivSeries_symm_apply (s : FormalSeriesModule R L) :
    (linearEquivSeries hμ).symm s = ⟨s⟩ := rfl

/-- Constant-term `R`-linear inclusion `L → FormalDeformation hμ`. -/
def inl (hμ : IsFormalDeformation μ) (x : L) : FormalDeformation hμ :=
  ⟨FormalSeriesModule.inl x⟩

@[simp, grind =] theorem toVal_inl (x : L) :
    (inl hμ x).toVal = FormalSeriesModule.inl x := rfl

theorem coeff_bracket_inl (x y : L) (n : ℕ) :
    ⁅inl hμ x, inl hμ y⁆.toVal.coeff n = μ n x y := by
  rw [OfLieBracket.toVal_bracket, toVal_inl, toVal_inl, FormalSeriesModule.coeff_formalBracket_inl]

/-- Canonical `R⟦X⟧`-basis of `FormalDeformation hμ` lifted from an `R`-basis `b` of `L`. -/
noncomputable def basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hμ : IsFormalDeformation μ) (b : Basis ι R L) : Basis ι R⟦X⟧ (FormalDeformation hμ) :=
  (FormalSeriesModule.basis b).map (linearEquivSeries hμ).symm

@[simp, grind =] theorem basis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R L) (i : ι) : basis hμ b i = inl hμ (b i) := by
  simp [basis, inl]

/-- Constant-term functional `Dual R L` of any `Ft : Dual R⟦X⟧ (FormalDeformation hμ)`. -/
noncomputable def constantFunctional (Ft : Dual R⟦X⟧ (FormalDeformation hμ)) : Dual R L :=
  FormalSeriesModule.specializeDual (Ft.comp (linearEquivSeries hμ).symm.toLinearMap)

@[simp, grind =] theorem constantFunctional_apply (Ft : Dual R⟦X⟧ (FormalDeformation hμ)) (x : L) :
    constantFunctional Ft x = PowerSeries.constantCoeff (Ft (inl hμ x)) := rfl

/-- Canonical `R⟦X⟧`-linear lift of `F₀ : Dual R L` to `Dual R⟦X⟧ (FormalDeformation hμ)`. -/
noncomputable def liftFunctional (hμ : IsFormalDeformation μ) (F₀ : Dual R L) :
    Dual R⟦X⟧ (FormalDeformation hμ) :=
  (FormalSeriesModule.liftDual F₀).comp (linearEquivSeries hμ).toLinearMap

@[simp, grind =] theorem coeff_liftFunctional (F₀ : Dual R L) (x : FormalDeformation hμ) (n : ℕ) :
    PowerSeries.coeff n (liftFunctional hμ F₀ x) = F₀ (x.toVal.coeff n) := by
  simp [liftFunctional]

@[simp] theorem constantFunctional_liftFunctional (F₀ : Dual R L) :
    constantFunctional (liftFunctional hμ F₀) = F₀ := by
  ext x; simp [← PowerSeries.coeff_zero_eq_constantCoeff]

/-- Constant coefficient of the Kirillov Gram matrix of `Ft` in `basis hμ b` equals the Kirillov
Gram matrix of `constantFunctional Ft` in `b`. -/
theorem constantCoeff_toMatrix_kirillovForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R L) (Ft : Dual R⟦X⟧ (FormalDeformation hμ)) :
    (PowerSeries.constantCoeff : R⟦X⟧ →+* R).mapMatrix
        (BilinForm.toMatrix (basis hμ b) Ft.kirillovForm) =
      BilinForm.toMatrix b (constantFunctional Ft).kirillovForm := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, BilinForm.toMatrix_apply,
    BilinForm.toMatrix_apply, Dual.kirillovForm_apply, Dual.kirillovForm_apply,
    basis_apply, basis_apply, constantFunctional_apply]
  have h0 : ⁅inl hμ (b i), inl hμ (b j)⁆ =
      inl hμ ⁅b i, b j⁆ + (PowerSeries.X : R⟦X⟧) • ⟨⟨fun n ↦ μ (n + 1) (b i) (b j)⟩⟩ := by
    ext n
    cases n with
    | zero =>
      simp [inl, hμ.zero_eq, FormalSeriesModule.coeff_smul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_X]
    | succ n =>
      rw [coeff_bracket_inl, OfLieBracket.toVal_add, FormalSeriesModule.coeff_add, toVal_inl,
        FormalSeriesModule.coeff_inl, ite_eq_right_iff.mpr (Nat.succ_ne_zero n).elim, zero_add,
        OfLieBracket.toVal_smul, FormalSeriesModule.coeff_smul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 1]
      · simp [PowerSeries.coeff_X]
      · intro k _ hk1; simp [PowerSeries.coeff_X, hk1]
      · intro h1; exact (h1 (Finset.mem_range.mpr (by omega))).elim
  rw [h0, map_add, map_smul, smul_eq_mul, map_add, map_mul, PowerSeries.constantCoeff_X,
    zero_mul, add_zero]

/-- **Formal power-series Gram determinant criterion**: the Kirillov Gram matrix of `Ft` in
`basis hμ b` has unit determinant over `R⟦X⟧` iff the Kirillov Gram matrix of
`constantFunctional Ft` in `b` has unit determinant over `R`. -/
theorem isUnit_det_kirillovForm_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R L) (Ft : Dual R⟦X⟧ (FormalDeformation hμ)) :
    IsUnit (BilinForm.toMatrix (basis hμ b) Ft.kirillovForm).det ↔
      IsUnit (BilinForm.toMatrix b (constantFunctional Ft).kirillovForm).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff,
    RingHom.map_det (PowerSeries.constantCoeff : R⟦X⟧ →+* R),
    constantCoeff_toMatrix_kirillovForm b Ft]

/-- **Formal power-series Frobenius functional equivalence**: for a finite-rank free Lie algebra `L`
over `R` (with basis `b`), `Ft` is Frobenius on `FormalDeformation hμ` iff `constantFunctional Ft`
is Frobenius on `L`. -/
theorem isFrobeniusFunctional_iff {ι : Type*} [Finite ι]
    (b : Basis ι R L) (Ft : Dual R⟦X⟧ (FormalDeformation hμ)) :
    IsFrobeniusFunctional Ft ↔ IsFrobeniusFunctional (constantFunctional Ft) := by
  classical
  cases nonempty_fintype ι
  rw [isFrobeniusFunctional_iff_isUnit_det (basis hμ b) Ft,
    isFrobeniusFunctional_iff_isUnit_det b (constantFunctional Ft),
    isUnit_det_kirillovForm_iff b Ft]

/-- **Formal power-series Frobenius equivalence**: for a finite-rank free `R`-Lie algebra `L` (with
basis `b`), `FormalDeformation hμ` is Frobenius over `R⟦X⟧` iff `L` is Frobenius over `R`. -/
theorem isFrobenius_iff {ι : Type*} [Finite ι] (hμ : IsFormalDeformation μ) (b : Basis ι R L) :
    IsFrobenius R⟦X⟧ (FormalDeformation hμ) ↔ IsFrobenius R L :=
  ⟨fun ⟨Ft, hFt⟩ ↦ ⟨constantFunctional Ft, (isFrobeniusFunctional_iff b Ft).mp hFt⟩,
   fun ⟨F₀, hF₀⟩ ↦ ⟨liftFunctional hμ F₀,
     (isFrobeniusFunctional_iff b (liftFunctional hμ F₀)).mpr (by simpa using hF₀)⟩⟩

/-- **Formal power-series stability of the Frobenius property**: any formal deformation of a
finite-rank free Frobenius `R`-Lie algebra is Frobenius over `R⟦X⟧`. -/
theorem isFrobenius {ι : Type*} [Finite ι] (hμ : IsFormalDeformation μ) (b : Basis ι R L)
    (hL : IsFrobenius R L) : IsFrobenius R⟦X⟧ (FormalDeformation hμ) :=
  (isFrobenius_iff hμ b).mpr hL

end FormalDeformation

end FormalPowerSeriesDeformation

section LaurentExtension

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

namespace FormalDeformation

/-- Base change `L_⸨t⸩ = K⸨X⸩ ⊗[K⟦X⟧] L_t` of a formal deformation over a field `K` to the
Laurent series field `K⸨X⸩`. -/
abbrev laurentExtension {μ : ℕ → (L →ₗ[K] L →ₗ[K] L)} (hμ : IsFormalDeformation μ) : Type _ :=
  K⸨X⸩ ⊗[K⟦X⟧] FormalDeformation hμ

/-- Finite-dimensionality of `laurentExtension hμ` over `K⸨X⸩` when `L` is finite-dimensional
over `K`. -/
instance instFiniteDimensionalLaurentExtension [FiniteDimensional K L]
    {μ : ℕ → (L →ₗ[K] L →ₗ[K] L)} (hμ : IsFormalDeformation μ) :
    FiniteDimensional K⸨X⸩ (laurentExtension hμ) := by
  classical
  exact Module.Finite.of_basis ((basis hμ (Module.finBasis K L)).baseChange K⸨X⸩)

/-- Dimension equality `finrank K⸨X⸩ (laurentExtension hμ) = finrank K L`. -/
theorem finrank_laurentExtension [FiniteDimensional K L]
    {μ : ℕ → (L →ₗ[K] L →ₗ[K] L)} (hμ : IsFormalDeformation μ) :
    finrank K⸨X⸩ (laurentExtension hμ) = finrank K L := by
  classical
  let bL := Module.finBasis K L
  rw [Module.finrank_eq_card_basis ((basis hμ bL).baseChange K⸨X⸩),
    Module.finrank_eq_card_basis bL]
  simp

/-- **Formal power-series index upper semicontinuity**: over a field `K`, the base-changed Lie
algebra `laurentExtension hμ` over `K⸨X⸩` satisfies
`index K⸨X⸩ (laurentExtension hμ) ≤ index K L`. -/
theorem index_laurentExtension_le [FiniteDimensional K L]
    {μ : ℕ → (L →ₗ[K] L →ₗ[K] L)} (hμ : IsFormalDeformation μ) :
    index K⸨X⸩ (laurentExtension hμ) ≤ index K L := by
  obtain ⟨F, hF⟩ := exists_functionalIndex_eq_index (K := K) (L := L)
  obtain ⟨m, _, x, y, _, _, _, hdim, hxy, hxx, hyy⟩ := exists_darboux_decomposition F
  let Ft : Dual K⟦X⟧ (FormalDeformation hμ) := liftFunctional hμ F
  let FL : Dual K⸨X⸩ (laurentExtension hμ) :=
    (TensorProduct.AlgebraTensorModule.rid K⟦X⟧ K⸨X⸩ K⸨X⸩).toLinearMap.comp (Ft.baseChange K⸨X⸩)
  let w0 : Fin m ⊕ Fin m → L := Sum.elim x y
  let wt : Fin m ⊕ Fin m → FormalDeformation hμ := fun a ↦ inl hμ (w0 a)
  let wL : Fin m ⊕ Fin m → laurentExtension hμ := fun a ↦ (1 : K⸨X⸩) ⊗ₜ[K⟦X⟧] wt a
  have hFL_eval : ∀ a b : Fin m ⊕ Fin m,
      FL ⁅wL a, wL b⁆ = algebraMap K⟦X⟧ K⸨X⸩ (Ft ⁅wt a, wt b⁆) := by
    intro a b
    simp only [wL, FL, ExtendScalars.bracket_tmul, one_mul, LinearMap.comp_apply,
      LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.algebraMap_eq_smul_one]
  let Gt : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K⟦X⟧ :=
    Matrix.of fun a b ↦ Ft ⁅wt a, wt b⁆
  have hGt_const : ((PowerSeries.constantCoeff : K⟦X⟧ →+* K).mapMatrix Gt).det = 1 := by
    have hmat : (PowerSeries.constantCoeff : K⟦X⟧ →+* K).mapMatrix Gt =
        Matrix.of fun a b ↦ F.kirillovForm (Sum.elim x y a) (Sum.elim x y b) := by
      ext a b
      change PowerSeries.constantCoeff (Ft ⁅wt a, wt b⁆) =
        F.kirillovForm (Sum.elim x y a) (Sum.elim x y b)
      rw [Dual.kirillovForm_apply, ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [Ft, wt, w0, hμ.zero_eq]
    rw [hmat]
    exact det_sumElim_eq_one_of_darboux F.isAlt_kirillovForm x y
      (fun i j ↦ by rw [Dual.kirillovForm_apply]; exact hxy i j)
      (fun i j ↦ by rw [Dual.kirillovForm_apply]; exact hxx i j)
      (fun i j ↦ by rw [Dual.kirillovForm_apply]; exact hyy i j)
  have hGt_unit : IsUnit Gt.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff,
      RingHom.map_det (PowerSeries.constantCoeff : K⟦X⟧ →+* K), hGt_const]
    exact isUnit_one
  have hGL_unit : IsUnit (Matrix.of fun a b ↦ FL ⁅wL a, wL b⁆).det := by
    have heq : (Matrix.of fun a b ↦ FL ⁅wL a, wL b⁆) =
        (algebraMap K⟦X⟧ K⸨X⸩).mapMatrix Gt :=
      Matrix.ext fun a b ↦ hFL_eval a b
    rw [heq, ← RingHom.map_det (algebraMap K⟦X⟧ K⸨X⸩)]
    exact hGt_unit.map (algebraMap K⟦X⟧ K⸨X⸩)
  have hcard := card_add_functionalIndex_le_of_isUnit_gram_det FL wL hGL_unit
  rw [Fintype.card_sum, Fintype.card_fin, finrank_laurentExtension] at hcard
  have hidx := index_le_functionalIndex FL
  omega

/-- **Laurent-series stability of the Frobenius property**: if `L` is a finite-dimensional Frobenius
Lie algebra over `K`, then `laurentExtension hμ` is Frobenius over `K⸨X⸩`. -/
theorem isFrobenius_laurentExtension [FiniteDimensional K L]
    {μ : ℕ → (L →ₗ[K] L →ₗ[K] L)} (hμ : IsFormalDeformation μ) (hL : IsFrobenius K L) :
    IsFrobenius K⸨X⸩ (laurentExtension hμ) := by
  have h0 : index K L = 0 := ((tfae_isFrobenius (K := K) (L := L)).out 1 2).mp hL
  exact ((tfae_isFrobenius (K := K⸨X⸩) (L := laurentExtension hμ)).out 1 2).mpr
    (Nat.eq_zero_of_le_zero (h0 ▸ index_laurentExtension_le hμ))

end FormalDeformation

end LaurentExtension

end LieAlgebra
