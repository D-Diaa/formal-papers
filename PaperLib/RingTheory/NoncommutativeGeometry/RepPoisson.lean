module

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import PaperLib.RingTheory.NoncommutativeGeometry.DoublePoisson

import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# Representation-Space Biderivations and Van den Bergh Poisson Brackets

Following Van den Bergh's noncommutative Poisson geometry, any `R`-bilinear map
`B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)` on an associative unital `R`-algebra `A` that satisfies the outer
`A`-bimodule Leibniz rule in its second argument and the inner `A`-bimodule Leibniz rule in its
first argument (`IsDoubleBiderivation B`) induces a canonical `R`-bilinear biderivation
`hB.repBracket` on the universal matrix representation coordinate algebra
`Algebra.RepCoordRing R n A` for every finite matrix index type `n`. On coordinate generators
`x_{ij}(a) = Algebra.RepCoordRing.coord R n a i j`, it is uniquely determined by the tensor
evaluation formula

$$\{x_{ij}(a), x_{uv}(b)\} = B(a, b)'_{uj} \, B(a, b)''_{iv}
  = \mathrm{repTensorEval}_{u, j, i, v}(B(a, b)).$$

Because `IsDoubleBiderivation` does not require skew-symmetry, this construction applies uniformly
both to Van den Bergh double brackets (`IsDoubleBracket`) and to non-skew-symmetric double
biderivations such as those induced by arbitrary bilinear forms or Fox pairings. When `B` is a
double bracket, `hB.repBracket` is skew-symmetric over any commutative ring `R`, its Jacobiator on
coordinate generators equals a difference of triple-tensor evaluations of `doubleTripleBracket B`,
and when `B` is a double Poisson bracket (`IsDoublePoissonBracket`), `hB.repBracket` satisfies the
Jacobi identity over any commutative ring `R` and defines a `LinearMap.IsPoissonBracket` whenever
`2` is invertible in `R`.

## Main declarations

* `TauCeti.repTensorEval` and `TauCeti.repTripleEval`: `R`-linear evaluations of `A ⊗[R] A` and
  `(A ⊗[R] A) ⊗[R] A` in `Algebra.RepCoordRing R n A` with their equivariance rules under
  `algTensorSwap`, `tensorCycle3`, and the four outer/inner `A`-actions.
* `TauCeti.IsDoubleBiderivation`: predicate for `R`-bilinear maps `A →ₗ[R] A →ₗ[R] (A ⊗[R] A)`
  satisfying the right outer and left inner `A`-bimodule Leibniz rules, together with closure under
  `0`, `+`, `•`, `-`, vanishing on `1` and scalars, and the inclusions from `IsDoubleBracket` and
  `tensorDoubleBracket`.
* `TauCeti.IsDoubleBiderivation.repBracket`: the canonical biderivation on
  `Algebra.RepCoordRing R n A`, its coordinate formula `repBracket_coord`, Leibniz rules,
  uniqueness characterization `eq_repBracket_iff`, and linearity in `B`.
* `TauCeti.IsDoubleBracket.repBracket_skew`, `TauCeti.IsDoubleBracket.repBracket_jacobi_coord`,
  `TauCeti.IsDoubleBracket.repBracket_self`, `TauCeti.IsDoublePoissonBracket.repBracket_jacobi`,
  and `TauCeti.IsDoublePoissonBracket.isPoissonBracket_repBracket`: Van den Bergh's induced
  skew-symmetry, Jacobi identity, and Poisson bracket structure on `Algebra.RepCoordRing R n A`.
* `TauCeti.not_isDoubleBiderivation_tensorMk`,
  `TauCeti.isDoubleBiderivation_tensorDoubleBracket_symmetricForm2`,
  `TauCeti.repBracket_symmetricForm2_not_skew`,
  `TauCeti.isPoissonBracket_repBracket_symplecticForm2`,
  `TauCeti.repBracket_symplecticForm2_ne_zero`, and
  `TauCeti.repBracket_quadraticDoubleBracket_skew`: nontrivial separation witnesses on
  `TensorAlgebra ℚ (Fin 2 → ℚ)` and `TensorAlgebra ℚ ℚ`.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w

/-! ### Tensor Evaluations on `Algebra.RepCoordRing` -/

section TensorEval

variable (R : Type u) (n : Type w) {A : Type v}
  [CommSemiring R] [Fintype n] [DecidableEq n] [Semiring A] [Algebra R A]

/-- The `R`-linear tensor evaluation `(A ⊗[R] A) →ₗ[R] Algebra.RepCoordRing R n A` at matrix
indices `(u, j, i, v)`, sending a pure tensor `x ⊗ₜ y` to `coord R n x u j * coord R n y i v`. -/
noncomputable def repTensorEval (u j i v : n) :
    (A ⊗[R] A) →ₗ[R] Algebra.RepCoordRing R n A :=
  TensorProduct.lift <|
    (LinearMap.mul R (Algebra.RepCoordRing R n A)).compl₁₂
      (((LinearMap.proj j).comp (LinearMap.proj u)).comp
        (Algebra.RepCoordRing.universalRep R n A).toLinearMap)
      (((LinearMap.proj v).comp (LinearMap.proj i)).comp
        (Algebra.RepCoordRing.universalRep R n A).toLinearMap)

/-- Definitional `TensorProduct.lift` formula for `TauCeti.repTensorEval`. -/
theorem repTensorEval_def (u j i v : n) :
    repTensorEval R n (A := A) u j i v =
      TensorProduct.lift
        ((LinearMap.mul R (Algebra.RepCoordRing R n A)).compl₁₂
          (((LinearMap.proj j).comp (LinearMap.proj u)).comp
            (Algebra.RepCoordRing.universalRep R n A).toLinearMap)
          (((LinearMap.proj v).comp (LinearMap.proj i)).comp
            (Algebra.RepCoordRing.universalRep R n A).toLinearMap)) := (rfl)

/-- Action of `repTensorEval R n u j i v` on a pure tensor `x ⊗ₜ y`. -/
@[simp, grind =]
theorem repTensorEval_tmul (u j i v : n) (x y : A) :
    repTensorEval R n u j i v (x ⊗ₜ[R] y) =
      Algebra.RepCoordRing.coord R n x u j * Algebra.RepCoordRing.coord R n y i v := by
  change Algebra.RepCoordRing.universalRep R n A x u j *
      Algebra.RepCoordRing.universalRep R n A y i v = _
  rw [Algebra.RepCoordRing.universalRep_apply, Algebra.RepCoordRing.universalRep_apply]

/-- Composing `repTensorEval` with `algTensorSwap` exchanges the two index pairs `(u, j)` and
`(i, v)`. -/
@[simp, grind =]
theorem repTensorEval_tensorSwap (u j i v : n) (z : A ⊗[R] A) :
    repTensorEval R n u j i v (algTensorSwap R A z) = repTensorEval R n i v u j z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add w₁ w₂ hw₁ hw₂ => simp [hw₁, hw₂]

/-- `repTensorEval` turns `outerLeftMul R A b` into a matrix-row sum against `coord R n b`. -/
@[simp, grind =]
theorem repTensorEval_outerLeftMul (u j i v : n) (b : A) (z : A ⊗[R] A) :
    repTensorEval R n u j i v (outerLeftMul R A b z) =
      ∑ k : n, Algebra.RepCoordRing.coord R n b u k * repTensorEval R n k j i v z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [outerLeftMul_tmul, repTensorEval_tmul, Algebra.RepCoordRing.coord_mul,
      Finset.sum_mul, mul_assoc]
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [map_add, hw₁, hw₂, mul_add, Finset.sum_add_distrib]

/-- `repTensorEval` turns `outerRightMul R A c` into a matrix-column sum against `coord R n c`. -/
@[simp, grind =]
theorem repTensorEval_outerRightMul (u j i v : n) (c : A) (z : A ⊗[R] A) :
    repTensorEval R n u j i v (outerRightMul R A c z) =
      ∑ k : n, repTensorEval R n u j i k z * Algebra.RepCoordRing.coord R n c k v := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [outerRightMul_tmul, repTensorEval_tmul, Algebra.RepCoordRing.coord_mul,
      Finset.mul_sum, mul_assoc]
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [map_add, hw₁, hw₂, add_mul, Finset.sum_add_distrib]

/-- `repTensorEval` turns `innerLeftMul R A a` into a matrix-row sum against `coord R n a`. -/
@[simp, grind =]
theorem repTensorEval_innerLeftMul (u j i v : n) (a : A) (z : A ⊗[R] A) :
    repTensorEval R n u j i v (innerLeftMul R A a z) =
      ∑ k : n, Algebra.RepCoordRing.coord R n a i k * repTensorEval R n u j k v z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [innerLeftMul_tmul, repTensorEval_tmul, Algebra.RepCoordRing.coord_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ac_rfl
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [map_add, hw₁, hw₂, mul_add, Finset.sum_add_distrib]

/-- `repTensorEval` turns `innerRightMul R A b` into a matrix-column sum against `coord R n b`. -/
@[simp, grind =]
theorem repTensorEval_innerRightMul (u j i v : n) (b : A) (z : A ⊗[R] A) :
    repTensorEval R n u j i v (innerRightMul R A b z) =
      ∑ k : n, repTensorEval R n u k i v z * Algebra.RepCoordRing.coord R n b k j := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [innerRightMul_tmul, repTensorEval_tmul, Algebra.RepCoordRing.coord_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ac_rfl
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [map_add, hw₁, hw₂, add_mul, Finset.sum_add_distrib]

/-- The `R`-linear triple tensor evaluation `((A ⊗[R] A) ⊗[R] A) →ₗ[R] Algebra.RepCoordRing R n A`
sending `(x ⊗ₜ y) ⊗ₜ z` to `coord R n x p₁ q₁ * coord R n y p₂ q₂ * coord R n z p₃ q₃`. -/
noncomputable def repTripleEval (p₁ q₁ p₂ q₂ p₃ q₃ : n) :
    ((A ⊗[R] A) ⊗[R] A) →ₗ[R] Algebra.RepCoordRing R n A :=
  TensorProduct.lift <|
    (LinearMap.mul R (Algebra.RepCoordRing R n A)).compl₁₂
      (repTensorEval R n p₁ q₁ p₂ q₂)
      (((LinearMap.proj q₃).comp (LinearMap.proj p₃)).comp
        (Algebra.RepCoordRing.universalRep R n A).toLinearMap)

/-- Definitional `TensorProduct.lift` formula for `TauCeti.repTripleEval`. -/
theorem repTripleEval_def (p₁ q₁ p₂ q₂ p₃ q₃ : n) :
    repTripleEval R n (A := A) p₁ q₁ p₂ q₂ p₃ q₃ =
      TensorProduct.lift
        ((LinearMap.mul R (Algebra.RepCoordRing R n A)).compl₁₂
          (repTensorEval R n p₁ q₁ p₂ q₂)
          (((LinearMap.proj q₃).comp (LinearMap.proj p₃)).comp
            (Algebra.RepCoordRing.universalRep R n A).toLinearMap)) := (rfl)

/-- Action of `repTripleEval` on a partially factored tensor `w ⊗ₜ z`. -/
@[simp, grind =]
theorem repTripleEval_tmul_left (p₁ q₁ p₂ q₂ p₃ q₃ : n) (w : A ⊗[R] A) (z : A) :
    repTripleEval R n p₁ q₁ p₂ q₂ p₃ q₃ (w ⊗ₜ[R] z) =
      repTensorEval R n p₁ q₁ p₂ q₂ w * Algebra.RepCoordRing.coord R n z p₃ q₃ := by
  change repTensorEval R n p₁ q₁ p₂ q₂ w * Algebra.RepCoordRing.universalRep R n A z p₃ q₃ = _
  rw [Algebra.RepCoordRing.universalRep_apply]

/-- Action of `repTripleEval` on a pure triple tensor `(x ⊗ₜ y) ⊗ₜ z`. -/
theorem repTripleEval_tmul (p₁ q₁ p₂ q₂ p₃ q₃ : n) (x y z : A) :
    repTripleEval R n p₁ q₁ p₂ q₂ p₃ q₃ ((x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      Algebra.RepCoordRing.coord R n x p₁ q₁ *
        Algebra.RepCoordRing.coord R n y p₂ q₂ *
        Algebra.RepCoordRing.coord R n z p₃ q₃ := by
  simp [repTripleEval_tmul_left]

/-- Composing `repTripleEval` with `tensorCycle3` cyclically rotates the three index pairs. -/
@[simp, grind =]
theorem repTripleEval_tensorCycle3 (p₁ q₁ p₂ q₂ p₃ q₃ : n) (w : (A ⊗[R] A) ⊗[R] A) :
    repTripleEval R n p₁ q₁ p₂ q₂ p₃ q₃ (tensorCycle3 R A w) =
      repTripleEval R n p₂ q₂ p₃ q₃ p₁ q₁ w := by
  induction w using TensorProduct.inductionOn with
  | tmul u z =>
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [tensorCycle3_tmul, repTripleEval_tmul]
      ac_rfl
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [map_add, hw₁, hw₂]

end TensorEval

/-! ### General Double Biderivations (`IsDoubleBiderivation`) -/

section DoubleBiderivationSemiring

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]

/-- An `R`-bilinear map `B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)` is a **double biderivation** if it obeys
the outer `A`-bimodule Leibniz rule in the second argument and the inner `A`-bimodule Leibniz rule
in the first argument. Unlike `IsDoubleBracket`, skew-symmetry is not required. -/
structure IsDoubleBiderivation (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) : Prop where
  /-- Outer `A`-bimodule Leibniz rule in the second slot. -/
  leibniz_right : ∀ a b c : A,
    B a (b * c) = outerLeftMul R A b (B a c) + outerRightMul R A c (B a b)
  /-- Inner `A`-bimodule Leibniz rule in the first slot. -/
  leibniz_left : ∀ a b c : A,
    B (a * b) c = innerLeftMul R A a (B b c) + innerRightMul R A b (B a c)

/-- Characterization of `TauCeti.IsDoubleBiderivation` by its right outer and left inner Leibniz
rules. -/
theorem isDoubleBiderivation_iff (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) :
    IsDoubleBiderivation B ↔
      (∀ a b c : A, B a (b * c) = outerLeftMul R A b (B a c) + outerRightMul R A c (B a b)) ∧
      (∀ a b c : A, B (a * b) c = innerLeftMul R A a (B b c) + innerRightMul R A b (B a c)) :=
  ⟨fun h ↦ ⟨h.leibniz_right, h.leibniz_left⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Propositional unfolding of `TauCeti.IsDoubleBiderivation`. -/
theorem isDoubleBiderivation_def (B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) :
    IsDoubleBiderivation B =
      ((∀ a b c : A, B a (b * c) = outerLeftMul R A b (B a c) + outerRightMul R A c (B a b)) ∧
      (∀ a b c : A, B (a * b) c = innerLeftMul R A a (B b c) + innerRightMul R A b (B a c))) :=
  propext (isDoubleBiderivation_iff B)

/-- The zero `R`-bilinear map is a double biderivation. -/
theorem isDoubleBiderivation_zero :
    IsDoubleBiderivation (0 : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)) where
  leibniz_right _ _ _ := by simp
  leibniz_left _ _ _ := by simp

namespace IsDoubleBiderivation

/-- The sum of two double biderivations is a double biderivation. -/
theorem add {B₁ B₂ : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    (h₁ : IsDoubleBiderivation B₁) (h₂ : IsDoubleBiderivation B₂) :
    IsDoubleBiderivation (B₁ + B₂) where
  leibniz_right a b c := by
    simp only [LinearMap.add_apply, map_add, h₁.leibniz_right, h₂.leibniz_right]; ac_rfl
  leibniz_left a b c := by
    simp only [LinearMap.add_apply, map_add, h₁.leibniz_left, h₂.leibniz_left]; ac_rfl

/-- An `R`-scalar multiple of a double biderivation is a double biderivation. -/
theorem smul {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)} (r : R) (hB : IsDoubleBiderivation B) :
    IsDoubleBiderivation (r • B) where
  leibniz_right a b c := by
    simp only [LinearMap.smul_apply, map_smul, hB.leibniz_right, smul_add]
  leibniz_left a b c := by
    simp only [LinearMap.smul_apply, map_smul, hB.leibniz_left, smul_add]

end IsDoubleBiderivation

end DoubleBiderivationSemiring

section DoubleBiderivationRing

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

namespace IsDoubleBiderivation

variable {B B₁ B₂ : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}

/-- Negation of a double biderivation is a double biderivation. -/
theorem neg (hB : IsDoubleBiderivation B) : IsDoubleBiderivation (-B) where
  leibniz_right a b c := by
    simp only [LinearMap.neg_apply, map_neg, hB.leibniz_right, neg_add]
  leibniz_left a b c := by
    simp only [LinearMap.neg_apply, map_neg, hB.leibniz_left, neg_add]

/-- Difference of two double biderivations is a double biderivation. -/
theorem sub (h₁ : IsDoubleBiderivation B₁) (h₂ : IsDoubleBiderivation B₂) :
    IsDoubleBiderivation (B₁ - B₂) where
  leibniz_right a b c := by
    simp only [LinearMap.sub_apply, map_sub, h₁.leibniz_right, h₂.leibniz_right]; abel
  leibniz_left a b c := by
    simp only [LinearMap.sub_apply, map_sub, h₁.leibniz_left, h₂.leibniz_left]; abel

/-- Every double biderivation on a ring vanishes on `1` in the second slot. -/
theorem map_one_right (hB : IsDoubleBiderivation B) (a : A) : B a 1 = 0 := by
  have h := hB.leibniz_right a 1 1
  simp only [mul_one, outerLeftMul_one, outerRightMul_one] at h
  exact left_eq_add.mp h

/-- Every double biderivation on a ring vanishes on `1` in the first slot. -/
theorem map_one_left (hB : IsDoubleBiderivation B) (b : A) : B 1 b = 0 := by
  have h := hB.leibniz_left 1 1 b
  simp only [mul_one, innerLeftMul_one, innerRightMul_one] at h
  exact left_eq_add.mp h

/-- Every double biderivation vanishes on scalars `algebraMap R A r` in the second slot. -/
theorem map_algebraMap_right (hB : IsDoubleBiderivation B) (a : A) (r : R) :
    B a (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hB.map_one_right, smul_zero]

/-- Every double biderivation vanishes on scalars `algebraMap R A r` in the first slot. -/
theorem map_algebraMap_left (hB : IsDoubleBiderivation B) (r : R) (b : A) :
    B (algebraMap R A r) b = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, hB.map_one_left, smul_zero]

end IsDoubleBiderivation

/-- Every Van den Bergh double bracket is a double biderivation. -/
theorem IsDoubleBracket.isDoubleBiderivation {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}
    (hB : IsDoubleBracket B) : IsDoubleBiderivation B where
  leibniz_right := hB.leibniz_right
  leibniz_left := hB.leibniz_left

/-- For any bilinear form `ω : V →ₗ[R] V →ₗ[R] R` (not necessarily skew-symmetric),
`tensorDoubleBracket ω` is a double biderivation on `TensorAlgebra R V`. -/
theorem isDoubleBiderivation_tensorDoubleBracket {V : Type*} [AddCommMonoid V] [Module R V]
    (ω : V →ₗ[R] V →ₗ[R] R) :
    IsDoubleBiderivation (tensorDoubleBracket ω) where
  leibniz_right := tensorDoubleBracket_leibniz_right ω
  leibniz_left := tensorDoubleBracket_leibniz_left ω

end DoubleBiderivationRing

/-! ### Induced Biderivation on `Algebra.RepCoordRing` -/

section RepBracketConstruction

variable {R : Type u} {A : Type v} {n : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Fintype n] [DecidableEq n]

namespace IsDoubleBiderivation

variable {B B₁ B₂ : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}

private noncomputable def repRightDualLift (hB : IsDoubleBiderivation B) (a : A) (i j : n) :
    A →ₐ[R] Matrix n n
      (TrivSqZeroExt (Algebra.RepCoordRing R n A) (Algebra.RepCoordRing R n A)) where
  toFun b := Matrix.of fun u v ↦
    TrivSqZeroExt.inl (Algebra.RepCoordRing.coord R n b u v) +
      TrivSqZeroExt.inr (repTensorEval R n u j i v (B a b))
  map_one' := by
    ext u v <;>
    · simp only [Matrix.of_apply, Algebra.RepCoordRing.coord_one, hB.map_one_right, map_zero,
        TrivSqZeroExt.inr_zero, add_zero, Matrix.one_apply]
      split_ifs <;> simp
  map_mul' b c := by
    ext u v
    · simp [Algebra.RepCoordRing.coord_mul, Matrix.mul_apply, TrivSqZeroExt.fst_sum]
    · simp only [Matrix.of_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, hB.leibniz_right, map_add,
        repTensorEval_outerLeftMul, repTensorEval_outerRightMul, Matrix.mul_apply,
        TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, smul_eq_mul, op_smul_eq_mul,
        Finset.sum_add_distrib]
  map_zero' := by ext u v <;> simp
  map_add' b c := by ext u v <;> simp [add_add_add_comm]
  commutes' r := by
    ext u v <;>
    · simp only [Matrix.of_apply, Algebra.RepCoordRing.coord_algebraMap,
        hB.map_algebraMap_right, map_zero, TrivSqZeroExt.inr_zero, add_zero,
        Matrix.algebraMap_matrix_apply, TrivSqZeroExt.algebraMap_eq_inl']
      split_ifs <;> simp

private noncomputable def repBracketRightGen (hB : IsDoubleBiderivation B) (a : A) (i j : n) :
    Derivation R (Algebra.RepCoordRing R n A) (Algebra.RepCoordRing R n A) :=
  let S := Algebra.RepCoordRing R n A
  let ψ : S →ₐ[R] TrivSqZeroExt S S :=
    (Algebra.RepCoordRing.homEquiv R n A (TrivSqZeroExt S S)).symm (hB.repRightDualLift a i j)
  have hfst : (TrivSqZeroExt.fstHom R S S).comp ψ = IsScalarTower.toAlgHom R S S := by
    ext b u v; simp [ψ, repRightDualLift, S]
  (derivationToTrivSqZeroExtEquivLift R S S).symm ⟨ψ, hfst⟩

private theorem repBracketRightGen_coord (hB : IsDoubleBiderivation B) (a b : A) (i j u v : n) :
    hB.repBracketRightGen a i j (Algebra.RepCoordRing.coord R n b u v) =
      repTensorEval R n u j i v (B a b) := by
  simp [repBracketRightGen, repRightDualLift]

private theorem repBracketRightGen_one (hB : IsDoubleBiderivation B) (i j : n) :
    hB.repBracketRightGen 1 i j = 0 := by
  ext b u v; simp [repBracketRightGen_coord, hB.map_one_left]

private theorem repBracketRightGen_zero (hB : IsDoubleBiderivation B) (i j : n) :
    hB.repBracketRightGen 0 i j = 0 := by ext b u v; simp [repBracketRightGen_coord]

private theorem repBracketRightGen_add (hB : IsDoubleBiderivation B) (a b : A) (i j : n) :
    hB.repBracketRightGen (a + b) i j =
      hB.repBracketRightGen a i j + hB.repBracketRightGen b i j := by
  ext c u v; simp [repBracketRightGen_coord]

private theorem repBracketRightGen_algebraMap (hB : IsDoubleBiderivation B) (r : R) (i j : n) :
    hB.repBracketRightGen (algebraMap R A r) i j = 0 := by
  ext c u v; simp [repBracketRightGen_coord, hB.map_algebraMap_left]

private theorem derivation_sum_apply {ι : Type*} (s : Finset ι)
    (D : ι → Derivation R (Algebra.RepCoordRing R n A) (Algebra.RepCoordRing R n A))
    (x : Algebra.RepCoordRing R n A) :
    (∑ k ∈ s, D k) x = ∑ k ∈ s, D k x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private theorem repBracketRightGen_mul (hB : IsDoubleBiderivation B) (a b : A) (i j : n) :
    hB.repBracketRightGen (a * b) i j =
      ∑ k : n, Algebra.RepCoordRing.coord R n a i k • hB.repBracketRightGen b k j +
        ∑ k : n, Algebra.RepCoordRing.coord R n b k j • hB.repBracketRightGen a i k := by
  ext c u v
  simp only [repBracketRightGen_coord, hB.leibniz_left, map_add, repTensorEval_innerLeftMul,
    repTensorEval_innerRightMul, add_apply, derivation_sum_apply, smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private noncomputable def repLeftDualLift (hB : IsDoubleBiderivation B)
    (g : Algebra.RepCoordRing R n A) :
    A →ₐ[R] Matrix n n
      (TrivSqZeroExt (Algebra.RepCoordRing R n A) (Algebra.RepCoordRing R n A)) where
  toFun a := Matrix.of fun i j ↦
    TrivSqZeroExt.inl (Algebra.RepCoordRing.coord R n a i j) +
      TrivSqZeroExt.inr (hB.repBracketRightGen a i j g)
  map_one' := by
    ext i j <;>
    · simp only [Matrix.of_apply, Algebra.RepCoordRing.coord_one, hB.repBracketRightGen_one,
        zero_apply, TrivSqZeroExt.inr_zero, add_zero, Matrix.one_apply]
      split_ifs <;> simp
  map_mul' a b := by
    ext i j
    · simp [Algebra.RepCoordRing.coord_mul, Matrix.mul_apply, TrivSqZeroExt.fst_sum]
    · simp only [Matrix.of_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, hB.repBracketRightGen_mul, add_apply,
        derivation_sum_apply, smul_apply, smul_eq_mul, Matrix.mul_apply, TrivSqZeroExt.snd_sum,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, op_smul_eq_mul, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  map_zero' := by ext i j <;> simp [hB.repBracketRightGen_zero]
  map_add' a b := by ext i j <;> simp [hB.repBracketRightGen_add, add_add_add_comm]
  commutes' r := by
    ext i j <;>
    · simp only [Matrix.of_apply, Algebra.RepCoordRing.coord_algebraMap,
        hB.repBracketRightGen_algebraMap, zero_apply, TrivSqZeroExt.inr_zero, add_zero,
        Matrix.algebraMap_matrix_apply, TrivSqZeroExt.algebraMap_eq_inl']
      split_ifs <;> simp

private noncomputable def repBracketLeftDeriv (hB : IsDoubleBiderivation B)
    (g : Algebra.RepCoordRing R n A) :
    Derivation R (Algebra.RepCoordRing R n A) (Algebra.RepCoordRing R n A) :=
  let S := Algebra.RepCoordRing R n A
  let ψ : S →ₐ[R] TrivSqZeroExt S S :=
    (Algebra.RepCoordRing.homEquiv R n A (TrivSqZeroExt S S)).symm (hB.repLeftDualLift g)
  have hfst : (TrivSqZeroExt.fstHom R S S).comp ψ = IsScalarTower.toAlgHom R S S := by
    ext a i j; simp [ψ, repLeftDualLift, S]
  (derivationToTrivSqZeroExtEquivLift R S S).symm ⟨ψ, hfst⟩

private theorem repBracketLeftDeriv_coord (hB : IsDoubleBiderivation B)
    (g : Algebra.RepCoordRing R n A) (a : A) (i j : n) :
    hB.repBracketLeftDeriv g (Algebra.RepCoordRing.coord R n a i j) =
      hB.repBracketRightGen a i j g := by
  simp [repBracketLeftDeriv, repLeftDualLift]

private theorem repBracketLeftDeriv_add (hB : IsDoubleBiderivation B)
    (g₁ g₂ : Algebra.RepCoordRing R n A) :
    hB.repBracketLeftDeriv (g₁ + g₂) =
      hB.repBracketLeftDeriv g₁ + hB.repBracketLeftDeriv g₂ := by
  ext a i j; simp [repBracketLeftDeriv_coord]

private theorem repBracketLeftDeriv_smul (hB : IsDoubleBiderivation B) (r : R)
    (g : Algebra.RepCoordRing R n A) :
    hB.repBracketLeftDeriv (r • g) = r • hB.repBracketLeftDeriv g := by
  ext a i j; simp [repBracketLeftDeriv_coord]

private theorem repBracketLeftDeriv_mul (hB : IsDoubleBiderivation B)
    (g₁ g₂ : Algebra.RepCoordRing R n A) :
    hB.repBracketLeftDeriv (g₁ * g₂) =
      g₁ • hB.repBracketLeftDeriv g₂ + g₂ • hB.repBracketLeftDeriv g₁ := by
  ext a i j; simp only [repBracketLeftDeriv_coord, Derivation.leibniz, add_apply, smul_apply]

private theorem repBracketLeftDeriv_one (hB : IsDoubleBiderivation B) :
    hB.repBracketLeftDeriv (1 : Algebra.RepCoordRing R n A) = 0 := by
  ext a i j; simp [repBracketLeftDeriv_coord]

/-- The canonical `R`-bilinear biderivation on `Algebra.RepCoordRing R n A` induced by a double
biderivation `hB : IsDoubleBiderivation B`, uniquely characterized on coordinate generators by
`hB.repBracket (coord R n a i j) (coord R n b u v) = repTensorEval R n u j i v (B a b)`. -/
noncomputable def repBracket (hB : IsDoubleBiderivation B) :
    Algebra.RepCoordRing R n A →ₗ[R]
      Algebra.RepCoordRing R n A →ₗ[R] Algebra.RepCoordRing R n A where
  toFun f :=
    { toFun g := hB.repBracketLeftDeriv g f
      map_add' g₁ g₂ := congr($(hB.repBracketLeftDeriv_add g₁ g₂) f)
      map_smul' r g := congr($(hB.repBracketLeftDeriv_smul r g) f) }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ (hB.repBracketLeftDeriv g).map_add f₁ f₂
  map_smul' r f := LinearMap.ext fun g ↦ (hB.repBracketLeftDeriv g).map_smul r f

/-- Value of `hB.repBracket` on coordinate generators `coord R n a i j` and `coord R n b u v`. -/
@[simp, grind =]
theorem repBracket_coord (hB : IsDoubleBiderivation B) (a b : A) (i j u v : n) :
    hB.repBracket (Algebra.RepCoordRing.coord R n a i j)
        (Algebra.RepCoordRing.coord R n b u v) =
      repTensorEval R n u j i v (B a b) := by
  change hB.repBracketLeftDeriv (Algebra.RepCoordRing.coord R n b u v)
      (Algebra.RepCoordRing.coord R n a i j) = _
  rw [repBracketLeftDeriv_coord, repBracketRightGen_coord]

/-- Right Leibniz rule for `hB.repBracket` on `Algebra.RepCoordRing R n A`. -/
theorem repBracket_leibniz_right (hB : IsDoubleBiderivation B)
    (f g h : Algebra.RepCoordRing R n A) :
    hB.repBracket f (g * h) = hB.repBracket f g * h + g * hB.repBracket f h := by
  change hB.repBracketLeftDeriv (g * h) f =
    hB.repBracketLeftDeriv g f * h + g * hB.repBracketLeftDeriv h f
  rw [hB.repBracketLeftDeriv_mul g h, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    add_comm, mul_comm h]

/-- Left Leibniz rule for `hB.repBracket` on `Algebra.RepCoordRing R n A`. -/
theorem repBracket_leibniz_left (hB : IsDoubleBiderivation B)
    (f g h : Algebra.RepCoordRing R n A) :
    hB.repBracket (f * g) h = f * hB.repBracket g h + hB.repBracket f h * g := by
  change hB.repBracketLeftDeriv h (f * g) =
    f * hB.repBracketLeftDeriv h g + hB.repBracketLeftDeriv h f * g
  rw [(hB.repBracketLeftDeriv h).leibniz f g, smul_eq_mul, smul_eq_mul, mul_comm g]

/-- `hB.repBracket` vanishes on `1` in its right argument. -/
@[simp, grind =]
theorem repBracket_one_right (hB : IsDoubleBiderivation B) (f : Algebra.RepCoordRing R n A) :
    hB.repBracket f 1 = 0 := by
  change hB.repBracketLeftDeriv 1 f = 0
  rw [hB.repBracketLeftDeriv_one, zero_apply]

/-- `hB.repBracket` vanishes on `1` in its left argument. -/
@[simp, grind =]
theorem repBracket_one_left (hB : IsDoubleBiderivation B) (g : Algebra.RepCoordRing R n A) :
    hB.repBracket 1 g = 0 :=
  (hB.repBracketLeftDeriv g).map_one_eq_zero

private noncomputable def mkRightDeriv {P : Algebra.RepCoordRing R n A →ₗ[R]
    Algebra.RepCoordRing R n A →ₗ[R] Algebra.RepCoordRing R n A}
    (hR : ∀ f g h, P f (g * h) = P f g * h + g * P f h)
    (f : Algebra.RepCoordRing R n A) :
    Derivation R (Algebra.RepCoordRing R n A) (Algebra.RepCoordRing R n A) where
  toLinearMap := P f
  map_one_eq_zero' := by
    have h := hR f 1 1
    simp only [mul_one, one_mul] at h
    exact left_eq_add.mp h
  leibniz' g h := by
    rw [hR f g h, smul_eq_mul, smul_eq_mul, add_comm, mul_comm h]

private noncomputable def mkLeftDeriv {P : Algebra.RepCoordRing R n A →ₗ[R]
    Algebra.RepCoordRing R n A →ₗ[R] Algebra.RepCoordRing R n A}
    (hL : ∀ f g h, P (f * g) h = f * P g h + P f h * g)
    (h : Algebra.RepCoordRing R n A) :
    Derivation R (Algebra.RepCoordRing R n A) (Algebra.RepCoordRing R n A) where
  toLinearMap := P.flip h
  map_one_eq_zero' := by
    have h1 := hL 1 1 h
    simp only [mul_one, one_mul] at h1
    exact left_eq_add.mp h1
  leibniz' f g := by
    change P (f * g) h = f • P g h + g • P f h
    rw [hL f g h, smul_eq_mul, smul_eq_mul, mul_comm g]

/-- Uniqueness characterization of `hB.repBracket`: an `R`-bilinear map `P` on
`Algebra.RepCoordRing R n A` equals `hB.repBracket` if and only if `P` is a biderivation taking
the values `repTensorEval R n u j i v (B a b)` on coordinate generators. -/
theorem eq_repBracket_iff (hB : IsDoubleBiderivation B)
    {P : Algebra.RepCoordRing R n A →ₗ[R]
      Algebra.RepCoordRing R n A →ₗ[R] Algebra.RepCoordRing R n A} :
    P = hB.repBracket ↔
      (∀ f g h, P f (g * h) = P f g * h + g * P f h) ∧
      (∀ f g h, P (f * g) h = f * P g h + P f h * g) ∧
      (∀ (a b : A) (i j u v : n),
        P (Algebra.RepCoordRing.coord R n a i j) (Algebra.RepCoordRing.coord R n b u v) =
          repTensorEval R n u j i v (B a b)) := by
  refine ⟨fun hP ↦ ⟨hP ▸ hB.repBracket_leibniz_right, hP ▸ hB.repBracket_leibniz_left,
      fun a b i j u v ↦ hP ▸ hB.repBracket_coord a b i j u v⟩, ?_⟩
  rintro ⟨hR, hL, hcoord⟩
  have hgen : ∀ (a : A) (i j : n) (g : Algebra.RepCoordRing R n A),
      P (Algebra.RepCoordRing.coord R n a i j) g =
        hB.repBracket (Algebra.RepCoordRing.coord R n a i j) g := fun a i j g ↦ by
    have hD : mkRightDeriv hR (Algebra.RepCoordRing.coord R n a i j) =
        mkRightDeriv hB.repBracket_leibniz_right (Algebra.RepCoordRing.coord R n a i j) := by
      ext b u v
      exact (hcoord a b i j u v).trans (hB.repBracket_coord a b i j u v).symm
    exact congr($hD g)
  ext f g
  have hD : mkLeftDeriv hL g = mkLeftDeriv hB.repBracket_leibniz_left g := by
    ext a i j
    exact hgen a i j g
  exact congr($hD f)

/-- The zero double biderivation induces the zero bracket on `Algebra.RepCoordRing R n A`. -/
@[simp, grind =]
theorem repBracket_zero :
    (isDoubleBiderivation_zero (R := R) (A := A)).repBracket (n := n) = 0 := by
  symm; rw [eq_repBracket_iff]
  exact ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp⟩

/-- `repBracket` is additive in the double biderivation. -/
theorem repBracket_add (h₁ : IsDoubleBiderivation B₁) (h₂ : IsDoubleBiderivation B₂) :
    (h₁.add h₂).repBracket (n := n) = h₁.repBracket + h₂.repBracket := by
  symm; rw [eq_repBracket_iff]
  refine ⟨fun f g h ↦ ?_, fun f g h ↦ ?_, fun a b i j u v ↦ ?_⟩
  · simp only [LinearMap.add_apply, h₁.repBracket_leibniz_right, h₂.repBracket_leibniz_right,
      add_mul, mul_add]; abel
  · simp only [LinearMap.add_apply, h₁.repBracket_leibniz_left, h₂.repBracket_leibniz_left,
      add_mul, mul_add]; abel
  · simp only [LinearMap.add_apply, repBracket_coord, map_add]

/-- `repBracket` is `R`-homogeneous in the double biderivation. -/
theorem repBracket_smul (r : R) (hB : IsDoubleBiderivation B) :
    (hB.smul r).repBracket (n := n) = r • hB.repBracket := by
  symm; rw [eq_repBracket_iff]
  refine ⟨fun f g h ↦ ?_, fun f g h ↦ ?_, fun a b i j u v ↦ ?_⟩
  · simp only [LinearMap.smul_apply, hB.repBracket_leibniz_right, smul_add, smul_mul_assoc,
      mul_smul_comm]
  · simp only [LinearMap.smul_apply, hB.repBracket_leibniz_left, smul_add, smul_mul_assoc,
      mul_smul_comm]
  · simp only [LinearMap.smul_apply, repBracket_coord, map_smul]

/-- `repBracket` preserves negation of double biderivations. -/
theorem repBracket_neg (hB : IsDoubleBiderivation B) :
    hB.neg.repBracket (n := n) = -hB.repBracket := by
  symm; rw [eq_repBracket_iff]
  refine ⟨fun f g h ↦ ?_, fun f g h ↦ ?_, fun a b i j u v ↦ ?_⟩
  · simp only [LinearMap.neg_apply, hB.repBracket_leibniz_right, neg_add, neg_mul, mul_neg]
  · simp only [LinearMap.neg_apply, hB.repBracket_leibniz_left, neg_add, neg_mul, mul_neg]
  · simp only [LinearMap.neg_apply, repBracket_coord, map_neg]

/-- `repBracket` preserves subtraction of double biderivations. -/
theorem repBracket_sub (h₁ : IsDoubleBiderivation B₁) (h₂ : IsDoubleBiderivation B₂) :
    (h₁.sub h₂).repBracket (n := n) = h₁.repBracket - h₂.repBracket := by
  symm; rw [eq_repBracket_iff]
  refine ⟨fun f g h ↦ ?_, fun f g h ↦ ?_, fun a b i j u v ↦ ?_⟩
  · simp only [LinearMap.sub_apply, h₁.repBracket_leibniz_right, h₂.repBracket_leibniz_right,
      sub_mul, mul_sub]; abel
  · simp only [LinearMap.sub_apply, h₁.repBracket_leibniz_left, h₂.repBracket_leibniz_left,
      sub_mul, mul_sub]; abel
  · simp only [LinearMap.sub_apply, repBracket_coord, map_sub]

end IsDoubleBiderivation

end RepBracketConstruction

/-! ### Van den Bergh Induced Poisson Bracket on `Algebra.RepCoordRing` -/

section VanDenBerghPoisson

variable {R : Type u} {A : Type v} {n : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Fintype n] [DecidableEq n]

namespace IsDoubleBracket

variable {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}

/-- Van den Bergh skew-symmetry: for any double bracket `B` over any commutative ring `R`, the
induced representation-space bracket is skew-symmetric. -/
theorem repBracket_skew (hB : IsDoubleBracket B) (f g : Algebra.RepCoordRing R n A) :
    hB.isDoubleBiderivation.repBracket f g = -hB.isDoubleBiderivation.repBracket g f := by
  let P : Algebra.RepCoordRing R n A →ₗ[R]
      Algebra.RepCoordRing R n A →ₗ[R] Algebra.RepCoordRing R n A :=
    -hB.isDoubleBiderivation.repBracket.flip
  have hP : P = hB.isDoubleBiderivation.repBracket := by
    rw [IsDoubleBiderivation.eq_repBracket_iff]
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun a b i j u v ↦ ?_⟩
    · simp only [P, LinearMap.neg_apply, LinearMap.flip_apply,
        hB.isDoubleBiderivation.repBracket_leibniz_left, neg_add, mul_neg, neg_mul, add_comm]
    · simp only [P, LinearMap.neg_apply, LinearMap.flip_apply,
        hB.isDoubleBiderivation.repBracket_leibniz_right, neg_add, mul_neg, neg_mul, add_comm]
    · simp only [P, LinearMap.neg_apply, LinearMap.flip_apply,
        IsDoubleBiderivation.repBracket_coord, hB.skew a b, map_neg, neg_neg,
        repTensorEval_tensorSwap]
  exact congr($hP.symm f g)

private theorem repBracket_coord_repTensorEval (hB : IsDoubleBracket B)
    (a : A) (i j u v p q : n) (z : A ⊗[R] A) :
    hB.isDoubleBiderivation.repBracket (Algebra.RepCoordRing.coord R n a i j)
        (repTensorEval R n p v u q z) =
      repTripleEval R n p j i v u q (doubleBracketLeft B a z) +
        repTripleEval R n u j i q p v (doubleBracketLeft B a (algTensorSwap R A z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [repTensorEval_tmul, hB.isDoubleBiderivation.repBracket_leibniz_right,
      IsDoubleBiderivation.repBracket_coord, doubleBracketLeft_tmul, tensorSwap_tmul,
      repTripleEval_tmul_left]
    rw [mul_comm (Algebra.RepCoordRing.coord R n x p v)]
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [map_add, hw₁, hw₂]
    abel

private theorem repBracket_coord_nested (hB : IsDoubleBracket B)
    (a b c : A) (i j u v p q : n) :
    hB.isDoubleBiderivation.repBracket (Algebra.RepCoordRing.coord R n a i j)
        (hB.isDoubleBiderivation.repBracket
          (Algebra.RepCoordRing.coord R n b u v) (Algebra.RepCoordRing.coord R n c p q)) =
      repTripleEval R n p j i v u q (doubleBracketLeft B a (B b c)) -
        repTripleEval R n u j i q p v (doubleBracketLeft B a (B c b)) := by
  rw [IsDoubleBiderivation.repBracket_coord, hB.repBracket_coord_repTensorEval]
  have hswap : algTensorSwap R A (B b c) = -B c b := by
    rw [hB.skew b c, neg_neg]
  rw [hswap, map_neg, map_neg, sub_eq_add_neg]

/-- Fundamental Van den Bergh representation-space Jacobiator formula on coordinate generators:
the cyclic Jacobiator equals a difference of triple-tensor evaluations of
`doubleTripleBracket B`. -/
theorem repBracket_jacobi_coord (hB : IsDoubleBracket B) (a b c : A) (i j u v p q : n) :
    hB.isDoubleBiderivation.repBracket (Algebra.RepCoordRing.coord R n a i j)
        (hB.isDoubleBiderivation.repBracket
          (Algebra.RepCoordRing.coord R n b u v) (Algebra.RepCoordRing.coord R n c p q)) +
      hB.isDoubleBiderivation.repBracket (Algebra.RepCoordRing.coord R n b u v)
        (hB.isDoubleBiderivation.repBracket
          (Algebra.RepCoordRing.coord R n c p q) (Algebra.RepCoordRing.coord R n a i j)) +
      hB.isDoubleBiderivation.repBracket (Algebra.RepCoordRing.coord R n c p q)
        (hB.isDoubleBiderivation.repBracket
          (Algebra.RepCoordRing.coord R n a i j) (Algebra.RepCoordRing.coord R n b u v)) =
      repTripleEval R n p j i v u q (doubleTripleBracket B a b c) -
        repTripleEval R n u j i q p v (doubleTripleBracket B a c b) := by
  rw [hB.repBracket_coord_nested a b c i j u v p q,
    hB.repBracket_coord_nested b c a u v p q i j,
    hB.repBracket_coord_nested c a b p q i j u v,
    doubleTripleBracket_def, doubleTripleBracket_def]
  simp only [map_add, repTripleEval_tensorCycle3]
  abel

private noncomputable def jacobiatorDerivThird (hB : IsDoubleBracket B)
    (f g : Algebra.RepCoordRing R n A) :
    Derivation R (Algebra.RepCoordRing R n A) (Algebra.RepCoordRing R n A) where
  toLinearMap :=
    let P := hB.isDoubleBiderivation.repBracket (n := n)
    (P f).comp (P g) + (P g).comp (P.flip f) + P.flip (P f g)
  map_one_eq_zero' := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      IsDoubleBiderivation.repBracket_one_right, IsDoubleBiderivation.repBracket_one_left,
      map_zero, add_zero]
  leibniz' h₁ h₂ := by
    let P := hB.isDoubleBiderivation.repBracket (n := n)
    change P f (P g (h₁ * h₂)) + P g (P (h₁ * h₂) f) + P (h₁ * h₂) (P f g) =
      h₁ • (P f (P g h₂) + P g (P h₂ f) + P h₂ (P f g)) +
        h₂ • (P f (P g h₁) + P g (P h₁ f) + P h₁ (P f g))
    have hskew₁ : P h₁ f = -P f h₁ := hB.repBracket_skew h₁ f
    have hskew₂ : P h₂ f = -P f h₂ := hB.repBracket_skew h₂ f
    simp only [P, hB.isDoubleBiderivation.repBracket_leibniz_right,
      hB.isDoubleBiderivation.repBracket_leibniz_left, map_add, smul_eq_mul]
    rw [hskew₁, hskew₂]
    ring

private theorem jacobiatorDerivThird_apply (hB : IsDoubleBracket B)
    (f g h : Algebra.RepCoordRing R n A) :
    hB.jacobiatorDerivThird f g h =
      hB.isDoubleBiderivation.repBracket f (hB.isDoubleBiderivation.repBracket g h) +
        hB.isDoubleBiderivation.repBracket g (hB.isDoubleBiderivation.repBracket h f) +
        hB.isDoubleBiderivation.repBracket h (hB.isDoubleBiderivation.repBracket f g) := (rfl)

/-- Over a commutative ring with `2` invertible, the representation-space bracket induced by any
double bracket is alternating (`repBracket f f = 0`). -/
theorem repBracket_self [Invertible (2 : R)] (hB : IsDoubleBracket B)
    (f : Algebra.RepCoordRing R n A) :
    hB.isDoubleBiderivation.repBracket f f = 0 := by
  have h2 : (2 : R) • hB.isDoubleBiderivation.repBracket f f = 0 := by
    rw [two_smul, eq_neg_iff_add_eq_zero.mp (hB.repBracket_skew f f)]
  calc
    hB.isDoubleBiderivation.repBracket f f
        = (⅟(2 : R) * 2) • hB.isDoubleBiderivation.repBracket f f := by
          rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : R) • ((2 : R) • hB.isDoubleBiderivation.repBracket f f) := by
          rw [mul_smul]
    _ = 0 := by rw [h2, smul_zero]

end IsDoubleBracket

namespace IsDoublePoissonBracket

variable {B : A →ₗ[R] A →ₗ[R] (A ⊗[R] A)}

/-- Van den Bergh Jacobi identity on `Algebra.RepCoordRing R n A`: for any double Poisson bracket
`B` over any commutative ring `R`, the induced representation-space bracket satisfies the Jacobi
identity. -/
theorem repBracket_jacobi (hB : IsDoublePoissonBracket B)
    (f g h : Algebra.RepCoordRing R n A) :
    hB.toIsDoubleBracket.isDoubleBiderivation.repBracket f
        (hB.toIsDoubleBracket.isDoubleBiderivation.repBracket g h) +
      hB.toIsDoubleBracket.isDoubleBiderivation.repBracket g
        (hB.toIsDoubleBracket.isDoubleBiderivation.repBracket h f) +
      hB.toIsDoubleBracket.isDoubleBiderivation.repBracket h
        (hB.toIsDoubleBracket.isDoubleBiderivation.repBracket f g) = 0 := by
  have hstep : ∀ x y : Algebra.RepCoordRing R n A,
      (∀ (c : A) (p q : n),
        hB.toIsDoubleBracket.jacobiatorDerivThird x y (Algebra.RepCoordRing.coord R n c p q) = 0) →
      ∀ z : Algebra.RepCoordRing R n A, hB.toIsDoubleBracket.jacobiatorDerivThird x y z = 0 :=
    fun x y hc z ↦ by
      have h0 : hB.toIsDoubleBracket.jacobiatorDerivThird x y = 0 :=
        Algebra.RepCoordRing.derivation_ext hc
      exact congr($h0 z)
  have hcyc : ∀ x y z : Algebra.RepCoordRing R n A,
      hB.toIsDoubleBracket.jacobiatorDerivThird x y z =
        hB.toIsDoubleBracket.jacobiatorDerivThird y z x := fun x y z ↦ by
    rw [IsDoubleBracket.jacobiatorDerivThird_apply, IsDoubleBracket.jacobiatorDerivThird_apply]
    abel
  have h1 : ∀ (a b : A) (i j u v : n) (z : Algebra.RepCoordRing R n A),
      hB.toIsDoubleBracket.jacobiatorDerivThird
        (Algebra.RepCoordRing.coord R n a i j) (Algebra.RepCoordRing.coord R n b u v) z = 0 :=
    fun a b i j u v z ↦
      hstep _ _ (fun c p q ↦ by
        rw [IsDoubleBracket.jacobiatorDerivThird_apply,
          hB.toIsDoubleBracket.repBracket_jacobi_coord, hB.jacobi, hB.jacobi, map_zero, map_zero,
          sub_self]) z
  have h2 : ∀ (a : A) (i j : n) (y z : Algebra.RepCoordRing R n A),
      hB.toIsDoubleBracket.jacobiatorDerivThird (Algebra.RepCoordRing.coord R n a i j) y z = 0 :=
    fun a i j y z ↦ by
      rw [hcyc, hcyc]
      exact hstep z (Algebra.RepCoordRing.coord R n a i j) (fun b u v ↦ by
        rw [hcyc]; exact h1 a b i j u v z) y
  rw [← IsDoubleBracket.jacobiatorDerivThird_apply hB.toIsDoubleBracket, hcyc]
  exact hstep g h (fun a i j ↦ by rw [hcyc, hcyc]; exact h2 a i j g h) f

/-- Van den Bergh's induced Poisson algebra structure on `Algebra.RepCoordRing R n A`: over any
commutative ring `R` with `2` invertible, every double Poisson bracket `B` induces a genuine
`LinearMap.IsPoissonBracket` on `Algebra.RepCoordRing R n A`. -/
theorem isPoissonBracket_repBracket [Invertible (2 : R)] (hB : IsDoublePoissonBracket B) :
    LinearMap.IsPoissonBracket
      (hB.toIsDoubleBracket.isDoubleBiderivation.repBracket (n := n)) :=
  (LinearMap.isPoissonBracket_iff _).mpr
    ⟨hB.toIsDoubleBracket.repBracket_self, hB.repBracket_jacobi,
      hB.toIsDoubleBracket.isDoubleBiderivation.repBracket_leibniz_right⟩

end IsDoublePoissonBracket

end VanDenBerghPoisson

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- Negative witness for `IsDoubleBiderivation`: over any nontrivial commutative ring `R`, the
canonical tensor pairing `TensorProduct.mk R R R` fails to be a double biderivation. -/
theorem not_isDoubleBiderivation_tensorMk {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsDoubleBiderivation (TensorProduct.mk R R R) := by
  intro h
  have h1 : (1 : R) ⊗ₜ[R] (1 : R) = 0 := h.map_one_right 1
  have hmul := congrArg (LinearMap.mul' R R) h1
  simp at hmul

/-- Separation witness between `IsDoubleBiderivation` and `IsDoubleBracket`:
`tensorDoubleBracket symmetricForm2` is a double biderivation that fails to be a double bracket. -/
theorem isDoubleBiderivation_tensorDoubleBracket_symmetricForm2 :
    IsDoubleBiderivation (tensorDoubleBracket symmetricForm2) ∧
      ¬ IsDoubleBracket (tensorDoubleBracket symmetricForm2) :=
  ⟨isDoubleBiderivation_tensorDoubleBracket symmetricForm2,
    not_isDoubleBracket_tensorDoubleBracket_symmetricForm2⟩

private noncomputable def zeroRepEvalFinTwo :
    Algebra.RepCoordRing ℚ (Fin 2) (TensorAlgebra ℚ (Fin 2 → ℚ)) →ₐ[ℚ] ℚ :=
  (Algebra.RepCoordRing.homEquiv ℚ (Fin 2) (TensorAlgebra ℚ (Fin 2 → ℚ)) ℚ).symm
    (TensorAlgebra.lift ℚ (0 : (Fin 2 → ℚ) →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ))

/-- The representation-space biderivation induced by `tensorDoubleBracket symmetricForm2` on
`Algebra.RepCoordRing ℚ (Fin 2) (TensorAlgebra ℚ (Fin 2 → ℚ))` is not skew-symmetric. -/
theorem repBracket_symmetricForm2_not_skew :
    ∃ f g : Algebra.RepCoordRing ℚ (Fin 2) (TensorAlgebra ℚ (Fin 2 → ℚ)),
      (isDoubleBiderivation_tensorDoubleBracket symmetricForm2).repBracket f g ≠
        -(isDoubleBiderivation_tensorDoubleBracket symmetricForm2).repBracket g f := by
  let f : Algebra.RepCoordRing ℚ (Fin 2) (TensorAlgebra ℚ (Fin 2 → ℚ)) :=
    Algebra.RepCoordRing.coord ℚ (Fin 2) (TensorAlgebra.ι ℚ (Pi.single 0 1)) 0 0
  refine ⟨f, f, fun h ↦ ?_⟩
  have hval : (isDoubleBiderivation_tensorDoubleBracket symmetricForm2).repBracket f f = 1 := by
    simp only [f, IsDoubleBiderivation.repBracket_coord, tensorDoubleBracket_ι_ι,
      symmetricForm2_apply, Pi.single_eq_same, mul_one, one_smul, repTensorEval_tmul,
      Algebra.RepCoordRing.coord_one, ↓reduceIte]
  rw [hval] at h
  have hpush := congrArg zeroRepEvalFinTwo h
  simp only [map_one, map_neg] at hpush
  norm_num at hpush

/-- Positive Poisson witness: `tensorDoubleBracket symplecticForm2` induces a genuine
`LinearMap.IsPoissonBracket` on `Algebra.RepCoordRing ℚ (Fin 2) (TensorAlgebra ℚ (Fin 2 → ℚ))`. -/
theorem isPoissonBracket_repBracket_symplecticForm2 :
    LinearMap.IsPoissonBracket
      ((isDoubleBiderivation_tensorDoubleBracket symplecticForm2).repBracket (n := Fin 2)) :=
  isDoublePoissonBracket_tensorDoubleBracket_symplecticForm2.isPoissonBracket_repBracket

/-- Non-vanishing witness: the Van den Bergh Poisson bracket induced by
`tensorDoubleBracket symplecticForm2` on
`Algebra.RepCoordRing ℚ (Fin 2) (TensorAlgebra ℚ (Fin 2 → ℚ))` is nonzero. -/
theorem repBracket_symplecticForm2_ne_zero :
    (isDoubleBiderivation_tensorDoubleBracket symplecticForm2).repBracket (n := Fin 2) ≠ 0 := by
  intro hzero
  have hval :
      (isDoubleBiderivation_tensorDoubleBracket symplecticForm2).repBracket
        (Algebra.RepCoordRing.coord ℚ (Fin 2) (TensorAlgebra.ι ℚ (Pi.single 0 1)) 0 0)
        (Algebra.RepCoordRing.coord ℚ (Fin 2) (TensorAlgebra.ι ℚ (Pi.single 1 1)) 0 0) = 1 := by
    simp only [IsDoubleBiderivation.repBracket_coord, tensorDoubleBracket_ι_ι,
      symplecticForm2_apply]
    have h01 : (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 0 *
        (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 1 -
        (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 1 *
        (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 0 = 1 := by simp
    rw [h01, one_smul, repTensorEval_tmul, Algebra.RepCoordRing.coord_one]
    simp
  rw [hzero] at hval
  have hpush := congrArg zeroRepEvalFinTwo hval
  simp only [LinearMap.zero_apply, map_zero, map_one] at hpush
  exact zero_ne_one hpush

/-- Non-Poisson double bracket witness: `quadraticDoubleBracket` fails `IsDoublePoissonBracket`,
yet its induced representation-space bracket on `Algebra.RepCoordRing ℚ (Fin 2) (TensorAlgebra ℚ ℚ)`
is skew-symmetric and alternating. -/
theorem repBracket_quadraticDoubleBracket_skew :
    ¬ IsDoublePoissonBracket quadraticDoubleBracket ∧
      (∀ f g : Algebra.RepCoordRing ℚ (Fin 2) (TensorAlgebra ℚ ℚ),
        isDoubleBracket_quadraticDoubleBracket.isDoubleBiderivation.repBracket f g =
          -isDoubleBracket_quadraticDoubleBracket.isDoubleBiderivation.repBracket g f) ∧
      (∀ f : Algebra.RepCoordRing ℚ (Fin 2) (TensorAlgebra ℚ ℚ),
        isDoubleBracket_quadraticDoubleBracket.isDoubleBiderivation.repBracket f f = 0) :=
  ⟨not_isDoublePoissonBracket_quadraticDoubleBracket,
    isDoubleBracket_quadraticDoubleBracket.repBracket_skew,
    isDoubleBracket_quadraticDoubleBracket.repBracket_self⟩

end Witnesses

end TauCeti
