module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Field.Rat
public import TauCeti.RingTheory.Derivation.Bimodule

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.List.Shortlex
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Linarith

/-!
# Free Algebra Derivations, Fox Calculus, Weak Algorithm, and Centralizers

Foundational noncommutative algebra for `FreeAlgebra R X`, proved under standard Lean axioms:
1. Power rule, generator extensionality, and universal bijection on canonical
   `TauCeti.BimoduleDerivation` (`FreeAlgebra.bimoduleDeriv_map_pow`,
   `FreeAlgebra.bimoduleDeriv_ext_ι`, `FreeAlgebra.bimoduleDerivEquiv`).
2. Right and left Fox partial derivatives (`FreeAlgebra.augment`, `FreeAlgebra.foxRightDeriv`,
   `FreeAlgebra.foxLeftDeriv`, `FreeAlgebra.foxRightFinsupp`, `FreeAlgebra.foxReconstruct`) and
   exactness of the augmentation ideal sequence (`FreeAlgebra.augmentation_foxExactDecomposition`).
3. Word-length filtration (`FreeAlgebra.wordDeg`, `FreeAlgebra.IsHomogeneousDeg`,
   `FreeAlgebra.homogComp`), degree additivity via a bi-invariant shortlex order on
   `FreeMonoid X`, `FreeAlgebra.domain_and_unitGroup_eq_base`, and `FreeAlgebra.unitsEquiv`.
4. Homogeneous weak algorithm (`FreeAlgebra.homogeneous_weakAlgorithm`), leading-coefficient scalar
   commutation, power commutation, Cohn's centralizer theorem
   (`FreeAlgebra.commutingPair_centralizer_commutative`), and word commutation on `FreeMonoid X`
   (`FreeMonoid.commute_iff_exists_pow`).
5. Concrete non-vacuity witnesses on `FreeAlgebra ℚ (Fin 2)`.
-/

public section

universe u v w

namespace FreeAlgebra

/-! ## Section 1: Bimodule Derivations on Free Algebras -/

section BimoduleDeriv

variable {R : Type u} {X : Type v} {M : Type w}
  [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Module (FreeAlgebra R X) M] [Module (FreeAlgebra R X)ᵐᵒᵖ M]

/-- Bimodule derivation power rule on `FreeAlgebra R X` for canonical `TauCeti.BimoduleDerivation`.
-/
theorem bimoduleDeriv_map_pow
    (d : TauCeti.BimoduleDerivation R (FreeAlgebra R X) M)
    (a : FreeAlgebra R X) (n : ℕ) :
    d (a ^ n) = ∑ i ∈ Finset.range n, (a ^ i) • (MulOpposite.op (a ^ (n - 1 - i)) • d a) := by
  induction n with
  | zero => simp [TauCeti.BimoduleDerivation.map_one_eq_zero]
  | succ n ih =>
    rw [pow_succ', d.leibniz, ih, Finset.sum_range_succ']
    simp only [pow_zero, one_smul, Nat.add_sub_cancel, Nat.sub_zero]
    have hsmul : a • ∑ i ∈ Finset.range n, (a ^ i) • (MulOpposite.op (a ^ (n - 1 - i)) • d a) =
        ∑ i ∈ Finset.range n, a • ((a ^ i) • (MulOpposite.op (a ^ (n - 1 - i)) • d a)) :=
      Finset.smul_sum
    rw [hsmul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_smul, ← pow_succ', show n - (i + 1) = n - 1 - i by omega]

/-- Two `R`-linear bimodule derivations from `FreeAlgebra R X` agreeing on all generators
`FreeAlgebra.ι R x` are equal. -/
theorem bimoduleDeriv_ext_ι
    {d₁ d₂ : TauCeti.BimoduleDerivation R (FreeAlgebra R X) M}
    (h : ∀ x : X, d₁ (FreeAlgebra.ι R x) = d₂ (FreeAlgebra.ι R x)) : d₁ = d₂ := by
  ext a
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [d₁.map_algebraMap, d₂.map_algebraMap]
  | grade1 x => exact h x
  | mul a b ha hb =>
    rw [d₁.leibniz, d₂.leibniz, ha, hb]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]

/-- Universal bijection between functions `X → M` and canonical `TauCeti.BimoduleDerivation`
objects on `FreeAlgebra R X`, constructed via `TrivSqZeroExt (FreeAlgebra R X) M`. -/
noncomputable def bimoduleDerivEquiv
    [SMulCommClass (FreeAlgebra R X) (FreeAlgebra R X)ᵐᵒᵖ M]
    [IsScalarTower R (FreeAlgebra R X) M] [IsScalarTower R (FreeAlgebra R X)ᵐᵒᵖ M] :
    (X → M) ≃ TauCeti.BimoduleDerivation R (FreeAlgebra R X) M where
  toFun f :=
    let φ : FreeAlgebra R X →ₐ[R] TrivSqZeroExt (FreeAlgebra R X) M :=
      FreeAlgebra.lift R fun x => TrivSqZeroExt.inl (FreeAlgebra.ι R x) + TrivSqZeroExt.inr (f x)
    have hfst : (TrivSqZeroExt.fstHom R (FreeAlgebra R X) M).comp φ =
        AlgHom.id R (FreeAlgebra R X) := by
      apply FreeAlgebra.hom_ext
      ext x
      simp [φ]
    have hfst_apply : ∀ a : FreeAlgebra R X, (φ a).fst = a := fun a => congr($hfst a)
    { toLinearMap :=
        ((TrivSqZeroExt.sndHom (FreeAlgebra R X) M).restrictScalars R).comp φ.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' a b := by
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
          TrivSqZeroExt.sndHom_apply, map_mul, TrivSqZeroExt.snd_mul, hfst_apply] }
  invFun d x := d (FreeAlgebra.ι R x)
  left_inv f := funext fun x => by
    change ((TrivSqZeroExt.sndHom (FreeAlgebra R X) M).restrictScalars R)
      (FreeAlgebra.lift R (fun y =>
        TrivSqZeroExt.inl (FreeAlgebra.ι R y) + TrivSqZeroExt.inr (f y))
        (FreeAlgebra.ι R x)) = f x
    rw [FreeAlgebra.lift_ι_apply]
    simp
  right_inv d := bimoduleDeriv_ext_ι fun x => by
    change ((TrivSqZeroExt.sndHom (FreeAlgebra R X) M).restrictScalars R)
      (FreeAlgebra.lift R (fun y =>
        TrivSqZeroExt.inl (FreeAlgebra.ι R y) +
          TrivSqZeroExt.inr (d (FreeAlgebra.ι R y)))
        (FreeAlgebra.ι R x)) = d (FreeAlgebra.ι R x)
    rw [FreeAlgebra.lift_ι_apply]
    simp

/-- Evaluating the universal bimodule derivation extension on a generator recovers the value. -/
@[simp] theorem bimoduleDerivEquiv_apply_ι
    [SMulCommClass (FreeAlgebra R X) (FreeAlgebra R X)ᵐᵒᵖ M]
    [IsScalarTower R (FreeAlgebra R X) M] [IsScalarTower R (FreeAlgebra R X)ᵐᵒᵖ M]
    (f : X → M) (x : X) :
    bimoduleDerivEquiv (R := R) (X := X) (M := M) f (FreeAlgebra.ι R x) = f x :=
  congrFun ((bimoduleDerivEquiv (R := R) (X := X) (M := M)).left_inv f) x

/-- Inverse of `bimoduleDerivEquiv` restricts a derivation to generators. -/
@[simp] theorem bimoduleDerivEquiv_symm_apply
    [SMulCommClass (FreeAlgebra R X) (FreeAlgebra R X)ᵐᵒᵖ M]
    [IsScalarTower R (FreeAlgebra R X) M] [IsScalarTower R (FreeAlgebra R X)ᵐᵒᵖ M]
    (d : TauCeti.BimoduleDerivation R (FreeAlgebra R X) M) (x : X) :
    (bimoduleDerivEquiv (R := R) (X := X) (M := M)).symm d x = d (FreeAlgebra.ι R x) := by rfl

end BimoduleDeriv

private noncomputable abbrev toMA {R : Type u} {X : Type v} [CommSemiring R] :
    FreeAlgebra R X ≃ₐ[R] MonoidAlgebra R (FreeMonoid X) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

private noncomputable abbrev faSupp {R : Type u} {X : Type v} [CommSemiring R]
    (a : FreeAlgebra R X) : Finset (FreeMonoid X) := (toMA a).coeff.support

/-! ## Section 2: Right and Left Fox Partial Derivatives and Augmentation Exactness -/

section FoxCalculus

variable (R : Type u) {X : Type v} [CommSemiring R]

/-- Augmentation `R`-algebra homomorphism `FreeAlgebra R X →ₐ[R] R` sending generators to `0`. -/
def augment : FreeAlgebra R X →ₐ[R] R := FreeAlgebra.algebraMapInv

/-- Definition equation for `FreeAlgebra.augment`. -/
theorem augment_def : augment R (X := X) = FreeAlgebra.algebraMapInv := by rfl

/-- The augmentation vanishes on every generator. -/
@[simp] theorem augment_ι (x : X) : augment R (FreeAlgebra.ι R x) = 0 := by
  simp [augment, FreeAlgebra.algebraMapInv]

/-- The augmentation is a left inverse to `algebraMap`. -/
theorem augment_algebraMap (r : R) :
    augment R (algebraMap R (FreeAlgebra R X) r) = r := FreeAlgebra.algebraMap_leftInverse r

/-- The augmentation preserves `1`. -/
@[simp] theorem augment_one : augment R (1 : FreeAlgebra R X) = 1 :=
  map_one (augment R)

/-- The augmentation preserves multiplication. -/
@[simp] theorem augment_mul (a b : FreeAlgebra R X) :
    augment R (a * b) = augment R a * augment R b :=
  map_mul (augment R) a b

private noncomputable def wordElem (w : FreeMonoid X) : FreeAlgebra R X :=
  (toMA (R := R) (X := X)).symm (MonoidAlgebra.single w 1)

private theorem equiv_wordElem (w : FreeMonoid X) :
    toMA (wordElem R w) = MonoidAlgebra.single w 1 := (toMA (R := R) (X := X)).apply_symm_apply _

private theorem wordElem_one : wordElem R (1 : FreeMonoid X) = 1 :=
  (toMA (R := R) (X := X)).injective <| by rw [equiv_wordElem, map_one, MonoidAlgebra.one_def]

private theorem wordElem_of (x : X) : wordElem R (FreeMonoid.of x) = FreeAlgebra.ι R x :=
  (toMA (R := R) (X := X)).injective <| by
    rw [equiv_wordElem]; simp [toMA, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

private theorem wordElem_mul (u v : FreeMonoid X) :
    wordElem R (u * v) = wordElem R u * wordElem R v :=
  (toMA (R := R) (X := X)).injective <| by
    rw [map_mul, equiv_wordElem, equiv_wordElem, equiv_wordElem, MonoidAlgebra.single_mul_single,
      mul_one]

private theorem equiv_algebraMap (r : R) :
    toMA (algebraMap R (FreeAlgebra R X) r) = MonoidAlgebra.single 1 r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, MonoidAlgebra.one_def,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private theorem augment_wordElem (w : FreeMonoid X) :
    augment R (wordElem R w) = by classical exact if w = 1 then 1 else 0 := by
  classical
  induction w using FreeMonoid.inductionOn' with
  | one => simp [wordElem_one]
  | of_mul x u _ =>
    rw [wordElem_mul, wordElem_of, augment_mul, augment_ι, zero_mul]
    have hne : FreeMonoid.of x * u ≠ 1 := fun h => by
      have hlen := congrArg (fun z : FreeMonoid X => z.toList.length) h
      simp [FreeMonoid.toList_mul] at hlen
    simp [hne]

private theorem eq_sum_wordElem (a : FreeAlgebra R X) :
    a = (toMA a).coeff.sum (fun w r => r • wordElem R w) := by
  apply (toMA (R := R) (X := X)).injective; rw [map_finsuppSum]
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (toMA a)]
  exact Finsupp.sum_congr fun w _ => by
    rw [map_smul, equiv_wordElem, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private theorem linearMap_ext_wordElem {N : Type w} [AddCommMonoid N] [Module R N]
    {f g : FreeAlgebra R X →ₗ[R] N}
    (h : ∀ w : FreeMonoid X, f (wordElem R w) = g (wordElem R w)) : f = g := by
  ext a; conv_lhs => rw [eq_sum_wordElem R a]
  conv_rhs => rw [eq_sum_wordElem R a]
  rw [map_finsuppSum, map_finsuppSum]
  exact Finsupp.sum_congr fun w _ => by rw [map_smul, map_smul, h w]

private theorem augment_eq_coeff_one (a : FreeAlgebra R X) :
    augment R a = (toMA a).coeff 1 := by
  classical
  conv_lhs => rw [eq_sum_wordElem R a]
  rw [map_finsuppSum]
  have h1 : ((toMA a).coeff.sum fun w r => augment R (r • wordElem R w)) =
      (toMA a).coeff.sum fun w r => if w = 1 then r else 0 :=
    Finsupp.sum_congr fun w _ => by rw [map_smul, augment_wordElem]; split_ifs <;> simp
  rw [h1, Finsupp.sum, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

private def coeffLinearMap : MonoidAlgebra R (FreeMonoid X) →ₗ[R] (FreeMonoid X →₀ R) where
  toFun := MonoidAlgebra.coeff
  map_add' := MonoidAlgebra.coeff_add
  map_smul' := MonoidAlgebra.coeff_smul

private noncomputable def wordLinearMap {N : Type w} [AddCommMonoid N] [Module R N]
    (g : FreeMonoid X → N) : FreeAlgebra R X →ₗ[R] N :=
  (Finsupp.lsum R fun w => LinearMap.toSpanSingleton R N (g w)) ∘ₗ
    (coeffLinearMap R).comp (toMA (R := R) (X := X)).toLinearMap

private theorem wordLinearMap_wordElem {N : Type w} [AddCommMonoid N] [Module R N]
    (g : FreeMonoid X → N) (w : FreeMonoid X) : wordLinearMap R g (wordElem R w) = g w := by
  simp [wordLinearMap, coeffLinearMap, equiv_wordElem, MonoidAlgebra.coeff_single]

/-- Right Fox partial derivative `∂_x : FreeAlgebra R X →ₗ[R] FreeAlgebra R X`, mapping a word
`of y * w'` to `w'` if `y = x` and `0` otherwise, and `1` to `0`. -/
noncomputable def foxRightDeriv [DecidableEq X] (x : X) :
    FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  wordLinearMap R fun w => match w.toList with
    | [] => 0
    | y :: t => if y = x then wordElem R (FreeMonoid.ofList t) else 0

/-- Left Fox partial derivative `∂^L_x : FreeAlgebra R X →ₗ[R] FreeAlgebra R X`, mapping a word
`w' * of y` to `w'` if `y = x` and `0` otherwise, and `1` to `0`. -/
noncomputable def foxLeftDeriv [DecidableEq X] (x : X) :
    FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  wordLinearMap R fun w => match w.toList.reverse with
    | [] => 0
    | y :: t => if y = x then wordElem R (FreeMonoid.ofList t.reverse) else 0

/-- Right Fox partial derivative vanishes on `1`. -/
@[simp] theorem foxRightDeriv_one [DecidableEq X] (x : X) :
    foxRightDeriv R x 1 = 0 := by
  rw [← wordElem_one R, foxRightDeriv, wordLinearMap_wordElem, FreeMonoid.toList_one]

/-- Right Fox partial derivative vanishes on the base scalar subalgebra. -/
@[simp] theorem foxRightDeriv_algebraMap [DecidableEq X] (x : X) (r : R) :
    foxRightDeriv R x (algebraMap R (FreeAlgebra R X) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, foxRightDeriv_one, smul_zero]

/-- Right Fox partial derivative on a generator `ι R y` is the Kronecker delta. -/
@[simp] theorem foxRightDeriv_ι [DecidableEq X] (x y : X) :
    foxRightDeriv R x (FreeAlgebra.ι R y) = if y = x then 1 else 0 := by
  rw [← wordElem_of R, foxRightDeriv, wordLinearMap_wordElem, FreeMonoid.toList_of]
  simp [FreeMonoid.ofList_nil, wordElem_one]

/-- Left Fox partial derivative vanishes on `1`. -/
@[simp] theorem foxLeftDeriv_one [DecidableEq X] (x : X) :
    foxLeftDeriv R x 1 = 0 := by
  rw [← wordElem_one R, foxLeftDeriv, wordLinearMap_wordElem, FreeMonoid.toList_one,
    List.reverse_nil]

/-- Left Fox partial derivative vanishes on the base scalar subalgebra. -/
@[simp] theorem foxLeftDeriv_algebraMap [DecidableEq X] (x : X) (r : R) :
    foxLeftDeriv R x (algebraMap R (FreeAlgebra R X) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, foxLeftDeriv_one, smul_zero]

/-- Left Fox partial derivative on a generator `ι R y` is the Kronecker delta. -/
@[simp] theorem foxLeftDeriv_ι [DecidableEq X] (x y : X) :
    foxLeftDeriv R x (FreeAlgebra.ι R y) = if y = x then 1 else 0 := by
  rw [← wordElem_of R, foxLeftDeriv, wordLinearMap_wordElem, FreeMonoid.toList_of,
    List.reverse_singleton]; simp [FreeMonoid.ofList_nil, wordElem_one]

private theorem foxRightDeriv_ι_mul [DecidableEq X] (x y : X) (b : FreeAlgebra R X) :
    foxRightDeriv R x (FreeAlgebra.ι R y * b) = if y = x then b else 0 := by
  let lhs := (foxRightDeriv R x).comp (LinearMap.mulLeft R (FreeAlgebra.ι R y))
  let rhs : FreeAlgebra R X →ₗ[R] FreeAlgebra R X := if y = x then LinearMap.id else 0
  have h := LinearMap.congr_fun (linearMap_ext_wordElem (f := lhs) (g := rhs) R fun w => by
    change foxRightDeriv R x (FreeAlgebra.ι R y * wordElem R w) = rhs (wordElem R w)
    rw [← wordElem_of R, ← wordElem_mul, foxRightDeriv, wordLinearMap_wordElem,
      FreeMonoid.toList_of_mul]
    simp only [FreeMonoid.ofList_toList, rhs]; split_ifs <;> rfl) b
  dsimp only [lhs, rhs] at h; split_ifs at h ⊢ <;> simpa using h

private theorem foxLeftDeriv_mul_ι [DecidableEq X] (x y : X) (a : FreeAlgebra R X) :
    foxLeftDeriv R x (a * FreeAlgebra.ι R y) = if y = x then a else 0 := by
  let lhs := (foxLeftDeriv R x).comp (LinearMap.mulRight R (FreeAlgebra.ι R y))
  let rhs : FreeAlgebra R X →ₗ[R] FreeAlgebra R X := if y = x then LinearMap.id else 0
  have h := LinearMap.congr_fun (linearMap_ext_wordElem (f := lhs) (g := rhs) R fun w => by
    change foxLeftDeriv R x (wordElem R w * FreeAlgebra.ι R y) = rhs (wordElem R w)
    rw [← wordElem_of R, ← wordElem_mul, foxLeftDeriv, wordLinearMap_wordElem,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    simp only [List.reverse_reverse, FreeMonoid.ofList_toList, rhs]; split_ifs <;> rfl) a
  dsimp only [lhs, rhs] at h; split_ifs at h ⊢ <;> simpa using h

/-- Right twisted Leibniz rule: `∂_x (a * b) = ∂_x a * b + algebraMap R _ (ε a) * ∂_x b`. -/
theorem foxRightDeriv_mul [DecidableEq X] (x : X) (a b : FreeAlgebra R X) :
    foxRightDeriv R x (a * b) =
      foxRightDeriv R x a * b +
      algebraMap R (FreeAlgebra R X) (augment R a) * foxRightDeriv R x b := by
  induction a using FreeAlgebra.induction generalizing b with
  | grade0 r =>
    rw [← Algebra.smul_def, map_smul, foxRightDeriv_algebraMap, zero_mul, zero_add,
      augment_algebraMap, Algebra.smul_def]
  | grade1 y =>
    rw [foxRightDeriv_ι_mul, foxRightDeriv_ι, augment_ι, map_zero,
      zero_mul, add_zero]; split_ifs <;> simp
  | mul a₁ a₂ ih₁ ih₂ =>
    rw [mul_assoc, ih₁ (a₂ * b), ih₂ b, ih₁ a₂, mul_add, add_mul, mul_assoc, mul_assoc,
      augment_mul, map_mul, mul_assoc, ← add_assoc]
  | add _ _ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, map_add, map_add, add_mul, add_mul, ih₁, ih₂]; abel

/-- Left twisted Leibniz rule: `∂^L_x (a * b) = a * ∂^L_x b + ∂^L_x a * algebraMap R _ (ε b)`. -/
theorem foxLeftDeriv_mul [DecidableEq X] (x : X) (a b : FreeAlgebra R X) :
    foxLeftDeriv R x (a * b) =
      a * foxLeftDeriv R x b +
      foxLeftDeriv R x a * algebraMap R (FreeAlgebra R X) (augment R b) := by
  induction b using FreeAlgebra.induction generalizing a with
  | grade0 r =>
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, foxLeftDeriv_algebraMap,
      mul_zero, zero_add, augment_algebraMap, Algebra.smul_def, Algebra.commutes]
  | grade1 y =>
    rw [foxLeftDeriv_mul_ι, foxLeftDeriv_ι, augment_ι, map_zero,
      mul_zero, add_zero]; split_ifs <;> simp
  | mul b₁ b₂ ih₁ ih₂ =>
    rw [← mul_assoc, ih₂ (a * b₁), ih₁ a, ih₂ b₁, mul_add, add_mul, mul_assoc, mul_assoc,
      augment_mul, map_mul, ← mul_assoc, ← mul_assoc, add_assoc,
      mul_assoc (foxLeftDeriv R x a)]
  | add _ _ ih₁ ih₂ =>
    rw [mul_add, map_add, map_add, map_add, map_add, mul_add, mul_add, ih₁, ih₂]; abel

/-- `Finsupp`-valued right Fox derivative `FreeAlgebra R X →ₗ[R] (X →₀ FreeAlgebra R X)`,
defined without any finiteness or decidability assumptions on `X`. -/
noncomputable def foxRightFinsupp : FreeAlgebra R X →ₗ[R] (X →₀ FreeAlgebra R X) :=
  wordLinearMap R fun w => match w.toList with
    | [] => 0
    | y :: t => Finsupp.single y (wordElem R (FreeMonoid.ofList t))

/-- Evaluating `foxRightFinsupp R a` at `x` recovers `foxRightDeriv R x a`. -/
@[simp] theorem foxRightFinsupp_apply [DecidableEq X] (a : FreeAlgebra R X) (x : X) :
    foxRightFinsupp R a x = foxRightDeriv R x a := by
  let lhs := (Finsupp.lapply x).comp (foxRightFinsupp R)
  have hEq : lhs = foxRightDeriv R x := linearMap_ext_wordElem R fun w => by
    change foxRightFinsupp R (wordElem R w) x = foxRightDeriv R x (wordElem R w)
    rw [foxRightFinsupp, foxRightDeriv, wordLinearMap_wordElem, wordLinearMap_wordElem]
    cases w.toList with
    | nil => simp
    | cons _ _ => simp [Finsupp.single_apply]
  exact LinearMap.congr_fun hEq a

/-- Reconstruction linear map `(X →₀ FreeAlgebra R X) →ₗ[R] FreeAlgebra R X` sending `f` to
`f.sum (fun x d => ι R x * d)`. -/
noncomputable def foxReconstruct : (X →₀ FreeAlgebra R X) →ₗ[R] FreeAlgebra R X :=
  Finsupp.lsum R fun x => LinearMap.mulLeft R (FreeAlgebra.ι R x)

/-- Formula for `foxReconstruct`. -/
@[simp] theorem foxReconstruct_apply (f : X →₀ FreeAlgebra R X) :
    foxReconstruct R f = f.sum (fun x d => FreeAlgebra.ι R x * d) := by
  simp only [foxReconstruct, Finsupp.lsum_apply]; rfl

/-- `foxReconstruct` is right-`FreeAlgebra R X`-linear. -/
theorem foxReconstruct_mul_right (f : X →₀ FreeAlgebra R X) (b : FreeAlgebra R X) :
    foxReconstruct R (f.mapRange (· * b) (zero_mul b)) = foxReconstruct R f * b := by
  rw [foxReconstruct_apply, foxReconstruct_apply,
    Finsupp.sum_mapRange_index (fun _ => mul_zero _), Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- `foxRightFinsupp` is a left inverse to `foxReconstruct`. -/
theorem foxRightFinsupp_reconstruct (f : X →₀ FreeAlgebra R X) :
    foxRightFinsupp R (foxReconstruct R f) = f := by
  classical
  ext x; rw [foxRightFinsupp_apply, foxReconstruct_apply, map_finsuppSum]
  have hterm : (f.sum fun y d => foxRightDeriv R x (FreeAlgebra.ι R y * d)) =
      f.sum fun y d => if y = x then d else 0 :=
    Finsupp.sum_congr fun y _ => foxRightDeriv_ι_mul R x y (f y)
  rw [hterm, Finsupp.sum, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- Exact augmentation-ideal decomposition and short exact sequence
`0 → (X →₀ FreeAlgebra R X) → FreeAlgebra R X → R → 0` for any index set `X`. -/
theorem augmentation_foxExactDecomposition :
    (∀ a : FreeAlgebra R X,
      a = algebraMap R (FreeAlgebra R X) (augment R a) +
        (foxRightFinsupp R a).sum (fun x d => FreeAlgebra.ι R x * d)) ∧
    (∀ (r : R) (f : X →₀ FreeAlgebra R X),
      algebraMap R (FreeAlgebra R X) r + f.sum (fun x d => FreeAlgebra.ι R x * d) = 0 →
        r = 0 ∧ f = 0) ∧
    (Function.Injective (foxReconstruct R (X := X)) ∧
      LinearMap.range (foxReconstruct R (X := X)) =
        LinearMap.ker (augment R (X := X)).toLinearMap ∧
      Function.Surjective (augment R (X := X))) := by
  have hdecomp : ∀ a : FreeAlgebra R X,
      a = algebraMap R (FreeAlgebra R X) (augment R a) +
        foxReconstruct R (foxRightFinsupp R a) := by
    let rhs : FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
      (Algebra.linearMap R (FreeAlgebra R X)).comp (augment R).toLinearMap +
        (foxReconstruct R).comp (foxRightFinsupp R)
    exact LinearMap.congr_fun (linearMap_ext_wordElem (f := LinearMap.id) (g := rhs) R fun w => by
      classical
      change wordElem R w = algebraMap R (FreeAlgebra R X) (augment R (wordElem R w)) +
        foxReconstruct R (foxRightFinsupp R (wordElem R w))
      rw [augment_wordElem, foxRightFinsupp, wordLinearMap_wordElem]
      cases hw : w.toList with
      | nil =>
        have h1 : w = 1 := by rw [← FreeMonoid.ofList_toList w, hw, FreeMonoid.ofList_nil]
        subst h1; simp [wordElem_one]
      | cons y t =>
        have hne : w ≠ 1 := fun h => by
          have h' := congrArg FreeMonoid.toList h; rw [hw, FreeMonoid.toList_one] at h'; cases h'
        simp only [hne, ↓reduceIte, map_zero, zero_add, foxReconstruct_apply]
        rw [Finsupp.sum_single_index (mul_zero _), ← wordElem_of R, ← wordElem_mul]
        congr 1; rw [← FreeMonoid.ofList_cons, ← hw, FreeMonoid.ofList_toList])
  have haug_rec : ∀ f : X →₀ FreeAlgebra R X, augment R (foxReconstruct R f) = 0 :=
    fun f => by
      rw [foxReconstruct_apply, map_finsuppSum, Finsupp.sum]
      exact Finset.sum_eq_zero fun _ _ => by rw [augment_mul, augment_ι, zero_mul]
  refine ⟨fun a => by simpa [foxReconstruct_apply] using hdecomp a, ?_, ?_, ?_,
    fun r => ⟨algebraMap R (FreeAlgebra R X) r, augment_algebraMap R r⟩⟩
  · intro r f h0
    have hr : r = 0 := by
      have h := congrArg (augment R) h0
      rwa [map_add, augment_algebraMap, ← foxReconstruct_apply, haug_rec,
        add_zero, map_zero] at h
    subst hr; rw [map_zero, zero_add, ← foxReconstruct_apply] at h0
    have hf := congrArg (foxRightFinsupp R) h0
    rw [foxRightFinsupp_reconstruct, map_zero] at hf; exact ⟨rfl, hf⟩
  · intro f g hfg
    have h := congrArg (foxRightFinsupp R) hfg
    rwa [foxRightFinsupp_reconstruct, foxRightFinsupp_reconstruct] at h
  · ext a; simp only [LinearMap.mem_range, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
    refine ⟨fun ⟨f, hf⟩ => hf ▸ haug_rec f, fun ha => ⟨foxRightFinsupp R a, ?_⟩⟩
    have hd := hdecomp a; rw [ha, map_zero, zero_add] at hd; exact hd.symm

end FoxCalculus

/-! ## Section 3: Word-Length Filtration, Domain, and Unit Group -/

/-- Homogeneous degree-`n` projection `FreeAlgebra R X →ₗ[R] FreeAlgebra R X`. -/
noncomputable def homogComp (R : Type u) {X : Type v} [CommSemiring R] (n : ℕ) :
    FreeAlgebra R X →ₗ[R] FreeAlgebra R X where
  toFun a := (toMA (R := R) (X := X)).symm
    (MonoidAlgebra.ofCoeff
      (Finsupp.filter (fun w : FreeMonoid X => w.toList.length = n) (toMA a).coeff))
  map_add' _ _ := (toMA (R := R) (X := X)).injective <| by ext w; simp [Finsupp.filter_apply]
  map_smul' _ _ := (toMA (R := R) (X := X)).injective <| by ext w; simp [Finsupp.filter_apply]

section FiltrationAndUnits

variable {R : Type u} {X : Type v} [CommSemiring R]

/-- Word-length degree of an element of `FreeAlgebra R X` (`0` for zero). -/
noncomputable def wordDeg (a : FreeAlgebra R X) : ℕ :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid a).coeff.support.sup fun w => w.toList.length

/-- Definition equation for `FreeAlgebra.wordDeg`. -/
theorem wordDeg_def (a : FreeAlgebra R X) :
    wordDeg a =
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid a).coeff.support.sup fun w => w.toList.length := by
  rfl

/-- Predicate expressing that every word in the monomial support of `a` has length `n`. -/
def IsHomogeneousDeg (n : ℕ) (a : FreeAlgebra R X) : Prop :=
  ∀ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid a).coeff.support, w.toList.length = n

/-- Characterization of `IsHomogeneousDeg`. -/
theorem isHomogeneousDeg_iff (n : ℕ) (a : FreeAlgebra R X) :
    IsHomogeneousDeg n a ↔
      ∀ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid a).coeff.support, w.toList.length = n :=
  Iff.rfl

private theorem coeff_homogComp (n : ℕ) (a : FreeAlgebra R X) (w : FreeMonoid X) :
    (toMA (homogComp R n a)).coeff w = if w.toList.length = n then (toMA a).coeff w else 0 := by
  simp [homogComp, Finsupp.filter_apply]

private theorem exists_mul_of_mem_support_mul {a b : FreeAlgebra R X} {w : FreeMonoid X}
    (hw : w ∈ faSupp (a * b)) : ∃ u ∈ faSupp a, ∃ v ∈ faSupp b, u * v = w := by
  classical
  rw [faSupp, map_mul] at hw; have hne := Finsupp.mem_support_iff.mp hw
  rw [MonoidAlgebra.coeff_mul] at hne; by_contra h; push Not at h; apply hne
  rw [Finsupp.sum]; refine Finset.sum_eq_zero fun u hu => ?_; rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun v hv => ite_eq_right_iff.mpr fun heq => False.elim (h u hu v hv heq)

private theorem support_nonempty_of_ne_zero {a : FreeAlgebra R X} (ha : a ≠ 0) :
    (faSupp a).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply ha
  apply (toMA (R := R) (X := X)).injective; rw [map_zero]; ext w; rw [MonoidAlgebra.coeff_zero]
  exact Finsupp.notMem_support_iff.mp (by change w ∉ faSupp a; rw [hemp]; simp)

/-- Degree of `0` is `0`. -/
@[simp] theorem wordDeg_zero : wordDeg (0 : FreeAlgebra R X) = 0 := by simp [wordDeg]

/-- Degree of a scalar is `0`. -/
@[simp] theorem wordDeg_algebraMap (r : R) :
    wordDeg (algebraMap R (FreeAlgebra R X) r) = 0 :=
  Nat.eq_zero_of_le_zero <| Finset.sup_le fun w hw => by
    rw [equiv_algebraMap, MonoidAlgebra.coeff_single] at hw
    have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hw); subst hmem
    simp [FreeMonoid.toList_one]

/-- Degree of `1` is `0`. -/
@[simp] theorem wordDeg_one : wordDeg (1 : FreeAlgebra R X) = 0 := by
  simpa using wordDeg_algebraMap (R := R) (X := X) 1

/-- Degree of a generator over a nontrivial base semiring is `1`. -/
@[simp] theorem wordDeg_ι [Nontrivial R] (x : X) : wordDeg (FreeAlgebra.ι R x) = 1 := by
  rw [wordDeg_def, ← wordElem_of R, equiv_wordElem, MonoidAlgebra.coeff_single,
    Finsupp.support_single _ one_ne_zero, Finset.sup_singleton, FreeMonoid.toList_of,
    List.length_singleton]

/-- Degree of a sum is at most the maximum of the degrees. -/
theorem wordDeg_add_le (a b : FreeAlgebra R X) :
    wordDeg (a + b) ≤ max (wordDeg a) (wordDeg b) := by
  classical
  rw [wordDeg_def, map_add, MonoidAlgebra.coeff_add]
  exact Finset.sup_le fun _ hw => (Finset.mem_union.mp (Finsupp.support_add hw)).elim
    (fun h => le_max_of_le_left (Finset.le_sup (f := fun z : FreeMonoid X => z.toList.length) h))
    (fun h => le_max_of_le_right (Finset.le_sup (f := fun z : FreeMonoid X => z.toList.length) h))

/-- Degree of a product is at most the sum of the degrees. -/
theorem wordDeg_mul_le (a b : FreeAlgebra R X) :
    wordDeg (a * b) ≤ wordDeg a + wordDeg b :=
  Finset.sup_le fun _ hw => by
    rcases exists_mul_of_mem_support_mul hw with ⟨u, hu, v, hv, rfl⟩
    rw [FreeMonoid.toList_mul, List.length_append]
    exact Nat.add_le_add (Finset.le_sup (f := fun z : FreeMonoid X => z.toList.length) hu)
      (Finset.le_sup (f := fun z : FreeMonoid X => z.toList.length) hv)

/-- `0` is homogeneous of every degree. -/
@[simp] theorem isHomogeneousDeg_zero (n : ℕ) : IsHomogeneousDeg n (0 : FreeAlgebra R X) :=
  fun _ hw => by simp at hw

/-- Every scalar is homogeneous of degree `0`. -/
@[simp] theorem isHomogeneousDeg_algebraMap (r : R) :
    IsHomogeneousDeg 0 (algebraMap R (FreeAlgebra R X) r) := fun w hw => by
  rw [equiv_algebraMap, MonoidAlgebra.coeff_single] at hw
  have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hw); subst hmem
  simp [FreeMonoid.toList_one]

/-- `1` is homogeneous of degree `0`. -/
@[simp] theorem isHomogeneousDeg_one : IsHomogeneousDeg 0 (1 : FreeAlgebra R X) := by
  simpa using isHomogeneousDeg_algebraMap (R := R) (X := X) 1

/-- Every generator is homogeneous of degree `1`. -/
@[simp] theorem isHomogeneousDeg_ι (x : X) : IsHomogeneousDeg 1 (FreeAlgebra.ι R x) :=
  fun w hw => by
    rw [← wordElem_of R, equiv_wordElem, MonoidAlgebra.coeff_single] at hw
    have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hw); subst hmem
    simp [FreeMonoid.toList_of]

/-- Homogeneous elements of degree `n` are closed under addition. -/
theorem isHomogeneousDeg_add {n : ℕ} {a b : FreeAlgebra R X}
    (ha : IsHomogeneousDeg n a) (hb : IsHomogeneousDeg n b) : IsHomogeneousDeg n (a + b) := by
  classical
  intro w hw; rw [map_add, MonoidAlgebra.coeff_add] at hw
  exact (Finset.mem_union.mp (Finsupp.support_add hw)).elim (ha w) (hb w)

/-- Homogeneous elements of degree `n` are closed under scalar multiplication. -/
theorem isHomogeneousDeg_smul {n : ℕ} (r : R) {a : FreeAlgebra R X}
    (ha : IsHomogeneousDeg n a) : IsHomogeneousDeg n (r • a) := fun w hw => by
  rw [map_smul, MonoidAlgebra.coeff_smul] at hw; exact ha w (Finsupp.support_smul hw)

/-- Products of homogeneous elements are homogeneous of the sum of their degrees. -/
theorem isHomogeneousDeg_mul {m n : ℕ} {a b : FreeAlgebra R X}
    (ha : IsHomogeneousDeg m a) (hb : IsHomogeneousDeg n b) : IsHomogeneousDeg (m + n) (a * b) :=
  fun _ hw => by
    rcases exists_mul_of_mem_support_mul hw with ⟨u, hu, v, hv, rfl⟩
    rw [FreeMonoid.toList_mul, List.length_append, ha u hu, hb v hv]

/-- Powers of a homogeneous element of degree `m` are homogeneous of degree `k * m`. -/
theorem isHomogeneousDeg_pow {m : ℕ} {a : FreeAlgebra R X}
    (ha : IsHomogeneousDeg m a) (k : ℕ) : IsHomogeneousDeg (k * m) (a ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact isHomogeneousDeg_mul ih ha

/-- A nonzero homogeneous element of degree `n` has `wordDeg a = n`. -/
theorem wordDeg_eq_of_isHomogeneousDeg {n : ℕ} {a : FreeAlgebra R X}
    (ha : IsHomogeneousDeg n a) (hne : a ≠ 0) : wordDeg a = n := by
  rcases support_nonempty_of_ne_zero hne with ⟨w₀, hw₀⟩
  apply le_antisymm (Finset.sup_le fun w hw => le_of_eq (ha w hw))
  rw [← ha w₀ hw₀]; exact Finset.le_sup (f := fun z : FreeMonoid X => z.toList.length) hw₀

/-- Every element of degree `0` is a base scalar. -/
theorem eq_algebraMap_of_wordDeg_eq_zero {a : FreeAlgebra R X} (h0 : wordDeg a = 0) :
    a = algebraMap R (FreeAlgebra R X) (augment R a) := by
  classical
  apply (toMA (R := R) (X := X)).injective; ext w
  rw [equiv_algebraMap, MonoidAlgebra.coeff_single, Finsupp.single_apply, augment_eq_coeff_one]
  by_cases hw : w = 1
  · subst hw; simp
  · rw [ite_eq_right_iff.mpr fun h => False.elim (hw h.symm)]
    by_contra hne
    have hlen : w.toList.length ≤ 0 := h0 ▸ Finset.le_sup
      (f := fun z : FreeMonoid X => z.toList.length) (Finsupp.mem_support_iff.mpr hne)
    exact hw (by rw [← FreeMonoid.ofList_toList w,
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen), FreeMonoid.ofList_nil])

/-- Every homogeneous element of degree `0` is a base scalar. -/
theorem eq_algebraMap_of_isHomogeneousDeg_zero {a : FreeAlgebra R X} (h0 : IsHomogeneousDeg 0 a) :
    a = algebraMap R (FreeAlgebra R X) (augment R a) :=
  eq_algebraMap_of_wordDeg_eq_zero
    (Nat.eq_zero_of_le_zero (Finset.sup_le fun w hw => le_of_eq (h0 w hw)))

/-- The degree-`n` projection is homogeneous of degree `n`. -/
theorem isHomogeneousDeg_homogComp (n : ℕ) (a : FreeAlgebra R X) :
    IsHomogeneousDeg n (homogComp R n a) := fun w hw => by
  have hne := Finsupp.mem_support_iff.mp hw; rw [coeff_homogComp] at hne
  by_contra hne'; exact hne (ite_eq_right_iff.mpr fun h => False.elim (hne' h))

/-- On a homogeneous element of degree `m`, `homogComp R n` is `a` if `m = n` and `0` otherwise. -/
theorem homogComp_of_isHomogeneousDeg {m : ℕ} (n : ℕ) {a : FreeAlgebra R X}
    (ha : IsHomogeneousDeg m a) : homogComp R n a = if m = n then a else 0 := by
  apply (toMA (R := R) (X := X)).injective; ext w; rw [coeff_homogComp]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]; split_ifs with hwn
    · rfl
    · exact (Finsupp.notMem_support_iff.mp fun hmem => hwn (ha w hmem)).symm
  · simp only [hmn, ↓reduceIte, map_zero, MonoidAlgebra.coeff_zero]; split_ifs with hwn
    · exact Finsupp.notMem_support_iff.mp fun hmem => hmn ((ha w hmem).symm.trans hwn)
    · rfl

/-- `homogComp R n` fixes homogeneous elements of degree `n`. -/
theorem homogComp_eq_self_of_isHomogeneousDeg {n : ℕ} {a : FreeAlgebra R X}
    (ha : IsHomogeneousDeg n a) : homogComp R n a = a := by
  rw [homogComp_of_isHomogeneousDeg n ha]; simp

/-- `homogComp R n a` vanishes whenever `wordDeg a < n`. -/
theorem homogComp_eq_zero_of_gt {n : ℕ} {a : FreeAlgebra R X} (h : wordDeg a < n) :
    homogComp R n a = 0 := by
  apply (toMA (R := R) (X := X)).injective; ext w
  rw [coeff_homogComp, map_zero, MonoidAlgebra.coeff_zero]; split_ifs with hw
  · exact Finsupp.notMem_support_iff.mp fun hmem => by
      have hle := Finset.le_sup (f := fun z : FreeMonoid X => z.toList.length) hmem
      rw [wordDeg_def] at h; dsimp only [toMA] at hle; omega
  · rfl

/-- Every element of `FreeAlgebra R X` equals the finite sum of its homogeneous components. -/
theorem sum_homogComp (a : FreeAlgebra R X) :
    ∑ n ∈ Finset.range (wordDeg a + 1), homogComp R n a = a := by
  apply (toMA (R := R) (X := X)).injective; ext w; rw [map_sum, MonoidAlgebra.coeff_sum]
  change Finsupp.applyAddHom w (∑ n ∈ Finset.range (wordDeg a + 1),
    (toMA (homogComp R n a)).coeff) = _
  rw [map_sum]; simp_rw [Finsupp.applyAddHom_apply, coeff_homogComp]
  by_cases hmem : w ∈ faSupp a
  · have hlt : w.toList.length < wordDeg a + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun z : FreeMonoid X => z.toList.length) hmem)
    rw [Finset.sum_ite_eq (Finset.range (wordDeg a + 1)) w.toList.length]
    simp [Finset.mem_range.mpr hlt]
  · simp [Finsupp.notMem_support_iff.mp hmem]

/-- Degree-`0` homogeneous component equals `algebraMap R _ (augment R a)`. -/
theorem homogComp_zero_eq_algebraMap (a : FreeAlgebra R X) :
    homogComp R 0 a = algebraMap R (FreeAlgebra R X) (augment R a) := by
  rw [eq_algebraMap_of_isHomogeneousDeg_zero (isHomogeneousDeg_homogComp 0 a),
    augment_eq_coeff_one, augment_eq_coeff_one, coeff_homogComp]
  simp [FreeMonoid.toList_one]

/-- Homogeneous component of a left product with a homogeneous element of degree `p`. -/
theorem homogComp_mul_left_of_isHomogeneousDeg {p : ℕ} {a : FreeAlgebra R X}
    (ha : IsHomogeneousDeg p a) (b : FreeAlgebra R X) (j : ℕ) :
    homogComp R (p + j) (a * b) = a * homogComp R j b := by
  conv_lhs => rw [← sum_homogComp b]
  rw [Finset.mul_sum, map_sum, Finset.sum_congr rfl fun i _ =>
    homogComp_of_isHomogeneousDeg (p + j)
      (isHomogeneousDeg_mul ha (isHomogeneousDeg_homogComp i b))]
  simp only [Nat.add_left_cancel_iff, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · rw [homogComp_eq_zero_of_gt (by omega), mul_zero]

/-- Homogeneous component of a right product with a homogeneous element of degree `p`. -/
theorem homogComp_mul_right_of_isHomogeneousDeg {p : ℕ} {a : FreeAlgebra R X}
    (ha : IsHomogeneousDeg p a) (b : FreeAlgebra R X) (j : ℕ) :
    homogComp R (j + p) (b * a) = homogComp R j b * a := by
  conv_lhs => rw [← sum_homogComp b]
  rw [Finset.sum_mul, map_sum, Finset.sum_congr rfl fun i _ =>
    homogComp_of_isHomogeneousDeg (j + p)
      (isHomogeneousDeg_mul (isHomogeneousDeg_homogComp i b) ha)]
  simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · rw [homogComp_eq_zero_of_gt (by omega), zero_mul]

section DegLexOrder

private def degLexLT (u v : FreeMonoid X) : Prop :=
  List.Shortlex (WellOrderingRel (α := X)) u.toList v.toList

private theorem list_lex_append_right {α : Type v} {r : α → α → Prop}
    {s t : List α} (b : List α) (hlen : s.length = t.length) (h : List.Lex r s t) :
    List.Lex r (s ++ b) (t ++ b) := by
  induction h with
  | nil => simp at hlen
  | rel hr => exact List.Lex.rel hr
  | cons _ ih => exact List.Lex.cons (ih (by simp_all))

private theorem list_lex_trans {α : Type v} {r : α → α → Prop}
    (htrans : ∀ a b c, r a b → r b c → r a c)
    {s t u : List α} (h1 : List.Lex r s t) (h2 : List.Lex r t u) : List.Lex r s u := by
  induction h1 generalizing u with
  | nil => cases h2 <;> exact List.Lex.nil
  | rel hab => cases h2 with
    | rel hbc => exact List.Lex.rel (htrans _ _ _ hab hbc)
    | cons _ => exact List.Lex.rel hab
  | cons _ ih => cases h2 with
    | rel hbc => exact List.Lex.rel hbc
    | cons h2' => exact List.Lex.cons (ih h2')

private theorem degLexLT_trans {u v w : FreeMonoid X}
    (h1 : degLexLT u v) (h2 : degLexLT v w) : degLexLT u w := by
  unfold degLexLT at h1 h2 ⊢; rw [List.shortlex_def] at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2,
      list_lex_trans (r := WellOrderingRel (α := X)) (fun _ _ _ a b => Trans.trans a b) l1 l2⟩

private theorem degLexLT_asymm {u v : FreeMonoid X} (h1 : degLexLT u v) : ¬ degLexLT v u := by
  have _ : Std.Asymm (WellOrderingRel (α := X)) := ⟨fun _ _ a b => irrefl _ (Trans.trans a b)⟩
  exact asymm (r := List.Shortlex (WellOrderingRel (α := X))) h1

private theorem degLexLT_trich (u v : FreeMonoid X) : degLexLT u v ∨ u = v ∨ degLexLT v u := by
  have _ : Std.Trichotomous (WellOrderingRel (α := X)) :=
    ⟨fun {a b} h1 h2 => ((trichotomous (r :=
      WellOrderingRel) a b).resolve_left h1).resolve_right h2⟩
  rcases trichotomous (r := List.Shortlex (WellOrderingRel (α := X))) u.toList v.toList with
    h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (FreeMonoid.toListEquiv.injective h))
  · exact Or.inr (Or.inr h)

private noncomputable local instance instFreeMonoidDegLexOrder : LinearOrder (FreeMonoid X) where
  le u v := degLexLT u v ∨ u = v
  lt := degLexLT
  le_refl _ := Or.inr rfl
  le_trans _ _ _ h1 h2 := h1.elim (fun h1 => h2.elim (fun h2 => Or.inl (degLexLT_trans h1 h2))
    (fun h2 => h2 ▸ Or.inl h1)) (fun h1 => h1 ▸ h2)
  lt_iff_le_not_ge u v :=
    ⟨fun h => ⟨Or.inl h, fun h' => h'.elim (degLexLT_asymm h) (fun e => degLexLT_asymm h (e ▸ h))⟩,
     fun ⟨h, hn⟩ => h.resolve_right fun e => hn (Or.inr e.symm)⟩
  le_antisymm _ _ h1 h2 := h1.elim (fun h1 => h2.elim (fun h2 => (degLexLT_asymm h1 h2).elim)
    Eq.symm) id
  le_total u v := (degLexLT_trich u v).elim (fun h => Or.inl (Or.inl h))
    fun h => h.elim (fun e => Or.inl (Or.inr e)) (fun h => Or.inr (Or.inl h))
  toDecidableLE := Classical.decRel _

private theorem degLex_mul_left_lt {u v : FreeMonoid X} (a : FreeMonoid X) (h : u < v) :
    a * u < a * v := by
  change List.Shortlex WellOrderingRel (a * u).toList (a * v).toList
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
  have _ : Std.Irrefl (WellOrderingRel (α := X)) := ⟨fun x => irrefl x⟩
  exact List.Shortlex.append_left h a.toList

private theorem degLex_mul_right_lt {u v : FreeMonoid X} (b : FreeMonoid X) (h : u < v) :
    u * b < v * b := by
  change List.Shortlex WellOrderingRel u.toList v.toList at h
  change List.Shortlex WellOrderingRel (u * b).toList (v * b).toList
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.shortlex_def]; rw [List.shortlex_def] at h
  exact h.elim (fun hlt => Or.inl (by simp [hlt]))
    fun ⟨heq, hlex⟩ => Or.inr ⟨by simp [heq], list_lex_append_right b.toList heq hlex⟩

private theorem degLex_mul_le_mul {u u' v v' : FreeMonoid X} (hu : u ≤ u') (hv : v ≤ v') :
    u * v ≤ u' * v' :=
  le_trans ((lt_or_eq_of_le hu).elim (fun h => le_of_lt (degLex_mul_right_lt v h))
    (fun e => e ▸ le_rfl))
    ((lt_or_eq_of_le hv).elim (fun h => le_of_lt (degLex_mul_left_lt u' h)) (fun e => e ▸ le_rfl))

private theorem degLex_length_le {u v : FreeMonoid X} (h : u ≤ v) :
    u.toList.length ≤ v.toList.length :=
  h.elim (fun hlt => (List.shortlex_def.mp hlt).elim le_of_lt fun p => le_of_eq p.1)
    fun e => e ▸ le_rfl

private theorem degLex_coeff_mul_max {a b : FreeAlgebra R X}
    (ha : (faSupp a).Nonempty) (hb : (faSupp b).Nonempty) :
    (toMA (a * b)).coeff ((faSupp a).max' ha * (faSupp b).max' hb) =
      (toMA a).coeff ((faSupp a).max' ha) * (toMA b).coeff ((faSupp b).max' hb) := by
  rw [map_mul (toMA (R := R) (X := X))]
  refine MonoidAlgebra.coeff_mul_mul_of_uniqueMul fun u v hu hv heq => ?_
  rcases lt_or_eq_of_le (Finset.le_max' _ u hu) with hult | hu_eq
  · exact (lt_irrefl _ (heq ▸ lt_of_lt_of_le (degLex_mul_right_lt v hult)
      (degLex_mul_le_mul le_rfl (Finset.le_max' _ v hv)))).elim
  · rcases lt_or_eq_of_le (Finset.le_max' _ v hv) with hvlt | hv_eq
    · have hlt : u * v < (faSupp a).max' ha * (faSupp b).max' hb := by
        rw [hu_eq]; exact degLex_mul_left_lt _ hvlt
      exact (lt_irrefl _ (heq ▸ hlt)).elim
    · exact ⟨hu_eq, hv_eq⟩

private theorem degLex_le_max_mul {a b : FreeAlgebra R X}
    (ha : (faSupp a).Nonempty) (hb : (faSupp b).Nonempty) {w : FreeMonoid X}
    (hw : w ∈ faSupp (a * b)) : w ≤ (faSupp a).max' ha * (faSupp b).max' hb := by
  rcases exists_mul_of_mem_support_mul hw with ⟨u, hu, v, hv, rfl⟩
  exact degLex_mul_le_mul (Finset.le_max' _ u hu) (Finset.le_max' _ v hv)

private theorem degLex_max_length_eq_deg {a : FreeAlgebra R X} (ha : (faSupp a).Nonempty) :
    ((faSupp a).max' ha).toList.length = wordDeg a :=
  le_antisymm
    (Finset.le_sup (f := fun z : FreeMonoid X => z.toList.length) (Finset.max'_mem _ ha))
    (Finset.sup_le fun w hw => degLex_length_le (Finset.le_max' _ w hw))

/-- Over a commutative semiring without zero divisors, word-length degree is additive on
products of nonzero elements. -/
theorem wordDeg_mul [NoZeroDivisors R] {a b : FreeAlgebra R X} (ha : a ≠ 0) (hb : b ≠ 0) :
    wordDeg (a * b) = wordDeg a + wordDeg b := by
  have hsa := support_nonempty_of_ne_zero ha; have hsb := support_nonempty_of_ne_zero hb
  have hne : (toMA (a * b)).coeff ((faSupp a).max' hsa * (faSupp b).max' hsb) ≠ 0 := by
    rw [degLex_coeff_mul_max hsa hsb]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsa))
      (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsb))
  apply le_antisymm (wordDeg_mul_le a b)
  rw [← degLex_max_length_eq_deg hsa, ← degLex_max_length_eq_deg hsb, ← List.length_append,
    ← FreeMonoid.toList_mul]
  exact Finset.le_sup (f := fun z : FreeMonoid X => z.toList.length)
    (Finsupp.mem_support_iff.mpr hne)

/-- Leading-coefficient scalar-commutation lemma: if `a, b` are nonzero over an integral domain
and `a * b = c • (b * a)`, then `c = 1`. -/
theorem scalar_eq_one_of_mul_eq_smul_mul {k : Type u} [CommRing k] [IsDomain k]
    {a b : FreeAlgebra k X} {c : k} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a * b = c • (b * a)) : c = 1 := by
  have hsa := support_nonempty_of_ne_zero ha; have hsb := support_nonempty_of_ne_zero hb
  let u₀ := (faSupp a).max' hsa; let v₀ := (faSupp b).max' hsb
  have hcoeff_ab := degLex_coeff_mul_max hsa hsb; have hcoeff_ba := degLex_coeff_mul_max hsb hsa
  have hu₀_ne := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsa)
  have hv₀_ne := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsb)
  have hc_ne : c ≠ 0 := by rintro rfl; rw [zero_smul] at h; exact mul_ne_zero ha hb h
  have hsupp_eq : faSupp (a * b) = faSupp (b * a) := by
    ext w
    rw [faSupp, faSupp, h, map_smul, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
      MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨right_ne_zero_of_mul, mul_ne_zero hc_ne⟩
  have hword_eq : u₀ * v₀ = v₀ * u₀ :=
    le_antisymm
      (degLex_le_max_mul hsb hsa (hsupp_eq ▸ Finsupp.mem_support_iff.mpr
        (by rw [hcoeff_ab]; exact mul_ne_zero hu₀_ne hv₀_ne)))
      (degLex_le_max_mul hsa hsb (hsupp_eq.symm ▸ Finsupp.mem_support_iff.mpr
        (by rw [hcoeff_ba]; exact mul_ne_zero hv₀_ne hu₀_ne)))
  have hlead := congrArg (fun z => (toMA z).coeff (u₀ * v₀)) h
  rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    hcoeff_ab, hword_eq, hcoeff_ba, mul_comm ((toMA b).coeff v₀)] at hlead
  exact mul_right_cancel₀ (mul_ne_zero hu₀_ne hv₀_ne) (by rw [one_mul]; exact hlead.symm)

end DegLexOrder

/-- Over an integral domain `k`, `FreeAlgebra k X` is a domain and its units are precisely the
nonzero scalars from `kˣ`. -/
theorem domain_and_unitGroup_eq_base (k : Type u) (X : Type v)
    [CommRing k] [IsDomain k] :
    IsDomain (FreeAlgebra k X) ∧
      (∀ u : FreeAlgebra k X, IsUnit u ↔ ∃ c : kˣ, algebraMap k (FreeAlgebra k X) c = u) := by
  refine ⟨inferInstance, fun u => ⟨?_, fun ⟨c, hc⟩ =>
    hc ▸ (Units.map (algebraMap k (FreeAlgebra k X)).toMonoidHom c).isUnit⟩⟩
  rintro ⟨⟨u, v, huv, hvu⟩, rfl⟩
  have hu_ne : u ≠ 0 := by rintro rfl; rw [zero_mul] at huv; exact zero_ne_one huv
  have hv_ne : v ≠ 0 := by rintro rfl; rw [mul_zero] at huv; exact zero_ne_one huv
  have hdeg : wordDeg u + wordDeg v = 0 := by
    rw [← wordDeg_mul hu_ne hv_ne, huv, wordDeg_one]
  refine ⟨⟨augment k u, augment k v,
    by rw [← augment_mul, huv, augment_one],
    by rw [← augment_mul, hvu, augment_one]⟩,
    (eq_algebraMap_of_wordDeg_eq_zero (Nat.eq_zero_of_add_eq_zero_right hdeg)).symm⟩

/-- Multiplicative group isomorphism `(FreeAlgebra k X)ˣ ≃* kˣ` over an integral domain `k`. -/
def unitsEquiv (k : Type u) (X : Type v) [CommRing k] [IsDomain k] :
    (FreeAlgebra k X)ˣ ≃* kˣ where
  toFun := Units.map (augment k (X := X)).toMonoidHom
  invFun := Units.map (algebraMap k (FreeAlgebra k X)).toMonoidHom
  left_inv u := by
    ext
    rcases ((domain_and_unitGroup_eq_base k X).2 u.val).mp u.isUnit with ⟨c, hc⟩
    change algebraMap k (FreeAlgebra k X) (augment k u.val) = u.val
    rw [← hc, augment_algebraMap]
  right_inv c := by ext; exact augment_algebraMap k c.val
  map_mul' u v := map_mul (Units.map (augment k (X := X)).toMonoidHom) u v

/-- Forward action of `FreeAlgebra.unitsEquiv` on units. -/
@[simp] theorem unitsEquiv_apply (k : Type u) (X : Type v) [CommRing k] [IsDomain k]
    (u : (FreeAlgebra k X)ˣ) : (unitsEquiv k X u : k) = augment k u.val := by rfl

/-- Inverse action of `FreeAlgebra.unitsEquiv` on scalar units. -/
@[simp] theorem unitsEquiv_symm_apply (k : Type u) (X : Type v) [CommRing k] [IsDomain k]
    (c : kˣ) :
    ((unitsEquiv k X).symm c : FreeAlgebra k X) = algebraMap k (FreeAlgebra k X) c := by
  rfl

end FiltrationAndUnits

/-! ## Section 4: Homogeneous Weak Algorithm and Cohn's Homogeneous Centralizer Theorem -/

section WeakAlgorithmAndCentralizer

variable {k : Type u} {X : Type v} [Field k]

private noncomputable def leftQuot (u : FreeMonoid X) : FreeAlgebra k X →ₗ[k] FreeAlgebra k X := by
  classical
  exact wordLinearMap k fun w =>
    if u.toList.length ≤ w.toList.length ∧ w.toList.take u.toList.length = u.toList then
      wordElem k (FreeMonoid.ofList (w.toList.drop u.toList.length))
    else 0

private theorem leftQuot_wordElem (u w : FreeMonoid X) :
    leftQuot (k := k) u (wordElem k w) =
      let _ := Classical.decEq X
      if u.toList.length ≤ w.toList.length ∧ w.toList.take u.toList.length = u.toList then
        wordElem k (FreeMonoid.ofList (w.toList.drop u.toList.length))
      else 0 := by classical exact wordLinearMap_wordElem k _ w

private theorem leftQuot_mul_of_le_length {p : ℕ} {a : FreeAlgebra k X}
    (ha : IsHomogeneousDeg p a) {u : FreeMonoid X} (hu : u.toList.length ≤ p)
    (b : FreeAlgebra k X) : leftQuot (k := k) u (a * b) = leftQuot (k := k) u a * b := by
  classical
  conv_lhs => rw [eq_sum_wordElem k a, eq_sum_wordElem k b]
  conv_rhs => rw [eq_sum_wordElem k a, eq_sum_wordElem k b]
  rw [Finsupp.sum_mul, map_finsuppSum, map_finsuppSum, Finsupp.sum_mul]
  refine Finsupp.sum_congr fun w₁ hw₁ => ?_
  rw [Finsupp.mul_sum, map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun w₂ _ => ?_
  have hw1_len : u.toList.length ≤ w₁.toList.length := (ha w₁ hw₁).symm ▸ hu
  rw [smul_mul_smul_comm, map_smul, map_smul, smul_mul_smul_comm]
  congr 1; rw [← wordElem_mul, leftQuot_wordElem, leftQuot_wordElem]
  have hlen12 : u.toList.length ≤ (w₁ * w₂).toList.length := by
    rw [FreeMonoid.toList_mul, List.length_append]; omega
  have htake := (FreeMonoid.toList_mul w₁ w₂).symm ▸ List.take_append_of_le_length hw1_len
  have hdrop := (FreeMonoid.toList_mul w₁ w₂).symm ▸ List.drop_append_of_le_length hw1_len
  by_cases hpre : w₁.toList.take u.toList.length = u.toList
  · simp only [hw1_len, hlen12, htake, hpre, and_self, ↓reduceIte, hdrop,
      FreeMonoid.ofList_append, FreeMonoid.ofList_toList, wordElem_mul]
  · simp only [hw1_len, hlen12, htake, hpre, and_false, ↓reduceIte, zero_mul]

private theorem leftQuot_of_eq_length {r : ℕ} {c : FreeAlgebra k X}
    (hc : IsHomogeneousDeg r c) {u : FreeMonoid X} (hu : u.toList.length = r) :
    leftQuot (k := k) u c = algebraMap k (FreeAlgebra k X) ((toMA c).coeff u) := by
  classical
  conv_lhs => rw [eq_sum_wordElem k c]; rw [map_finsuppSum]
  have hterm : ((toMA c).coeff.sum fun w coeff => leftQuot (k := k) u (coeff • wordElem k w)) =
      (toMA c).coeff.sum fun w coeff => if w = u then algebraMap k (FreeAlgebra k X) coeff else 0 :=
    Finsupp.sum_congr fun w hw => by
      have hw_len : w.toList.length = u.toList.length := (hc w hw).trans hu.symm
      rw [map_smul, leftQuot_wordElem]
      have htake := List.take_of_length_le (le_of_eq hw_len)
      have hdrop := List.drop_eq_nil_of_le (le_of_eq hw_len)
      by_cases hwu : w = u
      · subst hwu
        simp [htake, hdrop, FreeMonoid.ofList_nil, wordElem_one, Algebra.algebraMap_eq_smul_one]
      · have hne : w.toList ≠ u.toList := fun h => hwu (FreeMonoid.toListEquiv.injective h)
        simp [htake, hne, hwu]
  rw [hterm, Finsupp.sum, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hmem, map_zero]

private theorem isHomogeneousDeg_leftQuot {p : ℕ} {a : FreeAlgebra k X}
    (ha : IsHomogeneousDeg p a) (u : FreeMonoid X) :
    IsHomogeneousDeg (p - u.toList.length) (leftQuot (k := k) u a) := by
  classical
  conv_rhs => rw [eq_sum_wordElem k a]
  rw [map_finsuppSum, Finsupp.sum]
  refine Finset.sum_induction _ (IsHomogeneousDeg (p - u.toList.length))
    (fun _ _ h1 h2 => isHomogeneousDeg_add h1 h2) (isHomogeneousDeg_zero _) fun w hw => ?_
  rw [map_smul, leftQuot_wordElem]; refine isHomogeneousDeg_smul _ ?_
  split_ifs
  · intro v hv; rw [equiv_wordElem, MonoidAlgebra.coeff_single] at hv
    have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hv); subst hmem
    simp [ha w hw]
  · exact isHomogeneousDeg_zero _

/-- Homogeneous weak algorithm (left divisibility): if nonzero homogeneous elements `a, b, c, d`
of degrees `p, q, r, s` over a field `k` satisfy `a * b = c * d` and `r ≤ p`, then there exists
a homogeneous element `h` of degree `p - r` such that `a = c * h` and `d = h * b`. -/
theorem homogeneous_weakAlgorithm {p q r s : ℕ} {a b c d : FreeAlgebra k X}
    (ha : IsHomogeneousDeg p a) (_hb : IsHomogeneousDeg q b)
    (hc : IsHomogeneousDeg r c) (_hd : IsHomogeneousDeg s d)
    (_ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (_hd0 : d ≠ 0)
    (heq : a * b = c * d) (hrp : r ≤ p) :
    ∃ h : FreeAlgebra k X, IsHomogeneousDeg (p - r) h ∧ a = c * h ∧ d = h * b := by
  rcases support_nonempty_of_ne_zero hc0 with ⟨u, hu⟩
  have hu_len : u.toList.length = r := hc u hu
  let coeff := (toMA c).coeff u
  let h : FreeAlgebra k X := coeff⁻¹ • leftQuot (k := k) u a
  have hquot_eq : leftQuot (k := k) u a * b = coeff • d := by
    have h1 := congrArg (leftQuot (k := k) u) heq
    rwa [leftQuot_mul_of_le_length ha (hu_len.le.trans hrp) b,
      leftQuot_mul_of_le_length hc hu_len.le d, leftQuot_of_eq_length hc hu_len,
      ← Algebra.smul_def] at h1
  have hd_eq : d = h * b := by
    change d = (coeff⁻¹ • leftQuot (k := k) u a) * b
    rw [smul_mul_assoc, hquot_eq, inv_smul_smul₀ (Finsupp.mem_support_iff.mp hu)]
  exact ⟨h, hu_len ▸ isHomogeneousDeg_smul coeff⁻¹ (isHomogeneousDeg_leftQuot ha u),
    mul_right_cancel₀ hb0 (by rw [heq, hd_eq, mul_assoc]), hd_eq⟩

/-- Homogeneous weak algorithm (right divisibility symmetric version): if nonzero homogeneous
elements `a, b, c, d` of degrees `p, q, r, s` satisfy `a * b = c * d` and `s ≤ q`, then there
exists a homogeneous element `h` of degree `q - s` such that `b = h * d` and `c = a * h`. -/
theorem homogeneous_weakAlgorithm_right {p q r s : ℕ} {a b c d : FreeAlgebra k X}
    (ha : IsHomogeneousDeg p a) (hb : IsHomogeneousDeg q b)
    (hc : IsHomogeneousDeg r c) (hd : IsHomogeneousDeg s d)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (heq : a * b = c * d) (hsq : s ≤ q) :
    ∃ h : FreeAlgebra k X, IsHomogeneousDeg (q - s) h ∧ b = h * d ∧ c = a * h := by
  have hdeg : p + q = r + s := by
    have h1 := wordDeg_mul ha0 hb0; have h2 := wordDeg_mul hc0 hd0
    rw [wordDeg_eq_of_isHomogeneousDeg ha ha0, wordDeg_eq_of_isHomogeneousDeg hb hb0] at h1
    rw [wordDeg_eq_of_isHomogeneousDeg hc hc0, wordDeg_eq_of_isHomogeneousDeg hd hd0] at h2
    rw [← h1, heq, h2]
  rcases homogeneous_weakAlgorithm hc hd ha hb hc0 hd0 ha0 hb0 heq.symm (by omega) with
    ⟨h, hh_hom, hca, hbd⟩
  rw [show r - p = q - s by omega] at hh_hom; exact ⟨h, hh_hom, hbd, hca⟩

private theorem exists_homog_generator_of_centralizer {p : ℕ} {a : FreeAlgebra k X}
    (hp : 0 < p) (ha : IsHomogeneousDeg p a) (ha0 : a ≠ 0) :
    ∃ (d : ℕ) (c : FreeAlgebra k X),
      0 < d ∧ IsHomogeneousDeg d c ∧ c ≠ 0 ∧ c * a = a * c ∧
      ∀ (r : ℕ) (x : FreeAlgebra k X),
        IsHomogeneousDeg r x → x ≠ 0 → x * a = a * x →
        ∃ (lam : kˣ) (m : ℕ), x = (lam : k) • c ^ m := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ c : FreeAlgebra k X,
      IsHomogeneousDeg d c ∧ c ≠ 0 ∧ c * a = a * c := ⟨p, hp, a, ha, ha0, rfl⟩
  let d₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨hd₀_pos, c, hc_hom, hc0, hca⟩
  refine ⟨d₀, c, hd₀_pos, hc_hom, hc0, hca, fun r => ?_⟩
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro x hx_hom hx0 hxa
    by_cases hr0 : r = 0
    · subst hr0
      have hx_alg := eq_algebraMap_of_isHomogeneousDeg_zero hx_hom
      have hε_ne : augment k x ≠ 0 := fun h0 => hx0 (by rw [hx_alg, h0, map_zero])
      refine ⟨Units.mk0 (augment k x) hε_ne, 0, ?_⟩
      rw [pow_zero, ← Algebra.algebraMap_eq_smul_one, Units.val_mk0, ← hx_alg]
    · have hr_pos := Nat.pos_of_ne_zero hr0
      have hd_le_r : d₀ ≤ r := Nat.find_min' hex ⟨hr_pos, x, hx_hom, hx0, hxa⟩
      have haM_hom := isHomogeneousDeg_pow ha r; have haM0 : a ^ r ≠ 0 := pow_ne_zero r ha0
      have hr_le_Mp := Nat.le_mul_of_pos_right r hp
      rcases homogeneous_weakAlgorithm haM_hom hx_hom hx_hom haM_hom haM0 hx0 hx0 haM0
          (Commute.pow_left hxa.symm r) hr_le_Mp with ⟨u, hu_hom, haM_xu, _⟩
      rcases homogeneous_weakAlgorithm haM_hom hc_hom hc_hom haM_hom haM0 hc0 hc0 haM0
          (Commute.pow_left hca.symm r) (le_trans hd_le_r hr_le_Mp) with ⟨v, hv_hom, haM_cv, _⟩
      rcases homogeneous_weakAlgorithm hx_hom hu_hom hc_hom hv_hom hx0
          (fun h => haM0 (by rw [haM_xu, h, mul_zero])) hc0
          (fun h => haM0 (by rw [haM_cv, h, mul_zero])) (haM_xu.symm.trans haM_cv) hd_le_r with
        ⟨h, hh_hom, hxc, _⟩
      have hha : h * a = a * h := mul_left_cancel₀ hc0 <| by
        calc c * (h * a) = (c * h) * a := (mul_assoc _ _ _).symm
          _ = a * (c * h) := by rw [← hxc, hxa, hxc]
          _ = (c * a) * h := by rw [← mul_assoc, ← hca]
          _ = c * (a * h) := mul_assoc _ _ _
      rcases ih (r - d₀) (Nat.sub_lt hr_pos hd₀_pos) h hh_hom
          (fun h0 => hx0 (by rw [hxc, h0, mul_zero])) hha with ⟨lam, m, rfl⟩
      exact ⟨lam, m + 1, by rw [hxc, mul_smul_comm, pow_succ']⟩

/-- For every nonzero homogeneous element `a` of positive degree over a field `k`, the full
centralizer `{y | a * y = y * a}` in `FreeAlgebra k X` is commutative. -/
theorem centralizer_commutative {p : ℕ} {a : FreeAlgebra k X}
    (hp : 0 < p) (ha : IsHomogeneousDeg p a) (ha0 : a ≠ 0)
    {y z : FreeAlgebra k X} (hy : a * y = y * a) (hz : a * z = z * a) : y * z = z * y := by
  rcases exists_homog_generator_of_centralizer hp ha ha0 with ⟨_, c, _, _, _, _, hgen⟩
  have hcomp : ∀ (w : FreeAlgebra k X), a * w = w * a →
      ∀ j : ℕ, homogComp k j w * a = a * homogComp k j w := fun w hw j => by
    have h := congrArg (homogComp k (p + j)) hw
    rw [homogComp_mul_left_of_isHomogeneousDeg ha w j, Nat.add_comm p j,
      homogComp_mul_right_of_isHomogeneousDeg ha w j] at h; exact h.symm
  have hpair : ∀ i j : ℕ,
      homogComp k i y * homogComp k j z = homogComp k j z * homogComp k i y := fun i j => by
    by_cases hyi : homogComp k i y = 0
    · simp [hyi]
    · by_cases hzj : homogComp k j z = 0
      · simp [hzj]
      · rcases hgen i _ (isHomogeneousDeg_homogComp i y) hyi (hcomp y hy i) with ⟨lam, m, hmi⟩
        rcases hgen j _ (isHomogeneousDeg_homogComp j z) hzj (hcomp z hz j) with ⟨mu, n, hnj⟩
        rw [hmi, hnj, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (lam : k) (mu : k),
          ← pow_add, ← pow_add, add_comm m n]
  rw [← sum_homogComp y, ← sum_homogComp z, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hpair i j

/-- Power-commutation lemma: for nonzero homogeneous elements `a, b` of positive degrees over a
field `k` and `n ≥ 1`, if `a` commutes with `b ^ n`, then `a` commutes with `b`. -/
theorem homogeneous_commute_of_commute_pow {p q n : ℕ}
    {a b : FreeAlgebra k X} (_hp : 0 < p) (hq : 0 < q) (hn : 0 < n)
    (_ha : IsHomogeneousDeg p a) (hb : IsHomogeneousDeg q b)
    (_ha0 : a ≠ 0) (hb0 : b ≠ 0) (hcomm : a * b ^ n = b ^ n * a) : a * b = b * a :=
  centralizer_commutative (Nat.mul_pos hn hq) (isHomogeneousDeg_pow hb n)
    (pow_ne_zero n hb0) hcomm.symm ((Commute.refl b).pow_left n)

/-- Characterization of commuting pairs of nonzero homogeneous elements of positive degree over
a field `k` as nonzero scalar multiples of positive powers of a common homogeneous root. -/
theorem homogeneous_commute_iff {p q : ℕ} {a b : FreeAlgebra k X}
    (hp : 0 < p) (hq : 0 < q) (ha : IsHomogeneousDeg p a) (hb : IsHomogeneousDeg q b)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    a * b = b * a ↔
      ∃ (d : ℕ) (c : FreeAlgebra k X) (lam mu : kˣ) (m n : ℕ),
        0 < d ∧ IsHomogeneousDeg d c ∧ c ≠ 0 ∧ 0 < m ∧ 0 < n ∧
        a = (lam : k) • c ^ m ∧ b = (mu : k) • c ^ n := by
  refine ⟨fun hab => ?_, fun ⟨_, c, lam, mu, m, n, _, _, _, _, _, ha_eq, hb_eq⟩ => by
    rw [ha_eq, hb_eq, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (lam : k) (mu : k),
      ← pow_add, ← pow_add, add_comm m n]⟩
  rcases exists_homog_generator_of_centralizer hp ha ha0 with ⟨d, c, hd_pos, hc_hom, hc0, _, hgen⟩
  rcases hgen p a ha ha0 rfl with ⟨lam, m, hma⟩
  rcases hgen q b hb hb0 hab.symm with ⟨mu, n, hnb⟩
  have hpos : ∀ {r t : ℕ} {x : FreeAlgebra k X} {s : kˣ},
      0 < r → IsHomogeneousDeg r x → x ≠ 0 → x = (s : k) • c ^ t → 0 < t := by
    intro r t x s hr hx hx0 hxt
    by_contra h0; have ht0 := Nat.eq_zero_of_not_pos h0; subst ht0
    rw [pow_zero, ← Algebra.algebraMap_eq_smul_one] at hxt
    have hdeg0 : wordDeg x = 0 := by rw [hxt, wordDeg_algebraMap]
    rw [wordDeg_eq_of_isHomogeneousDeg hx hx0] at hdeg0; omega
  exact ⟨d, c, lam, mu, m, n, hd_pos, hc_hom, hc0, hpos hp ha ha0 hma, hpos hq hb hb0 hnb, hma, hnb⟩

end WeakAlgorithmAndCentralizer

/-- Cohn's homogeneous centralizer theorem for `FreeAlgebra k X` over a field `k`:
1. Two nonzero homogeneous elements of positive degree commute iff they are nonzero scalar
   multiples of positive powers of a common nonzero homogeneous element of positive degree.
2. For every nonzero homogeneous element of positive degree, its full centralizer in
   `FreeAlgebra k X` is commutative. -/
theorem commutingPair_centralizer_commutative
    (k : Type u) (X : Type v) [Field k] :
    (∀ (p q : ℕ) (a b : FreeAlgebra k X),
      0 < p → 0 < q → IsHomogeneousDeg p a → IsHomogeneousDeg q b → a ≠ 0 → b ≠ 0 →
      (a * b = b * a ↔
        ∃ (d : ℕ) (c : FreeAlgebra k X) (lam mu : kˣ) (m n : ℕ),
          0 < d ∧ IsHomogeneousDeg d c ∧ c ≠ 0 ∧ 0 < m ∧ 0 < n ∧
          a = (lam : k) • c ^ m ∧ b = (mu : k) • c ^ n)) ∧
    (∀ (p : ℕ) (a : FreeAlgebra k X),
      0 < p → IsHomogeneousDeg p a → a ≠ 0 →
      ∀ y z : FreeAlgebra k X, a * y = y * a → a * z = z * a → y * z = z * y) :=
  ⟨fun _ _ _ _ hp hq ha hb ha0 hb0 => homogeneous_commute_iff hp hq ha hb ha0 hb0,
   fun _ _ hp ha ha0 _ _ hy hz => centralizer_commutative hp ha ha0 hy hz⟩

/-! ## Section 5: Non-Vacuity Witnesses on `FreeAlgebra ℚ (Fin 2)` -/

section NonVacuityWitnesses

/-- Explicit right Fox derivatives of `ι ℚ 0 * ι ℚ 1` in `FreeAlgebra ℚ (Fin 2)`. -/
theorem witness_foxRightDeriv_fin2 :
    foxRightDeriv ℚ (0 : Fin 2) (FreeAlgebra.ι ℚ 0 * FreeAlgebra.ι ℚ 1) =
      FreeAlgebra.ι ℚ 1 ∧
    foxRightDeriv ℚ (1 : Fin 2) (FreeAlgebra.ι ℚ 0 * FreeAlgebra.ι ℚ 1) = 0 := by
  constructor <;> simp [foxRightDeriv_mul]

/-- Explicit left Fox derivatives of `ι ℚ 0 * ι ℚ 1` in `FreeAlgebra ℚ (Fin 2)`. -/
theorem witness_foxLeftDeriv_fin2 :
    foxLeftDeriv ℚ (1 : Fin 2) (FreeAlgebra.ι ℚ 0 * FreeAlgebra.ι ℚ 1) =
      FreeAlgebra.ι ℚ 0 ∧
    foxLeftDeriv ℚ (0 : Fin 2) (FreeAlgebra.ι ℚ 0 * FreeAlgebra.ι ℚ 1) = 0 := by
  constructor <;> simp [foxLeftDeriv_mul]

/-- Generators `ι ℚ 0` and `ι ℚ 1` do not commute in `FreeAlgebra ℚ (Fin 2)`. -/
theorem witness_noncomm_fin2 :
    FreeAlgebra.ι ℚ (0 : Fin 2) * FreeAlgebra.ι ℚ 1 ≠
      FreeAlgebra.ι ℚ 1 * FreeAlgebra.ι ℚ 0 := by
  intro h; have h0 := congrArg (foxRightDeriv ℚ (0 : Fin 2)) h
  simp only [foxRightDeriv_mul, foxRightDeriv_ι, augment_ι,
    map_zero, zero_mul, add_zero, ↓reduceIte, one_mul] at h0
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [hne, ↓reduceIte, zero_mul] at h0; exact FreeAlgebra.ι_ne_zero (R := ℚ) (1 : Fin 2) h0

/-- Concrete commuting nonzero homogeneous pair `ι ℚ 0 + ι ℚ 1` and `(ι ℚ 0 + ι ℚ 1) ^ 2`
in `FreeAlgebra ℚ (Fin 2)`. -/
theorem witness_commuting_homogeneous_fin2 :
    let a : FreeAlgebra ℚ (Fin 2) := FreeAlgebra.ι ℚ 0 + FreeAlgebra.ι ℚ 1
    IsHomogeneousDeg 1 a ∧ IsHomogeneousDeg 2 (a ^ 2) ∧
      a ≠ 0 ∧ a ^ 2 ≠ 0 ∧ a * a ^ 2 = a ^ 2 * a := by
  intro a
  have ha_hom : IsHomogeneousDeg 1 a :=
    isHomogeneousDeg_add (isHomogeneousDeg_ι 0) (isHomogeneousDeg_ι 1)
  have ha0 : a ≠ 0 := fun h0 => by
    have hderiv := congrArg (foxRightDeriv ℚ (0 : Fin 2)) h0
    simp only [a, map_add, foxRightDeriv_ι, map_zero, ↓reduceIte] at hderiv
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, add_zero] at hderiv; exact one_ne_zero hderiv
  exact ⟨ha_hom, by simpa using isHomogeneousDeg_pow ha_hom 2, ha0, pow_ne_zero 2 ha0,
    (Commute.refl a).pow_right 2⟩

/-- Nontrivial bimodule derivation witness on `FreeAlgebra ℚ (Fin 2)` into itself, instantiated
on the canonical `TauCeti.BimoduleDerivation` via `FreeAlgebra.bimoduleDerivEquiv`. -/
theorem witness_bimoduleDeriv_fin2 :
    ∃ d : TauCeti.BimoduleDerivation ℚ (FreeAlgebra ℚ (Fin 2)) (FreeAlgebra ℚ (Fin 2)),
      d (FreeAlgebra.ι ℚ 0 * FreeAlgebra.ι ℚ 1) ≠ 0 := by
  let d : TauCeti.BimoduleDerivation ℚ (FreeAlgebra ℚ (Fin 2)) (FreeAlgebra ℚ (Fin 2)) :=
    bimoduleDerivEquiv (fun i : Fin 2 => if i = 0 then 1 else 0)
  refine ⟨d, ?_⟩
  have hval : d (FreeAlgebra.ι ℚ 0 * FreeAlgebra.ι ℚ 1) = FreeAlgebra.ι ℚ 1 := by
    rw [d.leibniz, bimoduleDerivEquiv_apply_ι, bimoduleDerivEquiv_apply_ι]
    simp [smul_eq_mul]
  rw [hval]; exact FreeAlgebra.ι_ne_zero (R := ℚ) (1 : Fin 2)

/-- Concrete unit and non-unit witnesses in `FreeAlgebra ℚ (Fin 2)`. -/
theorem witness_units_fin2 :
    IsUnit (algebraMap ℚ (FreeAlgebra ℚ (Fin 2)) 2) ∧ ¬ IsUnit (FreeAlgebra.ι ℚ (0 : Fin 2)) := by
  refine ⟨(domain_and_unitGroup_eq_base ℚ (Fin 2)).2 _ |>.mpr ⟨Units.mk0 2 (by norm_num),
    rfl⟩,
    fun hu => ?_⟩
  rcases ((domain_and_unitGroup_eq_base ℚ (Fin 2)).2 _).mp hu with ⟨c, hc⟩
  exact FreeAlgebra.ι_ne_algebraMap (R := ℚ) (0 : Fin 2) c hc.symm

end NonVacuityWitnesses

end FreeAlgebra

namespace FreeMonoid

private theorem commute_split {X : Type v} {u v : FreeMonoid X}
    (huv : u * v = v * u) (hlt : u.toList.length < v.toList.length) :
    ∃ h : FreeMonoid X, v = u * h ∧ u * h = h * u ∧
      u.toList.length + h.toList.length = v.toList.length := by
  have happ : u.toList ++ v.toList = v.toList ++ u.toList := by
    rw [← FreeMonoid.toList_mul, ← FreeMonoid.toList_mul, huv]
  rcases List.append_eq_append_iff.mp happ with ⟨t, h1, h2⟩ | ⟨t, h1, _⟩
  · refine ⟨FreeMonoid.ofList t, FreeMonoid.toListEquiv.injective ?_,
      FreeMonoid.toListEquiv.injective ?_, ?_⟩
    · change v.toList = (u * FreeMonoid.ofList t).toList
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList]; exact h1
    · change (u * FreeMonoid.ofList t).toList = (FreeMonoid.ofList t * u).toList
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_ofList]
      exact h1.symm.trans h2
    · have := congrArg List.length h1; simpa [FreeMonoid.toList_ofList] using this.symm
  · exfalso; have := congrArg List.length h1; simp at this; omega

/-- Monomial/word specialization on `FreeMonoid X`: two words commute if and only if they are
powers of a common word. -/
theorem commute_iff_exists_pow {X : Type v} (u v : FreeMonoid X) :
    u * v = v * u ↔ ∃ (w : FreeMonoid X) (m n : ℕ), u = w ^ m ∧ v = w ^ n := by
  refine ⟨fun huv => ?_, fun ⟨w, m, n, hu, hv⟩ => by rw [hu, hv, ← pow_add, ← pow_add, add_comm]⟩
  suffices h : ∀ N : ℕ, ∀ u v : FreeMonoid X, u.toList.length + v.toList.length = N →
      u * v = v * u → ∃ (w : FreeMonoid X) (m n : ℕ), u = w ^ m ∧ v = w ^ n from
    h (u.toList.length + v.toList.length) u v rfl huv
  intro N; induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro u v hlen huv
    by_cases hu : u.toList.length = 0
    · exact ⟨v, 0, 1, by simp [show u = 1 by
        rw [← FreeMonoid.ofList_toList u, List.length_eq_zero_iff.mp hu, FreeMonoid.ofList_nil]],
        by simp⟩
    · by_cases hv : v.toList.length = 0
      · exact ⟨u, 1, 0, by simp, by simp [show v = 1 by
          rw [← FreeMonoid.ofList_toList v, List.length_eq_zero_iff.mp hv, FreeMonoid.ofList_nil]]⟩
      · rcases lt_trichotomy u.toList.length v.toList.length with hlt | heq | hgt
        · rcases commute_split huv hlt with ⟨h, hv_eq, hcomm, hsum⟩
          rcases ih (u.toList.length + h.toList.length) (by omega) u h rfl hcomm with
            ⟨w, m, n, rfl, hh_eq⟩
          exact ⟨w, m, m + n, rfl, by rw [hv_eq, hh_eq, pow_add]⟩
        · have happ : u.toList ++ v.toList = v.toList ++ u.toList := by
            rw [← FreeMonoid.toList_mul, ← FreeMonoid.toList_mul, huv]
          exact ⟨u, 1, 1, by simp,
            by simp [FreeMonoid.toListEquiv.injective (List.append_inj happ heq).1]⟩
        · rcases commute_split huv.symm hgt with ⟨h, hu_eq, hcomm, hsum⟩
          rcases ih (v.toList.length + h.toList.length) (by omega) v h rfl hcomm with
            ⟨w, m, n, rfl, hh_eq⟩
          exact ⟨w, m + n, m, by rw [hu_eq, hh_eq, pow_add], rfl⟩

end FreeMonoid
