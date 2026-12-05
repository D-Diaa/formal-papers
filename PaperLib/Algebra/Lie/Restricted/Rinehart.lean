module

public import PaperLib.Algebra.Lie.Restricted.Basic
public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Action
public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Equiv
public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Module

import PaperLib.Algebra.CharP.Derivation
import PaperLib.Algebra.CharP.GeometricPower

/-!
# Restricted Lie–Rinehart Algebras, Hochschild's Power Identity, and Centerless Criteria

This module develops restricted Lie–Rinehart algebras and restricted Lie–Rinehart modules over a
commutative ring `R` of prime characteristic `p` (`[CommRing R] [CharP R p] [Fact p.Prime]`) and
a commutative `R`-algebra `A`:

1. **Hochschild's power identity**: `Module.End.smulEnd_mul_pow_prime`,
   `LieRinehartModule.toEnd_smul_pow`, and `Derivation.pMap_smul_base`.
2. **Restricted Lie–Rinehart algebras and modules**: `IsRestrictedLieRinehart R p A L` with
   `pMap_smul_base_charTwo`, `instIsRestrictedLieModuleBase`, `LieRinehartAlgebra.Hom.IsRestricted`,
   `ofEquiv`, and `LieRinehartModule.IsRestricted` with `toEnd_pMap_smul_compat`.
3. **Canonical instances**: `IsRestrictedLieRinehart.instDerivation` on `Derivation R A A` and
   `RestrictedLieAlgebra.instTrivial` / `IsRestrictedLieRinehart.instTrivial` on
   `LieRinehartAlgebra.Trivial R g`.
4. **Adjoint Hochschild identity and centerless basis criterion**: `LieRinehartRing.ad_smul_pow`,
   `LieRinehartAlgebra.anchor_eq_pMap_of_ad_eq_pow_of_basis`, and
   `IsRestrictedLieRinehart.existsUnique_of_basis_of_ad_injective`.
5. **Non-vacuity and separation witnesses**: positive `Polynomial (ZMod p)` and trivial-anchor
   witnesses together with Hochschild and restricted-module separation witnesses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `LieRinehartModule.smulEnd`, `Module.End.smulEnd_mul_pow_prime`,
  `LieRinehartModule.toEnd_smul_pow`, `LieRinehartModule.toEnd_smul_pow_apply`,
  `Derivation.pMap_smul_base`.
* `IsRestrictedLieRinehart`, `IsRestrictedLieRinehart.isRestrictedLieRinehart_iff`,
  `IsRestrictedLieRinehart.anchor_pMap`, `IsRestrictedLieRinehart.lie_pMap_base`,
  `IsRestrictedLieRinehart.pMap_smul_base`, `IsRestrictedLieRinehart.pMap_smul_base_charTwo`,
  `IsRestrictedLieRinehart.instIsRestrictedLieModuleBase`, `IsRestrictedLieRinehart.ofEquiv`.
* `LieRinehartAlgebra.Hom.IsRestricted`, `LieRinehartModule.IsRestricted`,
  `LieRinehartModule.isRestricted_def`, `LieRinehartModule.isRestricted_iff`,
  `LieRinehartModule.toEnd_pMap_smul_compat`.
* `IsRestrictedLieRinehart.instDerivation`, `RestrictedLieAlgebra.instTrivial`,
  `IsRestrictedLieRinehart.instTrivial`.
* `LieRinehartRing.ad_smul_pow`, `LieRinehartAlgebra.anchor_eq_pMap_of_ad_eq_pow_of_basis`,
  `IsRestrictedLieRinehart.of_ad_injective`,
  `IsRestrictedLieRinehart.existsUnique_of_basis_of_ad_injective`.
-/

public section

open scoped LieRinehartAlgebra

/-! ### Part 1: Hochschild's Module Power Identity -/

namespace LieRinehartModule

variable (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Left scalar multiplication by `a : A` viewed as an `R`-linear endomorphism of `M`. -/
def smulEnd (a : A) : Module.End R M := (LinearMap.lsmul A M a).restrictScalars R

/-- Definitional unfolding of `LieRinehartModule.smulEnd`. -/
theorem smulEnd_def (a : A) :
    smulEnd R A M a = (LinearMap.lsmul A M a).restrictScalars R := by rfl

variable {R A M}

@[simp, grind =] theorem smulEnd_apply (a : A) (m : M) : smulEnd R A M a m = a • m := by rfl

@[simp, grind =] theorem smulEnd_zero : smulEnd R A M (0 : A) = 0 := by ext m; simp

@[simp, grind =] theorem smulEnd_one : smulEnd R A M (1 : A) = 1 := by ext m; simp

@[simp, grind =] theorem smulEnd_add (a b : A) :
    smulEnd R A M (a + b) = smulEnd R A M a + smulEnd R A M b := by ext m; simp [add_smul]

@[simp, grind =] theorem smulEnd_mul (a b : A) :
    smulEnd R A M (a * b) = smulEnd R A M a * smulEnd R A M b := by ext m; simp [mul_smul]

@[simp, grind =] theorem smulEnd_pow (a : A) (k : ℕ) :
    smulEnd R A M (a ^ k) = smulEnd R A M a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, smulEnd_mul, ih]

@[simp] theorem smulEnd_smul_ring (r : R) (a : A) :
    smulEnd R A M (r • a) = r • smulEnd R A M a := by ext m; simp [smul_assoc]

end LieRinehartModule

section PolynomialOperator

open Polynomial (C X)

private lemma coeff_sum_monomial_derivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (f : Polynomial A) (n : ℕ) :
    (f.sum fun k c ↦ Polynomial.monomial k (D c)).coeff n = D (f.coeff n) := by
  classical
  rw [Polynomial.coeff_sum, Polynomial.sum_def]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [Polynomial.coeff_monomial, hkn])
      (fun h ↦ False.elim (h hn))]; simp
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by
      simp [Polynomial.coeff_monomial, show k ≠ n from fun h ↦ hn (h ▸ hk)]

private noncomputable def derivationMapPoly {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) : Derivation R (Polynomial A) (Polynomial A) where
  toFun f := f.sum fun k c ↦ Polynomial.monomial k (D c)
  map_add' f g := by
    ext n
    change ((f + g).sum fun k c ↦ Polynomial.monomial k (D c)).coeff n =
      ((f.sum fun k c ↦ Polynomial.monomial k (D c)) +
        (g.sum fun k c ↦ Polynomial.monomial k (D c))).coeff n
    rw [coeff_sum_monomial_derivation, Polynomial.coeff_add, map_add,
      Polynomial.coeff_add, coeff_sum_monomial_derivation, coeff_sum_monomial_derivation]
  map_smul' r f := by
    ext n
    change ((r • f).sum fun k c ↦ Polynomial.monomial k (D c)).coeff n =
      r • (f.sum fun k c ↦ Polynomial.monomial k (D c)).coeff n
    rw [coeff_sum_monomial_derivation, coeff_sum_monomial_derivation,
      AddMonoidAlgebra.coeff_smul_apply, Derivation.map_smul]
  map_one_eq_zero' := by
    ext n
    change ((1 : Polynomial A).sum fun k c ↦ Polynomial.monomial k (D c)).coeff n = 0
    rw [coeff_sum_monomial_derivation, Polynomial.coeff_one]; split_ifs <;> simp
  leibniz' f g := by
    ext n
    change ((f * g).sum fun k c ↦ Polynomial.monomial k (D c)).coeff n =
      (f * (g.sum fun k c ↦ Polynomial.monomial k (D c)) +
        g * (f.sum fun k c ↦ Polynomial.monomial k (D c))).coeff n
    rw [coeff_sum_monomial_derivation, Polynomial.coeff_add, Polynomial.coeff_mul,
      Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
      coeff_sum_monomial_derivation]
    congr 1
    exact Finset.Nat.sum_antidiagonal_swap.symm

private lemma derivationMapPoly_C_mul_X_pow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (c : A) (k : ℕ) :
    derivationMapPoly D (C c * X ^ k) = C (D c) * X ^ k := by
  ext n; refine (coeff_sum_monomial_derivation D (C c * X ^ k) n).trans ?_
  simp only [Polynomial.coeff_C_mul_X_pow]; split_ifs <;> simp

private lemma smul_derivationMapPoly_pow_C_mul_X {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (D : Derivation R A A) (a b : A) :
    ∀ k : ℕ, (((C a • derivationMapPoly D : Derivation R (Polynomial A) (Polynomial A)) :
        Module.End R (Polynomial A)) ^ k) (C b * X) =
      C ((((a • D : Derivation R A A) : A →ₗ[R] A) ^ k) b) * X
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', _root_.mul_apply_eq_comp, smul_derivationMapPoly_pow_C_mul_X D a b k,
      pow_succ', _root_.mul_apply_eq_comp]
    change C a * derivationMapPoly D (C ((((a • D : Derivation R A A) : A →ₗ[R] A) ^ k) b) * X) =
      _
    rw [← pow_one (X : Polynomial A), derivationMapPoly_C_mul_X_pow, pow_one, ← mul_assoc,
      ← Polynomial.C_mul]; rfl

section DerivationMulLeftPow

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma lie_derivation_mulLeft {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (δ : Derivation R B B) (f : B) :
    ⁅(δ : Module.End R B), LinearMap.mulLeft R f⁆ = LinearMap.mulLeft R (δ f) := by
  ext g; simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, δ.leibniz, smul_eq_mul]; ring

private lemma lie_mulLeft_mulLeft {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (f g : B) : ⁅LinearMap.mulLeft R f, LinearMap.mulLeft R g⁆ = 0 := by
  ext h; simp [Ring.lie_def, mul_left_comm]

private lemma foldr_lie_derivation_mulLeft {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (δ : Derivation R B B) (x : B) :
    ∀ (f : B) (l : List Bool),
      List.foldr (fun b acc ↦ ⁅if b then (δ : Module.End R B) else LinearMap.mulLeft R x, acc⁆)
          (LinearMap.mulLeft R f) l =
        if false ∈ l then 0 else LinearMap.mulLeft R (((δ : Module.End R B) ^ l.length) f)
  | _, [] => by simp
  | f, b :: bs => by
    rw [List.foldr_cons, foldr_lie_derivation_mulLeft δ x f bs]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, true_or]
      split_ifs
      · exact lie_zero _
      · exact lie_mulLeft_mulLeft _ _
    · simp only [↓reduceIte, List.mem_cons, Bool.false_eq_true, false_or]
      split_ifs
      · exact lie_zero _
      · rw [List.length_cons, pow_succ', _root_.mul_apply_eq_comp]
        exact lie_derivation_mulLeft δ (((δ : Module.End R B) ^ bs.length) f)

private lemma zmod_pred_inv_val_smul {R M : Type*} [CommRing R] (p : ℕ) [CharP R p]
    [Fact p.Prime] [AddCommGroup M] [Module R M] (m : M) :
    ((((p - 1 : ℕ) : ZMod p)⁻¹.val) • m) = -m := by
  have hp : Nat.Prime p := Fact.out
  have hz : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have h1 : ((((p - 1 : ℕ) : ZMod p)⁻¹.val : ℕ) : ZMod p) = -1 := by
    rw [ZMod.natCast_zmod_val, hz]; simp
  have hcast : ((((p - 1 : ℕ) : ZMod p)⁻¹.val : ℕ) : R) = -1 := by
    simpa only [map_natCast, map_neg, map_one] using congrArg (ZMod.castHom (dvd_refl p) R) h1
  rw [← Nat.cast_smul_eq_nsmul R, hcast, neg_one_smul]

/-- **Jacobson–Hochschild shifted derivation power identity**: for any `R`-derivation `δ` of a
commutative `R`-algebra `B` over a commutative ring `R` of prime characteristic `p` and any
`x : B`, `((δ : Module.End R B) + LinearMap.mulLeft R x) ^ p = δ ^ p + mulLeft (x ^ p) +
mulLeft ((δ ^ (p - 1)) x)`. -/
theorem Derivation.toLinearMap_add_mulLeft_pow_prime {R : Type*} {p : ℕ} {B : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [CommRing B] [Algebra R B]
    (δ : Derivation R B B) (x : B) :
    ((δ : Module.End R B) + LinearMap.mulLeft R x) ^ p =
      (δ : Module.End R B) ^ p + LinearMap.mulLeft R (x ^ p) +
        LinearMap.mulLeft R (((δ : Module.End R B) ^ (p - 1)) x) := by
  have hp : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hmul : LinearMap.mulLeft R x ^ p = LinearMap.mulLeft R (x ^ p) := by
    ext b; simp [LinearMap.pow_mulLeft]
  have hbase : ⁅LinearMap.mulLeft R x, (δ : Module.End R B)⁆ = LinearMap.mulLeft R (-δ x) := by
    rw [← lie_skew, lie_derivation_mulLeft]; ext b; simp
  have hmem : p - 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hjac : LieAlgebra.jacobsonSum (Module.End R B) p
        (δ : Module.End R B) (LinearMap.mulLeft R x) =
      LinearMap.mulLeft R (((δ : Module.End R B) ^ (p - 1)) x) := by
    rw [LieAlgebra.jacobsonSum_def, Finset.sum_eq_single (p - 1)]
    · rw [LieAlgebra.jacobsonTerm_def, LieAlgebra.jacobsonScaledTerm_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hmem (by simpa [Finset.mem_Ico] using h)]
      have hfilt : (Finset.univ : Finset (Fin (p - 2) → Bool)).filter
            (fun w ↦ (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true).card = p - 1 - 1) =
          {fun _ ↦ true} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hc ↦ ?_, ?_⟩
        · have hsub : (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [hc, Fintype.card_fin]; omega)
          ext k
          have hk : k ∈ Finset.univ := Finset.mem_univ k
          rw [← hsub] at hk
          exact (Finset.mem_filter.mp hk).2
        · rintro rfl; simp only [Finset.filter_const, ↓reduceIte, Finset.card_univ,
            Fintype.card_fin]; omega
      rw [hfilt, Finset.sum_singleton, hbase, foldr_lie_derivation_mulLeft,
        ite_eq_right_iff.mpr (fun h ↦ by simp at h), List.length_ofFn]
      have hpow_neg : ((δ : Module.End R B) ^ (p - 2)) (-δ x) =
          -(((δ : Module.End R B) ^ (p - 1)) x) := by
        rw [map_neg, show p - 1 = (p - 2) + 1 by omega, pow_succ, _root_.mul_apply_eq_comp]; rfl
      have hml_neg : LinearMap.mulLeft R (-(((δ : Module.End R B) ^ (p - 1)) x)) =
          -LinearMap.mulLeft R (((δ : Module.End R B) ^ (p - 1)) x) := by ext b; simp
      rw [hpow_neg, hml_neg]
      simpa only [Nat.cast_sub hp.one_lt.le, Nat.cast_one] using
        (zmod_pred_inv_val_smul (R := R) p
          (-LinearMap.mulLeft R (((δ : Module.End R B) ^ (p - 1)) x))).trans (neg_neg _)
    · intro i hi hne
      rw [Finset.mem_Ico] at hi
      rw [LieAlgebra.jacobsonTerm_def, LieAlgebra.jacobsonScaledTerm_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hi (by simpa [Finset.mem_Ico] using h)]
      rw [Finset.sum_eq_zero fun w hw ↦ ?_, smul_zero]
      rw [hbase, foldr_lie_derivation_mulLeft]
      have hc := (Finset.mem_filter.mp hw).2
      have hfalse : false ∈ List.ofFn w := by
        by_contra hnf
        have hall : ∀ k : Fin (p - 2), w k = true := fun k ↦ by
          cases hk : w k with
          | false => exact False.elim (hnf (List.mem_ofFn.mpr ⟨k, hk⟩))
          | true => rfl
        have hcard : (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true).card = p - 2 := by
          simp [hall]
        omega
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hfalse h)
    · exact fun hnot ↦ absurd hmem hnot
  rw [LieAlgebra.add_pow_prime_eq_add_jacobsonSum (R := R) (p := p), hmul, hjac]

end DerivationMulLeftPow

private noncomputable def evalEndPoly {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (π : Module.End R M) : Polynomial A →ₗ[R] Module.End R M where
  toFun f := f.sum fun k c ↦ LieRinehartModule.smulEnd R A M c * π ^ k
  map_add' f g := Polynomial.sum_add_index f g _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])
  map_smul' r f := by
    rw [Polynomial.sum_smul_index' f r _ (fun _ ↦ by simp), RingHom.id_apply, Polynomial.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only
      rw [LieRinehartModule.smulEnd_smul_ring, smul_mul_assoc]

private lemma evalEndPoly_C_mul_X_pow {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (π : Module.End R M) (c : A) (k : ℕ) :
    evalEndPoly (R := R) π (C c * X ^ k) = LieRinehartModule.smulEnd R A M c * π ^ k := by
  change (C c * X ^ k).sum (fun j d ↦ LieRinehartModule.smulEnd R A M d * π ^ j) = _
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.sum_monomial_index _ _ (by simp)]

private lemma evalEndPoly_add_C_mul_X_step {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (δ : Derivation R A A) (π : Module.End R M)
    (hπ : ∀ (c : A) (m : M), π (c • m) = δ c • m + c • π m) (a : A) (f : Polynomial A) :
    evalEndPoly (R := R) π
        (((C a • derivationMapPoly δ : Derivation R (Polynomial A) (Polynomial A)) :
          Module.End R (Polynomial A)) f + (C a * X) * f) =
      (LieRinehartModule.smulEnd R A M a * π) * evalEndPoly (R := R) π f := by
  let Lhs : Polynomial A →ₗ[R] Module.End R M :=
    (evalEndPoly (R := R) π).comp
      (((C a • derivationMapPoly δ : Derivation R (Polynomial A) (Polynomial A)) :
        Module.End R (Polynomial A)) + LinearMap.mulLeft R (C a * X))
  let Rhs : Polynomial A →ₗ[R] Module.End R M :=
    LinearMap.mulLeft R (LieRinehartModule.smulEnd R A M a * π) ∘ₗ evalEndPoly (R := R) π
  suffices h : Lhs = Rhs from LinearMap.congr_fun h f
  refine LinearMap.ext fun g ↦ Polynomial.induction_on' g
    (fun p q hp hq ↦ by rw [map_add, map_add, hp, hq]) (fun k c ↦ ?_)
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Lhs, Rhs, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
    map_add, evalEndPoly_C_mul_X_pow]
  have hD : ((C a • derivationMapPoly δ : Derivation R (Polynomial A) (Polynomial A)) :
        Module.End R (Polynomial A)) (C c * X ^ k) = C (a * δ c) * X ^ k := by
    change C a * derivationMapPoly δ (C c * X ^ k) = C (a * δ c) * X ^ k
    rw [derivationMapPoly_C_mul_X_pow, ← mul_assoc, ← Polynomial.C_mul]
  have hX : (C a * X) * (C c * X ^ k) = C (a * c) * X ^ (k + 1) := by
    rw [mul_assoc (C a) X, ← mul_assoc X (C c), (Polynomial.commute_X (C c)).eq,
      mul_assoc (C c) X, ← pow_succ', ← mul_assoc, ← Polynomial.C_mul]
  rw [hD, hX, evalEndPoly_C_mul_X_pow, evalEndPoly_C_mul_X_pow]
  ext m; simp only [LinearMap.add_apply, _root_.mul_apply_eq_comp, LieRinehartModule.smulEnd_apply,
    hπ c ((π ^ k) m), smul_add, pow_succ', mul_smul]

/-- **Abstract Hochschild differential-operator power identity**: for any `(R, A)`-module `M` over
a commutative ring `R` of prime characteristic `p`, any derivation `δ : Derivation R A A`, and any
`π : Module.End R M` satisfying `π (c • m) = δ c • m + c • π m`,
`(smulEnd R A M a * π) ^ p = smulEnd R A M (a ^ p) * π ^ p +
smulEnd R A M (((a • δ : A →ₗ[R] A) ^ (p - 1)) a) * π`. -/
theorem Module.End.smulEnd_mul_pow_prime {R : Type*} {p : ℕ} {A M : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (δ : Derivation R A A) (π : Module.End R M)
    (hπ : ∀ (c : A) (m : M), π (c • m) = δ c • m + c • π m) (a : A) :
    (LieRinehartModule.smulEnd R A M a * π) ^ p =
      LieRinehartModule.smulEnd R A M (a ^ p) * π ^ p +
        LieRinehartModule.smulEnd R A M
          ((((a • δ : Derivation R A A) : A →ₗ[R] A) ^ (p - 1)) a) * π := by
  have hp : Nat.Prime p := Fact.out
  let δPoly : Derivation R (Polynomial A) (Polynomial A) := C a • derivationMapPoly δ
  let W : Module.End R (Polynomial A) :=
    (δPoly : Module.End R (Polynomial A)) + LinearMap.mulLeft R (C a * X)
  have hpow : ∀ n : ℕ, (LieRinehartModule.smulEnd R A M a * π) ^ n =
      evalEndPoly (R := R) π ((W ^ n) 1) := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, one_apply_eq_self, show (1 : Polynomial A) = C 1 * X ^ 0 by simp,
        evalEndPoly_C_mul_X_pow, pow_zero, LieRinehartModule.smulEnd_one, mul_one]
    | succ n ih =>
      rw [pow_succ', ih, pow_succ', _root_.mul_apply_eq_comp]
      exact (evalEndPoly_add_C_mul_X_step δ π hπ a ((W ^ n) 1)).symm
  have hWp : (W ^ p) (1 : Polynomial A) = C (a ^ p) * X ^ p +
      C ((((a • δ : Derivation R A A) : A →ₗ[R] A) ^ (p - 1)) a) * X := by
    have h1 : ((δPoly : Module.End R (Polynomial A)) ^ p) 1 = 0 := by
      rw [← Nat.sub_add_cancel hp.pos, pow_succ, _root_.mul_apply_eq_comp, Derivation.coeFn_coe,
        δPoly.map_one_eq_zero, map_zero]
    have h2 : (LinearMap.mulLeft R ((C a * X) ^ p)) (1 : Polynomial A) = C (a ^ p) * X ^ p := by
      rw [LinearMap.mulLeft_apply, mul_one, mul_pow, ← Polynomial.C_pow]
    have h3 : LinearMap.mulLeft R (((δPoly : Module.End R (Polynomial A)) ^ (p - 1)) (C a * X)) 1 =
        C ((((a • δ : Derivation R A A) : A →ₗ[R] A) ^ (p - 1)) a) * X := by
      rw [LinearMap.mulLeft_apply, mul_one]; exact smul_derivationMapPoly_pow_C_mul_X δ a a (p - 1)
    have hWpow := LinearMap.congr_fun
      (Derivation.toLinearMap_add_mulLeft_pow_prime δPoly (C a * X)) (1 : Polynomial A)
    change (W ^ p) (1 : Polynomial A) = _ at hWpow
    rw [hWpow, LinearMap.add_apply, LinearMap.add_apply, h1, zero_add, h2, h3]
  rw [hpow p, hWp, map_add, evalEndPoly_C_mul_X_pow,
    show C ((((a • δ : Derivation R A A) : A →ₗ[R] A) ^ (p - 1)) a) * X =
      C ((((a • δ : Derivation R A A) : A →ₗ[R] A) ^ (p - 1)) a) * X ^ 1 by simp,
    evalEndPoly_C_mul_X_pow, pow_one]

end PolynomialOperator

namespace LieRinehartModule

variable {R : Type*} {p : ℕ} {A L M : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
  [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [LieRingModule L M] [LieModule R L M] [LieRinehartModule A L M]

omit [LieRinehartRing A L] [LieRinehartAlgebra R A L] in
/-- Representation endomorphism of `a • x` decomposes as `smulEnd R A M a * toEnd R L M x`. -/
theorem toEnd_smul (a : A) (x : L) :
    LieModule.toEnd R L M (a • x) = smulEnd R A M a * LieModule.toEnd R L M x := by
  ext m; simp [LieRinehartModule.smul_lie]

/-- **Hochschild's module power identity**: for any representation `M` of a Lie–Rinehart algebra
`(R, A, L)` in prime characteristic `p`, `a : A`, and `x : L`,
`(toEnd R L M (a • x)) ^ p = smulEnd R A M (a ^ p) * toEnd R L M x ^ p +
smulEnd R A M (((anchor R A L (a • x) : A →ₗ[R] A) ^ (p - 1)) a) * toEnd R L M x`. -/
theorem toEnd_smul_pow (a : A) (x : L) :
    LieModule.toEnd R L M (a • x) ^ p =
      smulEnd R A M (a ^ p) * LieModule.toEnd R L M x ^ p +
        smulEnd R A M (((LieRinehartAlgebra.anchor R A L (a • x) : A →ₗ[R] A) ^ (p - 1)) a) *
          LieModule.toEnd R L M x := by
  rw [toEnd_smul]
  have hanchor : (a • LieRinehartAlgebra.anchor R A L x : Derivation R A A) =
      LieRinehartAlgebra.anchor R A L (a • x) :=
    ((LieRinehartAlgebra.anchor R A L).map_smul_apply a x).symm
  rw [← hanchor]
  exact Module.End.smulEnd_mul_pow_prime (LieRinehartAlgebra.anchor R A L x)
    (LieModule.toEnd R L M x) (fun c m ↦ LieRinehartModule.leibniz_smul x c m) a

/-- Evaluation form of `LieRinehartModule.toEnd_smul_pow`. -/
theorem toEnd_smul_pow_apply (a : A) (x : L) (m : M) :
    (LieModule.toEnd R L M (a • x) ^ p) m =
      a ^ p • (LieModule.toEnd R L M x ^ p) m +
        (((LieRinehartAlgebra.anchor R A L (a • x) : A →ₗ[R] A) ^ (p - 1)) a) • ⁅x, m⁆ := by
  rw [toEnd_smul_pow]; rfl

end LieRinehartModule

/-- **Hochschild's `p`-power derivation formula**: in prime characteristic `p`, for any `a : A`
and `D : Derivation R A A`,
`RestrictedLieAlgebra.pOp (a • D) = a ^ p • RestrictedLieAlgebra.pOp D +
(((a • D : A →ₗ[R] A) ^ (p - 1)) a) • D`. -/
theorem Derivation.pMap_smul_base {R : Type*} {p : ℕ} {A : Type*} [CommRing R] [CharP R p]
    [Fact p.Prime] [CommRing A] [Algebra R A] (a : A) (D : Derivation R A A) :
    RestrictedLieAlgebra.pOp (R := R) (p := p) (a • D) =
      a ^ p • RestrictedLieAlgebra.pOp (R := R) (p := p) D +
        (((a • D : A →ₗ[R] A) ^ (p - 1)) a) • D := by
  have hpow := LieRinehartModule.toEnd_smul_pow (R := R) (p := p) (A := A)
    (L := Derivation R A A) (M := A) a D
  have htoEnd : ∀ E : Derivation R A A,
      LieModule.toEnd R (Derivation R A A) A E = (E : A →ₗ[R] A) := fun _ ↦ rfl
  have hanchor : (LieRinehartAlgebra.anchor R A (Derivation R A A) (a • D) : A →ₗ[R] A) =
      (a • D : A →ₗ[R] A) := by
    rw [LieRinehartAlgebra.anchor_derivation, LieRinehartAlgebra.Hom.id_apply]; rfl
  rw [htoEnd (a • D), htoEnd D, hanchor] at hpow
  ext b
  change (RestrictedLieAlgebra.pMap (R := R) (p := p) (a • D)) b =
    (a ^ p • RestrictedLieAlgebra.pMap (R := R) (p := p) D +
      (((a • D : A →ₗ[R] A) ^ (p - 1)) a) • D) b
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, RestrictedLieAlgebra.pMap_derivation_apply,
    RestrictedLieAlgebra.pMap_derivation_apply, ← Derivation.coeFn_coe (a • D),
    ← Derivation.coeFn_coe D,
    ← _root_.pow_apply_eq_iterate ((a • D : Derivation R A A) : A →ₗ[R] A) p b,
    ← _root_.pow_apply_eq_iterate (D : A →ₗ[R] A) p b]
  simpa only [LinearMap.add_apply, _root_.mul_apply_eq_comp, LieRinehartModule.smulEnd_apply,
    smul_eq_mul] using LinearMap.congr_fun hpow b

/-! ### Part 2: `IsRestrictedLieRinehart`, Morphisms, Equivalences, and Restricted Modules -/

/-- A **restricted Lie–Rinehart algebra** over a commutative ring `R` of prime characteristic `p`
is a Lie–Rinehart algebra `(R, A, L)` equipped with a restricted Lie algebra structure on `L` such
that `anchor (RestrictedLieAlgebra.pOp x) = RestrictedLieAlgebra.pOp (anchor x)` and
`RestrictedLieAlgebra.pOp (a • x) = a ^ p • RestrictedLieAlgebra.pOp x +
((anchor (a • x)) ^ (p - 1)) a • x`. -/
class IsRestrictedLieRinehart (R : Type*) (p : ℕ) (A L : Type*)
    [CommRing R] [CharP R p] [Fact p.Prime] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R p L]
    [Module A L] [LieRingModule L A] [LieRinehartRing A L]
    [LieRinehartAlgebra R A L] : Prop where
  /-- The anchor map commutes with the restricted `p`-operation. -/
  anchor_pMap' : ∀ x : L,
    LieRinehartAlgebra.anchor R A L (RestrictedLieAlgebra.pOp (R := R) (p := p) x) =
      RestrictedLieAlgebra.pOp (R := R) (p := p) (LieRinehartAlgebra.anchor R A L x)
  /-- Hochschild's scaling law for `RestrictedLieAlgebra.pOp (a • x)`. -/
  pMap_smul_base' : ∀ (a : A) (x : L),
    RestrictedLieAlgebra.pOp (R := R) (p := p) (a • x) =
      a ^ p • RestrictedLieAlgebra.pOp (R := R) (p := p) x +
        (((LieRinehartAlgebra.anchor R A L (a • x) : A →ₗ[R] A) ^ (p - 1)) a) • x

namespace IsRestrictedLieRinehart

/-- Characterization of `IsRestrictedLieRinehart` by anchor compatibility and Hochschild scaling. -/
theorem isRestrictedLieRinehart_iff {R : Type*} {p : ℕ} {A L : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R p L]
    [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra R A L] :
    IsRestrictedLieRinehart R p A L ↔
      (∀ x : L,
        LieRinehartAlgebra.anchor R A L (RestrictedLieAlgebra.pOp (R := R) (p := p) x) =
          RestrictedLieAlgebra.pOp (R := R) (p := p) (LieRinehartAlgebra.anchor R A L x)) ∧
      (∀ (a : A) (x : L),
        RestrictedLieAlgebra.pOp (R := R) (p := p) (a • x) =
          a ^ p • RestrictedLieAlgebra.pOp (R := R) (p := p) x +
            (((LieRinehartAlgebra.anchor R A L (a • x) : A →ₗ[R] A) ^ (p - 1)) a) • x) :=
  ⟨fun h ↦ ⟨h.anchor_pMap', h.pMap_smul_base'⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

section API

variable {R : Type*} {p : ℕ} {A L : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
  [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R p L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [IsRestrictedLieRinehart R p A L]

/-- The anchor map of a restricted Lie–Rinehart algebra commutes with
`RestrictedLieAlgebra.pOp`. -/
theorem anchor_pMap (x : L) :
    LieRinehartAlgebra.anchor R A L (RestrictedLieAlgebra.pOp (R := R) (p := p) x) =
      RestrictedLieAlgebra.pOp (R := R) (p := p) (LieRinehartAlgebra.anchor R A L x) :=
  anchor_pMap' x

/-- Action of `RestrictedLieAlgebra.pOp x` on the base ring `A` equals the `p`-fold iterate of
`⁅x, ·⁆`. -/
theorem lie_pMap_base (x : L) (a : A) :
    ⁅RestrictedLieAlgebra.pOp (R := R) (p := p) x, a⁆ = (fun c ↦ ⁅x, c⁆)^[p] a := by
  have h := congrArg (fun D : Derivation R A A ↦ D a) (anchor_pMap (R := R) (p := p) (A := A) x)
  rw [LieRinehartAlgebra.anchor_apply] at h
  change _ = (RestrictedLieAlgebra.pMap (R := R) (p := p)
    (LieRinehartAlgebra.anchor R A L x)) a at h
  have hfun : (LieRinehartAlgebra.anchor R A L x : A → A) = fun c ↦ ⁅x, c⁆ := rfl
  rwa [RestrictedLieAlgebra.pMap_derivation_apply, hfun] at h

/-- Hochschild's `p`-map scaling law in a restricted Lie–Rinehart algebra. -/
theorem pMap_smul_base (a : A) (x : L) :
    RestrictedLieAlgebra.pOp (R := R) (p := p) (a • x) =
      a ^ p • RestrictedLieAlgebra.pOp (R := R) (p := p) x +
        (((LieRinehartAlgebra.anchor R A L (a • x) : A →ₗ[R] A) ^ (p - 1)) a) • x :=
  pMap_smul_base' a x

/-- Every restricted Lie–Rinehart algebra acts on its base algebra `A` as a restricted Lie
module. -/
instance instIsRestrictedLieModuleBase : IsRestrictedLieModule R p L A where
  pMap_lie' x a := (lie_pMap_base (R := R) (p := p) (A := A) x a).trans
    (_root_.pow_apply_eq_iterate (LieModule.toEnd R L A x) p a).symm

end API

/-- Characteristic-`2` specialization of `IsRestrictedLieRinehart.pMap_smul_base`:
`RestrictedLieAlgebra.pOp (a • x) = a ^ 2 • RestrictedLieAlgebra.pOp x + ⁅a • x, a⁆ • x`. -/
theorem pMap_smul_base_charTwo {R A L : Type*} [CommRing R] [CharP R 2]
    [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R 2 L]
    [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra R A L]
    [IsRestrictedLieRinehart R 2 A L] (a : A) (x : L) :
    RestrictedLieAlgebra.pOp (R := R) (p := 2) (a • x) =
      a ^ 2 • RestrictedLieAlgebra.pOp (R := R) (p := 2) x + ⁅a • x, a⁆ • x := by
  simpa only [Nat.reduceSub, pow_one, Derivation.coeFn_coe,
    LieRinehartAlgebra.anchor_apply] using pMap_smul_base (R := R) (p := 2) a x

end IsRestrictedLieRinehart

namespace LieRinehartAlgebra

section HomRestricted

variable {R : Type*} {p : ℕ} {A₁ A₂ A₃ L₁ L₂ L₃ : Type*} [CommRing R] [CharP R p]
  [Fact p.Prime] [CommRing A₁] [Algebra R A₁] [LieRing L₁] [Module A₁ L₁] [LieRingModule L₁ A₁]
  [LieAlgebra R L₁] [RestrictedLieAlgebra R p L₁]
  [CommRing A₂] [Algebra R A₂] [LieRing L₂] [Module A₂ L₂] [LieRingModule L₂ A₂]
  [LieAlgebra R L₂] [RestrictedLieAlgebra R p L₂]
  [CommRing A₃] [Algebra R A₃] [LieRing L₃] [Module A₃ L₃] [LieRingModule L₃ A₃]
  [LieAlgebra R L₃] [RestrictedLieAlgebra R p L₃]

/-- A Lie–Rinehart morphism `f : L₁ →ₗ⁅σ⁆ L₂` is **restricted** if it commutes with
`RestrictedLieAlgebra.pOp`. -/
def Hom.IsRestricted {σ : A₁ →ₐ[R] A₂} (f : L₁ →ₗ⁅σ⁆ L₂) : Prop :=
  ∀ x : L₁, f (RestrictedLieAlgebra.pOp (R := R) (p := p) x) =
    RestrictedLieAlgebra.pOp (R := R) (p := p) (f x)

/-- Equivalence characterizing `LieRinehartAlgebra.Hom.IsRestricted`. -/
theorem Hom.isRestricted_iff {σ : A₁ →ₐ[R] A₂} (f : L₁ →ₗ⁅σ⁆ L₂) :
    Hom.IsRestricted (p := p) f ↔
      ∀ x : L₁, f (RestrictedLieAlgebra.pOp (R := R) (p := p) x) =
        RestrictedLieAlgebra.pOp (R := R) (p := p) (f x) := by rfl

/-- The identity Lie–Rinehart morphism is restricted. -/
theorem Hom.isRestricted_id :
    Hom.IsRestricted (p := p) (Hom.id : L₁ →ₗ⁅AlgHom.id R A₁⁆ L₁) := fun _ ↦ rfl

/-- Composition of restricted Lie–Rinehart morphisms is restricted. -/
theorem Hom.IsRestricted.comp {σ₁₂ : A₁ →ₐ[R] A₂} {σ₂₃ : A₂ →ₐ[R] A₃}
    {f : L₁ →ₗ⁅σ₁₂⁆ L₂} {g : L₂ →ₗ⁅σ₂₃⁆ L₃}
    (hf : Hom.IsRestricted (p := p) f) (hg : Hom.IsRestricted (p := p) g) :
    Hom.IsRestricted (p := p) (f.comp g) := fun x ↦ by
  rw [Hom.comp_apply, hf x, hg (f x), Hom.comp_apply]

/-- Underlying `RestrictedLieHom` of a restricted Lie–Rinehart morphism. -/
def Hom.IsRestricted.toRestrictedLieHom {σ : A₁ →ₐ[R] A₂} {f : L₁ →ₗ⁅σ⁆ L₂}
    (hf : Hom.IsRestricted (p := p) f) : RestrictedLieHom R p L₁ L₂ where
  toLieHom := f.toLieHom; map_pMap' := hf

@[simp, grind =] theorem Hom.IsRestricted.toRestrictedLieHom_apply {σ : A₁ →ₐ[R] A₂}
    {f : L₁ →ₗ⁅σ⁆ L₂} (hf : Hom.IsRestricted (p := p) f) (x : L₁) :
    hf.toRestrictedLieHom x = f x := by rfl

end HomRestricted

end LieRinehartAlgebra

namespace IsRestrictedLieRinehart

/-- The anchor of a restricted Lie–Rinehart algebra is a restricted Lie–Rinehart morphism. -/
theorem anchor_isRestricted {R : Type*} {p : ℕ} {A L : Type*} [CommRing R] [CharP R p]
    [Fact p.Prime] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
    [RestrictedLieAlgebra R p L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
    [LieRinehartAlgebra R A L] [IsRestrictedLieRinehart R p A L] :
    LieRinehartAlgebra.Hom.IsRestricted (p := p) (LieRinehartAlgebra.anchor R A L) :=
  anchor_pMap (R := R) (p := p)

/-- Transport of `IsRestrictedLieRinehart` along a `p`-map-preserving Lie–Rinehart equivalence
`e : L₁ ≃ₗ⁅σ⁆ L₂`. -/
theorem ofEquiv {R : Type*} {p : ℕ} {A₁ A₂ L₁ L₂ : Type*} [CommRing R] [CharP R p]
    [Fact p.Prime] [CommRing A₁] [Algebra R A₁] [LieRing L₁] [LieAlgebra R L₁]
    [RestrictedLieAlgebra R p L₁] [Module A₁ L₁] [LieRingModule L₁ A₁]
    [LieRinehartRing A₁ L₁] [LieRinehartAlgebra R A₁ L₁]
    [CommRing A₂] [Algebra R A₂] [LieRing L₂] [LieAlgebra R L₂]
    [RestrictedLieAlgebra R p L₂] [Module A₂ L₂] [LieRingModule L₂ A₂]
    [LieRinehartRing A₂ L₂] [LieRinehartAlgebra R A₂ L₂]
    [IsRestrictedLieRinehart R p A₁ L₁] {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂)
    (he : ∀ x : L₁, e (RestrictedLieAlgebra.pOp (R := R) (p := p) x) =
      RestrictedLieAlgebra.pOp (R := R) (p := p) (e x)) :
    IsRestrictedLieRinehart R p A₂ L₂ := by
  have hpow : ∀ (k : ℕ) (x : L₁) (a : A₁),
      (fun d ↦ ⁅e x, d⁆)^[k] (σ a) = σ ((fun c ↦ ⁅x, c⁆)^[k] a) := fun k x a ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, e.apply_lie]
  have hpowA : ∀ (k : ℕ) (a b : A₁) (x : L₁),
      (((LieRinehartAlgebra.anchor R A₂ L₂ (σ a • e x) : A₂ →ₗ[R] A₂) ^ k) (σ b)) =
        σ (((LieRinehartAlgebra.anchor R A₁ L₁ (a • x) : A₁ →ₗ[R] A₁) ^ k) b) := fun k a b x ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, pow_succ', _root_.mul_apply_eq_comp, ih]
      simp only [Derivation.coeFn_coe, LieRinehartAlgebra.anchor_apply]
      rw [← e.map_smul_apply, e.apply_lie]
  refine ⟨fun y ↦ ?_, fun b y ↦ ?_⟩
  · ext c; obtain ⟨x, rfl⟩ := e.surjective y; obtain ⟨a, rfl⟩ := σ.surjective c
    change _ = (RestrictedLieAlgebra.pMap (R := R) (p := p)
      (LieRinehartAlgebra.anchor R A₂ L₂ (e x))) (σ a)
    have hfun : (LieRinehartAlgebra.anchor R A₂ L₂ (e x) : A₂ → A₂) = fun d ↦ ⁅e x, d⁆ := rfl
    rw [LieRinehartAlgebra.anchor_apply, RestrictedLieAlgebra.pMap_derivation_apply, hfun,
      hpow p x a, ← lie_pMap_base (R := R) (p := p), ← e.apply_lie, ← he x]
  · obtain ⟨x, rfl⟩ := e.surjective y; obtain ⟨a, rfl⟩ := σ.surjective b
    rw [← e.map_smul_apply, ← he (a • x), pMap_smul_base (R := R) (p := p), e.map_add,
      e.map_smul_apply, e.map_smul_apply, map_pow, he x, e.map_smul_apply, hpowA (p - 1) a a x]

end IsRestrictedLieRinehart

/-- A Lie–Rinehart module `M` over a restricted Lie–Rinehart algebra `(R, A, L)` is **restricted**
when its underlying Lie `R`-module structure satisfies `IsRestrictedLieModule R p L M`. -/
@[nolint unusedArguments]
def LieRinehartModule.IsRestricted (R : Type*) (p : ℕ) (A L M : Type*)
    [CommRing R] [CharP R p] [Fact p.Prime] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R p L]
    [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra R A L]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [LieRingModule L M] [LieModule R L M] [LieRinehartModule A L M]
    [IsRestrictedLieRinehart R p A L] : Prop :=
  IsRestrictedLieModule R p L M

section RestrictedModule

variable {R : Type*} {p : ℕ} {A L M : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
  [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R p L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [LieRingModule L M] [LieModule R L M] [LieRinehartModule A L M]

/-- Definitional equivalence between `LieRinehartModule.IsRestricted` and
`IsRestrictedLieModule`. -/
theorem LieRinehartModule.isRestricted_def [IsRestrictedLieRinehart R p A L] :
    LieRinehartModule.IsRestricted R p A L M ↔ IsRestrictedLieModule R p L M := by rfl

/-- Elementwise characterization of `LieRinehartModule.IsRestricted`. -/
theorem LieRinehartModule.isRestricted_iff [IsRestrictedLieRinehart R p A L] :
    LieRinehartModule.IsRestricted R p A L M ↔
      ∀ (x : L) (m : M),
        ⁅RestrictedLieAlgebra.pOp (R := R) (p := p) x, m⁆ =
          (LieModule.toEnd R L M x ^ p) m :=
  (LieRinehartModule.isRestricted_def (R := R) (p := p) (A := A) (L := L) (M := M)).trans
    IsRestrictedLieModule.isRestrictedLieModule_iff

/-- The base algebra `A` is a restricted Lie–Rinehart module over any restricted Lie–Rinehart
algebra `(R, A, L)`. -/
theorem IsRestrictedLieRinehart.isRestrictedLieRinehartModule_base
    [IsRestrictedLieRinehart R p A L] : LieRinehartModule.IsRestricted R p A L A :=
  IsRestrictedLieRinehart.instIsRestrictedLieModuleBase

/-- **Hochschild compatibility for `A`-scaling**: in a restricted Lie–Rinehart algebra, if a
representation satisfies `toEnd (RestrictedLieAlgebra.pOp x) = toEnd x ^ p`, then the same holds
for `a • x`. -/
theorem LieRinehartModule.toEnd_pMap_smul_compat [IsRestrictedLieRinehart R p A L] (a : A) {x : L}
    (hx : LieModule.toEnd R L M (RestrictedLieAlgebra.pOp (R := R) (p := p) x) =
      LieModule.toEnd R L M x ^ p) :
    LieModule.toEnd R L M (RestrictedLieAlgebra.pOp (R := R) (p := p) (a • x)) =
      LieModule.toEnd R L M (a • x) ^ p := by
  rw [IsRestrictedLieRinehart.pMap_smul_base, map_add, toEnd_smul, toEnd_smul, hx, toEnd_smul_pow]

/-- Additivity compatibility of the restricted representation condition: if
`toEnd (RestrictedLieAlgebra.pOp x) = toEnd x ^ p` and
`toEnd (RestrictedLieAlgebra.pOp y) = toEnd y ^ p`, then
`toEnd (RestrictedLieAlgebra.pOp (x + y)) = toEnd (x + y) ^ p`. -/
theorem LieRinehartModule.toEnd_pMap_add_compat {x y : L}
    (hx : LieModule.toEnd R L M (RestrictedLieAlgebra.pOp (R := R) (p := p) x) =
      LieModule.toEnd R L M x ^ p)
    (hy : LieModule.toEnd R L M (RestrictedLieAlgebra.pOp (R := R) (p := p) y) =
      LieModule.toEnd R L M y ^ p) :
    LieModule.toEnd R L M (RestrictedLieAlgebra.pOp (R := R) (p := p) (x + y)) =
      LieModule.toEnd R L M (x + y) ^ p := by
  change LieModule.toEnd R L M (RestrictedLieAlgebra.pMap (R := R) (p := p) x) =
    LieModule.toEnd R L M x ^ p at hx
  change LieModule.toEnd R L M (RestrictedLieAlgebra.pMap (R := R) (p := p) y) =
    LieModule.toEnd R L M y ^ p at hy
  change LieModule.toEnd R L M (RestrictedLieAlgebra.pMap (R := R) (p := p) (x + y)) =
    LieModule.toEnd R L M (x + y) ^ p
  let _ := LieRing.ofAssociativeRing (A := Module.End R M)
  rw [RestrictedLieAlgebra.pMap_add, map_add, map_add, hx, hy,
    (LieModule.toEnd R L M).map_jacobsonSum, map_add,
    LieAlgebra.add_pow_prime_eq_add_jacobsonSum (R := R) (p := p)]

end RestrictedModule

/-! ### Part 3: Canonical Restricted Lie–Rinehart Instances (`Derivation` and `Trivial`) -/

section CanonicalInstances

/-- For any commutative `R`-algebra `A` over a commutative ring `R` of prime characteristic `p`,
`(A, Derivation R A A)` is a restricted Lie–Rinehart algebra. -/
instance IsRestrictedLieRinehart.instDerivation {R : Type*} {p : ℕ} {A : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [CommRing A] [Algebra R A] :
    IsRestrictedLieRinehart R p A (Derivation R A A) where
  anchor_pMap' D := by simp
  pMap_smul_base' a D := by
    have hcoe : ((a • D : Derivation R A A) : A →ₗ[R] A) = (a • D : A →ₗ[R] A) := rfl
    rw [LieRinehartAlgebra.anchor_derivation, LieRinehartAlgebra.Hom.id_apply, hcoe]
    exact Derivation.pMap_smul_base (R := R) (p := p) a D

namespace RestrictedLieAlgebra

/-- Restricted Lie algebra structure on `LieRinehartAlgebra.Trivial R g` transported from `g`. -/
instance instTrivial {R : Type*} {p : ℕ} {g : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing g] [LieAlgebra R g] [RestrictedLieAlgebra R p g] :
    RestrictedLieAlgebra R p (LieRinehartAlgebra.Trivial R g) where
  pMap u := ⟨pMap (R := R) (p := p) u.toLie⟩
  pMap_smul' r u := LieRinehartAlgebra.Trivial.ext (pMap_smul r u.toLie)
  lie_pMap' u v := by
    apply LieRinehartAlgebra.Trivial.ext
    have hiter : ∀ k : ℕ,
        ((fun z : LieRinehartAlgebra.Trivial R g ↦ ⁅z, v⁆)^[k] u).toLie =
          (fun z : g ↦ ⁅z, v.toLie⁆)^[k] u.toLie := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
    change ⁅u.toLie, pMap (R := R) (p := p) v.toLie⁆ = _
    rw [← LieRinehartAlgebra.Trivial.toLie_def, hiter p, lie_pMap]
  pMap_add' u v := by
    apply LieRinehartAlgebra.Trivial.ext
    have hadd (a b : LieRinehartAlgebra.Trivial R g) :
        (a + b).toLie = a.toLie + b.toLie := rfl
    have hjac : (LieAlgebra.jacobsonSum (LieRinehartAlgebra.Trivial R g) p u v).toLie =
        LieAlgebra.jacobsonSum g p u.toLie v.toLie :=
      ((LieRinehartAlgebra.Trivial.lieEquiv (R := R) (g := g)).symm.toLieHom).map_jacobsonSum
        p u v
    change pMap (R := R) (p := p) (u.toLie + v.toLie) = _
    rw [← LieRinehartAlgebra.Trivial.toLie_def, hadd, hadd, hjac, pMap_add]; rfl

@[simp, grind =] theorem pMap_trivial {R : Type*} {p : ℕ} {g : Type*} [CommRing R] [CharP R p]
    [Fact p.Prime] [LieRing g] [LieAlgebra R g] [RestrictedLieAlgebra R p g]
    (u : LieRinehartAlgebra.Trivial R g) :
    pMap (R := R) (p := p) u = ⟨pMap (R := R) (p := p) u.toLie⟩ := by rfl

end RestrictedLieAlgebra

/-- Canonical restricted Lie equivalence `g ≃ₗ⁅p⁆ LieRinehartAlgebra.Trivial R g`. -/
def LieRinehartAlgebra.Trivial.restrictedLieEquiv (R : Type*) (p : ℕ) (g : Type*)
    [CommRing R] [CharP R p] [Fact p.Prime] [LieRing g] [LieAlgebra R g]
    [RestrictedLieAlgebra R p g] :
    RestrictedLieEquiv R p g (LieRinehartAlgebra.Trivial R g) :=
  RestrictedLieEquiv.ofLieEquiv (LieRinehartAlgebra.Trivial.lieEquiv (R := R) (g := g))
    fun _ ↦ by rfl

@[simp, grind =] theorem LieRinehartAlgebra.Trivial.restrictedLieEquiv_apply {R : Type*} {p : ℕ}
    {g : Type*} [CommRing R] [CharP R p] [Fact p.Prime] [LieRing g] [LieAlgebra R g]
    [RestrictedLieAlgebra R p g] (x : g) :
    restrictedLieEquiv R p g x = ⟨x⟩ := by rfl

/-- Every restricted Lie algebra `g` over `R` equips `(R, LieRinehartAlgebra.Trivial R g)` with
a restricted Lie–Rinehart structure with zero anchor. -/
instance IsRestrictedLieRinehart.instTrivial {R : Type*} {p : ℕ} {g : Type*} [CommRing R]
    [CharP R p] [Fact p.Prime] [LieRing g] [LieAlgebra R g] [RestrictedLieAlgebra R p g] :
    IsRestrictedLieRinehart R p R (LieRinehartAlgebra.Trivial R g) where
  anchor_pMap' u := by
    change LieRinehartAlgebra.anchor R R (LieRinehartAlgebra.Trivial R g)
        (RestrictedLieAlgebra.pMap (R := R) (p := p) u) =
      RestrictedLieAlgebra.pMap (R := R) (p := p)
        (LieRinehartAlgebra.anchor R R (LieRinehartAlgebra.Trivial R g) u)
    rw [LieRinehartAlgebra.anchor_trivial_eq_zero, LieRinehartAlgebra.anchor_trivial_eq_zero,
      RestrictedLieAlgebra.pMap_zero]
  pMap_smul_base' r u := by
    have hp0 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.Prime.one_lt Fact.out)
    change RestrictedLieAlgebra.pMap (R := R) (p := p) (r • u) =
      r ^ p • RestrictedLieAlgebra.pMap (R := R) (p := p) u +
        (((LieRinehartAlgebra.anchor R R (LieRinehartAlgebra.Trivial R g) (r • u) : R →ₗ[R] R) ^
          (p - 1)) r) • u
    rw [RestrictedLieAlgebra.pMap_smul, LieRinehartAlgebra.anchor_trivial_eq_zero,
      show ((0 : Derivation R R R) : R →ₗ[R] R) = 0 from rfl, zero_pow hp0,
      LinearMap.zero_apply, zero_smul, add_zero]

end CanonicalInstances

/-! ### Part 4: Adjoint Hochschild Identity and Centerless Basis Criterion -/

section AdjointHochschild

private lemma pow_sub_pow_eq_sum_telescoping {S : Type*} [Ring S] (T K : S) :
    ∀ n : ℕ, (T + K) ^ n - T ^ n = ∑ j ∈ Finset.range n, T ^ j * K * (T + K) ^ (n - 1 - j)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit : ∑ j ∈ Finset.range n, T ^ j * K * (T + K) ^ (n - j) =
        (∑ j ∈ Finset.range n, T ^ j * K * (T + K) ^ (n - 1 - j)) * (T + K) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [mul_assoc (T ^ j * K), ← pow_succ, show n - 1 - j + 1 = n - j by omega]
    rw [hsplit, ← pow_sub_pow_eq_sum_telescoping T K n, sub_mul, pow_succ (T + K), pow_succ T,
      mul_add, mul_add (T ^ n)]
    abel_nf

private lemma commute_mulLeft_sub_mulRight_sum {R : Type*} {p : ℕ} {B : Type*}
    [CommRing R] [CharP R p] [Fact p.Prime] [Ring B] [Algebra R B] [Nontrivial B] (δ : B) :
    ∑ j ∈ Finset.range p,
        LinearMap.mulLeft R δ ^ j * (LinearMap.mulLeft R δ - LinearMap.mulRight R δ) ^
          (p - 1 - j) =
      LinearMap.mulRight R δ ^ (p - 1) := by
  have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (algebraMap R B), CharP.cast_eq_zero, map_zero])
  have : ExpChar B p := ExpChar.prime Fact.out
  have : ExpChar (Module.End R B) p := expChar_of_injective_ringHom
    (f := (Algebra.lmul R B : B →ₐ[R] Module.End R B).toRingHom) Algebra.lmul_injective p
  have hcomm : Commute (LinearMap.mulLeft R δ : Module.End R B)
      (LinearMap.mulLeft R δ - LinearMap.mulRight R δ) :=
    (Commute.refl _).sub_right (LinearMap.commute_mulLeft_right δ δ)
  simpa only [sub_sub_cancel] using
    (ExpChar.commute_sub_pow_expChar_sub_one (R := Module.End R B) p hcomm).symm

private lemma smul_ad_pow_smul_self {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
    [LieRinehartAlgebra R A L] (a : A) (x : L) :
    ∀ (j : ℕ) (b : A),
      ((LieRinehartModule.smulEnd R A L a * LieAlgebra.ad R L x) ^ j) (b • x) =
        (((LieRinehartAlgebra.anchor R A L (a • x) : A →ₗ[R] A) ^ j) b) • x
  | 0, _ => by simp
  | j + 1, b => by
    rw [pow_succ', _root_.mul_apply_eq_comp, smul_ad_pow_smul_self a x j b,
      _root_.mul_apply_eq_comp, LieRinehartModule.smulEnd_apply, LieAlgebra.ad_apply,
      LieRinehartRing.leibniz_smul_right, lie_self, smul_zero, zero_add, smul_smul, pow_succ',
      _root_.mul_apply_eq_comp]
    rw [← LieRinehartAlgebra.anchor_apply (R := R), ← smul_eq_mul]
    change ((a • LieRinehartAlgebra.anchor R A L x : Derivation R A A) _) • x = _
    rw [(LieRinehartAlgebra.anchor R A L).map_smul_apply]
    rfl

private lemma anchor_ad_pow {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
    [LieRinehartAlgebra R A L] (u w : L) :
    let _ := LieRing.ofAssociativeRing (A := Module.End R A)
    ∀ k : ℕ,
      (LieRinehartAlgebra.anchor R A L ((LieAlgebra.ad R L u ^ k) w) : A →ₗ[R] A) =
        ((LieAlgebra.ad R (Module.End R A)
          (LieRinehartAlgebra.anchor R A L u : A →ₗ[R] A)) ^ k)
          (LieRinehartAlgebra.anchor R A L w : A →ₗ[R] A)
  | 0 => by simp
  | k + 1 => by
    let _ := LieRing.ofAssociativeRing (A := Module.End R A)
    rw [pow_succ', _root_.mul_apply_eq_comp, pow_succ', _root_.mul_apply_eq_comp,
      LieAlgebra.ad_apply, LieAlgebra.ad_apply]
    have hlie : (LieRinehartAlgebra.anchor R A L
          ⁅u, (LieAlgebra.ad R L u ^ k) w⁆ : A →ₗ[R] A) =
        ⁅(LieRinehartAlgebra.anchor R A L u : A →ₗ[R] A),
          (LieRinehartAlgebra.anchor R A L ((LieAlgebra.ad R L u ^ k) w) : A →ₗ[R] A)⁆ := by
      ext c
      simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, Derivation.coeFn_coe,
        LieRinehartAlgebra.anchor_apply]
      rw [leibniz_lie]; abel
    rw [hlie, anchor_ad_pow u w k]

section FreeAnchor

variable {R : Type*} {p : ℕ} {A L : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
  [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- **Adjoint Hochschild identity on `L`**: in any Lie–Rinehart algebra `(R, A, L)` of prime
characteristic `p`, if `y : L` satisfies `ad y = ad x ^ p`, then
`ad (a ^ p • y + (((anchor (a • x)) ^ (p - 1)) a) • x) = ad (a • x) ^ p` for every `a : A`. -/
theorem LieRinehartRing.ad_smul_pow (a : A) {x y : L}
    (hy_ad : LieAlgebra.ad R L y = LieAlgebra.ad R L x ^ p) :
    LieAlgebra.ad R L
        (a ^ p • y +
          (((LieRinehartAlgebra.anchor R A L (a • x) : A →ₗ[R] A) ^ (p - 1)) a) • x) =
      LieAlgebra.ad R L (a • x) ^ p := by
  have hp : Nat.Prime p := Fact.out
  let δa : A →ₗ[R] A := (LieRinehartAlgebra.anchor R A L (a • x) : A →ₗ[R] A)
  let c : A := (δa ^ (p - 1)) a
  let T : Module.End R L := LieRinehartModule.smulEnd R A L a * LieAlgebra.ad R L x
  let K : Module.End R L :=
    { toFun w := -(⁅w, a⁆ • x)
      map_add' w₁ w₂ := by rw [add_lie, add_smul, neg_add]
      map_smul' r w := by simp [smul_lie, smul_neg, smul_assoc] }
  have hS : LieAlgebra.ad R L (a • x) = T + K := by
    ext w; change ⁅a • x, w⁆ = a • ⁅x, w⁆ + -(⁅w, a⁆ • x)
    rw [LieRinehartRing.smul_lie_left, sub_eq_add_neg]
  have hTp : T ^ p = LieRinehartModule.smulEnd R A L (a ^ p) * LieAlgebra.ad R L x ^ p +
      LieRinehartModule.smulEnd R A L c * LieAlgebra.ad R L x := by
    have hanchor : (a • LieRinehartAlgebra.anchor R A L x : Derivation R A A) =
        LieRinehartAlgebra.anchor R A L (a • x) :=
      ((LieRinehartAlgebra.anchor R A L).map_smul_apply a x).symm
    have hmod := Module.End.smulEnd_mul_pow_prime (R := R) (p := p)
      (LieRinehartAlgebra.anchor R A L x) (LieAlgebra.ad R L x)
      (fun b w ↦ by simp only [LieAlgebra.ad_apply, LieRinehartAlgebra.anchor_apply,
        LieRinehartRing.leibniz_smul_right, add_comm]) a
    rwa [hanchor] at hmod
  ext w
  have hap : ⁅w, a ^ p⁆ = 0 := by
    rcases subsingleton_or_nontrivial A with _ | _
    · exact Subsingleton.elim _ _
    · have : CharP A p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
        rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero, map_zero])
      have : ExpChar A p := ExpChar.prime hp
      exact (LieRinehartAlgebra.anchor R A L w).map_pow_expChar_eq_zero p hp.one_lt a
  have htel : (LieAlgebra.ad R L (a • x) ^ p) w = (T ^ p) w +
      ∑ j ∈ Finset.range p, (T ^ j * K * (LieAlgebra.ad R L (a • x) ^ (p - 1 - j))) w := by
    have hsub := congrArg (fun f : Module.End R L ↦ f w) (pow_sub_pow_eq_sum_telescoping T K p)
    rw [← hS] at hsub; simp only [LinearMap.sub_apply, LinearMap.sum_apply] at hsub
    exact eq_add_of_sub_eq' hsub
  have hsum : (∑ j ∈ Finset.range p,
        (T ^ j * K * (LieAlgebra.ad R L (a • x) ^ (p - 1 - j))) w) = -(⁅w, c⁆ • x) := by
    rcases subsingleton_or_nontrivial A with _ | _
    · have hc0 : c = 0 := Subsingleton.elim _ _
      have hterm : ∀ j ∈ Finset.range p,
          (T ^ j * K * (LieAlgebra.ad R L (a • x) ^ (p - 1 - j))) w = 0 := fun j _ ↦ by
        change (T ^ j) (-(⁅(LieAlgebra.ad R L (a • x) ^ (p - 1 - j)) w, a⁆ • x)) = 0
        rw [show ⁅(LieAlgebra.ad R L (a • x) ^ (p - 1 - j)) w, a⁆ = 0 from Subsingleton.elim _ _,
          zero_smul, neg_zero, map_zero]
      rw [Finset.sum_eq_zero hterm, hc0, lie_zero, zero_smul, neg_zero]
    · let _ := LieRing.ofAssociativeRing (A := Module.End R A)
      have had_sub : LieAlgebra.ad R (Module.End R A) δa =
          LinearMap.mulLeft R δa - LinearMap.mulRight R δa := by ext E b; simp [Ring.lie_def]
      have hcoef : ∀ j ∈ Finset.range p,
          (T ^ j * K * (LieAlgebra.ad R L (a • x) ^ (p - 1 - j))) w =
            (-(((LinearMap.mulLeft R δa ^ j *
              (LinearMap.mulLeft R δa - LinearMap.mulRight R δa) ^ (p - 1 - j))
                (LieRinehartAlgebra.anchor R A L w : A →ₗ[R] A)) a)) • x := fun j _ ↦ by
        change (T ^ j) (-((⁅(LieAlgebra.ad R L (a • x) ^ (p - 1 - j)) w, a⁆) • x)) = _
        rw [map_neg, smul_ad_pow_smul_self a x j, ← neg_smul]; congr 2
        have hanc_eq : ⁅(LieAlgebra.ad R L (a • x) ^ (p - 1 - j)) w, a⁆ =
            (LieRinehartAlgebra.anchor R A L
              ((LieAlgebra.ad R L (a • x) ^ (p - 1 - j)) w) : A →ₗ[R] A) a := rfl
        rw [hanc_eq, anchor_ad_pow (a • x) w (p - 1 - j), had_sub, _root_.mul_apply_eq_comp,
          LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]; rfl
      rw [Finset.sum_congr rfl hcoef, ← Finset.sum_smul, Finset.sum_neg_distrib, neg_smul]
      congr 2
      have hcomm := congrArg (fun Φ : Module.End R (Module.End R A) ↦
          Φ (LieRinehartAlgebra.anchor R A L w : A →ₗ[R] A) a)
        (commute_mulLeft_sub_mulRight_sum (R := R) (p := p) δa)
      change _ = (LieRinehartAlgebra.anchor R A L w : A →ₗ[R] A) ((δa ^ (p - 1)) a)
      simpa only [LinearMap.sum_apply, LinearMap.pow_mulRight, LinearMap.mulRight_apply,
        _root_.mul_apply_eq_comp] using hcomm
  rw [LieAlgebra.ad_apply, add_lie, LieRinehartRing.smul_lie_left,
    LieRinehartRing.smul_lie_left, hap, zero_smul, sub_zero,
    ← @LieAlgebra.ad_apply R L _ _ _ y w, hy_ad, htel, hTp, hsum]
  dsimp only [c, δa]
  simp only [LinearMap.add_apply, _root_.mul_apply_eq_comp, LieRinehartModule.smulEnd_apply,
    LieAlgebra.ad_apply]
  abel

private lemma ad_pow_smul_eq_sum (x u : L) (a : A) :
    ∀ k : ℕ, (LieAlgebra.ad R L x ^ k) (a • u) =
      ∑ ij ∈ Finset.antidiagonal k,
        k.choose ij.1 • ((((LieRinehartAlgebra.anchor R A L x : A →ₗ[R] A) ^ ij.1) a) •
          (LieAlgebra.ad R L x ^ ij.2) u)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (M := L)
      (fun i j ↦ (((LieRinehartAlgebra.anchor R A L x : A →ₗ[R] A) ^ i) a) •
        (LieAlgebra.ad R L x ^ j) u) k,
      pow_succ', _root_.mul_apply_eq_comp, ad_pow_smul_eq_sum x u a k, map_sum]
    simp only [map_nsmul, LieAlgebra.ad_apply, LieRinehartRing.leibniz_smul_right, nsmul_add,
      Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [pow_succ', _root_.mul_apply_eq_comp, LieAlgebra.ad_apply]
    · refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [k.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hij).symm, pow_succ',
        _root_.mul_apply_eq_comp, Derivation.coeFn_coe, LieRinehartAlgebra.anchor_apply]

private lemma ad_pow_prime_smul (x u : L) (a : A) :
    (LieAlgebra.ad R L x ^ p) (a • u) =
      a • (LieAlgebra.ad R L x ^ p) u +
        (((LieRinehartAlgebra.anchor R A L x : A →ₗ[R] A) ^ p) a) • u := by
  have hp : Nat.Prime p := Fact.out
  rw [ad_pow_smul_eq_sum x u a p]
  have hsub : ({(0, p), (p, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal p := by
    intro ij hij; simp only [Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with rfl | rfl <;> simp
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (fun h ↦ hp.ne_zero (Prod.ext_iff.mp h).1.symm)]; simp
  · intro ij hij hnot
    have hij_sum := Finset.mem_antidiagonal.mp hij
    have hdvd : p ∣ p.choose ij.1 := by
      simpa only [pow_one] using Nat.Prime.dvd_choose_pow hp (n := 1)
        (fun h0 ↦ hnot (by simp [Prod.ext_iff, h0, show ij.2 = p by omega]))
        (fun hp1 ↦ hnot (by
          rw [pow_one] at hp1
          simp [Prod.ext_iff, hp1, show ij.2 = 0 by omega]))
    have hcast : ((p.choose ij.1 : ℕ) : R) = 0 := (CharP.cast_eq_zero_iff R p _).mpr hdvd
    rw [← Nat.cast_smul_eq_nsmul R, hcast, zero_smul]

/-- If there exists `u : L` with injective `A`-scalar map `· • u : A → L`, then any pair
`x, y : L` satisfying `ad y = ad x ^ p` automatically satisfies `anchor y = pMap (anchor x)`. -/
theorem LieRinehartAlgebra.anchor_eq_pMap_of_ad_eq_pow_of_smul_injective
    (u : L) (hu : Function.Injective (· • u : A → L))
    {x y : L} (had : LieAlgebra.ad R L y = LieAlgebra.ad R L x ^ p) :
    LieRinehartAlgebra.anchor R A L y =
      RestrictedLieAlgebra.pOp (R := R) (p := p) (LieRinehartAlgebra.anchor R A L x) := by
  ext a
  have h1 := congrArg (fun f : Module.End R L ↦ f (a • u)) had
  simp only [LieAlgebra.ad_apply, LieRinehartRing.leibniz_smul_right,
    ad_pow_prime_smul x u a] at h1
  have h2 : a • ⁅y, u⁆ = a • (LieAlgebra.ad R L x ^ p) u := by rw [← LieAlgebra.ad_apply R, had]
  rw [h2] at h1
  have ha := hu (add_left_cancel h1)
  change _ = (RestrictedLieAlgebra.pMap (R := R) (p := p) (LieRinehartAlgebra.anchor R A L x)) a
  rw [LieRinehartAlgebra.anchor_apply, RestrictedLieAlgebra.pMap_derivation_apply,
    ← Derivation.coeFn_coe (LieRinehartAlgebra.anchor R A L x),
    ← _root_.pow_apply_eq_iterate (LieRinehartAlgebra.anchor R A L x : A →ₗ[R] A) p a]
  exact ha

/-- If `L` admits an `A`-basis `b : Module.Basis ι A L`, then `ad y = ad x ^ p` automatically
implies `anchor y = pMap (anchor x)`. -/
theorem LieRinehartAlgebra.anchor_eq_pMap_of_ad_eq_pow_of_basis {ι : Type*}
    (b : Module.Basis ι A L) {x y : L} (had : LieAlgebra.ad R L y = LieAlgebra.ad R L x ^ p) :
    LieRinehartAlgebra.anchor R A L y =
      RestrictedLieAlgebra.pOp (R := R) (p := p) (LieRinehartAlgebra.anchor R A L x) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have : Subsingleton L := b.repr.toEquiv.subsingleton
    change _ = RestrictedLieAlgebra.pMap (R := R) (p := p) (LieRinehartAlgebra.anchor R A L x)
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0, map_zero, RestrictedLieAlgebra.pMap_zero]
  · refine LieRinehartAlgebra.anchor_eq_pMap_of_ad_eq_pow_of_smul_injective (b i)
      (fun a₁ a₂ h ↦ ?_) had
    simpa only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] using congrArg (fun v : L ↦ b.repr v i) h

/-- Specialization of `LieRinehartAlgebra.anchor_eq_pMap_of_ad_eq_pow_of_basis` to
`[Module.Free A L]`. -/
theorem LieRinehartAlgebra.anchor_eq_pMap_of_ad_eq_pow_of_free [Module.Free A L] {x y : L}
    (had : LieAlgebra.ad R L y = LieAlgebra.ad R L x ^ p) :
    LieRinehartAlgebra.anchor R A L y =
      RestrictedLieAlgebra.pOp (R := R) (p := p) (LieRinehartAlgebra.anchor R A L x) :=
  anchor_eq_pMap_of_ad_eq_pow_of_basis (Module.Free.chooseBasis A L) had

namespace IsRestrictedLieRinehart

/-- Centerless criterion: if `LieAlgebra.ad R L` is injective and the anchor commutes with `pMap`,
then `L` is a restricted Lie–Rinehart algebra. -/
theorem of_ad_injective [RestrictedLieAlgebra R p L]
    (hinj : Function.Injective (LieAlgebra.ad R L))
    (hanchor : ∀ x : L,
      LieRinehartAlgebra.anchor R A L (RestrictedLieAlgebra.pOp (R := R) (p := p) x) =
        RestrictedLieAlgebra.pOp (R := R) (p := p) (LieRinehartAlgebra.anchor R A L x)) :
    IsRestrictedLieRinehart R p A L where
  anchor_pMap' := hanchor
  pMap_smul_base' a x := hinj <| by
    rw [RestrictedLieAlgebra.ad_pMap,
      ← LieRinehartRing.ad_smul_pow a (RestrictedLieAlgebra.ad_pMap x)]

/-- Free-base centerless criterion: if `[RestrictedLieAlgebra R p L]`, `[Module.Free A L]`, and
`LieAlgebra.ad R L` is injective, then `IsRestrictedLieRinehart R p A L` holds automatically. -/
theorem of_ad_injective_of_free [RestrictedLieAlgebra R p L] [Module.Free A L]
    (hinj : Function.Injective (LieAlgebra.ad R L)) : IsRestrictedLieRinehart R p A L :=
  of_ad_injective hinj fun x ↦
    LieRinehartAlgebra.anchor_eq_pMap_of_ad_eq_pow_of_free (RestrictedLieAlgebra.ad_pMap x)

/-- **Centerless Jacobson theorem for restricted Lie–Rinehart algebras**: if `LieAlgebra.ad R L`
is injective, `b : Module.Basis ι A L` is an `A`-basis of `L`, and `y : ι → L` satisfies
`ad (y i) = ad (b i) ^ p` for all `i`, then there exists a unique `RestrictedLieAlgebra R p L`
structure extending `y` to a restricted Lie–Rinehart algebra `(R, A, L)` with `pMap (b i) = y i`. -/
theorem existsUnique_of_basis_of_ad_injective {ι : Type*}
    (hinj : Function.Injective (LieAlgebra.ad R L)) (b : Module.Basis ι A L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) :
    ∃! r : RestrictedLieAlgebra R p L,
      (@IsRestrictedLieRinehart R p A L _ _ _ _ _ _ _ r _ _ _ _) ∧
        ∀ i : ι, @RestrictedLieAlgebra.pMap R p L _ _ _ _ _ r (b i) = y i := by
  classical
  have hex : ∀ x : L, ∃ z : L, LieAlgebra.ad R L z = LieAlgebra.ad R L x ^ p := fun x ↦ by
    obtain ⟨c, rfl⟩ : ∃ c : ι →₀ A, b.repr.symm c = x := ⟨b.repr x, b.repr.symm_apply_apply x⟩
    induction c using Finsupp.induction with
    | zero => exact ⟨0, by simp [zero_pow (Nat.Prime.ne_zero Fact.out)]⟩
    | single_add i a c _ _ ih =>
      rw [map_add, Module.Basis.repr_symm_single]
      obtain ⟨z₂, hz₂⟩ := ih
      let z₁ : L := a ^ p • y i +
        (((LieRinehartAlgebra.anchor R A L (a • b i) : A →ₗ[R] A) ^ (p - 1)) a) • b i
      have hz₁ : LieAlgebra.ad R L z₁ = LieAlgebra.ad R L (a • b i) ^ p :=
        LieRinehartRing.ad_smul_pow a (hy i)
      refine ⟨z₁ + z₂ + LieAlgebra.jacobsonSum L p (a • b i) (b.repr.symm c), ?_⟩
      let _ := LieRing.ofAssociativeRing (A := Module.End R L)
      rw [map_add, map_add, hz₁, hz₂, (LieAlgebra.ad R L).map_jacobsonSum, map_add,
        LieAlgebra.add_pow_prime_eq_add_jacobsonSum (R := R) (p := p)]
  let f : L → L := fun x ↦ Classical.choose (hex x)
  have hf_ad : ∀ x : L, LieAlgebra.ad R L (f x) = LieAlgebra.ad R L x ^ p :=
    fun x ↦ Classical.choose_spec (hex x)
  have hf_lie : ∀ w x : L, ⁅w, f x⁆ = (fun z ↦ ⁅z, x⁆)^[p] w := fun w x ↦ by
    rw [← lie_skew w (f x), ← LieAlgebra.ad_apply R, hf_ad x]
    have hiter : ∀ m : ℕ, (fun z ↦ ⁅z, x⁆)^[m] w = (-1 : R) ^ m • (LieAlgebra.ad R L x ^ m) w :=
      fun m ↦ by induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, smul_lie, ← lie_skew _ x,
          ← LieAlgebra.ad_apply (R := R), pow_succ' (LieAlgebra.ad R L x), _root_.mul_apply_eq_comp,
          pow_succ (-1 : R), mul_comm ((-1 : R) ^ m),
          ← neg_one_smul R ((LieAlgebra.ad R L x) ((LieAlgebra.ad R L x ^ m) w)),
          smul_comm ((-1 : R) ^ m), smul_smul]
    rw [hiter p]
    rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
    · rw [neg_one_sq, one_smul]
      exact (eq_neg_of_add_eq_zero_left (by
        rw [← two_smul R, CharTwo.two_eq_zero, zero_smul])).symm
    · rw [Odd.neg_one_pow hodd, neg_one_smul]
  let r : RestrictedLieAlgebra R p L := RestrictedLieAlgebra.ofCenterless R p L hinj f hf_lie
  have hr_anchor : ∀ x : L,
      LieRinehartAlgebra.anchor R A L (@RestrictedLieAlgebra.pOp R p L _ _ _ _ _ r x) =
        RestrictedLieAlgebra.pOp (R := R) (p := p) (LieRinehartAlgebra.anchor R A L x) :=
    fun x ↦ LieRinehartAlgebra.anchor_eq_pMap_of_ad_eq_pow_of_basis b (hf_ad x)
  have hr_rlr : @IsRestrictedLieRinehart R p A L _ _ _ _ _ _ _ r _ _ _ _ := by
    let _ := r; exact of_ad_injective hinj hr_anchor
  refine ⟨r, ⟨hr_rlr, fun i ↦ hinj ((hf_ad (b i)).trans (hy i).symm)⟩, fun r' ⟨_, hr'⟩ ↦ ?_⟩
  have hp_eq : @RestrictedLieAlgebra.pMap R p L _ _ _ _ _ r' = f := funext fun x ↦ hinj <| by
    rw [@RestrictedLieAlgebra.ad_pMap R p L _ _ _ _ _ r', hf_ad]
  cases r' with | mk pMap' _ _ _ => dsimp only at hp_eq; subst hp_eq; rfl

end IsRestrictedLieRinehart

end FreeAnchor

end AdjointHochschild

/-! ### Part 5: Non-Vacuity and Separation Witnesses -/

namespace IsRestrictedLieRinehart

/-- Non-vacuity witness for `IsRestrictedLieRinehart.instDerivation` on `Polynomial (ZMod p)`:
`pMap (X • derivative') = eulerDerivation (ZMod p) ≠ 0`, whereas `X ^ p • pMap derivative' = 0`. -/
theorem derivation_hochschild_polynomial_zmod_witness (p : ℕ) [Fact p.Prime] :
    IsRestrictedLieRinehart (ZMod p) p (Polynomial (ZMod p))
        (Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p))) ∧
      RestrictedLieAlgebra.pOp (R := ZMod p) (p := p)
          ((Polynomial.X : Polynomial (ZMod p)) •
            (Polynomial.derivative' :
              Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p)))) =
        Polynomial.eulerDerivation (ZMod p) ∧
      (Polynomial.X : Polynomial (ZMod p)) ^ p •
          RestrictedLieAlgebra.pOp (R := ZMod p) (p := p)
            (Polynomial.derivative' :
              Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p))) = 0 ∧
      Polynomial.eulerDerivation (ZMod p) ≠ 0 := by
  refine ⟨inferInstance, ?_, ?_, Polynomial.eulerDerivation_zmod_ne_zero p⟩
  · change RestrictedLieAlgebra.pMap (R := ZMod p) (p := p)
        ((Polynomial.X : Polynomial (ZMod p)) •
          (Polynomial.derivative' :
            Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p)))) =
      Polynomial.eulerDerivation (ZMod p)
    rw [← Polynomial.eulerDerivation_def, RestrictedLieAlgebra.pMap_derivation_eq_powExpChar,
      Polynomial.powExpChar_eulerDerivation_zmod]
  · change (Polynomial.X : Polynomial (ZMod p)) ^ p •
        RestrictedLieAlgebra.pMap (R := ZMod p) (p := p)
          (Polynomial.derivative' :
            Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p))) = 0
    rw [RestrictedLieAlgebra.pMap_derivation_eq_powExpChar, Polynomial.powExpChar_derivative'_zmod,
      smul_zero]

/-- Non-vacuity witness for `IsRestrictedLieRinehart.instTrivial` over `ZMod p`. -/
theorem trivial_zmod_witness (p : ℕ) [Fact p.Prime] :
    IsRestrictedLieRinehart (ZMod p) p (ZMod p)
        (LieRinehartAlgebra.Trivial (ZMod p)
          (Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p)))) ∧
      ∃ u : LieRinehartAlgebra.Trivial (ZMod p)
          (Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p))),
        u ≠ 0 ∧ RestrictedLieAlgebra.pOp (R := ZMod p) (p := p) u = u ∧
          LieRinehartAlgebra.anchor (ZMod p) (ZMod p)
            (LieRinehartAlgebra.Trivial (ZMod p)
              (Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p)))) u = 0 := by
  refine ⟨inferInstance, ⟨Polynomial.eulerDerivation (ZMod p)⟩,
    fun h ↦ Polynomial.eulerDerivation_zmod_ne_zero p (congrArg LieRinehartAlgebra.Trivial.toLie h),
    ?_, LieRinehartAlgebra.anchor_trivial_eq_zero _⟩
  apply LieRinehartAlgebra.Trivial.ext
  change (RestrictedLieAlgebra.pMap (R := ZMod p) (p := p)
    (⟨Polynomial.eulerDerivation (ZMod p)⟩ :
      LieRinehartAlgebra.Trivial (ZMod p)
        (Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p))))).toLie =
    Polynomial.eulerDerivation (ZMod p)
  rw [RestrictedLieAlgebra.pMap_trivial]
  change RestrictedLieAlgebra.pMap (R := ZMod p) (p := p)
    (Polynomial.eulerDerivation (ZMod p)) = Polynomial.eulerDerivation (ZMod p)
  rw [RestrictedLieAlgebra.pMap_derivation_eq_powExpChar,
    Polynomial.powExpChar_eulerDerivation_zmod]

private lemma zmod_pow_prime (p : ℕ) [Fact p.Prime] (c : ZMod p) : c ^ p = c := by
  have hp : Nat.Prime p := Fact.out
  have hnat : ∀ n : ℕ, ((n : ZMod p) ^ p) = (n : ZMod p) := fun n ↦ by
    induction n with
    | zero => simp [zero_pow hp.ne_zero]
    | succ n ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]
  simpa only [ZMod.natCast_zmod_val] using hnat c.val

/-- Separation witness: on `LieRinehartAlgebra.Action (Polynomial (ZMod p)) 0`, there exists a
`RestrictedLieAlgebra` structure satisfying `anchor_pMap` that fails Hochschild's condition
`pMap_smul_base` and hence fails `IsRestrictedLieRinehart`. -/
theorem exists_not_isRestrictedLieRinehart_hochschild_zmod (p : ℕ) [Fact p.Prime] :
    let _ := LieRing.ofAssociativeRing (A := ZMod p)
    let α : ZMod p →ₗ⁅ZMod p⁆
        Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p)) := 0
    ∃ r : RestrictedLieAlgebra (ZMod p) p (LieRinehartAlgebra.Action (Polynomial (ZMod p)) α),
      (∀ x : LieRinehartAlgebra.Action (Polynomial (ZMod p)) α,
        LieRinehartAlgebra.anchor (ZMod p) (Polynomial (ZMod p))
            (LieRinehartAlgebra.Action (Polynomial (ZMod p)) α)
            (@RestrictedLieAlgebra.pMap (ZMod p) p _ _ _ _ _ _ r x) =
          RestrictedLieAlgebra.pOp (R := ZMod p) (p := p)
            (LieRinehartAlgebra.anchor (ZMod p) (Polynomial (ZMod p))
              (LieRinehartAlgebra.Action (Polynomial (ZMod p)) α) x)) ∧
        ¬ @IsRestrictedLieRinehart (ZMod p) p (Polynomial (ZMod p))
            (LieRinehartAlgebra.Action (Polynomial (ZMod p)) α) _ _ _ _ _ _ _ r _ _ _ _ := by
  intro _ α
  let L := LieRinehartAlgebra.Action (Polynomial (ZMod p)) α
  have habel : IsLieAbelian L := ⟨fun u v ↦ by
    induction u using LieRinehartAlgebra.Action.induction_on with
    | add u₁ u₂ ih₁ ih₂ => rw [add_lie, ih₁, ih₂, add_zero]
    | tmul_mem a x =>
      induction v using LieRinehartAlgebra.Action.induction_on with
      | add v₁ v₂ ih₁ ih₂ => rw [lie_add, ih₁, ih₂, add_zero]
      | tmul_mem b y =>
        have hxy : ⁅x, y⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]
        rw [LieRinehartAlgebra.Action.lie_tmul, hxy]; dsimp [α]; simp⟩
  let e : L ≃ₗ[ZMod p] Polynomial (ZMod p) :=
    (LieRinehartAlgebra.Action.ofTensorLinearEquiv (α := α)).symm.trans
      (TensorProduct.rid (ZMod p) (Polynomial (ZMod p)))
  let fLin : L →ₗ[ZMod p] L :=
    { toFun u := e.symm (Polynomial.C ((e u).coeff 0))
      map_add' _ _ := by simp only [map_add, Polynomial.coeff_add]
      map_smul' c u := by
        simp only [map_smul, AddMonoidAlgebra.coeff_smul_apply, RingHom.id_apply,
          ← Polynomial.smul_C] }
  let r : RestrictedLieAlgebra (ZMod p) p L :=
    RestrictedLieAlgebra.ofSemilinear (ZMod p) p L fLin (fun u v ↦ fLin.map_add u v)
      (fun c u ↦ by rw [fLin.map_smul, zmod_pow_prime p c])
  have hanc : ∀ u : L, LieRinehartAlgebra.anchor (ZMod p) (Polynomial (ZMod p)) L u = 0 := by
    intro u; apply Derivation.ext; intro a; change ⁅u, a⁆ = 0
    induction u using LieRinehartAlgebra.Action.induction_on with
    | tmul_mem _ _ => rw [LieRinehartAlgebra.Action.lie_apply_tmul]; dsimp [α]; simp
    | add _ _ ih₁ ih₂ => rw [add_lie, ih₁, ih₂, add_zero]
  refine ⟨r, fun u ↦ ?_, fun hrlr ↦ ?_⟩
  · rw [hanc, hanc]; exact (RestrictedLieAlgebra.pMap_zero (R := ZMod p) (p := p)).symm
  · have hsmul := @IsRestrictedLieRinehart.pMap_smul_base (ZMod p) p (Polynomial (ZMod p)) L
      _ _ _ _ _ _ _ r _ _ _ _ hrlr Polynomial.X (LieRinehartAlgebra.Action.tmul 1 (1 : ZMod p))
    have hancX : ((LieRinehartAlgebra.anchor (ZMod p) (Polynomial (ZMod p)) L
          ((Polynomial.X : Polynomial (ZMod p)) •
            LieRinehartAlgebra.Action.tmul (α := α) 1 (1 : ZMod p)) :
              Polynomial (ZMod p) →ₗ[ZMod p] Polynomial (ZMod p)) ^ (p - 1)) Polynomial.X = 0 := by
      rw [hanc, show ((0 : Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p))) :
          Polynomial (ZMod p) →ₗ[ZMod p] Polynomial (ZMod p)) = 0 from rfl,
        zero_pow (Nat.sub_ne_zero_of_lt (Nat.Prime.one_lt Fact.out)), LinearMap.zero_apply]
    rw [hancX, zero_smul, add_zero] at hsmul
    have he_tmul : ∀ a : Polynomial (ZMod p),
        e (LieRinehartAlgebra.Action.tmul (α := α) a (1 : ZMod p)) = a := fun a ↦ by
      change (TensorProduct.rid (ZMod p) (Polynomial (ZMod p)))
        ((LieRinehartAlgebra.Action.ofTensorLinearEquiv (α := α)).symm
          (LieRinehartAlgebra.Action.tmul (α := α) a (1 : ZMod p))) = a
      rw [LieRinehartAlgebra.Action.ofTensorLinearEquiv_symm_apply,
        LieRinehartAlgebra.Action.toTensor_tmul, TensorProduct.rid_tmul, one_smul]
    have he1 : e (LieRinehartAlgebra.Action.tmul (α := α) 1 (1 : ZMod p)) = 1 := he_tmul 1
    have heX : e ((Polynomial.X : Polynomial (ZMod p)) •
        LieRinehartAlgebra.Action.tmul (α := α) 1 (1 : ZMod p)) = Polynomial.X := by
      rw [LieRinehartAlgebra.Action.smul_tmul, mul_one]; exact he_tmul _
    have hp1 : @RestrictedLieAlgebra.pMap (ZMod p) p L _ _ _ _ _ r
        (LieRinehartAlgebra.Action.tmul (α := α) 1 (1 : ZMod p)) =
        LieRinehartAlgebra.Action.tmul (α := α) 1 (1 : ZMod p) := by
      apply e.injective; change e (e.symm (Polynomial.C ((e _).coeff 0))) = _
      rw [e.apply_symm_apply, he1, AddMonoidAlgebra.coeff_one_zero, Polynomial.C_1]
    have hlhs : e (@RestrictedLieAlgebra.pMap (ZMod p) p L _ _ _ _ _ r
        ((Polynomial.X : Polynomial (ZMod p)) • LieRinehartAlgebra.Action.tmul 1 (1 : ZMod p))) =
        0 := by
      change e (e.symm (Polynomial.C ((e _).coeff 0))) = 0
      rw [e.apply_symm_apply, heX, Polynomial.coeff_X_zero, map_zero]
    have hrhs : e ((Polynomial.X : Polynomial (ZMod p)) ^ p •
        @RestrictedLieAlgebra.pMap (ZMod p) p L _ _ _ _ _ r
          (LieRinehartAlgebra.Action.tmul 1 (1 : ZMod p))) = Polynomial.X ^ p := by
      rw [hp1, LieRinehartAlgebra.Action.smul_tmul, mul_one]; exact he_tmul _
    have hX := (congrArg e hsmul).symm.trans hlhs
    rw [hrhs] at hX
    have hc := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff p) hX
    rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc

/-- Separation witness: a `LieRinehartModule` over a restricted Lie–Rinehart algebra need not be
restricted (`LieRinehartModule.IsRestricted`). -/
theorem exists_not_isRestrictedLieRinehartModule_zmod (p : ℕ) [Fact p.Prime] :
    let _ := LieRing.ofAssociativeRing (A := ZMod p)
    let _ : IsLieAbelian (ZMod p) := isMulCommutative_iff_isLieAbelian.mp inferInstance
    let _ : RestrictedLieAlgebra (ZMod p) p (ZMod p) := RestrictedLieAlgebra.ofAbelian (ZMod p) p _
    let L := LieRinehartAlgebra.Trivial (ZMod p) (ZMod p)
    ∃ (_ : LieRingModule L (Polynomial (ZMod p)))
      (_ : LieModule (ZMod p) L (Polynomial (ZMod p)))
      (_ : LieRinehartModule (ZMod p) L (Polynomial (ZMod p))),
      ¬ LieRinehartModule.IsRestricted (ZMod p) p (ZMod p) L (Polynomial (ZMod p)) := by
  intro _ _ _ L
  let lmRing : LieRingModule L (Polynomial (ZMod p)) :=
    { bracket u f := u.toLie • f
      add_lie _ _ _ := add_smul _ _ _
      lie_add _ _ _ := smul_add _ _ _
      leibniz_lie u v f := by
        have huv : ⁅u, v⁆ = 0 := LieRinehartAlgebra.Trivial.ext (by
          change ⁅u.toLie, v.toLie⁆ = 0; rw [Ring.lie_def, mul_comm, sub_self])
        have h0 : (0 : L).toLie = 0 := rfl
        rw [huv, h0, zero_smul, zero_add]; exact smul_comm u.toLie v.toLie f }
  let lmMod : LieModule (ZMod p) L (Polynomial (ZMod p)) :=
    { smul_lie r u f := by change (r • u.toLie) • f = r • (u.toLie • f); rw [smul_eq_mul, mul_smul]
      lie_smul r u f := by change u.toLie • (r • f) = r • (u.toLie • f); exact smul_comm _ _ _ }
  let lmRinehart : LieRinehartModule (ZMod p) L (Polynomial (ZMod p)) :=
    { smul_lie_eq_smul' a u f := lmMod.smul_lie a u f
      leibniz_smul' u a f := by
        rw [LieRinehartAlgebra.Trivial.lie_apply_eq_zero, zero_smul, zero_add]
        exact lmMod.lie_smul a u f }
  let _ := lmRing
  let _ := lmMod
  let _ := lmRinehart
  refine ⟨lmRing, lmMod, lmRinehart, fun h ↦ ?_⟩
  rw [LieRinehartModule.isRestricted_iff] at h
  have h1 := h ⟨(1 : ZMod p)⟩ (1 : Polynomial (ZMod p))
  have hlhs : ⁅RestrictedLieAlgebra.pOp (R := ZMod p) (p := p) (⟨(1 : ZMod p)⟩ : L),
      (1 : Polynomial (ZMod p))⁆ = 0 := by
    change (RestrictedLieAlgebra.pMap (R := ZMod p) (p := p)
      (⟨(1 : ZMod p)⟩ : L)).toLie • (1 : Polynomial (ZMod p)) = 0
    rw [RestrictedLieAlgebra.pMap_trivial]
    change (RestrictedLieAlgebra.pMap (R := ZMod p) (p := p) (1 : ZMod p)) •
      (1 : Polynomial (ZMod p)) = 0
    rw [RestrictedLieAlgebra.pMap_ofAbelian, zero_smul]
  have hrhs : (LieModule.toEnd (ZMod p) L (Polynomial (ZMod p)) (⟨(1 : ZMod p)⟩ : L) ^ p)
      (1 : Polynomial (ZMod p)) = 1 := by
    have hpow : ∀ k : ℕ,
        (LieModule.toEnd (ZMod p) L (Polynomial (ZMod p)) (⟨(1 : ZMod p)⟩ : L) ^ k)
          (1 : Polynomial (ZMod p)) = 1 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', _root_.mul_apply_eq_comp, ih]
        change (1 : ZMod p) • (1 : Polynomial (ZMod p)) = 1; exact one_smul _ _
    exact hpow p
  rw [hlhs, hrhs] at h1
  exact zero_ne_one h1

end IsRestrictedLieRinehart

end
