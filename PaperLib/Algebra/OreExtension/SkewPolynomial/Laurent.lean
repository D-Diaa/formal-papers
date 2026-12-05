module

public import PaperLib.Algebra.OreExtension.Division
public import PaperLib.RingTheory.OreLocalization.LeftOreDomain
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Algebra.OreExtension.SigmaDerivation
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Skew Laurent Polynomial Rings over Ring Automorphisms

Given an associative unital ring `R` and a ring automorphism `σ : R ≃+* R`, the skew Laurent
polynomial ring `R[t, t⁻¹; σ]` (`PaperLib.SkewPolynomial.SkewLaurentPolynomial σ`) consists of
finite `ℤ`-indexed formal sums `∑_{z ∈ ℤ} c_z t^z` with left coefficients `c_z ∈ R` and twisted
commutation `t^z r = σ^z(r) t^z`.

## Main declarations

* `PaperLib.SkewPolynomial.SkewLaurentPolynomial`, `PaperLib.SkewPolynomial.laurentActionHom`:
  carrier over `ℤ →₀ R` and `Multiplicative ℤ →* (R →+* R)` action `ofAdd z ↦ σ ^ z`.
* `PaperLib.SkewPolynomial.SkewLaurentPolynomial.{coeff, ext, support, monomial, C, tpow, T, TInv,
  TUnit}`: coefficient, generator, and ring/module API.
* `PaperLib.SkewPolynomial.SkewLaurentPolynomial.{lift, lift_unique, ringHom_ext}`: universal
  property.
* `PaperLib.SkewPolynomial.SkewLaurentPolynomial.isDomain`: domain permanence under `σ : R ≃+* R`.
* `PaperLib.SkewPolynomial.SkewLaurentPolynomial.{ofOreExtension, toGoldieQuotient,
  laurentSubringGoldieQuotient, equivLaurentSubringGoldieQuotient}`: positive Ore subalgebra
  and Goldie division-ring embedding over a division ring.
* `PaperLib.SkewPolynomial.SkewLaurentPolynomial.{isDomain_int_refl, quaternionConjI,
  isDomain_and_noncomm_quaternion_conjI, not_isDomain_prodComm_int}`: domain witnesses.

## Source correspondence

* Literature: K. R. Goodearl and R. B. Warfield, Jr., *An Introduction to Noncommutative
  Noetherian Rings* (2nd ed., Cambridge University Press, 2004), Chapter 1 and Corollary 6.7.
-/

public section

noncomputable section

namespace PaperLib.SkewPolynomial

universe u

/-! ### 1. Carrier type and `ℤ`-automorphism action -/

/-- The skew Laurent polynomial ring `R[t, t⁻¹; σ]` over `R` with automorphism `σ : R ≃+* R`,
represented by finitely supported left coefficient families `ℤ →₀ R`. -/
structure SkewLaurentPolynomial {R : Type u} [Zero R] [Mul R] [Add R] (σ : R ≃+* R) where
  ofFinsupp ::
  /-- Underlying finitely supported `ℤ →₀ R` coefficient family. -/
  toFinsupp : ℤ →₀ R

section LaurentAction
variable {R : Type*} [NonAssocSemiring R]

/-- The group homomorphism `Multiplicative ℤ →* (R →+* R)` sending `Multiplicative.ofAdd z` to
the ring endomorphism underlying `σ ^ z` in `RingAut R`. -/
def laurentActionHom (σ : R ≃+* R) : Multiplicative ℤ →* (R →+* R) where
  toFun n := ((zpowersHom (R ≃+* R) σ n : R ≃+* R) : R →+* R)
  map_one' := by ext x; simp
  map_mul' m n := by ext x; simp [zpow_add]

@[simp] theorem laurentActionHom_ofAdd (σ : R ≃+* R) (z : ℤ) :
    laurentActionHom σ (Multiplicative.ofAdd z) = ((σ ^ z : R ≃+* R) : R →+* R) := by rfl

theorem laurentActionHom_ofAdd_one (σ : R ≃+* R) :
    laurentActionHom σ (Multiplicative.ofAdd 1) = (σ : R →+* R) := by simp

theorem laurentActionHom_ofAdd_neg_one (σ : R ≃+* R) :
    laurentActionHom σ (Multiplicative.ofAdd (-1)) = (σ.symm : R →+* R) := by
  rw [laurentActionHom_ofAdd, zpow_neg_one]; rfl

end LaurentAction

namespace SkewLaurentPolynomial

/-! ### 2. Coefficients, extensionality, and support -/

section Core
variable {R : Type*} [Zero R] [Mul R] [Add R] {σ : R ≃+* R}

theorem toFinsupp_injective : Function.Injective (toFinsupp : SkewLaurentPolynomial σ → ℤ →₀ R)
  | ⟨_⟩, ⟨_⟩, rfl => rfl

theorem ofFinsupp_injective :
    Function.Injective (ofFinsupp : (ℤ →₀ R) → SkewLaurentPolynomial σ) :=
  fun _ _ h ↦ congrArg toFinsupp h

/-- Left coefficient `coeff p z` of `t ^ z` in a skew Laurent polynomial `p`. -/
def coeff (p : SkewLaurentPolynomial σ) (z : ℤ) : R := p.toFinsupp z

theorem coeff_def (p : SkewLaurentPolynomial σ) (z : ℤ) : p.coeff z = p.toFinsupp z := by rfl

@[simp] theorem coeff_ofFinsupp (f : ℤ →₀ R) (z : ℤ) :
    (ofFinsupp (σ := σ) f).coeff z = f z := by rfl

/-- Two skew Laurent polynomials are equal if all of their coefficients agree. -/
@[ext] theorem ext {p q : SkewLaurentPolynomial σ} (h : ∀ z : ℤ, p.coeff z = q.coeff z) :
    p = q := toFinsupp_injective (Finsupp.ext h)

/-- The finite set of exponents `z : ℤ` at which `p` has a nonzero coefficient. -/
def support (p : SkewLaurentPolynomial σ) : Finset ℤ := p.toFinsupp.support

theorem support_def (p : SkewLaurentPolynomial σ) : p.support = p.toFinsupp.support := by rfl

@[simp, grind =] theorem mem_support_iff {p : SkewLaurentPolynomial σ} {z : ℤ} :
    z ∈ p.support ↔ p.coeff z ≠ 0 := Finsupp.mem_support_iff

theorem notMem_support_iff {p : SkewLaurentPolynomial σ} {z : ℤ} :
    z ∉ p.support ↔ p.coeff z = 0 := Finsupp.notMem_support_iff

instance instZero : Zero (SkewLaurentPolynomial σ) := ⟨⟨0⟩⟩

instance instInhabited : Inhabited (SkewLaurentPolynomial σ) := ⟨0⟩

@[simp] theorem toFinsupp_zero : (0 : SkewLaurentPolynomial σ).toFinsupp = 0 := by rfl

@[simp] theorem coeff_zero (z : ℤ) : (0 : SkewLaurentPolynomial σ).coeff z = 0 := by rfl

@[simp] theorem support_zero : (0 : SkewLaurentPolynomial σ).support = ∅ := by rfl

@[simp] theorem support_eq_empty {p : SkewLaurentPolynomial σ} : p.support = ∅ ↔ p = 0 := by
  rw [support_def, Finsupp.support_eq_empty, ← toFinsupp_zero, toFinsupp_injective.eq_iff]

instance instNontrivial [Nontrivial R] : Nontrivial (SkewLaurentPolynomial σ) :=
  (ofFinsupp_injective.comp (Finsupp.single_injective 0)).nontrivial

instance instUnique [Subsingleton R] : Unique (SkewLaurentPolynomial σ) :=
  toFinsupp_injective.unique

instance instSMulZeroClass {S : Type*} [SMulZeroClass S R] :
    SMulZeroClass S (SkewLaurentPolynomial σ) where
  smul s p := ⟨s • p.toFinsupp⟩
  smul_zero s := congrArg ofFinsupp (smul_zero s)

@[simp] theorem toFinsupp_smul {S : Type*} [SMulZeroClass S R] (s : S)
    (p : SkewLaurentPolynomial σ) : (s • p).toFinsupp = s • p.toFinsupp := by rfl

@[simp] theorem coeff_smul {S : Type*} [SMulZeroClass S R] (s : S)
    (p : SkewLaurentPolynomial σ) (z : ℤ) : (s • p).coeff z = s • p.coeff z := by rfl

end Core

/-! ### 3. Additive group and module instances -/

section AddCommMonoid
variable {R : Type*} [AddCommMonoid R] [Mul R] {σ : R ≃+* R}

instance instAdd : Add (SkewLaurentPolynomial σ) := ⟨fun p q ↦ ⟨p.toFinsupp + q.toFinsupp⟩⟩

@[simp] theorem toFinsupp_add (p q : SkewLaurentPolynomial σ) :
    (p + q).toFinsupp = p.toFinsupp + q.toFinsupp := by rfl

@[simp] theorem coeff_add (p q : SkewLaurentPolynomial σ) (z : ℤ) :
    (p + q).coeff z = p.coeff z + q.coeff z := by rfl

instance instAddCommMonoid : AddCommMonoid (SkewLaurentPolynomial σ) :=
  toFinsupp_injective.addCommMonoid toFinsupp toFinsupp_zero toFinsupp_add
    (fun p n ↦ toFinsupp_smul n p)

@[simp] theorem finsetSum_coeff {ι : Type*} (s : Finset ι) (f : ι → SkewLaurentPolynomial σ)
    (z : ℤ) : (∑ i ∈ s, f i).coeff z = ∑ i ∈ s, (f i).coeff z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

instance instModule {S : Type*} [Semiring S] [Module S R] :
    Module S (SkewLaurentPolynomial σ) :=
  Function.Injective.module S ⟨⟨toFinsupp, toFinsupp_zero⟩, toFinsupp_add⟩
    toFinsupp_injective toFinsupp_smul

instance instSMulCommClass {S₁ S₂ : Type*} [SMulZeroClass S₁ R] [SMulZeroClass S₂ R]
    [SMulCommClass S₁ S₂ R] : SMulCommClass S₁ S₂ (SkewLaurentPolynomial σ) :=
  ⟨fun s₁ s₂ p ↦ toFinsupp_injective (smul_comm s₁ s₂ p.toFinsupp)⟩

instance instIsScalarTower {S₁ S₂ : Type*} [SMul S₁ S₂] [SMulZeroClass S₁ R] [SMulZeroClass S₂ R]
    [IsScalarTower S₁ S₂ R] : IsScalarTower S₁ S₂ (SkewLaurentPolynomial σ) :=
  ⟨fun s₁ s₂ p ↦ toFinsupp_injective (smul_assoc s₁ s₂ p.toFinsupp)⟩

end AddCommMonoid

section AddCommGroup
variable {R : Type*} [AddCommGroup R] [Mul R] {σ : R ≃+* R}

instance instNeg : Neg (SkewLaurentPolynomial σ) := ⟨fun p ↦ ⟨-p.toFinsupp⟩⟩

instance instSub : Sub (SkewLaurentPolynomial σ) := ⟨fun p q ↦ ⟨p.toFinsupp - q.toFinsupp⟩⟩

@[simp] theorem toFinsupp_neg (p : SkewLaurentPolynomial σ) :
    (-p).toFinsupp = -p.toFinsupp := by rfl

@[simp] theorem toFinsupp_sub (p q : SkewLaurentPolynomial σ) :
    (p - q).toFinsupp = p.toFinsupp - q.toFinsupp := by rfl

@[simp] theorem coeff_neg (p : SkewLaurentPolynomial σ) (z : ℤ) :
    (-p).coeff z = -p.coeff z := by rfl

@[simp] theorem coeff_sub (p q : SkewLaurentPolynomial σ) (z : ℤ) :
    (p - q).coeff z = p.coeff z - q.coeff z := by rfl

instance instAddCommGroup : AddCommGroup (SkewLaurentPolynomial σ) :=
  toFinsupp_injective.addCommGroup toFinsupp toFinsupp_zero toFinsupp_add
    toFinsupp_neg toFinsupp_sub (fun p n ↦ toFinsupp_smul n p) (fun p z ↦ toFinsupp_smul z p)

end AddCommGroup

/-! ### 4. Multiplication, semiring, and ring structures via `SkewMonoidAlgebra` -/

section Semiring
variable {R : Type*} [Semiring R] {σ : R ≃+* R}

private abbrev laurentAction (σ : R ≃+* R) : MulSemiringAction (Multiplicative ℤ) R :=
  MulSemiringAction.compHom R (laurentActionHom σ)

private def toSMA (p : SkewLaurentPolynomial σ) : SkewMonoidAlgebra R (Multiplicative ℤ) :=
  ⟨Finsupp.equivMapDomain Multiplicative.ofAdd p.toFinsupp⟩

private def ofSMA (f : SkewMonoidAlgebra R (Multiplicative ℤ)) : SkewLaurentPolynomial σ :=
  ⟨Finsupp.equivMapDomain Multiplicative.ofAdd.symm f.coeff⟩

private lemma toSMA_ofSMA (f : SkewMonoidAlgebra R (Multiplicative ℤ)) :
    toSMA (σ := σ) (ofSMA f) = f := by
  rcases f with ⟨g⟩; apply SkewMonoidAlgebra.coeff_injective; ext x
  simp [toSMA, ofSMA, Finsupp.equivMapDomain_apply]

private lemma ofSMA_toSMA (p : SkewLaurentPolynomial σ) : ofSMA (toSMA p) = p := by
  ext z; simp [toSMA, ofSMA, coeff_def, Finsupp.equivMapDomain_apply]

private lemma toSMA_injective : Function.Injective (toSMA (σ := σ)) := fun p q h ↦ by
  rw [← ofSMA_toSMA p, ← ofSMA_toSMA q, h]

private lemma coeff_toSMA (p : SkewLaurentPolynomial σ) (z : ℤ) :
    (toSMA p).coeff (Multiplicative.ofAdd z) = p.coeff z := by
  simp [toSMA, coeff_def, Finsupp.equivMapDomain_apply]

private lemma toSMA_zero : toSMA (0 : SkewLaurentPolynomial σ) = 0 := by
  apply SkewMonoidAlgebra.coeff_injective; ext x; simp [toSMA]

private lemma toSMA_add (p q : SkewLaurentPolynomial σ) : toSMA (p + q) = toSMA p + toSMA q := by
  apply SkewMonoidAlgebra.coeff_injective; ext x; simp [toSMA, Finsupp.equivMapDomain_apply]

instance instOne : One (SkewLaurentPolynomial σ) := ⟨⟨Finsupp.single 0 1⟩⟩

instance instMul : Mul (SkewLaurentPolynomial σ) :=
  ⟨fun p q ↦
    let _ : MulSemiringAction (Multiplicative ℤ) R :=
      MulSemiringAction.compHom R (laurentActionHom σ)
    ⟨Finsupp.equivMapDomain Multiplicative.ofAdd.symm
      ((⟨Finsupp.equivMapDomain Multiplicative.ofAdd p.toFinsupp⟩ :
          SkewMonoidAlgebra R (Multiplicative ℤ)) *
        ⟨Finsupp.equivMapDomain Multiplicative.ofAdd q.toFinsupp⟩).coeff⟩⟩

instance instNatCast : NatCast (SkewLaurentPolynomial σ) := ⟨fun n ↦ ⟨Finsupp.single 0 (n : R)⟩⟩

private lemma toSMA_one : toSMA (1 : SkewLaurentPolynomial σ) = 1 := by
  apply SkewMonoidAlgebra.coeff_injective
  change Finsupp.equivMapDomain Multiplicative.ofAdd (Finsupp.single (0 : ℤ) (1 : R)) =
    Finsupp.single (1 : Multiplicative ℤ) (1 : R)
  rw [Finsupp.equivMapDomain_single, ofAdd_zero]

private lemma toSMA_natCast (n : ℕ) :
    toSMA (n : SkewLaurentPolynomial σ) = (n : SkewMonoidAlgebra R (Multiplicative ℤ)) := by
  rw [SkewMonoidAlgebra.natCast_def]; apply SkewMonoidAlgebra.coeff_injective
  change Finsupp.equivMapDomain Multiplicative.ofAdd (Finsupp.single (0 : ℤ) (n : R)) =
    Finsupp.single (1 : Multiplicative ℤ) (n : R)
  rw [Finsupp.equivMapDomain_single, ofAdd_zero]

private lemma toSMA_mul (p q : SkewLaurentPolynomial σ) :
    @Eq (SkewMonoidAlgebra R (Multiplicative ℤ)) (toSMA (p * q))
      (let _ := laurentAction σ; toSMA p * toSMA q) := by
  let _ := laurentAction σ; exact toSMA_ofSMA (toSMA p * toSMA q)

instance instSemiring : Semiring (SkewLaurentPolynomial σ) where
  toAddCommMonoid := instAddCommMonoid
  natCast := NatCast.natCast
  natCast_zero := by apply toSMA_injective; simp [toSMA_natCast, toSMA_zero]
  natCast_succ n := by apply toSMA_injective; simp [toSMA_natCast, toSMA_add, toSMA_one]
  npow := npowRec
  npow_zero _ := by rfl
  npow_succ _ _ := by rfl
  one_mul _ := by let _ := laurentAction σ; apply toSMA_injective; simp [toSMA_mul, toSMA_one]
  mul_one _ := by let _ := laurentAction σ; apply toSMA_injective; simp [toSMA_mul, toSMA_one]
  zero_mul _ := by let _ := laurentAction σ; apply toSMA_injective; simp [toSMA_mul, toSMA_zero]
  mul_zero _ := by let _ := laurentAction σ; apply toSMA_injective; simp [toSMA_mul, toSMA_zero]
  mul_assoc _ _ _ := by
    let _ := laurentAction σ; apply toSMA_injective; simp only [toSMA_mul, mul_assoc]
  left_distrib _ _ _ := by
    let _ := laurentAction σ; apply toSMA_injective; simp only [toSMA_mul, toSMA_add, mul_add]
  right_distrib _ _ _ := by
    let _ := laurentAction σ; apply toSMA_injective; simp only [toSMA_mul, toSMA_add, add_mul]

@[simp] theorem coeff_one (z : ℤ) :
    (1 : SkewLaurentPolynomial σ).coeff z = if z = 0 then 1 else 0 := by
  classical
  change (Finsupp.single (0 : ℤ) (1 : R)) z = if z = 0 then 1 else 0
  simp [Finsupp.single_apply, eq_comm]

/-- Left-coefficient convolution formula for multiplication in `SkewLaurentPolynomial σ`:
`(p * q).coeff z = ∑ i ∈ p.support, p.coeff i * (σ ^ i) (q.coeff (z - i))`. -/
theorem coeff_mul (p q : SkewLaurentPolynomial σ) (z : ℤ) :
    (p * q).coeff z = ∑ i ∈ p.support, p.coeff i * (σ ^ i) (q.coeff (z - i)) := by
  let _ := laurentAction σ
  rw [← coeff_toSMA, toSMA_mul, SkewMonoidAlgebra.coeff_mul_left, Finsupp.sum]
  refine Finset.sum_bij (fun a _ ↦ Multiplicative.toAdd a) ?_ ?_ ?_ ?_
  · intro a ha; rw [Finsupp.mem_support_iff] at ha
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective a
    simpa [coeff_toSMA, mem_support_iff] using ha
  · intro _ _ _ _ h; exact Multiplicative.toAdd.injective h
  · intro i hi; refine ⟨Multiplicative.ofAdd i, ?_, rfl⟩
    rwa [Finsupp.mem_support_iff, coeff_toSMA, ← mem_support_iff]
  · intro a _; obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective a
    have harg : (Multiplicative.ofAdd i)⁻¹ * Multiplicative.ofAdd z =
        Multiplicative.ofAdd (z - i) := by rw [← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
    have hsmul : (Multiplicative.ofAdd i : Multiplicative ℤ) •
        (toSMA q).coeff ((Multiplicative.ofAdd i)⁻¹ * Multiplicative.ofAdd z) =
        (σ ^ i) (q.coeff (z - i)) := by
      rw [harg, coeff_toSMA]
      change (laurentActionHom σ (Multiplicative.ofAdd i)) (q.coeff (z - i)) = _; simp
    simp only [toAdd_ofAdd, coeff_toSMA, hsmul]

end Semiring

section Ring
variable {R : Type*} [Ring R] {σ : R ≃+* R}

instance instIntCast : IntCast (SkewLaurentPolynomial σ) := ⟨fun z ↦ ⟨Finsupp.single 0 (z : R)⟩⟩

instance instRing : Ring (SkewLaurentPolynomial σ) where
  toSemiring := instSemiring
  neg := Neg.neg; sub := Sub.sub; zsmul := (· • ·)
  neg_add_cancel := instAddCommGroup.neg_add_cancel
  sub_eq_add_neg := instAddCommGroup.sub_eq_add_neg
  zsmul_zero' := instAddCommGroup.zsmul_zero'
  zsmul_succ' := instAddCommGroup.zsmul_succ'
  zsmul_neg' := instAddCommGroup.zsmul_neg'
  intCast := IntCast.intCast
  intCast_ofNat n := by
    apply toFinsupp_injective
    change Finsupp.single (0 : ℤ) ((n : ℤ) : R) = (n : SkewLaurentPolynomial σ).toFinsupp
    rw [Int.cast_natCast]; rfl
  intCast_negSucc n := by
    apply toFinsupp_injective
    change Finsupp.single (0 : ℤ) ((Int.negSucc n : ℤ) : R) =
      (-((n + 1 : ℕ) : SkewLaurentPolynomial σ)).toFinsupp
    rw [Int.cast_negSucc, toFinsupp_neg, Finsupp.single_neg]; rfl

end Ring

/-! ### 5. Monomials, constants, Laurent generator `T`, and expansions -/

section Monomials

section ZeroAddMul
variable {R : Type*} [Zero R] [Mul R] [Add R] {σ : R ≃+* R}

/-- The monomial `r * t ^ z` as a skew Laurent polynomial. -/
def monomial (z : ℤ) (r : R) : SkewLaurentPolynomial σ := ⟨Finsupp.single z r⟩

theorem monomial_def (z : ℤ) (r : R) : monomial (σ := σ) z r = ⟨Finsupp.single z r⟩ := by rfl

@[simp] theorem coeff_monomial (z w : ℤ) (r : R) :
    (monomial (σ := σ) z r).coeff w = if z = w then r else 0 := by
  classical
  change (Finsupp.single z r) w = if z = w then r else 0; rw [Finsupp.single_apply]

@[simp] theorem monomial_zero_right (z : ℤ) : monomial (σ := σ) z (0 : R) = 0 := by ext w; simp

theorem monomial_injective (z : ℤ) : Function.Injective (monomial (σ := σ) z) :=
  fun _ _ h ↦ Finsupp.single_injective z (congrArg toFinsupp h)

end ZeroAddMul

section SemiringMonomials
variable {R : Type*} [Semiring R] {σ : R ≃+* R}

theorem monomial_add (z : ℤ) (a b : R) :
    monomial (σ := σ) z (a + b) = monomial z a + monomial z b := by
  ext w; simp only [coeff_monomial, coeff_add]; split_ifs <;> simp

theorem smul_monomial {S : Type*} [SMulZeroClass S R] (s : S) (z : ℤ) (a : R) :
    s • monomial (σ := σ) z a = monomial z (s • a) := by
  ext w; simp only [coeff_smul, coeff_monomial]; split_ifs <;> simp

/-- Canonical inclusion `R →+* SkewLaurentPolynomial σ` as degree-`0` constant polynomials. -/
def C : R →+* SkewLaurentPolynomial σ where
  toFun r := monomial 0 r
  map_one' := by rfl
  map_mul' a b := by
    ext z; rw [coeff_mul]
    by_cases ha : a = 0
    · subst ha; simp [monomial_zero_right]
    · rw [show (monomial (σ := σ) 0 a).support = {0} from by
        rw [support_def, monomial_def]; exact Finsupp.support_single 0 ha]
      simp [coeff_monomial]
  map_zero' := monomial_zero_right 0
  map_add' a b := monomial_add 0 a b

theorem C_def (r : R) : C (σ := σ) r = monomial 0 r := by rfl

@[simp] theorem coeff_C (r : R) (z : ℤ) : (C (σ := σ) r).coeff z = if z = 0 then r else 0 := by
  rw [C_def, coeff_monomial]; simp [eq_comm]

theorem coeff_C_zero (r : R) : (C (σ := σ) r).coeff 0 = r := by simp

theorem C_injective : Function.Injective (C (σ := σ)) := monomial_injective 0

@[simp] theorem C_inj {a b : R} : C (σ := σ) a = C b ↔ a = b := C_injective.eq_iff

/-- The pure monomial `t ^ z` (`monomial z 1`) for `z : ℤ`. -/
def tpow (z : ℤ) : SkewLaurentPolynomial σ := monomial z 1

theorem tpow_def (z : ℤ) : tpow (σ := σ) z = monomial z 1 := by rfl

@[simp] theorem coeff_tpow (z w : ℤ) : (tpow (σ := σ) z).coeff w = if z = w then 1 else 0 :=
  coeff_monomial z w 1

/-- The Laurent indeterminate `t = tpow 1`. -/
def T : SkewLaurentPolynomial σ := tpow 1

theorem T_def : (T : SkewLaurentPolynomial σ) = tpow 1 := by rfl

/-- The inverse Laurent indeterminate `t⁻¹ = tpow (-1)`. -/
def TInv : SkewLaurentPolynomial σ := tpow (-1)

theorem TInv_def : (TInv : SkewLaurentPolynomial σ) = tpow (-1) := by rfl

private lemma toSMA_monomial (z : ℤ) (r : R) :
    toSMA (monomial (σ := σ) z r) = SkewMonoidAlgebra.single (Multiplicative.ofAdd z) r := by
  apply SkewMonoidAlgebra.coeff_injective; rw [SkewMonoidAlgebra.coeff_single]
  change Finsupp.equivMapDomain Multiplicative.ofAdd (Finsupp.single z r) = _
  rw [Finsupp.equivMapDomain_single]

/-- Multiplication formula for two monomials in `SkewLaurentPolynomial σ`. -/
@[simp] theorem monomial_mul_monomial (m n : ℤ) (a b : R) :
    monomial (σ := σ) m a * monomial n b = monomial (m + n) (a * (σ ^ m) b) := by
  let _ := laurentAction σ; apply toSMA_injective
  rw [toSMA_mul, toSMA_monomial, toSMA_monomial, toSMA_monomial,
    SkewMonoidAlgebra.single_mul_single, ← ofAdd_add]
  congr 1

@[simp] theorem tpow_zero : tpow (σ := σ) 0 = 1 := by rfl

@[simp] theorem tpow_one : tpow (σ := σ) 1 = T := by rfl

@[simp] theorem tpow_neg_one : tpow (σ := σ) (-1) = TInv := by rfl

theorem tpow_add (m n : ℤ) : tpow (σ := σ) (m + n) = tpow m * tpow n := by simp [tpow_def]

@[simp] theorem tpow_mul_tpow (m n : ℤ) : tpow (σ := σ) m * tpow n = tpow (m + n) :=
  (tpow_add m n).symm

@[simp] theorem T_pow (n : ℕ) : (T : SkewLaurentPolynomial σ) ^ n = tpow (n : ℤ) := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ, ih, T_def, tpow_mul_tpow, Nat.cast_succ]

@[simp] theorem TInv_pow (n : ℕ) : (TInv : SkewLaurentPolynomial σ) ^ n = tpow (-(n : ℤ)) := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ, ih, TInv_def, tpow_mul_tpow, Nat.cast_succ, neg_add]

@[simp] theorem T_mul_TInv : (T : SkewLaurentPolynomial σ) * TInv = 1 := by
  rw [T_def, TInv_def, tpow_mul_tpow, add_neg_cancel, tpow_zero]

@[simp] theorem TInv_mul_T : (TInv : SkewLaurentPolynomial σ) * T = 1 := by
  rw [T_def, TInv_def, tpow_mul_tpow, neg_add_cancel, tpow_zero]

/-- The Laurent generator `T` bundled as a unit of `SkewLaurentPolynomial σ`. -/
def TUnit : (SkewLaurentPolynomial σ)ˣ where
  val := T; inv := TInv; val_inv := T_mul_TInv; inv_val := TInv_mul_T

@[simp] theorem val_TUnit : (TUnit (σ := σ) : SkewLaurentPolynomial σ) = T := by rfl

@[simp] theorem val_inv_TUnit :
    ((TUnit (σ := σ))⁻¹ : (SkewLaurentPolynomial σ)ˣ).val = TInv := by rfl

@[simp] theorem tpow_zpow (z : ℤ) :
    ((TUnit (σ := σ) ^ z : (SkewLaurentPolynomial σ)ˣ) : SkewLaurentPolynomial σ) = tpow z := by
  rcases z with n | n
  · simp [Int.ofNat_eq_natCast]
  · rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_TUnit, TInv_pow,
      Int.negSucc_eq, ← Nat.cast_succ]

@[simp] theorem tpow_mul_C (z : ℤ) (r : R) :
    tpow (σ := σ) z * C r = C ((σ ^ z) r) * tpow z := by simp [tpow_def, C_def]

@[simp] theorem T_mul_C (r : R) : (T : SkewLaurentPolynomial σ) * C r = C (σ r) * T := by
  rw [T_def, tpow_mul_C, zpow_one]

@[simp] theorem TInv_mul_C (r : R) :
    (TInv : SkewLaurentPolynomial σ) * C r = C (σ.symm r) * TInv := by
  rw [TInv_def, tpow_mul_C, zpow_neg_one, RingAut.inv_apply]

theorem C_mul_tpow (r : R) (z : ℤ) : C (σ := σ) r * tpow z = monomial z r := by
  simp [C_def, tpow_def]

theorem monomial_eq_C_mul_tpow (z : ℤ) (r : R) : monomial (σ := σ) z r = C r * tpow z :=
  (C_mul_tpow r z).symm

/-- Every skew Laurent polynomial equals `∑ z ∈ p.support, C (p.coeff z) * tpow z`. -/
theorem as_sum (p : SkewLaurentPolynomial σ) :
    p = ∑ z ∈ p.support, C (p.coeff z) * tpow z := by
  ext w; rw [finsetSum_coeff]
  by_cases hw : w ∈ p.support
  · rw [Finset.sum_eq_single w (fun z _ h ↦ by simp [C_mul_tpow, h]) (fun h ↦ absurd hw h)]
    simp [C_mul_tpow]
  · rw [notMem_support_iff.mp hw]
    exact (Finset.sum_eq_zero fun z hz ↦ by
      simp [C_mul_tpow, show z ≠ w from fun h ↦ hw (h ▸ hz)]).symm

/-- Structural induction principle for `SkewLaurentPolynomial σ` by `0`, monomials, and sum. -/
@[elab_as_elim] theorem induction_on {P : SkewLaurentPolynomial σ → Prop}
    (p : SkewLaurentPolynomial σ) (zero : P 0) (monomial : ∀ (z : ℤ) (r : R), P (monomial z r))
    (add : ∀ p q, P p → P q → P (p + q)) : P p := by
  rw [as_sum p]; refine Finset.sum_induction _ _ add zero fun z _ ↦ ?_
  rw [C_mul_tpow]; exact monomial z (p.coeff z)

end SemiringMonomials

end Monomials

/-! ### 6. Universal property `lift` -/

section UniversalProperty
variable {R S : Type*} [Semiring R] [Semiring S] {σ : R ≃+* R}

private lemma zpow_comm_of_comm (g : R →+* S) (y : Sˣ)
    (hy : ∀ r : R, (y : S) * g r = g (σ r) * (y : S)) (z : ℤ) (r : R) :
    g ((σ ^ z) r) * ((y ^ z : Sˣ) : S) = ((y ^ z : Sˣ) : S) * g r := by
  have hnat : ∀ (n : ℕ) (x : R),
      ((y ^ n : Sˣ) : S) * g x = g ((σ ^ n) x) * ((y ^ n : Sˣ) : S) := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      calc ((y ^ (n + 1) : Sˣ) : S) * g x = ((y ^ n : Sˣ) : S) * ((y : S) * g x) := by
            simp [pow_succ, mul_assoc]
        _ = (g ((σ ^ n) (σ x)) * ((y ^ n : Sˣ) : S)) * (y : S) := by
            rw [hy x, ← mul_assoc, ih (σ x)]
        _ = g ((σ ^ (n + 1)) x) * ((y ^ (n + 1) : Sˣ) : S) := by
            rw [mul_assoc, ← Units.val_mul, ← pow_succ, ← RingAut.mul_apply, ← pow_succ]
  rcases z with n | n
  · simpa [Int.ofNat_eq_natCast] using (hnat n r).symm
  · let k : ℕ := n + 1; let r' : R := (σ ^ (-(k : ℤ))) r; let yk : Sˣ := y ^ k
    have hr : (σ ^ k) r' = r := by
      rw [← zpow_natCast, ← RingAut.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
        RingAut.one_apply]
    have hinv : ((y ^ Int.negSucc n : Sˣ) : S) = ((yk⁻¹ : Sˣ) : S) := by
      rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast]
    rw [Int.negSucc_eq]; change g r' * ((y ^ Int.negSucc n : Sˣ) : S) = _; rw [hinv]
    calc g r' * ((yk⁻¹ : Sˣ) : S)
        = ((yk⁻¹ : Sˣ) : S) * ((yk : S) * g r') * ((yk⁻¹ : Sˣ) : S) := by
          simp only [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((yk⁻¹ : Sˣ) : S) * (g ((σ ^ k) r') * (yk : S)) * ((yk⁻¹ : Sˣ) : S) := by rw [hnat k r']
      _ = ((yk⁻¹ : Sˣ) : S) * g r := by rw [hr, mul_assoc, mul_assoc, Units.mul_inv, mul_one]

private lemma lift_comm (g : R →+* S) (y : Sˣ)
    (hy : ∀ r : R, (y : S) * g r = g (σ r) * (y : S)) {x : R} {m : Multiplicative ℤ} :
    let _ := laurentAction σ
    g (m • x) * ((Units.coeHom S).comp (zpowersHom Sˣ y)) m =
      ((Units.coeHom S).comp (zpowersHom Sˣ y)) m * g x := by
  obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective m
  change g (laurentActionHom σ (Multiplicative.ofAdd z) x) * ((y ^ z : Sˣ) : S) =
    ((y ^ z : Sˣ) : S) * g x
  rw [laurentActionHom_ofAdd]; exact zpow_comm_of_comm g y hy z x

/-- Universal property of `SkewLaurentPolynomial σ`: given `g : R →+* S` and `y : Sˣ` with
`y * g r = g (σ r) * y`, `lift g y hy` is the unique ring homomorphism
`SkewLaurentPolynomial σ →+* S` mapping `C r ↦ g r` and `T ↦ y`. -/
def lift (g : R →+* S) (y : Sˣ)
    (hy : ∀ r : R, (y : S) * g r = g (σ r) * (y : S)) : SkewLaurentPolynomial σ →+* S where
  toFun p := let _ := laurentAction σ
    SkewMonoidAlgebra.liftNCRingHom g ((Units.coeHom S).comp (zpowersHom Sˣ y))
      (lift_comm g y hy) (toSMA p)
  map_one' := by
    let _ := laurentAction σ
    change SkewMonoidAlgebra.liftNCRingHom g _ (lift_comm g y hy) (toSMA 1) = 1
    rw [toSMA_one, map_one]
  map_mul' p q := by
    let _ := laurentAction σ
    change SkewMonoidAlgebra.liftNCRingHom g _ (lift_comm g y hy) (toSMA (p * q)) = _
    rw [toSMA_mul, map_mul]
  map_zero' := by
    let _ := laurentAction σ
    change SkewMonoidAlgebra.liftNCRingHom g _ (lift_comm g y hy) (toSMA 0) = 0
    rw [toSMA_zero, map_zero]
  map_add' p q := by
    let _ := laurentAction σ
    change SkewMonoidAlgebra.liftNCRingHom g _ (lift_comm g y hy) (toSMA (p + q)) = _
    rw [toSMA_add, map_add]

@[simp] theorem lift_monomial (g : R →+* S) (y : Sˣ)
    (hy : ∀ r : R, (y : S) * g r = g (σ r) * (y : S)) (z : ℤ) (r : R) :
    lift g y hy (monomial z r) = g r * ((y ^ z : Sˣ) : S) := by
  let _ := laurentAction σ
  change SkewMonoidAlgebra.liftNCRingHom g ((Units.coeHom S).comp (zpowersHom Sˣ y))
    (lift_comm g y hy) (toSMA (monomial (σ := σ) z r)) = g r * ((y ^ z : Sˣ) : S)
  rw [toSMA_monomial]; simp [SkewMonoidAlgebra.liftNCRingHom, SkewMonoidAlgebra.liftNC_single]

@[simp] theorem lift_C (g : R →+* S) (y : Sˣ)
    (hy : ∀ r : R, (y : S) * g r = g (σ r) * (y : S)) (r : R) : lift g y hy (C r) = g r := by
  rw [C_def, lift_monomial, zpow_zero, Units.val_one, mul_one]

@[simp] theorem lift_tpow (g : R →+* S) (y : Sˣ)
    (hy : ∀ r : R, (y : S) * g r = g (σ r) * (y : S)) (z : ℤ) :
    lift g y hy (tpow z) = ((y ^ z : Sˣ) : S) := by
  rw [tpow_def, lift_monomial, map_one, one_mul]

@[simp] theorem lift_T (g : R →+* S) (y : Sˣ)
    (hy : ∀ r : R, (y : S) * g r = g (σ r) * (y : S)) : lift g y hy T = (y : S) := by
  rw [T_def, lift_tpow, zpow_one]

@[simp] theorem lift_TInv (g : R →+* S) (y : Sˣ)
    (hy : ∀ r : R, (y : S) * g r = g (σ r) * (y : S)) :
    lift g y hy TInv = ((y⁻¹ : Sˣ) : S) := by
  rw [TInv_def, lift_tpow, zpow_neg_one]

/-- Two ring homomorphisms out of `SkewLaurentPolynomial σ` agree if they agree on `C r`
and `T`. -/
theorem ringHom_ext {f₁ f₂ : SkewLaurentPolynomial σ →+* S}
    (hC : ∀ r : R, f₁ (C r) = f₂ (C r)) (hT : f₁ T = f₂ T) : f₁ = f₂ := by
  ext p
  have htpow : ∀ z : ℤ, f₁ (tpow z) = f₂ (tpow z) := fun z ↦ by
    have hu : Units.map f₁.toMonoidHom TUnit = Units.map f₂.toMonoidHom TUnit :=
      Units.ext (by simpa [val_TUnit] using hT)
    have hval := congrArg (fun u : Sˣ ↦ (u ^ z : Sˣ).val) hu
    simp only [← map_zpow, Units.coe_map, tpow_zpow] at hval; exact hval
  induction p using induction_on with
  | zero => simp
  | monomial z r => rw [monomial_eq_C_mul_tpow, map_mul, map_mul, hC r, htpow z]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

/-- Uniqueness of the universal morphism `lift g y hy`. -/
theorem lift_unique (g : R →+* S) (y : Sˣ)
    (hy : ∀ r : R, (y : S) * g r = g (σ r) * (y : S)) (f : SkewLaurentPolynomial σ →+* S)
    (hC : ∀ r : R, f (C r) = g r) (hT : f T = (y : S)) : f = lift g y hy :=
  ringHom_ext (fun r ↦ by simp [hC]) (by simp [hT])

end UniversalProperty

/-! ### 7. Domain permanence -/

section Domain

/-- If `R` is a domain and `σ : R ≃+* R` is an automorphism, then `SkewLaurentPolynomial σ`
has no nonzero zero divisors. -/
theorem noZeroDivisors {R : Type*} [Semiring R] [IsDomain R] (σ : R ≃+* R) :
    NoZeroDivisors (SkewLaurentPolynomial σ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {p q} hpq := by
    by_cases hp : p = 0; · exact Or.inl hp
    by_cases hq : q = 0; · exact Or.inr hq
    exfalso
    have hp_ne : p.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hp)
    have hq_ne : q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hq)
    let m : ℤ := p.support.max' hp_ne
    let n : ℤ := q.support.max' hq_ne
    have hcoeff : (p * q).coeff (m + n) = p.coeff m * (σ ^ m) (q.coeff (m + n - m)) := by
      rw [coeff_mul]
      refine Finset.sum_eq_single m (fun i hi him ↦ ?_)
        (fun hm ↦ absurd (p.support.max'_mem hp_ne) hm)
      have him_lt : i < m := lt_of_le_of_ne (p.support.le_max' i hi) him
      have hnot : m + n - i ∉ q.support := fun hmem ↦
        absurd (q.support.le_max' (m + n - i) hmem) (not_le_of_gt (by omega))
      rw [notMem_support_iff.mp hnot, map_zero, mul_zero]
    rw [add_sub_cancel_left] at hcoeff
    have hσq : (σ ^ m) (q.coeff n) ≠ 0 := fun h ↦
      (mem_support_iff.mp (q.support.max'_mem hq_ne))
        ((σ ^ m).injective (h.trans (map_zero (σ ^ m)).symm))
    exact mul_ne_zero (mem_support_iff.mp (p.support.max'_mem hp_ne)) hσq
      (by rw [← hcoeff, hpq, coeff_zero])

/-- **Domain permanence**: for any domain `R` and ring automorphism `σ : R ≃+* R`,
`SkewLaurentPolynomial σ` is a domain. -/
theorem isDomain {R : Type*} [Ring R] [IsDomain R] (σ : R ≃+* R) :
    IsDomain (SkewLaurentPolynomial σ) :=
  let _ : NoZeroDivisors (SkewLaurentPolynomial σ) := noZeroDivisors σ
  NoZeroDivisors.to_isDomain _

instance instIsDomain {R : Type*} [Ring R] [IsDomain R] {σ : R ≃+* R} :
    IsDomain (SkewLaurentPolynomial σ) := isDomain σ

end Domain

/-! ### 8. Positive Ore polynomial subalgebra and Goldie division-ring embedding -/

section OreSubalgebraAndGoldie
section OreExtensionSubalgebra
variable {R : Type*} [Ring R]

/-- Canonical ring embedding from `TauCeti.OreExtension (σ : R →+* R).toIntAlgHom 0` into
`SkewLaurentPolynomial σ` sending `C r` to `C r` and `X` to `T`. -/
def ofOreExtension (σ : R ≃+* R) :
    TauCeti.OreExtension (σ : R →+* R).toIntAlgHom 0 →+* SkewLaurentPolynomial σ :=
  TauCeti.OreExtension.lift C T fun r ↦ by
    rw [T_mul_C, RingHom.toIntAlgHom_apply,
      TauCeti.SigmaDerivation.zero_apply, map_zero, add_zero]; rfl

@[simp] theorem ofOreExtension_C (σ : R ≃+* R) (r : R) :
    ofOreExtension σ (TauCeti.OreExtension.C r) = C r := by
  rw [ofOreExtension, TauCeti.OreExtension.lift_C]

@[simp] theorem ofOreExtension_X (σ : R ≃+* R) :
    ofOreExtension σ TauCeti.OreExtension.X = T := by
  rw [ofOreExtension, TauCeti.OreExtension.lift_X]

@[simp] theorem ofOreExtension_monomial (σ : R ≃+* R) (n : ℕ) (r : R) :
    ofOreExtension σ (TauCeti.OreExtension.monomial n r) = monomial (n : ℤ) r := by
  rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow, ofOreExtension_C,
    ofOreExtension_X, T_pow, C_mul_tpow]

/-- At nonnegative exponents `0 ≤ z`, `(ofOreExtension σ p).coeff z = p.coeff z.toNat`. -/
theorem coeff_ofOreExtension_nonneg (σ : R ≃+* R)
    (p : TauCeti.OreExtension (σ : R →+* R).toIntAlgHom 0) {z : ℤ} (hz : 0 ≤ z) :
    (ofOreExtension σ p).coeff z = p.coeff z.toNat := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => rw [map_zero, coeff_zero, TauCeti.OreExtension.coeff_zero]
  | add n a p _ _ ih =>
    rw [map_add, coeff_add, TauCeti.OreExtension.coeff_add, ih, ofOreExtension_monomial,
      coeff_monomial, TauCeti.OreExtension.coeff_monomial]
    simp [show (n : ℤ) = z ↔ n = z.toNat by omega]

/-- At negative exponents `z < 0`, the `z`-th coefficient of `ofOreExtension σ p` vanishes. -/
theorem coeff_ofOreExtension_lt_zero (σ : R ≃+* R)
    (p : TauCeti.OreExtension (σ : R →+* R).toIntAlgHom 0) {z : ℤ} (hz : z < 0) :
    (ofOreExtension σ p).coeff z = 0 := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => rw [map_zero, coeff_zero]
  | add n a p _ _ ih =>
    rw [map_add, coeff_add, ih, ofOreExtension_monomial, coeff_monomial]
    simp [show (n : ℤ) ≠ z by omega]

/-- `ofOreExtension σ` is injective for every ring `R` and automorphism `σ : R ≃+* R`. -/
theorem ofOreExtension_injective (σ : R ≃+* R) : Function.Injective (ofOreExtension σ) := by
  intro p q hpq; ext n
  have hp := congrArg (fun f : SkewLaurentPolynomial σ ↦ f.coeff (n : ℤ)) hpq
  rwa [coeff_ofOreExtension_nonneg σ p (Int.natCast_nonneg n),
    coeff_ofOreExtension_nonneg σ q (Int.natCast_nonneg n), Int.toNat_natCast] at hp

/-- Every `p` can be cleared on the right by `tpow (n : ℤ)` into the image of `ofOreExtension σ`.
-/
theorem exists_mul_tpow_eq_ofOreExtension (σ : R ≃+* R) (p : SkewLaurentPolynomial σ) :
    ∃ (n : ℕ) (q : TauCeti.OreExtension (σ : R →+* R).toIntAlgHom 0),
      p * tpow (n : ℤ) = ofOreExtension σ q := by
  induction p using induction_on with
  | zero => exact ⟨0, 0, by rw [zero_mul, map_zero]⟩
  | monomial z r =>
    by_cases hz : 0 ≤ z
    · refine ⟨0, TauCeti.OreExtension.monomial z.toNat r, ?_⟩
      simp only [Nat.cast_zero, tpow_zero, mul_one, ofOreExtension_monomial]
      rw [Int.toNat_of_nonneg hz]
    · refine ⟨(-z).toNat, TauCeti.OreExtension.C r, ?_⟩
      rw [ofOreExtension_C, tpow_def, monomial_mul_monomial, map_one, mul_one, C_def]
      congr 1; omega
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨n₁, q₁, h₁⟩; rcases ih₂ with ⟨n₂, q₂, h₂⟩
    refine ⟨n₁ + n₂, q₁ * TauCeti.OreExtension.X ^ n₂ + q₂ * TauCeti.OreExtension.X ^ n₁, ?_⟩
    have hmul1 : p₁ * tpow ((n₁ + n₂ : ℕ) : ℤ) = ofOreExtension σ q₁ * tpow (n₂ : ℤ) := by
      rw [Nat.cast_add, tpow_add, ← mul_assoc, h₁]
    have hmul2 : p₂ * tpow ((n₁ + n₂ : ℕ) : ℤ) = ofOreExtension σ q₂ * tpow (n₁ : ℤ) := by
      rw [Nat.cast_add, add_comm, tpow_add, ← mul_assoc, h₂]
    rw [add_mul, hmul1, hmul2]; simp only [map_add, map_mul, map_pow, ofOreExtension_X, T_pow]

end OreExtensionSubalgebra

section GoldieDivisionRing
open scoped nonZeroDivisors
variable {D : Type*} [DivisionRing D]

/-- Canonical left Ore set structure on the nonzero elements of the pure-twist Ore extension
`TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0` over a division ring `D`. -/
scoped instance instOreSetPureTwistOreExtension (σ : D ≃+* D) :
    OreLocalization.OreSet (TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0)⁰ :=
  oreSetOfIsNoetherianDomain

private lemma numeratorRingHom_X_ne_zero (σ : D ≃+* D) :
    (OreLocalization.numeratorRingHom (TauCeti.OreExtension.X :
      TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0) :
      GoldieQuotient (TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0)) ≠ 0 :=
  GoldieQuotient.numeratorRingHom_eq_zero_iff.not.mpr TauCeti.OreExtension.monic_X.ne_zero

/-- Canonical ring embedding of `SkewLaurentPolynomial σ` over a division ring `D` into
`GoldieQuotient (TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0)`. -/
def toGoldieQuotient (σ : D ≃+* D) :
    SkewLaurentPolynomial σ →+*
      GoldieQuotient (TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0) :=
  lift
    (OreLocalization.numeratorRingHom.comp
      (TauCeti.OreExtension.CRingHom (σ := (σ : D →+* D).toIntAlgHom) (δ := 0)))
    (Units.mk0
      (OreLocalization.numeratorRingHom (TauCeti.OreExtension.X :
        TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0))
      (numeratorRingHom_X_ne_zero σ))
    fun d ↦ by
      simp only [Units.val_mk0, RingHom.comp_apply, TauCeti.OreExtension.CRingHom_eq_C, ← map_mul]
      rw [TauCeti.OreExtension.X_mul_C_zero, RingHom.toIntAlgHom_apply]; rfl

@[simp] theorem toGoldieQuotient_C (σ : D ≃+* D) (d : D) :
    toGoldieQuotient σ (C d) = OreLocalization.numeratorRingHom
      (TauCeti.OreExtension.C (σ := (σ : D →+* D).toIntAlgHom) (δ := 0) d) := by
  rw [toGoldieQuotient, lift_C, RingHom.comp_apply, TauCeti.OreExtension.CRingHom_eq_C]

@[simp] theorem toGoldieQuotient_T (σ : D ≃+* D) :
    toGoldieQuotient σ T = OreLocalization.numeratorRingHom
      (TauCeti.OreExtension.X : TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0) := by
  rw [toGoldieQuotient, lift_T, Units.val_mk0]

@[simp] theorem toGoldieQuotient_TInv (σ : D ≃+* D) :
    toGoldieQuotient σ TInv = (OreLocalization.numeratorRingHom
      (TauCeti.OreExtension.X : TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0))⁻¹ := by
  rw [toGoldieQuotient, lift_TInv]; rfl

@[simp] theorem toGoldieQuotient_ofOreExtension (σ : D ≃+* D)
    (p : TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0) :
    toGoldieQuotient σ (ofOreExtension σ p) = OreLocalization.numeratorRingHom p := by
  have hcomp :
      (toGoldieQuotient σ).comp (ofOreExtension σ) = OreLocalization.numeratorRingHom :=
    TauCeti.OreExtension.ringHom_ext
      (fun d ↦ by rw [RingHom.comp_apply, ofOreExtension_C, toGoldieQuotient_C])
      (by rw [RingHom.comp_apply, ofOreExtension_X, toGoldieQuotient_T])
  exact RingHom.congr_fun hcomp p

/-- **Goodearl--Warfield Goldie embedding**: over any division ring `D` and automorphism
`σ : D ≃+* D`, `toGoldieQuotient σ` is injective. -/
theorem toGoldieQuotient_injective (σ : D ≃+* D) : Function.Injective (toGoldieQuotient σ) := by
  rw [injective_iff_map_eq_zero]; intro p hp
  obtain ⟨n, q, hq⟩ := exists_mul_tpow_eq_ofOreExtension σ p
  have hq0 : q = 0 := GoldieQuotient.numeratorRingHom_eq_zero_iff.mp
    (by rw [← toGoldieQuotient_ofOreExtension σ q, ← hq, map_mul, hp, zero_mul])
  calc p = p * tpow (n : ℤ) * tpow (-(n : ℤ)) := by
        rw [mul_assoc, tpow_mul_tpow, add_neg_cancel, tpow_zero, mul_one]
    _ = 0 := by rw [hq, hq0, map_zero, zero_mul]

/-- The image of `toGoldieQuotient σ` as a subring of the Goldie division ring. -/
def laurentSubringGoldieQuotient (σ : D ≃+* D) :
    Subring (GoldieQuotient (TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0)) :=
  (toGoldieQuotient σ).range

theorem laurentSubringGoldieQuotient_def (σ : D ≃+* D) :
    laurentSubringGoldieQuotient σ = (toGoldieQuotient σ).range := by rfl

/-- `laurentSubringGoldieQuotient σ` equals the subring generated by `C d`, `X`, and `X⁻¹`. -/
theorem laurentSubringGoldieQuotient_eq_closure (σ : D ≃+* D) :
    laurentSubringGoldieQuotient σ =
      Subring.closure
        (Set.range (fun d : D ↦ OreLocalization.numeratorRingHom
            (TauCeti.OreExtension.C (σ := (σ : D →+* D).toIntAlgHom) (δ := 0) d)) ∪
          {OreLocalization.numeratorRingHom
              (TauCeti.OreExtension.X : TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0),
            (OreLocalization.numeratorRingHom (TauCeti.OreExtension.X :
              TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0))⁻¹}) := by
  refine le_antisymm ?_ (Subring.closure_le.mpr ?_)
  · rintro x ⟨p, rfl⟩
    induction p using induction_on with
    | zero => rw [map_zero]; exact Subring.zero_mem _
    | monomial z r =>
      rw [monomial_eq_C_mul_tpow, map_mul]; refine Subring.mul_mem _ ?_ ?_
      · rw [toGoldieQuotient_C]; exact Subring.subset_closure (.inl ⟨r, rfl⟩)
      · rcases z with n | n
        · rw [Int.ofNat_eq_natCast, ← T_pow, map_pow, toGoldieQuotient_T]
          exact Subring.pow_mem _ (Subring.subset_closure (Or.inr (Or.inl rfl))) n
        · rw [Int.negSucc_eq, ← Nat.cast_succ, ← TInv_pow, map_pow, toGoldieQuotient_TInv]
          exact Subring.pow_mem _ (Subring.subset_closure (Or.inr (Or.inr rfl))) (n + 1)
    | add p q hp hq => rw [map_add]; exact Subring.add_mem _ hp hq
  · rintro x (⟨d, rfl⟩ | rfl | rfl)
    · exact ⟨C d, toGoldieQuotient_C σ d⟩
    · exact ⟨T, toGoldieQuotient_T σ⟩
    · exact ⟨TInv, toGoldieQuotient_TInv σ⟩

/-- Canonical ring isomorphism between `SkewLaurentPolynomial σ` and its Goldie-quotient image
subring `laurentSubringGoldieQuotient σ`. -/
def equivLaurentSubringGoldieQuotient (σ : D ≃+* D) :
    SkewLaurentPolynomial σ ≃+* laurentSubringGoldieQuotient σ :=
  RingEquiv.ofBijective (toGoldieQuotient σ).rangeRestrict
    ⟨fun _ _ h ↦ toGoldieQuotient_injective σ (congrArg Subtype.val h),
      (toGoldieQuotient σ).rangeRestrict_surjective⟩

@[simp] theorem equivLaurentSubringGoldieQuotient_apply (σ : D ≃+* D)
    (p : SkewLaurentPolynomial σ) :
    ((equivLaurentSubringGoldieQuotient σ p : laurentSubringGoldieQuotient σ) :
      GoldieQuotient (TauCeti.OreExtension (σ : D →+* D).toIntAlgHom 0)) =
      toGoldieQuotient σ p := by rfl

@[simp] theorem equivLaurentSubringGoldieQuotient_symm_toGoldieQuotient (σ : D ≃+* D)
    (p : SkewLaurentPolynomial σ) (hp : toGoldieQuotient σ p ∈ laurentSubringGoldieQuotient σ) :
    (equivLaurentSubringGoldieQuotient σ).symm ⟨toGoldieQuotient σ p, hp⟩ = p :=
  (equivLaurentSubringGoldieQuotient σ).symm_apply_apply p

end GoldieDivisionRing
end OreSubalgebraAndGoldie

/-! ### 9. Non-vacuity and sharpness witnesses -/

section Witnesses
open scoped Quaternion

/-- **Commutative domain witness**: `ℤ[t, t⁻¹]` is a commutative domain. -/
theorem isDomain_int_refl :
    IsDomain (SkewLaurentPolynomial (RingEquiv.refl ℤ)) ∧
      ∀ p q : SkewLaurentPolynomial (RingEquiv.refl ℤ), p * q = q * p := by
  refine ⟨isDomain (RingEquiv.refl ℤ), fun p q ↦ ?_⟩
  induction p using induction_on with
  | zero => simp
  | monomial m a =>
    induction q using induction_on with
    | zero => simp
    | monomial n b => simp [← RingAut.one_eq_refl, mul_comm a b, add_comm m n]
    | add q₁ q₂ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂]
  | add p₁ p₂ h₁ h₂ => simp only [add_mul, mul_add, h₁, h₂]

/-- Conjugation by `i` (`⟨a, b, c, d⟩ ↦ ⟨a, b, -c, -d⟩`) as a ring automorphism of `ℍ[R]`. -/
def quaternionConjI {R : Type*} [CommRing R] : ℍ[R] ≃+* ℍ[R] where
  toFun q := ⟨q.re, q.imI, -q.imJ, -q.imK⟩
  invFun q := ⟨q.re, q.imI, -q.imJ, -q.imK⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_add' x y := by ext <;> simp <;> ring

@[simp] theorem quaternionConjI_apply {R : Type*} [CommRing R] (q : ℍ[R]) :
    quaternionConjI q = ⟨q.re, q.imI, -q.imJ, -q.imK⟩ := by rfl

/-- **Noncommutative domain and Goldie-embedding witness**: over `ℍ[ℝ]` with `quaternionConjI`,
`SkewLaurentPolynomial quaternionConjI` is a noncommutative domain embedding into its Goldie
division ring of fractions. -/
theorem isDomain_and_noncomm_quaternion_conjI :
    IsDomain (SkewLaurentPolynomial (quaternionConjI (R := ℝ))) ∧
      (∃ p q : SkewLaurentPolynomial (quaternionConjI (R := ℝ)), p * q ≠ q * p) ∧
      Function.Injective (toGoldieQuotient (quaternionConjI (R := ℝ))) := by
  refine ⟨isDomain _, ?_, toGoldieQuotient_injective _⟩
  let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  refine ⟨T, C j, fun h ↦ ?_⟩
  have hc := congrArg (fun f : SkewLaurentPolynomial (quaternionConjI (R := ℝ)) ↦ f.coeff 1) h
  rw [T_mul_C] at hc
  simp only [T_def, C_mul_tpow, coeff_monomial, ↓reduceIte] at hc
  have hj := congrArg QuaternionAlgebra.imJ hc
  simp [j] at hj; norm_num at hj

/-- **Negative domain witness**: over `ℤ × ℤ` with coordinate swap `RingEquiv.prodComm`,
`SkewLaurentPolynomial (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ)` is not a domain. -/
theorem not_isDomain_prodComm_int :
    ¬ IsDomain (SkewLaurentPolynomial (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ)) := by
  intro hdom; let _ := hdom
  have h0 : ((1, 0) : ℤ × ℤ) * (0, 1) = 0 := by rfl
  have hmul : (C (1, 0) : SkewLaurentPolynomial (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ)) *
      C (0, 1) = 0 := by rw [← map_mul, h0, map_zero]
  rcases mul_eq_zero.mp hmul with h1 | h2
  · have h10 := congrArg (fun f ↦ (f.coeff 0).1) h1; simp at h10
  · have h01 := congrArg (fun f ↦ (f.coeff 0).2) h2; simp at h01

end Witnesses
end SkewLaurentPolynomial
end PaperLib.SkewPolynomial
