module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Rat.Init
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.OreExtension.Basic

import PaperLib.Algebra.OreExtension.SkewPolynomial.Noetherian
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Algebra.Group.FreeCommMonoidCharacter
import TauCeti.Algebra.OreExtension.Degree
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Multivariate Skew Polynomial Rings

This module develops multivariate skew (Ore) polynomial rings `R[Xᵢ : i ∈ ι; σ]` associated to
pairwise commuting ring endomorphisms `(σᵢ)_{i ∈ ι}` of an associative unital semiring `R`,
with left-coefficient normal form `∑ α, r_α X^α` and relations `Xᵢ * C r = C (σᵢ r) * Xᵢ`
and `Xᵢ * Xⱼ = Xⱼ * Xᵢ`:

1. **Action homomorphism and carrier** (`PaperLib.SkewPolynomial.mvSkewActionHom`,
   `PaperLib.SkewPolynomial.MvSkewPolynomial`): `Multiplicative (ι →₀ ℕ)` acts on `R` via
   `TauCeti.freeCommMonoidCharEquiv`, with `Semiring`/`Ring` bridged privately through
   `SkewMonoidAlgebra`.
2. **Monomial calculus and total degree** (`monomial`, `C`, `X`, `totalDegree`, `leadingHomog`):
   skew multiplication, `as_sum`, structural induction, `not_isUnit_X`, degree subadditivity, and
   leading homogeneous part.
3. **Universal property and bridges** (`lift`, `rename`, `renameEquiv`, `mvPolynomialEquiv`,
   `ofMvPolynomialCenter`): Goodearl--Warfield's universal property, renaming, commutative
   polynomial identification when `R` is commutative and `σᵢ = id`, and central polynomial map.
4. **Iterated Ore presentation, Hilbert Basis, and domain permanence** (`finZeroEquiv`, `tailEnd`,
   `finSuccEquivOre`, `isNoetherianRing`, `isDomain`): Voskoglou's iterated Ore representation,
   multivariate Skew Hilbert Basis Theorem (`Finite ι`, surjective `σᵢ`), and domain permanence.
5. **Sharpness witnesses** (`complexConjTwists`, `not_isNoetherianRing_nat_rat`,
   `not_isDomain_poly_evalZero`).

## References

* K. R. Goodearl and R. B. Warfield, Jr., *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., Cambridge University Press, 2004, Proposition 2.4 and Theorem 1.17.
* M. G. Voskoglou, *Simple skew polynomial rings*, Publ. Inst. Math. (Beograd) 40 (1986),
  Theorem 2.4.
-/

public section

namespace PaperLib.SkewPolynomial

open Multiplicative

universe u v w

/-! ### 1. Commuting monoid actions and action homomorphism -/

section FreeCommMonoidLift

@[instance_reducible]
private noncomputable def commMonoidClosure {M : Type*} [Monoid M] {s : Set M}
    (hs : ∀ x ∈ s, ∀ y ∈ s, Commute x y) : CommMonoid (Submonoid.closure s) where
  mul_comm := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext <|
    Submonoid.closure_induction₂ (motive := fun a b _ _ ↦ a * b = b * a)
      (fun x y hxs hys ↦ hs x hxs y hys) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun _ _ _ _ _ _ h1 h2 ↦ by rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc])
      (fun _ _ _ _ _ _ h1 h2 ↦ by rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]) hx hy

private theorem pairwise_pow_comm {α : Type*} {M : Type*} [Monoid M] {f : α → M}
    (hf : ∀ i j, Commute (f i) (f j)) (e : α → ℕ) (s : Finset α) :
    (s : Set α).Pairwise (Function.onFun Commute fun i ↦ f i ^ e i) :=
  fun i _ j _ _ ↦ ((hf i j).pow_right (e j)).pow_left (e i)

private theorem noncommProd_congr_eq {α M : Type*} [Monoid M] {s t : Finset α} {f g : α → M}
    (hst : s = t) (hfg : ∀ x ∈ t, f x = g x)
    (cs : (s : Set α).Pairwise (Function.onFun Commute f))
    (ct : (t : Set α).Pairwise (Function.onFun Commute g)) :
    s.noncommProd f cs = t.noncommProd g ct := by
  subst hst; exact (Finset.noncommProd_congr rfl hfg _).trans (by congr)

private noncomputable def freeCommMonoidLift {ι : Type u} {M : Type*} [Monoid M]
    (f : ι → M) (hf : ∀ i j, Commute (f i) (f j)) : Multiplicative (ι →₀ ℕ) →* M :=
  let gen : ι → Submonoid.closure (Set.range f) :=
    fun i ↦ ⟨f i, Submonoid.subset_closure ⟨i, rfl⟩⟩
  (Submonoid.closure (Set.range f)).subtype.comp
    ((@TauCeti.freeCommMonoidCharEquiv ι (Submonoid.closure (Set.range f))
      (commMonoidClosure (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hf i j))).symm gen)

private theorem freeCommMonoidLift_ofAdd_apply {ι : Type u} {M : Type*} [Monoid M]
    (f : ι → M) (hf : ∀ i j, Commute (f i) (f j)) (e : ι →₀ ℕ) :
    freeCommMonoidLift f hf (ofAdd e) =
      e.support.noncommProd (fun i ↦ f i ^ e i) (pairwise_pow_comm hf e e.support) := by
  classical
  let _ : CommMonoid (Submonoid.closure (Set.range f)) :=
    commMonoidClosure (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hf i j)
  let gen : ι → Submonoid.closure (Set.range f) :=
    fun i ↦ ⟨f i, Submonoid.subset_closure ⟨i, rfl⟩⟩
  have h1 : (TauCeti.freeCommMonoidCharEquiv.symm gen) (ofAdd e) =
      e.support.noncommProd (fun i ↦ gen i ^ e i)
        (pairwise_pow_comm (fun a b ↦ Commute.all (gen a) (gen b)) e e.support) := by
    rw [TauCeti.freeCommMonoidCharEquiv_symm_apply_ofAdd, Finsupp.prod,
      Finset.noncommProd_eq_prod]
  exact (congrArg (Submonoid.closure (Set.range f)).subtype h1).trans <| by
    rw [Finset.map_noncommProd]; exact noncommProd_congr_eq rfl (fun i _ ↦ by simp [gen]) _ _

private theorem freeCommMonoidLift_ofAdd_single {ι : Type u} {M : Type*} [Monoid M]
    (f : ι → M) (hf : ∀ i j, Commute (f i) (f j)) (i : ι) (k : ℕ) :
    freeCommMonoidLift f hf (ofAdd (Finsupp.single i k)) = f i ^ k := by
  classical
  rw [freeCommMonoidLift_ofAdd_apply]
  by_cases hk : k = 0
  · subst hk; rw [Finsupp.single_zero, pow_zero]
    exact (noncommProd_congr_eq Finsupp.support_zero (fun _ _ ↦ rfl) _
      (by simp)).trans (Finset.noncommProd_empty _ (by simp))
  · exact (noncommProd_congr_eq (Finsupp.support_single i hk) (fun _ _ ↦ rfl) _
      (pairwise_pow_comm hf _ _)).trans
      (by rw [Finset.noncommProd_singleton, Finsupp.single_eq_same])

end FreeCommMonoidLift

section ActionHom

variable {ι : Type u} {R : Type v} [NonAssocSemiring R]

/-- The monoid homomorphism `Multiplicative (ι →₀ ℕ) →* (R →+* R)` induced by a family `σ` of
pairwise commuting ring endomorphisms of `R`. -/
noncomputable def mvSkewActionHom (σ : ι → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) : Multiplicative (ι →₀ ℕ) →* (R →+* R) :=
  freeCommMonoidLift σ fun i j ↦ RingHom.ext fun r ↦ hcomm i j r

/-- Explicit evaluation of `mvSkewActionHom` as a noncommutative product of commuting powers. -/
theorem mvSkewActionHom_ofAdd_apply (σ : ι → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (e : ι →₀ ℕ) :
    mvSkewActionHom σ hcomm (ofAdd e) =
      e.support.noncommProd (fun i ↦ σ i ^ e i)
        (fun i _ j _ _ ↦ ((show Commute (σ i) (σ j) from
          RingHom.ext (hcomm i j)).pow_right (e j)).pow_left (e i)) :=
  freeCommMonoidLift_ofAdd_apply σ _ e

/-- Evaluating `mvSkewActionHom` at `Finsupp.single i k` yields `σ i ^ k`. -/
@[simp] theorem mvSkewActionHom_ofAdd_single (σ : ι → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (i : ι) (k : ℕ) :
    mvSkewActionHom σ hcomm (ofAdd (Finsupp.single i k)) = σ i ^ k :=
  freeCommMonoidLift_ofAdd_single σ _ i k

/-- Evaluating `mvSkewActionHom` at `Finsupp.single i 1` recovers `σ i`. -/
theorem mvSkewActionHom_ofAdd_single_one (σ : ι → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (i : ι) :
    mvSkewActionHom σ hcomm (ofAdd (Finsupp.single i 1)) = σ i := by simp

/-- `mvSkewActionHom` sends addition of multi-indices to composition of ring endomorphisms. -/
theorem mvSkewActionHom_ofAdd_add (σ : ι → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (e₁ e₂ : ι →₀ ℕ) :
    mvSkewActionHom σ hcomm (ofAdd (e₁ + e₂)) =
      (mvSkewActionHom σ hcomm (ofAdd e₁)).comp (mvSkewActionHom σ hcomm (ofAdd e₂)) := by
  rw [ofAdd_add, map_mul, RingHom.mul_def]

/-- Evaluating `mvSkewActionHom` at the zero multi-index yields `RingHom.id R`. -/
theorem mvSkewActionHom_ofAdd_zero (σ : ι → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) :
    mvSkewActionHom σ hcomm (ofAdd (0 : ι →₀ ℕ)) = RingHom.id R := by
  rw [ofAdd_zero, map_one, RingHom.one_def]

end ActionHom

/-! ### 2. The carrier `MvSkewPolynomial`, coefficients, and algebraic structure -/

/-- The multivariate skew polynomial ring `R[Xᵢ : i ∈ ι; σ]` associated to pairwise commuting
ring endomorphisms `(σᵢ)_{i ∈ ι}`, modeled by finitely supported left-coefficient maps
`(ι →₀ ℕ) →₀ R`. -/
structure MvSkewPolynomial {ι : Type u} {R : Type v} [NonAssocSemiring R] (σ : ι → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) where
  /-- Construct a multivariate skew polynomial from its finitely supported coefficient map. -/
  ofFinsupp ::
  /-- The underlying finitely supported map from multi-indices `ι →₀ ℕ` to coefficients in `R`. -/
  toFinsupp : (ι →₀ ℕ) →₀ R

namespace MvSkewPolynomial

section Basic

variable {ι : Type u} {R : Type v} [NonAssocSemiring R]
  {σ : ι → R →+* R} {hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)}

/-- Injectivity of `toFinsupp`. -/
theorem toFinsupp_injective :
    Function.Injective (toFinsupp : MvSkewPolynomial σ hcomm → (ι →₀ ℕ) →₀ R)
  | ⟨_⟩, ⟨_⟩, rfl => rfl

@[simp] theorem toFinsupp_ofFinsupp (f : (ι →₀ ℕ) →₀ R) :
    (ofFinsupp (σ := σ) (hcomm := hcomm) f).toFinsupp = f := (rfl)
@[simp] theorem eta (p : MvSkewPolynomial σ hcomm) : ofFinsupp p.toFinsupp = p := (rfl)

/-- The coefficient of the monomial `X^e` in `p`. -/
def coeff (p : MvSkewPolynomial σ hcomm) (e : ι →₀ ℕ) : R := p.toFinsupp e
/-- Definitional unfolding of `coeff`. -/
theorem coeff_def (p : MvSkewPolynomial σ hcomm) (e : ι →₀ ℕ) :
    coeff p e = p.toFinsupp e := (rfl)
@[simp, grind =] theorem coeff_ofFinsupp (f : (ι →₀ ℕ) →₀ R) (e : ι →₀ ℕ) :
    coeff (ofFinsupp (σ := σ) (hcomm := hcomm) f) e = f e := (rfl)
/-- Two multivariate skew polynomials are equal when all their coefficients agree. -/
@[ext] theorem ext {p q : MvSkewPolynomial σ hcomm} (h : ∀ e, coeff p e = coeff q e) : p = q :=
  toFinsupp_injective (Finsupp.ext h)

instance instInhabited : Inhabited (MvSkewPolynomial σ hcomm) := ⟨⟨0⟩⟩
instance instZero : Zero (MvSkewPolynomial σ hcomm) := ⟨⟨0⟩⟩
noncomputable instance instAdd : Add (MvSkewPolynomial σ hcomm) :=
  ⟨fun p q ↦ ⟨p.toFinsupp + q.toFinsupp⟩⟩
noncomputable instance instSMulZeroClass {S : Type*} [SMulZeroClass S R] :
    SMulZeroClass S (MvSkewPolynomial σ hcomm) where
  smul s p := ⟨s • p.toFinsupp⟩
  smul_zero s := congrArg ofFinsupp (smul_zero s)

@[simp] theorem toFinsupp_zero : (0 : MvSkewPolynomial σ hcomm).toFinsupp = 0 := (rfl)
@[simp] theorem ofFinsupp_zero : (⟨0⟩ : MvSkewPolynomial σ hcomm) = 0 := (rfl)
@[simp] theorem toFinsupp_add (p q : MvSkewPolynomial σ hcomm) :
    (p + q).toFinsupp = p.toFinsupp + q.toFinsupp := (rfl)
@[simp] theorem toFinsupp_smul {S : Type*} [SMulZeroClass S R] (s : S)
    (p : MvSkewPolynomial σ hcomm) : (s • p).toFinsupp = s • p.toFinsupp := (rfl)

noncomputable instance instAddCommMonoid : AddCommMonoid (MvSkewPolynomial σ hcomm) :=
  Function.Injective.addCommMonoid toFinsupp toFinsupp_injective toFinsupp_zero
    toFinsupp_add (fun p n ↦ toFinsupp_smul n p)

instance instNontrivial [Nontrivial R] : Nontrivial (MvSkewPolynomial σ hcomm) :=
  Function.Injective.nontrivial (f := fun r : R ↦ ofFinsupp (σ := σ) (hcomm := hcomm)
    (Finsupp.single 0 r)) (fun _ _ h ↦ Finsupp.single_injective 0 (congrArg toFinsupp h))

@[simp] theorem coeff_zero (e : ι →₀ ℕ) : coeff (0 : MvSkewPolynomial σ hcomm) e = 0 := (rfl)
@[simp] theorem coeff_add (p q : MvSkewPolynomial σ hcomm) (e : ι →₀ ℕ) :
    coeff (p + q) e = coeff p e + coeff q e := (rfl)
@[simp] theorem coeff_smul {S : Type*} [SMulZeroClass S R] (s : S)
    (p : MvSkewPolynomial σ hcomm) (e : ι →₀ ℕ) : coeff (s • p) e = s • coeff p e := (rfl)

/-- Coefficients commute with finite sums. -/
@[simp] theorem coeff_finsetSum {α : Type*} (s : Finset α) (f : α → MvSkewPolynomial σ hcomm)
    (e : ι →₀ ℕ) : coeff (∑ a ∈ s, f a) e = ∑ a ∈ s, coeff (f a) e :=
  map_sum (⟨⟨fun p ↦ coeff p e, rfl⟩, fun _ _ ↦ rfl⟩ : MvSkewPolynomial σ hcomm →+ R) f s

end Basic

section RingAddGroup

variable {ι : Type u} {R : Type v} [NonAssocRing R]
  {σ : ι → R →+* R} {hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)}

noncomputable instance instNeg : Neg (MvSkewPolynomial σ hcomm) := ⟨fun p ↦ ⟨-p.toFinsupp⟩⟩
noncomputable instance instSub : Sub (MvSkewPolynomial σ hcomm) :=
  ⟨fun p q ↦ ⟨p.toFinsupp - q.toFinsupp⟩⟩
@[simp] theorem toFinsupp_neg (p : MvSkewPolynomial σ hcomm) :
    (-p).toFinsupp = -p.toFinsupp := (rfl)
@[simp] theorem toFinsupp_sub (p q : MvSkewPolynomial σ hcomm) :
    (p - q).toFinsupp = p.toFinsupp - q.toFinsupp := (rfl)

noncomputable instance instAddCommGroup : AddCommGroup (MvSkewPolynomial σ hcomm) :=
  Function.Injective.addCommGroup toFinsupp toFinsupp_injective toFinsupp_zero toFinsupp_add
    toFinsupp_neg toFinsupp_sub (fun p n ↦ toFinsupp_smul n p) (fun p z ↦ toFinsupp_smul z p)

@[simp] theorem coeff_neg (p : MvSkewPolynomial σ hcomm) (e : ι →₀ ℕ) :
    coeff (-p) e = -coeff p e := (rfl)
@[simp] theorem coeff_sub (p q : MvSkewPolynomial σ hcomm) (e : ι →₀ ℕ) :
    coeff (p - q) e = coeff p e - coeff q e := (rfl)

end RingAddGroup

section SemiringStructure

variable {ι : Type u} {R : Type v} [Semiring R]
  {σ : ι → R →+* R} {hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)}

noncomputable instance instModule {S : Type*} [Semiring S] [Module S R] :
    Module S (MvSkewPolynomial σ hcomm) :=
  Function.Injective.module S
    ⟨⟨toFinsupp, toFinsupp_zero⟩, toFinsupp_add⟩ toFinsupp_injective toFinsupp_smul

private noncomputable def toSkewMonoid (p : MvSkewPolynomial σ hcomm) :
    SkewMonoidAlgebra R (Multiplicative (ι →₀ ℕ)) :=
  ⟨Finsupp.equivCongrLeft (ofAdd (α := ι →₀ ℕ)) p.toFinsupp⟩

private noncomputable def ofSkewMonoid (f : SkewMonoidAlgebra R (Multiplicative (ι →₀ ℕ))) :
    MvSkewPolynomial σ hcomm :=
  ⟨Finsupp.equivCongrLeft (toAdd (α := ι →₀ ℕ)) f.coeff⟩

private theorem toSkewMonoid_injective :
    Function.Injective (toSkewMonoid (σ := σ) (hcomm := hcomm)) := fun _ _ h ↦
  toFinsupp_injective ((Finsupp.equivCongrLeft (ofAdd (α := ι →₀ ℕ))).injective
    (congrArg SkewMonoidAlgebra.coeff h))

private theorem toSkewMonoid_ofSkewMonoid (f : SkewMonoidAlgebra R (Multiplicative (ι →₀ ℕ))) :
    toSkewMonoid (σ := σ) (hcomm := hcomm) (ofSkewMonoid f) = f := by
  apply SkewMonoidAlgebra.coeff_injective; ext m
  simp [toSkewMonoid, ofSkewMonoid, Finsupp.equivCongrLeft_apply]

private theorem coeff_toSkewMonoid (p : MvSkewPolynomial σ hcomm) (e : ι →₀ ℕ) :
    (toSkewMonoid p).coeff (ofAdd e) = p.coeff e := by
  simp [toSkewMonoid, coeff_def, Finsupp.equivCongrLeft_apply]

private theorem toSkewMonoid_zero : toSkewMonoid (0 : MvSkewPolynomial σ hcomm) = 0 := by
  apply SkewMonoidAlgebra.coeff_injective; simp [toSkewMonoid]

private theorem toSkewMonoid_add (p q : MvSkewPolynomial σ hcomm) :
    toSkewMonoid (p + q) = toSkewMonoid p + toSkewMonoid q := by
  apply SkewMonoidAlgebra.coeff_injective; ext m
  simp [toSkewMonoid, Finsupp.equivCongrLeft_apply]

noncomputable instance instOne : One (MvSkewPolynomial σ hcomm) := ⟨⟨Finsupp.single 0 1⟩⟩
noncomputable instance instNatCast : NatCast (MvSkewPolynomial σ hcomm) :=
  ⟨fun n ↦ ⟨Finsupp.single 0 (n : R)⟩⟩

private noncomputable abbrev skewAct (σ : ι → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) :
    MulSemiringAction (Multiplicative (ι →₀ ℕ)) R :=
  MulSemiringAction.compHom R (mvSkewActionHom σ hcomm)

private noncomputable def mulAux (p q : MvSkewPolynomial σ hcomm) : MvSkewPolynomial σ hcomm :=
  let _ := skewAct σ hcomm
  ofSkewMonoid (toSkewMonoid p * toSkewMonoid q)

@[no_expose] noncomputable instance instMul : Mul (MvSkewPolynomial σ hcomm) := ⟨mulAux⟩

private theorem toSkewMonoid_one : toSkewMonoid (1 : MvSkewPolynomial σ hcomm) = 1 :=
  SkewMonoidAlgebra.coeff_injective <| by
    change Finsupp.equivCongrLeft (ofAdd (α := ι →₀ ℕ)) (Finsupp.single 0 1) = Finsupp.single 1 1
    simp [Finsupp.equivCongrLeft_apply, ofAdd_zero]

private theorem toSkewMonoid_mul (p q : MvSkewPolynomial σ hcomm) :
    let _ := skewAct σ hcomm
    toSkewMonoid (p * q) = toSkewMonoid p * toSkewMonoid q :=
  toSkewMonoid_ofSkewMonoid _

noncomputable instance instSemiring : Semiring (MvSkewPolynomial σ hcomm) where
  toAddCommMonoid := instAddCommMonoid
  toMul := instMul
  toOne := instOne
  toNatCast := instNatCast
  left_distrib p q r := by
    apply toSkewMonoid_injective; let _ := skewAct σ hcomm
    simp [toSkewMonoid_mul, toSkewMonoid_add, left_distrib]
  right_distrib p q r := by
    apply toSkewMonoid_injective; let _ := skewAct σ hcomm
    simp [toSkewMonoid_mul, toSkewMonoid_add, right_distrib]
  zero_mul p := by
    apply toSkewMonoid_injective; let _ := skewAct σ hcomm
    simp [toSkewMonoid_mul, toSkewMonoid_zero]
  mul_zero p := by
    apply toSkewMonoid_injective; let _ := skewAct σ hcomm
    simp [toSkewMonoid_mul, toSkewMonoid_zero]
  mul_assoc p q r := by
    apply toSkewMonoid_injective; let _ := skewAct σ hcomm
    simp [toSkewMonoid_mul, mul_assoc]
  one_mul p := by
    apply toSkewMonoid_injective; let _ := skewAct σ hcomm
    simp [toSkewMonoid_mul, toSkewMonoid_one]
  mul_one p := by
    apply toSkewMonoid_injective; let _ := skewAct σ hcomm
    simp [toSkewMonoid_mul, toSkewMonoid_one]
  natCast_zero := toFinsupp_injective <| by
    change Finsupp.single (0 : ι →₀ ℕ) ((0 : ℕ) : R) = 0; simp
  natCast_succ n := toFinsupp_injective <| by
    change Finsupp.single (0 : ι →₀ ℕ) ((n + 1 : ℕ) : R) =
      Finsupp.single 0 (n : R) + Finsupp.single 0 1
    rw [Nat.cast_add, Nat.cast_one, Finsupp.single_add]
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl

@[simp] theorem coeff_one [DecidableEq ι] (e : ι →₀ ℕ) :
    coeff (1 : MvSkewPolynomial σ hcomm) e = if e = 0 then 1 else 0 := by
  change (Finsupp.single (0 : ι →₀ ℕ) (1 : R)) e = _
  rw [Finsupp.single_apply]; simp only [eq_comm]

@[simp] theorem coeff_one_zero :
    coeff (1 : MvSkewPolynomial σ hcomm) 0 = 1 := Finsupp.single_eq_same

@[simp] theorem coeff_natCast [DecidableEq ι] (n : ℕ) (e : ι →₀ ℕ) :
    coeff (n : MvSkewPolynomial σ hcomm) e = if e = 0 then (n : R) else 0 := by
  change (Finsupp.single (0 : ι →₀ ℕ) (n : R)) e = _
  rw [Finsupp.single_apply]; simp only [eq_comm]

/-- Formula for the coefficient of `X^e` in a product `p * q` via the antidiagonal of `e`
and the skew action `mvSkewActionHom`. -/
theorem coeff_mul [DecidableEq ι] (p q : MvSkewPolynomial σ hcomm) (e : ι →₀ ℕ) :
    coeff (p * q) e =
      ∑ x ∈ Finset.antidiagonal e,
        coeff p x.1 * mvSkewActionHom σ hcomm (ofAdd x.1) (coeff q x.2) := by
  let _ := skewAct σ hcomm
  let emb : (ι →₀ ℕ) × (ι →₀ ℕ) ↪ Multiplicative (ι →₀ ℕ) × Multiplicative (ι →₀ ℕ) :=
    ⟨Prod.map ofAdd ofAdd, ofAdd.injective.prodMap ofAdd.injective⟩
  let s := (Finset.antidiagonal e).map emb
  have hs : ∀ {x}, x ∈ s ↔ x.1 * x.2 = ofAdd e := by
    rintro ⟨a, b⟩; refine ⟨fun hx ↦ ?_, fun hab ↦ Finset.mem_map.mpr ⟨(toAdd a, toAdd b),
      Finset.mem_antidiagonal.mpr (ofAdd.injective (by simpa [ofAdd_add] using hab)), rfl⟩⟩
    rcases Finset.mem_map.mp hx with ⟨⟨a', b'⟩, hab, h1⟩
    change (ofAdd a', ofAdd b') = (a, b) at h1; cases h1
    rw [← ofAdd_add, Finset.mem_antidiagonal.mp hab]
  rw [← coeff_toSkewMonoid, toSkewMonoid_mul,
    SkewMonoidAlgebra.coeff_mul_antidiagonal_of_finset _ _ (ofAdd e) s hs, Finset.sum_map]
  rfl

/-- Constant-term multiplicativity in `MvSkewPolynomial`. -/
@[simp] theorem coeff_mul_zero (p q : MvSkewPolynomial σ hcomm) :
    coeff (p * q) 0 = coeff p 0 * coeff q 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton,
    mvSkewActionHom_ofAdd_zero, RingHom.id_apply]

end SemiringStructure

section RingStructure

variable {ι : Type u} {R : Type v} [Ring R]
  {σ : ι → R →+* R} {hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)}

noncomputable instance instIntCast : IntCast (MvSkewPolynomial σ hcomm) :=
  ⟨fun z ↦ ⟨Finsupp.single 0 (z : R)⟩⟩

noncomputable instance instRing : Ring (MvSkewPolynomial σ hcomm) where
  toSemiring := instSemiring
  neg := Neg.neg
  sub := Sub.sub
  zsmul := (· • ·)
  zsmul_zero' := instAddCommGroup.zsmul_zero'
  zsmul_succ' := instAddCommGroup.zsmul_succ'
  zsmul_neg' := instAddCommGroup.zsmul_neg'
  neg_add_cancel p := toFinsupp_injective (neg_add_cancel p.toFinsupp)
  sub_eq_add_neg p q := toFinsupp_injective (sub_eq_add_neg p.toFinsupp q.toFinsupp)
  intCast := Int.cast
  intCast_ofNat n := toFinsupp_injective (congrArg (Finsupp.single 0) (Int.cast_natCast n))
  intCast_negSucc n := toFinsupp_injective <| by
    change Finsupp.single (0 : ι →₀ ℕ) ((Int.negSucc n : ℤ) : R) =
      -Finsupp.single 0 ((n + 1 : ℕ) : R)
    rw [Int.cast_negSucc, Finsupp.single_neg, Nat.cast_add, Nat.cast_one]

@[simp] theorem coeff_intCast [DecidableEq ι] (z : ℤ) (e : ι →₀ ℕ) :
    coeff (z : MvSkewPolynomial σ hcomm) e = if e = 0 then (z : R) else 0 := by
  change (Finsupp.single (0 : ι →₀ ℕ) (z : R)) e = _
  rw [Finsupp.single_apply]; simp only [eq_comm]

end RingStructure

/-! ### 3. Support, monomials, constants, variables, and skew commutation -/

section MonomialsAndGenerators

variable {ι : Type u} {R : Type v}

section Support

variable [NonAssocSemiring R] {σ : ι → R →+* R} {hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)}

/-- The finite set of exponent multi-indices at which `p` has a nonzero coefficient. -/
def support (p : MvSkewPolynomial σ hcomm) : Finset (ι →₀ ℕ) := p.toFinsupp.support
/-- Definitional unfolding of `support`. -/
theorem support_def (p : MvSkewPolynomial σ hcomm) : p.support = p.toFinsupp.support := (rfl)
@[simp, grind =] theorem mem_support_iff {p : MvSkewPolynomial σ hcomm} {e : ι →₀ ℕ} :
    e ∈ p.support ↔ coeff p e ≠ 0 := by simp [support_def, coeff_def]
theorem notMem_support_iff {p : MvSkewPolynomial σ hcomm} {e : ι →₀ ℕ} :
    e ∉ p.support ↔ coeff p e = 0 := by simp
@[simp] theorem support_zero : (0 : MvSkewPolynomial σ hcomm).support = ∅ := (rfl)
@[simp] theorem support_eq_empty {p : MvSkewPolynomial σ hcomm} : p.support = ∅ ↔ p = 0 := by
  simp [support_def, ← toFinsupp_injective.eq_iff]
theorem support_add [DecidableEq ι] {p q : MvSkewPolynomial σ hcomm} :
    (p + q).support ⊆ p.support ∪ q.support := by simpa [support_def] using Finsupp.support_add

end Support

section SemiringGens

variable [Semiring R] {σ : ι → R →+* R} {hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)}

/-- The skew monomial `r * X^e` with left coefficient `r` and exponent multi-index `e`. -/
noncomputable def monomial (e : ι →₀ ℕ) : R →ₗ[R] MvSkewPolynomial σ hcomm where
  toFun r := ⟨Finsupp.single e r⟩
  map_add' r s := by ext; simp [Finsupp.single_add]
  map_smul' c r := by apply toFinsupp_injective; simp [Finsupp.smul_single]

@[simp] theorem toFinsupp_monomial (e : ι →₀ ℕ) (r : R) :
    (monomial (σ := σ) (hcomm := hcomm) e r).toFinsupp = Finsupp.single e r := (rfl)
@[simp] theorem coeff_monomial [DecidableEq ι] (e e' : ι →₀ ℕ) (r : R) :
    coeff (monomial (σ := σ) (hcomm := hcomm) e r) e' = if e = e' then r else 0 :=
  Finsupp.single_apply
@[simp] theorem coeff_monomial_self (e : ι →₀ ℕ) (r : R) :
    coeff (monomial (σ := σ) (hcomm := hcomm) e r) e = r := Finsupp.single_eq_same
theorem monomial_injective (e : ι →₀ ℕ) :
    Function.Injective (monomial (σ := σ) (hcomm := hcomm) e) :=
  fun _ _ h ↦ Finsupp.single_injective e (congrArg toFinsupp h)
theorem monomial_left_inj {e₁ e₂ : ι →₀ ℕ} {r : R} (hr : r ≠ 0) :
    monomial (σ := σ) (hcomm := hcomm) e₁ r = monomial e₂ r ↔ e₁ = e₂ :=
  ⟨fun h ↦ (Finsupp.single_left_inj hr).mp (congrArg toFinsupp h), fun h ↦ h ▸ rfl⟩
@[simp] theorem monomial_eq_zero {e : ι →₀ ℕ} {r : R} :
    monomial (σ := σ) (hcomm := hcomm) e r = 0 ↔ r = 0 :=
  (monomial_injective e).eq_iff' (map_zero _)

theorem support_monomial (e : ι →₀ ℕ) (r : R) [Decidable (r = 0)] :
    (monomial (σ := σ) (hcomm := hcomm) e r).support = if r = 0 then ∅ else {e} := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]; ext a; simp [support_def, eq_comm, hr]

theorem support_monomial_subset (e : ι →₀ ℕ) (r : R) :
    (monomial (σ := σ) (hcomm := hcomm) e r).support ⊆ {e} := Finsupp.support_single_subset

private theorem toSkewMonoid_monomial (e : ι →₀ ℕ) (r : R) :
    toSkewMonoid (monomial (σ := σ) (hcomm := hcomm) e r) =
      SkewMonoidAlgebra.single (ofAdd e) r := by
  apply SkewMonoidAlgebra.coeff_injective; simp [toSkewMonoid, Finsupp.equivCongrLeft_apply]

/-- Skew multiplication of two monomials: `r X^e₁ * s X^e₂ = (r * σ^{e₁}(s)) X^{e₁ + e₂}`. -/
@[simp] theorem monomial_mul_monomial (e₁ e₂ : ι →₀ ℕ) (r s : R) :
    monomial (σ := σ) (hcomm := hcomm) e₁ r * monomial e₂ s =
      monomial (e₁ + e₂) (r * mvSkewActionHom σ hcomm (ofAdd e₁) s) := by
  let _ := skewAct σ hcomm
  apply toSkewMonoid_injective
  rw [toSkewMonoid_mul, toSkewMonoid_monomial, toSkewMonoid_monomial,
    SkewMonoidAlgebra.single_mul_single, toSkewMonoid_monomial, ofAdd_add]; rfl

/-- Embedding of constant coefficients `R →+* MvSkewPolynomial σ hcomm`. -/
noncomputable def C : R →+* MvSkewPolynomial σ hcomm where
  toFun := monomial 0; map_one' := rfl; map_mul' _ _ := by simp
  map_zero' := map_zero (monomial 0); map_add' := map_add (monomial 0)

/-- Definitional relation between `C` and `monomial 0`. -/
theorem C_apply (r : R) : C (σ := σ) (hcomm := hcomm) r = monomial 0 r := (rfl)
@[simp] theorem monomial_zero_left (r : R) :
    monomial (σ := σ) (hcomm := hcomm) 0 r = C r := (rfl)
@[simp] theorem coeff_C [DecidableEq ι] (r : R) (e : ι →₀ ℕ) :
    coeff (C (σ := σ) (hcomm := hcomm) r) e = if 0 = e then r else 0 := coeff_monomial 0 e r
@[simp] theorem coeff_C_zero (r : R) : coeff (C (σ := σ) (hcomm := hcomm) r) 0 = r :=
  coeff_monomial_self 0 r
theorem C_injective : Function.Injective (C (σ := σ) (hcomm := hcomm)) := monomial_injective 0
@[simp] theorem C_inj {r s : R} : C (σ := σ) (hcomm := hcomm) r = C s ↔ r = s :=
  C_injective.eq_iff
@[simp] theorem C_eq_zero {r : R} : C (σ := σ) (hcomm := hcomm) r = 0 ↔ r = 0 := monomial_eq_zero

@[simp] theorem C_mul_monomial (r : R) (e : ι →₀ ℕ) (s : R) :
    C (σ := σ) (hcomm := hcomm) r * monomial e s = monomial e (r * s) := by
  rw [C_apply, monomial_mul_monomial, zero_add, mvSkewActionHom_ofAdd_zero, RingHom.id_apply]

@[simp] theorem monomial_mul_C (e : ι →₀ ℕ) (r s : R) :
    monomial (σ := σ) (hcomm := hcomm) e r * C s =
      monomial e (r * mvSkewActionHom σ hcomm (ofAdd e) s) := by
  rw [C_apply, monomial_mul_monomial, add_zero]

theorem smul_eq_C_mul (r : R) (p : MvSkewPolynomial σ hcomm) : r • p = C r * p := by
  ext e
  classical
  simp only [coeff_smul, smul_eq_mul, coeff_mul]
  rw [Finset.sum_eq_single (0, e) (fun ⟨e₁, e₂⟩ hmem hne ↦ by
    rcases eq_or_ne e₁ 0 with rfl | he₁
    · simp only [Finset.mem_antidiagonal, zero_add] at hmem; subst hmem; exact absurd rfl hne
    · simp [Ne.symm he₁]) (fun he ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add e)) he)]
  simp

/-- The `i`-th indeterminate `X i`. -/
noncomputable def X (i : ι) : MvSkewPolynomial σ hcomm := monomial (Finsupp.single i 1) 1
/-- Definitional relation for `X i`. -/
theorem X_def (i : ι) : X (σ := σ) (hcomm := hcomm) i = monomial (Finsupp.single i 1) 1 := (rfl)
@[simp] theorem coeff_X [DecidableEq ι] (i : ι) (e : ι →₀ ℕ) :
    coeff (X (σ := σ) (hcomm := hcomm) i) e = if Finsupp.single i 1 = e then 1 else 0 :=
  coeff_monomial (Finsupp.single i 1) e 1
@[simp] theorem coeff_X_self (i : ι) :
    coeff (X (σ := σ) (hcomm := hcomm) i) (Finsupp.single i 1) = 1 :=
  coeff_monomial_self (Finsupp.single i 1) 1

theorem X_injective [Nontrivial R] : Function.Injective (X (σ := σ) (hcomm := hcomm)) := by
  intro i j h
  classical
  have h1 := congrArg (fun p ↦ coeff p (Finsupp.single i 1)) h
  simp only [coeff_X, ite_true] at h1
  split_ifs at h1 with hij
  · exact ((Finsupp.single_left_inj Nat.one_ne_zero).mp hij).symm
  · exact absurd h1 one_ne_zero

@[simp] theorem X_inj [Nontrivial R] {i j : ι} :
    X (σ := σ) (hcomm := hcomm) i = X j ↔ i = j := X_injective.eq_iff

theorem X_ne_zero [Nontrivial R] (i : ι) : X (σ := σ) (hcomm := hcomm) i ≠ 0 := fun h ↦
  one_ne_zero (α := R) <| by simpa using congrArg (fun p ↦ coeff p (Finsupp.single i 1)) h

/-- Defining skew commutation relation: `X i * C r = C (σ i r) * X i`. -/
theorem X_mul_C (i : ι) (r : R) : X (σ := σ) (hcomm := hcomm) i * C r = C (σ i r) * X i := by
  rw [X_def, monomial_mul_C, C_mul_monomial, mvSkewActionHom_ofAdd_single_one, one_mul, mul_one]

/-- The variables commute pairwise: `X i * X j = X j * X i`. -/
theorem X_mul_X (i j : ι) : X (σ := σ) (hcomm := hcomm) i * X j = X j * X i := by
  simp only [X_def, monomial_mul_monomial, map_one, one_mul, add_comm (Finsupp.single i 1)]

/-- Pairwise commutation of indeterminates `X i` and `X j`. -/
theorem X_commute (i j : ι) : Commute (X (σ := σ) (hcomm := hcomm) i) (X j) := X_mul_X i j

/-- Powers of a single indeterminate: `X i ^ k = monomial (Finsupp.single i k) 1`. -/
theorem X_pow_eq_monomial (i : ι) (k : ℕ) :
    X (σ := σ) (hcomm := hcomm) i ^ k = monomial (Finsupp.single i k) 1 := by
  induction k with
  | zero => rw [pow_zero, Finsupp.single_zero]; rfl
  | succ k ih =>
    rw [pow_succ, ih, X_def, monomial_mul_monomial, map_one, mul_one, ← Finsupp.single_add]

/-- Every monic monomial `monomial e 1` decomposes as a commuting product of powers
`X i ^ e i`. -/
theorem prod_X_pow_eq_monomial (e : ι →₀ ℕ) :
    e.support.noncommProd (fun i ↦ X (σ := σ) (hcomm := hcomm) i ^ e i)
      (fun i _ j _ _ ↦ ((X_commute i j).pow_right (e j)).pow_left (e i)) = monomial e 1 := by
  classical
  induction e using Finsupp.induction with
  | zero =>
    exact (noncommProd_congr_eq Finsupp.support_zero (fun _ _ ↦ rfl) _
      (by simp)).trans (Finset.noncommProd_empty _ (by simp))
  | @single_add i k e hi hk ih =>
    refine (noncommProd_congr_eq (Finsupp.support_single_add hi hk) (fun _ _ ↦ rfl) _
      (pairwise_pow_comm X_commute (Finsupp.single i k + e) _)).trans ?_
    rw [Finset.noncommProd_cons]
    have hrest : e.support.noncommProd
          (fun j ↦ X (σ := σ) (hcomm := hcomm) j ^ (Finsupp.single i k + e) j)
          (pairwise_pow_comm X_commute _ _) = monomial e 1 :=
      (noncommProd_congr_eq rfl (fun j hj ↦ by
        have hne : j ≠ i := fun hji ↦ hi (hji ▸ hj)
        simp [hne.symm]) _ _).trans ih
    refine (congrArg (X (σ := σ) (hcomm := hcomm) i ^ (Finsupp.single i k + e) i * ·)
      hrest).trans ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hi,
      add_zero, X_pow_eq_monomial, monomial_mul_monomial, map_one, one_mul]

private theorem monomial_eq_C_mul_prod (e : ι →₀ ℕ) (r : R) :
    monomial (σ := σ) (hcomm := hcomm) e r =
      C r * e.support.noncommProd (fun i ↦ X i ^ e i) (pairwise_pow_comm X_commute e _) := by
  rw [prod_X_pow_eq_monomial, C_mul_monomial, mul_one]

/-- Over a finite index type `ι`, the product over `Finset.univ` equals `monomial α 1`. -/
theorem prod_X_pow_fintype_eq_monomial [Fintype ι] (α : ι →₀ ℕ) :
    Finset.univ.noncommProd (fun i ↦ X (σ := σ) (hcomm := hcomm) i ^ α i)
      (fun i _ j _ _ ↦ ((X_commute i j).pow_right (α j)).pow_left (α i)) = monomial α 1 := by
  classical
  have h1 : (Finset.univ \ α.support).noncommProd
      (fun i ↦ X (σ := σ) (hcomm := hcomm) i ^ α i) (pairwise_pow_comm X_commute α _) = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ _ 1 fun i hi ↦ by
      rw [Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hi).2, pow_zero]).trans (one_pow _)
  refine (noncommProd_congr_eq (Finset.union_sdiff_of_subset (Finset.subset_univ α.support)).symm
    (fun _ _ ↦ rfl) _ (pairwise_pow_comm X_commute α _)).trans ?_
  rw [Finset.noncommProd_union_of_disjoint disjoint_sdiff_self_right, prod_X_pow_eq_monomial,
    h1, mul_one]

/-- Over a finite index type `ι`, every monomial factors as `C r * ∏ Xᵢ^{αᵢ}`. -/
theorem C_mul_prod_X_pow [Fintype ι] (α : ι →₀ ℕ) (r : R) :
    C (σ := σ) (hcomm := hcomm) r *
      Finset.univ.noncommProd (fun i ↦ X i ^ α i)
        (fun i _ j _ _ ↦ ((X_commute i j).pow_right (α j)).pow_left (α i)) = monomial α r := by
  rw [prod_X_pow_fintype_eq_monomial, C_mul_monomial, mul_one]

/-- Every multivariate skew polynomial is the finite sum of its monomials. -/
theorem as_sum (p : MvSkewPolynomial σ hcomm) : p = ∑ e ∈ p.support, monomial e (coeff p e) := by
  ext e'
  classical
  rw [coeff_finsetSum]; simp only [coeff_monomial]; rw [Finset.sum_ite_eq']
  split_ifs with he' <;> [rfl; exact notMem_support_iff.mp he']

/-- Induction on multivariate skew polynomials via `0`, single monomials, and addition. -/
@[elab_as_elim]
theorem induction_on {motive : MvSkewPolynomial σ hcomm → Prop} (p : MvSkewPolynomial σ hcomm)
    (zero : motive 0) (monomial : ∀ e r, motive (monomial e r))
    (add : ∀ p q, motive p → motive q → motive (p + q)) : motive p := by
  rw [p.as_sum]; exact Finset.sum_induction _ _ add zero fun e _ ↦ monomial e (coeff p e)

/-- No indeterminate `X i` is a unit over a nontrivial semiring. -/
theorem not_isUnit_X [Nontrivial R] (i : ι) : ¬ IsUnit (X (σ := σ) (hcomm := hcomm) i) := by
  rintro ⟨u, hu⟩
  have hc := congrArg (fun p ↦ coeff p 0) (show X (σ := σ) (hcomm := hcomm) i * ↑u⁻¹ = 1 by
    rw [← hu]; simp)
  rw [coeff_mul_zero, coeff_one_zero] at hc
  have hX0 : coeff (X (σ := σ) (hcomm := hcomm) i) 0 = 0 :=
    Finsupp.single_eq_of_ne (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  rw [hX0, zero_mul] at hc; exact zero_ne_one hc

end SemiringGens

end MonomialsAndGenerators

/-! ### 4. Total degree and leading homogeneous part -/

section TotalDegree

variable {ι : Type u} {R : Type v} [Semiring R]
  {σ : ι → R →+* R} {hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)}

/-- The total degree of a multivariate skew polynomial: the maximum of `∑ i, e i` over its
support, with `totalDegree 0 = 0`. -/
def totalDegree (p : MvSkewPolynomial σ hcomm) : ℕ := p.support.sup fun e ↦ e.sum fun _ k ↦ k
/-- Definitional unfolding of `totalDegree`. -/
theorem totalDegree_def (p : MvSkewPolynomial σ hcomm) :
    p.totalDegree = p.support.sup fun e ↦ e.sum fun _ k ↦ k := (rfl)
@[simp] theorem totalDegree_zero : (0 : MvSkewPolynomial σ hcomm).totalDegree = 0 := by
  simp [totalDegree_def]
theorem totalDegree_le_iff {p : MvSkewPolynomial σ hcomm} {d : ℕ} :
    p.totalDegree ≤ d ↔ ∀ e ∈ p.support, (e.sum fun _ k ↦ k) ≤ d := Finset.sup_le_iff
theorem le_totalDegree {p : MvSkewPolynomial σ hcomm} {e : ι →₀ ℕ} (he : e ∈ p.support) :
    (e.sum fun _ k ↦ k) ≤ p.totalDegree := Finset.le_sup (f := fun e ↦ e.sum fun _ k ↦ k) he
theorem coeff_eq_zero_of_totalDegree_lt {p : MvSkewPolynomial σ hcomm} {e : ι →₀ ℕ}
    (h : p.totalDegree < e.sum fun _ k ↦ k) : coeff p e = 0 := by
  rw [← notMem_support_iff]; intro he; exact absurd (le_totalDegree he) (not_le_of_gt h)
theorem totalDegree_monomial_le (e : ι →₀ ℕ) (r : R) :
    (monomial (σ := σ) (hcomm := hcomm) e r).totalDegree ≤ e.sum fun _ k ↦ k :=
  totalDegree_le_iff.mpr fun e' he' ↦ by
    rw [Finset.mem_singleton.mp (support_monomial_subset e r he')]
@[simp] theorem totalDegree_monomial (e : ι →₀ ℕ) {r : R} (hr : r ≠ 0) :
    (monomial (σ := σ) (hcomm := hcomm) e r).totalDegree = e.sum fun _ k ↦ k :=
  (totalDegree_monomial_le e r).antisymm (le_totalDegree <| by simpa using hr)
@[simp] theorem totalDegree_C (r : R) : (C (σ := σ) (hcomm := hcomm) r).totalDegree = 0 := by
  rw [C_apply]; exact Nat.eq_zero_of_le_zero ((totalDegree_monomial_le 0 r).trans_eq (by simp))
@[simp] theorem totalDegree_one : (1 : MvSkewPolynomial σ hcomm).totalDegree = 0 :=
  totalDegree_C (σ := σ) (hcomm := hcomm) 1
@[simp] theorem totalDegree_X [Nontrivial R] (i : ι) :
    (X (σ := σ) (hcomm := hcomm) i).totalDegree = 1 := by
  rw [X_def, totalDegree_monomial _ one_ne_zero, Finsupp.sum_single_index rfl]

theorem totalDegree_add_le (p q : MvSkewPolynomial σ hcomm) :
    (p + q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  classical
  exact totalDegree_le_iff.mpr fun e he ↦ (Finset.mem_union.mp (support_add he)).elim
    (fun h ↦ (le_totalDegree h).trans (le_max_left _ _))
    (fun h ↦ (le_totalDegree h).trans (le_max_right _ _))

theorem totalDegree_mul_le (p q : MvSkewPolynomial σ hcomm) :
    (p * q).totalDegree ≤ p.totalDegree + q.totalDegree := by
  classical
  refine totalDegree_le_iff.mpr fun e he ↦ ?_
  rw [mem_support_iff, coeff_mul] at he
  obtain ⟨⟨e₁, e₂⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have h1 : e₁ ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hterm)
  have h2 : e₂ ∈ q.support := mem_support_iff.mpr (mt (fun h0 ↦ by
    rw [h0, map_zero, mul_zero]) hterm)
  rw [← Finset.mem_antidiagonal.mp hmem, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  exact add_le_add (le_totalDegree h1) (le_totalDegree h2)

/-- Every nonzero polynomial attains its `totalDegree` at some monomial in its support. -/
theorem exists_coeff_ne_zero_totalDegree {p : MvSkewPolynomial σ hcomm} (hp : p ≠ 0) :
    ∃ e ∈ p.support, (e.sum fun _ k ↦ k) = p.totalDegree :=
  (Finset.exists_mem_eq_sup p.support
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp))
    fun e ↦ e.sum fun _ k ↦ k).imp fun _ ⟨he, hd⟩ ↦ ⟨he, hd.symm⟩

/-- The leading homogeneous component of `p`, summing terms of total degree `p.totalDegree`. -/
noncomputable def leadingHomog (p : MvSkewPolynomial σ hcomm) : MvSkewPolynomial σ hcomm :=
  ∑ e ∈ p.support with (e.sum fun _ k ↦ k) = p.totalDegree, monomial e (coeff p e)
/-- Definitional unfolding of `leadingHomog`. -/
theorem leadingHomog_def (p : MvSkewPolynomial σ hcomm) :
    p.leadingHomog =
      ∑ e ∈ p.support with (e.sum fun _ k ↦ k) = p.totalDegree, monomial e (coeff p e) := (rfl)

@[simp] theorem coeff_leadingHomog (p : MvSkewPolynomial σ hcomm) (e : ι →₀ ℕ) :
    coeff (leadingHomog p) e = if (e.sum fun _ k ↦ k) = p.totalDegree then coeff p e else 0 := by
  classical
  rw [leadingHomog_def, coeff_finsetSum]; simp only [coeff_monomial]; rw [Finset.sum_ite_eq']
  split_ifs with h1 h2 h3 <;> try rfl
  · exact absurd (Finset.mem_filter.mp h1).2 h2
  · exact (notMem_support_iff.mp fun hs ↦ h1 (Finset.mem_filter.mpr ⟨hs, h3⟩)).symm

@[simp] theorem leadingHomog_zero :
    leadingHomog (0 : MvSkewPolynomial σ hcomm) = 0 := by ext e; simp

theorem leadingHomog_ne_zero {p : MvSkewPolynomial σ hcomm} (hp : p ≠ 0) :
    leadingHomog p ≠ 0 := by
  obtain ⟨e, he, hd⟩ := exists_coeff_ne_zero_totalDegree hp
  intro h0; have hc := congrArg (fun q ↦ coeff q e) h0
  rw [coeff_leadingHomog, ite_eq_left_iff.mpr (fun hne ↦ absurd hd hne), coeff_zero] at hc
  exact mem_support_iff.mp he hc

end TotalDegree

/-! ### 5. Universal property (`lift`) -/

section UniversalProperty

variable {ι : Type u} {R : Type v} {S : Type w} [Semiring R] [Semiring S]
  {σ : ι → R →+* R} {hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)}

private theorem freeCommMonoidLift_skew (g : R →+* S) (x : ι → S)
    (hx_comm : ∀ i j, Commute (x i) (x j)) (hx_skew : ∀ i r, x i * g r = g (σ i r) * x i)
    (e : ι →₀ ℕ) (r : R) :
    g (mvSkewActionHom σ hcomm (ofAdd e) r) * freeCommMonoidLift x hx_comm (ofAdd e) =
      freeCommMonoidLift x hx_comm (ofAdd e) * g r := by
  induction e using Finsupp.induction generalizing r with
  | zero => simp
  | @single_add i k e hi hk ih =>
    have hpow (m : ℕ) (a : R) : x i ^ m * g a = g ((σ i ^ m) a) * x i ^ m := by
      induction m generalizing a with
      | zero => simp
      | succ m ihm => rw [pow_succ', mul_assoc, ihm, ← mul_assoc, hx_skew, mul_assoc, pow_succ',
          RingHom.mul_def, RingHom.comp_apply]
    rw [mvSkewActionHom_ofAdd_add, RingHom.comp_apply, mvSkewActionHom_ofAdd_single, ofAdd_add,
      map_mul, freeCommMonoidLift_ofAdd_single, ← mul_assoc, ← hpow k, mul_assoc, ih, mul_assoc]

/-- The universal ring homomorphism out of `MvSkewPolynomial σ hcomm` determined by `g : R →+* S`
and pairwise commuting images `x : ι → S` satisfying `x i * g r = g (σ i r) * x i`
(Goodearl--Warfield, Proposition 2.4). -/
noncomputable def lift (g : R →+* S) (x : ι → S) (hx_comm : ∀ i j, Commute (x i) (x j))
    (hx_skew : ∀ i r, x i * g r = g (σ i r) * x i) : MvSkewPolynomial σ hcomm →+* S :=
  let _ := skewAct σ hcomm
  let xHom : Multiplicative (ι →₀ ℕ) →* S := freeCommMonoidLift x hx_comm
  let hskew : ∀ {a : R} {m : Multiplicative (ι →₀ ℕ)}, g (m • a) * xHom m = xHom m * g a :=
    fun {a m} ↦ by
      obtain ⟨e, rfl⟩ := ofAdd.surjective m
      exact freeCommMonoidLift_skew g x hx_comm hx_skew e a
  (SkewMonoidAlgebra.liftNCRingHom g xHom hskew).comp
    { toFun := toSkewMonoid, map_one' := toSkewMonoid_one, map_mul' := toSkewMonoid_mul,
      map_zero' := toSkewMonoid_zero, map_add' := toSkewMonoid_add }

@[simp] theorem lift_C (g : R →+* S) (x : ι → S) (hx_comm : ∀ i j, Commute (x i) (x j))
    (hx_skew : ∀ i r, x i * g r = g (σ i r) * x i) (r : R) :
    lift (σ := σ) (hcomm := hcomm) g x hx_comm hx_skew (C r) = g r := by
  change SkewMonoidAlgebra.liftNC (g : R →+ S) _ (toSkewMonoid (monomial 0 r)) = g r
  rw [toSkewMonoid_monomial, ofAdd_zero, SkewMonoidAlgebra.liftNC_single, map_one, mul_one]; rfl

@[simp] theorem lift_X (g : R →+* S) (x : ι → S) (hx_comm : ∀ i j, Commute (x i) (x j))
    (hx_skew : ∀ i r, x i * g r = g (σ i r) * x i) (i : ι) :
    lift (σ := σ) (hcomm := hcomm) g x hx_comm hx_skew (X i) = x i := by
  change SkewMonoidAlgebra.liftNC (g : R →+ S) _ (toSkewMonoid (X i)) = x i
  rw [X_def, toSkewMonoid_monomial, SkewMonoidAlgebra.liftNC_single, AddMonoidHom.coe_ofClass,
    map_one, one_mul, freeCommMonoidLift_ofAdd_single, pow_one]

/-- Evaluation of `lift` on a monomial `monomial e r`. -/
theorem lift_monomial (g : R →+* S) (x : ι → S) (hx_comm : ∀ i j, Commute (x i) (x j))
    (hx_skew : ∀ i r, x i * g r = g (σ i r) * x i) (e : ι →₀ ℕ) (r : R) :
    lift (σ := σ) (hcomm := hcomm) g x hx_comm hx_skew (monomial e r) =
      g r * e.support.noncommProd (fun i ↦ x i ^ e i)
        (fun i _ j _ _ ↦ ((hx_comm i j).pow_right (e j)).pow_left (e i)) := by
  rw [monomial_eq_C_mul_prod, map_mul, lift_C, Finset.map_noncommProd]
  exact congrArg (g r * ·) (noncommProd_congr_eq rfl (fun i _ ↦ by rw [map_pow, lift_X]) _ _)

/-- Evaluation of `lift` on a monomial over a finite index type `ι`. -/
@[simp] theorem lift_monomial_fintype [Fintype ι] (g : R →+* S) (x : ι → S)
    (hx_comm : ∀ i j, Commute (x i) (x j)) (hx_skew : ∀ i r, x i * g r = g (σ i r) * x i)
    (α : ι →₀ ℕ) (r : R) :
    lift (σ := σ) (hcomm := hcomm) g x hx_comm hx_skew (monomial α r) =
      g r * Finset.univ.noncommProd (fun i ↦ x i ^ α i)
        (fun i _ j _ _ ↦ ((hx_comm i j).pow_right (α j)).pow_left (α i)) := by
  rw [← C_mul_prod_X_pow, map_mul, lift_C]
  refine congrArg (g r * ·) ((congrArg (lift g x hx_comm hx_skew)
    (noncommProd_congr_eq rfl (fun _ _ ↦ rfl) _ (pairwise_pow_comm X_commute α _))).trans ?_)
  rw [Finset.map_noncommProd]
  exact noncommProd_congr_eq rfl (fun i _ ↦ by rw [map_pow, lift_X]) _ _

/-- A ring homomorphism from `MvSkewPolynomial σ hcomm` is determined by `C r` and `X i`. -/
theorem ringHom_ext {f₁ f₂ : MvSkewPolynomial σ hcomm →+* S}
    (hC : ∀ r, f₁ (C r) = f₂ (C r)) (hX : ∀ i, f₁ (X i) = f₂ (X i)) : f₁ = f₂ := by
  refine RingHom.ext fun p ↦ ?_
  induction p using induction_on with
  | zero => simp
  | monomial e r =>
    rw [monomial_eq_C_mul_prod, map_mul, map_mul, hC, Finset.map_noncommProd,
      Finset.map_noncommProd]
    exact congrArg (f₂ (C r) * ·)
      (noncommProd_congr_eq rfl (fun i _ ↦ by rw [map_pow, map_pow, hX]) _ _)
  | add p q hp hq => rw [map_add, map_add, hp, hq]

/-- Uniqueness of the universal morphism `lift`. -/
theorem lift_unique (g : R →+* S) (x : ι → S) (hx_comm : ∀ i j, Commute (x i) (x j))
    (hx_skew : ∀ i r, x i * g r = g (σ i r) * x i) (f : MvSkewPolynomial σ hcomm →+* S)
    (hC : ∀ r, f (C r) = g r) (hX : ∀ i, f (X i) = x i) : f = lift g x hx_comm hx_skew :=
  ringHom_ext (fun r ↦ (hC r).trans (lift_C _ _ _ _ r).symm)
    (fun i ↦ (hX i).trans (lift_X _ _ _ _ i).symm)

end UniversalProperty

/-! ### 6. Variable renaming and commutative polynomial bridges -/

section Rename

variable {ι : Type u} {ι' : Type w} {R : Type v} [Semiring R]
  {σ : ι → R →+* R} {hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)}
  {σ' : ι' → R →+* R} {hcomm' : ∀ i j r, σ' i (σ' j r) = σ' j (σ' i r)}

/-- Functorial renaming of variables along `f : ι → ι'` intertwining `σ' (f i) = σ i`. -/
noncomputable def rename (f : ι → ι') (hf : ∀ i, σ' (f i) = σ i) :
    MvSkewPolynomial σ hcomm →+* MvSkewPolynomial σ' hcomm' :=
  lift C (fun i ↦ X (f i)) (fun _ _ ↦ X_commute _ _) fun i r ↦ by rw [X_mul_C, hf]

@[simp] theorem rename_C (f : ι → ι') (hf : ∀ i, σ' (f i) = σ i) (r : R) :
    rename (σ := σ) (hcomm := hcomm) (σ' := σ') (hcomm' := hcomm') f hf (C r) = C r :=
  lift_C _ _ _ _ r
@[simp] theorem rename_X (f : ι → ι') (hf : ∀ i, σ' (f i) = σ i) (i : ι) :
    rename (σ := σ) (hcomm := hcomm) (σ' := σ') (hcomm' := hcomm') f hf (X i) = X (f i) :=
  lift_X _ _ _ _ i

@[simp] theorem rename_monomial (f : ι → ι') (hf : ∀ i, σ' (f i) = σ i) (e : ι →₀ ℕ) (r : R) :
    rename (σ := σ) (hcomm := hcomm) (σ' := σ') (hcomm' := hcomm') f hf (monomial e r) =
      monomial (e.mapDomain f) r := by
  induction e using Finsupp.induction generalizing r with
  | zero => rw [Finsupp.mapDomain_zero, monomial_zero_left, rename_C, monomial_zero_left]
  | @single_add i k e hi hk ih =>
    have hmul : monomial (σ := σ) (hcomm := hcomm) (Finsupp.single i k + e) r =
        (C r * X i ^ k) * monomial e 1 := by
      rw [X_pow_eq_monomial, C_mul_monomial, mul_one, monomial_mul_monomial, map_one, mul_one]
    rw [hmul, map_mul, map_mul, rename_C, map_pow, rename_X, ih 1, X_pow_eq_monomial,
      C_mul_monomial, mul_one, monomial_mul_monomial, map_one, mul_one,
      Finsupp.mapDomain_add, Finsupp.mapDomain_single]

theorem coeff_rename_mapDomain (f : ι → ι') (hf_inj : Function.Injective f)
    (hf : ∀ i, σ' (f i) = σ i) (p : MvSkewPolynomial σ hcomm) (e : ι →₀ ℕ) :
    coeff (rename (σ' := σ') (hcomm' := hcomm') f hf p) (e.mapDomain f) = coeff p e := by
  classical
  induction p using induction_on with
  | zero => simp
  | monomial e₀ r =>
    simp only [rename_monomial, coeff_monomial, (Finsupp.mapDomain_injective hf_inj).eq_iff]
  | add p q hp hq => simp [hp, hq]

theorem rename_injective (f : ι → ι') (hf_inj : Function.Injective f)
    (hf : ∀ i, σ' (f i) = σ i) :
    Function.Injective (rename (σ := σ) (hcomm := hcomm) (σ' := σ') (hcomm' := hcomm') f hf) := by
  intro p q hpq; ext e
  rw [← coeff_rename_mapDomain (σ' := σ') (hcomm' := hcomm') f hf_inj hf p e, hpq,
    coeff_rename_mapDomain (σ' := σ') (hcomm' := hcomm') f hf_inj hf q e]

/-- Variable bijection congruence `MvSkewPolynomial σ hcomm ≃+* MvSkewPolynomial σ' hcomm'`
when `∀ i, σ' (e i) = σ i`. -/
noncomputable def renameCongr (e : ι ≃ ι') (he : ∀ i, σ' (e i) = σ i) :
    MvSkewPolynomial σ hcomm ≃+* MvSkewPolynomial σ' hcomm' :=
  have he_symm : ∀ j, σ (e.symm j) = σ' j := fun j ↦ by
    simpa [Equiv.apply_symm_apply] using (he (e.symm j)).symm
  RingEquiv.ofRingHom (rename e he) (rename e.symm he_symm)
    (ringHom_ext (fun r ↦ by simp) (fun j ↦ by simp))
    (ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp))

@[simp] theorem renameCongr_C (e : ι ≃ ι') (he : ∀ i, σ' (e i) = σ i) (r : R) :
    renameCongr (σ := σ) (hcomm := hcomm) (σ' := σ') (hcomm' := hcomm') e he (C r) = C r :=
  rename_C e he r
@[simp] theorem renameCongr_X (e : ι ≃ ι') (he : ∀ i, σ' (e i) = σ i) (i : ι) :
    renameCongr (σ := σ) (hcomm := hcomm) (σ' := σ') (hcomm' := hcomm') e he (X i) = X (e i) :=
  rename_X e he i
@[simp] theorem renameCongr_symm_C (e : ι ≃ ι') (he : ∀ i, σ' (e i) = σ i) (r : R) :
    (renameCongr (σ := σ) (hcomm := hcomm) (σ' := σ') (hcomm' := hcomm') e he).symm (C r) = C r :=
  (renameCongr e he).symm_apply_eq.mpr (renameCongr_C e he r).symm
@[simp] theorem renameCongr_symm_X (e : ι ≃ ι') (he : ∀ i, σ' (e i) = σ i) (j : ι') :
    (renameCongr (σ := σ) (hcomm := hcomm) (σ' := σ') (hcomm' := hcomm') e he).symm (X j) =
      X (e.symm j) :=
  (renameCongr e he).symm_apply_eq.mpr (by rw [renameCongr_X, Equiv.apply_symm_apply])

/-- A bijection of variables `e : ι ≃ ι'` induces a ring isomorphism onto the skew polynomial
ring with reindexed twists `σ ∘ e.symm`. -/
noncomputable def renameEquiv (e : ι ≃ ι') :
    MvSkewPolynomial σ hcomm ≃+*
      MvSkewPolynomial (σ ∘ e.symm) (fun i j r ↦ hcomm (e.symm i) (e.symm j) r) :=
  renameCongr e fun i ↦ by simp

@[simp] theorem renameEquiv_C (e : ι ≃ ι') (r : R) :
    renameEquiv (σ := σ) (hcomm := hcomm) e (C r) = C r := renameCongr_C e _ r
@[simp] theorem renameEquiv_X (e : ι ≃ ι') (i : ι) :
    renameEquiv (σ := σ) (hcomm := hcomm) e (X i) = X (e i) := renameCongr_X e _ i

private theorem commute_C_freeComm_X (r : R) (m : Multiplicative (ι →₀ ℕ)) :
    Commute (C (σ := fun _ : ι ↦ RingHom.id R) (hcomm := fun _ _ _ ↦ rfl) r)
      (freeCommMonoidLift (X (σ := fun _ : ι ↦ RingHom.id R) (hcomm := fun _ _ _ ↦ rfl))
        X_commute m) := by
  obtain ⟨e, rfl⟩ := ofAdd.surjective m
  induction e using Finsupp.induction with
  | zero => rw [ofAdd_zero, map_one]; exact Commute.one_right _
  | @single_add i k e hi hk ih =>
    rw [ofAdd_add, map_mul, freeCommMonoidLift_ofAdd_single]
    have hcomm_id : Commute (C (σ := fun _ : ι ↦ RingHom.id R)
        (hcomm := fun _ _ _ ↦ rfl) r) (X i) := (X_mul_C i r).symm
    exact (hcomm_id.pow_right k).mul_right ih

private theorem commute_C_center_freeComm_X (z : Subsemiring.center R)
    (m : Multiplicative (ι →₀ ℕ)) :
    Commute (C.comp (Subsemiring.center R).subtype z) (freeCommMonoidLift
      (X (σ := fun _ : ι ↦ RingHom.id R) (hcomm := fun _ _ _ ↦ rfl)) X_commute m) :=
  commute_C_freeComm_X (z : R) m

/-- Canonical ring homomorphism from `MvPolynomial ι (Subsemiring.center R)` into the untwisted
multivariate skew polynomial ring over a semiring `R`. -/
noncomputable def ofMvPolynomialSubsemiringCenter :
    MvPolynomial ι (Subsemiring.center R) →+*
      MvSkewPolynomial (fun _ : ι ↦ RingHom.id R) (fun _ _ _ ↦ rfl) :=
  AddMonoidAlgebra.liftNCRingHom (C.comp (Subsemiring.center R).subtype)
    (freeCommMonoidLift X X_commute) commute_C_center_freeComm_X

@[simp] theorem ofMvPolynomialSubsemiringCenter_C (z : Subsemiring.center R) :
    ofMvPolynomialSubsemiringCenter (ι := ι) (MvPolynomial.C z) = C (z : R) := by
  rw [MvPolynomial.C_apply, ← MvPolynomial.single_eq_monomial, ofMvPolynomialSubsemiringCenter,
    AddMonoidAlgebra.liftNCRingHom_single, ofAdd_zero, map_one, mul_one]; rfl
@[simp] theorem ofMvPolynomialSubsemiringCenter_X (i : ι) :
    ofMvPolynomialSubsemiringCenter (R := R) (MvPolynomial.X i) = X i := by
  rw [MvPolynomial.X, ← MvPolynomial.single_eq_monomial, ofMvPolynomialSubsemiringCenter,
    AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul, freeCommMonoidLift_ofAdd_single,
    pow_one]

@[simp] theorem ofMvPolynomialSubsemiringCenter_monomial (e : ι →₀ ℕ)
    (z : Subsemiring.center R) :
    ofMvPolynomialSubsemiringCenter (MvPolynomial.monomial e z) = monomial e (z : R) := by
  have hprod : ∏ i ∈ e.support, (MvPolynomial.X (R := Subsemiring.center R) i ^ e i) =
      e.support.noncommProd (fun i ↦ MvPolynomial.X i ^ e i)
        (pairwise_pow_comm (fun _ _ ↦ Commute.all _ _) e _) := by rw [Finset.noncommProd_eq_prod]
  rw [MvPolynomial.monomial_eq, map_mul, ofMvPolynomialSubsemiringCenter_C, Finsupp.prod, hprod,
    Finset.map_noncommProd, monomial_eq_C_mul_prod]
  exact congrArg (C (z : R) * ·)
    (noncommProd_congr_eq rfl (fun i _ ↦ by rw [map_pow, ofMvPolynomialSubsemiringCenter_X]) _ _)

@[simp] theorem coeff_ofMvPolynomialSubsemiringCenter
    (p : MvPolynomial ι (Subsemiring.center R)) (e : ι →₀ ℕ) :
    (ofMvPolynomialSubsemiringCenter p).coeff e = (p.coeff e : R) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e₀ z =>
    rw [ofMvPolynomialSubsemiringCenter_monomial, coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  | add p q hp hq => simp [hp, hq]

end Rename

section CommSemiringBridge

variable {ι : Type u} {R : Type v} [CommSemiring R]

/-- Over a commutative semiring `R`, the untwisted multivariate skew polynomial ring is
isomorphic as a ring to `MvPolynomial ι R`. -/
noncomputable def mvPolynomialEquiv :
    MvSkewPolynomial (fun _ : ι ↦ RingHom.id R) (fun _ _ _ ↦ rfl) ≃+* MvPolynomial ι R :=
  let toMv := lift (σ := fun _ : ι ↦ RingHom.id R) (hcomm := fun _ _ _ ↦ rfl)
    MvPolynomial.C MvPolynomial.X (fun _ _ ↦ Commute.all _ _) (fun _ r ↦ by simp [mul_comm])
  let ofMv : MvPolynomial ι R →+*
      MvSkewPolynomial (fun _ : ι ↦ RingHom.id R) (fun _ _ _ ↦ rfl) :=
    AddMonoidAlgebra.liftNCRingHom C (freeCommMonoidLift X X_commute) commute_C_freeComm_X
  have hC : ∀ r, ofMv (MvPolynomial.C r) = C r := fun r ↦ by
    dsimp only [ofMv]; rw [MvPolynomial.C_apply, ← MvPolynomial.single_eq_monomial,
      AddMonoidAlgebra.liftNCRingHom_single, ofAdd_zero, map_one, mul_one]
  have hX : ∀ i, ofMv (MvPolynomial.X i) = X i := fun i ↦ by
    dsimp only [ofMv]; rw [MvPolynomial.X, ← MvPolynomial.single_eq_monomial,
      AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul,
      freeCommMonoidLift_ofAdd_single, pow_one]
  RingEquiv.ofRingHom toMv ofMv
    (MvPolynomial.ringHom_ext
      (fun r ↦ by change toMv (ofMv (MvPolynomial.C r)) = MvPolynomial.C r; rw [hC, lift_C])
      (fun i ↦ by change toMv (ofMv (MvPolynomial.X i)) = MvPolynomial.X i; rw [hX, lift_X]))
    (ringHom_ext
      (fun r ↦ by change ofMv (toMv (C r)) = C r; rw [lift_C, hC])
      (fun i ↦ by change ofMv (toMv (X i)) = X i; rw [lift_X, hX]))

@[simp] theorem mvPolynomialEquiv_C (r : R) :
    mvPolynomialEquiv (ι := ι) (R := R) (C r) = MvPolynomial.C r := by
  dsimp [mvPolynomialEquiv, RingEquiv.ofRingHom]; rw [lift_C]
@[simp] theorem mvPolynomialEquiv_X (i : ι) :
    mvPolynomialEquiv (ι := ι) (R := R) (X i) = MvPolynomial.X i := by
  dsimp [mvPolynomialEquiv, RingEquiv.ofRingHom]; rw [lift_X]

@[simp] theorem mvPolynomialEquiv_monomial (e : ι →₀ ℕ) (r : R) :
    mvPolynomialEquiv (monomial e r) = MvPolynomial.monomial e r := by
  rw [monomial_eq_C_mul_prod, map_mul, mvPolynomialEquiv_C, Finset.map_noncommProd,
    Finset.noncommProd_eq_prod, MvPolynomial.monomial_eq]
  exact congrArg (MvPolynomial.C r * ·)
    (Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, mvPolynomialEquiv_X])

@[simp] theorem mvPolynomialEquiv_symm_C (r : R) :
    (mvPolynomialEquiv (ι := ι) (R := R)).symm (MvPolynomial.C r) = C r :=
  (mvPolynomialEquiv (ι := ι) (R := R)).symm_apply_eq.mpr (mvPolynomialEquiv_C r).symm
@[simp] theorem mvPolynomialEquiv_symm_X (i : ι) :
    (mvPolynomialEquiv (ι := ι) (R := R)).symm (MvPolynomial.X i) = X i :=
  (mvPolynomialEquiv (ι := ι) (R := R)).symm_apply_eq.mpr (mvPolynomialEquiv_X i).symm
@[simp] theorem mvPolynomialEquiv_symm_monomial (e : ι →₀ ℕ) (r : R) :
    (mvPolynomialEquiv (ι := ι) (R := R)).symm (MvPolynomial.monomial e r) = monomial e r :=
  (mvPolynomialEquiv (ι := ι) (R := R)).symm_apply_eq.mpr (mvPolynomialEquiv_monomial e r).symm

@[simp] theorem coeff_mvPolynomialEquiv
    (p : MvSkewPolynomial (fun _ : ι ↦ RingHom.id R) (fun _ _ _ ↦ rfl)) (e : ι →₀ ℕ) :
    (mvPolynomialEquiv p).coeff e = p.coeff e := by
  classical
  induction p using induction_on with
  | zero => simp
  | monomial e₀ r => simp [MvPolynomial.coeff_monomial, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

@[simp] theorem coeff_mvPolynomialEquiv_symm (q : MvPolynomial ι R) (e : ι →₀ ℕ) :
    ((mvPolynomialEquiv (ι := ι) (R := R)).symm q).coeff e = q.coeff e := by
  rw [← coeff_mvPolynomialEquiv, RingEquiv.apply_symm_apply]

@[simp] theorem totalDegree_mvPolynomialEquiv
    (p : MvSkewPolynomial (fun _ : ι ↦ RingHom.id R) (fun _ _ _ ↦ rfl)) :
    (mvPolynomialEquiv p).totalDegree = p.totalDegree := by
  rw [MvPolynomial.totalDegree, totalDegree_def]
  congr 1; ext e; simp [MvPolynomial.mem_support_iff]

@[simp] theorem totalDegree_mvPolynomialEquiv_symm (q : MvPolynomial ι R) :
    ((mvPolynomialEquiv (ι := ι) (R := R)).symm q).totalDegree = q.totalDegree := by
  conv_rhs => rw [← (mvPolynomialEquiv (ι := ι) (R := R)).apply_symm_apply q,
    totalDegree_mvPolynomialEquiv]

end CommSemiringBridge

section RingCenterBridge

variable {ι : Type u} {R : Type v} [Ring R]

/-- Canonical ring homomorphism from `MvPolynomial ι (Subring.center R)` into the untwisted
multivariate skew polynomial ring over a ring `R`. -/
noncomputable def ofMvPolynomialCenter :
    MvPolynomial ι (Subring.center R) →+*
      MvSkewPolynomial (fun _ : ι ↦ RingHom.id R) (fun _ _ _ ↦ rfl) :=
  ofMvPolynomialSubsemiringCenter.comp
    (MvPolynomial.map (Subsemiring.inclusion (Subring.center_toSubsemiring (R := R)).le))

@[simp] theorem ofMvPolynomialCenter_C (z : Subring.center R) :
    ofMvPolynomialCenter (ι := ι) (MvPolynomial.C z) = C (z : R) := by
  simp only [ofMvPolynomialCenter, RingHom.comp_apply, MvPolynomial.map_C,
    ofMvPolynomialSubsemiringCenter_C]; rfl
@[simp] theorem ofMvPolynomialCenter_X (i : ι) :
    ofMvPolynomialCenter (R := R) (MvPolynomial.X i) = X i := by
  simp only [ofMvPolynomialCenter, RingHom.comp_apply, MvPolynomial.map_X,
    ofMvPolynomialSubsemiringCenter_X]
@[simp] theorem coeff_ofMvPolynomialCenter
    (p : MvPolynomial ι (Subring.center R)) (e : ι →₀ ℕ) :
    (ofMvPolynomialCenter p).coeff e = (p.coeff e : R) := by
  simp only [ofMvPolynomialCenter, RingHom.comp_apply, coeff_ofMvPolynomialSubsemiringCenter,
    MvPolynomial.coeff_map]; rfl

end RingCenterBridge

/-! ### 7. Iterated Ore representation, Hilbert Basis Theorem, and domain permanence -/

section IteratedOreAndPermanence

variable {R : Type v}

/-- The multivariate skew polynomial ring in `0` variables is canonically isomorphic to `R`. -/
noncomputable def finZeroEquiv [Semiring R] (σ : Fin 0 → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) : MvSkewPolynomial σ hcomm ≃+* R :=
  RingEquiv.ofRingHom
    (lift (RingHom.id R) Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i _ ↦ Fin.elim0 i))
    C (RingHom.ext fun r ↦ by simp) (ringHom_ext (fun r ↦ by simp) (fun i ↦ Fin.elim0 i))

@[simp] theorem finZeroEquiv_C [Semiring R] (σ : Fin 0 → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (r : R) :
    finZeroEquiv σ hcomm (C r) = r := by
  dsimp [finZeroEquiv]
  exact lift_C (RingHom.id R) Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i _ ↦ Fin.elim0 i) r
@[simp] theorem finZeroEquiv_symm_apply [Semiring R] (σ : Fin 0 → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (r : R) :
    (finZeroEquiv σ hcomm).symm r = C r := by simp [finZeroEquiv]

theorem finZeroEquiv_apply [Semiring R] (σ : Fin 0 → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (p : MvSkewPolynomial σ hcomm) :
    finZeroEquiv σ hcomm p = p.coeff 0 := by
  obtain ⟨r, rfl⟩ : ∃ r : R, C r = p := ⟨p.coeff 0, by
    ext e; rw [show e = 0 from Finsupp.ext fun i ↦ Fin.elim0 i]; simp⟩
  simp

/-- Pairwise commutativity of the initial `n` twists `Fin.init σ`. -/
theorem finInit_comm [NonAssocSemiring R] {n : ℕ} {σ : Fin (n + 1) → R →+* R}
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) :
    ∀ (i j : Fin n) (r : R), Fin.init σ i (Fin.init σ j r) = Fin.init σ j (Fin.init σ i r) :=
  fun i j r ↦ hcomm i.castSucc j.castSucc r

/-- The ring endomorphism on `MvSkewPolynomial (Fin.init σ)` induced by `σ (Fin.last n)`, acting
by `σ (Fin.last n)` on coefficients and fixing each variable `X i`. -/
noncomputable def tailEnd [Semiring R] {n : ℕ} (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) :
    MvSkewPolynomial (Fin.init σ) (finInit_comm hcomm) →+*
      MvSkewPolynomial (Fin.init σ) (finInit_comm hcomm) :=
  lift (C.comp (σ (Fin.last n))) X (fun _ _ ↦ X_commute _ _) fun i r ↦ by
    rw [RingHom.comp_apply, X_mul_C]
    exact congrArg (· * X i) (congrArg C (hcomm i.castSucc (Fin.last n) r))

@[simp] theorem tailEnd_C [Semiring R] {n : ℕ} (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (r : R) :
    tailEnd σ hcomm (C r) = C (σ (Fin.last n) r) := lift_C _ _ _ _ r
@[simp] theorem tailEnd_X [Semiring R] {n : ℕ} (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (i : Fin n) :
    tailEnd σ hcomm (X i) = X i := lift_X _ _ _ _ i

@[simp] theorem tailEnd_monomial [Semiring R] {n : ℕ} (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (e : Fin n →₀ ℕ) (r : R) :
    tailEnd σ hcomm (monomial e r) = monomial e (σ (Fin.last n) r) := by
  rw [monomial_eq_C_mul_prod, map_mul, tailEnd_C, Finset.map_noncommProd, monomial_eq_C_mul_prod]
  exact congrArg (C (σ (Fin.last n) r) * ·)
    (noncommProd_congr_eq rfl (fun i _ ↦ by rw [map_pow, tailEnd_X]) _ _)

@[simp] theorem coeff_tailEnd [Semiring R] {n : ℕ} (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r))
    (p : MvSkewPolynomial (Fin.init σ) (finInit_comm hcomm)) (e : Fin n →₀ ℕ) :
    (tailEnd σ hcomm p).coeff e = σ (Fin.last n) (p.coeff e) := by
  induction p using induction_on with
  | zero => simp
  | monomial e₀ r => rw [tailEnd_monomial, coeff_monomial, coeff_monomial]; split_ifs <;> simp
  | add p q hp hq => simp [hp, hq]

theorem tailEnd_surjective [Semiring R] {n : ℕ} (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r))
    (hsurj : Function.Surjective (σ (Fin.last n))) : Function.Surjective (tailEnd σ hcomm) := by
  intro q; induction q using induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | monomial e r => obtain ⟨r₀, rfl⟩ := hsurj r; exact ⟨monomial e r₀, tailEnd_monomial _ _ _ _⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨p₁, rfl⟩ := h₁; obtain ⟨p₂, rfl⟩ := h₂; exact ⟨p₁ + p₂, map_add _ _ _⟩

theorem tailEnd_injective [Semiring R] {n : ℕ} (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r))
    (hinj : Function.Injective (σ (Fin.last n))) : Function.Injective (tailEnd σ hcomm) := by
  intro p q h; ext e
  exact hinj (by simpa [coeff_tailEnd] using congrArg (fun t ↦ coeff t e) h)

private theorem finInit_eq {n : ℕ} [NonAssocSemiring R] (σ : Fin (n + 1) → R →+* R) (i : Fin n) :
    σ i.castSucc = Fin.init σ i := rfl

private noncomputable def finSuccEmbed {n : ℕ} [Semiring R] (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) :
    MvSkewPolynomial (Fin.init σ) (finInit_comm hcomm) →+* MvSkewPolynomial σ hcomm :=
  rename (σ := Fin.init σ) (hcomm := finInit_comm hcomm) Fin.castSucc (finInit_eq σ)

private theorem finSucc_ore_rel_zero {n : ℕ} [Ring R] (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r))
    (p : MvSkewPolynomial (Fin.init σ) (finInit_comm hcomm)) :
    X (σ := σ) (hcomm := hcomm) (Fin.last n) * finSuccEmbed σ hcomm p =
      finSuccEmbed σ hcomm (tailEnd σ hcomm p) * X (Fin.last n) := by
  induction p using induction_on with
  | zero => simp only [map_zero, mul_zero, zero_mul]
  | monomial e r =>
    dsimp only [finSuccEmbed]
    rw [tailEnd_monomial, rename_monomial, rename_monomial, X_def, monomial_mul_monomial,
      monomial_mul_monomial, mvSkewActionHom_ofAdd_single_one, one_mul, map_one, mul_one,
      add_comm (Finsupp.single (Fin.last n) 1)]
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]

private noncomputable def finSuccSnoc {n : ℕ} [Ring R] (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) :
    Fin (n + 1) → TauCeti.OreExtension (tailEnd σ hcomm).toIntAlgHom 0 :=
  Fin.snoc (α := fun _ ↦ TauCeti.OreExtension (tailEnd σ hcomm).toIntAlgHom 0)
    (fun k : Fin n ↦ TauCeti.OreExtension.C (X k)) TauCeti.OreExtension.X

private theorem finSucc_snoc_comm {n : ℕ} [Ring R] (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (i j : Fin (n + 1)) :
    Commute (finSuccSnoc σ hcomm i) (finSuccSnoc σ hcomm j) := by
  dsimp only [finSuccSnoc]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Fin.snoc_last, Fin.snoc_castSucc, Commute, SemiconjBy,
      TauCeti.OreExtension.X_mul_C, ← TauCeti.OreExtension.C_mul, X_mul_X]

private theorem finSucc_snoc_skew {n : ℕ} [Ring R] (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (i : Fin (n + 1)) (r : R) :
    finSuccSnoc σ hcomm i * (TauCeti.OreExtension.CRingHom.comp C) r =
      (TauCeti.OreExtension.CRingHom.comp C) (σ i r) * finSuccSnoc σ hcomm i := by
  dsimp only [finSuccSnoc]
  cases i using Fin.lastCases with
  | last => simp [Fin.snoc_last, TauCeti.OreExtension.X_mul_C]
  | cast k => simp [Fin.snoc_castSucc, ← TauCeti.OreExtension.C_mul, X_mul_C, Fin.init]

/-- Voskoglou's iterated Ore representation (Theorem 2.4): the `(n + 1)`-variable skew polynomial
ring is canonically isomorphic to the pure-twist Ore extension
`TauCeti.OreExtension (tailEnd σ hcomm).toIntAlgHom 0`. -/
noncomputable def finSuccEquivOre {n : ℕ} [Ring R] (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) :
    MvSkewPolynomial σ hcomm ≃+* TauCeti.OreExtension (tailEnd σ hcomm).toIntAlgHom 0 :=
  let τ := (tailEnd σ hcomm).toIntAlgHom
  let cHom := TauCeti.OreExtension.CRingHom (k := ℤ) (σ := τ) (δ := 0)
  let toOre := lift (σ := σ) (hcomm := hcomm) (cHom.comp C)
    (finSuccSnoc σ hcomm) (finSucc_snoc_comm σ hcomm) (finSucc_snoc_skew σ hcomm)
  let hrel : ∀ p, X (Fin.last n) * finSuccEmbed σ hcomm p =
      finSuccEmbed σ hcomm (τ p) * X (Fin.last n) +
        finSuccEmbed σ hcomm ((0 : TauCeti.SigmaDerivation τ) p) := fun p ↦ by
    rw [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
    exact finSucc_ore_rel_zero σ hcomm p
  let ofOre := TauCeti.OreExtension.lift (k := ℤ) (σ := τ) (δ := 0)
    (finSuccEmbed σ hcomm) (X (Fin.last n)) hrel
  have h_of : ∀ p, ofOre (cHom p) = finSuccEmbed σ hcomm p := fun p ↦ by
    dsimp only [ofOre, cHom]
    rw [TauCeti.OreExtension.CRingHom_eq_C, TauCeti.OreExtension.lift_C]
  have hc : (toOre.comp ofOre).comp cHom = cHom := ringHom_ext
    (fun r ↦ by
      dsimp only [RingHom.comp_apply]; rw [h_of]; dsimp only [finSuccEmbed, toOre]
      rw [rename_C, lift_C]; rfl)
    (fun i ↦ by
      dsimp only [RingHom.comp_apply]; rw [h_of]; dsimp only [finSuccEmbed, toOre]
      rw [rename_X, lift_X]; dsimp only [finSuccSnoc]
      simp [cHom, TauCeti.OreExtension.CRingHom_eq_C])
  RingEquiv.ofRingHom toOre ofOre
    (TauCeti.OreExtension.ringHom_ext (k := ℤ) (σ := τ) (δ := 0)
      (fun p ↦ by
        dsimp only [RingHom.comp_apply, RingHom.id_apply]
        rw [← TauCeti.OreExtension.CRingHom_eq_C (k := ℤ) (σ := τ) (δ := 0)]
        exact DFunLike.congr_fun hc p)
      (by
        dsimp only [RingHom.comp_apply, RingHom.id_apply, toOre, ofOre]
        rw [TauCeti.OreExtension.lift_X, lift_X]; dsimp only [finSuccSnoc]
        rw [Fin.snoc_last]; rfl))
    (ringHom_ext
      (fun r ↦ by
        dsimp only [RingHom.comp_apply, RingHom.id_apply, toOre]
        rw [lift_C, RingHom.comp_apply, h_of]; dsimp only [finSuccEmbed]; rw [rename_C])
      (fun i ↦ by
        dsimp only [RingHom.comp_apply, RingHom.id_apply, toOre, ofOre]
        rw [lift_X]; dsimp only [finSuccSnoc]
        cases i using Fin.lastCases with
        | last => rw [Fin.snoc_last, TauCeti.OreExtension.lift_X]
        | cast i =>
          rw [Fin.snoc_castSucc, TauCeti.OreExtension.lift_C]
          dsimp only [finSuccEmbed]; rw [rename_X]))

@[simp] theorem finSuccEquivOre_C {n : ℕ} [Ring R] (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (r : R) :
    finSuccEquivOre σ hcomm (C r) = TauCeti.OreExtension.C (C r) := by
  dsimp [finSuccEquivOre, RingEquiv.ofRingHom]
  rw [lift_C, RingHom.comp_apply, TauCeti.OreExtension.CRingHom_eq_C]
@[simp] theorem finSuccEquivOre_X_castSucc {n : ℕ} [Ring R] (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) (i : Fin n) :
    finSuccEquivOre σ hcomm (X i.castSucc) = TauCeti.OreExtension.C (X i) := by
  dsimp [finSuccEquivOre, RingEquiv.ofRingHom]; rw [lift_X]; dsimp only [finSuccSnoc]; simp
@[simp] theorem finSuccEquivOre_X_last {n : ℕ} [Ring R] (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) :
    finSuccEquivOre σ hcomm (X (Fin.last n)) = TauCeti.OreExtension.X := by
  dsimp [finSuccEquivOre, RingEquiv.ofRingHom]; rw [lift_X]; dsimp only [finSuccSnoc]; simp
@[simp] theorem finSuccEquivOre_symm_C {n : ℕ} [Ring R] (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r))
    (p : MvSkewPolynomial (Fin.init σ) (finInit_comm hcomm)) :
    (finSuccEquivOre σ hcomm).symm (TauCeti.OreExtension.C p) =
      rename Fin.castSucc (fun _ ↦ rfl) p := by
  dsimp [finSuccEquivOre, RingEquiv.ofRingHom]
  exact TauCeti.OreExtension.lift_C (k := ℤ) (σ := (tailEnd σ hcomm).toIntAlgHom) (δ := 0)
    (finSuccEmbed σ hcomm) (X (Fin.last n)) _ p
@[simp] theorem finSuccEquivOre_symm_X {n : ℕ} [Ring R] (σ : Fin (n + 1) → R →+* R)
    (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)) :
    (finSuccEquivOre σ hcomm).symm TauCeti.OreExtension.X = X (Fin.last n) := by
  dsimp [finSuccEquivOre, RingEquiv.ofRingHom]
  exact TauCeti.OreExtension.lift_X (k := ℤ) (σ := (tailEnd σ hcomm).toIntAlgHom) (δ := 0)
    (finSuccEmbed σ hcomm) (X (Fin.last n)) _

private theorem isNoetherianRing_fin {n : ℕ} [Ring R] [IsNoetherianRing R]
    (σ : Fin n → R →+* R) (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r))
    (hsurj : ∀ i, Function.Surjective (σ i)) : IsNoetherianRing (MvSkewPolynomial σ hcomm) := by
  induction n with
  | zero => exact isNoetherianRing_of_ringEquiv R (finZeroEquiv σ hcomm).symm
  | succ n ih =>
    have _ := ih (Fin.init σ) (finInit_comm hcomm) fun i ↦ hsurj i.castSucc
    have _ := PaperLib.OreExtension.isNoetherianRing (k := ℤ)
      (σ := (tailEnd σ hcomm).toIntAlgHom) (δ := 0)
      (tailEnd_surjective σ hcomm (hsurj (Fin.last n)))
    exact isNoetherianRing_of_ringEquiv _ (finSuccEquivOre σ hcomm).symm

/-- **Multivariate Skew Hilbert Basis Theorem** (Goodearl--Warfield, Theorem 1.17): if `ι` is
finite, `R` is a left Noetherian ring, and every twist `σ i` is surjective, then
`MvSkewPolynomial σ hcomm` is left Noetherian. -/
theorem isNoetherianRing {ι : Type u} [Finite ι] [Ring R] [IsNoetherianRing R]
    {σ : ι → R →+* R} {hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)}
    (hsurj : ∀ i, Function.Surjective (σ i)) : IsNoetherianRing (MvSkewPolynomial σ hcomm) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have _ := isNoetherianRing_fin (σ ∘ e.symm)
    (fun i j r ↦ hcomm (e.symm i) (e.symm j) r) fun i ↦ hsurj (e.symm i)
  exact isNoetherianRing_of_ringEquiv _ (renameEquiv e).symm

private theorem isDomain_fin {n : ℕ} [Ring R] [IsDomain R]
    (σ : Fin n → R →+* R) (hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r))
    (hinj : ∀ i, Function.Injective (σ i)) : IsDomain (MvSkewPolynomial σ hcomm) := by
  induction n with
  | zero =>
    exact Function.Injective.isDomain (finZeroEquiv σ hcomm).toRingHom
      (finZeroEquiv σ hcomm).injective
  | succ n ih =>
    have _ := ih (Fin.init σ) (finInit_comm hcomm) fun i ↦ hinj i.castSucc
    have _ := TauCeti.OreExtension.isDomain (k := ℤ) (τ := (tailEnd σ hcomm).toIntAlgHom)
      (ε := 0) (tailEnd_injective σ hcomm (hinj (Fin.last n)))
    exact Function.Injective.isDomain (finSuccEquivOre σ hcomm).toRingHom
      (finSuccEquivOre σ hcomm).injective

/-- **Domain permanence for multivariate skew polynomial rings**: for any index type `ι`, if `R`
is a domain and every twist `σ i` is injective, then `MvSkewPolynomial σ hcomm` is a domain. -/
theorem isDomain {ι : Type u} [Ring R] [IsDomain R]
    {σ : ι → R →+* R} {hcomm : ∀ i j r, σ i (σ j r) = σ j (σ i r)}
    (hinj : ∀ i, Function.Injective (σ i)) : IsDomain (MvSkewPolynomial σ hcomm) := by
  classical
  have : NoZeroDivisors (MvSkewPolynomial σ hcomm) := ⟨fun {p q} hpq ↦ by
    let s : Finset ι := p.support.biUnion Finsupp.support ∪ q.support.biUnion Finsupp.support
    let σs : s → R →+* R := fun i ↦ σ i.1
    have hcomms : ∀ (i j : s) r, σs i (σs j r) = σs j (σs i r) := fun i j r ↦ hcomm i.1 j.1 r
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
    have _ := isDomain_fin (σs ∘ e.symm)
      (fun i j r ↦ hcomms (e.symm i) (e.symm j) r) fun i ↦ hinj (e.symm i).1
    have _ : IsDomain (MvSkewPolynomial σs hcomms) :=
      Function.Injective.isDomain (renameEquiv (σ := σs) (hcomm := hcomms) e).toRingHom
        (renameEquiv (σ := σs) (hcomm := hcomms) e).injective
    let emb : MvSkewPolynomial σs hcomms →+* MvSkewPolynomial σ hcomm :=
      rename Subtype.val fun _ ↦ rfl
    have hemb_inj : Function.Injective emb := rename_injective Subtype.val Subtype.val_injective _
    have hlift (t : MvSkewPolynomial σ hcomm) (ht : ∀ e ∈ t.support, e.support ⊆ s) :
        ∃ t' : MvSkewPolynomial σs hcomms, emb t' = t := by
      refine ⟨∑ e ∈ t.support, monomial (e.subtypeDomain (· ∈ s)) (coeff t e), ?_⟩
      rw [map_sum]; conv_rhs => rw [t.as_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [rename_monomial]
      refine congrArg (monomial · (coeff t e)) (Finsupp.ext fun i ↦ ?_)
      by_cases hi : i ∈ s
      · exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨i, hi⟩
      · rw [Finsupp.mapDomain_of_notMem_range]
        · exact (Finsupp.notMem_support_iff.mp fun hm ↦ hi (ht e he hm)).symm
        · rintro ⟨⟨j, hj⟩, rfl⟩; exact hi hj
    obtain ⟨p', hp'⟩ := hlift p fun e he i hi ↦
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, hi⟩)
    obtain ⟨q', hq'⟩ := hlift q fun e he i hi ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hi⟩)
    have hpq' : p' * q' = 0 := hemb_inj (by rw [map_mul, hp', hq', hpq, map_zero])
    exact (eq_zero_or_eq_zero_of_mul_eq_zero hpq').imp
      (fun h ↦ hp'.symm.trans (by rw [h, map_zero]))
      (fun h ↦ hq'.symm.trans (by rw [h, map_zero]))⟩
  exact NoZeroDivisors.to_isDomain _

end IteratedOreAndPermanence

/-! ### 8. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Pair of commuting twists on `ℂ`: complex conjugation in variable `0` and identity in `1`. -/
def complexConjTwists : Fin 2 → ℂ →+* ℂ := ![starRingEnd ℂ, RingHom.id ℂ]

/-- The twists `complexConjTwists` commute pairwise. -/
theorem complexConjTwists_comm (i j : Fin 2) (z : ℂ) :
    complexConjTwists i (complexConjTwists j z) =
      complexConjTwists j (complexConjTwists i z) := by fin_cases i <;> fin_cases j <;> rfl

/-- Positive non-vacuity witness: the `2`-variable skew polynomial ring over `ℂ` twisted by
`(starRingEnd ℂ, RingHom.id ℂ)` is a noncommutative left Noetherian domain. -/
private theorem complexConjTwist_witness :
    IsNoetherianRing (MvSkewPolynomial complexConjTwists complexConjTwists_comm) ∧
      IsDomain (MvSkewPolynomial complexConjTwists complexConjTwists_comm) ∧
      X (σ := complexConjTwists) (hcomm := complexConjTwists_comm) 0 * C Complex.I ≠
        C Complex.I * X (σ := complexConjTwists) (hcomm := complexConjTwists_comm) 0 := by
  have hinv : ∀ i : Fin 2, Function.Involutive (complexConjTwists i) := fun i z ↦ by
    fin_cases i <;> [exact starRingEnd_self_apply z; rfl]
  refine ⟨isNoetherianRing fun i ↦ (hinv i).surjective,
    isDomain fun i ↦ (hinv i).injective, fun h ↦ ?_⟩
  have hc := congrArg (fun p ↦ coeff p (Finsupp.single 0 1)) h
  rw [X_mul_C, X_def, C_mul_monomial, C_mul_monomial, coeff_monomial_self,
    coeff_monomial_self] at hc
  change starRingEnd ℂ Complex.I * 1 = Complex.I * 1 at hc
  simp only [mul_one, Complex.conj_I] at hc
  have h2 : (2 : ℂ) * Complex.I = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero.mp hc]
  exact (mul_eq_zero.mp h2).elim two_ne_zero Complex.I_ne_zero

/-- Negative Hilbert Basis sharpness witness: an infinitely generated untwisted polynomial ring
over `ℚ` is not left Noetherian. -/
theorem not_isNoetherianRing_nat_rat :
    ¬ IsNoetherianRing (MvSkewPolynomial (fun _ : ℕ ↦ RingHom.id ℚ) (fun _ _ _ ↦ rfl)) :=
  fun _ ↦ MvPolynomial.not_isNoetherianRing ℕ ℚ
    (isNoetherianRing_of_ringEquiv _ (mvPolynomialEquiv (ι := ℕ) (R := ℚ)))

/-- Negative domain-permanence sharpness witness: twisting `ℚ[t]` by evaluation at `0` destroys
the domain property even though `ℚ[t]` is a domain. -/
theorem not_isDomain_poly_evalZero :
    ¬ IsDomain
      (MvSkewPolynomial (fun _ : Fin 1 ↦ Polynomial.C.comp (Polynomial.evalRingHom (0 : ℚ)))
        (fun _ _ _ ↦ rfl)) := by
  intro _
  let σ : Fin 1 → Polynomial ℚ →+* Polynomial ℚ :=
    fun _ ↦ Polynomial.C.comp (Polynomial.evalRingHom (0 : ℚ))
  have hmul : X (σ := σ) (hcomm := fun _ _ _ ↦ rfl) 0 * C Polynomial.X = 0 := by
    rw [X_mul_C]; simp [σ]
  exact (mul_eq_zero.mp hmul).elim (X_ne_zero (σ := σ) (hcomm := fun _ _ _ ↦ rfl) 0)
    fun hC ↦ Polynomial.X_ne_zero (C_injective (hC.trans (map_zero _).symm))

end Witnesses

end MvSkewPolynomial

end PaperLib.SkewPolynomial
