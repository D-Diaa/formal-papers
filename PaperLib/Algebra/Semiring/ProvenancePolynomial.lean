module

public import PaperLib.Algebra.Semiring.Provenance
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Defs
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Provenance Polynomial Semirings: Lineage, Why-, Absorptive, and Positive Boolean Polynomials

Constructive development and universal mapping properties of the four provenance polynomial
semirings over an indeterminate set `X`:

1. **Lineage / Boolean Polynomial Semiring `ProvenanceSemiring.BoolPoly X`** ($\mathbb{B}[X]$):
   multivariate polynomials over `BoolSemiring`, initial among additively idempotent
   commutative semirings equipped with a variable valuation `X → K`, together with variable
   renaming `BoolPoly.rename`.
2. **Why-Polynomial Semiring `ProvenanceSemiring.WhyPoly X`** ($\mathbb{W}[X]$):
   the commutative monoid semiring over `BoolSemiring` of finite variable sets
   `WhyMonomial X` under union, initial among additively idempotent commutative semirings equipped
   with an idempotent valuation `f : X → K` (`∀ x, f x * f x = f x`) via `WhyPoly.evalHomOfIdem`
   (and in particular for any valuation into a fully idempotent commutative semiring via
   `WhyPoly.evalHom`), together with zero-annihilating substitution `WhyPoly.evalZeroHom`,
   coefficient invariance (`WhyPoly.coeff_evalZeroHom_perm`, `WhyPoly.coeff_evalZeroHom_id`), and
   variable-annihilating permutation separating pairs `WhyPoly.exists_restrictPermHom_ne`.
3. **Absorptive Polynomial Semiring `ProvenanceSemiring.SorpPoly X`** ($\mathbb{S}[X]$):
   the ring quotient of `MvPolynomial X ℕ` by the absorption congruence `u + u * v = u`,
   initial among absorptive commutative semirings equipped with `X → K`, together with the
   upward-closed monomial filter representation `SorpPoly.toMonomialFilter` witnessing
   non-absorption of cross terms (`SorpPoly.sq_add_sq_ne`).
4. **Positive Boolean Polynomial Semiring `ProvenanceSemiring.PosBoolPoly X`**
   ($\mathrm{PosBool}[X]$): the ring quotient of `WhyPoly X` by the absorption congruence
   `u + u * v = u`, initial among absorptive, fully idempotent commutative semirings equipped
   with `X → K`, together with the diagonal Boolean separating family
   `PosBoolPoly.exists_evalBoolHom_ne`.

## Main declarations

* `ProvenanceSemiring.BoolPoly`, `ProvenanceSemiring.BoolPoly.X`,
  `ProvenanceSemiring.BoolPoly.C`, `ProvenanceSemiring.BoolPoly.coeff`,
  `ProvenanceSemiring.BoolPoly.evalHom`, `ProvenanceSemiring.BoolPoly.ringHom_ext`,
  `ProvenanceSemiring.BoolPoly.rename`.
* `ProvenanceSemiring.WhyMonomial`, `ProvenanceSemiring.WhyPoly`,
  `ProvenanceSemiring.WhyPoly.X`, `ProvenanceSemiring.WhyPoly.coeff`,
  `ProvenanceSemiring.WhyPoly.support`, `ProvenanceSemiring.WhyPoly.eq_sum_single`,
  `ProvenanceSemiring.WhyPoly.single_eq_prod`, `ProvenanceSemiring.WhyPoly.evalHomOfIdem`,
  `ProvenanceSemiring.WhyPoly.evalHom`, `ProvenanceSemiring.WhyPoly.ringHom_ext`,
  `ProvenanceSemiring.WhyPoly.evalZeroHom`, `ProvenanceSemiring.WhyPoly.restrictPerm`,
  `ProvenanceSemiring.WhyPoly.restrictId`, `ProvenanceSemiring.WhyPoly.restrictPerm_bijOn`,
  `ProvenanceSemiring.WhyPoly.coeff_evalZeroHom_perm`,
  `ProvenanceSemiring.WhyPoly.coeff_evalZeroHom_id`,
  `ProvenanceSemiring.WhyPoly.exists_restrictPermHom_ne`.
* `ProvenanceSemiring.SorpRel`, `ProvenanceSemiring.SorpPoly`,
  `ProvenanceSemiring.SorpPoly.X`, `ProvenanceSemiring.SorpPoly.evalHom`,
  `ProvenanceSemiring.SorpPoly.ringHom_ext`, `ProvenanceSemiring.MonomialFilter`,
  `ProvenanceSemiring.SorpPoly.toMonomialFilter`, `ProvenanceSemiring.SorpPoly.sq_add_sq_ne`.
* `ProvenanceSemiring.PosBoolRel`, `ProvenanceSemiring.PosBoolPoly`,
  `ProvenanceSemiring.PosBoolPoly.X`, `ProvenanceSemiring.PosBoolPoly.evalHom`,
  `ProvenanceSemiring.PosBoolPoly.ringHom_ext`, `ProvenanceSemiring.PosBoolPoly.evalBoolHom`,
  `ProvenanceSemiring.PosBoolPoly.exists_evalBoolHom_ne`.
-/

@[expose] public section

namespace ProvenanceSemiring

section BooleanPolynomials

/-- The lineage (Boolean polynomial) semiring `𝔹[X] = MvPolynomial X BoolSemiring`. -/
abbrev BoolPoly (X : Type*) : Type _ :=
  MvPolynomial X BoolSemiring

namespace BoolPoly

instance instIsAddIdempotent {V : Type*} : IsAddIdempotent (BoolPoly V) where
  add_idem p := by
    ext m
    simp

/-- Indeterminate variable `BoolPoly.X x` in `BoolPoly V`. -/
noncomputable def X {V : Type*} (x : V) : BoolPoly V :=
  MvPolynomial.X x

/-- Constant polynomial `BoolPoly.C b` in `BoolPoly V`. -/
noncomputable def C {V : Type*} (b : BoolSemiring) : BoolPoly V :=
  MvPolynomial.C b

/-- Monomial coefficient extraction on `BoolPoly V`. -/
noncomputable def coeff {V : Type*} (m : V →₀ ℕ) (p : BoolPoly V) : BoolSemiring :=
  AddMonoidAlgebra.coeff p m

/-- Coefficient of `0` in `BoolPoly V` is `0`. -/
@[simp]
theorem coeff_zero {V : Type*} (m : V →₀ ℕ) : coeff m (0 : BoolPoly V) = 0 :=
  rfl

/-- Coefficient of a sum in `BoolPoly V` is the sum of coefficients. -/
@[simp]
theorem coeff_add {V : Type*} (m : V →₀ ℕ) (p q : BoolPoly V) :
    coeff m (p + q) = coeff m p + coeff m q :=
  rfl

/-- Coefficient of a constant polynomial `C b` in `BoolPoly V`. -/
@[simp]
theorem coeff_C {V : Type*} [DecidableEq V] (b : BoolSemiring) (m : V →₀ ℕ) :
    coeff m (C b) = if m = 0 then b else 0 := by
  simp [coeff, C, eq_comm]

/-- Coefficient of an indeterminate `X x` in `BoolPoly V`. -/
@[simp]
theorem coeff_X {V : Type*} [DecidableEq V] (x : V) (m : V →₀ ℕ) :
    coeff m (X x) = if m = Finsupp.single x 1 then 1 else 0 := by
  simpa [coeff, X, eq_comm] using (MvPolynomial.coeff_X (R := BoolSemiring) x m)

/-- Coefficient extensionality for `BoolPoly V`. -/
@[ext]
theorem ext {V : Type*} {p q : BoolPoly V} (h : ∀ m, coeff m p = coeff m q) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

/-- Universal evaluation homomorphism `BoolPoly V →+* K` induced by `f : V → K` into any
additively idempotent commutative semiring `K`. -/
noncomputable def evalHom {V K : Type*} [CommSemiring K] [IsAddIdempotent K] (f : V → K) :
    BoolPoly V →+* K :=
  MvPolynomial.eval₂Hom (BoolSemiring.toIdempotentHom K) f

/-- Evaluation of `BoolPoly.evalHom f` on an indeterminate `X x`. -/
@[simp]
theorem evalHom_X {V K : Type*} [CommSemiring K] [IsAddIdempotent K] (f : V → K) (x : V) :
    evalHom f (X x) = f x :=
  MvPolynomial.eval₂Hom_X' (BoolSemiring.toIdempotentHom K) f x

/-- Evaluation of `BoolPoly.evalHom f` on a constant `C b`. -/
@[simp]
theorem evalHom_C {V K : Type*} [CommSemiring K] [IsAddIdempotent K] (f : V → K)
    (b : BoolSemiring) :
    evalHom f (C b) = BoolSemiring.toIdempotentHom K b :=
  MvPolynomial.eval₂Hom_C (BoolSemiring.toIdempotentHom K) f b

/-- Uniqueness of semiring homomorphisms out of `BoolPoly V` determined by their values on
indeterminates `X x`. -/
@[ext]
theorem ringHom_ext {V K : Type*} [CommSemiring K] {f g : BoolPoly V →+* K}
    (h : ∀ x, f (X x) = g (X x)) : f = g := by
  apply MvPolynomial.ringHom_ext
  · intro b
    exact DFunLike.congr_fun
      (BoolSemiring.ringHom_ext (f := f.comp MvPolynomial.C) (g := g.comp MvPolynomial.C)) b
  · exact h

/-- Variable renaming homomorphism `BoolPoly V →+* BoolPoly W` induced by `f : V → W`. -/
noncomputable def rename {V W : Type*} (f : V → W) : BoolPoly V →+* BoolPoly W :=
  (MvPolynomial.rename f : MvPolynomial V BoolSemiring →ₐ[BoolSemiring]
    MvPolynomial W BoolSemiring).toRingHom

/-- Action of `BoolPoly.rename f` on an indeterminate `X x`. -/
@[simp]
theorem rename_X {V W : Type*} (f : V → W) (x : V) : rename f (X x) = X (f x) :=
  MvPolynomial.rename_X f x

/-- Action of `BoolPoly.rename f` on a constant `C b`. -/
@[simp]
theorem rename_C {V W : Type*} (f : V → W) (b : BoolSemiring) : rename f (C b) = C b :=
  MvPolynomial.rename_C f b

end BoolPoly

end BooleanPolynomials

section WhyPolynomials

/-- Square-free monomials (witness sets) `WhyMonomial X` represented by finite subsets
`vars : Finset X` under union. -/
@[ext]
structure WhyMonomial (X : Type*) : Type _ where
  /-- Underlying finite set of variables appearing in the monomial. -/
  vars : Finset X

namespace WhyMonomial

instance instZero {X : Type*} : Zero (WhyMonomial X) :=
  ⟨⟨∅⟩⟩

noncomputable instance instAdd {X : Type*} : Add (WhyMonomial X) where
  add a b := by
    classical
    exact ⟨a.vars ∪ b.vars⟩

/-- Variable set of the identity monomial `0` is `∅`. -/
@[simp]
theorem zero_vars {X : Type*} : (0 : WhyMonomial X).vars = ∅ :=
  rfl

/-- Variable set of the monomial product `a + b` is `a.vars ∪ b.vars`. -/
@[simp]
theorem add_vars {X : Type*} [DecidableEq X] (a b : WhyMonomial X) :
    (a + b).vars = a.vars ∪ b.vars := by
  ext x
  dsimp [HAdd.hAdd, Add.add]
  simp only [Finset.mem_union]

/-- Idempotence of monomial multiplication in `WhyMonomial X`: `a + a = a`. -/
@[simp]
theorem add_self {X : Type*} (a : WhyMonomial X) : a + a = a := by
  classical
  exact WhyMonomial.ext (Finset.union_self a.vars)

noncomputable instance instAddCommMonoid {X : Type*} : AddCommMonoid (WhyMonomial X) where
  add := (· + ·)
  add_assoc a b c := by
    classical
    exact WhyMonomial.ext (Finset.union_assoc a.vars b.vars c.vars)
  zero := 0
  zero_add a := by
    classical
    exact WhyMonomial.ext (Finset.empty_union a.vars)
  add_zero a := by
    classical
    exact WhyMonomial.ext (Finset.union_empty a.vars)
  nsmul := nsmulRec
  add_comm a b := by
    classical
    exact WhyMonomial.ext (Finset.union_comm a.vars b.vars)

instance instDecidableEq {X : Type*} [DecidableEq X] : DecidableEq (WhyMonomial X) :=
  fun a b ↦ decidable_of_iff (a.vars = b.vars) WhyMonomial.ext_iff.symm

end WhyMonomial

/-- The why-provenance polynomial semiring `𝕎[X] = BoolSemiring[WhyMonomial X]`. -/
abbrev WhyPoly (X : Type*) : Type _ :=
  AddMonoidAlgebra BoolSemiring (WhyMonomial X)

namespace WhyPoly

instance instIsAddIdempotent {V : Type*} : IsAddIdempotent (WhyPoly V) where
  add_idem p := by
    ext m
    simp

/-- Indeterminate variable `WhyPoly.X x` in `WhyPoly V`, corresponding to `{x}`. -/
noncomputable def X {V : Type*} (x : V) : WhyPoly V :=
  AddMonoidAlgebra.single ⟨{x}⟩ 1

/-- Multiplicative idempotence of indeterminates in `WhyPoly V`: `X x * X x = X x`. -/
@[simp]
theorem X_mul_X {V : Type*} (x : V) : X x * X x = X x := by
  rw [X, AddMonoidAlgebra.single_mul_single, one_mul, WhyMonomial.add_self]

/-- Support of `p : WhyPoly V` as a finite set of witness monomials `WhyMonomial V`. -/
noncomputable def support {V : Type*} (p : WhyPoly V) : Finset (WhyMonomial V) :=
  (AddMonoidAlgebra.coeff p).support

/-- Coefficient of a finite witness set `s : Finset V` in `p : WhyPoly V`. -/
noncomputable def coeff {V : Type*} (s : Finset V) (p : WhyPoly V) : BoolSemiring :=
  AddMonoidAlgebra.coeff p ⟨s⟩

/-- Coefficient of `0` in `WhyPoly V` is `0`. -/
@[simp]
theorem coeff_zero {V : Type*} (s : Finset V) : coeff s (0 : WhyPoly V) = 0 :=
  rfl

/-- Coefficient of a sum in `WhyPoly V` is the sum of coefficients. -/
@[simp]
theorem coeff_add {V : Type*} (s : Finset V) (p q : WhyPoly V) :
    coeff s (p + q) = coeff s p + coeff s q :=
  rfl

/-- Coefficient of a single monomial term in `WhyPoly V`. -/
@[simp]
theorem coeff_single {V : Type*} [DecidableEq V] (s t : Finset V) (b : BoolSemiring) :
    coeff s (AddMonoidAlgebra.single (⟨t⟩ : WhyMonomial V) b) = if t = s then b else 0 := by
  simp only [coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, WhyMonomial.mk.injEq]

/-- Witness-set extensionality for `WhyPoly V`. -/
@[ext]
theorem ext {V : Type*} {p q : WhyPoly V} (h : ∀ s, coeff s p = coeff s q) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ h m.vars)

/-- Every element `p : WhyPoly V` is the finite sum of unit monomials over its support. -/
theorem eq_sum_single {V : Type*} (p : WhyPoly V) :
    p = ∑ s ∈ p.support, AddMonoidAlgebra.single s 1 := by
  conv_lhs =>
    rw [← AddMonoidAlgebra.ofCoeff_coeff p, ← Finsupp.sum_single (AddMonoidAlgebra.coeff p)]
  rw [Finsupp.sum, AddMonoidAlgebra.ofCoeff_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [AddMonoidAlgebra.ofCoeff_single]
  rcases BoolSemiring.eq_zero_or_eq_one (AddMonoidAlgebra.coeff p s) with h0 | h1
  · exact absurd h0 (Finsupp.mem_support_iff.mp hs)
  · rw [h1]

/-- Unit monomial `AddMonoidAlgebra.single ⟨s⟩ 1` factors as the product of indeterminates
`∏ x ∈ s, X x`. -/
theorem single_eq_prod {V : Type*} (s : Finset V) :
    AddMonoidAlgebra.single (⟨s⟩ : WhyMonomial V) (1 : BoolSemiring) = ∏ x ∈ s, X x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih, X, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1

private theorem prod_union_of_idem {ι K : Type*} [DecidableEq ι] [CommMonoid K]
    (s t : Finset ι) {f : ι → K} (hf : ∀ x, f x * f x = f x) :
    ∏ x ∈ s ∪ t, f x = (∏ x ∈ s, f x) * ∏ x ∈ t, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_union]
    by_cases hat : a ∈ t
    · have hmem : a ∈ s ∪ t := Finset.mem_union_right s hat
      rw [Finset.insert_eq_of_mem hmem, Finset.prod_insert ha, ih,
        ← Finset.mul_prod_erase t f hat]
      calc (∏ x ∈ s, f x) * (f a * ∏ x ∈ t.erase a, f x)
          = f a * ((∏ x ∈ s, f x) * ∏ x ∈ t.erase a, f x) := mul_left_comm _ _ _
        _ = (f a * f a) * ((∏ x ∈ s, f x) * ∏ x ∈ t.erase a, f x) := by rw [hf a]
        _ = (f a * ∏ x ∈ s, f x) * (f a * ∏ x ∈ t.erase a, f x) := by ac_rfl
    · have hnot : a ∉ s ∪ t := Finset.notMem_union.mpr ⟨ha, hat⟩
      rw [Finset.prod_insert hnot, Finset.prod_insert ha, ih, mul_assoc]

/-- Universal evaluation homomorphism `WhyPoly V →+* K` induced by an idempotent valuation
`f : V → K` (`∀ x, f x * f x = f x`) into any additively idempotent commutative semiring `K`. -/
@[no_expose] noncomputable def evalHomOfIdem {V K : Type*} [CommSemiring K] [IsAddIdempotent K]
    (f : V → K) (hf : ∀ x, f x * f x = f x) : WhyPoly V →+* K :=
  let g : Multiplicative (WhyMonomial V) →* K :=
    { toFun := fun m ↦ ∏ x ∈ (Multiplicative.toAdd m).vars, f x
      map_one' := by simp
      map_mul' := fun m₁ m₂ ↦ by
        classical
        exact prod_union_of_idem (Multiplicative.toAdd m₁).vars
          (Multiplicative.toAdd m₂).vars hf }
  AddMonoidAlgebra.liftNCRingHom (BoolSemiring.toIdempotentHom K) g (fun _ _ ↦ Commute.all _ _)

/-- Evaluation of `WhyPoly.evalHomOfIdem f hf` on an indeterminate `X x`. -/
@[simp]
theorem evalHomOfIdem_X {V K : Type*} [CommSemiring K] [IsAddIdempotent K]
    (f : V → K) (hf : ∀ x, f x * f x = f x) (x : V) :
    evalHomOfIdem f hf (X x) = f x := by
  rw [X, evalHomOfIdem, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  change (∏ y ∈ ({x} : Finset V), f y) = f x
  simp

/-- Evaluation homomorphism `WhyPoly V →+* K` induced by any valuation `f : V → K` into a
fully idempotent commutative semiring `K`, specializing `WhyPoly.evalHomOfIdem`. -/
noncomputable def evalHom {V K : Type*} [CommSemiring K] [IsFullyIdempotent K]
    (f : V → K) : WhyPoly V →+* K :=
  evalHomOfIdem f (fun x ↦ mul_self_eq (f x))

/-- Evaluation of `WhyPoly.evalHom f` on an indeterminate `X x`. -/
@[simp]
theorem evalHom_X {V K : Type*} [CommSemiring K] [IsFullyIdempotent K] (f : V → K) (x : V) :
    evalHom f (X x) = f x :=
  evalHomOfIdem_X f (fun x ↦ mul_self_eq (f x)) x

/-- Uniqueness of semiring homomorphisms out of `WhyPoly V` determined by their values on
indeterminates `X x`. -/
@[ext]
theorem ringHom_ext {V K : Type*} [CommSemiring K] {f g : WhyPoly V →+* K}
    (h : ∀ x, f (X x) = g (X x)) : f = g := by
  refine DFunLike.ext f g fun p ↦ ?_
  rw [eq_sum_single p, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : AddMonoidAlgebra.single m (1 : BoolSemiring) = ∏ x ∈ m.vars, X x :=
    single_eq_prod m.vars
  rw [hm, map_prod, map_prod]
  exact Finset.prod_congr rfl fun x _ ↦ h x

/-- Zero-annihilating variable substitution `WhyPoly V →+* WhyPoly W` sending `X x` to `X y`
when `f x = some y` and to `0` when `f x = none`. -/
noncomputable def evalZeroHom {V W : Type*} (f : V → Option W) :
    WhyPoly V →+* WhyPoly W :=
  evalHomOfIdem (fun x ↦ match f x with | some y => X y | none => 0)
    (fun x ↦ by cases f x with | none => exact zero_mul 0 | some y => exact X_mul_X y)

/-- Action of `WhyPoly.evalZeroHom f` on `X x` when `f x = some y`. -/
@[simp]
theorem evalZeroHom_X_some {V W : Type*} {f : V → Option W} {x : V} {y : W}
    (h : f x = some y) :
    evalZeroHom f (X x) = X y := by
  rw [evalZeroHom, evalHomOfIdem_X, h]

/-- Action of `WhyPoly.evalZeroHom f` on `X x` when `f x = none`. -/
@[simp]
theorem evalZeroHom_X_none {V W : Type*} {f : V → Option W} {x : V} (h : f x = none) :
    evalZeroHom f (X x) = 0 := by
  rw [evalZeroHom, evalHomOfIdem_X, h]

private theorem exists_pos_pow_mem {V : Type*} [Finite V] (σ : Equiv.Perm V)
    {Y : Finset V} {x : V} (hx : x ∈ Y) :
    ∃ r : ℕ, 0 < r ∧ (σ ^ r) x ∈ Y := by
  refine ⟨orderOf σ, orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ), ?_⟩
  simpa [pow_orderOf_eq_one] using hx

/-- Restriction of a permutation `σ : Equiv.Perm V` to a subset `Y : Finset V` by first return
map on `Y` and annihilation (`none`) outside `Y`. -/
@[no_expose] noncomputable def restrictPerm {V : Type*} [Fintype V] (σ : Equiv.Perm V)
    (Y : Finset V) (x : V) : Option V := by
  classical
  exact if hx : x ∈ Y then some ((σ ^ Nat.find (exists_pos_pow_mem σ hx)) x) else none

/-- Restriction of the identity map to a subset `Y : Finset V` (`some x` on `Y`, `none`
outside `Y`). -/
noncomputable def restrictId {V : Type*} (Y : Finset V) (x : V) : Option V := by
  classical
  exact if x ∈ Y then some x else none

/-- For `x ∈ Y`, `restrictPerm σ Y x` returns `some ((σ ^ r) x)` where `r ≥ 1` is the least
positive iterate returning to `Y`. -/
theorem restrictPerm_of_mem {V : Type*} [Fintype V] (σ : Equiv.Perm V)
    {Y : Finset V} {x : V} (hx : x ∈ Y) :
    ∃ r : ℕ, 0 < r ∧ (σ ^ r) x ∈ Y ∧
      (∀ k < r, ¬ (0 < k ∧ (σ ^ k) x ∈ Y)) ∧
      restrictPerm σ Y x = some ((σ ^ r) x) := by
  classical
  refine ⟨Nat.find (exists_pos_pow_mem σ hx),
    (Nat.find_spec (exists_pos_pow_mem σ hx)).1,
    (Nat.find_spec (exists_pos_pow_mem σ hx)).2,
    fun k hk ↦ Nat.find_min (exists_pos_pow_mem σ hx) hk, ?_⟩
  unfold restrictPerm
  split_ifs
  rfl

/-- For `x ∉ Y`, `restrictPerm σ Y x = none`. -/
theorem restrictPerm_of_notMem {V : Type*} [Fintype V] (σ : Equiv.Perm V)
    {Y : Finset V} {x : V} (hx : x ∉ Y) :
    restrictPerm σ Y x = none := by
  classical
  unfold restrictPerm
  split_ifs
  rfl

/-- For `x ∈ Y`, `restrictId Y x = some x`. -/
theorem restrictId_of_mem {V : Type*} {Y : Finset V} {x : V} (hx : x ∈ Y) :
    restrictId Y x = some x := by
  classical
  unfold restrictId
  split_ifs
  rfl

/-- For `x ∉ Y`, `restrictId Y x = none`. -/
theorem restrictId_of_notMem {V : Type*} {Y : Finset V} {x : V} (hx : x ∉ Y) :
    restrictId Y x = none := by
  classical
  unfold restrictId
  split_ifs
  rfl

private theorem perm_firstHit_inj {V : Type*} (σ : Equiv.Perm V) (Y : Finset V)
    {x₁ x₂ : V} (hx₁ : x₁ ∈ Y) (hx₂ : x₂ ∈ Y) {r₁ r₂ : ℕ}
    (hr₁_pos : 0 < r₁) (hr₁_min : ∀ k < r₁, ¬ (0 < k ∧ (σ ^ k) x₁ ∈ Y))
    (hr₂_pos : 0 < r₂) (hr₂_min : ∀ k < r₂, ¬ (0 < k ∧ (σ ^ k) x₂ ∈ Y))
    (heq : (σ ^ r₁) x₁ = (σ ^ r₂) x₂) :
    x₁ = x₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hstep : (σ ^ (r₂ - r₁)) x₂ = x₁ := by
      apply (σ ^ r₁).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
    exact absurd ⟨Nat.sub_pos_of_lt hlt, hstep ▸ hx₁⟩
      (hr₂_min (r₂ - r₁) (Nat.sub_lt hr₂_pos hr₁_pos))
  · exact (σ ^ r₁).injective heq
  · have hstep : (σ ^ (r₁ - r₂)) x₁ = x₂ := by
      apply (σ ^ r₂).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, heq]
    exact absurd ⟨Nat.sub_pos_of_lt hgt, hstep ▸ hx₂⟩
      (hr₁_min (r₁ - r₂) (Nat.sub_lt hr₁_pos hr₂_pos))

/-- The first-return map `x ↦ (restrictPerm σ Y x).getD x` is a bijection from `Y` to `Y`. -/
theorem restrictPerm_bijOn {V : Type*} [Fintype V] (σ : Equiv.Perm V) (Y : Finset V) :
    Set.BijOn (fun x ↦ (restrictPerm σ Y x).getD x) (Y : Set V) (Y : Set V) := by
  have hmaps : Set.MapsTo (fun x ↦ (restrictPerm σ Y x).getD x) (Y : Set V) (Y : Set V) := by
    intro x hx
    change x ∈ Y at hx
    obtain ⟨r, _, hmem, _, hsome⟩ := restrictPerm_of_mem σ hx
    dsimp only
    rw [hsome, Option.getD_some]
    exact hmem
  have hinj : Set.InjOn (fun x ↦ (restrictPerm σ Y x).getD x) (Y : Set V) := by
    intro x₁ hx₁ x₂ hx₂ heq
    change x₁ ∈ Y at hx₁
    change x₂ ∈ Y at hx₂
    obtain ⟨r₁, hr₁_pos, _, hr₁_min, hsome₁⟩ := restrictPerm_of_mem σ hx₁
    obtain ⟨r₂, hr₂_pos, _, hr₂_min, hsome₂⟩ := restrictPerm_of_mem σ hx₂
    dsimp only at heq
    rw [hsome₁, hsome₂, Option.getD_some, Option.getD_some] at heq
    exact perm_firstHit_inj σ Y hx₁ hx₂ hr₁_pos hr₁_min hr₂_pos hr₂_min heq
  exact (Y.finite_toSet.injOn_iff_bijOn_of_mapsTo hmaps).mp hinj

private theorem coeff_evalZeroHom_perm {V : Type*} [Fintype V] (σ : Equiv.Perm V)
    (Y : Finset V) (p : WhyPoly V) :
    coeff Y (evalZeroHom (restrictPerm σ Y) p) = coeff Y p := by
  classical
  let τ : V → V := fun x ↦ (restrictPerm σ Y x).getD x
  have hbij := restrictPerm_bijOn σ Y
  have himg_Y : (Y.image τ : Set V) = Y := by
    simpa [τ] using hbij.image_eq
  have hterm : ∀ m : WhyMonomial V,
      coeff Y (evalZeroHom (restrictPerm σ Y) (AddMonoidAlgebra.single m 1)) =
        if m = ⟨Y⟩ then 1 else 0 := by
    rintro ⟨S⟩
    rw [single_eq_prod, map_prod]
    by_cases hSY : S ⊆ Y
    · have hprod : (∏ x ∈ S, evalZeroHom (restrictPerm σ Y) (X x)) =
          AddMonoidAlgebra.single (⟨S.image τ⟩ : WhyMonomial V) 1 := by
        rw [single_eq_prod, Finset.prod_image (hbij.injOn.mono hSY)]
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        obtain ⟨r, _, _, _, hsome⟩ := restrictPerm_of_mem σ (hSY hx)
        have hsome' : restrictPerm σ Y x = some (τ x) := by
          simp only [τ, hsome, Option.getD_some]
        exact evalZeroHom_X_some hsome'
      rw [hprod, coeff_single]
      have himg : S.image τ = Y ↔ S = Y := by
        constructor
        · intro h
          refine Finset.eq_of_subset_of_card_le hSY ?_
          rw [← h, Finset.card_image_of_injOn (hbij.injOn.mono hSY)]
        · rintro rfl
          exact Finset.coe_injective himg_Y
      by_cases hS : S = Y
      · subst hS
        simp [himg.mpr rfl]
      · have himg_ne : S.image τ ≠ Y := mt himg.mp hS
        have hm_ne : (⟨S⟩ : WhyMonomial V) ≠ ⟨Y⟩ := fun h ↦ hS (WhyMonomial.mk.inj h)
        simp [himg_ne, hm_ne]
    · obtain ⟨x₀, hx₀S, hx₀Y⟩ := Finset.not_subset.mp hSY
      have hzero : (∏ x ∈ S, evalZeroHom (restrictPerm σ Y) (X x)) = 0 :=
        Finset.prod_eq_zero hx₀S (evalZeroHom_X_none (restrictPerm_of_notMem σ hx₀Y))
      rw [hzero, coeff_zero]
      have hne : (⟨S⟩ : WhyMonomial V) ≠ ⟨Y⟩ := fun h ↦
        hSY (WhyMonomial.mk.inj h ▸ Finset.Subset.refl Y)
      simp [hne]
  conv_lhs => rw [eq_sum_single p, map_sum]
  have hcoeff_sum : ∀ (s : Finset (WhyMonomial V)) (g : WhyMonomial V → WhyPoly V),
      coeff Y (∑ m ∈ s, g m) = ∑ m ∈ s, coeff Y (g m) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]
  rw [hcoeff_sum]
  simp_rw [hterm, Finset.sum_ite_eq']
  by_cases hmem : WhyMonomial.mk Y ∈ p.support
  · simp only [hmem, ↓reduceIte]
    rcases BoolSemiring.eq_zero_or_eq_one (AddMonoidAlgebra.coeff p ⟨Y⟩) with h0 | h1
    · exact absurd h0 (Finsupp.mem_support_iff.mp hmem)
    · exact h1.symm
  · simp only [hmem, ↓reduceIte]
    exact (Finsupp.notMem_support_iff.mp hmem).symm

private theorem coeff_evalZeroHom_id {V : Type*} (Y : Finset V) (q : WhyPoly V) :
    coeff Y (evalZeroHom (restrictId Y) q) = coeff Y q := by
  classical
  have hterm : ∀ m : WhyMonomial V,
      coeff Y (evalZeroHom (restrictId Y) (AddMonoidAlgebra.single m 1)) =
        if m = ⟨Y⟩ then 1 else 0 := by
    rintro ⟨S⟩
    rw [single_eq_prod, map_prod]
    by_cases hSY : S ⊆ Y
    · have hprod : (∏ x ∈ S, evalZeroHom (restrictId Y) (X x)) =
          AddMonoidAlgebra.single (⟨S⟩ : WhyMonomial V) 1 := by
        rw [single_eq_prod]
        refine Finset.prod_congr rfl fun x hx ↦
          evalZeroHom_X_some (restrictId_of_mem (hSY hx))
      rw [hprod, coeff_single]
      by_cases hS : S = Y
      · subst hS
        simp
      · have hm_ne : (⟨S⟩ : WhyMonomial V) ≠ ⟨Y⟩ := fun h ↦ hS (WhyMonomial.mk.inj h)
        simp [hS, hm_ne]
    · obtain ⟨x₀, hx₀S, hx₀Y⟩ := Finset.not_subset.mp hSY
      have hzero : (∏ x ∈ S, evalZeroHom (restrictId Y) (X x)) = 0 :=
        Finset.prod_eq_zero hx₀S (evalZeroHom_X_none (restrictId_of_notMem hx₀Y))
      rw [hzero, coeff_zero]
      have hne : (⟨S⟩ : WhyMonomial V) ≠ ⟨Y⟩ := fun h ↦
        hSY (WhyMonomial.mk.inj h ▸ Finset.Subset.refl Y)
      simp [hne]
  conv_lhs => rw [eq_sum_single q, map_sum]
  have hcoeff_sum : ∀ (s : Finset (WhyMonomial V)) (g : WhyMonomial V → WhyPoly V),
      coeff Y (∑ m ∈ s, g m) = ∑ m ∈ s, coeff Y (g m) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]
  rw [hcoeff_sum]
  simp_rw [hterm, Finset.sum_ite_eq']
  by_cases hmem : WhyMonomial.mk Y ∈ q.support
  · simp only [hmem, ↓reduceIte]
    rcases BoolSemiring.eq_zero_or_eq_one (AddMonoidAlgebra.coeff q ⟨Y⟩) with h0 | h1
    · exact absurd h0 (Finsupp.mem_support_iff.mp hmem)
    · exact h1.symm
  · simp only [hmem, ↓reduceIte]
    exact (Finsupp.notMem_support_iff.mp hmem).symm

/-- Variable-annihilating permutation separation: for any finite variable type `V`, any
permutation `σ : Equiv.Perm V`, and any distinct `p ≠ q` in `WhyPoly V`, there exists a
variable subset `Y : Finset V` separating `p` and `q` via `restrictPerm σ Y` and
`restrictId Y`. -/
theorem exists_restrictPermHom_ne {V : Type*} [Fintype V] (σ : Equiv.Perm V)
    {p q : WhyPoly V} (hpq : p ≠ q) :
    ∃ Y : Finset V, evalZeroHom (restrictPerm σ Y) p ≠ evalZeroHom (restrictId Y) q := by
  by_contra h
  push Not at h
  apply hpq
  ext Y
  rw [← coeff_evalZeroHom_perm σ Y p, ← coeff_evalZeroHom_id Y q, h Y]

end WhyPoly

end WhyPolynomials

section AbsorptivePolynomials

/-- Defining congruence relation `u + u * v = u` on `MvPolynomial X ℕ` for the absorptive
polynomial semiring `𝕊[X]`. -/
inductive SorpRel (X : Type*) : MvPolynomial X ℕ → MvPolynomial X ℕ → Prop
  | absorb (u v : MvPolynomial X ℕ) : SorpRel X (u + u * v) u

/-- The absorptive provenance polynomial semiring `𝕊[X] = MvPolynomial X ℕ / ⟨u + u * v = u⟩`. -/
abbrev SorpPoly (X : Type*) : Type _ :=
  RingQuot (SorpRel X)

namespace SorpPoly

instance instIsAbsorptive {V : Type*} : IsAbsorptive (SorpPoly V) where
  add_mul_self a b := by
    rcases RingQuot.mkRingHom_surjective (SorpRel V) a with ⟨u, rfl⟩
    rcases RingQuot.mkRingHom_surjective (SorpRel V) b with ⟨v, rfl⟩
    rw [← map_mul, ← map_add]
    exact RingQuot.mkRingHom_rel (SorpRel.absorb u v)

/-- Indeterminate variable `SorpPoly.X x` in `SorpPoly V`. -/
noncomputable def X {V : Type*} (x : V) : SorpPoly V :=
  RingQuot.mkRingHom (SorpRel V) (MvPolynomial.X x)

/-- Universal evaluation homomorphism `SorpPoly V →+* K` induced by `f : V → K` into any
absorptive commutative semiring `K`. -/
noncomputable def evalHom {V K : Type*} [CommSemiring K] [IsAbsorptive K] (f : V → K) :
    SorpPoly V →+* K :=
  RingQuot.lift ⟨MvPolynomial.eval₂Hom (Nat.castRingHom K) f, fun u v h ↦ by
    cases h with
    | absorb u v => simp⟩

/-- Evaluation of `SorpPoly.evalHom f` on an indeterminate `X x`. -/
@[simp]
theorem evalHom_X {V K : Type*} [CommSemiring K] [IsAbsorptive K] (f : V → K) (x : V) :
    evalHom f (X x) = f x := by
  rw [X, evalHom, RingQuot.lift_mkRingHom_apply, MvPolynomial.eval₂Hom_X']

/-- Uniqueness of semiring homomorphisms out of `SorpPoly V` determined by their values on
indeterminates `X x`. -/
@[ext]
theorem ringHom_ext {V K : Type*} [CommSemiring K] {f g : SorpPoly V →+* K}
    (h : ∀ x, f (X x) = g (X x)) : f = g := by
  apply RingQuot.ringQuot_ext
  apply MvPolynomial.ringHom_ext
  · intro n
    simp
  · exact h

end SorpPoly

/-- Upward-closed subsets of exponent monomials `X →₀ ℕ`, forming an absorptive commutative
semiring under union and Minkowski addition. -/
@[ext]
structure MonomialFilter (X : Type*) : Type _ where
  /-- Underlying upward-closed set of monomials `X →₀ ℕ`. -/
  carrier : Set (X →₀ ℕ)
  /-- Upward closure: `m₁ ≤ m₂` and `m₁ ∈ carrier` imply `m₂ ∈ carrier`. -/
  upper' : ∀ ⦃m₁ m₂ : X →₀ ℕ⦄, m₁ ≤ m₂ → m₁ ∈ carrier → m₂ ∈ carrier

namespace MonomialFilter

instance instSetLike {X : Type*} : SetLike (MonomialFilter X) (X →₀ ℕ) where
  coe F := F.carrier
  coe_injective _ _ h := MonomialFilter.ext h

private theorem ext_iff_mem {X : Type*} (F G : MonomialFilter X) :
    F = G ↔ ∀ m, m ∈ F ↔ m ∈ G :=
  ⟨fun h _ ↦ h ▸ Iff.rfl, fun h ↦ MonomialFilter.ext (Set.ext h)⟩

/-- Membership characterization for `MonomialFilter.mk`. -/
@[simp]
theorem mem_mk {X : Type*} (s : Set (X →₀ ℕ))
    (hs : ∀ ⦃m₁ m₂ : X →₀ ℕ⦄, m₁ ≤ m₂ → m₁ ∈ s → m₂ ∈ s) (m : X →₀ ℕ) :
    m ∈ MonomialFilter.mk s hs ↔ m ∈ s :=
  Iff.rfl

instance instZero {X : Type*} : Zero (MonomialFilter X) :=
  ⟨⟨∅, fun _ _ _ h ↦ False.elim h⟩⟩

instance instOne {X : Type*} : One (MonomialFilter X) :=
  ⟨⟨Set.univ, fun _ _ _ _ ↦ trivial⟩⟩

instance instAdd {X : Type*} : Add (MonomialFilter X) :=
  ⟨fun F G ↦ ⟨F.carrier ∪ G.carrier, fun _ _ hle h ↦
    h.elim (fun hF ↦ Or.inl (F.upper' hle hF)) (fun hG ↦ Or.inr (G.upper' hle hG))⟩⟩

instance instMul {X : Type*} : Mul (MonomialFilter X) :=
  ⟨fun F G ↦ ⟨{m | ∃ m₁ ∈ F, ∃ m₂ ∈ G, m₁ + m₂ ≤ m}, fun _ _ hle ⟨m₁, hm₁, m₂, hm₂, hsum⟩ ↦
    ⟨m₁, hm₁, m₂, hm₂, hsum.trans hle⟩⟩⟩

/-- Membership in `0 : MonomialFilter X` is always false. -/
@[simp]
theorem mem_zero {X : Type*} (m : X →₀ ℕ) : m ∈ (0 : MonomialFilter X) ↔ False :=
  Iff.rfl

/-- Membership in `1 : MonomialFilter X` is always true. -/
@[simp]
theorem mem_one {X : Type*} (m : X →₀ ℕ) : m ∈ (1 : MonomialFilter X) ↔ True :=
  Iff.rfl

/-- Membership in `F + G` in `MonomialFilter X` is union `m ∈ F ∨ m ∈ G`. -/
@[simp]
theorem mem_add {X : Type*} (F G : MonomialFilter X) (m : X →₀ ℕ) :
    m ∈ F + G ↔ m ∈ F ∨ m ∈ G :=
  Iff.rfl

/-- Membership in `F * G` in `MonomialFilter X` is upward closure of Minkowski sum. -/
@[simp]
theorem mem_mul {X : Type*} (F G : MonomialFilter X) (m : X →₀ ℕ) :
    m ∈ F * G ↔ ∃ m₁ ∈ F, ∃ m₂ ∈ G, m₁ + m₂ ≤ m :=
  Iff.rfl

instance instCommSemiring {X : Type*} : CommSemiring (MonomialFilter X) where
  add := (· + ·)
  add_assoc F G H := by rw [ext_iff_mem]; intro m; simp [or_assoc]
  zero := 0
  zero_add F := by rw [ext_iff_mem]; intro m; simp
  add_zero F := by rw [ext_iff_mem]; intro m; simp
  nsmul := nsmulRec
  add_comm F G := by rw [ext_iff_mem]; intro m; simp [or_comm]
  mul := (· * ·)
  left_distrib F G H := by
    rw [ext_iff_mem]
    intro m
    simp only [mem_mul, mem_add]
    constructor
    · rintro ⟨m₁, hm₁, m₂, hm₂ | hm₂, hle⟩
      · exact Or.inl ⟨m₁, hm₁, m₂, hm₂, hle⟩
      · exact Or.inr ⟨m₁, hm₁, m₂, hm₂, hle⟩
    · rintro (⟨m₁, hm₁, m₂, hm₂, hle⟩ | ⟨m₁, hm₁, m₂, hm₂, hle⟩)
      · exact ⟨m₁, hm₁, m₂, Or.inl hm₂, hle⟩
      · exact ⟨m₁, hm₁, m₂, Or.inr hm₂, hle⟩
  right_distrib F G H := by
    rw [ext_iff_mem]
    intro m
    simp only [mem_mul, mem_add]
    constructor
    · rintro ⟨m₁, hm₁ | hm₁, m₂, hm₂, hle⟩
      · exact Or.inl ⟨m₁, hm₁, m₂, hm₂, hle⟩
      · exact Or.inr ⟨m₁, hm₁, m₂, hm₂, hle⟩
    · rintro (⟨m₁, hm₁, m₂, hm₂, hle⟩ | ⟨m₁, hm₁, m₂, hm₂, hle⟩)
      · exact ⟨m₁, Or.inl hm₁, m₂, hm₂, hle⟩
      · exact ⟨m₁, Or.inr hm₁, m₂, hm₂, hle⟩
  zero_mul F := by rw [ext_iff_mem]; intro m; simp
  mul_zero F := by rw [ext_iff_mem]; intro m; simp
  mul_assoc F G H := by
    rw [ext_iff_mem]
    intro m
    simp only [mem_mul]
    constructor
    · rintro ⟨u, ⟨m₁, hm₁, m₂, hm₂, hu⟩, m₃, hm₃, hm⟩
      exact ⟨m₁, hm₁, m₂ + m₃, ⟨m₂, hm₂, m₃, hm₃, le_rfl⟩,
        by rw [← add_assoc]; exact (add_le_add_left hu m₃).trans hm⟩
    · rintro ⟨m₁, hm₁, v, ⟨m₂, hm₂, m₃, hm₃, hv⟩, hm⟩
      exact ⟨m₁ + m₂, ⟨m₁, hm₁, m₂, hm₂, le_rfl⟩, m₃, hm₃,
        by rw [add_assoc]; exact (add_le_add_right hv m₁).trans hm⟩
  one := 1
  one_mul F := by
    rw [ext_iff_mem]
    intro m
    simp only [mem_mul, mem_one, true_and]
    constructor
    · rintro ⟨m₁, m₂, hm₂, hle⟩
      exact F.upper'
        ((zero_add m₂).symm.trans_le
          ((add_le_add_left (fun x ↦ Nat.zero_le (m₁ x)) m₂).trans hle)) hm₂
    · intro hm
      exact ⟨0, m, hm, by simp⟩
  mul_one F := by
    rw [ext_iff_mem]
    intro m
    simp only [mem_mul, mem_one, true_and]
    constructor
    · rintro ⟨m₁, hm₁, m₂, hle⟩
      exact F.upper'
        ((add_zero m₁).symm.trans_le
          ((add_le_add_right (fun x ↦ Nat.zero_le (m₂ x)) m₁).trans hle)) hm₁
    · intro hm
      exact ⟨m, hm, 0, by simp⟩
  mul_comm F G := by
    rw [ext_iff_mem]
    intro m
    simp only [mem_mul]
    constructor <;> rintro ⟨m₁, hm₁, m₂, hm₂, hle⟩
    · exact ⟨m₂, hm₂, m₁, hm₁, add_comm m₂ m₁ ▸ hle⟩
    · exact ⟨m₂, hm₂, m₁, hm₁, add_comm m₂ m₁ ▸ hle⟩

instance instIsAbsorptive {X : Type*} : IsAbsorptive (MonomialFilter X) where
  add_mul_self F G := by
    rw [ext_iff_mem]
    intro m
    simp only [mem_add, mem_mul, or_iff_left_iff_imp]
    rintro ⟨m₁, hm₁, m₂, _, hle⟩
    exact F.upper'
      ((add_zero m₁).symm.trans_le
        ((add_le_add_right (fun x ↦ Nat.zero_le (m₂ x)) m₁).trans hle)) hm₁

end MonomialFilter

namespace SorpPoly

/-- Canonical semiring homomorphism `SorpPoly V →+* MonomialFilter V` sending `X x` to the
principal monomial filter `{m | Finsupp.single x 1 ≤ m}`. -/
noncomputable def toMonomialFilter (V : Type*) : SorpPoly V →+* MonomialFilter V :=
  evalHom fun x ↦ ⟨{m | Finsupp.single x 1 ≤ m}, fun _ _ hle hm ↦ hm.trans hle⟩

/-- Membership characterization for `SorpPoly.toMonomialFilter V (SorpPoly.X x)`. -/
@[simp]
theorem mem_toMonomialFilter_X (V : Type*) (x : V) (m : V →₀ ℕ) :
    m ∈ toMonomialFilter V (X x) ↔ Finsupp.single x 1 ≤ m := by
  rw [X, toMonomialFilter, evalHom, RingQuot.lift_mkRingHom_apply, MvPolynomial.eval₂Hom_X']
  rfl

/-- Non-absorption of cross terms in `SorpPoly V`: for distinct `x ≠ y`,
`X x ^ 2 + X y ^ 2 ≠ X x ^ 2 + X x * X y + X y ^ 2`. -/
theorem sq_add_sq_ne {V : Type*} {x y : V} (hxy : x ≠ y) :
    X x ^ 2 + X y ^ 2 ≠ X x ^ 2 + X x * X y + X y ^ 2 := by
  classical
  intro h
  let m₀ : V →₀ ℕ := Finsupp.single x 1 + Finsupp.single y 1
  have hrhs : m₀ ∈ toMonomialFilter V (X x ^ 2 + X x * X y + X y ^ 2) := by
    simp only [map_add, map_mul, sq, MonomialFilter.mem_add, MonomialFilter.mem_mul,
      mem_toMonomialFilter_X]
    exact Or.inl (Or.inr ⟨Finsupp.single x 1, le_rfl, Finsupp.single y 1, le_rfl, le_rfl⟩)
  rw [← h] at hrhs
  simp only [map_add, map_mul, sq, MonomialFilter.mem_add, MonomialFilter.mem_mul,
    mem_toMonomialFilter_X] at hrhs
  rcases hrhs with ⟨m₁, hm₁, m₂, hm₂, hle⟩ | ⟨m₁, hm₁, m₂, hm₂, hle⟩
  · have h1 : 1 ≤ m₁ x := Finsupp.single_le_iff.mp hm₁
    have h2 : 1 ≤ m₂ x := Finsupp.single_le_iff.mp hm₂
    have h3 : (m₁ + m₂) x ≤ m₀ x := hle x
    have hm0 : m₀ x = 1 := by simp [m₀, hxy]
    rw [Finsupp.add_apply, hm0] at h3
    omega
  · have h1 : 1 ≤ m₁ y := Finsupp.single_le_iff.mp hm₁
    have h2 : 1 ≤ m₂ y := Finsupp.single_le_iff.mp hm₂
    have h3 : (m₁ + m₂) y ≤ m₀ y := hle y
    have hm0 : m₀ y = 1 := by simp [m₀, hxy.symm]
    rw [Finsupp.add_apply, hm0] at h3
    omega

end SorpPoly

end AbsorptivePolynomials

section PositiveBooleanPolynomials

/-- Defining congruence relation `u + u * v = u` on `WhyPoly X` for the positive Boolean
polynomial semiring `PosBool[X]`. -/
inductive PosBoolRel (X : Type*) : WhyPoly X → WhyPoly X → Prop
  | absorb (u v : WhyPoly X) : PosBoolRel X (u + u * v) u

/-- The positive Boolean provenance polynomial semiring
`PosBool[X] = WhyPoly X / ⟨u + u * v = u⟩`. -/
abbrev PosBoolPoly (X : Type*) : Type _ :=
  RingQuot (PosBoolRel X)

namespace PosBoolPoly

instance instIsAbsorptive {V : Type*} : IsAbsorptive (PosBoolPoly V) where
  add_mul_self a b := by
    rcases RingQuot.mkRingHom_surjective (PosBoolRel V) a with ⟨u, rfl⟩
    rcases RingQuot.mkRingHom_surjective (PosBoolRel V) b with ⟨v, rfl⟩
    rw [← map_mul, ← map_add]
    exact RingQuot.mkRingHom_rel (PosBoolRel.absorb u v)

private theorem mkRingHom_mul_self {V : Type*} (p : WhyPoly V) :
    RingQuot.mkRingHom (PosBoolRel V) p * RingQuot.mkRingHom (PosBoolRel V) p =
      RingQuot.mkRingHom (PosBoolRel V) p := by
  classical
  obtain ⟨f, rfl⟩ := AddMonoidAlgebra.coeffEquiv.symm.surjective p
  change RingQuot.mkRingHom (PosBoolRel V) (AddMonoidAlgebra.ofCoeff f) *
    RingQuot.mkRingHom (PosBoolRel V) (AddMonoidAlgebra.ofCoeff f) =
    RingQuot.mkRingHom (PosBoolRel V) (AddMonoidAlgebra.ofCoeff f)
  induction f using Finsupp.induction with
  | zero => simp
  | single_add m b q _ hb ih =>
    rcases BoolSemiring.eq_zero_or_eq_one b with rfl | rfl
    · exact absurd rfl hb
    · set π := RingQuot.mkRingHom (PosBoolRel V)
      have hm : π (AddMonoidAlgebra.single m 1) * π (AddMonoidAlgebra.single m 1) =
          π (AddMonoidAlgebra.single m 1) := by
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul, WhyMonomial.add_self]
      rw [AddMonoidAlgebra.ofCoeff_add, AddMonoidAlgebra.ofCoeff_single, map_add]
      set u := π (AddMonoidAlgebra.single m 1)
      set v := π (AddMonoidAlgebra.ofCoeff q)
      calc (u + v) * (u + v)
          = (u * u + u * v) + (v * v + v * u) := by ring
        _ = (u + u * v) + (v + v * u) := by rw [hm, ih]
        _ = u + v := by rw [add_mul_eq, add_mul_eq]

instance instIsFullyIdempotent {V : Type*} : IsFullyIdempotent (PosBoolPoly V) where
  add_idem := add_self_eq
  mul_idem a := by
    rcases RingQuot.mkRingHom_surjective (PosBoolRel V) a with ⟨p, rfl⟩
    exact mkRingHom_mul_self p

/-- Indeterminate variable `PosBoolPoly.X x` in `PosBoolPoly V`. -/
noncomputable def X {V : Type*} (x : V) : PosBoolPoly V :=
  RingQuot.mkRingHom (PosBoolRel V) (WhyPoly.X x)

/-- Multiplicative idempotence of indeterminates in `PosBoolPoly V`: `X x * X x = X x`. -/
theorem X_mul_X {V : Type*} (x : V) : X x * X x = X x :=
  mul_self_eq (X x)

/-- Universal evaluation homomorphism `PosBoolPoly V →+* K` induced by `f : V → K` into any
absorptive, fully idempotent commutative semiring `K`. -/
noncomputable def evalHom {V K : Type*} [CommSemiring K] [IsAbsorptive K] [IsFullyIdempotent K]
    (f : V → K) : PosBoolPoly V →+* K :=
  RingQuot.lift ⟨WhyPoly.evalHom f, fun u v h ↦ by
    cases h with
    | absorb u v => simp⟩

/-- Evaluation of `PosBoolPoly.evalHom f` on an indeterminate `X x`. -/
@[simp]
theorem evalHom_X {V K : Type*} [CommSemiring K] [IsAbsorptive K] [IsFullyIdempotent K]
    (f : V → K) (x : V) :
    evalHom f (X x) = f x := by
  simp [X, evalHom]

/-- Uniqueness of semiring homomorphisms out of `PosBoolPoly V` determined by their values on
indeterminates `X x`. -/
@[ext]
theorem ringHom_ext {V K : Type*} [CommSemiring K] {f g : PosBoolPoly V →+* K}
    (h : ∀ x, f (X x) = g (X x)) : f = g :=
  RingQuot.ringQuot_ext f g (WhyPoly.ringHom_ext h)

/-- Boolean valuation homomorphism `PosBoolPoly V →+* BoolSemiring` induced by
`P : V → BoolSemiring`. -/
noncomputable def evalBoolHom {V : Type*} (P : V → BoolSemiring) :
    PosBoolPoly V →+* BoolSemiring :=
  evalHom P

/-- Evaluation of `PosBoolPoly.evalBoolHom P` on an indeterminate `X x`. -/
@[simp]
theorem evalBoolHom_X {V : Type*} (P : V → BoolSemiring) (x : V) :
    evalBoolHom P (X x) = P x :=
  evalHom_X P x

private theorem bool_finsetSum_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    (∑ i ∈ s, f i) = 1 ↔ ∃ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.exists_mem_insert, ← ih]
    rcases BoolSemiring.eq_zero_or_eq_one (f a) with h0 | h1 <;>
      rcases BoolSemiring.eq_zero_or_eq_one (∑ i ∈ s, f i) with hs0 | hs1
    · simp [h0, hs0]
    · simp [h0, hs1]
    · simp [h1, hs0]
    · simp [h1, hs1]

private theorem bool_finsetProd_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    (∏ i ∈ s, f i) = 1 ↔ ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.forall_mem_insert, ← ih]
    rcases BoolSemiring.eq_zero_or_eq_one (f a) with h0 | h1 <;>
      rcases BoolSemiring.eq_zero_or_eq_one (∏ i ∈ s, f i) with hs0 | hs1
    · simp [h0, hs0]
    · simp [h0, hs1]
    · simp [h1, hs0]
    · simp [h1, hs1]

private theorem finsetSum_add_eq_self {ι K : Type*} [AddCommMonoid K]
    (s : Finset ι) (f : ι → K) (q : K) (h : ∀ i ∈ s, f i + q = q) :
    (∑ i ∈ s, f i) + q = q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_assoc, ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))]
    exact h a (Finset.mem_insert_self a s)

private theorem mem_finsetSum_add_eq {ι K : Type*} [AddCommMonoid K] [IsAddIdempotent K]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (f : ι → K) :
    f i + ∑ j ∈ s, f j = ∑ j ∈ s, f j := by
  classical
  rw [← Finset.add_sum_erase s f hi, ← add_assoc, add_self_eq]

private theorem prod_X_subset_dvd {V : Type*} {s t : Finset V} (hst : s ⊆ t) :
    ∃ r : PosBoolPoly V, (∏ x ∈ t, X x) = (∏ x ∈ s, X x) * r := by
  classical
  refine ⟨∏ x ∈ t \ s, X x, ?_⟩
  rw [mul_comm, Finset.prod_sdiff hst]

/-- Order-semantic implication: if every finite characteristic valuation `Y : Finset V`
evaluating `p` to `1` also evaluates `q` to `1`, then `p + q = q` in `PosBoolPoly V`. -/
theorem add_eq_right_of_evalBoolHom_imp {V : Type*} [DecidableEq V] {p q : PosBoolPoly V}
    (h : ∀ Y : Finset V,
      evalBoolHom (fun x ↦ if x ∈ Y then 1 else 0) p = 1 →
        evalBoolHom (fun x ↦ if x ∈ Y then 1 else 0) q = 1) :
    p + q = q := by
  rcases RingQuot.mkRingHom_surjective (PosBoolRel V) p with ⟨p₀, rfl⟩
  rcases RingQuot.mkRingHom_surjective (PosBoolRel V) q with ⟨q₀, rfl⟩
  set π := RingQuot.mkRingHom (PosBoolRel V)
  have hp_sum : π p₀ = ∑ m ∈ p₀.support, ∏ x ∈ m.vars, X x := by
    conv_lhs => rw [WhyPoly.eq_sum_single p₀, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [WhyPoly.single_eq_prod m.vars, map_prod]
    rfl
  have hq_sum : π q₀ = ∑ n ∈ q₀.support, ∏ x ∈ n.vars, X x := by
    conv_lhs => rw [WhyPoly.eq_sum_single q₀, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [WhyPoly.single_eq_prod n.vars, map_prod]
    rfl
  rw [hp_sum]
  refine finsetSum_add_eq_self p₀.support (fun m ↦ ∏ x ∈ m.vars, X x) (π q₀) fun m hm ↦ ?_
  let Y : Finset V := m.vars
  let χ : V → BoolSemiring := fun x ↦ if x ∈ Y then 1 else 0
  have hp1 : evalBoolHom χ (π p₀) = 1 := by
    rw [hp_sum, map_sum, bool_finsetSum_eq_one_iff]
    refine ⟨m, hm, ?_⟩
    rw [map_prod, bool_finsetProd_eq_one_iff]
    intro x hx
    simp [χ, Y, hx]
  have hq1 : evalBoolHom χ (π q₀) = 1 := h Y hp1
  rw [hq_sum, map_sum, bool_finsetSum_eq_one_iff] at hq1
  obtain ⟨n, hn, hn1⟩ := hq1
  rw [map_prod, bool_finsetProd_eq_one_iff] at hn1
  have hsub : n.vars ⊆ m.vars := by
    intro x hx
    have hx1 : χ x = 1 := by simpa [evalBoolHom_X] using hn1 x hx
    by_cases hxY : x ∈ Y
    · exact hxY
    · simp [χ, hxY] at hx1
  obtain ⟨r, hr⟩ := prod_X_subset_dvd hsub
  have hmem_q : (∏ x ∈ n.vars, X x) + π q₀ = π q₀ := by
    rw [hq_sum]
    exact mem_finsetSum_add_eq hn (fun k ↦ ∏ x ∈ k.vars, X x)
  calc (∏ x ∈ m.vars, X x) + π q₀
      = (∏ x ∈ n.vars, X x) * r + ((∏ x ∈ n.vars, X x) + π q₀) := by rw [hr, hmem_q]
    _ = ((∏ x ∈ n.vars, X x) + (∏ x ∈ n.vars, X x) * r) + π q₀ := by
      rw [← add_assoc, add_comm ((∏ x ∈ n.vars, X x) * r)]
    _ = (∏ x ∈ n.vars, X x) + π q₀ := by rw [add_mul_eq]
    _ = π q₀ := hmem_q

/-- Diagonal Boolean separating family for `PosBoolPoly V`: distinct elements `p ≠ q` are
separated by the characteristic valuation `fun x ↦ if x ∈ Y then 1 else 0` of some finite
subset `Y : Finset V`. -/
theorem exists_evalBoolHom_ne {V : Type*} [DecidableEq V] {p q : PosBoolPoly V} (hpq : p ≠ q) :
    ∃ Y : Finset V,
      evalBoolHom (fun x ↦ if x ∈ Y then 1 else 0) p ≠
        evalBoolHom (fun x ↦ if x ∈ Y then 1 else 0) q := by
  by_contra h
  push Not at h
  apply hpq
  have hpq_le : p + q = q :=
    add_eq_right_of_evalBoolHom_imp fun Y hp ↦ (h Y).symm.trans hp
  have hqp_le : q + p = p :=
    add_eq_right_of_evalBoolHom_imp fun Y hq ↦ (h Y).trans hq
  calc p = q + p := hqp_le.symm
    _ = p + q := add_comm q p
    _ = q := hpq_le

end PosBoolPoly

end PositiveBooleanPolynomials

end ProvenanceSemiring
