module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The Multilinear Quotient Algebra `R[V] / (x_i^2)`

This module defines the multilinear quotient algebra `PaperLib.MultilinearAlg R V` over a
commutative ring `R` on a variable set `V`, represented in the squarefree monomial basis
`{x_S : S : Finset V}` with multiplication given by disjoint union of supports.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MultilinearAlg`: the multilinear algebra `A_R(V) ≅ R[V] / (x_i^2)` represented by
  squarefree monomial coefficients `Finset V → R`.
* `PaperLib.MultilinearAlg.C`, `PaperLib.MultilinearAlg.monomial`, `PaperLib.MultilinearAlg.var`:
  the scalar embedding `R →+* A_R(V)`, single-monomial elements `c * x_S`, and generators `x_i`.
* `PaperLib.MultilinearAlg.constantTerm`, `PaperLib.MultilinearAlg.maximalIdeal`: the augmentation
  homomorphism `A_R(V) →ₐ[R] R` and its kernel ideal of elements with zero constant term.
* `PaperLib.MultilinearAlg.map`: base-change ring homomorphism `A_R(V) →+* A_S(V)` induced by
  `φ : R →+* S`.
* `PaperLib.MultilinearAlg.sqIdeal`, `PaperLib.MultilinearAlg.ofMvPolynomialQuot`,
  `PaperLib.MultilinearAlg.toMvPolynomialQuot`, `PaperLib.MultilinearAlg.mvPolynomialQuotEquiv`:
  the canonical `R`-algebra isomorphism `R[V] / (x_i^2) ≃ₐ[R] A_R(V)` for finite `V`.
* `PaperLib.MultilinearAlg.supp`, `PaperLib.MultilinearAlg.deg`: support and total degree
  filtration on `A_R(V)` for finite `V`.

## Main results

* `PaperLib.MultilinearAlg.monomial_mul_monomial`, `PaperLib.MultilinearAlg.var_sq`,
  `PaperLib.MultilinearAlg.prod_var`, `PaperLib.MultilinearAlg.sum_monomial`: squarefree product
  laws and basis expansion.
* `PaperLib.MultilinearAlg.mvPolynomialQuotEquiv`: `R`-algebra equivalence
  `(MvPolynomial V R ⧸ sqIdeal R V) ≃ₐ[R] MultilinearAlg R V`.
* `PaperLib.MultilinearAlg.deg_add_le`, `PaperLib.MultilinearAlg.deg_smul_le`,
  `PaperLib.MultilinearAlg.deg_mul_le`, `PaperLib.MultilinearAlg.deg_sum_le`: degree filtration
  inequalities.
* `PaperLib.MultilinearAlg.pow_coeff_eq_zero_of_card_lt`,
  `PaperLib.MultilinearAlg.pow_eq_zero_of_card_lt`: nilpotency of elements in the maximal ideal.

## References

* P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*,
  Springer (2000), doi:10.1007/978-3-662-04179-6.
* P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*,
  Springer (1997), ISBN 978-3-540-60582-9.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*,
  Springer (1995), doi:10.1007/978-1-4612-5350-1.
* S. Lang, *Algebra*, 3rd ed., Springer (2002), doi:10.1007/978-1-4613-0041-0.
-/

public section

namespace PaperLib

open scoped BigOperators

/-- The multilinear quotient algebra `A_R(V)` over a commutative ring `R` on a variable set `V`,
represented in the squarefree monomial basis `{x_S : S : Finset V}`. -/
@[ext]
structure MultilinearAlg (R : Type*) (V : Type*) where
  /-- The coefficient of the squarefree monomial `x_S`. -/
  coeff : Finset V → R

namespace MultilinearAlg

section CommRing

variable {R : Type*} {V : Type*} [CommRing R] [DecidableEq V]

instance : Zero (MultilinearAlg R V) := ⟨⟨fun _ ↦ 0⟩⟩

instance : One (MultilinearAlg R V) := ⟨⟨fun S ↦ if S = ∅ then 1 else 0⟩⟩

instance : Add (MultilinearAlg R V) := ⟨fun f g ↦ ⟨fun S ↦ f.coeff S + g.coeff S⟩⟩

instance : Neg (MultilinearAlg R V) := ⟨fun f ↦ ⟨fun S ↦ -f.coeff S⟩⟩

instance : Sub (MultilinearAlg R V) := ⟨fun f g ↦ ⟨fun S ↦ f.coeff S - g.coeff S⟩⟩

instance : SMul R (MultilinearAlg R V) := ⟨fun c f ↦ ⟨fun S ↦ c * f.coeff S⟩⟩

instance : Mul (MultilinearAlg R V) :=
  ⟨fun f g ↦ ⟨fun S ↦ ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T)⟩⟩

omit [DecidableEq V] in
/-- The `S`-coefficient of `0` in `MultilinearAlg R V` is `0`. -/
@[simp] theorem zero_coeff (S : Finset V) : (0 : MultilinearAlg R V).coeff S = 0 := rfl

/-- The `S`-coefficient of `1` in `MultilinearAlg R V` is `1` if `S = ∅` and `0` otherwise. -/
@[simp] theorem one_coeff (S : Finset V) :
    (1 : MultilinearAlg R V).coeff S = if S = ∅ then 1 else 0 := rfl

omit [DecidableEq V] in
/-- The `S`-coefficient of `f + g` is `f.coeff S + g.coeff S`. -/
@[simp] theorem add_coeff (f g : MultilinearAlg R V) (S : Finset V) :
    (f + g).coeff S = f.coeff S + g.coeff S := rfl

omit [DecidableEq V] in
/-- The `S`-coefficient of `-f` is `-f.coeff S`. -/
@[simp] theorem neg_coeff (f : MultilinearAlg R V) (S : Finset V) :
    (-f).coeff S = -f.coeff S := rfl

omit [DecidableEq V] in
/-- The `S`-coefficient of `f - g` is `f.coeff S - g.coeff S`. -/
@[simp] theorem sub_coeff (f g : MultilinearAlg R V) (S : Finset V) :
    (f - g).coeff S = f.coeff S - g.coeff S := rfl

omit [DecidableEq V] in
/-- The `S`-coefficient of `c • f` is `c * f.coeff S`. -/
@[simp] theorem smul_coeff (c : R) (f : MultilinearAlg R V) (S : Finset V) :
    (c • f).coeff S = c * f.coeff S := rfl

/-- The `S`-coefficient of `f * g` is `∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T)`. -/
@[simp] theorem mul_coeff (f g : MultilinearAlg R V) (S : Finset V) :
    (f * g).coeff S = ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T) := rfl

instance : CommRing (MultilinearAlg R V) where
  add_assoc f g h := by ext S; exact add_assoc _ _ _
  zero_add f := by ext S; exact zero_add _
  add_zero f := by ext S; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext S; exact neg_add_cancel _
  sub_eq_add_neg f g := by ext S; exact sub_eq_add_neg _ _
  add_comm f g := by ext S; exact add_comm _ _
  mul_assoc f g h := by
    ext S
    simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1 \ x.2⟩) (fun y ↦ ⟨y.1 ∪ y.2, y.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hx ⊢
      exact ⟨hx.2.trans hx.1, Finset.sdiff_subset_sdiff hx.1 Finset.Subset.rfl⟩
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hy ⊢
      exact ⟨Finset.union_subset hy.1 (hy.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
      rcases x with ⟨T, U⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
      exact Finset.union_sdiff_of_subset hx.2
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hy
      rcases y with ⟨U, W⟩
      simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, ha⟩ ↦ h.resolve_left ha,
        fun ha ↦ ⟨Or.inr ha, (Finset.mem_sdiff.mp (hy.2 ha)).2⟩⟩
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
      have hs : S \ x.1 = (S \ x.2) \ (x.1 \ x.2) := by
        ext a
        simp only [Finset.mem_sdiff]
        exact ⟨fun ⟨haS, ha1⟩ ↦ ⟨⟨haS, fun ha2 ↦ ha1 (hx.2 ha2)⟩, fun ⟨ha1', _⟩ ↦ ha1 ha1'⟩,
          fun ⟨⟨haS, ha2⟩, hnot⟩ ↦ ⟨haS, fun ha1 ↦ hnot ⟨ha1, ha2⟩⟩⟩
      rw [hs, mul_assoc]
  one_mul f := by ext S; simp
  mul_one f := by
    rw [show f * 1 = 1 * f by
      ext S
      simp only [mul_coeff]
      refine Finset.sum_bij (fun T _ ↦ S \ T) ?_ ?_ ?_ ?_
      · intro T _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro T₁ hT₁ T₂ hT₂ h
        rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₁),
          ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₂), h]
      · intro T hT
        exact ⟨S \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩
      · intro T hT
        rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT), mul_comm]]
    ext S; simp
  left_distrib f g h := by
    ext S
    simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    ext S
    simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul f := by ext S; simp [mul_coeff]
  mul_zero f := by ext S; simp [mul_coeff]
  mul_comm f g := by
    ext S
    simp only [mul_coeff]
    refine Finset.sum_bij (fun T _ ↦ S \ T) ?_ ?_ ?_ ?_
    · intro T _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro T₁ hT₁ T₂ hT₂ h
      rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₁),
        ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₂), h]
    · intro T hT
      exact ⟨S \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩
    · intro T hT
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT), mul_comm]

/-- The `S`-coefficient of a finite sum `∑ i ∈ s, f i` is the sum of the `S`-coefficients. -/
@[simp] theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → MultilinearAlg R V)
    (S : Finset V) : (∑ i ∈ s, f i).coeff S = ∑ i ∈ s, (f i).coeff S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The scalar embedding `R →+* MultilinearAlg R V`. -/
@[expose]
def C : R →+* MultilinearAlg R V where
  toFun c := ⟨fun S ↦ if S = ∅ then c else 0⟩
  map_one' := rfl
  map_mul' a b := by
    ext S
    simp only [mul_coeff]
    by_cases hS : S = ∅
    · subst hS; simp
    · simp only [hS, ↓reduceIte]
      refine (Finset.sum_eq_zero fun T _ ↦ ?_).symm
      by_cases hT0 : T = ∅
      · subst hT0; simp [hS]
      · simp [hT0]
  map_zero' := by ext S; simp
  map_add' a b := by ext S; simp only [add_coeff]; split_ifs <;> simp

/-- The `S`-coefficient of `C c` is `c` if `S = ∅` and `0` otherwise. -/
@[simp] theorem C_coeff (c : R) (S : Finset V) :
    (C (V := V) c).coeff S = if S = ∅ then c else 0 := rfl

instance : Algebra R (MultilinearAlg R V) where
  algebraMap := C
  commutes' _ _ := mul_comm _ _
  smul_def' c f := by
    ext S
    simp only [smul_coeff, mul_coeff, C_coeff]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro T _ hT; simp [hT]
    · intro h; exact absurd (Finset.empty_mem_powerset S) h

/-- The `S`-coefficient of `algebraMap R (MultilinearAlg R V) c` is `c` when `S = ∅` and `0`
otherwise. -/
@[simp] theorem algebraMap_coeff (c : R) (S : Finset V) :
    (algebraMap R (MultilinearAlg R V) c).coeff S = if S = ∅ then c else 0 := rfl

/-- The monomial `c * x_S` supported on a single subset `S : Finset V`. -/
@[expose]
def monomial (S : Finset V) (c : R) : MultilinearAlg R V :=
  ⟨fun T ↦ if T = S then c else 0⟩

/-- The `T`-coefficient of `monomial S c` is `c` if `T = S` and `0` otherwise. -/
@[simp] theorem monomial_coeff (S T : Finset V) (c : R) :
    (monomial S c).coeff T = if T = S then c else 0 := rfl

/-- A monomial with coefficient `0` is `0`. -/
theorem monomial_zero (S : Finset V) : monomial S (0 : R) = 0 := by
  ext T; simp

/-- The monomial on `∅` with coefficient `c` equals `algebraMap R _ c`. -/
theorem monomial_empty (c : R) : monomial (∅ : Finset V) c = algebraMap R _ c := rfl

/-- The coordinate generator `x_i` in `MultilinearAlg R V`. -/
@[expose]
def var (i : V) : MultilinearAlg R V := monomial {i} 1

/-- The `S`-coefficient of `var i` is `1` if `S = {i}` and `0` otherwise. -/
@[simp] theorem var_coeff (i : V) (S : Finset V) :
    (var (R := R) i).coeff S = if S = {i} then 1 else 0 := rfl

/-- Multiplication of two squarefree monomials `monomial S₁ c₁` and `monomial S₂ c₂`. -/
theorem monomial_mul_monomial (S₁ S₂ : Finset V) (c₁ c₂ : R) :
    monomial S₁ c₁ * monomial S₂ c₂ =
      if Disjoint S₁ S₂ then monomial (S₁ ∪ S₂) (c₁ * c₂) else 0 := by
  ext S
  simp only [mul_coeff, monomial_coeff]
  split_ifs with h
  · simp only [monomial_coeff]
    by_cases hS : S₁ ⊆ S
    · rw [Finset.sum_eq_single S₁]
      · simp only [↓reduceIte]
        have hiff : S \ S₁ = S₂ ↔ S = S₁ ∪ S₂ := by
          constructor
          · intro heq
            rw [← heq, Finset.union_sdiff_of_subset hS]
          · intro heq
            rw [heq, Finset.union_sdiff_cancel_left h]
        simp only [hiff]
        split_ifs <;> simp
      · intro T _ hT
        simp [hT]
      · intro hmem
        exact absurd (Finset.mem_powerset.mpr hS) hmem
    · have hne : S ≠ S₁ ∪ S₂ := by
        intro heq
        exact hS (heq ▸ Finset.subset_union_left)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hTne : T ≠ S₁ := by
        intro heq
        exact hS (heq ▸ Finset.mem_powerset.mp hT)
      simp [hTne]
  · simp only [zero_coeff]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    by_cases hT : T = S₁
    · subst hT
      have hne : S \ T ≠ S₂ := by
        intro heq
        exact h (heq ▸ disjoint_sdiff_self_right)
      simp [hne]
    · simp [hT]

/-- Product of disjoint monomials `monomial S₁ c₁ * monomial S₂ c₂`. -/
theorem monomial_mul_monomial_of_disjoint {S₁ S₂ : Finset V} (h : Disjoint S₁ S₂)
    (c₁ c₂ : R) : monomial S₁ c₁ * monomial S₂ c₂ = monomial (S₁ ∪ S₂) (c₁ * c₂) := by
  rw [monomial_mul_monomial, ite_eq_left h]

/-- Product of non-disjoint monomials `monomial S₁ c₁ * monomial S₂ c₂` vanishes. -/
theorem monomial_mul_monomial_of_not_disjoint {S₁ S₂ : Finset V} (h : ¬Disjoint S₁ S₂)
    (c₁ c₂ : R) : monomial S₁ c₁ * monomial S₂ c₂ = 0 := by
  rw [monomial_mul_monomial, ite_eq_right h]

/-- Any product of two monomials supported on the same nonempty set `S` is `0`. -/
theorem monomial_sq_of_nonempty {S : Finset V} (hS : S.Nonempty) (c d : R) :
    monomial S c * monomial S d = 0 :=
  monomial_mul_monomial_of_not_disjoint (by simp [hS.ne_empty]) c d

/-- Every generator `var i` satisfies `var i * var i = 0`. -/
theorem var_mul_self (i : V) : var (R := R) i * var i = 0 :=
  monomial_sq_of_nonempty (Finset.singleton_nonempty i) 1 1

/-- Every generator `var i` satisfies `(var i) ^ 2 = 0`. -/
theorem var_sq (i : V) : var (R := R) i ^ 2 = 0 := by
  rw [sq, var_mul_self]

/-- The product of generators `∏ i ∈ S, var i` equals `monomial S 1`. -/
theorem prod_var (S : Finset V) : ∏ i ∈ S, var (R := R) i = monomial S 1 := by
  induction S using Finset.induction_on with
  | empty =>
    ext T
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, var,
      monomial_mul_monomial_of_disjoint (Finset.disjoint_singleton_left.mpr ha),
      Finset.singleton_union, mul_one]

/-- Every element `f : MultilinearAlg R V` over a finite variable set `V` expands as the sum of
its monomials `∑ S, monomial S (f.coeff S)`. -/
theorem sum_monomial [Fintype V] (f : MultilinearAlg R V) :
    ∑ S : Finset V, monomial S (f.coeff S) = f := by
  ext T
  simp

/-- The constant-term augmentation homomorphism `A_R(V) →ₐ[R] R`. -/
@[expose]
def constantTerm : MultilinearAlg R V →ₐ[R] R where
  toFun f := f.coeff ∅
  map_one' := by simp
  map_mul' f g := by simp [mul_coeff]
  map_zero' := rfl
  map_add' f g := rfl
  commutes' c := by simp

/-- Applying `constantTerm` to `f` returns `f.coeff ∅`. -/
@[simp] theorem constantTerm_apply (f : MultilinearAlg R V) :
    constantTerm f = f.coeff ∅ := rfl

end CommRing

section MaximalIdeal

/-- The maximal ideal (augmentation ideal) of elements with zero constant term. -/
@[expose]
def maximalIdeal (R : Type*) (V : Type*) [CommRing R] [DecidableEq V] :
    Ideal (MultilinearAlg R V) :=
  RingHom.ker (constantTerm (R := R) (V := V)).toRingHom

/-- An element `f` lies in `maximalIdeal R V` if and only if `f.coeff ∅ = 0`. -/
@[simp] theorem mem_maximalIdeal_iff {R : Type*} {V : Type*} [CommRing R] [DecidableEq V]
    (f : MultilinearAlg R V) :
    f ∈ maximalIdeal R V ↔ f.coeff ∅ = 0 := Iff.rfl

end MaximalIdeal

section Map

variable {R : Type*} {V : Type*} [CommRing R] [DecidableEq V]

/-- Base-change ring homomorphism `A_R(V) →+* A_S(V)` induced by `φ : R →+* S`. -/
@[expose]
def map {S : Type*} [CommRing S] (φ : R →+* S) :
    MultilinearAlg R V →+* MultilinearAlg S V where
  toFun f := ⟨fun T ↦ φ (f.coeff T)⟩
  map_one' := by ext T; simp only [one_coeff]; split_ifs <;> simp
  map_mul' f g := by ext T; simp [mul_coeff, map_sum, map_mul]
  map_zero' := by ext T; simp
  map_add' f g := by ext T; simp

/-- The `T`-coefficient of `map φ f` is `φ (f.coeff T)`. -/
@[simp] theorem map_coeff {S : Type*} [CommRing S] (φ : R →+* S)
    (f : MultilinearAlg R V) (T : Finset V) :
    (map φ f).coeff T = φ (f.coeff T) := rfl

/-- Base change sends `monomial T c` to `monomial T (φ c)`. -/
theorem map_monomial {S : Type*} [CommRing S] (φ : R →+* S) (T : Finset V) (c : R) :
    map φ (monomial T c) = monomial T (φ c) := by
  ext U; simp only [map_coeff, monomial_coeff]; split_ifs <;> simp

/-- Base change along an injective ring homomorphism `φ` is injective. -/
theorem map_injective {S : Type*} [CommRing S] {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (map (V := V) φ) := by
  intro f g h
  ext T
  exact hφ (congrArg (fun x ↦ x.coeff T) h)

end Map

/-! ### Equivalence with the Polynomial Quotient `R[V]/(x_i^2)` -/

section MvPolynomialQuot

/-- The ideal in `MvPolynomial V R` generated by `{X_i^2 : i ∈ V}`. -/
@[expose]
noncomputable def sqIdeal (R : Type*) (V : Type*) [CommRing R] : Ideal (MvPolynomial V R) :=
  Ideal.span (Set.range fun i : V ↦ (MvPolynomial.X i : MvPolynomial V R) ^ 2)

/-- The canonical inverse map `MultilinearAlg R V → R[V]/(x_i^2)` for finite `V`. -/
noncomputable def toMvPolynomialQuot {R : Type*} {V : Type*} [CommRing R] [Fintype V]
    (f : MultilinearAlg R V) :
    MvPolynomial V R ⧸ sqIdeal R V :=
  Ideal.Quotient.mk (sqIdeal R V)
    (∑ S : Finset V, MvPolynomial.C (f.coeff S) * ∏ i ∈ S, MvPolynomial.X i)

/-- Formula for `toMvPolynomialQuot` on `f : MultilinearAlg R V`. -/
theorem toMvPolynomialQuot_apply {R : Type*} {V : Type*} [CommRing R] [Fintype V]
    (f : MultilinearAlg R V) :
    toMvPolynomialQuot f = Ideal.Quotient.mk (sqIdeal R V)
      (∑ S : Finset V, MvPolynomial.C (f.coeff S) * ∏ i ∈ S, MvPolynomial.X i) := by
  rfl

variable {R : Type*} {V : Type*} [CommRing R] [DecidableEq V]

/-- The canonical `R`-algebra map `R[V]/(x_i^2) →ₐ[R] MultilinearAlg R V`. -/
noncomputable def ofMvPolynomialQuot :
    (MvPolynomial V R ⧸ sqIdeal R V) →ₐ[R] MultilinearAlg R V :=
  Ideal.Quotient.liftₐ (sqIdeal R V) (MvPolynomial.aeval (var (R := R))) (by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, rfl⟩
      simp [var_sq]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx])

/-- Evaluation of `ofMvPolynomialQuot` on a quotient class `[p]`. -/
@[simp] theorem ofMvPolynomialQuot_mk (p : MvPolynomial V R) :
    ofMvPolynomialQuot (Ideal.Quotient.mk (sqIdeal R V) p) =
      MvPolynomial.aeval (var (R := R)) p := by
  rfl

/-- `ofMvPolynomialQuot` is a left inverse to `toMvPolynomialQuot`. -/
theorem ofMvPolynomialQuot_toMvPolynomialQuot [Fintype V] (f : MultilinearAlg R V) :
    ofMvPolynomialQuot (toMvPolynomialQuot f) = f := by
  rw [toMvPolynomialQuot_apply, ofMvPolynomialQuot_mk]
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, map_prod, MvPolynomial.aeval_X, prod_var]
  refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans (sum_monomial f)
  rw [← monomial_empty, monomial_mul_monomial_of_disjoint (Finset.disjoint_empty_left S),
    Finset.empty_union, mul_one]

/-- `toMvPolynomialQuot` is a left inverse to `ofMvPolynomialQuot`. -/
theorem toMvPolynomialQuot_ofMvPolynomialQuot [Fintype V]
    (q : MvPolynomial V R ⧸ sqIdeal R V) :
    toMvPolynomialQuot (ofMvPolynomialQuot q) = q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hadd : ∀ f g : MultilinearAlg R V,
      toMvPolynomialQuot (f + g) = toMvPolynomialQuot f + toMvPolynomialQuot g := by
    intro f g
    simp only [toMvPolynomialQuot, add_coeff, map_add, add_mul, Finset.sum_add_distrib]
  have hzero : toMvPolynomialQuot (0 : MultilinearAlg R V) = 0 := by
    simp [toMvPolynomialQuot]
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [ofMvPolynomialQuot_mk, MvPolynomial.aeval_monomial]
    by_cases h : ∃ i ∈ s.support, 2 ≤ s i
    · rcases h with ⟨i, hi, h2⟩
      have hvar : (var (R := R) i) ^ (s i) = 0 := by
        rw [← Nat.add_sub_of_le h2, pow_add, var_sq, zero_mul]
      rw [Finsupp.prod, Finset.prod_eq_zero hi hvar, mul_zero, hzero]
      symm
      rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.monomial_eq, Finsupp.prod,
        ← Finset.mul_prod_erase s.support _ hi, ← Nat.add_sub_of_le h2, pow_add]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.subset_span ⟨i, rfl⟩)))
    · have hs1 : ∀ i ∈ s.support, s i = 1 := by
        intro i hi
        have hne : s i ≠ 0 := Finsupp.mem_support_iff.mp hi
        have hlt : ¬(2 ≤ s i) := fun h2 ↦ h ⟨i, hi, h2⟩
        omega
      have hprod : s.prod (fun i e ↦ (var (R := R) i) ^ e) = monomial s.support 1 := by
        rw [Finsupp.prod, ← prod_var]
        exact Finset.prod_congr rfl fun i hi ↦ by rw [hs1 i hi, pow_one]
      have hmul : algebraMap R (MultilinearAlg R V) a * monomial s.support 1 =
          monomial s.support a := by
        rw [← Algebra.smul_def]
        ext T
        simp only [smul_coeff, monomial_coeff]
        split_ifs <;> simp
      rw [hprod, hmul]
      simp only [toMvPolynomialQuot, monomial_coeff]
      congr 1
      rw [Finset.sum_eq_single s.support]
      · simp only [↓reduceIte, MvPolynomial.monomial_eq, Finsupp.prod]
        congr 1
        exact (Finset.prod_congr rfl fun i hi ↦ by rw [hs1 i hi, pow_one]).symm
      · intro T _ hT
        simp [hT]
      · intro hmem
        exact absurd (Finset.mem_univ s.support) hmem
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, hadd, hp₁, hp₂]

/-- Canonical `R`-algebra isomorphism `R[V]/(x_i^2) ≃ₐ[R] MultilinearAlg R V`
for a finite variable set `V`. -/
noncomputable def mvPolynomialQuotEquiv [Fintype V] :
    (MvPolynomial V R ⧸ sqIdeal R V) ≃ₐ[R] MultilinearAlg R V :=
  AlgEquiv.ofBijective ofMvPolynomialQuot
    ⟨Function.LeftInverse.injective toMvPolynomialQuot_ofMvPolynomialQuot,
     Function.RightInverse.surjective ofMvPolynomialQuot_toMvPolynomialQuot⟩

/-- Applying `mvPolynomialQuotEquiv` coincides with `ofMvPolynomialQuot`. -/
@[simp] theorem mvPolynomialQuotEquiv_apply [Fintype V] (q : MvPolynomial V R ⧸ sqIdeal R V) :
    mvPolynomialQuotEquiv q = ofMvPolynomialQuot q := by
  rfl

/-- Applying `mvPolynomialQuotEquiv.symm` coincides with `toMvPolynomialQuot`. -/
@[simp] theorem mvPolynomialQuotEquiv_symm_apply [Fintype V] (f : MultilinearAlg R V) :
    mvPolynomialQuotEquiv.symm f = toMvPolynomialQuot f := by
  apply mvPolynomialQuotEquiv.injective
  rw [AlgEquiv.apply_symm_apply, mvPolynomialQuotEquiv_apply,
    ofMvPolynomialQuot_toMvPolynomialQuot]

end MvPolynomialQuot

/-! ### Degree Filtration and Nilpotency on the Maximal Ideal -/

section Degree

variable {R : Type*} {V : Type*} [CommRing R] [DecidableEq V]

/-- The support of `f : MultilinearAlg R V` as a `Finset` of subsets of `V`. -/
@[expose]
noncomputable def supp [Fintype V] (f : MultilinearAlg R V) : Finset (Finset V) :=
  by classical exact Finset.univ.filter fun S ↦ f.coeff S ≠ 0

/-- The total degree of `f : MultilinearAlg R V`, defined as the maximum cardinality of a
subset `S` with nonzero coefficient `f.coeff S` (and `0` for `f = 0`). -/
@[expose]
noncomputable def deg [Fintype V] (f : MultilinearAlg R V) : ℕ :=
  (supp f).sup Finset.card

omit [DecidableEq V] in
/-- A subset `S` belongs to `supp f` if and only if `f.coeff S ≠ 0`. -/
theorem mem_supp_iff [Fintype V] (f : MultilinearAlg R V) (S : Finset V) :
    S ∈ supp f ↔ f.coeff S ≠ 0 := by
  classical simp [supp]

omit [DecidableEq V] in
/-- `deg f ≤ d` if and only if `f.coeff S = 0` for every subset `S` of cardinality `> d`. -/
theorem deg_le_iff [Fintype V] {f : MultilinearAlg R V} {d : ℕ} :
    deg f ≤ d ↔ ∀ S : Finset V, d < S.card → f.coeff S = 0 := by
  simp only [deg, Finset.sup_le_iff, mem_supp_iff]
  constructor
  · intro h S hS
    by_contra hne
    exact absurd (h S hne) (not_le.mpr hS)
  · intro h S hne
    by_contra hlt
    exact hne (h S (not_le.mp hlt))

omit [DecidableEq V] in
/-- If `deg f < S.card`, then `f.coeff S = 0`. -/
theorem coeff_eq_zero_of_deg_lt [Fintype V] {f : MultilinearAlg R V} {S : Finset V}
    (h : deg f < S.card) : f.coeff S = 0 :=
  deg_le_iff.mp le_rfl S h

omit [DecidableEq V] in
/-- The degree of `0` is `0`. -/
@[simp] theorem deg_zero [Fintype V] : deg (0 : MultilinearAlg R V) = 0 := by
  exact Nat.eq_zero_of_le_zero (deg_le_iff.mpr fun _ _ ↦ rfl)

/-- The degree of `1` is `0`. -/
@[simp] theorem deg_one [Fintype V] : deg (1 : MultilinearAlg R V) = 0 := by
  refine Nat.eq_zero_of_le_zero (deg_le_iff.mpr fun S hS ↦ ?_)
  have hne : S ≠ ∅ := by intro h; subst h; simp at hS
  simp [hne]

omit [DecidableEq V] in
/-- Subadditivity of degree under addition: `deg (f + g) ≤ max (deg f) (deg g)`. -/
theorem deg_add_le [Fintype V] (f g : MultilinearAlg R V) :
    deg (f + g) ≤ max (deg f) (deg g) := by
  rw [deg_le_iff]
  intro S hS
  rw [add_coeff, coeff_eq_zero_of_deg_lt (lt_of_le_of_lt (le_max_left _ _) hS),
    coeff_eq_zero_of_deg_lt (lt_of_le_of_lt (le_max_right _ _) hS), add_zero]

omit [DecidableEq V] in
/-- Scalar multiplication does not increase degree: `deg (c • f) ≤ deg f`. -/
theorem deg_smul_le [Fintype V] (c : R) (f : MultilinearAlg R V) :
    deg (c • f) ≤ deg f := by
  rw [deg_le_iff]
  intro S hS
  rw [smul_coeff, coeff_eq_zero_of_deg_lt hS, mul_zero]

/-- Subadditivity of degree under multiplication: `deg (f * g) ≤ deg f + deg g`. -/
theorem deg_mul_le [Fintype V] (f g : MultilinearAlg R V) :
    deg (f * g) ≤ deg f + deg g := by
  rw [deg_le_iff]
  intro S hS
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have hTS : T ⊆ S := Finset.mem_powerset.mp hT
  have hcard : (S \ T).card + T.card = S.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset hTS]
  by_cases h1 : deg f < T.card
  · rw [coeff_eq_zero_of_deg_lt h1, zero_mul]
  · have h2 : deg g < (S \ T).card := by omega
    rw [coeff_eq_zero_of_deg_lt h2, mul_zero]

/-- Degree bound for finite sums: if `deg (f i) ≤ d` for all `i ∈ s`, then `deg (∑ i ∈ s, f i) ≤ d`.
-/
theorem deg_sum_le [Fintype V] {ι : Type*} (s : Finset ι) (f : ι → MultilinearAlg R V)
    {d : ℕ} (hd : ∀ i ∈ s, deg (f i) ≤ d) :
    deg (∑ i ∈ s, f i) ≤ d := by
  rw [deg_le_iff]
  intro S hS
  rw [sum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  exact coeff_eq_zero_of_deg_lt (lt_of_le_of_lt (hd i hi) hS)

/-- If `f` has zero constant term, then `(f ^ k).coeff S = 0` whenever `S.card < k`. -/
theorem pow_coeff_eq_zero_of_card_lt {f : MultilinearAlg R V} (hf : f.coeff ∅ = 0) :
    ∀ (k : ℕ) (S : Finset V), S.card < k → (f ^ k).coeff S = 0 := by
  intro k
  induction k with
  | zero =>
    intro S hS
    omega
  | succ k ih =>
    intro S hS
    rw [pow_succ, mul_coeff]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    by_cases hEq : T = S
    · subst hEq
      simp [hf]
    · have hlt : T.card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hEq⟩)
      rw [ih T (by omega), zero_mul]

/-- Every element of `maximalIdeal R V` over a finite variable set `V` satisfies `f ^ k = 0` for
all `k > Fintype.card V`. -/
theorem pow_eq_zero_of_card_lt [Fintype V] {f : MultilinearAlg R V} (hf : f.coeff ∅ = 0)
    {k : ℕ} (hk : Fintype.card V < k) : f ^ k = 0 := by
  ext S
  exact pow_coeff_eq_zero_of_card_lt hf k S (lt_of_le_of_lt (Finset.card_le_univ S) hk)

end Degree

end MultilinearAlg

end PaperLib
