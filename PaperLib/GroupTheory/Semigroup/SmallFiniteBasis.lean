/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Universal.Polynomial
public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis

import PaperLib.ModelTheory.UniversalAlgebra.TermRetraction

/-!
# Finite Equational Bases for Small Finite Semigroups

Equational finite-basis results for semigroups and binary algebras over `binLanguage`: a
compatibility interface (`FirstOrder.Language.CompatibleBinOp`) bridging `Mul`/`Semigroup`
carriers to `binLanguage.Structure`, and direct proofs for left-zero semigroups, right-zero
semigroups, constant-product magmas, Boolean exclusive-or (`FirstOrder.Language.BoolXor`),
all semigroups of order at most two, and small finite examples of a non-associative magma of
order three and a nontrivial semigroup of order two.

## Main definitions

* `FirstOrder.Language.binOpTerm`: application of the binary operation symbol `binOp` to two
  `binLanguage`-terms.
* `FirstOrder.Language.CompatibleBinOp`: typeclass asserting that a `binLanguage.Structure` on a
  multiplicative carrier interprets `binOp` as `(x 0) * (x 1)`.
* `FirstOrder.Language.mulToBinStructure`, `FirstOrder.Language.mulCompatibleBinOp`: canonical
  `binLanguage.Structure` and `CompatibleBinOp` instance induced by `[Mul M]`.
* `FirstOrder.Language.Equiv.ofCompatibleBinOp`: canonical `binLanguage`-isomorphism between any
  `[CompatibleBinOp M]` structure and `mulToBinStructure M`.
* `Semigroup.boolXorBasis`: explicit four-equation equational basis for `BoolXor`.

## Main results

* `FirstOrder.Language.realize_binOpTerm`, `FirstOrder.Language.finEqTheory_eq_of_compatibleBinOp`,
  `FirstOrder.Language.isFinitelyBased_iff_of_compatibleBinOp`: realization law and invariance of
  finitary equational theories and finite basability under `CompatibleBinOp`.
* `Semigroup.isFinitelyBased_of_leftZero`, `Semigroup.isFinitelyBased_of_rightZero`,
  `Semigroup.isFinitelyBased_of_constMul`: explicit finite equational bases for left-zero
  semigroups, right-zero semigroups, and constant-product magmas of arbitrary cardinality.
* `Semigroup.mem_boolXorBasis_iff`, `Semigroup.boolXorBasis_def`,
  `Semigroup.boolXorBasis_subset_finEqTheory`,
  `Semigroup.models_boolXorBasis_iff_models_finEqTheory`,
  `Semigroup.isFinitelyBased_boolXor`: membership characterization, semantic equational-basis
  characterization, and finite basability of `BoolXor`.
* `Semigroup.isFinitelyBased_of_card_le_two`: complete classification proof that every finite
  semigroup of order at most two is finitely based over `binLanguage`.
* `Semigroup.exists_finite_nonAssoc_magma_card_three`,
  `Semigroup.exists_semigroup_card_two_nontrivial`: explicit examples of a non-associative
  order-three magma and a nontrivial order-two semigroup.

## References

* P. Perkins, "Bases for equational theories of semigroups", *Journal of Algebra* (1969),
  doi:10.1016/0021-8693(69)90058-1.
* S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics 78, Springer, 1981, doi:10.1007/978-1-4613-8130-3.
* J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  doi:10.1093/oso/9780198511946.001.0001, ISBN 0-19-851194-9.

## Tags

semigroups, equational bases, finite basis, universal algebra, Birkhoff completeness
-/

public section

universe u v

open FirstOrder

namespace FirstOrder.Language

/-! ### Compatibility Between `Mul` and `binLanguage.Structure` -/

section CompatibleBinOp

/-- Application of the unique binary operation symbol `binOp` to two `binLanguage`-terms. -/
def binOpTerm {α : Type v} (t₁ t₂ : binLanguage.Term α) : binLanguage.Term α :=
  binOp.apply₂ t₁ t₂

/-- Definitional unfolding of `binOpTerm`. -/
theorem binOpTerm_def {α : Type v} (t₁ t₂ : binLanguage.Term α) :
    binOpTerm t₁ t₂ = binOp.apply₂ t₁ t₂ := by
  rfl

/-- A `binLanguage`-structure on a carrier `M` with `[Mul M]` is compatible with multiplication
when `binOp` is interpreted as `(x 0) * (x 1)`. -/
class CompatibleBinOp (M : Type u) [Mul M] extends binLanguage.Structure M where
  /-- Interpretation of `binOp` coincides with the `Mul` operation on `M`. -/
  funMap_binOp : ∀ x : Fin 2 → M, Structure.funMap binOp x = x 0 * x 1

attribute [simp] CompatibleBinOp.funMap_binOp

/-- Realization of `binOpTerm t₁ t₂` in any `CompatibleBinOp` structure equals the product of the
realizations of `t₁` and `t₂`. -/
@[simp] theorem realize_binOpTerm {M : Type u} [Mul M] [CompatibleBinOp M] {α : Type v}
    (t₁ t₂ : binLanguage.Term α) (v : α → M) :
    (binOpTerm t₁ t₂).realize v = t₁.realize v * t₂.realize v := by
  rw [binOpTerm_def, Functions.apply₂, Term.realize_func, CompatibleBinOp.funMap_binOp]
  rfl

/-- Canonical `binLanguage`-structure induced by a `Mul` instance on `M`. -/
@[expose, instance_reducible]
def mulToBinStructure (M : Type u) [Mul M] : binLanguage.Structure M where
  funMap {n} f x := match n, f with
    | 2, PUnit.unit => x 0 * x 1
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of `binOp` under `mulToBinStructure M`. -/
@[simp] theorem mulToBinStructure_funMap_binOp {M : Type u} [Mul M] (x : Fin 2 → M) :
    @Structure.funMap binLanguage M (mulToBinStructure M) 2 binOp x = x 0 * x 1 :=
  rfl

/-- Canonical `CompatibleBinOp` witness for `mulToBinStructure M`. -/
@[expose, instance_reducible]
def mulCompatibleBinOp (M : Type u) [Mul M] : CompatibleBinOp M where
  toStructure := mulToBinStructure M
  funMap_binOp _ := rfl

/-- The identity map is a `binLanguage`-isomorphism from any `[CompatibleBinOp M]` structure to
`mulToBinStructure M`. -/
def Equiv.ofCompatibleBinOp (M : Type u) [Mul M] [inst : CompatibleBinOp M] :
    @FirstOrder.Language.Equiv binLanguage M M inst.toStructure (mulToBinStructure M) :=
  @FirstOrder.Language.Equiv.mk binLanguage M M inst.toStructure (mulToBinStructure M)
    (_root_.Equiv.refl M)
    (fun {n} f x ↦ match n, f with
      | 2, PUnit.unit => CompatibleBinOp.funMap_binOp x)
    (fun {_} r _ ↦ Empty.elim r)

/-- Forward evaluation of `Equiv.ofCompatibleBinOp M` is the identity. -/
@[simp] theorem Equiv.ofCompatibleBinOp_apply (M : Type u) [Mul M] [inst : CompatibleBinOp M]
    (x : M) :
    (@FirstOrder.Language.Equiv.toEquiv binLanguage M M inst.toStructure (mulToBinStructure M)
      (Equiv.ofCompatibleBinOp M)) x = x := by
  rfl

/-- Inverse evaluation of `Equiv.ofCompatibleBinOp M` is the identity. -/
@[simp] theorem Equiv.ofCompatibleBinOp_symm_apply (M : Type u) [Mul M] [inst : CompatibleBinOp M]
    (x : M) :
    (@FirstOrder.Language.Equiv.toEquiv binLanguage M M inst.toStructure (mulToBinStructure M)
      (Equiv.ofCompatibleBinOp M)).symm x = x := by
  rfl

/-- Any `[CompatibleBinOp M]` structure has the same finitary equational theory as
`mulToBinStructure M`. -/
theorem finEqTheory_eq_of_compatibleBinOp (M : Type u) [Mul M] [inst : CompatibleBinOp M] :
    finEqTheory binLanguage M = @finEqTheory binLanguage M (mulToBinStructure M) :=
  @Equiv.finEqTheory_eq binLanguage M M inst.toStructure (mulToBinStructure M)
    (Equiv.ofCompatibleBinOp M)

/-- Finite basability of a `[CompatibleBinOp M]` structure is equivalent to finite basability of
`mulToBinStructure M`. -/
theorem isFinitelyBased_iff_of_compatibleBinOp (M : Type u) [Mul M] [inst : CompatibleBinOp M] :
    IsFinitelyBased binLanguage M ↔ @IsFinitelyBased binLanguage M (mulToBinStructure M) :=
  @Equiv.isFinitelyBased_iff binLanguage M M inst.toStructure (mulToBinStructure M)
    (Equiv.ofCompatibleBinOp M)

end CompatibleBinOp

end FirstOrder.Language

namespace Semigroup

open FirstOrder.Language

/-! ### Private Syntactic and Classification Helpers -/

private lemma binLanguage_ne_two_empty : ∀ n : ℕ, n ≠ 2 → IsEmpty (binLanguage.Functions n)
  | 0, _ => inferInstanceAs (IsEmpty Empty)
  | 1, _ => inferInstanceAs (IsEmpty Empty)
  | 2, h => (h rfl).elim
  | _ + 3, _ => inferInstanceAs (IsEmpty Empty)

private lemma realize_binOpTerm_funMap {A : Type*} [binLanguage.Structure A] {α : Type*}
    (t₁ t₂ : binLanguage.Term α) (v : α → A) :
    (binOpTerm t₁ t₂).realize v = Structure.funMap binOp ![t₁.realize v, t₂.realize v] := by
  rw [binOpTerm_def, Functions.apply₂, Term.realize_func]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma isFinitelyBased_of_subsingleton {S : Type u} [binLanguage.Structure S]
    [Subsingleton S] : IsFinitelyBased binLanguage S := by
  rw [isFinitelyBased_iff]
  have hEq : finEqTheory binLanguage S = Set.univ := by
    ext ⟨n, s, t⟩
    simp only [mem_finEqTheory_iff, Set.mem_univ, iff_true, satisfiesEquation_iff]
    intro v
    exact Subsingleton.elim _ _
  rw [hEq]
  exact isFinitelyBasedTheory_univ

private def projVar (idx : Fin 2) {α : Type*} : binLanguage.Term α → α
  | .var a => a
  | .func (l := n) f ts =>
    match n, f with
    | 2, PUnit.unit => projVar idx (ts idx)

private lemma realize_eq_projVar {A : Type*} [binLanguage.Structure A] (idx : Fin 2)
    (hP : ∀ x y : A, Structure.funMap (L := binLanguage) binOp ![x, y] = ![x, y] idx)
    {α : Type*} (t : binLanguage.Term α) (v : α → A) :
    t.realize v = v (projVar idx t) := by
  induction t with
  | var a => rfl
  | @func n f ts ih =>
    obtain rfl : n = 2 := by_contra fun hn ↦ (binLanguage_ne_two_empty n hn).elim f
    obtain rfl : f = binOp := by cases f; rfl
    rw [Term.realize_func]
    have hfun : (fun i : Fin 2 ↦ (ts i).realize v) = ![(ts 0).realize v, (ts 1).realize v] := by
      funext i; fin_cases i <;> rfl
    rw [hfun, hP]
    fin_cases idx
    · exact ih 0
    · exact ih 1

private def oddVars {α : Type*} [DecidableEq α] : binLanguage.Term α → Finset α
  | .var a => {a}
  | .func (l := n) f ts =>
    match n, f with
    | 2, PUnit.unit => symmDiff (oddVars (ts 0)) (oddVars (ts 1))

private lemma prod_mul_prod_eq_prod_symmDiff {α : Type*} [DecidableEq α] {G : Type*}
    [CommMonoid G] (hsq : ∀ x : G, x * x = 1) (s t : Finset α) (f : α → G) :
    (∏ i ∈ s, f i) * (∏ i ∈ t, f i) = ∏ i ∈ symmDiff s t, f i := by
  have hs : s = (s \ t) ∪ (s ∩ t) := (Finset.sdiff_union_inter s t).symm
  have ht : t = (t \ s) ∪ (s ∩ t) := by
    rw [Finset.inter_comm, Finset.sdiff_union_inter]
  have hd1 : Disjoint (s \ t) (s ∩ t) := Finset.disjoint_sdiff_inter s t
  have hd2 : Disjoint (t \ s) (s ∩ t) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter t s
  have hd3 : Disjoint (s \ t) (t \ s) := disjoint_sdiff_sdiff
  have hsym : symmDiff s t = (s \ t) ∪ (t \ s) := Finset.symmDiff_def s t
  have h1 : ∏ i ∈ s, f i = (∏ i ∈ s \ t, f i) * (∏ i ∈ s ∩ t, f i) := by
    conv_lhs => rw [hs]
    exact Finset.prod_union hd1
  have h2 : ∏ i ∈ t, f i = (∏ i ∈ t \ s, f i) * (∏ i ∈ s ∩ t, f i) := by
    conv_lhs => rw [ht]
    exact Finset.prod_union hd2
  rw [h1, h2]
  calc
    ((∏ i ∈ s \ t, f i) * (∏ i ∈ s ∩ t, f i)) *
        ((∏ i ∈ t \ s, f i) * (∏ i ∈ s ∩ t, f i))
      = ((∏ i ∈ s \ t, f i) * (∏ i ∈ t \ s, f i)) *
          ((∏ i ∈ s ∩ t, f i) * (∏ i ∈ s ∩ t, f i)) := by ac_rfl
    _ = ((∏ i ∈ s \ t, f i) * (∏ i ∈ t \ s, f i)) *
          (∏ i ∈ s ∩ t, f i * f i) := by rw [Finset.prod_mul_distrib]
    _ = (∏ i ∈ s \ t, f i) * (∏ i ∈ t \ s, f i) := by
          simp only [hsq, Finset.prod_const_one, mul_one]
    _ = ∏ i ∈ symmDiff s t, f i := by rw [hsym, Finset.prod_union hd3]

/-! ### Direct Finite-Basis Theorems for Special Semigroup Families -/

section SpecialFamilies

private lemma isFinitelyBased_of_proj (idx : Fin 2) {S : Type u} [Mul S]
    (h : ∀ x y : S, x * y = ![x, y] idx) :
    @FirstOrder.Language.IsFinitelyBased FirstOrder.Language.binLanguage S
      (FirstOrder.Language.mulToBinStructure S) := by
  let _ : binLanguage.Structure S := mulToBinStructure S
  rcases subsingleton_or_nontrivial S with _ | _
  · exact isFinitelyBased_of_subsingleton
  · classical
    let eqP : binLanguage.FinEquation := ⟨2, binOpTerm (.var 0) (.var 1), .var idx⟩
    refine ⟨{eqP}, fun e he ↦ ?_, fun ⟨n, s, t⟩ hst ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_singleton] at he
      subst he
      rw [mem_finEqTheory_iff, satisfiesEquation_iff]
      intro v
      rw [realize_binOpTerm_funMap]
      change v 0 * v 1 = v idx
      fin_cases idx
      · exact h (v 0) (v 1)
      · exact h (v 0) (v 1)
    · rw [mem_finEqTheory_iff, satisfiesEquation_iff] at hst
      obtain ⟨a, b, hab⟩ := exists_pair_ne S
      have hpv : projVar idx s = projVar idx t := by
        by_contra hne
        let v : Fin n → S := fun i ↦ if i = projVar idx s then a else b
        have hval := hst v
        rw [realize_eq_projVar idx h s v, realize_eq_projVar idx h t v] at hval
        dsimp only [v] at hval
        split_ifs at hval with h₁ h₂
        · exact hne h₂.symm
        · exact hab hval
        · exact (h₁ rfl).elim
        · exact (h₁ rfl).elim
      rw [derives_fin_iff_forall_modelsFinEquations_zero.{0}]
      intro A hA
      have hAx : ∀ x y : A,
          Structure.funMap (L := binLanguage) binOp ![x, y] = ![x, y] idx := by
        intro x y
        have hsat := (mem_modelsFinEquations_iff.mp hA) eqP
          (Finset.mem_coe.mpr (Finset.mem_singleton_self eqP))
        have hxy := (satisfiesEquation_iff.mp hsat) ![x, y]
        simpa only [eqP, realize_binOpTerm_funMap, Term.realize_var, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] using hxy
      rw [satisfiesEquation_iff]
      intro v
      rw [realize_eq_projVar idx hAx s v, realize_eq_projVar idx hAx t v, hpv]

/-- Every left-zero semigroup (`∀ x y, x * y = x`) of arbitrary cardinality is finitely based over
`binLanguage`, with basis `{x₀ * x₁ ≈ x₀}` when nontrivial and `{x₀ ≈ x₁}` otherwise. -/
theorem isFinitelyBased_of_leftZero {S : Type u} [Mul S]
    (h : ∀ x y : S, x * y = x) :
    @FirstOrder.Language.IsFinitelyBased FirstOrder.Language.binLanguage S
      (FirstOrder.Language.mulToBinStructure S) :=
  isFinitelyBased_of_proj 0 fun x y ↦ h x y

/-- Every right-zero semigroup (`∀ x y, x * y = y`) of arbitrary cardinality is finitely based over
`binLanguage`, with basis `{x₀ * x₁ ≈ x₁}` when nontrivial and `{x₀ ≈ x₁}` otherwise. -/
theorem isFinitelyBased_of_rightZero {S : Type u} [Mul S]
    (h : ∀ x y : S, x * y = y) :
    @FirstOrder.Language.IsFinitelyBased FirstOrder.Language.binLanguage S
      (FirstOrder.Language.mulToBinStructure S) :=
  isFinitelyBased_of_proj 1 fun x y ↦ h x y

private lemma not_satisfies_var_func_of_constMul {S : Type u} [Mul S]
    (c d : S) (hdc : d ≠ c) (hmul_c : ∀ x y : S, x * y = c)
    {n m : ℕ} (i : Fin n) (f : binLanguage.Functions m) (ts : Fin m → binLanguage.Term (Fin n))
    (hval : let _ : binLanguage.Structure S := mulToBinStructure S
      ∀ v : Fin n → S, (Term.var i : binLanguage.Term (Fin n)).realize v =
        (Term.func f ts).realize v) : False := by
  let _ : binLanguage.Structure S := mulToBinStructure S
  obtain rfl : m = 2 := by_contra fun hm ↦ (binLanguage_ne_two_empty m hm).elim f
  obtain rfl : f = binOp := by cases f; rfl
  have hd := hval (fun _ ↦ d)
  rw [Term.realize_var, Term.realize_func] at hd
  have hfun : Structure.funMap (L := binLanguage) binOp
      (fun k : Fin 2 ↦ (ts k).realize (fun _ ↦ d)) = c :=
    hmul_c _ _
  exact hdc (hd.trans hfun)

/-- Every magma with constant multiplication (`∀ x₁ y₁ x₂ y₂, x₁ * y₁ = x₂ * y₂`) is finitely based
over `binLanguage`, with basis `{x₀ * x₁ ≈ x₂ * x₃}` when nontrivial and `{x₀ ≈ x₁}` otherwise. -/
theorem isFinitelyBased_of_constMul {S : Type u} [Mul S]
    (h : ∀ x₁ y₁ x₂ y₂ : S, x₁ * y₁ = x₂ * y₂) :
    @FirstOrder.Language.IsFinitelyBased FirstOrder.Language.binLanguage S
      (FirstOrder.Language.mulToBinStructure S) := by
  let _ : binLanguage.Structure S := mulToBinStructure S
  rcases subsingleton_or_nontrivial S with _ | _
  · exact isFinitelyBased_of_subsingleton
  · classical
    let eqC : binLanguage.FinEquation :=
      ⟨4, binOpTerm (.var 0) (.var 1), binOpTerm (.var 2) (.var 3)⟩
    refine ⟨{eqC}, fun e he ↦ ?_, fun ⟨n, s, t⟩ hst ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_singleton] at he
      subst he
      rw [mem_finEqTheory_iff, satisfiesEquation_iff]
      intro v
      rw [realize_binOpTerm_funMap, realize_binOpTerm_funMap]
      exact h (v 0) (v 1) (v 2) (v 3)
    · rw [mem_finEqTheory_iff, satisfiesEquation_iff] at hst
      obtain ⟨a, b, hab⟩ := exists_pair_ne S
      let c : S := a * a
      have hmul_c : ∀ x y : S, x * y = c := fun x y ↦ h x y a a
      have hex_ne : ∃ d : S, d ≠ c := by
        by_cases hac : a = c
        · exact ⟨b, fun hbc ↦ hab (hac.trans hbc.symm)⟩
        · exact ⟨a, hac⟩
      obtain ⟨d, hdc⟩ := hex_ne
      cases s with
      | var i =>
        cases t with
        | var j =>
          have hij : i = j := by
            by_contra hne
            have hval := hst (fun k ↦ if k = i then a else b)
            simp only [Term.realize_var, ↓reduceIte] at hval
            split_ifs at hval with h₁
            · exact hne h₁.symm
            · exact hab hval
          subst hij
          exact Derives.refl (.var i)
        | @func m f ts =>
          exact (not_satisfies_var_func_of_constMul c d hdc hmul_c i f ts hst).elim
      | @func m₁ f₁ ts₁ =>
        obtain rfl : m₁ = 2 := by_contra fun hm ↦ (binLanguage_ne_two_empty m₁ hm).elim f₁
        obtain rfl : f₁ = binOp := by cases f₁; rfl
        cases t with
        | var j =>
          exact (not_satisfies_var_func_of_constMul c d hdc hmul_c j binOp ts₁
            fun v ↦ (hst v).symm).elim
        | @func m₂ f₂ ts₂ =>
          obtain rfl : m₂ = 2 := by_contra fun hm ↦ (binLanguage_ne_two_empty m₂ hm).elim f₂
          obtain rfl : f₂ = binOp := by cases f₂; rfl
          let σ : Fin 4 → binLanguage.Term (Fin n) := ![ts₁ 0, ts₁ 1, ts₂ 0, ts₂ 1]
          have hmem : (⟨4, binOpTerm (.var 0) (.var 1), binOpTerm (.var 2) (.var 3)⟩ :
              binLanguage.FinEquation) ∈ ({eqC} : Finset binLanguage.FinEquation) :=
            Finset.mem_singleton_self eqC
          have hder := Derives.of_mem (E := (({eqC} : Finset binLanguage.FinEquation) :
            Set binLanguage.FinEquation)) (Finset.mem_coe.mpr hmem) σ
          have hs_eq : (binOpTerm (.var 0) (.var 1)).subst σ = Term.func binOp ts₁ := by
            rw [binOpTerm_def, Functions.apply₂]
            change Term.func binOp (fun k : Fin 2 ↦ (![Term.var 0, Term.var 1] k).subst σ) =
              Term.func binOp ts₁
            congr 1; funext k; fin_cases k <;> rfl
          have ht_eq : (binOpTerm (.var 2) (.var 3)).subst σ = Term.func binOp ts₂ := by
            rw [binOpTerm_def, Functions.apply₂]
            change Term.func binOp (fun k : Fin 2 ↦ (![Term.var 2, Term.var 3] k).subst σ) =
              Term.func binOp ts₂
            congr 1; funext k; fin_cases k <;> rfl
          rw [hs_eq, ht_eq] at hder
          exact hder

end SpecialFamilies

/-! ### Four-Equation Finite Basis for `BoolXor` -/

section BoolXorBasis

/-- Explicit four-equation commutative-associative-involution basis for `BoolXor` over
`binLanguage`: associativity, commutativity, left square-identity `(x₀ * x₀) * x₁ ≈ x₁`, and
constant squares `x₀ * x₀ ≈ x₁ * x₁`. -/
noncomputable def boolXorBasis : Finset binLanguage.FinEquation := by
  classical
  exact
    {(⟨3, binOpTerm (binOpTerm (.var 0) (.var 1)) (.var 2),
        binOpTerm (.var 0) (binOpTerm (.var 1) (.var 2))⟩ : binLanguage.FinEquation),
     (⟨2, binOpTerm (.var 0) (.var 1), binOpTerm (.var 1) (.var 0)⟩ : binLanguage.FinEquation),
     (⟨2, binOpTerm (binOpTerm (.var 0) (.var 0)) (.var 1), .var 1⟩ : binLanguage.FinEquation),
     (⟨2, binOpTerm (.var 0) (.var 0), binOpTerm (.var 1) (.var 1)⟩ : binLanguage.FinEquation)}

/-- Membership characterization for the four-equation `BoolXor` equational basis `boolXorBasis`. -/
@[simp]
theorem mem_boolXorBasis_iff {e : binLanguage.FinEquation} :
    e ∈ boolXorBasis ↔
      e = ⟨3, binOpTerm (binOpTerm (.var 0) (.var 1)) (.var 2),
            binOpTerm (.var 0) (binOpTerm (.var 1) (.var 2))⟩ ∨
      e = ⟨2, binOpTerm (.var 0) (.var 1), binOpTerm (.var 1) (.var 0)⟩ ∨
      e = ⟨2, binOpTerm (binOpTerm (.var 0) (.var 0)) (.var 1), .var 1⟩ ∨
      e = ⟨2, binOpTerm (.var 0) (.var 0), binOpTerm (.var 1) (.var 1)⟩ := by
  classical
  simp [boolXorBasis]

/-- Explicit four-equation set unfolding of `Semigroup.boolXorBasis`. -/
theorem boolXorBasis_def :
    (boolXorBasis : Set binLanguage.FinEquation) =
      {⟨3, binOpTerm (binOpTerm (.var 0) (.var 1)) (.var 2),
          binOpTerm (.var 0) (binOpTerm (.var 1) (.var 2))⟩,
       ⟨2, binOpTerm (.var 0) (.var 1), binOpTerm (.var 1) (.var 0)⟩,
       ⟨2, binOpTerm (binOpTerm (.var 0) (.var 0)) (.var 1), .var 1⟩,
       ⟨2, binOpTerm (.var 0) (.var 0), binOpTerm (.var 1) (.var 1)⟩} := by
  ext e
  simp [mem_boolXorBasis_iff]

@[instance_reducible]
private def boolXorCommMonoid {A : Type u} [binLanguage.Structure A] (a₀ : A)
    (hA : ∀ e ∈ boolXorBasis, SatisfiesEquation A e.2.1 e.2.2) : CommMonoid A :=
  let op : A → A → A := fun x y ↦ Structure.funMap (L := binLanguage) binOp ![x, y]
  have hassoc : ∀ x y z : A, op (op x y) z = op x (op y z) := fun x y z ↦ by
    let e : binLanguage.FinEquation :=
      ⟨3, binOpTerm (binOpTerm (.var 0) (.var 1)) (.var 2),
        binOpTerm (.var 0) (binOpTerm (.var 1) (.var 2))⟩
    have h := (satisfiesEquation_iff.mp (hA e (mem_boolXorBasis_iff.mpr (.inl rfl)))) ![x, y, z]
    dsimp only [e] at h
    simpa [realize_binOpTerm_funMap, op] using h
  have hcomm : ∀ x y : A, op x y = op y x := fun x y ↦ by
    let e : binLanguage.FinEquation :=
      ⟨2, binOpTerm (.var 0) (.var 1), binOpTerm (.var 1) (.var 0)⟩
    have h := (satisfiesEquation_iff.mp
      (hA e (mem_boolXorBasis_iff.mpr (.inr (.inl rfl))))) ![x, y]
    dsimp only [e] at h
    simpa [realize_binOpTerm_funMap, op] using h
  have hsqId : ∀ x y : A, op (op x x) y = y := fun x y ↦ by
    let e : binLanguage.FinEquation :=
      ⟨2, binOpTerm (binOpTerm (.var 0) (.var 0)) (.var 1), .var 1⟩
    have h := (satisfiesEquation_iff.mp
      (hA e (mem_boolXorBasis_iff.mpr (.inr (.inr (.inl rfl)))))) ![x, y]
    dsimp only [e] at h
    simpa [realize_binOpTerm_funMap, op] using h
  { mul := op
    mul_assoc := hassoc
    mul_comm := hcomm
    one := op a₀ a₀
    one_mul := fun x ↦ hsqId a₀ x
    mul_one := fun x ↦ by
      change op x (op a₀ a₀) = x
      rw [hcomm, hsqId a₀ x] }

private lemma boolXorCommMonoid_mul_self {A : Type u} [binLanguage.Structure A] (a₀ : A)
    (hA : ∀ e ∈ boolXorBasis, SatisfiesEquation A e.2.1 e.2.2) (x : A) :
    let _ : CommMonoid A := boolXorCommMonoid a₀ hA
    x * x = 1 := by
  let e : binLanguage.FinEquation :=
    ⟨2, binOpTerm (.var 0) (.var 0), binOpTerm (.var 1) (.var 1)⟩
  have h := (satisfiesEquation_iff.mp
    (hA e (mem_boolXorBasis_iff.mpr (.inr (.inr (.inr rfl)))))) ![x, a₀]
  dsimp only [e] at h
  change Structure.funMap (L := binLanguage) binOp ![x, x] =
    Structure.funMap (L := binLanguage) binOp ![a₀, a₀]
  simpa [realize_binOpTerm_funMap] using h

private lemma models_boolXorBasis_realize {A : Type u} [binLanguage.Structure A] (a₀ : A)
    (hA : ∀ e ∈ boolXorBasis, SatisfiesEquation A e.2.1 e.2.2) {n : ℕ}
    (t : binLanguage.Term (Fin n)) (v : Fin n → A) :
    let _ : CommMonoid A := boolXorCommMonoid a₀ hA
    t.realize v = ∏ i ∈ oddVars t, v i := by
  let _ : CommMonoid A := boolXorCommMonoid a₀ hA
  induction t with
  | var a => simp [oddVars]
  | @func m f ts ih =>
    obtain rfl : m = 2 := by_contra fun hm ↦ (binLanguage_ne_two_empty m hm).elim f
    obtain rfl : f = binOp := by cases f; rfl
    have hsub : (Term.func binOp ts).realize v = ((ts 0).realize v) * ((ts 1).realize v) := by
      rw [Term.realize_func]
      exact congrArg (Structure.funMap (L := binLanguage) binOp)
        (funext fun i ↦ by fin_cases i <;> rfl)
    rw [hsub, ih 0, ih 1]
    exact prod_mul_prod_eq_prod_symmDiff (boolXorCommMonoid_mul_self a₀ hA)
      (oddVars (ts 0)) (oddVars (ts 1)) v

private lemma boolXor_satisfies_boolXorBasis :
    ∀ e ∈ boolXorBasis, SatisfiesEquation BoolXor e.2.1 e.2.2 := by
  intro e he
  simp only [mem_boolXorBasis_iff] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    (rw [satisfiesEquation_iff]; intro v;
     simp only [realize_binOpTerm_funMap, Term.realize_var, BoolXor.funMap_binOp,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
     apply BoolXor.ext; dsimp only)
  · exact (by decide : ∀ a b c : Bool, ((a != b) != c) = (a != (b != c)))
      (v 0).toBool (v 1).toBool (v 2).toBool
  · exact (by decide : ∀ a b : Bool, (a != b) = (b != a)) (v 0).toBool (v 1).toBool
  · exact (by decide : ∀ a b : Bool, ((a != a) != b) = b) (v 0).toBool (v 1).toBool
  · exact (by decide : ∀ a b : Bool, (a != a) = (b != b)) (v 0).toBool (v 1).toBool

/-- `boolXorBasis` is an equational basis for `BoolXor` over `binLanguage`, hence `BoolXor` is
finitely based. -/
theorem isFinitelyBased_boolXor :
    FirstOrder.Language.IsFinitelyBased FirstOrder.Language.binLanguage
      FirstOrder.Language.BoolXor := by
  refine ⟨boolXorBasis, fun e he ↦ ?_, fun ⟨n, s, t⟩ hst ↦ ?_⟩
  · exact mem_finEqTheory_iff.mpr (boolXor_satisfies_boolXorBasis e (Finset.mem_coe.mp he))
  · rw [mem_finEqTheory_iff] at hst
    have hodd : oddVars s = oddVars t := by
      let _ : CommMonoid BoolXor := boolXorCommMonoid ⟨false⟩ boolXor_satisfies_boolXorBasis
      have hone : (1 : BoolXor) = ⟨false⟩ := rfl
      ext a
      let v : Fin n → BoolXor := fun i ↦ ⟨decide (i = a)⟩
      have hreal : ∀ u : binLanguage.Term (Fin n),
          u.realize v = if a ∈ oddVars u then ⟨true⟩ else ⟨false⟩ := fun u ↦ by
        rw [models_boolXorBasis_realize ⟨false⟩ boolXor_satisfies_boolXorBasis u v]
        by_cases ha : a ∈ oddVars u
        · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ha).elim, Finset.prod_eq_single a]
          · simp [v]
          · intro b _ hba
            change BoolXor.ofBool (decide (b = a)) = 1
            rw [hone, decide_eq_false hba]
          · intro hnot; exact (hnot ha).elim
        · rw [ite_eq_right_iff.mpr fun hmem ↦ (ha hmem).elim, Finset.prod_eq_one]
          · exact hone
          · intro b hb
            change BoolXor.ofBool (decide (b = a)) = 1
            rw [hone, decide_eq_false (fun (hba : b = a) ↦ ha (hba ▸ hb))]
      have heq := (satisfiesEquation_iff.mp hst) v
      rw [hreal s, hreal t] at heq
      by_cases hs : a ∈ oddVars s <;> by_cases ht : a ∈ oddVars t <;> simp [hs, ht] at heq ⊢
    rw [derives_fin_iff_forall_modelsFinEquations_zero.{0}]
    intro A hA
    rw [satisfiesEquation_iff]
    intro v
    have hAb : ∀ e ∈ boolXorBasis, SatisfiesEquation A e.2.1 e.2.2 := fun e he ↦
      (mem_modelsFinEquations_iff.mp hA) e (Finset.mem_coe.mpr he)
    obtain ⟨i₀, _⟩ := Term.varFinset_nonempty binLanguage_ne_two_empty s
    rw [models_boolXorBasis_realize (v i₀) hAb s v, models_boolXorBasis_realize (v i₀) hAb t v,
      hodd]

end BoolXorBasis

/-! ### Complete Classification of Semigroups of Order at Most Two -/

section CardLeTwo

private def mkBoolOp (c00 c01 c10 c11 : Bool) : Bool → Bool → Bool
  | false, false => c00
  | false, true => c01
  | true, false => c10
  | true, true => c11

private lemma bool_assoc_table_cases (c00 c01 c10 c11 : Bool)
    (hassoc : ∀ a b c : Bool,
      mkBoolOp c00 c01 c10 c11 (mkBoolOp c00 c01 c10 c11 a b) c =
        mkBoolOp c00 c01 c10 c11 a (mkBoolOp c00 c01 c10 c11 b c)) :
    (c00, c01, c10, c11) = (false, false, false, false) ∨
    (c00, c01, c10, c11) = (true, true, true, true) ∨
    (c00, c01, c10, c11) = (false, false, true, true) ∨
    (c00, c01, c10, c11) = (false, true, false, true) ∨
    (c00, c01, c10, c11) = (false, false, false, true) ∨
    (c00, c01, c10, c11) = (false, true, true, true) ∨
    (c00, c01, c10, c11) = (false, true, true, false) ∨
    (c00, c01, c10, c11) = (true, false, false, true) := by
  revert c00 c01 c10 c11 hassoc
  decide

private lemma bool_assoc_cases (op : Bool → Bool → Bool)
    (hassoc : ∀ a b c : Bool, op (op a b) c = op a (op b c)) :
    (∀ x y, op x y = false) ∨
    (∀ x y, op x y = true) ∨
    (∀ x y, op x y = x) ∨
    (∀ x y, op x y = y) ∨
    (∀ x y, op x y = (x && y)) ∨
    (∀ x y, op x y = (x || y)) ∨
    (∀ x y, op x y = (x != y)) ∨
    (∀ x y, op x y = (x == y)) := by
  have hop : op = mkBoolOp (op false false) (op false true) (op true false) (op true true) := by
    funext x y; cases x <;> cases y <;> rfl
  have htab := bool_assoc_table_cases (op false false) (op false true)
    (op true false) (op true true) (hop ▸ hassoc)
  rcases htab with h | h | h | h | h | h | h | h <;>
    obtain ⟨h00, h01, h10, h11⟩ := by simpa only [Prod.mk.injEq] using h
  · exact Or.inl fun x y ↦ by cases x <;> cases y <;> simp [h00, h01, h10, h11]
  · exact Or.inr (Or.inl fun x y ↦ by cases x <;> cases y <;> simp [h00, h01, h10, h11])
  · exact Or.inr (Or.inr (Or.inl fun x y ↦ by cases x <;> cases y <;> simp [h00, h01, h10, h11]))
  · exact Or.inr (Or.inr (Or.inr (Or.inl fun x y ↦ by
      cases x <;> cases y <;> simp [h00, h01, h10, h11])))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun x y ↦ by
      cases x <;> cases y <;> simp [h00, h01, h10, h11]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun x y ↦ by
      cases x <;> cases y <;> simp [h00, h01, h10, h11])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun x y ↦ by
      cases x <;> cases y <;> simp [h00, h01, h10, h11]))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun x y ↦ by
      cases x <;> cases y <;> simp [h00, h01, h10, h11]))))))

private def binEquivBoolAnd {S : Type u} [Mul S] (e : S ≃ Bool)
    (he : ∀ x y : S, e (x * y) = (e x && e y)) :
    @FirstOrder.Language.Equiv binLanguage S BoolAnd (mulToBinStructure S) inferInstance :=
  @FirstOrder.Language.Equiv.mk binLanguage S BoolAnd (mulToBinStructure S) inferInstance
    (e.trans ⟨BoolAnd.ofBool, BoolAnd.toBool, fun _ ↦ rfl, fun _ ↦ rfl⟩)
    (fun {n} f x ↦ match n, f with
      | 2, PUnit.unit => BoolAnd.ext (he (x 0) (x 1)))
    (fun {_} r ↦ Empty.elim r)

private def binEquivBoolXor {S : Type u} [Mul S] (e : S ≃ Bool)
    (he : ∀ x y : S, e (x * y) = (e x != e y)) :
    @FirstOrder.Language.Equiv binLanguage S BoolXor (mulToBinStructure S) inferInstance :=
  @FirstOrder.Language.Equiv.mk binLanguage S BoolXor (mulToBinStructure S) inferInstance
    (e.trans ⟨BoolXor.ofBool, BoolXor.toBool, fun _ ↦ rfl, fun _ ↦ rfl⟩)
    (fun {n} f x ↦ match n, f with
      | 2, PUnit.unit => BoolXor.ext (he (x 0) (x 1)))
    (fun {_} r ↦ Empty.elim r)

/-- Direct proof under standard Lean axioms that every finite semigroup of order at most two is
finitely based over `binLanguage`, via full classification into trivial, constant, left-zero,
right-zero, Boolean-conjunction, and Boolean-XOR semigroups. -/
theorem isFinitelyBased_of_card_le_two {S : Type u} [Semigroup S] [Fintype S]
    (hcard : Fintype.card S ≤ 2) :
    @FirstOrder.Language.IsFinitelyBased FirstOrder.Language.binLanguage S
      (FirstOrder.Language.mulToBinStructure S) := by
  let _ : binLanguage.Structure S := mulToBinStructure S
  -- Step 1: Handle trivial (`|S| ≤ 1`) semigroups via the universal equational theory.
  by_cases hle1 : Fintype.card S ≤ 1
  · have _ : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hle1
    exact isFinitelyBased_of_subsingleton
  -- Step 2: For `|S| = 2`, pass to `Bool` and classify the 8 associative tables.
  · have hcard2 : Fintype.card S = 2 := by omega
    have _ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
    let e : S ≃ Bool := Fintype.equivOfCardEq (by simp [hcard2])
    let op : Bool → Bool → Bool := fun a b ↦ e (e.symm a * e.symm b)
    have hassoc : ∀ a b c : Bool, op (op a b) c = op a (op b c) := fun a b c ↦ by
      dsimp only [op]
      rw [e.symm_apply_apply, e.symm_apply_apply, mul_assoc]
    have hmul : ∀ x y : S, x * y = e.symm (op (e x) (e y)) := fun x y ↦ by
      dsimp only [op]
      rw [e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply]
    let boolNotEquiv : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    -- Step 3: Dispatch each of the 8 associative Boolean tables to its finite-basis result.
    rcases bool_assoc_cases op hassoc with
      h | h | h | h | h | h | h | h
    · exact isFinitelyBased_of_constMul fun x₁ y₁ x₂ y₂ ↦ by rw [hmul, hmul, h, h]
    · exact isFinitelyBased_of_constMul fun x₁ y₁ x₂ y₂ ↦ by rw [hmul, hmul, h, h]
    · exact isFinitelyBased_of_leftZero fun x y ↦ by rw [hmul, h, e.symm_apply_apply]
    · exact isFinitelyBased_of_rightZero fun x y ↦ by rw [hmul, h, e.symm_apply_apply]
    · refine (binEquivBoolAnd e fun x y ↦ ?_).isFinitelyBased_iff.mpr isFinitelyBased_boolAnd
      rw [hmul, e.apply_symm_apply, h]
    · refine (binEquivBoolAnd (e.trans boolNotEquiv) fun x y ↦ ?_).isFinitelyBased_iff.mpr
        isFinitelyBased_boolAnd
      change (!(e (x * y))) = (!(e x) && !(e y))
      rw [hmul, e.apply_symm_apply, h, Bool.not_or]
    · refine (binEquivBoolXor e fun x y ↦ ?_).isFinitelyBased_iff.mpr isFinitelyBased_boolXor
      rw [hmul, e.apply_symm_apply, h]
    · refine (binEquivBoolXor (e.trans boolNotEquiv) fun x y ↦ ?_).isFinitelyBased_iff.mpr
        isFinitelyBased_boolXor
      change (!(e (x * y))) = ((!(e x)) != (!(e y)))
      rw [hmul, e.apply_symm_apply, h]
      exact (by decide : ∀ a b : Bool, (!(a == b)) = ((!a) != (!b))) (e x) (e y)

end CardLeTwo

/-! ### Sharpness and Nontriviality Witnesses -/

section Witnesses

private def murskiiMul (a b : Fin 3) : Fin 3 :=
  match a.val, b.val with
  | 1, 2 => 2
  | 2, 1 => 2
  | 2, 2 => 1
  | _, _ => 0

/-- **Associativity Boundary Witness**: Murskiĭ's three-element magma on `Fin 3` fails
associativity, demonstrating that the `[Semigroup]` hypothesis cannot be dropped from small
order-three finite-basis statements. -/
theorem exists_finite_nonAssoc_magma_card_three :
    ∃ (M : Type) (_ : Mul M) (_ : Fintype M),
      Fintype.card M = 3 ∧ ∃ a b c : M, (a * b) * c ≠ a * (b * c) := by
  refine ⟨Fin 3, ⟨murskiiMul⟩, inferInstance, Fintype.card_fin 3, 1, 2, 2, ?_⟩
  decide

/-- **Nontrivial Order-Two Witness**: there exists a two-element semigroup that is neither
left-zero nor right-zero and is finitely based under standard Lean axioms. -/
theorem exists_semigroup_card_two_nontrivial :
    ∃ (S : Type) (_ : Semigroup S) (_ : Fintype S),
      Fintype.card S = 2 ∧
      (∃ a b : S, a * b ≠ a) ∧ (∃ a b : S, a * b ≠ b) ∧
      @FirstOrder.Language.IsFinitelyBased FirstOrder.Language.binLanguage S
        (FirstOrder.Language.mulToBinStructure S) := by
  let sg : Semigroup Bool :=
    { mul := fun a b ↦ a != b
      mul_assoc := by decide }
  refine ⟨Bool, sg, inferInstance, Fintype.card_bool,
    ⟨false, true, by decide⟩, ⟨true, false, by decide⟩, ?_⟩
  exact @isFinitelyBased_of_card_le_two Bool sg inferInstance (by simp)

end Witnesses

end Semigroup
