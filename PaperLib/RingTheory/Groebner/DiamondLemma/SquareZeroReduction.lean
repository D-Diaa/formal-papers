module

public import PaperLib.RingTheory.Groebner.DiamondLemma.SquareZeroGenerator

import PaperLib.RingTheory.Groebner.DiamondLemma.QuotientBasis
import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# Normal Form and $x$-Support Descent for $K\langle x, y \mid x^2 = 0 \rangle$

This module develops the normal-form isomorphism for `FreeAlgebra.SquareZeroQuotient K` over a
field `K` into `MonoidAlgebra K (FreeMonoid Bool)`:

* `FreeAlgebra.SquareZeroQuotient.normalForm`: `K`-linear embedding identifying each element of
  `SquareZeroQuotient K` with its unique irreducible normal form in
  `MonoidAlgebra.irreducibleSubmodule K MonoidAlgebra.squareZeroRuleWord`.
* `FreeAlgebra.SquareZeroQuotient.redMul`: multiplication on irreducible normal forms modulo
  `x ^ 2 = 0`, satisfying `normalForm (u * v) = redMul (normalForm u) (normalForm v)`.
* `FreeAlgebra.SquareZeroQuotient.mem_false_of_redMul_eq_one`: via the evaluation homomorphism
  `x ↦ 0, y ↦ y` into `K[y]`, any normal forms `a, b` with `redMul a b = 1` have
  `false ∈ U.toList` for every word `U ≠ 1` in `a.coeff.support`.

## Main declarations

- `FreeAlgebra.SquareZeroQuotient.normalForm`,
  `FreeAlgebra.SquareZeroQuotient.normalForm_injective`,
  `FreeAlgebra.SquareZeroQuotient.normalForm_mem_irreducible`,
  `FreeAlgebra.SquareZeroQuotient.normalForm_one`, `FreeAlgebra.SquareZeroQuotient.normalForm_x`,
  `FreeAlgebra.SquareZeroQuotient.normalForm_y`,
  `FreeAlgebra.SquareZeroQuotient.normalForm_algebraMap`: canonical normal-form embedding and its
  evaluation on `1`, `x`, `y`, and scalars.
- `FreeAlgebra.SquareZeroQuotient.redMul`, `FreeAlgebra.SquareZeroQuotient.redMul_def`,
  `FreeAlgebra.SquareZeroQuotient.redMul_mem_irreducible`,
  `FreeAlgebra.SquareZeroQuotient.normalForm_mul`,
  `FreeAlgebra.SquareZeroQuotient.redMul_coeff_one`,
  `FreeAlgebra.SquareZeroQuotient.redMul_coeff_eq_zero_of_forall_false`: reduced multiplication on
  normal forms and its compatibility with multiplication, constant terms, and `x`-boundaries.
- `FreeAlgebra.SquareZeroQuotient.mem_false_of_redMul_eq_one`: `x`-support descent for inverse
  pairs via the `K[y]` quotient map.
-/

public section

noncomputable section

namespace FreeAlgebra

namespace SquareZeroQuotient

section NormalForm

variable {K : Type*} [Field K]

/-- The canonical `K`-linear normal-form map from `SquareZeroQuotient K` into
`MonoidAlgebra K (FreeMonoid Bool)`, landing in `MonoidAlgebra.irreducibleSubmodule`. -/
def normalForm : SquareZeroQuotient K →ₗ[K] MonoidAlgebra K (FreeMonoid Bool) :=
  (MonoidAlgebra.irreducibleSubmodule K MonoidAlgebra.squareZeroRuleWord).subtype.comp
    ((basis K).equiv
      (MonoidAlgebra.basisIrreducibleSubmodule K MonoidAlgebra.squareZeroRuleWord)
      (Equiv.refl _)).toLinearMap

/-- `SquareZeroQuotient.normalForm` is injective. -/
lemma normalForm_injective : Function.Injective (normalForm (K := K)) := by
  intro a b hab
  simp only [normalForm, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Submodule.coe_subtype, Subtype.coe_inj] at hab
  exact ((basis K).equiv
    (MonoidAlgebra.basisIrreducibleSubmodule K MonoidAlgebra.squareZeroRuleWord)
    (Equiv.refl _)).injective hab

/-- Every `normalForm z` lies in `MonoidAlgebra.irreducibleSubmodule`. -/
lemma normalForm_mem_irreducible (z : SquareZeroQuotient K) :
    normalForm z ∈ MonoidAlgebra.irreducibleSubmodule K MonoidAlgebra.squareZeroRuleWord :=
  Subtype.property _

private lemma equivMonoidAlgebraFreeMonoid_lift (U : FreeMonoid Bool) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeMonoid.lift (FreeAlgebra.ι K) U) =
      MonoidAlgebra.single U (1 : K) := by
  induction U using FreeMonoid.inductionOn' with
  | one => simp [MonoidAlgebra.one_def]
  | of_mul x xs ih =>
    rw [map_mul, map_mul, FreeMonoid.lift_eval_of, ih]
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]

private lemma normalForm_basis
    (u : {U : FreeMonoid Bool // FreeMonoid.IsIrreducibleWord
      MonoidAlgebra.squareZeroRuleWord U}) :
    normalForm (basis K u) = MonoidAlgebra.single u.1 1 := by
  rw [normalForm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply,
    Equiv.refl_apply, Submodule.coe_subtype, MonoidAlgebra.coe_basisIrreducibleSubmodule_apply]

private lemma ringQuotEquiv_eq_mk_normalForm (z : SquareZeroQuotient K) :
    FreeAlgebra.ringQuotEquivQuotientRuleSubmodule MonoidAlgebra.squareZeroRuleWord
      (MonoidAlgebra.squareZeroRuleRhs K) z = Submodule.Quotient.mk (normalForm z) := by
  let L₁ : SquareZeroQuotient K →ₗ[K]
      MonoidAlgebra K (FreeMonoid Bool) ⧸
        MonoidAlgebra.ruleSubmodule K MonoidAlgebra.squareZeroRuleWord
          (MonoidAlgebra.squareZeroRuleRhs K) :=
    (FreeAlgebra.ringQuotEquivQuotientRuleSubmodule MonoidAlgebra.squareZeroRuleWord
      (MonoidAlgebra.squareZeroRuleRhs K)).toLinearMap
  let L₂ : SquareZeroQuotient K →ₗ[K]
      MonoidAlgebra K (FreeMonoid Bool) ⧸
        MonoidAlgebra.ruleSubmodule K MonoidAlgebra.squareZeroRuleWord
          (MonoidAlgebra.squareZeroRuleRhs K) :=
    (MonoidAlgebra.ruleSubmodule K MonoidAlgebra.squareZeroRuleWord
      (MonoidAlgebra.squareZeroRuleRhs K)).mkQ.comp normalForm
  have heq : L₁ = L₂ := by
    apply (basis K).ext
    intro u
    dsimp [L₁, L₂]
    rw [normalForm_basis, basis_apply, mkAlgHom_def,
      FreeAlgebra.ringQuotEquivQuotientRuleSubmodule_mkAlgHom, equivMonoidAlgebraFreeMonoid_lift]
  exact LinearMap.congr_fun heq z

private lemma eq_of_mem_irreducible_of_mk_eq {a b : MonoidAlgebra K (FreeMonoid Bool)}
    (ha : a ∈ MonoidAlgebra.irreducibleSubmodule K MonoidAlgebra.squareZeroRuleWord)
    (hb : b ∈ MonoidAlgebra.irreducibleSubmodule K MonoidAlgebra.squareZeroRuleWord)
    (hmk : (Submodule.Quotient.mk a : MonoidAlgebra K (FreeMonoid Bool) ⧸
      MonoidAlgebra.ruleSubmodule K MonoidAlgebra.squareZeroRuleWord
        (MonoidAlgebra.squareZeroRuleRhs K)) = Submodule.Quotient.mk b) :
    a = b := by
  rw [Submodule.Quotient.eq] at hmk
  have hmem : a - b ∈ MonoidAlgebra.irreducibleSubmodule K MonoidAlgebra.squareZeroRuleWord ⊓
      MonoidAlgebra.ruleSubmodule K MonoidAlgebra.squareZeroRuleWord
        (MonoidAlgebra.squareZeroRuleRhs K) :=
    ⟨Submodule.sub_mem _ ha hb, hmk⟩
  rw [(MonoidAlgebra.isCompl_irreducibleSubmodule_ruleSubmodule_squareZeroRule K).inf_eq_bot,
    Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

private lemma normalForm_mk_of_mem_irreducible {a : MonoidAlgebra K (FreeMonoid Bool)}
    (ha : a ∈ MonoidAlgebra.irreducibleSubmodule K MonoidAlgebra.squareZeroRuleWord) :
    normalForm ((FreeAlgebra.ringQuotEquivQuotientRuleSubmodule MonoidAlgebra.squareZeroRuleWord
      (MonoidAlgebra.squareZeroRuleRhs K)).symm (Submodule.Quotient.mk a)) = a := by
  let z := (FreeAlgebra.ringQuotEquivQuotientRuleSubmodule MonoidAlgebra.squareZeroRuleWord
    (MonoidAlgebra.squareZeroRuleRhs K)).symm (Submodule.Quotient.mk a)
  apply eq_of_mem_irreducible_of_mk_eq (normalForm_mem_irreducible z) ha
  rw [← ringQuotEquiv_eq_mk_normalForm z]
  exact (FreeAlgebra.ringQuotEquivQuotientRuleSubmodule MonoidAlgebra.squareZeroRuleWord
    (MonoidAlgebra.squareZeroRuleRhs K)).apply_symm_apply _

/-- Normal form of `1` in `SquareZeroQuotient K`. -/
@[simp]
lemma normalForm_one : normalForm (1 : SquareZeroQuotient K) = MonoidAlgebra.single 1 1 := by
  apply eq_of_mem_irreducible_of_mk_eq (normalForm_mem_irreducible 1)
    (MonoidAlgebra.single_mem_irreducibleSubmodule_of_isIrreducibleWord
      (FreeMonoid.isIrreducibleWord_one_of_ne_one (by simp)) 1)
  rw [← ringQuotEquiv_eq_mk_normalForm 1]
  have hone : (1 : SquareZeroQuotient K) =
      RingQuot.mkAlgHom K (FreeAlgebra.RuleRel MonoidAlgebra.squareZeroRuleWord
        (MonoidAlgebra.squareZeroRuleRhs K)) 1 := by simp
  rw [hone, FreeAlgebra.ringQuotEquivQuotientRuleSubmodule_mkAlgHom]
  simp [MonoidAlgebra.one_def]

/-- Normal form of the square-zero generator `x` in `SquareZeroQuotient K`. -/
@[simp]
lemma normalForm_x : normalForm (x : SquareZeroQuotient K) =
    MonoidAlgebra.single (FreeMonoid.of false) 1 := by
  have hirr : FreeMonoid.IsIrreducibleWord MonoidAlgebra.squareZeroRuleWord
      (FreeMonoid.of false) := by
    rw [MonoidAlgebra.isIrreducibleWord_squareZeroRule_iff]
    intro l₁ l₂ hl
    have hlen := congrArg List.length hl
    simp at hlen
    omega
  apply eq_of_mem_irreducible_of_mk_eq (normalForm_mem_irreducible x)
    (MonoidAlgebra.single_mem_irreducibleSubmodule_of_isIrreducibleWord hirr 1)
  rw [← ringQuotEquiv_eq_mk_normalForm x, x_def, mkAlgHom_def,
    FreeAlgebra.ringQuotEquivQuotientRuleSubmodule_mkAlgHom]
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]

/-- Normal form of the free generator `y` in `SquareZeroQuotient K`. -/
@[simp]
lemma normalForm_y : normalForm (y : SquareZeroQuotient K) =
    MonoidAlgebra.single (FreeMonoid.of true) 1 := by
  have hirr : FreeMonoid.IsIrreducibleWord MonoidAlgebra.squareZeroRuleWord
      (FreeMonoid.of true) := by
    rw [MonoidAlgebra.isIrreducibleWord_squareZeroRule_iff]
    intro l₁ l₂ hl
    have hlen := congrArg List.length hl
    simp at hlen
    omega
  apply eq_of_mem_irreducible_of_mk_eq (normalForm_mem_irreducible y)
    (MonoidAlgebra.single_mem_irreducibleSubmodule_of_isIrreducibleWord hirr 1)
  rw [← ringQuotEquiv_eq_mk_normalForm y, y_def, mkAlgHom_def,
    FreeAlgebra.ringQuotEquivQuotientRuleSubmodule_mkAlgHom]
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]

/-- Normal form of `algebraMap K (SquareZeroQuotient K) c`. -/
@[simp]
lemma normalForm_algebraMap (c : K) :
    normalForm (algebraMap K (SquareZeroQuotient K) c) = MonoidAlgebra.single 1 c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, normalForm_one, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

/-- Reduced multiplication on normal forms in `MonoidAlgebra K (FreeMonoid Bool)` modulo
`false * false = 0`. -/
def redMul (a b : MonoidAlgebra K (FreeMonoid Bool)) :
    MonoidAlgebra K (FreeMonoid Bool) := by
  classical
  exact ∑ U ∈ a.coeff.support, ∑ V ∈ b.coeff.support,
    if U.toList.getLast? = some false ∧ V.toList.head? = some false then 0
    else MonoidAlgebra.single (U * V) (a.coeff U * b.coeff V)

/-- Definitional expansion of `SquareZeroQuotient.redMul`. -/
lemma redMul_def (a b : MonoidAlgebra K (FreeMonoid Bool)) :
    redMul a b = ∑ U ∈ a.coeff.support, ∑ V ∈ b.coeff.support,
      if U.toList.getLast? = some false ∧ V.toList.head? = some false then 0
      else MonoidAlgebra.single (U * V) (a.coeff U * b.coeff V) := by
  unfold redMul
  refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun V _ ↦ ?_
  congr 1

/-- Reduced multiplication preserves `MonoidAlgebra.irreducibleSubmodule`. -/
lemma redMul_mem_irreducible {a b : MonoidAlgebra K (FreeMonoid Bool)}
    (ha : a ∈ MonoidAlgebra.irreducibleSubmodule K MonoidAlgebra.squareZeroRuleWord)
    (hb : b ∈ MonoidAlgebra.irreducibleSubmodule K MonoidAlgebra.squareZeroRuleWord) :
    redMul a b ∈ MonoidAlgebra.irreducibleSubmodule K MonoidAlgebra.squareZeroRuleWord := by
  classical
  rw [MonoidAlgebra.mem_irreducibleSubmodule_iff] at ha hb
  rw [redMul]
  apply Submodule.sum_mem
  intro U hU
  apply Submodule.sum_mem
  intro V hV
  split_ifs with h
  · exact Submodule.zero_mem _
  · exact MonoidAlgebra.single_mem_irreducibleSubmodule_of_isIrreducibleWord
      ((MonoidAlgebra.isIrreducibleWord_squareZeroRule_mul_iff (ha U hU) (hb V hV)).mpr h) _

private lemma mul_sub_redMul_mem_ruleSubmodule (a b : MonoidAlgebra K (FreeMonoid Bool)) :
    a * b - redMul a b ∈
      MonoidAlgebra.ruleSubmodule K MonoidAlgebra.squareZeroRuleWord
        (MonoidAlgebra.squareZeroRuleRhs K) := by
  classical
  have hab : a * b = ∑ U ∈ a.coeff.support, ∑ V ∈ b.coeff.support,
      MonoidAlgebra.single (U * V) (a.coeff U * b.coeff V) := by
    rw [MonoidAlgebra.mul_def]
    simp [Finsupp.sum]
  rw [hab, redMul, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro U _
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro V _
  split_ifs with h
  · rw [sub_zero]
    rcases h with ⟨hU, hV⟩
    have hUne : U.toList ≠ [] := by intro he; simp [he] at hU
    have hlast : U.toList.getLast hUne = false :=
      Option.some_injective _ (by rw [← List.getLast?_eq_some_getLast hUne, hU])
    have hl₁ : U.toList = U.toList.dropLast ++ [false] := by
      rw [← hlast, List.dropLast_append_getLast hUne]
    obtain ⟨l₂, hl₂⟩ : ∃ l₂ : List Bool, V.toList = false :: l₂ := by
      cases hVl : V.toList with
      | nil => simp [hVl] at hV
      | cons c l₂ =>
        simp only [hVl, List.head?_cons, Option.some.injEq] at hV
        exact ⟨l₂, by simp [hV]⟩
    have hUV : U * V =
        FreeMonoid.ofList U.toList.dropLast * MonoidAlgebra.squareZeroRuleWord () *
          FreeMonoid.ofList l₂ := by
      apply FreeMonoid.ext_iff.mpr
      simp only [FreeMonoid.toList_mul, MonoidAlgebra.squareZeroRuleWord_apply,
        FreeMonoid.toList_of, List.append_assoc, List.singleton_append]
      rw [hl₁, hl₂]
      simp
    rw [hUV]
    have hgen := MonoidAlgebra.mul_rule_sub_rhs_mul_mem_ruleSubmodule
      (R := K) (w := MonoidAlgebra.squareZeroRuleWord) (rhs := MonoidAlgebra.squareZeroRuleRhs K)
      (FreeMonoid.ofList U.toList.dropLast) (FreeMonoid.ofList l₂) ()
    simp only [MonoidAlgebra.squareZeroRuleRhs_apply, sub_zero, MonoidAlgebra.single_mul_single,
      one_mul] at hgen
    simpa [MonoidAlgebra.smul_single] using Submodule.smul_mem _ (a.coeff U * b.coeff V) hgen
  · rw [sub_self]
    exact Submodule.zero_mem _

/-- Normal form of a product `u * v` equals `redMul (normalForm u) (normalForm v)`. -/
lemma normalForm_mul (u v : SquareZeroQuotient K) :
    normalForm (u * v) = redMul (normalForm u) (normalForm v) := by
  let e := FreeAlgebra.ringQuotEquivQuotientRuleSubmodule MonoidAlgebra.squareZeroRuleWord
    (MonoidAlgebra.squareZeroRuleRhs K)
  have hu : u = e.symm (Submodule.Quotient.mk (normalForm u)) :=
    normalForm_injective (normalForm_mk_of_mem_irreducible (normalForm_mem_irreducible u)).symm
  have hv : v = e.symm (Submodule.Quotient.mk (normalForm v)) :=
    normalForm_injective (normalForm_mk_of_mem_irreducible (normalForm_mem_irreducible v)).symm
  have huv : u * v = e.symm (Submodule.Quotient.mk (normalForm u * normalForm v)) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    have hsurj := RingQuot.mkAlgHom_surjective K (FreeAlgebra.RuleRel
      MonoidAlgebra.squareZeroRuleWord (MonoidAlgebra.squareZeroRuleRhs K))
    rcases hsurj u with ⟨au, hau⟩
    rcases hsurj v with ⟨av, hav⟩
    have h1 : FreeAlgebra.equivMonoidAlgebraFreeMonoid au - normalForm u ∈
        MonoidAlgebra.ruleSubmodule K MonoidAlgebra.squareZeroRuleWord
          (MonoidAlgebra.squareZeroRuleRhs K) := by
      rw [← Submodule.Quotient.eq]
      have h1' := congrArg e hu
      rw [LinearEquiv.apply_symm_apply] at h1'
      conv_lhs at h1' =>
        rw [← hau, FreeAlgebra.ringQuotEquivQuotientRuleSubmodule_mkAlgHom]
      exact h1'
    have h2 : FreeAlgebra.equivMonoidAlgebraFreeMonoid av - normalForm v ∈
        MonoidAlgebra.ruleSubmodule K MonoidAlgebra.squareZeroRuleWord
          (MonoidAlgebra.squareZeroRuleRhs K) := by
      rw [← Submodule.Quotient.eq]
      have h2' := congrArg e hv
      rw [LinearEquiv.apply_symm_apply] at h2'
      conv_lhs at h2' =>
        rw [← hav, FreeAlgebra.ringQuotEquivQuotientRuleSubmodule_mkAlgHom]
      exact h2'
    have hdecomp : FreeAlgebra.equivMonoidAlgebraFreeMonoid au *
        FreeAlgebra.equivMonoidAlgebraFreeMonoid av - normalForm u * normalForm v =
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid au - normalForm u) *
          FreeAlgebra.equivMonoidAlgebraFreeMonoid av +
        normalForm u * (FreeAlgebra.equivMonoidAlgebraFreeMonoid av - normalForm v) := by
      rw [sub_mul, mul_sub]
      abel
    conv_lhs =>
      rw [← hau, ← hav, ← map_mul, FreeAlgebra.ringQuotEquivQuotientRuleSubmodule_mkAlgHom]
    rw [map_mul, Submodule.Quotient.eq, hdecomp]
    exact Submodule.add_mem _
      (MonoidAlgebra.mul_mem_ruleSubmodule_right h1 _)
      (MonoidAlgebra.mul_mem_ruleSubmodule_left _ h2)
  have hcongr : (Submodule.Quotient.mk (normalForm u * normalForm v) :
      MonoidAlgebra K (FreeMonoid Bool) ⧸
        MonoidAlgebra.ruleSubmodule K MonoidAlgebra.squareZeroRuleWord
          (MonoidAlgebra.squareZeroRuleRhs K)) =
      Submodule.Quotient.mk (redMul (normalForm u) (normalForm v)) := by
    rw [Submodule.Quotient.eq]
    exact mul_sub_redMul_mem_ruleSubmodule (normalForm u) (normalForm v)
  rw [huv, hcongr]
  exact normalForm_mk_of_mem_irreducible
    (redMul_mem_irreducible (normalForm_mem_irreducible u) (normalForm_mem_irreducible v))

private lemma monoidAlgebra_sum_coeff {ι : Type*} (s : Finset ι)
    (f : ι → MonoidAlgebra K (FreeMonoid Bool)) (W : FreeMonoid Bool) :
    (∑ i ∈ s, f i).coeff W = ∑ i ∈ s, (f i).coeff W := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- The constant coefficient of `redMul a b` is `a.coeff 1 * b.coeff 1`. -/
lemma redMul_coeff_one (a b : MonoidAlgebra K (FreeMonoid Bool)) :
    (redMul a b).coeff 1 = a.coeff 1 * b.coeff 1 := by
  classical
  rw [redMul, monoidAlgebra_sum_coeff]
  simp_rw [monoidAlgebra_sum_coeff]
  rw [Finset.sum_eq_single 1]
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro V _ hV1
      have hne : (1 : FreeMonoid Bool) * V ≠ 1 := by simpa using hV1
      split_ifs
      · simp
      · exact Finsupp.single_eq_of_ne hne.symm
    · intro h1b
      simp at h1b
      simp [h1b]
  · intro U _ hU1
    apply Finset.sum_eq_zero
    intro V _
    have hUV1 : U * V ≠ 1 := fun h ↦ hU1 (mul_eq_one.mp h).1
    split_ifs
    · simp
    · exact Finsupp.single_eq_of_ne hUV1.symm
  · intro h1a
    simp at h1a
    simp [h1a]

/-- `redMul a b = 0` when every word in `a` ends with `false` and every word in `b` starts
with `false`. -/
lemma redMul_coeff_eq_zero_of_forall_false {a b : MonoidAlgebra K (FreeMonoid Bool)}
    (ha : ∀ U ∈ a.coeff.support, U.toList.getLast? = some false)
    (hb : ∀ V ∈ b.coeff.support, V.toList.head? = some false) :
    redMul a b = 0 := by
  classical
  rw [redMul]
  apply Finset.sum_eq_zero
  intro U hU
  apply Finset.sum_eq_zero
  intro V hV
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨ha U hU, hb V hV⟩))]

private noncomputable def dropFalseWord (U : FreeMonoid Bool) : Polynomial K :=
  if false ∈ U.toList then 0 else Polynomial.X ^ U.toList.length

private noncomputable def dropFalse (p : MonoidAlgebra K (FreeMonoid Bool)) : Polynomial K :=
  ∑ U ∈ p.coeff.support, p.coeff U • dropFalseWord U

private lemma dropFalse_eq_sum_of_subset {p : MonoidAlgebra K (FreeMonoid Bool)}
    {s : Finset (FreeMonoid Bool)} (hs : p.coeff.support ⊆ s) :
    dropFalse p = ∑ U ∈ s, p.coeff U • dropFalseWord U := by
  rw [dropFalse]
  refine Finset.sum_subset hs fun U _ hU ↦ ?_
  rw [Finsupp.notMem_support_iff] at hU
  simp [hU]

private lemma dropFalse_zero : dropFalse (0 : MonoidAlgebra K (FreeMonoid Bool)) = 0 := by
  simp [dropFalse]

private lemma dropFalse_add (p q : MonoidAlgebra K (FreeMonoid Bool)) :
    dropFalse (p + q) = dropFalse p + dropFalse q := by
  classical
  let s := p.coeff.support ∪ q.coeff.support
  have hpq : (p + q).coeff.support ⊆ s := by
    intro U hU
    rw [Finsupp.mem_support_iff] at hU
    simp only [s, Finset.mem_union, Finsupp.mem_support_iff]
    by_contra h
    push Not at h
    apply hU
    simp [h.1, h.2]
  rw [dropFalse_eq_sum_of_subset hpq, dropFalse_eq_sum_of_subset Finset.subset_union_left,
    dropFalse_eq_sum_of_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  simp [add_smul]

private lemma dropFalse_sum {ι : Type*} (s : Finset ι)
    (f : ι → MonoidAlgebra K (FreeMonoid Bool)) :
    dropFalse (∑ i ∈ s, f i) = ∑ i ∈ s, dropFalse (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dropFalse_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dropFalse_add, ih, Finset.sum_insert ha]

private lemma dropFalse_single (W : FreeMonoid Bool) (r : K) :
    dropFalse (MonoidAlgebra.single W r) = r • dropFalseWord W := by
  classical
  have hs : (MonoidAlgebra.single W r).coeff.support ⊆ {W} := by
    intro U hU
    rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_single] at hU
    simp only [Finset.mem_singleton]
    by_contra h
    simp [Ne.symm h] at hU
  rw [dropFalse_eq_sum_of_subset hs, Finset.sum_singleton]
  simp

private lemma dropFalseWord_mul_ite (U V : FreeMonoid Bool) (c d : K) :
    (if U.toList.getLast? = some false ∧ V.toList.head? = some false then (0 : Polynomial K)
      else (c * d) • dropFalseWord (U * V)) =
      (c • dropFalseWord U) * (d • dropFalseWord V) := by
  split_ifs with h
  · have hmem : false ∈ U.toList := List.mem_of_getLast? h.1
    simp [dropFalseWord, hmem]
  · by_cases hU : false ∈ U.toList
    · simp [dropFalseWord, hU, FreeMonoid.toList_mul]
    · by_cases hV : false ∈ V.toList
      · simp [dropFalseWord, hV, FreeMonoid.toList_mul]
      · simp only [dropFalseWord, FreeMonoid.toList_mul, List.mem_append, hU, hV, or_self,
          ↓reduceIte, List.length_append, pow_add]
        rw [smul_mul_smul_comm]

private lemma dropFalse_redMul (a b : MonoidAlgebra K (FreeMonoid Bool)) :
    dropFalse (redMul a b) = dropFalse a * dropFalse b := by
  classical
  rw [redMul, dropFalse_sum]
  simp_rw [dropFalse_sum]
  have hterm : ∀ U ∈ a.coeff.support, ∀ V ∈ b.coeff.support,
      dropFalse (if U.toList.getLast? = some false ∧ V.toList.head? = some false then 0
        else MonoidAlgebra.single (U * V) (a.coeff U * b.coeff V)) =
        (a.coeff U • dropFalseWord U) * (b.coeff V • dropFalseWord V) := by
    intro U _ V _
    split_ifs with h
    · rw [dropFalse_zero]
      exact (dropFalseWord_mul_ite U V (a.coeff U) (b.coeff V)).symm ▸ by simp [h]
    · rw [dropFalse_single]
      exact (dropFalseWord_mul_ite U V (a.coeff U) (b.coeff V)).symm ▸ by simp [h]
  calc
    ∑ U ∈ a.coeff.support, ∑ V ∈ b.coeff.support,
        dropFalse (if U.toList.getLast? = some false ∧ V.toList.head? = some false then 0
          else MonoidAlgebra.single (U * V) (a.coeff U * b.coeff V))
        = ∑ U ∈ a.coeff.support, ∑ V ∈ b.coeff.support,
            (a.coeff U • dropFalseWord U) * (b.coeff V • dropFalseWord V) := by
          refine Finset.sum_congr rfl fun U hU ↦ Finset.sum_congr rfl fun V hV ↦ hterm U hU V hV
    _ = ∑ U ∈ a.coeff.support, (a.coeff U • dropFalseWord U) * dropFalse b := by
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [dropFalse, Finset.mul_sum]
    _ = dropFalse a * dropFalse b := by
          rw [← Finset.sum_mul, ← dropFalse]

private lemma polynomial_sum_coeff {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial K) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- If `redMul a b = 1`, then every non-identity word in `a.coeff.support` contains `false`. -/
lemma mem_false_of_redMul_eq_one {a b : MonoidAlgebra K (FreeMonoid Bool)}
    (hab : redMul a b = MonoidAlgebra.single 1 1) :
    ∀ U ∈ a.coeff.support, U ≠ 1 → false ∈ U.toList := by
  classical
  have hprod : dropFalse a * dropFalse b = (1 : Polynomial K) := by
    rw [← dropFalse_redMul, hab, dropFalse_single]
    simp [dropFalseWord]
  have hne_a : dropFalse a ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hne_b : dropFalse b ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have hdeg : (dropFalse a).natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hne_a hne_b
    rw [hprod, Polynomial.natDegree_one] at hmul
    omega
  intro U hU hU1
  by_contra hfalse
  have hlen_pos : 0 < U.toList.length := by
    rw [List.length_pos_iff]
    intro hnil
    exact hU1 (FreeMonoid.toListEquiv.injective hnil)
  have hcoeff : (dropFalse a).coeff U.toList.length = a.coeff U := by
    rw [dropFalse, polynomial_sum_coeff]
    rw [Finset.sum_eq_single U]
    · simp [dropFalseWord, hfalse]
    · intro U' _ hU'U
      by_cases hU'f : false ∈ U'.toList
      · simp [dropFalseWord, hU'f]
      · simp only [dropFalseWord, hU'f, ↓reduceIte, AddMonoidAlgebra.coeff_smul_apply,
          Polynomial.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
        intro hlen_eq
        exfalso
        apply hU'U
        apply FreeMonoid.ext_iff.mpr
        refine List.ext_getElem hlen_eq.symm fun i hi1 hi2 ↦ ?_
        have hb1 : U'.toList[i] = true := by
          cases hb : U'.toList[i] with
          | true => rfl
          | false => exact False.elim (hU'f (hb ▸ List.getElem_mem hi1))
        have hb2 : U.toList[i] = true := by
          cases hb : U.toList[i] with
          | true => rfl
          | false => exact False.elim (hfalse (hb ▸ List.getElem_mem hi2))
        rw [hb1, hb2]
    · intro hU'
      exact False.elim (hU' hU)
  have h0 : (dropFalse a).coeff U.toList.length = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact Finsupp.mem_support_iff.mp hU (hcoeff.symm.trans h0)

end NormalForm

end SquareZeroQuotient

end FreeAlgebra

end
