/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Circle Products of Separable Cyclic Divisors and Hadamard Powers of Cyclic Codes

Theory of the `j`-fold circle product `ModularCyclic.circleProd` of cyclic divisor polynomials over
`ZMod p` and its Fourier characterization of coordinatewise (Hadamard) powers of
generator-polynomial cyclic codes (`cyclicCodeOfGenPoly`):

1. **Circle product (`ModularCyclic.circleProd`)**: unique monic polynomial in `(ZMod p)[X]`
   mapping to `∏ α ∈ Rc ^ j, (X - C α)` in `(X ^ n - 1 : (ZMod p)[X]).SplittingField`,
   constructed via Frobenius invariance of `Rc` and `Rc ^ j` (with totalized `j = 0` value
   `X - 1`, since `Rc ^ 0 = {1}`).
2. **Primitive-root and algebraic API**: primitive-root existence when `Nat.Coprime n p`, universal
   factorization `ModularCyclic.map_circleProd_of_isPrimitiveRoot` and root criterion
   `ModularCyclic.aeval_pow_circleProd_eq_zero_iff`, monicity, divisibility into `X ^ n - 1`, base
   cases, and degree bounds.
3. **Hadamard powers of cyclic codes**: complementary-code containment, root non-vanishing
   witnesses, and `ModularCyclic.forall_prod_mem_cyclicCodeOfGenPoly_iff_isCoprime`.
4. **Concrete examples**: `circleProd 3 4 (X ^ 2 + 1) 2 = X ^ 2 - 1` and
   `circleProd 3 4 (X ^ 2 + 1) 3 = X ^ 2 + 1` over `ZMod 3`, with positive and negative examples.

## Main definitions

* `ModularCyclic.circleProd`: the `j`-th circle product of a cyclic divisor `c : (ZMod p)[X]`
  relative to length `n`.

## Main results

* `ModularCyclic.exists_map_splittingField_circleProd`,
  `ModularCyclic.map_circleProd_splittingField`,
  `ModularCyclic.eq_circleProd_iff_map_splittingField`,
  `ModularCyclic.aeval_splittingField_circleProd_eq_zero_iff`,
  `ModularCyclic.natDegree_circleProd_eq_card_splittingField`,
  `ModularCyclic.monic_circleProd`, `ModularCyclic.circleProd_ne_zero`.
* `ModularCyclic.exists_isPrimitiveRoot_splittingField`,
  `ModularCyclic.map_circleProd_of_isPrimitiveRoot`,
  `ModularCyclic.aeval_pow_circleProd_eq_zero_iff`,
  `ModularCyclic.natDegree_circleProd_of_isPrimitiveRoot`.
* `ModularCyclic.circleProd_dvd_X_pow_sub_one`, `ModularCyclic.circleProd_one_right`,
  `ModularCyclic.circleProd_one_left`, `ModularCyclic.circleProd_X_sub_one`,
  `ModularCyclic.circleProd_X_pow_sub_one_of_dvd`, `ModularCyclic.natDegree_circleProd_mono`,
  `ModularCyclic.natDegree_circleProd_le`.
* `ModularCyclic.prod_mem_cyclicCodeOfGenPoly_compl_circleProd`,
  `ModularCyclic.exists_prod_mem_cyclicCodeOfGenPoly_aeval_pow_ne_zero`,
  `ModularCyclic.exists_prod_mem_cyclicCodeOfGenPoly_aeval_ne_zero`,
  `ModularCyclic.forall_prod_mem_cyclicCodeOfGenPoly_iff_isCoprime`.
* `ModularCyclic.circleProd_three_four_X_sq_add_one_two`,
  `ModularCyclic.circleProd_three_four_X_sq_add_one_three`,
  `ModularCyclic.prod_mem_cyclicCodeOfGenPoly_zmod_three_four_two`,
  `ModularCyclic.not_forall_prod_mem_cyclicCodeOfGenPoly_zmod_three_four_two`.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes* (1977),
  North-Holland Mathematical Library 16, North-Holland, Amsterdam, ISBN 0-444-85193-3.
* R. Lidl and H. Niederreiter, *Finite Fields* (1996), 2nd ed., Cambridge University Press,
  doi:10.1017/cbo9780511525926.
* H. Randriambololona, *On products and powers of linear codes under componentwise multiplication*
  (2015), Contemporary Mathematics 637, 3–78, doi:10.1090/conm/637/12749.

## Tags

circle product, cyclic codes, Hadamard product, Schur product, splitting field, Frobenius
-/

public section

open Finset Polynomial
open scoped Pointwise

namespace ModularCyclic

open TauCeti

/-! ### Frobenius descent and definition of `circleProd` -/

noncomputable section CircleProductDef

private lemma natDegree_prod_X_sub_C {K ι : Type*} [Field K] (s : Finset ι) (f : ι → K) :
    (∏ x ∈ s, (X - C (f x))).natDegree = s.card := by
  rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
  simp_rw [natDegree_X_sub_C]; simp

private lemma map_X_pow_sub_one {F K : Type*} [Field F] [Field K] [Algebra F K] (n : ℕ) :
    (X ^ n - 1 : F[X]).map (algebraMap F K) = (X ^ n - 1 : K[X]) := by
  simp

private lemma exists_algebraMap_eq_of_pow_eq {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]
    [Algebra (ZMod p) E] {x : E} (hx : x ^ p = x) : ∃ a : ZMod p, algebraMap (ZMod p) E a = x := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let S : Finset E := Finset.univ.image (algebraMap (ZMod p) E)
  have hS : S.card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) E).injective, card_univ, ZMod.card]
  by_cases hxS : x ∈ S
  · obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hxS; exact ⟨a, ha⟩
  · exfalso
    let T : Finset E := insert x S
    have hT_card : T.card = p + 1 := by rw [Finset.card_insert_of_notMem hxS, hS]
    have hdvd : (∏ y ∈ T, (X - C y)) ∣ (X ^ p - X : E[X]) :=
      Finset.prod_dvd_of_coprime
        (fun _ _ _ _ hyz ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hyz))) fun y hy ↦ by
        rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact hx
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hyS; rw [← map_pow, ZMod.pow_card]
    have hdeg : (∏ y ∈ T, (X - C y)).natDegree = p + 1 := by
      rw [natDegree_prod_X_sub_C, hT_card]
    have hle := Polynomial.natDegree_le_of_dvd hdvd (X_pow_sub_X_ne_zero hp)
    rw [hdeg, natDegree_X_pow_sub_X hp] at hle; omega

private lemma exists_poly_map_eq_of_coeff_pow_eq {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]
    [Algebra (ZMod p) E] (P : E[X]) (hP : ∀ m : ℕ, P.coeff m ^ p = P.coeff m) :
    ∃ q : (ZMod p)[X], q.map (algebraMap (ZMod p) E) = P := by
  refine ⟨∑ m ∈ P.support, monomial m (exists_algebraMap_eq_of_pow_eq (hP m)).choose, ?_⟩
  rw [Polynomial.map_sum]; conv_rhs => rw [Polynomial.as_sum_support P]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Polynomial.map_monomial, (exists_algebraMap_eq_of_pow_eq (hP m)).choose_spec]

private lemma image_frobenius_roots_toFinset {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]
    [DecidableEq E] [Algebra (ZMod p) E] [CharP E p] (c : (ZMod p)[X]) :
    (c.map (algebraMap (ZMod p) E)).roots.toFinset.image (frobenius E p) =
      (c.map (algebraMap (ZMod p) E)).roots.toFinset := by
  set φ : E →+* E := frobenius E p
  set Rc : Finset E := (c.map (algebraMap (ZMod p) E)).roots.toFinset
  have hcomp : φ.comp (algebraMap (ZMod p) E) = algebraMap (ZMod p) E := by
    ext a; simp [φ, frobenius_def, ← map_pow, ZMod.pow_card]
  have hsub : Rc.image φ ⊆ Rc := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots'] at hx ⊢
    have hroot : eval x (c.map (algebraMap (ZMod p) E)) = 0 := hx.2
    have hx0 : eval₂ (algebraMap (ZMod p) E) x c = 0 := by rwa [eval_map] at hroot
    exact ⟨hx.1, by rw [IsRoot.def, eval_map, ← hcomp, ← Polynomial.hom_eval₂, hx0, map_zero]⟩
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ φ.injective])

private lemma image_monoidHom_pow {M N : Type*} [Monoid M] [Monoid N] [DecidableEq M]
    [DecidableEq N] {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (f : F) (s : Finset M) :
    ∀ j : ℕ, (s ^ j).image f = (s.image f) ^ j
  | 0 => by rw [pow_zero, pow_zero, Finset.image_one, map_one, Finset.singleton_one]
  | j + 1 => by rw [pow_succ, pow_succ, Finset.image_mul, image_monoidHom_pow f s j]

private lemma coeff_prod_roots_pow_eq {p : ℕ} [Fact p.Prime] {E : Type*} [Field E]
    [DecidableEq E] [Algebra (ZMod p) E] [CharP E p] (c : (ZMod p)[X]) (j m : ℕ) :
    ((∏ α ∈ (c.map (algebraMap (ZMod p) E)).roots.toFinset ^ j, (X - C α)).coeff m) ^ p =
      (∏ α ∈ (c.map (algebraMap (ZMod p) E)).roots.toFinset ^ j, (X - C α)).coeff m := by
  set φ : E →+* E := frobenius E p
  set Rc : Finset E := (c.map (algebraMap (ZMod p) E)).roots.toFinset
  set P : E[X] := ∏ α ∈ Rc ^ j, (X - C α)
  have hRcj : (Rc ^ j).image φ = Rc ^ j := by
    rw [image_monoidHom_pow φ Rc j, image_frobenius_roots_toFinset c]
  have hP_map : P.map φ = P := by
    calc P.map φ = ∏ α ∈ Rc ^ j, (X - C (φ α)) := by
          rw [Polynomial.map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp
      _ = ∏ β ∈ (Rc ^ j).image φ, (X - C β) :=
          (Finset.prod_image (f := fun β : E ↦ X - C β) fun _ _ _ _ h ↦ φ.injective h).symm
      _ = P := by rw [hRcj]
  rw [← frobenius_def p (P.coeff m), ← Polynomial.coeff_map φ m, hP_map]

/-- Existence of a polynomial in `(ZMod p)[X]` mapping in `(X ^ n - 1 : (ZMod p)[X]).SplittingField`
to `∏ α ∈ Rc ^ j, (X - C α)`. -/
theorem exists_map_splittingField_circleProd (p n : ℕ) [Fact p.Prime]
    [DecidableEq (X ^ n - 1 : (ZMod p)[X]).SplittingField] (c : (ZMod p)[X]) (j : ℕ) :
    ∃ q : (ZMod p)[X],
      q.map (algebraMap (ZMod p) (X ^ n - 1 : (ZMod p)[X]).SplittingField) =
        ∏ α ∈ (c.map (algebraMap (ZMod p)
          (X ^ n - 1 : (ZMod p)[X]).SplittingField)).roots.toFinset ^ j, (X - C α) :=
  exists_poly_map_eq_of_coeff_pow_eq _ (coeff_prod_roots_pow_eq c j)

/-- The **`j`-th circle product** `circleProd p n c j : (ZMod p)[X]` of `c : (ZMod p)[X]` relative
to length `n`, whose image in `(X ^ n - 1 : (ZMod p)[X]).SplittingField` is
`∏ α ∈ Rc ^ j, (X - C α)`. For `j = 0`, `Rc ^ 0 = {1}`, so this totalizes to `X - 1`. -/
@[expose] noncomputable def circleProd (p n : ℕ) [Fact p.Prime] (c : (ZMod p)[X]) (j : ℕ) :
    (ZMod p)[X] :=
  (@exists_map_splittingField_circleProd p n _ (Classical.decEq _) c j).choose

/-- Unfolding equation for `circleProd` in terms of `Classical.choose`. Prefer the canonical
specification `ModularCyclic.map_circleProd_splittingField` in client proofs. -/
theorem circleProd_def (p n : ℕ) [Fact p.Prime] (c : (ZMod p)[X]) (j : ℕ) :
    circleProd p n c j =
      (@exists_map_splittingField_circleProd p n _ (Classical.decEq _) c j).choose := rfl

/-- Image of `circleProd p n c j` in `(X ^ n - 1 : (ZMod p)[X]).SplittingField` as the monic
product over the `j`-fold pointwise power of the root finset of `c`. -/
theorem map_circleProd_splittingField (p n : ℕ) [Fact p.Prime]
    [inst : DecidableEq (X ^ n - 1 : (ZMod p)[X]).SplittingField] (c : (ZMod p)[X]) (j : ℕ) :
    (circleProd p n c j).map (algebraMap (ZMod p) (X ^ n - 1 : (ZMod p)[X]).SplittingField) =
      ∏ α ∈ (c.map (algebraMap (ZMod p)
        (X ^ n - 1 : (ZMod p)[X]).SplittingField)).roots.toFinset ^ j, (X - C α) := by
  have hinst : inst = Classical.decEq _ := Subsingleton.elim _ _; subst hinst
  exact (@exists_map_splittingField_circleProd p n _ (Classical.decEq _) c j).choose_spec

/-- Uniqueness characterization of `circleProd p n c j` by its splitting-field image. -/
theorem eq_circleProd_iff_map_splittingField {p n : ℕ} [Fact p.Prime]
    [DecidableEq (X ^ n - 1 : (ZMod p)[X]).SplittingField] {c q : (ZMod p)[X]} {j : ℕ} :
    q = circleProd p n c j ↔
      q.map (algebraMap (ZMod p) (X ^ n - 1 : (ZMod p)[X]).SplittingField) =
        ∏ α ∈ (c.map (algebraMap (ZMod p)
          (X ^ n - 1 : (ZMod p)[X]).SplittingField)).roots.toFinset ^ j, (X - C α) := by
  rw [← map_circleProd_splittingField p n c j]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Polynomial.map_injective _ (algebraMap (ZMod p) _).injective h⟩

/-- `circleProd p n c j` vanishes at `ξ` in `(X ^ n - 1 : (ZMod p)[X]).SplittingField` if and only
if `ξ` lies in `Rc ^ j`. -/
theorem aeval_splittingField_circleProd_eq_zero_iff {p n : ℕ} [Fact p.Prime]
    [DecidableEq (X ^ n - 1 : (ZMod p)[X]).SplittingField] (c : (ZMod p)[X]) (j : ℕ)
    (ξ : (X ^ n - 1 : (ZMod p)[X]).SplittingField) :
    aeval ξ (circleProd p n c j) = 0 ↔
      ξ ∈ (c.map (algebraMap (ZMod p)
        (X ^ n - 1 : (ZMod p)[X]).SplittingField)).roots.toFinset ^ j := by
  rw [aeval_def, ← eval_map, map_circleProd_splittingField, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- `(circleProd p n c j).natDegree` equals `(Rc ^ j).card` in the splitting field. -/
theorem natDegree_circleProd_eq_card_splittingField (p n : ℕ) [Fact p.Prime]
    [DecidableEq (X ^ n - 1 : (ZMod p)[X]).SplittingField] (c : (ZMod p)[X]) (j : ℕ) :
    (circleProd p n c j).natDegree =
      ((c.map (algebraMap (ZMod p)
        (X ^ n - 1 : (ZMod p)[X]).SplittingField)).roots.toFinset ^ j).card := by
  let E := (X ^ n - 1 : (ZMod p)[X]).SplittingField
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod p) E).injective,
    map_circleProd_splittingField, natDegree_prod_X_sub_C]

/-- `circleProd p n c j` is always monic. -/
theorem monic_circleProd (p n : ℕ) [Fact p.Prime] (c : (ZMod p)[X]) (j : ℕ) :
    (circleProd p n c j).Monic := by
  classical
  let E := (X ^ n - 1 : (ZMod p)[X]).SplittingField
  refine Polynomial.monic_map_iff (f := algebraMap (ZMod p) E).mp ?_
  rw [map_circleProd_splittingField]; exact monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- `circleProd p n c j` is always nonzero. -/
theorem circleProd_ne_zero (p n : ℕ) [Fact p.Prime] (c : (ZMod p)[X]) (j : ℕ) :
    circleProd p n c j ≠ 0 := (monic_circleProd p n c j).ne_zero

end CircleProductDef

/-! ### Primitive-root characterization and algebraic properties -/

section PrimitiveRootAPI

private lemma monic_X_pow_sub_one_poly {R : Type*} [Ring R] (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]).Monic := by
  simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)

private lemma natCast_zmod_ne_zero_of_coprime {p n : ℕ} [Fact p.Prime] (hnp : Nat.Coprime n p) :
    (n : ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff n p).not.mpr ((Nat.Prime.coprime_iff_not_dvd Fact.out).mp hnp.symm)

/-- When `n ≠ 0` and `Nat.Coprime n p`, `(X ^ n - 1 : (ZMod p)[X]).SplittingField` contains a
primitive `n`-th root of unity. -/
theorem exists_isPrimitiveRoot_splittingField (p n : ℕ) [Fact p.Prime] [NeZero n]
    (hnp : Nat.Coprime n p) :
    ∃ z : (X ^ n - 1 : (ZMod p)[X]).SplittingField, IsPrimitiveRoot z n := by
  have : NeZero (n : ZMod p) := ⟨natCast_zmod_ne_zero_of_coprime hnp⟩
  have : IsSplittingField (ZMod p) (CyclotomicField n (ZMod p)) (X ^ n - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one n (ZMod p) (CyclotomicField n (ZMod p))
  let e : CyclotomicField n (ZMod p) ≃ₐ[ZMod p] (X ^ n - 1 : (ZMod p)[X]).SplittingField :=
    IsSplittingField.algEquiv (CyclotomicField n (ZMod p)) (X ^ n - 1 : (ZMod p)[X])
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot
    (ZMod p) (CyclotomicField n (ZMod p)) (Set.mem_singleton n) (NeZero.ne n)
  exact ⟨e ζ, hζ.map_of_injective e.injective⟩

private lemma pow_val_injective_of_isPrimitiveRoot {K : Type*} [Field K] {n : ℕ} [NeZero n]
    {z : K} (hz : IsPrimitiveRoot z n) : Function.Injective (fun m : ZMod n ↦ z ^ m.val) :=
  fun _ _ hab ↦ ZMod.val_injective n (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hab)

private lemma isCoprime_X_sub_C_pow_val {K : Type*} [Field K] {n : ℕ} [NeZero n] {z : K}
    (hz : IsPrimitiveRoot z n) {a b : ZMod n} (hab : a ≠ b) :
    IsCoprime (X - C (z ^ a.val)) (X - C (z ^ b.val)) :=
  Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((pow_val_injective_of_isPrimitiveRoot hz).ne hab)))

private lemma X_pow_sub_one_eq_prod_of_isPrimitiveRoot {K : Type*} [Field K] {n : ℕ} [NeZero n]
    {z : K} (hz : IsPrimitiveRoot z n) :
    (X ^ n - 1 : K[X]) = ∏ m : ZMod n, (X - C (z ^ m.val)) := by
  have hmon : (∏ m : ZMod n, (X - C (z ^ m.val))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdeg : (∏ m : ZMod n, (X - C (z ^ m.val))).natDegree = n := by
    rw [natDegree_prod_X_sub_C]; simp
  obtain ⟨q, hq⟩ : (∏ m : ZMod n, (X - C (z ^ m.val))) ∣ (X ^ n - 1 : K[X]) :=
    Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦ isCoprime_X_sub_C_pow_val hz hab) fun m _ ↦ by
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
        ← pow_mul, mul_comm m.val n, pow_mul, hz.pow_eq_one, one_pow, sub_self]
  have hXn0 : (X ^ n - 1 : K[X]) ≠ 0 := (monic_X_pow_sub_one_poly (R := K) n).ne_zero
  have hq_deg : q.natDegree = 0 := by
    have hd := congrArg natDegree hq
    rw [← C_1, natDegree_X_pow_sub_C,
      natDegree_mul hmon.ne_zero (fun h ↦ hXn0 (by simpa [h] using hq)), hdeg] at hd; omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg leadingCoeff hq
    rw [(monic_X_pow_sub_one_poly (R := K) n).leadingCoeff, leadingCoeff_mul, hmon.leadingCoeff,
      one_mul] at hlc
    exact hlc.symm
  rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg,
    show C (q.coeff 0) = (1 : K[X]) by simpa [leadingCoeff, hq_deg] using congrArg C hq_lc, mul_one]

private lemma monic_dvd_iff_map_dvd {F K : Type*} [Field F] [Field K] [Algebra F K] {d q : F[X]}
    (hd : d.Monic) : d ∣ q ↔ d.map (algebraMap F K) ∣ q.map (algebraMap F K) := by
  refine ⟨Polynomial.map_dvd (algebraMap F K), fun h ↦ ?_⟩
  rw [← modByMonic_eq_zero_iff_dvd hd]
  have hmap : (q %ₘ d).map (algebraMap F K) = 0 := by
    rwa [map_modByMonic (algebraMap F K) hd, modByMonic_eq_zero_iff_dvd (hd.map (algebraMap F K))]
  exact Polynomial.map_injective (algebraMap F K) (algebraMap F K).injective (by simpa using hmap)

private lemma map_eq_prod_filter_and_compl_of_mul_eq {F K : Type*} [Field F] [Field K]
    [DecidableEq K] [Algebra F K] {n : ℕ} [NeZero n] {z : K} (hz : IsPrimitiveRoot z n)
    {c d : F[X]} (hc_monic : c.Monic) (hd_monic : d.Monic) (hcd : c * d = X ^ n - 1) :
    c.map (algebraMap F K) =
        ∏ k ∈ Finset.univ.filter (fun m : ZMod n ↦ aeval (z ^ m.val) c = 0),
          (X - C (z ^ k.val)) ∧
      d.map (algebraMap F K) =
        ∏ k ∈ (Finset.univ.filter (fun m : ZMod n ↦ aeval (z ^ m.val) c = 0))ᶜ,
          (X - C (z ^ k.val)) := by
  let K₁ : Finset (ZMod n) := Finset.univ.filter fun m : ZMod n ↦ aeval (z ^ m.val) c = 0
  let P₁ : K[X] := ∏ k ∈ K₁, (X - C (z ^ k.val))
  let P₂ : K[X] := ∏ k ∈ K₁ᶜ, (X - C (z ^ k.val))
  have hP₁_monic : P₁.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hP₂_monic : P₂.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  obtain ⟨q₁, hq₁⟩ : P₁ ∣ c.map (algebraMap F K) :=
    Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦ isCoprime_X_sub_C_pow_val hz hab) fun k hk ↦ by
      rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]; exact (Finset.mem_filter.mp hk).2
  obtain ⟨q₂, hq₂⟩ : P₂ ∣ d.map (algebraMap F K) :=
    Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦ isCoprime_X_sub_C_pow_val hz hab) fun k hk ↦ by
      have hkc : aeval (z ^ k.val) c ≠ 0 := by simpa [K₁] using Finset.mem_compl.mp hk
      have hmul0 : aeval (z ^ k.val) c * aeval (z ^ k.val) d = 0 := by
        rw [← map_mul, hcd, map_sub, map_pow, aeval_X, map_one,
          ← pow_mul, mul_comm k.val n, pow_mul, hz.pow_eq_one, one_pow, sub_self]
      rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
      exact (mul_eq_zero.mp hmul0).resolve_left hkc
  have hq₁_monic : q₁.Monic := hP₁_monic.of_mul_monic_left (hq₁ ▸ hc_monic.map (algebraMap F K))
  have hq₂_monic : q₂.Monic := hP₂_monic.of_mul_monic_left (hq₂ ▸ hd_monic.map (algebraMap F K))
  have hprod_P : P₁ * P₂ = (X ^ n - 1 : K[X]) := by
    rw [X_pow_sub_one_eq_prod_of_isPrimitiveRoot hz,
      ← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  have hq12 : (P₁ * P₂) * (q₁ * q₂) = (P₁ * P₂) * 1 := by
    calc (P₁ * P₂) * (q₁ * q₂) = (c * d).map (algebraMap F K) := by
          rw [Polynomial.map_mul, hq₁, hq₂]; ring
      _ = (P₁ * P₂) * 1 := by rw [hcd, hprod_P]; simp
  have hq_mul_one : q₁ * q₂ = 1 := mul_left_cancel₀ (hP₁_monic.mul hP₂_monic).ne_zero hq12
  have hdeg0 : q₁.natDegree = 0 ∧ q₂.natDegree = 0 := by
    have hd := congrArg natDegree hq_mul_one
    rw [natDegree_mul hq₁_monic.ne_zero hq₂_monic.ne_zero, natDegree_one] at hd; omega
  have hq₁_eq : q₁ = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0.1]
    simpa [leadingCoeff, hdeg0.1] using congrArg C hq₁_monic.leadingCoeff
  have hq₂_eq : q₂ = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0.2]
    simpa [leadingCoeff, hdeg0.2] using congrArg C hq₂_monic.leadingCoeff
  exact ⟨by rw [hq₁, hq₁_eq, mul_one], by rw [hq₂, hq₂_eq, mul_one]⟩

private lemma map_eq_prod_filter_of_monic_of_dvd {F K : Type*} [Field F] [Field K] [DecidableEq K]
    [Algebra F K] {n : ℕ} [NeZero n] {z : K} (hz : IsPrimitiveRoot z n) {c : F[X]}
    (hc_monic : c.Monic) (hc_dvd : c ∣ X ^ n - 1) :
    c.map (algebraMap F K) =
      ∏ k ∈ Finset.univ.filter (fun m : ZMod n ↦ aeval (z ^ m.val) c = 0),
        (X - C (z ^ k.val)) := by
  obtain ⟨d, hcd⟩ := hc_dvd
  exact (map_eq_prod_filter_and_compl_of_mul_eq hz hc_monic
    (hc_monic.of_mul_monic_left (hcd ▸ monic_X_pow_sub_one_poly (R := F) n)) hcd.symm).1

private lemma zpow_add_val_of_pow_eq_one {K : Type*} [CommMonoid K] {n : ℕ} [NeZero n] {z : K}
    (hz : z ^ n = 1) (a b : ZMod n) : z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  rw [ZMod.val_add]; conv_rhs => rw [← pow_add, ← Nat.div_add_mod (a.val + b.val) n]
  rw [pow_add, pow_mul, hz, one_pow, one_mul]

private lemma image_pow_val_nsmul {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n]
    {z : K} (hz : IsPrimitiveRoot z n) (S : Finset (ZMod n)) :
    ∀ j : ℕ, (S.image (fun m : ZMod n ↦ z ^ m.val)) ^ j =
      (j • S).image (fun m : ZMod n ↦ z ^ m.val)
  | 0 => by rw [pow_zero, zero_nsmul, Finset.image_zero, ZMod.val_zero, pow_zero, singleton_one]
  | j + 1 => by
    rw [pow_succ, succ_nsmul, image_pow_val_nsmul hz S j]; ext x
    simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, zpow_add_val_of_pow_eq_one hz.pow_eq_one a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨z ^ a.val, ⟨a, ha, rfl⟩, z ^ b.val, ⟨b, hb, rfl⟩,
        (zpow_add_val_of_pow_eq_one hz.pow_eq_one a b).symm⟩

/-- **Universal primitive-root factorization of `circleProd`**: over any `(ZMod p)`-field `K`
carrying `hz : IsPrimitiveRoot z n`, for `c ∣ X ^ n - 1`, `(circleProd p n c j).map _` factors
over `j • K₁` where `K₁` is the exponent root set of `c`. -/
theorem map_circleProd_of_isPrimitiveRoot {p n : ℕ} [Fact p.Prime] [NeZero n] {K : Type*}
    [Field K] [DecidableEq K] [Algebra (ZMod p) K] {z : K} (hz : IsPrimitiveRoot z n)
    {c : (ZMod p)[X]} (hc_dvd : c ∣ X ^ n - 1) (j : ℕ) :
    (circleProd p n c j).map (algebraMap (ZMod p) K) =
      ∏ k ∈ j • Finset.univ.filter (fun m : ZMod n ↦ aeval (z ^ m.val) c = 0),
        (X - C (z ^ k.val)) := by
  classical
  let E := (X ^ n - 1 : (ZMod p)[X]).SplittingField
  have hsplits_K : Splits ((X ^ n - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) K)) := by
    rw [map_X_pow_sub_one, X_pow_sub_one_eq_prod_of_isPrimitiveRoot hz]
    exact Splits.prod fun _ _ ↦ Splits.X_sub_C _
  let ι : E →ₐ[ZMod p] K := SplittingField.lift (X ^ n - 1 : (ZMod p)[X]) hsplits_K
  have hcomp : ι.toRingHom.comp (algebraMap (ZMod p) E) = algebraMap (ZMod p) K :=
    ι.comp_algebraMap
  have hc0 : c ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hc_dvd
  set cE : E[X] := c.map (algebraMap (ZMod p) E)
  set Rc : Finset E := cE.roots.toFinset
  set K₁ : Finset (ZMod n) := Finset.univ.filter fun m : ZMod n ↦ aeval (z ^ m.val) c = 0
  have hcE_splits : Splits cE := Splits.of_dvd
    (SplittingField.splits (X ^ n - 1 : (ZMod p)[X]))
    (by simpa using (monic_X_pow_sub_one_poly (R := E) n).ne_zero)
    (Polynomial.map_dvd (algebraMap (ZMod p) E) hc_dvd)
  have hRc_image : Rc.image ι = K₁.image (fun m : ZMod n ↦ z ^ m.val) := by
    ext x
    simp only [Rc, K₁, Finset.mem_image, Multiset.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨α, hα, rfl⟩
      have hxK : aeval (ι α) c = 0 := by
        rw [Polynomial.aeval_algHom_apply, aeval_def, ← eval_map,
          (mem_roots (map_ne_zero hc0)).mp hα, map_zero]
      obtain ⟨q, hq⟩ : c.map (algebraMap (ZMod p) K) ∣ (X ^ n - 1 : K[X]) := by
        simpa using Polynomial.map_dvd (algebraMap (ZMod p) K) hc_dvd
      have hx_pow : eval (ι α) (X ^ n - 1 : K[X]) = 0 := by
        rw [hq, eval_mul, eval_map, ← aeval_def, hxK, zero_mul]
      rw [X_pow_sub_one_eq_prod_of_isPrimitiveRoot hz, eval_prod, Finset.prod_eq_zero_iff] at hx_pow
      obtain ⟨m, -, hm⟩ := hx_pow; rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hm
      exact ⟨m, hm ▸ hxK, hm.symm⟩
    · rintro ⟨m, hm, rfl⟩
      have heval : eval (z ^ m.val) (cE.map ι.toRingHom) = 0 := by
        rw [Polynomial.map_map, hcomp, eval_map, ← aeval_def, hm]
      rw [hcE_splits.eq_prod_roots, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_multiset_prod, eval_mul, eval_C] at heval
      have hlc : ι cE.leadingCoeff ≠ 0 :=
        (map_ne_zero ι.toRingHom).mpr (leadingCoeff_ne_zero.mpr (map_ne_zero hc0))
      have hprod0 := (mul_eq_zero.mp heval).resolve_left hlc
      rw [Multiset.map_map, eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff,
        Multiset.mem_map] at hprod0
      obtain ⟨α, hα_mem, hα_eq⟩ := hprod0
      have hα_sub : eval (z ^ m.val) ((X - C α : E[X]).map ι.toRingHom) = 0 := hα_eq
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
        sub_eq_zero] at hα_sub
      exact ⟨α, hα_mem, hα_sub.symm⟩
  have hRcj_image : (Rc ^ j).image ι = (j • K₁).image (fun m : ZMod n ↦ z ^ m.val) := by
    rw [image_monoidHom_pow ι Rc j, hRc_image, image_pow_val_nsmul hz K₁ j]
  calc
    (circleProd p n c j).map (algebraMap (ZMod p) K) =
        ((circleProd p n c j).map (algebraMap (ZMod p) E)).map ι.toRingHom := by
      rw [Polynomial.map_map, hcomp]
    _ = ∏ α ∈ Rc ^ j, (X - C (ι α)) := by
      rw [map_circleProd_splittingField, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    _ = ∏ β ∈ (Rc ^ j).image ι, (X - C β) :=
      (Finset.prod_image (f := fun β : K ↦ X - C β) fun _ _ _ _ h ↦ ι.injective h).symm
    _ = ∏ k ∈ j • K₁, (X - C (z ^ k.val)) := by
      rw [hRcj_image]
      exact Finset.prod_image (f := fun β : K ↦ X - C β)
        fun _ _ _ _ h ↦ pow_val_injective_of_isPrimitiveRoot hz h

/-- **Universal primitive-root zero criterion for `circleProd`**: `z ^ k.val` is a root of
`circleProd p n c j` if and only if `k ∈ j • K₁`. -/
theorem aeval_pow_circleProd_eq_zero_iff {p n : ℕ} [Fact p.Prime] [NeZero n] {K : Type*}
    [Field K] [DecidableEq K] [Algebra (ZMod p) K] {z : K} (hz : IsPrimitiveRoot z n)
    {c : (ZMod p)[X]} (hc_dvd : c ∣ X ^ n - 1) (j : ℕ) (k : ZMod n) :
    aeval (z ^ k.val) (circleProd p n c j) = 0 ↔
      k ∈ j • Finset.univ.filter (fun m : ZMod n ↦ aeval (z ^ m.val) c = 0) := by
  rw [aeval_def, ← eval_map, map_circleProd_of_isPrimitiveRoot hz hc_dvd j, eval_prod,
    Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨a, ha, h0⟩ ↦ ?_, fun hk ↦ ⟨k, hk, by rw [eval_sub, eval_X, eval_C, sub_self]⟩⟩
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h0
  exact pow_val_injective_of_isPrimitiveRoot hz h0 ▸ ha

/-- Degree of `circleProd p n c j` in terms of the exponent sumset `j • K₁` in `ZMod n`. -/
theorem natDegree_circleProd_of_isPrimitiveRoot {p n : ℕ} [Fact p.Prime] [NeZero n] {K : Type*}
    [Field K] [DecidableEq K] [Algebra (ZMod p) K] {z : K} (hz : IsPrimitiveRoot z n)
    {c : (ZMod p)[X]} (hc_dvd : c ∣ X ^ n - 1) (j : ℕ) :
    (circleProd p n c j).natDegree =
      (j • Finset.univ.filter (fun m : ZMod n ↦ aeval (z ^ m.val) c = 0)).card := by
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod p) K).injective,
    map_circleProd_of_isPrimitiveRoot hz hc_dvd j, natDegree_prod_X_sub_C]

private lemma pow_eq_one_of_mem_roots_pow {E : Type*} [Field E] [DecidableEq E] {n : ℕ}
    {s : Finset E} (hs : ∀ α ∈ s, α ^ n = 1) : ∀ {j : ℕ} {ξ : E}, ξ ∈ s ^ j → ξ ^ n = 1
  | 0, ξ, hξ => by rw [pow_zero, Finset.mem_one] at hξ; rw [hξ, one_pow]
  | j + 1, ξ, hξ => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp (pow_succ s j ▸ hξ)
    rw [mul_pow, pow_eq_one_of_mem_roots_pow hs ha, hs b hb, one_mul]

/-- Whenever `c ∣ X ^ n - 1`, `circleProd p n c j` divides `X ^ n - 1` in `(ZMod p)[X]`. -/
theorem circleProd_dvd_X_pow_sub_one {p n : ℕ} [Fact p.Prime] {c : (ZMod p)[X]}
    (hc_dvd : c ∣ X ^ n - 1) (j : ℕ) : circleProd p n c j ∣ X ^ n - 1 := by
  classical
  cases n with
  | zero => rw [pow_zero, sub_self]; exact dvd_zero _
  | succ m =>
    let E := (X ^ (m + 1) - 1 : (ZMod p)[X]).SplittingField
    rw [monic_dvd_iff_map_dvd (K := E) (monic_circleProd p (m + 1) c j),
      map_circleProd_splittingField, map_X_pow_sub_one]
    have hRc_pow : ∀ α ∈ (c.map (algebraMap (ZMod p) E)).roots.toFinset, α ^ (m + 1) = 1 :=
      fun α hα ↦ by
        have hc0 : c ≠ 0 := ne_zero_of_dvd_X_pow_sub_one (n := m + 1) hc_dvd
        rw [Multiset.mem_toFinset, mem_roots (map_ne_zero hc0), IsRoot.def] at hα
        obtain ⟨q, hq⟩ := Polynomial.map_dvd (algebraMap (ZMod p) E) hc_dvd
        have h0 : eval α ((X ^ (m + 1) - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) E)) = 0 := by
          rw [hq, eval_mul, hα, zero_mul]
        simpa [sub_eq_zero] using h0
    refine Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hab ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))) fun ξ hξ ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
      pow_eq_one_of_mem_roots_pow hRc_pow hξ, sub_self]

/-- For a monic divisor `c ∣ X ^ n - 1` (`n ≠ 0`, `Nat.Coprime n p`), `circleProd p n c 1 = c`. -/
theorem circleProd_one_right {p n : ℕ} [Fact p.Prime] [NeZero n] (hnp : Nat.Coprime n p)
    {c : (ZMod p)[X]} (hc_monic : c.Monic) (hc_dvd : c ∣ X ^ n - 1) :
    circleProd p n c 1 = c := by
  classical
  obtain ⟨z, hz⟩ := exists_isPrimitiveRoot_splittingField p n hnp
  apply Polynomial.map_injective _
    (algebraMap (ZMod p) (X ^ n - 1 : (ZMod p)[X]).SplittingField).injective
  rw [map_circleProd_of_isPrimitiveRoot hz hc_dvd 1, one_nsmul,
    map_eq_prod_filter_of_monic_of_dvd hz hc_monic hc_dvd]

/-- For `1 ≤ j`, the `j`-th circle product of `1` is `1`. -/
theorem circleProd_one_left (p n : ℕ) [Fact p.Prime] {j : ℕ} (hj : 1 ≤ j) :
    circleProd p n 1 j = 1 := by
  classical
  rw [eq_comm, eq_circleProd_iff_map_splittingField]; simp [Finset.empty_pow (by omega : j ≠ 0)]

/-- For every `j : ℕ`, the `j`-th circle product of `X - 1` is `X - 1`. -/
@[simp, grind =]
theorem circleProd_X_sub_one (p n : ℕ) [Fact p.Prime] (j : ℕ) :
    circleProd p n (X - 1) j = X - 1 := by
  classical
  let E := (X ^ n - 1 : (ZMod p)[X]).SplittingField
  rw [eq_comm, eq_circleProd_iff_map_splittingField]
  have hmap_sub : ((X - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) E)) = X - C (1 : E) := by simp
  have hroots : ((X - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) E)).roots.toFinset =
      (1 : Finset E) := by
    rw [hmap_sub, roots_X_sub_C, Multiset.toFinset_singleton, Finset.singleton_one]
  rw [hroots, one_pow, ← Finset.singleton_one, Finset.prod_singleton]; simp

/-- For `m ≠ 0` dividing `n` with `Nat.Coprime n p` and `1 ≤ j`,
`circleProd p n (X ^ m - 1) j = X ^ m - 1`. -/
theorem circleProd_X_pow_sub_one_of_dvd {p n m : ℕ} [Fact p.Prime] [NeZero m]
    (hnp : Nat.Coprime n p) (hmn : m ∣ n) {j : ℕ} (hj : 1 ≤ j) :
    circleProd p n (X ^ m - 1) j = X ^ m - 1 := by
  classical
  have : NeZero n :=
    ⟨fun hn ↦ (Fact.out : p.Prime).ne_one ((Nat.coprime_zero_left p).mp (hn ▸ hnp))⟩
  have hXm_dvd : (X ^ m - 1 : (ZMod p)[X]) ∣ X ^ n - 1 := by
    obtain ⟨q, rfl⟩ := hmn
    simpa only [pow_mul, one_pow] using sub_dvd_pow_sub_pow (X ^ m : (ZMod p)[X]) 1 q
  let E := (X ^ n - 1 : (ZMod p)[X]).SplittingField
  set Rc : Finset E := ((X ^ m - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) E)).roots.toFinset
  have hXm0 : ((X ^ m - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) E)) ≠ 0 := by
    simpa using (monic_X_pow_sub_one_poly (R := E) m).ne_zero
  have hmem_Rc : ∀ α : E, α ∈ Rc ↔ α ^ m = 1 := fun α ↦ by
    rw [Multiset.mem_toFinset, mem_roots hXm0, IsRoot.def]; simp [sub_eq_zero]
  have hmul_Rc : Rc * Rc = Rc := Finset.Subset.antisymm
    (fun x hx ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
      exact (hmem_Rc (a * b)).mpr (by rw [mul_pow, (hmem_Rc a).mp ha, (hmem_Rc b).mp hb, one_mul]))
    (fun a ha ↦ Finset.mem_mul.mpr ⟨a, ha, 1, (hmem_Rc 1).mpr (one_pow m), mul_one a⟩)
  have hpow_Rc : Rc ^ j = Rc :=
    Nat.le_induction (pow_one Rc) (fun _ _ ih ↦ by rw [pow_succ, ih, hmul_Rc]) j hj
  have hc1 := circleProd_one_right hnp (monic_X_pow_sub_one_poly m) hXm_dvd
  apply Polynomial.map_injective _ (algebraMap (ZMod p) E).injective
  rw [map_circleProd_splittingField, hpow_Rc, ← pow_one Rc, ← map_circleProd_splittingField, hc1]

/-- For `1 ≤ j`, `(circleProd p n c j).natDegree ≤ (circleProd p n c (j + 1)).natDegree`. -/
theorem natDegree_circleProd_mono (p n : ℕ) [Fact p.Prime] (c : (ZMod p)[X]) {j : ℕ}
    (hj : 1 ≤ j) :
    (circleProd p n c j).natDegree ≤ (circleProd p n c (j + 1)).natDegree := by
  classical
  rw [natDegree_circleProd_eq_card_splittingField, natDegree_circleProd_eq_card_splittingField]
  let E := (X ^ n - 1 : (ZMod p)[X]).SplittingField
  set Rc : Finset E := (c.map (algebraMap (ZMod p) E)).roots.toFinset
  by_cases hne0 : ∃ α₀ ∈ Rc, α₀ ≠ 0
  · obtain ⟨α₀, hα₀_mem, hα₀_ne⟩ := hne0
    rw [← Finset.card_image_of_injective _ (mul_left_injective₀ hα₀_ne)]
    refine Finset.card_le_card fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact pow_succ Rc j ▸ Finset.mem_mul.mpr ⟨x, hx, α₀, hα₀_mem, rfl⟩
  · push Not at hne0
    by_cases hRc_empty : Rc = ∅
    · rw [hRc_empty, Finset.empty_pow (by omega : j ≠ 0), Finset.card_empty]; exact Nat.zero_le _
    · have hRc_sub : Rc ⊆ {0} := fun x hx ↦ Finset.mem_singleton.mpr (hne0 x hx)
      have hle1 : (Rc ^ j).card ≤ 1 :=
        Finset.card_pow_le.trans ((Nat.pow_le_pow_left (Finset.card_le_card hRc_sub) j).trans
          (by simp))
      exact hle1.trans (Finset.Nonempty.card_pos ((Finset.nonempty_iff_ne_empty.mpr hRc_empty).pow))

/-- Whenever `c ∣ X ^ n - 1` and `n ≠ 0`, `(circleProd p n c j).natDegree ≤ n`. -/
theorem natDegree_circleProd_le {p n : ℕ} [Fact p.Prime] [NeZero n] {c : (ZMod p)[X]}
    (hc_dvd : c ∣ X ^ n - 1) (j : ℕ) : (circleProd p n c j).natDegree ≤ n :=
  natDegree_le_of_dvd_X_pow_sub_one (circleProd_dvd_X_pow_sub_one hc_dvd j)

end PrimitiveRootAPI

/-! ### Circle-product characterization of Hadamard powers -/

section HadamardPowers

private lemma sum_zmod_pow_eq_ite_field {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n]
    {w : K} (hw : w ^ n = 1) : ∑ m : ZMod n, w ^ m.val = if w = 1 then (n : K) else 0 := by
  let e : ZMod n ≃ Fin n := ⟨fun m ↦ ⟨m.val, m.val_lt⟩, fun i ↦ (i.1 : ZMod n),
    ZMod.natCast_zmod_val, fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2)⟩
  have hsum : ∑ m : ZMod n, w ^ m.val = ∑ k ∈ Finset.range n, w ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hsum]; split_ifs with h1
  · simp [h1]
  · have hmul := geom_sum_mul w n; rw [hw, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h1)

private lemma aeval_codewordToPoly_eq_sum {F K : Type*} [CommSemiring F] [CommSemiring K]
    [Algebra F K] {n : ℕ} [NeZero n] (v : Fin n → F) (x : K) :
    aeval x (codewordToPoly v) = ∑ i : Fin n, algebraMap F K (v i) * x ^ (i : ℕ) := by
  rw [Polynomial.aeval_eq_sum_range' (natDegree_codewordToPoly_lt v), ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_codewordToPoly, Algebra.smul_def]

private lemma fourier_inversion_codeword {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ}
    [NeZero n] (hn : (n : F) ≠ 0) {z : K} (hz : IsPrimitiveRoot z n) (v : Fin n → F) (i : Fin n) :
    algebraMap F K (v i) =
      (n : K)⁻¹ * ∑ m : ZMod n, aeval (z ^ m.val) (codewordToPoly v) * (z ^ m.val)⁻¹ ^ (i : ℕ) := by
  classical
  have hnK : (n : K) ≠ 0 := by
    rw [← map_natCast (algebraMap F K) n]; exact (map_ne_zero (algebraMap F K)).mpr hn
  have hz0 : z ≠ 0 := hz.ne_zero (NeZero.ne n)
  have hpow1 : ∀ r : ℕ, (z ^ r) ^ n = 1 := fun r ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hexp : ∀ m : ZMod n,
      aeval (z ^ m.val) (codewordToPoly v) * (z ^ m.val)⁻¹ ^ (i : ℕ) =
        ∑ l : Fin n, algebraMap F K (v l) * (z ^ (l : ℕ) * (z ^ (i : ℕ))⁻¹) ^ m.val := fun m ↦ by
    rw [aeval_codewordToPoly_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_assoc]; congr 1
    have hc : (z ^ m.val) ^ (i : ℕ) = (z ^ (i : ℕ)) ^ m.val := by rw [← pow_mul, mul_comm, pow_mul]
    rw [mul_pow, ← pow_mul, mul_comm m.val (l : ℕ), pow_mul, inv_pow, inv_pow, hc]
  have horth : ∀ l : Fin n,
      ∑ m : ZMod n, (z ^ (l : ℕ) * (z ^ (i : ℕ))⁻¹) ^ m.val =
        if l = i then (n : K) else 0 := fun l ↦ by
    have hwn : (z ^ (l : ℕ) * (z ^ (i : ℕ))⁻¹) ^ n = 1 := by
      rw [mul_pow, inv_pow, hpow1 l, hpow1 i, inv_one, mul_one]
    have hiff : z ^ (l : ℕ) * (z ^ (i : ℕ))⁻¹ = 1 ↔ l = i := by
      rw [mul_inv_eq_one₀ (pow_ne_zero (i : ℕ) hz0)]
      exact ⟨fun h ↦ Fin.ext (hz.pow_inj l.2 i.2 h), fun h ↦ h ▸ rfl⟩
    rw [sum_zmod_pow_eq_ite_field hwn]; simp only [hiff]
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hsum : ∑ l : Fin n, ∑ m : ZMod n,
      algebraMap F K (v l) * (z ^ (l : ℕ) * (z ^ (i : ℕ))⁻¹) ^ m.val =
      (n : K) * algebraMap F K (v i) := by
    rw [show ∑ l : Fin n, ∑ m : ZMod n,
        algebraMap F K (v l) * (z ^ (l : ℕ) * (z ^ (i : ℕ))⁻¹) ^ m.val =
      ∑ l : Fin n, algebraMap F K (v l) * (if l = i then (n : K) else 0) from
        Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.mul_sum, horth l],
      Finset.sum_eq_single i (fun l _ hli ↦ by simp [hli])
        (fun hm ↦ absurd (Finset.mem_univ i) hm)]
    simp [mul_comm]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hnK, one_mul]

private lemma pow_sub_val_eq_mul_inv {K : Type*} [Field K] {n : ℕ} [NeZero n] {z : K}
    (hz : IsPrimitiveRoot z n) (k m : ZMod n) : z ^ k.val * (z ^ m.val)⁻¹ = z ^ (k - m).val := by
  have hz0 : z ^ m.val ≠ 0 := pow_ne_zero _ (hz.ne_zero (NeZero.ne n))
  have hmul : z ^ (k - m).val * z ^ m.val = z ^ k.val := by
    rw [← zpow_add_val_of_pow_eq_one hz.pow_eq_one (k - m) m, sub_add_cancel]
  rw [← hmul, mul_inv_cancel_right₀ hz0]

private lemma filter_roots_compl_of_mul_eq {F K : Type*} [Field F] [Field K] [DecidableEq K]
    [Algebra F K] {n : ℕ} [NeZero n] {z : K} (hz : IsPrimitiveRoot z n) {c d : F[X]}
    (hc_monic : c.Monic) (hd_monic : d.Monic) (hcd : c * d = X ^ n - 1) :
    (Finset.univ.filter fun m : ZMod n ↦ aeval (z ^ m.val) d = 0) =
      (Finset.univ.filter fun m : ZMod n ↦ aeval (z ^ m.val) c = 0)ᶜ := by
  have hd_map := (map_eq_prod_filter_and_compl_of_mul_eq hz hc_monic hd_monic hcd).2
  ext m; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ m), aeval_def, ← eval_map, hd_map,
    eval_prod, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨k, hk, h0⟩ ↦ ?_, fun hm ↦ ⟨m, hm, by rw [eval_sub, eval_X, eval_C, sub_self]⟩⟩
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h0
  exact pow_val_injective_of_isPrimitiveRoot hz h0 ▸ hk

private lemma aeval_codewordToPoly_mul_conv {F K : Type*} [Field F] [Field K] [DecidableEq K]
    [Algebra F K] {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {z : K} (hz : IsPrimitiveRoot z n)
    {c d : F[X]} (hc_monic : c.Monic) (hd_monic : d.Monic) (hcd : c * d = X ^ n - 1)
    (u v : Fin n → F) (hv : v ∈ cyclicCodeOfGenPoly n d) (k : ZMod n) :
    aeval (z ^ k.val) (codewordToPoly (u * v)) =
      (n : K)⁻¹ * ∑ m ∈ Finset.univ.filter (fun r : ZMod n ↦ aeval (z ^ r.val) c = 0),
        aeval (z ^ (k - m).val) (codewordToPoly u) * aeval (z ^ m.val) (codewordToPoly v) := by
  set K₁ : Finset (ZMod n) := Finset.univ.filter fun r : ZMod n ↦ aeval (z ^ r.val) c = 0
  have hcompl := filter_roots_compl_of_mul_eq hz hc_monic hd_monic hcd
  have hv_zero : ∀ r : ZMod n, r ∉ K₁ → aeval (z ^ r.val) (codewordToPoly v) = 0 := fun r hr ↦ by
    have hmem : r ∈ K₁ᶜ := Finset.mem_compl.mpr hr
    rw [← hcompl, Finset.mem_filter] at hmem
    obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
    rw [hq, map_mul, hmem.2, zero_mul]
  have hv_coeff : ∀ i : Fin n, algebraMap F K (v i) =
      (n : K)⁻¹ * ∑ m ∈ K₁, aeval (z ^ m.val) (codewordToPoly v) * (z ^ m.val)⁻¹ ^ (i : ℕ) :=
    fun i ↦ by
      rw [fourier_inversion_codeword hn hz v i]; congr 1
      exact (Finset.sum_subset (Finset.subset_univ K₁) fun r _ hr ↦ by
        rw [hv_zero r hr, zero_mul]).symm
  calc
    aeval (z ^ k.val) (codewordToPoly (u * v)) =
        ∑ i : Fin n, algebraMap F K (u i) * algebraMap F K (v i) * (z ^ k.val) ^ (i : ℕ) := by
      rw [aeval_codewordToPoly_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.mul_apply, map_mul]
    _ = (n : K)⁻¹ * ∑ m ∈ K₁,
          (∑ i : Fin n, algebraMap F K (u i) * (z ^ k.val * (z ^ m.val)⁻¹) ^ (i : ℕ)) *
            aeval (z ^ m.val) (codewordToPoly v) := by
      simp_rw [hv_coeff]
      have h1 : ∀ i : Fin n,
          algebraMap F K (u i) *
              ((n : K)⁻¹ * ∑ m ∈ K₁,
                aeval (z ^ m.val) (codewordToPoly v) * (z ^ m.val)⁻¹ ^ (i : ℕ)) *
              (z ^ k.val) ^ (i : ℕ) =
            (n : K)⁻¹ * ∑ m ∈ K₁,
              (algebraMap F K (u i) * (z ^ k.val * (z ^ m.val)⁻¹) ^ (i : ℕ)) *
                aeval (z ^ m.val) (codewordToPoly v) := fun i ↦ by
        rw [mul_left_comm (algebraMap F K (u i)) (n : K)⁻¹, mul_assoc (n : K)⁻¹]; congr 1
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow]; ring
      simp_rw [h1]; rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦
        (Finset.sum_mul Finset.univ
          (fun i : Fin n ↦ algebraMap F K (u i) * (z ^ k.val * (z ^ m.val)⁻¹) ^ (i : ℕ))
          (aeval (z ^ m.val) (codewordToPoly v))).symm
    _ = (n : K)⁻¹ * ∑ m ∈ K₁,
          aeval (z ^ (k - m).val) (codewordToPoly u) * aeval (z ^ m.val) (codewordToPoly v) := by
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ by
        rw [pow_sub_val_eq_mul_inv hz k m, ← aeval_codewordToPoly_eq_sum u (z ^ (k - m).val)]

/-- **Hadamard-power containment in the complementary code**: if `Nat.Coprime n p`, `c` and `d`
are monic with `c * d = X ^ n - 1`, `1 ≤ j`, and `circleProd p n c j * e_j = X ^ n - 1`, then for
every `j`-tuple `w` in `cyclicCodeOfGenPoly n d`, `∏ t, w t ∈ cyclicCodeOfGenPoly n e_j`. -/
theorem prod_mem_cyclicCodeOfGenPoly_compl_circleProd {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hnp : Nat.Coprime n p) {c d e_j : (ZMod p)[X]} (hc_monic : c.Monic) (hd_monic : d.Monic)
    (hcd : c * d = X ^ n - 1) {j : ℕ} (hj : 1 ≤ j)
    (hej : circleProd p n c j * e_j = X ^ n - 1) (w : Fin j → Fin n → ZMod p)
    (hw : ∀ t, w t ∈ cyclicCodeOfGenPoly n d) : (∏ t, w t) ∈ cyclicCodeOfGenPoly n e_j := by
  classical
  let E := (X ^ n - 1 : (ZMod p)[X]).SplittingField
  obtain ⟨z, hz⟩ := exists_isPrimitiveRoot_splittingField p n hnp
  have hnF : (n : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_coprime hnp
  set K₁ : Finset (ZMod n) := Finset.univ.filter fun m : ZMod n ↦ aeval (z ^ m.val) c = 0
  have hcompl := filter_roots_compl_of_mul_eq hz hc_monic hd_monic hcd
  have hvanish : ∀ {r : ℕ}, 1 ≤ r → ∀ (u : Fin r → Fin n → ZMod p),
      (∀ t, u t ∈ cyclicCodeOfGenPoly n d) → ∀ k : ZMod n, k ∉ r • K₁ →
        aeval (z ^ k.val) (codewordToPoly (∏ t, u t)) = 0 := fun {r} hr ↦
    Nat.le_induction
      (fun u hu k hk ↦ by
        rw [one_nsmul] at hk
        have hmem : k ∈ K₁ᶜ := Finset.mem_compl.mpr hk
        rw [← hcompl, Finset.mem_filter] at hmem
        obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp (hu 0)
        rw [Fin.prod_univ_one, hq, map_mul, hmem.2, zero_mul])
      (fun r _ ihr u hu k hk ↦ by
        rw [Fin.prod_univ_castSucc,
          aeval_codewordToPoly_mul_conv hnF hz hc_monic hd_monic hcd _ _ (hu (Fin.last r)) k]
        have hsum0 : ∑ m ∈ K₁,
            aeval (z ^ (k - m).val) (codewordToPoly (∏ i : Fin r, u i.castSucc)) *
              aeval (z ^ m.val) (codewordToPoly (u (Fin.last r))) = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            have hkm : k - m ∉ r • K₁ := fun hmem ↦
              hk (succ_nsmul K₁ r ▸ sub_add_cancel k m ▸ Finset.add_mem_add hmem hm)
            rw [ihr (fun i ↦ u i.castSucc) (fun i ↦ hu i.castSucc) (k - m) hkm, zero_mul]
        rw [hsum0, mul_zero]) r hr
  have hej_monic : e_j.Monic :=
    (monic_circleProd p n c j).of_mul_monic_left (hej ▸ monic_X_pow_sub_one_poly n)
  have hej_dvd : e_j ∣ X ^ n - 1 := ⟨circleProd p n c j, by rw [mul_comm, hej]⟩
  rw [mem_cyclicCodeOfGenPoly, monic_dvd_iff_map_dvd (K := E) hej_monic,
    map_eq_prod_filter_of_monic_of_dvd hz hej_monic hej_dvd,
    filter_roots_compl_of_mul_eq hz (monic_circleProd p n c j) hej_monic hej]
  refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦ isCoprime_X_sub_C_pow_val hz hab)
    fun k hk ↦ ?_
  have hk_not : k ∉ j • K₁ := by
    rw [← aeval_pow_circleProd_eq_zero_iff hz ⟨d, hcd.symm⟩ j k]
    simpa using Finset.mem_compl.mp hk
  rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]; exact hvanish hj w hw k hk_not

private lemma degree_modByMonic_X_pow_sub_one_lt {F : Type*} [Field F] (n : ℕ) [NeZero n]
    (P : F[X]) : (P %ₘ (X ^ n - 1)).degree < (n : WithBot ℕ) := by
  simpa only [← C_1, degree_X_pow_sub_C (NeZero.pos n) (1 : F)] using
    degree_modByMonic_lt P (monic_X_pow_sub_one_poly (R := F) n)

private lemma modByMonic_mem_cyclicCodeOfGenPoly {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {d : F[X]} (hd_dvd : d ∣ X ^ n - 1) (P : F[X]) (hP : d ∣ P) :
    polyToCodeword n (P %ₘ (X ^ n - 1)) ∈ cyclicCodeOfGenPoly n d := by
  have hdeg := degree_modByMonic_X_pow_sub_one_lt n P
  rw [modByMonic_eq_sub_mul_div] at *
  exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg
    (dvd_sub hP (dvd_mul_of_dvd_left hd_dvd _))

private lemma aeval_codewordToPoly_modByMonic_pow {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} [NeZero n] {z : K} (hz : IsPrimitiveRoot z n) (P : F[X]) (m : ZMod n) :
    aeval (z ^ m.val) (codewordToPoly (polyToCodeword n (P %ₘ (X ^ n - 1)))) =
      aeval (z ^ m.val) P := by
  have hdeg := degree_modByMonic_X_pow_sub_one_lt n P
  have hpow_one : (z ^ m.val) ^ n = 1 := by
    rw [← pow_mul, mul_comm m.val n, pow_mul, hz.pow_eq_one, one_pow]
  rw [codewordToPoly_polyToCodeword_of_degree_lt hdeg, modByMonic_eq_sub_mul_div,
    map_sub, map_mul, map_sub, map_pow, aeval_X, map_one, hpow_one, sub_self, zero_mul, sub_zero]

private lemma not_forall_sum_pow_val_eq_zero {K : Type*} [Field K] {n : ℕ} [NeZero n] {z : K}
    (hz : IsPrimitiveRoot z n) {S : Finset (ZMod n)} {m₀ : ZMod n} (hm₀ : m₀ ∈ S)
    {coeffF : ZMod n → K} (hcoeff : coeffF m₀ ≠ 0) :
    ¬ ∀ l < n, ∑ q ∈ S, coeffF q * (z ^ q.val) ^ l = 0 := by
  classical
  intro hsum_pow_zero
  let L : K[X] := ∏ q ∈ S.erase m₀, (X - C (z ^ q.val))
  have hL_deg : L.natDegree < n := by
    have hcard_S : S.card ≤ n := by simpa only [ZMod.card] using Finset.card_le_univ S
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨m₀, hm₀⟩
    rw [natDegree_prod_X_sub_C, Finset.card_erase_of_mem hm₀]; omega
  have hL_eval_zero : ∑ q ∈ S, coeffF q * eval (z ^ q.val) L = 0 := by
    calc ∑ q ∈ S, coeffF q * eval (z ^ q.val) L =
          ∑ q ∈ S, coeffF q * ∑ l ∈ Finset.range n, L.coeff l * (z ^ q.val) ^ l :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.eval_eq_sum_range' hL_deg]
      _ = ∑ l ∈ Finset.range n, L.coeff l * ∑ q ∈ S, coeffF q * (z ^ q.val) ^ l := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun l hl ↦ by
          rw [hsum_pow_zero l (Finset.mem_range.mp hl), mul_zero]
  rw [← Finset.add_sum_erase S _ hm₀, Finset.sum_eq_zero fun q hq ↦ by
    have hev0 : eval (z ^ q.val) L = 0 := by rw [eval_prod]; exact Finset.prod_eq_zero hq (by simp)
    rw [hev0, mul_zero], add_zero] at hL_eval_zero
  have hL_m₀_ne : eval (z ^ m₀.val) L ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]; intro q hq
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact (pow_val_injective_of_isPrimitiveRoot hz).ne (Finset.ne_of_mem_erase hq).symm
  exact mul_ne_zero hcoeff hL_m₀_ne hL_eval_zero

/-- **Non-vanishing Hadamard-power witness at every root of `circleProd` (primitive-root form)**:
over any `(ZMod p)`-field `K` carrying `hz : IsPrimitiveRoot z n`, for every `k : ZMod n` with
`aeval (z ^ k.val) (circleProd p n c j) = 0`, there exist `j` codewords in
`cyclicCodeOfGenPoly n d` whose coordinatewise product polynomial is nonzero at `z ^ k.val`. -/
theorem exists_prod_mem_cyclicCodeOfGenPoly_aeval_pow_ne_zero {p n : ℕ} [Fact p.Prime]
    [NeZero n] (hnp : Nat.Coprime n p) {c d : (ZMod p)[X]} (hc_monic : c.Monic)
    (hd_monic : d.Monic) (hcd : c * d = X ^ n - 1) {j : ℕ} (hj : 1 ≤ j)
    {K : Type*} [Field K] [Algebra (ZMod p) K] {z : K} (hz : IsPrimitiveRoot z n)
    {k : ZMod n} (hk : aeval (z ^ k.val) (circleProd p n c j) = 0) :
    ∃ w : Fin j → Fin n → ZMod p,
      (∀ t, w t ∈ cyclicCodeOfGenPoly n d) ∧
        aeval (z ^ k.val) (codewordToPoly (∏ t, w t)) ≠ 0 := by
  classical
  have hnF : (n : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_coprime hnp
  have hnK : (n : K) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod p) K) n]
    exact (map_ne_zero (algebraMap (ZMod p) K)).mpr hnF
  have hc_dvd : c ∣ X ^ n - 1 := ⟨d, hcd.symm⟩
  have hd_dvd : d ∣ X ^ n - 1 := ⟨c, by rw [mul_comm, hcd]⟩
  set K₁ : Finset (ZMod n) := Finset.univ.filter fun m : ZMod n ↦ aeval (z ^ m.val) c = 0
  have hcompl := filter_roots_compl_of_mul_eq hz hc_monic hd_monic hcd
  have hd_ne_zero_on_K₁ : ∀ m ∈ K₁, aeval (z ^ m.val) d ≠ 0 := fun m hm h0 ↦
    (Finset.mem_compl.mp (hcompl ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ m, h0⟩)) hm
  have hk_mem : k ∈ j • K₁ := (aeval_pow_circleProd_eq_zero_iff hz hc_dvd j k).mp hk
  suffices hmain : ∀ r : ℕ, 1 ≤ r → ∀ m : ZMod n, m ∈ r • K₁ →
      ∃ w : Fin r → Fin n → ZMod p,
        (∀ t, w t ∈ cyclicCodeOfGenPoly n d) ∧
          aeval (z ^ m.val) (codewordToPoly (∏ t, w t)) ≠ 0 from hmain j hj k hk_mem
  intro r hr
  refine Nat.le_induction ?_ (fun r _ ihr m hm_mem ↦ ?_) r hr
  · intro m hm_mem; rw [one_nsmul] at hm_mem
    refine ⟨fun _ ↦ polyToCodeword n (d %ₘ (X ^ n - 1)),
      fun _ ↦ modByMonic_mem_cyclicCodeOfGenPoly hd_dvd d (dvd_refl d), ?_⟩
    rw [Fin.prod_univ_one, aeval_codewordToPoly_modByMonic_pow hz d m]
    exact hd_ne_zero_on_K₁ m hm_mem
  · rw [succ_nsmul, Finset.mem_add] at hm_mem
    obtain ⟨k', hk', m₀, hm₀, rfl⟩ := hm_mem
    obtain ⟨w', hw'_mem, hw'_ne⟩ := ihr k' hk'
    set s' : Fin n → ZMod p := ∏ t, w' t
    let v : Fin n → Fin n → ZMod p := fun l ↦ polyToCodeword n ((X ^ (l : ℕ) * d) %ₘ (X ^ n - 1))
    have hv_mem : ∀ l : Fin n, v l ∈ cyclicCodeOfGenPoly n d := fun l ↦
      modByMonic_mem_cyclicCodeOfGenPoly hd_dvd (X ^ (l : ℕ) * d) (dvd_mul_left d _)
    have hexists_l : ∃ l : Fin n, aeval (z ^ (k' + m₀).val) (codewordToPoly (s' * v l)) ≠ 0 := by
      by_contra hall_zero; push Not at hall_zero
      refine not_forall_sum_pow_val_eq_zero hz hm₀
        (coeffF := fun q ↦ aeval (z ^ (k' + m₀ - q).val) (codewordToPoly s') * aeval (z ^ q.val) d)
        (by dsimp; rw [add_sub_cancel_right]; exact mul_ne_zero hw'_ne (hd_ne_zero_on_K₁ m₀ hm₀))
        fun l hl ↦ ?_
      have hconv := hall_zero ⟨l, hl⟩
      rw [aeval_codewordToPoly_mul_conv hnF hz hc_monic hd_monic hcd s' (v ⟨l, hl⟩)
        (hv_mem ⟨l, hl⟩) (k' + m₀), mul_eq_zero] at hconv
      rw [← hconv.resolve_left (inv_ne_zero hnK)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [aeval_codewordToPoly_modByMonic_pow hz (X ^ l * d) q, map_mul, map_pow, aeval_X]; ring
    obtain ⟨l, hl⟩ := hexists_l
    refine ⟨Fin.snoc w' (v l), fun t ↦
      Fin.lastCases (by simpa using hv_mem l) (fun i ↦ by simpa using hw'_mem i) t, ?_⟩
    rw [Fin.prod_univ_castSucc]; simpa [s'] using hl

/-- **Non-vanishing Hadamard-power witness at every root in `Rc ^ j` (splitting-field form)**:
for every `ξ ∈ Rc ^ j` in `(X ^ n - 1 : (ZMod p)[X]).SplittingField`, there exist `j` codewords in
`cyclicCodeOfGenPoly n d` whose coordinatewise product polynomial is nonzero at `ξ`. -/
theorem exists_prod_mem_cyclicCodeOfGenPoly_aeval_ne_zero {p n : ℕ} [Fact p.Prime] [NeZero n]
    [DecidableEq (X ^ n - 1 : (ZMod p)[X]).SplittingField]
    (hnp : Nat.Coprime n p) {c d : (ZMod p)[X]} (hc_monic : c.Monic) (hd_monic : d.Monic)
    (hcd : c * d = X ^ n - 1) {j : ℕ} (hj : 1 ≤ j)
    {ξ : (X ^ n - 1 : (ZMod p)[X]).SplittingField}
    (hξ : ξ ∈ (c.map (algebraMap (ZMod p)
      (X ^ n - 1 : (ZMod p)[X]).SplittingField)).roots.toFinset ^ j) :
    ∃ w : Fin j → Fin n → ZMod p,
      (∀ t, w t ∈ cyclicCodeOfGenPoly n d) ∧ aeval ξ (codewordToPoly (∏ t, w t)) ≠ 0 := by
  let E := (X ^ n - 1 : (ZMod p)[X]).SplittingField
  obtain ⟨z, hz⟩ := exists_isPrimitiveRoot_splittingField p n hnp
  have hξ_zero : aeval ξ (circleProd p n c j) = 0 :=
    (aeval_splittingField_circleProd_eq_zero_iff c j ξ).mpr hξ
  have hξ_Xn : eval ξ (X ^ n - 1 : E[X]) = 0 := by
    obtain ⟨q, hq⟩ := Polynomial.map_dvd (algebraMap (ZMod p) E)
      (circleProd_dvd_X_pow_sub_one ⟨d, hcd.symm⟩ j)
    rw [← map_X_pow_sub_one (F := ZMod p) (K := E) n,
      hq, eval_mul, eval_map, ← aeval_def, hξ_zero, zero_mul]
  rw [X_pow_sub_one_eq_prod_of_isPrimitiveRoot hz, eval_prod, Finset.prod_eq_zero_iff] at hξ_Xn
  obtain ⟨k, -, hk_eq⟩ := hξ_Xn; rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hk_eq; subst hk_eq
  exact exists_prod_mem_cyclicCodeOfGenPoly_aeval_pow_ne_zero
    hnp hc_monic hd_monic hcd hj hz hξ_zero

/-- **Coprimality criterion for Hadamard powers of cyclic codes**: for coprime `n, p`, monic
`c, d` with `c * d = X ^ n - 1`, `1 ≤ j`, and any monic divisor `f ∣ X ^ n - 1`, every `j`-fold
coordinatewise product of codewords in `cyclicCodeOfGenPoly n d` belongs to
`cyclicCodeOfGenPoly n f` if and only if `IsCoprime f (circleProd p n c j)`. -/
theorem forall_prod_mem_cyclicCodeOfGenPoly_iff_isCoprime {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hnp : Nat.Coprime n p) {c d f : (ZMod p)[X]} (hc_monic : c.Monic) (hd_monic : d.Monic)
    (hcd : c * d = X ^ n - 1) {j : ℕ} (hj : 1 ≤ j) (hf_monic : f.Monic)
    (hf_dvd : f ∣ X ^ n - 1) :
    (∀ w : Fin j → Fin n → ZMod p,
      (∀ t, w t ∈ cyclicCodeOfGenPoly n d) → (∏ t, w t) ∈ cyclicCodeOfGenPoly n f) ↔
      IsCoprime f (circleProd p n c j) := by
  classical
  have hc_dvd : c ∣ X ^ n - 1 := ⟨d, hcd.symm⟩
  constructor
  · intro hall
    let E := (X ^ n - 1 : (ZMod p)[X]).SplittingField
    obtain ⟨z, hz⟩ := exists_isPrimitiveRoot_splittingField p n hnp
    rw [← Polynomial.isCoprime_map (f := algebraMap (ZMod p) E),
      map_eq_prod_filter_of_monic_of_dvd hz hf_monic hf_dvd,
      map_circleProd_of_isPrimitiveRoot hz hc_dvd j]
    refine IsCoprime.prod_left fun m hm ↦ IsCoprime.prod_right fun k hk ↦ ?_
    refine isCoprime_X_sub_C_pow_val hz ?_; rintro rfl
    have hfk : aeval (z ^ m.val) f = 0 := (Finset.mem_filter.mp hm).2
    have hck : aeval (z ^ m.val) (circleProd p n c j) = 0 :=
      (aeval_pow_circleProd_eq_zero_iff hz hc_dvd j m).mpr hk
    obtain ⟨w, hw_mem, hw_ne⟩ := exists_prod_mem_cyclicCodeOfGenPoly_aeval_pow_ne_zero
      hnp hc_monic hd_monic hcd hj hz hck
    obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp (hall w hw_mem)
    exact hw_ne (by rw [hq, map_mul, hfk, zero_mul])
  · intro hcop w hw
    obtain ⟨e_j, hej⟩ := circleProd_dvd_X_pow_sub_one hc_dvd j
    exact cyclicCodeOfGenPoly_antitone (hcop.dvd_of_dvd_mul_left (hej ▸ hf_dvd))
      (prod_mem_cyclicCodeOfGenPoly_compl_circleProd hnp hc_monic hd_monic hcd hj hej.symm w hw)

end HadamardPowers

/-! ### Concrete witnesses over `ZMod 3` -/

section ConcreteWitnesses

private lemma monic_X_sq_add_one_zmod_three : (X ^ 2 + 1 : (ZMod 3)[X]).Monic := by
  simpa only [C_1] using monic_X_pow_add_C (1 : ZMod 3) (by decide : 2 ≠ 0)

private lemma filter_roots_X_sq_add_one_zmod_three_four
    {E : Type*} [Field E] [DecidableEq E] [Algebra (ZMod 3) E] {z : E}
    (hz : IsPrimitiveRoot z 4) :
    (Finset.univ.filter fun m : ZMod 4 ↦ aeval (z ^ m.val) (X ^ 2 + 1 : (ZMod 3)[X]) = 0) =
      ({1, 3} : Finset (ZMod 4)) := by
  have hz4 : z ^ 4 = 1 := hz.pow_eq_one
  have hz2_ne : z ^ 2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hz2_add : z ^ 2 + 1 = 0 :=
    (mul_eq_zero.mp (show (z ^ 2 - 1) * (z ^ 2 + 1) = 0 by linear_combination hz4)).resolve_left
      (sub_ne_zero.mpr hz2_ne)
  have h2_ne : (2 : E) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) E) 2]
    exact (map_ne_zero (algebraMap (ZMod 3) E)).mpr (by decide)
  ext m; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ m)]
  have hm_lt : m.val < 4 := m.val_lt
  rw [← ZMod.natCast_zmod_val m, ZMod.val_natCast_of_lt hm_lt, map_add, map_pow, aeval_X, map_one]
  interval_cases m.val
  · rw [show (z ^ 0) ^ 2 + 1 = (2 : E) by ring]
    exact ⟨fun h ↦ absurd h h2_ne, fun h ↦ absurd h (by decide)⟩
  · rw [pow_one]; exact ⟨fun _ ↦ by decide, fun _ ↦ hz2_add⟩
  · rw [show (z ^ 2) ^ 2 + 1 = (2 : E) by linear_combination hz4]
    exact ⟨fun h ↦ absurd h h2_ne, fun h ↦ absurd h (by decide)⟩
  · have h3 : (z ^ 3) ^ 2 + 1 = 0 := by
      calc (z ^ 3) ^ 2 + 1 = z ^ 4 * z ^ 2 + 1 := by ring
        _ = z ^ 2 + 1 := by rw [hz4, one_mul]
        _ = 0 := hz2_add
    rw [h3]; exact ⟨fun _ ↦ by decide, fun _ ↦ rfl⟩

private lemma filter_roots_X_sq_sub_one_zmod_three_four
    {E : Type*} [Field E] [DecidableEq E] [Algebra (ZMod 3) E] {z : E}
    (hz : IsPrimitiveRoot z 4) :
    (Finset.univ.filter fun m : ZMod 4 ↦ aeval (z ^ m.val) (X ^ 2 - 1 : (ZMod 3)[X]) = 0) =
      ({0, 2} : Finset (ZMod 4)) := by
  rw [filter_roots_compl_of_mul_eq hz monic_X_sq_add_one_zmod_three (monic_X_pow_sub_one_poly 2)
    (by ring), filter_roots_X_sq_add_one_zmod_three_four hz]
  decide

/-- Over `ZMod 3` at block length `4`, `circleProd 3 4 (X ^ 2 + 1) 2 = X ^ 2 - 1`. -/
theorem circleProd_three_four_X_sq_add_one_two :
    circleProd 3 4 (X ^ 2 + 1) 2 = X ^ 2 - 1 := by
  classical
  obtain ⟨z, hz⟩ := exists_isPrimitiveRoot_splittingField 3 4 (by decide)
  apply Polynomial.map_injective _
    (algebraMap (ZMod 3) (X ^ 4 - 1 : (ZMod 3)[X]).SplittingField).injective
  rw [map_circleProd_of_isPrimitiveRoot hz ⟨X ^ 2 - 1, by ring⟩ 2,
    map_eq_prod_filter_of_monic_of_dvd hz (monic_X_pow_sub_one_poly 2) ⟨X ^ 2 + 1, by ring⟩,
    filter_roots_X_sq_add_one_zmod_three_four hz,
    filter_roots_X_sq_sub_one_zmod_three_four hz,
    show (2 : ℕ) • ({1, 3} : Finset (ZMod 4)) = {0, 2} by decide]

/-- Over `ZMod 3` at block length `4`, `circleProd 3 4 (X ^ 2 + 1) 3 = X ^ 2 + 1`. -/
theorem circleProd_three_four_X_sq_add_one_three :
    circleProd 3 4 (X ^ 2 + 1) 3 = X ^ 2 + 1 := by
  classical
  obtain ⟨z, hz⟩ := exists_isPrimitiveRoot_splittingField 3 4 (by decide)
  have hdvd_add : (X ^ 2 + 1 : (ZMod 3)[X]) ∣ X ^ 4 - 1 := ⟨X ^ 2 - 1, by ring⟩
  apply Polynomial.map_injective _
    (algebraMap (ZMod 3) (X ^ 4 - 1 : (ZMod 3)[X]).SplittingField).injective
  rw [map_circleProd_of_isPrimitiveRoot hz hdvd_add 3,
    map_eq_prod_filter_of_monic_of_dvd hz monic_X_sq_add_one_zmod_three hdvd_add,
    filter_roots_X_sq_add_one_zmod_three_four hz,
    show (3 : ℕ) • ({1, 3} : Finset (ZMod 4)) = {1, 3} by decide]

/-- Concrete positive Hadamard-square witness over `ZMod 3` at length `4`: every coordinatewise
product of two codewords in `cyclicCodeOfGenPoly 4 (X ^ 2 - 1)` lies in
`cyclicCodeOfGenPoly 4 (X ^ 2 + 1)`. -/
theorem prod_mem_cyclicCodeOfGenPoly_zmod_three_four_two (w : Fin 2 → Fin 4 → ZMod 3)
    (hw : ∀ t, w t ∈ cyclicCodeOfGenPoly 4 (X ^ 2 - 1)) :
    (∏ t, w t) ∈ cyclicCodeOfGenPoly 4 (X ^ 2 + 1) := by
  have hcop : IsCoprime (X ^ 2 + 1 : (ZMod 3)[X]) (circleProd 3 4 (X ^ 2 + 1) 2) := by
    rw [circleProd_three_four_X_sq_add_one_two]; refine ⟨C 2, C (-2), ?_⟩
    ext k; simp only [coeff_add, coeff_C_mul, coeff_sub, coeff_X_pow, coeff_one]
    rcases eq_or_ne k 2 with rfl | hk2
    · simp
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp only [OfNat.zero_ne_ofNat, ↓reduceIte, zero_add, mul_one, zero_sub, mul_neg, neg_neg]
        decide
      · simp [hk2, hk0]
  exact (forall_prod_mem_cyclicCodeOfGenPoly_iff_isCoprime (by decide : Nat.Coprime 4 3)
    monic_X_sq_add_one_zmod_three (monic_X_pow_sub_one_poly 2) (by ring) (by decide : 1 ≤ 2)
    monic_X_sq_add_one_zmod_three ⟨X ^ 2 - 1, by ring⟩).mpr hcop w hw

/-- Concrete negative Hadamard-square witness over `ZMod 3` at length `4`: when `IsCoprime` fails
(`f = X - 1` divides `circleProd 3 4 (X ^ 2 + 1) 2 = X ^ 2 - 1`), not every coordinatewise product
of two codewords in `cyclicCodeOfGenPoly 4 (X ^ 2 - 1)` lies in `cyclicCodeOfGenPoly 4 (X - 1)`. -/
theorem not_forall_prod_mem_cyclicCodeOfGenPoly_zmod_three_four_two :
    ¬ (∀ w : Fin 2 → Fin 4 → ZMod 3,
      (∀ t, w t ∈ cyclicCodeOfGenPoly 4 (X ^ 2 - 1)) →
        (∏ t, w t) ∈ cyclicCodeOfGenPoly 4 (X - 1)) := by
  have hmon_lin : (X - 1 : (ZMod 3)[X]).Monic := by
    simpa only [C_1] using monic_X_sub_C (1 : ZMod 3)
  rw [forall_prod_mem_cyclicCodeOfGenPoly_iff_isCoprime (by decide : Nat.Coprime 4 3)
    monic_X_sq_add_one_zmod_three (monic_X_pow_sub_one_poly 2) (by ring) (by decide : 1 ≤ 2)
    hmon_lin ⟨X ^ 3 + X ^ 2 + X + 1, by ring⟩, circleProd_three_four_X_sq_add_one_two]
  intro hcop
  have hunit : IsUnit (X - 1 : (ZMod 3)[X]) :=
    hcop.isUnit_of_dvd' (dvd_refl _) ⟨X + 1, by ring⟩
  have hdeg0 : (X - 1 : (ZMod 3)[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hdeg1 : (X - 1 : (ZMod 3)[X]).natDegree = 1 := by
    simpa only [C_1] using natDegree_X_sub_C (1 : ZMod 3)
  omega

end ConcreteWitnesses

end ModularCyclic
