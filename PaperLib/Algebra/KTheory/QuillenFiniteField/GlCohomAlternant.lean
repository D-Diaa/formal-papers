/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlPolyExt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial

/-!
# Permutation Actions, Symmetric Jacobian Factorization, and Characteristic-Free Alternants

This module provides the polynomial and exterior-algebra foundations for the characteristic-free
Solomon invariant theorem (`GlCohomSolomon`):

1. **Permutation and Scaling Actions on `PolyExtAlg R m`**:
   `permAct`, `scaleAct`, `permSetInv`, `permSetSign`, `permAct_coeff`, `scaleAct_coeff`, and
   `permInvariantSubalg`.
2. **Exact Jacobian Factorization**:
   `esymmJacobian R m = signedVandermonde R m * esymmUnitriangular R m` with
   `esymmUnitriangular.det = 1` over `MvPolynomial.symmetricSubalgebra (Fin m) R` and
   `signedVandermonde.det ≠ 0` in every integral domain.
3. **Pure Integral-Domain Vandermonde Divisibility, Block-Symmetric Lifts, and Alternants**:
   `evalPairEq`, `prod_X_sub_X_dvd_of_evalPairEq_zero`, `exists_symm_lift_of_block_symm`, and
   `vandermonde_mul_symm_eq_sum_alternants` (exact over every commutative ring `S`, with zero
   division by `2` or `k!`).

## References

* L. Solomon, *Invariants of finite reflection groups*, Nagoya Math. J. **22** (1963), 57–64.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press, 1995.
-/

public noncomputable section

open Finset Matrix MvPolynomial
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

open PolyExtAlg

/-! ### 1. Permutation and Scaling Actions on `PolyExtAlg R m` -/

section Actions

variable {R : Type*} {m : ℕ} [CommRing R]

/-- Permutation action of `σ ∈ Equiv.Perm (Fin m)` on `PolyExtAlg R m`, sending
`x_a ↦ x_{σ a}` and `y_a ↦ y_{σ a}`. -/
def permAct (σ : Equiv.Perm (Fin m)) : PolyExtAlg R m →ₐ[R] PolyExtAlg R m :=
  PolyExtAlg.lift (polyIncl.comp (MvPolynomial.rename σ)) (fun a ↦ yGen (σ a))
    (fun _ a ↦ (mul_polyIncl (yGen (σ a)) _).symm)
    (fun a ↦ yGen_mul_self (σ a))
    (fun a b ↦ yGen_mul_comm (σ a) (σ b))

@[simp]
theorem permAct_polyIncl (σ : Equiv.Perm (Fin m)) (p : MvPolynomial (Fin m) R) :
    permAct σ (polyIncl p) = polyIncl (MvPolynomial.rename σ p) :=
  lift_polyIncl _ _ _ _ _ p

@[simp]
theorem permAct_yGen (σ : Equiv.Perm (Fin m)) (a : Fin m) :
    permAct (R := R) σ (yGen a) = yGen (σ a) :=
  lift_yGen _ _ _ _ _ a

theorem permAct_comp (σ τ : Equiv.Perm (Fin m)) :
    (permAct (R := R) σ).comp (permAct τ) = permAct (σ * τ) := by
  refine AlgHom.ext fun f ↦ ?_
  rw [eq_sum_single f, AlgHom.comp_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [single_eq_polyIncl_mul, map_mul, map_mul, map_mul, permAct_polyIncl, permAct_polyIncl,
    permAct_polyIncl, MvPolynomial.rename_rename, ← Equiv.Perm.coe_mul]
  congr 1
  rw [← yMonom_eq_single, yMonom_eq_list_prod, map_list_prod, map_list_prod, map_list_prod,
    List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ ↦ ?_
  simp [Function.comp_apply]

theorem permAct_one : permAct (1 : Equiv.Perm (Fin m)) = AlgHom.id R (PolyExtAlg R m) := by
  refine AlgHom.ext fun f ↦ ?_
  rw [eq_sum_single f, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [single_eq_polyIncl_mul, map_mul, permAct_polyIncl, Equiv.Perm.coe_one, MvPolynomial.rename_id]
  congr 1
  rw [← yMonom_eq_single, yMonom_eq_list_prod, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ ↦ by simp [Function.comp_apply]

/-- Number of inversions of `σ` restricted to `I ⊆ Fin m`. -/
@[expose] def permSetInv (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) : ℕ :=
  ((I ×ˢ I).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card

theorem permSetInv_eq_card (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) :
    permSetInv σ I = ((I ×ˢ I).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := rfl

/-- Sign `(-1)^{permSetInv σ I} ∈ ℤˣ` of reordering `σ(I)` back into increasing order. -/
@[expose] def permSetSign (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) : ℤˣ :=
  (permSetInv σ I : ℤ).negOnePow

private theorem permAct_yMonom (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) :
    permAct (R := R) σ (yMonom I) =
      ((permSetSign σ I : ℤ) : R) • yMonom (I.map σ.toEmbedding) := by
  induction hn : I.card generalizing I with
  | zero =>
    have hI : I = ∅ := Finset.card_eq_zero.mp hn
    subst hI
    rw [yMonom_empty, map_one, Finset.map_empty, yMonom_empty]
    simp [permSetSign, permSetInv]
  | succ k ih =>
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    let a := I.min' hne
    have haI : a ∈ I := Finset.min'_mem I hne
    let J := I.erase a
    have haJ : a ∉ J := Finset.notMem_erase a I
    have hIJ : insert a J = I := Finset.insert_erase haI
    have hJcard : J.card = k := by rw [Finset.card_erase_of_mem haI, hn]; omega
    have hmin : ∀ b ∈ J, a < b := fun b hb ↦
      lt_of_le_of_ne (Finset.min'_le I b (Finset.mem_of_mem_erase hb))
        (Ne.symm (Finset.ne_of_mem_erase hb))
    have hinv0 : finExtInv {a} J = 0 :=
      finExtInv_singleton_eq_zero_of_le fun b hb ↦ (hmin b hb).le
    have hprod : (yMonom I : PolyExtAlg R m) = yGen a * yMonom J := by
      rw [yGen_mul_yMonom_of_notMem haJ, hIJ, finExtSign_eq_negOnePow, hinv0]; simp
    rw [hprod, map_mul, permAct_yGen, ih J hJcard, mul_smul_comm]
    have hnotMem : σ a ∉ J.map σ.toEmbedding := by simp [haJ]
    rw [yGen_mul_yMonom_of_notMem hnotMem, smul_smul]
    have hmap : insert (σ a) (J.map σ.toEmbedding) = I.map σ.toEmbedding := by
      rw [← hIJ, Finset.map_insert]; rfl
    rw [hmap]
    congr 1
    have hinvAdd : permSetInv σ I = finExtInv {σ a} (J.map σ.toEmbedding) + permSetInv σ J := by
      rw [permSetInv, permSetInv, finExtInv_eq_card]
      have hsplit : (I ×ˢ I).filter (fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) =
          ((({a} : Finset (Fin m)) ×ˢ J).filter fun p ↦ σ p.2 < σ p.1) ∪
            ((J ×ˢ J).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, hlt, hslt⟩
          by_cases h1 : p.1 = a
          · left
            refine ⟨⟨h1, Finset.mem_erase.mpr ⟨ne_of_gt (h1 ▸ hlt), hp2⟩⟩, hslt⟩
          · right
            have h2 : p.2 ≠ a := fun h2a ↦ by
              rw [h2a] at hlt
              exact not_lt_of_ge (Finset.min'_le I p.1 hp1) hlt
            exact ⟨⟨Finset.mem_erase.mpr ⟨h1, hp1⟩, Finset.mem_erase.mpr ⟨h2, hp2⟩⟩, hlt, hslt⟩
        · rintro (⟨⟨hp1, hp2⟩, hslt⟩ | ⟨⟨hp1, hp2⟩, hlt, hslt⟩)
          · rw [hp1]
            exact ⟨⟨haI, Finset.mem_of_mem_erase hp2⟩, hmin p.2 hp2, hp1 ▸ hslt⟩
          · exact ⟨⟨Finset.mem_of_mem_erase hp1, Finset.mem_of_mem_erase hp2⟩, hlt, hslt⟩
      rw [hsplit, Finset.card_union_of_disjoint]
      · congr 1
        refine Finset.card_bij (fun p _ ↦ (σ p.1, σ p.2)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
          exact ⟨⟨congrArg σ hp.1.1, Finset.mem_map.mpr ⟨p.2, hp.1.2, rfl⟩⟩, hp.2⟩
        · intro p₁ _ p₂ _ heq
          exact Prod.ext (σ.injective (congrArg Prod.fst heq))
            (σ.injective (congrArg Prod.snd heq))
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
            Finset.mem_map] at hq
          rcases hq.1.2 with ⟨b, hbJ, hbq⟩
          refine ⟨(a, b), ?_, Prod.ext hq.1.1.symm hbq⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
          exact ⟨⟨trivial, hbJ⟩, by simpa [← hq.1.1, ← hbq] using hq.2⟩
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp1 hp2
        exact haJ (hp1.1.1 ▸ hp2.1.1)
    simp only [permSetSign, finExtSign_eq_negOnePow, hinvAdd, Nat.cast_add, Int.negOnePow_add,
      Units.val_mul, Int.cast_mul, mul_comm]

theorem permAct_coeff (σ : Equiv.Perm (Fin m)) (f : PolyExtAlg R m) (K : Finset (Fin m)) :
    (permAct σ f).coeff K =
      ((permSetSign σ (K.map σ⁻¹.toEmbedding) : ℤ) : MvPolynomial (Fin m) R) *
        MvPolynomial.rename σ (f.coeff (K.map σ⁻¹.toEmbedding)) := by
  conv_lhs => rw [eq_sum_single f]
  rw [map_sum, sum_coeff]
  have hKeq : (K.map σ⁻¹.toEmbedding).map σ.toEmbedding = K := by
    ext a
    simp [Equiv.Perm.inv_def]
  rw [Finset.sum_eq_single (K.map σ⁻¹.toEmbedding)]
  · rw [single_eq_polyIncl_mul, map_mul, permAct_polyIncl, ← yMonom_eq_single, permAct_yMonom,
      hKeq, mul_smul_comm, smul_coeff, polyIncl_mul]
    simp only [yMonom_eq_single, single_coeff, ↓reduceIte, mul_one, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, map_intCast]
  · intro I _ hIK
    rw [single_eq_polyIncl_mul, map_mul, permAct_polyIncl, ← yMonom_eq_single, permAct_yMonom,
      mul_smul_comm, smul_coeff, polyIncl_mul]
    have hne : K ≠ I.map σ.toEmbedding := fun heq ↦ hIK (by
      rw [heq]; ext a; simp [Equiv.Perm.inv_def])
    simp [yMonom_eq_single, hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

theorem permSetSign_swap_of_mem {i j : Fin m} (hij : i ≠ j) {K : Finset (Fin m)}
    (hi : i ∈ K) (hj : j ∈ K) : permSetSign (Equiv.swap i j) K = -1 := by
  wlog hlt : i < j generalizing i j
  · rw [Equiv.swap_comm]
    exact this hij.symm hj hi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  unfold permSetSign permSetInv
  let S := (K ×ˢ K).filter fun p ↦ p.1 < p.2 ∧ Equiv.swap i j p.2 < Equiv.swap i j p.1
  let M := K.filter fun b ↦ i < b ∧ b < j
  have hS : S = {(i, j)} ∪ (M.image fun b ↦ (i, b)) ∪ (M.image fun b ↦ (b, j)) := by
    ext ⟨a, b⟩
    simp only [S, M, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨haK, hbK⟩, hab, hsw⟩
      by_cases hai : a = i
      · subst hai
        by_cases hbj : b = j
        · left; left; exact ⟨rfl, hbj⟩
        · left; right
          refine ⟨b, ⟨hbK, hab, ?_⟩, rfl, rfl⟩
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hab) hbj] at hsw
          exact hsw
      · by_cases hbj : b = j
        · subst hbj
          right
          refine ⟨a, ⟨haK, ?_, hab⟩, rfl, rfl⟩
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hai (ne_of_lt hab)] at hsw
          exact hsw
        · exfalso
          by_cases haj : a = j
          · subst haj
            have hbi : b ≠ i := ne_of_gt (lt_trans hlt hab)
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbi hbj] at hsw
            exact not_lt_of_gt (lt_trans hlt hab) hsw
          · by_cases hbi : b = i
            · subst hbi
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hai haj] at hsw
              exact not_lt_of_gt (lt_trans hab hlt) hsw
            · rw [Equiv.swap_apply_of_ne_of_ne hai haj,
                Equiv.swap_apply_of_ne_of_ne hbi hbj] at hsw
              exact lt_asymm hab hsw
    · rintro ((⟨rfl, rfl⟩ | ⟨c, ⟨hcK, hic, hcj⟩, rfl, rfl⟩) | ⟨c, ⟨hcK, hic, hcj⟩, rfl, rfl⟩)
      · exact ⟨⟨hi, hj⟩, hlt, by simp [hlt]⟩
      · refine ⟨⟨hi, hcK⟩, hic, ?_⟩
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hic) (ne_of_lt hcj)]
        exact hcj
      · refine ⟨⟨hcK, hj⟩, hcj, ?_⟩
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hic) (ne_of_lt hcj)]
        exact hic
  have hd1 : Disjoint ({(i, j)} : Finset (Fin m × Fin m)) (M.image fun b ↦ (i, b)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨b, hbM, heq⟩
    exact ne_of_lt (Finset.mem_filter.mp hbM).2.2 (congrArg Prod.snd heq)
  have hd2 : Disjoint ({(i, j)} ∪ M.image fun b ↦ (i, b)) (M.image fun b ↦ (b, j)) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_singleton_left, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨b, hbM, heq⟩
      exact ne_of_gt (Finset.mem_filter.mp hbM).2.1 (congrArg Prod.fst heq)
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨b₂, hb₂, heq⟩
      exact ne_of_gt (Finset.mem_filter.mp hb₂).2.1 (congrArg Prod.fst heq)
  have hcard : S.card = 1 + 2 * M.card := by
    rw [hS, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_singleton, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
      Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
    ring
  change (S.card : ℤ).negOnePow = -1
  rw [hcard]; push_cast
  rw [Int.negOnePow_add, Int.negOnePow_one, Int.negOnePow_even _ ⟨M.card, by ring⟩, mul_one]

theorem permSetSign_of_eq_on {σ : Equiv.Perm (Fin m)} {K : Finset (Fin m)}
    (hfix : ∀ a ∈ K, σ a = a) : permSetSign σ K = 1 := by
  unfold permSetSign permSetInv
  have h0 : ((K ×ˢ K).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab ⟨hlt, hsw⟩
    have haK := (Finset.mem_product.mp hab).1
    have hbK := (Finset.mem_product.mp hab).2
    rw [hfix a haK, hfix b hbK] at hsw
    exact lt_asymm hlt hsw
  rw [h0]; simp

/-- An element `f : PolyExtAlg R m` is `S_m`-invariant if `permAct σ f = f` for all `σ`. -/
def IsPermInvariant (f : PolyExtAlg R m) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), permAct σ f = f

theorem isPermInvariant_iff {f : PolyExtAlg R m} :
    IsPermInvariant f ↔ ∀ σ : Equiv.Perm (Fin m), permAct σ f = f := Iff.rfl

variable (R m) in
/-- Subalgebra of `S_m`-invariant elements of `PolyExtAlg R m`. -/
def permInvariantSubalg : Subalgebra R (PolyExtAlg R m) where
  carrier := {f | IsPermInvariant f}
  mul_mem' hf hg σ := by rw [map_mul, hf σ, hg σ]
  one_mem' σ := map_one _
  add_mem' hf hg σ := by rw [map_add, hf σ, hg σ]
  zero_mem' σ := map_zero _
  algebraMap_mem' r σ := AlgHom.commutes _ r

@[simp]
theorem mem_permInvariantSubalg {f : PolyExtAlg R m} :
    f ∈ permInvariantSubalg R m ↔ IsPermInvariant f := Iff.rfl

/-- Diagonal coordinate scaling `x_a ↦ c a · x_a`, `y_a ↦ c a · y_a` on `PolyExtAlg R m`. -/
def scaleAct (c : Fin m → R) : PolyExtAlg R m →ₐ[R] PolyExtAlg R m :=
  PolyExtAlg.lift
    (polyIncl.comp (MvPolynomial.aeval fun a : Fin m ↦ MvPolynomial.C (c a) * MvPolynomial.X a))
    (fun a ↦ c a • yGen a)
    (fun p a ↦ by rw [AlgHom.comp_apply, mul_smul_comm, smul_mul_assoc, mul_polyIncl])
    (fun a ↦ by rw [smul_mul_assoc, mul_smul_comm, yGen_mul_self, smul_zero, smul_zero])
    (fun a b ↦ by rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      yGen_mul_comm a b, smul_neg, smul_neg, smul_comm])

@[simp]
theorem scaleAct_polyIncl (c : Fin m → R) (p : MvPolynomial (Fin m) R) :
    scaleAct c (polyIncl p) =
      polyIncl (MvPolynomial.aeval (fun a : Fin m ↦ MvPolynomial.C (c a) * MvPolynomial.X a) p) :=
  lift_polyIncl _ _ _ _ _ p

@[simp]
theorem scaleAct_yGen (c : Fin m → R) (a : Fin m) :
    scaleAct c (yGen a) = c a • yGen a :=
  lift_yGen _ _ _ _ _ a

theorem scaleAct_coeff (c : Fin m → R) (f : PolyExtAlg R m) (I : Finset (Fin m)) :
    (scaleAct c f).coeff I =
      (∏ a ∈ I, c a) •
        MvPolynomial.aeval (fun a : Fin m ↦ MvPolynomial.C (c a) * MvPolynomial.X a)
          (f.coeff I) := by
  have hmon : ∀ J : Finset (Fin m),
      scaleAct c (yMonom J) = (∏ a ∈ J, c a) • yMonom J := fun J ↦ by
    rw [yMonom_eq_list_prod, map_list_prod]
    have hprod : (∏ a ∈ J, c a) = ((J.sort (· ≤ ·)).map c).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
    rw [hprod]
    induction (J.sort (· ≤ ·)) with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, ih, scaleAct_yGen]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [eq_sum_single f, map_sum, sum_coeff, Finset.sum_eq_single I]
  · rw [single_eq_polyIncl_mul, map_mul, scaleAct_polyIncl, ← yMonom_eq_single, hmon I,
      mul_smul_comm, smul_coeff, polyIncl_mul]
    simp [yMonom_eq_single]
  · intro J _ hJI
    rw [single_eq_polyIncl_mul, map_mul, scaleAct_polyIncl, ← yMonom_eq_single, hmon J,
      mul_smul_comm, smul_coeff, polyIncl_mul]
    simp [yMonom_eq_single, hJI.symm]
  · intro hI; exact False.elim (hI (Finset.mem_univ I))

end Actions

/-! ### 2. Jacobian Factorization `esymmJacobian = signedVandermonde * esymmUnitriangular` -/

section JacobianFactorization

variable (R : Type*) [CommRing R] (m : ℕ)

/-- Polynomial map `x_j ↦ esymm (Fin m) R (j + 1)` on `MvPolynomial (Fin m) R`. -/
def esymmPolyHom : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R :=
  MvPolynomial.aeval fun j : Fin m ↦ MvPolynomial.esymm (Fin m) R (j.val + 1)

@[simp]
theorem esymmPolyHom_X (j : Fin m) :
    esymmPolyHom R m (MvPolynomial.X j) = MvPolynomial.esymm (Fin m) R (j.val + 1) :=
  MvPolynomial.aeval_X _ j

theorem esymmPolyHom_injective : Function.Injective (esymmPolyHom R m) := by
  have hcomp : esymmPolyHom R m =
      (MvPolynomial.symmetricSubalgebra (Fin m) R).val.comp
        (MvPolynomial.esymmAlgHom (Fin m) R m) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    simp [esymmPolyHom, MvPolynomial.esymmAlgHom]
  rw [hcomp]
  exact Subtype.val_injective.comp (MvPolynomial.esymmAlgHom_injective R (by simp))

theorem mem_range_esymmPolyHom_iff (p : MvPolynomial (Fin m) R) :
    p ∈ Set.range (esymmPolyHom R m) ↔ p ∈ MvPolynomial.symmetricSubalgebra (Fin m) R := by
  have hcomp : esymmPolyHom R m =
      (MvPolynomial.symmetricSubalgebra (Fin m) R).val.comp
        (MvPolynomial.esymmAlgEquiv (Fin m) R (Fintype.card_fin m)).toAlgHom := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    simp [esymmPolyHom, MvPolynomial.esymmAlgHom]
  rw [hcomp]
  constructor
  · rintro ⟨q, rfl⟩
    exact ((MvPolynomial.esymmAlgEquiv (Fin m) R (Fintype.card_fin m)) q).2
  · intro hp
    refine ⟨(MvPolynomial.esymmAlgEquiv (Fin m) R (Fintype.card_fin m)).symm ⟨p, hp⟩, ?_⟩
    simp

/-- Jacobian matrix `J_{a, j} = ∂_{x_a} σ_{j + 1}(x_0, …, x_{m-1})` of elementary symmetric
polynomials. -/
def esymmJacobian : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R) :=
  Matrix.of fun a j ↦ MvPolynomial.pderiv a (MvPolynomial.esymm (Fin m) R (j.val + 1))

@[simp]
theorem esymmJacobian_apply (a j : Fin m) :
    esymmJacobian R m a j = MvPolynomial.pderiv a (MvPolynomial.esymm (Fin m) R (j.val + 1)) := by
  simp [esymmJacobian]

/-- Signed Vandermonde matrix `V_{a, t} = (-X a)^t`. -/
def signedVandermonde : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R) :=
  Matrix.vandermonde fun a : Fin m ↦ -MvPolynomial.X a

@[simp]
theorem signedVandermonde_apply (a t : Fin m) :
    signedVandermonde R m a t = (-MvPolynomial.X a) ^ t.val :=
  Matrix.vandermonde_apply _ a t

/-- Upper unitriangular symmetric matrix `U_{t, j} = σ_{j - t}(x)` for `t ≤ j` and `0` otherwise. -/
def esymmUnitriangular : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) R) :=
  Matrix.of fun t j ↦ if t ≤ j then MvPolynomial.esymm (Fin m) R (j.val - t.val) else 0

@[simp]
theorem esymmUnitriangular_apply (t j : Fin m) :
    esymmUnitriangular R m t j =
      if t ≤ j then MvPolynomial.esymm (Fin m) R (j.val - t.val) else 0 := by
  simp [esymmUnitriangular]

private def esymmWithout (a : Fin m) (n : ℕ) : MvPolynomial (Fin m) R :=
  ∑ s ∈ (Finset.univ.erase a).powersetCard n, ∏ b ∈ s, MvPolynomial.X b

private theorem pderiv_prod_X (a : Fin m) (s : Finset (Fin m)) :
    MvPolynomial.pderiv a (∏ b ∈ s, (MvPolynomial.X b : MvPolynomial (Fin m) R)) =
      if a ∈ s then ∏ b ∈ s.erase a, MvPolynomial.X b else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hbt ih =>
    rw [Finset.prod_insert hbt, MvPolynomial.pderiv_mul, ih]
    by_cases hba : b = a
    · subst hba
      simp [hbt, Finset.erase_insert hbt]
    · rw [MvPolynomial.pderiv_X_of_ne hba, zero_mul, zero_add]
      by_cases hat : a ∈ t
      · have hins : a ∈ insert b t := Finset.mem_insert_of_mem hat
        have hbt' : b ∉ t.erase a := fun h ↦ hbt (Finset.mem_of_mem_erase h)
        simp only [hat, hins, ↓reduceIte, Finset.erase_insert_of_ne hba, Finset.prod_insert hbt']
      · have hins : a ∉ insert b t := by simp [Ne.symm hba, hat]
        simp [hat, hins]

private theorem pderiv_esymm_succ (a : Fin m) (n : ℕ) :
    MvPolynomial.pderiv a (MvPolynomial.esymm (Fin m) R (n + 1)) = esymmWithout R m a n := by
  unfold MvPolynomial.esymm esymmWithout
  rw [map_sum]
  have h1 : ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard (n + 1),
        MvPolynomial.pderiv a (∏ b ∈ s, (MvPolynomial.X b : MvPolynomial (Fin m) R)) =
      ∑ s ∈ ((Finset.univ : Finset (Fin m)).powersetCard (n + 1)).filter (a ∈ ·),
        ∏ b ∈ s.erase a, MvPolynomial.X b := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ ↦ pderiv_prod_X R m a s
  rw [h1]
  refine Finset.sum_bij (fun s _ ↦ s.erase a) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩, ?_⟩
    rw [Finset.card_erase_of_mem hs.2, hs.1.2]; omega
  · intro s₁ hs₁ s₂ hs₂ heq
    have ha₁ : a ∈ s₁ := (Finset.mem_filter.mp hs₁).2
    have ha₂ : a ∈ s₂ := (Finset.mem_filter.mp hs₂).2
    rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    have hat : a ∉ t := fun h ↦ (Finset.mem_erase.mp (ht.1 h)).1 rfl
    refine ⟨insert a t, ?_, Finset.erase_insert hat⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hat, ht.2]⟩

private theorem esymm_succ_eq_esymmWithout_add (a : Fin m) (n : ℕ) :
    MvPolynomial.esymm (Fin m) R (n + 1) =
      esymmWithout R m a (n + 1) + MvPolynomial.X a * esymmWithout R m a n := by
  unfold MvPolynomial.esymm esymmWithout
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)).powersetCard
    (n + 1)) (p := fun s ↦ a ∉ s)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hcard, ha⟩
      exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxa ↦ ha (hxa ▸ hx), Finset.mem_univ x⟩, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨hcard, fun ha ↦ (Finset.mem_erase.mp (hsub ha)).1 rfl⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun s _ ↦ s.erase a) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, not_not, Finset.mem_powersetCard] at hs
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩, ?_⟩
      rw [Finset.card_erase_of_mem hs.2, hs.1.2]; omega
    · intro s₁ hs₁ s₂ hs₂ heq
      have ha₁ : a ∈ s₁ := not_not.mp (Finset.mem_filter.mp hs₁).2
      have ha₂ : a ∈ s₂ := not_not.mp (Finset.mem_filter.mp hs₂).2
      rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hat : a ∉ t := fun h ↦ (Finset.mem_erase.mp (ht.1 h)).1 rfl
      refine ⟨insert a t, ?_, Finset.erase_insert hat⟩
      simp only [Finset.mem_filter, not_not, Finset.mem_powersetCard, Finset.mem_insert, true_or,
        and_true]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hat, ht.2]⟩
    · intro s hs
      have ha : a ∈ s := not_not.mp (Finset.mem_filter.mp hs).2
      exact (Finset.mul_prod_erase s (fun b ↦ (MvPolynomial.X b : MvPolynomial (Fin m) R)) ha).symm

private theorem esymmWithout_eq_sum (a : Fin m) (n : ℕ) :
    esymmWithout R m a n =
      ∑ t ∈ Finset.range (n + 1),
        (-MvPolynomial.X a) ^ t * MvPolynomial.esymm (Fin m) R (n - t) := by
  induction n with
  | zero => simp [esymmWithout]
  | succ n ih =>
    have hrec := esymm_succ_eq_esymmWithout_add R m a n
    have hsub : esymmWithout R m a (n + 1) =
        MvPolynomial.esymm (Fin m) R (n + 1) - MvPolynomial.X a * esymmWithout R m a n :=
      eq_sub_of_add_eq hrec.symm
    rw [hsub, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [pow_succ']; ring

/-- Exact Jacobian factorization `esymmJacobian = signedVandermonde * esymmUnitriangular`. -/
theorem esymmJacobian_eq_mul :
    esymmJacobian R m = signedVandermonde R m * esymmUnitriangular R m := by
  refine Matrix.ext fun a j ↦ ?_
  rw [esymmJacobian, Matrix.of_apply, pderiv_esymm_succ, esymmWithout_eq_sum, Matrix.mul_apply]
  have hfilter : ∑ t : Fin m, signedVandermonde R m a t * esymmUnitriangular R m t j =
      ∑ t ∈ Finset.univ.filter (· ≤ j),
        (-MvPolynomial.X a) ^ t.val * MvPolynomial.esymm (Fin m) R (j.val - t.val) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [signedVandermonde, Matrix.vandermonde_apply, esymmUnitriangular, Matrix.of_apply]
    split_ifs <;> ring
  rw [hfilter]
  symm
  refine Finset.sum_bij (s := Finset.univ.filter (· ≤ j)) (t := Finset.range (j.val + 1))
    (f := fun t : Fin m ↦
      (-MvPolynomial.X a : MvPolynomial (Fin m) R) ^ t.val *
        MvPolynomial.esymm (Fin m) R (j.val - t.val))
    (g := fun n : ℕ ↦
      (-MvPolynomial.X a : MvPolynomial (Fin m) R) ^ n * MvPolynomial.esymm (Fin m) R (j.val - n))
    (fun t _ ↦ t.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t ht
    rw [Finset.mem_filter] at ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2)
  · intro t₁ _ t₂ _ heq; exact Fin.ext heq
  · intro t ht
    have htle : t ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    refine ⟨⟨t, lt_of_le_of_lt htle j.isLt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact htle

theorem esymmUnitriangular_det_eq_one : (esymmUnitriangular R m).det = 1 := by
  have htri : (esymmUnitriangular R m).BlockTriangular id := fun i j hij ↦ by
    have hnot : ¬ i ≤ j := not_le_of_gt hij
    simp [esymmUnitriangular, hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [esymmUnitriangular]

theorem esymmUnitriangular_mem_symmetric (t j : Fin m) :
    esymmUnitriangular R m t j ∈ MvPolynomial.symmetricSubalgebra (Fin m) R := by
  simp only [esymmUnitriangular, Matrix.of_apply]
  split_ifs
  · exact MvPolynomial.esymm_isSymmetric (Fin m) R _
  · exact Subalgebra.zero_mem _

theorem esymmUnitriangular_adjugate_mem_symmetric (t j : Fin m) :
    (esymmUnitriangular R m).adjugate t j ∈ MvPolynomial.symmetricSubalgebra (Fin m) R := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.prod_mem _ fun k _ ↦ ?_)
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _
  · exact esymmUnitriangular_mem_symmetric R m _ _

theorem signedVandermonde_det_ne_zero [IsDomain R] : (signedVandermonde R m).det ≠ 0 := by
  rw [signedVandermonde, Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  have hev := congrArg (MvPolynomial.eval (Pi.single i (1 : R))) hij
  simp only [map_neg, MvPolynomial.eval_X, Pi.single_eq_same] at hev
  by_contra hne
  have h0 : (Pi.single i (1 : R) : Fin m → R) j = 0 := by simp [Ne.symm hne]
  rw [h0, neg_zero] at hev
  exact neg_ne_zero.mpr (one_ne_zero (α := R)) hev

theorem esymmJacobian_det_ne_zero [IsDomain R] : (esymmJacobian R m).det ≠ 0 := by
  rw [esymmJacobian_eq_mul, Matrix.det_mul, esymmUnitriangular_det_eq_one, mul_one]
  exact signedVandermonde_det_ne_zero R m

end JacobianFactorization

/-! ### 3. Vandermonde Divisibility, Block-Symmetric Lifts, and Alternant Expansions -/

section AlternantExpansion

variable {R : Type*} {m : ℕ} [CommRing R]

/-- Evaluation homomorphism identifying coordinate `j` with coordinate `i`: `X j ↦ X i`. -/
def evalPairEq (i j : Fin m) : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R :=
  MvPolynomial.aeval (Function.update MvPolynomial.X j (MvPolynomial.X i))

@[simp]
theorem evalPairEq_X (i j a : Fin m) :
    evalPairEq (R := R) i j (MvPolynomial.X a) =
      if a = j then MvPolynomial.X i else MvPolynomial.X a := by
  simp only [evalPairEq, MvPolynomial.aeval_X]
  by_cases h : a = j <;> simp [h]

/-! #### 3a. Pure Integral-Domain Divisibility by the Vandermonde Product `Δ_k` -/

private theorem X_sub_X_dvd_of_evalPairEq_zero {i j : Fin m} (hij : i ≠ j)
    {p : MvPolynomial (Fin m) R} (h0 : evalPairEq i j p = 0) :
    (MvPolynomial.X i - MvPolynomial.X j) ∣ p := by
  let S := {b : Fin m // b ≠ j}
  let e : Option S ≃ Fin m :=
    { toFun := fun o ↦ o.elim j Subtype.val
      invFun := fun b ↦ if h : b = j then none else some ⟨b, h⟩
      left_inv := fun o ↦ by cases o with | none => simp | some s => simp [s.2]
      right_inv := fun b ↦ by by_cases h : b = j <;> simp [h] }
  let φ : MvPolynomial (Fin m) R ≃ₐ[R] Polynomial (MvPolynomial S R) :=
    (MvPolynomial.renameEquiv R e.symm).trans (MvPolynomial.optionEquivLeft R S)
  let c : MvPolynomial S R := MvPolynomial.X ⟨i, hij⟩
  have hφ_j : φ (MvPolynomial.X j) = Polynomial.X := by
    simp [φ, e, MvPolynomial.optionEquivLeft_X_none]
  have hφ_i : φ (MvPolynomial.X i) = Polynomial.C c := by
    have he : e.symm i = some ⟨i, hij⟩ := by simp [e, hij]
    simp [φ, he, c, MvPolynomial.optionEquivLeft_X_some]
  have heval_comm : ∀ q : MvPolynomial (Fin m) R,
      MvPolynomial.rename Subtype.val (Polynomial.eval c (φ q)) = evalPairEq i j q := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C r => simp [φ, evalPairEq]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q b hq =>
      rw [map_mul, map_mul, Polynomial.eval_mul, map_mul, hq]
      congr 1
      by_cases hbj : b = j
      · subst hbj; simp [hφ_j, c, evalPairEq]
      · have he : e.symm b = some ⟨b, hbj⟩ := by simp [e, hbj]
        simp [φ, he, MvPolynomial.optionEquivLeft_X_some, evalPairEq,
          Function.update_of_ne hbj]
  have hroot : Polynomial.IsRoot (φ p) c := by
    rw [Polynomial.IsRoot.def]
    have hren : MvPolynomial.rename (R := R) (Subtype.val : S → Fin m) (Polynomial.eval c (φ p)) =
        0 := (heval_comm p).trans h0
    have hinj : Function.Injective (MvPolynomial.rename (R := R) (Subtype.val : S → Fin m)) :=
      MvPolynomial.rename_injective _ Subtype.val_injective
    exact hinj (hren.trans (map_zero _).symm)
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨-(φ.symm q), ?_⟩
  apply φ.injective
  rw [map_mul, map_neg, AlgEquiv.apply_symm_apply, map_sub, hφ_i, hφ_j, hq]
  ring

theorem prod_X_sub_X_dvd_of_evalPairEq_zero [IsDomain R]
    (P : Finset (Fin m × Fin m)) (hP : ∀ e ∈ P, e.1 < e.2) {p : MvPolynomial (Fin m) R}
    (h0 : ∀ e ∈ P, evalPairEq e.1 e.2 p = 0) :
    (∏ e ∈ P, (MvPolynomial.X e.1 - MvPolynomial.X e.2)) ∣ p := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert e P' he ih =>
    have hP' : ∀ x ∈ P', x.1 < x.2 := fun x hx ↦ hP x (Finset.mem_insert_of_mem hx)
    have h0' : ∀ x ∈ P', evalPairEq x.1 x.2 p = 0 := fun x hx ↦ h0 x (Finset.mem_insert_of_mem hx)
    obtain ⟨q, hq⟩ := ih hP' h0'
    have he_lt : e.1 < e.2 := hP e (Finset.mem_insert_self e P')
    have hev : evalPairEq e.1 e.2 (∏ x ∈ P', (MvPolynomial.X x.1 - MvPolynomial.X x.2)) *
        evalPairEq e.1 e.2 q = 0 := by
      rw [← map_mul, ← hq]; exact h0 e (Finset.mem_insert_self e P')
    have hprod_ne :
        evalPairEq e.1 e.2
          (∏ x ∈ P', (MvPolynomial.X x.1 - MvPolynomial.X x.2 : MvPolynomial (Fin m) R)) ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff]
      intro x hx
      have hxlt : x.1 < x.2 := hP' x hx
      have hxne : x ≠ e := fun h ↦ he (h ▸ hx)
      let u : Fin m → Fin m := Function.update id e.2 e.1
      have huv : evalPairEq e.1 e.2
            (MvPolynomial.X x.1 - MvPolynomial.X x.2 : MvPolynomial (Fin m) R) =
          MvPolynomial.X (u x.1) - MvPolynomial.X (u x.2) := by
        simp only [map_sub, evalPairEq, MvPolynomial.aeval_X, u]
        congr 1
        · by_cases h : x.1 = e.2 <;> simp [h]
        · by_cases h : x.2 = e.2 <;> simp [h]
      rw [huv]
      have hu_ne : u x.1 ≠ u x.2 := by
        intro hequ
        have hcase : ∀ a b : Fin m, a < b → u a = u b → a = e.1 ∧ b = e.2 := fun a b hab huab ↦ by
          by_cases ha : a = e.2
          · subst ha
            have hbne : b ≠ e.2 := ne_of_gt hab
            simp only [u, Function.update_self, Function.update_of_ne hbne, id_eq] at huab
            have hlt : e.1 < b := lt_trans he_lt hab
            exact False.elim (lt_irrefl b (huab ▸ hlt))
          · by_cases hb : b = e.2
            · subst hb
              simp only [u, Function.update_of_ne ha, Function.update_self, id_eq] at huab
              exact ⟨huab, rfl⟩
            · simp only [u, Function.update_of_ne ha, Function.update_of_ne hb, id_eq] at huab
              exact False.elim (ne_of_lt hab huab)
        have ⟨h1, h2⟩ := hcase x.1 x.2 hxlt hequ
        exact hxne (Prod.ext h1 h2)
      intro hz
      have h1 := congrArg (MvPolynomial.eval (Pi.single (u x.1) (1 : R))) hz
      simp [Pi.single_eq_of_ne hu_ne.symm] at h1
    have hq0 : evalPairEq e.1 e.2 q = 0 := (mul_eq_zero.mp hev).resolve_left hprod_ne
    obtain ⟨r, hr⟩ := X_sub_X_dvd_of_evalPairEq_zero (ne_of_lt he_lt) hq0
    refine ⟨r, ?_⟩
    rw [Finset.prod_insert he, hq, hr]; ring

/-! #### 3b. Block-Symmetric Lift into `MvPolynomial (Fin k) (symmetricSubalgebra (Fin m) R)` -/

/-- Initial `k`-element subset `{a : Fin m | a.val < k}`. -/
def initSub (k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun a : Fin m ↦ a.val < k

@[simp]
theorem mem_initSub_iff {k : ℕ} {a : Fin m} : a ∈ initSub (m := m) k ↔ a.val < k := by
  simp [initSub]

theorem card_initSub {k : ℕ} (hk : k ≤ m) : (initSub (m := m) k).card = k := by
  have hbij : (initSub (m := m) k).card = (Finset.univ : Finset (Fin k)).card :=
    Finset.card_bij (fun a ha ↦ ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun b _ ↦ ⟨⟨b.val, lt_of_lt_of_le b.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
  rw [hbij, Finset.card_fin]

/-- Equivalence splitting `Fin m` into the initial block `Fin k` and tail block `Fin (m - k)`. -/
def splitFinEquiv {k : ℕ} (hk : k ≤ m) : Fin k ⊕ Fin (m - k) ≃ Fin m where
  toFun s := s.elim (fun a ↦ ⟨a.val, lt_of_lt_of_le a.isLt hk⟩)
    (fun b ↦ ⟨k + b.val, by omega⟩)
  invFun x := if h : x.val < k then Sum.inl ⟨x.val, h⟩ else Sum.inr ⟨x.val - k, by omega⟩
  left_inv s := by
    cases s with
    | inl a => simp [a.isLt]
    | inr b =>
      have hnot : ¬ k + b.val < k := by omega
      simp [hnot]
  right_inv x := by
    by_cases h : x.val < k
    · simp [h]
    · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega

@[simp]
theorem splitFinEquiv_inl {k : ℕ} (hk : k ≤ m) (a : Fin k) :
    splitFinEquiv hk (Sum.inl a) = ⟨a.val, lt_of_lt_of_le a.isLt hk⟩ := by rfl

@[simp]
theorem splitFinEquiv_inr {k : ℕ} (hk : k ≤ m) (b : Fin (m - k)) :
    splitFinEquiv hk (Sum.inr b) = ⟨k + b.val, by omega⟩ := by rfl

theorem splitFinEquiv_symm_of_lt {k : ℕ} (hk : k ≤ m) {x : Fin m} (hx : x.val < k) :
    (splitFinEquiv hk).symm x = Sum.inl ⟨x.val, hx⟩ := by
  simp [splitFinEquiv, hx]

theorem splitFinEquiv_symm_of_ge {k : ℕ} (hk : k ≤ m) {x : Fin m} (hx : ¬ x.val < k) :
    (splitFinEquiv hk).symm x = Sum.inr ⟨x.val - k, by omega⟩ := by
  simp [splitFinEquiv, hx]

/-- Evaluation homomorphism `MvPolynomial (Fin k) (symmetricSubalgebra (Fin m) R) →ₐ[R]
MvPolynomial (Fin m) R` sending `X a` to `X ⟨a, _⟩` and coefficients to their ambient values. -/
def liftLeftHom {k : ℕ} (hk : k ≤ m) :
    MvPolynomial (Fin k) (MvPolynomial.symmetricSubalgebra (Fin m) R) →ₐ[R]
      MvPolynomial (Fin m) R :=
  { MvPolynomial.eval₂Hom (MvPolynomial.symmetricSubalgebra (Fin m) R).val.toRingHom
      (fun a : Fin k ↦ MvPolynomial.X ⟨a.val, lt_of_lt_of_le a.isLt hk⟩) with
    commutes' := fun r ↦ by
      change MvPolynomial.eval₂ (MvPolynomial.symmetricSubalgebra (Fin m) R).val.toRingHom _
        (MvPolynomial.C (algebraMap R _ r)) = MvPolynomial.C r
      simp [MvPolynomial.eval₂_C] }

theorem liftLeftHom_apply {k : ℕ} (hk : k ≤ m)
    (q : MvPolynomial (Fin k) (MvPolynomial.symmetricSubalgebra (Fin m) R)) :
    liftLeftHom hk q =
      MvPolynomial.eval₂ (MvPolynomial.symmetricSubalgebra (Fin m) R).val.toRingHom
        (fun a : Fin k ↦ MvPolynomial.X ⟨a.val, lt_of_lt_of_le a.isLt hk⟩) q := by rfl

@[simp]
theorem liftLeftHom_C {k : ℕ} (hk : k ≤ m)
    (s : MvPolynomial.symmetricSubalgebra (Fin m) R) :
    liftLeftHom hk (MvPolynomial.C s) = (s : MvPolynomial (Fin m) R) := by
  rw [liftLeftHom_apply, MvPolynomial.eval₂_C]; rfl

@[simp]
theorem liftLeftHom_X {k : ℕ} (hk : k ≤ m) (a : Fin k) :
    liftLeftHom (R := R) hk (MvPolynomial.X a) =
      MvPolynomial.X ⟨a.val, lt_of_lt_of_le a.isLt hk⟩ := by
  rw [liftLeftHom_apply, MvPolynomial.eval₂_X]

private theorem liftLeftHom_rename_comm {k : ℕ} (hk : k ≤ m) (τ : Equiv.Perm (Fin k))
    (q : MvPolynomial (Fin k) (MvPolynomial.symmetricSubalgebra (Fin m) R)) :
    MvPolynomial.rename ((splitFinEquiv hk).permCongr (Equiv.Perm.sumCongr τ 1))
        (liftLeftHom hk q) =
      liftLeftHom hk (MvPolynomial.rename τ q) := by
  induction q using MvPolynomial.induction_on with
  | C s =>
    simp only [liftLeftHom_apply, MvPolynomial.eval₂_C, MvPolynomial.rename_C]
    exact s.2 _
  | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X q a hq =>
    rw [map_mul, map_mul, map_mul, hq, map_mul]
    congr 1
    simp only [liftLeftHom_apply, MvPolynomial.eval₂_X, MvPolynomial.rename_X]
    have hact : ((splitFinEquiv hk).permCongr (Equiv.Perm.sumCongr τ 1))
        ⟨a.val, lt_of_lt_of_le a.isLt hk⟩ = ⟨(τ a).val, lt_of_lt_of_le (τ a).isLt hk⟩ := by
      simp [Equiv.permCongr_apply, splitFinEquiv, a.isLt]
    rw [hact]

private theorem exists_esymmTail_symm_lift {k : ℕ} (hk : k ≤ m) (n : ℕ) :
    ∃ q : MvPolynomial (Fin k) (MvPolynomial.symmetricSubalgebra (Fin m) R),
      q.IsSymmetric ∧
      liftLeftHom hk q =
        MvPolynomial.rename (fun b : Fin (m - k) ↦ splitFinEquiv hk (Sum.inr b))
          (MvPolynomial.esymm (Fin (m - k)) R n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let S := MvPolynomial.symmetricSubalgebra (Fin m) R
    have hsplit : MvPolynomial.esymm (Fin m) R n =
        ∑ j ∈ Finset.range (n + 1),
          MvPolynomial.rename (fun a : Fin k ↦ splitFinEquiv hk (Sum.inl a))
            (MvPolynomial.esymm (Fin k) R j) *
          MvPolynomial.rename (fun b : Fin (m - k) ↦ splitFinEquiv hk (Sum.inr b))
            (MvPolynomial.esymm (Fin (m - k)) R (n - j)) := by
      have h1 : MvPolynomial.esymm (Fin m) R n =
          MvPolynomial.rename (splitFinEquiv hk) (MvPolynomial.esymm (Fin k ⊕ Fin (m - k)) R n) :=
        (MvPolynomial.rename_esymm (Fin k ⊕ Fin (m - k)) R n (splitFinEquiv hk)).symm
      rw [h1]
      have hpoly : ∀ (α : Type) [Fintype α],
          ∀ d : ℕ, MvPolynomial.esymm α R d =
            AlgebraicTopology.chernClass (fun i : α ↦ (MvPolynomial.X i : MvPolynomial α R)) d :=
        fun α _ d ↦ (AlgebraicTopology.chernClass_eq_sum_powersetCard _ d).symm
      rw [hpoly (Fin k ⊕ Fin (m - k)) n,
        show (fun i : Fin k ⊕ Fin (m - k) ↦
            (MvPolynomial.X i : MvPolynomial (Fin k ⊕ Fin (m - k)) R)) =
          Sum.elim (fun a ↦ MvPolynomial.X (Sum.inl a)) (fun b ↦ MvPolynomial.X (Sum.inr b)) by
            funext x; cases x <;> rfl,
        AlgebraicTopology.chernClass_sumElim, map_sum]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l ↦
        MvPolynomial.rename (splitFinEquiv hk)
          (AlgebraicTopology.chernClass (fun a : Fin k ↦
              (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin k ⊕ Fin (m - k)) R)) j *
           AlgebraicTopology.chernClass (fun b : Fin (m - k) ↦
              (MvPolynomial.X (Sum.inr b) : MvPolynomial (Fin k ⊕ Fin (m - k)) R)) l))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]
      congr 1
      · rw [AlgebraicTopology.chernClass_eq_sum_powersetCard, MvPolynomial.esymm, map_sum, map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by simp [map_prod]
      · rw [AlgebraicTopology.chernClass_eq_sum_powersetCard, MvPolynomial.esymm, map_sum, map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by simp [map_prod]
    cases n with
    | zero =>
      refine ⟨1, MvPolynomial.IsSymmetric.one, by simp [liftLeftHom_apply]⟩
    | succ n =>
      choose prev hprev_sym hprev_eq using fun j (hj : j < n + 1) ↦ ih j hj
      let q : MvPolynomial (Fin k) S :=
        MvPolynomial.C ⟨MvPolynomial.esymm (Fin m) R (n + 1),
          MvPolynomial.esymm_isSymmetric (Fin m) R (n + 1)⟩ -
        ∑ j ∈ Finset.range (n + 1),
          MvPolynomial.esymm (Fin k) S (j + 1) * prev (n - j) (by omega)
      refine ⟨q, ?_, ?_⟩
      · intro τ
        simp only [q, map_sub, MvPolynomial.rename_C, map_sum, map_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [MvPolynomial.esymm_isSymmetric (Fin k) S (j + 1) τ, hprev_sym (n - j) (by omega) τ]
      · simp only [q, map_sub, liftLeftHom_apply, MvPolynomial.eval₂_C, map_sum, map_mul]
        change MvPolynomial.esymm (Fin m) R (n + 1) - _ = _
        rw [hsplit, Finset.sum_range_succ']
        simp only [MvPolynomial.esymm_zero, map_one, one_mul, Nat.sub_zero,
          Nat.succ_sub_succ_eq_sub]
        have hsum_eq : ∑ j ∈ Finset.range (n + 1),
            MvPolynomial.rename (fun a : Fin k ↦ splitFinEquiv hk (Sum.inl a))
              (MvPolynomial.esymm (Fin k) R (j + 1)) *
            MvPolynomial.rename (fun b : Fin (m - k) ↦ splitFinEquiv hk (Sum.inr b))
              (MvPolynomial.esymm (Fin (m - k)) R (n - j)) =
            ∑ j ∈ Finset.range (n + 1),
              MvPolynomial.eval₂ S.val.toRingHom
                (fun a : Fin k ↦ MvPolynomial.X ⟨a.val, lt_of_lt_of_le a.isLt hk⟩)
                (MvPolynomial.esymm (Fin k) S (j + 1)) *
              MvPolynomial.eval₂ S.val.toRingHom
                (fun a : Fin k ↦ MvPolynomial.X ⟨a.val, lt_of_lt_of_le a.isLt hk⟩)
                (prev (n - j) (by omega)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          · simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.rename_X,
              MvPolynomial.eval₂_sum, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_X]
            rfl
          · exact (hprev_eq (n - j) (by omega)).symm
        rw [hsum_eq, add_sub_cancel_left]

theorem exists_symm_lift_of_block_symm {k : ℕ} (hk : k ≤ m)
    {g : MvPolynomial (Fin m) R}
    (hL : ∀ τ : Equiv.Perm (Fin k),
      MvPolynomial.rename ((splitFinEquiv hk).permCongr (Equiv.Perm.sumCongr τ 1)) g = g)
    (hR : ∀ ρ : Equiv.Perm (Fin (m - k)),
      MvPolynomial.rename ((splitFinEquiv hk).permCongr (Equiv.Perm.sumCongr 1 ρ)) g = g) :
    ∃ gtilde : MvPolynomial (Fin k) (MvPolynomial.symmetricSubalgebra (Fin m) R),
      gtilde.IsSymmetric ∧ liftLeftHom hk gtilde = g := by
  let S := MvPolynomial.symmetricSubalgebra (Fin m) R
  let eSum : MvPolynomial (Fin m) R ≃ₐ[R] MvPolynomial (Fin (m - k)) (MvPolynomial (Fin k) R) :=
    ((MvPolynomial.renameEquiv R (splitFinEquiv hk).symm).trans
      (MvPolynomial.renameEquiv R (Equiv.sumComm (Fin k) (Fin (m - k))))).trans
      (MvPolynomial.sumAlgEquiv R (Fin (m - k)) (Fin k))
  have heSum_C : ∀ r : R, eSum (MvPolynomial.C r) = MvPolynomial.C (MvPolynomial.C r) := fun r ↦ by
    simp only [eSum, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
      MvPolynomial.sumAlgEquiv_C_inl]
  have heSum_inl : ∀ a : Fin k,
      eSum (MvPolynomial.X (splitFinEquiv hk (Sum.inl a))) = MvPolynomial.C (MvPolynomial.X a) :=
    fun a ↦ by
      simp only [eSum, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
        Equiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_inl, MvPolynomial.sumAlgEquiv_X_inr]
  have heSum_inr : ∀ b : Fin (m - k),
      eSum (MvPolynomial.X (splitFinEquiv hk (Sum.inr b))) = MvPolynomial.X b := fun b ↦ by
    simp only [eSum, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_inr, MvPolynomial.sumAlgEquiv_X_inl]
  have hg_sym : (eSum g).IsSymmetric := fun ρ ↦ by
    have hcomm : ∀ p : MvPolynomial (Fin m) R,
        MvPolynomial.rename ρ (eSum p) =
          eSum (MvPolynomial.rename ((splitFinEquiv hk).permCongr (Equiv.Perm.sumCongr 1 ρ)) p) :=
      fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C r => simp only [MvPolynomial.rename_C, heSum_C]
        | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X p x hp =>
          simp only [map_mul, hp]
          congr 1
          obtain ⟨s, rfl⟩ := (splitFinEquiv hk).surjective x
          cases s with
          | inl a =>
            rw [MvPolynomial.rename_X, Equiv.permCongr_apply, Equiv.symm_apply_apply,
              Equiv.Perm.sumCongr_apply, Sum.map_inl, Equiv.Perm.coe_one, id_eq, heSum_inl,
              MvPolynomial.rename_C]
          | inr b =>
            rw [MvPolynomial.rename_X, Equiv.permCongr_apply, Equiv.symm_apply_apply,
              Equiv.Perm.sumCongr_apply, Sum.map_inr, heSum_inr, heSum_inr, MvPolynomial.rename_X]
    rw [hcomm, hR ρ]
  let P : MvPolynomial (Fin (m - k)) (MvPolynomial (Fin k) R) :=
    (MvPolynomial.esymmAlgEquiv (Fin (m - k)) (MvPolynomial (Fin k) R)
      (Fintype.card_fin (m - k))).symm ⟨eSum g, hg_sym⟩
  have hP_eval :
      MvPolynomial.esymmAlgHom (Fin (m - k)) (MvPolynomial (Fin k) R) (m - k) P =
        ⟨eSum g, hg_sym⟩ :=
    (MvPolynomial.esymmAlgEquiv (Fin (m - k)) (MvPolynomial (Fin k) R)
      (Fintype.card_fin (m - k))).apply_symm_apply _
  have hP_coeff_sym : ∀ d : Fin (m - k) →₀ ℕ, (P.coeff d).IsSymmetric := fun d τ ↦ by
    let φ : MvPolynomial (Fin k) R →+* MvPolynomial (Fin k) R :=
      (MvPolynomial.rename (R := R) τ).toRingHom
    have hmap_eSum : ∀ p : MvPolynomial (Fin m) R,
        MvPolynomial.map φ (eSum p) =
          eSum (MvPolynomial.rename ((splitFinEquiv hk).permCongr (Equiv.Perm.sumCongr τ 1)) p) :=
      fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C r =>
          simp only [MvPolynomial.rename_C, heSum_C, MvPolynomial.map_C, φ,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X p x hp =>
          simp only [map_mul, hp]
          congr 1
          obtain ⟨s, rfl⟩ := (splitFinEquiv hk).surjective x
          cases s with
          | inl a =>
            rw [MvPolynomial.rename_X, Equiv.permCongr_apply, Equiv.symm_apply_apply,
              Equiv.Perm.sumCongr_apply, Sum.map_inl, heSum_inl, heSum_inl, MvPolynomial.map_C]
            simp [φ]
          | inr b =>
            rw [MvPolynomial.rename_X, Equiv.permCongr_apply, Equiv.symm_apply_apply,
              Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.coe_one, id_eq, heSum_inr,
              MvPolynomial.map_X]
    have hmap_esymm : (MvPolynomial.esymmAlgHom (Fin (m - k)) (MvPolynomial (Fin k) R) (m - k)
          (MvPolynomial.map φ P) : MvPolynomial (Fin (m - k)) (MvPolynomial (Fin k) R)) =
          eSum g := by
      have hcomm_es : ∀ Q : MvPolynomial (Fin (m - k)) (MvPolynomial (Fin k) R),
          (MvPolynomial.esymmAlgHom (Fin (m - k)) (MvPolynomial (Fin k) R) (m - k)
              (MvPolynomial.map φ Q) : MvPolynomial (Fin (m - k)) (MvPolynomial (Fin k) R)) =
          MvPolynomial.map φ
            (MvPolynomial.esymmAlgHom (Fin (m - k)) (MvPolynomial (Fin k) R) (m - k) Q) :=
        fun Q ↦ by
          induction Q using MvPolynomial.induction_on with
          | C a => simp [MvPolynomial.esymmAlgHom]
          | add Q₁ Q₂ h₁ h₂ =>
            rw [map_add, map_add, Subalgebra.coe_add, h₁, h₂, map_add, Subalgebra.coe_add, map_add]
          | mul_X Q b hQ =>
            rw [map_mul, map_mul, Subalgebra.coe_mul, hQ, MvPolynomial.map_X, map_mul,
              Subalgebra.coe_mul, map_mul]
            congr 1
            simp [MvPolynomial.esymmAlgHom, MvPolynomial.map_esymm]
      rw [hcomm_es, hP_eval, hmap_eSum, hL τ]
    have hP_eq : MvPolynomial.map φ P = P :=
      MvPolynomial.esymmAlgHom_injective (MvPolynomial (Fin k) R)
        (le_of_eq (Fintype.card_fin (m - k)).symm)
        (Subtype.ext (hmap_esymm.trans (congrArg Subtype.val hP_eval).symm))
    have hc := congrArg (fun Q ↦ Q.coeff d) hP_eq
    simpa [MvPolynomial.coeff_map, φ] using hc
  choose qTail hqTail_sym hqTail_eq using fun b : Fin (m - k) ↦
    exists_esymmTail_symm_lift (R := R) hk (b.val + 1)
  let coefLift : MvPolynomial (Fin k) R →+* MvPolynomial (Fin k) S :=
    MvPolynomial.map (algebraMap R S)
  let gtilde : MvPolynomial (Fin k) S :=
    MvPolynomial.eval₂ coefLift qTail P
  refine ⟨gtilde, ?_, ?_⟩
  · intro τ
    change MvPolynomial.rename τ (MvPolynomial.eval₂ coefLift qTail P) =
      MvPolynomial.eval₂ coefLift qTail P
    have hP_eq_sum : P = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) := P.as_sum
    rw [hP_eq_sum, MvPolynomial.eval₂_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.eval₂_monomial, map_mul, map_finsuppProd]
    congr 1
    · have hcomm : MvPolynomial.rename τ (coefLift (P.coeff d)) =
          coefLift (MvPolynomial.rename τ (P.coeff d)) := by
        induction (P.coeff d) using MvPolynomial.induction_on with
        | C r => simp only [coefLift, MvPolynomial.map_C, MvPolynomial.rename_C]
        | add a₁ a₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X a i ha =>
          simp only [map_mul, ha, coefLift, MvPolynomial.map_X, MvPolynomial.rename_X]
      rw [hcomm, hP_coeff_sym d τ]
    · refine Finset.prod_congr rfl fun b _ ↦ ?_
      dsimp only
      rw [map_pow, hqTail_sym b τ]
  · have heSum_inv : ∀ Q : MvPolynomial (Fin (m - k)) (MvPolynomial (Fin k) R),
        liftLeftHom hk (MvPolynomial.eval₂ coefLift qTail Q) =
          eSum.symm (MvPolynomial.esymmAlgHom (Fin (m - k)) (MvPolynomial (Fin k) R) (m - k) Q) :=
      fun Q ↦ by
        induction Q using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.eval₂_C]
          have he_C : ((MvPolynomial.esymmAlgHom (Fin (m - k)) (MvPolynomial (Fin k) R) (m - k)
              (MvPolynomial.C a) :
              MvPolynomial.symmetricSubalgebra (Fin (m - k)) (MvPolynomial (Fin k) R)) :
              MvPolynomial (Fin (m - k)) (MvPolynomial (Fin k) R)) = MvPolynomial.C a := by
            simp [MvPolynomial.esymmAlgHom]
          rw [he_C]
          clear he_C
          apply eSum.injective
          rw [AlgEquiv.apply_symm_apply]
          induction a using MvPolynomial.induction_on with
          | C r =>
            rw [show coefLift (MvPolynomial.C r) = MvPolynomial.C (algebraMap R S r) from
              MvPolynomial.map_C _ r]
            rw [liftLeftHom_apply, MvPolynomial.eval₂_C]
            change eSum (MvPolynomial.C r) = MvPolynomial.C (MvPolynomial.C r)
            exact heSum_C r
          | add a₁ a₂ h₁ h₂ =>
            simp only [map_add, h₁, h₂]
          | mul_X a i ha =>
            simp only [map_mul, ha]
            congr 1
            have hXi : liftLeftHom hk (coefLift (MvPolynomial.X i)) =
                MvPolynomial.X (splitFinEquiv hk (Sum.inl i)) := by
              rw [show coefLift (MvPolynomial.X i) = MvPolynomial.X i from MvPolynomial.map_X _ i,
                liftLeftHom_apply, MvPolynomial.eval₂_X]
              rfl
            rw [hXi, heSum_inl]
        | add Q₁ Q₂ h₁ h₂ =>
          rw [MvPolynomial.eval₂_add, map_add, h₁, h₂, map_add, Subalgebra.coe_add, map_add]
        | mul_X Q b hQ =>
          rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, hQ, map_mul,
            Subalgebra.coe_mul, map_mul]
          congr 1
          rw [hqTail_eq b]
          apply eSum.injective
          rw [AlgEquiv.apply_symm_apply]
          simp only [MvPolynomial.esymmAlgHom, MvPolynomial.aeval_X, MvPolynomial.esymm, map_sum,
            map_prod, MvPolynomial.rename_X]
          refine Finset.sum_congr rfl fun t _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
          exact heSum_inr i
    rw [heSum_inv P, hP_eval, AlgEquiv.symm_apply_apply]

/-! #### 3c. Characteristic-Free Expansion of `Δ̃_k · g̃` into Alternant Determinants -/

/-- Ordered pairs `(i, j) ∈ Fin k × Fin k` with `i < j`. -/
def strictPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2

@[simp]
theorem mem_strictPairs_iff {k : ℕ} {p : Fin k × Fin k} : p ∈ strictPairs k ↔ p.1 < p.2 := by
  simp [strictPairs]

/-- The Vandermonde polynomial `∏_{i < j} (X_i - X_j)` in `MvPolynomial (Fin k) S`. -/
def vandermondePoly (S : Type*) [CommRing S] (k : ℕ) : MvPolynomial (Fin k) S :=
  ∏ e ∈ strictPairs k, (MvPolynomial.X e.1 - MvPolynomial.X e.2)

theorem vandermondePoly_def (S : Type*) [CommRing S] (k : ℕ) :
    vandermondePoly S k = ∏ e ∈ strictPairs k, (MvPolynomial.X e.1 - MvPolynomial.X e.2) := by rfl

private theorem rename_swap_vandermondePoly {S : Type*} [CommRing S] {k : ℕ}
    {a b : Fin k} (hab : a < b) :
    ∃ Q : MvPolynomial (Fin k) S,
      MvPolynomial.rename (Equiv.swap a b) Q = Q ∧
      vandermondePoly S k = (MvPolynomial.X a - MvPolynomial.X b) * Q := by
  let P' := (strictPairs k).erase (a, b)
  refine ⟨∏ e ∈ P', (MvPolynomial.X e.1 - MvPolynomial.X e.2), ?_, ?_⟩
  · let σ := Equiv.swap a b
    let mid : Finset (Fin k) := Finset.univ.filter fun c ↦ a < c ∧ c < b
    let rest : Finset (Fin k × Fin k) :=
      P'.filter fun e ↦ ¬ (e.1 = a ∧ e.2 ∈ mid) ∧ ¬ (e.1 ∈ mid ∧ e.2 = b)
    have hP'_eq : P' = rest ∪ (mid.image fun c ↦ (a, c)) ∪ (mid.image fun c ↦ (c, b)) := by
      ext ⟨u, v⟩
      simp only [P', strictPairs, rest, mid, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        by_cases h1 : u = a ∧ a < v ∧ v < b
        · left; right; exact ⟨v, ⟨h1.2.1, h1.2.2⟩, h1.1.symm, rfl⟩
        · by_cases h2 : (a < u ∧ u < b) ∧ v = b
          · right; exact ⟨u, ⟨h2.1.1, h2.1.2⟩, rfl, h2.2.symm⟩
          · left; left; exact ⟨h, h1, h2⟩
      · rintro ((⟨h, _, _⟩ | ⟨c, ⟨hac, hcb⟩, rfl, rfl⟩) | ⟨c, ⟨hac, hcb⟩, rfl, rfl⟩)
        · exact h
        · exact ⟨fun h ↦ ne_of_lt hcb (congrArg Prod.snd h), hac⟩
        · exact ⟨fun h ↦ ne_of_gt hac (congrArg Prod.fst h), hcb⟩
    have hd1 : Disjoint rest (mid.image fun c ↦ (a, c)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he2 with ⟨c, hc, rfl⟩
      exact (Finset.mem_filter.mp he1).2.1 ⟨rfl, hc⟩
    have hd2 : Disjoint (rest ∪ mid.image fun c ↦ (a, c)) (mid.image fun c ↦ (c, b)) := by
      rw [Finset.disjoint_union_left]
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he2 with ⟨c, hc, rfl⟩
        exact (Finset.mem_filter.mp he1).2.2 ⟨hc, rfl⟩
      · rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨c₁, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨c₂, hc₂, heq⟩
        exact ne_of_gt (Finset.mem_filter.mp hc₂).2.1 (congrArg Prod.fst heq)
    rw [hP'_eq, Finset.prod_union hd2, Finset.prod_union hd1, map_mul, map_mul]
    have hrest_mem : ∀ e ∈ rest, (σ e.1, σ e.2) ∈ rest := by
      intro ⟨u, v⟩ h
      simp only [rest, P', strictPairs, mid, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_product, Finset.mem_univ, true_and] at h ⊢
      rcases h with ⟨⟨hne, huv⟩, hn1, hn2⟩
      have hlt : σ u < σ v := by
        by_cases hua : u = a
        · rw [hua] at huv hne hn1 ⊢
          have hvne : v ≠ b := fun hvb ↦ hne (Prod.ext rfl hvb)
          have hbv : b < v := lt_of_le_of_ne (not_lt.mp fun hlt ↦ hn1 ⟨rfl, huv, hlt⟩) hvne.symm
          simpa [σ, Equiv.swap_apply_of_ne_of_ne (ne_of_gt huv) hvne] using hbv
        · by_cases hub : u = b
          · rw [hub] at huv ⊢
            have hva : v ≠ a := ne_of_gt (lt_trans hab huv)
            have hvb : v ≠ b := ne_of_gt huv
            simpa [σ, Equiv.swap_apply_of_ne_of_ne hva hvb] using lt_trans hab huv
          · by_cases hva : v = a
            · rw [hva] at huv ⊢
              simpa [σ, Equiv.swap_apply_of_ne_of_ne hua hub] using lt_trans huv hab
            · by_cases hvb : v = b
              · rw [hvb] at huv hn2 ⊢
                have hua' : u < a := lt_of_le_of_ne (not_lt.mp fun hlt ↦ hn2 ⟨⟨hlt, huv⟩, rfl⟩)
                  hua
                simpa [σ, Equiv.swap_apply_of_ne_of_ne hua hub] using hua'
              · simpa [σ, Equiv.swap_apply_of_ne_of_ne hua hub,
                  Equiv.swap_apply_of_ne_of_ne hva hvb] using huv
      refine ⟨⟨?_, hlt⟩, ?_, ?_⟩
      · intro heq
        have hu : u = b := by simpa [σ] using congrArg (fun p ↦ σ p.1) heq
        have hv : v = a := by simpa [σ] using congrArg (fun p ↦ σ p.2) heq
        exact not_lt_of_gt hab (hu ▸ hv ▸ huv)
      · rintro ⟨h1, _, h3⟩
        have hub : u = b := by simpa [σ] using congrArg σ h1
        rw [hub] at huv
        have hvb : v ≠ b := ne_of_gt huv
        have hva : v ≠ a := ne_of_gt (lt_trans hab huv)
        rw [Equiv.swap_apply_of_ne_of_ne hva hvb] at h3
        exact not_lt_of_gt huv h3
      · rintro ⟨⟨h1, _⟩, h3⟩
        have hva : v = a := by simpa [σ] using congrArg σ h3
        rw [hva] at huv
        have hua : u ≠ a := ne_of_lt huv
        have hub : u ≠ b := ne_of_lt (lt_trans huv hab)
        rw [Equiv.swap_apply_of_ne_of_ne hua hub] at h1
        exact not_lt_of_gt huv h1
    have hrest : MvPolynomial.rename σ
          (∏ e ∈ rest, (MvPolynomial.X e.1 - MvPolynomial.X e.2 : MvPolynomial (Fin k) S)) =
        ∏ e ∈ rest, (MvPolynomial.X e.1 - MvPolynomial.X e.2 : MvPolynomial (Fin k) S) := by
      rw [map_prod]
      refine Finset.prod_bij (fun e _ ↦ (σ e.1, σ e.2)) hrest_mem ?_ ?_ (fun e _ ↦ by simp)
      · intro e₁ _ e₂ _ heq
        exact Prod.ext (σ.injective (congrArg Prod.fst heq)) (σ.injective (congrArg Prod.snd heq))
      · intro e he
        exact ⟨(σ e.1, σ e.2), hrest_mem e he, by simp [σ]⟩
    rw [mul_assoc, mul_assoc, hrest]
    congr 1
    rw [Finset.prod_image (fun _ _ _ _ h ↦ congrArg Prod.snd h),
      Finset.prod_image (fun _ _ _ _ h ↦ congrArg Prod.fst h),
      map_prod, map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    have hca : c ≠ a := ne_of_gt (Finset.mem_filter.mp hc).2.1
    have hcb : c ≠ b := ne_of_lt (Finset.mem_filter.mp hc).2.2
    simp only [map_sub, MvPolynomial.rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hca hcb]
    ring
  · have hmem : (a, b) ∈ strictPairs k := by simp [strictPairs, hab]
    exact (Finset.mul_prod_erase (strictPairs k)
      (fun e ↦ (MvPolynomial.X e.1 - MvPolynomial.X e.2 : MvPolynomial (Fin k) S)) hmem).symm

theorem rename_vandermondePoly {S : Type*} [CommRing S] {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    MvPolynomial.rename σ (vandermondePoly S k) =
      (Equiv.Perm.sign σ : ℤ) • vandermondePoly S k := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul σ a b hab ih =>
    have hswap : ∀ u v : Fin k, u ≠ v →
        MvPolynomial.rename (Equiv.swap u v) (vandermondePoly S k) = -vandermondePoly S k := by
      intro u v huv
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · obtain ⟨Q, hQ, hV⟩ := rename_swap_vandermondePoly (S := S) hlt
        rw [hV, map_mul, hQ, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X,
          Equiv.swap_apply_left, Equiv.swap_apply_right]
        ring
      · rw [Equiv.swap_comm]
        obtain ⟨Q, hQ, hV⟩ := rename_swap_vandermondePoly (S := S) hgt
        rw [hV, map_mul, hQ, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X,
          Equiv.swap_apply_left, Equiv.swap_apply_right]
        ring
    rw [Equiv.Perm.coe_mul, ← MvPolynomial.rename_rename, ih, map_zsmul, hswap a b hab, map_mul,
      Equiv.Perm.sign_swap hab]
    simp [smul_neg, neg_smul]

private theorem coeff_vandermonde_mul_symm_eq_zero_of_eq {S : Type*} [CommRing S] {k : ℕ}
    {g : MvPolynomial (Fin k) S} (hg : g.IsSymmetric) {d : Fin k →₀ ℕ} {a b : Fin k} (hab : a ≠ b)
    (hd : d a = d b) :
    (vandermondePoly S k * g).coeff d = 0 := by
  wlog hlt : a < b generalizing a b
  · exact this hab.symm hd.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  obtain ⟨Q, hQ, hV⟩ := rename_swap_vandermondePoly (S := S) hlt
  set H := Q * g
  have hH : MvPolynomial.rename (Equiv.swap a b) H = H := by
    rw [map_mul, hQ, hg (Equiv.swap a b)]
  have heq : vandermondePoly S k * g = MvPolynomial.X a * H - MvPolynomial.X b * H := by
    rw [hV]; ring
  rw [heq, MvPolynomial.coeff_sub]
  have hterm : ∀ u : Fin k, (MvPolynomial.X u * H).coeff d =
      if 1 ≤ d u then H.coeff (d - Finsupp.single u 1) else 0 := fun u ↦ by
    rw [MvPolynomial.coeff_X_mul']
    by_cases h0 : d u = 0
    · simp [h0]
    · have h1 : 1 ≤ d u := Nat.one_le_iff_ne_zero.mpr h0
      simp [h0, h1]
  rw [hterm a, hterm b, hd]
  split_ifs with h1
  · have hswap_d : Finsupp.mapDomain (Equiv.swap a b) (d - Finsupp.single a 1) =
        d - Finsupp.single b 1 := by
      ext x
      rw [Finsupp.mapDomain_equiv_apply]
      by_cases hxa : x = a
      · subst hxa; simp [hab, hd]
      · by_cases hxb : x = b
        · subst hxb; simp [hd]
        · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, hxa, hxb]
    have hc : H.coeff (d - Finsupp.single b 1) = H.coeff (d - Finsupp.single a 1) := by
      conv_lhs => rw [← hH]
      rw [← hswap_d, MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap a b).injective]
    rw [hc, sub_self]
  · simp

private theorem prod_X_pow_perm_eq_monomial {S : Type*} [CommRing S] {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (d : Fin k →₀ ℕ) :
    ∏ i : Fin k, (MvPolynomial.X (σ i) : MvPolynomial (Fin k) S) ^ (d i) =
      MvPolynomial.monomial (Finsupp.mapDomain σ d) 1 := by
  have hprod : ∀ s : Finset (Fin k),
      ∏ i ∈ s, (MvPolynomial.X (σ i) : MvPolynomial (Fin k) S) ^ (d i) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (σ i) (d i)) 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hprod Finset.univ]
  refine congrArg (fun m ↦ MvPolynomial.monomial m (1 : S)) (Finsupp.ext fun j ↦ ?_)
  change (Finsupp.applyAddHom j) (∑ i : Fin k, Finsupp.single (σ i) (d i)) = _
  rw [map_sum, Finsupp.mapDomain_equiv_apply, Finset.sum_eq_single (σ⁻¹ j)]
  · simp
  · intro i _ hi
    have hne : σ i ≠ j := fun h ↦ hi (by simp [← h])
    simp [hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private theorem coeff_zsmul_eq {S : Type*} [CommRing S] {k : ℕ}
    (c : ℤ) (p : MvPolynomial (Fin k) S) (e : Fin k →₀ ℕ) :
    (c • p).coeff e = c • p.coeff e := by
  rw [show c • p = MvPolynomial.C (c : S) * p by simp [zsmul_eq_mul], MvPolynomial.coeff_C_mul,
    zsmul_eq_mul]

/-- Exact characteristic-free expansion of `Δ̃_k · g̃` into alternant determinants
`det (Y_a^{d_b})` over any commutative ring `S` (`d : Fin k → ℕ` strictly increasing). -/
theorem vandermonde_mul_symm_eq_sum_alternants {S : Type*} [CommRing S] {k : ℕ}
    {g : MvPolynomial (Fin k) S} (hg : g.IsSymmetric) :
    let F := vandermondePoly S k * g
    let D := F.support.filter fun d : Fin k →₀ ℕ ↦ StrictMono (fun a : Fin k ↦ d a)
    F = ∑ d ∈ D, MvPolynomial.C (F.coeff d) *
      Matrix.det (Matrix.of fun a b : Fin k ↦
        (MvPolynomial.X a : MvPolynomial (Fin k) S) ^ (d b)) := by
  intro F D
  have hF_ren : ∀ σ : Equiv.Perm (Fin k),
      MvPolynomial.rename σ F = (Equiv.Perm.sign σ : ℤ) • F := fun σ ↦ by
    simp only [F, map_mul, rename_vandermondePoly, hg σ, smul_mul_assoc]
  ext e
  rw [MvPolynomial.coeff_sum]
  by_cases hinj : Function.Injective (fun a : Fin k ↦ e a)
  · -- Unique strictly increasing sort `d0` of `e` and permutation `σ0` with `e = d0 ∘ σ0`
    let vals : Finset ℕ := Finset.univ.image fun a : Fin k ↦ e a
    have hcard : vals.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let d0 : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun a ↦ vals.orderEmbOfFin hcard a)
    have hd0_strict : StrictMono (fun a : Fin k ↦ d0 a) := by
      simpa [d0] using (vals.orderEmbOfFin hcard).strictMono
    let σ0 : Equiv.Perm (Fin k) :=
      Equiv.ofBijective
        (fun a : Fin k ↦ (vals.orderIsoOfFin hcard).symm
          ⟨e a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
        ((Finite.injective_iff_bijective).mp fun a₁ a₂ heq ↦
          hinj (congrArg Subtype.val ((vals.orderIsoOfFin hcard).symm.injective heq)))
    have he_eq : Finsupp.mapDomain (σ0.symm : Equiv.Perm (Fin k)) d0 = e := by
      ext a
      rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
      change ((vals.orderIsoOfFin hcard (σ0 a) : {x // x ∈ vals}) : ℕ) = e a
      simp [σ0]
    have hdet_coeff : ∀ d : Fin k →₀ ℕ, StrictMono (fun a : Fin k ↦ d a) →
        (Matrix.det (Matrix.of fun a b : Fin k ↦
            (MvPolynomial.X a : MvPolynomial (Fin k) S) ^ (d b))).coeff e =
          if d = d0 then ((Equiv.Perm.sign σ0 : ℤ) : S) else 0 := fun d hd_str ↦ by
      rw [Matrix.det_apply, MvPolynomial.coeff_sum]
      have hterm : ∀ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin k,
              (MvPolynomial.X (σ i) : MvPolynomial (Fin k) S) ^ (d i)).coeff e =
            if Finsupp.mapDomain σ d = e then ((Equiv.Perm.sign σ : ℤ) : S) else 0 := fun σ ↦ by
        rw [prod_X_pow_perm_eq_monomial, coeff_zsmul_eq, MvPolynomial.coeff_monomial]
        split_ifs <;> simp
      simp_rw [Units.smul_def, Matrix.of_apply, hterm]
      by_cases hdd0 : d = d0
      · subst hdd0
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single σ0.symm]
        · simp only [he_eq, ↓reduceIte]
          change ((Equiv.Perm.sign σ0⁻¹ : ℤ) : S) = ((Equiv.Perm.sign σ0 : ℤ) : S)
          rw [Equiv.Perm.sign_inv]
        · intro σ _ hσ
          have hne : Finsupp.mapDomain σ d0 ≠ e := fun h ↦ hσ (Equiv.ext fun a ↦ by
            have h1 : d0 a = d0 (σ0 (σ a)) := by
              have hc1 := congrArg (fun f : Fin k →₀ ℕ ↦ f (σ a)) h
              have hc2 := congrArg (fun f : Fin k →₀ ℕ ↦ f (σ a)) he_eq
              rw [Finsupp.mapDomain_equiv_apply] at hc1 hc2
              simpa [Equiv.symm_symm] using hc1.trans hc2.symm
            have hinv : a = σ0 (σ a) := hd0_strict.injective h1
            have h2 := congrArg (fun x ↦ σ0.symm x) hinv
            simpa using h2.symm)
          simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · simp only [hdd0, ↓reduceIte]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        have hne : Finsupp.mapDomain σ d ≠ e := fun h ↦ hdd0 (by
          have himg : Finset.univ.image (fun a : Fin k ↦ d a) = vals := by
            ext n
            simp only [vals, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨a, rfl⟩
              refine ⟨σ a, ?_⟩
              have hc := congrArg (fun f : Fin k →₀ ℕ ↦ f (σ a)) h
              simpa [Finsupp.mapDomain_equiv_apply] using hc.symm
            · rintro ⟨b, rfl⟩
              refine ⟨σ⁻¹ b, ?_⟩
              have hc := congrArg (fun f : Fin k →₀ ℕ ↦ f b) h
              simpa [Finsupp.mapDomain_equiv_apply] using hc
          have huniq := Finset.orderEmbOfFin_unique (s := vals) hcard
            (f := OrderEmbedding.ofStrictMono (fun a : Fin k ↦ d a) hd_str)
            (fun a ↦ himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)) hd_str
          ext a
          exact congrFun huniq a)
        simp [hne]
    have hFe : F.coeff e = ((Equiv.Perm.sign σ0 : ℤ) : S) * F.coeff d0 := by
      have h1 := congrArg (fun P ↦ P.coeff e) (hF_ren σ0.symm)
      rw [coeff_zsmul_eq, zsmul_eq_mul, ← he_eq,
        MvPolynomial.coeff_rename_mapDomain _ σ0.symm.injective, he_eq] at h1
      have hsign : Equiv.Perm.sign σ0.symm = Equiv.Perm.sign σ0 := Equiv.Perm.sign_inv σ0
      rw [hsign] at h1
      have h2 := congrArg (fun x ↦ ((Equiv.Perm.sign σ0 : ℤ) : S) * x) h1
      have hsq : ((Equiv.Perm.sign σ0 : ℤ) : S) * ((Equiv.Perm.sign σ0 : ℤ) : S) = 1 := by
        norm_cast; rw [Int.units_mul_self]; simp
      rw [← mul_assoc, hsq, one_mul] at h2
      exact h2.symm
    by_cases hd0_mem : d0 ∈ D
    · rw [Finset.sum_eq_single d0]
      · simp only [MvPolynomial.coeff_C_mul, hdet_coeff d0 hd0_strict, ↓reduceIte, hFe, mul_comm]
      · intro d hd hdd0
        simp only [MvPolynomial.coeff_C_mul, hdet_coeff d (Finset.mem_filter.mp hd).2,
          hdd0, ↓reduceIte, mul_zero]
      · intro hnot; exact False.elim (hnot hd0_mem)
    · have hF0 : F.coeff d0 = 0 := by
        by_contra hne
        exact hd0_mem (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hne, hd0_strict⟩)
      rw [hFe, hF0, mul_zero]
      symm
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hne : d ≠ d0 := fun h ↦ hd0_mem (h ▸ hd)
      simp only [MvPolynomial.coeff_C_mul, hdet_coeff d (Finset.mem_filter.mp hd).2,
        hne, ↓reduceIte, mul_zero]
  · simp only [Function.Injective, not_forall] at hinj
    rcases hinj with ⟨a, b, hab_eq, hab_ne⟩
    rw [coeff_vandermonde_mul_symm_eq_zero_of_eq hg hab_ne hab_eq]
    symm
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [MvPolynomial.coeff_C_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [Matrix.det_apply, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [Units.smul_def, coeff_zsmul_eq]
    refine smul_eq_zero_of_right _ ?_
    simp only [Matrix.of_apply, prod_X_pow_perm_eq_monomial, MvPolynomial.coeff_monomial]
    have hne : Finsupp.mapDomain σ d ≠ e := fun h ↦ by
      have ha : d (σ⁻¹ a) = e a := by
        simpa [Finsupp.mapDomain_equiv_apply] using congrArg (fun f : Fin k →₀ ℕ ↦ f a) h
      have hb : d (σ⁻¹ b) = e b := by
        simpa [Finsupp.mapDomain_equiv_apply] using congrArg (fun f : Fin k →₀ ℕ ↦ f b) h
      have hstr := (Finset.mem_filter.mp hd).2
      exact hab_ne (σ⁻¹.injective (hstr.injective (ha.trans (hab_eq.trans hb.symm))))
    simp [hne]


end AlternantExpansion

end PaperLib.Algebra.KTheory.QuillenFiniteField
