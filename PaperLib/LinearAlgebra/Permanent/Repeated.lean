/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Permanent.Glynn
public import PaperLib.LinearAlgebra.SymmetricPower.Pairing

import Mathlib.Data.Finset.Powerset
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Glynn's Formula for Matrices with Repeated Rows and Columns

This module develops the generalized Glynn (Chin--Huh) permanent formula for matrices obtained by
repeating rows and columns of an $m \times m$ matrix $U$ according to unordered $n$-tuples
$s, t \in \mathrm{Sym}^n(\mathrm{Fin}\, m)$, in $2^n$-cleared characteristic-free form over any
commutative ring and over fields of characteristic not equal to two, in Lean with standard axioms.

## Main declarations

* `Sym.multiplicity`, `Sym.multiplicity_def`, `Sym.sum_multiplicity`, `Sym.multiplicity_ofFn`,
  `Sym.multiplicityFactorial_eq_prod_factorial`, `Sym.card_filter_sym_ofFn_eq`: multiplicity
  vector of an unordered $n$-tuple in `Sym (Fin m) n`, product formula for
  `Sym.multiplicityFactorial`, and multinomial fiber cardinality.
* `Matrix.repeatedSubmatrix`, `Matrix.permanent_repeatedSubmatrix_eq_of_ofFn_eq`,
  `Matrix.repeatedPermanent`, `Matrix.repeatedPermanent_ofFn`,
  `Matrix.repeatedPermanent_transpose`, `Matrix.repeatedPermanent_one`,
  `Matrix.pairingDual_tprodOfSym_eq_repeatedPermanent`: repeated-row/column submatrices,
  invariance of the permanent under unordered-tuple equivalence, the repeated permanent API, and
  identification with `SymmetricPower.pairingDual`.
* `Matrix.glynnBox`, `Matrix.mem_glynnBox_iff`, `Matrix.card_glynnBox`,
  `Matrix.glynnBoxSupportEquiv`, `Matrix.sum_glynnBox_eq_sum_support`: box index set
  $\prod_{i \in \mathrm{Fin}\, m} \{0, \ldots, s_i\}$, its cardinality $\prod_i (s_i + 1)$, and
  its support-restricted equivalence.
* `Matrix.two_pow_mul_repeatedPermanent_eq_glynn`,
  `Matrix.two_pow_mul_repeatedPermanent_eq_glynn_col`, `Matrix.repeatedPermanent_eq_glynn`,
  `Matrix.repeatedPermanent_eq_glynn_col`: characteristic-free ($2^n$-cleared) and field forms of
  the generalized Glynn / Chin--Huh permanent formula for all $n \in \mathbb{N}$ (including
  $n = 0$).
* `Matrix.repeatedPermanent_fin_two_rat_witness`,
  `Matrix.repeatedPermanent_fin_three_rat_witness`,
  `Matrix.repeatedPermanent_zero_rat_witness`,
  `Matrix.repeatedPermanent_fin_two_zmod_two_sharpness`: concrete `Fin 2`, `Fin 3`, and `n = 0`
  benchmark evaluations and characteristic-two sharpness witness.
-/

@[expose] public section

/-! ### 1. Multiplicity vectors and multinomial fiber counts -/

namespace Sym

/-- The multiplicity vector of an unordered $n$-tuple $s \in \mathrm{Sym}^n(\mathrm{Fin}\, m)$,
recording the number of occurrences of each $i \in \mathrm{Fin}\, m$ in $s$. -/
def multiplicity {m n : ℕ} (s : Sym (Fin m) n) (i : Fin m) : ℕ :=
  (s : Multiset (Fin m)).count i

/-- Definitional expansion of `Sym.multiplicity`. -/
theorem multiplicity_def {m n : ℕ} (s : Sym (Fin m) n) (i : Fin m) :
    s.multiplicity i = (s : Multiset (Fin m)).count i :=
  rfl

/-- Every coordinate of the multiplicity vector of an empty unordered tuple is `0`. -/
@[simp, grind =]
theorem multiplicity_zero {m : ℕ} (s : Sym (Fin m) 0) (i : Fin m) :
    s.multiplicity i = 0 := by
  rw [multiplicity_def, Sym.eq_nil_of_card_zero s]
  simp

/-- Prepending `j` to `s` increments the `j`-th multiplicity by `1`. -/
@[simp, grind =]
theorem multiplicity_cons {m n : ℕ} (j : Fin m) (s : Sym (Fin m) n) (i : Fin m) :
    (j ::ₛ s).multiplicity i = if i = j then s.multiplicity i + 1 else s.multiplicity i := by
  rw [multiplicity_def, multiplicity_def, Sym.coe_cons, Multiset.count_cons]
  split_ifs <;> rfl

/-- The multiplicities of an unordered $n$-tuple $s \in \mathrm{Sym}^n(\mathrm{Fin}\, m)$ sum to
$n$. -/
theorem sum_multiplicity {m n : ℕ} (s : Sym (Fin m) n) :
    ∑ i : Fin m, s.multiplicity i = n := by
  suffices h : ∑ i : Fin m, (s : Multiset (Fin m)).count i = (s : Multiset (Fin m)).card from
    h.trans s.card_coe
  induction (s : Multiset (Fin m)) using Multiset.induction with
  | empty => simp
  | cons j u ih =>
    have hsplit : ∀ i : Fin m,
        Multiset.count i (j ::ₘ u) = Multiset.count i u + if i = j then 1 else 0 :=
      fun i ↦ Multiset.count_cons i j u
    simp_rw [hsplit, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Multiset.card_cons]

/-- Each multiplicity of an unordered $n$-tuple is bounded above by $n$. -/
theorem multiplicity_le {m n : ℕ} (s : Sym (Fin m) n) (i : Fin m) :
    s.multiplicity i ≤ n := by
  simpa [sum_multiplicity s] using
    Finset.single_le_sum (f := s.multiplicity) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The `i`-th multiplicity of `Sym.ofFn f` equals the cardinality of the fiber `f ⁻¹' {i}`. -/
@[simp, grind =]
theorem multiplicity_ofFn {m n : ℕ} (f : Fin n → Fin m) (i : Fin m) :
    (Sym.ofFn f).multiplicity i = (Finset.univ.filter fun a : Fin n ↦ f a = i).card :=
  Sym.count_coe_ofFn f i

/-- Two unordered $n$-tuples are equal if and only if they have the same multiplicity vector. -/
theorem multiplicity_injective {m n : ℕ} :
    Function.Injective (Sym.multiplicity (m := m) (n := n)) := by
  intro s t h
  apply Sym.coe_injective
  ext i
  exact congrFun h i

/-- Extensionality for `Sym (Fin m) n` via `Sym.multiplicity`. -/
theorem ext_multiplicity {m n : ℕ} {s t : Sym (Fin m) n}
    (h : ∀ i, s.multiplicity i = t.multiplicity i) : s = t :=
  multiplicity_injective (funext h)

/-- The multiplicity factorial of $s \in \mathrm{Sym}^n(\mathrm{Fin}\, m)$ equals the full product
$\prod_{i \in \mathrm{Fin}\, m} (s.\mathrm{multiplicity}\, i)!$. -/
theorem multiplicityFactorial_eq_prod_factorial {m n : ℕ} (s : Sym (Fin m) n) :
    s.multiplicityFactorial = ∏ i : Fin m, (s.multiplicity i).factorial := by
  rw [Sym.multiplicityFactorial_def]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [Multiset.mem_toFinset] at hi
  rw [Multiset.count_eq_zero.mpr hi, Nat.factorial_zero]

/-- The number of ordered $n$-tuples `f : Fin n → Fin m` with `Sym.ofFn f = s`, multiplied by
`s.multiplicityFactorial`, equals `n!`. -/
theorem card_filter_ofFn_eq_mul_multiplicityFactorial {m n : ℕ} (s : Sym (Fin m) n) :
    (Finset.univ.filter fun f : Fin n → Fin m ↦ Sym.ofFn f = s).card * s.multiplicityFactorial =
      n.factorial := by
  obtain ⟨f₀, rfl⟩ := Sym.ofFn_surjective s
  have hiff : ∀ f : Fin n → Fin m,
      Sym.ofFn f = Sym.ofFn f₀ ↔
        ∀ i : Fin m, (Finset.univ.filter fun a ↦ f a = i).card =
          (Finset.univ.filter fun a ↦ f₀ a = i).card := by
    intro f
    refine ⟨fun h i ↦ ?_, fun h ↦ ext_multiplicity fun i ↦ ?_⟩
    · have hi := congrArg (fun u : Sym (Fin m) n ↦ u.multiplicity i) h
      simpa [multiplicity_ofFn] using hi
    · simpa [multiplicity_ofFn] using h i
  have hcard1 :
      (Finset.univ.filter fun f : Fin n → Fin m ↦ Sym.ofFn f = Sym.ofFn f₀).card =
        Nat.card (Equiv.Perm (Fin n) ⧸ TauCeti.fiberSubgroup f₀) := by
    rw [Nat.card_congr (TauCeti.quotientFiberSubgroupEquiv f₀), ← Fintype.card_subtype,
      Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun f ↦ ?_)
    convert hiff f
  have hcard2 : Nat.card (TauCeti.fiberSubgroup f₀) = (Sym.ofFn f₀).multiplicityFactorial := by
    rw [TauCeti.natCard_fiberSubgroup, multiplicityFactorial_eq_prod_factorial]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [multiplicity_ofFn]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (TauCeti.fiberSubgroup f₀)
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hlag
  rw [hcard1, ← hcard2, ← hlag]

/-- Multinomial fiber count: the number of ordered $n$-tuples `f : Fin n → Fin m` with
`Sym.ofFn f = s` equals `n! / s.multiplicityFactorial`. -/
theorem card_filter_sym_ofFn_eq {m n : ℕ} (s : Sym (Fin m) n) :
    (Finset.univ.filter fun f : Fin n → Fin m ↦ Sym.ofFn f = s).card =
      n.factorial / s.multiplicityFactorial :=
  Nat.eq_div_of_mul_eq_left s.multiplicityFactorial_ne_zero
    (card_filter_ofFn_eq_mul_multiplicityFactorial s)

end Sym

/-! ### 2. Matrices with repeated rows and columns and repeated permanents -/

namespace Matrix

/-- The $n \times n$ matrix obtained from an $m \times m$ matrix `U` by selecting rows via
`r : Fin n → Fin m` and columns via `c : Fin n → Fin m`. -/
def repeatedSubmatrix {R : Type*} {m n : ℕ} (U : Matrix (Fin m) (Fin m) R)
    (r c : Fin n → Fin m) : Matrix (Fin n) (Fin n) R :=
  U.submatrix r c

/-- Definitional expansion of `Matrix.repeatedSubmatrix`. -/
theorem repeatedSubmatrix_def {R : Type*} {m n : ℕ} (U : Matrix (Fin m) (Fin m) R)
    (r c : Fin n → Fin m) :
    U.repeatedSubmatrix r c = U.submatrix r c :=
  rfl

/-- Entrywise evaluation of `Matrix.repeatedSubmatrix`. -/
@[simp, grind =]
theorem repeatedSubmatrix_apply {R : Type*} {m n : ℕ} (U : Matrix (Fin m) (Fin m) R)
    (r c : Fin n → Fin m) (i j : Fin n) :
    U.repeatedSubmatrix r c i j = U (r i) (c j) :=
  rfl

/-- Transposing `Matrix.repeatedSubmatrix U r c` transposes `U` and swaps `r` and `c`. -/
@[simp]
theorem repeatedSubmatrix_transpose {R : Type*} {m n : ℕ} (U : Matrix (Fin m) (Fin m) R)
    (r c : Fin n → Fin m) :
    (U.repeatedSubmatrix r c)ᵀ = Uᵀ.repeatedSubmatrix c r :=
  rfl

/-- Reindexing the row and column maps `r` and `c` by permutations preserves the permanent of
`Matrix.repeatedSubmatrix U r c`. -/
theorem permanent_repeatedSubmatrix_comp_perm {R : Type*} [CommSemiring R] {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (r c : Fin n → Fin m) (σ τ : Equiv.Perm (Fin n)) :
    (U.repeatedSubmatrix (r ∘ σ) (c ∘ τ)).permanent = (U.repeatedSubmatrix r c).permanent := by
  have h : U.repeatedSubmatrix (r ∘ σ) (c ∘ τ) =
      ((U.repeatedSubmatrix r c).submatrix σ id).submatrix id τ := rfl
  rw [h, Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]

/-- The permanent of `Matrix.repeatedSubmatrix U r c` depends only on `Sym.ofFn r` and
`Sym.ofFn c`. -/
theorem permanent_repeatedSubmatrix_eq_of_ofFn_eq {R : Type*} [CommSemiring R] {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) R) {r₁ r₂ c₁ c₂ : Fin n → Fin m}
    (hr : Sym.ofFn r₁ = Sym.ofFn r₂) (hc : Sym.ofFn c₁ = Sym.ofFn c₂) :
    (U.repeatedSubmatrix r₁ c₁).permanent = (U.repeatedSubmatrix r₂ c₂).permanent := by
  obtain ⟨σ, rfl⟩ := Sym.ofFn_eq_ofFn_iff.mp hr
  obtain ⟨τ, rfl⟩ := Sym.ofFn_eq_ofFn_iff.mp hc
  exact (permanent_repeatedSubmatrix_comp_perm U r₁ c₁ σ τ).symm

/-- The permanent of the $n \times n$ matrix obtained from an $m \times m$ matrix `U` by
repeating rows according to `s : Sym (Fin m) n` and columns according to `t : Sym (Fin m) n`. -/
noncomputable def repeatedPermanent {R : Type*} [CommSemiring R] {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (s t : Sym (Fin m) n) : R :=
  (U.repeatedSubmatrix (Function.surjInv Sym.ofFn_surjective s)
    (Function.surjInv Sym.ofFn_surjective t)).permanent

/-- Definitional expansion of `Matrix.repeatedPermanent`. -/
theorem repeatedPermanent_def {R : Type*} [CommSemiring R] {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (s t : Sym (Fin m) n) :
    U.repeatedPermanent s t =
      (U.repeatedSubmatrix (Function.surjInv Sym.ofFn_surjective s)
        (Function.surjInv Sym.ofFn_surjective t)).permanent :=
  rfl

/-- Evaluating `Matrix.repeatedPermanent` at `Sym.ofFn r` and `Sym.ofFn c` recovers the permanent
of `Matrix.repeatedSubmatrix U r c`. -/
@[simp, grind =]
theorem repeatedPermanent_ofFn {R : Type*} [CommSemiring R] {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (r c : Fin n → Fin m) :
    U.repeatedPermanent (Sym.ofFn r) (Sym.ofFn c) = (U.repeatedSubmatrix r c).permanent :=
  permanent_repeatedSubmatrix_eq_of_ofFn_eq U
    (Function.surjInv_eq Sym.ofFn_surjective (Sym.ofFn r))
    (Function.surjInv_eq Sym.ofFn_surjective (Sym.ofFn c))

/-- Transposing `U` swaps the row and column multiplicity tuples in `Matrix.repeatedPermanent`. -/
@[simp]
theorem repeatedPermanent_transpose {R : Type*} [CommSemiring R] {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (s t : Sym (Fin m) n) :
    Uᵀ.repeatedPermanent s t = U.repeatedPermanent t s := by
  obtain ⟨r, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨c, rfl⟩ := Sym.ofFn_surjective t
  rw [repeatedPermanent_ofFn, repeatedPermanent_ofFn, ← Matrix.permanent_transpose]
  rfl

/-- Scaling `U` by `a : R` scales `U.repeatedPermanent s t` by `a ^ n`. -/
@[simp]
theorem repeatedPermanent_smul {R : Type*} [CommSemiring R] {m n : ℕ} (a : R)
    (U : Matrix (Fin m) (Fin m) R) (s t : Sym (Fin m) n) :
    (a • U).repeatedPermanent s t = a ^ n * U.repeatedPermanent s t := by
  obtain ⟨r, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨c, rfl⟩ := Sym.ofFn_surjective t
  have hsub : (a • U).repeatedSubmatrix r c = a • U.repeatedSubmatrix r c := rfl
  rw [repeatedPermanent_ofFn, repeatedPermanent_ofFn, hsub, Matrix.permanent_smul,
    Fintype.card_fin]

/-- For $n = 0$, `Matrix.repeatedPermanent U s t` equals `1`. -/
@[simp]
theorem repeatedPermanent_zero {R : Type*} [CommSemiring R] {m : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (s t : Sym (Fin m) 0) :
    U.repeatedPermanent s t = 1 := by
  obtain ⟨r, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨c, rfl⟩ := Sym.ofFn_surjective t
  rw [repeatedPermanent_ofFn]
  exact Matrix.permanent_isEmpty

/-- For the identity matrix `1`, `(1 : Matrix (Fin m) (Fin m) R).repeatedPermanent s t` equals
`s.multiplicityFactorial` when `s = t` and `0` otherwise. -/
@[simp]
theorem repeatedPermanent_one {R : Type*} [CommSemiring R] {m n : ℕ} (s t : Sym (Fin m) n) :
    (1 : Matrix (Fin m) (Fin m) R).repeatedPermanent s t =
      if s = t then (s.multiplicityFactorial : R) else 0 := by
  obtain ⟨r, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨c, rfl⟩ := Sym.ofFn_surjective t
  rw [repeatedPermanent_ofFn, Matrix.permanent]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, ((1 : Matrix (Fin m) (Fin m) R).repeatedSubmatrix r c) (σ i) i) =
        if r ∘ σ = c then (1 : R) else 0 := by
    intro σ
    by_cases h : r ∘ σ = c
    · rw [ite_eq_left h]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi : r (σ i) = c i := congrFun h i
      rw [repeatedSubmatrix_apply, Matrix.one_apply, ite_eq_left hi]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, r (σ i) ≠ c i := Function.ne_iff.mp h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [repeatedSubmatrix_apply, Matrix.one_apply, ite_eq_right hi]
  simp_rw [hterm, Finset.sum_boole]
  by_cases hrc : Sym.ofFn r = Sym.ofFn c
  · rw [ite_eq_left hrc]
    obtain ⟨τ, hτ⟩ := Sym.ofFn_eq_ofFn_iff.mp hrc.symm
    have hcard :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ r ∘ σ = c).card =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ r ∘ σ = r).card := by
      refine Finset.card_bij (fun σ _ ↦ σ * τ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext i
        calc
          r (σ (τ i)) = c (τ i) := congrFun hσ (τ i)
          _ = r i := congrFun hτ i
      · intro σ₁ _ σ₂ _ h12
        exact mul_right_cancel h12
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨σ * τ⁻¹, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext i
        calc
          r (σ (τ⁻¹ i)) = r (τ⁻¹ i) := congrFun hσ (τ⁻¹ i)
          _ = c (τ (τ⁻¹ i)) := (congrFun hτ (τ⁻¹ i)).symm
          _ = c i := by simp
    rw [hcard, Sym.card_filter_stabilizer_ofFn]
  · rw [ite_eq_right hrc]
    have hempty : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ r ∘ σ = c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hrσ
      exact hrc (by rw [← hrσ, Sym.ofFn_comp_perm])
    simp [hempty]

/-- Expressing `Matrix.repeatedPermanent` via the canonical symmetric-power dual pairing
`SymmetricPower.pairingDual` on pure symmetric tensors `SymmetricPower.tprodOfSym` in the
standard basis `Pi.basisFun R (Fin m)`. -/
theorem pairingDual_tprodOfSym_eq_repeatedPermanent {R : Type} [CommSemiring R] {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (s t : Sym (Fin m) n) :
    SymmetricPower.pairingDual R (Fin n) (Fin m → R)
        (SymmetricPower.tprodOfSym R (Pi.basisFun R (Fin m)).coord s)
        (SymmetricPower.tprodOfSym R (fun j ↦ Uᵀ j) t) =
      U.repeatedPermanent s t := by
  obtain ⟨r, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨c, rfl⟩ := Sym.ofFn_surjective t
  rw [SymmetricPower.tprodOfSym_ofFn, SymmetricPower.tprodOfSym_ofFn,
    SymmetricPower.pairingDual_tprod_tprod, repeatedPermanent_ofFn]
  congr 1

/-! ### 3. Glynn box index set and support-filtered equivalence -/

/-- The Glynn box index set $\mathcal{B}(s) = \prod_{i \in \mathrm{Fin}\, m} \{0, \ldots, s_i\}$
of multiplicity vectors bounded coordinatewise by $s : \mathrm{Fin}\, m \to \mathbb{N}$. -/
def glynnBox {m : ℕ} (s : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (s i + 1)

/-- Definitional expansion of `Matrix.glynnBox`. -/
theorem glynnBox_def {m : ℕ} (s : Fin m → ℕ) :
    glynnBox s = Fintype.piFinset fun i ↦ Finset.range (s i + 1) :=
  rfl

/-- Membership in `Matrix.glynnBox s`: `v ∈ glynnBox s` if and only if `v i ≤ s i` for all `i`. -/
@[simp, grind =]
theorem mem_glynnBox_iff {m : ℕ} {s v : Fin m → ℕ} :
    v ∈ glynnBox s ↔ ∀ i, v i ≤ s i := by
  simp [glynnBox]

/-- The zero vector belongs to `Matrix.glynnBox s` for every `s`. -/
theorem zero_mem_glynnBox {m : ℕ} (s : Fin m → ℕ) :
    (0 : Fin m → ℕ) ∈ glynnBox s := by
  simp

/-- The Glynn box of the zero vector is the singleton `{0}`. -/
@[simp]
theorem glynnBox_zero {m : ℕ} :
    glynnBox (0 : Fin m → ℕ) = {0} := by
  ext v
  simp [funext_iff]

/-- The cardinality of `Matrix.glynnBox s` equals $\prod_{i \in \mathrm{Fin}\, m} (s_i + 1)$. -/
theorem card_glynnBox {m : ℕ} (s : Fin m → ℕ) :
    (glynnBox s).card = ∏ i : Fin m, (s i + 1) := by
  simp [glynnBox]

/-- Support-filtered product formula for `(Matrix.glynnBox s).card`: factors with `s i = 0`
contribute `1`. -/
theorem card_glynnBox_eq_prod_support {m : ℕ} (s : Fin m → ℕ) :
    (glynnBox s).card = ∏ i ∈ Finset.univ.filter (fun i ↦ s i ≠ 0), (s i + 1) := by
  rw [card_glynnBox]
  refine (Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
  simp [hi]

/-- Cardinality of `Matrix.glynnBox s.multiplicity` as a product over the support of `s`. -/
theorem card_glynnBox_multiplicity {m n : ℕ} (s : Sym (Fin m) n) :
    (glynnBox s.multiplicity).card =
      ∏ i ∈ (s : Multiset (Fin m)).toFinset, (s.multiplicity i + 1) := by
  rw [card_glynnBox_eq_prod_support]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext i
  simp [Sym.multiplicity_def]

/-- Support-filtered equivalence between `Matrix.glynnBox s` and the box restricted to the
nonzero support `{i : Fin m // s i ≠ 0}`, extending support coordinates by `0` outside the
support. -/
def glynnBoxSupportEquiv {m : ℕ} (s : Fin m → ℕ) :
    {v : Fin m → ℕ // v ∈ glynnBox s} ≃
      {w : {i : Fin m // s i ≠ 0} → ℕ //
        w ∈ Fintype.piFinset fun i : {i : Fin m // s i ≠ 0} ↦ Finset.range (s i + 1)} where
  toFun v := ⟨fun i ↦ v.1 i.1, Fintype.mem_piFinset.mpr fun i ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_glynnBox_iff.mp v.2 i.1))⟩
  invFun w :=
    ⟨fun i ↦ if h : s i ≠ 0 then w.1 ⟨i, h⟩ else 0,
      mem_glynnBox_iff.mpr fun i ↦ by
        split_ifs with h
        · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp w.2 ⟨i, h⟩))
        · exact Nat.zero_le _⟩
  left_inv v := by
    ext i
    by_cases h : s i ≠ 0
    · simp [h]
    · have hsi : s i = 0 := not_ne_iff.mp h
      have hvi : v.1 i ≤ 0 := hsi ▸ mem_glynnBox_iff.mp v.2 i
      simp [h, Nat.le_zero.mp hvi]
  right_inv w := by
    ext ⟨i, hi⟩
    simp [hi]

/-- Forward evaluation of `Matrix.glynnBoxSupportEquiv`. -/
@[simp, grind =]
theorem glynnBoxSupportEquiv_apply {m : ℕ} (s : Fin m → ℕ)
    (v : {v : Fin m → ℕ // v ∈ glynnBox s}) (i : {i : Fin m // s i ≠ 0}) :
    (glynnBoxSupportEquiv s v).1 i = v.1 i.1 :=
  rfl

/-- Inverse evaluation of `Matrix.glynnBoxSupportEquiv`. -/
@[simp, grind =]
theorem glynnBoxSupportEquiv_symm_apply {m : ℕ} (s : Fin m → ℕ)
    (w : {w : {i : Fin m // s i ≠ 0} → ℕ //
      w ∈ Fintype.piFinset fun i : {i : Fin m // s i ≠ 0} ↦ Finset.range (s i + 1)})
    (i : Fin m) :
    ((glynnBoxSupportEquiv s).symm w).1 i = if h : s i ≠ 0 then w.1 ⟨i, h⟩ else 0 :=
  rfl

/-- Rewriting a sum over `Matrix.glynnBox s` as a sum over the support-restricted box. -/
theorem sum_glynnBox_eq_sum_support {m : ℕ} {M : Type*} [AddCommMonoid M]
    (s : Fin m → ℕ) (f : (Fin m → ℕ) → M) :
    ∑ v ∈ glynnBox s, f v =
      ∑ w ∈ Fintype.piFinset (fun i : {i : Fin m // s i ≠ 0} ↦ Finset.range (s i + 1)),
        f (fun i ↦ if h : s i ≠ 0 then w ⟨i, h⟩ else 0) := by
  rw [← Finset.sum_coe_sort (glynnBox s),
    ← Finset.sum_coe_sort
      (Fintype.piFinset fun i : {i : Fin m // s i ≠ 0} ↦ Finset.range (s i + 1))]
  exact Fintype.sum_equiv (glynnBoxSupportEquiv s) _ _ fun v ↦
    congrArg (fun x : {x : Fin m → ℕ // x ∈ glynnBox s} ↦ f x.1)
      ((glynnBoxSupportEquiv s).left_inv v).symm

/-- Sum over `Matrix.glynnBox` on `Fin 0` evaluates at `Fin.elim0`. -/
theorem sum_glynnBox_fin_zero {M : Type*} [AddCommMonoid M]
    (s : Fin 0 → ℕ) (f : (Fin 0 → ℕ) → M) :
    ∑ v ∈ glynnBox s, f v = f Fin.elim0 := by
  have h : glynnBox s = {Fin.elim0} := by
    ext v
    simp [Subsingleton.elim v Fin.elim0]
  rw [h, Finset.sum_singleton]

/-- Recursive decomposition of a sum over `Matrix.glynnBox s` on `Fin (m + 1)` along the `0`-th
coordinate. -/
theorem sum_glynnBox_succ {m : ℕ} {M : Type*} [AddCommMonoid M]
    (s : Fin (m + 1) → ℕ) (f : (Fin (m + 1) → ℕ) → M) :
    ∑ v ∈ glynnBox s, f v =
      ∑ k ∈ Finset.range (s 0 + 1),
        ∑ w ∈ glynnBox (fun i ↦ s i.succ), f (Fin.cons k w) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun v _ ↦ ⟨v 0, Fin.tail v⟩) ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_glynnBox_iff] at hv
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hv 0)), ?_⟩
    exact mem_glynnBox_iff.mpr fun i ↦ hv i.succ
  · intro v₁ _ v₂ _ h
    obtain ⟨h0, htail⟩ := Sigma.mk.inj_iff.mp h
    have htail' : Fin.tail v₁ = Fin.tail v₂ := eq_of_heq htail
    funext i
    exact Fin.cases h0 (fun j ↦ congrFun htail' j) i
  · rintro ⟨k, w⟩ hkw
    rcases Finset.mem_sigma.mp hkw with ⟨hk, hw⟩
    refine ⟨Fin.cons k w, mem_glynnBox_iff.mpr fun i ↦ ?_, ?_⟩
    · refine Fin.cases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (fun j ↦ ?_) i
      exact mem_glynnBox_iff.mp hw j
    · ext
      · simp
      · refine heq_of_eq ?_
        funext j
        simp [Fin.tail]
  · intro v _
    have hcons : Fin.cons (v 0) (Fin.tail v) = v := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcons]

/-! ### 4. Characteristic-free and field generalized Glynn / Chin-Huh formulas -/

/-- Full sign-vector ($2^n$-cleared) Glynn's formula over all $\delta \in \{\pm 1\}^n$ for every
`n : ℕ` (including `n = 0`) over any commutative ring `R`. -/
theorem two_pow_mul_permanent_eq_sum_signVec {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    (2 ^ n : R) * M.permanent =
      ∑ δ : Fin n → ℤˣ,
        (∏ k : Fin n, ((δ k : ℤ) : R)) * ∏ j : Fin n, ∑ i : Fin n, ((δ i : ℤ) : R) * M i j := by
  cases n with
  | zero =>
    simp [Matrix.permanent_isEmpty]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    let T : (Fin (m + 1) → ℤˣ) → R := fun δ ↦
      (∏ k : Fin (m + 1), ((δ k : ℤ) : R)) *
        ∏ j : Fin (m + 1), ∑ i : Fin (m + 1), ((δ i : ℤ) : R) * M i j
    have hneg : ∀ δ : Fin (m + 1) → ℤˣ, T (-δ) = T δ := by
      intro δ
      have hcoord : ∀ k : Fin (m + 1), (((-δ) k : ℤ) : R) = -((δ k : ℤ) : R) := fun k ↦ by
        simp
      have h1 : (∏ k : Fin (m + 1), (((-δ) k : ℤ) : R)) =
          (-1 : R) ^ (m + 1) * ∏ k : Fin (m + 1), ((δ k : ℤ) : R) := by
        simp_rw [hcoord, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      have h2 : (∏ j : Fin (m + 1), ∑ i : Fin (m + 1), (((-δ) i : ℤ) : R) * M i j) =
          (-1 : R) ^ (m + 1) *
            ∏ j : Fin (m + 1), ∑ i : Fin (m + 1), ((δ i : ℤ) : R) * M i j := by
        have hcol : ∀ j : Fin (m + 1),
            (∑ i : Fin (m + 1), (((-δ) i : ℤ) : R) * M i j) =
              -(∑ i : Fin (m + 1), ((δ i : ℤ) : R) * M i j) := by
          intro j
          simp [neg_mul, Finset.sum_neg_distrib]
        simp_rw [hcol, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      have hpow : (-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1) = 1 := by
        rw [← mul_pow]
        simp
      change (∏ k : Fin (m + 1), (((-δ) k : ℤ) : R)) *
          (∏ j : Fin (m + 1), ∑ i : Fin (m + 1), (((-δ) i : ℤ) : R) * M i j) =
        (∏ k : Fin (m + 1), ((δ k : ℤ) : R)) *
          (∏ j : Fin (m + 1), ∑ i : Fin (m + 1), ((δ i : ℤ) : R) * M i j)
      rw [h1, h2]
      calc
        ((-1 : R) ^ (m + 1) * ∏ k : Fin (m + 1), ((δ k : ℤ) : R)) *
            ((-1 : R) ^ (m + 1) * ∏ j : Fin (m + 1), ∑ i : Fin (m + 1), ((δ i : ℤ) : R) * M i j)
          = ((-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1)) *
              ((∏ k : Fin (m + 1), ((δ k : ℤ) : R)) *
                ∏ j : Fin (m + 1), ∑ i : Fin (m + 1), ((δ i : ℤ) : R) * M i j) := by ring
        _ = (∏ k : Fin (m + 1), ((δ k : ℤ) : R)) *
              ∏ j : Fin (m + 1), ∑ i : Fin (m + 1), ((δ i : ℤ) : R) * M i j := by
            rw [hpow, one_mul]
    have hfilt :
        Finset.univ.filter (fun δ : Fin (m + 1) → ℤˣ ↦ δ 0 = 1) = glynnIndexSet (m + 1) := by
      ext δ
      simp [mem_glynnIndexSet_iff]
    have hsplit : ∑ δ : Fin (m + 1) → ℤˣ, T δ =
        ∑ δ ∈ glynnIndexSet (m + 1), T δ +
          ∑ δ ∈ Finset.univ.filter (fun δ : Fin (m + 1) → ℤˣ ↦ ¬ δ 0 = 1), T δ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun δ : Fin (m + 1) → ℤˣ ↦ δ 0 = 1),
        hfilt]
    have hbij :
        ∑ δ ∈ Finset.univ.filter (fun δ : Fin (m + 1) → ℤˣ ↦ ¬ δ 0 = 1), T δ =
          ∑ δ ∈ glynnIndexSet (m + 1), T δ := by
      refine Finset.sum_bij (fun δ _ ↦ -δ) ?_ ?_ ?_ ?_
      · intro δ hδ
        have hne : δ 0 ≠ 1 := (Finset.mem_filter.mp hδ).2
        have hneg1 : δ 0 = -1 := (Int.units_eq_one_or (δ 0)).resolve_left hne
        rw [mem_glynnIndexSet_iff]
        intro _
        simp [hneg1]
      · intro δ₁ _ δ₂ _ h
        exact neg_inj.mp h
      · intro δ hδ
        have h0 : δ 0 = 1 := mem_glynnIndexSet_iff.mp hδ (Nat.succ_pos m)
        refine ⟨-δ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg δ⟩
        simp [h0]
      · intro δ _
        exact (hneg δ).symm
    have hglynn := two_pow_mul_permanent_eq_glynn hn M
    simp only [Nat.add_sub_cancel] at hglynn
    rw [hsplit, hbij, ← two_mul, ← hglynn, pow_succ]
    ring

private def negSignCount {m n : ℕ} (r : Fin n → Fin m) (δ : Fin n → ℤˣ) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun a : Fin n ↦ r a = i ∧ δ a = -1).card

private lemma negSignCount_mem_glynnBox {m n : ℕ} (r : Fin n → Fin m) (δ : Fin n → ℤˣ) :
    negSignCount r δ ∈ glynnBox (Sym.ofFn r).multiplicity := by
  rw [mem_glynnBox_iff]
  intro i
  rw [Sym.multiplicity_ofFn, negSignCount, ← Finset.filter_filter]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private lemma prod_signVec_eq {R : Type*} [CommRing R] {m n : ℕ}
    (r : Fin n → Fin m) (δ : Fin n → ℤˣ) :
    (∏ a : Fin n, ((δ a : ℤ) : R)) = (-1 : R) ^ (∑ i : Fin m, negSignCount r δ i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_fiberwise_of_maps_to
    (fun (a : Fin n) (_ : a ∈ Finset.univ) ↦ (Finset.mem_univ (r a) : r a ∈ Finset.univ))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter fun a : Fin n ↦ r a = i) (fun a ↦ δ a = -1)]
  have hneg :
      (∏ a ∈ (Finset.univ.filter fun a : Fin n ↦ r a = i).filter (fun a ↦ δ a = -1),
          ((δ a : ℤ) : R)) = (-1 : R) ^ negSignCount r δ i := by
    have hconst :
        (∏ a ∈ (Finset.univ.filter fun a : Fin n ↦ r a = i).filter (fun a ↦ δ a = -1),
            ((δ a : ℤ) : R)) =
          ∏ _a ∈ (Finset.univ.filter fun a : Fin n ↦ r a = i).filter (fun a ↦ δ a = -1),
            (-1 : R) := by
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have hda : δ a = -1 := (Finset.mem_filter.mp ha).2
      simp [hda]
    rw [hconst, Finset.prod_const, Finset.filter_filter]
    rfl
  have hpos :
      (∏ a ∈ (Finset.univ.filter fun a : Fin n ↦ r a = i).filter (fun a ↦ ¬ δ a = -1),
          ((δ a : ℤ) : R)) = 1 := by
    refine Finset.prod_eq_one fun a ha ↦ ?_
    have hda : δ a ≠ -1 := (Finset.mem_filter.mp ha).2
    have hda1 : δ a = 1 := (Int.units_eq_one_or (δ a)).resolve_right hda
    simp [hda1]
  rw [hneg, hpos, mul_one]

private lemma sum_fiber_signVec_eq {R : Type*} [CommRing R] {m n : ℕ}
    (r : Fin n → Fin m) (δ : Fin n → ℤˣ) (j : Fin m) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ r a = j), ((δ a : ℤ) : R)) =
      (((Sym.ofFn r).multiplicity j : ℤ) - 2 * (negSignCount r δ j : ℤ) : ℤ) := by
  let F := Finset.univ.filter (fun a : Fin n ↦ r a = j)
  rw [← Finset.sum_filter_add_sum_filter_not F (fun a ↦ δ a = -1)]
  have hneg :
      (∑ a ∈ F.filter (fun a ↦ δ a = -1), ((δ a : ℤ) : R)) =
        (negSignCount r δ j : R) * (-1 : R) := by
    have hconst :
        (∑ a ∈ F.filter (fun a ↦ δ a = -1), ((δ a : ℤ) : R)) =
          ∑ _a ∈ F.filter (fun a ↦ δ a = -1), (-1 : R) :=
      Finset.sum_congr rfl fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
    rfl
  have hpos :
      (∑ a ∈ F.filter (fun a ↦ ¬ δ a = -1), ((δ a : ℤ) : R)) =
        ((F.filter (fun a ↦ ¬ δ a = -1)).card : R) := by
    have hconst :
        (∑ a ∈ F.filter (fun a ↦ ¬ δ a = -1), ((δ a : ℤ) : R)) =
          ∑ _a ∈ F.filter (fun a ↦ ¬ δ a = -1), (1 : R) :=
      Finset.sum_congr rfl fun a ha ↦ by
        have hda : δ a = 1 := (Int.units_eq_one_or (δ a)).resolve_right (Finset.mem_filter.mp ha).2
        simp [hda]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : F.card = negSignCount r δ j + (F.filter (fun a ↦ ¬ δ a = -1)).card := by
    have hs := Finset.card_filter_add_card_filter_not (s := F) (fun a ↦ δ a = -1)
    rw [Finset.filter_filter] at hs
    exact hs.symm
  have hle : negSignCount r δ j ≤ F.card := by omega
  have hsub :
      (F.filter (fun a ↦ ¬ δ a = -1)).card =
        (Sym.ofFn r).multiplicity j - negSignCount r δ j := by
    rw [Sym.multiplicity_ofFn]
    change (F.filter (fun a ↦ ¬ δ a = -1)).card = F.card - negSignCount r δ j
    omega
  rw [hneg, hpos, hsub, Nat.cast_sub (by simpa [Sym.multiplicity_ofFn] using hle)]
  push_cast
  ring

private lemma prod_sum_signVec_mul_eq {R : Type*} [CommRing R] {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (r c : Fin n → Fin m) (δ : Fin n → ℤˣ) :
    (∏ b : Fin n, ∑ a : Fin n, ((δ a : ℤ) : R) * U (r a) (c b)) =
      ∏ i : Fin m,
        (∑ j : Fin m,
          (((Sym.ofFn r).multiplicity j : ℤ) - 2 * (negSignCount r δ j : ℤ)) • U j i) ^
            (Sym.ofFn c).multiplicity i := by
  let G : Fin m → R := fun i ↦
    ∑ j : Fin m,
      (((Sym.ofFn r).multiplicity j : ℤ) - 2 * (negSignCount r δ j : ℤ)) • U j i
  have hinner : ∀ b : Fin n,
      (∑ a : Fin n, ((δ a : ℤ) : R) * U (r a) (c b)) = G (c b) := by
    intro b
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun (a : Fin n) (_ : a ∈ Finset.univ) ↦ (Finset.mem_univ (r a) : r a ∈ Finset.univ))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst :
        (∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ r a = j), ((δ a : ℤ) : R) * U (r a) (c b)) =
          (∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ r a = j), ((δ a : ℤ) : R)) * U j (c b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [(Finset.mem_filter.mp ha).2]
    rw [hconst, sum_fiber_signVec_eq r δ j, zsmul_eq_mul]
  simp_rw [hinner]
  rw [← Finset.prod_fiberwise_of_maps_to
    (fun (b : Fin n) (_ : b ∈ Finset.univ) ↦ (Finset.mem_univ (c b) : c b ∈ Finset.univ))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hconst :
      (∏ b ∈ Finset.univ.filter (fun b : Fin n ↦ c b = i), G (c b)) =
        ∏ _b ∈ Finset.univ.filter (fun b : Fin n ↦ c b = i), G i :=
    Finset.prod_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]
  rw [hconst, Finset.prod_const, Sym.multiplicity_ofFn]

private lemma card_filter_negSignCount_eq {m n : ℕ} (r : Fin n → Fin m) (v : Fin m → ℕ) :
    (Finset.univ.filter fun δ : Fin n → ℤˣ ↦ negSignCount r δ = v).card =
      ∏ i : Fin m, Nat.choose ((Sym.ofFn r).multiplicity i) (v i) := by
  let F : Fin m → Finset (Fin n) := fun i ↦ Finset.univ.filter fun a : Fin n ↦ r a = i
  let P : Finset (Fin m → Finset (Fin n)) :=
    Fintype.piFinset fun i : Fin m ↦ (F i).powersetCard (v i)
  have hP : P.card = ∏ i : Fin m, Nat.choose ((Sym.ofFn r).multiplicity i) (v i) := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, Sym.multiplicity_ofFn]
  rw [← hP]
  refine Finset.card_bij
    (fun δ _ i ↦ Finset.univ.filter fun a : Fin n ↦ r a = i ∧ δ a = -1) ?_ ?_ ?_
  · intro δ hδ
    have hcount : negSignCount r δ = v := (Finset.mem_filter.mp hδ).2
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · rw [← Finset.filter_filter]
      exact Finset.filter_subset _ _
    · rw [← hcount]
      rfl
  · intro δ₁ _ δ₂ _ heq
    funext a
    have ha : (a ∈ Finset.univ.filter fun x : Fin n ↦ r x = r a ∧ δ₁ x = -1) ↔
        (a ∈ Finset.univ.filter fun x : Fin n ↦ r x = r a ∧ δ₂ x = -1) := by
      rw [congrFun heq (r a)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases Int.units_eq_one_or (δ₁ a) with h1 | h1 <;>
      rcases Int.units_eq_one_or (δ₂ a) with h2 | h2 <;> simp_all
  · intro A hA
    have hA' : ∀ i : Fin m, A i ⊆ F i ∧ (A i).card = v i := by
      intro i
      exact Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hA i)
    let δ : Fin n → ℤˣ := fun a ↦ if a ∈ A (r a) then -1 else 1
    have hfib : ∀ i : Fin m,
        (Finset.univ.filter fun a : Fin n ↦ r a = i ∧ δ a = -1) = A i := by
      intro i
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, δ]
      constructor
      · rintro ⟨rfl, ha⟩
        by_contra hnot
        rw [ite_eq_right hnot] at ha
        exact absurd ha (by decide)
      · intro ha
        have hrai : r a = i := (Finset.mem_filter.mp ((hA' i).1 ha)).2
        refine ⟨hrai, ?_⟩
        rw [hrai, ite_eq_left ha]
    refine ⟨δ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext hfib⟩
    funext i
    simp [negSignCount, hfib i, (hA' i).2]

/-- Characteristic-free ($2^n$-cleared) generalized Glynn / Chin--Huh formula for
`Matrix.repeatedPermanent` over any commutative ring `R` and all `n : ℕ` (including `n = 0`),
summing over the row-multiplicity box `Matrix.glynnBox (Sym.multiplicity s)`. -/
theorem two_pow_mul_repeatedPermanent_eq_glynn {R : Type*} [CommRing R] {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (s t : Sym (Fin m) n) :
    (2 ^ n : R) * U.repeatedPermanent s t =
      ∑ v ∈ glynnBox (Sym.multiplicity s),
        (-1 : R) ^ (∑ i, v i) *
          (∏ i, ((Nat.choose (Sym.multiplicity s i) (v i) : ℕ) : R)) *
          ∏ i, (∑ j, ((Sym.multiplicity s j : ℤ) - 2 * (v j : ℤ)) • U j i) ^
            (Sym.multiplicity t i) := by
  obtain ⟨r, rfl⟩ := Sym.ofFn_surjective s
  obtain ⟨c, rfl⟩ := Sym.ofFn_surjective t
  rw [repeatedPermanent_ofFn, repeatedSubmatrix_def, two_pow_mul_permanent_eq_sum_signVec]
  let G : (Fin m → ℕ) → R := fun v ↦
    (-1 : R) ^ (∑ i, v i) *
      ∏ i, (∑ j, (((Sym.ofFn r).multiplicity j : ℤ) - 2 * (v j : ℤ)) • U j i) ^
        (Sym.ofFn c).multiplicity i
  have hterm : ∀ δ : Fin n → ℤˣ,
      (∏ a : Fin n, ((δ a : ℤ) : R)) *
          (∏ b : Fin n, ∑ a : Fin n, ((δ a : ℤ) : R) * (U.submatrix r c) a b) =
        G (negSignCount r δ) := by
    intro δ
    simp only [Matrix.submatrix_apply, prod_signVec_eq r δ, prod_sum_signVec_mul_eq U r c δ, G]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (fun δ _ ↦ negSignCount_mem_glynnBox r δ)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hconst :
      (∑ δ ∈ Finset.univ.filter (fun δ : Fin n → ℤˣ ↦ negSignCount r δ = v),
          G (negSignCount r δ)) =
        ((Finset.univ.filter (fun δ : Fin n → ℤˣ ↦ negSignCount r δ = v)).card : R) * G v := by
    have h1 :
        (∑ δ ∈ Finset.univ.filter (fun δ : Fin n → ℤˣ ↦ negSignCount r δ = v),
            G (negSignCount r δ)) =
          ∑ _δ ∈ Finset.univ.filter (fun δ : Fin n → ℤˣ ↦ negSignCount r δ = v), G v :=
      Finset.sum_congr rfl fun δ hδ ↦ by rw [(Finset.mem_filter.mp hδ).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  rw [hconst, card_filter_negSignCount_eq r v, Nat.cast_prod]
  simp only [G]
  ring

/-- Dual column-box form of `Matrix.two_pow_mul_repeatedPermanent_eq_glynn`: summing over
`Matrix.glynnBox (Sym.multiplicity t)` with row multiplicities `Sym.multiplicity s` as exponents. -/
theorem two_pow_mul_repeatedPermanent_eq_glynn_col {R : Type*} [CommRing R] {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (s t : Sym (Fin m) n) :
    (2 ^ n : R) * U.repeatedPermanent s t =
      ∑ v ∈ glynnBox (Sym.multiplicity t),
        (-1 : R) ^ (∑ i, v i) *
          (∏ i, ((Nat.choose (Sym.multiplicity t i) (v i) : ℕ) : R)) *
          ∏ i, (∑ j, ((Sym.multiplicity t j : ℤ) - 2 * (v j : ℤ)) • U i j) ^
            (Sym.multiplicity s i) := by
  rw [← repeatedPermanent_transpose]
  exact two_pow_mul_repeatedPermanent_eq_glynn Uᵀ t s

/-- Generalized Glynn / Chin--Huh permanent formula over any field `K` with `(2 : K) ≠ 0`, for
all `n : ℕ` (including `n = 0`). -/
theorem repeatedPermanent_eq_glynn {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) K) (s t : Sym (Fin m) n) :
    U.repeatedPermanent s t =
      ((2 ^ n : K))⁻¹ *
        ∑ v ∈ glynnBox (Sym.multiplicity s),
          (-1 : K) ^ (∑ i, v i) *
            (∏ i, ((Nat.choose (Sym.multiplicity s i) (v i) : ℕ) : K)) *
            ∏ i, (∑ j, ((Sym.multiplicity s j : ℤ) - 2 * (v j : ℤ)) • U j i) ^
              (Sym.multiplicity t i) := by
  rw [← two_pow_mul_repeatedPermanent_eq_glynn U s t, inv_mul_cancel_left₀ (pow_ne_zero n h2)]

/-- Dual column-box form of `Matrix.repeatedPermanent_eq_glynn` over any field `K` with
`(2 : K) ≠ 0`. -/
theorem repeatedPermanent_eq_glynn_col {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) K) (s t : Sym (Fin m) n) :
    U.repeatedPermanent s t =
      ((2 ^ n : K))⁻¹ *
        ∑ v ∈ glynnBox (Sym.multiplicity t),
          (-1 : K) ^ (∑ i, v i) *
            (∏ i, ((Nat.choose (Sym.multiplicity t i) (v i) : ℕ) : K)) *
            ∏ i, (∑ j, ((Sym.multiplicity t j : ℤ) - 2 * (v j : ℤ)) • U i j) ^
              (Sym.multiplicity s i) := by
  rw [← two_pow_mul_repeatedPermanent_eq_glynn_col U s t, inv_mul_cancel_left₀ (pow_ne_zero n h2)]

/-! ### 5. Benchmark evaluations and characteristic-two sharpness witness -/

/-- Positive `Fin 2` benchmark witness over `ℚ`: for an asymmetric $2 \times 2$ matrix `U` with
row multiplicity tuple `s = [0, 0]` (`multiplicity s = (2, 0)`, box size `3 < 4`) and column
multiplicity tuple `t = [0, 1]`, `U.repeatedPermanent s t = 4`, matching both the direct permanent
computation and `Matrix.repeatedPermanent_eq_glynn`, while `U.repeatedPermanent t s = 6`. -/
theorem repeatedPermanent_fin_two_rat_witness :
    let U : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 1 => 2
        | 1, 0 => 3
        | _, _ => 4
    let r : Fin 2 → Fin 2 := fun _ ↦ 0
    let c : Fin 2 → Fin 2 := fun i ↦ i
    let s : Sym (Fin 2) 2 := Sym.ofFn r
    let t : Sym (Fin 2) 2 := Sym.ofFn c
    (glynnBox s.multiplicity).card = 3 ∧
      s.multiplicityFactorial = 2 ∧
      U.repeatedPermanent s t = 4 ∧
      U.repeatedPermanent t s = 6 ∧
      ((2 ^ 2 : ℚ))⁻¹ *
        ∑ v ∈ glynnBox (Sym.multiplicity s),
          (-1 : ℚ) ^ (∑ i, v i) *
            (∏ i, ((Nat.choose (Sym.multiplicity s i) (v i) : ℕ) : ℚ)) *
            ∏ i, (∑ j, ((Sym.multiplicity s j : ℤ) - 2 * (v j : ℤ)) • U j i) ^
              (Sym.multiplicity t i) = 4 := by
  intro U r c s t
  have hs0 : s.multiplicity 0 = 2 := by
    simp [s, r, Sym.multiplicity_ofFn]
  have hs1 : s.multiplicity 1 = 0 := by
    simp [s, r, Sym.multiplicity_ofFn]
  have hcard : (glynnBox s.multiplicity).card = 3 := by
    rw [card_glynnBox, Fin.prod_univ_two, hs0, hs1]
    norm_num
  have hfact : s.multiplicityFactorial = 2 := by
    rw [Sym.multiplicityFactorial_eq_prod_factorial, Fin.prod_univ_two, hs0, hs1]
    norm_num
  have hperm_st : U.repeatedPermanent s t = 4 := by
    rw [repeatedPermanent_ofFn, Matrix.permanent,
      show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    simp only [U, r, c, repeatedSubmatrix_apply, Fin.prod_univ_two, Matrix.of_apply,
      Equiv.Perm.one_apply, Fin.val_zero, Fin.val_one]
    norm_num
  have hperm_ts : U.repeatedPermanent t s = 6 := by
    rw [repeatedPermanent_ofFn, Matrix.permanent,
      show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    simp only [U, r, c, repeatedSubmatrix_apply, Fin.prod_univ_two, Matrix.of_apply,
      Equiv.Perm.one_apply, Fin.val_zero, Fin.val_one]
    norm_num
  refine ⟨hcard, hfact, hperm_st, hperm_ts, ?_⟩
  rw [← repeatedPermanent_eq_glynn (by norm_num : (2 : ℚ) ≠ 0) U s t, hperm_st]

private lemma fin_cons_two {α : Type*} (a b c : α) :
    (Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0)) : Fin 3 → α) 2 = c :=
  rfl

/-- Positive `Fin 3` benchmark witness over `ℚ`: for `m = 3, n = 3` with row multiplicity tuple
`s = [0, 0, 1]` (`multiplicity s = (2, 1, 0)`, box size `6 < 8`) and distinct columns
`t = [0, 1, 2]`, direct evaluation of the generalized Glynn box sum equals `136` and agrees with
`U.repeatedPermanent s t`. -/
theorem repeatedPermanent_fin_three_rat_witness :
    let U : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of fun i j ↦ ((i.1 + 1 + 2 * j.1 : ℕ) : ℚ)
    let r : Fin 3 → Fin 3 := fun i ↦ if i.1 < 2 then 0 else 1
    let c : Fin 3 → Fin 3 := fun i ↦ i
    let s : Sym (Fin 3) 3 := Sym.ofFn r
    let t : Sym (Fin 3) 3 := Sym.ofFn c
    (glynnBox s.multiplicity).card = 6 ∧
      (Finset.univ.filter fun f : Fin 3 → Fin 3 ↦ Sym.ofFn f = s).card = 3 ∧
      ((2 ^ 3 : ℚ))⁻¹ *
        ∑ v ∈ glynnBox (Sym.multiplicity s),
          (-1 : ℚ) ^ (∑ i, v i) *
            (∏ i, ((Nat.choose (Sym.multiplicity s i) (v i) : ℕ) : ℚ)) *
            ∏ i, (∑ j, ((Sym.multiplicity s j : ℤ) - 2 * (v j : ℤ)) • U j i) ^
              (Sym.multiplicity t i) = 136 ∧
      U.repeatedPermanent s t = 136 := by
  intro U r c s t
  have hs0 : s.multiplicity 0 = 2 := by
    rw [Sym.multiplicity_ofFn]
    decide
  have hs1 : s.multiplicity 1 = 1 := by
    rw [Sym.multiplicity_ofFn]
    decide
  have hs2 : s.multiplicity 2 = 0 := by
    rw [Sym.multiplicity_ofFn]
    decide
  have ht0 : t.multiplicity 0 = 1 := by
    rw [Sym.multiplicity_ofFn]
    decide
  have ht1 : t.multiplicity 1 = 1 := by
    rw [Sym.multiplicity_ofFn]
    decide
  have ht2 : t.multiplicity 2 = 1 := by
    rw [Sym.multiplicity_ofFn]
    decide
  have hcard : (glynnBox s.multiplicity).card = 6 := by
    rw [card_glynnBox, Fin.prod_univ_three, hs0, hs1, hs2]
    norm_num
  have hmult : (Finset.univ.filter fun f : Fin 3 → Fin 3 ↦ Sym.ofFn f = s).card = 3 := by
    rw [Sym.card_filter_sym_ofFn_eq, Sym.multiplicityFactorial_eq_prod_factorial,
      Fin.prod_univ_three, hs0, hs1, hs2]
    decide
  have hglynn :
      ((2 ^ 3 : ℚ))⁻¹ *
        ∑ v ∈ glynnBox (Sym.multiplicity s),
          (-1 : ℚ) ^ (∑ i, v i) *
            (∏ i, ((Nat.choose (Sym.multiplicity s i) (v i) : ℕ) : ℚ)) *
            ∏ i, (∑ j, ((Sym.multiplicity s j : ℤ) - 2 * (v j : ℤ)) • U j i) ^
              (Sym.multiplicity t i) = 136 := by
    simp_rw [sum_glynnBox_succ, sum_glynnBox_fin_zero]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs0, hs1, hs2,
      ht0, ht1, ht2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Fin.sum_univ_three, Fin.prod_univ_three, Fin.cons_zero, fin_cons_two,
      U, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  refine ⟨hcard, hmult, hglynn, ?_⟩
  rw [repeatedPermanent_eq_glynn (by norm_num : (2 : ℚ) ≠ 0) U s t, hglynn]

/-- Boundary benchmark witness at `n = 0` over `ℚ`: the Glynn box has cardinality `1` and the
generalized Glynn formula evaluates to `1 = U.repeatedPermanent s t`. -/
theorem repeatedPermanent_zero_rat_witness :
    let U : Matrix (Fin 2) (Fin 2) ℚ := 1
    let s : Sym (Fin 2) 0 := Sym.ofFn Fin.elim0
    let t : Sym (Fin 2) 0 := Sym.ofFn Fin.elim0
    (glynnBox s.multiplicity).card = 1 ∧
      ((2 ^ 0 : ℚ))⁻¹ *
        ∑ v ∈ glynnBox (Sym.multiplicity s),
          (-1 : ℚ) ^ (∑ i, v i) *
            (∏ i, ((Nat.choose (Sym.multiplicity s i) (v i) : ℕ) : ℚ)) *
            ∏ i, (∑ j, ((Sym.multiplicity s j : ℤ) - 2 * (v j : ℤ)) • U j i) ^
              (Sym.multiplicity t i) = 1 := by
  intro U s t
  have hcard : (glynnBox s.multiplicity).card = 1 := by
    simp [card_glynnBox]
  refine ⟨hcard, ?_⟩
  rw [← repeatedPermanent_eq_glynn (by norm_num : (2 : ℚ) ≠ 0) U s t, repeatedPermanent_zero]

/-- Characteristic-two sharpness witness: over `ZMod 2`, `(2 : ZMod 2) = 0`, whereas the
$2 \times 2$ identity matrix has `(1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).repeatedPermanent t t = 1`
(which is nonzero) for `t = Sym.ofFn id`, showing that `(2 : K) ≠ 0` is essential for dividing by
`2 ^ n` in `Matrix.repeatedPermanent_eq_glynn`. Moreover, for `s = Sym.ofFn (fun _ : Fin 2 ↦ 0)`,
`(1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).repeatedPermanent s s = 0` because `2! = 0` in `ZMod 2`. -/
theorem repeatedPermanent_fin_two_zmod_two_sharpness :
    let s : Sym (Fin 2) 2 := Sym.ofFn (fun _ : Fin 2 ↦ 0)
    let t : Sym (Fin 2) 2 := Sym.ofFn (fun i : Fin 2 ↦ i)
    (2 : ZMod 2) = 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).repeatedPermanent t t = 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).repeatedPermanent t t ≠ 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).repeatedPermanent s s = 0 := by
  intro s t
  have ht_fact : t.multiplicityFactorial = 1 :=
    Sym.multiplicityFactorial_ofFn_of_injective fun _ _ h ↦ h
  have hs_fact : s.multiplicityFactorial = 2 := by
    simp [s]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [repeatedPermanent_one, ite_eq_left rfl, ht_fact, Nat.cast_one]
  · rw [repeatedPermanent_one, ite_eq_left rfl, ht_fact, Nat.cast_one]
    decide
  · rw [repeatedPermanent_one, ite_eq_left rfl, hs_fact]
    decide

end Matrix
