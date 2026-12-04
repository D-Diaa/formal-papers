/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Combinatorial Hecke Theory on Rank-$r$ Lattices

Pure algebraic and combinatorial theory of Grassmannian subspace counts `c_{r, i}(P)`, lattice
Hecke correspondences `T_{𝔭, i}` over a PID `A`, and commutativity of divisor Hecke operators on
`RankLattice A V r →₀ ℤ`. The split-lattice Type 1 / Type 2 boundary decomposition lives in
`PaperLib.NumberTheory.DrinfeldModular.ShimuraHeckeSplit`.

## Main declarations

* **Grassmannian cardinalities**: `DrinfeldModular.grassmannCard`,
  `DrinfeldModular.grassmannCard_mul_prod_eq`, `DrinfeldModular.grassmannCard_rec`,
  `DrinfeldModular.grassmannCard_symm`, `DrinfeldModular.grassmannCard_modEq_one`,
  `DrinfeldModular.grassmannCard_cast_eq_one`, `DrinfeldModular.card_subspace_finrank_eq`,
  `DrinfeldModular.card_subspace_containing_eq`.
* **Rank-$r$ lattices & Hecke superlattices**: `DrinfeldModular.IsRankLattice`,
  `DrinfeldModular.RankLattice`, `DrinfeldModular.invSmulLattice`,
  `DrinfeldModular.heckeSuperlatticeEquivSubspace`, `DrinfeldModular.heckeSuperlattices`,
  `DrinfeldModular.card_heckeSuperlattices`, `DrinfeldModular.heckeSuperlattices_zero`,
  `DrinfeldModular.heckeSuperlattices_rank`, `DrinfeldModular.card_heckeSuperlattices_mem_of_mem`,
  `DrinfeldModular.card_heckeSuperlattices_mem_of_notMem`.
* **Divisor Hecke operators & commutativity**: `DrinfeldModular.heckeDivisorOp`,
  `DrinfeldModular.heckeDivisorOp_zero`, `DrinfeldModular.commute_heckeDivisorOp`.
-/

@[expose] public section

namespace DrinfeldModular

open scoped Pointwise

/-! ### Part 1: Grassmannian cardinalities `c_{r, i}(P)` -/

section GrassmannCard

/-- Gaussian binomial coefficient `c_{r, i}(P)`, counting `i`-dimensional subspaces of an
`r`-dimensional vector space over a finite field of order `P`. -/
def grassmannCard (P : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, i + 1 => grassmannCard P r (i + 1) + P ^ (r - i) * grassmannCard P r i

lemma grassmannCard_def (P r i : ℕ) :
    grassmannCard P r i =
      match r, i with
      | _, 0 => 1
      | 0, _ + 1 => 0
      | r' + 1, i' + 1 =>
        grassmannCard P r' (i' + 1) + P ^ (r' - i') * grassmannCard P r' i' := by
  cases r <;> cases i <;> rfl

@[simp, grind =] theorem grassmannCard_zero_right (P r : ℕ) : grassmannCard P r 0 = 1 := by
  cases r <;> rfl

@[simp, grind =] theorem grassmannCard_zero_left_succ (P i : ℕ) :
    grassmannCard P 0 (i + 1) = 0 := rfl

@[simp] theorem grassmannCard_succ_succ (P r i : ℕ) :
    grassmannCard P (r + 1) (i + 1) =
      grassmannCard P r (i + 1) + P ^ (r - i) * grassmannCard P r i := rfl

@[simp] theorem grassmannCard_eq_zero_of_lt {P r i : ℕ} (h : r < i) :
    grassmannCard P r i = 0 := by
  induction r generalizing i with
  | zero => cases i with | zero => omega | succ _ => rfl
  | succ r ih =>
    cases i with
    | zero => omega
    | succ i => rw [grassmannCard_succ_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

@[simp, grind =] theorem grassmannCard_self (P r : ℕ) : grassmannCard P r r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [grassmannCard_succ_succ, grassmannCard_eq_zero_of_lt (Nat.lt_succ_self r),
      Nat.sub_self, pow_zero, one_mul, zero_add, ih]

theorem grassmannCard_one_right (P r : ℕ) :
    grassmannCard P r 1 = ∑ j ∈ Finset.range r, P ^ j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [grassmannCard_succ_succ, grassmannCard_zero_right, Nat.sub_zero, mul_one, ih,
      Finset.sum_range_succ]

/-- Gaussian Pascal recursion `c_{r, i}(P) = c_{r-1, i}(P) + P^{r-i} c_{r-1, i-1}(P)`. -/
theorem grassmannCard_rec {P r i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) :
    grassmannCard P r i =
      grassmannCard P (r - 1) i + P ^ (r - i) * grassmannCard P (r - 1) (i - 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp [grassmannCard_succ_succ, Nat.succ_sub_succ]

/-- Alternative Gaussian Pascal recursion `c_{r, i}(P) = P^i c_{r-1, i}(P) + c_{r-1, i-1}(P)`. -/
theorem grassmannCard_rec_alt {P r i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) :
    grassmannCard P r i =
      P ^ i * grassmannCard P (r - 1) i + grassmannCard P (r - 1) (i - 1) := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [Nat.add_sub_cancel]
    by_cases h0 : i' = 0
    · subst h0
      simp only [grassmannCard_one_right, pow_one, Nat.succ_eq_add_one, zero_add, Nat.sub_self,
        grassmannCard_zero_right]
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' P j
    · by_cases htop : i' + 1 = r + 1
      · obtain rfl : i' = r := by omega
        simp
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        have ih1 := ih (by omega : 1 ≤ i' + 1) (by omega)
        have ih0 := ih (Nat.one_le_iff_ne_zero.mpr h0) (by omega)
        have hexp := grassmannCard_rec (P := P) (r := r' + 1) (i := i')
          (Nat.one_le_iff_ne_zero.mpr h0) (by omega)
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih1 ih0 hexp ⊢
        have hpow : P ^ (r' + 1 - i') * P ^ i' = P ^ (i' + 1) * P ^ (r' - i') := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        calc grassmannCard P (r' + 1 + 1) (i' + 1)
            = grassmannCard P (r' + 1) (i' + 1) +
                P ^ (r' + 1 - i') * grassmannCard P (r' + 1) i' := by rw [grassmannCard_succ_succ]
          _ = (P ^ (i' + 1) * grassmannCard P r' (i' + 1) + grassmannCard P r' i') +
                P ^ (r' + 1 - i') *
                  (P ^ i' * grassmannCard P r' i' + grassmannCard P r' (i' - 1)) := by rw [ih1, ih0]
          _ = P ^ (i' + 1) * grassmannCard P r' (i' + 1) +
                (P ^ (r' + 1 - i') * P ^ i') * grassmannCard P r' i' +
                (grassmannCard P r' i' + P ^ (r' + 1 - i') * grassmannCard P r' (i' - 1)) := by ring
          _ = P ^ (i' + 1) * grassmannCard P (r' + 1) (i' + 1) +
                grassmannCard P (r' + 1) i' := by rw [hpow, ← hexp, grassmannCard_succ_succ]; ring

/-- Symmetry of Gaussian binomial coefficients: `c_{r, i}(P) = c_{r, r - i}(P)` for `i ≤ r`. -/
theorem grassmannCard_symm {P r i : ℕ} (hir : i ≤ r) :
    grassmannCard P r i = grassmannCard P r (r - i) := by
  induction r generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ r ih =>
    cases i with
    | zero => simp
    | succ i =>
      by_cases hEq : i = r
      · subst hEq; simp
      · have hsub : r + 1 - (i + 1) = r - i := by omega
        rw [hsub, grassmannCard_succ_succ,
          grassmannCard_rec_alt (r := r + 1) (i := r - i) (by omega) (by omega)]
        simp only [Nat.add_sub_cancel]
        rw [ih (by omega : i + 1 ≤ r), ih (by omega : i ≤ r),
          show r - (i + 1) = r - i - 1 by omega, add_comm]

/-- Exact product formula for Gaussian binomial coefficients:
`c_{r, i}(P) * ∏_{j < i} (P^i - P^j) = ∏_{j < i} (P^r - P^j)` for `i ≤ r`. -/
theorem grassmannCard_mul_prod_eq {P r i : ℕ} (hir : i ≤ r) :
    grassmannCard P r i * ∏ j ∈ Finset.range i, (P ^ i - P ^ j) =
      ∏ j ∈ Finset.range i, (P ^ r - P ^ j) := by
  induction r generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp
  | succ r ih =>
    cases i with
    | zero => simp
    | succ i =>
      by_cases hP : P = 0
      · subst hP
        have h0 : ∀ m, ∏ j ∈ Finset.range (i + 1), (0 ^ (m + 1) - 0 ^ j) = 0 := fun m ↦
          Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ i)) (by simp)
        rw [h0 i, h0 r, mul_zero]
      · have hPpos : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr hP
        have hshift : ∀ m k, ∏ j ∈ Finset.range (k + 1), (P ^ (m + 1) - P ^ j) =
            (P ^ (m + 1) - 1) * P ^ k * ∏ j ∈ Finset.range k, (P ^ m - P ^ j) := fun m k ↦ by
          rw [Finset.prod_range_succ', pow_zero, mul_comm _ (P ^ (m + 1) - 1), mul_assoc]
          congr 1
          rw [Finset.prod_congr rfl fun j _ ↦ by
                rw [pow_succ', pow_succ', ← Nat.mul_sub_left_distrib],
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        by_cases hEq : i = r
        · subst hEq; rw [grassmannCard_self, one_mul]
        · have ih1 := ih (by omega : i + 1 ≤ r); have ih0 := ih (by omega : i ≤ r)
          have halt := grassmannCard_rec_alt (P := P) (r := r + 1) (i := i + 1)
            (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at halt
          rw [halt, add_mul, mul_assoc, ih1, hshift i i, hshift r i,
            Finset.prod_range_succ (fun j ↦ P ^ r - P ^ j) i]
          have hlin : P ^ (i + 1) * (P ^ r - P ^ i) + (P ^ (i + 1) - 1) * P ^ i =
              (P ^ (r + 1) - 1) * P ^ i := by
            have h1 : P ^ i ≤ P ^ r := Nat.pow_le_pow_right hPpos (by omega)
            have h2 : 1 ≤ P ^ (i + 1) := Nat.one_le_pow _ _ hPpos
            have h3 : 1 ≤ P ^ (r + 1) := Nat.one_le_pow _ _ hPpos
            zify [h1, h2, h3]; ring
          have := congrArg ((P ^ (i + 1) - 1) * P ^ i * ·) ih0
          rw [← hlin]; linarith

/-- Prime-power congruence for Gaussian binomial coefficients: if `p ∣ P` and `i ≤ r`, then
`c_{r, i}(P) ≡ 1 [MOD p]`. -/
theorem grassmannCard_modEq_one {p P r i : ℕ} (hp : p ∣ P) (hir : i ≤ r) :
    grassmannCard P r i ≡ 1 [MOD p] := by
  induction r generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [Nat.ModEq]
  | succ r ih =>
    cases i with
    | zero => simp [Nat.ModEq]
    | succ i =>
      by_cases hEq : i = r
      · subst hEq; simp [Nat.ModEq]
      · rw [grassmannCard_succ_succ]
        simpa using (ih (by omega)).add (Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_of_dvd_left (dvd_pow hp (by omega)) _))

/-- In any semiring `R` of characteristic `p` dividing `P`, `(grassmannCard P r i : R) = 1`. -/
theorem grassmannCard_cast_eq_one {R : Type*} [Semiring R] {p P r i : ℕ} [CharP R p]
    (hp : p ∣ P) (hir : i ≤ r) : (grassmannCard P r i : R) = 1 := by
  have hmod := grassmannCard_modEq_one hp hir
  have h1 : (grassmannCard P r i : R) = ((1 : ℕ) : R) := by
    rw [← Nat.mod_add_div (grassmannCard P r i) p, ← Nat.mod_add_div 1 p, hmod]; simp
  simpa using h1

/-- The number of `i`-dimensional subspaces of a finite-dimensional `k`-space `V` equals
`grassmannCard (Nat.card k) (Module.finrank k V) i`. -/
theorem card_subspace_finrank_eq {k V : Type*} [Field k] [Finite k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (i : ℕ) :
    Nat.card {W : Submodule k V // Module.finrank k W = i} =
      grassmannCard (Nat.card k) (Module.finrank k V) i := by
  classical
  have : Fintype k := Fintype.ofFinite k
  have : Finite V := Module.finite_of_finite k
  have : Fintype V := Fintype.ofFinite V
  set q := Nat.card k; set r := Module.finrank k V
  by_cases hir : i ≤ r
  · let spanMap : {s : Fin i → V // LinearIndependent k s} →
        {W : Submodule k V // Module.finrank k W = i} :=
      fun s ↦ ⟨Submodule.span k (Set.range s.1), by rw [finrank_span_eq_card s.2, Fintype.card_fin]⟩
    have hfiber : ∀ W, Nat.card {s // spanMap s = W} = ∏ j ∈ Finset.range i, (q ^ i - q ^ j) := by
      intro W
      have e : {s // spanMap s = W} ≃ {t : Fin i → W.1 // LinearIndependent k t} :=
        { toFun := fun ⟨⟨s, hs⟩, hW⟩ ↦
            ⟨fun j ↦ ⟨s j, (congrArg Subtype.val hW) ▸ Submodule.subset_span ⟨j, rfl⟩⟩,
              hs.of_comp W.1.subtype⟩
          invFun := fun ⟨t, ht⟩ ↦
            ⟨⟨W.1.subtype ∘ t, ht.map' W.1.subtype W.1.ker_subtype⟩, Subtype.ext <|
              Submodule.eq_of_le_of_finrank_eq
                (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ (t j).2))
                (by rw [finrank_span_eq_card (ht.map' W.1.subtype W.1.ker_subtype),
                      Fintype.card_fin, W.2])⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e]
      have : Finite W.1 := Subtype.finite
      have hcard := card_linearIndependent (K := k) (V := W.1) (k := i) (le_of_eq W.2.symm)
      rw [W.2, ← Nat.card_eq_fintype_card] at hcard
      rw [hcard, Fin.prod_univ_eq_prod_range (fun j ↦ q ^ i - q ^ j)]
    have : Fintype {s : Fin i → V // LinearIndependent k s} := Fintype.ofFinite _
    have : Fintype {W : Submodule k V // Module.finrank k W = i} := Fintype.ofFinite _
    have hsum : Nat.card {s : Fin i → V // LinearIndependent k s} =
        Nat.card {W : Submodule k V // Module.finrank k W = i} *
          ∏ j ∈ Finset.range i, (q ^ i - q ^ j) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hpart := Finset.card_eq_sum_card_fiberwise (f := spanMap)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ] at hpart
      rw [hpart, Finset.sum_congr rfl fun W _ ↦ by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hfiber W],
        Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have htotal : Nat.card {s : Fin i → V // LinearIndependent k s} =
        ∏ j ∈ Finset.range i, (q ^ r - q ^ j) := by
      have hcard := card_linearIndependent (K := k) (V := V) (k := i) hir
      rw [← Nat.card_eq_fintype_card] at hcard
      rw [hcard, Fin.prod_univ_eq_prod_range (fun j ↦ q ^ r - q ^ j)]
    have hpos : 0 < ∏ j ∈ Finset.range i, (q ^ i - q ^ j) :=
      Finset.prod_pos fun j hj ↦ Nat.sub_pos_of_lt <| Nat.pow_lt_pow_right
        (by change 1 < Nat.card k; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card)
        (Finset.mem_range.mp hj)
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [← hsum, htotal, grassmannCard_mul_prod_eq hir])
  · push Not at hir; rw [grassmannCard_eq_zero_of_lt hir]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨W, hW⟩ ↦ absurd (hW ▸ Submodule.finrank_le W)
      (not_le_of_gt hir)⟩)

private lemma finrank_map_mkQ_of_le {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {L W : Submodule k V} (hLW : L ≤ W) :
    Module.finrank k (W.map L.mkQ) + Module.finrank k L = Module.finrank k W := by
  have hker : LinearMap.ker (L.mkQ.domRestrict W) = L.comap W.subtype := by
    ext ⟨_, _⟩; simp [Submodule.Quotient.mk_eq_zero]
  have hrange : LinearMap.range (L.mkQ.domRestrict W) = W.map L.mkQ := by ext _; simp
  have hrn := LinearMap.finrank_range_add_finrank_ker (L.mkQ.domRestrict W)
  rwa [hrange, hker, (Submodule.comapSubtypeEquivOfLe hLW).finrank_eq] at hrn

private noncomputable def equivSubspaceQuotient {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (L : Submodule k V) {a : ℕ}
    (ha : Module.finrank k L ≤ a) :
    {W : Submodule k V // L ≤ W ∧ Module.finrank k W = a} ≃
      {U : Submodule k (V ⧸ L) // Module.finrank k U = a - Module.finrank k L} :=
  { toFun := fun ⟨W, hLW, hW⟩ ↦
      ⟨W.map L.mkQ, by have := finrank_map_mkQ_of_le hLW; omega⟩
    invFun := fun ⟨U, hU⟩ ↦
      have hLW : L ≤ U.comap L.mkQ := fun x hx ↦ by
        change L.mkQ x ∈ U
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hx]; exact U.zero_mem
      ⟨U.comap L.mkQ, hLW, by
        have h := finrank_map_mkQ_of_le hLW
        rw [Submodule.map_comap_eq_of_surjective L.mkQ_surjective U] at h; omega⟩
    left_inv := fun ⟨W, hLW, _⟩ ↦ Subtype.ext <| by
      change (W.map L.mkQ).comap L.mkQ = W
      rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hLW]
    right_inv := fun ⟨U, _⟩ ↦ Subtype.ext <|
      Submodule.map_comap_eq_of_surjective L.mkQ_surjective U }

/-- Incidence count: for `v ≠ 0` and `1 ≤ i`, the number of `i`-dimensional subspaces containing
`v` equals `grassmannCard (Nat.card k) (Module.finrank k V - 1) (i - 1)`. -/
theorem card_subspace_containing_eq {k V : Type*} [Field k] [Finite k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {v : V} (hv : v ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    Nat.card {W : Submodule k V // Module.finrank k W = i ∧ v ∈ W} =
      grassmannCard (Nat.card k) (Module.finrank k V - 1) (i - 1) := by
  let L : Submodule k V := k ∙ v
  have hL : Module.finrank k L = 1 := finrank_span_singleton hv
  have e₀ : {W : Submodule k V // Module.finrank k W = i ∧ v ∈ W} ≃
      {W : Submodule k V // L ≤ W ∧ Module.finrank k W = i} :=
    Equiv.subtypeEquivRight fun W ↦ by
      rw [Submodule.span_singleton_le_iff_mem, and_comm]
  have hQ : Module.finrank k (V ⧸ L) = Module.finrank k V - 1 := by
    have := Submodule.finrank_quotient_add_finrank L; omega
  rw [Nat.card_congr (e₀.trans (equivSubspaceQuotient L (hL ▸ hi))),
    card_subspace_finrank_eq, hQ, hL]

end GrassmannCard

/-! ### Part 2: Rank-$r$ `A`-lattices and Hecke superlattices `T_{𝔭, i}(Λ)` -/

section RankLattice

variable (A : Type*) [CommRing A] {V : Type*} [AddCommGroup V] [Module A V]

/-- Predicate asserting that `Λ ≤ V` is a finitely generated free `A`-module of rank `r`. -/
def IsRankLattice (r : ℕ) (Λ : Submodule A V) : Prop :=
  Module.Free A Λ ∧ Module.Finite A Λ ∧ Module.finrank A Λ = r

lemma isRankLattice_def (r : ℕ) (Λ : Submodule A V) :
    IsRankLattice A r Λ ↔ Module.Free A Λ ∧ Module.Finite A Λ ∧ Module.finrank A Λ = r := Iff.rfl

@[simp, grind =] theorem isRankLattice_iff (r : ℕ) (Λ : Submodule A V) :
    IsRankLattice A r Λ ↔ Module.Free A Λ ∧ Module.Finite A Λ ∧ Module.finrank A Λ = r := Iff.rfl

end RankLattice

/-- The type of rank-`r` free `A`-lattices inside an `A`-module `V`. -/
abbrev RankLattice (A : Type*) [CommRing A] (V : Type*) [AddCommGroup V] [Module A V] (r : ℕ) :=
  {Λ : Submodule A V // IsRankLattice A r Λ}

/-- The scaled superlattice `π⁻¹ • Λ` of an `A`-submodule `Λ ≤ V` for `π ∈ A`. -/
noncomputable def invSmulLattice {A : Type*} [CommRing A] (K : Type*) [Field K] [Algebra A K]
    {V : Type*} [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V]
    (π : A) (Λ : Submodule A V) : Submodule A V :=
  (algebraMap A K π)⁻¹ • Λ

section InvSmul

variable {A K V : Type*} [CommRing A] [Field K] [Algebra A K]
  [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V]

lemma invSmulLattice_def (π : A) (Λ : Submodule A V) :
    invSmulLattice K π Λ = (algebraMap A K π)⁻¹ • Λ := rfl

section FractionRing

variable [IsFractionRing A K]

lemma algebraMap_ne_zero_of_ne_zero {a : A} (ha : a ≠ 0) : algebraMap A K a ≠ 0 :=
  (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr ha

@[simp] theorem mem_invSmulLattice_iff {π : A} (hπ : π ≠ 0) {Λ : Submodule A V} {x : V} :
    x ∈ invSmulLattice K π Λ ↔ π • x ∈ Λ := by
  have hπK := algebraMap_ne_zero_of_ne_zero (K := K) hπ
  rw [invSmulLattice_def, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ by
      rwa [← algebraMap_smul K π, smul_smul, mul_inv_cancel₀ hπK, one_smul],
    fun hx ↦ ⟨π • x, hx, by rw [← algebraMap_smul K π, smul_smul, inv_mul_cancel₀ hπK, one_smul]⟩⟩

theorem le_invSmulLattice {π : A} (hπ : π ≠ 0) (Λ : Submodule A V) :
    Λ ≤ invSmulLattice K π Λ := fun _ hx ↦
  (mem_invSmulLattice_iff (K := K) hπ).mpr (Λ.smul_mem π hx)

theorem invSmulLattice_mono {π : A} (hπ : π ≠ 0) {Λ₁ Λ₂ : Submodule A V} (h : Λ₁ ≤ Λ₂) :
    invSmulLattice K π Λ₁ ≤ invSmulLattice K π Λ₂ := fun _ hx ↦
  (mem_invSmulLattice_iff (K := K) hπ).mpr (h ((mem_invSmulLattice_iff (K := K) hπ).mp hx))

/-- Scalar multiplication by `(algebraMap A K π)⁻¹` gives `Λ ≃ₗ[A] invSmulLattice K π Λ`. -/
noncomputable def invSmulLatticeEquiv {π : A} (hπ : π ≠ 0) (Λ : Submodule A V) :
    Λ ≃ₗ[A] invSmulLattice K π Λ :=
  have hπK := algebraMap_ne_zero_of_ne_zero (K := K) hπ
  { toFun := fun x ↦ ⟨(algebraMap A K π)⁻¹ • (x : V), (mem_invSmulLattice_iff (K := K) hπ).mpr <| by
      rw [← algebraMap_smul K π, smul_smul, mul_inv_cancel₀ hπK, one_smul]; exact x.2⟩
    invFun := fun y ↦ ⟨π • (y : V), (mem_invSmulLattice_iff (K := K) hπ).mp y.2⟩
    map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
    map_smul' := fun a _ ↦ Subtype.ext <| by
      simp only [RingHom.id_apply, SetLike.val_smul]
      rw [← algebraMap_smul K a, smul_smul, mul_comm, ← smul_smul, algebraMap_smul]
    left_inv := fun _ ↦ Subtype.ext <| by
      simp only [← algebraMap_smul K π, smul_smul, mul_inv_cancel₀ hπK, one_smul]
    right_inv := fun _ ↦ Subtype.ext <| by
      simp only [← algebraMap_smul K π, smul_smul, inv_mul_cancel₀ hπK, one_smul] }

theorem isRankLattice_invSmulLattice {r : ℕ} {π : A} (hπ : π ≠ 0) {Λ : Submodule A V}
    (hΛ : IsRankLattice A r Λ) : IsRankLattice A r (invSmulLattice K π Λ) := by
  have e := invSmulLatticeEquiv (K := K) hπ Λ
  have : Module.Free A Λ := hΛ.1; have : Module.Finite A Λ := hΛ.2.1
  exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e, e.finrank_eq.symm.trans hΛ.2.2⟩

/-- The quotient `(π⁻¹ • Λ) / Λ` is annihilated by `π`. -/
lemma isTorsionBy_latticeQuotient {π : A} (hπ : π ≠ 0) (Λ : Submodule A V) :
    Module.IsTorsionBy A
      ((invSmulLattice K π Λ) ⧸ Λ.comap (invSmulLattice K π Λ).subtype) π := by
  rw [Module.isTorsionBy_quotient_iff]
  intro ⟨x, hx⟩
  change π • x ∈ Λ
  exact (mem_invSmulLattice_iff (K := K) hπ).mp hx

/-- Canonical `A ⧸ Ideal.span {π}`-module structure on `(π⁻¹ • Λ) / Λ`. -/
@[instance_reducible]
noncomputable def latticeQuotientModule {π : A} (hπ : π ≠ 0) (Λ : Submodule A V) :
    Module (A ⧸ Ideal.span {π})
      ((invSmulLattice K π Λ) ⧸ Λ.comap (invSmulLattice K π Λ).subtype) :=
  (isTorsionBy_latticeQuotient (K := K) hπ Λ).module

/-- The `(A ⧸ (π))`-subspace of `(π⁻¹ • Λ) / Λ` spanned by `Λ' ∩ (π⁻¹ • Λ)` modulo `Λ`. -/
noncomputable def superlatticeSubspace {π : A} (hπ : π ≠ 0) (Λ Λ' : Submodule A V) :
    let _ := latticeQuotientModule (K := K) hπ Λ
    Submodule (A ⧸ Ideal.span {π})
      ((invSmulLattice K π Λ) ⧸ Λ.comap (invSmulLattice K π Λ).subtype) :=
  let _ := latticeQuotientModule (K := K) hπ Λ
  have htor := isTorsionBy_latticeQuotient (K := K) hπ Λ
  let qMap := (Λ.comap (invSmulLattice K π Λ).subtype).mkQ
  { carrier := qMap '' (Λ'.comap (invSmulLattice K π Λ).subtype : Set _)
    add_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, add_mem hx hy, map_add qMap x y⟩
    zero_mem' := ⟨0, zero_mem _, map_zero qMap⟩
    smul_mem' := by
      rintro c _ ⟨x, hx, rfl⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨a • x, Submodule.smul_mem _ a hx, by
        rw [map_smul]; exact (Module.IsTorsionBy.mk_smul htor a (qMap x)).symm⟩ }

/-- Lift an `(A ⧸ (π))`-subspace `W ≤ (π⁻¹ • Λ) / Λ` back to an intermediate `A`-submodule. -/
noncomputable def subspaceToSuperlattice {π : A} (hπ : π ≠ 0) (Λ : Submodule A V)
    (W : let _ := latticeQuotientModule (K := K) hπ Λ
      Submodule (A ⧸ Ideal.span {π})
        ((invSmulLattice K π Λ) ⧸ Λ.comap (invSmulLattice K π Λ).subtype)) :
    Submodule A V :=
  let _ := latticeQuotientModule (K := K) hπ Λ
  have htor := isTorsionBy_latticeQuotient (K := K) hπ Λ
  let qMap := (Λ.comap (invSmulLattice K π Λ).subtype).mkQ
  ({ carrier := qMap ⁻¹' (W : Set _)
     add_mem' := fun hx hy ↦ by change qMap (_ + _) ∈ W; rw [map_add]; exact W.add_mem hx hy
     zero_mem' := by change qMap 0 ∈ W; rw [map_zero]; exact W.zero_mem
     smul_mem' := fun a x hx ↦ by
       change qMap (a • x) ∈ W
       rw [map_smul, ← Module.IsTorsionBy.mk_smul htor a (qMap x)]; exact W.smul_mem _ hx } :
    Submodule A (invSmulLattice K π Λ)).map (invSmulLattice K π Λ).subtype

theorem mem_superlatticeSubspace_mk_iff {π : A} (hπ : π ≠ 0) {Λ Λ' : Submodule A V}
    (hle₁ : Λ ≤ Λ') (x : invSmulLattice K π Λ) :
    let _ := latticeQuotientModule (K := K) hπ Λ
    (Λ.comap (invSmulLattice K π Λ).subtype).mkQ x ∈ superlatticeSubspace (K := K) hπ Λ Λ' ↔
      (x : V) ∈ Λ' := by
  intro _
  refine ⟨fun ⟨z, hzΛ', hzx⟩ ↦ ?_, fun hx' ↦ ⟨x, hx', rfl⟩⟩
  have hsub : (x : V) - z.1 ∈ Λ :=
    (Submodule.Quotient.mk_eq_zero (Λ.comap (invSmulLattice K π Λ).subtype)).mp <| by
      change (Λ.comap (invSmulLattice K π Λ).subtype).mkQ (x - z) = 0
      rw [map_sub, sub_eq_zero]; exact hzx.symm
  exact (show ((x : V) - z.1) + z.1 = (x : V) by abel) ▸ add_mem (hle₁ hsub) hzΛ'

theorem le_subspaceToSuperlattice {π : A} (hπ : π ≠ 0) (Λ : Submodule A V)
    (W : let _ := latticeQuotientModule (K := K) hπ Λ
      Submodule (A ⧸ Ideal.span {π})
        ((invSmulLattice K π Λ) ⧸ Λ.comap (invSmulLattice K π Λ).subtype)) :
    Λ ≤ subspaceToSuperlattice (K := K) hπ Λ W := fun x hx ↦
  ⟨⟨x, le_invSmulLattice (K := K) hπ Λ hx⟩, by
    let _ := latticeQuotientModule (K := K) hπ Λ
    change (Λ.comap (invSmulLattice K π Λ).subtype).mkQ ⟨x, _⟩ ∈ W
    rw [Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero (Λ.comap (invSmulLattice K π Λ).subtype)).mpr hx]
    exact W.zero_mem, rfl⟩

theorem subspaceToSuperlattice_le {π : A} (hπ : π ≠ 0) (Λ : Submodule A V)
    (W : let _ := latticeQuotientModule (K := K) hπ Λ
      Submodule (A ⧸ Ideal.span {π})
        ((invSmulLattice K π Λ) ⧸ Λ.comap (invSmulLattice K π Λ).subtype)) :
    subspaceToSuperlattice (K := K) hπ Λ W ≤ invSmulLattice K π Λ := fun _ ⟨y, _, hyx⟩ ↦ hyx ▸ y.2

theorem subspaceToSuperlattice_superlatticeSubspace {π : A} (hπ : π ≠ 0)
    {Λ Λ' : Submodule A V} (hle₁ : Λ ≤ Λ') (hle₂ : Λ' ≤ invSmulLattice K π Λ) :
    subspaceToSuperlattice (K := K) hπ Λ (superlatticeSubspace (K := K) hπ Λ Λ') = Λ' := by
  ext x
  exact ⟨fun ⟨y, hyW, hyx⟩ ↦ hyx ▸ (mem_superlatticeSubspace_mk_iff (K := K) hπ hle₁ y).mp hyW,
    fun hx ↦ ⟨⟨x, hle₂ hx⟩, ⟨⟨x, hle₂ hx⟩, hx, rfl⟩, rfl⟩⟩

theorem superlatticeSubspace_subspaceToSuperlattice {π : A} (hπ : π ≠ 0) (Λ : Submodule A V)
    (W : let _ := latticeQuotientModule (K := K) hπ Λ
      Submodule (A ⧸ Ideal.span {π})
        ((invSmulLattice K π Λ) ⧸ Λ.comap (invSmulLattice K π Λ).subtype)) :
    superlatticeSubspace (K := K) hπ Λ (subspaceToSuperlattice (K := K) hπ Λ W) = W := by
  let _ := latticeQuotientModule (K := K) hπ Λ
  ext y; obtain ⟨x, rfl⟩ := (Λ.comap (invSmulLattice K π Λ).subtype).mkQ_surjective y
  have hiff := mem_superlatticeSubspace_mk_iff (K := K) hπ
    (le_subspaceToSuperlattice (K := K) hπ Λ W) x
  dsimp only at hiff; rw [hiff]
  exact ⟨fun ⟨z, hzW, hzx⟩ ↦ (Subtype.ext hzx : z = x) ▸ hzW, fun hxW ↦ ⟨x, hxW, rfl⟩⟩

/-- Canonical additive equivalence `(Λ' ⧸ Λ) ≃+ superlatticeSubspace K hπ Λ Λ'`. -/
noncomputable def superlatticeQuotientAddEquiv {π : A} (hπ : π ≠ 0)
    {Λ Λ' : Submodule A V} (hle₂ : Λ' ≤ invSmulLattice K π Λ) :
    let _ := latticeQuotientModule (K := K) hπ Λ
    (Λ' ⧸ Λ.comap Λ'.subtype) ≃+ superlatticeSubspace (K := K) hπ Λ Λ' := by
  let _ := latticeQuotientModule (K := K) hπ Λ
  set qMap := (Λ.comap (invSmulLattice K π Λ).subtype).mkQ
  let fAdd : Λ' →+ superlatticeSubspace (K := K) hπ Λ Λ' :=
    { toFun := fun x ↦ ⟨qMap ⟨x.1, hle₂ x.2⟩, ⟨⟨x.1, hle₂ x.2⟩, x.2, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero qMap)
      map_add' := fun x y ↦ Subtype.ext <| by
        change qMap (⟨x.1, hle₂ x.2⟩ + ⟨y.1, hle₂ y.2⟩) = _; exact map_add qMap _ _ }
  let g := QuotientAddGroup.lift (Λ.comap Λ'.subtype).toAddSubgroup fAdd fun _ hx ↦
    Subtype.ext ((Submodule.Quotient.mk_eq_zero (Λ.comap (invSmulLattice K π Λ).subtype)).mpr hx)
  refine AddEquiv.ofBijective g ⟨fun a b hab ↦ ?_, fun ⟨_, ⟨⟨x, _⟩, hxΛ', rfl⟩⟩ ↦
    ⟨Submodule.Quotient.mk ⟨x, hxΛ'⟩, rfl⟩⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq]
  have h0 : qMap (⟨x.1, hle₂ x.2⟩ - ⟨y.1, hle₂ y.2⟩) = 0 := by
    rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hab
  exact (Submodule.Quotient.mk_eq_zero (Λ.comap (invSmulLattice K π Λ).subtype)).mp h0

private noncomputable def quotientMapAddEquiv {L N M : Submodule A V} (hNM : N ≤ M) :
    (N.comap M.subtype).map (L.comap M.subtype).mkQ ≃+ (N ⧸ L.comap N.subtype) := by
  let qM := (L.comap M.subtype).mkQ
  let f : N →+ (N.comap M.subtype).map qM :=
    { toFun := fun x ↦ ⟨qM ⟨x.1, hNM x.2⟩, ⟨⟨x.1, hNM x.2⟩, x.2, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero qM)
      map_add' := fun x y ↦ Subtype.ext <| by
        change qM (⟨x.1, hNM x.2⟩ + ⟨y.1, hNM y.2⟩) = _; exact map_add qM _ _ }
  have hker : f.ker = (L.comap N.subtype).toAddSubgroup := by
    ext ⟨x, hx⟩
    change (⟨qM ⟨x, hNM hx⟩, _⟩ : (N.comap M.subtype).map qM) = 0 ↔ x ∈ L
    rw [Subtype.ext_iff]; exact Submodule.Quotient.mk_eq_zero (L.comap M.subtype)
  exact ((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f fun ⟨_, ⟨⟨x, _⟩, hxN, rfl⟩⟩ ↦
      ⟨⟨x, hxN⟩, rfl⟩)).symm

/-- Canonical `(A ⧸ (π))`-linear map `(π⁻¹ • Λ₁) / Λ₁ → (π⁻¹ • Λ₂) / Λ₂` induced by `Λ₁ ≤ Λ₂`. -/
noncomputable def latticeQuotientMap {π : A} (hπ : π ≠ 0) {Λ₁ Λ₂ : Submodule A V}
    (hle : Λ₁ ≤ Λ₂) :
    let _ := latticeQuotientModule (K := K) hπ Λ₁
    let _ := latticeQuotientModule (K := K) hπ Λ₂
    ((invSmulLattice K π Λ₁) ⧸ Λ₁.comap (invSmulLattice K π Λ₁).subtype) →ₗ[A ⧸ Ideal.span {π}]
      ((invSmulLattice K π Λ₂) ⧸ Λ₂.comap (invSmulLattice K π Λ₂).subtype) :=
  let _ := latticeQuotientModule (K := K) hπ Λ₁
  let _ := latticeQuotientModule (K := K) hπ Λ₂
  have htor₁ := isTorsionBy_latticeQuotient (K := K) hπ Λ₁
  have htor₂ := isTorsionBy_latticeQuotient (K := K) hπ Λ₂
  have hleInv := invSmulLattice_mono (K := K) hπ hle
  let q₁ := (Λ₁.comap (invSmulLattice K π Λ₁).subtype).mkQ
  let q₂ := (Λ₂.comap (invSmulLattice K π Λ₂).subtype).mkQ
  let g := QuotientAddGroup.lift (Λ₁.comap (invSmulLattice K π Λ₁).subtype).toAddSubgroup
    (q₂.toAddMonoidHom.comp (Submodule.inclusion hleInv).toAddMonoidHom)
    (fun _ hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (hle hx))
  { toFun := g, map_add' := g.map_add
    map_smul' := fun c u ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      change g (Ideal.Quotient.mk (Ideal.span {π}) a • q₁ x) =
        Ideal.Quotient.mk (Ideal.span {π}) a • g (q₁ x)
      rw [Module.IsTorsionBy.mk_smul htor₁ a, Module.IsTorsionBy.mk_smul htor₂ a,
        ← map_smul q₁ a x]
      exact map_smul q₂ a ⟨x.1, hleInv x.2⟩ }

end FractionRing

end InvSmul

section InvSmulAndQuotient

variable {A K V : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V]

/-- Any intermediate `A`-submodule `Λ ≤ Λ' ≤ π⁻¹ • Λ` of a rank-`r` lattice over a PID is a
rank-`r` lattice. -/
theorem isRankLattice_of_le_invSmulLattice {r : ℕ} {π : A} (hπ : π ≠ 0)
    {Λ Λ' : Submodule A V} (hΛ : IsRankLattice A r Λ)
    (hle₁ : Λ ≤ Λ') (hle₂ : Λ' ≤ invSmulLattice K π Λ) : IsRankLattice A r Λ' := by
  have hinv := isRankLattice_invSmulLattice (K := K) hπ hΛ
  have : Module.Free A Λ := hΛ.1; have : Module.Finite A Λ := hΛ.2.1
  have : Module.Free A (invSmulLattice K π Λ) := hinv.1
  have : Module.Finite A (invSmulLattice K π Λ) := hinv.2.1
  obtain ⟨_, b'⟩ := Submodule.basisOfPidOfLE hle₂ (Module.Free.chooseBasis A (invSmulLattice K π Λ))
  have : Module.Free A Λ' := Module.Free.of_basis b'
  have : Module.Finite A Λ' := Module.Finite.of_basis b'
  exact ⟨‹_›, ‹_›,
    le_antisymm
      ((LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle₂)).trans_eq
        hinv.2.2)
      (hΛ.2.2.symm.trans_le
        (LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle₁)))⟩

/-- Canonical `(A ⧸ (π))`-linear isomorphism `(π⁻¹ • Λ) / Λ ≃ₗ (Fin r → A ⧸ (π))`. -/
noncomputable def latticeQuotientEquivPi {r : ℕ} {π : A} (hπ : π ≠ 0)
    {Λ : Submodule A V} (hΛ : IsRankLattice A r Λ) :
    let _ := latticeQuotientModule (K := K) hπ Λ
    ((invSmulLattice K π Λ) ⧸ Λ.comap (invSmulLattice K π Λ).subtype) ≃ₗ[A ⧸ Ideal.span {π}]
      (Fin r → A ⧸ Ideal.span {π}) := by
  let _ := latticeQuotientModule (K := K) hπ Λ
  have : Module.Free A Λ := hΛ.1; have : Module.Finite A Λ := hΛ.2.1
  have hπK := algebraMap_ne_zero_of_ne_zero (K := K) hπ
  let bΛ : Module.Basis (Fin r) A Λ := (Module.Free.chooseBasis A Λ).reindex
    (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hΛ.2.2]))
  let bInv := bΛ.map (invSmulLatticeEquiv (K := K) hπ Λ)
  let proj : (invSmulLattice K π Λ) →ₗ[A] (Fin r → A ⧸ Ideal.span {π}) :=
    { toFun := fun x j ↦ Ideal.Quotient.mk (Ideal.span {π}) (bInv.repr x j)
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp [smul_eq_mul]; rfl }
  have hker : LinearMap.ker proj = Λ.comap (invSmulLattice K π Λ).subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, proj, LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Submodule.mem_comap,
      Submodule.coe_subtype]
    refine ⟨fun hdiv ↦ ?_, fun hxΛ j ↦ ?_⟩
    · choose c hc using hdiv
      have hsum : (⟨x, hx⟩ : invSmulLattice K π Λ) = ∑ j : Fin r, (π * c j) • bInv j := by
        conv_lhs => rw [← bInv.sum_repr ⟨x, hx⟩]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hc j]
      have hval : x = ∑ j : Fin r, c j • (bΛ j : V) := by
        have h1 := congrArg Subtype.val hsum
        simp only [Submodule.coe_sum, SetLike.val_smul, bInv, Module.Basis.map_apply] at h1
        rw [h1]
        exact Finset.sum_congr rfl fun j _ ↦ by
          change (π * c j) • ((algebraMap A K π)⁻¹ • (bΛ j : V)) = c j • (bΛ j : V)
          rw [mul_comm, mul_smul, ← algebraMap_smul K π, smul_smul, mul_inv_cancel₀ hπK, one_smul]
      exact hval ▸ Submodule.sum_mem _ fun j _ ↦ Λ.smul_mem _ (bΛ j).2
    · have hπeq : (⟨x, hx⟩ : invSmulLattice K π Λ) =
          π • (invSmulLatticeEquiv (K := K) hπ Λ ⟨x, hxΛ⟩) := Subtype.ext <| by
        change x = π • ((algebraMap A K π)⁻¹ • x)
        rw [← algebraMap_smul K π, smul_smul, mul_inv_cancel₀ hπK, one_smul]
      rw [hπeq, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; exact dvd_mul_right π _
  have hsurj : Function.Surjective proj := fun f ↦ by
    choose a ha using fun j ↦ Ideal.Quotient.mk_surjective (f j)
    exact ⟨∑ j : Fin r, a j • bInv j, funext fun j ↦ by
      change Ideal.Quotient.mk (Ideal.span {π}) (bInv.repr _ j) = f j
      simp [map_sum, Finsupp.single_apply, ha]⟩
  let eA := (Submodule.quotEquivOfEq _ _ hker.symm).trans (proj.quotKerEquivOfSurjective hsurj)
  exact
    { toFun := eA, invFun := eA.symm, map_add' := eA.map_add,
      left_inv := eA.left_inv, right_inv := eA.right_inv
      map_smul' := fun c x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        change eA (Ideal.Quotient.mk (Ideal.span {π}) a • x) =
          Ideal.Quotient.mk (Ideal.span {π}) a • eA x
        rw [Module.IsTorsionBy.mk_smul (isTorsionBy_latticeQuotient (K := K) hπ Λ) a x,
          eA.map_smul]; rfl }

/-- Dimension of `(π⁻¹ • Λ) / Λ` over `A / (π)` equals `r`. -/
theorem finrank_latticeQuotient {r : ℕ} {π : A} (hπ : Irreducible π)
    {Λ : Submodule A V} (hΛ : IsRankLattice A r Λ) :
    let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
    let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
    let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ
    Module.finrank (A ⧸ Ideal.span {π})
      ((invSmulLattice K π Λ) ⧸ Λ.comap (invSmulLattice K π Λ).subtype) = r := by
  intro _ _ _
  rw [(latticeQuotientEquivPi (K := K) hπ.ne_zero hΛ).finrank_eq, Module.finrank_fin_fun]

end InvSmulAndQuotient

/-- Predicate characterizing `Λ̃ ∈ T_{𝔭, i}(Λ)`: `Λ ≤ Λ̃ ≤ π⁻¹ Λ` and `dim_{A/(π)} (Λ̃/Λ) = i`. -/
def IsHeckeSuperlattice {A : Type*} [CommRing A] [IsPrincipalIdealRing A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    {V : Type*} [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V]
    (π : A) (hπ : Irreducible π) (i : ℕ) (Λ Λ' : Submodule A V) : Prop :=
  let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
  let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ
  Λ ≤ Λ' ∧ Λ' ≤ invSmulLattice K π Λ ∧
    Module.finrank (A ⧸ Ideal.span {π}) (superlatticeSubspace (K := K) hπ.ne_zero Λ Λ') = i

section HeckeSuperlatticeAPI

variable {A K V : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V]

omit [IsDomain A] in
lemma isHeckeSuperlattice_def (π : A) (hπ : Irreducible π) (i : ℕ) (Λ Λ' : Submodule A V) :
    IsHeckeSuperlattice K π hπ i Λ Λ' ↔
      let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
      let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
      let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ
      Λ ≤ Λ' ∧ Λ' ≤ invSmulLattice K π Λ ∧
        Module.finrank (A ⧸ Ideal.span {π}) (superlatticeSubspace (K := K) hπ.ne_zero Λ Λ') = i :=
  Iff.rfl

/-- Bijection between `i`-dimensional Hecke superlattices of `Λ` and `i`-dimensional subspaces
of `(π⁻¹ • Λ) / Λ`. -/
noncomputable def heckeSuperlatticeEquivSubspace {r : ℕ} {π : A} (hπ : Irreducible π)
    (i : ℕ) (Λ : RankLattice A V r) :
    let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
    let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
    let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ.1
    {Λ' : RankLattice A V r // IsHeckeSuperlattice K π hπ i Λ.1 Λ'.1} ≃
      {W : Submodule (A ⧸ Ideal.span {π})
        ((invSmulLattice K π Λ.1) ⧸ Λ.1.comap (invSmulLattice K π Λ.1).subtype) //
        Module.finrank (A ⧸ Ideal.span {π}) W = i} :=
  let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
  let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ.1
  { toFun := fun ⟨Λ', h⟩ ↦ ⟨superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ'.1, h.2.2⟩
    invFun := fun ⟨W, hW⟩ ↦
      ⟨⟨subspaceToSuperlattice (K := K) hπ.ne_zero Λ.1 W,
        isRankLattice_of_le_invSmulLattice (K := K) hπ.ne_zero Λ.2
          (le_subspaceToSuperlattice (K := K) hπ.ne_zero Λ.1 W)
          (subspaceToSuperlattice_le (K := K) hπ.ne_zero Λ.1 W)⟩,
        le_subspaceToSuperlattice (K := K) hπ.ne_zero Λ.1 W,
        subspaceToSuperlattice_le (K := K) hπ.ne_zero Λ.1 W,
        by rw [superlatticeSubspace_subspaceToSuperlattice]; exact hW⟩
    left_inv := fun ⟨_, h⟩ ↦ Subtype.ext <| Subtype.ext <|
      subspaceToSuperlattice_superlatticeSubspace (K := K) hπ.ne_zero h.1 h.2.1
    right_inv := fun ⟨W, _⟩ ↦ Subtype.ext <|
      superlatticeSubspace_subspaceToSuperlattice (K := K) hπ.ne_zero Λ.1 W }

end HeckeSuperlatticeAPI

/-- The finite set `T_{𝔭, i}(Λ)` of Hecke superlattices of `Λ`. -/
noncomputable def heckeSuperlattices {A : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    {V : Type*} [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V]
    {r : ℕ} (π : A) (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] (i : ℕ) (Λ : RankLattice A V r) :
    Finset (RankLattice A V r) := by
  classical
  let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
  let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ.1
  have : Finite ((invSmulLattice K π Λ.1) ⧸ Λ.1.comap (invSmulLattice K π Λ.1).subtype) :=
    Finite.of_equiv _ (latticeQuotientEquivPi (K := K) hπ.ne_zero Λ.2).symm.toEquiv
  have : Finite {Λ' : RankLattice A V r // IsHeckeSuperlattice K π hπ i Λ.1 Λ'.1} :=
    Finite.of_equiv _ (heckeSuperlatticeEquivSubspace (K := K) hπ i Λ).symm
  let ft : Fintype {Λ' : RankLattice A V r // IsHeckeSuperlattice K π hπ i Λ.1 Λ'.1} :=
    Fintype.ofFinite _
  exact (@Finset.univ _ ft).map ⟨Subtype.val, Subtype.val_injective⟩

section HeckeSuperlatticesProps

variable {A K V : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V]

@[simp] theorem mem_heckeSuperlattices_iff {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] {i : ℕ} {Λ Λ' : RankLattice A V r} :
    Λ' ∈ heckeSuperlattices K π hπ i Λ ↔ IsHeckeSuperlattice K π hπ i Λ.1 Λ'.1 := by
  classical
  simp [heckeSuperlattices]

theorem card_heckeSuperlattices {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] (i : ℕ) (Λ : RankLattice A V r) :
    (heckeSuperlattices K π hπ i Λ).card = grassmannCard (Nat.card (A ⧸ Ideal.span {π})) r i := by
  let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
  let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ.1
  have : FiniteDimensional (A ⧸ Ideal.span {π})
      ((invSmulLattice K π Λ.1) ⧸ Λ.1.comap (invSmulLattice K π Λ.1).subtype) :=
    Module.Finite.equiv (latticeQuotientEquivPi (K := K) hπ.ne_zero Λ.2).symm
  have e : {Λ' : RankLattice A V r // Λ' ∈ heckeSuperlattices K π hπ i Λ} ≃
      {Λ' : RankLattice A V r // IsHeckeSuperlattice K π hπ i Λ.1 Λ'.1} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_heckeSuperlattices_iff (K := K) hπ
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    Nat.card_congr (heckeSuperlatticeEquivSubspace (K := K) hπ i Λ),
    card_subspace_finrank_eq, finrank_latticeQuotient (K := K) hπ Λ.2]

@[simp] theorem heckeSuperlattices_zero {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] (Λ : RankLattice A V r) :
    heckeSuperlattices K π hπ 0 Λ = {Λ} := by
  let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
  let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ.1
  have hmem : Λ ∈ heckeSuperlattices K π hπ 0 Λ :=
    (mem_heckeSuperlattices_iff (K := K) hπ).mpr
      ⟨le_refl _, le_invSmulLattice (K := K) hπ.ne_zero Λ.1, by
        have hbot : superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ.1 = ⊥ := by
          ext y; obtain ⟨x, rfl⟩ := (Λ.1.comap (invSmulLattice K π Λ.1).subtype).mkQ_surjective y
          have hiff := mem_superlatticeSubspace_mk_iff (K := K) hπ.ne_zero (le_refl Λ.1) x
          dsimp only at hiff; rw [hiff, Submodule.mem_bot]
          exact (Submodule.Quotient.mk_eq_zero (Λ.1.comap (invSmulLattice K π Λ.1).subtype)).symm
        rw [hbot]; simp⟩
  obtain ⟨L, hL⟩ := Finset.card_eq_one.mp
    ((card_heckeSuperlattices (K := K) hπ 0 Λ).trans (grassmannCard_zero_right _ r))
  rw [hL] at hmem ⊢; rw [Finset.mem_singleton.mp hmem]

@[simp] theorem heckeSuperlattices_rank {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] (Λ : RankLattice A V r) :
    heckeSuperlattices K π hπ r Λ =
      {⟨invSmulLattice K π Λ.1, isRankLattice_invSmulLattice (K := K) hπ.ne_zero Λ.2⟩} := by
  let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
  let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ.1
  let Λtop : RankLattice A V r :=
    ⟨invSmulLattice K π Λ.1, isRankLattice_invSmulLattice (K := K) hπ.ne_zero Λ.2⟩
  have hmem : Λtop ∈ heckeSuperlattices K π hπ r Λ :=
    (mem_heckeSuperlattices_iff (K := K) hπ).mpr
      ⟨le_invSmulLattice (K := K) hπ.ne_zero Λ.1, le_refl _, by
        have htop : superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λtop.1 = ⊤ := by
          ext y; obtain ⟨x, rfl⟩ := (Λ.1.comap (invSmulLattice K π Λ.1).subtype).mkQ_surjective y
          have hiff := mem_superlatticeSubspace_mk_iff (K := K) hπ.ne_zero
            (le_invSmulLattice (K := K) hπ.ne_zero Λ.1) x
          dsimp only at hiff; rw [hiff]
          exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
        rw [htop, finrank_top, finrank_latticeQuotient (K := K) hπ Λ.2]⟩
  obtain ⟨L, hL⟩ := Finset.card_eq_one.mp
    ((card_heckeSuperlattices (K := K) hπ r Λ).trans (grassmannCard_self _ r))
  rw [hL] at hmem ⊢; rw [← Finset.mem_singleton.mp hmem]

/-- Incidence count `ν(λ)` for `λ ∈ Λ`: equals `grassmannCard P r i`. -/
theorem card_heckeSuperlattices_mem_of_mem {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] {i : ℕ} (Λ : RankLattice A V r) {x : V} (hx : x ∈ Λ.1) :
    Nat.card {Λ' : RankLattice A V r // Λ' ∈ heckeSuperlattices K π hπ i Λ ∧ x ∈ Λ'.1} =
      grassmannCard (Nat.card (A ⧸ Ideal.span {π})) r i := by
  have e : {Λ' : RankLattice A V r // Λ' ∈ heckeSuperlattices K π hπ i Λ ∧ x ∈ Λ'.1} ≃
      {Λ' : RankLattice A V r // Λ' ∈ heckeSuperlattices K π hπ i Λ} :=
    Equiv.subtypeEquivRight fun Λ' ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, ((mem_heckeSuperlattices_iff (K := K) hπ).mp h).1 hx⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_heckeSuperlattices]

/-- Incidence count `ν(λ)` for `λ ∈ π⁻¹ Λ \ Λ` and `1 ≤ i`: equals `grassmannCard P (r-1) (i-1)`. -/
theorem card_heckeSuperlattices_mem_of_notMem {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] {i : ℕ} (hi : 1 ≤ i) (Λ : RankLattice A V r)
    {x : V} (hx : x ∈ invSmulLattice K π Λ.1) (hxΛ : x ∉ Λ.1) :
    Nat.card {Λ' : RankLattice A V r // Λ' ∈ heckeSuperlattices K π hπ i Λ ∧ x ∈ Λ'.1} =
      grassmannCard (Nat.card (A ⧸ Ideal.span {π})) (r - 1) (i - 1) := by
  let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
  let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ.1
  have : FiniteDimensional (A ⧸ Ideal.span {π})
      ((invSmulLattice K π Λ.1) ⧸ Λ.1.comap (invSmulLattice K π Λ.1).subtype) :=
    Module.Finite.equiv (latticeQuotientEquivPi (K := K) hπ.ne_zero Λ.2).symm
  let vbar := (Λ.1.comap (invSmulLattice K π Λ.1).subtype).mkQ ⟨x, hx⟩
  have hvbar_ne : vbar ≠ 0 := fun h0 ↦
    hxΛ ((Submodule.Quotient.mk_eq_zero (Λ.1.comap (invSmulLattice K π Λ.1).subtype)).mp h0)
  let e₀ := heckeSuperlatticeEquivSubspace (K := K) hπ i Λ
  have e : {Λ' : RankLattice A V r // Λ' ∈ heckeSuperlattices K π hπ i Λ ∧ x ∈ Λ'.1} ≃
      {W : Submodule (A ⧸ Ideal.span {π})
        ((invSmulLattice K π Λ.1) ⧸ Λ.1.comap (invSmulLattice K π Λ.1).subtype) //
        Module.finrank (A ⧸ Ideal.span {π}) W = i ∧ vbar ∈ W} :=
    { toFun := fun ⟨Λ', hΛ', hx'⟩ ↦
        have h := (mem_heckeSuperlattices_iff (K := K) hπ).mp hΛ'
        ⟨(e₀ ⟨Λ', h⟩).1, (e₀ ⟨Λ', h⟩).2,
          (mem_superlatticeSubspace_mk_iff (K := K) hπ.ne_zero h.1 ⟨x, hx⟩).mpr hx'⟩
      invFun := fun ⟨W, hW, hvW⟩ ↦
        ⟨(e₀.symm ⟨W, hW⟩).1, (mem_heckeSuperlattices_iff (K := K) hπ).mpr (e₀.symm ⟨W, hW⟩).2,
          ⟨⟨x, hx⟩, hvW, rfl⟩⟩
      left_inv := fun ⟨Λ', hΛ', _⟩ ↦ Subtype.ext <| by simp
      right_inv := fun ⟨W, hW, _⟩ ↦ Subtype.ext <| by simp }
  rw [Nat.card_congr e, card_subspace_containing_eq hvbar_ne hi,
    finrank_latticeQuotient (K := K) hπ Λ.2]

end HeckeSuperlatticesProps

/-! ### Part 3: Divisor Hecke operators `T_{𝔭, i}` and commutativity -/

/-- The divisor Hecke operator `T_{𝔭, i}` on `RankLattice A V r →₀ ℤ`. -/
noncomputable def heckeDivisorOp {A : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    {V : Type*} [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V]
    {r : ℕ} (π : A) (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] (i : ℕ) :
    (RankLattice A V r →₀ ℤ) →ₗ[ℤ] (RankLattice A V r →₀ ℤ) :=
  Finsupp.lift (RankLattice A V r →₀ ℤ) ℤ (RankLattice A V r) fun Λ ↦
    ∑ Λ' ∈ heckeSuperlattices K π hπ i Λ, Finsupp.single Λ' (1 : ℤ)

section HeckeDivisor

variable {A K V : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V]

@[simp] theorem heckeDivisorOp_single {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] (i : ℕ) (Λ : RankLattice A V r) :
    heckeDivisorOp K π hπ i (Finsupp.single Λ 1) =
      ∑ Λ' ∈ heckeSuperlattices K π hπ i Λ, Finsupp.single Λ' (1 : ℤ) := by
  simp [heckeDivisorOp]

@[simp] theorem heckeDivisorOp_zero {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] :
    heckeDivisorOp (V := V) (r := r) K π hπ 0 = LinearMap.id := by
  ext Λ; simp [heckeDivisorOp_single, heckeSuperlattices_zero]

theorem heckeDivisorOp_comp_single_apply {r : ℕ} {π₁ π₂ : A}
    (hπ₁ : Irreducible π₁) (hπ₂ : Irreducible π₂)
    [Finite (A ⧸ Ideal.span {π₁})] [Finite (A ⧸ Ideal.span {π₂})]
    (i j : ℕ) (Λ M : RankLattice A V r) :
    (heckeDivisorOp K π₂ hπ₂ j (heckeDivisorOp K π₁ hπ₁ i (Finsupp.single Λ 1))) M =
      ((heckeSuperlattices K π₁ hπ₁ i Λ).filter
        (fun Λ' ↦ M ∈ heckeSuperlattices K π₂ hπ₂ j Λ')).card := by
  classical
  rw [heckeDivisorOp_single, map_sum, Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun Λ' _ ↦ ?_
  rw [heckeDivisorOp_single, Finsupp.finsetSum_apply]; simp only [Finsupp.single_apply]
  by_cases hM : M ∈ heckeSuperlattices K π₂ hπ₂ j Λ' <;> simp [hM, Finset.sum_ite_eq']

omit [IsDomain A] [IsPrincipalIdealRing A] in
private lemma coprime_intermediate_eq {π₁ π₂ u v : A} (hπ₁ : π₁ ≠ 0) (hπ₂ : π₂ ≠ 0)
    (huv : u * π₁ + v * π₂ = 1) {Λ Λ' M : Submodule A V} (h1 : Λ ≤ Λ')
    (h2 : Λ' ≤ invSmulLattice K π₁ Λ) (h3 : Λ' ≤ M) (h4 : M ≤ invSmulLattice K π₂ Λ') :
    Λ' = M ⊓ invSmulLattice K π₁ Λ := by
  refine le_antisymm (le_inf h3 h2) fun x ⟨hxM, hx1⟩ ↦ ?_
  rw [show x = u • (π₁ • x) + v • (π₂ • x) by rw [smul_smul, smul_smul, ← add_smul, huv, one_smul]]
  exact add_mem (h1 (Λ.smul_mem u ((mem_invSmulLattice_iff (K := K) hπ₁).mp hx1)))
    (Λ'.smul_mem v ((mem_invSmulLattice_iff (K := K) hπ₂).mp (h4 hxM)))

omit [IsDomain A] in
private lemma coprime_finrank_transfer {πa πb ua vb : A}
    (hπa : Irreducible πa) (hπb : Irreducible πb) (huv : ua * πa + vb * πb = 1)
    {Λ Λ' : Submodule A V} (M : Submodule A V) (h1 : Λ ≤ Λ') (h2 : Λ' ≤ invSmulLattice K πa Λ) :
    let _ : (Ideal.span {πb}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπb
    let _ : Field (A ⧸ Ideal.span {πb}) := Ideal.Quotient.field (Ideal.span {πb})
    let _ := latticeQuotientModule (K := K) hπb.ne_zero Λ
    let _ := latticeQuotientModule (K := K) hπb.ne_zero Λ'
    Module.finrank (A ⧸ Ideal.span {πb})
      (superlatticeSubspace (K := K) hπb.ne_zero Λ (M ⊓ invSmulLattice K πb Λ)) =
    Module.finrank (A ⧸ Ideal.span {πb})
      (superlatticeSubspace (K := K) hπb.ne_zero Λ' M) := by
  intro _ _ _ _
  let q1 := (Λ.comap (invSmulLattice K πb Λ).subtype).mkQ
  let q2 := (Λ'.comap (invSmulLattice K πb Λ').subtype).mkQ
  have hleInv := invSmulLattice_mono (K := K) hπb.ne_zero h1
  let fQ := latticeQuotientMap (K := K) hπb.ne_zero h1
  let φ : superlatticeSubspace (K := K) hπb.ne_zero Λ (M ⊓ invSmulLattice K πb Λ) →ₗ[
      A ⧸ Ideal.span {πb}] superlatticeSubspace (K := K) hπb.ne_zero Λ' M :=
    { toFun := fun y ↦ ⟨fQ y.1, by
        rcases y with ⟨_, ⟨x, ⟨hxM, _⟩, rfl⟩⟩; exact ⟨⟨x.1, hleInv x.2⟩, hxM, rfl⟩⟩
      map_add' := fun y z ↦ Subtype.ext (map_add fQ y.1 z.1)
      map_smul' := fun c y ↦ Subtype.ext (map_smul fQ c y.1) }
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨_, ⟨x₁, _, rfl⟩⟩ ⟨_, ⟨x₂, _, rfl⟩⟩ hEq
      apply Subtype.ext
      have hdiffΛ' : x₁.1 - x₂.1 ∈ Λ' :=
        (Submodule.Quotient.mk_eq_zero (Λ'.comap (invSmulLattice K πb Λ').subtype)).mp <| by
          change q2 (⟨x₁.1, hleInv x₁.2⟩ - ⟨x₂.1, hleInv x₂.2⟩) = 0
          rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hEq
      have hdiffΛ : x₁.1 - x₂.1 ∈ Λ := by
        rw [show x₁.1 - x₂.1 = ua • (πa • (x₁.1 - x₂.1)) + vb • (πb • (x₁.1 - x₂.1)) by
          rw [smul_smul, smul_smul, ← add_smul, huv, one_smul]]
        exact add_mem
          (Λ.smul_mem ua ((mem_invSmulLattice_iff (K := K) hπa.ne_zero).mp (h2 hdiffΛ')))
          (Λ.smul_mem vb ((mem_invSmulLattice_iff (K := K) hπb.ne_zero).mp (sub_mem x₁.2 x₂.2)))
      have h0 : q1 (x₁ - x₂) = 0 :=
        (Submodule.Quotient.mk_eq_zero (Λ.comap (invSmulLattice K πb Λ).subtype)).mpr hdiffΛ
      rw [map_sub, sub_eq_zero] at h0; exact h0
    · rintro ⟨_, ⟨⟨x, hxInv'⟩, hxM, rfl⟩⟩
      have hπbx := (mem_invSmulLattice_iff (K := K) hπb.ne_zero).mp hxInv'
      have hπabx := (mem_invSmulLattice_iff (K := K) hπa.ne_zero).mp (h2 hπbx)
      set z := (ua * πa) • x
      have hzInv : z ∈ invSmulLattice K πb Λ := by
        rw [mem_invSmulLattice_iff (K := K) hπb.ne_zero, smul_smul,
          show πb * (ua * πa) = ua * (πa * πb) by ring, mul_smul, mul_smul]
        exact Λ.smul_mem ua hπabx
      have hdiff : x - z ∈ Λ' := by
        have h2' : 1 - ua * πa = vb * πb := by
          have := congrArg (· - ua * πa) huv; simpa [add_sub_cancel_left] using this.symm
        exact (show vb • (πb • x) = x - z by
          rw [← mul_smul, ← h2', sub_smul, one_smul]) ▸ Λ'.smul_mem vb hπbx
      refine ⟨⟨q1 ⟨z, hzInv⟩, ⟨⟨z, hzInv⟩, ⟨M.smul_mem _ hxM, hzInv⟩, rfl⟩⟩, Subtype.ext ?_⟩
      change q2 ⟨z, hleInv hzInv⟩ = q2 ⟨x, hxInv'⟩
      have h0 : q2 (⟨x, hxInv'⟩ - ⟨z, hleInv hzInv⟩) = 0 :=
        (Submodule.Quotient.mk_eq_zero (Λ'.comap (invSmulLattice K πb Λ').subtype)).mpr hdiff
      rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  exact (LinearEquiv.ofBijective φ hbij).finrank_eq

private lemma coprime_intermediate_swap {r : ℕ} {π₁ π₂ : A}
    (hπ₁ : Irreducible π₁) (hπ₂ : Irreducible π₂) (hcop : IsCoprime π₁ π₂)
    [Finite (A ⧸ Ideal.span {π₁})] [Finite (A ⧸ Ideal.span {π₂})]
    {i j : ℕ} {Λ M : RankLattice A V r}
    (hne : ((heckeSuperlattices K π₁ hπ₁ i Λ).filter
      (fun Λ' ↦ M ∈ heckeSuperlattices K π₂ hπ₂ j Λ')).Nonempty) :
    ((heckeSuperlattices K π₂ hπ₂ j Λ).filter
      (fun Λ'' ↦ M ∈ heckeSuperlattices K π₁ hπ₁ i Λ'')).Nonempty := by
  obtain ⟨u, v, huv⟩ := hcop; obtain ⟨Λ', hΛ'⟩ := hne
  rw [Finset.mem_filter, mem_heckeSuperlattices_iff, mem_heckeSuperlattices_iff] at hΛ'
  rcases hΛ' with ⟨h1, h2⟩
  have hM_le : M.1 ≤ invSmulLattice K π₂ (invSmulLattice K π₁ Λ.1) :=
    h2.2.1.trans (invSmulLattice_mono (K := K) hπ₂.ne_zero h1.2.1)
  have hΛ_le'' : Λ.1 ≤ M.1 ⊓ invSmulLattice K π₂ Λ.1 :=
    le_inf (h1.1.trans h2.1) (le_invSmulLattice (K := K) hπ₂.ne_zero Λ.1)
  let Λ'' : RankLattice A V r := ⟨M.1 ⊓ invSmulLattice K π₂ Λ.1,
    isRankLattice_of_le_invSmulLattice (K := K) hπ₂.ne_zero Λ.2 hΛ_le'' inf_le_right⟩
  have hM_Inv1 : M.1 ≤ invSmulLattice K π₁ Λ''.1 := fun x hxM ↦ by
    rw [mem_invSmulLattice_iff (K := K) hπ₁.ne_zero]
    refine ⟨M.1.smul_mem π₁ hxM, (mem_invSmulLattice_iff (K := K) hπ₂.ne_zero).mpr ?_⟩
    rw [smul_comm]
    exact (mem_invSmulLattice_iff (K := K) hπ₁.ne_zero).mp
      ((mem_invSmulLattice_iff (K := K) hπ₂.ne_zero).mp (hM_le hxM))
  have hdim_j : IsHeckeSuperlattice K π₂ hπ₂ j Λ.1 Λ''.1 := ⟨hΛ_le'', inf_le_right, by
    have ht := coprime_finrank_transfer (K := K) hπ₁ hπ₂ huv M.1 h1.1 h1.2.1
    dsimp only at ht; rw [ht]; exact h2.2.2⟩
  have hdim_i : IsHeckeSuperlattice K π₁ hπ₁ i Λ''.1 M.1 := ⟨inf_le_left, hM_Inv1, by
    have hΛ'_eq := coprime_intermediate_eq (K := K) hπ₁.ne_zero hπ₂.ne_zero huv
      h1.1 h1.2.1 h2.1 h2.2.1
    have ht := coprime_finrank_transfer (K := K) hπ₂ hπ₁ (by rw [add_comm]; exact huv)
      M.1 hΛ_le'' inf_le_right
    dsimp only at ht; rw [← ht, ← hΛ'_eq]; exact h1.2.2⟩
  exact ⟨Λ'', Finset.mem_filter.mpr
    ⟨(mem_heckeSuperlattices_iff (K := K) hπ₂).mpr hdim_j,
      (mem_heckeSuperlattices_iff (K := K) hπ₁).mpr hdim_i⟩⟩

private lemma card_intermediate_coprime {r : ℕ} {π₁ π₂ : A}
    (hπ₁ : Irreducible π₁) (hπ₂ : Irreducible π₂) (hcop : IsCoprime π₁ π₂)
    [Finite (A ⧸ Ideal.span {π₁})] [Finite (A ⧸ Ideal.span {π₂})]
    (i j : ℕ) (Λ M : RankLattice A V r) :
    ((heckeSuperlattices K π₁ hπ₁ i Λ).filter
      (fun Λ' ↦ M ∈ heckeSuperlattices K π₂ hπ₂ j Λ')).card =
    ((heckeSuperlattices K π₂ hπ₂ j Λ).filter
      (fun Λ'' ↦ M ∈ heckeSuperlattices K π₁ hπ₁ i Λ'')).card := by
  classical
  have hcard1 : ∀ {πa πb : A} (hπa : Irreducible πa) (hπb : Irreducible πb)
      [Finite (A ⧸ Ideal.span {πa})] [Finite (A ⧸ Ideal.span {πb})] (hc : IsCoprime πa πb)
      (a b : ℕ),
      ((heckeSuperlattices K πa hπa a Λ).filter
        (fun L ↦ M ∈ heckeSuperlattices K πb hπb b L)).Nonempty →
      ((heckeSuperlattices K πa hπa a Λ).filter
        (fun L ↦ M ∈ heckeSuperlattices K πb hπb b L)).card = 1 := by
    intro πa πb hπa hπb _ _ ⟨u, v, huv⟩ a b ⟨L₀, hL₀⟩
    rw [Finset.card_eq_one]
    refine ⟨L₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hL₀, fun L hL ↦ ?_⟩⟩
    rw [Finset.mem_filter, mem_heckeSuperlattices_iff, mem_heckeSuperlattices_iff] at hL hL₀
    exact Subtype.ext <|
      (coprime_intermediate_eq (K := K) hπa.ne_zero hπb.ne_zero huv hL.1.1 hL.1.2.1 hL.2.1
        hL.2.2.1).trans (coprime_intermediate_eq (K := K) hπa.ne_zero hπb.ne_zero huv hL₀.1.1
          hL₀.1.2.1 hL₀.2.1 hL₀.2.2.1).symm
  have hiff := Iff.intro
    (coprime_intermediate_swap (K := K) hπ₁ hπ₂ hcop (i := i) (j := j) (Λ := Λ) (M := M))
    (coprime_intermediate_swap (K := K) hπ₂ hπ₁ hcop.symm (i := j) (j := i) (Λ := Λ) (M := M))
  by_cases hne : ((heckeSuperlattices K π₁ hπ₁ i Λ).filter
      (fun Λ' ↦ M ∈ heckeSuperlattices K π₂ hπ₂ j Λ')).Nonempty
  · rw [hcard1 hπ₁ hπ₂ hcop i j hne, hcard1 hπ₂ hπ₁ hcop.symm j i (hiff.mp hne)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,
      Finset.not_nonempty_iff_eq_empty.mp (mt hiff.mpr hne)]

private lemma heckeSuperlattices_associated {r : ℕ} {π₁ π₂ : A}
    (hπ₁ : Irreducible π₁) (hπ₂ : Irreducible π₂) (hass : Associated π₁ π₂)
    [Finite (A ⧸ Ideal.span {π₁})] [Finite (A ⧸ Ideal.span {π₂})]
    (i : ℕ) (Λ : RankLattice A V r) :
    heckeSuperlattices K π₁ hπ₁ i Λ = heckeSuperlattices K π₂ hπ₂ i Λ := by
  obtain ⟨u, rfl⟩ := hass
  have hspan : Ideal.span {π₁ * (u : A)} = Ideal.span {π₁} :=
    Ideal.span_singleton_mul_right_unit u.isUnit _
  have hinv_eq : invSmulLattice K (π₁ * (u : A)) Λ.1 = invSmulLattice K π₁ Λ.1 := by
    ext x
    rw [mem_invSmulLattice_iff (K := K) hπ₂.ne_zero, mem_invSmulLattice_iff (K := K) hπ₁.ne_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [mul_comm, mul_smul]; exact Λ.1.smul_mem (u : A) h⟩
    have h1 := Λ.1.smul_mem (u⁻¹ : Aˣ).1 h
    rwa [smul_smul, show (u⁻¹ : Aˣ).1 * (π₁ * (u : A)) = π₁ by
      rw [mul_comm π₁, ← mul_assoc, Units.inv_mul, one_mul]] at h1
  ext Λ'; rw [mem_heckeSuperlattices_iff, mem_heckeSuperlattices_iff]
  let _ : (Ideal.span {π₁}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ₁
  let _ : Field (A ⧸ Ideal.span {π₁}) := Ideal.Quotient.field (Ideal.span {π₁})
  let _ : (Ideal.span {π₁ * (u : A)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ₂
  let _ : Field (A ⧸ Ideal.span {π₁ * (u : A)}) := Ideal.Quotient.field (Ideal.span {π₁ * (u : A)})
  let _ := latticeQuotientModule (K := K) hπ₁.ne_zero Λ.1
  let _ := latticeQuotientModule (K := K) hπ₂.ne_zero Λ.1
  have hfin_eq : Λ'.1 ≤ invSmulLattice K π₁ Λ.1 →
      Module.finrank (A ⧸ Ideal.span {π₁}) (superlatticeSubspace (K := K) hπ₁.ne_zero Λ.1 Λ'.1) =
      Module.finrank (A ⧸ Ideal.span {π₁ * (u : A)})
        (superlatticeSubspace (K := K) hπ₂.ne_zero Λ.1 Λ'.1) := fun hle₂ ↦ by
    have eAdd := (superlatticeQuotientAddEquiv (K := K) hπ₁.ne_zero hle₂).symm.trans
      (superlatticeQuotientAddEquiv (K := K) hπ₂.ne_zero (hinv_eq.symm ▸ hle₂))
    have : FiniteDimensional (A ⧸ Ideal.span {π₁})
        ((invSmulLattice K π₁ Λ.1) ⧸ Λ.1.comap (invSmulLattice K π₁ Λ.1).subtype) :=
      Module.Finite.equiv (latticeQuotientEquivPi (K := K) hπ₁.ne_zero Λ.2).symm
    have : FiniteDimensional (A ⧸ Ideal.span {π₁ * (u : A)})
        ((invSmulLattice K (π₁ * (u : A)) Λ.1) ⧸
          Λ.1.comap (invSmulLattice K (π₁ * (u : A)) Λ.1).subtype) :=
      Module.Finite.equiv (latticeQuotientEquivPi (K := K) hπ₂.ne_zero Λ.2).symm
    have h1 := Module.natCard_eq_pow_finrank (K := A ⧸ Ideal.span {π₁})
      (V := superlatticeSubspace (K := K) hπ₁.ne_zero Λ.1 Λ'.1)
    have h2 := Module.natCard_eq_pow_finrank (K := A ⧸ Ideal.span {π₁ * (u : A)})
      (V := superlatticeSubspace (K := K) hπ₂.ne_zero Λ.1 Λ'.1)
    have hcard_k : Nat.card (A ⧸ Ideal.span {π₁ * (u : A)}) = Nat.card (A ⧸ Ideal.span {π₁}) :=
      congrArg (fun I : Ideal A ↦ Nat.card (A ⧸ I)) hspan
    rw [Nat.card_congr eAdd.toEquiv, h2, hcard_k] at h1
    have hgt : 1 < Nat.card (A ⧸ Ideal.span {π₁}) := by
      have : Fintype (A ⧸ Ideal.span {π₁}) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    exact (Nat.pow_right_injective hgt h1).symm
  exact ⟨fun ⟨h1, h2, hd⟩ ↦ ⟨h1, hinv_eq.symm ▸ h2, (hfin_eq h2).symm.trans hd⟩,
    fun ⟨h1, h2, hd⟩ ↦ ⟨h1, hinv_eq ▸ h2, (hfin_eq (hinv_eq ▸ h2)).trans hd⟩⟩

private lemma card_quotient_two_step {r : ℕ} {π : A} (hπ : Irreducible π)
    {Λ M : RankLattice A V r}
    (hΛM : Λ.1 ≤ M.1) (hMπ2 : M.1 ≤ invSmulLattice K π (invSmulLattice K π Λ.1)) :
    let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
    let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
    let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ.1
    let U₀ := superlatticeSubspace (K := K) hπ.ne_zero Λ.1 (Λ.1 ⊔ (π • M.1))
    let U₁ := superlatticeSubspace (K := K) hπ.ne_zero Λ.1 (M.1 ⊓ invSmulLattice K π Λ.1)
    Nat.card (M.1 ⧸ Λ.1.comap M.1.subtype) =
      Nat.card (A ⧸ Ideal.span {π}) ^
        (2 * Module.finrank (A ⧸ Ideal.span {π}) U₀ +
          Module.finrank (A ⧸ Ideal.span {π}) (U₁ ⧸ U₀.comap U₁.subtype)) := by
  intro _ _ _ U₀ U₁
  set P := Nat.card (A ⧸ Ideal.span {π})
  have : FiniteDimensional (A ⧸ Ideal.span {π})
      ((invSmulLattice K π Λ.1) ⧸ Λ.1.comap (invSmulLattice K π Λ.1).subtype) :=
    Module.Finite.equiv (latticeQuotientEquivPi (K := K) hπ.ne_zero Λ.2).symm
  have hπM_inv : π • M.1 ≤ invSmulLattice K π Λ.1 := by
    rintro _ ⟨x, hxM, rfl⟩; exact (mem_invSmulLattice_iff (K := K) hπ.ne_zero).mp (hMπ2 hxM)
  let L₁ : Submodule A V := M.1 ⊓ invSmulLattice K π Λ.1
  have hL₀_le_L₁ : Λ.1 ⊔ (π • M.1) ≤ L₁ :=
    sup_le (le_inf hΛM (le_invSmulLattice (K := K) hπ.ne_zero Λ.1))
      (le_inf (by rintro _ ⟨x, hxM, rfl⟩; exact M.1.smul_mem π hxM) hπM_inv)
  have hU₀_le_U₁ : U₀ ≤ U₁ := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hL₀_le_L₁ hx, rfl⟩
  let qMap := (Λ.1.comap (invSmulLattice K π Λ.1).subtype).mkQ
  let φ : M.1 →+ U₀ :=
    { toFun := fun x ↦ ⟨qMap ⟨π • x.1, hπM_inv ⟨x.1, x.2, rfl⟩⟩,
        ⟨⟨π • x.1, hπM_inv ⟨x.1, x.2, rfl⟩⟩, Submodule.mem_sup_right ⟨x.1, x.2, rfl⟩, rfl⟩⟩
      map_zero' := Subtype.ext <| by
        change qMap ⟨π • (0 : V), _⟩ = 0
        have : (⟨π • (0 : V), hπM_inv ⟨0, M.1.zero_mem, rfl⟩⟩ : invSmulLattice K π Λ.1) = 0 :=
          Subtype.ext (smul_zero π)
        rw [this, map_zero]
      map_add' := fun x y ↦ Subtype.ext <| by
        change qMap ⟨π • (x.1 + y.1), _⟩ = qMap _ + qMap _
        rw [← map_add qMap]; congr 1; exact Subtype.ext (smul_add π x.1 y.1) }
  have hker : φ.ker = (L₁.comap M.1.subtype).toAddSubgroup := by
    ext ⟨x, hxM⟩
    change (⟨qMap ⟨π • x, _⟩, _⟩ : U₀) = 0 ↔ x ∈ M.1 ∧ x ∈ invSmulLattice K π Λ.1
    rw [Subtype.ext_iff, mem_invSmulLattice_iff (K := K) hπ.ne_zero]
    have hq := Submodule.Quotient.mk_eq_zero (Λ.1.comap (invSmulLattice K π Λ.1).subtype)
      (x := ⟨π • x, hπM_inv ⟨x, hxM, rfl⟩⟩)
    exact ⟨fun h0 ↦ ⟨hxM, hq.mp h0⟩, fun ⟨_, hπx⟩ ↦ hq.mpr hπx⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨_, ⟨⟨z, hzInv⟩, hzL₀, rfl⟩⟩
    obtain ⟨a, haΛ, _, ⟨x, hxM, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hzL₀
    refine ⟨⟨x, hxM⟩, Subtype.ext ?_⟩
    change qMap ⟨π • x, _⟩ = qMap ⟨a + π • x, _⟩
    have h0 : qMap (⟨a + π • x, hzInv⟩ - ⟨π • x, hπM_inv ⟨x, hxM, rfl⟩⟩) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (by change (a + π • x) - π • x ∈ Λ.1; simpa using haΛ)
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  have eM : (M.1 ⧸ L₁.comap M.1.subtype) ≃+ U₀ :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  have hcard_M_L₁ : Nat.card (M.1 ⧸ L₁.comap M.1.subtype) =
      P ^ Module.finrank (A ⧸ Ideal.span {π}) U₀ := by
    rw [Nat.card_congr eM.toEquiv, Module.natCard_eq_pow_finrank (K := A ⧸ Ideal.span {π})]
  have hcard_U₁ : Nat.card U₁ = P ^ (Module.finrank (A ⧸ Ideal.span {π}) U₀ +
      Module.finrank (A ⧸ Ideal.span {π}) (U₁ ⧸ U₀.comap U₁.subtype)) := by
    rw [Module.natCard_eq_pow_finrank (K := A ⧸ Ideal.span {π})]; congr 1
    have hrk := Submodule.finrank_quotient_add_finrank (U₀.comap U₁.subtype)
    rw [(Submodule.comapSubtypeEquivOfLe hU₀_le_U₁).finrank_eq] at hrk; omega
  have hmul := Submodule.card_quotient_mul_card_quotient (L₁.comap M.1.subtype)
    (Λ.1.comap M.1.subtype)
    (Submodule.comap_mono (le_inf hΛM (le_invSmulLattice (K := K) hπ.ne_zero Λ.1)))
  have hcard_map :
      Nat.card ((L₁.comap M.1.subtype).map (Λ.1.comap M.1.subtype).mkQ) = Nat.card U₁ :=
    Nat.card_congr ((quotientMapAddEquiv (inf_le_left : L₁ ≤ M.1)).trans
      (superlatticeQuotientAddEquiv (K := K) hπ.ne_zero inf_le_right)).toEquiv
  rw [← hmul, hcard_map, hcard_U₁, hcard_M_L₁, ← pow_add]; congr 1; omega

private lemma card_intermediate_same_prime_formula {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] {Λ M : RankLattice A V r}
    (hΛM : Λ.1 ≤ M.1) (hMπ2 : M.1 ≤ invSmulLattice K π (invSmulLattice K π Λ.1)) (a b : ℕ) :
    let _ : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
    let _ : Field (A ⧸ Ideal.span {π}) := Ideal.Quotient.field (Ideal.span {π})
    let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ.1
    let U₀ := superlatticeSubspace (K := K) hπ.ne_zero Λ.1 (Λ.1 ⊔ (π • M.1))
    let U₁ := superlatticeSubspace (K := K) hπ.ne_zero Λ.1 (M.1 ⊓ invSmulLattice K π Λ.1)
    let d₀ := Module.finrank (A ⧸ Ideal.span {π}) U₀
    let d₁ := Module.finrank (A ⧸ Ideal.span {π}) (U₁ ⧸ U₀.comap U₁.subtype)
    ((heckeSuperlattices K π hπ a Λ).filter
      (fun Λ' ↦ M ∈ heckeSuperlattices K π hπ b Λ')).card =
      if a + b = 2 * d₀ + d₁ ∧ d₀ ≤ a then
        grassmannCard (Nat.card (A ⧸ Ideal.span {π})) d₁ (a - d₀) else 0 := by
  classical
  intro _ _ _ U₀ U₁ d₀ d₁
  set P := Nat.card (A ⧸ Ideal.span {π})
  have hPgt : 1 < P := by
    have : Fintype (A ⧸ Ideal.span {π}) := Fintype.ofFinite _
    change 1 < Nat.card (A ⧸ Ideal.span {π})
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have : FiniteDimensional (A ⧸ Ideal.span {π})
      ((invSmulLattice K π Λ.1) ⧸ Λ.1.comap (invSmulLattice K π Λ.1).subtype) :=
    Module.Finite.equiv (latticeQuotientEquivPi (K := K) hπ.ne_zero Λ.2).symm
  let L₀ : Submodule A V := Λ.1 ⊔ (π • M.1)
  let L₁ : Submodule A V := M.1 ⊓ invSmulLattice K π Λ.1
  have hL₀_le_L₁ : L₀ ≤ L₁ := sup_le (le_inf hΛM (le_invSmulLattice (K := K) hπ.ne_zero Λ.1))
    (le_inf (by rintro _ ⟨x, hx, rfl⟩; exact M.1.smul_mem π hx)
      (by rintro _ ⟨x, hx, rfl⟩; exact (mem_invSmulLattice_iff (K := K) hπ.ne_zero).mp (hMπ2 hx)))
  have hU₀_le_U₁ : U₀ ≤ U₁ := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hL₀_le_L₁ hx, rfl⟩
  have hcard_M_Λ := card_quotient_two_step (K := K) hπ hΛM hMπ2
  dsimp only at hcard_M_Λ
  have hdim_sum : ∀ (Λ' : RankLattice A V r), Λ.1 ≤ Λ'.1 → Λ'.1 ≤ invSmulLattice K π Λ.1 →
      Λ'.1 ≤ M.1 → M.1 ≤ invSmulLattice K π Λ'.1 →
      let _ := latticeQuotientModule (K := K) hπ.ne_zero Λ'.1
      Module.finrank (A ⧸ Ideal.span {π}) (superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ'.1) +
        Module.finrank (A ⧸ Ideal.span {π}) (superlatticeSubspace (K := K) hπ.ne_zero Λ'.1 M.1) =
        2 * d₀ + d₁ := by
    intro Λ' h1 h2 h3 h4 _
    have : FiniteDimensional (A ⧸ Ideal.span {π})
        ((invSmulLattice K π Λ'.1) ⧸ Λ'.1.comap (invSmulLattice K π Λ'.1).subtype) :=
      Module.Finite.equiv (latticeQuotientEquivPi (K := K) hπ.ne_zero Λ'.2).symm
    have hmul := Submodule.card_quotient_mul_card_quotient (Λ'.1.comap M.1.subtype)
      (Λ.1.comap M.1.subtype) (Submodule.comap_mono h1)
    have hc1 : Nat.card ((Λ'.1.comap M.1.subtype).map (Λ.1.comap M.1.subtype).mkQ) =
        P ^ Module.finrank (A ⧸ Ideal.span {π})
          (superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ'.1) := by
      rw [Nat.card_congr ((quotientMapAddEquiv h3).trans
            (superlatticeQuotientAddEquiv (K := K) hπ.ne_zero h2)).toEquiv,
        Module.natCard_eq_pow_finrank (K := A ⧸ Ideal.span {π})]
    have hc2 : Nat.card (M.1 ⧸ Λ'.1.comap M.1.subtype) = P ^ Module.finrank (A ⧸ Ideal.span {π})
        (superlatticeSubspace (K := K) hπ.ne_zero Λ'.1 M.1) := by
      rw [Nat.card_congr (superlatticeQuotientAddEquiv (K := K) hπ.ne_zero h4).toEquiv,
        Module.natCard_eq_pow_finrank (K := A ⧸ Ideal.span {π})]
    rw [hc1, hc2, hcard_M_Λ, ← pow_add] at hmul; exact Nat.pow_right_injective hPgt hmul
  have hchar : ∀ Λ' : RankLattice A V r,
      (Λ' ∈ (heckeSuperlattices K π hπ a Λ).filter (fun Λ' ↦ M ∈ heckeSuperlattices K π hπ b Λ')) ↔
        (Λ.1 ≤ Λ'.1 ∧ Λ'.1 ≤ invSmulLattice K π Λ.1 ∧
          U₀ ≤ superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ'.1 ∧
          superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ'.1 ≤ U₁ ∧
          Module.finrank (A ⧸ Ideal.span {π})
            (superlatticeSubspace (K := K) hπ.ne_zero Λ.1 Λ'.1) = a ∧
          a + b = 2 * d₀ + d₁) := by
    intro Λ'; rw [Finset.mem_filter, mem_heckeSuperlattices_iff, mem_heckeSuperlattices_iff]
    refine ⟨fun ⟨⟨h1, h2, ha⟩, ⟨h3, h4, hb⟩⟩ ↦ ?_, fun ⟨h1, h2, hU₀, hU₁, ha, hab⟩ ↦ ?_⟩
    · have hL₀_Λ' : L₀ ≤ Λ'.1 := sup_le h1 (by
        rintro _ ⟨x, hx, rfl⟩; exact (mem_invSmulLattice_iff (K := K) hπ.ne_zero).mp (h4 hx))
      have hs := hdim_sum Λ' h1 h2 h3 h4; dsimp only at hs; rw [ha, hb] at hs
      exact ⟨h1, h2, fun _ ⟨x, hx, hEq⟩ ↦ ⟨x, hL₀_Λ' hx, hEq⟩,
        fun _ ⟨x, hx, hEq⟩ ↦ ⟨x, ⟨h3 hx, h2 hx⟩, hEq⟩, ha, hs⟩
    · have hL₀_Λ' : L₀ ≤ Λ'.1 := fun x hx ↦
        (mem_superlatticeSubspace_mk_iff (K := K) hπ.ne_zero h1 ⟨x, (hL₀_le_L₁ hx).2⟩).mp
          (hU₀ ⟨⟨x, (hL₀_le_L₁ hx).2⟩, hx, rfl⟩)
      have h3 : Λ'.1 ≤ M.1 := fun x hx ↦
        ((mem_superlatticeSubspace_mk_iff (K := K) hπ.ne_zero (le_sup_left.trans hL₀_le_L₁)
          ⟨x, h2 hx⟩).mp (hU₁ ⟨⟨x, h2 hx⟩, hx, rfl⟩)).1
      have h4 : M.1 ≤ invSmulLattice K π Λ'.1 := fun x hxM ↦
        (mem_invSmulLattice_iff (K := K) hπ.ne_zero).mpr
          (hL₀_Λ' (Submodule.mem_sup_right ⟨x, hxM, rfl⟩))
      have hs := hdim_sum Λ' h1 h2 h3 h4; dsimp only at hs; rw [ha] at hs
      exact ⟨⟨h1, h2, ha⟩, ⟨h3, h4, by omega⟩⟩
  split_ifs with hgood
  · rcases hgood with ⟨hab, hd₀a⟩
    have hdim_U₀com : Module.finrank (A ⧸ Ideal.span {π}) (U₀.comap U₁.subtype) = d₀ :=
      (Submodule.comapSubtypeEquivOfLe hU₀_le_U₁).finrank_eq
    let e₀ := heckeSuperlatticeEquivSubspace (K := K) hπ a Λ
    have e₁ : {Λ' : RankLattice A V r //
          Λ' ∈ (heckeSuperlattices K π hπ a Λ).filter
            (fun Λ' ↦ M ∈ heckeSuperlattices K π hπ b Λ')} ≃
        {U : Submodule (A ⧸ Ideal.span {π})
          ((invSmulLattice K π Λ.1) ⧸ Λ.1.comap (invSmulLattice K π Λ.1).subtype) //
          U₀ ≤ U ∧ U ≤ U₁ ∧ Module.finrank (A ⧸ Ideal.span {π}) U = a} :=
      { toFun := fun ⟨Λ', hΛ'⟩ ↦
          have hc := (hchar Λ').mp hΛ'
          ⟨(e₀ ⟨Λ', hc.1, hc.2.1, hc.2.2.2.2.1⟩).1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
        invFun := fun ⟨U, hU₀, hU₁, ha⟩ ↦
          let x := e₀.symm ⟨U, ha⟩
          have hUeq : superlatticeSubspace (K := K) hπ.ne_zero Λ.1 x.1.1 = U :=
            superlatticeSubspace_subspaceToSuperlattice (K := K) hπ.ne_zero Λ.1 U
          ⟨x.1, (hchar x.1).mpr ⟨x.2.1, x.2.2.1, hUeq.symm ▸ hU₀, hUeq.symm ▸ hU₁, x.2.2.2, hab⟩⟩
        left_inv := fun ⟨Λ', _⟩ ↦ Subtype.ext <| by simp
        right_inv := fun ⟨U, _, _, _⟩ ↦ Subtype.ext <|
          superlatticeSubspace_subspaceToSuperlattice (K := K) hπ.ne_zero Λ.1 U }
    have e₂ : {U : Submodule (A ⧸ Ideal.span {π})
          ((invSmulLattice K π Λ.1) ⧸ Λ.1.comap (invSmulLattice K π Λ.1).subtype) //
          U₀ ≤ U ∧ U ≤ U₁ ∧ Module.finrank (A ⧸ Ideal.span {π}) U = a} ≃
        {W' : Submodule (A ⧸ Ideal.span {π}) U₁ //
          U₀.comap U₁.subtype ≤ W' ∧ Module.finrank (A ⧸ Ideal.span {π}) W' = a} :=
      { toFun := fun ⟨U, hU₀, hU₁, ha⟩ ↦
          ⟨U.comap U₁.subtype, Submodule.comap_mono hU₀,
            (Submodule.comapSubtypeEquivOfLe hU₁).finrank_eq.trans ha⟩
        invFun := fun ⟨W', hW'₀, hW'a⟩ ↦
          ⟨W'.map U₁.subtype, fun x hx ↦ ⟨⟨x, hU₀_le_U₁ hx⟩, hW'₀ hx, rfl⟩,
            by rintro _ ⟨y, _, rfl⟩; exact y.2,
            (Submodule.equivMapOfInjective U₁.subtype (Submodule.subtype_injective U₁) W')
              |>.finrank_eq.symm.trans hW'a⟩
        left_inv := fun ⟨U, _, hU₁, _⟩ ↦ Subtype.ext <| by
          ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
            Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hU₁ hx, hx⟩⟩
        right_inv := fun ⟨W', _, _⟩ ↦ Subtype.ext <|
          Submodule.comap_map_eq_of_injective (Submodule.subtype_injective U₁) W' }
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
      Nat.card_congr ((e₁.trans e₂).trans
        (equivSubspaceQuotient (U₀.comap U₁.subtype) (hdim_U₀com ▸ hd₀a))),
      card_subspace_finrank_eq, hdim_U₀com]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro Λ' hΛ'; have hc := (hchar Λ').mp hΛ'
    exact hgood ⟨hc.2.2.2.2.2, hc.2.2.2.2.1 ▸ Submodule.finrank_mono hc.2.2.1⟩

private lemma card_intermediate_same_prime {r : ℕ} {π : A} (hπ : Irreducible π)
    [Finite (A ⧸ Ideal.span {π})] (i j : ℕ) (Λ M : RankLattice A V r) :
    ((heckeSuperlattices K π hπ i Λ).filter
      (fun Λ' ↦ M ∈ heckeSuperlattices K π hπ j Λ')).card =
    ((heckeSuperlattices K π hπ j Λ).filter
      (fun Λ'' ↦ M ∈ heckeSuperlattices K π hπ i Λ'')).card := by
  classical
  by_cases hcond : Λ.1 ≤ M.1 ∧ M.1 ≤ invSmulLattice K π (invSmulLattice K π Λ.1)
  · rcases hcond with ⟨hΛM, hMπ2⟩
    have h1 := card_intermediate_same_prime_formula (K := K) hπ hΛM hMπ2 i j
    have h2 := card_intermediate_same_prime_formula (K := K) hπ hΛM hMπ2 j i
    dsimp only at h1 h2; rw [h1, h2]
    have hsym : ∀ P d₀ d₁,
        (if i + j = 2 * d₀ + d₁ ∧ d₀ ≤ i then grassmannCard P d₁ (i - d₀) else 0) =
        (if j + i = 2 * d₀ + d₁ ∧ d₀ ≤ j then grassmannCard P d₁ (j - d₀) else 0) := by
      intro P d₀ d₁
      split_ifs with hA hB hB
      · rw [show j - d₀ = d₁ - (i - d₀) by omega, grassmannCard_symm (by omega)]
      · exact grassmannCard_eq_zero_of_lt (by omega)
      · exact (grassmannCard_eq_zero_of_lt (by omega)).symm
      · rfl
    exact hsym _ _ _
  · have hemp : ∀ a b, (heckeSuperlattices K π hπ a Λ).filter
        (fun Λ' ↦ M ∈ heckeSuperlattices K π hπ b Λ') = ∅ := fun a b ↦
      Finset.filter_eq_empty_iff.mpr fun Λ' hΛ' hM' ↦ by
        rw [mem_heckeSuperlattices_iff] at hΛ' hM'
        exact hcond ⟨hΛ'.1.trans hM'.1,
          hM'.2.1.trans (invSmulLattice_mono (K := K) hπ.ne_zero hΛ'.2.1)⟩
    rw [hemp i j, hemp j i]

/-- Full commutativity of divisor Hecke operators `T_{𝔭₁, i}` and `T_{𝔭₂, j}` for arbitrary
irreducibles `π₁, π₂ ∈ A` (both distinct and equal primes). -/
theorem commute_heckeDivisorOp {r : ℕ} {π₁ π₂ : A}
    (hπ₁ : Irreducible π₁) (hπ₂ : Irreducible π₂)
    [Finite (A ⧸ Ideal.span {π₁})] [Finite (A ⧸ Ideal.span {π₂})] (i j : ℕ) :
    Commute (heckeDivisorOp (V := V) (r := r) K π₁ hπ₁ i)
      (heckeDivisorOp (V := V) (r := r) K π₂ hπ₂ j) := by
  rw [Commute, SemiconjBy]; ext Λ M
  change (heckeDivisorOp K π₁ hπ₁ i (heckeDivisorOp K π₂ hπ₂ j (Finsupp.single Λ 1))) M =
    (heckeDivisorOp K π₂ hπ₂ j (heckeDivisorOp K π₁ hπ₁ i (Finsupp.single Λ 1))) M
  rw [heckeDivisorOp_comp_single_apply, heckeDivisorOp_comp_single_apply]; congr 1
  rcases hπ₁.isCoprime_or_dvd π₂ with hcop | hdvd
  · exact (card_intermediate_coprime (K := K) hπ₁ hπ₂ hcop i j Λ M).symm
  · have hass : Associated π₁ π₂ := by
      obtain ⟨u, rfl⟩ := hdvd
      exact ⟨((hπ₂.isUnit_or_isUnit rfl).resolve_left hπ₁.not_isUnit).unit, rfl⟩
    simp_rw [← heckeSuperlattices_associated (K := K) hπ₁ hπ₂ hass]
    exact card_intermediate_same_prime (K := K) hπ₁ j i Λ M

end HeckeDivisor

/-! ### Part 4: Non-vacuity witnesses (`ZMod 2`, `r = 2`, `i = 1`) -/

section NonVacuity

/-- Concrete Grassmannian witness over `𝔽₂ = ZMod 2` at `r = 2`, `i = 1`:
there are `grassmannCard 2 2 1 = 3` one-dimensional subspaces of `(ZMod 2)²`. -/
theorem witness_grassmannCard_zmod2_two_one :
    Nat.card {W : Submodule (ZMod 2) (Fin 2 → ZMod 2) // Module.finrank (ZMod 2) W = 1} = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := card_subspace_finrank_eq (k := ZMod 2) (V := Fin 2 → ZMod 2) 1
  rw [Module.finrank_fin_fun, Nat.card_zmod] at h
  exact h

/-- Concrete positive witness of `IsRankLattice`: `ℤ² ⊂ ℚ²` is a rank-`2` `ℤ`-lattice. -/
theorem witness_isRankLattice_pos :
    IsRankLattice ℤ 2 (Submodule.span ℤ (Set.range (Pi.basisFun ℚ (Fin 2)))) := by
  let b := Pi.basisFun ℚ (Fin 2)
  have e : (Fin 2 → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range b) :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 2)).symm.trans
      (Module.Basis.span (b.linearIndependent.restrict_scalars' ℤ)).repr.symm
  exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e,
    by rw [← e.finrank_eq, Module.finrank_fin_fun]⟩

/-- Concrete negative witness of `IsRankLattice`: `⊥ ≤ ℚ²` is not a rank-`2` `ℤ`-lattice. -/
theorem witness_isRankLattice_neg : ¬ IsRankLattice ℤ 2 (⊥ : Submodule ℤ (Fin 2 → ℚ)) := by
  intro h
  have h0 : Module.finrank ℤ (⊥ : Submodule ℤ (Fin 2 → ℚ)) = 0 := finrank_bot ℤ _
  have := h.2.2; omega

end NonVacuity

end DrinfeldModular
