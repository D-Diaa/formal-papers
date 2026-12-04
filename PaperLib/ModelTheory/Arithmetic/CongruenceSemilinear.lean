/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Arithmetic.HybridLinear
public import PaperLib.ModelTheory.QuantifierElimination.CooperSyntaxEquiv

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Congruence Rays, Semilinear Projection Closure, and Frobenius Coin Semigroups

This module constructs explicit `Presburger.LinearSetRep ℕ` and `Presburger.HybridLinearRep ℕ`
representations for univariate congruence-inequality solution sets over `ℕ`, proves Boolean and
`Fin.snoc`-projection closure of semilinear sets together with semilinearity of quantifier-free
Presburger formulas (`IntQFFormula` and `CooperFormula`) over `ℕ`, and analyzes the two-coin
Frobenius semigroup `frobeniusCoinSet a b` via hybrid linear representations and Cooper quantifier
elimination.

## Main definitions

- `PaperLib.ModelTheory.Arithmetic.congrRayBase`,
  `PaperLib.ModelTheory.Arithmetic.congrRayLinearSetRep`,
  `PaperLib.ModelTheory.Arithmetic.congrModSolutionsHybridRep`: explicit linear and hybrid linear
  representations of `{x : ℕ | k ≤ x ∧ m ∣ x - r}` and `{x : ℕ | k ≤ x ∧ m ∣ a * x + c}` (with
  `_def`, `_base`, `_periods` lemmas).
- `PaperLib.ModelTheory.Arithmetic.frobeniusCoinSet`,
  `PaperLib.ModelTheory.Arithmetic.frobeniusThreeFiveHybridRep`,
  `PaperLib.ModelTheory.Arithmetic.intPresExNonneg`,
  `PaperLib.ModelTheory.Arithmetic.frobeniusCoinIntPresFormula`,
  `PaperLib.ModelTheory.Arithmetic.frobeniusCoinCooperFormula`: the two-coin Frobenius semigroup,
  its explicit `(3, 5)` hybrid representation, and its `IntPresFormula` and `CooperFormula`
  encodings (with `_def` and `mem_frobeniusCoinSet_iff` lemmas).

## Main results

- **Univariate congruence-inequality representations**: `mem_congrRayLinearSetRep_iff`,
  `congrRayLinearSetRep_toSet_eq`, `mem_congrModSolutionsHybridRep_iff`,
  `linearSetRep_nonnegSolutions_hybrid`, `linearSet_nat_refine_period`, `linearSetRep_ge_nat`,
  and `not_mem_congrRayLinearSetRep_below`.
- **Semilinear closure and Cooper formula semilinearity**: `isSemilinearSet_snoc_proj`,
  `isSemilinearSet_castSucc_preimage`, `semilinearSet_booleanProjection_closed`,
  `isSemilinearSet_eval_intQFFormula_nat`, and `isSemilinearSet_eval_cooperFormula_nat`.
- **Frobenius two-coin semigroups**: `frobeniusCoinSet_eq_homoLinearSet`,
  `frobeniusCoinSet_isLinear_and_hybrid`, `frobeniusCoinSet_three_five_eq_hybrid`,
  `frobeniusCoinSet_three_five_threshold`, `eval_intPresExNonneg`,
  `eval_frobeniusCoinIntPresFormula`, and `eval_frobeniusCoinCooperFormula`.

## References

- S. Ginsburg and E. H. Spanier, *Semigroups, Presburger formulas, and languages*, Pacific Journal
  of Mathematics 16 (1966), 285–296.
- D. Chistikov and C. Haase, *The Taming of the Semi-Linear Set*, ICALP 2016, LIPIcs 55, 128:1–13.
- C. Haase, *A survival guide to Presburger arithmetic*, ACM SIGLOG News 5 (2018), 67–82.
- J. L. Ramírez Alfonsín, *The Diophantine Frobenius Problem*, Oxford Lecture Series in Mathematics
  and Its Applications 30, Oxford University Press, 2005, Chapter 2.

## Tags

Presburger arithmetic, semilinear set, hybrid linear set, congruence ray, Frobenius coin problem
-/

public section

namespace PaperLib.ModelTheory.Arithmetic

open Finset _root_.FirstOrder _root_.FirstOrder.Presburger Presburger Set
open PaperLib.FirstOrder.Presburger PaperLib.ModelTheory.QuantifierElimination

section CongruenceHybrid

/-- Canonical least element `≥ k` satisfying `(m : ℤ) ∣ x - r` (when `0 < m`; for `m = 0`,
totalized to `k + (r - k).toNat`). -/
def congrRayBase (k m : ℕ) (r : ℤ) : ℕ :=
  k + ((r - (k : ℤ)) % (m : ℤ)).toNat

/-- Definitional unfolding of `congrRayBase`. -/
theorem congrRayBase_def (k m : ℕ) (r : ℤ) :
    congrRayBase k m r = k + ((r - (k : ℤ)) % (m : ℤ)).toNat := by rfl

/-- Explicit `LinearSetRep ℕ` representing `{x : ℕ | k ≤ x ∧ (m : ℤ) ∣ (x : ℤ) - r}` for `0 < m`.
-/
def congrRayLinearSetRep (k m : ℕ) (r : ℤ) : LinearSetRep ℕ where
  base := congrRayBase k m r
  periods := {m}

/-- Definitional unfolding of `congrRayLinearSetRep`. -/
theorem congrRayLinearSetRep_def (k m : ℕ) (r : ℤ) :
    congrRayLinearSetRep k m r = ⟨congrRayBase k m r, {m}⟩ := by rfl

/-- Base of `congrRayLinearSetRep`. -/
@[simp, grind =]
theorem congrRayLinearSetRep_base (k m : ℕ) (r : ℤ) :
    (congrRayLinearSetRep k m r).base = congrRayBase k m r := by rfl

/-- Period finset of `congrRayLinearSetRep`. -/
@[simp, grind =]
theorem congrRayLinearSetRep_periods (k m : ℕ) (r : ℤ) :
    (congrRayLinearSetRep k m r).periods = {m} := by rfl

private lemma mem_linearSet_singleton_nat_iff (b m x : ℕ) :
    x ∈ linearSet b {m} ↔ ∃ q : ℕ, x = b + q * m := by
  rw [mem_linearSet_iff_exists_finsupp]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c ⟨m, Finset.mem_singleton_self m⟩, ?_⟩
    have hsing : ({m} : Finset ℕ).attach = {⟨m, Finset.mem_singleton_self m⟩} := by
      ext ⟨y, hy⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simpa using hy
    rw [Finset.sum_coe_sort_eq_attach, hsing, Finset.sum_singleton]
    simp [smul_eq_mul]
  · rintro ⟨q, rfl⟩
    refine ⟨fun _ ↦ q, ?_⟩
    have hsing : ({m} : Finset ℕ).attach = {⟨m, Finset.mem_singleton_self m⟩} := by
      ext ⟨y, hy⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simpa using hy
    rw [Finset.sum_coe_sort_eq_attach, hsing, Finset.sum_singleton]
    simp [smul_eq_mul]

/-- Exact characterization of `(congrRayLinearSetRep k m r).toSet` for `0 < m`: it equals the
solution set `{x : ℕ | k ≤ x ∧ (m : ℤ) ∣ (x : ℤ) - r}`. -/
@[grind =]
theorem mem_congrRayLinearSetRep_iff {k m : ℕ} (hm : 0 < m) (r : ℤ) {x : ℕ} :
    x ∈ (congrRayLinearSetRep k m r).toSet ↔ k ≤ x ∧ (m : ℤ) ∣ (x : ℤ) - r := by
  rw [LinearSetRep.mem_toSet_iff, congrRayLinearSetRep_periods, congrRayLinearSetRep_base,
    mem_linearSet_singleton_nat_iff]
  have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  have hmod_nn : 0 ≤ (r - (k : ℤ)) % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
  have hmod_lt : (r - (k : ℤ)) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
  have hbase_ge : k ≤ congrRayBase k m r := Nat.le_add_right k _
  have hbase_div : (m : ℤ) ∣ ((congrRayBase k m r : ℤ) - r) := by
    refine ⟨-((r - (k : ℤ)) / (m : ℤ)), ?_⟩
    have hdiv := Int.mul_ediv_add_emod (r - (k : ℤ)) (m : ℤ)
    rw [congrRayBase_def, Nat.cast_add, Int.toNat_of_nonneg hmod_nn]
    linarith
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨le_trans hbase_ge (Nat.le_add_right _ _), ?_⟩
    have hdiff : ((congrRayBase k m r + q * m : ℕ) : ℤ) - r =
        ((congrRayBase k m r : ℤ) - r) + (m : ℤ) * (q : ℤ) := by
      push_cast; ring
    rw [hdiff]
    exact dvd_add hbase_div (dvd_mul_right _ _)
  · rintro ⟨hkx, hdvd⟩
    have hdvd_diff : (m : ℤ) ∣ ((x : ℤ) - (congrRayBase k m r : ℤ)) := by
      have hsub : (x : ℤ) - (congrRayBase k m r : ℤ) =
          ((x : ℤ) - r) - ((congrRayBase k m r : ℤ) - r) := by ring
      rw [hsub]
      exact dvd_sub hdvd hbase_div
    rcases hdvd_diff with ⟨q, hq⟩
    have hlt_neg : -(m : ℤ) < (x : ℤ) - (congrRayBase k m r : ℤ) := by
      rw [congrRayBase_def, Nat.cast_add, Int.toNat_of_nonneg hmod_nn]
      omega
    have hq_nonneg : 0 ≤ q := by
      by_contra hqneg
      have : q ≤ -1 := by omega
      have : (m : ℤ) * q ≤ -(m : ℤ) := by nlinarith
      linarith
    refine ⟨q.toNat, ?_⟩
    have hq_eq : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
    have hx_eq : (x : ℤ) = (congrRayBase k m r : ℤ) + (q.toNat : ℤ) * (m : ℤ) := by
      rw [hq_eq, mul_comm q (m : ℤ), ← hq]; ring
    exact_mod_cast hx_eq

/-- Set-level identity for `(congrRayLinearSetRep k m r).toSet`. -/
theorem congrRayLinearSetRep_toSet_eq {k m : ℕ} (hm : 0 < m) (r : ℤ) :
    (congrRayLinearSetRep k m r).toSet = {x : ℕ | k ≤ x ∧ (m : ℤ) ∣ (x : ℤ) - r} := by
  ext x; exact mem_congrRayLinearSetRep_iff hm r

/-- Explicit `HybridLinearRep ℕ` representing `{x : ℕ | k ≤ x ∧ (m : ℤ) ∣ a * (x : ℤ) + c}` for
`0 < m`. -/
def congrModSolutionsHybridRep (k m : ℕ) (a c : ℤ) : HybridLinearRep ℕ where
  bases := ((Finset.range m).filter fun r ↦ decide ((m : ℤ) ∣ a * ((k + r : ℕ) : ℤ) + c)).image
    (k + ·)
  periods := {m}

/-- Definitional unfolding of `congrModSolutionsHybridRep`. -/
theorem congrModSolutionsHybridRep_def (k m : ℕ) (a c : ℤ) :
    congrModSolutionsHybridRep k m a c =
      ⟨((Finset.range m).filter fun r ↦ decide ((m : ℤ) ∣ a * ((k + r : ℕ) : ℤ) + c)).image
        (k + ·), {m}⟩ := by rfl

/-- Exact membership characterization for `(congrModSolutionsHybridRep k m a c).toSet` when
`0 < m`. -/
@[grind =]
theorem mem_congrModSolutionsHybridRep_iff {k m : ℕ} (hm : 0 < m) (a c : ℤ) {x : ℕ} :
    x ∈ (congrModSolutionsHybridRep k m a c).toSet ↔ k ≤ x ∧ (m : ℤ) ∣ a * (x : ℤ) + c := by
  rw [HybridLinearRep.mem_toSet_iff]
  simp only [congrModSolutionsHybridRep_def, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨b, ⟨r, ⟨_, hr_div⟩, rfl⟩, hx⟩
    rw [mem_linearSet_singleton_nat_iff] at hx
    rcases hx with ⟨q, rfl⟩
    refine ⟨le_trans (Nat.le_add_right k r) (Nat.le_add_right _ _), ?_⟩
    have hexp : a * ((k + r + q * m : ℕ) : ℤ) + c =
        (a * ((k + r : ℕ) : ℤ) + c) + (m : ℤ) * (a * (q : ℤ)) := by
      push_cast; ring
    rw [hexp]
    exact dvd_add hr_div (dvd_mul_right _ _)
  · rintro ⟨hkx, hdiv⟩
    set r := (x - k) % m
    set q := (x - k) / m
    have hr_lt : r < m := Nat.mod_lt (x - k) hm
    have hx_eq : x = k + r + q * m := by
      have hdm := Nat.div_add_mod (x - k) m
      calc
        x = k + (x - k) := by omega
        _ = k + (m * q + r) := by rw [hdm]
        _ = k + r + q * m := by ring
    have hr_div : (m : ℤ) ∣ a * ((k + r : ℕ) : ℤ) + c := by
      have heq : a * ((k + r : ℕ) : ℤ) + c =
          (a * (x : ℤ) + c) - (m : ℤ) * (a * (q : ℤ)) := by
        rw [hx_eq]; push_cast; ring
      rw [heq]
      exact dvd_sub hdiv (dvd_mul_right _ _)
    refine ⟨k + r, ⟨r, ⟨hr_lt, hr_div⟩, rfl⟩, ?_⟩
    rw [mem_linearSet_singleton_nat_iff]
    exact ⟨q, hx_eq⟩

/-- Univariate congruence-inequality solution sets over `ℕ` are represented by `LinearSetRep ℕ`
and `HybridLinearRep ℕ`, hence are linear and hybrid linear. -/
theorem linearSetRep_nonnegSolutions_hybrid {k m : ℕ} (hm : 0 < m) (r a c : ℤ) :
    ({x : ℕ | k ≤ x ∧ (m : ℤ) ∣ (x : ℤ) - r} = (congrRayLinearSetRep k m r).toSet ∧
      IsLinearSet {x : ℕ | k ≤ x ∧ (m : ℤ) ∣ (x : ℤ) - r} ∧
      IsHybridLinearSet {x : ℕ | k ≤ x ∧ (m : ℤ) ∣ (x : ℤ) - r}) ∧
    ({x : ℕ | k ≤ x ∧ (m : ℤ) ∣ a * (x : ℤ) + c} = (congrModSolutionsHybridRep k m a c).toSet ∧
      IsHybridLinearSet {x : ℕ | k ≤ x ∧ (m : ℤ) ∣ a * (x : ℤ) + c}) := by
  have h1 : {x : ℕ | k ≤ x ∧ (m : ℤ) ∣ (x : ℤ) - r} = (congrRayLinearSetRep k m r).toSet :=
    (congrRayLinearSetRep_toSet_eq hm r).symm
  have h2 : {x : ℕ | k ≤ x ∧ (m : ℤ) ∣ a * (x : ℤ) + c} =
      (congrModSolutionsHybridRep k m a c).toSet := by
    ext x; exact (mem_congrModSolutionsHybridRep_iff hm a c).symm
  refine ⟨⟨h1, ?_, ?_⟩, ⟨h2, ?_⟩⟩
  · rw [h1]; exact (congrRayLinearSetRep k m r).isLinearSet_toSet
  · rw [h1]; exact (congrRayLinearSetRep k m r).isLinearSet_toSet.isHybridLinearSet
  · rw [h2]; exact isHybridLinearSet_toSet (congrModSolutionsHybridRep k m a c)

/-- Period-refinement lemma in `ℕ`: a linear set `linearSet b {m}` splits as a same-period
hybrid union of `q` translates with period `q * m` whenever `0 < q`. -/
theorem linearSet_nat_refine_period (b m q : ℕ) (hq : 0 < q) :
    linearSet b {m} = ⋃ j ∈ Finset.range q, linearSet (b + j * m) {q * m} := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, mem_linearSet_singleton_nat_iff]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k % q, Nat.mod_lt k hq, k / q, ?_⟩
    have hdm := Nat.div_add_mod k q
    calc
      b + k * m = b + (q * (k / q) + k % q) * m := by rw [hdm]
      _ = b + (k % q) * m + (k / q) * (q * m) := by ring
  · rintro ⟨j, _, t, rfl⟩
    exact ⟨j + t * q, by ring⟩

/-- A ray `{x : ℕ | k ≤ x}` is represented by `LinearSetRep ℕ` `⟨k, {1}⟩` and is linear and hybrid
linear. -/
theorem linearSetRep_ge_nat (k : ℕ) :
    {x : ℕ | k ≤ x} = (⟨k, {1}⟩ : LinearSetRep ℕ).toSet ∧
      IsLinearSet {x : ℕ | k ≤ x} ∧ IsHybridLinearSet {x : ℕ | k ≤ x} := by
  have heq : {x : ℕ | k ≤ x} = (⟨k, {1}⟩ : LinearSetRep ℕ).toSet := by
    ext x
    rw [Set.mem_ofPred_eq, LinearSetRep.mem_toSet_iff, mem_linearSet_singleton_nat_iff]
    simp only [mul_one]
    exact ⟨fun h ↦ ⟨x - k, by omega⟩, fun ⟨q, hq⟩ ↦ by subst hq; exact Nat.le_add_right k q⟩
  exact ⟨heq, by rw [heq]; exact LinearSetRep.isLinearSet_toSet ⟨k, {1}⟩,
    by rw [heq]; exact (LinearSetRep.isLinearSet_toSet ⟨k, {1}⟩).isHybridLinearSet⟩

/-- Points strictly below `k` do not lie in `(congrRayLinearSetRep k m r).toSet`. -/
theorem not_mem_congrRayLinearSetRep_below {k m : ℕ} (hm : 0 < m) (r : ℤ) {x : ℕ}
    (hx : x < k) : x ∉ (congrRayLinearSetRep k m r).toSet := by
  rw [mem_congrRayLinearSetRep_iff hm r]
  exact fun h ↦ absurd h.1 (not_le.mpr hx)

end CongruenceHybrid

section SemilinearClosure

private def snocSumEquiv (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Fin 1 where
  toFun := Fin.lastCases (Sum.inr 0) Sum.inl
  invFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  left_inv := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  right_inv := by
    rintro (j | k)
    · simp
    · fin_cases k; simp

/-- Semilinear sets in `Fin (n + 1) → M` are closed under projection forgetting the last
`Fin.snoc` coordinate. -/
theorem isSemilinearSet_snoc_proj {M : Type*} [AddCommMonoid M] {n : ℕ}
    {s : Set (Fin (n + 1) → M)} (hs : IsSemilinearSet s) :
    IsSemilinearSet {x : Fin n → M | ∃ y : M, Fin.snoc x y ∈ s} := by
  let e : (Fin n ⊕ Fin 1 → M) ≃+ (Fin (n + 1) → M) :=
    { toFun := fun f i ↦ f (snocSumEquiv n i)
      invFun := fun g s ↦ g ((snocSumEquiv n).symm s)
      left_inv := fun f ↦ by ext s; simp
      right_inv := fun g ↦ by ext i; simp
      map_add' := fun _ _ ↦ rfl }
  have hs' : IsSemilinearSet (e.symm '' s) := hs.image e.symm
  have hproj := IsSemilinearSet.proj (M := M) (ι := Fin n) (κ := Fin 1) hs'
  have heq : {x : Fin n → M | ∃ y : M, Fin.snoc x y ∈ s} =
      {x : Fin n → M | ∃ y : Fin 1 → M, Sum.elim x y ∈ e.symm '' s} := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun _ ↦ y, ⟨Fin.snoc x y, hy, ?_⟩⟩
      ext (i | j)
      · simp [e, snocSumEquiv]
      · fin_cases j
        simp [e, snocSumEquiv]
    · rintro ⟨y, ⟨w, hw, hweq⟩⟩
      refine ⟨y 0, ?_⟩
      have hws : w = Fin.snoc x (y 0) := by
        ext i
        have hcomp := congrFun hweq (snocSumEquiv n i)
        have heval : e.symm w (snocSumEquiv n i) = w ((snocSumEquiv n).symm (snocSumEquiv n i)) :=
          rfl
        rw [heval, Equiv.symm_apply_apply] at hcomp
        rw [hcomp]
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [snocSumEquiv]
        · simp [snocSumEquiv]
      rwa [← hws]
  rw [heq]
  exact hproj

/-- Lifting a semilinear set `s : Set (Fin n → M)` along `Fin.castSucc` preserves semilinearity
whenever `[AddMonoid.FG M]`. -/
theorem isSemilinearSet_castSucc_preimage {M : Type*} [AddCommMonoid M] [AddMonoid.FG M]
    {n : ℕ} {s : Set (Fin n → M)} (hs : IsSemilinearSet s) :
    IsSemilinearSet {v : Fin (n + 1) → M | (fun i ↦ v i.castSucc) ∈ s} := by
  let projHom : (Fin (n + 1) → M) →+ (Fin n → M) :=
    { toFun := fun v i ↦ v i.castSucc
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact hs.preimage projHom

/-- Simultaneous Boolean and `Fin.snoc`-projection closure of semilinear sets over `ℕ`. -/
theorem semilinearSet_booleanProjection_closed {n : ℕ}
    {s t : Set (Fin n → ℕ)} {u : Set (Fin (n + 1) → ℕ)}
    (hs : IsSemilinearSet s) (ht : IsSemilinearSet t) (hu : IsSemilinearSet u) :
    IsSemilinearSet (s ∪ t) ∧ IsSemilinearSet (s ∩ t) ∧ IsSemilinearSet sᶜ ∧
      IsSemilinearSet {x : Fin n → ℕ | ∃ y : ℕ, Fin.snoc x y ∈ u} :=
  ⟨hs.union ht, hs.inter ht, hs.compl, isSemilinearSet_snoc_proj hu⟩

private lemma intAffExpr_split_nonneg_pos_neg {n : ℕ} (e : IntAffExpr n) :
    ∃ (c₀ c₁ : ℕ) (p q : Fin n → ℕ),
      ∀ v : Fin n → ℕ,
        (0 ≤ e.eval (fun i ↦ (v i : ℤ)) ↔
          c₀ + ∑ i : Fin n, p i * v i ≤ c₁ + ∑ i : Fin n, q i * v i) := by
  let c₀ : ℕ := (-e.const).toNat
  let c₁ : ℕ := e.const.toNat
  let p : Fin n → ℕ := fun i ↦ (-e.coeff i).toNat
  let q : Fin n → ℕ := fun i ↦ (e.coeff i).toNat
  refine ⟨c₀, c₁, p, q, fun v ↦ ?_⟩
  have hconst : e.const = (c₁ : ℤ) - (c₀ : ℤ) := by dsimp [c₀, c₁]; omega
  have hcoeff : ∀ i : Fin n, e.coeff i = (q i : ℤ) - (p i : ℤ) := fun i ↦ by
    dsimp [p, q]; omega
  have heval : e.eval (fun i ↦ (v i : ℤ)) =
      ((c₁ + ∑ i : Fin n, q i * v i : ℕ) : ℤ) - ((c₀ + ∑ i : Fin n, p i * v i : ℕ) : ℤ) := by
    rw [IntAffExpr.eval_def, hconst]
    have hsum : ∑ i : Fin n, e.coeff i * (v i : ℤ) =
        ((∑ i : Fin n, q i * v i : ℕ) : ℤ) - ((∑ i : Fin n, p i * v i : ℕ) : ℤ) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoeff i]; ring
    rw [hsum]; push_cast; ring
  rw [heval]
  omega

private lemma isSemilinearSet_nat_le_linear {n : ℕ} (c₀ c₁ : ℕ) (p q : Fin n → ℕ) :
    IsSemilinearSet
      {v : Fin n → ℕ | c₀ + ∑ i : Fin n, p i * v i ≤ c₁ + ∑ i : Fin n, q i * v i} := by
  let f : (Fin n ⊕ Fin 1 → ℕ) →+ ℕ :=
    { toFun := fun w ↦ ∑ i : Fin n, p i * w (Sum.inl i) + w (Sum.inr 0)
      map_zero' := by simp
      map_add' := fun w₁ w₂ ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring }
  let g : (Fin n ⊕ Fin 1 → ℕ) →+ ℕ :=
    { toFun := fun w ↦ ∑ i : Fin n, q i * w (Sum.inl i)
      map_zero' := by simp
      map_add' := fun w₁ w₂ ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  have hsem := isSemilinearSet_setOfPred_eq c₀ c₁ f g
  have hproj := IsSemilinearSet.proj hsem
  have heq : {v : Fin n → ℕ | c₀ + ∑ i : Fin n, p i * v i ≤ c₁ + ∑ i : Fin n, q i * v i} =
      {v : Fin n → ℕ | ∃ y : Fin 1 → ℕ, Sum.elim v y ∈ {w | c₀ + f w = c₁ + g w}} := by
    ext v
    simp only [Set.mem_ofPred_eq, f, g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Sum.elim_inl,
      Sum.elim_inr]
    constructor
    · intro hle
      refine ⟨fun _ ↦ (c₁ + ∑ i : Fin n, q i * v i) - (c₀ + ∑ i : Fin n, p i * v i), ?_⟩
      dsimp only; omega
    · rintro ⟨y, hy⟩
      omega
  rw [heq]
  exact hproj

private lemma isSemilinearSet_intAffAtom_nat {n : ℕ} (a : IntAffAtom n) :
    IsSemilinearSet {v : Fin n → ℕ | a.eval (fun i ↦ (v i : ℤ))} := by
  cases a with
  | nonneg e =>
    obtain ⟨c₀, c₁, p, q, hiff⟩ := intAffExpr_split_nonneg_pos_neg e
    have heq : {v : Fin n → ℕ | (IntAffAtom.nonneg e).eval (fun i ↦ (v i : ℤ))} =
        {v : Fin n → ℕ | c₀ + ∑ i : Fin n, p i * v i ≤ c₁ + ∑ i : Fin n, q i * v i} := by
      ext v; simp [hiff]
    rw [heq]
    exact isSemilinearSet_nat_le_linear c₀ c₁ p q
  | dvd d hd e =>
    let c₀ : ℕ := (-e.const).toNat
    let c₁ : ℕ := e.const.toNat
    let p : Fin n → ℕ := fun i ↦ (-e.coeff i).toNat
    let q : Fin n → ℕ := fun i ↦ (e.coeff i).toNat
    let dN : ℕ := d.toNat
    have hdN : (dN : ℤ) = d := Int.toNat_of_nonneg hd.le
    have hconst : e.const = (c₁ : ℤ) - (c₀ : ℤ) := by dsimp [c₀, c₁]; omega
    have hcoeff : ∀ i : Fin n, e.coeff i = (q i : ℤ) - (p i : ℤ) := fun i ↦ by
      dsimp [p, q]; omega
    have heval : ∀ v : Fin n → ℕ, e.eval (fun i ↦ (v i : ℤ)) =
        ((c₁ + ∑ i : Fin n, q i * v i : ℕ) : ℤ) - ((c₀ + ∑ i : Fin n, p i * v i : ℕ) : ℤ) :=
      fun v ↦ by
        rw [IntAffExpr.eval_def, hconst]
        have hsum : ∑ i : Fin n, e.coeff i * (v i : ℤ) =
            ((∑ i : Fin n, q i * v i : ℕ) : ℤ) - ((∑ i : Fin n, p i * v i : ℕ) : ℤ) := by
          push_cast
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hcoeff i]; ring
        rw [hsum]; push_cast; ring
    let fPos : (Fin n ⊕ Fin 1 → ℕ) →+ ℕ :=
      { toFun := fun w ↦ ∑ i : Fin n, q i * w (Sum.inl i)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib] }
    let gPos : (Fin n ⊕ Fin 1 → ℕ) →+ ℕ :=
      { toFun := fun w ↦ (∑ i : Fin n, p i * w (Sum.inl i)) + dN * w (Sum.inr 0)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]; ring }
    let fNeg : (Fin n ⊕ Fin 1 → ℕ) →+ ℕ :=
      { toFun := fun w ↦ (∑ i : Fin n, q i * w (Sum.inl i)) + dN * w (Sum.inr 0)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]; ring }
    let gNeg : (Fin n ⊕ Fin 1 → ℕ) →+ ℕ :=
      { toFun := fun w ↦ ∑ i : Fin n, p i * w (Sum.inl i)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib] }
    have hPos : IsSemilinearSet
        {v : Fin n → ℕ | ∃ k : ℕ, e.eval (fun i ↦ (v i : ℤ)) = d * (k : ℤ)} := by
      have hp := IsSemilinearSet.proj (isSemilinearSet_setOfPred_eq c₁ c₀ fPos gPos)
      have heq : {v : Fin n → ℕ | ∃ k : ℕ, e.eval (fun i ↦ (v i : ℤ)) = d * (k : ℤ)} =
          {v : Fin n → ℕ | ∃ y : Fin 1 → ℕ, Sum.elim v y ∈ {w | c₁ + fPos w = c₀ + gPos w}} := by
        ext v
        simp only [Set.mem_ofPred_eq, fPos, gPos, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Sum.elim_inl, Sum.elim_inr]
        rw [heval v, ← hdN]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨fun _ ↦ k, ?_⟩
          have hZ : ((c₁ + ∑ i : Fin n, q i * v i : ℕ) : ℤ) =
              ((c₀ + (∑ i : Fin n, p i * v i + dN * k) : ℕ) : ℤ) := by
            push_cast at hk ⊢; linarith
          exact_mod_cast hZ
        · rintro ⟨y, hy⟩
          refine ⟨y 0, ?_⟩
          have hyZ : ((c₁ + ∑ i : Fin n, q i * v i : ℕ) : ℤ) =
              ((c₀ + (∑ i : Fin n, p i * v i + dN * y 0) : ℕ) : ℤ) := by exact_mod_cast hy
          push_cast at hyZ ⊢; linarith
      rw [heq]; exact hp
    have hNeg : IsSemilinearSet
        {v : Fin n → ℕ | ∃ k : ℕ, e.eval (fun i ↦ (v i : ℤ)) = -(d * (k : ℤ))} := by
      have hp := IsSemilinearSet.proj (isSemilinearSet_setOfPred_eq c₁ c₀ fNeg gNeg)
      have heq : {v : Fin n → ℕ | ∃ k : ℕ, e.eval (fun i ↦ (v i : ℤ)) = -(d * (k : ℤ))} =
          {v : Fin n → ℕ | ∃ y : Fin 1 → ℕ, Sum.elim v y ∈ {w | c₁ + fNeg w = c₀ + gNeg w}} := by
        ext v
        simp only [Set.mem_ofPred_eq, fNeg, gNeg, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Sum.elim_inl, Sum.elim_inr]
        rw [heval v, ← hdN]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨fun _ ↦ k, ?_⟩
          have hZ : ((c₁ + (∑ i : Fin n, q i * v i + dN * k) : ℕ) : ℤ) =
              ((c₀ + ∑ i : Fin n, p i * v i : ℕ) : ℤ) := by
            push_cast at hk ⊢; linarith
          exact_mod_cast hZ
        · rintro ⟨y, hy⟩
          refine ⟨y 0, ?_⟩
          have hyZ : ((c₁ + (∑ i : Fin n, q i * v i + dN * y 0) : ℕ) : ℤ) =
              ((c₀ + ∑ i : Fin n, p i * v i : ℕ) : ℤ) := by exact_mod_cast hy
          push_cast at hyZ ⊢; linarith
      rw [heq]; exact hp
    have hunion : {v : Fin n → ℕ | (IntAffAtom.dvd d hd e).eval (fun i ↦ (v i : ℤ))} =
        {v : Fin n → ℕ | ∃ k : ℕ, e.eval (fun i ↦ (v i : ℤ)) = d * (k : ℤ)} ∪
        {v : Fin n → ℕ | ∃ k : ℕ, e.eval (fun i ↦ (v i : ℤ)) = -(d * (k : ℤ))} := by
      ext v
      simp only [IntAffAtom.eval_dvd, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨m, hm⟩
        by_cases hm0 : 0 ≤ m
        · left; exact ⟨m.toNat, by rw [Int.toNat_of_nonneg hm0]; exact hm⟩
        · right; refine ⟨(-m).toNat, ?_⟩
          rw [Int.toNat_of_nonneg (by omega), hm]; ring
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · exact ⟨k, hk⟩
        · exact ⟨-k, by rw [hk]; ring⟩
    rw [hunion]
    exact hPos.union hNeg

/-- Every quantifier-free `IntQFFormula n` defines a semilinear subset of `Fin n → ℕ`. -/
theorem isSemilinearSet_eval_intQFFormula_nat {n : ℕ} (φ : IntQFFormula n) :
    IsSemilinearSet {v : Fin n → ℕ | φ.eval (fun i ↦ (v i : ℤ))} := by
  induction φ with
  | top =>
    have heq : {v : Fin n → ℕ | (IntQFFormula.top : IntQFFormula n).eval (fun i ↦ (v i : ℤ))} =
        Set.univ := by ext v; simp
    rw [heq]; exact IsSemilinearSet.univ
  | bot =>
    have heq : {v : Fin n → ℕ | (IntQFFormula.bot : IntQFFormula n).eval (fun i ↦ (v i : ℤ))} =
        ∅ := by ext v; simp
    rw [heq]; exact IsSemilinearSet.empty
  | atom a => exact isSemilinearSet_intAffAtom_nat a
  | and φ ψ ih₁ ih₂ =>
    have heq : {v : Fin n → ℕ | (φ.and ψ).eval (fun i ↦ (v i : ℤ))} =
        {v | φ.eval (fun i ↦ (v i : ℤ))} ∩ {v | ψ.eval (fun i ↦ (v i : ℤ))} := by
      ext v; simp
    rw [heq]; exact ih₁.inter ih₂
  | or φ ψ ih₁ ih₂ =>
    have heq : {v : Fin n → ℕ | (φ.or ψ).eval (fun i ↦ (v i : ℤ))} =
        {v | φ.eval (fun i ↦ (v i : ℤ))} ∪ {v | ψ.eval (fun i ↦ (v i : ℤ))} := by
      ext v; simp
    rw [heq]; exact ih₁.union ih₂

/-- Every quantifier-free `CooperFormula n` defines a semilinear subset of `Fin n → ℕ`. -/
theorem isSemilinearSet_eval_cooperFormula_nat {n : ℕ} (φ : CooperFormula n) :
    IsSemilinearSet {v : Fin n → ℕ | φ.eval (fun i ↦ (v i : ℤ))} := by
  have heq : {v : Fin n → ℕ | φ.eval (fun i ↦ (v i : ℤ))} =
      {v : Fin n → ℕ | (cooperFormulaToIntQF φ).eval (fun i ↦ (v i : ℤ))} := by
    ext v; simp
  rw [heq]; exact isSemilinearSet_eval_intQFFormula_nat (cooperFormulaToIntQF φ)

end SemilinearClosure

section FrobeniusCoinSemigroup

/-- The Frobenius two-coin numerical semigroup `{n : ℕ | ∃ x y : ℕ, a * x + b * y = n}`. -/
def frobeniusCoinSet (a b : ℕ) : Set ℕ :=
  {n : ℕ | ∃ x y : ℕ, a * x + b * y = n}

/-- Definitional unfolding of `frobeniusCoinSet`. -/
theorem frobeniusCoinSet_def (a b : ℕ) :
    frobeniusCoinSet a b = {n : ℕ | ∃ x y : ℕ, a * x + b * y = n} := by rfl

/-- Membership characterization for `frobeniusCoinSet`. -/
@[grind =]
theorem mem_frobeniusCoinSet_iff (a b n : ℕ) :
    n ∈ frobeniusCoinSet a b ↔ ∃ x y : ℕ, a * x + b * y = n := by rfl

/-- `frobeniusCoinSet a b` equals the homogeneous linear set `Presburger.homoLinearSet {a, b}`. -/
theorem frobeniusCoinSet_eq_homoLinearSet (a b : ℕ) :
    frobeniusCoinSet a b = homoLinearSet {a, b} := by
  rw [homoLinearSet_def]
  ext n
  rw [mem_frobeniusCoinSet_iff]
  by_cases hab : a = b
  · subst hab
    have hsing : ({a, a} : Finset ℕ) = {a} := Finset.pair_eq_singleton a
    rw [hsing, mem_linearSet_iff_exists_finsupp]
    have hatt : ({a} : Finset ℕ).attach = {⟨a, Finset.mem_singleton_self a⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simpa using hx
    simp only [zero_add, Finset.sum_coe_sort_eq_attach, hatt, Finset.sum_singleton, smul_eq_mul]
    constructor
    · rintro ⟨x, y, rfl⟩; exact ⟨fun _ ↦ x + y, by ring⟩
    · rintro ⟨c, rfl⟩; exact ⟨c ⟨a, Finset.mem_singleton_self a⟩, 0, by ring⟩
  · rw [mem_linearSet_iff_exists_finsupp]
    have hatt : ({a, b} : Finset ℕ).attach = {⟨a, by simp⟩, ⟨b, by simp⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      simpa using hx
    have hne : (⟨a, by simp⟩ : ({a, b} : Finset ℕ)) ≠ ⟨b, by simp⟩ :=
      fun h ↦ hab (congrArg Subtype.val h)
    simp only [zero_add, Finset.sum_coe_sort_eq_attach, hatt, Finset.sum_pair hne, smul_eq_mul]
    constructor
    · rintro ⟨x, y, rfl⟩
      refine ⟨fun p ↦ if p.1 = a then x else y, ?_⟩
      simp [Ne.symm hab]
      ring
    · rintro ⟨c, rfl⟩
      exact ⟨c ⟨a, by simp⟩, c ⟨b, by simp⟩, by ring⟩

/-- Every `frobeniusCoinSet a b` is linear and hybrid linear. -/
theorem frobeniusCoinSet_isLinear_and_hybrid (a b : ℕ) :
    IsLinearSet (frobeniusCoinSet a b) ∧ IsHybridLinearSet (frobeniusCoinSet a b) := by
  rw [frobeniusCoinSet_eq_homoLinearSet]
  have hl := isLinearSet_homoLinearSet ({a, b} : Finset ℕ)
  exact ⟨hl, hl.isHybridLinearSet⟩

/-- Explicit hybrid linear representation of `frobeniusCoinSet 3 5` with bases `{0, 5, 10}` and
period `{3}`. -/
def frobeniusThreeFiveHybridRep : HybridLinearRep ℕ where
  bases := {0, 5, 10}
  periods := {3}

/-- Definitional unfolding of `frobeniusThreeFiveHybridRep`. -/
theorem frobeniusThreeFiveHybridRep_def :
    frobeniusThreeFiveHybridRep = ⟨{0, 5, 10}, {3}⟩ := by rfl

/-- Exact hybrid linear characterization
`frobeniusCoinSet 3 5 = frobeniusThreeFiveHybridRep.toSet`. -/
theorem frobeniusCoinSet_three_five_eq_hybrid :
    frobeniusCoinSet 3 5 = frobeniusThreeFiveHybridRep.toSet := by
  ext n
  rw [mem_frobeniusCoinSet_iff, HybridLinearRep.mem_toSet_iff]
  simp only [frobeniusThreeFiveHybridRep_def, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, y, rfl⟩
    have hmod : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [mem_linearSet_singleton_nat_iff]
      exact ⟨x + 5 * (y / 3), by omega⟩
    · refine ⟨5, Or.inr (Or.inl rfl), ?_⟩
      rw [mem_linearSet_singleton_nat_iff]
      exact ⟨x + 5 * (y / 3), by omega⟩
    · refine ⟨10, Or.inr (Or.inr rfl), ?_⟩
      rw [mem_linearSet_singleton_nat_iff]
      exact ⟨x + 5 * (y / 3), by omega⟩
  · rintro ⟨b, rfl | rfl | rfl, hb⟩ <;> rw [mem_linearSet_singleton_nat_iff] at hb
    · rcases hb with ⟨q, rfl⟩; exact ⟨q, 0, by omega⟩
    · rcases hb with ⟨q, rfl⟩; exact ⟨q, 1, by omega⟩
    · rcases hb with ⟨q, rfl⟩; exact ⟨q, 2, by omega⟩

/-- Sharp Frobenius number `7`: `7 ∉ frobeniusCoinSet 3 5` while every `n ≥ 8` lies in
`frobeniusCoinSet 3 5`. -/
theorem frobeniusCoinSet_three_five_threshold :
    7 ∉ frobeniusCoinSet 3 5 ∧ ∀ n : ℕ, 8 ≤ n → n ∈ frobeniusCoinSet 3 5 := by
  constructor
  · rintro ⟨x, y, hxy⟩; omega
  · intro n hn
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact ⟨n / 3, 0, by omega⟩
    · exact ⟨(n - 10) / 3, 2, by omega⟩
    · exact ⟨(n - 5) / 3, 1, by omega⟩

/-- Existential nonnegativity quantifier `∃ z ≥ 0, φ` encoded in `IntPresFormula`. -/
def intPresExNonneg {k : ℕ} (φ : IntPresFormula (k + 1)) : IntPresFormula k :=
  .imp (.all (.imp (.le 0 (.var (Fin.last k))) (.imp φ .falsum))) .falsum

/-- Definitional unfolding of `intPresExNonneg`. -/
theorem intPresExNonneg_def {k : ℕ} (φ : IntPresFormula (k + 1)) :
    intPresExNonneg φ =
      .imp (.all (.imp (.le 0 (.var (Fin.last k))) (.imp φ .falsum))) .falsum := by rfl

/-- Evaluation law for `intPresExNonneg`. -/
@[simp, grind =]
theorem eval_intPresExNonneg {k : ℕ} (φ : IntPresFormula (k + 1)) (v : Fin k → ℤ) :
    (intPresExNonneg φ).eval v ↔ ∃ x : ℕ, φ.eval (Fin.snoc v (x : ℤ)) := by
  simp only [intPresExNonneg_def, IntPresFormula.eval_imp, IntPresFormula.eval_all,
    IntPresFormula.eval_le, IntAffExpr.eval_zero, IntAffExpr.eval_var, Fin.snoc_last,
    IntPresFormula.eval_falsum]
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    apply h
    intro z hz hφ
    have hEq : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg hz).symm
    rw [hEq] at hφ
    exact hnone z.toNat hφ
  · rintro ⟨x, hx⟩ hforall
    exact hforall (x : ℤ) (Int.natCast_nonneg x) hx

private lemma snoc_snoc_fin1 (m x y : ℤ) :
    Fin.snoc (Fin.snoc (![m] : Fin 1 → ℤ) x) y = ![m, x, y] := by
  ext i
  fin_cases i <;> simp [Fin.snoc]

/-- Full `IntPresFormula 1` formula expressing `∃ x ≥ 0, ∃ y ≥ 0, a * x + b * y = n`. -/
def frobeniusCoinIntPresFormula (a b : ℕ) : IntPresFormula 1 :=
  let lhs : IntAffExpr 3 := (a : ℤ) • .var 1 + (b : ℤ) • .var 2
  let rhs : IntAffExpr 3 := .var 0
  intPresExNonneg (intPresExNonneg (.eq lhs rhs))

/-- Definitional unfolding of `frobeniusCoinIntPresFormula`. -/
theorem frobeniusCoinIntPresFormula_def (a b : ℕ) :
    frobeniusCoinIntPresFormula a b =
      intPresExNonneg (intPresExNonneg
        (.eq ((a : ℤ) • .var 1 + (b : ℤ) • .var 2) (.var 0))) := by rfl

/-- Semantic soundness of `frobeniusCoinIntPresFormula` after Cooper quantifier elimination. -/
theorem eval_frobeniusCoinIntPresFormula (a b n : ℕ) :
    (frobeniusCoinIntPresFormula a b).elimQuantifiers.eval ![↑n] ↔ n ∈ frobeniusCoinSet a b := by
  rw [eval_elimQuantifiers, frobeniusCoinIntPresFormula_def, eval_intPresExNonneg]
  simp only [eval_intPresExNonneg, IntPresFormula.eval_eq, IntAffExpr.eval_add,
    IntAffExpr.eval_smul, IntAffExpr.eval_var, snoc_snoc_fin1]
  constructor
  · rintro ⟨x, y, hxy⟩
    have h0 : (![(n : ℤ), (x : ℤ), (y : ℤ)] : Fin 3 → ℤ) 0 = (n : ℤ) := rfl
    have h1 : (![(n : ℤ), (x : ℤ), (y : ℤ)] : Fin 3 → ℤ) 1 = (x : ℤ) := rfl
    have h2 : (![(n : ℤ), (x : ℤ), (y : ℤ)] : Fin 3 → ℤ) 2 = (y : ℤ) := rfl
    rw [h0, h1, h2] at hxy
    exact ⟨x, y, by exact_mod_cast hxy⟩
  · rintro ⟨x, y, rfl⟩
    refine ⟨x, y, ?_⟩
    have h0 : (![(((a * x + b * y : ℕ) : ℤ)), (x : ℤ), (y : ℤ)] : Fin 3 → ℤ) 0 =
        ((a * x + b * y : ℕ) : ℤ) := rfl
    have h1 : (![(((a * x + b * y : ℕ) : ℤ)), (x : ℤ), (y : ℤ)] : Fin 3 → ℤ) 1 = (x : ℤ) := rfl
    have h2 : (![(((a * x + b * y : ℕ) : ℤ)), (x : ℤ), (y : ℤ)] : Fin 3 → ℤ) 2 = (y : ℤ) := rfl
    rw [h0, h1, h2]
    push_cast
    ring

/-- Quantifier-free `CooperFormula 1` produced by `elimExistsNat` encoding
`∃ x y : ℕ, a * x + b * y = n`. -/
def frobeniusCoinCooperFormula (a b : ℕ) : CooperFormula 1 :=
  let diff : LinTerm 3 :=
    (((LinTerm.var 1).smul (a : ℤ)).add ((LinTerm.var 2).smul (b : ℤ))).sub (LinTerm.var 0)
  elimExistsNat (elimExistsNat (.and (.lt (diff.addConst (-1))) (.lt (diff.neg.addConst (-1)))))

/-- Definitional unfolding of `frobeniusCoinCooperFormula`. -/
theorem frobeniusCoinCooperFormula_def (a b : ℕ) :
    frobeniusCoinCooperFormula a b =
      let diff : LinTerm 3 :=
        (((LinTerm.var 1).smul (a : ℤ)).add ((LinTerm.var 2).smul (b : ℤ))).sub (LinTerm.var 0)
      elimExistsNat
        (elimExistsNat (.and (.lt (diff.addConst (-1))) (.lt (diff.neg.addConst (-1))))) := by
  rfl

/-- Semantic soundness of `frobeniusCoinCooperFormula`. -/
theorem eval_frobeniusCoinCooperFormula (a b n : ℕ) :
    (frobeniusCoinCooperFormula a b).eval ![↑n] ↔ n ∈ frobeniusCoinSet a b := by
  rw [frobeniusCoinCooperFormula_def, eval_elimExistsNat]
  simp only [eval_elimExistsNat, CooperFormula.eval_and, CooperFormula.eval_lt,
    LinTerm.eval_addConst, LinTerm.eval_neg, LinTerm.eval_sub, LinTerm.eval_add,
    LinTerm.eval_smul, LinTerm.eval_var, snoc_snoc_fin1]
  constructor
  · rintro ⟨x, y, h1, h2⟩
    have hv0 : (![(n : ℤ), (x : ℤ), (y : ℤ)] : Fin 3 → ℤ) 0 = (n : ℤ) := rfl
    have hv1 : (![(n : ℤ), (x : ℤ), (y : ℤ)] : Fin 3 → ℤ) 1 = (x : ℤ) := rfl
    have hv2 : (![(n : ℤ), (x : ℤ), (y : ℤ)] : Fin 3 → ℤ) 2 = (y : ℤ) := rfl
    rw [hv0, hv1, hv2] at h1 h2
    exact ⟨x, y, by omega⟩
  · rintro ⟨x, y, rfl⟩
    refine ⟨x, y, ?_⟩
    have hv0 : (![(((a * x + b * y : ℕ) : ℤ)), (x : ℤ), (y : ℤ)] : Fin 3 → ℤ) 0 =
        ((a * x + b * y : ℕ) : ℤ) := rfl
    have hv1 : (![(((a * x + b * y : ℕ) : ℤ)), (x : ℤ), (y : ℤ)] : Fin 3 → ℤ) 1 = (x : ℤ) := rfl
    have hv2 : (![(((a * x + b * y : ℕ) : ℤ)), (x : ℤ), (y : ℤ)] : Fin 3 → ℤ) 2 = (y : ℤ) := rfl
    rw [hv0, hv1, hv2]
    push_cast
    omega

end FrobeniusCoinSemigroup

end PaperLib.ModelTheory.Arithmetic

end
