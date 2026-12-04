/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.IntegerProgramming.CuttingPlanes.LClosure
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Sherali–Adams Hierarchy, Bodur–Dash–Günlük Inequalities, Mixed 0–1 Repair, and Hereditariness

Level-$t$ mixed 0–1 Sherali–Adams hierarchy, intersection-cut (`L`-closure) formulation,
Bodur–Dash–Günlük inequalities, mixed 0–1 counterexample and halfspace-pair repair, and the
unconditional convex-face hereditary property.

## Main declarations

- `IsSAIndex`, `SAIndex`, `singletonSAIndex`, `SAIndex.dedupSAIndex`, `SAIndex.HasRepeat`,
  `hasRepeat_iff_exists_count_eq_two`, `val_eq_cons_dedup_of_count_eq_two`, `saExactLift`
- `saFactor`, `monomialToMultiset`, `SAValidPoly`, `saValidPoly_saFactor_mul_affine`,
  `saLinearize`, `saLinearize_saExactLift`, `saFactor_eq_sum_of_disjoint`, `saFactor_eq_sum_order`
- `hatSA`, `hatSA_eq_empty_of_halfspacePolyhedron_empty`, `saLinearize_saFactor_nonneg`,
  `saLinearize_nonneg_of_valid_affine`, `tildeSA`, `projSA`, `saSet`,
  `mixedIntegerHull_subset_saSet`, `hatSA_binary_ineq_chain`
- `saStrip`, `saStripFamily`, `lReduction_saStrip_eq_of_binary`,
  `lClosure_saStripFamily_eq_of_pureBinary`, `mixed_sheraliAdams_bodur_counterexample`,
  `saHalfspacePos`, `saHalfspaceNeg`, `saHalfspaceFamily`, `tildeSA_eq_lClosure_saHalfspaceFamily`,
  `saFaceMatrix`, `saFaceRhs`, `halfspacePolyhedron_saFaceMatrix`, `saSet_convexFace`,
  `exists_saFaceMatrix_saSet_eq_inter`
-/

public section

open Set
open scoped Matrix

namespace PaperLib.Optimization.CuttingPlanes

section SAIndex
/-- Membership predicate on `Multiset ι` characterizing $\mathcal{M}^t$ for binary set `I`. -/
def IsSAIndex {ι : Type*} [DecidableEq ι] (I : Finset ι) (t : ℕ) (s : Multiset ι) : Prop :=
  1 ≤ s.card ∧ s.card ≤ t + 1 ∧ (s.filter (· ∉ I)).card ≤ 1 ∧
    (∀ j ∉ I, s.count j ≤ 1) ∧ (∀ i ∈ I, s.count i ≤ 2) ∧
    (s.toFinset.filter (fun i ↦ s.count i = 2)).card ≤ 1
@[grind =] lemma isSAIndex_iff {ι : Type*} [DecidableEq ι] {I : Finset ι} {t : ℕ}
    {s : Multiset ι} : IsSAIndex I t s ↔ 1 ≤ s.card ∧ s.card ≤ t + 1 ∧
      (s.filter (· ∉ I)).card ≤ 1 ∧ (∀ j ∉ I, s.count j ≤ 1) ∧ (∀ i ∈ I, s.count i ≤ 2) ∧
      (s.toFinset.filter (fun i ↦ s.count i = 2)).card ≤ 1 := by exact Iff.rfl
instance {ι : Type*} [DecidableEq ι] (I : Finset ι) (t : ℕ) (s : Multiset ι) :
    Decidable (IsSAIndex I t s) :=
  decidable_of_iff (1 ≤ s.card ∧ s.card ≤ t + 1 ∧ (s.filter (· ∉ I)).card ≤ 1 ∧
      (∀ j ∈ s.toFinset, j ∉ I → s.count j ≤ 1) ∧ (∀ i ∈ I, s.count i ≤ 2) ∧
      (s.toFinset.filter (fun i ↦ s.count i = 2)).card ≤ 1)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ isSAIndex_iff.mpr ⟨h1, h2, h3, fun j hj ↦ if hjm : j ∈ s then
        h4 j (Multiset.mem_toFinset.mpr hjm) hj else by simp [Multiset.count_eq_zero.mpr hjm],
        h5, h6⟩, fun h ↦ let ⟨h1, h2, h3, h4, h5, h6⟩ := isSAIndex_iff.mp h
      ⟨h1, h2, h3, fun j _ hj ↦ h4 j hj, h5, h6⟩⟩
/-- An element of the level-`t` Sherali–Adams lifted index set $\mathcal{M}^t$. -/
@[ext] structure SAIndex (ι : Type*) [DecidableEq ι] (I : Finset ι) (t : ℕ) where
  /-- The underlying multiset of coordinate indices. -/
  val : Multiset ι
  /-- Proof that `val` satisfies `IsSAIndex I t`. -/
  prop : IsSAIndex I t val
instance {ι : Type*} [DecidableEq ι] {I : Finset ι} {t : ℕ} : DecidableEq (SAIndex ι I t) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) SAIndex.ext_iff.symm
instance {ι : Type*} [Finite ι] [DecidableEq ι] {I : Finset ι} {t : ℕ} :
    Finite (SAIndex ι I t) := by
  have hlt (s : SAIndex ι I t) (j : ι) : s.val.count j < 3 :=
    if hj : j ∈ I then Nat.lt_succ_of_le (s.prop.2.2.2.2.1 j hj)
    else Nat.lt_of_le_of_lt (s.prop.2.2.2.1 j hj) (by omega)
  refine Finite.of_injective (fun (s : SAIndex ι I t) (j : ι) ↦
    (⟨s.val.count j, hlt s j⟩ : Fin 3)) fun s₁ s₂ h ↦ ?_
  ext j; simpa using congrArg Fin.val (congrFun h j)
variable {ι : Type*} [DecidableEq ι]
/-- The singleton index `{j}` in `SAIndex ι I t` when `1 ≤ t`. -/
def singletonSAIndex {I : Finset ι} {t : ℕ} (ht : 1 ≤ t) (j : ι) : SAIndex ι I t where
  val := {j}
  prop := ⟨by simp, by rw [Multiset.card_singleton]; exact Nat.le_succ_of_le ht,
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp),
    fun k _ ↦ by rw [Multiset.count_singleton]; split_ifs <;> omega,
    fun i _ ↦ by rw [Multiset.count_singleton]; split_ifs <;> omega,
    (Finset.card_le_card (t := ∅) fun k hk ↦ by
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_singleton,
        Multiset.count_singleton] at hk; rcases hk with ⟨rfl, hk⟩; simp at hk).trans (by simp)⟩
@[simp] lemma singletonSAIndex_val {I : Finset ι} {t : ℕ} (ht : 1 ≤ t) (j : ι) :
    (singletonSAIndex (I := I) ht j).val = {j} := by rfl
namespace SAIndex
/-- Deduplication `[\mathcal{S}]` of `s : SAIndex ι I t`, removing any repeated binary index. -/
def dedupSAIndex {I : Finset ι} {t : ℕ} (s : SAIndex ι I t) : SAIndex ι I t where
  val := s.val.dedup
  prop := by
    have hle := Multiset.dedup_le s.val; have hnd := Multiset.nodup_dedup s.val
    refine ⟨Multiset.card_pos.mpr fun h0 ↦ by
        have hc := s.prop.1; rw [Multiset.dedup_eq_zero.mp h0, Multiset.card_zero] at hc; omega,
      (Multiset.card_le_card hle).trans s.prop.2.1,
      (Multiset.card_le_card (Multiset.filter_le_filter (· ∉ I) hle)).trans s.prop.2.2.1,
      fun j _ ↦ Multiset.nodup_iff_count_le_one.mp hnd j,
      fun i _ ↦ (Multiset.nodup_iff_count_le_one.mp hnd i).trans (by omega),
      (Finset.card_le_card (t := ∅) fun k hk ↦ by
        have := Multiset.nodup_iff_count_le_one.mp hnd k; have := (Finset.mem_filter.mp hk).2
        omega).trans (by simp)⟩
@[simp] lemma dedupSAIndex_val {I : Finset ι} {t : ℕ} (s : SAIndex ι I t) :
    s.dedupSAIndex.val = s.val.dedup := by rfl
@[simp] theorem dedupSAIndex_idem {I : Finset ι} {t : ℕ} (s : SAIndex ι I t) :
    s.dedupSAIndex.dedupSAIndex = s.dedupSAIndex := by
  ext; simp only [dedupSAIndex_val, Multiset.Nodup.dedup (Multiset.nodup_dedup _)]
/-- Predicate indicating that `s : SAIndex ι I t` has a repeated coordinate (`[s] ≠ s`). -/
def HasRepeat {I : Finset ι} {t : ℕ} (s : SAIndex ι I t) : Prop := s.dedupSAIndex ≠ s
@[simp, grind =] lemma hasRepeat_iff {I : Finset ι} {t : ℕ} {s : SAIndex ι I t} :
    s.HasRepeat ↔ s.dedupSAIndex ≠ s := by exact Iff.rfl
end SAIndex
/-- A Sherali–Adams index has a repeated coordinate iff some `i ∈ I` has multiplicity `2`. -/
theorem hasRepeat_iff_exists_count_eq_two {I : Finset ι} {t : ℕ} {s : SAIndex ι I t} :
    s.HasRepeat ↔ ∃ i ∈ I, s.val.count i = 2 := by
  rw [SAIndex.hasRepeat_iff, ne_eq, SAIndex.ext_iff, SAIndex.dedupSAIndex_val,
    Multiset.dedup_eq_self, Multiset.nodup_iff_count_le_one]
  push Not; refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, _, hi⟩ ↦ ⟨i, by omega⟩⟩
  have hiI : i ∈ I := by_contra fun hnot ↦ by have := s.prop.2.2.2.1 i hnot; omega
  have := s.prop.2.2.2.2.1 i hiI; exact ⟨i, hiI, by omega⟩
/-- Deduplicated indices have no repeated coordinates. -/
theorem not_hasRepeat_dedupSAIndex {I : Finset ι} {t : ℕ} (s : SAIndex ι I t) :
    ¬ s.dedupSAIndex.HasRepeat := by
  rw [SAIndex.hasRepeat_iff, SAIndex.dedupSAIndex_idem]; exact not_not.mpr rfl
/-- If `i` has multiplicity `2` in `s : SAIndex ι I t`, then `s.val = i ::ₘ s.val.dedup`. -/
theorem val_eq_cons_dedup_of_count_eq_two {I : Finset ι} {t : ℕ} {s : SAIndex ι I t} {i : ι}
    (hi : s.val.count i = 2) : s.val = i ::ₘ s.dedupSAIndex.val := by
  have hi_mem : i ∈ s.val := Multiset.count_pos.mp (by omega); have hcard1 := s.prop.2.2.2.2.2
  ext k; rw [Multiset.count_cons, SAIndex.dedupSAIndex_val, Multiset.count_dedup]
  by_cases hki : k = i; · subst hki; simp [hi_mem, hi]
  have hnot2 : s.val.count k ≠ 2 := fun hk2 ↦ by
    have htwo : 2 ≤ (s.val.toFinset.filter (fun x ↦ s.val.count x = 2)).card :=
      Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hi_mem, hi⟩,
        k, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)),
          hk2⟩, Ne.symm hki⟩; omega
  have hk_le2 : s.val.count k ≤ 2 := if hk : k ∈ I then s.prop.2.2.2.2.1 k hk else
    (s.prop.2.2.2.1 k hk).trans (by omega)
  by_cases hk_mem : k ∈ s.val
  · have := Multiset.count_pos.mpr hk_mem; simp [hki, hk_mem]; omega
  · simp [hki, hk_mem]
/-- The exact quadratic/multilinear lift `x ↦ ∏ j ∈ s.val, x j` on `SAIndex ι I t`. -/
def saExactLift (I : Finset ι) (t : ℕ) (x : ι → ℝ) : SAIndex ι I t → ℝ := fun s ↦ (s.val.map x).prod
@[grind =] lemma saExactLift_apply (I : Finset ι) (t : ℕ) (x : ι → ℝ) (s : SAIndex ι I t) :
    saExactLift I t x s = (s.val.map x).prod := by rfl
/-- Evaluating `saExactLift I t x` at `singletonSAIndex ht j` yields `x j`. -/
theorem saExactLift_singletonSAIndex (I : Finset ι) {t : ℕ} (ht : 1 ≤ t) (x : ι → ℝ)
    (j : ι) : saExactLift I t x (singletonSAIndex ht j) = x j := by simp [saExactLift_apply]
/-- On binary coordinates `i ∈ I`, `saExactLift` is invariant under deduplication. -/
theorem saExactLift_dedupSAIndex_of_binary {I : Finset ι} {t : ℕ} {x : ι → ℝ}
    (hx : ∀ i ∈ I, x i = 0 ∨ x i = 1) (s : SAIndex ι I t) :
    saExactLift I t x s = saExactLift I t x s.dedupSAIndex := by
  by_cases hrep : s.HasRepeat
  · obtain ⟨i, hiI, hcnt⟩ := hasRepeat_iff_exists_count_eq_two.mp hrep
    obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem (a := i) (s := s.dedupSAIndex.val)
      (by rw [SAIndex.dedupSAIndex_val, Multiset.mem_dedup]; exact Multiset.count_pos.mp (by omega))
    rw [saExactLift_apply, val_eq_cons_dedup_of_count_eq_two hcnt, Multiset.map_cons,
      Multiset.prod_cons, saExactLift_apply, hm, Multiset.map_cons, Multiset.prod_cons]
    rcases hx i hiI with h0 | h1 <;> simp [*]
  · rw [SAIndex.hasRepeat_iff, not_not] at hrep; rw [hrep]
end SAIndex
private lemma binary_of_mixedInt {ι : Type*} {I : Finset ι} {x : ι → ℝ}
    (hxI : x ∈ mixedIntPoints (I : Set ι)) (hx01 : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) :
    ∀ i ∈ I, x i = 0 ∨ x i = 1 := fun i hi ↦ by
  obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp hxI i hi; have hbd := hx01 i hi
  have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hz ▸ hbd.1
  have hz1 : z ≤ (1 : ℤ) := by exact_mod_cast hz ▸ hbd.2
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> [left; right] <;> simpa using hz.symm
section Polynomials
/-- Sherali–Adams bound-factor polynomial `(∏ i ∈ I₁, X i) * ∏ j ∈ I₂, (1 - X j)`. -/
noncomputable def saFactor {ι : Type*} (I₁ I₂ : Finset ι) : MvPolynomial ι ℝ :=
  (∏ i ∈ I₁, MvPolynomial.X i) * ∏ j ∈ I₂, (1 - MvPolynomial.X j)
lemma saFactor_def {ι : Type*} (I₁ I₂ : Finset ι) :
    saFactor I₁ I₂ = (∏ i ∈ I₁, MvPolynomial.X i) * ∏ j ∈ I₂, (1 - MvPolynomial.X j) := by rfl
@[simp] theorem saFactor_empty {ι : Type*} : saFactor (∅ : Finset ι) ∅ = 1 := by simp [saFactor_def]
/-- Conversion from a monomial exponent vector `d : ι →₀ ℕ` to a multiset of variable indices. -/
def monomialToMultiset {ι : Type*} (d : ι →₀ ℕ) : Multiset ι :=
  d.sum fun i k ↦ Multiset.replicate k i
lemma monomialToMultiset_def {ι : Type*} (d : ι →₀ ℕ) :
    monomialToMultiset d = d.sum fun i k ↦ Multiset.replicate k i := by rfl
/-- `monomialToMultiset d` coincides with Mathlib's `Finsupp.toMultiset d`. -/
theorem monomialToMultiset_eq_toMultiset {ι : Type*} (d : ι →₀ ℕ) :
    monomialToMultiset d = d.toMultiset := by
  rw [monomialToMultiset_def, Finsupp.toMultiset_apply]
  exact Finsupp.sum_congr fun _ _ ↦ (Multiset.nsmul_singleton _ _).symm
@[simp] theorem monomialToMultiset_zero {ι : Type*} : monomialToMultiset (0 : ι →₀ ℕ) = 0 := by
  rw [monomialToMultiset_eq_toMultiset, Finsupp.toMultiset_zero]
theorem monomialToMultiset_add {ι : Type*} (d₁ d₂ : ι →₀ ℕ) :
    monomialToMultiset (d₁ + d₂) = monomialToMultiset d₁ + monomialToMultiset d₂ := by
  simp only [monomialToMultiset_eq_toMultiset, Finsupp.toMultiset_add]
@[simp] theorem monomialToMultiset_single {ι : Type*} (i : ι) (k : ℕ) :
    monomialToMultiset (Finsupp.single i k) = Multiset.replicate k i := by
  rw [monomialToMultiset_eq_toMultiset, Finsupp.toMultiset_single, Multiset.nsmul_singleton]
theorem count_monomialToMultiset {ι : Type*} [DecidableEq ι] (d : ι →₀ ℕ) (j : ι) :
    (monomialToMultiset d).count j = d j := by
  rw [monomialToMultiset_eq_toMultiset, Finsupp.count_toMultiset]
theorem monomialToMultiset_injective {ι : Type*} :
    Function.Injective (monomialToMultiset (ι := ι)) := by
  classical
  intro d₁ d₂ h; ext j; rw [← count_monomialToMultiset d₁ j, ← count_monomialToMultiset d₂ j, h]
private lemma finsupp_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ι →₀ ℕ) (k : ι) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := map_sum (Finsupp.applyAddHom k) f s
private lemma support_saFactor_bounds {ι : Type*} [DecidableEq ι] {I₁ I₂ : Finset ι}
    (hdisj : Disjoint I₁ I₂) {e : ι →₀ ℕ} (he : e ∈ (saFactor I₁ I₂).support) :
    e.support ⊆ I₁ ∪ I₂ ∧ (∀ k, e k ≤ 1) ∧ (e.sum fun _ m ↦ m) ≤ I₁.card + I₂.card := by
  have hpow : saFactor I₁ I₂ = ∑ S ∈ I₂.powerset, (-1 : ℝ) ^ S.card •
      MvPolynomial.monomial (∑ i ∈ I₁ ∪ S, Finsupp.single i (1 : ℕ)) 1 := by
    rw [saFactor_def]
    have hadd := Finset.prod_add (fun j ↦ (-MvPolynomial.X j : MvPolynomial ι ℝ)) (fun _ ↦ 1) I₂
    have hprod : (∏ j ∈ I₂, (1 - MvPolynomial.X j : MvPolynomial ι ℝ)) =
        ∑ S ∈ I₂.powerset, (-1 : ℝ) ^ S.card • ∏ j ∈ S, MvPolynomial.X j := by
      simp_rw [sub_eq_add_neg, add_comm (1 : MvPolynomial ι ℝ), hadd, Finset.prod_const_one,
        mul_one, Finset.prod_neg]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [show (-1 : MvPolynomial ι ℝ) = MvPolynomial.C (-1) by simp, ← map_pow MvPolynomial.C,
        MvPolynomial.smul_eq_C_mul]
    rw [hprod, Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [mul_smul_comm, ← Finset.prod_union (hdisj.mono_right (Finset.mem_powerset.mp hS))]
    congr 1; rw [MvPolynomial.monomial_sum_one]; rfl
  rw [hpow] at he; obtain ⟨S, hS, heS⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
  have heq : e = ∑ i ∈ I₁ ∪ S, Finsupp.single i 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset (MvPolynomial.support_smul heS))
  have hS_sub := Finset.mem_powerset.mp hS
  have he_supp : e.support ⊆ I₁ ∪ S := fun k hk ↦ by
    rw [heq, Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hk; by_contra hnot
    exact hk (Finset.sum_eq_zero fun i hi ↦ Finsupp.single_eq_of_ne (fun hki ↦ hnot (hki ▸ hi)))
  have he_le : ∀ k, e k ≤ 1 := fun k ↦ by
    rw [heq, finsupp_finset_sum_apply]; simp_rw [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']; split_ifs <;> omega
  have hsubU : I₁ ∪ S ⊆ I₁ ∪ I₂ :=
    Finset.union_subset Finset.subset_union_left (hS_sub.trans Finset.subset_union_right)
  exact ⟨he_supp.trans hsubU, he_le, (Finset.sum_le_sum fun k _ ↦ he_le k).trans (by
    simpa using ((Finset.card_le_card he_supp).trans (Finset.card_le_card hsubU)).trans
      (Finset.card_union_le I₁ I₂))⟩
/-- Predicate stating that every nonzero monomial in `p.support` lies in `SAIndex I t`. -/
def SAValidPoly {ι : Type*} [DecidableEq ι] (I : Finset ι) (t : ℕ) (p : MvPolynomial ι ℝ) :
    Prop := ∀ d ∈ p.support, d = 0 ∨ IsSAIndex I t (monomialToMultiset d)
@[grind =] lemma saValidPoly_iff {ι : Type*} [DecidableEq ι] {I : Finset ι} {t : ℕ}
    {p : MvPolynomial ι ℝ} :
    SAValidPoly I t p ↔ ∀ d ∈ p.support, d = 0 ∨ IsSAIndex I t (monomialToMultiset d) := by
      exact Iff.rfl
/-- Every Sherali–Adams lifted affine inequality `saFactor I₁ I₂ * (C δ - ∑ j, C (c j) * X j)`
with disjoint `I₁, I₂ ⊆ I` of total cardinality at most `t` belongs to `SAValidPoly I t`. -/
theorem saValidPoly_saFactor_mul_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I I₁ I₂ : Finset ι} {t : ℕ} (hI₁ : I₁ ⊆ I) (hI₂ : I₂ ⊆ I) (hdisj : Disjoint I₁ I₂)
    (hcard : I₁.card + I₂.card ≤ t) (δ : ℝ) (c : ι → ℝ) : SAValidPoly I t
      (saFactor I₁ I₂ * (MvPolynomial.C δ - ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j)) := by
  intro d hd; rcases eq_or_ne d 0 with rfl | hd0; · exact Or.inl rfl
  obtain ⟨e, he, e', he', rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
  obtain ⟨he_supp, he_le, he_sum⟩ := support_saFactor_bounds hdisj he
  have heI : e.support ⊆ I := he_supp.trans (Finset.union_subset hI₁ hI₂)
  have he'_cases : e' = 0 ∨ ∃ j : ι, e' = Finsupp.single j 1 := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib] at he'
    rcases Finset.mem_union.mp (MvPolynomial.support_add he') with hC | hsum
    · exact Or.inl (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hC))
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hsum)
      rw [← neg_mul, ← map_neg MvPolynomial.C, MvPolynomial.C_mul_X_eq_monomial] at hj
      exact Or.inr ⟨j, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hj)⟩
  have hcard_m (f : ι →₀ ℕ) : (monomialToMultiset f).card = f.sum fun _ m ↦ m := by
    rw [monomialToMultiset_eq_toMultiset, Finsupp.card_toMultiset]; rfl
  have he'_le (k : ι) : e' k ≤ 1 := by
    rcases he'_cases with rfl | ⟨j, rfl⟩ <;> simp [Finsupp.single_apply]; split_ifs <;> omega
  refine Or.inr ⟨?_, ?_, ?_, fun j hj ↦ ?_, fun i _ ↦ ?_, ?_⟩
  · rw [hcard_m]; by_contra hlt; exact hd0 (Finsupp.ext fun k ↦ by
      by_contra hne; have hpos : 0 < (e + e').sum fun _ m ↦ m := Finset.sum_pos'
        (fun _ _ ↦ Nat.zero_le _) ⟨k, Finsupp.mem_support_iff.mpr hne, Nat.pos_of_ne_zero hne⟩
      omega)
  · rw [hcard_m, Finsupp.sum_add_index (by simp) (by simp)]
    have : (e'.sum fun _ m ↦ m) ≤ 1 := by rcases he'_cases with rfl | ⟨j, rfl⟩ <;> simp
    omega
  · have he_notI : (monomialToMultiset e).filter (· ∉ I) = 0 := by
      rw [Multiset.filter_eq_nil]; intro k hk
      rw [← Multiset.count_pos, count_monomialToMultiset] at hk
      exact not_not.mpr (heI (Finsupp.mem_support_iff.mpr (by omega)))
    rw [monomialToMultiset_add, Multiset.filter_add, he_notI, zero_add]
    refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
    rw [hcard_m]; rcases he'_cases with rfl | ⟨j, rfl⟩ <;> simp
  · rw [count_monomialToMultiset, Finsupp.add_apply]
    have : e j = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hj (heI h); linarith [he'_le j]
  · rw [count_monomialToMultiset, Finsupp.add_apply]; linarith [he_le i, he'_le i]
  · rcases he'_cases with rfl | ⟨j, rfl⟩
    · refine (Finset.card_le_card (t := ∅) fun k hk ↦ ?_).trans (by simp)
      rw [add_zero, Finset.mem_filter, count_monomialToMultiset] at hk; linarith [he_le k, hk.2]
    · refine (Finset.card_le_card (t := {j}) fun k hk ↦ ?_).trans (by simp)
      rw [Finset.mem_filter, count_monomialToMultiset, Finsupp.add_apply] at hk
      rw [Finset.mem_singleton]; by_contra hkj
      have := Finsupp.single_eq_of_ne (b := (1 : ℕ)) hkj; linarith [he_le k, hk.2]
section Linearize
variable {ι : Type*} [DecidableEq ι]
/-- Linearization of `p : MvPolynomial ι ℝ` at `y : SAIndex ι I t → ℝ`. -/
def saLinearize (I : Finset ι) (t : ℕ) (y : SAIndex ι I t → ℝ) (p : MvPolynomial ι ℝ) : ℝ :=
  p.coeff 0 + p.coeff.sum fun d c ↦
    if h : IsSAIndex I t (monomialToMultiset d) then c * y ⟨monomialToMultiset d, h⟩ else 0
lemma saLinearize_def (I : Finset ι) (t : ℕ) (y : SAIndex ι I t → ℝ) (p : MvPolynomial ι ℝ) :
    saLinearize I t y p = p.coeff 0 + p.coeff.sum fun d c ↦
      if h : IsSAIndex I t (monomialToMultiset d) then c * y ⟨monomialToMultiset d, h⟩ else 0 := by
        rfl
private def saWeight (I : Finset ι) (t : ℕ) (y : SAIndex ι I t → ℝ) (d : ι →₀ ℕ) : ℝ :=
  if h : IsSAIndex I t (monomialToMultiset d) then y ⟨monomialToMultiset d, h⟩ else 0
private lemma saLinearize_eq_sum_of_subset (I : Finset ι) (t : ℕ) (y : SAIndex ι I t → ℝ)
    {p : MvPolynomial ι ℝ} {S : Finset (ι →₀ ℕ)} (hS : p.support ⊆ S) :
    saLinearize I t y p = p.coeff 0 + ∑ d ∈ S, p.coeff d * saWeight I t y d := by
  rw [saLinearize_def, MvPolynomial.sum_def]; congr 1
  rw [Finset.sum_subset hS fun d _ hd ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hd]; split_ifs <;> simp]
  exact Finset.sum_congr rfl fun d _ ↦ by dsimp only [saWeight]; split_ifs <;> ring
@[simp] theorem saLinearize_zero (I : Finset ι) (t : ℕ) (y : SAIndex ι I t → ℝ) :
    saLinearize I t y 0 = 0 := by simp [saLinearize_def]
@[simp] theorem saLinearize_add (I : Finset ι) (t : ℕ) (y : SAIndex ι I t → ℝ)
    (p q : MvPolynomial ι ℝ) :
    saLinearize I t y (p + q) = saLinearize I t y p + saLinearize I t y q := by
  have hca (d : ι →₀ ℕ) : (p + q).coeff d = p.coeff d + q.coeff d :=
    congrFun (congrArg DFunLike.coe (AddMonoidAlgebra.coeff_add p q)) d
  rw [saLinearize_eq_sum_of_subset I t y (MvPolynomial.support_add : (p + q).support ⊆ _),
    saLinearize_eq_sum_of_subset I t y (Finset.subset_union_left (s₂ := q.support)),
    saLinearize_eq_sum_of_subset I t y (Finset.subset_union_right (s₁ := p.support)), hca 0]
  simp_rw [hca, add_mul, Finset.sum_add_distrib]; ring
@[simp] theorem saLinearize_smul (I : Finset ι) (t : ℕ) (y : SAIndex ι I t → ℝ) (r : ℝ)
    (p : MvPolynomial ι ℝ) : saLinearize I t y (r • p) = r * saLinearize I t y p := by
  rw [saLinearize_eq_sum_of_subset I t y MvPolynomial.support_smul,
    saLinearize_eq_sum_of_subset I t y Finset.Subset.rfl, MvPolynomial.coeff_smul, smul_eq_mul,
    mul_add, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]
@[simp] theorem saLinearize_neg (I : Finset ι) (t : ℕ) (y : SAIndex ι I t → ℝ)
    (p : MvPolynomial ι ℝ) : saLinearize I t y (-p) = -saLinearize I t y p := by
  simpa using saLinearize_smul I t y (-1) p
@[simp] theorem saLinearize_sub (I : Finset ι) (t : ℕ) (y : SAIndex ι I t → ℝ)
    (p q : MvPolynomial ι ℝ) :
    saLinearize I t y (p - q) = saLinearize I t y p - saLinearize I t y q := by
  rw [sub_eq_add_neg, saLinearize_add, saLinearize_neg, sub_eq_add_neg]
theorem saLinearize_sum {κ : Type*} (I : Finset ι) (t : ℕ) (y : SAIndex ι I t → ℝ)
    (s : Finset κ) (f : κ → MvPolynomial ι ℝ) :
    saLinearize I t y (∑ k ∈ s, f k) = ∑ k ∈ s, saLinearize I t y (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, saLinearize_add, ih]
private lemma not_isSAIndex_zero (I : Finset ι) (t : ℕ) : ¬ IsSAIndex I t 0 := fun h ↦ by
  have := h.1; simp at this
@[simp] theorem saLinearize_C (I : Finset ι) (t : ℕ) (y : SAIndex ι I t → ℝ) (c : ℝ) :
    saLinearize I t y (MvPolynomial.C c) = c := by
  rw [saLinearize_def, MvPolynomial.coeff_zero_C, MvPolynomial.sum_C (by simp)]
  have hnot : ¬ IsSAIndex I t (monomialToMultiset (0 : ι →₀ ℕ)) := by
    rw [monomialToMultiset_zero]; exact not_isSAIndex_zero I t
  rw [dite_eq_right hnot, add_zero]
@[simp] theorem saLinearize_X (I : Finset ι) {t : ℕ} (ht : 1 ≤ t) (y : SAIndex ι I t → ℝ)
    (j : ι) : saLinearize I t y (MvPolynomial.X j) = y (singletonSAIndex ht j) := by
  rw [saLinearize_def, MvPolynomial.coeff_zero_X, zero_add]
  change (MvPolynomial.monomial (Finsupp.single j 1) (1 : ℝ)).coeff.sum (fun d a ↦
    if h : IsSAIndex I t (monomialToMultiset d) then a * y ⟨monomialToMultiset d, h⟩ else 0) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]
  have hmem : IsSAIndex I t (monomialToMultiset (Finsupp.single j 1)) := by
    rw [monomialToMultiset_single]; simpa using (singletonSAIndex (I := I) ht j).prop
  rw [dite_eq_left hmem, one_mul]; congr 1; ext; simp
theorem saLinearize_monomial (I : Finset ι) (t : ℕ) (y : SAIndex ι I t → ℝ) (d : ι →₀ ℕ)
    (c : ℝ) : saLinearize I t y (MvPolynomial.monomial d c) = if d = 0 then c else
      if h : IsSAIndex I t (monomialToMultiset d) then c * y ⟨monomialToMultiset d, h⟩ else 0 := by
  rw [saLinearize_def, MvPolynomial.coeff_monomial, MvPolynomial.sum_monomial_eq (by simp)]
  split_ifs with hd hmem <;> [
    (subst hd; exfalso; rw [monomialToMultiset_zero] at hmem; exact not_isSAIndex_zero I t hmem);
    simp; simp; simp]
theorem saLinearize_combo (I : Finset ι) (t : ℕ) {y₁ y₂ : SAIndex ι I t → ℝ} {a b : ℝ}
    (hab : a + b = 1) (p : MvPolynomial ι ℝ) :
    saLinearize I t (a • y₁ + b • y₂) p = a * saLinearize I t y₁ p + b * saLinearize I t y₂ p := by
  simp only [saLinearize_eq_sum_of_subset I t _ Finset.Subset.rfl]
  have hC : p.coeff 0 = a * p.coeff 0 + b * p.coeff 0 := by rw [← add_mul, hab, one_mul]
  have hw (d : ι →₀ ℕ) : saWeight I t (a • y₁ + b • y₂) d =
      a * saWeight I t y₁ d + b * saWeight I t y₂ d := by
    dsimp only [saWeight]; split_ifs <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [hC]
  simp_rw [hw, mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (p.coeff _) a,
    mul_comm (p.coeff _) b, mul_assoc, ← Finset.mul_sum]; ring
/-- For every polynomial `p`, the map `y ↦ saLinearize I t y p` is continuous. -/
@[fun_prop] theorem continuous_saLinearize (I : Finset ι) (t : ℕ) (p : MvPolynomial ι ℝ) :
    Continuous (fun y : SAIndex ι I t → ℝ ↦ saLinearize I t y p) := by
  simp_rw [saLinearize_eq_sum_of_subset I t _ Finset.Subset.rfl]; refine continuous_const.add ?_
  induction p.support using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert d s hd ih =>
    simp_rw [Finset.sum_insert hd]; refine Continuous.add ?_ ih
    dsimp only [saWeight]; by_cases h : IsSAIndex I t (monomialToMultiset d)
    · simp only [dite_eq_left h]
      exact continuous_const.mul (continuous_apply (⟨monomialToMultiset d, h⟩ : SAIndex ι I t))
    · simp only [dite_eq_right h, mul_zero]; exact continuous_const
/-- On `SAValidPoly I t p`, `saLinearize` at `saExactLift I t x` equals `MvPolynomial.eval x p`. -/
theorem saLinearize_saExactLift {I : Finset ι} {t : ℕ} (x : ι → ℝ) {p : MvPolynomial ι ℝ}
    (hp : SAValidPoly I t p) : saLinearize I t (saExactLift I t x) p = MvPolynomial.eval x p := by
  have hprod (d : ι →₀ ℕ) : ((monomialToMultiset d).map x).prod = d.prod fun i k ↦ x i ^ k := by
    induction d using Finsupp.induction with
    | zero => simp
    | single_add i k d _ _ ih =>
      rw [monomialToMultiset_add, Multiset.map_add, Multiset.prod_add, monomialToMultiset_single,
        Multiset.map_replicate, Multiset.prod_replicate, ih,
        Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _)]
      simp [Finsupp.prod_single_index]
  rw [saLinearize_def, MvPolynomial.sum_def, MvPolynomial.eval_eq]
  have hsum : (∑ d ∈ p.support, if h : IsSAIndex I t (monomialToMultiset d) then
        p.coeff d * saExactLift I t x ⟨monomialToMultiset d, h⟩ else 0) =
      ∑ d ∈ p.support, if d = 0 then 0 else p.coeff d * ∏ i ∈ d.support, x i ^ d i :=
    Finset.sum_congr rfl fun d hd ↦ by
      rcases eq_or_ne d 0 with rfl | hd0
      · have hnot : ¬ IsSAIndex I t (monomialToMultiset (0 : ι →₀ ℕ)) := by
          rw [monomialToMultiset_zero]; exact not_isSAIndex_zero I t
        rw [dite_eq_right hnot, ite_eq_left rfl]
      · rw [dite_eq_left ((hp d hd).resolve_left hd0), ite_eq_right hd0, saExactLift_apply, hprod]
        rfl
  rw [hsum]; by_cases h0 : (0 : ι →₀ ℕ) ∈ p.support
  · rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0, ite_eq_left rfl, zero_add,
      Finsupp.support_zero, Finset.prod_empty, mul_one]
    congr 1; exact Finset.sum_congr rfl fun d hd ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hd)]
  · rw [MvPolynomial.notMem_support_iff.mp h0, zero_add]
    exact Finset.sum_congr rfl fun d hd ↦ by rw [ite_eq_right (fun h : d = 0 ↦ h0 (h ▸ hd))]
/-- Order extension identity for `saFactor`: for `T` disjoint from `I₁ ∪ I₂`,
`saFactor I₁ I₂ = ∑ A ∈ T.powerset, saFactor (I₁ ∪ A) (I₂ ∪ (T \ A))`. -/
theorem saFactor_eq_sum_of_disjoint {I₁ I₂ T : Finset ι} (hT : Disjoint T (I₁ ∪ I₂)) :
    saFactor I₁ I₂ = ∑ A ∈ T.powerset, saFactor (I₁ ∪ A) (I₂ ∪ (T \ A)) := by
  have hone : (1 : MvPolynomial ι ℝ) =
      ∑ A ∈ T.powerset, (∏ i ∈ A, MvPolynomial.X i) * ∏ j ∈ T \ A, (1 - MvPolynomial.X j) := by
    have hadd : ∏ k ∈ T, (MvPolynomial.X k + (1 - MvPolynomial.X k) : MvPolynomial ι ℝ) = 1 := by
      simp
    conv_lhs => rw [← hadd]
    exact Finset.prod_add (fun k ↦ (MvPolynomial.X k : MvPolynomial ι ℝ))
      (fun k ↦ (1 - MvPolynomial.X k : MvPolynomial ι ℝ)) T
  rw [← mul_one (saFactor I₁ I₂)]; conv_lhs => rw [hone]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAsub := Finset.mem_powerset.mp hA
  have hT₁ : Disjoint I₁ A := (hT.mono_right Finset.subset_union_left).symm.mono_right hAsub
  have hT₂ : Disjoint I₂ (T \ A) :=
    (hT.mono_right Finset.subset_union_right).symm.mono_right Finset.sdiff_subset
  rw [saFactor_def, saFactor_def, Finset.prod_union hT₁, Finset.prod_union hT₂]; ring
/-- **Sherali–Adams order-`r` reduction**: every pair `(I₁, I₂)` of disjoint subsets of `I` of
order `r ≤ t ≤ I.card` decomposes over subsets of some `T ⊆ I \ (I₁ ∪ I₂)` into order-`t`
factors `saFactor (I₁ ∪ A) (I₂ ∪ (T \ A))`. -/
theorem saFactor_eq_sum_order {I I₁ I₂ : Finset ι} {r t : ℕ} (hrt : r ≤ t) (htI : t ≤ I.card)
    (hI₁ : I₁ ⊆ I) (hI₂ : I₂ ⊆ I) (hdisj : Disjoint I₁ I₂) (hcard : I₁.card + I₂.card = r) :
    ∃ T ⊆ I \ (I₁ ∪ I₂), T.card = t - r ∧
      (∀ A ∈ T.powerset, I₁ ∪ A ⊆ I ∧ I₂ ∪ (T \ A) ⊆ I ∧ Disjoint (I₁ ∪ A) (I₂ ∪ (T \ A)) ∧
        (I₁ ∪ A).card + (I₂ ∪ (T \ A)).card = t) ∧
      saFactor I₁ I₂ = ∑ A ∈ T.powerset, saFactor (I₁ ∪ A) (I₂ ∪ (T \ A)) := by
  have hdiff_card : t - r ≤ (I \ (I₁ ∪ I₂)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hI₁ hI₂),
      Finset.card_union_of_disjoint hdisj, hcard]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff_card
  have hTdisj : Disjoint T (I₁ ∪ I₂) := Finset.disjoint_left.mpr fun k hk ↦
    (Finset.mem_sdiff.mp (hTsub hk)).2; have hTI : T ⊆ I := hTsub.trans Finset.sdiff_subset
  refine ⟨T, hTsub, hTcard, fun A hA ↦ ?_, saFactor_eq_sum_of_disjoint hTdisj⟩
  have hAsub := Finset.mem_powerset.mp hA
  have hdisj₁ : Disjoint I₁ A := (hTdisj.mono_right Finset.subset_union_left).symm.mono_right hAsub
  have hdisj₂ : Disjoint I₂ (T \ A) :=
    (hTdisj.mono_right Finset.subset_union_right).symm.mono_right Finset.sdiff_subset
  have hdisj_AI₂ : Disjoint A I₂ := (hTdisj.mono_right Finset.subset_union_right).mono_left hAsub
  have hdisj_all : Disjoint (I₁ ∪ A) (I₂ ∪ (T \ A)) := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hdisj,
        (hTdisj.mono_right Finset.subset_union_left).symm.mono_right Finset.sdiff_subset⟩,
      Finset.disjoint_union_right.mpr ⟨hdisj_AI₂, disjoint_sdiff_self_right⟩⟩
  have hcard_sum : (I₁ ∪ A).card + (I₂ ∪ (T \ A)).card = t := by
    rw [Finset.card_union_of_disjoint hdisj₁, Finset.card_union_of_disjoint hdisj₂]
    have := Finset.card_union_of_disjoint (s := A) (t := T \ A) disjoint_sdiff_self_right
    rw [Finset.union_sdiff_of_subset hAsub] at this; omega
  exact ⟨Finset.union_subset hI₁ (hAsub.trans hTI),
    Finset.union_subset hI₂ (Finset.sdiff_subset.trans hTI), hdisj_all, hcard_sum⟩
end Linearize
end Polynomials

/-! ### 3. Sherali–Adams Polyhedra and Mixed-Integer Hull Validity -/

section SAPolyhedra
section Proj
variable {ι : Type*} [DecidableEq ι]
/-- Coordinate projection `y ↦ (j ↦ y {j})` from `SAIndex ι I t → ℝ` to `ι → ℝ`. -/
def projSA (I : Finset ι) {t : ℕ} (ht : 1 ≤ t) (y : SAIndex ι I t → ℝ) : ι → ℝ :=
  fun j ↦ y (singletonSAIndex ht j)
@[grind =] lemma projSA_apply (I : Finset ι) {t : ℕ} (ht : 1 ≤ t) (y : SAIndex ι I t → ℝ)
    (j : ι) : projSA I ht y j = y (singletonSAIndex ht j) := by rfl
end Proj
private lemma affine_poly_comb {m ι : Type*} [Fintype m] [Fintype ι] (A : Matrix m ι ℝ)
    (b : m → ℝ) (u : m → ℝ) (c : ι → ℝ) (δ : ℝ) (hAu : Aᵀ *ᵥ u = c) :
    (MvPolynomial.C δ - ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j : MvPolynomial ι ℝ) =
      MvPolynomial.C (δ - u ⬝ᵥ b) + ∑ ℓ : m, MvPolynomial.C (u ℓ) *
        (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j) := by
  have hsum_b : ∑ ℓ : m, (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ) (u ℓ) *
      MvPolynomial.C (b ℓ) = MvPolynomial.C (u ⬝ᵥ b) := by
    simp_rw [← MvPolynomial.C_mul, ← map_sum, dotProduct]
  have hsum_A : ∑ ℓ : m, MvPolynomial.C (u ℓ) * (∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j) =
      ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j := by
    simp_rw [Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_mul, ← map_sum]; congr 2
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using congrFun hAu j
  simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_b, hsum_A, map_sub]; ring
private lemma farkas_exact_linear_of_bound {m ι : Type*} [Fintype m] [Fintype ι]
    (A : Matrix m ι ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty)
    {c : ι → ℝ} {S : Set ℝ} (hS_ne : S.Nonempty) (hS_bdd : BddBelow S)
    (hS_eq : S = (fun x : ι → ℝ ↦ c ⬝ᵥ x) '' A.halfspacePolyhedron b) :
    ∃ u : m → ℝ, (∀ ℓ, 0 ≤ u ℓ) ∧ Aᵀ *ᵥ u = -c ∧
      (∑ j, MvPolynomial.C (c j) * MvPolynomial.X j - MvPolynomial.C (sInf S) :
        MvPolynomial ι ℝ) = ∑ ℓ : m, MvPolynomial.C (u ℓ) *
          (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hval : ∀ x : ι → ℝ, A *ᵥ x ≤ b → (-c) ⬝ᵥ x ≤ -sInf S := fun x hx ↦ by
    have hmem : c ⬝ᵥ x ∈ S := hS_eq ▸ ⟨x, Matrix.mem_halfspacePolyhedron_iff.mpr hx, rfl⟩
    simp [neg_dotProduct, csInf_le hS_bdd hmem]
  obtain ⟨u, hu, hAu, hub⟩ := (Matrix.farkas_affine
    ⟨x₀, Matrix.mem_halfspacePolyhedron_iff.mp hx₀⟩ (-c) (-sInf S)).mp hval
  have hα0 : -sInf S - u ⬝ᵥ b = 0 := by
    refine le_antisymm ?_ (sub_nonneg.mpr hub); by_contra hpos; push Not at hpos
    obtain ⟨r, hrS, hrlt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right (sInf S) hpos)
    rw [hS_eq] at hrS; obtain ⟨x, hxP, rfl⟩ := hrS
    have hdot : (Aᵀ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (A *ᵥ x) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hu_le : u ⬝ᵥ (A *ᵥ x) ≤ u ⬝ᵥ b := Finset.sum_le_sum fun ℓ _ ↦
      mul_le_mul_of_nonneg_left ((Matrix.mem_halfspacePolyhedron_iff.mp hxP) ℓ) (hu ℓ)
    have hneg : -(c ⬝ᵥ x) ≤ u ⬝ᵥ b := by rw [← neg_dotProduct, ← hAu, hdot]; exact hu_le
    linarith
  have hcomb := affine_poly_comb A b u (-c) (-sInf S) hAu
  rw [hα0, MvPolynomial.C_0, zero_add] at hcomb
  exact ⟨u, hu, hAu, by simpa [sub_eq_add_neg, add_comm] using hcomb⟩
variable {m ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The level-`t` lifted Sherali–Adams polyhedron `hatSA I t A b`. -/
def hatSA (I : Finset ι) (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) : Set (SAIndex ι I t → ℝ) :=
  {y | ∀ I₁ I₂ : Finset ι, I₁ ⊆ I → I₂ ⊆ I → Disjoint I₁ I₂ → I₁.card + I₂.card = t →
    ∀ ℓ : m, 0 ≤ saLinearize I t y
      (saFactor I₁ I₂ * (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j))}
@[grind =] lemma mem_hatSA_iff {I : Finset ι} {t : ℕ} {A : Matrix m ι ℝ} {b : m → ℝ}
    {y : SAIndex ι I t → ℝ} :
    y ∈ hatSA I t A b ↔ ∀ I₁ I₂ : Finset ι, I₁ ⊆ I → I₂ ⊆ I → Disjoint I₁ I₂ →
      I₁.card + I₂.card = t → ∀ ℓ : m, 0 ≤ saLinearize I t y (saFactor I₁ I₂ *
        (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j)) := by exact Iff.rfl
/-- Every `hatSA I t A b` is convex. -/
theorem convex_hatSA (I : Finset ι) (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) :
    Convex ℝ (hatSA I t A b) := fun y₁ hy₁ y₂ hy₂ a b₀ ha hb₀ hab I₁ I₂ hI₁ hI₂ hdisj hcard ℓ ↦ by
  rw [saLinearize_combo I t hab]
  nlinarith [mem_hatSA_iff.mp hy₁ I₁ I₂ hI₁ hI₂ hdisj hcard ℓ,
    mem_hatSA_iff.mp hy₂ I₁ I₂ hI₁ hI₂ hdisj hcard ℓ]
/-- Every `hatSA I t A b` is closed. -/
theorem isClosed_hatSA (I : Finset ι) (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) :
    IsClosed (hatSA I t A b) := by
  have heq : hatSA I t A b = ⋂ (I₁ : Finset ι) (I₂ : Finset ι) (_ : I₁ ⊆ I) (_ : I₂ ⊆ I)
      (_ : Disjoint I₁ I₂) (_ : I₁.card + I₂.card = t) (ℓ : m),
      {y | 0 ≤ saLinearize I t y (saFactor I₁ I₂ *
        (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j))} := by
    ext y; simp [mem_hatSA_iff]
  rw [heq]; exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_saLinearize I t _)
private lemma sum_C_single_mul_X (s : ℝ) (i : ι) :
    (∑ j : ι, MvPolynomial.C ((Pi.single i s : ι → ℝ) j) * MvPolynomial.X j :
      MvPolynomial ι ℝ) = s • MvPolynomial.X i := by
  rw [Finset.sum_eq_single i]; · simp [MvPolynomial.smul_eq_C_mul]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi
private lemma saLinearize_saFactor_mul_sum_nonneg [Fintype m] {I : Finset ι} {t : ℕ}
    (htI : t ≤ I.card) {A : Matrix m ι ℝ} {b : m → ℝ} {y : SAIndex ι I t → ℝ}
    (hy : y ∈ hatSA I t A b) {u : m → ℝ} (hu : ∀ ℓ, 0 ≤ u ℓ) {J₁ J₂ : Finset ι}
    (hJ₁ : J₁ ⊆ I) (hJ₂ : J₂ ⊆ I) (hdisj : Disjoint J₁ J₂) (hcard : J₁.card + J₂.card ≤ t) :
    0 ≤ saLinearize I t y (saFactor J₁ J₂ * ∑ ℓ : m, MvPolynomial.C (u ℓ) *
      (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j)) := by
  obtain ⟨T, _, _, hparts, hfact⟩ := saFactor_eq_sum_order hcard htI hJ₁ hJ₂ hdisj rfl
  rw [Finset.mul_sum, saLinearize_sum]; refine Finset.sum_nonneg fun ℓ _ ↦ ?_
  rw [← mul_assoc, mul_comm (saFactor J₁ J₂), mul_assoc, MvPolynomial.C_mul', saLinearize_smul]
  refine mul_nonneg (hu ℓ) ?_; rw [hfact, Finset.sum_mul, saLinearize_sum]
  exact Finset.sum_nonneg fun B hB ↦ by
    obtain ⟨hB₁, hB₂, hBdisj, hBcard⟩ := hparts B hB
    exact mem_hatSA_iff.mp hy _ _ hB₁ hB₂ hBdisj hBcard ℓ
/-- If `A.halfspacePolyhedron b = ∅` and `t ≤ I.card`, then `hatSA I t A b = ∅`. -/
theorem hatSA_eq_empty_of_halfspacePolyhedron_empty [Finite m] {I : Finset ι} {t : ℕ}
    (htI : t ≤ I.card) (A : Matrix m ι ℝ) (b : m → ℝ) (hP : A.halfspacePolyhedron b = ∅) :
    hatSA I t A b = ∅ := by
  classical
  let _ := Fintype.ofFinite m; rw [eq_empty_iff_forall_notMem]; intro y hy
  have hnofeas : ¬ ∃ x : ι → ℝ, A *ᵥ x ≤ b := fun ⟨x, hx⟩ ↦ by
    have hxP := Matrix.mem_halfspacePolyhedron_iff.mpr hx; rw [hP] at hxP; exact hxP
  obtain ⟨w, hw, hAw, hwb⟩ := not_not.mp
    ((not_iff_not.mpr (A.exists_mulVec_le_iff_not_exists_dual b)).mp hnofeas)
  have hcomb : MvPolynomial.C (w ⬝ᵥ b) = ∑ ℓ : m, MvPolynomial.C (w ℓ) *
      (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j) := by
    simpa using affine_poly_comb A b w 0 (w ⬝ᵥ b) hAw
  have hnonneg := saLinearize_saFactor_mul_sum_nonneg htI hy hw (Finset.empty_subset I)
    (Finset.empty_subset I) (Finset.disjoint_empty_left _) (by simp)
  rw [← hcomb, saFactor_empty, one_mul, saLinearize_C] at hnonneg; linarith
private lemma saLinearize_saFactor_nonneg_of_nonempty [Finite m] {I : Finset ι} {t : ℕ}
    (htI : t ≤ I.card) {A : Matrix m ι ℝ} {b : m → ℝ} (hne : (A.halfspacePolyhedron b).Nonempty)
    (h01 : ∀ x ∈ A.halfspacePolyhedron b, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    {y : SAIndex ι I t → ℝ} (hy : y ∈ hatSA I t A b) :
    ∀ I₁ I₂ : Finset ι, I₁ ⊆ I → I₂ ⊆ I → Disjoint I₁ I₂ → I₁.card + I₂.card = t →
      0 ≤ saLinearize I t y (saFactor I₁ I₂) := by
  classical
  let _ := Fintype.ofFinite m
  have hcoord (i : ι) (hi : i ∈ I) : ∃ mᵢ Mᵢ : ℝ, 0 ≤ mᵢ ∧ mᵢ ≤ Mᵢ ∧ Mᵢ ≤ 1 ∧
      (∃ u₁ : m → ℝ, (∀ ℓ, 0 ≤ u₁ ℓ) ∧
        (MvPolynomial.X i - MvPolynomial.C mᵢ : MvPolynomial ι ℝ) = ∑ ℓ : m, MvPolynomial.C (u₁ ℓ) *
          (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j)) ∧
      (∃ u₂ : m → ℝ, (∀ ℓ, 0 ≤ u₂ ℓ) ∧
        (MvPolynomial.C Mᵢ - MvPolynomial.X i : MvPolynomial ι ℝ) = ∑ ℓ : m, MvPolynomial.C (u₂ ℓ) *
          (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j)) := by
    let S₁ : Set ℝ := (fun x : ι → ℝ ↦ (Pi.single i (1 : ℝ)) ⬝ᵥ x) '' A.halfspacePolyhedron b
    let S₂ : Set ℝ := (fun x : ι → ℝ ↦ (Pi.single i (-1 : ℝ)) ⬝ᵥ x) '' A.halfspacePolyhedron b
    have hS₁_bdd : BddBelow S₁ := ⟨0, by rintro _ ⟨x, hxP, rfl⟩; simpa using (h01 x hxP i hi).1⟩
    have hS₂_bdd : BddBelow S₂ := ⟨-1, by
      rintro _ ⟨x, hxP, rfl⟩
      simp only [single_dotProduct, neg_mul, one_mul, neg_le_neg_iff]; exact (h01 x hxP i hi).2⟩
    obtain ⟨u₁, hu₁, _, hu₁_eq⟩ := farkas_exact_linear_of_bound A b hne (hne.image _) hS₁_bdd rfl
    obtain ⟨u₂, hu₂, _, hu₂_eq⟩ := farkas_exact_linear_of_bound A b hne (hne.image _) hS₂_bdd rfl
    have hm₀ : 0 ≤ sInf S₁ := le_csInf (hne.image _) fun r ⟨x, hxP, hxr⟩ ↦ by
      rw [← hxr]; simpa using (h01 x hxP i hi).1
    have hM₁ : -sInf S₂ ≤ 1 := by
      have hle : -1 ≤ sInf S₂ := le_csInf (hne.image _) fun r ⟨x, hxP, hxr⟩ ↦ by
        rw [← hxr]; simp only [single_dotProduct, neg_mul, one_mul, neg_le_neg_iff]
        exact (h01 x hxP i hi).2
      linarith
    obtain ⟨x₀, hx₀⟩ := hne
    have h1 : sInf S₁ ≤ x₀ i := csInf_le hS₁_bdd ⟨x₀, hx₀, by simp⟩
    have h2 : sInf S₂ ≤ -x₀ i := csInf_le hS₂_bdd ⟨x₀, hx₀, by simp⟩
    rw [sum_C_single_mul_X 1 i, one_smul] at hu₁_eq
    rw [sum_C_single_mul_X (-1) i, neg_one_smul] at hu₂_eq
    refine ⟨sInf S₁, -sInf S₂, hm₀, by linarith, hM₁, ⟨u₁, hu₁, hu₁_eq⟩, ⟨u₂, hu₂, ?_⟩⟩
    rw [map_neg, show -MvPolynomial.C (sInf S₂) - MvPolynomial.X i =
      -MvPolynomial.X i - MvPolynomial.C (sInf S₂) by ring, hu₂_eq]
  choose mᵢ Mᵢ hm₀ hmM hM₁ hu₁ hu₂ using hcoord
  by_cases hstrict : ∃ i : ι, ∃ hi : i ∈ I, mᵢ i hi < Mᵢ i hi
  · obtain ⟨i, hi, hlt⟩ := hstrict
    obtain ⟨u₁, hu₁_nn, hu₁_eq⟩ := hu₁ i hi; obtain ⟨u₂, hu₂_nn, hu₂_eq⟩ := hu₂ i hi
    have hCδ : (MvPolynomial.C (Mᵢ i hi - mᵢ i hi) : MvPolynomial ι ℝ) =
        ∑ ℓ : m, MvPolynomial.C (u₁ ℓ + u₂ ℓ) *
          (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j) := by
      rw [show MvPolynomial.C (Mᵢ i hi - mᵢ i hi) = (MvPolynomial.X i - MvPolynomial.C (mᵢ i hi)) +
          (MvPolynomial.C (Mᵢ i hi) - MvPolynomial.X i) from by simp only [map_sub]; ring,
        hu₁_eq, hu₂_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [map_add, add_mul]
    intro I₁ I₂ hI₁ hI₂ hdisj hcard
    have hnn := saLinearize_saFactor_mul_sum_nonneg htI hy
      (fun ℓ ↦ add_nonneg (hu₁_nn ℓ) (hu₂_nn ℓ)) hI₁ hI₂ hdisj hcard.le
    rw [← hCδ, mul_comm, ← MvPolynomial.smul_eq_C_mul, saLinearize_smul] at hnn
    exact nonneg_of_mul_nonneg_right hnn (sub_pos.mpr hlt)
  · push Not at hstrict
    have hconst (i : ι) (hi : i ∈ I) (J₁ J₂ : Finset ι) (hJ₁ : J₁ ⊆ I) (hJ₂ : J₂ ⊆ I)
        (hJd : Disjoint J₁ J₂) (hJc : J₁.card + J₂.card ≤ t) :
        saLinearize I t y (saFactor J₁ J₂ * MvPolynomial.X i) =
          mᵢ i hi * saLinearize I t y (saFactor J₁ J₂) := by
      obtain ⟨u₁, hu₁_nn, hu₁_eq⟩ := hu₁ i hi; obtain ⟨u₂, hu₂_nn, hu₂_eq⟩ := hu₂ i hi
      rw [← le_antisymm (hmM i hi) (hstrict i hi)] at hu₂_eq
      have hge := saLinearize_saFactor_mul_sum_nonneg htI hy hu₁_nn hJ₁ hJ₂ hJd hJc
      have hle := saLinearize_saFactor_mul_sum_nonneg htI hy hu₂_nn hJ₁ hJ₂ hJd hJc
      rw [← hu₁_eq] at hge; rw [← hu₂_eq, show saFactor J₁ J₂ * (MvPolynomial.C (mᵢ i hi) -
        MvPolynomial.X i) = -(saFactor J₁ J₂ * (MvPolynomial.X i - MvPolynomial.C (mᵢ i hi)))
        by ring, saLinearize_neg] at hle; have h0 := le_antisymm (neg_nonneg.mp hle) hge
      rw [mul_sub, saLinearize_sub, MvPolynomial.C_eq_smul_one, mul_smul_comm, mul_one,
        saLinearize_smul] at h0; linarith
    have hstrong : ∀ k : ℕ, k ≤ t → ∀ J₁ J₂ : Finset ι,
        J₁ ⊆ I → J₂ ⊆ I → Disjoint J₁ J₂ → J₁.card + J₂.card = k →
        0 ≤ saLinearize I t y (saFactor J₁ J₂) := fun k ↦ by
      induction k with
      | zero =>
        intro _ J₁ J₂ _ _ _ hcard; obtain rfl : J₁ = ∅ := Finset.card_eq_zero.mp (by omega)
        obtain rfl : J₂ = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [saFactor_empty, show (1 : MvPolynomial ι ℝ) = MvPolynomial.C 1 from rfl, saLinearize_C]
        exact zero_le_one
      | succ k ih =>
        intro hkt J₁ J₂ hJ₁ hJ₂ hdisj hcard; rcases J₁.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
        · obtain ⟨j, hj⟩ := Finset.card_pos.mp
            (by simp only [Finset.card_empty, zero_add] at hcard; omega : 0 < J₂.card)
          have hsc : (∅ : Finset ι).card + (J₂.erase j).card = k := by
            simp only [Finset.card_empty, zero_add] at hcard ⊢
            rw [Finset.card_erase_of_mem hj]; omega
          have hih := ih (by omega) ∅ (J₂.erase j) (Finset.empty_subset I)
            ((Finset.erase_subset j J₂).trans hJ₂) (Finset.disjoint_empty_left _) hsc
          rw [show saFactor ∅ J₂ = saFactor ∅ (J₂.erase j) - saFactor ∅ (J₂.erase j) *
              MvPolynomial.X j from by
                rw [saFactor_def, saFactor_def, ← Finset.mul_prod_erase J₂ _ hj]; ring,
            saLinearize_sub, hconst j (hJ₂ hj) ∅ (J₂.erase j) (Finset.empty_subset I)
              ((Finset.erase_subset j J₂).trans hJ₂) (Finset.disjoint_empty_left _) (by omega)]
          nlinarith [hmM j (hJ₂ hj), hM₁ j (hJ₂ hj)]
        · have hsc : (J₁.erase i).card + J₂.card = k := by
            have := Finset.card_pos.mpr ⟨i, hi⟩; rw [Finset.card_erase_of_mem hi]; omega
          have hih := ih (by omega) (J₁.erase i) J₂ ((Finset.erase_subset i J₁).trans hJ₁) hJ₂
            (hdisj.mono_left (Finset.erase_subset i J₁)) hsc
          rw [show saFactor J₁ J₂ = saFactor (J₁.erase i) J₂ * MvPolynomial.X i from by
              rw [saFactor_def, saFactor_def, ← Finset.prod_erase_mul J₁ _ hi]; ring,
            hconst i (hJ₁ hi) (J₁.erase i) J₂ ((Finset.erase_subset i J₁).trans hJ₁) hJ₂
              (hdisj.mono_left (Finset.erase_subset i J₁)) (by omega)]
          exact mul_nonneg (hm₀ i (hJ₁ hi)) hih
    exact fun I₁ I₂ hI₁ hI₂ hdisj hcard ↦ hstrong t le_rfl I₁ I₂ hI₁ hI₂ hdisj hcard
/-- Under `t ≤ I.card` and the 0–1 bounds on `I`, every `saFactor I₁ I₂` of order at most `t`
linearizes to a nonnegative scalar on `hatSA I t A b`. -/
theorem saLinearize_saFactor_nonneg [Finite m] {I : Finset ι} {t : ℕ} (htI : t ≤ I.card)
    {A : Matrix m ι ℝ} {b : m → ℝ}
    (h01 : ∀ x ∈ A.halfspacePolyhedron b, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    {y : SAIndex ι I t → ℝ} (hy : y ∈ hatSA I t A b)
    {I₁ I₂ : Finset ι} (hI₁ : I₁ ⊆ I) (hI₂ : I₂ ⊆ I) (hdisj : Disjoint I₁ I₂)
    (hcard : I₁.card + I₂.card ≤ t) : 0 ≤ saLinearize I t y (saFactor I₁ I₂) := by
  rcases (A.halfspacePolyhedron b).eq_empty_or_nonempty with hP | hne
  · exact absurd hy (by rw [hatSA_eq_empty_of_halfspacePolyhedron_empty htI A b hP]; simp)
  · obtain ⟨T, _, _, hparts, hfact⟩ := saFactor_eq_sum_order hcard htI hI₁ hI₂ hdisj rfl
    rw [hfact, saLinearize_sum]; exact Finset.sum_nonneg fun B hB ↦ by
      obtain ⟨hB₁, hB₂, hBdisj, hBcard⟩ := hparts B hB
      exact saLinearize_saFactor_nonneg_of_nonempty htI hne h01 hy _ _ hB₁ hB₂ hBdisj hBcard
/-- Under `t ≤ I.card` and the 0–1 bounds on `I`, multiplying any affine inequality `c ⬝ᵥ x ≤ δ`
valid on `A.halfspacePolyhedron b` by `saFactor I₁ I₂` of order at most `t` gives a nonnegative
linearization on `hatSA I t A b`. -/
theorem saLinearize_nonneg_of_valid_affine [Finite m] {I : Finset ι} {t : ℕ} (htI : t ≤ I.card)
    {A : Matrix m ι ℝ} {b : m → ℝ}
    (h01 : ∀ x ∈ A.halfspacePolyhedron b, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    {c : ι → ℝ} {δ : ℝ} (hc : ∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ)
    {I₁ I₂ : Finset ι} (hI₁ : I₁ ⊆ I) (hI₂ : I₂ ⊆ I) (hdisj : Disjoint I₁ I₂)
    (hcard : I₁.card + I₂.card ≤ t) {y : SAIndex ι I t → ℝ} (hy : y ∈ hatSA I t A b) :
    0 ≤ saLinearize I t y
      (saFactor I₁ I₂ * (MvPolynomial.C δ - ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j)) := by
  classical
  let _ := Fintype.ofFinite m
  rcases (A.halfspacePolyhedron b).eq_empty_or_nonempty with hP | ⟨x₀, hx₀⟩
  · exact absurd hy (by rw [hatSA_eq_empty_of_halfspacePolyhedron_empty htI A b hP]; simp)
  · obtain ⟨u, hu, hAu, hub⟩ := (Matrix.farkas_affine
      ⟨x₀, Matrix.mem_halfspacePolyhedron_iff.mp hx₀⟩ c δ).mp fun x hx ↦
      hc x (Matrix.mem_halfspacePolyhedron_iff.mpr hx)
    rw [affine_poly_comb A b u c δ hAu, mul_add, saLinearize_add, MvPolynomial.C_eq_smul_one,
      mul_smul_comm, mul_one, saLinearize_smul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hub)
        (saLinearize_saFactor_nonneg htI h01 hy hI₁ hI₂ hdisj hcard))
      (saLinearize_saFactor_mul_sum_nonneg htI hy hu hI₁ hI₂ hdisj hcard)
/-- The strengthened level-`t` Sherali–Adams polyhedron `tildeSA I t A b`. -/
def tildeSA (I : Finset ι) (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) : Set (SAIndex ι I t → ℝ) :=
  {y ∈ hatSA I t A b | ∀ s : SAIndex ι I t, y s = y s.dedupSAIndex}
@[grind =] lemma mem_tildeSA_iff {I : Finset ι} {t : ℕ} {A : Matrix m ι ℝ} {b : m → ℝ}
    {y : SAIndex ι I t → ℝ} :
    y ∈ tildeSA I t A b ↔ y ∈ hatSA I t A b ∧ ∀ s : SAIndex ι I t, y s = y s.dedupSAIndex := by
      exact Iff.rfl
theorem tildeSA_subset_hatSA (I : Finset ι) (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) :
    tildeSA I t A b ⊆ hatSA I t A b := fun _ hy ↦ hy.1
/-- Every `tildeSA I t A b` is convex. -/
theorem convex_tildeSA (I : Finset ι) (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) :
    Convex ℝ (tildeSA I t A b) := fun y₁ hy₁ y₂ hy₂ a b₀ ha hb₀ hab ↦
  ⟨convex_hatSA I t A b hy₁.1 hy₂.1 ha hb₀ hab, fun s ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy₁.2 s, hy₂.2 s]⟩
/-- Every `tildeSA I t A b` is closed. -/
theorem isClosed_tildeSA (I : Finset ι) (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) :
    IsClosed (tildeSA I t A b) := by
  have heq : tildeSA I t A b =
      hatSA I t A b ∩ ⋂ s : SAIndex ι I t, {y | y s = y s.dedupSAIndex} := by
    ext y; simp [mem_tildeSA_iff]
  rw [heq]; exact (isClosed_hatSA I t A b).inter (isClosed_iInter fun s ↦
    isClosed_eq (continuous_apply s) (continuous_apply s.dedupSAIndex))
private lemma saLinearize_sum_C_mul_X {I : Finset ι} {t : ℕ} (ht : 1 ≤ t)
    (y : SAIndex ι I t → ℝ) (c : ι → ℝ) :
    ∑ j : ι, saLinearize I t y (MvPolynomial.C (c j) * MvPolynomial.X j) = c ⬝ᵥ projSA I ht y := by
  simp only [dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.C_mul', saLinearize_smul, saLinearize_X I ht, projSA_apply]
/-- The level-`t` Sherali–Adams relaxation `SA_t(P)` in `ι → ℝ`. -/
def saSet (I : Finset ι) (t : ℕ) (ht : 1 ≤ t) (A : Matrix m ι ℝ) (b : m → ℝ) : Set (ι → ℝ) :=
  {x | ∃ y ∈ tildeSA I t A b, projSA I ht y = x}
@[grind =] lemma mem_saSet_iff {I : Finset ι} {t : ℕ} {ht : 1 ≤ t} {A : Matrix m ι ℝ}
    {b : m → ℝ} {x : ι → ℝ} :
    x ∈ saSet I t ht A b ↔ ∃ y ∈ tildeSA I t A b, projSA I ht y = x := by exact Iff.rfl
/-- Every Sherali–Adams relaxation `saSet I t ht A b` is convex. -/
theorem convex_saSet (I : Finset ι) (t : ℕ) (ht : 1 ≤ t) (A : Matrix m ι ℝ) (b : m → ℝ) :
    Convex ℝ (saSet I t ht A b) := by
  rintro x₁ ⟨y₁, hy₁, rfl⟩ x₂ ⟨y₂, hy₂, rfl⟩ a b₀ ha hb₀ hab
  exact ⟨a • y₁ + b₀ • y₂, convex_tildeSA I t A b hy₁ hy₂ ha hb₀ hab, rfl⟩
/-- For `1 ≤ t ≤ I.card`, `saSet I t ht A b` is contained in `A.halfspacePolyhedron b`. -/
theorem saSet_subset_halfspacePolyhedron {I : Finset ι} {t : ℕ} (ht : 1 ≤ t) (htI : t ≤ I.card)
    (A : Matrix m ι ℝ) (b : m → ℝ) : saSet I t ht A b ⊆ A.halfspacePolyhedron b := by
  rintro x ⟨y, hy, rfl⟩; rw [Matrix.mem_halfspacePolyhedron_iff]; intro ℓ
  obtain ⟨T, _, _, hparts, hfact⟩ := saFactor_eq_sum_order (Nat.zero_le t) htI
    (Finset.empty_subset I) (Finset.empty_subset I) (Finset.disjoint_empty_left _) (by simp)
  rw [saFactor_empty] at hfact
  let gℓ := MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j
  have hnn : 0 ≤ saLinearize I t y gℓ := by
    conv_rhs => rw [← one_mul gℓ, hfact, Finset.sum_mul, saLinearize_sum]
    exact Finset.sum_nonneg fun B hB ↦ by
      obtain ⟨hB₁, hB₂, hBdisj, hBcard⟩ := hparts B hB
      exact mem_hatSA_iff.mp hy.1 _ _ hB₁ hB₂ hBdisj hBcard ℓ
  dsimp only [gℓ] at hnn
  rw [saLinearize_sub, saLinearize_C, saLinearize_sum, saLinearize_sum_C_mul_X ht] at hnn
  change (A ℓ) ⬝ᵥ projSA I ht y ≤ b ℓ; linarith
/-- Mixed-integer points satisfying the 0–1 bounds lift via `saExactLift` into `tildeSA I t A b`. -/
theorem saExactLift_mem_tildeSA {I : Finset ι} {t : ℕ} (A : Matrix m ι ℝ) (b : m → ℝ)
    (h01 : ∀ x ∈ A.halfspacePolyhedron b, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    {x : ι → ℝ} (hxP : x ∈ A.halfspacePolyhedron b) (hxI : x ∈ mixedIntPoints (I : Set ι)) :
    saExactLift I t x ∈ tildeSA I t A b := by
  refine mem_tildeSA_iff.mpr ⟨fun I₁ I₂ hI₁ hI₂ hdisj hcard ℓ ↦ ?_,
    fun s ↦ saExactLift_dedupSAIndex_of_binary (binary_of_mixedInt hxI (h01 x hxP)) s⟩
  have hval := saValidPoly_saFactor_mul_affine hI₁ hI₂ hdisj hcard.le (b ℓ) (A ℓ)
  rw [saLinearize_saExactLift x hval, map_mul (MvPolynomial.eval x),
    map_sub (MvPolynomial.eval x), MvPolynomial.eval_C, map_sum (MvPolynomial.eval x)]
  have hsum : (∑ j : ι, MvPolynomial.eval x (MvPolynomial.C (A ℓ j) * MvPolynomial.X j)) =
      A ℓ ⬝ᵥ x := by simp [dotProduct]
  rw [hsum, saFactor_def, map_mul (MvPolynomial.eval x), MvPolynomial.eval_prod,
    MvPolynomial.eval_prod]
  exact mul_nonneg (mul_nonneg
      (Finset.prod_nonneg fun i hi ↦ by simpa using (h01 x hxP i (hI₁ hi)).1)
      (Finset.prod_nonneg fun j hj ↦ by
        simp only [map_sub, map_one, MvPolynomial.eval_X, sub_nonneg]
        exact (h01 x hxP j (hI₂ hj)).2))
    (sub_nonneg.mpr ((Matrix.mem_halfspacePolyhedron_iff.mp hxP) ℓ))
/-- On `[0, 1]^I`, `mixedIntegerHull I (A.halfspacePolyhedron b) ⊆ saSet I t ht A b`. -/
theorem mixedIntegerHull_subset_saSet {I : Finset ι} {t : ℕ} (ht : 1 ≤ t) (A : Matrix m ι ℝ)
    (b : m → ℝ) (h01 : ∀ x ∈ A.halfspacePolyhedron b, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) :
    mixedIntegerHull (I : Set ι) (A.halfspacePolyhedron b) ⊆ saSet I t ht A b := by
  rw [mixedIntegerHull_def]; refine convexHull_min (fun x ⟨hxP, hxI⟩ ↦ ⟨saExactLift I t x,
    saExactLift_mem_tildeSA A b h01 hxP hxI, by ext j; simp [projSA_apply, saExactLift_apply]⟩)
    (convex_saSet I t ht A b)
end SAPolyhedra
section BodurAndRepair
private lemma saFactor_mul_X_eval_saLinearize {ι : Type*} [DecidableEq ι] {I : Finset ι}
    {t : ℕ} (y : SAIndex ι I t → ℝ) (S' : Finset ι) {i : ι} (s : SAIndex ι I t)
    (hs_dedup : s.dedupSAIndex.val = (insert i S').val)
    (hs_cons : s.val = i ::ₘ s.dedupSAIndex.val) :
    saLinearize I t y (saFactor (insert i S') ∅ * MvPolynomial.X i) = y s ∧
      saLinearize I t y (saFactor (insert i S') ∅) = y s.dedupSAIndex := by
  have hmon₂ : saFactor (insert i S') ∅ =
      MvPolynomial.monomial (∑ k ∈ insert i S', Finsupp.single k (1 : ℕ)) 1 := by
    rw [saFactor_def, Finset.prod_empty, mul_one, MvPolynomial.monomial_sum_one]; rfl
  have hmon₁ : saFactor (insert i S') ∅ * MvPolynomial.X i =
      MvPolynomial.monomial ((∑ k ∈ insert i S', Finsupp.single k (1 : ℕ)) +
        Finsupp.single i 1) 1 := by
    rw [hmon₂, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hd₂ : monomialToMultiset (∑ k ∈ insert i S', Finsupp.single k (1 : ℕ)) =
      s.dedupSAIndex.val := by
    rw [monomialToMultiset_eq_toMultiset, Finsupp.toMultiset_sum_single, one_smul, hs_dedup]
  have hd₁ : monomialToMultiset ((∑ k ∈ insert i S', Finsupp.single k (1 : ℕ)) +
      Finsupp.single i 1) = s.val := by
    rw [monomialToMultiset_add, hd₂, monomialToMultiset_single, Multiset.replicate_one, add_comm,
      Multiset.singleton_add, hs_cons]
  have hne₂ : (∑ k ∈ insert i S', Finsupp.single k (1 : ℕ)) ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun f : ι →₀ ℕ ↦ f i) h0
    rw [finsupp_finset_sum_apply, Finsupp.coe_zero, Pi.zero_apply] at h0'
    have hpos : 0 < ∑ k ∈ insert i S', (Finsupp.single k (1 : ℕ)) i :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, Finset.mem_insert_self i S', by simp⟩; omega
  have hne₁ : (∑ k ∈ insert i S', Finsupp.single k (1 : ℕ)) + Finsupp.single i 1 ≠ 0 :=
    fun h0 ↦ by have h0' := congrArg (fun f : ι →₀ ℕ ↦ f i) h0; simp at h0'
  have hp₁ : IsSAIndex I t (monomialToMultiset ((∑ k ∈ insert i S', Finsupp.single k 1) +
      Finsupp.single i 1)) := by rw [hd₁]; exact s.prop
  have hp₂ : IsSAIndex I t (monomialToMultiset (∑ k ∈ insert i S', Finsupp.single k (1 : ℕ))) := by
    rw [hd₂]; exact s.dedupSAIndex.prop
  exact ⟨by rw [hmon₁, saLinearize_monomial, ite_eq_right hne₁, dite_eq_left hp₁, one_mul]
            congr 1; exact SAIndex.ext hd₁,
         by rw [hmon₂, saLinearize_monomial, ite_eq_right hne₂, dite_eq_left hp₂, one_mul]
            congr 1; exact SAIndex.ext hd₂⟩
/-- **Repaired Bodur–Dash–Günlük inequality chain (pure-binary tuples)**: when every coordinate
appearing in `s : SAIndex ι I t` belongs to `I` and `i ∈ I` has multiplicity `2` in `s`, every
`y ∈ hatSA I t A b` satisfies `0 ≤ y s ≤ y [s] ≤ y {i}` and `0 ≤ 1 - y {i} - y [s] + y s`. -/
theorem hatSA_binary_ineq_chain {m ι : Type*} [Finite m] [Fintype ι] [DecidableEq ι]
    {I : Finset ι} {t : ℕ} (ht : 1 ≤ t) (htI : t ≤ I.card) {A : Matrix m ι ℝ} {b : m → ℝ}
    (h01 : ∀ x ∈ A.halfspacePolyhedron b, ∀ j ∈ I, 0 ≤ x j ∧ x j ≤ 1)
    {s : SAIndex ι I t} {i : ι} (hi : i ∈ I) (hcnt : s.val.count i = 2)
    (hbin : ∀ k ∈ s.val, k ∈ I) {y : SAIndex ι I t → ℝ} (hy : y ∈ hatSA I t A b) :
    0 ≤ y s ∧ y s ≤ y s.dedupSAIndex ∧ y s.dedupSAIndex ≤ y (singletonSAIndex ht i) ∧
      0 ≤ 1 - y (singletonSAIndex ht i) - y s.dedupSAIndex + y s := by
  have hcons : s.val = i ::ₘ s.dedupSAIndex.val := val_eq_cons_dedup_of_count_eq_two hcnt
  let S : Finset ι := s.val.toFinset; let S' : Finset ι := S.erase i
  have hiS : i ∈ S := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
  have hSI : S ⊆ I := fun k hk ↦ hbin k (Multiset.mem_toFinset.mp hk)
  have hS'I : S' ⊆ I := (Finset.erase_subset i S).trans hSI
  have hiS' : i ∉ S' := Finset.notMem_erase i S
  have hS_ins : insert i S' = S := Finset.insert_erase hiS
  have hs_dedup : s.dedupSAIndex.val = (insert i S').val := by
    rw [hS_ins, SAIndex.dedupSAIndex_val]; rfl
  have hS_card : S.card ≤ t := by
    have : s.val.card = 1 + S.card := by
      rw [hcons, Multiset.card_cons, hs_dedup, hS_ins]; change S.card + 1 = 1 + S.card; omega
    have := s.prop.2.1; omega
  have hS'_card : S'.card + 1 ≤ t := by
    rw [← Finset.card_insert_of_notMem hiS', hS_ins]; exact hS_card
  obtain ⟨hys, hy_dedup⟩ := saFactor_mul_X_eval_saLinearize y S' s hs_dedup hcons
  have hvalid₁ : ∀ x ∈ A.halfspacePolyhedron b, (Pi.single i (1 : ℝ)) ⬝ᵥ x ≤ 1 := fun x hxP ↦ by
    simpa using (h01 x hxP i hi).2
  have hineq₁ : 0 ≤ y s := by
    have hlin := saLinearize_nonneg_of_valid_affine htI h01 (c := -Pi.single i (1 : ℝ)) (δ := 0)
      (fun x hxP ↦ by simpa [neg_dotProduct] using (h01 x hxP i hi).1) hSI
      (Finset.empty_subset I) (Finset.disjoint_empty_right S) (by simpa using hS_card) hy
    simp_rw [show (fun j : ι ↦ (-Pi.single i (1 : ℝ) : ι → ℝ) j) = Pi.single i (-1 : ℝ) from by
      ext j; by_cases hji : j = i <;> simp [hji]] at hlin
    rwa [sum_C_single_mul_X (-1) i, neg_one_smul, MvPolynomial.C_0, zero_sub, neg_neg,
      ← hS_ins, hys] at hlin
  have hineq₂ : y s ≤ y s.dedupSAIndex := by
    have hlin := saLinearize_nonneg_of_valid_affine htI h01 hvalid₁ hSI
      (Finset.empty_subset I) (Finset.disjoint_empty_right S) (by simpa using hS_card) hy
    rw [sum_C_single_mul_X 1 i, one_smul, MvPolynomial.C_1, mul_sub, mul_one, saLinearize_sub,
      ← hS_ins, hy_dedup, hys] at hlin; linarith
  have hsum_pow : (1 : MvPolynomial ι ℝ) =
      saFactor S' ∅ + ∑ B ∈ S'.powerset.erase S', saFactor B (S' \ B) := by
    have hid := saFactor_eq_sum_of_disjoint (I₁ := ∅) (I₂ := ∅) (T := S') (by simp)
    simp only [saFactor_empty, Finset.empty_union] at hid
    rw [hid, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self S'), Finset.sdiff_self]
  have hS_fac : saFactor (insert i S') ∅ = MvPolynomial.X i * saFactor S' ∅ := by
    rw [saFactor_def, saFactor_def, Finset.prod_empty, mul_one, mul_one, Finset.prod_insert hiS']
  have hBcard_le {B : Finset ι} (hB : B ∈ S'.powerset.erase S') :
      B ⊆ S' ∧ i ∉ B ∧ i ∉ S' \ B ∧ B.card + 1 + (S' \ B).card ≤ t := by
    have hBsub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hB)
    have := Finset.card_le_card hBsub; rw [Finset.card_sdiff_of_subset hBsub]
    exact ⟨hBsub, fun h ↦ hiS' (hBsub h), fun h ↦ hiS' (Finset.mem_sdiff.mp h).1, by omega⟩
  have hineq₃ : y s.dedupSAIndex ≤ y (singletonSAIndex ht i) := by
    have hpoly : MvPolynomial.X i - saFactor (insert i S') ∅ =
        ∑ B ∈ S'.powerset.erase S', saFactor (insert i B) (S' \ B) := by
      rw [show MvPolynomial.X i - saFactor (insert i S') ∅ = MvPolynomial.X i * (1 - saFactor S' ∅)
          from by rw [hS_fac]; ring,
        show (1 : MvPolynomial ι ℝ) - saFactor S' ∅ = ∑ B ∈ S'.powerset.erase S',
          saFactor B (S' \ B) from by rw [hsum_pow]; ring, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [saFactor_def, saFactor_def, Finset.prod_insert (hBcard_le hB).2.1, mul_assoc]
    have hlin := congrArg (saLinearize I t y) hpoly
    rw [saLinearize_sub, saLinearize_X I ht, hy_dedup, saLinearize_sum] at hlin
    have hnn : 0 ≤ ∑ B ∈ S'.powerset.erase S', saLinearize I t y (saFactor (insert i B) (S' \ B)) :=
      Finset.sum_nonneg fun B hB ↦ by
        obtain ⟨hBsub, hiB, _, hBc⟩ := hBcard_le hB
        exact saLinearize_saFactor_nonneg htI h01 hy
          (Finset.insert_subset_iff.mpr ⟨hi, hBsub.trans hS'I⟩) (Finset.sdiff_subset.trans hS'I)
          (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_sdiff_of_notMem_left hiS',
            disjoint_sdiff_self_right⟩) (by rw [Finset.card_insert_of_notMem hiB]; omega)
    linarith
  have hineq₄ : 0 ≤ 1 - y (singletonSAIndex ht i) - y s.dedupSAIndex + y s := by
    have hpoly : (1 : MvPolynomial ι ℝ) - MvPolynomial.X i - saFactor (insert i S') ∅ +
          saFactor (insert i S') ∅ * MvPolynomial.X i = saFactor S' {i} * (1 - MvPolynomial.X i) +
            ∑ B ∈ S'.powerset.erase S', saFactor B (insert i (S' \ B)) := by
      have hS'_fac : saFactor S' {i} = (1 - MvPolynomial.X i) * saFactor S' ∅ := by
        rw [saFactor_def, saFactor_def, Finset.prod_empty, mul_one, Finset.prod_singleton, mul_comm]
      have hsum_ins : ∑ B ∈ S'.powerset.erase S', saFactor B (insert i (S' \ B)) =
          (1 - MvPolynomial.X i) * ∑ B ∈ S'.powerset.erase S', saFactor B (S' \ B) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB ↦ ?_
        rw [saFactor_def, saFactor_def, Finset.prod_insert (hBcard_le hB).2.2.1]; ring
      rw [hS'_fac, hS_fac, hsum_ins, show ∑ B ∈ S'.powerset.erase S', saFactor B (S' \ B) =
        1 - saFactor S' ∅ from by rw [hsum_pow]; ring]; ring
    have hlin := congrArg (saLinearize I t y) hpoly
    rw [saLinearize_add, saLinearize_sub, saLinearize_sub,
      show (1 : MvPolynomial ι ℝ) = MvPolynomial.C 1 from rfl, saLinearize_C, saLinearize_X I ht,
      hy_dedup, hys, saLinearize_add, saLinearize_sum, MvPolynomial.C_1] at hlin
    have hterm₁ := saLinearize_nonneg_of_valid_affine htI h01 hvalid₁ hS'I
      (Finset.singleton_subset_iff.mpr hi) (Finset.disjoint_singleton_right.mpr hiS') hS'_card hy
    rw [sum_C_single_mul_X 1 i, one_smul, MvPolynomial.C_1] at hterm₁
    have hterm₂ : 0 ≤ ∑ B ∈ S'.powerset.erase S',
        saLinearize I t y (saFactor B (insert i (S' \ B))) := Finset.sum_nonneg fun B hB ↦ by
      obtain ⟨hBsub, hiB, hi_sd, hBc⟩ := hBcard_le hB
      exact saLinearize_saFactor_nonneg htI h01 hy (hBsub.trans hS'I)
        (Finset.insert_subset_iff.mpr ⟨hi, Finset.sdiff_subset.trans hS'I⟩)
        (Finset.disjoint_insert_right.mpr ⟨hiB, disjoint_sdiff_self_right⟩)
        (by rw [Finset.card_insert_of_notMem hi_sd]; omega)
    linarith
  exact ⟨hineq₁, hineq₂, hineq₃, hineq₄⟩
section StripsAndHalfspaces
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {t : ℕ}
/-- The Sherali–Adams split strip `L_s = {y | 0 ≤ y [s] - y s ≤ 1}` in `SAIndex ι I t → ℝ`. -/
def saStrip (s : SAIndex ι I t) : Set (SAIndex ι I t → ℝ) :=
  {y | 0 ≤ y s.dedupSAIndex - y s ∧ y s.dedupSAIndex - y s ≤ 1}
@[grind =] lemma mem_saStrip_iff {s : SAIndex ι I t} {y : SAIndex ι I t → ℝ} :
    y ∈ saStrip s ↔ 0 ≤ y s.dedupSAIndex - y s ∧ y s.dedupSAIndex - y s ≤ 1 := by exact Iff.rfl
private def saDiffCLM (s : SAIndex ι I t) : StrongDual ℝ (SAIndex ι I t → ℝ) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) s.dedupSAIndex -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) s
private lemma saDiffCLM_apply (s : SAIndex ι I t) (y : SAIndex ι I t → ℝ) :
    saDiffCLM s y = y s.dedupSAIndex - y s := rfl
private lemma saDiffCLM_ne_zero {s : SAIndex ι I t} (hs : s.HasRepeat) : saDiffCLM s ≠ 0 := by
  classical
  intro h0; have hval := DFunLike.congr_fun h0 (Pi.single s (1 : ℝ))
  simp [saDiffCLM_apply, Pi.single_eq_of_ne' (SAIndex.hasRepeat_iff.mp hs).symm] at hval
private lemma saStrip_eq_inter (s : SAIndex ι I t) :
    saStrip s = negSupportingHalfspace (saDiffCLM s) 0 ∩ (saDiffCLM s).supportingHalfspace 1 := by
  ext y; simp [mem_saStrip_iff, mem_negSupportingHalfspace_iff, saDiffCLM_apply]
theorem convex_saStrip (s : SAIndex ι I t) : Convex ℝ (saStrip s) := by
  rw [saStrip_eq_inter]
  exact (convex_negSupportingHalfspace _ _).inter ((saDiffCLM s).convex_supportingHalfspace _)
theorem isClosed_saStrip (s : SAIndex ι I t) : IsClosed (saStrip s) := by
  rw [saStrip_eq_inter]
  exact (isClosed_negSupportingHalfspace _ _).inter ((saDiffCLM s).isClosed_supportingHalfspace _)
/-- When `s.HasRepeat`, `interior (saStrip s) = {y | 0 < y [s] - y s ∧ y [s] - y s < 1}`. -/
theorem interior_saStrip {s : SAIndex ι I t} (hs : s.HasRepeat) :
    interior (saStrip s) = {y | 0 < y s.dedupSAIndex - y s ∧ y s.dedupSAIndex - y s < 1} := by
  have hne := saDiffCLM_ne_zero hs
  rw [saStrip_eq_inter, interior_inter, interior_negSupportingHalfspace hne 0,
    ContinuousLinearMap.interior_supportingHalfspace hne 1]
  ext y; simp only [mem_inter_iff, mem_ofPred_eq, saDiffCLM_apply]
private lemma saExactLift_diff_eq_zero {x : ι → ℝ} (hxI : x ∈ mixedIntPoints (I : Set ι))
    (hx01 : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) (s : SAIndex ι I t) :
    saExactLift I t x s.dedupSAIndex - saExactLift I t x s = 0 := by
  rw [← saExactLift_dedupSAIndex_of_binary (binary_of_mixedInt hxI hx01) s, sub_self]
/-- For `x ∈ mixedIntPoints I` with `x i ∈ [0, 1]` on `I`, `saExactLift I t x` avoids
`interior (saStrip s)` whenever `s.HasRepeat`. -/
theorem saExactLift_notMem_interior_saStrip {s : SAIndex ι I t} (hs : s.HasRepeat) {x : ι → ℝ}
    (hxI : x ∈ mixedIntPoints (I : Set ι)) (hx01 : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) :
    saExactLift I t x ∉ interior (saStrip s) := by
  rw [interior_saStrip hs, mem_ofPred_eq, saExactLift_diff_eq_zero hxI hx01]
  exact fun ⟨h0, _⟩ ↦ lt_irrefl 0 h0
/-- The family of Sherali–Adams split strips `{saStrip s | s.HasRepeat}`. -/
def saStripFamily (I : Finset ι) (t : ℕ) : Set (Set (SAIndex ι I t → ℝ)) :=
  {L | ∃ s : SAIndex ι I t, s.HasRepeat ∧ L = saStrip s}
@[grind =] lemma mem_saStripFamily_iff {L : Set (SAIndex ι I t → ℝ)} :
    L ∈ saStripFamily I t ↔ ∃ s : SAIndex ι I t, s.HasRepeat ∧ L = saStrip s := by exact Iff.rfl
/-- **Repaired strengthening lemma (pure-binary)**: if `s.HasRepeat` and `∀ k ∈ s.val, k ∈ I`,
`lReduction (saStrip s) (hatSA I t A b) = {y ∈ hatSA I t A b | y s = y s.dedupSAIndex}`. -/
theorem lReduction_saStrip_eq_of_binary {m : Type*} [Finite m] [Fintype ι]
    (ht : 1 ≤ t) (htI : t ≤ I.card) {A : Matrix m ι ℝ} {b : m → ℝ}
    (h01 : ∀ x ∈ A.halfspacePolyhedron b, ∀ j ∈ I, 0 ≤ x j ∧ x j ≤ 1)
    {s : SAIndex ι I t} (hs : s.HasRepeat) (hbin : ∀ k ∈ s.val, k ∈ I) :
    lReduction (saStrip s) (hatSA I t A b) = {y ∈ hatSA I t A b | y s = y s.dedupSAIndex} := by
  obtain ⟨i, hi, hcnt⟩ := hasRepeat_iff_exists_count_eq_two.mp hs
  have hsdiff : hatSA I t A b \ interior (saStrip s) =
      {y ∈ hatSA I t A b | y s = y s.dedupSAIndex} := by
    ext y; rw [interior_saStrip hs, mem_sdiff, mem_ofPred_eq, mem_ofPred_eq, not_and_or, not_lt,
      not_lt]; refine ⟨fun ⟨hy, h⟩ ↦ ?_, fun ⟨hy, heq⟩ ↦ ⟨hy, Or.inl (by linarith)⟩⟩
    obtain ⟨h0, hle2, hle3, h4⟩ := hatSA_binary_ineq_chain ht htI h01 hi hcnt hbin hy
    rcases h with hle | hge <;> [exact ⟨hy, by linarith⟩; linarith]
  have hconv : Convex ℝ {y ∈ hatSA I t A b | y s = y s.dedupSAIndex} := fun y₁ hy₁ y₂ hy₂ a b₀ ha
      hb₀ hab ↦ ⟨convex_hatSA I t A b hy₁.1 hy₂.1 ha hb₀ hab, by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy₁.2, hy₂.2]⟩
  rw [lReduction_def, hsdiff, hconv.convexHull_eq]
/-- **Pure-binary / level-1 L-closure characterization**: when `I = Finset.univ` or `t = 1`,
`lClosure (saStripFamily I t) (hatSA I t A b) = tildeSA I t A b`. -/
theorem lClosure_saStripFamily_eq_of_pureBinary {m : Type*} [Finite m] [Fintype ι]
    (ht : 1 ≤ t) (htI : t ≤ I.card) (A : Matrix m ι ℝ) (b : m → ℝ)
    (h01 : ∀ x ∈ A.halfspacePolyhedron b, ∀ j ∈ I, 0 ≤ x j ∧ x j ≤ 1)
    (hcase : I = Finset.univ ∨ t = 1) :
    lClosure (saStripFamily I t) (hatSA I t A b) = tildeSA I t A b := by
  have hbin_all : ∀ s : SAIndex ι I t, s.HasRepeat → ∀ k ∈ s.val, k ∈ I := fun s hs k hk ↦ by
    rcases hcase with rfl | rfl; · exact Finset.mem_univ k
    obtain ⟨i, hi, hcnt⟩ := hasRepeat_iff_exists_count_eq_two.mp hs
    have hle_sum : Multiset.replicate 2 i ≤ s.val := Multiset.le_iff_count.mpr fun a ↦ by
      rw [Multiset.count_replicate]; split_ifs with ha <;> [exact ha ▸ hcnt.ge; exact Nat.zero_le _]
    rw [← Multiset.eq_of_le_of_card_le hle_sum (by simpa using s.prop.2.1),
      Multiset.mem_replicate] at hk; exact hk.2 ▸ hi
  ext y; rw [mem_lClosure_iff, mem_tildeSA_iff]
  refine and_congr_right fun hy ↦ ⟨fun h s ↦ ?_, fun h L ⟨s, hs, hL⟩ ↦ ?_⟩
  · by_cases hrep : s.HasRepeat
    · have hyL := h (saStrip s) (mem_saStripFamily_iff.mpr ⟨s, hrep, rfl⟩)
      rw [lReduction_saStrip_eq_of_binary ht htI h01 hrep (hbin_all s hrep)] at hyL; exact hyL.2
    · rw [SAIndex.hasRepeat_iff, not_not] at hrep; rw [hrep]
  · rw [hL, lReduction_saStrip_eq_of_binary ht htI h01 hs (hbin_all s hs)]; exact ⟨hy, h s⟩
/-- The positive halfspace `{y | 0 ≤ y [s] - y s}` in the mixed 0–1 halfspace-pair repair. -/
def saHalfspacePos (s : SAIndex ι I t) : Set (SAIndex ι I t → ℝ) := {y | 0 ≤ y s.dedupSAIndex - y s}
@[simp, grind =] lemma mem_saHalfspacePos_iff {s : SAIndex ι I t} {y : SAIndex ι I t → ℝ} :
    y ∈ saHalfspacePos s ↔ 0 ≤ y s.dedupSAIndex - y s := by exact Iff.rfl
private lemma saHalfspacePos_eq (s : SAIndex ι I t) :
    saHalfspacePos s = negSupportingHalfspace (saDiffCLM s) 0 := by
  ext y; simp [mem_negSupportingHalfspace_iff, saDiffCLM_apply]
theorem convex_saHalfspacePos (s : SAIndex ι I t) : Convex ℝ (saHalfspacePos s) := by
  rw [saHalfspacePos_eq]; exact convex_negSupportingHalfspace (saDiffCLM s) 0
theorem isClosed_saHalfspacePos (s : SAIndex ι I t) : IsClosed (saHalfspacePos s) := by
  rw [saHalfspacePos_eq]; exact isClosed_negSupportingHalfspace (saDiffCLM s) 0
theorem interior_saHalfspacePos {s : SAIndex ι I t} (hs : s.HasRepeat) :
    interior (saHalfspacePos s) = {y | 0 < y s.dedupSAIndex - y s} := by
  rw [saHalfspacePos_eq, interior_negSupportingHalfspace (saDiffCLM_ne_zero hs) 0]
  ext y; simp [saDiffCLM_apply]
/-- Mixed 0–1 lift freedom for `saHalfspacePos s`. -/
theorem saExactLift_notMem_interior_saHalfspacePos {s : SAIndex ι I t} (hs : s.HasRepeat)
    {x : ι → ℝ} (hxI : x ∈ mixedIntPoints (I : Set ι)) (hx01 : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) :
    saExactLift I t x ∉ interior (saHalfspacePos s) := by
  rw [interior_saHalfspacePos hs, mem_ofPred_eq, saExactLift_diff_eq_zero hxI hx01]
  exact lt_irrefl 0
/-- For convex `K` and `s.HasRepeat`, `lReduction (saHalfspacePos s) K = {y ∈ K | y [s] ≤ y s}`. -/
theorem lReduction_saHalfspacePos {s : SAIndex ι I t} (hs : s.HasRepeat)
    {K : Set (SAIndex ι I t → ℝ)} (hK : Convex ℝ K) :
    lReduction (saHalfspacePos s) K = {y ∈ K | y s.dedupSAIndex ≤ y s} := by
  rw [saHalfspacePos_eq, lReduction_negSupportingHalfspace (saDiffCLM_ne_zero hs) 0 hK]
  ext y; simp [ContinuousLinearMap.mem_supportingHalfspace_iff, saDiffCLM_apply]
/-- The negative halfspace `{y | y [s] - y s ≤ 0}` in the mixed 0–1 halfspace-pair repair. -/
def saHalfspaceNeg (s : SAIndex ι I t) : Set (SAIndex ι I t → ℝ) := {y | y s.dedupSAIndex - y s ≤ 0}
@[simp, grind =] lemma mem_saHalfspaceNeg_iff {s : SAIndex ι I t} {y : SAIndex ι I t → ℝ} :
    y ∈ saHalfspaceNeg s ↔ y s.dedupSAIndex - y s ≤ 0 := by exact Iff.rfl
private lemma saHalfspaceNeg_eq (s : SAIndex ι I t) :
    saHalfspaceNeg s = (saDiffCLM s).supportingHalfspace 0 := by
  ext y; simp [ContinuousLinearMap.mem_supportingHalfspace_iff, saDiffCLM_apply]
theorem convex_saHalfspaceNeg (s : SAIndex ι I t) : Convex ℝ (saHalfspaceNeg s) := by
  rw [saHalfspaceNeg_eq]; exact (saDiffCLM s).convex_supportingHalfspace 0
theorem isClosed_saHalfspaceNeg (s : SAIndex ι I t) : IsClosed (saHalfspaceNeg s) := by
  rw [saHalfspaceNeg_eq]; exact (saDiffCLM s).isClosed_supportingHalfspace 0
theorem interior_saHalfspaceNeg {s : SAIndex ι I t} (hs : s.HasRepeat) :
    interior (saHalfspaceNeg s) = {y | y s.dedupSAIndex - y s < 0} := by
  rw [saHalfspaceNeg_eq, ContinuousLinearMap.interior_supportingHalfspace (saDiffCLM_ne_zero hs) 0]
  ext y; simp [saDiffCLM_apply]
/-- Mixed 0–1 lift freedom for `saHalfspaceNeg s`. -/
theorem saExactLift_notMem_interior_saHalfspaceNeg {s : SAIndex ι I t} (hs : s.HasRepeat)
    {x : ι → ℝ} (hxI : x ∈ mixedIntPoints (I : Set ι)) (hx01 : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) :
    saExactLift I t x ∉ interior (saHalfspaceNeg s) := by
  rw [interior_saHalfspaceNeg hs, mem_ofPred_eq, saExactLift_diff_eq_zero hxI hx01]
  exact lt_irrefl 0
/-- For convex `K` and `s.HasRepeat`, `lReduction (saHalfspaceNeg s) K = {y ∈ K | y s ≤ y [s]}`. -/
theorem lReduction_saHalfspaceNeg {s : SAIndex ι I t} (hs : s.HasRepeat)
    {K : Set (SAIndex ι I t → ℝ)} (hK : Convex ℝ K) :
    lReduction (saHalfspaceNeg s) K = {y ∈ K | y s ≤ y s.dedupSAIndex} := by
  have hneg : saHalfspaceNeg s = negSupportingHalfspace (-saDiffCLM s) 0 := by
    ext y; simp [mem_saHalfspaceNeg_iff, mem_negSupportingHalfspace_iff, saDiffCLM_apply]
  rw [hneg, lReduction_negSupportingHalfspace (neg_ne_zero.mpr (saDiffCLM_ne_zero hs)) 0 hK]
  ext y; simp [ContinuousLinearMap.mem_supportingHalfspace_iff, saDiffCLM_apply]
/-- The halfspace-pair family `{saHalfspacePos s, saHalfspaceNeg s | s.HasRepeat}`. -/
def saHalfspaceFamily (I : Finset ι) (t : ℕ) : Set (Set (SAIndex ι I t → ℝ)) :=
  {L | ∃ s : SAIndex ι I t, s.HasRepeat ∧ (L = saHalfspacePos s ∨ L = saHalfspaceNeg s)}
@[grind =] lemma mem_saHalfspaceFamily_iff {L : Set (SAIndex ι I t → ℝ)} :
    L ∈ saHalfspaceFamily I t ↔
      ∃ s : SAIndex ι I t, s.HasRepeat ∧ (L = saHalfspacePos s ∨ L = saHalfspaceNeg s) := by
        exact Iff.rfl
/-- **Unconditional mixed 0–1 L-closure repair**: for all `I, t, A, b`,
`lClosure (saHalfspaceFamily I t) (hatSA I t A b) = tildeSA I t A b`. -/
theorem tildeSA_eq_lClosure_saHalfspaceFamily {m : Type*} [Fintype ι] (I : Finset ι) (t : ℕ)
    (A : Matrix m ι ℝ) (b : m → ℝ) :
    lClosure (saHalfspaceFamily I t) (hatSA I t A b) = tildeSA I t A b := by
  have hconv := convex_hatSA I t A b; ext y; rw [mem_lClosure_iff, mem_tildeSA_iff]
  refine and_congr_right fun hy ↦ ⟨fun h s ↦ ?_, fun h L ⟨s, hs, hL⟩ ↦ ?_⟩
  · by_cases hrep : s.HasRepeat
    · have hp := h (saHalfspacePos s) ⟨s, hrep, Or.inl rfl⟩
      have hn := h (saHalfspaceNeg s) ⟨s, hrep, Or.inr rfl⟩
      rw [lReduction_saHalfspacePos hrep hconv] at hp
      rw [lReduction_saHalfspaceNeg hrep hconv] at hn; exact le_antisymm hn.2 hp.2
    · rw [SAIndex.hasRepeat_iff, not_not] at hrep; rw [hrep]
  · rcases hL with rfl | rfl
    · rw [lReduction_saHalfspacePos hs hconv]; exact ⟨hy, (h s).ge⟩
    · rw [lReduction_saHalfspaceNeg hs hconv]; exact ⟨hy, (h s).le⟩
end StripsAndHalfspaces
/-- **Mixed 0–1 Counterexample**: on `ι = Fin 3`, `I = {0, 1}`, `t = 2`, `[0, 1]^3`, and
`s = {0, 0, 2}`, `yHat` (`yHat s = 2`, `0` elsewhere) lies in `hatSA I 2 A b` yet violates
`yHat s ≤ yHat [s]`, lies in `lReduction (saStrip s) (hatSA I 2 A b)` with `yHat s ≠ yHat [s]`,
and lies in `lClosure (saStripFamily I 2) (hatSA I 2 A b) \ tildeSA I 2 A b`. -/
theorem mixed_sheraliAdams_bodur_counterexample :
    ∃ (I : Finset (Fin 3)) (A : Matrix (Fin 6) (Fin 3) ℝ) (b : Fin 6 → ℝ)
      (s : SAIndex (Fin 3) I 2) (yHat : SAIndex (Fin 3) I 2 → ℝ),
      I = {0, 1} ∧ A.halfspacePolyhedron b = Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) ∧
      s.val = (0 : Fin 3) ::ₘ (0 : Fin 3) ::ₘ ({2} : Multiset (Fin 3)) ∧ s.HasRepeat ∧
      yHat ∈ hatSA I 2 A b ∧ ¬ (yHat s ≤ yHat s.dedupSAIndex) ∧
      (yHat ∈ lReduction (saStrip s) (hatSA I 2 A b) ∧ yHat s ≠ yHat s.dedupSAIndex) ∧
      (yHat ∈ lClosure (saStripFamily I 2) (hatSA I 2 A b) ∧ yHat ∉ tildeSA I 2 A b) := by
  let I : Finset (Fin 3) := {0, 1}
  let rows : Fin 6 → Fin 3 → ℝ
    | 0 => ![-1, 0, 0] | 1 => ![1, 0, 0] | 2 => ![0, -1, 0]
    | 3 => ![0, 1, 0]  | 4 => ![0, 0, -1] | 5 => ![0, 0, 1]
  let A : Matrix (Fin 6) (Fin 3) ℝ := Matrix.of rows; let b : Fin 6 → ℝ := ![0, 1, 0, 1, 0, 1]
  let sval : Multiset (Fin 3) := (0 : Fin 3) ::ₘ (0 : Fin 3) ::ₘ ({2} : Multiset (Fin 3))
  let s : SAIndex (Fin 3) I 2 := ⟨sval, by decide⟩
  have hs_rep : s.HasRepeat :=
    hasRepeat_iff_exists_count_eq_two.mpr ⟨0, by decide, by dsimp [s, sval]; decide⟩
  let yHat : SAIndex (Fin 3) I 2 → ℝ := fun s' ↦ if s' = s then 2 else 0
  have hP : A.halfspacePolyhedron b = Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; rw [Matrix.mem_halfspacePolyhedron_iff, mem_univ_pi]; constructor
    · intro hx j; have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
      simp [A, rows, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5
      fin_cases j <;> dsimp <;> exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
    · intro hx r; have h0 := Set.mem_Icc.mp (hx 0); have h1 := Set.mem_Icc.mp (hx 1)
      have h2 := Set.mem_Icc.mp (hx 2)
      fin_cases r <;> simp [A, rows, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  have hyHat_mem : yHat ∈ hatSA I 2 A b := fun I₁ I₂ hI₁ hI₂ hdisj _ ℓ ↦ by
    let g : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j
    have hcoeff0 : 0 ≤ (saFactor I₁ I₂ * g).coeff 0 := by
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, MvPolynomial.eval_mul,
        saFactor_def, MvPolynomial.eval_mul, MvPolynomial.eval_prod, MvPolynomial.eval_prod]
      refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by simp)
        (Finset.prod_nonneg fun _ _ ↦ by simp)) ?_
      simp only [g, map_sub, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]; fin_cases ℓ <;> norm_num [b]
    let d₀ : Fin 3 →₀ ℕ := sval.toFinsupp
    have hd₀_multi : monomialToMultiset d₀ = sval := by
      rw [monomialToMultiset_eq_toMultiset, Multiset.toFinsupp_toMultiset]
    have hcoeff_d₀ : (saFactor I₁ I₂ * g).coeff d₀ = 0 := by
      refine MvPolynomial.notMem_support_iff.mp fun hd₀ ↦ ?_
      obtain ⟨e₁, he₁, e₂, he₂, heq⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd₀)
      obtain ⟨he₁_supp, he₁_le, _⟩ := support_saFactor_bounds hdisj he₁
      have he₁_2 : e₁ 2 = 0 := Finsupp.notMem_support_iff.mp fun h ↦ by
        rcases Finset.mem_union.mp (he₁_supp h) with h1 | h2 <;>
          [exact absurd (hI₁ h1) (by decide); exact absurd (hI₂ h2) (by decide)]
      have h0_eq : e₁ 0 + e₂ 0 = 2 := by
        simpa [d₀, sval] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq
      have h2_eq : e₁ 2 + e₂ 2 = 1 := by
        simpa [d₀, sval] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq
      have hg_form : ∃ k : Fin 3, g = MvPolynomial.X k ∨ g = 1 - MvPolynomial.X k := by
        fin_cases ℓ <;> [refine ⟨0, ?_⟩; refine ⟨0, ?_⟩; refine ⟨1, ?_⟩; refine ⟨1, ?_⟩;
          refine ⟨2, ?_⟩; refine ⟨2, ?_⟩] <;> simp [g, A, rows, b, Fin.sum_univ_three]
      obtain ⟨k, hgk | hgk⟩ := hg_form
      · rw [hgk, MvPolynomial.support_X, Finset.mem_singleton] at he₂; subst he₂
        fin_cases k <;> [simp [he₁_2] at h2_eq; simp [he₁_2] at h2_eq;
          (have := he₁_le 0; simp at h0_eq; omega)]
      · rw [hgk, sub_eq_add_neg, show -(MvPolynomial.X k : MvPolynomial (Fin 3) ℝ) =
          MvPolynomial.C (-1 : ℝ) * MvPolynomial.X k by simp] at he₂
        rcases Finset.mem_union.mp (MvPolynomial.support_add he₂) with h1 | hX
        · obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
          simp [he₁_2] at h2_eq
        · rw [MvPolynomial.C_mul_X_eq_monomial] at hX
          obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hX)
          fin_cases k <;> [simp [he₁_2] at h2_eq; simp [he₁_2] at h2_eq;
            (have := he₁_le 0; simp at h0_eq; omega)]
    have hsum0 : (∑ d ∈ (saFactor I₁ I₂ * g).support,
        if h : IsSAIndex I 2 (monomialToMultiset d) then
          (saFactor I₁ I₂ * g).coeff d * yHat ⟨monomialToMultiset d, h⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun d _ ↦ by
        split_ifs with h
        · by_cases hd : d = d₀; · subst hd; simp [hcoeff_d₀]
          have hne : (⟨monomialToMultiset d, h⟩ : SAIndex (Fin 3) I 2) ≠ s := fun heq ↦
            hd (monomialToMultiset_injective (hd₀_multi.symm ▸ congrArg SAIndex.val heq))
          simp [yHat, hne]
        · rfl
    rw [saLinearize_def, MvPolynomial.sum_def, hsum0, add_zero]; exact hcoeff0
  have hyHat_s : yHat s = 2 := ite_eq_left rfl
  have hyHat_dedup : yHat s.dedupSAIndex = 0 := ite_eq_right hs_rep
  have hyHat_notMem_int : ∀ s' : SAIndex (Fin 3) I 2, s'.HasRepeat →
      yHat ∉ interior (saStrip s') := fun s' hs' hmem ↦ by
    rw [interior_saStrip hs', mem_ofPred_eq] at hmem
    have hnd : s'.dedupSAIndex ≠ s := fun heq ↦ not_hasRepeat_dedupSAIndex s' (heq ▸ hs_rep)
    have hd0 : yHat s'.dedupSAIndex = 0 := ite_eq_right hnd
    have hs'_nn : 0 ≤ yHat s' := by dsimp only [yHat]; split_ifs <;> norm_num
    linarith [hmem.1]
  exact ⟨I, A, b, s, yHat, rfl, hP, rfl, hs_rep, hyHat_mem,
    by rw [hyHat_s, hyHat_dedup]; norm_num,
    ⟨sdiff_interior_subset_lReduction (saStrip s) (hatSA I 2 A b)
        ⟨hyHat_mem, hyHat_notMem_int s hs_rep⟩, by rw [hyHat_s, hyHat_dedup]; norm_num⟩,
    mem_lClosure_iff.mpr ⟨hyHat_mem, fun L ⟨s', hs', hL⟩ ↦
      hL ▸ sdiff_interior_subset_lReduction (saStrip s') (hatSA I 2 A b)
        ⟨hyHat_mem, hyHat_notMem_int s' hs'⟩⟩, fun hmem ↦ by
      have heq := (mem_tildeSA_iff.mp hmem).2 s; rw [hyHat_s, hyHat_dedup] at heq; norm_num at heq⟩

/-- Matrix extending `A` by the two exposing inequality rows `c` and `-c` for Sherali–Adams. -/
def saFaceMatrix {m ι : Type*} (A : Matrix m ι ℝ) (c : ι → ℝ) : Matrix (m ⊕ Bool) ι ℝ :=
  Matrix.of (Sum.elim A fun flag ↦ if flag then c else -c)
@[grind =] lemma saFaceMatrix_apply {m ι : Type*} (A : Matrix m ι ℝ) (c : ι → ℝ)
    (r : m ⊕ Bool) (j : ι) :
    saFaceMatrix A c r j = Sum.elim A (fun flag ↦ if flag then c else -c) r j := by rfl
/-- Right-hand side extending `b` by the two exposing bounds `δ` and `-δ` for Sherali–Adams. -/
def saFaceRhs {m : Type*} (b : m → ℝ) (δ : ℝ) : m ⊕ Bool → ℝ :=
  Sum.elim b fun flag ↦ if flag then δ else -δ
@[grind =] lemma saFaceRhs_apply {m : Type*} (b : m → ℝ) (δ : ℝ) (r : m ⊕ Bool) :
    saFaceRhs b δ r = Sum.elim b (fun flag ↦ if flag then δ else -δ) r := by rfl

/-- `(saFaceMatrix A c).halfspacePolyhedron (saFaceRhs b δ)` equals
`A.halfspacePolyhedron b ∩ {x | c ⬝ᵥ x = δ}`. -/
theorem halfspacePolyhedron_saFaceMatrix {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) (b : m → ℝ)
    (c : ι → ℝ) (δ : ℝ) : (saFaceMatrix A c).halfspacePolyhedron (saFaceRhs b δ) =
      A.halfspacePolyhedron b ∩ {x | c ⬝ᵥ x = δ} := by
  ext x; rw [Matrix.mem_halfspacePolyhedron_iff, mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff,
    mem_ofPred_eq]; refine ⟨fun h ↦ ⟨fun i ↦ h (Sum.inl i), ?_⟩, fun ⟨hxP, hxeq⟩ r ↦ ?_⟩
  · have hpos := h (Sum.inr true); have hneg := h (Sum.inr false)
    change c ⬝ᵥ x ≤ δ at hpos; change (-c) ⬝ᵥ x ≤ -δ at hneg; rw [neg_dotProduct] at hneg; linarith
  · rcases r with i | flag; · exact hxP i
    cases flag <;> [exact (by change (-c) ⬝ᵥ x ≤ -δ; rw [neg_dotProduct, hxeq]); exact hxeq.le]

/-- **Unconditional Sherali–Adams hereditary theorem**: for any exposing inequality `c ⬝ᵥ x ≤ δ`
valid on `A.halfspacePolyhedron b` defining `F = A.halfspacePolyhedron b ∩ {x | c ⬝ᵥ x = δ}`,
`saSet I t ht (saFaceMatrix A c) (saFaceRhs b δ) = saSet I t ht A b ∩ F` whenever `1 ≤ t ≤ I.card`
and `0 ≤ x i ≤ 1` on `I`. -/
theorem saSet_convexFace {m ι : Type*} [Finite m] [Fintype ι] [DecidableEq ι]
    {I : Finset ι} {t : ℕ} (ht : 1 ≤ t) (htI : t ≤ I.card) (A : Matrix m ι ℝ) (b : m → ℝ)
    (h01 : ∀ x ∈ A.halfspacePolyhedron b, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    {F : Set (ι → ℝ)} {c : ι → ℝ} {δ : ℝ} (hc : ∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ)
    (hF : F = A.halfspacePolyhedron b ∩ {x | c ⬝ᵥ x = δ}) :
    saSet I t ht (saFaceMatrix A c) (saFaceRhs b δ) = saSet I t ht A b ∩ F := by
  let AF := saFaceMatrix A c; let bF := saFaceRhs b δ
  let G : Finset ι → Finset ι → (SAIndex ι I t → ℝ) → ℝ := fun I₁ I₂ y ↦ saLinearize I t y
    (saFactor I₁ I₂ * (MvPolynomial.C δ - ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j))
  have hneg_g : (MvPolynomial.C (-δ) - ∑ j, MvPolynomial.C ((-c) j) * MvPolynomial.X j :
      MvPolynomial ι ℝ) = -(MvPolynomial.C δ - ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j) := by
    simp only [map_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; ring
  have hhatF_eq : hatSA I t AF bF = hatSA I t A b ∩ {y | ∀ I₁ I₂ : Finset ι,
      I₁ ⊆ I → I₂ ⊆ I → Disjoint I₁ I₂ → I₁.card + I₂.card ≤ t → G I₁ I₂ y = 0} := by
    ext y; rw [mem_hatSA_iff, mem_inter_iff, mem_hatSA_iff, mem_ofPred_eq]; constructor
    · intro hyF
      have hyA : y ∈ hatSA I t A b := fun I₁ I₂ hI₁ hI₂ hdisj hcard ℓ ↦
        hyF I₁ I₂ hI₁ hI₂ hdisj hcard (Sum.inl ℓ)
      refine ⟨hyA, fun I₁ I₂ hI₁ hI₂ hdisj hcard ↦ ?_⟩
      have hge := saLinearize_nonneg_of_valid_affine htI h01 hc hI₁ hI₂ hdisj hcard hyA
      obtain ⟨T, _, _, hparts, hfact⟩ := saFactor_eq_sum_order hcard htI hI₁ hI₂ hdisj rfl
      have hpoly : -(saFactor I₁ I₂ * (MvPolynomial.C δ -
          ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j)) = ∑ B ∈ T.powerset,
            saFactor (I₁ ∪ B) (I₂ ∪ (T \ B)) *
              (MvPolynomial.C (-δ) - ∑ j, MvPolynomial.C ((-c) j) * MvPolynomial.X j) := by
        rw [← Finset.sum_mul, ← hfact, hneg_g]; ring
      have hlin := congrArg (saLinearize I t y) hpoly
      rw [saLinearize_neg, saLinearize_sum] at hlin; change -G I₁ I₂ y = _ at hlin
      have hle : 0 ≤ -G I₁ I₂ y := hlin ▸ Finset.sum_nonneg fun B hB ↦ by
        obtain ⟨hB₁, hB₂, hBdisj, hBcard⟩ := hparts B hB
        exact hyF _ _ hB₁ hB₂ hBdisj hBcard (Sum.inr false)
      linarith
    · rintro ⟨hyA, hG⟩ I₁ I₂ hI₁ hI₂ hdisj hcard (ℓ | flag); · exact hyA I₁ I₂ hI₁ hI₂ hdisj hcard ℓ
      cases flag
      · change 0 ≤ saLinearize I t y (saFactor I₁ I₂ *
          (MvPolynomial.C (-δ) - ∑ j, MvPolynomial.C ((-c) j) * MvPolynomial.X j))
        rw [hneg_g, mul_neg, saLinearize_neg]
        change 0 ≤ -G I₁ I₂ y; rw [hG I₁ I₂ hI₁ hI₂ hdisj hcard.le, neg_zero]
      · exact (hG I₁ I₂ hI₁ hI₂ hdisj hcard.le).ge
  have hface_hat : Set.IsConvexFace (hatSA I t A b) (hatSA I t AF bF) := by
    rw [Set.isConvexFace_iff]; refine ⟨convex_hatSA I t AF bF, hhatF_eq ▸ inter_subset_left, ?_⟩
    rintro y₁ hy₁ y₂ hy₂ z hz ⟨a, b₀, ha, hb₀, hab, hmix⟩; rw [hhatF_eq] at hz ⊢
    refine ⟨hy₁, fun I₁ I₂ hI₁ hI₂ hdisj hcard ↦ ?_⟩
    have hz0 := hz.2 I₁ I₂ hI₁ hI₂ hdisj hcard; rw [← hmix] at hz0
    dsimp only [G] at hz0 ⊢; rw [saLinearize_combo I t hab] at hz0
    nlinarith [saLinearize_nonneg_of_valid_affine htI h01 hc hI₁ hI₂ hdisj hcard hy₁,
      saLinearize_nonneg_of_valid_affine htI h01 hc hI₁ hI₂ hdisj hcard hy₂]
  have htilde_eq : tildeSA I t AF bF = tildeSA I t A b ∩ hatSA I t AF bF := by
    rw [← tildeSA_eq_lClosure_saHalfspaceFamily, ← tildeSA_eq_lClosure_saHalfspaceFamily]
    exact lClosure_convexFace (saHalfspaceFamily I t) (convex_hatSA I t A b) hface_hat
  ext x; rw [mem_saSet_iff, mem_inter_iff, mem_saSet_iff]; constructor
  · rintro ⟨y, hyF, rfl⟩; have hy_both : y ∈ tildeSA I t A b ∩ hatSA I t AF bF := htilde_eq ▸ hyF
    refine ⟨⟨y, hy_both.1, rfl⟩, ?_⟩
    have hxP := saSet_subset_halfspacePolyhedron ht htI A b ⟨y, hy_both.1, rfl⟩
    have hy_hatF := hy_both.2; rw [hhatF_eq] at hy_hatF
    have h00 := hy_hatF.2 ∅ ∅ (Finset.empty_subset I) (Finset.empty_subset I)
      (Finset.disjoint_empty_left _) (by simp); dsimp only [G] at h00
    rw [saFactor_empty, one_mul, saLinearize_sub, saLinearize_C, saLinearize_sum,
      saLinearize_sum_C_mul_X ht] at h00; rw [hF]; refine ⟨hxP, ?_⟩; rw [mem_ofPred_eq]; linarith
  · rintro ⟨⟨y, hyA, rfl⟩, hxF⟩; refine ⟨y, ?_, rfl⟩; rw [htilde_eq]
    refine ⟨hyA, hhatF_eq ▸ ⟨hyA.1, fun I₁ I₂ hI₁ hI₂ hdisj hcard ↦ ?_⟩⟩
    let T := I₁ ∪ I₂; have hT_sub : T ⊆ I := Finset.union_subset hI₁ hI₂
    have hfact := saFactor_eq_sum_of_disjoint (I₁ := ∅) (I₂ := ∅) (T := T) (by simp)
    simp only [saFactor_empty, Finset.empty_union] at hfact
    have hlin := congrArg (saLinearize I t y) (show ∑ B ∈ T.powerset, saFactor B (T \ B) *
        (MvPolynomial.C δ - ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j) =
        MvPolynomial.C δ - ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j from by
      rw [← Finset.sum_mul, ← hfact, one_mul])
    rw [saLinearize_sum, saLinearize_sub, saLinearize_C, saLinearize_sum,
      saLinearize_sum_C_mul_X ht] at hlin; change ∑ B ∈ T.powerset, G B (T \ B) y = _ at hlin
    rw [hF] at hxF; have hxeq : c ⬝ᵥ projSA I ht y = δ := hxF.2
    have hterm_nn : ∀ B ∈ T.powerset, 0 ≤ G B (T \ B) y := fun B hB ↦ by
      have hBsub := Finset.mem_powerset.mp hB; have hBcard : B.card + (T \ B).card ≤ t := by
        rw [Finset.card_sdiff_of_subset hBsub, Nat.add_sub_of_le (Finset.card_le_card hBsub)]
        exact (Finset.card_union_le I₁ I₂).trans hcard
      exact saLinearize_nonneg_of_valid_affine htI h01 hc (hBsub.trans hT_sub)
        (Finset.sdiff_subset.trans hT_sub) disjoint_sdiff_self_right hBcard hyA.1
    have hB0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp (by linarith) I₁
      (Finset.mem_powerset.mpr Finset.subset_union_left)
    rwa [Finset.union_sdiff_cancel_left hdisj] at hB0

/-- Existential Sherali–Adams hereditary theorem: for every convex face `F` of
`A.halfspacePolyhedron b`, there exists a valid `(c, δ)` cutting out `F` such that
`saSet I t ht (saFaceMatrix A c) (saFaceRhs b δ) = saSet I t ht A b ∩ F`. -/
theorem exists_saFaceMatrix_saSet_eq_inter {m ι : Type*} [Finite m] [Fintype ι] [DecidableEq ι]
    {I : Finset ι} {t : ℕ} (ht : 1 ≤ t) (htI : t ≤ I.card) (A : Matrix m ι ℝ) (b : m → ℝ)
    (h01 : ∀ x ∈ A.halfspacePolyhedron b, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    {F : Set (ι → ℝ)} (hF : Set.IsConvexFace (A.halfspacePolyhedron b) F) :
    ∃ (c : ι → ℝ) (δ : ℝ), (∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ) ∧
      F = A.halfspacePolyhedron b ∩ {x | c ⬝ᵥ x = δ} ∧
      saSet I t ht (saFaceMatrix A c) (saFaceRhs b δ) = saSet I t ht A b ∩ F := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact ⟨0, 1, fun _ _ ↦ by simp, by ext x; simp,
      saSet_convexFace ht htI A b h01 (fun _ _ ↦ by simp) (by ext x; simp)⟩
  · obtain ⟨c, δ, hc, hFeq⟩ :=
      exists_exposing_hyperplane_of_isConvexFace_halfspacePolyhedron A b hF hFne
    exact ⟨c, δ, hc, hFeq, saSet_convexFace ht htI A b h01 hc hFeq⟩
end BodurAndRepair

section Witness
private lemma saLinearize_X_mul_X {I : Finset (Fin 2)} {t : ℕ} (y : SAIndex (Fin 2) I t → ℝ)
    (a b : Fin 2) (s : SAIndex (Fin 2) I t) (hs : s.val = a ::ₘ ({b} : Multiset (Fin 2))) :
    saLinearize I t y (MvPolynomial.X a * MvPolynomial.X b) = y s := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
    saLinearize_monomial]
  have hne : Finsupp.single a (1 : ℕ) + Finsupp.single b 1 ≠ 0 := fun h0 ↦ by
    have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f a) h0; simp at this
  have hd : monomialToMultiset (Finsupp.single a (1 : ℕ) + Finsupp.single b 1) = s.val := by
    rw [monomialToMultiset_add, monomialToMultiset_single, monomialToMultiset_single,
      Multiset.replicate_one, Multiset.replicate_one, Multiset.singleton_add, hs]
  have hp : IsSAIndex I t (monomialToMultiset (Finsupp.single a 1 + Finsupp.single b 1)) := by
    rw [hd]; exact s.prop
  rw [ite_eq_right hne, dite_eq_left hp, one_mul]; congr 1; exact SAIndex.ext hd

/-- Concrete polytope witness on `Fin 2 → ℝ` for `saSet` and `saSet_convexFace` on the clipped
unit square `P = {x ∈ [0, 1]^2 | x 0 + x 1 ≤ 3 / 2}` and its 1-face `F = P ∩ {x | x 0 = 1}`. -/
private theorem exists_polytope_saSet_convexFace_witness_fin_two :
    ∃ (A : Matrix (Fin 5) (Fin 2) ℝ) (b : Fin 5 → ℝ) (I : Finset (Fin 2))
      (F : Set (Fin 2 → ℝ)) (c : Fin 2 → ℝ) (δ : ℝ),
      I = Finset.univ ∧ (∀ x ∈ A.halfspacePolyhedron b, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ) ∧
      F = A.halfspacePolyhedron b ∩ {x | c ⬝ᵥ x = δ} ∧
      Set.IsConvexFace (A.halfspacePolyhedron b) F ∧ F.Nonempty ∧ F ≠ A.halfspacePolyhedron b ∧
      (saSet I 1 le_rfl A b).Nonempty ∧ saSet I 1 le_rfl A b ≠ A.halfspacePolyhedron b ∧
      (saSet I 1 le_rfl (saFaceMatrix A c) (saFaceRhs b δ)).Nonempty ∧
      saSet I 1 le_rfl (saFaceMatrix A c) (saFaceRhs b δ) ≠ F ∧
      mixedIntegerHull (I : Set (Fin 2)) (A.halfspacePolyhedron b) ⊆ saSet I 1 le_rfl A b ∧
      saSet I 1 le_rfl (saFaceMatrix A c) (saFaceRhs b δ) = saSet I 1 le_rfl A b ∩ F := by
  let rows : Fin 5 → Fin 2 → ℝ
    | 0 => ![-1, 0] | 1 => ![1, 0] | 2 => ![0, -1] | 3 => ![0, 1] | 4 => ![1, 1]
  let A : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of rows; let b : Fin 5 → ℝ := ![0, 1, 0, 1, 3 / 2]
  let I : Finset (Fin 2) := Finset.univ; let c : Fin 2 → ℝ := ![1, 0]; let δ : ℝ := 1
  let F : Set (Fin 2 → ℝ) := A.halfspacePolyhedron b ∩ {x | c ⬝ᵥ x = δ}
  have hmemP : ∀ x : Fin 2 → ℝ, x ∈ A.halfspacePolyhedron b ↔
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 + x 1 ≤ 3 / 2 := fun x ↦ by
    rw [Matrix.mem_halfspacePolyhedron_iff]; constructor
    · intro h; have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
      simp [A, rows, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3 h4
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hx0, hx1, hy0, hy1, hsum⟩ r
      fin_cases r <;> simp [A, rows, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  have h01 : ∀ x ∈ A.halfspacePolyhedron b, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1 := fun x hx i _ ↦ by
    have h := (hmemP x).mp hx; fin_cases i <;> [exact ⟨h.1, h.2.1⟩; exact ⟨h.2.2.1, h.2.2.2.1⟩]
  have hc : ∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ := fun x hx ↦ by
    simpa [c, δ, dotProduct, Fin.sum_univ_two] using ((hmemP x).mp hx).2.1
  have hF_face : Set.IsConvexFace (A.halfspacePolyhedron b) F := by
    rw [Set.isConvexFace_iff]
    refine ⟨(A.convex_halfspacePolyhedron b).inter ?_, inter_subset_left, ?_⟩
    · intro x hx y hy a b₀ _ _ hab
      simp only [mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hx hy ⊢
      rw [hx, hy]; nlinarith
    · rintro x hxP y hyP z hzF ⟨a, b₀, ha, hb₀, hab, hmix⟩
      have hcz : a * (c ⬝ᵥ x) + b₀ * (c ⬝ᵥ y) = δ := by
        have hz2 : c ⬝ᵥ z = δ := hzF.2; rw [← hz2, ← hmix, dotProduct_add, dotProduct_smul,
          dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact ⟨hxP, by rw [mem_ofPred_eq]; nlinarith [hc x hxP, hc y hyP]⟩
  have h10_P : (![1, 0] : Fin 2 → ℝ) ∈ A.halfspacePolyhedron b := (hmemP _).mpr (by norm_num)
  have h10_F : (![1, 0] : Fin 2 → ℝ) ∈ F := ⟨h10_P, by simp [c, δ, dotProduct, Fin.sum_univ_two]⟩
  have hF_ne_P : F ≠ A.halfspacePolyhedron b := fun heq ↦ by
    have h00_F : (![0, 0] : Fin 2 → ℝ) ∈ F := heq ▸ (hmemP _).mpr (by norm_num)
    simp [F, c, δ, dotProduct, Fin.sum_univ_two] at h00_F
  let p : Fin 2 → ℝ := ![1, 1 / 2]; have hpF : p ∈ F :=
    ⟨(hmemP _).mpr (by norm_num [p]), by simp [p, c, δ, dotProduct, Fin.sum_univ_two]⟩
  have hp_not_sa : p ∉ saSet I 1 le_rfl A b := fun ⟨y, hy, hproj⟩ ↦ by
    have hy0 : y (singletonSAIndex le_rfl 0) = 1 := by
      simpa [projSA_apply, p] using congrFun hproj 0
    have hy1 : y (singletonSAIndex le_rfl 1) = 1 / 2 := by
      simpa [projSA_apply, p] using congrFun hproj 1
    let s₁₁ : SAIndex (Fin 2) I 1 := ⟨(1 : Fin 2) ::ₘ ({1} : Multiset (Fin 2)), by decide⟩
    let s₀₁ : SAIndex (Fin 2) I 1 := ⟨(0 : Fin 2) ::ₘ ({1} : Multiset (Fin 2)), by decide⟩
    let s₀₀ : SAIndex (Fin 2) I 1 := ⟨(0 : Fin 2) ::ₘ ({0} : Multiset (Fin 2)), by decide⟩
    have hd₁₁ : s₁₁.dedupSAIndex = singletonSAIndex le_rfl 1 := SAIndex.ext (by dsimp [s₁₁]; decide)
    have hd₀₀ : s₀₀.dedupSAIndex = singletonSAIndex le_rfl 0 := SAIndex.ext (by dsimp [s₀₀]; decide)
    have hy₁₁ : y s₁₁ = 1 / 2 := by rw [(mem_tildeSA_iff.mp hy).2 s₁₁, hd₁₁, hy1]
    have hy₀₀ : y s₀₀ = 1 := by rw [(mem_tildeSA_iff.mp hy).2 s₀₀, hd₀₀, hy0]
    have hcut1 := mem_hatSA_iff.mp hy.1 {1} ∅ (Finset.subset_univ _) (Finset.empty_subset _)
      (Finset.disjoint_empty_right _) (by simp) 4
    have hcut2 := mem_hatSA_iff.mp hy.1 ∅ {0} (Finset.empty_subset _) (Finset.subset_univ _)
      (Finset.disjoint_empty_left _) (by simp) 4
    have hp1 : saFactor {1} ∅ * (MvPolynomial.C (b 4) -
          ∑ j, MvPolynomial.C (A 4 j) * MvPolynomial.X j) = (3 / 2 : ℝ) • MvPolynomial.X 1 -
          MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 * MvPolynomial.X 1 := by
      simp [saFactor_def, A, rows, b, Fin.sum_univ_two, MvPolynomial.smul_eq_C_mul]; ring
    have hp2 : saFactor ∅ {0} * (MvPolynomial.C (b 4) -
          ∑ j, MvPolynomial.C (A 4 j) * MvPolynomial.X j) =
        MvPolynomial.C (3 / 2) - (5 / 2 : ℝ) • MvPolynomial.X 0 - MvPolynomial.X 1 +
          MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num]
      simp [saFactor_def, A, rows, b, Fin.sum_univ_two, MvPolynomial.smul_eq_C_mul, map_add]; ring
    rw [hp1, saLinearize_sub, saLinearize_sub, saLinearize_smul, saLinearize_X I le_rfl,
      saLinearize_X_mul_X y 0 1 s₀₁ rfl, saLinearize_X_mul_X y 1 1 s₁₁ rfl] at hcut1
    rw [hp2, saLinearize_add, saLinearize_add, saLinearize_sub, saLinearize_sub,
      saLinearize_C, saLinearize_smul, saLinearize_X I le_rfl, saLinearize_X I le_rfl,
      saLinearize_X_mul_X y 0 0 s₀₀ rfl, saLinearize_X_mul_X y 0 1 s₀₁ rfl] at hcut2; linarith
  have hmix_sub := mixedIntegerHull_subset_saSet le_rfl A b h01
  have h10_sa : (![1, 0] : Fin 2 → ℝ) ∈ saSet I 1 le_rfl A b :=
    hmix_sub (inter_mixedIntPoints_subset_mixedIntegerHull _ _ ⟨h10_P, fun i _ ↦ by
      fin_cases i <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]⟩)
  have hhered := saSet_convexFace le_rfl (by decide : 1 ≤ I.card) A b h01 hc rfl
  have h10_saF : (![1, 0] : Fin 2 → ℝ) ∈ saSet I 1 le_rfl (saFaceMatrix A c) (saFaceRhs b δ) := by
    rw [hhered]; exact ⟨h10_sa, h10_F⟩
  have hp_not_saF : p ∉ saSet I 1 le_rfl (saFaceMatrix A c) (saFaceRhs b δ) := fun hp ↦ by
    rw [hhered] at hp; exact hp_not_sa hp.1
  exact ⟨A, b, I, F, c, δ, rfl, h01, hc, rfl, hF_face, ⟨![1, 0], h10_F⟩, hF_ne_P,
    ⟨![1, 0], h10_sa⟩, fun heq ↦ hp_not_sa (heq.symm ▸ hpF.1),
    ⟨![1, 0], h10_saF⟩, fun heq ↦ hp_not_saF (heq.symm ▸ hpF), hmix_sub, hhered⟩
end Witness
end PaperLib.Optimization.CuttingPlanes
