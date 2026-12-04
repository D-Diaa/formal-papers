/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.BipartiteMatchingFdn.NearPerfectMatchingChain
public import PaperLib.Computability.Complexity.BipartiteMatchingFdn.AlternatingDecomposition

import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Complementary-Matching Step Invariants and Explicit Decoder

Proves the cycle-unwinding symmetric-difference step invariant `complementaryPerfectFinset_step`,
constructs `complementaryPerfect` along every edge of `perfectCanonicalPath`, and defines
the explicit transition decoder `decodePerfectPair` with `decodePerfectPair_complementaryPerfect`,
under standard Lean axioms.

## Main definitions

* `complementaryPerfectFinset`, `complementaryPerfect`: complementary matching state along a
  cycle-unwinding transition of `perfectCanonicalPath`.
* `decodePerfectPair`: explicit deterministic decoder recovering `(I', F')` from `(M, M', barM₀)`.

## Main results

* `complementaryPerfectFinset_step`, `isMatchingState_complementaryPerfectFinset`,
  `complementaryPerfect_coe`, `decodePerfectPair_complementaryPerfect`

## References

* M. Jerrum, A. Sinclair, and E. Vigoda, *A polynomial-time approximation algorithm for the
  permanent of a matrix with nonnegative entries*, J. ACM **51** (2004), no. 4, 671–697,
  DOI `10.1145/1008731.1008738`, Section 3.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, American
  Mathematical Society, Providence, RI, 2008, DOI `10.1090/mbk/058`, Section 13.5.
-/

public section

namespace PaperLib.Computability.Complexity.BipartiteMatchingFdn.AlternatingCongestion

open scoped BigOperators Finset
open PaperLib.Computability.Complexity.BipartiteMatchingFdn.NearPerfectMatchingChain
open PaperLib.Computability.Complexity.BipartiteMatchingFdn.AlternatingDecomposition

section ComplementaryEncoding

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

private lemma cycle_pow_injOn' {α : Type*} [Fintype α] [DecidableEq α] {c : Equiv.Perm α}
    (hc : c.IsCycle) {u₀ : α} (hu₀ : u₀ ∈ c.support) :
    Set.InjOn (fun i : ℕ => (c ^ i) u₀) (Finset.range c.support.card) := by
  intro i hi j hj hij; rw [Finset.mem_coe, Finset.mem_range] at hi hj
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi hij.symm (le_of_not_ge hle)).symm
  have hdiff : (c ^ (j - i)) u₀ = u₀ := by
    have hmul : (c ^ (j - i)) ((c ^ i) u₀) = (c ^ j) u₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
    have hcomm : (c ^ (j - i)) ((c ^ j) u₀) = (c ^ j) ((c ^ (j - i)) u₀) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
    rw [show (c ^ i) u₀ = (c ^ j) u₀ from hij] at hmul
    exact (c ^ j).injective (hcomm.symm.trans hmul)
  by_contra hne; have hlt : j - i < orderOf c := by rw [hc.orderOf]; omega
  exact absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_iff_pow_eq_one.mpr
    (hc.pow_eq_one_iff.mpr ⟨u₀, Equiv.Perm.mem_support.mp hu₀, hdiff⟩))) (not_le_of_gt hlt)

private lemma cycle_pow_mem_support' {α : Type*} [Fintype α] [DecidableEq α] {c : Equiv.Perm α}
    {u₀ : α} (hu₀ : u₀ ∈ c.support) (i : ℕ) : (c ^ i) u₀ ∈ c.support := by
  induction i with
  | zero => simpa using hu₀
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact c.apply_mem_support.mpr ih

private lemma cycle_image_range_eq_support' {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} (hc : c.IsCycle) {u₀ : α} (hu₀ : u₀ ∈ c.support) :
    (Finset.range c.support.card).image (fun i => (c ^ i) u₀) = c.support := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact cycle_pow_mem_support' hu₀ i
  · rw [Finset.card_image_of_injOn (cycle_pow_injOn' hc hu₀), Finset.card_range]

private lemma cycle_pow_card_eq' {α : Type*} [Fintype α] [DecidableEq α] {c : Equiv.Perm α}
    (hc : c.IsCycle) (u : α) : (c ^ c.support.card) u = u := by
  have h1 : c ^ c.support.card = 1 := by rw [← hc.orderOf]; exact pow_orderOf_eq_one c
  rw [h1, Equiv.Perm.coe_one, id]

private lemma mem_symmDiff_three {α : Type*} [DecidableEq α] (A B C : Finset α) (x : α) :
    x ∈ symmDiff (symmDiff A B) C ↔ (((x ∈ A) ≠ (x ∈ B)) ≠ (x ∈ C)) := by
  simp only [Finset.mem_symmDiff]; tauto

private lemma mem_symmDiff_four {α : Type*} [DecidableEq α] (A B C D : Finset α) (x : α) :
    x ∈ symmDiff (symmDiff (symmDiff A B) C) D ↔
      (((x ∈ A) ≠ (x ∈ B)) ≠ ((x ∈ C) ≠ (x ∈ D))) := by
  simp only [Finset.mem_symmDiff]; tauto

private lemma isPerfectMatching_atDone_rev {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F')
    {done : Finset U} (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI' hF' u ∈ done) :
    IsPerfectMatching E (Finset.univ.image
      (fun u => (u, if u ∈ done then perfectEquiv hI' u else perfectEquiv hF' u))) := by
  have hdone' : ∀ u, u ∈ done ↔ matchingDiffPerm hF' hI' u ∈ done := fun u => by
    have hinv : (matchingDiffPerm hI' hF').symm = matchingDiffPerm hF' hI' := by
      ext x
      rw [Equiv.symm_apply_eq, matchingDiffPerm_apply, matchingDiffPerm_apply,
        Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rw [← hinv]; simpa using (hdone ((matchingDiffPerm hI' hF').symm u)).symm
  exact isPerfectMatching_atDone_image hF' hI' hdone'

private lemma symmDiff_atDone_eq {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F')
    {done : Finset U} (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI' hF' u ∈ done) :
    symmDiff (symmDiff I' F') (perfectAtDone hI' hF' done hdone).1 =
      Finset.univ.image
        (fun u => (u, if u ∈ done then perfectEquiv hI' u else perfectEquiv hF' u)) := by
  ext ⟨u, v⟩; rw [mem_symmDiff_three, perfectAtDone_val]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  rw [mem_iff_perfectEquiv hI' u v, mem_iff_perfectEquiv hF' u v]
  by_cases hu : u ∈ done <;> by_cases hvI : perfectEquiv hI' u = v <;>
    by_cases hvF : perfectEquiv hF' u = v <;> simp [hu, hvI, hvF]

private lemma prop_xor_self {V : Type*} (x y v : V) :
    (((x = v) ≠ (y = v)) ≠ ((v = x) ≠ (v = y))) ↔ False := by
  rw [@eq_comm V v x, @eq_comm V v y]
  by_cases h1 : x = v <;> by_cases h2 : y = v <;> simp [h1, h2]

private lemma prop_xor_zero {V : Type*} {x y v : V} (_ : x ≠ y) :
    (((x = v) ≠ (y = v)) ≠ (False ≠ (v = x))) ↔ v = y := by
  rw [@eq_comm V v x, @eq_comm V v y]
  by_cases h1 : x = v <;> by_cases h2 : y = v <;> simp [h1, h2]

private lemma prop_xor_lt {V : Type*} {x y v : V} (_ : x ≠ y) :
    (((x = v) ≠ (y = v)) ≠ ((v = y) ≠ False)) ↔ v = x := by
  rw [@eq_comm V v x, @eq_comm V v y]
  by_cases h1 : x = v <;> by_cases h2 : y = v <;> simp [h1, h2]

private lemma prop_xor_gt {V : Type*} {x y v : V} (_ : x ≠ y) :
    (((x = v) ≠ (y = v)) ≠ ((v = x) ≠ False)) ↔ v = y := by
  rw [@eq_comm V v x, @eq_comm V v y]
  by_cases h1 : x = v <;> by_cases h2 : y = v <;> simp [h1, h2]

private lemma prop_xor_out {V : Type*} (d : Prop) [Decidable d] (x y v : V) :
    (((x = v) ≠ (y = v)) ≠ ((v = if d then y else x) ≠ False)) ↔
      v = if d then x else y := by
  by_cases hd : d <;> simp only [hd, ↓reduceIte] <;>
    (rw [@eq_comm V v x, @eq_comm V v y]; by_cases h1 : x = v <;> by_cases h2 : y = v <;>
      simp [h1, h2])

private lemma symmDiff_step_eq_nearPerfect {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F')
    {done : Finset U} (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI' hF' u ∈ done)
    {c : Equiv.Perm U} (hc : c ∈ (matchingDiffPerm hI' hF').cycleFactorsFinset)
    (hdisj : Disjoint done c.support) {u₀ : U} (hu₀ : u₀ ∈ c.support)
    {s : ℕ} (hs1 : 1 ≤ s) (hsk : s < c.support.card) :
    let σI := perfectEquiv hI'; let σF := perfectEquiv hF'
    let e₀ := (u₀, σI u₀); let f := ((c ^ s) u₀, σI ((c ^ (s - 1)) u₀))
    let M := cycleUnwindFinset hI' hF' done c u₀ s
    let cand := symmDiff (symmDiff (symmDiff I' F') M) ({e₀, f} : Finset (U × V))
    IsNearPerfectMatching E cand ((c ^ s) u₀) (σI u₀) ∧
    (∀ u ∈ Finset.univ.erase ((c ^ s) u₀),
      ∀ v : V, (u, v) ∈ cand ↔
        v = if u ∈ done then σI u else if u ∈ c.support then
          @ite _ (∃ i : ℕ, 1 ≤ i ∧ i < s ∧ u = (c ^ i) u₀) (Classical.propDecidable _)
            (σI u) (σF u)
        else σF u) := by
  classical
  have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  let σI := perfectEquiv hI'; let σF := perfectEquiv hF'; let k := c.support.card
  let us := (c ^ s) u₀; let v₀ := σI u₀
  let e₀ := (u₀, v₀); let f := (us, σI ((c ^ (s - 1)) u₀))
  let M := cycleUnwindFinset hI' hF' done c u₀ s
  let cand := symmDiff (symmDiff (symmDiff I' F') M) ({e₀, f} : Finset (U × V))
  have hpow : ∀ i : ℕ, c ((c ^ i) u₀) = (c ^ (i + 1)) u₀ := fun i => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hpi : ∀ x ∈ c.support, σF (c x) = σI x := fun x hx => by
    have h1 := ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx).symm
    change (perfectEquiv hF').symm (σI x) = c x at h1
    rw [← h1, Equiv.apply_symm_apply]
  have hne_IF : ∀ x ∈ c.support, σI x ≠ σF x := fun x hx h =>
    Equiv.Perm.mem_support.mp hx (σF.injective ((hpi x hx).trans h))
  have hmem_c : ∀ {x : U}, x ∈ c.support ↔ ∃ i < k, x = (c ^ i) u₀ := fun {x} => by
    rw [← cycle_image_range_eq_support' hc_cyc hu₀, Finset.mem_image]
    exact ⟨fun ⟨i, hi, heq⟩ => ⟨i, Finset.mem_range.mp hi, heq.symm⟩,
      fun ⟨i, hi, heq⟩ => ⟨i, Finset.mem_range.mpr hi, heq.symm⟩⟩
  have hus_mem : us ∈ c.support := cycle_pow_mem_support' hu₀ s
  have hu₀_ne_us : u₀ ≠ us := fun h => by
    have h0s : (c ^ 0) u₀ = (c ^ s) u₀ := by simpa using h
    have := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr (by omega))
      (Finset.mem_range.mpr hsk) h0s; omega
  have hf_eq : σI ((c ^ (s - 1)) u₀) = σF us := by
    have hlc : c ((c ^ (s - 1)) u₀) = us := by rw [hpow, Nat.sub_add_cancel hs1]
    rw [← hlc]; exact (hpi _ (cycle_pow_mem_support' hu₀ (s - 1))).symm
  let g : U → V := fun u =>
    if u ∈ done then σI u
    else if u ∈ c.support then
      if (∃ i : ℕ, 1 ≤ i ∧ i < s ∧ u = (c ^ i) u₀) then σI u else σF u
    else σF u
  have hmem_cand : ∀ u v, (u, v) ∈ cand ↔ u ≠ us ∧ v = g u := fun u v => by
    rw [mem_symmDiff_four, mem_iff_perfectEquiv hI' u v, mem_iff_perfectEquiv hF' u v]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, e₀, f]
    have hM_iff : (u, v) ∈ M ↔
        (u ∉ c.support ∧ v = if u ∈ done then σF u else σI u) ∨
        (∃ i < s - 1, u = (c ^ (i + 1)) u₀ ∧ v = σF u) ∨
        (∃ i, s ≤ i ∧ i < k ∧ u = (c ^ i) u₀ ∧ v = σI u) := by
      have hdef : M = (Finset.univ.filter (fun u => u ∉ c.support)).image
          (fun u => (u, if u ∈ done then σF u else σI u)) ∪
          (if s = 0 then (Finset.range k).image (fun i => ((c ^ i) u₀, σI ((c ^ i) u₀)))
           else ((Finset.range (s - 1)).image (fun i => (c ((c ^ i) u₀), σI ((c ^ i) u₀)))) ∪
             ((Finset.Ico s k).image (fun i => ((c ^ i) u₀, σI ((c ^ i) u₀))))) := rfl
      rw [hdef]
      simp only [show s ≠ 0 by omega, ↓reduceIte, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
        Finset.mem_Ico, Prod.mk.injEq]
      constructor
      · rintro (⟨u', hu', rfl, rfl⟩ | ⟨i, hi, hu', hv'⟩ | ⟨i, ⟨hsi, hik⟩, rfl, rfl⟩)
        · exact Or.inl ⟨hu', rfl⟩
        · rw [hpow] at hu'
          refine Or.inr (Or.inl ⟨i, hi, hu'.symm, ?_⟩)
          rw [← hv', ← hu', ← hpow i]; exact (hpi _ (cycle_pow_mem_support' hu₀ i)).symm
        · exact Or.inr (Or.inr ⟨i, hsi, hik, rfl, rfl⟩)
      · rintro (⟨hu', rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hsi, hik, rfl, rfl⟩)
        · exact Or.inl ⟨u, hu', rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨i, hi, hpow i,
            by rw [← hpow i]; exact (hpi _ (cycle_pow_mem_support' hu₀ i)).symm⟩)
        · exact Or.inr (Or.inr ⟨i, ⟨hsi, hik⟩, rfl, rfl⟩)
    by_cases huc : u ∈ c.support
    · have hud : u ∉ done := Finset.disjoint_right.mp hdisj huc
      obtain ⟨i, hik, rfl⟩ := hmem_c.mp huc
      have hne := hne_IF _ huc
      by_cases his : i = s
      · subst his
        have hM_s : ((c ^ i) u₀, v) ∈ M ↔ v = σI ((c ^ i) u₀) := by
          rw [hM_iff]; constructor
          · rintro (⟨hnc, _⟩ | ⟨j, hj, heq, _⟩ | ⟨j, _, hjk, _, rfl⟩)
            · exact absurd huc hnc
            · have := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr hik)
                (Finset.mem_range.mpr (by omega)) heq; omega
            · rfl
          · intro hv; exact Or.inr (Or.inr ⟨i, le_rfl, hik, rfl, hv⟩)
        have hP_s : (((c ^ i) u₀ = u₀ ∧ v = v₀) ∨ ((c ^ i) u₀ = us ∧ v = σI ((c ^ (i - 1)) u₀))) ↔
            v = σF ((c ^ i) u₀) := by
          have hus_eq : (c ^ i) u₀ = us := rfl
          simp only [hu₀_ne_us.symm, hus_eq, false_and, false_or, true_and, hf_eq]
        rw [hM_s, hP_s, prop_xor_self]
        exact ⟨fun h => False.elim h, fun ⟨h, _⟩ => False.elim (h rfl)⟩
      · have hne_u : (c ^ i) u₀ ≠ us := fun h => his <|
          cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr hik) (Finset.mem_range.mpr hsk) h
        have hP_i : (((c ^ i) u₀ = u₀ ∧ v = v₀) ∨
              ((c ^ i) u₀ = us ∧ v = σI ((c ^ (s - 1)) u₀))) ↔
            (i = 0 ∧ v = σI ((c ^ 0) u₀)) := by
          simp only [hne_u, false_and, or_false]; constructor
          · rintro ⟨h1, rfl⟩
            have hi0 : i = 0 := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr hik)
              (Finset.mem_range.mpr (by omega)) h1
            exact ⟨hi0, by subst hi0; rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · have hM_0 : ((c ^ 0) u₀, v) ∈ M ↔ False := by
            rw [hM_iff, iff_false]; rintro (⟨hnc, _⟩ | ⟨j, hj, heq, _⟩ | ⟨j, hsj, hjk, heq, _⟩)
            · exact hnc huc
            · have := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr (by omega))
                (Finset.mem_range.mpr (by omega)) heq; omega
            · have := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr (by omega))
                (Finset.mem_range.mpr hjk) heq; omega
          have hg0 : g ((c ^ 0) u₀) = σF ((c ^ 0) u₀) := by
            simp only [g, hud, ↓reduceIte, huc]
            split_ifs with hlt
            · rcases hlt with ⟨j, hj1, hjs, heq⟩
              have := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr (by omega))
                (Finset.mem_range.mpr (by omega)) heq; omega
            · rfl
          rw [hM_0, hP_i, hg0]; simp only [true_and, ne_eq, hne_u, not_false_eq_true]
          exact prop_xor_zero hne
        · have hP_pos : (i = 0 ∧ v = σI ((c ^ 0) u₀)) ↔ False := by simp [show i ≠ 0 by omega]
          rw [hP_i, hP_pos]
          by_cases his_lt : i < s
          · have hM_lt : ((c ^ i) u₀, v) ∈ M ↔ v = σF ((c ^ i) u₀) := by
              rw [hM_iff]; constructor
              · rintro (⟨hnc, _⟩ | ⟨j, _, _, rfl⟩ | ⟨j, hsj, hjk, heq, _⟩)
                · exact absurd huc hnc
                · rfl
                · have := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr hik)
                    (Finset.mem_range.mpr hjk) heq; omega
              · intro hv
                exact Or.inr (Or.inl ⟨i - 1, by omega, by rw [Nat.sub_add_cancel hipos], hv⟩)
            have hg_lt : g ((c ^ i) u₀) = σI ((c ^ i) u₀) := by
              simp only [g, hud, ↓reduceIte, huc]
              split_ifs with hlt
              · rfl
              · exact False.elim (hlt ⟨i, hipos, his_lt, rfl⟩)
            rw [hM_lt, hg_lt]; simp only [ne_eq, hne_u, not_false_eq_true, true_and]
            exact prop_xor_lt hne
          · have his_gt : s < i := by omega
            have hM_gt : ((c ^ i) u₀, v) ∈ M ↔ v = σI ((c ^ i) u₀) := by
              rw [hM_iff]; constructor
              · rintro (⟨hnc, _⟩ | ⟨j, hj, heq, _⟩ | ⟨j, _, _, _, rfl⟩)
                · exact absurd huc hnc
                · have := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr hik)
                    (Finset.mem_range.mpr (by omega)) heq; omega
                · rfl
              · intro hv; exact Or.inr (Or.inr ⟨i, le_of_lt his_gt, hik, rfl, hv⟩)
            have hg_gt : g ((c ^ i) u₀) = σF ((c ^ i) u₀) := by
              simp only [g, hud, ↓reduceIte, huc]
              split_ifs with hlt
              · rcases hlt with ⟨j, _, hjs, heq⟩
                have := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr hik)
                  (Finset.mem_range.mpr (by omega)) heq; omega
              · rfl
            rw [hM_gt, hg_gt]; simp only [ne_eq, hne_u, not_false_eq_true, true_and]
            exact prop_xor_gt hne
    · have hne_u : u ≠ us := fun h => huc (h ▸ hus_mem)
      have hne_u₀ : u ≠ u₀ := fun h => huc (h ▸ hu₀)
      have hM_out : (u, v) ∈ M ↔ v = if u ∈ done then σF u else σI u := by
        rw [hM_iff]; constructor
        · rintro (⟨_, rfl⟩ | ⟨j, _, rfl, _⟩ | ⟨j, _, hjk, rfl, _⟩)
          · rfl
          · exact absurd (cycle_pow_mem_support' hu₀ (j + 1)) huc
          · exact absurd (cycle_pow_mem_support' hu₀ j) huc
        · intro hv; exact Or.inl ⟨huc, hv⟩
      have hP_out : ((u = u₀ ∧ v = v₀) ∨ (u = us ∧ v = σI ((c ^ (s - 1)) u₀))) ↔ False := by
        simp [hne_u₀, hne_u]
      have hg_out : g u = if u ∈ done then σI u else σF u := by simp only [g, huc, ↓reduceIte]
      rw [hM_out, hP_out, hg_out]; simp only [ne_eq, hne_u, not_false_eq_true, true_and]
      exact prop_xor_out (u ∈ done) (σI u) (σF u) v
  have hcand_eq : cand = (Finset.univ.erase us).image (fun u => (u, g u)) := by
    ext ⟨u, v⟩; rw [hmem_cand u v, Finset.mem_image]
    exact ⟨fun ⟨hne, hv⟩ => ⟨u, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
        Prod.ext rfl hv.symm⟩,
      fun ⟨u', hu', h⟩ => by
        have hu'_eq : u' = u := congrArg Prod.fst h
        subst hu'_eq
        exact ⟨(Finset.mem_erase.mp hu').1, (congrArg Prod.snd h).symm⟩⟩
  have hsub : cand ⊆ E := by
    rw [hcand_eq]; intro e he; rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩
    dsimp only [g]; split_ifs
    · exact hI'.1.1 ((mem_iff_perfectEquiv hI' u _).mpr rfl)
    · exact hI'.1.1 ((mem_iff_perfectEquiv hI' u _).mpr rfl)
    · exact hF'.1.1 ((mem_iff_perfectEquiv hF' u _).mpr rfl)
    · exact hF'.1.1 ((mem_iff_perfectEquiv hF' u _).mpr rfl)
  have hfst : cand.image Prod.fst = Finset.univ.erase us := by
    rw [hcand_eq]; ext x; simp [Finset.mem_image, Finset.mem_erase]
  have hf_inj : ∀ e₁ ∈ cand, ∀ e₂ ∈ cand, e₁.1 = e₂.1 → e₁ = e₂ := by
    rw [hcand_eq]; intro e₁ h₁ e₂ h₂ hf
    rcases Finset.mem_image.mp h₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨u₂, _, rfl⟩
    have : u₁ = u₂ := hf; subst this; rfl
  let π := matchingDiffPerm hI' hF'
  let τ : U → U := fun u =>
    if u ∈ done then π u
    else if u ∈ c.support then
      if (∃ i : ℕ, 1 ≤ i ∧ i < s ∧ u = (c ^ i) u₀) then c u else u
    else u
  have hτ_g : ∀ u, g u = σF (τ u) := fun u => by
    dsimp only [g, τ]; split_ifs with hud huc hlt
    · rw [matchingDiffPerm_apply, Equiv.apply_symm_apply]
    · exact (hpi u huc).symm
    · rfl
    · rfl
  have hτ_done : ∀ u, τ u ∈ done ↔ u ∈ done := fun u => by
    dsimp only [τ]; split_ifs with hud huc hlt
    · exact (hdone u).symm
    · exact ⟨fun h => absurd h (Finset.disjoint_right.mp hdisj (c.apply_mem_support.mpr huc)),
        fun h => absurd h hud⟩
    · exact ⟨fun h => absurd h hud, fun h => absurd h hud⟩
    · exact ⟨fun h => absurd h hud, fun h => absurd h hud⟩
  have hτ_c : ∀ u, τ u ∈ c.support ↔ u ∈ c.support := fun u => by
    dsimp only [τ]; split_ifs with hud huc hlt
    · exact ⟨fun h => absurd ((hdone u).mp hud) (Finset.disjoint_right.mp hdisj h),
        fun h => absurd hud (Finset.disjoint_right.mp hdisj h)⟩
    · exact ⟨fun _ => huc, fun _ => c.apply_mem_support.mpr huc⟩
    · exact ⟨fun _ => huc, fun _ => huc⟩
    · exact ⟨fun h => absurd h huc, fun h => absurd h huc⟩
  have hτ_ne : ∀ u ∈ Finset.univ.erase us, τ u ≠ c u₀ := fun u hu hτ => by
    have huc : u ∈ c.support := (hτ_c u).mp (hτ ▸ c.apply_mem_support.mpr hu₀)
    have hud : u ∉ done := Finset.disjoint_right.mp hdisj huc
    obtain ⟨i, hik, rfl⟩ := hmem_c.mp huc
    have his : i ≠ s := fun h => (Finset.mem_erase.mp hu).1 (h ▸ rfl)
    dsimp only [τ] at hτ; simp only [hud, ↓reduceIte, huc] at hτ
    have hc1 : c u₀ = (c ^ 1) u₀ := by simp
    split_ifs at hτ with hlt
    · rcases hlt with ⟨j, hj1, hjs, hj⟩
      have hij := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr hik)
        (Finset.mem_range.mpr (by omega)) hj
      rw [hpow, hc1] at hτ
      have h1 := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr (by omega))
        (Finset.mem_range.mpr (by omega)) hτ
      omega
    · rw [hc1] at hτ
      have h1 := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr hik)
        (Finset.mem_range.mpr (by omega)) hτ
      subst h1; exact hlt ⟨1, le_rfl, lt_of_le_of_ne hs1 his, rfl⟩
  have hτ_inj : ∀ u₁ ∈ Finset.univ.erase us, ∀ u₂ ∈ Finset.univ.erase us,
      τ u₁ = τ u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ hτeq
    by_cases hu₁d : u₁ ∈ done
    · have hu₂d : u₂ ∈ done := (hτ_done u₂).mp (hτeq ▸ (hτ_done u₁).mpr hu₁d)
      dsimp only [τ] at hτeq; simp only [hu₁d, hu₂d, ↓reduceIte] at hτeq
      exact π.injective hτeq
    · have hu₂d : u₂ ∉ done := fun h => hu₁d ((hτ_done u₁).mp (hτeq ▸ (hτ_done u₂).mpr h))
      by_cases hu₁c : u₁ ∈ c.support
      · have hu₂c : u₂ ∈ c.support := (hτ_c u₂).mp (hτeq ▸ (hτ_c u₁).mpr hu₁c)
        obtain ⟨i₁, hi₁k, rfl⟩ := hmem_c.mp hu₁c
        obtain ⟨i₂, hi₂k, rfl⟩ := hmem_c.mp hu₂c
        have hi₁s : i₁ ≠ s := fun h => (Finset.mem_erase.mp hu₁).1 (h ▸ rfl)
        have hi₂s : i₂ ≠ s := fun h => (Finset.mem_erase.mp hu₂).1 (h ▸ rfl)
        have hcross : ∀ {a b : ℕ}, a < k → b < k → b ≠ s →
            (∃ j, 1 ≤ j ∧ j < s ∧ (c ^ a) u₀ = (c ^ j) u₀) →
            ¬ (∃ j, 1 ≤ j ∧ j < s ∧ (c ^ b) u₀ = (c ^ j) u₀) →
            c ((c ^ a) u₀) ≠ (c ^ b) u₀ := by
          intro a b hak hbk hbs ⟨j, hj1, hjs, hj⟩ hnb hEq
          have haj := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr hak)
            (Finset.mem_range.mpr (by omega)) hj
          rw [hpow] at hEq
          have hba := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr (by omega))
            (Finset.mem_range.mpr hbk) hEq
          exact hnb ⟨b, by omega, by omega, rfl⟩
        dsimp only [τ] at hτeq; simp only [hu₁d, hu₂d, ↓reduceIte, hu₁c, hu₂c] at hτeq
        split_ifs at hτeq with hlt₁ hlt₂ hlt₂
        · exact c.injective hτeq
        · exact False.elim (hcross hi₁k hi₂k hi₂s hlt₁ hlt₂ hτeq)
        · exact False.elim (hcross hi₂k hi₁k hi₁s hlt₂ hlt₁ hτeq.symm)
        · exact hτeq
      · have hu₂c : u₂ ∉ c.support := fun h => hu₁c ((hτ_c u₁).mp (hτeq ▸ (hτ_c u₂).mpr h))
        dsimp only [τ] at hτeq; simp only [hu₁d, hu₂d, hu₁c, hu₂c, ↓reduceIte] at hτeq
        exact hτeq
  have hg_ne : ∀ u ∈ Finset.univ.erase us, g u ≠ v₀ := fun u hu hgv =>
    hτ_ne u hu (σF.injective ((hτ_g u).symm.trans (hgv.trans (hpi u₀ hu₀).symm)))
  have hg_inj : ∀ u₁ ∈ Finset.univ.erase us, ∀ u₂ ∈ Finset.univ.erase us,
      g u₁ = g u₂ → u₁ = u₂ := fun u₁ hu₁ u₂ hu₂ h =>
    hτ_inj u₁ hu₁ u₂ hu₂ (σF.injective ((hτ_g u₁).symm.trans (h.trans (hτ_g u₂))))
  have hsnd : cand.image Prod.snd = Finset.univ.erase v₀ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv; rcases Finset.mem_image.mp hv with ⟨⟨u, v'⟩, huv, rfl⟩
      obtain ⟨hne, rfl⟩ := (hmem_cand u v').mp huv
      exact Finset.mem_erase.mpr ⟨hg_ne u (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
        Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injOn (fun e₁ h₁ e₂ h₂ hs' => by
        rw [hcand_eq] at h₁ h₂
        rcases Finset.mem_image.mp h₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨u₂, hu₂, rfl⟩
        have := hg_inj u₁ hu₁ u₂ hu₂ hs'; subst this; rfl),
        hcand_eq, Finset.card_image_of_injOn (fun a _ b _ h => congrArg Prod.fst h),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Finset.card_univ]
      have hcard_eq : Fintype.card U = Fintype.card V := Fintype.card_congr σI
      omega
  have hsnd_inj : ∀ e₁ ∈ cand, ∀ e₂ ∈ cand, e₁.2 = e₂.2 → e₁ = e₂ := by
    rw [hcand_eq]; intro e₁ h₁ e₂ h₂ hs'
    rcases Finset.mem_image.mp h₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨u₂, hu₂, rfl⟩
    have : u₁ = u₂ := hg_inj u₁ hu₁ u₂ hu₂ hs'; subst this; rfl
  refine ⟨⟨⟨hsub, hf_inj, hsnd_inj⟩, hfst, hsnd⟩, fun u hu v => ?_⟩
  exact ⟨fun h => ((hmem_cand u v).mp h).2,
    fun h => (hmem_cand u v).mpr ⟨(Finset.mem_erase.mp hu).1, h⟩⟩

private noncomputable def otherLeft (Δ : Finset (U × V)) (e : U × V) : U × V :=
  if h : ∃ e' ∈ Δ, e'.1 = e.1 ∧ e' ≠ e then Classical.choose h else e

private noncomputable def otherRight (Δ : Finset (U × V)) (e : U × V) : U × V :=
  if h : ∃ e' ∈ Δ, e'.2 = e.2 ∧ e' ≠ e then Classical.choose h else e

private noncomputable def nextIEdge (Δ : Finset (U × V)) (e : U × V) : U × V :=
  otherLeft Δ (otherRight Δ e)

private def stepLeftSet (Δ : Finset (U × V)) (S : Finset U) : Finset U :=
  S ∪ Finset.univ.filter (fun u₂ => ∃ u₁ ∈ S, ∃ v : V, (u₁, v) ∈ Δ ∧ (u₂, v) ∈ Δ)

private def compLeft (Δ : Finset (U × V)) (u : U) : Finset U :=
  (stepLeftSet Δ)^[Fintype.card U] {u}

private lemma mem_symmDiff_perf {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F') (u : U) (v : V) :
    (u, v) ∈ symmDiff I' F' ↔
      perfectEquiv hI' u ≠ perfectEquiv hF' u ∧
        (v = perfectEquiv hI' u ∨ v = perfectEquiv hF' u) := by
  rw [Finset.mem_symmDiff, mem_iff_perfectEquiv hI', mem_iff_perfectEquiv hF']
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun heq => h2 (heq ▸ h1), Or.inl h1.symm⟩
    · exact ⟨fun heq => h2 (heq.symm ▸ h1), Or.inr h1.symm⟩
  · rintro ⟨hne, rfl | rfl⟩
    · exact Or.inl ⟨rfl, fun h => hne h.symm⟩
    · exact Or.inr ⟨rfl, hne⟩

private lemma cycle_perm_eq {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F') {c : Equiv.Perm U}
    (hc : c ∈ (matchingDiffPerm hI' hF').cycleFactorsFinset) {u : U} (hu : u ∈ c.support) :
    perfectEquiv hF' (c u) = perfectEquiv hI' u ∧
      perfectEquiv hI' u ≠ perfectEquiv hF' u := by
  have h1 := ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu).symm
  change (perfectEquiv hF').symm (perfectEquiv hI' u) = c u at h1
  have h2 : perfectEquiv hF' (c u) = perfectEquiv hI' u := by rw [← h1, Equiv.apply_symm_apply]
  refine ⟨h2, fun h => Equiv.Perm.mem_support.mp hu ((perfectEquiv hF').injective (h2.trans h))⟩

private lemma otherRight_symmDiff {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F') {c : Equiv.Perm U}
    (hc : c ∈ (matchingDiffPerm hI' hF').cycleFactorsFinset) {u : U} (hu : u ∈ c.support) :
    otherRight (symmDiff I' F') (u, perfectEquiv hI' u) = (c u, perfectEquiv hI' u) := by
  classical
  have hc_u := cycle_perm_eq hI' hF' hc hu
  have hc_cu := cycle_perm_eq hI' hF' hc (c.apply_mem_support.mpr hu)
  have hmem : (c u, perfectEquiv hI' u) ∈ symmDiff I' F' :=
    (mem_symmDiff_perf hI' hF' (c u) _).mpr ⟨hc_cu.2, Or.inr hc_u.1.symm⟩
  have hne : (c u, perfectEquiv hI' u) ≠ (u, perfectEquiv hI' u) := fun h =>
    Equiv.Perm.mem_support.mp hu (congrArg Prod.fst h)
  have hex : ∃ e' ∈ symmDiff I' F', e'.2 = (u, perfectEquiv hI' u).2 ∧
      e' ≠ (u, perfectEquiv hI' u) := ⟨_, hmem, rfl, hne⟩
  dsimp only [otherRight]; split_ifs with hex'
  · obtain ⟨hΔ, he2, hne'⟩ := Classical.choose_spec hex'
    set e' := Classical.choose hex'
    rcases (mem_symmDiff_perf hI' hF' e'.1 e'.2).mp hΔ with ⟨_, hv | hv⟩
    · exact False.elim (hne' (Prod.ext ((perfectEquiv hI').injective (hv.symm.trans he2)) he2))
    · exact Prod.ext ((perfectEquiv hF').injective (hv.symm.trans he2 |>.trans hc_u.1.symm)) he2
  · exact absurd hex hex'

private lemma otherLeft_symmDiff {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F') {c : Equiv.Perm U}
    (hc : c ∈ (matchingDiffPerm hI' hF').cycleFactorsFinset) {x : U} (hx : x ∈ c.support) :
    otherLeft (symmDiff I' F') (x, perfectEquiv hF' x) = (x, perfectEquiv hI' x) := by
  classical
  have hcx := cycle_perm_eq hI' hF' hc hx
  have hmem : (x, perfectEquiv hI' x) ∈ symmDiff I' F' :=
    (mem_symmDiff_perf hI' hF' x _).mpr ⟨hcx.2, Or.inl rfl⟩
  have hex : ∃ e' ∈ symmDiff I' F', e'.1 = (x, perfectEquiv hF' x).1 ∧
      e' ≠ (x, perfectEquiv hF' x) := ⟨_, hmem, rfl, fun h => hcx.2 (congrArg Prod.snd h)⟩
  dsimp only [otherLeft]; split_ifs with hex'
  · obtain ⟨hΔ, he1, hne'⟩ := Classical.choose_spec hex'
    set e' := Classical.choose hex'
    rcases (mem_symmDiff_perf hI' hF' e'.1 e'.2).mp hΔ with ⟨_, hv | hv⟩
    · exact Prod.ext he1 (hv.trans (congrArg (perfectEquiv hI') he1))
    · exact False.elim (hne' (Prod.ext he1 (hv.trans (congrArg (perfectEquiv hF') he1))))
  · exact absurd hex hex'

private lemma nextIEdge_pow_symmDiff {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F') {c : Equiv.Perm U}
    (hc : c ∈ (matchingDiffPerm hI' hF').cycleFactorsFinset) {u₀ : U} (hu₀ : u₀ ∈ c.support)
    (i : ℕ) :
    (nextIEdge (symmDiff I' F'))^[i] (u₀, perfectEquiv hI' u₀) =
      ((c ^ i) u₀, perfectEquiv hI' ((c ^ i) u₀)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    have hui : (c ^ i) u₀ ∈ c.support := cycle_pow_mem_support' hu₀ i
    have hu1 : c ((c ^ i) u₀) ∈ c.support := c.apply_mem_support.mpr hui
    have hpow : c ((c ^ i) u₀) = (c ^ (i + 1)) u₀ := by rw [pow_succ', Equiv.Perm.mul_apply]
    dsimp only [nextIEdge]
    rw [otherRight_symmDiff hI' hF' hc hui, ← (cycle_perm_eq hI' hF' hc hui).1,
      otherLeft_symmDiff hI' hF' hc hu1, hpow]

private lemma compLeft_eq_support {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F') {c : Equiv.Perm U}
    (hc : c ∈ (matchingDiffPerm hI' hF').cycleFactorsFinset) {u : U} (hu : u ∈ c.support) :
    compLeft (symmDiff I' F') u = c.support := by
  classical
  have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  let Δ := symmDiff I' F'
  have hstep_sub : ∀ S : Finset U, S ⊆ c.support → stepLeftSet Δ S ⊆ c.support := by
    intro S hS u₂ hu₂
    simp only [stepLeftSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hu₂
    rcases hu₂ with hu₂ | ⟨u₁, hu₁, v, h1, h2⟩
    · exact hS hu₂
    · have hu₁c : u₁ ∈ c.support := hS hu₁
      rcases (mem_symmDiff_perf hI' hF' u₁ v).mp h1 with ⟨_, rfl | rfl⟩
      · rcases (mem_symmDiff_perf hI' hF' u₂ (perfectEquiv hI' u₁)).mp h2 with ⟨_, hv | hv⟩
        · exact ((perfectEquiv hI').injective hv) ▸ hu₁c
        · rw [← (cycle_perm_eq hI' hF' hc hu₁c).1] at hv
          exact ((perfectEquiv hF').injective hv) ▸ c.apply_mem_support.mpr hu₁c
      · have hcinv : c⁻¹ u₁ ∈ c.support := by
          rw [← Equiv.Perm.support_inv]; exact c⁻¹.apply_mem_support.mpr (by simpa using hu₁c)
        have hperm := (cycle_perm_eq hI' hF' hc hcinv).1
        change perfectEquiv hF' (c (c.symm u₁)) = perfectEquiv hI' (c⁻¹ u₁) at hperm
        rw [c.apply_symm_apply u₁] at hperm
        rcases (mem_symmDiff_perf hI' hF' u₂ (perfectEquiv hF' u₁)).mp h2 with ⟨_, hv | hv⟩
        · rw [hperm] at hv; exact ((perfectEquiv hI').injective hv) ▸ hcinv
        · exact ((perfectEquiv hF').injective hv) ▸ hu₁c
  have hsub : compLeft Δ u ⊆ c.support := by
    dsimp only [compLeft]
    have hiter : ∀ t (S : Finset U), S ⊆ c.support → (stepLeftSet Δ)^[t] S ⊆ c.support := by
      intro t; induction t with
      | zero => intro S hS; exact hS
      | succ t ih => intro S hS; rw [Function.iterate_succ_apply]; exact ih _ (hstep_sub S hS)
    exact hiter (Fintype.card U) {u} (Finset.singleton_subset_iff.mpr hu)
  have hiter_step : ∀ (k : ℕ) (T : Finset U), T ⊆ (stepLeftSet Δ)^[k] T := fun k T => by
    induction k generalizing T with
    | zero => exact Finset.Subset.rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact Finset.subset_union_left.trans (ih _)
  have hiter_mono : ∀ {a b : ℕ} {S : Finset U}, a ≤ b →
      (stepLeftSet Δ)^[a] S ⊆ (stepLeftSet Δ)^[b] S := by
    intro a b S hab; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [add_comm, Function.iterate_add_apply]; exact hiter_step d _
  have hpow_mem : ∀ i : ℕ, (c ^ i) u ∈ (stepLeftSet Δ)^[i] {u} := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply]
      simp only [stepLeftSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hui : (c ^ i) u ∈ c.support := cycle_pow_mem_support' hu i
      have hcu : c ((c ^ i) u) ∈ c.support := c.apply_mem_support.mpr hui
      refine Or.inr ⟨(c ^ i) u, ih, perfectEquiv hI' ((c ^ i) u),
        (mem_symmDiff_perf hI' hF' _ _).mpr ⟨(cycle_perm_eq hI' hF' hc hui).2, Or.inl rfl⟩,
        (mem_symmDiff_perf hI' hF' _ _).mpr
          ⟨(cycle_perm_eq hI' hF' hc hcu).2, Or.inr (cycle_perm_eq hI' hF' hc hui).1.symm⟩⟩
  refine Finset.eq_of_subset_of_card_le hsub (Finset.card_le_card ?_)
  rw [← cycle_image_range_eq_support' hc_cyc hu]
  intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  exact hiter_mono ((Finset.mem_range.mp hi).le.trans (Finset.card_le_univ c.support)) (hpow_mem i)

/-- Base complementary finset `barM₀` for a transition `(M, M')` along
`perfectCanonicalPath hI' hF'`. -/
noncomputable def complementaryPerfectFinset {E : Finset (U × V)}
    (I' F' M M' : Finset (U × V)) (hI' : IsPerfectMatching E I') : Finset (U × V) :=
  let _ : Decidable (IsPerfectMatching E M) := Classical.propDecidable _
  let _ : Decidable (IsPerfectMatching E M') := Classical.propDecidable _
  if IsPerfectMatching E M then symmDiff (symmDiff I' F') M
  else if IsPerfectMatching E M' then symmDiff (symmDiff I' F') M'
  else
    let e₀Set := (Finset.univ \ M.image Prod.fst).image (fun u => (u, perfectEquiv hI' u))
    symmDiff (symmDiff (symmDiff I' F') M) (e₀Set ∪ (M' \ M))

private lemma sdiff_image_fst_of_isNearPerfect {E A : Finset (U × V)} {u : U} {v : V}
    (hN : IsNearPerfectMatching E A u v) : Finset.univ \ A.image Prod.fst = {u} := by
  ext x; simp [hN.2.1]

private lemma sdiff_image_snd_of_isNearPerfect {E A : Finset (U × V)} {u : U} {v : V}
    (hN : IsNearPerfectMatching E A u v) : Finset.univ \ A.image Prod.snd = {v} := by
  ext x; simp [hN.2.2]

private lemma sdiff_erase_of_mem {α : Type*} [DecidableEq α] {A : Finset α} {e : α} (he : e ∈ A) :
    A \ A.erase e = {e} := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
  exact ⟨fun ⟨hxA, hnx⟩ => by by_contra hne; exact hnx ⟨hne, hxA⟩,
    fun h => by subst h; exact ⟨he, fun h => h.1 rfl⟩⟩

private lemma insert_sdiff_of_not_mem {α : Type*} [DecidableEq α] {A : Finset α} {e : α}
    (he : e ∉ A) : insert e A \ A = {e} := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hx, hnx⟩ => hx.elim id (fun h => absurd h hnx),
    fun h => by subst h; exact ⟨Or.inl rfl, he⟩⟩

private lemma insert_erase_sdiff_of_not_mem {α : Type*} [DecidableEq α] {A : Finset α}
    {f e : α} (hf : f ∉ A) : insert f (A.erase e) \ A = {f} := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  exact ⟨fun ⟨hx, hnx⟩ => hx.elim id (fun ⟨_, h⟩ => absurd h hnx),
    fun h => by subst h; exact ⟨Or.inl rfl, hf⟩⟩

/-- Step invariants for `complementaryPerfectFinset` along `perfectCanonicalPath`. -/
theorem complementaryPerfectFinset_step {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F')
    {done : Finset U} (hdone : ∀ u, u ∈ done ↔ matchingDiffPerm hI' hF' u ∈ done)
    {c : Equiv.Perm U} (hc : c ∈ (matchingDiffPerm hI' hF').cycleFactorsFinset)
    (hdisj : Disjoint done c.support) {u₀ : U} (hu₀ : u₀ ∈ c.support)
    {M M' : MatchingState E}
    (hstep : (∃ s : ℕ, ∃ hs : s < c.support.card,
        M = cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.le_of_lt hs) ∧
        M' = cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.succ_le_of_lt hs)) ∨
      (∃ hdone' : ∀ u, u ∈ done ∪ c.support ↔ matchingDiffPerm hI' hF' u ∈ done ∪ c.support,
        M = cycleUnwindState hI' hF' hdone hc hdisj hu₀ le_rfl ∧
        M' = perfectAtDone hI' hF' (done ∪ c.support) hdone')) :
    let _ : Decidable (IsPerfectMatching E M.1) := Classical.propDecidable _
    let _ : Decidable (IsPerfectMatching E M'.1) := Classical.propDecidable _
    let barM₀ := complementaryPerfectFinset I' F' M.1 M'.1 hI'
    let σI := perfectEquiv hI'
    IsMatchingState E barM₀ ∧
    (if IsPerfectMatching E M.1 then symmDiff M.1 barM₀
      else if IsPerfectMatching E M'.1 then symmDiff M'.1 barM₀
      else symmDiff (symmDiff M.1 barM₀) (Finset.product (Finset.univ \ M.1.image Prod.fst)
        (Finset.univ \ barM₀.image Prod.snd) ∪ (M'.1 \ M.1))) = symmDiff I' F' ∧
    (if IsPerfectMatching E M.1 then M.1 \ M'.1
      else if IsPerfectMatching E M'.1 then
        barM₀.filter (fun e => e.1 ∈ (M'.1 \ M.1).image Prod.fst)
      else Finset.product (Finset.univ \ M.1.image Prod.fst)
        (Finset.univ \ barM₀.image Prod.snd)) = {(u₀, σI u₀)} ∧
    (∀ u : U, ∀ v : V,
      (u ∉ (matchingDiffPerm hI' hF').support →
        ((u, v) ∈ M.1 ↔ (u, v) ∈ I') ∧ ((u, v) ∈ M.1 ↔ (u, v) ∈ F')) ∧
      (u ∈ done → ((u, v) ∈ barM₀ ↔ (u, v) ∈ I') ∧
        ((u, v) ∈ (if IsPerfectMatching E M'.1 then M'.1 else M.1) ↔ (u, v) ∈ F')) ∧
      (u ∉ done → u ∉ c.support →
        ((u, v) ∈ (if IsPerfectMatching E M'.1 then M'.1 else M.1) ↔ (u, v) ∈ I') ∧
        ((u, v) ∈ barM₀ ↔ (u, v) ∈ F'))) ∧
    (IsPerfectMatching E M.1 ∨ IsPerfectMatching E M'.1 → IsPerfectMatching E barM₀) ∧
    (¬ IsPerfectMatching E M.1 → ¬ IsPerfectMatching E M'.1 →
      ∃ us : U, ∃ vbar : V,
        (M.1 \ M'.1).image Prod.fst = {us} ∧ IsNearPerfectMatching E barM₀ us vbar) := by
  classical
  have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  let σI := perfectEquiv hI'; let σF := perfectEquiv hF'; let k := c.support.card
  have hΔ_cancel : ∀ A B : Finset (U × V), symmDiff A (symmDiff (symmDiff I' F') A) =
      symmDiff I' F' ∧
      symmDiff (symmDiff A (symmDiff (symmDiff (symmDiff I' F') A) B)) B = symmDiff I' F' :=
    fun A B => ⟨by rw [symmDiff_comm (symmDiff I' F') A, symmDiff_symmDiff_cancel_left],
      by rw [symmDiff_assoc A, symmDiff_symmDiff_cancel_right,
        symmDiff_comm (symmDiff I' F') A, symmDiff_symmDiff_cancel_left]⟩
  have hM_out : ∀ {doneA : Finset U} {sA : ℕ} (_ : sA ≤ k) {u} (_ : u ∉ c.support) v,
      ((u, v) ∈ cycleUnwindFinset hI' hF' doneA c u₀ sA ↔
        v = if u ∈ doneA then σF u else σI u) := by
    intro doneA sA _ u hu_out v
    change (u, v) ∈ ((Finset.univ.filter (fun u => u ∉ c.support)).image
      (fun u => (u, if u ∈ doneA then σF u else σI u)) ∪
      if sA = 0 then (Finset.range k).image (fun i => ((c ^ i) u₀, σI ((c ^ i) u₀)))
      else ((Finset.range (sA - 1)).image (fun i => (c ((c ^ i) u₀), σI ((c ^ i) u₀)))) ∪
        ((Finset.Ico sA k).image (fun i => ((c ^ i) u₀, σI ((c ^ i) u₀))))) ↔ _
    by_cases hs0 : sA = 0
    · simp only [hs0, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro (⟨u', _, rfl, rfl⟩ | ⟨i, _, heq, _⟩)
        · rfl
        · exact absurd (heq ▸ cycle_pow_mem_support' hu₀ i) hu_out
      · intro hv; exact Or.inl ⟨u, hu_out, rfl, hv.symm⟩
    · simp only [hs0, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_range, Finset.mem_Ico, Prod.mk.injEq]
      constructor
      · rintro (⟨u', _, rfl, rfl⟩ | ⟨i, _, heq, _⟩ | ⟨i, _, rfl, _⟩)
        · rfl
        · exact absurd (heq ▸ c.apply_mem_support.mpr (cycle_pow_mem_support' hu₀ i)) hu_out
        · exact absurd (cycle_pow_mem_support' hu₀ i) hu_out
      · intro hv; exact Or.inl ⟨u, hu_out, rfl, hv.symm⟩
  have hfix : ∀ {doneA : Finset U} {sA : ℕ} (hsA : sA ≤ k) {u}
      (hnot : u ∉ (matchingDiffPerm hI' hF').support) v,
      ((u, v) ∈ cycleUnwindFinset hI' hF' doneA c u₀ sA ↔ (u, v) ∈ I') ∧
      ((u, v) ∈ cycleUnwindFinset hI' hF' doneA c u₀ sA ↔ (u, v) ∈ F') := by
    intro doneA sA hsA u hnot v
    have hu_nc : u ∉ c.support := fun h =>
      hnot (Equiv.Perm.mem_cycleFactorsFinset_support_le hc h)
    have hIF : σI u = σF u := (matchingDiffPerm_eq_self_iff hI' hF' u).mp (by simpa using hnot)
    rw [hM_out hsA hu_nc v, mem_iff_perfectEquiv hI', mem_iff_perfectEquiv hF', hIF]
    split_ifs <;> exact ⟨eq_comm, eq_comm⟩
  have hImg : ∀ {g : U → V} {u : U} {v : V},
      (u, v) ∈ Finset.univ.image (fun a => (a, g a)) ↔ v = g u := fun {g u v} => by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨a, ha, hv⟩ => ha ▸ hv.symm, fun hv => ⟨u, rfl, hv.symm⟩⟩
  rcases hstep with ⟨s, hs, rfl, rfl⟩ | ⟨hdone', rfl, rfl⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have hM0 := cycleUnwindState_zero hI' hF' hdone hc hdisj hu₀
      have hPM : IsPerfectMatching E (cycleUnwindState hI' hF' hdone hc hdisj hu₀
          (Nat.le_of_lt hs)).1 := by
        rw [hM0]; exact isPerfectMatching_perfectAtDone hI' hF' done hdone
      have hNM' := cycleUnwindState_holes hI' hF' hdone hc hdisj hu₀ le_rfl hs
      have hnotP' : ¬ IsPerfectMatching E (cycleUnwindState hI' hF' hdone hc hdisj hu₀
          (Nat.succ_le_of_lt hs)).1 := fun h =>
        not_isNearPerfectMatching_of_isPerfectMatching h _ _ hNM'
      have hbar_val : complementaryPerfectFinset I' F'
          (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.le_of_lt hs)).1
          (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.succ_le_of_lt hs)).1 hI' =
          Finset.univ.image (fun u => (u, if u ∈ done then σI u else σF u)) := by
        dsimp only [complementaryPerfectFinset]; simp only [hPM, ↓reduceIte]
        rw [hM0, symmDiff_atDone_eq]
      have hPbar : IsPerfectMatching E
          (complementaryPerfectFinset I' F'
            (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.le_of_lt hs)).1
            (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.succ_le_of_lt hs)).1 hI') := by
        rw [hbar_val]; exact isPerfectMatching_atDone_rev hI' hF' hdone
      have hact : (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.le_of_lt hs)).1 \
          (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.succ_le_of_lt hs)).1 =
          {(u₀, σI u₀)} := by
        have hd := cycleUnwindFinset_step_diff (done := done) hI' hF' hc_cyc hu₀
        change cycleUnwindFinset hI' hF' done c u₀ 0 \ cycleUnwindFinset hI' hF' done c u₀ 1 = _
        rw [hd.1]; exact sdiff_erase_of_mem hd.2.1
      refine ⟨Or.inl hPbar, ?_, ?_, fun u v => ?_, fun _ => hPbar, fun hn => absurd hPM hn⟩
      · simp only [hPM, ↓reduceIte]; dsimp only [complementaryPerfectFinset]
        simp only [hPM, ↓reduceIte]; exact (hΔ_cancel _ ∅).1
      · simp only [hPM, ↓reduceIte]; exact hact
      · refine ⟨fun hnot => hfix (Nat.le_of_lt hs) hnot v, fun hu => ?_, fun hn1 hn2 => ?_⟩
        · simp only [hnotP', ↓reduceIte]
          rw [hbar_val, hImg, hM0, perfectAtDone_val, hImg]
          simp only [hu, ↓reduceIte, mem_iff_perfectEquiv hI', mem_iff_perfectEquiv hF']
          exact ⟨eq_comm, eq_comm⟩
        · simp only [hnotP', ↓reduceIte]
          rw [hbar_val, hImg, hM0, perfectAtDone_val, hImg]
          simp only [hn1, ↓reduceIte, mem_iff_perfectEquiv hI', mem_iff_perfectEquiv hF']
          exact ⟨eq_comm, eq_comm⟩
    · have hNM := cycleUnwindState_holes hI' hF' hdone hc hdisj hu₀ hs_pos (Nat.le_of_lt hs)
      have hNM' := cycleUnwindState_holes hI' hF' hdone hc hdisj hu₀ (Nat.le_add_left 1 s) hs
      have hnotP : ¬ IsPerfectMatching E (cycleUnwindState hI' hF' hdone hc hdisj hu₀
          (Nat.le_of_lt hs)).1 := fun h => not_isNearPerfectMatching_of_isPerfectMatching h _ _ hNM
      have hnotP' : ¬ IsPerfectMatching E (cycleUnwindState hI' hF' hdone hc hdisj hu₀
          (Nat.succ_le_of_lt hs)).1 := fun h =>
        not_isNearPerfectMatching_of_isPerfectMatching h _ _ hNM'
      have he₀Set : (Finset.univ \ (cycleUnwindState hI' hF' hdone hc hdisj hu₀
          (Nat.le_of_lt hs)).1.image Prod.fst).image (fun u => (u, σI u)) = {(u₀, σI u₀)} := by
        rw [sdiff_image_fst_of_isNearPerfect hNM, Finset.image_singleton]
      have hfDiff := (cycleUnwindFinset_step_diff (done := done) hI' hF' hc_cyc hu₀).2.2 hs_pos hs
      have hfSet : (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.succ_le_of_lt hs)).1 \
            (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.le_of_lt hs)).1 =
          {((c ^ s) u₀, σI ((c ^ (s - 1)) u₀))} := by
        change cycleUnwindFinset hI' hF' done c u₀ (s + 1) \
            cycleUnwindFinset hI' hF' done c u₀ s = _
        rw [hfDiff.1, insert_erase_sdiff_of_not_mem hfDiff.2.2]
      have hbar_step := symmDiff_step_eq_nearPerfect hI' hF' hdone hc hdisj hu₀ hs_pos hs
      have hbar_val : complementaryPerfectFinset I' F'
          (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.le_of_lt hs)).1
          (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.succ_le_of_lt hs)).1 hI' =
          symmDiff (symmDiff (symmDiff I' F')
            (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.le_of_lt hs)).1)
            {(u₀, σI u₀), ((c ^ s) u₀, σI ((c ^ (s - 1)) u₀))} := by
        dsimp only [complementaryPerfectFinset]; simp only [hnotP, hnotP', ↓reduceIte]
        rw [he₀Set, hfSet]; rfl
      have hNbar : IsNearPerfectMatching E
          (complementaryPerfectFinset I' F'
            (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.le_of_lt hs)).1
            (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.succ_le_of_lt hs)).1 hI')
          ((c ^ s) u₀) (σI u₀) := by rw [hbar_val]; exact hbar_step.1
      have hprod : Finset.product (Finset.univ \ (cycleUnwindState hI' hF' hdone hc hdisj hu₀
            (Nat.le_of_lt hs)).1.image Prod.fst)
          (Finset.univ \ (complementaryPerfectFinset I' F'
            (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.le_of_lt hs)).1
            (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.succ_le_of_lt hs)).1 hI').image
              Prod.snd) =
          {(u₀, σI u₀)} := by
        rw [sdiff_image_fst_of_isNearPerfect hNM, sdiff_image_snd_of_isNearPerfect hNbar]
        ext ⟨a, b⟩; simp
      have hcoe : (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.le_of_lt hs)).1 =
          cycleUnwindFinset hI' hF' done c u₀ s := rfl
      refine ⟨Or.inr ⟨(c ^ s) u₀, σI u₀, hNbar⟩, ?_, ?_, fun u v => ?_, ?_, fun _ _ => ?_⟩
      · simp only [hnotP, hnotP', ↓reduceIte]; rw [hprod, hfSet, hbar_val]; exact (hΔ_cancel _ _).2
      · simp only [hnotP, hnotP', ↓reduceIte]; exact hprod
      · refine ⟨fun hnot => hfix (Nat.le_of_lt hs) hnot v, fun hu => ?_, fun hn1 hn2 => ?_⟩
        · have huc := Finset.disjoint_left.mp hdisj hu
          have hne_us : u ≠ (c ^ s) u₀ := fun h => huc (h ▸ cycle_pow_mem_support' hu₀ s)
          have hmem := hbar_step.2 u (Finset.mem_erase.mpr ⟨hne_us, Finset.mem_univ _⟩) v
          simp only [hnotP', ↓reduceIte]
          rw [hbar_val, hcoe, hmem, hM_out (Nat.le_of_lt hs) huc v]
          simp only [hu, ↓reduceIte, mem_iff_perfectEquiv hI', mem_iff_perfectEquiv hF']
          exact ⟨eq_comm, eq_comm⟩
        · have hne_us : u ≠ (c ^ s) u₀ := fun h => hn2 (h ▸ cycle_pow_mem_support' hu₀ s)
          have hmem := hbar_step.2 u (Finset.mem_erase.mpr ⟨hne_us, Finset.mem_univ _⟩) v
          simp only [hnotP', ↓reduceIte]
          rw [hbar_val, hcoe, hmem, hM_out (Nat.le_of_lt hs) hn2 v]
          simp only [hn1, hn2, ↓reduceIte, mem_iff_perfectEquiv hI', mem_iff_perfectEquiv hF']
          exact ⟨eq_comm, eq_comm⟩
      · rintro (h | h) <;> [exact absurd h hnotP; exact absurd h hnotP']
      · refine ⟨(c ^ s) u₀, σI u₀, ?_, hNbar⟩
        have hne_e : ((c ^ s) u₀, σI ((c ^ (s - 1)) u₀)) ≠ ((c ^ s) u₀, σI ((c ^ s) u₀)) := by
          intro h; have h1 := σI.injective (congrArg Prod.snd h)
          have h2 := cycle_pow_injOn' hc_cyc hu₀ (Finset.mem_range.mpr (by omega))
            (Finset.mem_range.mpr hs) h1
          omega
        have hdiff_back : (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.le_of_lt hs)).1 \
            (cycleUnwindState hI' hF' hdone hc hdisj hu₀ (Nat.succ_le_of_lt hs)).1 =
            {((c ^ s) u₀, σI ((c ^ s) u₀))} := by
          change cycleUnwindFinset hI' hF' done c u₀ s \
              cycleUnwindFinset hI' hF' done c u₀ (s + 1) = _
          rw [hfDiff.1]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hn⟩; by_contra hxe; exact hn (Or.inr ⟨hxe, hx⟩)
          · rintro rfl; exact ⟨hfDiff.2.1, fun h => h.elim hne_e.symm (fun h => h.1 rfl)⟩
        rw [hdiff_back, Finset.image_singleton]
  · have hNM := cycleUnwindState_holes hI' hF' hdone hc hdisj hu₀
      (Nat.le_trans (Nat.le_of_lt (by have := hc_cyc.two_le_card_support; omega)) le_rfl) le_rfl
    have hnotP : ¬ IsPerfectMatching E (cycleUnwindState hI' hF' hdone hc hdisj hu₀ le_rfl).1 :=
      fun h => not_isNearPerfectMatching_of_isPerfectMatching h _ _ hNM
    have hPM' := isPerfectMatching_perfectAtDone hI' hF' (done ∪ c.support) hdone'
    have hbar_val : complementaryPerfectFinset I' F'
        (cycleUnwindState hI' hF' hdone hc hdisj hu₀ le_rfl).1
        (perfectAtDone hI' hF' (done ∪ c.support) hdone').1 hI' =
        Finset.univ.image (fun u => (u, if u ∈ done ∪ c.support then σI u else σF u)) := by
      dsimp only [complementaryPerfectFinset]; simp only [hnotP, hPM', ↓reduceIte]
      exact symmDiff_atDone_eq hI' hF' hdone'
    have hPbar : IsPerfectMatching E
        (complementaryPerfectFinset I' F'
          (cycleUnwindState hI' hF' hdone hc hdisj hu₀ le_rfl).1
          (perfectAtDone hI' hF' (done ∪ c.support) hdone').1 hI') := by
      rw [hbar_val]; exact isPerfectMatching_atDone_rev hI' hF' hdone'
    have hclose := cycleUnwindFinset_close_diff hI' hF' hdone hc hdisj hu₀
    have hdiff : (perfectAtDone hI' hF' (done ∪ c.support) hdone').1 \
        (cycleUnwindState hI' hF' hdone hc hdisj hu₀ le_rfl).1 =
        {(u₀, σI ((c ^ (k - 1)) u₀))} := by
      change (perfectAtDone hI' hF' (done ∪ c.support) hdone').1 \
          cycleUnwindFinset hI' hF' done c u₀ k = _
      rw [perfectAtDone_val, hclose.1]; exact insert_sdiff_of_not_mem hclose.2
    refine ⟨Or.inl hPbar, ?_, ?_, fun u v => ?_, fun _ => hPbar, fun _ hn => absurd hPM' hn⟩
    · simp only [hnotP, hPM', ↓reduceIte]; dsimp only [complementaryPerfectFinset]
      simp only [hnotP, hPM', ↓reduceIte]; exact (hΔ_cancel _ ∅).1
    · simp only [hnotP, hPM', ↓reduceIte, hdiff, Finset.image_singleton, hbar_val]
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨u, rfl, hu2⟩, ha⟩
        rw [ha] at hu2; simp only [Finset.mem_union_right _ hu₀, ↓reduceIte] at hu2
        exact ⟨ha, hu2.symm⟩
      · rintro ⟨ha, hb⟩; rw [ha, hb]
        exact ⟨⟨u₀, rfl, by simp only [Finset.mem_union_right _ hu₀, ↓reduceIte]; rfl⟩, rfl⟩
    · refine ⟨fun hnot => hfix le_rfl hnot v, fun hu => ?_, fun hn1 hn2 => ?_⟩
      · simp only [hPM', ↓reduceIte]
        rw [hbar_val, hImg, perfectAtDone_val, hImg]
        simp only [Finset.mem_union_left _ hu, ↓reduceIte, mem_iff_perfectEquiv hI',
          mem_iff_perfectEquiv hF']; exact ⟨eq_comm, eq_comm⟩
      · have hnotu : u ∉ done ∪ c.support := fun h => (Finset.mem_union.mp h).elim hn1 hn2
        simp only [hPM', ↓reduceIte]
        rw [hbar_val, hImg, perfectAtDone_val, hImg]
        simp only [hnotu, ↓reduceIte, mem_iff_perfectEquiv hI', mem_iff_perfectEquiv hF']
        exact ⟨eq_comm, eq_comm⟩

/-- Soundness of `complementaryPerfectFinset`: along every edge of `perfectCanonicalPath hI' hF'`,
it produces a valid state in `MatchingState E`. -/
theorem isMatchingState_complementaryPerfectFinset {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F')
    {M M' : MatchingState E} (he : (M, M') ∈ pathEdges (perfectCanonicalPath hI' hF')) :
    IsMatchingState E (complementaryPerfectFinset I' F' M.1 M'.1 hI') := by
  obtain ⟨_, _, _, _, _, _, hstep⟩ := mem_pathEdges_perfectCanonicalPath hI' hF' he
  exact (complementaryPerfectFinset_step hI' hF' _ _ _ _ hstep).1

/-- Complementary-matching state `barM₀ ∈ MatchingState E` for a transition along
`perfectCanonicalPath hI' hF'`. -/
@[expose] noncomputable def complementaryPerfect {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F')
    {M M' : MatchingState E} (he : (M, M') ∈ pathEdges (perfectCanonicalPath hI' hF')) :
    MatchingState E :=
  ⟨complementaryPerfectFinset I' F' M.1 M'.1 hI',
    isMatchingState_complementaryPerfectFinset hI' hF' he⟩

/-- Underlying finset of `complementaryPerfect`. -/
@[simp] theorem complementaryPerfect_coe {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F')
    {M M' : MatchingState E} (he : (M, M') ∈ pathEdges (perfectCanonicalPath hI' hF')) :
    (complementaryPerfect hI' hF' he).1 = complementaryPerfectFinset I' F' M.1 M'.1 hI' :=
  rfl

/-- Explicit decoder recovering `(I', F')` from `(M, M', barM₀)` along any cycle-unwinding
transition. -/
noncomputable def decodePerfectPair {E : Finset (U × V)}
    (M M' Mbar₀ : MatchingState E) : Finset (U × V) × Finset (U × V) :=
  let _ : Decidable (IsPerfectMatching E M.1) := Classical.propDecidable _
  let _ : Decidable (IsPerfectMatching E M'.1) := Classical.propDecidable _
  let Δ : Finset (U × V) :=
    if IsPerfectMatching E M.1 then symmDiff M.1 Mbar₀.1
    else if IsPerfectMatching E M'.1 then symmDiff M'.1 Mbar₀.1
    else
      let e₀Set := Finset.product (Finset.univ \ M.1.image Prod.fst)
        (Finset.univ \ Mbar₀.1.image Prod.snd)
      symmDiff (symmDiff M.1 Mbar₀.1) (e₀Set ∪ (M'.1 \ M.1))
  let activeEdge : Finset (U × V) :=
    if IsPerfectMatching E M.1 then M.1 \ M'.1
    else if IsPerfectMatching E M'.1 then
      let u₀s := (M'.1 \ M.1).image Prod.fst
      Mbar₀.1.filter (fun e => e.1 ∈ u₀s)
    else Finset.product (Finset.univ \ M.1.image Prod.fst)
      (Finset.univ \ Mbar₀.1.image Prod.snd)
  if hActive : activeEdge.Nonempty then
    let e₀ := Classical.choose hActive; let u₀ := e₀.1
    let activeComp := compLeft Δ u₀
    let activeI := (Finset.range (Fintype.card U + 1)).image (fun i => (nextIEdge Δ)^[i] e₀)
    let ref := if IsPerfectMatching E M'.1 then M'.1 else M.1
    let I_dec := Finset.univ.filter (fun e : U × V =>
      if (Δ.filter (fun d => d.1 = e.1)).card = 0 then e ∈ M.1
      else if e.1 ∈ activeComp then e ∈ activeI
      else
        let cL := compLeft Δ e.1
        if hcL : cL.Nonempty then
          if (canonicalOrderU U (canonicalFinsetMin hcL)).1 < (canonicalOrderU U u₀).1
          then e ∈ Mbar₀.1 else e ∈ ref
        else False)
    let F_dec := Finset.univ.filter (fun e : U × V =>
      if (Δ.filter (fun d => d.1 = e.1)).card = 0 then e ∈ M.1
      else if e.1 ∈ activeComp then e ∈ Δ ∧ e ∉ activeI
      else
        let cL := compLeft Δ e.1
        if hcL : cL.Nonempty then
          if (canonicalOrderU U (canonicalFinsetMin hcL)).1 < (canonicalOrderU U u₀).1
          then e ∈ ref else e ∈ Mbar₀.1
        else False)
    (I_dec, F_dec)
  else (∅, ∅)

/-- `decodePerfectPair` uniquely recovers `(I', F')` from `(M, M', complementaryPerfect ...)`. -/
theorem decodePerfectPair_complementaryPerfect {E I' F' : Finset (U × V)}
    (hI' : IsPerfectMatching E I') (hF' : IsPerfectMatching E F')
    {M M' : MatchingState E} (he : (M, M') ∈ pathEdges (perfectCanonicalPath hI' hF')) :
    decodePerfectPair M M' (complementaryPerfect hI' hF' he) = (I', F') := by
  classical
  obtain ⟨done, hdone, c, hc, hdisj, hord, hstep⟩ := mem_pathEdges_perfectCanonicalPath hI' hF' he
  set hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  set u₀ := canonicalFinsetMin hc_cyc.nonempty_support
  set hu₀ := canonicalFinsetMin_mem hc_cyc.nonempty_support
  obtain ⟨_, hΔ, hActive, hAg, _, _⟩ :=
    complementaryPerfectFinset_step hI' hF' hdone hc hdisj hu₀ hstep
  let σI := perfectEquiv hI'; let σF := perfectEquiv hF'; let k := c.support.card
  let π := matchingDiffPerm hI' hF'
  have hmem_c : ∀ {x : U}, x ∈ c.support ↔ ∃ i < k, x = (c ^ i) u₀ := fun {x} => by
    rw [← cycle_image_range_eq_support' hc_cyc hu₀, Finset.mem_image]
    exact ⟨fun ⟨i, hi, heq⟩ => ⟨i, Finset.mem_range.mp hi, heq.symm⟩,
      fun ⟨i, hi, heq⟩ => ⟨i, Finset.mem_range.mpr hi, heq.symm⟩⟩
  have hChoose : Classical.choose (show ({(u₀, σI u₀)} : Finset (U × V)).Nonempty from
      Finset.singleton_nonempty _) = (u₀, σI u₀) :=
    Finset.mem_singleton.mp (Classical.choose_spec (Finset.singleton_nonempty (u₀, σI u₀)))
  dsimp only [decodePerfectPair, complementaryPerfect]
  simp only [hΔ, hActive, Finset.singleton_nonempty, ↓reduceDIte, hChoose]
  have hcomp_act : compLeft (symmDiff I' F') u₀ = c.support :=
    compLeft_eq_support hI' hF' hc hu₀
  have hactI : ∀ u ∈ c.support, ∀ v : V,
      (u, v) ∈ (Finset.range (Fintype.card U + 1)).image
        (fun i => (nextIEdge (symmDiff I' F'))^[i] (u₀, σI u₀)) ↔ v = σI u := by
    intro u hu v; simp only [Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨i, _, hi⟩
      rw [nextIEdge_pow_symmDiff hI' hF' hc hu₀ i, Prod.mk.injEq] at hi; rw [← hi.1, hi.2]
    · intro hv; obtain ⟨i, hik, rfl⟩ := hmem_c.mp hu
      refine ⟨i, Nat.lt_succ_of_le (hik.le.trans (Finset.card_le_univ c.support)), ?_⟩
      rw [nextIEdge_pow_symmDiff hI' hF' hc hu₀ i, hv]
  have hfix_iff : ∀ u : U, ((symmDiff I' F').filter (fun d => d.1 = u)).card = 0 ↔
      u ∉ π.support := fun u => by
    constructor
    · intro hfix hup
      have hne_IF : σI u ≠ σF u := fun h =>
        Equiv.Perm.mem_support.mp hup ((matchingDiffPerm_eq_self_iff hI' hF' u).mpr h)
      exact absurd hfix (Finset.card_ne_zero_of_mem
        (Finset.mem_filter.mpr ⟨(mem_symmDiff_perf hI' hF' u _).mpr ⟨hne_IF, Or.inl rfl⟩, rfl⟩))
    · intro hnot
      have hIF : σI u = σF u := (matchingDiffPerm_eq_self_iff hI' hF' u).mp (by simpa using hnot)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ hΔ rfl; exact ((mem_symmDiff_perf hI' hF' a b).mp hΔ).1 hIF
  have hcyc_side : ∀ {u}, u ∈ π.support → u ∉ c.support →
      ∃ c' ∈ π.cycleFactorsFinset, ∃ hc' : c'.support.Nonempty,
        compLeft (symmDiff I' F') u = c'.support ∧
        ((canonicalOrderU U (canonicalFinsetMin hc')).1 < (canonicalOrderU U u₀).1 → u ∈ done) ∧
        (¬ (canonicalOrderU U (canonicalFinsetMin hc')).1 < (canonicalOrderU U u₀).1 →
          u ∉ done ∧ u ∉ c.support) := by
    intro u hu_supp huc
    let c' := π.cycleOf u
    have hc' : c' ∈ π.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hu_supp
    have huc' : u ∈ c'.support := Equiv.Perm.mem_support.mpr
      (by rw [Equiv.Perm.cycleOf_apply_self]; exact Equiv.Perm.mem_support.mp hu_supp)
    have hc'_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1
    have hne_c : c' ≠ c := fun h => huc (h ▸ huc')
    have hne_min : (canonicalOrderU U (canonicalFinsetMin hc'_cyc.nonempty_support)).1 ≠
        (canonicalOrderU U u₀).1 := fun h => by
      have h1 := (canonicalOrderU U).injective (Fin.ext h)
      have hm1 : canonicalFinsetMin hc'_cyc.nonempty_support ∈ c'.support :=
        canonicalFinsetMin_mem _
      rw [h1] at hm1
      exact Finset.disjoint_left.mp
        (Equiv.Perm.disjoint_iff_disjoint_support.mp
          (π.cycleFactorsFinset_pairwise_disjoint hc' hc hne_c)) hm1 hu₀
    have hcmp := hord c' hc' hc'_cyc.nonempty_support
    refine ⟨c', hc', hc'_cyc.nonempty_support, compLeft_eq_support hI' hF' hc' huc',
      fun hlt => hcmp.1 hlt huc', fun hn => ?_⟩
    have hgt : (canonicalOrderU U u₀).1 <
        (canonicalOrderU U (canonicalFinsetMin hc'_cyc.nonempty_support)).1 := by omega
    exact ⟨fun hd => Finset.disjoint_left.mp (hcmp.2 hgt) (Finset.mem_union_left _ hd) huc', huc⟩
  ext ⟨u, v⟩ <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · obtain ⟨hFixed, hDone, hLater⟩ := hAg u v
    by_cases hfix : ((symmDiff I' F').filter (fun d => d.1 = u)).card = 0
    · simp only [hfix, ↓reduceIte]; exact (hFixed ((hfix_iff u).mp hfix)).1
    · have hu_supp : u ∈ π.support := by_contra fun h => hfix ((hfix_iff u).mpr h)
      simp only [hfix, ↓reduceIte, hcomp_act]
      by_cases huc : u ∈ c.support
      · simp only [huc, ↓reduceIte, hactI u huc v, mem_iff_perfectEquiv hI']; exact eq_comm
      · obtain ⟨_, _, hc'_ne, hc'L, hlt_fn, hgt_fn⟩ := hcyc_side hu_supp huc
        simp only [huc, ↓reduceIte, hc'L, hc'_ne, ↓reduceDIte]
        by_cases hlt :
            (canonicalOrderU U (canonicalFinsetMin hc'_ne)).1 < (canonicalOrderU U u₀).1
        · simp only [hlt, ↓reduceIte]; exact (hDone (hlt_fn hlt)).1
        · simp only [hlt, ↓reduceIte]; obtain ⟨hn1, hn2⟩ := hgt_fn hlt
          exact (hLater hn1 hn2).1
  · obtain ⟨hFixed, hDone, hLater⟩ := hAg u v
    by_cases hfix : ((symmDiff I' F').filter (fun d => d.1 = u)).card = 0
    · simp only [hfix, ↓reduceIte]; exact (hFixed ((hfix_iff u).mp hfix)).2
    · have hu_supp : u ∈ π.support := by_contra fun h => hfix ((hfix_iff u).mpr h)
      simp only [hfix, ↓reduceIte, hcomp_act]
      by_cases huc : u ∈ c.support
      · simp only [huc, ↓reduceIte, hactI u huc v, mem_iff_perfectEquiv hF']
        refine ⟨fun ⟨hΔ, hnI⟩ => ?_, fun hv => ?_⟩
        · rcases (mem_symmDiff_perf hI' hF' u v).mp hΔ with ⟨_, rfl | rfl⟩
          · exact False.elim (hnI rfl)
          · rfl
        · refine ⟨(mem_symmDiff_perf hI' hF' u v).mpr
            ⟨(cycle_perm_eq hI' hF' hc huc).2, Or.inr hv.symm⟩, fun h => ?_⟩
          exact (cycle_perm_eq hI' hF' hc huc).2 (by rw [← h, hv])
      · obtain ⟨_, _, hc'_ne, hc'L, hlt_fn, hgt_fn⟩ := hcyc_side hu_supp huc
        simp only [huc, ↓reduceIte, hc'L, hc'_ne, ↓reduceDIte]
        by_cases hlt :
            (canonicalOrderU U (canonicalFinsetMin hc'_ne)).1 < (canonicalOrderU U u₀).1
        · simp only [hlt, ↓reduceIte]; exact (hDone (hlt_fn hlt)).2
        · simp only [hlt, ↓reduceIte]; obtain ⟨hn1, hn2⟩ := hgt_fn hlt
          exact (hLater hn1 hn2).2

end ComplementaryEncoding

end PaperLib.Computability.Complexity.BipartiteMatchingFdn.AlternatingCongestion
