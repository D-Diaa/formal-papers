/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
public import PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree

import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Bass Stable Range Two and Unimodular Row Reduction over Dedekind Domains

Establishes Bass's stable range two theorem and transitive unimodular row reduction over arbitrary
Dedekind domains `R : Type u`.

## Main results

* `bass_stable_two`: every Dedekind domain `R` satisfies `HasBassStab R`, i.e., whenever
  `Ideal.span {a, b, c} = ⊤`, there exist `s, t : R` with `Ideal.span {a + s * c, b + t * c} = ⊤`.
* `transitive_unimodular`: for every Dedekind domain `R`, every `3 ≤ N`, and every unimodular
  vector `v : Fin N → R` (`IsUnimodularVec v`), there exists an elementary matrix
  `g ∈ elemSubgroup N R` satisfying `g.1.mulVec v = Pi.single ⟨0, _⟩ 1`.
* `transitive_unimodular_sl`: for every Dedekind domain `R`, every `2 ≤ N`, and every unimodular
  vector `v : Fin N → R`, there exists `g : Matrix.SpecialLinearGroup (Fin N) R` satisfying
  `g.1.mulVec v = Pi.single ⟨0, _⟩ 1`.

## References

* H. Bass, *K-theory and stable algebra*, Publ. Math. IHÉS **22** (1964), 5–60.
* H. Bass, J. Milnor, and J.-P. Serre, *Solution of the congruence subgroup problem for
  SL_n (n ≥ 3) and Sp_{2n} (n ≥ 2)*, Publ. Math. IHÉS **33** (1967), 59–137.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, AMS, 2013, Chapter III, §1.
-/

public noncomputable section

open IsDedekindDomain Matrix
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.BassMilnorSerre.DedekindRowReduction

universe u

/-! ### 1. Bass Stable Range Two -/

private theorem exists_finset_maximal_containing {R : Type u} [CommRing R] [IsDedekindDomain R]
    {a : R} (ha : a ≠ 0) :
    ∃ S : Finset (Ideal R), (∀ P ∈ S, P.IsMaximal) ∧
      ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → a ∈ 𝔪 → 𝔪 ∈ S := by
  classical
  let I : Ideal R := Ideal.span ({a} : Set R)
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  refine ⟨(UniqueFactorizationMonoid.normalizedFactors I).toFinset, ?_, ?_⟩
  · intro P hP
    obtain ⟨hP_prime, hIP⟩ :=
      (Ideal.mem_normalizedFactors_iff hI).mp (Multiset.mem_toFinset.mp hP)
    exact hP_prime.isMaximal (ne_bot_of_le_ne_bot hI hIP)
  · intro 𝔪 h𝔪 ha𝔪
    apply Multiset.mem_toFinset.mpr
    exact (Ideal.mem_normalizedFactors_iff hI).mpr
      ⟨h𝔪.isPrime, (Ideal.span_singleton_le_iff_mem 𝔪).mpr ha𝔪⟩

private theorem exists_add_eq_one_of_disjoint_maximal {R : Type u} [CommRing R]
    {S₁ S₂ : Finset (Ideal R)} (h₁ : ∀ P ∈ S₁, P.IsMaximal) (h₂ : ∀ P ∈ S₂, P.IsMaximal)
    (hdisj : Disjoint S₁ S₂) :
    ∃ u t : R, (∀ P ∈ S₁, u ∈ P) ∧ (∀ P ∈ S₂, t ∈ P) ∧ u + t = 1 := by
  have hcop_pair : ∀ P₁ ∈ S₁, ∀ P₂ ∈ S₂, IsCoprime P₁ P₂ := by
    intro P₁ hP₁ P₂ hP₂
    have hne : P₁ ≠ P₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hP₁ (heq ▸ hP₂)
    exact Ideal.isCoprime_iff_sup_eq.mpr ((h₁ P₁ hP₁).coprime_of_ne (h₂ P₂ hP₂) hne)
  have hcop : IsCoprime (∏ P ∈ S₁, P) (∏ P ∈ S₂, P) :=
    IsCoprime.prod_left fun P₁ hP₁ ↦
      IsCoprime.prod_right fun P₂ hP₂ ↦ hcop_pair P₁ hP₁ P₂ hP₂
  obtain ⟨u, hu_prod, t, ht_prod, hut⟩ := Ideal.isCoprime_iff_exists.mp hcop
  refine ⟨u, t, ?_, ?_, hut⟩
  · intro P hP
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun Q ↦ Q) hP) hu_prod
  · intro P hP
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun Q ↦ Q) hP) ht_prod

private theorem exists_add_mul_sup_eq_top {R : Type u} [CommRing R] [IsDedekindDomain R]
    {a : R} (ha : a ≠ 0) (b c : R) (J : Ideal R)
    (hsup : Ideal.span ({a, b, c} : Set R) ⊔ J = ⊤) :
    ∃ t : R, Ideal.span ({a, b + t * c} : Set R) ⊔ J = ⊤ := by
  obtain ⟨S, hS_max, hS_mem⟩ := exists_finset_maximal_containing ha
  classical
  let S₁ : Finset (Ideal R) := S.filter fun P ↦ b ∈ P
  let S₂ : Finset (Ideal R) := S.filter fun P ↦ b ∉ P
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ hb₁ hb₂ ↦ hb₂ hb₁
  obtain ⟨u, t, hu, ht, hut⟩ := exists_add_eq_one_of_disjoint_maximal
    (fun P hP ↦ hS_max P (Finset.mem_of_mem_filter P hP))
    (fun P hP ↦ hS_max P (Finset.mem_of_mem_filter P hP)) hdisj
  refine ⟨t, ?_⟩
  by_contra hne
  obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hne
  have hspan_le : Ideal.span ({a, b + t * c} : Set R) ≤ 𝔪 := le_sup_left.trans hle
  have hJ_le : J ≤ 𝔪 := le_sup_right.trans hle
  have ha𝔪 : a ∈ 𝔪 := hspan_le (Ideal.subset_span (Set.mem_insert a _))
  have hbt𝔪 : b + t * c ∈ 𝔪 :=
    hspan_le (Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton _)))
  have h𝔪S : 𝔪 ∈ S := hS_mem 𝔪 h𝔪_max ha𝔪
  by_cases hb𝔪 : b ∈ 𝔪
  · have hu𝔪 : u ∈ 𝔪 := hu 𝔪 (Finset.mem_filter.mpr ⟨h𝔪S, hb𝔪⟩)
    have hc_eq : c = (b + t * c) - b + u * c := by
      calc c = 1 * c := (one_mul c).symm
        _ = (u + t) * c := by rw [hut]
        _ = (b + t * c) - b + u * c := by ring
    have hc𝔪 : c ∈ 𝔪 := by
      rw [hc_eq]
      exact 𝔪.add_mem (𝔪.sub_mem hbt𝔪 hb𝔪) (𝔪.mul_mem_right c hu𝔪)
    have habc_le : Ideal.span ({a, b, c} : Set R) ≤ 𝔪 := by
      rw [Ideal.span_le]
      rintro x (hxa | hxb | hxc)
      · rw [hxa]
        exact ha𝔪
      · rw [hxb]
        exact hb𝔪
      · rw [hxc]
        exact hc𝔪
    have htop_le : (⊤ : Ideal R) ≤ 𝔪 := hsup ▸ sup_le habc_le hJ_le
    exact h𝔪_max.ne_top (top_le_iff.mp htop_le)
  · have ht𝔪 : t ∈ 𝔪 := ht 𝔪 (Finset.mem_filter.mpr ⟨h𝔪S, hb𝔪⟩)
    have hb_eq : b = (b + t * c) - t * c := by ring
    apply hb𝔪
    rw [hb_eq]
    exact 𝔪.sub_mem hbt𝔪 (𝔪.mul_mem_right c ht𝔪)

/-- **Bass Stable Range Two for Dedekind Domains** (`\label{thm:bms-drr-bass}`): every Dedekind
domain `R : Type u` satisfies `HasBassStab R`. -/
theorem bass_stable_two (R : Type u) [CommRing R] [IsDedekindDomain R] :
    HasBassStab R := by
  intro a b c habc
  by_cases ha : a = 0
  · refine ⟨1, 0, ?_⟩
    rw [ha, zero_add, one_mul, zero_mul, add_zero, eq_top_iff, ← habc, Ideal.span_le]
    rintro x (hx0 | hxb | hxc)
    · rw [hx0, ha]
      exact (Ideal.span ({c, b} : Set R)).zero_mem
    · rw [hxb]
      exact Ideal.subset_span (Set.mem_insert_of_mem c (Set.mem_singleton b))
    · rw [hxc]
      exact Ideal.subset_span (Set.mem_insert c {b})
  · have hsup : Ideal.span ({a, b, c} : Set R) ⊔ ⊥ = ⊤ := by rw [sup_bot_eq, habc]
    obtain ⟨t, ht⟩ := exists_add_mul_sup_eq_top ha b c ⊥ hsup
    refine ⟨0, t, ?_⟩
    rw [zero_mul, add_zero]
    rwa [sup_bot_eq] at ht

/-! ### 2. Elementary Transvections and Unimodular Row Reduction -/

private def elTrans {R : Type u} [CommRing R] {N : ℕ} (i j : Fin N) (hij : i ≠ j) (c : R) :
    Matrix.SpecialLinearGroup (Fin N) R :=
  ⟨Matrix.transvection i j c, Matrix.det_transvection_of_ne i j hij c⟩

private theorem elTrans_mem {R : Type u} [CommRing R] {N : ℕ}
    (i j : Fin N) (hij : i ≠ j) (c : R) :
    elTrans i j hij c ∈ elemSubgroup N R :=
  mem_elemSubgroup.mpr
    ⟨steinbergGenOf N R hij c, Subtype.ext (steinbergToSpecial_gen N R hij c)⟩

private theorem sl_mul_mulVec {R : Type u} [CommRing R] {N : ℕ}
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin N) R) (v : Fin N → R) :
    (g₁ * g₂).1.mulVec v = g₁.1.mulVec (g₂.1.mulVec v) :=
  (Matrix.mulVec_mulVec v g₁.1 g₂.1).symm

private theorem elTrans_mulVec_same {R : Type u} [CommRing R] {N : ℕ}
    (i j : Fin N) (hij : i ≠ j) (c : R) (v : Fin N → R) :
    (elTrans i j hij c).1.mulVec v i = v i + c * v j := by
  change (Matrix.transvection i j c).mulVec v i = _
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  change v i + ∑ k : Fin N, Matrix.single i j c i k * v k = v i + c * v j
  rw [Finset.sum_eq_single j]
  · simp [Matrix.single]
  · intro k _ hkj
    simp [Matrix.single, hkj.symm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private theorem elTrans_mulVec_of_ne {R : Type u} [CommRing R] {N : ℕ}
    (i j : Fin N) (hij : i ≠ j) (c : R) (v : Fin N → R) {m : Fin N} (hm : m ≠ i) :
    (elTrans i j hij c).1.mulVec v m = v m := by
  change (Matrix.transvection i j c).mulVec v m = _
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  change v m + ∑ k : Fin N, Matrix.single i j c m k * v k = v m
  rw [Finset.sum_eq_zero]
  · exact add_zero (v m)
  · intro k _
    simp [Matrix.single, Ne.symm hm]

private theorem span_range_mulVec_eq_top {R : Type u} [CommRing R] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) R) {v : Fin N → R}
    (hv : Ideal.span (Set.range v) = ⊤) :
    Ideal.span (Set.range (g.1.mulVec v)) = ⊤ := by
  rw [eq_top_iff, ← hv, Ideal.span_le]
  rintro _ ⟨k, rfl⟩
  have hvk : v k = ((g⁻¹).1.mulVec (g.1.mulVec v)) k := by
    rw [← sl_mul_mulVec, inv_mul_cancel]
    exact (congrFun (Matrix.one_mulVec v) k).symm
  rw [hvk]
  change (∑ j : Fin N, (g⁻¹).1 k j * (g.1.mulVec v) j) ∈ Ideal.span (Set.range (g.1.mulVec v))
  exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

private theorem exists_mulVec_first_ne_zero {R : Type u} [CommRing R] [Nontrivial R]
    {N : ℕ} (hN : 1 ≤ N) (v : Fin N → R) (hv : Ideal.span (Set.range v) = ⊤) :
    ∃ g ∈ elemSubgroup N R,
      (g.1.mulVec v) ⟨0, hN⟩ ≠ 0 ∧ Ideal.span (Set.range (g.1.mulVec v)) = ⊤ := by
  let i0 : Fin N := ⟨0, hN⟩
  by_cases hv0 : v i0 = 0
  · have hex : ∃ j : Fin N, v j ≠ 0 := by
      by_contra hall
      have hall' : ∀ j : Fin N, v j = 0 := fun j ↦ not_ne_iff.mp fun h ↦ hall ⟨j, h⟩
      have hbot : Ideal.span (Set.range v) = ⊥ := by
        rw [Ideal.span_eq_bot]
        rintro _ ⟨j, rfl⟩
        exact hall' j
      exact top_ne_bot (hv.symm.trans hbot)
    obtain ⟨j, hj⟩ := hex
    have hi0j : i0 ≠ j := fun h ↦ hj (h ▸ hv0)
    let g : Matrix.SpecialLinearGroup (Fin N) R := elTrans i0 j hi0j 1
    refine ⟨g, elTrans_mem i0 j hi0j 1, ?_, span_range_mulVec_eq_top g hv⟩
    rw [elTrans_mulVec_same, hv0, zero_add, one_mul]
    exact hj
  · refine ⟨1, Subgroup.one_mem _, ?_, ?_⟩
    · change ((1 : Matrix (Fin N) (Fin N) R).mulVec v) i0 ≠ 0
      rwa [Matrix.one_mulVec]
    · change Ideal.span (Set.range ((1 : Matrix (Fin N) (Fin N) R).mulVec v)) = ⊤
      rwa [Matrix.one_mulVec]

private def prefixCoordSet {R : Type u} {N : ℕ} (k : ℕ) (u : Fin N → R) : Set R :=
  {x : R | ∃ j : Fin N, j.1 < k ∧ u j = x}

private theorem exists_mulVec_span_pair_eq_top {R : Type u} [CommRing R] [IsDedekindDomain R]
    {N : ℕ} (hN : 3 ≤ N) (w : Fin N → R) (hw0 : w ⟨0, by omega⟩ ≠ 0)
    (hw : Ideal.span (Set.range w) = ⊤) :
    ∃ g ∈ elemSubgroup N R,
      Ideal.span ({(g.1.mulVec w) ⟨0, by omega⟩, (g.1.mulVec w) ⟨1, by omega⟩} : Set R) = ⊤ := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hfold : ∀ d : ℕ, d ≤ N - 2 →
      ∃ g ∈ elemSubgroup N R,
        (g.1.mulVec w) i0 = w i0 ∧
          Ideal.span (prefixCoordSet (N - d) (g.1.mulVec w)) = ⊤ := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨1, Subgroup.one_mem _, ?_, ?_⟩
      · change ((1 : Matrix (Fin N) (Fin N) R).mulVec w) i0 = w i0
        rw [Matrix.one_mulVec]
      · change Ideal.span (prefixCoordSet (N - 0) ((1 : Matrix (Fin N) (Fin N) R).mulVec w)) = ⊤
        rw [Nat.sub_zero, Matrix.one_mulVec]
        have hset : prefixCoordSet N w = Set.range w := by
          ext x
          simp [prefixCoordSet]
        rwa [hset]
    | succ d ih =>
      intro hd
      obtain ⟨g, hg_mem, hg0, hspan⟩ := ih (by omega)
      let k : ℕ := N - (d + 1)
      have hk2 : 2 ≤ k := by omega
      have hkN : k < N := by omega
      have hNd : N - d = k + 1 := by omega
      rw [hNd] at hspan
      let u : Fin N → R := g.1.mulVec w
      let jk : Fin N := ⟨k, hkN⟩
      let tailSet : Set R := {x : R | ∃ j : Fin N, 2 ≤ j.1 ∧ j.1 < k ∧ u j = x}
      have hunion_succ : prefixCoordSet (k + 1) u =
          ({u i0, u i1, u jk} : Set R) ∪ tailSet := by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hj_cases : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = k ∨ (2 ≤ j.1 ∧ j.1 < k) := by omega
          rcases hj_cases with hj0 | hj1 | hjk | hj_mid
          · left
            have hjeq : j = i0 := Fin.ext hj0
            rw [hjeq]
            exact Set.mem_insert _ _
          · left
            have hjeq : j = i1 := Fin.ext hj1
            rw [hjeq]
            exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          · left
            have hjeq : j = jk := Fin.ext hjk
            rw [hjeq]
            exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          · right
            exact ⟨j, hj_mid.1, hj_mid.2, rfl⟩
        · rintro (hx3 | ⟨j, _, hjk, rfl⟩)
          · rcases hx3 with rfl | rfl | rfl
            · exact ⟨i0, Nat.zero_lt_succ k, rfl⟩
            · have h1lt : i1.1 < k + 1 := by
                change 1 < k + 1
                omega
              exact ⟨i1, h1lt, rfl⟩
            · exact ⟨jk, Nat.lt_succ_self k, rfl⟩
          · exact ⟨j, by omega, rfl⟩
      have hsup : Ideal.span ({u i0, u i1, u jk} : Set R) ⊔ Ideal.span tailSet = ⊤ := by
        rw [← Ideal.span_union, ← hunion_succ]
        exact hspan
      have hu0 : u i0 ≠ 0 := by
        change (g.1.mulVec w) i0 ≠ 0
        rwa [hg0]
      obtain ⟨t, ht⟩ := exists_add_mul_sup_eq_top hu0 (u i1) (u jk) (Ideal.span tailSet) hsup
      have hi1k : i1 ≠ jk := by
        intro heq
        have hval : (1 : ℕ) = k := congrArg Fin.val heq
        omega
      have hi01 : i0 ≠ i1 := by
        intro heq
        have hval : (0 : ℕ) = 1 := congrArg Fin.val heq
        omega
      let E : Matrix.SpecialLinearGroup (Fin N) R := elTrans i1 jk hi1k t
      refine ⟨E * g, Subgroup.mul_mem _ (elTrans_mem i1 jk hi1k t) hg_mem, ?_, ?_⟩
      · rw [sl_mul_mulVec, elTrans_mulVec_of_ne i1 jk hi1k t u hi01]
        exact hg0
      · rw [sl_mul_mulVec]
        let u' : Fin N → R := E.1.mulVec u
        have hu'0 : u' i0 = u i0 := elTrans_mulVec_of_ne i1 jk hi1k t u hi01
        have hu'1 : u' i1 = u i1 + t * u jk := elTrans_mulVec_same i1 jk hi1k t u
        have htail_eq : {x : R | ∃ j : Fin N, 2 ≤ j.1 ∧ j.1 < k ∧ u' j = x} = tailSet := by
          ext x
          constructor
          · rintro ⟨j, hj2, hjk, rfl⟩
            have hj1 : j ≠ i1 := by
              intro heq
              have hval : j.1 = 1 := congrArg Fin.val heq
              omega
            have hu'j : u' j = u j := elTrans_mulVec_of_ne i1 jk hi1k t u hj1
            exact ⟨j, hj2, hjk, hu'j.symm⟩
          · rintro ⟨j, hj2, hjk, rfl⟩
            have hj1 : j ≠ i1 := by
              intro heq
              have hval : j.1 = 1 := congrArg Fin.val heq
              omega
            have hu'j : u' j = u j := elTrans_mulVec_of_ne i1 jk hi1k t u hj1
            exact ⟨j, hj2, hjk, hu'j⟩
        have hunion_k : prefixCoordSet k u' = ({u' i0, u' i1} : Set R) ∪ tailSet := by
          rw [← htail_eq]
          ext x
          constructor
          · rintro ⟨j, hjk, rfl⟩
            have hj_cases : j.1 = 0 ∨ j.1 = 1 ∨ (2 ≤ j.1 ∧ j.1 < k) := by omega
            rcases hj_cases with hj0 | hj1 | hj_mid
            · left
              have hjeq : j = i0 := Fin.ext hj0
              rw [hjeq]
              exact Set.mem_insert _ _
            · left
              have hjeq : j = i1 := Fin.ext hj1
              rw [hjeq]
              exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
            · right
              exact ⟨j, hj_mid.1, hj_mid.2, rfl⟩
          · rintro (hx2 | ⟨j, _, hjk, rfl⟩)
            · rcases hx2 with rfl | rfl
              · have h0lt : i0.1 < k := by
                  change 0 < k
                  omega
                exact ⟨i0, h0lt, rfl⟩
              · have h1lt : i1.1 < k := by
                  change 1 < k
                  omega
                exact ⟨i1, h1lt, rfl⟩
            · exact ⟨j, hjk, rfl⟩
        change Ideal.span (prefixCoordSet k u') = ⊤
        rw [hunion_k, Ideal.span_union, hu'0, hu'1]
        exact ht
  obtain ⟨g, hg_mem, _, hspan2⟩ := hfold (N - 2) le_rfl
  have hN2 : N - (N - 2) = 2 := by omega
  rw [hN2] at hspan2
  refine ⟨g, hg_mem, ?_⟩
  have hset2 : prefixCoordSet 2 (g.1.mulVec w) =
      ({(g.1.mulVec w) i0, (g.1.mulVec w) i1} : Set R) := by
    ext x
    constructor
    · rintro ⟨j, hj2, rfl⟩
      have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases hj01 with hj0 | hj1
      · have hjeq : j = i0 := Fin.ext hj0
        rw [hjeq]
        exact Set.mem_insert _ _
      · have hjeq : j = i1 := Fin.ext hj1
        rw [hjeq]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rintro (rfl | rfl)
      · exact ⟨i0, Nat.zero_lt_two, rfl⟩
      · exact ⟨i1, Nat.one_lt_two, rfl⟩
  rwa [← hset2]

private theorem exists_clear_non_first {R : Type u} [CommRing R] {N : ℕ} (hN : 1 ≤ N)
    (u : Fin N → R) (hu0 : u ⟨0, hN⟩ = 1) :
    ∃ g ∈ elemSubgroup N R,
      g.1.mulVec u = Pi.single ⟨0, hN⟩ (1 : R) := by
  let i0 : Fin N := ⟨0, hN⟩
  have hclear : ∀ k : ℕ, k ≤ N →
      ∃ g ∈ elemSubgroup N R,
        (g.1.mulVec u) i0 = 1 ∧
          ∀ j : Fin N, 0 < j.1 → j.1 < k → (g.1.mulVec u) j = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, Subgroup.one_mem _, ?_, ?_⟩
      · change ((1 : Matrix (Fin N) (Fin N) R).mulVec u) i0 = 1
        rwa [Matrix.one_mulVec]
      · intro j hj0 hjk
        omega
    | succ k ih =>
      intro hk
      obtain ⟨g, hg_mem, hg0, hgk⟩ := ih (by omega)
      by_cases hk0 : k = 0
      · refine ⟨g, hg_mem, hg0, ?_⟩
        intro j hj0 hjk
        omega
      · let jk : Fin N := ⟨k, hk⟩
        have hjk0 : jk ≠ i0 := fun h ↦ hk0 (congrArg Fin.val h)
        let v : Fin N → R := g.1.mulVec u
        let E : Matrix.SpecialLinearGroup (Fin N) R := elTrans jk i0 hjk0 (-v jk)
        refine ⟨E * g, Subgroup.mul_mem _ (elTrans_mem jk i0 hjk0 (-v jk)) hg_mem, ?_, ?_⟩
        · rw [sl_mul_mulVec, elTrans_mulVec_of_ne jk i0 hjk0 (-v jk) v hjk0.symm]
          exact hg0
        · intro j hj0 hjk1
          by_cases hjeq : j = jk
          · rw [hjeq, sl_mul_mulVec, elTrans_mulVec_same]
            calc (g.1.mulVec u) jk + -v jk * (g.1.mulVec u) i0
                = v jk + -v jk * 1 := congrArg (v jk + -v jk * ·) hg0
              _ = 0 := by ring
          · rw [sl_mul_mulVec, elTrans_mulVec_of_ne jk i0 hjk0 (-v jk) v hjeq]
            have hjval_ne : j.1 ≠ k := fun hv ↦ hjeq (Fin.ext hv)
            exact hgk j hj0 (by omega)
  obtain ⟨g, hg_mem, hg0, hgN⟩ := hclear N le_rfl
  refine ⟨g, hg_mem, ?_⟩
  ext j
  by_cases hj : j = i0
  · rw [hj, hg0, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj]
    have hj_pos : 0 < j.1 := by
      by_contra hle
      have hj0 : j.1 = 0 := by omega
      exact hj (Fin.ext hj0)
    exact hgN j hj_pos j.2

/-- **Transitive Elementary Unimodular Row Reduction (`3 ≤ N`)** (`\label{thm:bms-drr-unimod}`):
over any Dedekind domain `R : Type u` and rank `3 ≤ N`, the elementary subgroup `elemSubgroup N R`
acts transitively on unimodular vectors `IsUnimodularVec v`. -/
theorem transitive_unimodular (R : Type u) [CommRing R] [IsDedekindDomain R]
    {N : ℕ} (hN : 3 ≤ N) (v : Fin N → R) (hv : IsUnimodularVec v) :
    ∃ g ∈ elemSubgroup N R,
      g.1.mulVec v = Pi.single ⟨0, by omega⟩ (1 : R) := by
  have hv_span : Ideal.span (Set.range v) = ⊤ := (isUnimodularVec_iff v).mp hv
  obtain ⟨g₀, hg₀_mem, hg₀_ne, hg₀_span⟩ := exists_mulVec_first_ne_zero (by omega) v hv_span
  obtain ⟨g₁, hg₁_mem, hg₁_pair⟩ :=
    exists_mulVec_span_pair_eq_top hN (g₀.1.mulVec v) hg₀_ne hg₀_span
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  let u : Fin N → R := (g₁ * g₀).1.mulVec v
  have hu_pair : Ideal.span ({u i0, u i1} : Set R) = ⊤ := by
    change Ideal.span ({((g₁ * g₀).1.mulVec v) i0, ((g₁ * g₀).1.mulVec v) i1} : Set R) = ⊤
    rwa [sl_mul_mulVec]
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp ((Ideal.eq_top_iff_one _).mp hu_pair)
  have hi20 : i2 ≠ i0 := by
    intro heq
    have hval : (2 : ℕ) = 0 := congrArg Fin.val heq
    omega
  have hi21 : i2 ≠ i1 := by
    intro heq
    have hval : (2 : ℕ) = 1 := congrArg Fin.val heq
    omega
  have hi02 : i0 ≠ i2 := hi20.symm
  let E₁ : Matrix.SpecialLinearGroup (Fin N) R := elTrans i2 i0 hi20 ((1 - u i2) * x)
  let E₂ : Matrix.SpecialLinearGroup (Fin N) R := elTrans i2 i1 hi21 ((1 - u i2) * y)
  let u₁ : Fin N → R := (E₂ * E₁).1.mulVec u
  have hu₁2 : u₁ i2 = 1 := by
    change ((E₂ * E₁).1.mulVec u) i2 = 1
    rw [sl_mul_mulVec, elTrans_mulVec_same, elTrans_mulVec_same,
      elTrans_mulVec_of_ne i2 i0 hi20 _ u hi21.symm]
    calc u i2 + (1 - u i2) * x * u i0 + (1 - u i2) * y * u i1
        = u i2 + (1 - u i2) * (x * u i0 + y * u i1) := by ring
      _ = u i2 + (1 - u i2) * 1 := by rw [hxy]
      _ = 1 := by ring
  let E₃ : Matrix.SpecialLinearGroup (Fin N) R := elTrans i0 i2 hi02 (1 - u₁ i0)
  let u₂ : Fin N → R := E₃.1.mulVec u₁
  have hu₂0 : u₂ i0 = 1 := by
    change (E₃.1.mulVec u₁) i0 = 1
    rw [elTrans_mulVec_same, hu₁2]
    ring
  obtain ⟨g₃, hg₃_mem, hg₃⟩ := exists_clear_non_first (by omega) u₂ hu₂0
  refine ⟨g₃ * E₃ * (E₂ * E₁) * (g₁ * g₀), ?_, ?_⟩
  · refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hg₃_mem ?_) ?_) ?_
    · exact elTrans_mem i0 i2 hi02 (1 - u₁ i0)
    · exact Subgroup.mul_mem _ (elTrans_mem i2 i1 hi21 ((1 - u i2) * y))
        (elTrans_mem i2 i0 hi20 ((1 - u i2) * x))
    · exact Subgroup.mul_mem _ hg₁_mem hg₀_mem
  · rw [sl_mul_mulVec, sl_mul_mulVec, sl_mul_mulVec]
    exact hg₃

private theorem exists_sl2_mulVec_single_one {R : Type u} [CommRing R]
    (v : Fin 2 → R) (hv : IsUnimodularVec v) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) R,
      g.1.mulVec v = Pi.single (0 : Fin 2) (1 : R) := by
  have hrange : Set.range v = ({v 0, v 1} : Set R) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hv_pair : Ideal.span ({v 0, v 1} : Set R) = ⊤ := by
    simpa only [isUnimodularVec_iff, hrange] using hv
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp ((Ideal.eq_top_iff_one _).mp hv_pair)
  let M : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![x, y], ![-v 1, v 0]]
  have hdet : M.det = 1 := by
    have h := Matrix.det_fin_two M
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    rw [h]
    calc x * v 0 - y * (-v 1) = x * v 0 + y * v 1 := by ring
      _ = 1 := hxy
  refine ⟨⟨M, hdet⟩, ?_⟩
  ext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change M.mulVec v 0 = (Pi.single (0 : Fin 2) (1 : R) : Fin 2 → R) 0
    rw [Pi.single_eq_same]
    change (∑ j : Fin 2, M 0 j * v j) = 1
    rw [Fin.sum_univ_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact hxy
  · change M.mulVec v 1 = (Pi.single (0 : Fin 2) (1 : R) : Fin 2 → R) 1
    rw [Pi.single_eq_of_ne (by decide)]
    change (∑ j : Fin 2, M 1 j * v j) = 0
    rw [Fin.sum_univ_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- **Transitive `SL_N(R)` Unimodular Row Reduction (`2 ≤ N`)** (`\label{thm:bms-drr-sl-unimod}`):
over any Dedekind domain `R : Type u` and rank `2 ≤ N`, `Matrix.SpecialLinearGroup (Fin N) R` acts
transitively on unimodular vectors `IsUnimodularVec v`. -/
theorem transitive_unimodular_sl (R : Type u) [CommRing R] [IsDedekindDomain R]
    {N : ℕ} (hN : 2 ≤ N) (v : Fin N → R) (hv : IsUnimodularVec v) :
    ∃ g : Matrix.SpecialLinearGroup (Fin N) R,
      g.1.mulVec v = Pi.single ⟨0, by omega⟩ (1 : R) := by
  by_cases hN2 : N = 2
  · subst hN2
    exact exists_sl2_mulVec_single_one v hv
  · obtain ⟨g, _, hg⟩ := transitive_unimodular R (by omega) v hv
    exact ⟨g, hg⟩

end PaperLib.Algebra.KTheory.BassMilnorSerre.DedekindRowReduction

end

