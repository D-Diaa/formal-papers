/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.TwoSumDecomposition.Decomposition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Excluded-Minor Reduction and Non-Vacuity Witnesses for Two-Sum Decomposition

This module derives the excluded-minor representability reduction from Oxley's Tutte `2`-separation
decomposition theorem (`PaperLib.Combinatorics.Matroid.TwoSumDecomposition.Decomposition`), proving
that every finite matroid on at most `3` elements is linearly representable over every division ring
`K` and hence every minor-minimal non-`K`-representable finite matroid is Tutte `3`-connected on at
`4` elements, together with the non-vacuity witness `W₄ = U_{1,3} ⊕₂ U_{2,3}` and sharpness
witness `D₄ = U_{1,2} ⊕ U_{1,2}`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Matroid.twoSumFourVecMatroid`: the `4`-element rank-`2` vector matroid over `K`
  realizing `U_{1,3} ⊕₂ U_{2,3}`.

## Main results

- `PaperLib.Matroid.isRepresentableOver_of_ncard_le_three`,
  `PaperLib.Matroid.threeConnected_of_minimal_not_isRepresentableOver`: representability of all
  finite matroids on at most `3` elements over every division ring `K`, and reduction of
  minor-minimal non-`K`-representable finite matroids to Tutte `3`-connectedness.
- `PaperLib.Matroid.twoSumFourVecMatroid_props`,
  `PaperLib.Matroid.twoSumFourVecMatroid_minor_factors_isIso`,
  `PaperLib.Matroid.disjointSum_unifOn_one_two_isTutteSeparation_two`,
  `PaperLib.Matroid.disjointSum_unifOn_one_two_not_isIso_twoSumSum`: non-vacuity and sharpness
  of connectedness for Tutte `2`-separation decomposition.

## References

- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, Section 7.1 and
  Proposition 8.3.1, `doi:10.1093/acprof:oso/9780198566946.001.0001`, ISBN 9780198566946.
-/

public section

open Set Function

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 4. Application to Minor-Minimal Non-Representable Matroids and Witnesses -/

section ExcludedMinorReduction

variable {α : Type*}

private lemma indep_of_rk_eq_ncard {α : Type*} {M : Matroid α} {I : Set α}
    (hIfin : I.Finite) (hIE : I ⊆ M.E) (heq : M.rk I = I.ncard) : M.Indep I := by
  obtain ⟨B, hB⟩ := M.exists_isBasis I
  exact (eq_of_subset_of_ncard_le hB.subset (by rw [← hB.rk_eq_ncard, heq]) hIfin) ▸ hB.indep

private lemma iso_image_singleton {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {a : α} (ha : a ∈ M.E) : e.image {a} = {(e.toEquiv ⟨a, ha⟩).1} := by
  ext z; rw [Iso.image_def]
  constructor
  · rintro ⟨w, ⟨⟨u, hu⟩, rfl, rfl⟩, rfl⟩; rfl
  · rintro rfl; exact ⟨e.toEquiv ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl, rfl⟩, rfl⟩

private lemma iso_isNonloop_of_singleton {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {a : α} {b : β} (ha : a ∈ M.E) (heq : e.image {a} = {b}) :
    N.IsNonloop b ↔ M.IsNonloop a := by
  rw [← indep_singleton, ← indep_singleton, ← heq, e.indep_image_iff (singleton_subset_iff.mpr ha)]

private lemma iso_isColoop_of_singleton {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {a : α} {b : β} (ha : a ∈ M.E) (heq : e.image {a} = {b}) :
    N.IsColoop b ↔ M.IsColoop a := by
  rw [← dual_isLoop_iff_isColoop, ← M.dual_isLoop_iff_isColoop]
  have hb : b ∈ N.E := (heq ▸ e.image_subset_ground {a}) (mem_singleton b)
  rw [← M.dual.not_isNonloop_iff ha, ← N.dual.not_isNonloop_iff hb]
  change ¬ N✶.IsNonloop b ↔ ¬ M✶.IsNonloop a
  have himg : e.dual.image {a} = {b} := by
    rw [e.dual_image]; exact heq
  rw [iso_isNonloop_of_singleton e.dual ha himg]

/-- **Representability of Small Matroids**: every finite matroid `M` on `α` with `M.E.ncard ≤ 3`
is linearly representable over every division ring `K`. -/
theorem isRepresentableOver_of_ncard_le_three (K : Type*) [DivisionRing K]
    {M : Matroid α} [M.Finite] (hcard : M.E.ncard ≤ 3) : M.IsRepresentableOver K := by
  classical
  suffices h : ∀ n ≤ 3, ∀ (N : Matroid α) [N.Finite], N.E.ncard = n → N.IsRepresentableOver K from
    h M.E.ncard hcard M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn N _ hNcard
    by_cases hconn : N.Connected
    · have := hconn
      interval_cases n
      · have hE : N.E = ∅ := (ncard_eq_zero N.ground_finite).mp hNcard
        have heq : N = freeOn (∅ : Set α) := ext_indep (by simp [hE]) fun I hIE ↦ by
          have : I = ∅ := subset_empty_iff.mp (hE ▸ hIE)
          subst this; simp
        rw [heq]; exact isRepresentableOver_freeOn K ∅
      · obtain ⟨e, he_eq⟩ := ncard_eq_one.mp hNcard
        by_cases hnl : N.IsNonloop e
        · let v : α → K := fun _ ↦ 1
          have heq : N = vectorMatroid K v {e} := ext_indep (by simp [he_eq]) fun I hIE ↦ by
            rw [he_eq] at hIE
            rcases subset_singleton_iff_eq.mp hIE with rfl | rfl
            · simp
            · rw [indep_singleton, vectorMatroid_indep_iff_linearIndepOn,
                and_iff_right (singleton_subset_iff.mpr (mem_singleton e)),
                linearIndepOn_singleton_iff]
              exact iff_of_true hnl one_ne_zero
          exact IsRepresentableOver.of_vectorMatroid (he_eq ▸ heq)
        · let v : α → K := fun _ ↦ 0
          have heq : N = vectorMatroid K v {e} := ext_indep (by simp [he_eq]) fun I hIE ↦ by
            rw [he_eq] at hIE
            rcases subset_singleton_iff_eq.mp hIE with rfl | rfl
            · simp
            · rw [indep_singleton, vectorMatroid_indep_iff_linearIndepOn,
                and_iff_right (singleton_subset_iff.mpr (mem_singleton e)),
                linearIndepOn_singleton_iff]
              exact iff_of_false hnl (by simp [v])
          exact IsRepresentableOver.of_vectorMatroid (he_eq ▸ heq)
      · obtain ⟨a, b, hab, hE⟩ := ncard_eq_two.mp hNcard
        have hnt : N.E.Nontrivial :=
          ⟨a, hE ▸ mem_insert a {b}, b, hE ▸ mem_insert_of_mem a rfl, hab⟩
        obtain ⟨hnla, hnca⟩ :=
          isNonloop_and_not_isColoop_of_connected_of_nontrivial hnt (hE ▸ mem_insert a {b})
        obtain ⟨hnlb, _⟩ := isNonloop_and_not_isColoop_of_connected_of_nontrivial hnt
          (hE ▸ mem_insert_of_mem a (mem_singleton b))
        have hnot_ab : ¬ N.Indep {a, b} := by
          intro hind
          have hbase : N.IsBase {a, b} := hind.isBase_of_ground_subset_closure (by
            rw [hE]; exact N.subset_closure {a, b} (hE ▸ Subset.rfl))
          have hcol : N.IsColoop a := isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ by
            have hBeq : B = {a, b} := eq_of_subset_of_ncard_le (hE ▸ hB.subset_ground)
              (by rw [hB.ncard_eq_rank, ← hbase.ncard_eq_rank]) (finite_singleton b |>.insert a)
            exact hBeq ▸ mem_insert a {b}
          exact hnca hcol
        let v : α → K := fun _ ↦ 1
        have hnot_li : ¬ LinearIndepOn K v {a, b} := by
          intro hli
          let c : ({a, b} : Set α) →₀ K :=
            Finsupp.single ⟨a, mem_insert a _⟩ 1 - Finsupp.single ⟨b, mem_insert_of_mem a rfl⟩ 1
          have hc0 : Finsupp.linearCombination K (fun x : ({a, b} : Set α) ↦ v x.1) c = 0 := by
            simp [c, v]
          have hzero := (linearIndependent_iff.mp hli) c hc0
          have hval := congr_arg (fun f : ({a, b} : Set α) →₀ K ↦ f ⟨a, mem_insert a _⟩) hzero
          have hne : (⟨a, mem_insert a _⟩ : ({a, b} : Set α)) ≠ ⟨b, mem_insert_of_mem a rfl⟩ :=
            fun h ↦ hab (congr_arg Subtype.val h)
          simp [c, hne] at hval
        have heq : N = vectorMatroid K v {a, b} := ext_indep (by simp [hE]) fun I hIE ↦ by
          rw [hE] at hIE
          rw [vectorMatroid_indep_iff_linearIndepOn, and_iff_right hIE]
          by_cases haI : a ∈ I <;> by_cases hbI : b ∈ I
          · have hIab : I = {a, b} :=
              Subset.antisymm hIE (insert_subset haI (singleton_subset_iff.mpr hbI))
            subst hIab; exact iff_of_false hnot_ab hnot_li
          · have hIa : I = {a} := Subset.antisymm
              (fun z hz ↦ (hIE hz).elim (fun h ↦ h) fun h ↦ absurd (h ▸ hz) hbI)
              (singleton_subset_iff.mpr haI)
            subst hIa; exact iff_of_true hnla.indep (LinearIndepOn.singleton one_ne_zero)
          · have hIb : I = {b} := Subset.antisymm
              (fun z hz ↦ (hIE hz).elim (fun h ↦ absurd (h ▸ hz) haI) fun h ↦ h)
              (singleton_subset_iff.mpr hbI)
            subst hIb; exact iff_of_true hnlb.indep (LinearIndepOn.singleton one_ne_zero)
          · have hI0 : I = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz ↦
              (hIE hz).elim (fun h ↦ haI (h ▸ hz)) (fun h ↦ hbI (h ▸ hz))
            subst hI0; simp
        exact IsRepresentableOver.of_vectorMatroid (hE ▸ heq)
      · obtain ⟨a, b, c, hab, hac, hbc, hE⟩ := ncard_eq_three.mp hNcard
        have hnt : N.E.Nontrivial :=
          ⟨a, hE ▸ mem_insert a _, b, hE ▸ mem_insert_of_mem a (mem_insert b _), hab⟩
        obtain ⟨hnla, hnca⟩ :=
          isNonloop_and_not_isColoop_of_connected_of_nontrivial hnt (hE ▸ mem_insert a _)
        obtain ⟨hnlb, hncb⟩ := isNonloop_and_not_isColoop_of_connected_of_nontrivial hnt
          (hE ▸ mem_insert_of_mem a (mem_insert b _))
        obtain ⟨hnlc, hncc⟩ := isNonloop_and_not_isColoop_of_connected_of_nontrivial hnt
          (hE ▸ mem_insert_of_mem a (mem_insert_of_mem b rfl))
        have hrk_ge : 1 ≤ N.rank := by
          have h1 : N.rk {a} = 1 := by rw [hnla.indep.rk_eq_ncard, ncard_singleton]
          exact h1 ▸ N.rk_le_rank {a}
        have hrk_le : N.rank ≤ 2 := by
          by_contra hgt
          have hrk3 : N.rank = 3 := by
            have := N.rk_le_ncard N.ground_finite
            rw [rk_ground, hNcard] at this
            omega
          have hNE_ind : N.Indep N.E :=
            indep_of_rk_eq_ncard N.ground_finite Subset.rfl (by rw [rk_ground, hrk3, hNcard])
          have hNE_base : N.IsBase N.E :=
            hNE_ind.isBase_of_ground_subset_closure (N.subset_closure N.E Subset.rfl)
          have hcol : N.IsColoop a := isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ by
            have hBeq : B = N.E := eq_of_subset_of_ncard_le hB.subset_ground
              (by rw [hB.ncard_eq_rank, hrk3, hNcard]) N.ground_finite
            exact hBeq ▸ hE ▸ mem_insert a _
          exact hnca hcol
        rcases (by omega : N.rank = 1 ∨ N.rank = 2) with hrk1 | hrk2
        · let v : α → K := fun _ ↦ 1
          have heq : N = vectorMatroid K v {a, b, c} := ext_indep (by simp [hE]) fun I hIE ↦ by
            rw [hE] at hIE
            have hIfin : I.Finite := N.ground_finite.subset (hE ▸ hIE)
            have hN_iff : N.Indep I ↔ I.ncard ≤ 1 := by
              constructor
              · intro hI; rw [← hI.rk_eq_ncard, ← hrk1]; exact N.rk_le_rank I
              · intro hle
                rcases (ncard_le_one_iff_eq hIfin).mp hle with rfl | ⟨x, rfl⟩
                · exact N.empty_indep
                · have hxE : x ∈ ({a, b, c} : Set α) := hIE (mem_singleton x)
                  rcases hxE with rfl | rfl | rfl
                  · exact hnla.indep
                  · exact hnlb.indep
                  · exact hnlc.indep
            have hV_iff : (vectorMatroid K v {a, b, c}).Indep I ↔ I.ncard ≤ 1 := by
              rw [vectorMatroid_indep_iff_linearIndepOn, and_iff_right hIE]
              constructor
              · intro hli
                by_contra! hgt
                obtain ⟨x, y, hxI, hyI, hxy⟩ := (one_lt_ncard_iff hIfin).mp hgt
                let d : I →₀ K := Finsupp.single ⟨x, hxI⟩ 1 - Finsupp.single ⟨y, hyI⟩ 1
                have hd0 : Finsupp.linearCombination K (fun z : I ↦ v z.1) d = 0 := by
                  simp [d, v]
                have hzero := (linearIndependent_iff.mp hli) d hd0
                have hval := congr_arg (fun f : I →₀ K ↦ f ⟨x, hxI⟩) hzero
                have hne : (⟨x, hxI⟩ : I) ≠ ⟨y, hyI⟩ := fun h ↦ hxy (congr_arg Subtype.val h)
                simp [d, hne] at hval
              · intro hle
                rcases (ncard_le_one_iff_eq hIfin).mp hle with rfl | ⟨x, rfl⟩
                · exact linearIndepOn_empty K v
                · exact LinearIndepOn.singleton one_ne_zero
            exact hN_iff.trans hV_iff.symm
          exact IsRepresentableOver.of_vectorMatroid (hE ▸ heq)
        · let v : α → Fin 2 → K :=
            fun x ↦ if x = a then ![1, 0] else if x = b then ![0, 1] else ![1, 1]
          have hv_ne (x : α) : v x ≠ 0 := by
            intro h0
            by_cases hxa : x = a
            · exact (one_ne_zero (α := K)) (by simpa [v, hxa] using congr_fun h0 0)
            · by_cases hxb : x = b
              · exact (one_ne_zero (α := K)) (by simpa [v, hxa, hxb, hab.symm] using congr_fun h0 1)
              · exact (one_ne_zero (α := K)) (by simpa [v, hxa, hxb] using congr_fun h0 0)
          have heq : N = vectorMatroid K v {a, b, c} := ext_indep (by simp [hE]) fun I hIE ↦ by
            rw [hE] at hIE
            have hIfin : I.Finite := N.ground_finite.subset (hE ▸ hIE)
            have hN_iff : N.Indep I ↔ I.ncard ≤ 2 := by
              constructor
              · intro hI; rw [← hI.rk_eq_ncard, ← hrk2]; exact N.rk_le_rank I
              · intro hle
                rcases le_or_gt I.ncard 1 with h1 | h2
                · rcases (ncard_le_one_iff_eq hIfin).mp h1 with rfl | ⟨x, rfl⟩
                  · exact N.empty_indep
                  · rcases hIE (mem_singleton x) with rfl | rfl | rfl
                    · exact hnla.indep
                    · exact hnlb.indep
                    · exact hnlc.indep
                · have hI2 : I.ncard = 2 := by omega
                  have hsplit := ncard_inter_add_ncard_sdiff_eq_ncard N.E I N.ground_finite
                  rw [inter_eq_self_of_subset_right (hE ▸ hIE), hNcard, hI2] at hsplit
                  obtain ⟨z, hz_eq⟩ := ncard_eq_one.mp (by omega : (N.E \ I).ncard = 1)
                  have hzE : z ∈ N.E := (hz_eq ▸ mem_singleton z).1
                  have hI_eq : I = N.E \ {z} := by
                    have hsub : N.E \ (N.E \ I) = I := sdiff_sdiff_cancel_left (hE ▸ hIE)
                    rw [← hsub, hz_eq]
                  have hz_nc : ¬ N.IsColoop z := by
                    rw [hE] at hzE
                    rcases hzE with rfl | rfl | rfl <;> assumption
                  have hdel := deleteElem_rank_eq_of_not_isColoop hz_nc
                  rw [← rk_ground, delete_ground, delete_rk_eq, Set.sdiff_sdiff, union_self,
                    ← hI_eq, hrk2] at hdel
                  exact indep_of_rk_eq_ncard hIfin (hE ▸ hIE) (hdel.trans hI2.symm)
            have hV_iff : (vectorMatroid K v {a, b, c}).Indep I ↔ I.ncard ≤ 2 := by
              rw [vectorMatroid_indep_iff_linearIndepOn, and_iff_right hIE]
              constructor
              · intro hli
                let _ : Fintype I := Set.Finite.fintype hIfin
                have hcard_le : Fintype.card I ≤ 2 := by
                  simpa [Module.finrank_fin_fun] using hli.fintype_card_le_finrank
                rwa [ncard_eq_toFinset_card I hIfin, Set.Finite.card_toFinset]
              · intro hle
                rcases le_or_gt I.ncard 1 with h1 | h2
                · rcases (ncard_le_one_iff_eq hIfin).mp h1 with rfl | ⟨x, rfl⟩
                  · exact linearIndepOn_empty K v
                  · exact LinearIndepOn.singleton (hv_ne x)
                · obtain ⟨x, y, hxy, rfl⟩ := ncard_eq_two.mp (by omega : I.ncard = 2)
                  rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hxy)]
                  refine ⟨LinearIndepOn.singleton (hv_ne y), ?_⟩
                  rw [image_singleton, Submodule.mem_span_singleton]
                  rintro ⟨s, hs⟩
                  have hs0 : s * v y 0 = v x 0 := congr_fun hs 0
                  have hs1 : s * v y 1 = v x 1 := congr_fun hs 1
                  have hxE := hIE (mem_insert x {y})
                  have hyE := hIE (mem_insert_of_mem x rfl)
                  rcases hxE with rfl | rfl | rfl <;> rcases hyE with rfl | rfl | rfl
                  all_goals simp_all [v, hab.symm, hac.symm, hbc.symm]
            exact hN_iff.trans hV_iff.symm
          exact IsRepresentableOver.of_vectorMatroid (hE ▸ heq)
    · rw [Matroid.connected_iff] at hconn
      push Not at hconn
      obtain ⟨S, hSsep, hSne, hSground⟩ := hconn
      have hdecomp := hSsep.eq_disjointSum
      have : (N ↾ S).Finite :=
        ⟨N.ground_finite.subset (by rw [restrict_ground_eq]; exact hSsep.subset_ground)⟩
      have : (N ↾ (N.E \ S)).Finite :=
        ⟨N.ground_finite.subset (by rw [restrict_ground_eq]; exact sdiff_subset)⟩
      have hsplit : S.ncard + (N.E \ S).ncard = N.E.ncard := by
        have := ncard_inter_add_ncard_sdiff_eq_ncard N.E S N.ground_finite
        rwa [inter_eq_self_of_subset_right hSsep.subset_ground] at this
      have hS_pos : 0 < S.ncard :=
        (ncard_pos (N.ground_finite.subset hSsep.subset_ground)).mpr hSne
      have hC_pos : 0 < (N.E \ S).ncard := by
        refine (ncard_pos (N.ground_finite.subset sdiff_subset)).mpr ?_
        rw [nonempty_iff_ne_empty]
        intro hemp
        exact hSground (Subset.antisymm hSsep.subset_ground (sdiff_eq_empty.mp hemp))
      have h1 : (N ↾ S).IsRepresentableOver K :=
        ih S.ncard (by omega) (by omega) (N ↾ S) rfl
      have h2 : (N ↾ (N.E \ S)).IsRepresentableOver K :=
        ih (N.E \ S).ncard (by omega) (by omega) (N ↾ (N.E \ S)) rfl
      rw [hdecomp]
      exact h1.disjointSum
        (by rw [restrict_ground_eq, restrict_ground_eq]; exact disjoint_sdiff_right) h2

/-- **Excluded-Minor Reduction for `K`-Representability**: every minor-minimal non-`K`-representable
finite matroid `M` over a division ring `K` is Tutte `3`-connected and has at least `4` elements. -/
theorem threeConnected_of_minimal_not_isRepresentableOver (K : Type*) [DivisionRing K]
    {M : Matroid α} [M.Finite] (hnot : ¬ M.IsRepresentableOver K)
    (hmin : ∀ N : Matroid α, N ≤m M → N ≠ M → N.IsRepresentableOver K) :
    M.ThreeConnected ∧ 4 ≤ M.E.ncard := by
  have hlt_rep : ∀ N : Matroid α, N ≤m M → N.E.ncard < M.E.ncard → N.IsRepresentableOver K :=
    fun N hNM hlt ↦ hmin N hNM fun heq ↦ by subst heq; omega
  have h4 : 4 ≤ M.E.ncard := by
    by_contra! hlt
    exact hnot (isRepresentableOver_of_ncard_le_three K (by omega))
  have h1 : ∀ X, ¬ M.IsTutteSeparation 1 X := by
    intro X hsep
    obtain ⟨hSsep, hSne, hSground⟩ := isTutteSeparation_one_iff.mp hsep
    have hsplit : X.ncard + (M.E \ X).ncard = M.E.ncard := by
      have := ncard_inter_add_ncard_sdiff_eq_ncard M.E X M.ground_finite
      rwa [inter_eq_self_of_subset_right hSsep.subset_ground] at this
    have hX_pos : 0 < X.ncard :=
      (ncard_pos (M.ground_finite.subset hSsep.subset_ground)).mpr (nonempty_iff_ne_empty.mpr hSne)
    have hC_pos : 0 < (M.E \ X).ncard := by
      refine (ncard_pos (M.ground_finite.subset sdiff_subset)).mpr (nonempty_iff_ne_empty.mpr ?_)
      intro hemp
      exact hSground (Subset.antisymm hSsep.subset_ground (sdiff_eq_empty.mp hemp))
    have hM1 : M ↾ X ≤m M := by
      have h := M.contract_delete_isMinor ∅ (M.E \ X)
      rwa [contract_empty, delete_compl hSsep.subset_ground] at h
    have hM2 : M ↾ (M.E \ X) ≤m M := by
      have h := M.contract_delete_isMinor ∅ X
      rw [contract_empty] at h
      have heq : M ↾ (M.E \ X) = M ＼ X := by
        rw [← delete_compl sdiff_subset, sdiff_sdiff_cancel_left hSsep.subset_ground]
      rwa [heq]
    have h1_rep : (M ↾ X).IsRepresentableOver K :=
      hlt_rep (M ↾ X) hM1 (by rw [restrict_ground_eq]; omega)
    have h2_rep : (M ↾ (M.E \ X)).IsRepresentableOver K :=
      hlt_rep (M ↾ (M.E \ X)) hM2 (by rw [restrict_ground_eq]; omega)
    rw [hSsep.eq_disjointSum] at hnot
    exact hnot (h1_rep.disjointSum
      (by rw [restrict_ground_eq, restrict_ground_eq]; exact disjoint_sdiff_right) h2_rep)
  have hconn : M.Connected := connected_iff_forall_not_isTutteSeparation_one.mpr h1
  have h2 : ∀ X, ¬ M.IsTutteSeparation 2 X := by
    intro X hsep
    obtain ⟨N₁, N₂, p₁, p₂, hN1_m, hN2_m, _, _, _, _, _, _, hN1_lt, hN2_lt, _, _,
        hN1_fin, hN2_fin, _, _, hp₁_nl, _, hp₂_nl, _, hS_iso⟩ :=
      exists_twoSumSum_of_isTutteSeparation_two hsep
    have : N₁.Finite := hN1_fin
    have : N₂.Finite := hN2_fin
    have hN1_rep : N₁.IsRepresentableOver K := hlt_rep N₁ hN1_m hN1_lt
    have hN2_rep : N₂.IsRepresentableOver K := hlt_rep N₂ hN2_m hN2_lt
    exact hnot (hS_iso.isRepresentableOver_iff.mpr
      (isRepresentableOver_twoSumSum K hp₁_nl hp₂_nl hN1_rep hN2_rep))
  exact ⟨fun X ↦ ⟨h1 X, h2 X⟩, h4⟩

private def twoSumFourVec (K : Type*) [Zero K] [One K] : Fin 4 → Fin 2 → K
  | 0 => ![1, 0]
  | 1 => ![1, 0]
  | 2 => ![0, 1]
  | 3 => ![1, 1]

/-- The `4`-element rank-`2` vector matroid `W₄` over a division ring `K` realizing
`U_{1,3} ⊕₂ U_{2,3}` via `(1,0), (1,0), (0,1), (1,1) ∈ K²`. -/
noncomputable def twoSumFourVecMatroid (K : Type*) [DivisionRing K] : Matroid (Fin 4) :=
  vectorMatroid K (twoSumFourVec K) univ

private lemma twoSumFourVecMatroid_ground (K : Type*) [DivisionRing K] :
    (twoSumFourVecMatroid K).E = univ := rfl

private lemma twoSumFourVec_ne_zero (K : Type*) [DivisionRing K] (i : Fin 4) :
    twoSumFourVec K i ≠ 0 := by
  fin_cases i <;> intro h0
  · exact (one_ne_zero (α := K)) (by simpa [twoSumFourVec] using congr_fun h0 0)
  · exact (one_ne_zero (α := K)) (by simpa [twoSumFourVec] using congr_fun h0 0)
  · exact (one_ne_zero (α := K)) (by simpa [twoSumFourVec] using congr_fun h0 1)
  · exact (one_ne_zero (α := K)) (by simpa [twoSumFourVec] using congr_fun h0 0)

private lemma twoSumFourVecMatroid_indep_iff (K : Type*) [DivisionRing K] (I : Set (Fin 4)) :
    (twoSumFourVecMatroid K).Indep I ↔ I.ncard ≤ 2 ∧ ¬ ({0, 1} ⊆ I) := by
  rw [twoSumFourVecMatroid, vectorMatroid_indep_iff_linearIndepOn, and_iff_right (subset_univ I)]
  constructor
  · intro hli
    have hcard : I.ncard ≤ 2 := by
      let _ : Fintype I := Fintype.ofFinite I
      have hle : Fintype.card I ≤ 2 := by
        simpa [Module.finrank_fin_fun] using hli.fintype_card_le_finrank
      rwa [ncard_eq_toFinset_card I I.toFinite, Set.Finite.card_toFinset]
    refine ⟨hcard, fun h01 ↦ ?_⟩
    have hli01 := hli.mono h01
    let c : ({0, 1} : Set (Fin 4)) →₀ K :=
      Finsupp.single ⟨0, mem_insert 0 _⟩ 1 - Finsupp.single ⟨1, mem_insert_of_mem 0 rfl⟩ 1
    have hc0 :
        Finsupp.linearCombination K
          (fun x : ({0, 1} : Set (Fin 4)) ↦ twoSumFourVec K x.1) c = 0 := by
      simp [c, twoSumFourVec]
    have hzero := (linearIndependent_iff.mp hli01) c hc0
    have hval := congr_arg (fun f : ({0, 1} : Set (Fin 4)) →₀ K ↦ f ⟨0, mem_insert 0 _⟩) hzero
    have hne : (⟨0, mem_insert 0 _⟩ : ({0, 1} : Set (Fin 4))) ≠ ⟨1, mem_insert_of_mem 0 rfl⟩ := by
      decide
    simp [c, hne] at hval
  · rintro ⟨hcard, hnot01⟩
    rcases le_or_gt I.ncard 1 with h1 | h2
    · rcases (ncard_le_one_iff_eq (Set.toFinite I)).mp h1 with rfl | ⟨i, rfl⟩
      · exact linearIndepOn_empty K (twoSumFourVec K)
      · exact LinearIndepOn.singleton (twoSumFourVec_ne_zero K i)
    · obtain ⟨i, j, hij, rfl⟩ := ncard_eq_two.mp (by omega : I.ncard = 2)
      rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hij)]
      refine ⟨LinearIndepOn.singleton (twoSumFourVec_ne_zero K j), ?_⟩
      rw [image_singleton, Submodule.mem_span_singleton]
      rintro ⟨s, hs⟩
      have hs0 : s * twoSumFourVec K j 0 = twoSumFourVec K i 0 := congr_fun hs 0
      have hs1 : s * twoSumFourVec K j 1 = twoSumFourVec K i 1 := congr_fun hs 1
      fin_cases i <;> fin_cases j <;>
        simp_all [twoSumFourVec, insert_subset_iff]

private lemma twoSumFourVecMatroid_rk_pair (K : Type*) [DivisionRing K] :
    (twoSumFourVecMatroid K).rk {0, 1} = 1 ∧ (twoSumFourVecMatroid K).rk {2, 3} = 2 ∧
      (twoSumFourVecMatroid K).rank = 2 := by
  have hind0 : (twoSumFourVecMatroid K).Indep {0} :=
    (twoSumFourVecMatroid_indep_iff K {0}).mpr
      ⟨by simp, fun h ↦ absurd (h (mem_insert_of_mem 0 rfl)) (by simp)⟩
  have hnot01 : ¬ (twoSumFourVecMatroid K).Indep {0, 1} :=
    fun h ↦ ((twoSumFourVecMatroid_indep_iff K {0, 1}).mp h).2 Subset.rfl
  have hrk01 : (twoSumFourVecMatroid K).rk {0, 1} = 1 := by
    have hle : (twoSumFourVecMatroid K).rk {0, 1} ≤ 1 := by
      by_contra! hgt
      have hcard2 : ({0, 1} : Set (Fin 4)).ncard = 2 := ncard_pair (by decide : (0 : Fin 4) ≠ 1)
      have hle2 : (twoSumFourVecMatroid K).rk {0, 1} ≤ 2 := by
        simpa [hcard2] using (twoSumFourVecMatroid K).rk_le_ncard (Set.toFinite {0, 1})
      have hind01 : (twoSumFourVecMatroid K).Indep {0, 1} :=
        indep_of_rk_eq_ncard (Set.toFinite _) (subset_univ _) (by omega)
      exact hnot01 hind01
    have hge : 1 ≤ (twoSumFourVecMatroid K).rk {0} := by
      rw [hind0.rk_eq_ncard, ncard_singleton]
    have hmono := (twoSumFourVecMatroid K).rk_mono (singleton_subset_iff.mpr (mem_insert 0 {1}))
    omega
  have hind23 : (twoSumFourVecMatroid K).Indep {2, 3} :=
    (twoSumFourVecMatroid_indep_iff K {2, 3}).mpr
      ⟨(ncard_pair (by decide : (2 : Fin 4) ≠ 3)).le,
        fun h ↦ absurd (h (mem_insert 0 _)) (by simp)⟩
  have hrk23 : (twoSumFourVecMatroid K).rk {2, 3} = 2 := by
    rw [hind23.rk_eq_ncard, ncard_pair (by decide : (2 : Fin 4) ≠ 3)]
  have hrank : (twoSumFourVecMatroid K).rank = 2 := by
    have hge : 2 ≤ (twoSumFourVecMatroid K).rank := hrk23 ▸ (twoSumFourVecMatroid K).rk_le_rank _
    obtain ⟨B, hB⟩ := (twoSumFourVecMatroid K).exists_isBase
    have hBle := ((twoSumFourVecMatroid_indep_iff K B).mp hB.indep).1
    rw [hB.ncard_eq_rank] at hBle
    omega
  exact ⟨hrk01, hrk23, hrank⟩

private lemma twoSumFourVecMatroid_isCircuit_zero_one (K : Type*) [DivisionRing K] :
    (twoSumFourVecMatroid K).IsCircuit {0, 1} := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨⟨fun h ↦ ((twoSumFourVecMatroid_indep_iff K _).mp h).2 Subset.rfl, subset_univ _⟩,
    fun z hz ↦ ?_⟩
  rw [twoSumFourVecMatroid_indep_iff]
  have hcard2 : ({0, 1} : Set (Fin 4)).ncard = 2 := ncard_pair (by decide : (0 : Fin 4) ≠ 1)
  refine ⟨(ncard_le_ncard sdiff_subset (Set.toFinite _)).trans hcard2.le, fun h01 ↦ ?_⟩
  rcases hz with rfl | rfl
  · exact (h01 (mem_insert 0 _)).2 rfl
  · exact (h01 (mem_insert_of_mem 0 rfl)).2 rfl

private lemma twoSumFourVecMatroid_isCircuit_triple (K : Type*) [DivisionRing K]
    (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    (twoSumFourVecMatroid K).IsCircuit {i, 2, 3} := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
  have hc3 : ({i, 2, 3} : Set (Fin 4)).ncard = 3 := by
    rcases hi with rfl | rfl <;>
      rw [ncard_insert_of_notMem (by simp) (Set.toFinite _),
        ncard_pair (by decide : (2 : Fin 4) ≠ 3)]
  refine ⟨⟨fun h ↦ by
    have hle := ((twoSumFourVecMatroid_indep_iff K _).mp h).1
    omega, subset_univ _⟩, fun z hz ↦ ?_⟩
  rw [twoSumFourVecMatroid_indep_iff]
  have hz_card : ({i, 2, 3} \ {z} : Set (Fin 4)).ncard = 2 := by
    rw [ncard_sdiff (singleton_subset_iff.mpr hz) (Set.toFinite _), ncard_singleton, hc3]
  refine ⟨by omega, fun h01 ↦ ?_⟩
  rcases hi with rfl | rfl
  · exact absurd (h01 (mem_insert_of_mem 0 rfl)).1 (by simp)
  · exact absurd (h01 (mem_insert 0 _)).1 (by simp)

private lemma twoSumSum_iso_of_isos {α β γ δ : Type*} {M₁ : Matroid α} {M₂ : Matroid β}
    {N₁ : Matroid γ} {N₂ : Matroid δ} [M₁.Finite] [M₂.Finite]
    [N₁.Finite] [N₂.Finite] {p₁ : α} {p₂ : β} {q₁ : γ} {q₂ : δ}
    (hp₁ : M₁.IsNonloop p₁) (hp₂ : M₂.IsNonloop p₂)
    (e₁ : M₁.Iso N₁) (e₂ : M₂.Iso N₂)
    (he₁ : e₁.image {p₁} = {q₁}) (he₂ : e₂.image {p₂} = {q₂}) :
    (M₁.twoSumSum M₂ p₁ p₂).IsIso (N₁.twoSumSum N₂ q₁ q₂) := by
  have hq₁ : N₁.IsNonloop q₁ :=
    (iso_isNonloop_of_singleton e₁ hp₁.mem_ground he₁).mpr hp₁
  have hq₂ : N₂.IsNonloop q₂ :=
    (iso_isNonloop_of_singleton e₂ hp₂.mem_ground he₂).mpr hp₂
  have hq₁E : q₁ ∈ N₁.E := hq₁.mem_ground
  have hq₂E : q₂ ∈ N₂.E := hq₂.mem_ground
  let f₁ (x : α) (hx : x ∈ M₁.E) : γ := (e₁.toEquiv ⟨x, hx⟩).1
  let f₂ (y : β) (hy : y ∈ M₂.E) : δ := (e₂.toEquiv ⟨y, hy⟩).1
  have hp₁_eq : f₁ p₁ hp₁.mem_ground = q₁ :=
    singleton_eq_singleton_iff.mp ((iso_image_singleton e₁ hp₁.mem_ground).symm.trans he₁)
  have hp₂_eq : f₂ p₂ hp₂.mem_ground = q₂ :=
    singleton_eq_singleton_iff.mp ((iso_image_singleton e₂ hp₂.mem_ground).symm.trans he₂)
  have hS1_E : (M₁.twoSumSum M₂ p₁ p₂).E = Sum.inl '' (M₁.E \ {p₁}) ∪ Sum.inr '' (M₂.E \ {p₂}) := by
    rw [twoSumSum_def, delete_ground, parallelConnSum_def, parallelConn_ground,
      mapEmbedding_ground_eq, mapEmbedding_ground_eq]
    ext z; constructor
    · rintro ⟨⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩, hnp⟩
      · exact Or.inl ⟨a, ⟨ha, fun h ↦ hnp (congr_arg Sum.inl h)⟩, rfl⟩
      · by_cases hbp : b = p₂
        · subst hbp; simp [parallelConnRightEmb_self] at hnp
        · rw [parallelConnRightEmb_of_ne p₁ hbp] at hnp ⊢
          exact Or.inr ⟨b, ⟨hb, hbp⟩, rfl⟩
    · rintro (⟨a, ⟨ha, hap⟩, rfl⟩ | ⟨b, ⟨hb, hbp⟩, rfl⟩)
      · exact ⟨Or.inl ⟨a, ha, rfl⟩, fun h ↦ hap (Sum.inl.inj h)⟩
      · exact ⟨Or.inr ⟨b, hb, parallelConnRightEmb_of_ne p₁ hbp⟩, Sum.inl_ne_inr.symm⟩
  have hS2_E : (N₁.twoSumSum N₂ q₁ q₂).E = Sum.inl '' (N₁.E \ {q₁}) ∪ Sum.inr '' (N₂.E \ {q₂}) := by
    rw [twoSumSum_def, delete_ground, parallelConnSum_def, parallelConn_ground,
      mapEmbedding_ground_eq, mapEmbedding_ground_eq]
    ext z; constructor
    · rintro ⟨⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩, hnq⟩
      · exact Or.inl ⟨a, ⟨ha, fun h ↦ hnq (congr_arg Sum.inl h)⟩, rfl⟩
      · by_cases hbq : b = q₂
        · subst hbq; simp [parallelConnRightEmb_self] at hnq
        · rw [parallelConnRightEmb_of_ne q₁ hbq] at hnq ⊢
          exact Or.inr ⟨b, ⟨hb, hbq⟩, rfl⟩
    · rintro (⟨a, ⟨ha, haq⟩, rfl⟩ | ⟨b, ⟨hb, hbq⟩, rfl⟩)
      · exact ⟨Or.inl ⟨a, ha, rfl⟩, fun h ↦ haq (Sum.inl.inj h)⟩
      · exact ⟨Or.inr ⟨b, hb, parallelConnRightEmb_of_ne q₁ hbq⟩, Sum.inl_ne_inr.symm⟩
  let g₁ (x : α) (hx : x ∈ M₁.E \ {p₁}) : f₁ x hx.1 ∈ N₁.E \ {q₁} :=
    ⟨(e₁.toEquiv ⟨x, hx.1⟩).2, fun h ↦ hx.2 <| by
      have h' : (e₁.toEquiv ⟨x, hx.1⟩) = ⟨q₁, hq₁E⟩ := Subtype.ext h
      have h'' : (e₁.toEquiv ⟨x, hx.1⟩) = e₁.toEquiv ⟨p₁, hp₁.mem_ground⟩ :=
        h'.trans (Subtype.ext hp₁_eq.symm)
      exact congr_arg Subtype.val (e₁.toEquiv.injective h'')⟩
  let g₂ (y : β) (hy : y ∈ M₂.E \ {p₂}) : f₂ y hy.1 ∈ N₂.E \ {q₂} :=
    ⟨(e₂.toEquiv ⟨y, hy.1⟩).2, fun h ↦ hy.2 <| by
      have h' : (e₂.toEquiv ⟨y, hy.1⟩) = ⟨q₂, hq₂E⟩ := Subtype.ext h
      have h'' : (e₂.toEquiv ⟨y, hy.1⟩) = e₂.toEquiv ⟨p₂, hp₂.mem_ground⟩ :=
        h'.trans (Subtype.ext hp₂_eq.symm)
      exact congr_arg Subtype.val (e₂.toEquiv.injective h'')⟩
  let ψ : (M₁.twoSumSum M₂ p₁ p₂).E ≃ (N₁.twoSumSum N₂ q₁ q₂).E :=
    { toFun := fun z ↦ match z with
        | ⟨Sum.inl a, ha⟩ =>
            have ha' : a ∈ M₁.E \ {p₁} := by
              rw [hS1_E] at ha
              rcases ha with ⟨a', ha', h⟩ | ⟨_, _, h⟩
              · exact (Sum.inl.inj h) ▸ ha'
              · exact absurd h Sum.inr_ne_inl
            ⟨Sum.inl (f₁ a ha'.1), hS2_E ▸ Or.inl ⟨f₁ a ha'.1, g₁ a ha', rfl⟩⟩
        | ⟨Sum.inr b, hb⟩ =>
            have hb' : b ∈ M₂.E \ {p₂} := by
              rw [hS1_E] at hb
              rcases hb with ⟨_, _, h⟩ | ⟨b', hb', h⟩
              · exact absurd h Sum.inl_ne_inr
              · exact (Sum.inr.inj h) ▸ hb'
            ⟨Sum.inr (f₂ b hb'.1), hS2_E ▸ Or.inr ⟨f₂ b hb'.1, g₂ b hb', rfl⟩⟩
      invFun := fun w ↦ match w with
        | ⟨Sum.inl c, hc⟩ =>
            have hc' : c ∈ N₁.E \ {q₁} := by
              rw [hS2_E] at hc
              rcases hc with ⟨c', hc', h⟩ | ⟨_, _, h⟩
              · exact (Sum.inl.inj h) ▸ hc'
              · exact absurd h Sum.inr_ne_inl
            let a := (e₁.toEquiv.symm ⟨c, hc'.1⟩).1
            have ha1 : a ∈ M₁.E := (e₁.toEquiv.symm ⟨c, hc'.1⟩).2
            have hap : a ≠ p₁ := fun h ↦ hc'.2 <| by
              have h_sub : e₁.toEquiv.symm ⟨c, hc'.1⟩ = ⟨p₁, hp₁.mem_ground⟩ := Subtype.ext h
              have h_app := congr_arg Subtype.val (e₁.toEquiv.apply_symm_apply ⟨c, hc'.1⟩)
              rw [h_sub] at h_app
              exact h_app.symm.trans hp₁_eq
            ⟨Sum.inl a, hS1_E ▸ Or.inl ⟨a, ⟨ha1, hap⟩, rfl⟩⟩
        | ⟨Sum.inr d, hd⟩ =>
            have hd' : d ∈ N₂.E \ {q₂} := by
              rw [hS2_E] at hd
              rcases hd with ⟨_, _, h⟩ | ⟨d', hd', h⟩
              · exact absurd h Sum.inl_ne_inr
              · exact (Sum.inr.inj h) ▸ hd'
            let b := (e₂.toEquiv.symm ⟨d, hd'.1⟩).1
            have hb2 : b ∈ M₂.E := (e₂.toEquiv.symm ⟨d, hd'.1⟩).2
            have hbp : b ≠ p₂ := fun h ↦ hd'.2 <| by
              have h_sub : e₂.toEquiv.symm ⟨d, hd'.1⟩ = ⟨p₂, hp₂.mem_ground⟩ := Subtype.ext h
              have h_app := congr_arg Subtype.val (e₂.toEquiv.apply_symm_apply ⟨d, hd'.1⟩)
              rw [h_sub] at h_app
              exact h_app.symm.trans hp₂_eq
            ⟨Sum.inr b, hS1_E ▸ Or.inr ⟨b, ⟨hb2, hbp⟩, rfl⟩⟩
      left_inv := fun z ↦ by
        rcases z with ⟨a | b, hz⟩
        · apply Subtype.ext; dsimp only; congr 1
          exact congr_arg Subtype.val (e₁.toEquiv.symm_apply_apply _)
        · apply Subtype.ext; dsimp only; congr 1
          exact congr_arg Subtype.val (e₂.toEquiv.symm_apply_apply _)
      right_inv := fun w ↦ by
        rcases w with ⟨c | d, hw⟩
        · apply Subtype.ext; dsimp only; congr 1
          exact congr_arg Subtype.val (e₁.toEquiv.apply_symm_apply _)
        · apply Subtype.ext; dsimp only; congr 1
          exact congr_arg Subtype.val (e₂.toEquiv.apply_symm_apply _) }
  refine ⟨Iso.ofForallIndep ψ fun J ↦ ?_⟩
  let Z₁ : Set (α ⊕ β) := (↑) '' J
  have hZ1_sub : Z₁ ⊆ (M₁.twoSumSum M₂ p₁ p₂).E := Subtype.coe_image_subset _ J
  let A : Set α := {a ∈ M₁.E \ {p₁} | Sum.inl a ∈ Z₁}
  let B : Set β := {b ∈ M₂.E \ {p₂} | Sum.inr b ∈ Z₁}
  have hZ1_eq : Z₁ = Sum.inl '' A ∪ Sum.inr '' B := by
    ext w; constructor
    · intro hw
      have hw' : w ∈ Sum.inl '' (M₁.E \ {p₁}) ∪ Sum.inr '' (M₂.E \ {p₂}) := hS1_E ▸ hZ1_sub hw
      rcases hw' with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact Or.inl ⟨a, ⟨ha, hw⟩, rfl⟩
      · exact Or.inr ⟨b, ⟨hb, hw⟩, rfl⟩
    · rintro (⟨a, ⟨_, ha⟩, rfl⟩ | ⟨b, ⟨_, hb⟩, rfl⟩)
      · exact ha
      · exact hb
  have hA_sub : A ⊆ M₁.E := fun _ ha ↦ ha.1.1
  have hB_sub : B ⊆ M₂.E := fun _ hb ↦ hb.1.1
  let Z₂ : Set (γ ⊕ δ) := (↑) '' (ψ '' J)
  have hZ2_sub : Z₂ ⊆ (N₁.twoSumSum N₂ q₁ q₂).E := Subtype.coe_image_subset _ (ψ '' J)
  have hZ2_eq : Z₂ = Sum.inl '' (e₁.image A) ∪ Sum.inr '' (e₂.image B) := by
    ext w; constructor
    · rintro ⟨_, ⟨z, hzJ, rfl⟩, rfl⟩
      have hz' : z.1 ∈ Sum.inl '' (M₁.E \ {p₁}) ∪ Sum.inr '' (M₂.E \ {p₂}) :=
        hS1_E ▸ hZ1_sub (mem_image_of_mem Subtype.val hzJ)
      rcases z with ⟨a | b, hz⟩
      · rcases hz' with ⟨a', ha', h⟩ | ⟨_, _, h⟩
        · have ha_mem : a ∈ A := ⟨(Sum.inl.inj h) ▸ ha', ⟨_, hzJ, rfl⟩⟩
          refine Or.inl ⟨f₁ a ha_mem.1.1, ?_, rfl⟩
          rw [Iso.image_def]
          exact ⟨e₁.toEquiv ⟨a, ha_mem.1.1⟩, ⟨⟨a, ha_mem.1.1⟩, ha_mem, rfl⟩, rfl⟩
        · exact absurd h Sum.inr_ne_inl
      · rcases hz' with ⟨_, _, h⟩ | ⟨b', hb', h⟩
        · exact absurd h Sum.inl_ne_inr
        · have hb_mem : b ∈ B := ⟨(Sum.inr.inj h) ▸ hb', ⟨_, hzJ, rfl⟩⟩
          refine Or.inr ⟨f₂ b hb_mem.1.1, ?_, rfl⟩
          rw [Iso.image_def]
          exact ⟨e₂.toEquiv ⟨b, hb_mem.1.1⟩, ⟨⟨b, hb_mem.1.1⟩, hb_mem, rfl⟩, rfl⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨d, hd, rfl⟩)
      · rw [Iso.image_def] at hc
        rcases hc with ⟨_, ⟨⟨a, haM⟩, ⟨_, ⟨z, hzJ, hza⟩⟩, rfl⟩, rfl⟩
        rcases z with ⟨a' | b', hz⟩
        · obtain rfl : a' = a := Sum.inl.inj hza
          exact ⟨ψ ⟨Sum.inl a', hz⟩, ⟨_, hzJ, rfl⟩, rfl⟩
        · exact absurd hza Sum.inr_ne_inl
      · rw [Iso.image_def] at hd
        rcases hd with ⟨_, ⟨⟨b, hbM⟩, ⟨_, ⟨z, hzJ, hzb⟩⟩, rfl⟩, rfl⟩
        rcases z with ⟨a' | b', hz⟩
        · exact absurd hzb Sum.inl_ne_inr
        · obtain rfl : b' = b := Sum.inr.inj hzb
          exact ⟨ψ ⟨Sum.inr b', hz⟩, ⟨_, hzJ, rfl⟩, rfl⟩
  have hp₁A : p₁ ∉ A := fun h ↦ h.1.2 rfl
  have hp₂B : p₂ ∉ B := fun h ↦ h.1.2 rfl
  have hq₁A : q₁ ∉ e₁.image A := fun h ↦ by
    have hq_in : q₁ ∈ e₁.image {p₁} := he₁ ▸ mem_singleton q₁
    have hinter : e₁.image A ∩ e₁.image {p₁} = e₁.image (A ∩ {p₁}) :=
      (e₁.image_inter A {p₁}).symm
    have hemp : A ∩ {p₁} = ∅ := eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, hxp⟩ ↦
      hp₁A (hxp ▸ hxA)
    rw [hemp, e₁.image_empty] at hinter
    exact ((hinter ▸ mem_inter h hq_in) : q₁ ∈ ∅)
  have hq₂B : q₂ ∉ e₂.image B := fun h ↦ by
    have hq_in : q₂ ∈ e₂.image {p₂} := he₂ ▸ mem_singleton q₂
    have hinter : e₂.image B ∩ e₂.image {p₂} = e₂.image (B ∩ {p₂}) :=
      (e₂.image_inter B {p₂}).symm
    have hemp : B ∩ {p₂} = ∅ := eq_empty_iff_forall_notMem.mpr fun x ⟨hxB, hxp⟩ ↦
      hp₂B (hxp ▸ hxB)
    rw [hemp, e₂.image_empty] at hinter
    exact ((hinter ▸ mem_inter h hq_in) : q₂ ∈ ∅)
  have hrk_eq : (M₁.twoSumSum M₂ p₁ p₂).rk Z₁ = (N₁.twoSumSum N₂ q₁ q₂).rk Z₂ := by
    rw [hZ1_eq, hZ2_eq, twoSumSum_rk hp₁ hp₂ hp₁A hp₂B, twoSumSum_rk hq₁ hq₂ hq₁A hq₂B]
    have h1 : N₁.rk (e₁.image A) = M₁.rk A := e₁.rk_image hA_sub
    have h2 : N₂.rk (e₂.image B) = M₂.rk B := e₂.rk_image hB_sub
    have h1' : N₁.rk (insert q₁ (e₁.image A)) = M₁.rk (insert p₁ A) := by
      have hins : insert q₁ (e₁.image A) = e₁.image (insert p₁ A) := by
        rw [← union_singleton, ← he₁, ← e₁.image_union, union_singleton]
      rw [hins, e₁.rk_image (insert_subset hp₁.mem_ground hA_sub)]
    have h2' : N₂.rk (insert q₂ (e₂.image B)) = M₂.rk (insert p₂ B) := by
      have hins : insert q₂ (e₂.image B) = e₂.image (insert p₂ B) := by
        rw [← union_singleton, ← he₂, ← e₂.image_union, union_singleton]
      rw [hins, e₂.rk_image (insert_subset hp₂.mem_ground hB_sub)]
    rw [h1, h2, h1', h2']
  have hZ1_fin : Z₁.Finite := (M₁.twoSumSum M₂ p₁ p₂).ground_finite.subset hZ1_sub
  have hZ2_fin : Z₂.Finite := (N₁.twoSumSum N₂ q₁ q₂).ground_finite.subset hZ2_sub
  have hcard_eq : Z₂.ncard = Z₁.ncard := by
    change ((↑) '' (ψ '' J) : Set (γ ⊕ δ)).ncard = ((↑) '' J : Set (α ⊕ β)).ncard
    rw [ncard_image_of_injective _ Subtype.coe_injective,
      ncard_image_of_injective _ ψ.injective,
      ncard_image_of_injective _ Subtype.coe_injective]
  rw [← nullity_eq_zero_iff_indep hZ1_sub hZ1_fin, ← nullity_eq_zero_iff_indep hZ2_sub hZ2_fin,
    nullity_def, nullity_def, inter_eq_self_of_subset_left hZ1_sub,
    inter_eq_self_of_subset_left hZ2_sub, hrk_eq, hcard_eq]

/-- **Minor Factors of `twoSumFourVecMatroid`**: every pair `(N₁, N₂)` of decomposition minors
of `W₄ = twoSumFourVecMatroid K` across `({0, 1}, {2, 3})` satisfying the conclusions of
`exists_twoSumSum_of_isTutteSeparation_two` has `N₁.IsIso (unif 1 3)` and `N₂.IsIso (unif 2 3)`. -/
theorem twoSumFourVecMatroid_minor_factors_isIso (K : Type*) [DivisionRing K]
    {N₁ N₂ : Matroid (Fin 4)} {p₁ p₂ : Fin 4}
    (hN1_m : N₁ ≤m twoSumFourVecMatroid K) (hN2_m : N₂ ≤m twoSumFourVecMatroid K)
    (hp₁ : p₁ ∈ (twoSumFourVecMatroid K).E \ {0, 1}) (hp₂ : p₂ ∈ ({0, 1} : Set (Fin 4)))
    (hN1_E : N₁.E = {0, 1} ∪ {p₁})
    (hN2_E : N₂.E = ((twoSumFourVecMatroid K).E \ {0, 1}) ∪ {p₂})
    (hp₁_nl : N₁.IsNonloop p₁) (hp₁_nc : ¬ N₁.IsColoop p₁)
    (hp₂_nl : N₂.IsNonloop p₂) (hp₂_nc : ¬ N₂.IsColoop p₂) :
    N₁.IsIso (unif 1 3) ∧ N₂.IsIso (unif 2 3) := by
  let W₄ := twoSumFourVecMatroid K
  let _ : W₄.Finite := ⟨Set.toFinite _⟩
  have hp₁_23 : p₁ = 2 ∨ p₁ = 3 := by
    have : p₁ ∈ (univ \ {0, 1} : Set (Fin 4)) := hp₁
    fin_cases p₁ <;> simp_all
  have hp₂_01 : p₂ = 0 ∨ p₂ = 1 := hp₂
  have hN1_iso : N₁.IsIso (unif 1 3) := by
    obtain ⟨C₁, D₁, -, -, hCD1, hN1_eq⟩ := hN1_m.exists_eq_contract_delete_disjoint
    let r₁ : Fin 4 := if p₁ = 2 then 3 else 2
    have hr₁_ne : r₁ ≠ p₁ := by rcases hp₁_23 with rfl | rfl <;> decide
    have hE_diff : W₄.E \ N₁.E = {r₁} := by
      rw [twoSumFourVecMatroid_ground, hN1_E]
      rcases hp₁_23 with rfl | rfl <;> ext x <;> fin_cases x <;> simp [r₁]
    have hCD_eq : C₁ ∪ D₁ = {r₁} := by
      have h1 : N₁.E = W₄.E \ (C₁ ∪ D₁) := by
        rw [hN1_eq, delete_ground, contract_ground, Set.sdiff_sdiff]
      have hsub : C₁ ∪ D₁ ⊆ W₄.E := by rw [twoSumFourVecMatroid_ground]; exact subset_univ _
      rw [← hE_diff, h1, sdiff_sdiff_cancel_left hsub]
    have hcases : (C₁ = {r₁} ∧ D₁ = ∅) ∨ (C₁ = ∅ ∧ D₁ = {r₁}) := by
      have hr_mem : r₁ ∈ C₁ ∪ D₁ := hCD_eq ▸ mem_singleton r₁
      rcases hr_mem with hrC | hrD
      · left
        refine ⟨Subset.antisymm (hCD_eq ▸ subset_union_left) (singleton_subset_iff.mpr hrC), ?_⟩
        exact eq_empty_iff_forall_notMem.mpr fun x hxD ↦ by
          have hx : x ∈ ({r₁} : Set (Fin 4)) := hCD_eq ▸ Or.inr hxD
          exact hCD1.notMem_of_mem_right hxD ((mem_singleton_iff.mp hx) ▸ hrC)
      · right
        refine ⟨eq_empty_iff_forall_notMem.mpr fun x hxC ↦ by
          have hx : x ∈ ({r₁} : Set (Fin 4)) := hCD_eq ▸ Or.inl hxC
          exact hCD1.notMem_of_mem_left hxC ((mem_singleton_iff.mp hx) ▸ hrD),
          Subset.antisymm (hCD_eq ▸ subset_union_right) (singleton_subset_iff.mpr hrD)⟩
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [delete_empty] at hN1_eq
      have hW_nl : W₄.IsNonloop r₁ := indep_singleton.mp <|
        (twoSumFourVecMatroid_indep_iff K {r₁}).mpr ⟨by simp, fun h01 ↦ by
          rcases hp₁_23 with rfl | rfl
          · exact absurd (h01 (mem_insert 0 _)) (by simp [r₁])
          · exact absurd (h01 (mem_insert 0 _)) (by simp [r₁])⟩
      have hN1_rk_single : ∀ x ∈ N₁.E, N₁.rk {x} = 1 := fun x hx ↦ by
        have hxW : x ∈ N₁.E := hx
        rw [hN1_E] at hxW
        have hxr : x ≠ r₁ := fun h ↦ by
          rw [h] at hxW
          rcases hp₁_23 with rfl | rfl <;> simp_all [r₁]
        have hind2 : W₄.Indep {x, r₁} := by
          rw [twoSumFourVecMatroid_indep_iff]
          refine ⟨(ncard_insert_le _ _).trans (by simp), fun h01 ↦ ?_⟩
          have hr0 := h01 (mem_insert 0 _)
          have hr1 := h01 (mem_insert_of_mem 0 rfl)
          rcases hp₁_23 with rfl | rfl <;> fin_cases x <;> simp_all [r₁]
        have hcrk := W₄.contract_rk_add_rk_eq {r₁} {x}
        rw [pair_comm] at hind2
        rw [← hN1_eq, union_singleton, hind2.rk_eq_ncard, ncard_pair hxr.symm,
          hW_nl.indep.rk_eq_ncard, ncard_singleton] at hcrk
        omega
      have hN1_rank : N₁.rank = 1 := by
        have hcrk := W₄.contract_rk_add_rk_eq {r₁} (W₄.E \ {r₁})
        have hu : (W₄.E \ {r₁}) ∪ {r₁} = W₄.E := by
          ext z
          exact ⟨fun h ↦ h.elim And.left fun h' ↦ h' ▸
            (by dsimp [W₄]; rw [twoSumFourVecMatroid_ground]; trivial),
            fun hz ↦ by
              rcases eq_or_ne z r₁ with rfl | hne
              · exact Or.inr rfl
              · exact Or.inl ⟨hz, hne⟩⟩
        rw [hu, rk_ground, (twoSumFourVecMatroid_rk_pair K).2.2,
          hW_nl.indep.rk_eq_ncard, ncard_singleton] at hcrk
        rw [hN1_eq, ← rk_ground, contract_ground]
        change (W₄ ／ {r₁}).rk (W₄.E \ {r₁}) = 1
        omega
      have hE_card : N₁.E.ncard = 3 := by
        rw [hN1_E]
        rcases hp₁_23 with rfl | rfl <;>
          rw [union_singleton, ncard_insert_of_notMem (by simp) (Set.toFinite _),
            ncard_pair (by decide : (0 : Fin 4) ≠ 1)]
      have hfin : N₁.E.Finite := Set.toFinite _
      let _ : Fintype N₁.E := hfin.fintype
      let e : N₁.E ≃ (unif 1 3).E :=
        (Fintype.equivFinOfCardEq (by simp [hE_card])).trans (Equiv.Set.univ (Fin 3)).symm
      refine ⟨Iso.ofForallIndep e fun J ↦ ?_⟩
      let Z : Set (Fin 4) := (↑) '' J
      have hZ_sub : Z ⊆ N₁.E := Subtype.coe_image_subset N₁.E J
      have himg_card : (((↑) '' (e '' J) : Set (Fin 3))).ncard = Z.ncard := by
        rw [ncard_image_of_injective _ Subtype.coe_injective,
          ncard_image_of_injective _ e.injective,
          ncard_image_of_injective _ Subtype.coe_injective]
      rw [unif_indep_iff, ← (Set.toFinite (((↑) '' (e '' J) : Set (Fin 3)))).cast_ncard_eq,
        himg_card]
      have hle_cast : (Z.ncard : ℕ∞) ≤ (1 : ℕ) ↔ Z.ncard ≤ 1 := Nat.cast_le
      rw [hle_cast]
      constructor
      · intro hJ
        have hZ_ind : N₁.Indep Z := hJ
        rw [← hZ_ind.rk_eq_ncard, ← hN1_rank]
        exact N₁.rk_le_rank Z
      · intro hle
        rcases (ncard_le_one_iff_eq (Set.toFinite Z)).mp hle with hZ0 | ⟨x, hxZ⟩
        · have : J = ∅ := by
            ext ⟨a, ha⟩; simp only [mem_empty_iff_false, iff_false]
            intro haJ; have : a ∈ Z := ⟨⟨a, ha⟩, haJ, rfl⟩
            rw [hZ0] at this; exact this
          subst this; simp
        · have hxE : x ∈ N₁.E := hZ_sub (hxZ ▸ mem_singleton x)
          have hrk1 := hN1_rk_single x hxE
          have hZ_ind : N₁.Indep Z :=
            indep_of_rk_eq_ncard (Set.toFinite Z) hZ_sub (by rw [hxZ, hrk1, ncard_singleton])
          exact hZ_ind
    · rw [contract_empty] at hN1_eq
      exfalso
      have hcol : N₁.IsColoop p₁ := by
        have hN1_rank : N₁.rank = 2 := by
          rw [hN1_eq, ← rk_ground, delete_ground, delete_rk_eq, Set.sdiff_sdiff, union_self,
            twoSumFourVecMatroid_ground]
          have hsub : ({0, p₁} : Set (Fin 4)) ⊆ univ \ {r₁} := by
            rintro x (rfl | rfl)
            · rcases hp₁_23 with rfl | rfl <;> simp [r₁]
            · exact ⟨trivial, hr₁_ne.symm⟩
          have h0p_ind : W₄.Indep {0, p₁} := by
            rw [twoSumFourVecMatroid_indep_iff]
            refine ⟨(ncard_insert_le _ _).trans (by simp), fun h01 ↦ ?_⟩
            have h1 := h01 (mem_insert_of_mem 0 rfl)
            rcases hp₁_23 with rfl | rfl <;> simp at h1
          have hne0p : (0 : Fin 4) ≠ p₁ := by rcases hp₁_23 with rfl | rfl <;> decide
          have hrk_ge : 2 ≤ W₄.rk (univ \ {r₁}) := by
            have := W₄.rk_mono hsub
            rwa [h0p_ind.rk_eq_ncard, ncard_pair hne0p] at this
          have hrk_le : W₄.rk (univ \ {r₁}) ≤ 2 :=
            (W₄.rk_le_rank _).trans (by rw [(twoSumFourVecMatroid_rk_pair K).2.2])
          dsimp only [W₄] at hrk_ge hrk_le
          omega
        have hrk_del : (N₁ ＼ {p₁}).rank = 1 := by
          rw [← rk_ground, delete_ground, delete_rk_eq, Set.sdiff_sdiff, union_self]
          have hN1_sdiff : N₁.E \ {p₁} = {0, 1} := by
            rw [hN1_E]; rcases hp₁_23 with rfl | rfl <;> ext x <;> fin_cases x <;> simp
          rw [hN1_sdiff, hN1_eq, delete_rk_eq]
          have hdisj : ({0, 1} : Set (Fin 4)) \ {r₁} = {0, 1} := by
            rcases hp₁_23 with rfl | rfl <;> ext x <;> fin_cases x <;> simp [r₁]
          rw [hdisj, (twoSumFourVecMatroid_rk_pair K).1]
        by_contra hnc
        have hdel := deleteElem_rank_eq_of_not_isColoop hnc
        omega
      exact hp₁_nc hcol
  have hN2_iso : N₂.IsIso (unif 2 3) := by
    obtain ⟨C₂, D₂, -, -, hCD2, hN2_eq⟩ := hN2_m.exists_eq_contract_delete_disjoint
    let r₂ : Fin 4 := if p₂ = 0 then 1 else 0
    have hr₂_ne : r₂ ≠ p₂ := by rcases hp₂_01 with rfl | rfl <;> decide
    have hE_diff : W₄.E \ N₂.E = {r₂} := by
      rw [twoSumFourVecMatroid_ground, hN2_E, twoSumFourVecMatroid_ground]
      rcases hp₂_01 with rfl | rfl <;> ext x <;> fin_cases x <;> simp [r₂]
    have hCD_eq : C₂ ∪ D₂ = {r₂} := by
      have h1 : N₂.E = W₄.E \ (C₂ ∪ D₂) := by
        rw [hN2_eq, delete_ground, contract_ground, Set.sdiff_sdiff]
      have hsub : C₂ ∪ D₂ ⊆ W₄.E := by rw [twoSumFourVecMatroid_ground]; exact subset_univ _
      rw [← hE_diff, h1, sdiff_sdiff_cancel_left hsub]
    have hcases : (C₂ = {r₂} ∧ D₂ = ∅) ∨ (C₂ = ∅ ∧ D₂ = {r₂}) := by
      have hr_mem : r₂ ∈ C₂ ∪ D₂ := hCD_eq ▸ mem_singleton r₂
      rcases hr_mem with hrC | hrD
      · left
        refine ⟨Subset.antisymm (hCD_eq ▸ subset_union_left) (singleton_subset_iff.mpr hrC), ?_⟩
        exact eq_empty_iff_forall_notMem.mpr fun x hxD ↦ by
          have hx : x ∈ ({r₂} : Set (Fin 4)) := hCD_eq ▸ Or.inr hxD
          exact hCD2.notMem_of_mem_right hxD ((mem_singleton_iff.mp hx) ▸ hrC)
      · right
        refine ⟨eq_empty_iff_forall_notMem.mpr fun x hxC ↦ by
          have hx : x ∈ ({r₂} : Set (Fin 4)) := hCD_eq ▸ Or.inl hxC
          exact hCD2.notMem_of_mem_left hxC ((mem_singleton_iff.mp hx) ▸ hrD),
          Subset.antisymm (hCD_eq ▸ subset_union_right) (singleton_subset_iff.mpr hrD)⟩
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [delete_empty] at hN2_eq
      exfalso
      have hW_nl : W₄.IsNonloop r₂ := indep_singleton.mp <|
        (twoSumFourVecMatroid_indep_iff K {r₂}).mpr ⟨by simp, fun h01 ↦ by
          rcases hp₂_01 with rfl | rfl
          · exact absurd (h01 (mem_insert 0 _)) (by simp [r₂])
          · exact absurd (h01 (mem_insert_of_mem 0 rfl)) (by simp [r₂])⟩
      have hrk0 : N₂.rk {p₂} = 0 := by
        have hu : ({r₂, p₂} : Set (Fin 4)) = {0, 1} := by
          rcases hp₂_01 with rfl | rfl <;> ext x <;> fin_cases x <;> simp [r₂]
        have hcrk := W₄.contract_rk_add_rk_eq {r₂} {p₂}
        rw [← hN2_eq, union_singleton, hu, (twoSumFourVecMatroid_rk_pair K).1,
          hW_nl.indep.rk_eq_ncard, ncard_singleton] at hcrk
        omega
      have hrk1 : N₂.rk {p₂} = 1 := by rw [hp₂_nl.indep.rk_eq_ncard, ncard_singleton]
      omega
    · rw [contract_empty] at hN2_eq
      have hE_card : N₂.E.ncard = 3 := by
        rw [hN2_E, twoSumFourVecMatroid_ground]
        have h23 : (univ \ {0, 1} : Set (Fin 4)) = {2, 3} := by
          ext x; fin_cases x <;> simp
        rw [h23]
        rcases hp₂_01 with rfl | rfl <;>
          rw [union_singleton, ncard_insert_of_notMem (by simp) (Set.toFinite _),
            ncard_pair (by decide : (2 : Fin 4) ≠ 3)]
      have hN2_ind_iff : ∀ I : Set (Fin 4), N₂.Indep I ↔ I ⊆ N₂.E ∧ I.ncard ≤ 2 := by
        intro I
        rw [hN2_eq, delete_indep_iff, twoSumFourVecMatroid_indep_iff]
        rw [delete_ground, twoSumFourVecMatroid_ground, Set.subset_sdiff,
          and_iff_right (subset_univ _)]
        constructor
        · rintro ⟨⟨hcard, _⟩, hdisj⟩; exact ⟨hdisj, hcard⟩
        · rintro ⟨hdisj, hcard⟩
          refine ⟨⟨hcard, fun h01 ↦ ?_⟩, hdisj⟩
          have hr_not : r₂ ∉ I := fun h ↦ disjoint_left.mp hdisj h rfl
          rcases hp₂_01 with rfl | rfl
          · exact hr_not (h01 (mem_insert_of_mem 0 rfl))
          · exact hr_not (h01 (mem_insert 0 _))
      let _ : Fintype N₂.E := (Set.toFinite _).fintype
      let e : N₂.E ≃ (unif 2 3).E :=
        (Fintype.equivFinOfCardEq (by simp [hE_card])).trans (Equiv.Set.univ (Fin 3)).symm
      refine ⟨Iso.ofForallIndep e fun J ↦ ?_⟩
      let Z : Set (Fin 4) := (↑) '' J
      have hZ_sub : Z ⊆ N₂.E := Subtype.coe_image_subset N₂.E J
      have himg_card : (((↑) '' (e '' J) : Set (Fin 3))).ncard = Z.ncard := by
        rw [ncard_image_of_injective _ Subtype.coe_injective,
          ncard_image_of_injective _ e.injective,
          ncard_image_of_injective _ Subtype.coe_injective]
      rw [unif_indep_iff, ← (Set.toFinite (((↑) '' (e '' J) : Set (Fin 3)))).cast_ncard_eq,
        himg_card]
      have hle_cast : (Z.ncard : ℕ∞) ≤ (2 : ℕ) ↔ Z.ncard ≤ 2 := Nat.cast_le
      rw [hle_cast]
      change N₂.Indep Z ↔ Z.ncard ≤ 2
      rw [hN2_ind_iff Z, and_iff_right hZ_sub]
  exact ⟨hN1_iso, hN2_iso⟩

private lemma unif_iso_sending {k n : ℕ} {α : Type*} {M : Matroid α} (hiso : M.IsIso (unif k n))
    {p : α} (hp : p ∈ M.E) (q : Fin n) :
    ∃ e : M.Iso (unif k n), e.image {p} = {q} := by
  obtain ⟨e₀⟩ := hiso
  let q₀ : Fin n := (e₀.toEquiv ⟨p, hp⟩).1
  let σ : Equiv.Perm (Fin n) := Equiv.swap q₀ q
  let e_σ : (unif k n).Iso (unif k n) :=
    let g : (unif k n).E ≃ (unif k n).E :=
      ⟨fun x ↦ ⟨σ x.1, trivial⟩, fun x ↦ ⟨σ.symm x.1, trivial⟩,
        fun x ↦ Subtype.ext (σ.symm_apply_apply x.1),
        fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)⟩
    Iso.ofForallIndep g fun J ↦ by
      have himg_card :
          (((↑) '' (g '' J) : Set (Fin n))).encard = (((↑) '' J : Set (Fin n))).encard := by
        have heq : ((↑) '' (g '' J) : Set (Fin n)) = σ '' ((↑) '' J) := by
          ext y; constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨g x, ⟨x, hx, rfl⟩, rfl⟩
        rw [heq, σ.injective.encard_image]
      simp only [unif_indep_iff, himg_card]
  refine ⟨e₀.trans e_σ, ?_⟩
  rw [iso_image_singleton (e₀.trans e_σ) hp]
  have hval : ((e₀.trans e_σ).toEquiv ⟨p, hp⟩).1 = q := by
    change σ (e₀.toEquiv ⟨p, hp⟩).1 = q
    exact Equiv.swap_apply_left q₀ q
  rw [hval]

/-- **Non-Vacuity Witness for `twoSumFourVecMatroid`**: for every division ring `K`,
`W₄ = twoSumFourVecMatroid K` is finite, connected, `K`-representable, admits the Tutte
`2`-separation `({0, 1}, {2, 3})` with `tutteConn = 1`, and is isomorphic to
`(unif 1 3).twoSumSum (unif 2 3) q₁ q₂` for any basepoints `q₁, q₂ : Fin 3`. -/
theorem twoSumFourVecMatroid_props (K : Type*) [DivisionRing K] :
    let W₄ := twoSumFourVecMatroid K
    W₄.Finite ∧ W₄.Connected ∧ W₄.IsRepresentableOver K ∧
      W₄.IsTutteSeparation 2 {0, 1} ∧ W₄.tutteConn {0, 1} = 1 ∧
      ∀ q₁ q₂ : Fin 3, W₄.IsIso ((unif 1 3).twoSumSum (unif 2 3) q₁ q₂) := by
  let W₄ := twoSumFourVecMatroid K
  have hfin : W₄.Finite := ⟨Set.toFinite _⟩
  have hrep : W₄.IsRepresentableOver K := vectorMatroid_isRepresentableOver K _ _
  have hc01 : W₄.IsCircuit {0, 1} := twoSumFourVecMatroid_isCircuit_zero_one K
  have hc023 : W₄.IsCircuit {0, 2, 3} := twoSumFourVecMatroid_isCircuit_triple K 0 (Or.inl rfl)
  have hconn : W₄.Connected := by
    rw [connected_iff_forall_circuitRel]
    intro e _ f _
    have h01 : W₄.CircuitRel 0 1 := hc01.circuitRel (mem_insert 0 _) (mem_insert_of_mem 0 rfl)
    have h02 : W₄.CircuitRel 0 2 :=
      hc023.circuitRel (mem_insert 0 _) (mem_insert_of_mem 0 (mem_insert 2 _))
    have h03 : W₄.CircuitRel 0 3 :=
      hc023.circuitRel (mem_insert 0 _) (mem_insert_of_mem 0 (mem_insert_of_mem 2 rfl))
    have h0e : ∀ x : Fin 4, W₄.CircuitRel 0 x := fun x ↦ by
      fin_cases x
      · exact (hc01.circuitRel (mem_insert 0 _) (mem_insert 0 _))
      · exact h01
      · exact h02
      · exact h03
    exact (h0e e).symm.trans (h0e f)
  obtain ⟨hrk01, hrk23, hrank⟩ := twoSumFourVecMatroid_rk_pair K
  have hcompl : W₄.E \ {0, 1} = {2, 3} := by
    rw [twoSumFourVecMatroid_ground]; ext x; fin_cases x <;> simp
  have hconn_eq : W₄.tutteConn {0, 1} = 1 := by
    rw [tutteConn_def, hcompl, hrk01, hrk23, hrank]
  have hsep : W₄.IsTutteSeparation 2 {0, 1} :=
    ⟨by omega, subset_univ _, (ncard_pair (by decide : (0 : Fin 4) ≠ 1)).ge,
      by rw [hcompl]; exact (ncard_pair (by decide : (2 : Fin 4) ≠ 3)).ge, by omega⟩
  have hiso : ∀ q₁ q₂ : Fin 3, W₄.IsIso ((unif 1 3).twoSumSum (unif 2 3) q₁ q₂) := by
    intro q₁ q₂
    obtain ⟨N₁, N₂, p₁, p₂, hN1_m, hN2_m, hp₁_Y, hp₂_X, hN1_E, hN2_E, _, _, _, _, _, _,
        hN1_fin, hN2_fin, _, _, hp₁_nl, hp₁_nc, hp₂_nl, hp₂_nc, hW_iso⟩ :=
      exists_twoSumSum_of_isTutteSeparation_two hsep
    have : N₁.Finite := hN1_fin
    have : N₂.Finite := hN2_fin
    obtain ⟨hN1_iso, hN2_iso⟩ := twoSumFourVecMatroid_minor_factors_isIso K hN1_m hN2_m hp₁_Y hp₂_X
      hN1_E hN2_E hp₁_nl hp₁_nc hp₂_nl hp₂_nc
    obtain ⟨e₁, he₁⟩ := unif_iso_sending hN1_iso hp₁_nl.mem_ground q₁
    obtain ⟨e₂, he₂⟩ := unif_iso_sending hN2_iso hp₂_nl.mem_ground q₂
    exact hW_iso.trans (twoSumSum_iso_of_isos hp₁_nl hp₂_nl e₁ e₂ he₁ he₂)
  exact ⟨hfin, hconn, hrep, hsep, hconn_eq, hiso⟩

/-- **Sharpness Witness (`U_{1,2} ⊕ U_{1,2}` Admits a Tutte `2`-Separation)**:
`D₄ := unifOn {0, 1} 1 ⊕ unifOn {2, 3} 1` is finite, disconnected, has no loops and no coloops,
and admits the Tutte `2`-separation `({0, 1}, {2, 3})` with `tutteConn = 0`. -/
theorem disjointSum_unifOn_one_two_isTutteSeparation_two :
    let D₄ : Matroid (Fin 4) :=
      (unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum (unifOn ({2, 3} : Set (Fin 4)) 1)
        (by rw [unifOn_ground, unifOn_ground, disjoint_left]; intro x hx1 hx2; fin_cases x <;>
          simp_all)
    D₄.Finite ∧ ¬ D₄.Connected ∧ D₄.IsTutteSeparation 2 {0, 1} ∧ D₄.tutteConn {0, 1} = 0 ∧
      (∀ i : Fin 4, D₄.IsNonloop i ∧ ¬ D₄.IsColoop i) := by
  let hdisj : Disjoint (unifOn ({0, 1} : Set (Fin 4)) 1).E
      (unifOn ({2, 3} : Set (Fin 4)) 1).E := by
    rw [unifOn_ground, unifOn_ground, disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all
  let D₄ : Matroid (Fin 4) :=
    (unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum (unifOn ({2, 3} : Set (Fin 4)) 1) hdisj
  have hD4_E : D₄.E = univ := by
    change ((unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum _ _).E = univ
    rw [disjointSum_ground_eq, unifOn_ground, unifOn_ground]
    ext x; fin_cases x <;> simp
  have hfin : D₄.Finite := ⟨Set.toFinite _⟩
  have hsep01 : D₄.IsSeparator {0, 1} := by
    simpa [unifOn_ground] using
      disjointSum_isSeparator_left (unifOn ({0, 1} : Set (Fin 4)) 1)
        (unifOn ({2, 3} : Set (Fin 4)) 1) hdisj
  have hnot_conn : ¬ D₄.Connected := by
    intro hconn
    have h01 : ({0, 1} : Set (Fin 4)) ≠ ∅ := fun h ↦ by
      have : (0 : Fin 4) ∈ (∅ : Set (Fin 4)) := h ▸ mem_insert 0 _
      exact this
    have h01' : ({0, 1} : Set (Fin 4)) ≠ D₄.E := by
      rw [hD4_E]
      intro h
      have : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := h ▸ trivial
      simp at this
    exact (hsep01.eq_empty_or_eq_ground).elim h01 h01'
  have hconn0 : D₄.tutteConn {0, 1} = 0 := hsep01.tutteConn_eq_zero
  have hcompl : D₄.E \ {0, 1} = {2, 3} := by
    rw [hD4_E]; ext x; fin_cases x <;> simp
  have hsep2 : D₄.IsTutteSeparation 2 {0, 1} :=
    ⟨by omega, hD4_E ▸ subset_univ _, (ncard_pair (by decide : (0 : Fin 4) ≠ 1)).ge,
      by rw [hcompl]; exact (ncard_pair (by decide : (2 : Fin 4) ≠ 3)).ge, by omega⟩
  have hnl_nc : ∀ i : Fin 4, D₄.IsNonloop i ∧ ¬ D₄.IsColoop i := fun i ↦ by
    have hind : ∀ I : Set (Fin 4),
        D₄.Indep I ↔ (I ∩ {0, 1}).encard ≤ 1 ∧ (I ∩ {2, 3}).encard ≤ 1 := fun I ↦ by
      change ((unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum _ _).Indep I ↔ _
      rw [disjointSum_indep_iff, unifOn_ground, unifOn_ground, unifOn_indep_iff, unifOn_indep_iff]
      have hsub : I ⊆ {0, 1} ∪ {2, 3} := by
        intro x _; fin_cases x <;> simp
      refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1.2, h2.2⟩, fun ⟨h1, h2⟩ ↦
        ⟨⟨inter_subset_right, h1⟩, ⟨inter_subset_right, h2⟩, hsub⟩⟩
    have hnl : D₄.IsNonloop i := by
      rw [← indep_singleton, hind]
      fin_cases i <;> simp
    have hnc : ¬ D₄.IsColoop i := fun hcol ↦ by
      have hB : ∃ B : Set (Fin 4), D₄.IsBase B ∧ i ∉ B := by
        have h02 : D₄.Indep {0, 2} := (hind _).mpr ⟨by
          have h : ({0, 2} ∩ {0, 1} : Set (Fin 4)) = {0} := by ext x; fin_cases x <;> simp
          rw [h, encard_singleton], by
          have h : ({0, 2} ∩ {2, 3} : Set (Fin 4)) = {2} := by ext x; fin_cases x <;> simp
          rw [h, encard_singleton]⟩
        have h13 : D₄.Indep {1, 3} := (hind _).mpr ⟨by
          have h : ({1, 3} ∩ {0, 1} : Set (Fin 4)) = {1} := by ext x; fin_cases x <;> simp
          rw [h, encard_singleton], by
          have h : ({1, 3} ∩ {2, 3} : Set (Fin 4)) = {3} := by ext x; fin_cases x <;> simp
          rw [h, encard_singleton]⟩
        have hle2 : ∀ I : Set (Fin 4), D₄.Indep I → I.ncard ≤ 2 := fun I hI ↦ by
          obtain ⟨h1, h2⟩ := (hind I).mp hI
          have hs : I = (I ∩ {0, 1}) ∪ (I ∩ {2, 3}) := by
            ext x; fin_cases x <;> simp
          have h1' : (I ∩ {0, 1}).ncard ≤ 1 := by
            rwa [← (Set.toFinite _).cast_ncard_eq, Nat.cast_le_one] at h1
          have h2' : (I ∩ {2, 3}).ncard ≤ 1 := by
            rwa [← (Set.toFinite _).cast_ncard_eq, Nat.cast_le_one] at h2
          calc I.ncard = ((I ∩ {0, 1}) ∪ (I ∩ {2, 3})).ncard := by rw [← hs]
            _ ≤ (I ∩ {0, 1}).ncard + (I ∩ {2, 3}).ncard := ncard_union_le _ _
            _ ≤ 2 := by omega
        have hbase_of_pair : ∀ B : Set (Fin 4), D₄.Indep B → B.ncard = 2 → D₄.IsBase B := by
          intro B hB hBc
          rw [isBase_iff_maximal_indep]
          refine ⟨hB, fun J hJ hBJ ↦ ?_⟩
          have := hle2 J hJ
          exact (eq_of_subset_of_ncard_le hBJ (by omega) (Set.toFinite J)).symm.subset
        fin_cases i
        · exact ⟨{1, 3}, hbase_of_pair {1, 3} h13 (ncard_pair (by decide)), by simp⟩
        · exact ⟨{0, 2}, hbase_of_pair {0, 2} h02 (ncard_pair (by decide)), by simp⟩
        · exact ⟨{1, 3}, hbase_of_pair {1, 3} h13 (ncard_pair (by decide)), by simp⟩
        · exact ⟨{0, 2}, hbase_of_pair {0, 2} h02 (ncard_pair (by decide)), by simp⟩
      obtain ⟨B, hB, hiB⟩ := hB
      exact hiB (hcol.mem_of_isBase hB)
    exact ⟨hnl, hnc⟩
  exact ⟨hfin, hnot_conn, hsep2, hconn0, hnl_nc⟩

private lemma connected_left_of_twoSumSum_ncard_three {β γ : Type*}
    {N₁ : Matroid β} {N₂ : Matroid γ} [N₁.Finite] [N₂.Finite] {p₁ : β} {p₂ : γ}
    (hp₁ : N₁.IsNonloop p₁) (hnc₁ : ¬ N₁.IsColoop p₁)
    (hp₂ : N₂.IsNonloop p₂) (hnc₂ : ¬ N₂.IsColoop p₂)
    (hcard₁ : N₁.E.ncard = 3)
    (hno_loop : ∀ x ∈ (N₁.twoSumSum N₂ p₁ p₂).E, (N₁.twoSumSum N₂ p₁ p₂).IsNonloop x)
    (hno_coloop : ∀ x ∈ (N₁.twoSumSum N₂ p₁ p₂).E, ¬ (N₁.twoSumSum N₂ p₁ p₂).IsColoop x) :
    N₁.Connected := by
  let S := N₁.twoSumSum N₂ p₁ p₂
  by_contra hdisc
  rw [Matroid.connected_iff] at hdisc
  push Not at hdisc
  obtain ⟨T, hTsep, hTne, hTground⟩ := hdisc
  have hsplit : T.ncard + (N₁.E \ T).ncard = 3 := by
    have := ncard_inter_add_ncard_sdiff_eq_ncard N₁.E T N₁.ground_finite
    rwa [inter_eq_self_of_subset_right hTsep.subset_ground, hcard₁] at this
  have hT_pos : 0 < T.ncard :=
    (ncard_pos (N₁.ground_finite.subset hTsep.subset_ground)).mpr hTne
  have hC_pos : 0 < (N₁.E \ T).ncard := by
    refine (ncard_pos (N₁.ground_finite.subset sdiff_subset)).mpr (nonempty_iff_ne_empty.mpr ?_)
    intro hemp
    exact hTground (Subset.antisymm hTsep.subset_ground (sdiff_eq_empty.mp hemp))
  obtain ⟨a, ha⟩ : ∃ a : β, N₁.IsSeparator {a} := by
    rcases (by omega : T.ncard = 1 ∨ (N₁.E \ T).ncard = 1) with h1 | h1
    · obtain ⟨a, rfl⟩ := ncard_eq_one.mp h1; exact ⟨a, hTsep⟩
    · obtain ⟨a, ha⟩ := ncard_eq_one.mp h1; exact ⟨a, ha ▸ hTsep.compl⟩
  have haE : a ∈ N₁.E := ha.subset_ground (mem_singleton a)
  have hap : a ≠ p₁ := by
    intro h
    subst h
    have hsep_rk := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp ha).2
    have h1 : N₁.rk {a} = 1 := by rw [hp₁.indep.rk_eq_ncard, ncard_singleton]
    have hdel := deleteElem_rank_eq_of_not_isColoop hnc₁
    rw [← rk_ground, delete_ground, delete_rk_eq, Set.sdiff_sdiff, union_self] at hdel
    omega
  have haS : Sum.inl a ∈ S.E := by
    dsimp only [S]
    rw [twoSumSum_def, delete_ground, parallelConnSum_def, parallelConn_ground,
      mapEmbedding_ground_eq]
    exact ⟨Or.inl ⟨a, haE, rfl⟩, fun h ↦ hap (Sum.inl.inj h)⟩
  have hsep_rk := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp ha).2
  rcases Nat.eq_zero_or_pos (N₁.rk {a}) with hrk0 | hrk_pos
  · have hS_rk0 : S.rk {Sum.inl a} = 0 := by
      have heq : ({Sum.inl a} : Set (β ⊕ γ)) = Sum.inl '' {a} ∪ Sum.inr '' ∅ := by simp
      change (N₁.twoSumSum N₂ p₁ p₂).rk {Sum.inl a} = 0
      rw [heq, twoSumSum_rk hp₁ hp₂ (by simp [hap.symm]) (notMem_empty p₂), hrk0, rk_empty,
        add_zero]
      exact min_eq_left (Nat.zero_le _)
    have hnl := hno_loop (Sum.inl a) haS
    have h1 : S.rk {Sum.inl a} = 1 := by rw [hnl.indep.rk_eq_ncard, ncard_singleton]
    omega
  · have hrk1 : N₁.rk {a} = 1 := by
      have := N₁.rk_le_ncard (finite_singleton a); rw [ncard_singleton] at this; omega
    have hrk_compl : N₁.rk (N₁.E \ {a}) = N₁.rank - 1 := by omega
    have hS_rk : S.rk (S.E \ {Sum.inl a}) ≤ S.rank - 1 := by
      have heq :
          S.E \ {Sum.inl a} = Sum.inl '' ((N₁.E \ {p₁}) \ {a}) ∪ Sum.inr '' (N₂.E \ {p₂}) := by
        dsimp only [S]
        rw [twoSumSum_def, delete_ground, parallelConnSum_def, parallelConn_ground,
          mapEmbedding_ground_eq, mapEmbedding_ground_eq]
        ext z; constructor
        · rintro ⟨⟨⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩, hnp⟩, hna⟩
          · exact Or.inl ⟨x, ⟨⟨hx, fun h ↦ hnp (congr_arg Sum.inl h)⟩,
              fun h ↦ hna (congr_arg Sum.inl h)⟩, rfl⟩
          · by_cases hyp : y = p₂
            · subst hyp; simp [parallelConnRightEmb_self] at hnp
            · rw [parallelConnRightEmb_of_ne p₁ hyp] at hnp hna ⊢
              exact Or.inr ⟨y, ⟨hy, hyp⟩, rfl⟩
        · rintro (⟨x, ⟨⟨hx, hxp⟩, hxa⟩, rfl⟩ | ⟨y, ⟨hy, hyp⟩, rfl⟩)
          · exact ⟨⟨Or.inl ⟨x, hx, rfl⟩, fun h ↦ hxp (Sum.inl.inj h)⟩,
              fun h ↦ hxa (Sum.inl.inj h)⟩
          · exact ⟨⟨Or.inr ⟨y, hy, parallelConnRightEmb_of_ne p₁ hyp⟩, Sum.inl_ne_inr.symm⟩,
              Sum.inl_ne_inr.symm⟩
      have hp1_not : p₁ ∉ (N₁.E \ {p₁}) \ {a} := fun h ↦ h.1.2 rfl
      have hp2_not : p₂ ∉ N₂.E \ {p₂} := fun h ↦ h.2 rfl
      change (N₁.twoSumSum N₂ p₁ p₂).rk (S.E \ {Sum.inl a}) ≤ S.rank - 1
      rw [heq, twoSumSum_rk hp₁ hp₂ hp1_not hp2_not]
      refine (min_le_right _ _).trans ?_
      have hins1 : insert p₁ ((N₁.E \ {p₁}) \ {a}) = N₁.E \ {a} := by
        ext x; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨⟨hx, _⟩, hxa⟩)
          · exact ⟨hp₁.mem_ground, hap.symm⟩
          · exact ⟨hx, hxa⟩
        · rintro ⟨hx, hxa⟩
          by_cases hxp : x = p₁
          · exact Or.inl hxp
          · exact Or.inr ⟨⟨hx, hxp⟩, hxa⟩
      have hins2 : insert p₂ (N₂.E \ {p₂}) = N₂.E :=
        insert_sdiff_singleton.trans (insert_eq_of_mem hp₂.mem_ground)
      rw [hins1, hins2, rk_ground, hrk_compl]
      have h2sum_rk : S.rank + 1 = N₁.rank + N₂.rank :=
        twoSumSum_rank hp₁ hp₂ (Or.inl hnc₁)
      have hrk1_pos : 1 ≤ N₁.rank := by
        have h1 : N₁.rk {p₁} = 1 := by rw [hp₁.indep.rk_eq_ncard, ncard_singleton]
        exact h1 ▸ N₁.rk_le_rank {p₁}
      have hrk2_pos : 1 ≤ N₂.rank := by
        have h1 : N₂.rk {p₂} = 1 := by rw [hp₂.indep.rk_eq_ncard, ncard_singleton]
        exact h1 ▸ N₂.rk_le_rank {p₂}
      omega
    have hnc := hno_coloop (Sum.inl a) haS
    have hdel := deleteElem_rank_eq_of_not_isColoop hnc
    rw [← rk_ground, delete_ground, delete_rk_eq, Set.sdiff_sdiff, union_self] at hdel
    change S.rk (S.E \ {Sum.inl a}) = S.rank at hdel
    have h2sum_rk : S.rank + 1 = N₁.rank + N₂.rank :=
      twoSumSum_rank hp₁ hp₂ (Or.inl hnc₁)
    have hrk1_pos : 1 ≤ N₁.rank := by
      have h1 : N₁.rk {p₁} = 1 := by rw [hp₁.indep.rk_eq_ncard, ncard_singleton]
      exact h1 ▸ N₁.rk_le_rank {p₁}
    have hrk2_pos : 1 ≤ N₂.rank := by
      have h1 : N₂.rk {p₂} = 1 := by rw [hp₂.indep.rk_eq_ncard, ncard_singleton]
      exact h1 ▸ N₂.rk_le_rank {p₂}
    omega

private noncomputable def twoSumSumSwapIso {β γ : Type*}
    {N₁ : Matroid β} {N₂ : Matroid γ} [N₁.Finite] [N₂.Finite] {p₁ : β} {p₂ : γ}
    (hp₁ : N₁.IsNonloop p₁) (hp₂ : N₂.IsNonloop p₂) :
    (N₁.twoSumSum N₂ p₁ p₂).Iso (N₂.twoSumSum N₁ p₂ p₁) := by
  let S₁ := N₁.twoSumSum N₂ p₁ p₂
  let S₂ := N₂.twoSumSum N₁ p₂ p₁
  have hS1_E : S₁.E = Sum.inl '' (N₁.E \ {p₁}) ∪ Sum.inr '' (N₂.E \ {p₂}) := by
    dsimp only [S₁]
    rw [twoSumSum_def, delete_ground, parallelConnSum_def, parallelConn_ground,
      mapEmbedding_ground_eq, mapEmbedding_ground_eq]
    ext z; constructor
    · rintro ⟨⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩, hnp⟩
      · exact Or.inl ⟨a, ⟨ha, fun h ↦ hnp (congr_arg Sum.inl h)⟩, rfl⟩
      · by_cases hbp : b = p₂
        · subst hbp; simp [parallelConnRightEmb_self] at hnp
        · rw [parallelConnRightEmb_of_ne p₁ hbp] at hnp ⊢
          exact Or.inr ⟨b, ⟨hb, hbp⟩, rfl⟩
    · rintro (⟨a, ⟨ha, hap⟩, rfl⟩ | ⟨b, ⟨hb, hbp⟩, rfl⟩)
      · exact ⟨Or.inl ⟨a, ha, rfl⟩, fun h ↦ hap (Sum.inl.inj h)⟩
      · exact ⟨Or.inr ⟨b, hb, parallelConnRightEmb_of_ne p₁ hbp⟩, Sum.inl_ne_inr.symm⟩
  have hS2_E : S₂.E = Sum.inl '' (N₂.E \ {p₂}) ∪ Sum.inr '' (N₁.E \ {p₁}) := by
    dsimp only [S₂]
    rw [twoSumSum_def, delete_ground, parallelConnSum_def, parallelConn_ground,
      mapEmbedding_ground_eq, mapEmbedding_ground_eq]
    ext z; constructor
    · rintro ⟨⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩, hnp⟩
      · exact Or.inl ⟨b, ⟨hb, fun h ↦ hnp (congr_arg Sum.inl h)⟩, rfl⟩
      · by_cases hap : a = p₁
        · subst hap; simp [parallelConnRightEmb_self] at hnp
        · rw [parallelConnRightEmb_of_ne p₂ hap] at hnp ⊢
          exact Or.inr ⟨a, ⟨ha, hap⟩, rfl⟩
    · rintro (⟨b, ⟨hb, hbp⟩, rfl⟩ | ⟨a, ⟨ha, hap⟩, rfl⟩)
      · exact ⟨Or.inl ⟨b, hb, rfl⟩, fun h ↦ hbp (Sum.inl.inj h)⟩
      · exact ⟨Or.inr ⟨a, ha, parallelConnRightEmb_of_ne p₂ hap⟩, Sum.inl_ne_inr.symm⟩
  let ψ : S₁.E ≃ S₂.E :=
    { toFun := fun z ↦ match z with
        | ⟨Sum.inl a, ha⟩ =>
            have ha' : a ∈ N₁.E \ {p₁} := by
              rw [hS1_E] at ha
              rcases ha with ⟨a', ha', h⟩ | ⟨_, _, h⟩
              · exact (Sum.inl.inj h) ▸ ha'
              · exact absurd h Sum.inr_ne_inl
            ⟨Sum.inr a, hS2_E ▸ Or.inr ⟨a, ha', rfl⟩⟩
        | ⟨Sum.inr b, hb⟩ =>
            have hb' : b ∈ N₂.E \ {p₂} := by
              rw [hS1_E] at hb
              rcases hb with ⟨_, _, h⟩ | ⟨b', hb', h⟩
              · exact absurd h Sum.inl_ne_inr
              · exact (Sum.inr.inj h) ▸ hb'
            ⟨Sum.inl b, hS2_E ▸ Or.inl ⟨b, hb', rfl⟩⟩
      invFun := fun w ↦ match w with
        | ⟨Sum.inl b, hb⟩ =>
            have hb' : b ∈ N₂.E \ {p₂} := by
              rw [hS2_E] at hb
              rcases hb with ⟨b', hb', h⟩ | ⟨_, _, h⟩
              · exact (Sum.inl.inj h) ▸ hb'
              · exact absurd h Sum.inr_ne_inl
            ⟨Sum.inr b, hS1_E ▸ Or.inr ⟨b, hb', rfl⟩⟩
        | ⟨Sum.inr a, ha⟩ =>
            have ha' : a ∈ N₁.E \ {p₁} := by
              rw [hS2_E] at ha
              rcases ha with ⟨_, _, h⟩ | ⟨a', ha', h⟩
              · exact absurd h Sum.inl_ne_inr
              · exact (Sum.inr.inj h) ▸ ha'
            ⟨Sum.inl a, hS1_E ▸ Or.inl ⟨a, ha', rfl⟩⟩
      left_inv := fun z ↦ by rcases z with ⟨a | b, _⟩ <;> rfl
      right_inv := fun w ↦ by rcases w with ⟨b | a, _⟩ <;> rfl }
  refine Iso.ofForallIndep ψ fun J ↦ ?_
  let Z₁ : Set (β ⊕ γ) := (↑) '' J
  have hZ1_sub : Z₁ ⊆ S₁.E := Subtype.coe_image_subset S₁.E J
  let A : Set β := {a ∈ N₁.E \ {p₁} | Sum.inl a ∈ Z₁}
  let B : Set γ := {b ∈ N₂.E \ {p₂} | Sum.inr b ∈ Z₁}
  have hZ1_eq : Z₁ = Sum.inl '' A ∪ Sum.inr '' B := by
    ext w; constructor
    · intro hw
      have hw' : w ∈ Sum.inl '' (N₁.E \ {p₁}) ∪ Sum.inr '' (N₂.E \ {p₂}) := hS1_E ▸ hZ1_sub hw
      rcases hw' with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact Or.inl ⟨a, ⟨ha, hw⟩, rfl⟩
      · exact Or.inr ⟨b, ⟨hb, hw⟩, rfl⟩
    · rintro (⟨a, ⟨_, ha⟩, rfl⟩ | ⟨b, ⟨_, hb⟩, rfl⟩)
      · exact ha
      · exact hb
  let Z₂ : Set (γ ⊕ β) := (↑) '' (ψ '' J)
  have hZ2_sub : Z₂ ⊆ S₂.E := Subtype.coe_image_subset S₂.E (ψ '' J)
  have hZ2_eq : Z₂ = Sum.inl '' B ∪ Sum.inr '' A := by
    ext w; constructor
    · rintro ⟨_, ⟨z, hzJ, rfl⟩, rfl⟩
      have hz' : z.1 ∈ Sum.inl '' (N₁.E \ {p₁}) ∪ Sum.inr '' (N₂.E \ {p₂}) :=
        hS1_E ▸ hZ1_sub (mem_image_of_mem Subtype.val hzJ)
      rcases z with ⟨a | b, hz⟩
      · rcases hz' with ⟨a', ha', h⟩ | ⟨_, _, h⟩
        · exact Or.inr ⟨a, ⟨(Sum.inl.inj h) ▸ ha', ⟨_, hzJ, rfl⟩⟩, rfl⟩
        · exact absurd h Sum.inr_ne_inl
      · rcases hz' with ⟨_, _, h⟩ | ⟨b', hb', h⟩
        · exact absurd h Sum.inl_ne_inr
        · exact Or.inl ⟨b, ⟨(Sum.inr.inj h) ▸ hb', ⟨_, hzJ, rfl⟩⟩, rfl⟩
    · rintro (⟨b, ⟨hb, z, hzJ, hzb⟩, rfl⟩ | ⟨a, ⟨ha, z, hzJ, hza⟩, rfl⟩)
      · rcases z with ⟨a' | b', hz⟩
        · exact absurd hzb Sum.inl_ne_inr
        · rw [← Sum.inr.inj hzb]
          exact ⟨ψ ⟨Sum.inr b', hz⟩, ⟨_, hzJ, rfl⟩, rfl⟩
      · rcases z with ⟨a' | b', hz⟩
        · rw [← Sum.inl.inj hza]
          exact ⟨ψ ⟨Sum.inl a', hz⟩, ⟨_, hzJ, rfl⟩, rfl⟩
        · exact absurd hza Sum.inr_ne_inl
  have hp₁A : p₁ ∉ A := fun h ↦ h.1.2 rfl
  have hp₂B : p₂ ∉ B := fun h ↦ h.1.2 rfl
  have hrk_eq : S₁.rk Z₁ = S₂.rk Z₂ := by
    change (N₁.twoSumSum N₂ p₁ p₂).rk Z₁ = (N₂.twoSumSum N₁ p₂ p₁).rk Z₂
    rw [hZ1_eq, hZ2_eq, twoSumSum_rk hp₁ hp₂ hp₁A hp₂B, twoSumSum_rk hp₂ hp₁ hp₂B hp₁A,
      Nat.add_comm (N₁.rk A), Nat.add_comm (N₁.rk (insert p₁ A)), min_comm]
  have hZ1_fin : Z₁.Finite := S₁.ground_finite.subset hZ1_sub
  have hZ2_fin : Z₂.Finite := S₂.ground_finite.subset hZ2_sub
  have hcard_eq : Z₂.ncard = Z₁.ncard := by
    change ((↑) '' (ψ '' J) : Set (γ ⊕ β)).ncard = ((↑) '' J : Set (β ⊕ γ)).ncard
    rw [ncard_image_of_injective _ Subtype.coe_injective,
      ncard_image_of_injective _ ψ.injective,
      ncard_image_of_injective _ Subtype.coe_injective]
  rw [← nullity_eq_zero_iff_indep hZ1_sub hZ1_fin, ← nullity_eq_zero_iff_indep hZ2_sub hZ2_fin,
    nullity_def, nullity_def, inter_eq_self_of_subset_left hZ1_sub,
    inter_eq_self_of_subset_left hZ2_sub, hrk_eq, hcard_eq]

/-- **Sharpness Witness (Connectedness Required in `exists_twoSumSum_of_isTutteSeparation_two`)**:
`D₄ := unifOn {0, 1} 1 ⊕ unifOn {2, 3} 1` is not isomorphic to `N₁.twoSumSum N₂ p₁ p₂` for any
finite matroids `N₁, N₂` with `N₁.E.ncard < 4`, `N₂.E.ncard < 4`, and nonloop, non-coloop
basepoints `p₁, p₂`. -/
theorem disjointSum_unifOn_one_two_not_isIso_twoSumSum {β γ : Type*}
    {N₁ : Matroid β} {N₂ : Matroid γ} [N₁.Finite] [N₂.Finite] {p₁ : β} {p₂ : γ}
    (hc₁ : N₁.E.ncard < 4) (hc₂ : N₂.E.ncard < 4)
    (hp₁ : N₁.IsNonloop p₁) (hnc₁ : ¬ N₁.IsColoop p₁)
    (hp₂ : N₂.IsNonloop p₂) (hnc₂ : ¬ N₂.IsColoop p₂) :
    ¬ ((unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum (unifOn ({2, 3} : Set (Fin 4)) 1)
        (by rw [unifOn_ground, unifOn_ground, disjoint_left]; intro x hx1 hx2; fin_cases x <;>
          simp_all)).IsIso (N₁.twoSumSum N₂ p₁ p₂) := by
  intro hiso
  let hdisj : Disjoint (unifOn ({0, 1} : Set (Fin 4)) 1).E
      (unifOn ({2, 3} : Set (Fin 4)) 1).E := by
    rw [unifOn_ground, unifOn_ground, disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all
  let D₄ : Matroid (Fin 4) :=
    (unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum (unifOn ({2, 3} : Set (Fin 4)) 1) hdisj
  let S := N₁.twoSumSum N₂ p₁ p₂
  obtain ⟨_, hD4_not_conn, _, _, hD4_nl_nc⟩ := disjointSum_unifOn_one_two_isTutteSeparation_two
  obtain ⟨e⟩ := hiso
  have hD4_E : D₄.E = univ := by
    change ((unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum _ _).E = univ
    rw [disjointSum_ground_eq, unifOn_ground, unifOn_ground]
    ext x; fin_cases x <;> simp
  have hS_card : S.E.ncard = 4 := by
    rw [← e.image_ground, e.ncard_image Subset.rfl, hD4_E]
    simp
  have hsum_card : N₁.E.ncard + N₂.E.ncard = 6 := by
    have := twoSumSum_ncard_ground hp₁.mem_ground hp₂.mem_ground
    dsimp only [S] at hS_card
    omega
  have h1_ge2 : 2 ≤ N₁.E.ncard := by
    by_contra! hlt
    have hE1 : N₁.E = {p₁} := by
      have := ncard_sdiff_singleton_add_one hp₁.mem_ground N₁.ground_finite
      have hemp : N₁.E \ {p₁} = ∅ := (ncard_eq_zero N₁.ground_finite.sdiff).mp (by omega)
      exact Subset.antisymm (sdiff_eq_empty.mp hemp) (singleton_subset_iff.mpr hp₁.mem_ground)
    have hcol : N₁.IsColoop p₁ := (isColoop_iff_forall_notMem_isCircuit hp₁.mem_ground).mpr
      fun C hC _ ↦ by
        have hsub : C ⊆ {p₁} := hE1 ▸ hC.subset_ground
        rcases subset_singleton_iff_eq.mp hsub with rfl | rfl
        · exact absurd rfl hC.nonempty.ne_empty
        · exact hC.dep.not_indep hp₁.indep
    exact hnc₁ hcol
  have h2_ge2 : 2 ≤ N₂.E.ncard := by
    by_contra! hlt
    have hE2 : N₂.E = {p₂} := by
      have := ncard_sdiff_singleton_add_one hp₂.mem_ground N₂.ground_finite
      have hemp : N₂.E \ {p₂} = ∅ := (ncard_eq_zero N₂.ground_finite.sdiff).mp (by omega)
      exact Subset.antisymm (sdiff_eq_empty.mp hemp) (singleton_subset_iff.mpr hp₂.mem_ground)
    have hcol : N₂.IsColoop p₂ := (isColoop_iff_forall_notMem_isCircuit hp₂.mem_ground).mpr
      fun C hC _ ↦ by
        have hsub : C ⊆ {p₂} := hE2 ▸ hC.subset_ground
        rcases subset_singleton_iff_eq.mp hsub with rfl | rfl
        · exact absurd rfl hC.nonempty.ne_empty
        · exact hC.dep.not_indep hp₂.indep
    exact hnc₂ hcol
  have hc1_3 : N₁.E.ncard = 3 := by omega
  have hc2_3 : N₂.E.ncard = 3 := by omega
  have hS_nl : ∀ x ∈ S.E, S.IsNonloop x := fun x hx ↦ by
    let y := (e.toEquiv.symm ⟨x, hx⟩).1
    have hy : y ∈ D₄.E := (e.toEquiv.symm ⟨x, hx⟩).2
    have hnl_y : D₄.IsNonloop y := (hD4_nl_nc y).1
    have heq : e.image {y} = {x} := by
      rw [iso_image_singleton e hy]
      exact congr_arg singleton (congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨x, hx⟩))
    exact (iso_isNonloop_of_singleton e hy heq).mpr hnl_y
  have hS_nc : ∀ x ∈ S.E, ¬ S.IsColoop x := fun x hx ↦ by
    let y := (e.toEquiv.symm ⟨x, hx⟩).1
    have hy : y ∈ D₄.E := (e.toEquiv.symm ⟨x, hx⟩).2
    have hnc_y : ¬ D₄.IsColoop y := (hD4_nl_nc y).2
    have heq : e.image {y} = {x} := by
      rw [iso_image_singleton e hy]
      exact congr_arg singleton (congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨x, hx⟩))
    rw [iso_isColoop_of_singleton e hy heq]; exact hnc_y
  have hN1_conn : N₁.Connected :=
    connected_left_of_twoSumSum_ncard_three hp₁ hnc₁ hp₂ hnc₂ hc1_3 hS_nl hS_nc
  have hN2_conn : N₂.Connected := by
    let eswap := twoSumSumSwapIso hp₁ hp₂
    have hS'_nl : ∀ y ∈ (N₂.twoSumSum N₁ p₂ p₁).E, (N₂.twoSumSum N₁ p₂ p₁).IsNonloop y :=
      fun y hy ↦ by
        let x := (eswap.toEquiv.symm ⟨y, hy⟩).1
        have hx : x ∈ S.E := (eswap.toEquiv.symm ⟨y, hy⟩).2
        have heq : eswap.image {x} = {y} := by
          rw [iso_image_singleton eswap hx]
          exact congr_arg singleton
            (congr_arg Subtype.val (eswap.toEquiv.apply_symm_apply ⟨y, hy⟩))
        exact (iso_isNonloop_of_singleton eswap hx heq).mpr (hS_nl x hx)
    have hS'_nc : ∀ y ∈ (N₂.twoSumSum N₁ p₂ p₁).E, ¬ (N₂.twoSumSum N₁ p₂ p₁).IsColoop y :=
      fun y hy ↦ by
        let x := (eswap.toEquiv.symm ⟨y, hy⟩).1
        have hx : x ∈ S.E := (eswap.toEquiv.symm ⟨y, hy⟩).2
        have heq : eswap.image {x} = {y} := by
          rw [iso_image_singleton eswap hx]
          exact congr_arg singleton
            (congr_arg Subtype.val (eswap.toEquiv.apply_symm_apply ⟨y, hy⟩))
        rw [iso_isColoop_of_singleton eswap hx heq]
        exact hS_nc x hx
    exact connected_left_of_twoSumSum_ncard_three hp₂ hnc₂ hp₁ hnc₁ hc2_3 hS'_nl hS'_nc
  have hS_conn : S.Connected := (twoSumSum_connected_iff hp₁ hp₂ hnc₁ hnc₂).mpr ⟨hN1_conn, hN2_conn⟩
  exact hD4_not_conn (e.connected_iff.mpr hS_conn)

end ExcludedMinorReduction

end PaperLib.Matroid
