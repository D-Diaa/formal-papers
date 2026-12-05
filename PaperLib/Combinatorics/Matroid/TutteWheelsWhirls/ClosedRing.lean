/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.Fan

import PaperLib.Combinatorics.Matroid.TutteWheelsWhirls.WhirlRepresentation

/-!
# Local Triangle–Triad Geometry and Closed Alternating Ring Classification

This module develops the local structural lemmas and closed-ring base classification underlying
Tutte's Wheels-and-Whirls Theorem (Tutte 1966; Oxley 2011, Proposition 8.4.3 and Section 8.8):

1. **Rank bounds, orthogonality, and local uniqueness under non-reducibility**:
   - `PaperLib.Matroid.three_le_rank_and_corank_of_no_threeConnected_minor`: a finite `3`-connected
     matroid on at least `4` elements with no `3`-connected single-element deletion or contraction
     satisfies `3 ≤ M.rank`, `3 ≤ M✶.rank`, and `6 ≤ M.E.ncard`.
   - `PaperLib.Matroid.isTriangle_ne_isTriad_and_ncard_inter`: in a finite `3`-connected matroid
     on at least `5` elements, no triangle equals a triad and every triangle–triad intersection has
     cardinality `0` or `2`.
   - `PaperLib.Matroid.not_four_elem_rk_le_two_of_no_threeConnected_minor`,
     `PaperLib.Matroid.not_two_isTriangle_ncard_inter_two`,
     `PaperLib.Matroid.not_two_isTriad_ncard_inter_two`: under non-reducibility, `M` has no
     `4`-element subset of rank at most `2`, no two distinct triangles intersect in `2` elements,
     and no two distinct triads intersect in `2` elements.
   - `PaperLib.Matroid.isIso_wheelMatroid_three_of_four_triangles`: a finite simple rank-`3`
     matroid on `6` elements containing the four triangles of $\mathcal{W}_3$ with no two distinct
     triangles sharing `2` elements is isomorphic to `wheelMatroid 3 le_rfl`.
2. **Base identification of closed alternating rings**:
   - `PaperLib.Matroid.closed_alternating_ring_isIso_wheel_or_whirl`: any finite connected matroid
     containing a closed cyclic ring of `m ≥ 3` alternating triangles and triads coincides with that
     ring, has rank `m`, and is isomorphic to `wheelMatroid m hm` if the rim is dependent or to
     `whirlMatroid m _` if the rim is independent.

## References

- W. T. Tutte, *Connectivity in Matroids*, Canad. J. Math. **18** (1966), 1301–1324,
  `doi:10.4153/cjm-1966-129-2`.
- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, Proposition 8.4.3 and
  Section 8.8, `doi:10.1093/acprof:oso/9780198566946.001.0001`.
-/

public section

open Set Function
open scoped Graph

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Rank Bounds, Orthogonality, and Local Uniqueness under Non-Reducibility -/

section LocalStructure

variable {α : Type*} {M : Matroid α}

private lemma dual_no_threeConnected_minor [M.Finite]
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected) :
    ∀ e ∈ M✶.E, ¬ (M✶ ＼ {e}).ThreeConnected ∧ ¬ (M✶ ／ {e}).ThreeConnected := by
  intro e he
  have heM : e ∈ M.E := he
  refine ⟨fun hdel ↦ (hno e heM).2 ?_, fun hcon ↦ (hno e heM).1 ?_⟩
  · have : (M ／ {e})✶.ThreeConnected := by rw [dual_contract]; exact hdel
    exact threeConnected_dual_iff.mp this
  · have : (M ＼ {e})✶.ThreeConnected := by rw [dual_delete]; exact hcon
    exact threeConnected_dual_iff.mp this

private lemma indep_of_ncard_le_two_of_threeConnected [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) {X : Set α} (hXE : X ⊆ M.E) (hcard : X.ncard ≤ 2) :
    M.Indep X := by
  rw [indep_iff_forall_subset_not_isCircuit hXE]
  intro C hCX hC
  have h3C : 3 ≤ C.ncard := h3.three_le_ncard_isCircuit h4 hC
  have hle : C.ncard ≤ X.ncard := Set.ncard_le_ncard hCX (M.ground_finite.subset hXE)
  omega

private lemma exists_pair_subset_of_two_le_ncard {S : Set α} (h2 : 2 ≤ S.ncard) :
    ∃ a b : α, a ≠ b ∧ ({a, b} : Set α) ⊆ S := by
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  have hcard' : (S \ {a}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem ha
  obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S \ {a}).ncard ≠ 0)
  refine ⟨a, b, Ne.symm hb.2, ?_⟩
  intro x hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb.1

private lemma three_le_rank_of_no_threeConnected_minor [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard)
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected) :
    3 ≤ M.rank := by
  obtain ⟨a₀, b₀, hab₀, hsub₀⟩ :=
    exists_pair_subset_of_two_le_ncard (by omega : 2 ≤ M.E.ncard)
  have hI₀ : M.Indep ({a₀, b₀} : Set α) :=
    indep_of_ncard_le_two_of_threeConnected h3 h4 hsub₀ (by rw [Set.ncard_pair hab₀])
  have h2le : 2 ≤ M.rank := by
    calc 2 = ({a₀, b₀} : Set α).ncard := (Set.ncard_pair hab₀).symm
      _ = M.rk {a₀, b₀} := hI₀.rk_eq_ncard.symm
      _ ≤ M.rank := M.rk_le_rank _
  by_contra hlt
  have hrank2 : M.rank = 2 := by omega
  have hrk_of_two_le : ∀ {Y : Set α}, Y ⊆ M.E → 2 ≤ Y.ncard → M.rk Y = 2 := by
    intro Y hYE hY2
    obtain ⟨u, v, huv, huvY⟩ := exists_pair_subset_of_two_le_ncard hY2
    have hIuv : M.Indep ({u, v} : Set α) :=
      indep_of_ncard_le_two_of_threeConnected h3 h4 (huvY.trans hYE) (by rw [Set.ncard_pair huv])
    have hge : 2 ≤ M.rk Y := by
      calc 2 = ({u, v} : Set α).ncard := (Set.ncard_pair huv).symm
        _ = M.rk {u, v} := hIuv.rk_eq_ncard.symm
        _ ≤ M.rk Y := M.rk_mono huvY
    have hle : M.rk Y ≤ 2 := by rw [← hrank2]; exact M.rk_le_rank Y
    omega
  obtain ⟨e, heE⟩ := Set.nonempty_of_ncard_ne_zero (by omega : M.E.ncard ≠ 0)
  have hconn : (M ＼ {e}).Connected := h3.connected_delete_singleton h4 heE
  have hdel_rank : (M ＼ {e}).rank = 2 := by
    rw [deleteElem_rank_eq_of_not_isColoop (h3.not_isColoop h4), hrank2]
  have h3del : (M ＼ {e}).ThreeConnected := by
    intro X
    refine ⟨connected_iff_forall_not_isTutteSeparation_one.mp hconn X, fun h2sep ↦ ?_⟩
    obtain ⟨_, hXE, hX2, hXc2, hlam⟩ := h2sep
    have hXE' : X ⊆ M.E \ {e} := by rwa [delete_ground] at hXE
    have hXc' : (M ＼ {e}).E \ X ⊆ M.E \ {e} := by rw [delete_ground]; exact Set.sdiff_subset
    have hrkX : (M ＼ {e}).rk X = 2 := by
      rw [delete_rk_eq, sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr
        fun heX ↦ (hXE' heX).2 rfl)]
      exact hrk_of_two_le (hXE'.trans Set.sdiff_subset) hX2
    have hrkXc : (M ＼ {e}).rk ((M ＼ {e}).E \ X) = 2 := by
      rw [delete_rk_eq, sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr
        fun heXc ↦ (hXc' heXc).2 rfl)]
      exact hrk_of_two_le (hXc'.trans Set.sdiff_subset) hXc2
    have hadd := tutteConn_add_rank (M := M ＼ {e}) X
    omega
  exact (hno e heE).1 h3del

/-- **Rank and Corank Lower Bounds under Non-Reducibility**: if `M` is a finite `3`-connected
matroid with `4 ≤ M.E.ncard` such that neither `M ＼ {e}` nor `M ／ {e}` is `3`-connected for any
`e ∈ M.E`, then `3 ≤ M.rank`, `3 ≤ M✶.rank`, and `6 ≤ M.E.ncard`. -/
theorem three_le_rank_and_corank_of_no_threeConnected_minor [M.Finite]
    (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard)
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected) :
    3 ≤ M.rank ∧ 3 ≤ M✶.rank ∧ 6 ≤ M.E.ncard := by
  have hr : 3 ≤ M.rank := three_le_rank_of_no_threeConnected_minor h3 h4 hno
  have hr' : 3 ≤ M✶.rank := three_le_rank_of_no_threeConnected_minor h3.dual
    (by simpa only [dual_ground] using h4) (dual_no_threeConnected_minor hno)
  have hsum := rank_add_dual_rank M
  exact ⟨hr, hr', by omega⟩

/-- **Triangle–Triad Intersection Dichotomy**: in a finite `3`-connected matroid `M` with
`5 ≤ M.E.ncard`, every triangle `T` and every triad `D` satisfy `T ≠ D` and
`(T ∩ D).ncard = 0 ∨ (T ∩ D).ncard = 2`. -/
theorem isTriangle_ne_isTriad_and_ncard_inter [M.Finite] (h3 : M.ThreeConnected)
    (h5 : 5 ≤ M.E.ncard) {T D : Set α} (hT : isTriangle M T) (hD : isTriad M D) :
    T ≠ D ∧ ((T ∩ D).ncard = 0 ∨ (T ∩ D).ncard = 2) := by
  have hne : T ≠ D := by
    intro hEq
    subst hEq
    have hTE : T ⊆ M.E := hT.1.subset_ground
    have hrkT : M.rk T = 2 := by
      have hcirc := isCircuit_rk_add_one hT.1
      have hcard := hT.2
      omega
    have hHyp : M.IsHyperplane (M.E \ T) := (isCocircuit_iff_compl_isHyperplane.mp hD.1).1
    have hrkCompl : M.rk (M.E \ T) + 1 = M.rank :=
      (isHyperplane_iff_rk_add_one_eq_rank.mp hHyp).2
    have hlam : M.tutteConn T = 1 := by
      have hadd := tutteConn_add_rank (M := M) T
      omega
    have hcompl_card : 2 ≤ (M.E \ T).ncard := by
      have hsum := ncard_add_ncard_compl (M := M) hTE
      have hcard := hT.2
      omega
    exact (h3 T).2 ⟨by omega, hTE, by rw [hT.2]; omega, hcompl_card, by omega⟩
  refine ⟨hne, ?_⟩
  by_cases hne_inter : (T ∩ D).Nonempty
  · right
    have hge : 2 ≤ (T ∩ D).ncard := two_le_ncard_inter_of_isTriangle_of_isTriad hT hD hne_inter
    have hle : (T ∩ D).ncard ≤ 2 := by
      by_contra hgt
      have hTfin : T.Finite := M.ground_finite.subset hT.1.subset_ground
      have hDfin : D.Finite := M.ground_finite.subset hD.1.subset_ground
      have hT3 : T.ncard = 3 := hT.2
      have hD3 : D.ncard = 3 := hD.2
      have h1 : T ∩ D = T := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by omega) hTfin
      have h2 : T ∩ D = D := Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by omega) hDfin
      exact hne (h1.symm.trans h2)
    omega
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp hne_inter, Set.ncard_empty]

/-- **Exclusion of Four-Point Lines under Non-Reducibility**: in a finite `3`-connected matroid `M`
with `5 ≤ M.E.ncard` and no `3`-connected single-element deletion or contraction, no `4`-element
subset `L ⊆ M.E` satisfies `M.rk L ≤ 2`. -/
theorem not_four_elem_rk_le_two_of_no_threeConnected_minor [M.Finite] (h3 : M.ThreeConnected)
    (h5 : 5 ≤ M.E.ncard)
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected)
    {L : Set α} (hLE : L ⊆ M.E) (hL4 : L.ncard = 4) :
    ¬ M.rk L ≤ 2 := by
  intro hrkL
  have h4 : 4 ≤ M.E.ncard := by omega
  have hLfin : L.Finite := M.ground_finite.subset hLE
  have htri_sub : ∀ {T : Set α}, T ⊆ L → T.ncard = 3 → isTriangle M T := fun hTL hT3 ↦
    ⟨isCircuit_of_rk_le_two_ncard_three h3 h4 (hTL.trans hLE) hT3
      ((M.rk_mono hTL).trans hrkL), hT3⟩
  obtain ⟨a, haL⟩ := Set.nonempty_of_ncard_ne_zero (by omega : L.ncard ≠ 0)
  have hLdiff : (L \ {a}).ncard = 3 := by rw [Set.ncard_sdiff_singleton_of_mem haL, hL4]
  obtain ⟨b, c, d, hbc, hbd, hcd, hLdiff_eq⟩ := Set.ncard_eq_three.mp hLdiff
  have ha_ne : a ≠ b ∧ a ≠ c ∧ a ≠ d := by
    have hb : b ∈ L \ {a} := hLdiff_eq ▸ Set.mem_insert b _
    have hc : c ∈ L \ {a} := hLdiff_eq ▸ Set.mem_insert_of_mem _ (Set.mem_insert c _)
    have hd : d ∈ L \ {a} :=
      hLdiff_eq ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton d))
    exact ⟨Ne.symm hb.2, Ne.symm hc.2, Ne.symm hd.2⟩
  have hL_eq : L = {a, b, c, d} := by
    ext x
    constructor
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      · have hx' : x ∈ L \ {a} := ⟨hx, hxa⟩
        rw [hLdiff_eq] at hx'
        exact Or.inr hx'
    · rintro (rfl | hx)
      · exact haL
      · rw [← hLdiff_eq] at hx; exact hx.1
  have habc_sub : ({a, b, c} : Set α) ⊆ L := by
    rw [hL_eq]; intro x hx; rcases hx with rfl | rfl | rfl <;> simp
  have habc_card : ({a, b, c} : Set α).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [ha_ne.1, ha_ne.2.1]), Set.ncard_pair hbc]
  have habc_tri : isTriangle M {a, b, c} := htri_sub habc_sub habc_card
  have haE : a ∈ M.E := hLE haL
  have hbE : b ∈ M.E := hLE (habc_sub (by simp))
  obtain ⟨z, hzE, ⟨hza, hzb, hzc⟩, hDcases⟩ := h3.exists_triad_of_triangle h4
    ha_ne.1 ha_ne.2.1 hbc habc_tri.1 (hno a haE).1 (hno b hbE).1
  have hcontra : ∀ {u v : α}, u ∈ L → v ∈ L → u ≠ v → z ≠ u → z ≠ v →
      M.IsCocircuit {u, v, z} → False := by
    intro u v huL hvL huv hzu hzv hDcirc
    have hDcard : ({u, v, z} : Set α).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [huv, hzu.symm]), Set.ncard_pair hzv.symm]
    have hD : isTriad M {u, v, z} := ⟨hDcirc, hDcard⟩
    by_cases hzL : z ∈ L
    · have hDsub : ({u, v, z} : Set α) ⊆ L := by
        intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
      exact (isTriangle_ne_isTriad_and_ncard_inter h3 h5 (htri_sub hDsub hDcard) hD).1 rfl
    · have huv_sub : ({u, v} : Set α) ⊆ L := by
        intro x hx; rcases hx with rfl | rfl <;> assumption
      have hrem_card : (L \ {u, v}).ncard = 2 := by
        have hsum := Set.ncard_sdiff_add_ncard_of_subset huv_sub hLfin
        rw [Set.ncard_pair huv, hL4] at hsum
        omega
      obtain ⟨w₁, w₂, hw12, hrem_eq⟩ := Set.ncard_eq_two.mp hrem_card
      have hw1 : w₁ ∈ L ∧ w₁ ≠ u ∧ w₁ ≠ v := by
        have hmem : w₁ ∈ L \ {u, v} := hrem_eq ▸ Set.mem_insert w₁ _
        exact ⟨hmem.1, by intro h; exact hmem.2 (Or.inl h), by intro h; exact hmem.2 (Or.inr h)⟩
      have hw2 : w₂ ∈ L ∧ w₂ ≠ u ∧ w₂ ≠ v := by
        have hmem : w₂ ∈ L \ {u, v} := hrem_eq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton w₂)
        exact ⟨hmem.1, by intro h; exact hmem.2 (Or.inl h), by intro h; exact hmem.2 (Or.inr h)⟩
      have hT'_sub : ({u, w₁, w₂} : Set α) ⊆ L := by
        intro x hx; rcases hx with rfl | rfl | rfl <;> simp [huL, hw1.1, hw2.1]
      have hT'_card : ({u, w₁, w₂} : Set α).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hw1.2.1.symm, hw2.2.1.symm]),
          Set.ncard_pair hw12]
      have hT' : isTriangle M {u, w₁, w₂} := htri_sub hT'_sub hT'_card
      have hinter : ({u, w₁, w₂} : Set α) ∩ {u, v, z} = {u} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hu | hv | hz⟩
          · exact hu
          · exact (huv hv).elim
          · exact (hzu hz.symm).elim
          · exact (hw1.2.1 hu).elim
          · exact (hw1.2.2 hv).elim
          · exact (hzL (hz ▸ hw1.1)).elim
          · exact (hw2.2.1 hu).elim
          · exact (hw2.2.2 hv).elim
          · exact (hzL (hz ▸ hw2.1)).elim
        · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
      exact isTriangle_inter_isTriad_ne_singleton hT' hD u hinter
  rcases hDcases with hD1 | hD2
  · exact hcontra haL (habc_sub (by simp)) ha_ne.1 hza hzb hD1
  · exact hcontra haL (habc_sub (by simp)) ha_ne.2.1 hza hzc hD2

/-- **No Two Triangles Share Two Elements under Non-Reducibility**: in a finite `3`-connected
matroid `M` with `5 ≤ M.E.ncard` and no `3`-connected single-element deletion or contraction, no
two triangles intersect in `2` elements. -/
theorem not_two_isTriangle_ncard_inter_two [M.Finite] (h3 : M.ThreeConnected)
    (h5 : 5 ≤ M.E.ncard)
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected)
    {T₁ T₂ : Set α} (hT₁ : isTriangle M T₁) (hT₂ : isTriangle M T₂) :
    (T₁ ∩ T₂).ncard ≠ 2 := by
  intro h2
  have hT₁fin : T₁.Finite := M.ground_finite.subset hT₁.1.subset_ground
  have hT₂fin : T₂.Finite := M.ground_finite.subset hT₂.1.subset_ground
  have hUcard : (T₁ ∪ T₂).ncard = 4 := by
    have hsum := Set.ncard_union_add_ncard_inter T₁ T₂ hT₁fin hT₂fin
    have h1 := hT₁.2
    have h2' := hT₂.2
    omega
  have hUE : T₁ ∪ T₂ ⊆ M.E := Set.union_subset hT₁.1.subset_ground hT₂.1.subset_ground
  have hcl_sub : T₁ ∪ T₂ ⊆ M.closure (T₁ ∩ T₂) := by
    have hmem_cl : ∀ {T : Set α}, isTriangle M T → T₁ ∩ T₂ ⊆ T → T ⊆ M.closure (T₁ ∩ T₂) := by
      intro T hT hsub x hxT
      by_cases hxI : x ∈ T₁ ∩ T₂
      · exact M.subset_closure (T₁ ∩ T₂) (Set.inter_subset_left.trans hT₁.1.subset_ground) hxI
      · have hEq : T \ {x} = T₁ ∩ T₂ := by
          have hsub' : T₁ ∩ T₂ ⊆ T \ {x} := fun y hy ↦ ⟨hsub hy, fun hyx ↦ hxI (hyx ▸ hy)⟩
          have hcard' : (T \ {x}).ncard = 2 := by rw [Set.ncard_sdiff_singleton_of_mem hxT, hT.2]
          exact (Set.eq_of_subset_of_ncard_le hsub' (by omega)
            ((M.ground_finite.subset hT.1.subset_ground).subset Set.sdiff_subset)).symm
        rw [← hEq]
        exact hT.1.mem_closure_sdiff_singleton_of_mem hxT
    exact Set.union_subset (hmem_cl hT₁ Set.inter_subset_left) (hmem_cl hT₂ Set.inter_subset_right)
  have hrk : M.rk (T₁ ∪ T₂) ≤ 2 := by
    calc M.rk (T₁ ∪ T₂) ≤ M.rk (M.closure (T₁ ∩ T₂)) := M.rk_mono hcl_sub
      _ = M.rk (T₁ ∩ T₂) := M.rk_closure_eq _
      _ ≤ (T₁ ∩ T₂).ncard := rk_le_ncard (hT₁fin.subset Set.inter_subset_left)
      _ = 2 := h2
  exact not_four_elem_rk_le_two_of_no_threeConnected_minor h3 h5 hno hUE hUcard hrk

/-- **No Two Triads Share Two Elements under Non-Reducibility**: dual of
`PaperLib.Matroid.not_two_isTriangle_ncard_inter_two`. -/
theorem not_two_isTriad_ncard_inter_two [M.Finite] (h3 : M.ThreeConnected)
    (h5 : 5 ≤ M.E.ncard)
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected)
    {D₁ D₂ : Set α} (hD₁ : isTriad M D₁) (hD₂ : isTriad M D₂) :
    (D₁ ∩ D₂).ncard ≠ 2 :=
  not_two_isTriangle_ncard_inter_two h3.dual (by simpa only [dual_ground] using h5)
    (dual_no_threeConnected_minor hno) ((isTriangle_dual_iff M D₁).mpr hD₁)
    ((isTriangle_dual_iff M D₂).mpr hD₂)

private noncomputable def comapIso {k : ℕ} (f : Fin k ↪ α) (hE : M.E = Set.range f) :
    (M.comap f).Iso M :=
  have hmem : ∀ y : M.E, ∃ i : Fin k, f i = y.val := fun y ↦ by
    have hy : y.val ∈ Set.range f := hE ▸ y.property
    exact hy
  let g : (M.comap f).E ≃ M.E :=
    { toFun := fun x ↦ ⟨f x.val, hE ▸ ⟨x.val, rfl⟩⟩
      invFun := fun y ↦ ⟨(hmem y).choose, by
        rw [comap_ground_eq]
        change f (hmem y).choose ∈ M.E
        rw [(hmem y).choose_spec]
        exact y.property⟩
      left_inv := fun x ↦ Subtype.ext (f.injective (hmem ⟨f x.val, hE ▸ ⟨x.val, rfl⟩⟩).choose_spec)
      right_inv := fun y ↦ Subtype.ext (hmem y).choose_spec }
  Iso.ofForallIndep g fun I ↦ by
    rw [comap_indep_iff, and_iff_left f.injective.injOn]
    have himg : (Subtype.val '' (g '' I) : Set α) = f '' (Subtype.val '' I) := by
      ext y
      simp only [Set.mem_image, g, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨x.val, ⟨x, hxI, rfl⟩, rfl⟩
      · rintro ⟨i, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨⟨f x.val, hE ▸ ⟨x.val, rfl⟩⟩, ⟨x, hxI, rfl⟩, rfl⟩
    rw [himg]

private lemma comapIso_image {k : ℕ} (f : Fin k ↪ α) (hE : M.E = Set.range f) (S : Set (Fin k)) :
    (comapIso (M := M) f hE).image S = f '' S := by
  ext y
  simp only [Iso.image, comapIso, Iso.ofForallIndep_toEquiv, Equiv.coe_fn_mk,
    Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩; exact ⟨x.val, hxS, rfl⟩
  · rintro ⟨i, hiS, rfl⟩
    have hiE : i ∈ (M.comap f).E := by rw [comap_ground_eq, hE]; exact ⟨i, rfl⟩
    exact ⟨⟨f i, hE ▸ ⟨i, rfl⟩⟩, ⟨⟨i, hiE⟩, hiS, rfl⟩, rfl⟩

private lemma comap_ground_univ {k : ℕ} (f : Fin k ↪ α) (hE : M.E = Set.range f) :
    (M.comap f).E = Set.univ := by
  rw [comap_ground_eq, hE]
  ext i; simp

private lemma fin_six_pair_classify (u v : Fin 6) (huv : u ≠ v) :
    (u ∈ ({0, 1, 2} : Set (Fin 6)) ∧ v ∈ ({0, 1, 2} : Set (Fin 6))) ∨
    (u ∈ ({2, 3, 4} : Set (Fin 6)) ∧ v ∈ ({2, 3, 4} : Set (Fin 6))) ∨
    (u ∈ ({4, 5, 0} : Set (Fin 6)) ∧ v ∈ ({4, 5, 0} : Set (Fin 6))) ∨
    (u ∈ ({1, 3, 5} : Set (Fin 6)) ∧ v ∈ ({1, 3, 5} : Set (Fin 6))) ∨
    ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)) ∨
    ((u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)) ∨
    ((u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2)) := by
  fin_cases u <;> fin_cases v <;> simp_all

private lemma isTriangle_iff_four_of_fin_six {N : Matroid (Fin 6)}
    (hno2 : ∀ T₁ T₂, isTriangle N T₁ → isTriangle N T₂ → T₁ ≠ T₂ → (T₁ ∩ T₂).ncard ≠ 2)
    (hT0 : isTriangle N ({0, 1, 2} : Set (Fin 6)))
    (hT1 : isTriangle N ({2, 3, 4} : Set (Fin 6)))
    (hT2 : isTriangle N ({4, 5, 0} : Set (Fin 6)))
    (hT3 : isTriangle N ({1, 3, 5} : Set (Fin 6)))
    (T : Set (Fin 6)) :
    isTriangle N T ↔
      T = {0, 1, 2} ∨ T = {2, 3, 4} ∨ T = {4, 5, 0} ∨ T = {1, 3, 5} := by
  constructor
  · intro hT
    by_contra hnot
    push Not at hnot
    obtain ⟨hne0, hne1, hne2, hne3⟩ := hnot
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.mp hT.2
    have hnot_sub : ∀ {U : Set (Fin 6)} {u v : Fin 6}, isTriangle N U →
        ({a, b, c} : Set (Fin 6)) ≠ U → u ≠ v →
        u ∈ ({a, b, c} : Set (Fin 6)) → v ∈ ({a, b, c} : Set (Fin 6)) →
        ¬ (u ∈ U ∧ v ∈ U) := by
      intro U u v hU hne huv huT hvT ⟨huU, hvU⟩
      have h2le : 2 ≤ (({a, b, c} : Set (Fin 6)) ∩ U).ncard := by
        calc 2 = ({u, v} : Set (Fin 6)).ncard := (Set.ncard_pair huv).symm
          _ ≤ (({a, b, c} : Set (Fin 6)) ∩ U).ncard := Set.ncard_le_ncard
              (by
                intro x hx
                rcases hx with rfl | rfl
                · exact ⟨huT, huU⟩
                · exact ⟨hvT, hvU⟩)
              (Set.toFinite _)
      have hlt3 : (({a, b, c} : Set (Fin 6)) ∩ U).ncard < 3 := by
        by_contra hge3
        have h1 : ({a, b, c} : Set (Fin 6)) ∩ U = {a, b, c} :=
          Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by rw [hT.2]; omega) (Set.toFinite _)
        have h2 : ({a, b, c} : Set (Fin 6)) ∩ U = U :=
          Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by rw [hU.2]; omega) (Set.toFinite _)
        exact hne (h1.symm.trans h2)
      exact hno2 _ _ hT hU hne (by omega)
    have hopp : ∀ {u v : Fin 6}, u ≠ v → u ∈ ({a, b, c} : Set (Fin 6)) →
        v ∈ ({a, b, c} : Set (Fin 6)) →
        ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)) ∨
        ((u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)) ∨
        ((u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2)) := by
      intro u v huv hu hv
      rcases fin_six_pair_classify u v huv with h | h | h | h | h
      · exact (hnot_sub hT0 hne0 huv hu hv h).elim
      · exact (hnot_sub hT1 hne1 huv hu hv h).elim
      · exact (hnot_sub hT2 hne2 huv hu hv h).elim
      · exact (hnot_sub hT3 hne3 huv hu hv h).elim
      · exact h
    have h1 := hopp hab (by simp) (by simp)
    have h2 := hopp hac (by simp) (by simp)
    rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rcases h2 with (⟨h1', h2'⟩ | ⟨h1', h2'⟩) | (⟨h1', h2'⟩ | ⟨h1', h2'⟩) |
        (⟨h1', h2'⟩ | ⟨h1', h2'⟩) <;>
      simp_all
  · rintro (rfl | rfl | rfl | rfl) <;> assumption

private lemma indep_iff_of_simple_rank_three {N : Matroid (Fin 6)} [N.Finite] [N.Simple]
    (hE : N.E = Set.univ) (hrank : N.rank = 3) (I : Set (Fin 6)) :
    N.Indep I ↔ I.ncard ≤ 2 ∨ (I.ncard = 3 ∧ ¬ isTriangle N I) := by
  have hIE : I ⊆ N.E := by rw [hE]; exact Set.subset_univ _
  constructor
  · intro hI
    have hle : I.ncard ≤ 3 := by rw [← hrank, ← hI.rk_eq_ncard]; exact N.rk_le_rank I
    by_cases h2 : I.ncard ≤ 2
    · exact Or.inl h2
    · exact Or.inr ⟨by omega, fun hT ↦ hT.1.dep.not_indep hI⟩
  · rintro (h2 | ⟨h3, hnotT⟩)
    · refine N.indep_of_encard_le_two hIE ?_
      rw [← (Set.toFinite I).cast_ncard_eq]
      exact_mod_cast h2
    · by_contra hnotI
      have hdep : N.Dep I := (not_indep_iff hIE).mp hnotI
      obtain ⟨C, hCI, hC⟩ := hdep.exists_isCircuit_subset
      have hC3 : 3 ≤ C.ncard := by
        have h3e := hC.three_le_encard
        rw [← (Set.toFinite C).cast_ncard_eq] at h3e
        exact_mod_cast h3e
      have hEq : C = I := Set.eq_of_subset_of_ncard_le hCI (by omega) (Set.toFinite I)
      exact hnotT ⟨hEq ▸ hC, h3⟩

/-- **Recognition of the Rank-`3` Wheel $\mathcal{W}_3$**: a simple rank-`3` matroid `M` on
a `6`-element ground set `Set.range f` (`f : Fin 6 ↪ α`) in which no two distinct triangles
intersect in `2` elements and the four triples `{f 0, f 1, f 2}`, `{f 2, f 3, f 4}`,
`{f 4, f 5, f 0}`, `{f 1, f 3, f 5}` are triangles is isomorphic to `wheelMatroid 3 le_rfl`. -/
theorem isIso_wheelMatroid_three_of_four_triangles [M.Simple]
    (hrank : M.rank = 3) (f : Fin 6 ↪ α) (hE : M.E = Set.range f)
    (hno2 : ∀ T₁ T₂, isTriangle M T₁ → isTriangle M T₂ → T₁ ≠ T₂ → (T₁ ∩ T₂).ncard ≠ 2)
    (hT0 : isTriangle M {f 0, f 1, f 2}) (hT1 : isTriangle M {f 2, f 3, f 4})
    (hT2 : isTriangle M {f 4, f 5, f 0}) (hT3 : isTriangle M {f 1, f 3, f 5}) :
    M.IsIso (wheelMatroid 3 le_rfl) := by
  let N := M.comap f
  let φ : N.Iso M := comapIso f hE
  have hNE : N.E = Set.univ := comap_ground_univ f hE
  have _ : N.Finite := ⟨by rw [hNE]; exact Set.finite_univ⟩
  have hNrank : N.rank = 3 := by rw [φ.rank_eq, hrank]
  have _ : N.Simple := ⟨fun I _ hI2 ↦ by
    rw [comap_indep_iff, and_iff_left f.injective.injOn]
    refine M.indep_of_encard_le_two (by rw [hE]; exact Set.image_subset_range _ _) ?_
    rwa [f.injective.encard_image]⟩
  have hNno2 : ∀ T₁ T₂, isTriangle N T₁ → isTriangle N T₂ → T₁ ≠ T₂ → (T₁ ∩ T₂).ncard ≠ 2 := by
    intro T₁ T₂ h1 h2 hne hcard
    have h1' : isTriangle M (f '' T₁) := by
      rw [← comapIso_image f hE]
      exact (Iso.isTriangle_image_iff φ (by rw [hNE]; exact Set.subset_univ _)).mpr h1
    have h2' : isTriangle M (f '' T₂) := by
      rw [← comapIso_image f hE]
      exact (Iso.isTriangle_image_iff φ (by rw [hNE]; exact Set.subset_univ _)).mpr h2
    have hne' : f '' T₁ ≠ f '' T₂ := fun hEq ↦ hne (f.injective.image_injective hEq)
    have hinter : (f '' T₁ ∩ f '' T₂).ncard = 2 := by
      rw [← Set.image_inter f.injective, Set.ncard_image_of_injective _ f.injective, hcard]
    exact hno2 _ _ h1' h2' hne' hinter
  have hNT : ∀ {a b c : Fin 6}, isTriangle M {f a, f b, f c} → isTriangle N {a, b, c} := by
    intro a b c htri
    have himg : φ.image {a, b, c} = {f a, f b, f c} := by
      rw [comapIso_image]; simp [Set.image_insert_eq]
    exact (Iso.isTriangle_image_iff φ (by rw [hNE]; exact Set.subset_univ _)).mp (himg ▸ htri)
  have hW3 : (wheelMatroid 3 le_rfl).ThreeConnected := wheelMatroid_threeConnected 3 le_rfl
  have hWcard : (wheelMatroid 3 le_rfl).E.ncard = 6 := by
    rw [wheelMatroid_ground, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have _ : (wheelMatroid 3 le_rfl).Simple := ⟨fun I hIE hI2 ↦ by
    refine indep_of_ncard_le_two_of_threeConnected hW3 (by omega) hIE ?_
    rw [← (Set.toFinite I).cast_ncard_eq] at hI2
    exact_mod_cast hI2⟩
  have hWno2 : ∀ T₁ T₂, isTriangle (wheelMatroid 3 le_rfl) T₁ →
      isTriangle (wheelMatroid 3 le_rfl) T₂ → T₁ ≠ T₂ → (T₁ ∩ T₂).ncard ≠ 2 :=
    fun _ _ h1 h2 _ ↦ not_two_isTriangle_ncard_inter_two hW3 (by omega)
      (fun e _ ↦ wheelMatroid_not_threeConnected_delete_and_contract 3 le_rfl e) h1 h2
  have hWT0 : isTriangle (wheelMatroid 3 le_rfl) ({0, 1, 2} : Set (Fin 6)) := by
    refine ⟨?_, by rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]⟩
    simpa [wheelMatroid_def] using
      wheelGraph_cycleMatroid_isCircuit_triangle 3 le_rfl (Function.Embedding.refl _) 0
  have hWT1 : isTriangle (wheelMatroid 3 le_rfl) ({2, 3, 4} : Set (Fin 6)) := by
    refine ⟨?_, by rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]⟩
    simpa [wheelMatroid_def] using
      wheelGraph_cycleMatroid_isCircuit_triangle 3 le_rfl (Function.Embedding.refl _) 1
  have hWT2 : isTriangle (wheelMatroid 3 le_rfl) ({4, 5, 0} : Set (Fin 6)) := by
    refine ⟨?_, by rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]⟩
    simpa [wheelMatroid_def] using
      wheelGraph_cycleMatroid_isCircuit_triangle 3 le_rfl (Function.Embedding.refl _) 2
  have hWT3 : isTriangle (wheelMatroid 3 le_rfl) ({1, 3, 5} : Set (Fin 6)) := by
    have hrim : wheelRimSet 3 = ({1, 3, 5} : Set (Fin 6)) := by
      ext x; rw [mem_wheelRimSet_iff]; fin_cases x <;> decide
    exact ⟨hrim ▸ wheelMatroid_isCircuit_rim 3 le_rfl,
      by rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]⟩
  have hNeqW : N = wheelMatroid 3 le_rfl := by
    refine Matroid.ext_indep (by rw [hNE, wheelMatroid_ground]) fun I _ ↦ ?_
    rw [indep_iff_of_simple_rank_three hNE hNrank,
      indep_iff_of_simple_rank_three (wheelMatroid_ground 3 le_rfl) (wheelMatroid_rank 3 le_rfl),
      isTriangle_iff_four_of_fin_six hNno2 (hNT hT0) (hNT hT1) (hNT hT2) (hNT hT3),
      isTriangle_iff_four_of_fin_six hWno2 hWT0 hWT1 hWT2 hWT3]
  exact ⟨hNeqW ▸ φ.symm⟩

end LocalStructure

/-! ### 2. Base Identification of Closed Alternating Rings -/

section ClosedAlternatingRing

variable {α : Type*} {M : Matroid α}

private lemma tutteConn_add_ncard_eq [M.Finite] {X : Set α} (hXE : X ⊆ M.E) :
    M.tutteConn X + X.ncard = M.rk X + M✶.rk X := by
  have h1 := tutteConn_add_rank (M := M) X
  have h2 := dual_rk_add_rank (M := M) hXE
  omega

private lemma mem_closure_pair_of_isCircuit_triple {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hC : M.IsCircuit {a, b, c}) :
    a ∈ M.closure {b, c} := by
  have hsdiff : ({a, b, c} : Set α) \ {a} = {b, c} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), hac.symm⟩
  rw [← hsdiff]
  exact hC.mem_closure_sdiff_singleton_of_mem (Set.mem_insert a _)

private lemma exists_left_boundary_fin {m : ℕ} (hm : 3 ≤ m) {U : Finset (Fin m)}
    (hu : ∃ u, u ∈ U) (hv : ∃ v, v ∉ U) :
    ∃ a : Fin m, a ∈ U ∧ (⟨(a.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∉ U := by
  by_contra h
  push Not at h
  obtain ⟨u, huU⟩ := hu
  obtain ⟨v, hvU⟩ := hv
  have hstep : ∀ d : ℕ,
      (⟨(u.val + d * (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ U := by
    intro d
    induction d with
    | zero =>
      have : (⟨(u.val + 0 * (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = u :=
        Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
      rwa [this]
    | succ d ih =>
      have hnext := h _ ih
      have hEq :
          (⟨(((u.val + d * (m - 1)) % m + m - 1) % m), Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(u.val + (d + 1) * (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp
        have hlt : (u.val + d * (m - 1)) % m < m := Nat.mod_lt _ (by omega)
        have hadd : (u.val + d * (m - 1)) % m + m - 1 = (u.val + d * (m - 1)) % m + (m - 1) := by
          omega
        rw [hadd, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; ring
      exact hEq ▸ hnext
  let d : ℕ := if v.val ≤ u.val then u.val - v.val else u.val + m - v.val
  have hEqv : (⟨(u.val + d * (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = v := by
    ext; dsimp [d]
    split_ifs with hvu
    · have hid : u.val + (u.val - v.val) * (m - 1) = v.val + (u.val - v.val) * m := by
        zify [hvu, show 1 ≤ m by omega]; ring
      rw [hid, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
    · have h1 : v.val ≤ u.val + m := by omega
      have h2 : 1 ≤ u.val + m - v.val := by omega
      have hid : u.val + (u.val + m - v.val) * (m - 1) =
          v.val + (u.val + m - v.val - 1) * m := by
        zify [h1, h2, show 1 ≤ m by omega]; ring
      rw [hid, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
  exact hvU (hEqv ▸ hstep d)

private lemma wheelGraph_isLink_spoke_ring (m : ℕ) (hm : 3 ≤ m) (i : Fin m) :
    (Matroid.wheelGraph m hm (Function.Embedding.refl _)).IsLink
      ⟨2 * i.val, by omega⟩ none (some i) :=
  ⟨⟨2 * i.val, by omega⟩, rfl, Or.inl ⟨by simp, by simp⟩⟩

private lemma wheelGraph_isLink_rim_ring (m : ℕ) (hm : 3 ≤ m) (i : Fin m) :
    (Matroid.wheelGraph m hm (Function.Embedding.refl _)).IsLink
      ⟨2 * i.val + 1, by omega⟩ (some i)
      (some ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  refine ⟨⟨2 * i.val + 1, by omega⟩, rfl, Or.inl ⟨?_, ?_⟩⟩
  · simp [show (2 * i.val + 1) % 2 = 1 by omega, show (2 * i.val + 1) / 2 = i.val by omega]
  · simp [show (2 * i.val + 1) % 2 = 1 by omega, show (2 * i.val + 1) / 2 = i.val by omega]

private lemma ring_isBase_of_wheel_isBase {m : ℕ} {N : Matroid (Fin (2 * m))} [N.Finite]
    (hm : 3 ≤ m) (hNE : N.E = Set.univ) (hNrank : N.rank = m)
    (hSbase : N.IsBase (Set.range fun i : Fin m ↦ (⟨2 * i.val, by omega⟩ : Fin (2 * m))))
    (htri : ∀ i : Fin m, N.IsCircuit
      {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩,
       ⟨2 * ((i.val + 1) % m), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩})
    {B : Set (Fin (2 * m))} (hBcard : B.ncard = m) (hB : (wheelMatroid m hm).IsBase B) :
    N.IsBase B := by
  let G := Matroid.wheelGraph m hm (Function.Embedding.refl _)
  have hreach := (wheelMatroid_isBase_iff_reachable m hm hBcard).mp hB
  let P : Option (Fin m) → Prop := fun u ↦
    match u with
    | none => True
    | some k => (⟨2 * k.val, by omega⟩ : Fin (2 * m)) ∈ N.closure B
  have hstep : ∀ {u v : Option (Fin m)} {b : Fin (2 * m)},
      (G.restrict B).IsLink b u v → P u → P v := by
    intro u v b hlink hPu
    obtain ⟨hbB, hbG⟩ := (Graph.restrict_isLink _ _ _ _ _).mp hlink
    have hbcl : b ∈ N.closure B :=
      N.subset_closure B (by rw [hNE]; exact Set.subset_univ _) hbB
    rcases hbG with ⟨k, rfl, hcases⟩
    by_cases heven : k.val % 2 = 0
    · let i : Fin m := ⟨k.val / 2, by omega⟩
      have hk_eq : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) = k := Fin.ext (by dsimp [i]; omega)
      simp only [heven, ↓reduceIte] at hcases
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ∈ N.closure B
        rw [hk_eq]
        exact hbcl
      · trivial
    · let j : Fin m := ⟨k.val / 2, by omega⟩
      let j' : Fin m := ⟨(k.val / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hjj' : j.val ≠ j'.val := by
        dsimp [j, j']
        by_cases hlt : k.val / 2 + 1 < m
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [show k.val / 2 + 1 = m by omega, Nat.mod_self]; omega
      let s₁ : Fin (2 * m) := ⟨2 * j.val, by omega⟩
      let r₁ : Fin (2 * m) := ⟨2 * j.val + 1, by omega⟩
      let s₂ : Fin (2 * m) := ⟨2 * j'.val, by omega⟩
      have hk_eq : k = r₁ := Fin.ext (by dsimp [r₁, j]; omega)
      have hs1r : s₁ ≠ r₁ := fun h ↦ by have := congr_arg Fin.val h; dsimp [s₁, r₁] at this; omega
      have hs12 : s₁ ≠ s₂ := fun h ↦
        hjj' (by have := congr_arg Fin.val h; dsimp [s₁, s₂] at this; omega)
      have hs2r : s₂ ≠ r₁ := fun h ↦ by have := congr_arg Fin.val h; dsimp [s₂, r₁] at this; omega
      have hC : N.IsCircuit ({s₁, r₁, s₂} : Set (Fin (2 * m))) := htri j
      have hr₁cl : r₁ ∈ N.closure B := hk_eq ▸ hbcl
      simp only [heven, ↓reduceIte] at hcases
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change s₂ ∈ N.closure B
        have hC' : N.IsCircuit ({s₂, s₁, r₁} : Set (Fin (2 * m))) := by
          convert hC using 1
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hs2mem : s₂ ∈ N.closure {s₁, r₁} :=
          mem_closure_pair_of_isCircuit_triple hs12.symm hs2r hC'
        have hsub : ({s₁, r₁} : Set (Fin (2 * m))) ⊆ N.closure B := by
          intro x hx
          rcases hx with rfl | rfl
          · exact hPu
          · exact hr₁cl
        exact (N.closure_closure B ▸ N.closure_mono hsub) hs2mem
      · change s₁ ∈ N.closure B
        have hs1mem : s₁ ∈ N.closure {r₁, s₂} :=
          mem_closure_pair_of_isCircuit_triple hs1r hs12 hC
        have hsub : ({r₁, s₂} : Set (Fin (2 * m))) ⊆ N.closure B := by
          intro x hx
          rcases hx with rfl | rfl
          · exact hr₁cl
          · exact hPu
        exact (N.closure_closure B ▸ N.closure_mono hsub) hs1mem
  have hwalk : ∀ {u v : Option (Fin m)}, (G.restrict B).Walk u v → P u → P v := by
    intro u v p
    induction p with
    | nil => exact id
    | cons b hb _ ih => exact fun hPu ↦ ih (hstep hb hPu)
  have hSsub : (Set.range fun i : Fin m ↦ (⟨2 * i.val, by omega⟩ : Fin (2 * m))) ⊆ N.closure B := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hreach k)
    exact hwalk p trivial
  have hrkB : N.rk B = m := by
    have hge : m ≤ N.rk B := by
      calc m = N.rank := hNrank.symm
        _ = (Set.range fun i : Fin m ↦ (⟨2 * i.val, by omega⟩ : Fin (2 * m))).ncard :=
            hSbase.ncard_eq_rank.symm
        _ = N.rk (Set.range fun i : Fin m ↦ (⟨2 * i.val, by omega⟩ : Fin (2 * m))) :=
            hSbase.indep.rk_eq_ncard.symm
        _ ≤ N.rk (N.closure B) := N.rk_mono hSsub
        _ = N.rk B := N.rk_closure_eq B
    have hle : N.rk B ≤ m := (N.rk_le_rank B).trans_eq hNrank
    omega
  obtain ⟨I, hI⟩ := N.exists_isBasis B (by rw [hNE]; exact Set.subset_univ _)
  have hIEq : I = B := Set.eq_of_subset_of_ncard_le hI.subset
    (by rw [← hI.rk_eq_ncard, hrkB, hBcard]) (Set.toFinite B)
  obtain ⟨B', hB', hBB'⟩ := (hIEq ▸ hI.indep).exists_isBase_superset
  have hBEq : B = B' := Set.eq_of_subset_of_ncard_le hBB'
    (by rw [hB'.ncard_eq_rank, hNrank, hBcard]) hB'.finite
  rwa [hBEq]

private lemma ring_not_isBase_of_not_wheel_isBase {m : ℕ} {N : Matroid (Fin (2 * m))} [N.Finite]
    (hm : 3 ≤ m) (hNE : N.E = Set.univ)
    (hdia : ∀ i : Fin m, N.IsCocircuit
      {⟨2 * i.val + 1, by omega⟩,
       ⟨2 * ((i.val + 1) % m), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩,
       ⟨2 * ((i.val + 1) % m) + 1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩})
    {B : Set (Fin (2 * m))} (hBcard : B.ncard = m) (hBne : B ≠ wheelRimSet m)
    (hBnot : ¬ (wheelMatroid m hm).IsBase B) :
    ¬ N.IsBase B := by
  classical
  let G := Matroid.wheelGraph m hm (Function.Embedding.refl _)
  let U : Finset (Fin m) :=
    Finset.univ.filter fun k ↦ ¬ (G.restrict B).Reachable none (some k)
  have hUne : ∃ u, u ∈ U := by
    have hnotall : ¬ ∀ k : Fin m, (G.restrict B).Reachable none (some k) :=
      fun hall ↦ hBnot ((wheelMatroid_isBase_iff_reachable m hm hBcard).mpr hall)
    push Not at hnotall
    obtain ⟨k, hk⟩ := hnotall
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hUnotAll : ∃ v, v ∉ U := by
    by_contra h
    push Not at h
    have hsub : B ⊆ wheelRimSet m := fun e heB ↦ by
      rw [mem_wheelRimSet_iff]
      by_contra hodd
      have heven : e.val % 2 = 0 := by omega
      let i : Fin m := ⟨e.val / 2, by omega⟩
      have he_eq : e = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hlink : (G.restrict B).IsLink e none (some i) :=
        (Graph.restrict_isLink _ _ _ _ _).mpr ⟨heB, he_eq ▸ wheelGraph_isLink_spoke_ring m hm i⟩
      exact (Finset.mem_filter.mp (h i)).2 hlink.reachable
    exact hBne (Set.eq_of_subset_of_ncard_le hsub (by rw [wheelRimSet_ncard, hBcard])
      (Set.toFinite _))
  obtain ⟨a, haU, haprev⟩ := exists_left_boundary_fin hm hUne hUnotAll
  have hex : ∃ t : ℕ, 1 ≤ t ∧
      (⟨(a.val + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∉ U :=
    ⟨m - 1, by omega, by
      have : (⟨(a.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(a.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp; congr 1; omega)
      rwa [this]⟩
  let ℓ : ℕ := Nat.find hex
  have hℓspec : 1 ≤ ℓ ∧ (⟨(a.val + ℓ) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∉ U :=
    Nat.find_spec hex
  have hℓle : ℓ ≤ m - 1 := Nat.find_min' hex ⟨by omega, by
    have : (⟨(a.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        ⟨(a.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by dsimp; congr 1; omega)
    rwa [this]⟩
  have hℓin : ∀ t : ℕ, t < ℓ →
      (⟨(a.val + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ U := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have : (⟨(a.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a :=
        Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
      rwa [this]
    · by_contra hnot
      exact Nat.find_min hex ht ⟨by omega, hnot⟩
  let s : ℕ → Fin (2 * m) := fun q ↦
    ⟨2 * (q % m), by have := Nat.mod_lt q (by omega : 0 < m); omega⟩
  let r : ℕ → Fin (2 * m) := fun q ↦
    ⟨2 * (q % m) + 1, by have := Nat.mod_lt q (by omega : 0 < m); omega⟩
  let K₀ : Set (Fin (2 * m)) :=
    insert (r (a.val + m - 1)) {e | ∃ t < ℓ, e = s (a.val + t)}
  let e_right : Fin (2 * m) := r (a.val + ℓ - 1)
  have hnotB_rim : ∀ q : ℕ,
      ((⟨q % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ U) ≠
        ((⟨(q + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ U) →
      r q ∉ B := by
    intro q hne hrB
    let j : Fin m := ⟨q % m, Nat.mod_lt _ (by omega)⟩
    let j' : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hj' : j' = ⟨(q + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by dsimp [j, j']; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
    have hr_eq : r q = ⟨2 * j.val + 1, by omega⟩ := rfl
    have hlink : (G.restrict B).IsLink (r q) (some j) (some j') :=
      (Graph.restrict_isLink _ _ _ _ _).mpr ⟨hrB, hr_eq ▸ wheelGraph_isLink_rim_ring m hm j⟩
    have hiff : j ∈ U ↔ j' ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h hr ↦ h (hr.trans hlink.symm.reachable),
        fun h hr ↦ h (hr.trans hlink.reachable)⟩
    rw [hj'] at hiff
    exact hne (propext hiff)
  have hK₀_disj : insert e_right K₀ ⊆ Set.univ \ B := by
    intro e he
    refine ⟨Set.mem_univ e, ?_⟩
    rcases he with rfl | rfl | ⟨t, ht, rfl⟩
    · apply hnotB_rim
      have h1 : (⟨(a.val + ℓ - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ U := by
        have := hℓin (ℓ - 1) (by omega)
        have hEq : a.val + (ℓ - 1) = a.val + ℓ - 1 := by omega
        rwa [hEq] at this
      have h2 : (⟨(a.val + ℓ - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∉ U := by
        have hEq : a.val + ℓ - 1 + 1 = a.val + ℓ := by omega
        rw [hEq]; exact hℓspec.2
      exact fun heq ↦ h2 (heq ▸ h1)
    · apply hnotB_rim
      have h2 : (⟨(a.val + m - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ U := by
        have : (⟨(a.val + m - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a :=
          Fin.ext (by
            dsimp
            rw [show a.val + m - 1 + 1 = a.val + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt a.isLt])
        rwa [this]
      exact fun heq ↦ haprev (heq.symm ▸ h2)
    · intro hsB
      let k : Fin m := ⟨(a.val + t) % m, Nat.mod_lt _ (by omega)⟩
      have hlink : (G.restrict B).IsLink (s (a.val + t)) none (some k) :=
        (Graph.restrict_isLink _ _ _ _ _).mpr ⟨hsB, wheelGraph_isLink_spoke_ring m hm k⟩
      exact (Finset.mem_filter.mp (hℓin t ht)).2 hlink.reachable
  have he_notMem : e_right ∉ K₀ := by
    rintro (hEq | ⟨t, _, hEq⟩)
    · have hv := congr_arg Fin.val hEq
      dsimp [e_right, r] at hv
      have hmod : (a.val + ℓ - 1) % m = (a.val + m - 1) % m := by omega
      have hmod1 : (a.val + ℓ) % m = a.val % m := by
        have h1 : a.val + ℓ = (a.val + ℓ - 1) + 1 := by omega
        have h2 : a.val + m = (a.val + m - 1) + 1 := by omega
        rw [h1, Nat.add_mod, hmod, ← Nat.add_mod, ← h2, Nat.add_mod_right]
      have hlt : ℓ < m := by omega
      have ha_lt : a.val < m := a.isLt
      by_cases hsum : a.val + ℓ < m
      · rw [Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt ha_lt] at hmod1; omega
      · rw [show a.val + ℓ = (a.val + ℓ - m) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : a.val + ℓ - m < m), Nat.mod_eq_of_lt ha_lt] at hmod1
        omega
    · have hv := congr_arg Fin.val hEq
      dsimp [e_right, r, s] at hv
      omega
  have hind : ∀ t : ℕ, t ≤ ℓ → r (a.val + t + m - 1) ∈ N✶.closure K₀ := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : r (a.val + 0 + m - 1) ∈ K₀ := by
        left; congr 1
      exact N✶.subset_closure K₀ (by rw [dual_ground, hNE]; exact Set.subset_univ _) h0
    | succ t ih =>
      intro ht
      let j : Fin m := ⟨(a.val + t + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hj_succ : (j.val + 1) % m = (a.val + t) % m := by
        dsimp [j]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show a.val + t + m - 1 + 1 = (a.val + t) + m by omega, Nat.add_mod_right]
      have hD : N✶.IsCircuit
          ({r (a.val + t + m - 1), s (a.val + t), r (a.val + (t + 1) + m - 1)} :
            Set (Fin (2 * m))) := by
        have hDj : N✶.IsCircuit _ := isCocircuit_def.mp (hdia j)
        have he1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = r (a.val + t + m - 1) := rfl
        have he2 : (⟨2 * ((j.val + 1) % m),
            by have := Nat.mod_lt (j.val + 1) (by omega : 0 < m); omega⟩ : Fin (2 * m)) =
            s (a.val + t) := Fin.ext (by dsimp [s]; rw [hj_succ])
        have he3 : (⟨2 * ((j.val + 1) % m) + 1,
            by have := Nat.mod_lt (j.val + 1) (by omega : 0 < m); omega⟩ : Fin (2 * m)) =
            r (a.val + (t + 1) + m - 1) := by
          refine Fin.ext ?_
          dsimp [r]
          rw [hj_succ, show a.val + (t + 1) + m - 1 = (a.val + t) + m by omega, Nat.add_mod_right]
        rwa [he1, he2, he3] at hDj
      have hne1 : r (a.val + (t + 1) + m - 1) ≠ r (a.val + t + m - 1) := by
        intro hEq
        have hv := congr_arg Fin.val hEq
        dsimp [r] at hv
        have hmod : (a.val + t) % m = (a.val + t + m - 1) % m := by
          rw [show a.val + (t + 1) + m - 1 = (a.val + t) + m by omega, Nat.add_mod_right] at hv
          omega
        have hmod_next : (a.val + t + 1) % m = (a.val + t) % m :=
          calc (a.val + t + 1) % m
              = ((a.val + t) % m + 1 % m) % m := Nat.add_mod _ _ _
            _ = ((a.val + t + m - 1) % m + 1 % m) % m := by rw [hmod]
            _ = (a.val + t + m - 1 + 1) % m := (Nat.add_mod _ _ _).symm
            _ = (a.val + t) % m := by
                rw [show a.val + t + m - 1 + 1 = (a.val + t) + m by omega, Nat.add_mod_right]
        have hlt : (a.val + t) % m < m := Nat.mod_lt _ (by omega)
        have hnext_eq : ((a.val + t) % m + 1) % m = (a.val + t) % m := by
          rw [← Nat.mod_eq_of_lt (by omega : 1 < m), ← Nat.add_mod, hmod_next]
        by_cases hlt1 : (a.val + t) % m + 1 < m
        · rw [Nat.mod_eq_of_lt hlt1] at hnext_eq; omega
        · rw [show (a.val + t) % m + 1 = m by omega, Nat.mod_self] at hnext_eq; omega
      have hne2 : r (a.val + (t + 1) + m - 1) ≠ s (a.val + t) := by
        intro hEq; have hv := congr_arg Fin.val hEq; dsimp [r, s] at hv; omega
      have hD' : N✶.IsCircuit
          ({r (a.val + (t + 1) + m - 1), r (a.val + t + m - 1), s (a.val + t)} :
            Set (Fin (2 * m))) := by
        convert hD using 1
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hmem := mem_closure_pair_of_isCircuit_triple hne1 hne2 hD'
      have hsub : ({r (a.val + t + m - 1), s (a.val + t)} : Set (Fin (2 * m))) ⊆
          N✶.closure K₀ := by
        intro x hx
        rcases hx with rfl | rfl
        · exact ih (by omega)
        · exact N✶.subset_closure K₀ (by rw [dual_ground, hNE]; exact Set.subset_univ _)
            (Or.inr ⟨t, by omega, rfl⟩)
      exact (N✶.closure_closure K₀ ▸ N✶.closure_mono hsub) hmem
  have heright_cl : e_right ∈ N✶.closure K₀ := by
    have hEq : e_right = r (a.val + ℓ + m - 1) := by
      refine Fin.ext ?_
      dsimp [e_right, r]
      rw [show a.val + ℓ + m - 1 = (a.val + ℓ - 1) + m by omega, Nat.add_mod_right]
    rw [hEq]
    exact hind ℓ le_rfl
  intro hNBase
  have hDualBase : N✶.IsBase (Set.univ \ B) := by
    rw [← hNE]
    exact (dual_isBase_iff (by rw [hNE]; exact Set.subset_univ _)).mpr
      (by rw [sdiff_sdiff_eq_self (by rw [hNE]; exact Set.subset_univ _)]; exact hNBase)
  have hInd : N✶.Indep (insert e_right K₀) := hDualBase.indep.subset hK₀_disj
  have hrkEq : N✶.rk (insert e_right K₀) = N✶.rk K₀ :=
    (mem_closure_iff_rk_insert_eq (N✶.isRkFinite_set K₀)
      (by rw [dual_ground, hNE]; exact Set.mem_univ _)).mp heright_cl
  have hle : N✶.rk K₀ ≤ K₀.ncard := rk_le_ncard (Set.toFinite K₀)
  have hcard : (insert e_right K₀).ncard = K₀.ncard + 1 :=
    Set.ncard_insert_of_notMem he_notMem (Set.toFinite K₀)
  have hIndRk : N✶.rk (insert e_right K₀) = (insert e_right K₀).ncard := hInd.rk_eq_ncard
  omega

/-- **Characterization of Matroids Containing a Closed Alternating Ring** (Oxley,
Proposition 8.4.3): if a finite connected matroid `M` contains an injective image of `Fin (2 * m)`
(`m ≥ 3`) whose cyclic sectors are triangles and whose rim-vertex stars are triads, then
`M.E = Set.range f`, `M.rank = m`, and `M` is isomorphic to `wheelMatroid m hm` if the rim image is
dependent in `M` and to `whirlMatroid m _` if the rim image is independent in `M`. -/
theorem closed_alternating_ring_isIso_wheel_or_whirl [M.Finite] [M.Connected]
    {m : ℕ} (hm : 3 ≤ m) (f : Fin (2 * m) ↪ α) (hfE : Set.range f ⊆ M.E)
    (htri : ∀ i : Fin m, isTriangle M
      {f ⟨2 * i.val, by omega⟩, f ⟨2 * i.val + 1, by omega⟩,
       f ⟨2 * ((i.val + 1) % m), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩})
    (hdia : ∀ i : Fin m, isTriad M
      {f ⟨2 * i.val + 1, by omega⟩,
       f ⟨2 * ((i.val + 1) % m), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩,
       f ⟨2 * ((i.val + 1) % m) + 1,
         by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩}) :
    M.E = Set.range f ∧ M.rank = m ∧
      (M.Dep (f '' wheelRimSet m) → M.IsIso (wheelMatroid m hm)) ∧
      (M.Indep (f '' wheelRimSet m) → M.IsIso (whirlMatroid m (by omega))) := by
  let F : Set α := Set.range f
  let S_can : Set (Fin (2 * m)) := Set.range fun i : Fin m ↦ ⟨2 * i.val, by omega⟩
  let S_F : Set α := f '' S_can
  let R_F : Set α := f '' wheelRimSet m
  have hFcard : F.ncard = 2 * m := by
    rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hSFcard : S_F.ncard = m := by
    have hinj : Function.Injective (fun i : Fin m ↦ (⟨2 * i.val, by omega⟩ : Fin (2 * m))) := by
      intro i j h; ext; have := congr_arg Fin.val h; dsimp at this; omega
    rw [Set.ncard_image_of_injective _ f.injective,
      Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hRFcard : R_F.ncard = m := by
    rw [Set.ncard_image_of_injective _ f.injective, wheelRimSet_ncard]
  have hF_cl_SF : F ⊆ M.closure S_F := by
    rintro _ ⟨k, rfl⟩
    by_cases heven : k.val % 2 = 0
    · let i : Fin m := ⟨k.val / 2, by omega⟩
      have hk : k = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      exact M.subset_closure S_F ((Set.image_subset_range _ _).trans hfE) ⟨k, ⟨i, hk.symm⟩, rfl⟩
    · let i : Fin m := ⟨k.val / 2, by omega⟩
      let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hk : k = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hC : M.IsCircuit {f ⟨2 * i.val, by omega⟩, f k, f ⟨2 * j.val, by omega⟩} := by
        simpa [hk, j] using (htri i).1
      have hC' : M.IsCircuit {f k, f ⟨2 * i.val, by omega⟩, f ⟨2 * j.val, by omega⟩} := by
        convert hC using 1
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hne1 : f k ≠ f ⟨2 * i.val, by omega⟩ :=
        f.injective.ne fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
      have hne2 : f k ≠ f ⟨2 * j.val, by omega⟩ :=
        f.injective.ne fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
      have hmem := mem_closure_pair_of_isCircuit_triple hne1 hne2 hC'
      have hsub : ({f ⟨2 * i.val, by omega⟩, f ⟨2 * j.val, by omega⟩} : Set α) ⊆ S_F := by
        intro x hx; rcases hx with rfl | rfl
        · exact ⟨_, ⟨i, rfl⟩, rfl⟩
        · exact ⟨_, ⟨j, rfl⟩, rfl⟩
      exact M.closure_mono hsub hmem
  have hF_cl_RF : F ⊆ M✶.closure R_F := by
    rintro _ ⟨k, rfl⟩
    by_cases hodd : k.val % 2 = 1
    · exact M✶.subset_closure R_F ((Set.image_subset_range _ _).trans hfE)
        ⟨k, mem_wheelRimSet_iff.mpr hodd, rfl⟩
    · let j : Fin m := ⟨k.val / 2, by omega⟩
      let i : Fin m := ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hi_succ : (i.val + 1) % m = j.val := by
        dsimp [i]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        by_cases hj0 : j.val = 0
        · rw [hj0, zero_add, show m - 1 + 1 = m by omega, Nat.mod_self]
        · rw [show j.val + m - 1 + 1 = j.val + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt j.isLt]
      have hk : k = ⟨2 * ((i.val + 1) % m),
          by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩ :=
        Fin.ext (by dsimp; rw [hi_succ]; dsimp [j]; omega)
      have hD : M✶.IsCircuit
          {f ⟨2 * i.val + 1, by omega⟩, f k,
           f ⟨2 * ((i.val + 1) % m) + 1,
             by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩} := by
        simpa [hk] using isCocircuit_def.mp (hdia i).1
      have hD' : M✶.IsCircuit
          {f k, f ⟨2 * i.val + 1, by omega⟩,
           f ⟨2 * ((i.val + 1) % m) + 1,
             by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩} := by
        convert hD using 1
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hne1 : f k ≠ f ⟨2 * i.val + 1, by omega⟩ :=
        f.injective.ne fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
      have hne2 : f k ≠ f ⟨2 * ((i.val + 1) % m) + 1,
          by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩ :=
        f.injective.ne fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
      have hmem := mem_closure_pair_of_isCircuit_triple hne1 hne2 hD'
      have hsub :
          ({f ⟨2 * i.val + 1, by omega⟩,
            f ⟨2 * ((i.val + 1) % m) + 1,
              by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩} : Set α) ⊆ R_F := by
        intro x hx; rcases hx with rfl | rfl
        · exact ⟨_, mem_wheelRimSet_iff.mpr (by dsimp; omega), rfl⟩
        · exact ⟨_, mem_wheelRimSet_iff.mpr (by dsimp; omega), rfl⟩
      exact M✶.closure_mono hsub hmem
  have hrkF : M.rk F ≤ m := by
    calc M.rk F ≤ M.rk (M.closure S_F) := M.rk_mono hF_cl_SF
      _ = M.rk S_F := M.rk_closure_eq S_F
      _ ≤ S_F.ncard := rk_le_ncard (Set.toFinite S_F)
      _ = m := hSFcard
  have hrkF_dual : M✶.rk F ≤ m := by
    calc M✶.rk F ≤ M✶.rk (M✶.closure R_F) := M✶.rk_mono hF_cl_RF
      _ = M✶.rk R_F := M✶.rk_closure_eq R_F
      _ ≤ R_F.ncard := rk_le_ncard (Set.toFinite R_F)
      _ = m := hRFcard
  have hconn_eq : M.tutteConn F + F.ncard = M.rk F + M✶.rk F :=
    tutteConn_add_ncard_eq (M := M) hfE
  have hlam0 : M.tutteConn F = 0 := by omega
  have hrkF_eq : M.rk F = m := by omega
  have hSep : M.IsSeparator F := isSeparator_iff_tutteConn_eq_zero.mpr ⟨hfE, hlam0⟩
  have hFne : F ≠ ∅ := by
    intro h0; rw [h0, Set.ncard_empty] at hFcard; omega
  have hE : M.E = F := (hSep.eq_empty_or_eq_ground.resolve_left hFne).symm
  have hrank : M.rank = m := by rw [← M.rk_ground, hE, hrkF_eq]
  have hrkSF : M.rk S_F = m := by
    have hge : m ≤ M.rk S_F := by
      calc m = M.rk F := hrkF_eq.symm
        _ ≤ M.rk (M.closure S_F) := M.rk_mono hF_cl_SF
        _ = M.rk S_F := M.rk_closure_eq S_F
    have hle : M.rk S_F ≤ m := by rw [← hSFcard]; exact rk_le_ncard (Set.toFinite S_F)
    omega
  have hSFbase : M.IsBase S_F := by
    obtain ⟨I, hI⟩ := M.exists_isBasis S_F ((Set.image_subset_range _ _).trans hfE)
    have hEq : I = S_F := Set.eq_of_subset_of_ncard_le hI.subset
      (by rw [← hI.rk_eq_ncard, hrkSF, hSFcard]) (Set.toFinite S_F)
    obtain ⟨B', hB', hSB'⟩ := (hEq ▸ hI.indep).exists_isBase_superset
    have hBEq : S_F = B' := Set.eq_of_subset_of_ncard_le hSB'
      (by rw [hB'.ncard_eq_rank, hrank, hSFcard]) hB'.finite
    rwa [hBEq]
  let N := M.comap f
  let φ : N.Iso M := comapIso f hE
  have hNE : N.E = Set.univ := comap_ground_univ f hE
  have _ : N.Finite := ⟨by rw [hNE]; exact Set.finite_univ⟩
  have hNrank : N.rank = m := by rw [φ.rank_eq, hrank]
  have hNSbase : N.IsBase S_can := by
    have himg : φ.image S_can = S_F := comapIso_image f hE S_can
    exact (φ.isBase_image_iff (by rw [hNE]; exact Set.subset_univ _)).mp (himg ▸ hSFbase)
  have hNtri : ∀ i : Fin m, N.IsCircuit
      {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩,
       ⟨2 * ((i.val + 1) % m), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩} := by
    intro i
    rw [← φ.isCircuit_image_iff (by rw [hNE]; exact Set.subset_univ _), comapIso_image,
      Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    exact (htri i).1
  have hNdia : ∀ i : Fin m, N.IsCocircuit
      {⟨2 * i.val + 1, by omega⟩,
       ⟨2 * ((i.val + 1) % m), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩,
       ⟨2 * ((i.val + 1) % m) + 1,
         by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩} := by
    intro i
    rw [isCocircuit_def,
      ← φ.dual.isCircuit_image_iff (by rw [dual_ground, hNE]; exact Set.subset_univ _),
      Iso.dual_image, comapIso_image, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    exact isCocircuit_def.mp (hdia i).1
  have hbase_away : ∀ B : Set (Fin (2 * m)), B.ncard = m → B ≠ wheelRimSet m →
      (N.IsBase B ↔ (wheelMatroid m hm).IsBase B) := fun B hBcard hBne ↦
    ⟨fun hNB ↦ by
      by_contra hnot
      exact ring_not_isBase_of_not_wheel_isBase hm hNE hNdia hBcard hBne hnot hNB,
     ring_isBase_of_wheel_isBase hm hNE hNrank hNSbase hNtri hBcard⟩
  refine ⟨hE, hrank, ?_, ?_⟩
  · intro hDep
    have hNnotRim : ¬ N.IsBase (wheelRimSet m) := fun hB ↦ by
      have hI : M.Indep R_F := by
        have himg : φ.image (wheelRimSet m) = R_F := comapIso_image f hE (wheelRimSet m)
        exact himg ▸ (φ.indep_image_iff (by rw [hNE]; exact Set.subset_univ _)).mpr hB.indep
      exact hDep.not_indep hI
    have hWnotRim : ¬ (wheelMatroid m hm).IsBase (wheelRimSet m) :=
      fun hB ↦ (wheelMatroid_isCircuit_rim m hm).dep.not_indep hB.indep
    have hEq : N = wheelMatroid m hm := by
      refine Matroid.ext_isBase (by rw [hNE, wheelMatroid_ground]) fun B _ ↦ ?_
      by_cases hBcard : B.ncard = m
      · by_cases hBrim : B = wheelRimSet m
        · subst hBrim; exact iff_of_false hNnotRim hWnotRim
        · exact hbase_away B hBcard hBrim
      · exact iff_of_false
          (fun hB ↦ hBcard (by rw [hB.ncard_eq_rank, hNrank]))
          (fun hB ↦ hBcard (by rw [hB.ncard_eq_rank, wheelMatroid_rank]))
    exact ⟨hEq ▸ φ.symm⟩
  · intro hInd
    have hNRim : N.IsBase (wheelRimSet m) := by
      have hNI : N.Indep (wheelRimSet m) := by
        have himg : φ.image (wheelRimSet m) = R_F := comapIso_image f hE (wheelRimSet m)
        exact (φ.indep_image_iff (by rw [hNE]; exact Set.subset_univ _)).mp (himg ▸ hInd)
      obtain ⟨B', hB', hRB'⟩ := hNI.exists_isBase_superset
      have hEq : wheelRimSet m = B' := Set.eq_of_subset_of_ncard_le hRB'
        (by rw [hB'.ncard_eq_rank, hNrank, wheelRimSet_ncard]) hB'.finite
      rwa [hEq]
    have hEq : N = whirlMatroid m (by omega) := by
      refine Matroid.ext_isBase (by rw [hNE, whirlMatroid_ground]) fun B _ ↦ ?_
      rw [whirlMatroid_of_three_le hm, (wheelMatroid_isCircuitHyperplane_rim m hm).relax_isBase_iff]
      by_cases hBcard : B.ncard = m
      · by_cases hBrim : B = wheelRimSet m
        · subst hBrim; exact iff_of_true hNRim (Or.inr rfl)
        · rw [or_iff_left hBrim]; exact hbase_away B hBcard hBrim
      · exact iff_of_false
          (fun hB ↦ hBcard (by rw [hB.ncard_eq_rank, hNrank]))
          (fun hB ↦ by
            rcases hB with hB | rfl
            · exact hBcard (by rw [hB.ncard_eq_rank, wheelMatroid_rank])
            · exact hBcard (wheelRimSet_ncard m))
    exact ⟨hEq ▸ φ.symm⟩

end ClosedAlternatingRing

end PaperLib.Matroid
