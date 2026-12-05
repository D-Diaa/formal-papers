/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.Linkage
public import PaperLib.Combinatorics.Matroid.TwoSumDecomposition.Basic

/-!
# Two-Separation Decomposition of Finite Connected Matroids

This module proves Oxley's general Tutte `2`-separation decomposition theorem for arbitrary
finite connected matroids (Oxley, *Matroid Theory*, 2nd ed., Proposition 8.3.1), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.Matroid.tutteConn_eq_one_of_connected_of_isTutteSeparation_two`,
  `PaperLib.Matroid.exists_minor_of_connected_of_isTutteSeparation_two`: one-sided minor
  extraction from a Tutte `2`-separation of a finite connected matroid.
- `PaperLib.Matroid.exists_twoSumSum_of_isTutteSeparation_two`,
  `PaperLib.Matroid.exists_option_twoSum_of_isTutteSeparation_two`: Oxley's `2`-separation
  decomposition theorem in disjoint-ground `twoSumSum` and shared-basepoint `Option` `twoSum`
  forms.

## References

- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, Section 7.1 and
  Proposition 8.3.1, `doi:10.1093/acprof:oso/9780198566946.001.0001`, ISBN 9780198566946.
-/

public section

open Set Function

namespace PaperLib.Matroid

open _root_.Matroid

private lemma indep_of_rk_eq_ncard {α : Type*} {M : Matroid α} {I : Set α}
    (hIfin : I.Finite) (hIE : I ⊆ M.E) (heq : M.rk I = I.ncard) : M.Indep I := by
  obtain ⟨B, hB⟩ := M.exists_isBasis I
  exact (eq_of_subset_of_ncard_le hB.subset (by rw [← hB.rk_eq_ncard, heq]) hIfin) ▸ hB.indep

private lemma iso_finite {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) [M.Finite] : N.Finite :=
  ⟨Equiv.finite_iff e.toEquiv |>.mp M.ground_finite⟩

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

/-! ### 3. Two-Separation Decomposition of Finite Connected Matroids -/

section TwoSeparationDecomposition

variable {α : Type*} {M : Matroid α} {X : Set α}

/-- In a finite connected matroid `M`, any Tutte `2`-separation `(X, M.E \ X)` has exact Tutte
connectivity `M.tutteConn X = 1`, `M.rk X + M.rk (M.E \ X) = M.rank + 1`, `1 ≤ M.rk X`, and
`1 ≤ M.rk (M.E \ X)`. -/
theorem tutteConn_eq_one_of_connected_of_isTutteSeparation_two [M.Finite] [M.Connected]
    (hsep : M.IsTutteSeparation 2 X) :
    M.tutteConn X = 1 ∧ M.rk X + M.rk (M.E \ X) = M.rank + 1 ∧
      1 ≤ M.rk X ∧ 1 ≤ M.rk (M.E \ X) := by
  have hXE := hsep.subset_ground
  have hXne : X.Nonempty := (ncard_pos (M.set_finite X hXE)).mp (by have := hsep.le_ncard; omega)
  have hYne : (M.E \ X).Nonempty :=
    (ncard_pos (M.set_finite (M.E \ X) sdiff_subset)).mp (by have := hsep.le_ncard_compl; omega)
  have hpos := connected_iff_forall_tutteConn_pos.mp ‹M.Connected› hXE hXne hYne
  have hle := hsep.tutteConn_le
  have hconn : M.tutteConn X = 1 := by omega
  have hrk : M.rk X + M.rk (M.E \ X) = M.rank + 1 := by
    have := tutteConn_add_rank (M := M) X
    omega
  have hloc : localConn M X (M.E \ X) = 1 := by
    rw [localConn_compl_eq_tutteConn hXE, hconn]
  have h1 : 1 ≤ M.rk X := hloc ▸ localConn_le_rk_left X (M.E \ X)
  have h2 : 1 ≤ M.rk (M.E \ X) := hloc ▸ localConn_le_rk_right X (M.E \ X)
  exact ⟨hconn, hrk, h1, h2⟩

/-- **One-Sided Minor Extraction from a Tutte `2`-Separation**: given a Tutte `2`-separation
`(X, Y)` (`Y = M.E \ X`) of a finite connected matroid `M`, there exist `y₀ ∈ Y` and a partition
`C_Y ⊔ D_Y = Y \ {y₀}` such that the minor `N₁ = (M ／ C_Y) ＼ D_Y` satisfies `N₁.E = X ∪ {y₀}`,
`N₁.E.ncard = X.ncard + 1 < M.E.ncard`, exact subset rank formulas on `X`, nonloop and non-coloop
at `y₀`, and `N₁.Connected`. -/
theorem exists_minor_of_connected_of_isTutteSeparation_two [M.Finite] [M.Connected]
    (hsep : M.IsTutteSeparation 2 X) :
    ∃ (y₀ : α) (C_Y D_Y : Set α),
      y₀ ∈ M.E \ X ∧ C_Y ⊆ (M.E \ X) \ {y₀} ∧ D_Y ⊆ (M.E \ X) \ {y₀} ∧
      Disjoint C_Y D_Y ∧ C_Y ∪ D_Y = (M.E \ X) \ {y₀} ∧
      let N₁ := (M ／ C_Y) ＼ D_Y
      N₁ ≤m M ∧ N₁.E = X ∪ {y₀} ∧ N₁.E.ncard = X.ncard + 1 ∧
      N₁.E.ncard < M.E.ncard ∧ 3 ≤ N₁.E.ncard ∧
      (∀ A ⊆ X, N₁.rk A = M.rk A ∧ M.rk (M.E \ X) ≤ M.rk (A ∪ (M.E \ X)) ∧
        N₁.rk (insert y₀ A) = M.rk (A ∪ (M.E \ X)) + 1 - M.rk (M.E \ X)) ∧
      N₁.IsNonloop y₀ ∧ ¬ N₁.IsColoop y₀ ∧ N₁.Connected := by
  let Y := M.E \ X
  have hXE := hsep.subset_ground
  have hYE : Y ⊆ M.E := sdiff_subset
  obtain ⟨_, hsum_rk, _, hrkY_pos⟩ := tutteConn_eq_one_of_connected_of_isTutteSeparation_two hsep
  change M.rk X + M.rk Y = M.rank + 1 at hsum_rk
  change 1 ≤ M.rk Y at hrkY_pos
  obtain ⟨I_X, hI_X⟩ := M.exists_isBasis X
  obtain ⟨I_Y, hI_Y⟩ := M.exists_isBasis Y
  have hI_X_sub : I_X ⊆ X := hI_X.subset
  have hI_Y_sub : I_Y ⊆ Y := hI_Y.subset
  have hdisj_XY : Disjoint X Y := disjoint_sdiff_self_right
  have hdisj_I : Disjoint I_X I_Y := hdisj_XY.mono hI_X_sub hI_Y_sub
  obtain ⟨B₁, hB₁_basis, hIX_B1⟩ :=
    hI_X.indep.subset_isBasis_of_subset (subset_union_left : I_X ⊆ I_X ∪ I_Y)
  have hB1_base : M.IsBase B₁ := by
    refine hB₁_basis.indep.isBase_of_ground_subset_closure ?_
    have hEY : M.E ⊆ M.closure (I_X ∪ I_Y) := by
      have hU : M.E = X ∪ Y := (union_sdiff_cancel hXE).symm
      rw [hU]
      exact union_subset
        (hI_X.subset_closure.trans (M.closure_subset_closure subset_union_left))
        (hI_Y.subset_closure.trans (M.closure_subset_closure subset_union_right))
    exact hEY.trans (M.closure_subset_closure_of_subset_closure hB₁_basis.subset_closure)
  have hB1_split : B₁ = I_X ∪ (B₁ ∩ I_Y) := by
    ext z; constructor
    · intro hz
      rcases hB₁_basis.subset hz with hzX | hzY
      · exact Or.inl hzX
      · exact Or.inr ⟨hz, hzY⟩
    · rintro (hzX | ⟨hzB, _⟩)
      · exact hIX_B1 hzX
      · exact hzB
  have hdisj_BIY : Disjoint I_X (B₁ ∩ I_Y) := hdisj_I.mono_right inter_subset_right
  have hIY_fin : I_Y.Finite := M.set_finite I_Y (hI_Y_sub.trans hYE)
  have hB1_rk : M.rank = M.rk X + (B₁ ∩ I_Y).ncard := by
    calc M.rank = B₁.ncard := hB1_base.ncard_eq_rank.symm
      _ = (I_X ∪ (B₁ ∩ I_Y)).ncard := by rw [← hB1_split]
      _ = I_X.ncard + (B₁ ∩ I_Y).ncard :=
        ncard_union_eq hdisj_BIY (M.set_finite I_X (hI_X_sub.trans hXE))
          (hIY_fin.subset inter_subset_right)
      _ = M.rk X + (B₁ ∩ I_Y).ncard := by rw [hI_X.rk_eq_ncard]
  have hIY_rk : I_Y.ncard = M.rk Y := hI_Y.rk_eq_ncard.symm
  have hdiff_card : (I_Y \ B₁).ncard = 1 := by
    have h1 := ncard_inter_add_ncard_sdiff_eq_ncard I_Y B₁ hIY_fin
    rw [inter_comm] at h1
    omega
  obtain ⟨y₀, hy₀_eq⟩ := ncard_eq_one.mp hdiff_card
  have hy₀_mem_IY : y₀ ∈ I_Y := ((hy₀_eq ▸ mem_singleton y₀ : y₀ ∈ I_Y \ B₁)).1
  have hy₀_not_B1 : y₀ ∉ B₁ := ((hy₀_eq ▸ mem_singleton y₀ : y₀ ∈ I_Y \ B₁)).2
  have hy₀_mem_Y : y₀ ∈ Y := hI_Y_sub hy₀_mem_IY
  have hBIY_eq : B₁ ∩ I_Y = I_Y \ {y₀} := by
    ext z; constructor
    · rintro ⟨hzB, hzI⟩
      exact ⟨hzI, fun h ↦ hy₀_not_B1 (h ▸ hzB)⟩
    · rintro ⟨hzI, hzy⟩
      refine ⟨?_, hzI⟩
      by_contra hznotB
      have hz_mem : z ∈ I_Y \ B₁ := ⟨hzI, hznotB⟩
      rw [hy₀_eq] at hz_mem
      exact hzy hz_mem
  let C_Y := I_Y \ {y₀}
  let D_Y := Y \ I_Y
  let N₁ := (M ／ C_Y) ＼ D_Y
  have hCY_sub : C_Y ⊆ Y \ {y₀} := sdiff_subset_sdiff_left hI_Y_sub
  have hDY_sub : D_Y ⊆ Y \ {y₀} := by
    rintro z ⟨hzY, hzI⟩; exact ⟨hzY, fun h ↦ hzI (h ▸ hy₀_mem_IY)⟩
  have hdisj_CD : Disjoint C_Y D_Y := disjoint_left.mpr fun z hzC hzD ↦ hzD.2 hzC.1
  have hunion_CD : C_Y ∪ D_Y = Y \ {y₀} := by
    ext z; simp only [C_Y, D_Y, mem_union, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro (⟨hzI, hzy⟩ | ⟨hzY, hzI⟩)
      · exact ⟨hI_Y_sub hzI, hzy⟩
      · exact ⟨hzY, fun h ↦ hzI (h ▸ hy₀_mem_IY)⟩
    · rintro ⟨hzY, hzy⟩
      by_cases hzI : z ∈ I_Y
      · exact Or.inl ⟨hzI, hzy⟩
      · exact Or.inr ⟨hzY, hzI⟩
  have hN1_minor : N₁ ≤m M := M.contract_delete_isMinor C_Y D_Y
  have hN1_ground : N₁.E = X ∪ {y₀} := by
    change ((M ／ C_Y) ＼ D_Y).E = X ∪ {y₀}
    rw [delete_ground, contract_ground, Set.sdiff_sdiff, hunion_CD]
    ext z; simp only [Y, mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hzM, hnot⟩
      by_cases hzX : z ∈ X
      · exact Or.inl hzX
      · right; by_contra hzy; exact hnot ⟨⟨hzM, hzX⟩, hzy⟩
    · rintro (hzX | rfl)
      · exact ⟨hXE hzX, fun h ↦ h.1.2 hzX⟩
      · exact ⟨hy₀_mem_Y.1, fun h ↦ h.2 rfl⟩
  have hy₀_not_X : y₀ ∉ X := hy₀_mem_Y.2
  have hN1_ncard : N₁.E.ncard = X.ncard + 1 := by
    rw [hN1_ground, union_singleton, ncard_insert_of_notMem hy₀_not_X (M.set_finite X hXE)]
  have hME_split : X.ncard + Y.ncard = M.E.ncard := by
    have := ncard_inter_add_ncard_sdiff_eq_ncard M.E X M.ground_finite
    rwa [inter_eq_self_of_subset_right hXE] at this
  have hN1_lt : N₁.E.ncard < M.E.ncard := by
    have hY2 : 2 ≤ Y.ncard := hsep.le_ncard_compl
    omega
  have h3_le : 3 ≤ N₁.E.ncard := by
    have hX2 : 2 ≤ X.ncard := hsep.le_ncard
    omega
  have hCY_indep : M.Indep C_Y := by
    rw [show C_Y = B₁ ∩ I_Y from hBIY_eq.symm]
    exact hB1_base.indep.inter_right I_Y
  have hCY_rk : M.rk C_Y = M.rk Y - 1 := by
    rw [hCY_indep.rk_eq_ncard, ncard_sdiff_singleton_of_mem hy₀_mem_IY, hIY_rk]
  have hloc_X_CY : localConn M X C_Y = 0 := by
    have hB1_ind : M.Indep (I_X ∪ C_Y) := by
      have heq : I_X ∪ C_Y = B₁ := by
        change I_X ∪ (I_Y \ {y₀}) = B₁
        rw [← hBIY_eq]
        exact hB1_split.symm
      rw [heq]; exact hB1_base.indep
    have hdisj_IX_CY : Disjoint I_X C_Y := hdisj_I.mono_right sdiff_subset
    have h1 : M.rk (I_X ∪ C_Y) = M.rk X + M.rk C_Y := by
      rw [hB1_ind.rk_eq_ncard,
        ncard_union_eq hdisj_IX_CY (M.set_finite I_X (hI_X_sub.trans hXE))
          (hIY_fin.subset sdiff_subset),
        hI_X.rk_eq_ncard, hCY_indep.rk_eq_ncard]
    have h2 : M.rk (I_X ∪ C_Y) ≤ M.rk (X ∪ C_Y) :=
      M.rk_mono (union_subset_union_left C_Y hI_X_sub)
    have h3 := localConn_add_rk_union (M := M) X C_Y
    omega
  have hrk_formula : ∀ A ⊆ X, N₁.rk A = M.rk A ∧ M.rk Y ≤ M.rk (A ∪ Y) ∧
      N₁.rk (insert y₀ A) = M.rk (A ∪ Y) + 1 - M.rk Y := by
    intro A hAX
    have hA_disj : Disjoint A D_Y :=
      disjoint_left.mpr fun z hzA hzD ↦ hzD.1.2 (hAX hzA)
    have hloc_A : localConn M A C_Y = 0 :=
      Nat.eq_zero_of_le_zero (hloc_X_CY ▸ localConn_mono_left hAX)
    have hA_CY : M.rk (A ∪ C_Y) = M.rk A + M.rk C_Y := by
      have := localConn_add_rk_union (M := M) A C_Y
      omega
    have hrkA : N₁.rk A = M.rk A := by
      change ((M ／ C_Y) ＼ D_Y).rk A = M.rk A
      rw [delete_rk_eq, hA_disj.sdiff_eq_left]
      have hcon := M.contract_rk_add_rk_eq C_Y A
      omega
    have hle_Y : M.rk Y ≤ M.rk (A ∪ Y) := M.rk_mono subset_union_right
    have hins_disj : Disjoint (insert y₀ A) D_Y := by
      rw [disjoint_left]
      intro z hzIns hzD
      rcases hzIns with rfl | hzA
      · exact hzD.2 hy₀_mem_IY
      · exact hzD.1.2 (hAX hzA)
    have hcl_eq : M.closure (A ∪ I_Y) = M.closure (A ∪ Y) := by
      refine Subset.antisymm (M.closure_subset_closure (union_subset_union_right A hI_Y_sub)) ?_
      rw [closure_subset_closure_iff_subset_closure (union_subset (hAX.trans hXE) hYE)]
      exact union_subset ((subset_union_left).trans (M.subset_closure (A ∪ I_Y)
        (union_subset (hAX.trans hXE) (hI_Y_sub.trans hYE))))
        (hI_Y.subset_closure.trans (M.closure_subset_closure subset_union_right))
    have hrk_ins : N₁.rk (insert y₀ A) = M.rk (A ∪ Y) + 1 - M.rk Y := by
      change ((M ／ C_Y) ＼ D_Y).rk (insert y₀ A) = _
      rw [delete_rk_eq, hins_disj.sdiff_eq_left]
      have hcon := M.contract_rk_add_rk_eq C_Y (insert y₀ A)
      have hunion_eq : insert y₀ A ∪ C_Y = A ∪ I_Y := by
        ext z; simp only [C_Y, mem_union, mem_insert_iff, mem_sdiff, mem_singleton_iff]
        constructor
        · rintro ((rfl | hzA) | ⟨hzI, _⟩)
          · exact Or.inr hy₀_mem_IY
          · exact Or.inl hzA
          · exact Or.inr hzI
        · rintro (hzA | hzI)
          · exact Or.inl (Or.inr hzA)
          · by_cases hzy : z = y₀
            · exact Or.inl (Or.inl hzy)
            · exact Or.inr ⟨hzI, hzy⟩
      have hrk_cl : M.rk (A ∪ I_Y) = M.rk (A ∪ Y) := by
        rw [← M.rk_closure_eq (A ∪ I_Y), hcl_eq, M.rk_closure_eq]
      rw [hunion_eq, hrk_cl] at hcon
      omega
    exact ⟨hrkA, hle_Y, hrk_ins⟩
  have hN1_fin : N₁.Finite := ⟨M.ground_finite.subset hN1_minor.subset⟩
  have hy0_nl : N₁.IsNonloop y₀ := by
    have hrk1 : N₁.rk {y₀} = 1 := by
      have h0 := (hrk_formula ∅ (empty_subset X)).2.2
      rw [insert_empty_eq, empty_union] at h0
      omega
    rw [← indep_singleton]
    refine indep_of_rk_eq_ncard (finite_singleton y₀) ?_ (by rw [hrk1, ncard_singleton])
    rw [hN1_ground]; exact singleton_subset_iff.mpr (Or.inr rfl)
  have hy0_nc : ¬ N₁.IsColoop y₀ := by
    intro hcol
    have hdel := hcol.deleteElem_rank_add_one_eq
    have hrk_sdiff : (N₁ ＼ {y₀}).rank = N₁.rk X := by
      rw [← rk_ground, delete_ground, delete_rk_eq, Set.sdiff_sdiff, union_self, hN1_ground,
        union_singleton, insert_sdiff_self_of_notMem hy₀_not_X]
    have hrk_N1 : N₁.rank = M.rk X := by
      have hX_all := (hrk_formula X Subset.rfl).2.2
      have hU_all : X ∪ Y = M.E := union_sdiff_cancel hXE
      have hN1_ground' : insert y₀ X = N₁.E := by rw [hN1_ground, union_singleton]
      rw [hN1_ground', rk_ground, hU_all, rk_ground] at hX_all
      omega
    have hrk_NX : N₁.rk X = M.rk X := (hrk_formula X Subset.rfl).1
    omega
  have hN1_conn : N₁.Connected := by
    by_contra hdisc
    rw [Matroid.connected_iff] at hdisc
    push Not at hdisc
    obtain ⟨S₀, hS₀sep, hS₀ne, hS₀ground⟩ := hdisc
    obtain ⟨S, hSsep, hSne, hy0S⟩ :
        ∃ S, N₁.IsSeparator S ∧ S ≠ ∅ ∧ y₀ ∉ S := by
      by_cases hy0 : y₀ ∈ S₀
      · refine ⟨N₁.E \ S₀, hS₀sep.compl, ?_, fun h ↦ h.2 hy0⟩
        intro hemp
        exact hS₀ground (Subset.antisymm hS₀sep.subset_ground (sdiff_eq_empty.mp hemp))
      · exact ⟨S₀, hS₀sep, hS₀ne.ne_empty, hy0⟩
    have hSX : S ⊆ X := by
      intro z hzS
      have hzN1 := hSsep.subset_ground hzS
      rw [hN1_ground] at hzN1
      exact hzN1.resolve_right fun h ↦ hy0S (h ▸ hzS)
    have hcompl_eq : N₁.E \ S = insert y₀ (X \ S) := by
      rw [hN1_ground]
      ext z; simp only [mem_sdiff, mem_union, mem_singleton_iff, mem_insert_iff]
      constructor
      · rintro ⟨hzX | rfl, hzS⟩
        · exact Or.inr ⟨hzX, hzS⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hzX, hzS⟩)
        · exact ⟨Or.inr rfl, hy0S⟩
        · exact ⟨Or.inl hzX, hzS⟩
    have hN1_sep_rk := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hSsep).2
    have h1 := (hrk_formula S hSX).1
    have h2 := (hrk_formula (X \ S) sdiff_subset)
    have hN1_rank : N₁.rank = M.rk X := by
      have hX_all := (hrk_formula X Subset.rfl).2.2
      have hU_all : X ∪ Y = M.E := union_sdiff_cancel hXE
      have hN1_ground' : insert y₀ X = N₁.E := by rw [hN1_ground, union_singleton]
      rw [hN1_ground', rk_ground, hU_all, rk_ground] at hX_all
      omega
    have hunion_XS : (X \ S) ∪ Y = M.E \ S := by
      ext z; simp only [Y, mem_union, mem_sdiff]
      constructor
      · rintro (⟨hzX, hzS⟩ | ⟨hzM, hzX⟩)
        · exact ⟨hXE hzX, hzS⟩
        · exact ⟨hzM, fun hzS ↦ hzX (hSX hzS)⟩
      · rintro ⟨hzM, hzS⟩
        by_cases hzX : z ∈ X
        · exact Or.inl ⟨hzX, hzS⟩
        · exact Or.inr ⟨hzM, hzX⟩
    rw [hcompl_eq, h1, h2.2.2, hunion_XS, hN1_rank] at hN1_sep_rk
    have hle_MY : M.rk Y ≤ M.rk (M.E \ S) := hunion_XS ▸ h2.2.1
    have hM_sep : M.IsSeparator S := by
      rw [isSeparator_iff_rk_add_rk_compl_eq_rank]
      exact ⟨hSX.trans hXE, by omega⟩
    have hS_ne_ground : S ≠ M.E := by
      intro heq
      have hy_in : y₀ ∈ M.E := hy₀_mem_Y.1
      rw [← heq] at hy_in
      exact hy0S hy_in
    exact (hM_sep.eq_empty_or_eq_ground).elim hSne hS_ne_ground
  exact ⟨y₀, C_Y, D_Y, hy₀_mem_Y, hCY_sub, hDY_sub, hdisj_CD, hunion_CD, hN1_minor,
    hN1_ground, hN1_ncard, hN1_lt, h3_le, hrk_formula, hy0_nl, hy0_nc, hN1_conn⟩

/-- **Two-Separation Decomposition of Finite Connected Matroids (Disjoint-Ground Form, Oxley
Prop. 8.3.1)**: every Tutte `2`-separation `(X, M.E \ X)` of a finite connected matroid `M`
decomposes `M` up to isomorphism as `N₁.twoSumSum N₂ p₁ p₂` for proper connected minors
`N₁, N₂ ≤m M` on `X ∪ {p₁}` and `(M.E \ X) ∪ {p₂}` with nonloop, non-coloop basepoints `p₁, p₂`. -/
theorem exists_twoSumSum_of_isTutteSeparation_two [M.Finite] [M.Connected]
    (hsep : M.IsTutteSeparation 2 X) :
    ∃ (N₁ N₂ : Matroid α) (p₁ p₂ : α),
      N₁ ≤m M ∧ N₂ ≤m M ∧ p₁ ∈ M.E \ X ∧ p₂ ∈ X ∧
      N₁.E = X ∪ {p₁} ∧ N₂.E = (M.E \ X) ∪ {p₂} ∧
      N₁.E.ncard = X.ncard + 1 ∧ N₂.E.ncard = (M.E \ X).ncard + 1 ∧
      N₁.E.ncard < M.E.ncard ∧ N₂.E.ncard < M.E.ncard ∧
      3 ≤ N₁.E.ncard ∧ 3 ≤ N₂.E.ncard ∧
      N₁.Finite ∧ N₂.Finite ∧ N₁.Connected ∧ N₂.Connected ∧
      N₁.IsNonloop p₁ ∧ ¬ N₁.IsColoop p₁ ∧ N₂.IsNonloop p₂ ∧ ¬ N₂.IsColoop p₂ ∧
      M.IsIso (N₁.twoSumSum N₂ p₁ p₂) := by
  classical
  have hXE := hsep.subset_ground
  obtain ⟨_, hsum_rk, _, _⟩ := tutteConn_eq_one_of_connected_of_isTutteSeparation_two hsep
  obtain ⟨p₁, C₁, D₁, hp₁_Y, _, _, _, _, hN1_minor, hN1_E, hN1_card, hN1_lt, hN1_3,
      hN1_rk, hp₁_nl, hp₁_nc, hN1_conn⟩ :=
    exists_minor_of_connected_of_isTutteSeparation_two hsep
  have hsep_compl : M.IsTutteSeparation 2 (M.E \ X) := hsep.compl
  obtain ⟨p₂, C₂, D₂, hp₂_X, _, _, _, _, hN2_minor, hN2_E, hN2_card, hN2_lt, hN2_3,
      hN2_rk, hp₂_nl, hp₂_nc, hN2_conn⟩ :=
    exists_minor_of_connected_of_isTutteSeparation_two hsep_compl
  have hME_sdiff : M.E \ (M.E \ X) = X := sdiff_sdiff_cancel_left hXE
  rw [hME_sdiff] at hp₂_X hN2_rk
  let N₁ := (M ／ C₁) ＼ D₁
  let N₂ := (M ／ C₂) ＼ D₂
  have : N₁.Finite := ⟨M.ground_finite.subset hN1_minor.subset⟩
  have : N₂.Finite := ⟨M.ground_finite.subset hN2_minor.subset⟩
  let S := N₁.twoSumSum N₂ p₁ p₂
  have hS_E : S.E = Sum.inl '' X ∪ Sum.inr '' (M.E \ X) := by
    change ((N₁.mapEmbedding Function.Embedding.inl).twoSum
      (N₂.mapEmbedding (parallelConnRightEmb p₁ p₂)) (Sum.inl p₁)).E = _
    rw [twoSum_ground, mapEmbedding_ground_eq, mapEmbedding_ground_eq]
    ext z; constructor
    · rintro ⟨hz | hz, hnp⟩
      · rcases hz with ⟨a, ha, rfl⟩
        rw [hN1_E] at ha
        rcases ha with haX | rfl
        · exact Or.inl ⟨a, haX, rfl⟩
        · exact False.elim (hnp rfl)
      · rcases hz with ⟨b, hb, rfl⟩
        rw [hN2_E] at hb
        rcases hb with hbY | rfl
        · have hne : b ≠ p₂ := fun h ↦ hbY.2 (h ▸ hp₂_X)
          rw [parallelConnRightEmb_of_ne p₁ hne]
          exact Or.inr ⟨b, hbY, rfl⟩
        · rw [parallelConnRightEmb_self] at hnp
          exact False.elim (hnp rfl)
    · rintro (⟨a, haX, rfl⟩ | ⟨b, hbY, rfl⟩)
      · refine ⟨Or.inl ⟨a, hN1_E ▸ Or.inl haX, rfl⟩, fun h ↦ ?_⟩
        exact hp₁_Y.2 ((Sum.inl.inj h) ▸ haX)
      · have hne : b ≠ p₂ := fun h ↦ hbY.2 (h ▸ hp₂_X)
        refine ⟨Or.inr ⟨b, hN2_E ▸ Or.inl hbY, parallelConnRightEmb_of_ne p₁ hne⟩, ?_⟩
        exact Sum.inl_ne_inr.symm
  have hS_iso : M.IsIso S := by
    let f : M.E ≃ S.E :=
      { toFun := fun x ↦ if hx : x.1 ∈ X
          then ⟨Sum.inl x.1, hS_E ▸ Or.inl ⟨x.1, hx, rfl⟩⟩
          else ⟨Sum.inr x.1, hS_E ▸ Or.inr ⟨x.1, ⟨x.2, hx⟩, rfl⟩⟩
        invFun := fun y ↦ match y with
          | ⟨Sum.inl a, ha⟩ => ⟨a, by
              have ha' := hS_E ▸ ha
              rcases ha' with ⟨a', haX, h⟩ | ⟨_, _, h⟩
              · exact hXE ((Sum.inl.inj h) ▸ haX)
              · exact absurd h Sum.inr_ne_inl⟩
          | ⟨Sum.inr b, hb⟩ => ⟨b, by
              have hb' := hS_E ▸ hb
              rcases hb' with ⟨_, _, h⟩ | ⟨b', hbY, h⟩
              · exact absurd h Sum.inl_ne_inr
              · exact ((Sum.inr.inj h) ▸ hbY).1⟩
        left_inv := fun x ↦ by
          by_cases hx : x.1 ∈ X <;> simp [hx]
        right_inv := fun y ↦ by
          rcases y with ⟨a | b, hy⟩
          · have ha' := hS_E ▸ hy
            rcases ha' with ⟨a', haX, h⟩ | ⟨_, _, h⟩
            · have haX' : a ∈ X := (Sum.inl.inj h) ▸ haX
              simp [haX']
            · exact absurd h Sum.inr_ne_inl
          · have hb' := hS_E ▸ hy
            rcases hb' with ⟨_, _, h⟩ | ⟨b', hbY, h⟩
            · exact absurd h Sum.inl_ne_inr
            · have hbY' : b ∈ M.E \ X := (Sum.inr.inj h) ▸ hbY
              simp [hbY'.2] }
    refine ⟨Iso.ofForallIndep f fun J ↦ ?_⟩
    let Z : Set α := (↑) '' J
    have hZM : Z ⊆ M.E := Subtype.coe_image_subset M.E J
    let A := Z ∩ X
    let B := Z ∩ (M.E \ X)
    have hAX : A ⊆ X := inter_subset_right
    have hBY : B ⊆ M.E \ X := inter_subset_right
    have hZ_eq : Z = A ∪ B := by
      ext z; simp only [A, B, mem_union, mem_inter_iff, mem_sdiff]
      constructor
      · intro hzZ
        by_cases hzX : z ∈ X
        · exact Or.inl ⟨hzZ, hzX⟩
        · exact Or.inr ⟨hzZ, hZM hzZ, hzX⟩
      · rintro (⟨hzZ, _⟩ | ⟨hzZ, _⟩) <;> exact hzZ
    have himg_eq : ((↑) '' (f '' J) : Set (α ⊕ α)) = Sum.inl '' A ∪ Sum.inr '' B := by
      ext w; constructor
      · rintro ⟨_, ⟨x, hxJ, rfl⟩, rfl⟩
        by_cases hx : x.1 ∈ X
        · refine Or.inl ⟨x.1, ⟨⟨x, hxJ, rfl⟩, hx⟩, ?_⟩
          simp [f, hx]
        · refine Or.inr ⟨x.1, ⟨⟨x, hxJ, rfl⟩, ⟨x.2, hx⟩⟩, ?_⟩
          simp [f, hx]
      · rintro (⟨a, ⟨⟨x, hxJ, hxa⟩, haX⟩, rfl⟩ | ⟨b, ⟨⟨x, hxJ, hxb⟩, hbY⟩, rfl⟩)
        · refine ⟨f x, ⟨x, hxJ, rfl⟩, ?_⟩
          simp [f, hxa, haX]
        · refine ⟨f x, ⟨x, hxJ, rfl⟩, ?_⟩
          simp [f, hxb, hbY.2]
    have hp₁A : p₁ ∉ A := fun h ↦ hp₁_Y.2 (hAX h)
    have hp₂B : p₂ ∉ B := fun h ↦ (hBY h).2 hp₂_X
    have hS_rk : S.rk (((↑) '' (f '' J) : Set (α ⊕ α))) =
        min (M.rk A + M.rk B) (M.rk (A ∪ (M.E \ X)) + M.rk (B ∪ X) - M.rank) := by
      rw [himg_eq, twoSumSum_rk hp₁_nl hp₂_nl hp₁A hp₂B,
        (hN1_rk A hAX).1, (hN2_rk B hBY).1, (hN1_rk A hAX).2.2, (hN2_rk B hBY).2.2]
      have hle1 := (hN1_rk A hAX).2.1
      have hle2 := (hN2_rk B hBY).2.1
      congr 1
      omega
    have hM_rk : M.rk Z =
        min (M.rk A + M.rk B) (M.rk (A ∪ (M.E \ X)) + M.rk (B ∪ X) - M.rank) := by
      have hsub1 : M.rk Z ≤ M.rk A + M.rk B := by
        have := rk_inter_add_rk_union_le (M.isRkFinite_set A) (M.isRkFinite_set B)
        rw [← hZ_eq] at this
        omega
      have hsub2 : M.rk Z + M.rank ≤ M.rk (A ∪ (M.E \ X)) + M.rk (B ∪ X) := by
        have hinter_AB : (A ∪ (M.E \ X)) ∩ (B ∪ X) = Z := by
          rw [hZ_eq]
          ext z; simp only [A, B, mem_inter_iff, mem_union, mem_sdiff]
          constructor
          · rintro ⟨hzA | ⟨hzM, hzX⟩, hzB | hzX'⟩
            · exact Or.inl hzA
            · exact Or.inl ⟨hzA.1, hzX'⟩
            · exact Or.inr hzB
            · exact False.elim (hzX hzX')
          · rintro (⟨hzZ, hzX⟩ | ⟨hzZ, hzM, hzX⟩)
            · exact ⟨Or.inl ⟨hzZ, hzX⟩, Or.inr hzX⟩
            · exact ⟨Or.inr ⟨hzM, hzX⟩, Or.inl ⟨hzZ, hzM, hzX⟩⟩
        have hunion_AB : (A ∪ (M.E \ X)) ∪ (B ∪ X) = M.E := by
          ext z; simp only [mem_union, mem_sdiff]
          constructor
          · rintro ((hzA | ⟨hzM, _⟩) | (hzB | hzX))
            · exact hXE (hAX hzA)
            · exact hzM
            · exact (hBY hzB).1
            · exact hXE hzX
          · intro hzM
            by_cases hzX : z ∈ X
            · exact Or.inr (Or.inr hzX)
            · exact Or.inl (Or.inr ⟨hzM, hzX⟩)
        have := rk_inter_add_rk_union_le
          (M.isRkFinite_set (A ∪ (M.E \ X))) (M.isRkFinite_set (B ∪ X))
        rwa [hinter_AB, hunion_AB, rk_ground] at this
      have hsub3 : M.rk A + M.rk (B ∪ X) ≤ M.rk X + M.rk Z := by
        have h1 : X ∩ Z = A := by rw [inter_comm]
        have h2 : X ∪ Z = B ∪ X := by
          rw [hZ_eq]
          ext z; simp only [A, B, mem_union, mem_inter_iff, mem_sdiff]
          tauto
        have := rk_inter_add_rk_union_le (M.isRkFinite_set X) (M.isRkFinite_set Z)
        rwa [h1, h2] at this
      have hsub4 : M.rk B + M.rk (A ∪ (M.E \ X)) ≤ M.rk (M.E \ X) + M.rk Z := by
        have h1 : (M.E \ X) ∩ Z = B := by rw [inter_comm]
        have h2 : (M.E \ X) ∪ Z = A ∪ (M.E \ X) := by
          rw [hZ_eq]
          ext z; simp only [A, B, mem_union, mem_inter_iff, mem_sdiff]
          tauto
        have := rk_inter_add_rk_union_le (M.isRkFinite_set (M.E \ X)) (M.isRkFinite_set Z)
        rwa [h1, h2] at this
      omega
    have hZ_fin : Z.Finite := M.set_finite Z hZM
    have himg_fin : (((↑) '' (f '' J) : Set (α ⊕ α))).Finite :=
      ((M.ground_finite.image Sum.inl).union (M.ground_finite.image Sum.inr)).subset <| by
        rintro w ⟨y, _, rfl⟩
        have hy' : y.1 ∈ Sum.inl '' X ∪ Sum.inr '' (M.E \ X) := hS_E ▸ y.2
        rcases hy' with ⟨a, haX, h⟩ | ⟨b, hbY, h⟩
        · exact Or.inl ⟨a, hXE haX, h⟩
        · exact Or.inr ⟨b, hbY.1, h⟩
    have himg_sub : ((↑) '' (f '' J) : Set (α ⊕ α)) ⊆ S.E := Subtype.coe_image_subset S.E (f '' J)
    have hcard_eq : ((↑) '' (f '' J) : Set (α ⊕ α)).ncard = Z.ncard := by
      rw [ncard_image_of_injective _ Subtype.coe_injective,
        ncard_image_of_injective _ f.injective,
        ncard_image_of_injective _ Subtype.coe_injective]
    rw [← nullity_eq_zero_iff_indep hZM hZ_fin, ← nullity_eq_zero_iff_indep himg_sub himg_fin,
      nullity_def, nullity_def, inter_eq_self_of_subset_left hZM,
      inter_eq_self_of_subset_left himg_sub, hS_rk, hM_rk, hcard_eq]
  exact ⟨N₁, N₂, p₁, p₂, hN1_minor, hN2_minor, hp₁_Y, hp₂_X, hN1_E, hN2_E, hN1_card, hN2_card,
    hN1_lt, hN2_lt, hN1_3, hN2_3, inferInstance, inferInstance, hN1_conn, hN2_conn, hp₁_nl, hp₁_nc,
    hp₂_nl, hp₂_nc, hS_iso⟩

private noncomputable def isoMap {α β : Type*} (M : Matroid α) {f : α → β} (hf : InjOn f M.E) :
    M.Iso (M.map f hf) :=
  let e : M.E ≃ (M.map f hf).E :=
    (Equiv.Set.imageOfInjOn f M.E hf).trans
      (Equiv.subtypeEquivRight fun _ ↦ by rw [map_ground])
  Iso.ofForallIndep e fun I ↦ by
    have himg : ((↑) '' (e '' I) : Set β) = f '' ((↑) '' I) := by
      ext y; constructor
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hxI, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨e x, ⟨x, hxI, rfl⟩, rfl⟩
    rw [himg, map_indep_iff]
    constructor
    · intro hI; exact ⟨(↑) '' I, hI, rfl⟩
    · rintro ⟨J, hJ, hJI⟩
      have hJeq : (↑) '' I = J := by
        ext a; constructor
        · intro haI
          have haM : a ∈ M.E := Subtype.coe_image_subset M.E I haI
          have hfa : f a ∈ f '' J := hJI ▸ mem_image_of_mem f haI
          obtain ⟨b, hbJ, hfab⟩ := hfa
          exact (hf haM (hJ.subset_ground hbJ) hfab.symm) ▸ hbJ
        · intro haJ
          have hfa : f a ∈ f '' ((↑) '' I) := hJI.symm ▸ mem_image_of_mem f haJ
          obtain ⟨b, hbI, hfab⟩ := hfa
          exact (hf (Subtype.coe_image_subset M.E I hbI) (hJ.subset_ground haJ) hfab) ▸ hbI
      rwa [hJeq]

private lemma isoMap_image {α β : Type*} (M : Matroid α) {f : α → β} (hf : InjOn f M.E)
    {S : Set α} (hS : S ⊆ M.E) : (isoMap M hf).image S = f '' S := by
  ext z
  rw [Iso.image_def]
  simp only [mem_image, mem_preimage, Subtype.exists, isoMap, Iso.ofForallIndep_toEquiv]
  constructor
  · rintro ⟨y, hy, ⟨a, haM, haS, heq⟩, rfl⟩
    have hval : f a = y := congr_arg Subtype.val heq
    exact ⟨a, haS, hval⟩
  · rintro ⟨a, haS, rfl⟩
    have haM : a ∈ M.E := hS haS
    exact ⟨f a, (map_ground M f hf) ▸ mem_image_of_mem f haM, ⟨a, haM, haS, rfl⟩, rfl⟩

/-- **Two-Separation Decomposition of Finite Connected Matroids (Shared-Basepoint `Option` Form,
Oxley Prop. 8.3.1)**: every Tutte `2`-separation `(X, M.E \ X)` of a finite connected matroid `M`
on `α` yields finite connected matroids `M₁, M₂` on `Option α` with
`M₁.E = insert none (some '' X)`, `M₂.E = insert none (some '' (M.E \ X))`,
`M₁.E ∩ M₂.E = {none}`, nonloop non-coloop `none`, `M.IsIso (M₁.twoSum M₂ none)`, and proper minors
`N₁, N₂ ≤m M` isomorphic to `M₁, M₂` respectively. -/
theorem exists_option_twoSum_of_isTutteSeparation_two [M.Finite] [M.Connected]
    (hsep : M.IsTutteSeparation 2 X) :
    ∃ (M₁ M₂ : Matroid (Option α)),
      M₁.Finite ∧ M₂.Finite ∧ M₁.Connected ∧ M₂.Connected ∧
      M₁.E = insert none (some '' X) ∧ M₂.E = insert none (some '' (M.E \ X)) ∧
      M₁.E ∩ M₂.E = {none} ∧
      M₁.IsNonloop none ∧ ¬ M₁.IsColoop none ∧
      M₂.IsNonloop none ∧ ¬ M₂.IsColoop none ∧
      M.IsIso (M₁.twoSum M₂ none) ∧
      (∃ N₁ : Matroid α, N₁ ≤m M ∧ N₁.E.ncard < M.E.ncard ∧ N₁.IsIso M₁) ∧
      (∃ N₂ : Matroid α, N₂ ≤m M ∧ N₂.E.ncard < M.E.ncard ∧ N₂.IsIso M₂) := by
  classical
  obtain ⟨N₁, N₂, p₁, p₂, hN1_minor, hN2_minor, hp₁_Y, hp₂_X, hN1_E, hN2_E, _, _, hN1_lt, hN2_lt,
      _, _, hN1_fin, hN2_fin, hN1_conn, hN2_conn, hp₁_nl, hp₁_nc, hp₂_nl, hp₂_nc, hS_iso⟩ :=
    exists_twoSumSum_of_isTutteSeparation_two hsep
  let _ := hN1_fin
  let _ := hN2_fin
  let _ := hN1_conn
  let _ := hN2_conn
  let f₁ : α → Option α := fun e ↦ if e = p₁ then none else some e
  let f₂ : α → Option α := fun e ↦ if e = p₂ then none else some e
  have hf₁ : InjOn f₁ N₁.E := by
    intro a ha b hb hab
    by_cases ha1 : a = p₁ <;> by_cases hb1 : b = p₁
    · exact ha1.trans hb1.symm
    · simp only [f₁, ha1, ↓reduceIte, hb1, reduceCtorEq] at hab
    · simp only [f₁, ha1, ↓reduceIte, hb1, reduceCtorEq] at hab
    · simp only [f₁, ha1, ↓reduceIte, hb1, Option.some.injEq] at hab
      exact hab
  have hf₂ : InjOn f₂ N₂.E := by
    intro a ha b hb hab
    by_cases ha2 : a = p₂ <;> by_cases hb2 : b = p₂
    · exact ha2.trans hb2.symm
    · simp only [f₂, ha2, ↓reduceIte, hb2, reduceCtorEq] at hab
    · simp only [f₂, ha2, ↓reduceIte, hb2, reduceCtorEq] at hab
    · simp only [f₂, ha2, ↓reduceIte, hb2, Option.some.injEq] at hab
      exact hab
  let M₁ := N₁.map f₁ hf₁
  let M₂ := N₂.map f₂ hf₂
  let e₁ := isoMap N₁ hf₁
  let e₂ := isoMap N₂ hf₂
  have : M₁.Finite := iso_finite e₁
  have : M₂.Finite := iso_finite e₂
  have hM1_conn : M₁.Connected := e₁.connected_iff.mp hN1_conn
  have hM2_conn : M₂.Connected := e₂.connected_iff.mp hN2_conn
  have hM1_E : M₁.E = insert none (some '' X) := by
    rw [map_ground, hN1_E]
    ext z; constructor
    · rintro ⟨a, haX | rfl, rfl⟩
      · have hne : a ≠ p₁ := fun h ↦ hp₁_Y.2 (h ▸ haX)
        simp [f₁, hne, haX]
      · simp [f₁]
    · rintro (rfl | ⟨a, haX, rfl⟩)
      · exact ⟨p₁, Or.inr rfl, by simp [f₁]⟩
      · have hne : a ≠ p₁ := fun h ↦ hp₁_Y.2 (h ▸ haX)
        exact ⟨a, Or.inl haX, by simp [f₁, hne]⟩
  have hM2_E : M₂.E = insert none (some '' (M.E \ X)) := by
    rw [map_ground, hN2_E]
    ext z; constructor
    · rintro ⟨b, hbY | rfl, rfl⟩
      · have hne : b ≠ p₂ := fun h ↦ hbY.2 (h ▸ hp₂_X)
        simp only [f₂, hne, ↓reduceIte, mem_insert_iff, reduceCtorEq, mem_image,
          Option.some.injEq, exists_eq_right, false_or]
        exact hbY
      · simp [f₂]
    · rintro (rfl | ⟨b, hbY, rfl⟩)
      · exact ⟨p₂, Or.inr rfl, by simp [f₂]⟩
      · have hne : b ≠ p₂ := fun h ↦ hbY.2 (h ▸ hp₂_X)
        exact ⟨b, Or.inl hbY, by simp [f₂, hne]⟩
  have hinter : M₁.E ∩ M₂.E = {none} := by
    rw [hM1_E, hM2_E]
    ext z; rcases z with _ | a
    · simp
    · simp only [mem_inter_iff, mem_insert_iff, reduceCtorEq, mem_image, Option.some.injEq,
        exists_eq_right, false_or, mem_singleton_iff, iff_false, not_and]
      intro haX haY
      exact haY.2 haX
  have he1_sing : e₁.image {p₁} = {none} := by
    rw [isoMap_image N₁ hf₁ (singleton_subset_iff.mpr hp₁_nl.mem_ground), image_singleton]
    simp [f₁]
  have he2_sing : e₂.image {p₂} = {none} := by
    rw [isoMap_image N₂ hf₂ (singleton_subset_iff.mpr hp₂_nl.mem_ground), image_singleton]
    simp [f₂]
  have hM1_nl : M₁.IsNonloop none :=
    (iso_isNonloop_of_singleton e₁ hp₁_nl.mem_ground he1_sing).mpr hp₁_nl
  have hM1_nc : ¬ M₁.IsColoop none := by
    rw [iso_isColoop_of_singleton e₁ hp₁_nl.mem_ground he1_sing]; exact hp₁_nc
  have hM2_nl : M₂.IsNonloop none :=
    (iso_isNonloop_of_singleton e₂ hp₂_nl.mem_ground he2_sing).mpr hp₂_nl
  have hM2_nc : ¬ M₂.IsColoop none := by
    rw [iso_isColoop_of_singleton e₂ hp₂_nl.mem_ground he2_sing]; exact hp₂_nc
  let S₁ := N₁.twoSumSum N₂ p₁ p₂
  let S₂ := M₁.twoSum M₂ none
  have hS1_E : S₁.E = Sum.inl '' X ∪ Sum.inr '' (M.E \ X) := by
    change ((N₁.mapEmbedding Function.Embedding.inl).twoSum
      (N₂.mapEmbedding (parallelConnRightEmb p₁ p₂)) (Sum.inl p₁)).E = _
    rw [twoSum_ground, mapEmbedding_ground_eq, mapEmbedding_ground_eq]
    ext z; constructor
    · rintro ⟨hz | hz, hnp⟩
      · rcases hz with ⟨a, ha, rfl⟩
        rw [hN1_E] at ha
        rcases ha with haX | rfl
        · exact Or.inl ⟨a, haX, rfl⟩
        · exact False.elim (hnp rfl)
      · rcases hz with ⟨b, hb, rfl⟩
        rw [hN2_E] at hb
        rcases hb with hbY | rfl
        · have hne : b ≠ p₂ := fun h ↦ hbY.2 (h ▸ hp₂_X)
          rw [parallelConnRightEmb_of_ne p₁ hne]
          exact Or.inr ⟨b, hbY, rfl⟩
        · rw [parallelConnRightEmb_self] at hnp
          exact False.elim (hnp rfl)
    · rintro (⟨a, haX, rfl⟩ | ⟨b, hbY, rfl⟩)
      · refine ⟨Or.inl ⟨a, hN1_E ▸ Or.inl haX, rfl⟩, fun h ↦ ?_⟩
        exact hp₁_Y.2 ((Sum.inl.inj h) ▸ haX)
      · have hne : b ≠ p₂ := fun h ↦ hbY.2 (h ▸ hp₂_X)
        refine ⟨Or.inr ⟨b, hN2_E ▸ Or.inl hbY, parallelConnRightEmb_of_ne p₁ hne⟩, ?_⟩
        exact Sum.inl_ne_inr.symm
  have hS2_E : S₂.E = some '' M.E := by
    rw [twoSum_ground, hM1_E, hM2_E]
    ext z; rcases z with _ | a
    · simp
    · simp only [mem_sdiff, mem_union, mem_insert_iff, reduceCtorEq, mem_image, Option.some.injEq,
        exists_eq_right, false_or, mem_singleton_iff, not_false_eq_true, and_true]
      constructor
      · rintro (haX | haY)
        · exact hsep.subset_ground haX
        · exact haY.1
      · intro haM
        by_cases haX : a ∈ X
        · exact Or.inl haX
        · exact Or.inr ⟨haM, haX⟩
  have hS1_S2 : S₁.IsIso S₂ := by
    let ψ : S₁.E ≃ S₂.E :=
      { toFun := fun y ↦ match y with
          | ⟨Sum.inl a, ha⟩ => ⟨some a, by
              have ha' := hS1_E ▸ ha
              rcases ha' with ⟨a', haX, h⟩ | ⟨_, _, h⟩
              · exact hS2_E ▸ ⟨a, hsep.subset_ground ((Sum.inl.inj h) ▸ haX), rfl⟩
              · exact absurd h Sum.inr_ne_inl⟩
          | ⟨Sum.inr b, hb⟩ => ⟨some b, by
              have hb' := hS1_E ▸ hb
              rcases hb' with ⟨_, _, h⟩ | ⟨b', hbY, h⟩
              · exact absurd h Sum.inl_ne_inr
              · exact hS2_E ▸ ⟨b, ((Sum.inr.inj h) ▸ hbY).1, rfl⟩⟩
        invFun := fun z ↦ match z with
          | ⟨none, hz⟩ => False.elim <| by
              have hz' := hS2_E ▸ hz
              obtain ⟨_, _, h⟩ := hz'
              exact Option.some_ne_none _ h
          | ⟨some a, ha⟩ =>
              if haX : a ∈ X
              then ⟨Sum.inl a, hS1_E ▸ Or.inl ⟨a, haX, rfl⟩⟩
              else ⟨Sum.inr a, hS1_E ▸ Or.inr ⟨a, ⟨by
                have ha' := hS2_E ▸ ha
                obtain ⟨a', haM, heq⟩ := ha'
                exact (Option.some.inj heq) ▸ haM, haX⟩, rfl⟩⟩
        left_inv := fun y ↦ by
          rcases y with ⟨a | b, hy⟩
          · have ha' := hS1_E ▸ hy
            rcases ha' with ⟨a', haX, h⟩ | ⟨_, _, h⟩
            · have haX' : a ∈ X := (Sum.inl.inj h) ▸ haX
              simp [haX']
            · exact absurd h Sum.inr_ne_inl
          · have hb' := hS1_E ▸ hy
            rcases hb' with ⟨_, _, h⟩ | ⟨b', hbY, h⟩
            · exact absurd h Sum.inl_ne_inr
            · have hbY' : b ∈ M.E \ X := (Sum.inr.inj h) ▸ hbY
              simp [hbY'.2]
        right_inv := fun z ↦ by
          rcases z with ⟨_ | a, hz⟩
          · have hz' := hS2_E ▸ hz
            obtain ⟨_, _, h⟩ := hz'
            exact absurd h (Option.some_ne_none _)
          · by_cases haX : a ∈ X <;> simp [haX] }
    refine ⟨Iso.ofForallIndep ψ fun J ↦ ?_⟩
    let Z₁ : Set (α ⊕ α) := (↑) '' J
    have hZ1_sub : Z₁ ⊆ S₁.E := Subtype.coe_image_subset S₁.E J
    let A := {a ∈ X | Sum.inl a ∈ Z₁}
    let B := {b ∈ M.E \ X | Sum.inr b ∈ Z₁}
    have hZ1_eq : Z₁ = Sum.inl '' A ∪ Sum.inr '' B := by
      ext w; constructor
      · intro hw
        have hw' := hS1_E ▸ hZ1_sub hw
        rcases hw' with ⟨a, haX, rfl⟩ | ⟨b, hbY, rfl⟩
        · exact Or.inl ⟨a, ⟨haX, hw⟩, rfl⟩
        · exact Or.inr ⟨b, ⟨hbY, hw⟩, rfl⟩
      · rintro (⟨a, ⟨_, ha⟩, rfl⟩ | ⟨b, ⟨_, hb⟩, rfl⟩) <;> assumption
    let Z₂ : Set (Option α) := (↑) '' (ψ '' J)
    have hZ2_sub : Z₂ ⊆ S₂.E := Subtype.coe_image_subset S₂.E (ψ '' J)
    have hZ2_eq : Z₂ = some '' A ∪ some '' B := by
      ext w; constructor
      · rintro ⟨_, ⟨y, hyJ, rfl⟩, rfl⟩
        have hy' : y.1 ∈ Sum.inl '' X ∪ Sum.inr '' (M.E \ X) :=
          hS1_E ▸ hZ1_sub (mem_image_of_mem _ hyJ)
        rcases y with ⟨a | b, hy⟩
        · rcases hy' with ⟨a', haX, h⟩ | ⟨_, _, h⟩
          · have haX' : a ∈ X := (Sum.inl.inj h) ▸ haX
            exact Or.inl ⟨a, ⟨haX', ⟨_, hyJ, rfl⟩⟩, rfl⟩
          · exact absurd h Sum.inr_ne_inl
        · rcases hy' with ⟨_, _, h⟩ | ⟨b', hbY, h⟩
          · exact absurd h Sum.inl_ne_inr
          · have hbY' : b ∈ M.E \ X := (Sum.inr.inj h) ▸ hbY
            exact Or.inr ⟨b, ⟨hbY', ⟨_, hyJ, rfl⟩⟩, rfl⟩
      · rintro (⟨a, ⟨haX, ⟨y, hyJ, hy_eq⟩⟩, rfl⟩ | ⟨b, ⟨hbY, ⟨y, hyJ, hy_eq⟩⟩, rfl⟩)
        · refine ⟨ψ y, ⟨y, hyJ, rfl⟩, ?_⟩
          rcases y with ⟨a' | b', hy⟩
          · simp [ψ, Sum.inl.inj hy_eq]
          · exact absurd hy_eq Sum.inr_ne_inl
        · refine ⟨ψ y, ⟨y, hyJ, rfl⟩, ?_⟩
          rcases y with ⟨a' | b', hy⟩
          · exact absurd hy_eq Sum.inl_ne_inr
          · simp [ψ, Sum.inr.inj hy_eq]
    have hp₁A : p₁ ∉ A := fun h ↦ hp₁_Y.2 h.1
    have hp₂B : p₂ ∉ B := fun h ↦ h.1.2 hp₂_X
    have hS1_rk : S₁.rk Z₁ = min (N₁.rk A + N₂.rk B)
        (N₁.rk (insert p₁ A) + N₂.rk (insert p₂ B) - 1) := by
      rw [hZ1_eq, twoSumSum_rk hp₁_nl hp₂_nl hp₁A hp₂B]
    have hnone_Z2 : none ∉ Z₂ := by
      rw [hZ2_eq]
      rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact Option.some_ne_none _ h
    have hZ2_M1 : Z₂ ∩ M₁.E = some '' A := by
      rw [hZ2_eq, hM1_E]
      ext z; rcases z with _ | a
      · simp
      · simp only [mem_inter_iff, mem_union, mem_image, Option.some.injEq, exists_eq_right,
          mem_insert_iff, reduceCtorEq, false_or]
        constructor
        · rintro ⟨haA | haB, haX⟩
          · exact haA
          · exact False.elim (haB.1.2 haX)
        · intro haA; exact ⟨Or.inl haA, haA.1⟩
    have hZ2_M2 : Z₂ ∩ M₂.E = some '' B := by
      rw [hZ2_eq, hM2_E]
      ext z; rcases z with _ | b
      · simp
      · simp only [mem_inter_iff, mem_union, mem_image, Option.some.injEq, exists_eq_right,
          mem_insert_iff, reduceCtorEq, false_or]
        constructor
        · rintro ⟨hbA | hbB, hbY⟩
          · exact False.elim (hbY.2 hbA.1)
          · exact hbB
        · intro hbB; exact ⟨Or.inr hbB, hbB.1⟩
    have hS2_rk : S₂.rk Z₂ = min (M₁.rk (some '' A) + M₂.rk (some '' B))
        (M₁.rk (insert none (some '' A)) + M₂.rk (insert none (some '' B)) - 1) := by
      rw [twoSum_rk hinter hM1_nl hM2_nl hnone_Z2, hZ2_M1, hZ2_M2]
    have himg1 : ∀ S ⊆ N₁.E, M₁.rk (f₁ '' S) = N₁.rk S := fun S hS ↦ by
      rw [← isoMap_image N₁ hf₁ hS, e₁.rk_image hS]
    have himg2 : ∀ S ⊆ N₂.E, M₂.rk (f₂ '' S) = N₂.rk S := fun S hS ↦ by
      rw [← isoMap_image N₂ hf₂ hS, e₂.rk_image hS]
    have hf1_A : f₁ '' A = some '' A := by
      ext z; simp only [mem_image]
      constructor
      · rintro ⟨a, haA, rfl⟩
        have hne : a ≠ p₁ := fun h ↦ hp₁_Y.2 (h ▸ haA.1)
        exact ⟨a, haA, by simp [f₁, hne]⟩
      · rintro ⟨a, haA, rfl⟩
        have hne : a ≠ p₁ := fun h ↦ hp₁_Y.2 (h ▸ haA.1)
        exact ⟨a, haA, by simp [f₁, hne]⟩
    have hf2_B : f₂ '' B = some '' B := by
      ext z; simp only [mem_image]
      constructor
      · rintro ⟨b, hbB, rfl⟩
        have hne : b ≠ p₂ := fun h ↦ hbB.1.2 (h ▸ hp₂_X)
        exact ⟨b, hbB, by simp [f₂, hne]⟩
      · rintro ⟨b, hbB, rfl⟩
        have hne : b ≠ p₂ := fun h ↦ hbB.1.2 (h ▸ hp₂_X)
        exact ⟨b, hbB, by simp [f₂, hne]⟩
    have hf1_ins : f₁ '' insert p₁ A = insert none (some '' A) := by
      rw [image_insert_eq, hf1_A]; simp [f₁]
    have hf2_ins : f₂ '' insert p₂ B = insert none (some '' B) := by
      rw [image_insert_eq, hf2_B]; simp [f₂]
    have hrk_eq : S₁.rk Z₁ = S₂.rk Z₂ := by
      rw [hS1_rk, hS2_rk]
      have hA_sub : A ⊆ N₁.E := fun a ha ↦ hN1_E ▸ Or.inl ha.1
      have hB_sub : B ⊆ N₂.E := fun b hb ↦ hN2_E ▸ Or.inl hb.1
      have hA_ins : insert p₁ A ⊆ N₁.E := insert_subset (hN1_E ▸ Or.inr rfl) hA_sub
      have hB_ins : insert p₂ B ⊆ N₂.E := insert_subset (hN2_E ▸ Or.inr rfl) hB_sub
      rw [← hf1_ins, ← hf2_ins, ← hf1_A, ← hf2_B, himg1 A hA_sub, himg2 B hB_sub,
        himg1 _ hA_ins, himg2 _ hB_ins]
    have hZ1_fin : Z₁.Finite := S₁.set_finite Z₁ hZ1_sub
    have hZ2_fin : Z₂.Finite := S₂.set_finite Z₂ hZ2_sub
    have hcard_eq : Z₂.ncard = Z₁.ncard := by
      change ((↑) '' (ψ '' J) : Set (Option α)).ncard = ((↑) '' J : Set (α ⊕ α)).ncard
      rw [ncard_image_of_injective _ Subtype.coe_injective,
        ncard_image_of_injective _ ψ.injective,
        ncard_image_of_injective _ Subtype.coe_injective]
    rw [← nullity_eq_zero_iff_indep hZ1_sub hZ1_fin, ← nullity_eq_zero_iff_indep hZ2_sub hZ2_fin,
      nullity_def, nullity_def, inter_eq_self_of_subset_left hZ1_sub,
      inter_eq_self_of_subset_left hZ2_sub, hrk_eq, hcard_eq]
  exact ⟨M₁, M₂, inferInstance, inferInstance, hM1_conn, hM2_conn, hM1_E, hM2_E, hinter,
    hM1_nl, hM1_nc, hM2_nl, hM2_nc, hS_iso.trans hS1_S2,
    ⟨N₁, hN1_minor, hN1_lt, ⟨e₁⟩⟩, ⟨N₂, hN2_minor, hN2_lt, ⟨e₂⟩⟩⟩

end TwoSeparationDecomposition

end PaperLib.Matroid
