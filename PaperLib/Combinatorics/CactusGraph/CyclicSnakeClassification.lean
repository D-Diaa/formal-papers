/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CactusGraph.CyclicSnake

/-!
# Classification of Cyclic Snakes and Concrete Cactus Witnesses

Classification of finite-block-count cyclic snakes and variable cyclic snakes up to graph
isomorphism (`nonempty_iso_variableCyclicSnake`, `nonempty_iso_cyclicSnake`), pointed end-block
and reversal classification for `(k, n)`-cyclic snakes, and concrete positive and negative cactus
and bouquet witnesses.

## Main declarations

- **Isomorphism classification**:
  `SimpleGraph.IsVariableCyclicSnakeWithString.nonempty_iso_variableCyclicSnake`,
  `SimpleGraph.IsCyclicSnakeWithString.nonempty_iso_cyclicSnake`.
- **Pointed end-block and reversal classification**:
  `SimpleGraph.IsCyclicSnake.exists_blockCutGraphIso_firstBlock`,
  `SimpleGraph.IsCyclicSnake.exists_iso_cyclicSnake_firstBlock_of_phi`,
  `SimpleGraph.IsCyclicSnake.exists_iso_cyclicSnake_firstBlock`,
  `SimpleGraph.IsCyclicSnake.exists_iso_cyclicSnake_lastBlock_of_firstBlock`.
- **Concrete cyclic snake and non-snake witnesses**:
  `SimpleGraph.isCyclicSnake_cycleGraph_four`, `SimpleGraph.isCyclicSnake_twoSquareCactus`,
  `SimpleGraph.not_isCyclicSnake_pathGraph_three`, `SimpleGraph.threeSquareBouquet`,
  `SimpleGraph.threeSquareBouquet_def`, `SimpleGraph.isUniformCactus_threeSquareBouquet`,
  `SimpleGraph.blockCount_threeSquareBouquet`, `SimpleGraph.not_isCyclicSnake_threeSquareBouquet`.
-/

public section

namespace SimpleGraph

open Set

/-! ### 1. Inductive Decomposition and Alignment Helpers -/

section Classification

private lemma blockCutPath_cover_inter_edges {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : ℕ} (φ : pathGraph (2 * (r + 2) - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) :
    let B_t : Fin (r + 2) → Set V := fun t ↦ (blockAlongPath φ hfin t : Set V)
    let U : Set V := ⋃ t : Fin (r + 1), B_t t.castSucc
    let R : Set V := B_t (Fin.last (r + 1))
    let v₀ : V := (cutAlongPath φ hfin ⟨r, by omega⟩ : V)
    v₀ ∈ U ∧ v₀ ∈ R ∧ (∀ x, x ∈ U ∨ x ∈ R) ∧ (∀ x, x ∈ U → x ∈ R → x = v₀) ∧
      (∀ x y, G.Adj x y → (x ∈ U ∧ y ∈ U) ∨ (x ∈ R ∧ y ∈ R)) := by
  intro B_t U R v₀
  have hv₀U : v₀ ∈ U := mem_iUnion.mpr ⟨⟨r, by omega⟩,
    (mem_blockAlongPath_cutAlongPath_iff φ hfin _ _).mpr (Or.inl rfl)⟩
  have hv₀R : v₀ ∈ R := (mem_blockAlongPath_cutAlongPath_iff φ hfin _ _).mpr (Or.inr rfl)
  have hcov : ∀ x, x ∈ U ∨ x ∈ R := fun x ↦ by
    obtain ⟨B, hBb, hxB⟩ := exists_isBlock_mem_univ G x
    let t := (blockAlongPathEquiv φ hfin).symm ⟨B, hBb⟩
    have ht : B_t t = B := congrArg (fun C : G.BlockVertex ↦ (C : Set V))
      ((blockAlongPathEquiv_apply φ hfin t).symm.trans
        ((blockAlongPathEquiv φ hfin).apply_symm_apply ⟨B, hBb⟩))
    rcases Fin.eq_castSucc_or_eq_last t with ⟨s, hs⟩ | hl
    · exact Or.inl (mem_iUnion.mpr ⟨s, by rw [← hs, ht]; exact hxB⟩)
    · exact Or.inr (by change x ∈ B_t _; rw [← hl, ht]; exact hxB)
  have hinter : ∀ x, x ∈ U → x ∈ R → x = v₀ := fun x hxU hxR ↦ by
    obtain ⟨s, hxs⟩ := mem_iUnion.mp hxU
    by_cases hsr : s.val + 2 ≤ r + 1
    · have hemp := blockAlongPath_inter_eq_empty_of_lt φ hfin s.castSucc (Fin.last (r + 1)) hsr
      exact False.elim (by rw [← mem_empty_iff_false x, ← hemp]; exact ⟨hxs, hxR⟩)
    · have hs_eq : s.castSucc = ⟨r, by omega⟩ := Fin.ext (by have := s.isLt; dsimp; omega)
      rw [hs_eq] at hxs
      have hsing := blockAlongPath_inter_succ_eq_singleton φ hfin ⟨r, by omega⟩
      change (B_t ⟨r, by omega⟩ ∩ B_t ⟨r + 1, by omega⟩) = {v₀} at hsing
      have hx_in : x ∈ B_t ⟨r, by omega⟩ ∩ B_t ⟨r + 1, by omega⟩ := ⟨hxs, hxR⟩
      rw [hsing, mem_singleton_iff] at hx_in; exact hx_in
  have hedges : ∀ x y, G.Adj x y → (x ∈ U ∧ y ∈ U) ∨ (x ∈ R ∧ y ∈ R) := fun x y hxy ↦ by
    obtain ⟨B, hBb, hxyB⟩ := hxy.exists_isBlock_superset_pair
    let t := (blockAlongPathEquiv φ hfin).symm ⟨B, hBb⟩
    have ht : B = B_t t := (congrArg (fun C : G.BlockVertex ↦ (C : Set V))
      ((blockAlongPathEquiv_apply φ hfin t).symm.trans
        ((blockAlongPathEquiv φ hfin).apply_symm_apply ⟨B, hBb⟩))).symm
    rw [ht] at hxyB
    rcases Fin.eq_castSucc_or_eq_last t with ⟨s, hs⟩ | hl
    · rw [hs] at hxyB
      exact Or.inl ⟨mem_iUnion.mpr ⟨s, hxyB (by simp)⟩, mem_iUnion.mpr ⟨s, hxyB (by simp)⟩⟩
    · rw [hl] at hxyB; exact Or.inr ⟨hxyB (by simp), hxyB (by simp)⟩
  exact ⟨hv₀U, hv₀R, hcov, hinter, hedges⟩

private lemma nontrivial_left_of_blockCutPath {V : Type*} {G : SimpleGraph V}
    {r : ℕ} {m : Fin (r + 2) → ℕ} (hm : ∀ t, 3 ≤ m t)
    (φ : pathGraph (2 * (r + 2) - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite)
    (hφB : ∀ (t : Fin (r + 2)) (B : G.BlockVertex),
      φ ⟨2 * t.val, by omega⟩ = .inl B → Nonempty (G.induce (B : Set V) ≃g cycleGraph (m t))) :
    Nontrivial ↥(⋃ t : Fin (r + 1), (blockAlongPath φ hfin t.castSucc : Set V)) := by
  obtain ⟨ψB0⟩ := hφB ⟨0, by omega⟩ _ (blockAlongPath_spec φ hfin _)
  have hm0 : 3 ≤ m ⟨0, by omega⟩ := hm _
  let x0 := ψB0.symm ⟨0, by omega⟩; let x1 := ψB0.symm ⟨1, by omega⟩
  exact ⟨⟨⟨x0.1, mem_iUnion.mpr ⟨⟨0, by omega⟩, x0.2⟩⟩,
    ⟨x1.1, mem_iUnion.mpr ⟨⟨0, by omega⟩, x1.2⟩⟩, fun h ↦ by
      have hsub : x0 = x1 := Subtype.ext (congrArg (fun z :
        ↥(⋃ t : Fin (r + 1), (blockAlongPath φ hfin t.castSucc : Set V)) ↦ (z : V)) h)
      exact absurd (congrArg Fin.val (ψB0.symm.injective hsub)) (by simp)⟩⟩

private lemma step_align_attachVertex
    {r : ℕ} {m : Fin (r + 2) → ℕ} {d : Fin (r + 2 - 2) → ℕ}
    {U : Type*} (G₀ : SimpleGraph U) (u₀ : U)
    (hncut0 : ¬G₀.IsCutVertex u₀)
    {φ₀ : pathGraph (2 * (r + 1) - 1) ≃g G₀.blockCutGraph}
    (hfin0 : ∀ B, G₀.IsBlock B → B.Finite)
    (hm' : ∀ t : Fin (r + 1), 3 ≤ m t.castSucc)
    (eU : G₀ ≃g variableCyclicSnake (r + 1) (fun t ↦ m t.castSucc) (fun i ↦ d ⟨i.val, by omega⟩))
    (heU_first : eU '' (blockAlongPath φ₀ hfin0 ⟨0, by omega⟩ : Set U) =
      variableSnakeFirstBlock (r + 1) (fun t ↦ m t.castSucc) (fun i ↦ d ⟨i.val, by omega⟩)
        hm' (by omega))
    (heU_last : eU '' (blockAlongPath φ₀ hfin0 ⟨r, by omega⟩ : Set U) =
      variableSnakeLastBlock (r + 1) (fun t ↦ m t.castSucc) (fun i ↦ d ⟨i.val, by omega⟩)
        hm' (by omega))
    (heU_c0 : ∀ hr2 : 2 ≤ r + 1, eU (cutAlongPath φ₀ hfin0 ⟨0, by omega⟩ : U) =
      variableSnakeBaseEmb (r + 1) (fun t ↦ m t.castSucc) (fun i ↦ d ⟨i.val, by omega⟩)
        hm' (by omega) ⟨0, lt_of_lt_of_le (by omega) (hm' ⟨0, by omega⟩)⟩)
    (heU_cLast : ∀ hr2 : 2 ≤ r + 1, eU (cutAlongPath φ₀ hfin0 ⟨r - 1, by omega⟩ : U) =
      variableSnakeLastCut (r + 1) (fun t ↦ m t.castSucc) (fun i ↦ d ⟨i.val, by omega⟩)
        hm' hr2)
    (hu_in : u₀ ∈ (blockAlongPath φ₀ hfin0 ⟨r, by omega⟩ : Set U))
    (hd_last : ∀ r' (_hr : r = r' + 1),
      G₀.dist (cutAlongPath φ₀ hfin0 ⟨r', by omega⟩ : U) u₀ = d ⟨r', by omega⟩ ∧
      1 ≤ d ⟨r', by omega⟩ ∧ d ⟨r', by omega⟩ ≤ m ⟨r' + 1, by omega⟩ / 2) :
    let m' : Fin (r + 1) → ℕ := fun t ↦ m t.castSucc
    let d' : Fin (r + 1 - 2) → ℕ := fun i ↦ d ⟨i.val, by omega⟩
    let dNext : ℕ := if _ : 1 ≤ r then d ⟨r - 1, by omega⟩ else 1
    ∃ eU' : G₀ ≃g variableCyclicSnake (r + 1) m' d',
      eU' u₀ = variableSnakeAttachVertex (r + 1) m' dNext hm' (by omega) ∧
      eU' '' (blockAlongPath φ₀ hfin0 ⟨0, by omega⟩ : Set U) =
        variableSnakeFirstBlock (r + 1) m' d' hm' (by omega) ∧
      ∀ hr2 : 2 ≤ r + 1,
        eU' (cutAlongPath φ₀ hfin0 ⟨0, by omega⟩ : U) =
          variableSnakeBaseEmb (r + 1) m' d' hm' (by omega)
            ⟨0, lt_of_lt_of_le (by omega) (hm' ⟨0, by omega⟩)⟩ := by
  intro m' d' dNext
  cases r with
  | zero =>
    let he1 : variableCyclicSnake 1 m' d' ≃g cycleGraph (m' ⟨0, Nat.zero_lt_one⟩) :=
      ⟨Equiv.refl _, fun {a b} ↦ by rw [variableCyclicSnake_one]; exact Iff.rfl⟩
    let u0Fin : Fin (m' ⟨0, Nat.zero_lt_one⟩) := he1 (eU u₀)
    let eU' := (eU.trans he1).trans
      ((cycleGraphShiftIso (m' ⟨0, Nat.zero_lt_one⟩) (-u0Fin)).trans he1.symm)
    refine ⟨eU', ?_, ?_, fun hk2 ↦ absurd hk2 (by omega)⟩
    · rw [variableSnakeAttachVertex_one]
      have : NeZero (m' ⟨0, Nat.zero_lt_one⟩) :=
        ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide) (hm' ⟨0, Nat.zero_lt_one⟩))⟩
      refine he1.injective (Fin.ext ?_)
      change (he1 (he1.symm (cycleGraphShiftIso (m' ⟨0, Nat.zero_lt_one⟩) (-u0Fin)
        (he1 (eU u₀))))).val = _
      rw [RelIso.apply_symm_apply, cycleGraphShiftIso_apply]
      change (u0Fin + -u0Fin).val = 0
      rw [add_neg_cancel, Fin.val_zero]
    · have hnotcut0 : ∀ x : U, ¬G₀.IsCutVertex x := fun x hx ↦
        Fin.elim0 ((cutAlongPathEquiv φ₀ hfin0).symm ⟨x, hx⟩)
      have hconn0 : G₀.Connected := by
        have hc := (isUniformCactus_cycleGraph (hm' ⟨0, Nat.zero_lt_one⟩)).2.1
        have he1_eq : variableCyclicSnake 1 m' d' = cycleGraph (m' ⟨0, Nat.zero_lt_one⟩) :=
          variableCyclicSnake_one m' d'
        exact eU.symm.connected_iff.mp (he1_eq ▸ hc)
      have hB0_eq : (blockAlongPath φ₀ hfin0 ⟨0, Nat.zero_lt_one⟩ : Set U) = Set.univ :=
        (isBlock_iff_eq_univ_of_forall_not_isCutVertex hconn0 hnotcut0).mp
          (blockAlongPath φ₀ hfin0 _).2
      rw [hB0_eq, variableSnakeFirstBlock_def]
      ext y
      let y' : Fin (m' ⟨0, Nat.zero_lt_one⟩) := y
      exact ⟨fun _ ↦ ⟨y', by rw [variableSnakeBaseEmb_one]⟩,
        fun _ ↦ ⟨eU'.symm y, mem_univ _, RelIso.apply_symm_apply _ _⟩⟩
  | succ r' =>
    have hu_in_last : eU u₀ ∈ variableSnakeLastBlock (r' + 2) m' d' hm' (by omega) :=
      heU_last ▸ mem_image_of_mem _ hu_in
    have hu_ne_cut : eU u₀ ≠ variableSnakeLastCut (r' + 2) m' d' hm' (by omega) := by
      rw [← heU_cLast (by omega)]; intro h
      exact hncut0 (eU.injective h ▸ (cutAlongPath φ₀ hfin0 ⟨r', by omega⟩).2)
    rw [variableSnakeLastBlock_succ] at hu_in_last
    rw [variableSnakeLastCut_succ] at hu_ne_cut
    rcases (mem_attachRightSet_iff _ (eU u₀)).mp hu_in_last with heq | ⟨j, hj⟩
    · exact absurd heq hu_ne_cut
    · obtain ⟨hd_dist, hd_lo, hd_hi⟩ := hd_last r' rfl
      have hdist_m : min (j.val + 1) (m' (Fin.last (r' + 1)) - (j.val + 1)) = dNext := by
        have hd2 : (variableCyclicSnake (r' + 2) m' d').dist
            (variableSnakeLastCut (r' + 2) m' d' hm' (by omega))
            (Sum.inr j : VariableSnakeCarrier (r' + 2) m') = dNext := by
          have hd0 := (eU.dist_eq (cutAlongPath φ₀ hfin0 ⟨r', by omega⟩ : U) u₀).trans hd_dist
          rw [show (⟨r', by omega⟩ : Fin (r' + 1)) = ⟨r' + 1 - 1, by omega⟩ from Fin.ext (by simp),
            heU_cLast (by omega), hj] at hd0
          exact hd0
        let eS' := variableCyclicSnakeSuccIso r' m' d' (fun t ↦ hm' t.castSucc)
        have hd2' : (variableCyclicSnake (r' + 2) m' d').dist
            (Sum.inl (variableSnakeAttachVertex (r' + 1) (fun t ↦ m' t.castSucc)
              (if _ : 1 ≤ r' then d' ⟨r' - 1, by omega⟩ else 1) (fun t ↦ hm' t.castSucc)
              (by omega)))
            (Sum.inr j) = dNext := by
          simpa only [variableSnakeLastCut_succ] using hd2
        have hd3 := (eS'.symm.dist_eq
          (Sum.inl (variableSnakeAttachVertex (r' + 1) (fun t ↦ m' t.castSucc)
            (if _ : 1 ≤ r' then d' ⟨r' - 1, by omega⟩ else 1) (fun t ↦ hm' t.castSucc)
            (by omega)))
          (Sum.inr j)).symm
        dsimp only [eS'] at hd3
        rw [variableCyclicSnakeSuccIso_symm_apply, variableCyclicSnakeSuccIso_symm_apply, hd2',
          dist_attachCycle_inl_inr _ _ (hm' (Fin.last (r' + 1)))] at hd3
        dsimp only [m'] at hd3 ⊢; exact hd3
      have hM_last : 3 ≤ m' (Fin.last (r' + 1)) := hm' (Fin.last (r' + 1))
      have hdNext_bds : 1 ≤ dNext ∧ dNext ≤ m' (Fin.last (r' + 1)) / 2 := by
        have hidx : (⟨r' + 1, by omega⟩ : Fin (r' + 3)) = (Fin.last (r' + 1)).castSucc :=
          Fin.ext (by simp)
        rw [hidx] at hd_hi
        simpa [dNext, m'] using And.intro hd_lo hd_hi
      have hmin_eq : min (max dNext 1) (m' (Fin.last (r' + 1)) - 1) = dNext := by omega
      by_cases hj1 : j.val + 1 = dNext
      · refine ⟨eU, ?_, heU_first, fun _ ↦ heU_c0 (by omega)⟩
        rw [hj, variableSnakeAttachVertex_succ]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      · have hj2 : m' (Fin.last (r' + 1)) - (j.val + 1) = dNext := by omega
        let eS' := variableCyclicSnakeSuccIso r' m' d' (fun t ↦ hm' t.castSucc)
        let sw : variableCyclicSnake (r' + 2) m' d' ≃g
            variableCyclicSnake (r' + 2) m' d' :=
          (eS'.trans (attachCycleSwapIso _ _ _)).trans eS'.symm
        have hsw_inl : ∀ x, sw (Sum.inl x) = Sum.inl x := fun x ↦ by
          have h1 : eS' (Sum.inl x : VariableSnakeCarrier (r' + 2) m') = Sum.inl x :=
            variableCyclicSnakeSuccIso_apply r' m' d' (fun t ↦ hm' t.castSucc) (Sum.inl x)
          have h2 := attachCycleSwapIso_apply_inl
            (variableCyclicSnake (r' + 1) (fun t ↦ m' t.castSucc) (fun i ↦ d' ⟨i.val, by omega⟩))
            (variableSnakeAttachVertex (r' + 1) (fun t ↦ m' t.castSucc)
              (if _ : 1 ≤ r' then d' ⟨r' - 1, by omega⟩ else 1) (fun t ↦ hm' t.castSucc)
              (by omega))
            (m' (Fin.last (r' + 1))) x
          have h3 : eS'.symm (Sum.inl x) = (Sum.inl x : VariableSnakeCarrier (r' + 2) m') :=
            variableCyclicSnakeSuccIso_symm_apply r' m' d' (fun t ↦ hm' t.castSucc) (Sum.inl x)
          change eS'.symm ((attachCycleSwapIso _ _ _)
            (eS' (Sum.inl x : VariableSnakeCarrier (r' + 2) m'))) = _
          rw [h1, h2, h3]
        have hsw_inr : ∀ i, sw (Sum.inr i) = Sum.inr i.rev := fun i ↦ by
          have h1 : eS' (Sum.inr i : VariableSnakeCarrier (r' + 2) m') = Sum.inr i :=
            variableCyclicSnakeSuccIso_apply r' m' d' (fun t ↦ hm' t.castSucc) (Sum.inr i)
          have h2 := attachCycleSwapIso_apply_inr
            (variableCyclicSnake (r' + 1) (fun t ↦ m' t.castSucc) (fun i ↦ d' ⟨i.val, by omega⟩))
            (variableSnakeAttachVertex (r' + 1) (fun t ↦ m' t.castSucc)
              (if _ : 1 ≤ r' then d' ⟨r' - 1, by omega⟩ else 1) (fun t ↦ hm' t.castSucc)
              (by omega))
            (m' (Fin.last (r' + 1))) i
          have h3 : eS'.symm (Sum.inr i.rev) =
              (Sum.inr i.rev : VariableSnakeCarrier (r' + 2) m') :=
            variableCyclicSnakeSuccIso_symm_apply r' m' d' (fun t ↦ hm' t.castSucc) (Sum.inr i.rev)
          change eS'.symm ((attachCycleSwapIso _ _ _)
            (eS' (Sum.inr i : VariableSnakeCarrier (r' + 2) m'))) = _
          rw [h1, h2, h3]
        refine ⟨eU.trans sw, ?_, ?_, fun _ ↦ ?_⟩
        · rw [RelIso.trans_apply, hj, hsw_inr, variableSnakeAttachVertex_succ]
          exact congrArg Sum.inr (Fin.ext (by simp; omega))
        · have himg_sw : (eU.trans sw) '' (blockAlongPath φ₀ hfin0 ⟨0, by omega⟩ : Set U) =
              sw '' (eU '' (blockAlongPath φ₀ hfin0 ⟨0, by omega⟩ : Set U)) := by
            ext z; simp only [mem_image, RelIso.trans_apply]
            exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨eU y, ⟨y, hy, rfl⟩, rfl⟩,
              by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩⟩
          rw [himg_sw, heU_first]
          ext z; simp only [mem_image, variableSnakeFirstBlock_def, mem_range]
          exact ⟨by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, by
              rw [variableSnakeBaseEmb_succ_apply, hsw_inl]⟩,
            by rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, by
              rw [variableSnakeBaseEmb_succ_apply, hsw_inl]⟩⟩
        · rw [RelIso.trans_apply, heU_c0 (by omega), variableSnakeBaseEmb_succ_apply, hsw_inl]

private lemma variableSnakeAttachVertex_one_eq_baseEmb {r : ℕ} (hr : r = 0)
    (m : Fin (r + 1) → ℕ) (d : Fin (r + 1 - 2) → ℕ) (dNext : ℕ) (hm : ∀ t, 3 ≤ m t) :
    variableSnakeAttachVertex (r + 1) m dNext hm (by omega) =
      variableSnakeBaseEmb (r + 1) m d hm (by omega) ⟨0, lt_of_lt_of_le (by omega) (hm _)⟩ := by
  subst hr; rw [variableSnakeAttachVertex_one, variableSnakeBaseEmb_one]

private lemma nonempty_iso_variableCyclicSnake_aux :
    ∀ (k : ℕ) (hk : 1 ≤ k) {V : Type*} {G : SimpleGraph V} {m : Fin k → ℕ}
      {d : Fin (k - 2) → ℕ}, G.Connected → (hm : ∀ t, 3 ≤ m t) →
      (hB : ∀ B, G.IsBlock B → ∃ n ≥ 3, Nonempty (G.induce B ≃g cycleGraph n)) →
      (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph) →
      (∀ (t : Fin k) (B : G.BlockVertex),
        φ ⟨2 * t.val, by omega⟩ = .inl B → Nonempty (G.induce (B : Set V) ≃g cycleGraph (m t))) →
      (∀ (i : Fin (k - 2)) (c₁ c₂ : G.CutVertex),
        φ ⟨2 * i.val + 1, by omega⟩ = .inr c₁ →
          φ ⟨2 * (i.val + 1) + 1, by omega⟩ = .inr c₂ → G.dist c₁.1 c₂.1 = d i) →
      let hfin := isBlock_finite_of_iso_cycleGraph hB
      ∃ e : G ≃g variableCyclicSnake k m d,
        e '' (blockAlongPath φ hfin ⟨0, hk⟩ : Set V) = variableSnakeFirstBlock k m d hm hk ∧
        e '' (blockAlongPath φ hfin ⟨k - 1, by omega⟩ : Set V) =
          variableSnakeLastBlock k m d hm hk ∧
        (∀ hk2 : 2 ≤ k, e (cutAlongPath φ hfin ⟨0, by omega⟩ : V) =
          variableSnakeBaseEmb k m d hm hk ⟨0, by have := hm ⟨0, hk⟩; omega⟩) ∧
        (∀ hk2 : 2 ≤ k, e (cutAlongPath φ hfin ⟨k - 2, by omega⟩ : V) =
          variableSnakeLastCut k m d hm hk2)
  | 0, hk, _, _, _, _, _, _, _, _, _, _ => absurd hk (by omega)
  | 1, _, V, G, m, d, hconn, hm, hB, φ, hφB, _ => by
    dsimp only
    let hfin := isBlock_finite_of_iso_cycleGraph hB
    have hnotcut : ∀ v : V, ¬G.IsCutVertex v := fun v hv ↦ by
      have : Finite V := finite_of_blockCutGraph_iso_pathGraph ⟨φ⟩ hB
      exact Fin.elim0 ((cutAlongPathEquiv φ hfin).symm ⟨v, hv⟩)
    have huniv : (blockAlongPath φ hfin ⟨0, Nat.zero_lt_one⟩ : Set V) = Set.univ :=
      (isBlock_iff_eq_univ_of_forall_not_isCutVertex hconn hnotcut).mp (blockAlongPath φ hfin _).2
    obtain ⟨ψ⟩ := hφB ⟨0, Nat.zero_lt_one⟩ _ (blockAlongPath_spec φ hfin ⟨0, Nat.zero_lt_one⟩)
    have hψ' : G.induce Set.univ ≃g cycleGraph (m ⟨0, Nat.zero_lt_one⟩) := huniv ▸ ψ
    have he1 : cycleGraph (m ⟨0, Nat.zero_lt_one⟩) ≃g variableCyclicSnake 1 m d :=
      ⟨Equiv.refl _, fun {a b} ↦ by rw [variableCyclicSnake_one]; exact Iff.rfl⟩
    let e := (G.induceUnivIso.symm.trans hψ').trans he1
    have himg_univ : e '' Set.univ = Set.univ := by
      ext y; exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨e.symm y, mem_univ _, RelIso.apply_symm_apply _ _⟩⟩
    refine ⟨e, ?_, ?_, fun hk2 ↦ absurd hk2 (by omega), fun hk2 ↦ absurd hk2 (by omega)⟩
    · rw [huniv, himg_univ, variableSnakeFirstBlock_def]; ext x
      let x' : Fin (m ⟨0, Nat.zero_lt_one⟩) := x
      exact ⟨fun _ ↦ ⟨x', by rw [variableSnakeBaseEmb_one]⟩, fun _ ↦ mem_univ _⟩
    · rw [huniv, himg_univ, variableSnakeLastBlock_one]
  | r + 2, hk, V, G, m, d, hconn, hm, hB, φ, hφB, hφd => by
    dsimp only
    let hfin := isBlock_finite_of_iso_cycleGraph hB
    have : Finite V := finite_of_blockCutGraph_iso_pathGraph ⟨φ⟩ hB
    let m' : Fin (r + 1) → ℕ := fun t ↦ m t.castSucc
    let d' : Fin (r + 1 - 2) → ℕ := fun i ↦ d ⟨i.val, by omega⟩
    let dNext : ℕ := if _ : 1 ≤ r then d ⟨r - 1, by omega⟩ else 1
    have hm' : ∀ t, 3 ≤ m' t := fun t ↦ hm t.castSucc
    let B_t : Fin (r + 2) → Set V := fun t ↦ (blockAlongPath φ hfin t : Set V)
    let U : Set V := ⋃ t : Fin (r + 1), B_t t.castSucc
    let R : Set V := B_t (Fin.last (r + 1))
    let v₀ : V := (cutAlongPath φ hfin ⟨r, by omega⟩ : V)
    obtain ⟨hv₀U, hv₀R, hcov, hinter, hedges⟩ := blockCutPath_cover_inter_edges φ hfin
    let M := m (Fin.last (r + 1)); have hM : 3 ≤ M := hm (Fin.last (r + 1))
    obtain ⟨ψ₀⟩ := hφB (Fin.last (r + 1)) _ (blockAlongPath_spec φ hfin _)
    let p0 : Fin M := ψ₀ ⟨v₀, hv₀R⟩
    let ψ : G.induce R ≃g cycleGraph M := ψ₀.trans (cycleGraphShiftIso M (-p0))
    have hψ0 : ψ ⟨v₀, hv₀R⟩ = ⟨0, by omega⟩ := by
      have : NeZero M := ⟨by omega⟩
      dsimp [ψ]; rw [cycleGraphShiftIso_apply]; change p0 + -p0 = ⟨0, by omega⟩
      simp [add_neg_cancel]
    let eDecomp : attachCycle (G.induce U) ⟨v₀, hv₀U⟩ M ≃g G :=
      attachCycleDecompIso hv₀U hv₀R hcov hinter hedges hM ψ hψ0
    let G₀ := G.induce U; let u₀ : ↥U := ⟨v₀, hv₀U⟩
    have hntU : Nontrivial ↥U := nontrivial_left_of_blockCutPath hm φ hfin hφB
    have hconn0 : G₀.Connected := by
      have hconnA : (attachCycle G₀ u₀ M).Connected := eDecomp.symm.connected_iff.mp hconn
      rw [attachCycle_def] at hconnA; exact (connected_attachGraph_iff.mp hconnA).1
    let φ₁ : pathGraph (2 * (r + 2) - 1) ≃g (attachCycle G₀ u₀ M).blockCutGraph :=
      φ.trans eDecomp.symm.blockCutGraphIso
    have hDecompR_symm : eDecomp.symm '' R = attachRightSet u₀ (Fin (M - 1)) := by
      have himg : eDecomp '' attachRightSet u₀ (Fin (M - 1)) = R :=
        attachCycleDecompIso_image_right hv₀U hv₀R hcov hinter hedges hM ψ hψ0
      ext z; constructor
      · rintro ⟨y, hyR, rfl⟩; rw [← himg] at hyR; obtain ⟨a, ha, ha_eq⟩ := hyR
        simpa [← ha_eq, RelIso.symm_apply_apply] using ha
      · intro hz; exact ⟨eDecomp z, himg ▸ mem_image_of_mem _ hz, RelIso.symm_apply_apply _ _⟩
    have hDecompU_symm : eDecomp.symm v₀ = Sum.inl u₀ :=
      eDecomp.symm_apply_eq.mpr
        (attachCycleDecompIso_inl hv₀U hv₀R hcov hinter hedges hM ψ hψ0 u₀).symm
    have hφ₁_blk : φ₁ ⟨2 * (r + 1), by omega⟩ = .inl (attachCycleNewBlock hconn0 u₀ hM) := by
      have hsp := blockAlongPath_spec φ hfin (Fin.last (r + 1))
      have hidx : (⟨2 * (r + 1), by omega⟩ : Fin (2 * (r + 2) - 1)) =
          ⟨2 * (Fin.last (r + 1)).val, by omega⟩ := Fin.ext (by simp)
      rw [hidx]; simp only [φ₁, RelIso.trans_apply]; rw [hsp, Iso.blockCutGraphIso_apply_inl]
      exact congrArg Sum.inl (Subtype.ext (hDecompR_symm.trans
        (attachCycleNewBlock_coe hconn0 u₀ hM).symm))
    have hφ₁_cut : φ₁ ⟨2 * r + 1, by omega⟩ = .inr (attachCycleNewCut hconn0 u₀ hM) := by
      have hsp := cutAlongPath_spec φ hfin ⟨r, by omega⟩
      simp only [φ₁, RelIso.trans_apply]; rw [hsp, Iso.blockCutGraphIso_apply_inr]
      exact congrArg Sum.inr (Subtype.ext (hDecompU_symm.trans
        (attachCycleNewCut_coe hconn0 u₀ hM).symm))
    have hncut0 : ¬G₀.IsCutVertex u₀ := fun hcu ↦ by
      obtain ⟨D₁, D₂, hD₁, hD₂, hDne, huD₁, huD₂⟩ := hcu.exists_isBlock_ne
      let i₁ := φ₁.symm (liftAttachBlockCut hconn0 u₀ hM (.inl ⟨D₁, hD₁⟩))
      let i₂ := φ₁.symm (liftAttachBlockCut hconn0 u₀ hM (.inl ⟨D₂, hD₂⟩))
      have hi1_adj : (pathGraph (2 * (r + 2) - 1)).Adj i₁ ⟨2 * r + 1, by omega⟩ := by
        rw [← φ₁.map_adj_iff, RelIso.apply_symm_apply, hφ₁_cut]
        simpa [blockCutGraph_adj_block_cutVertex] using huD₁
      have hi2_adj : (pathGraph (2 * (r + 2) - 1)).Adj i₂ ⟨2 * r + 1, by omega⟩ := by
        rw [← φ₁.map_adj_iff, RelIso.apply_symm_apply, hφ₁_cut]
        simpa [blockCutGraph_adj_block_cutVertex] using huD₂
      have hne1 : i₁ ≠ ⟨2 * (r + 1), by omega⟩ := fun h ↦
        liftAttachBlockCut_ne_newBlock hconn0 u₀ hM _
          ((RelIso.apply_symm_apply φ₁ _).symm.trans ((congrArg φ₁ h).trans hφ₁_blk))
      have hne2 : i₂ ≠ ⟨2 * (r + 1), by omega⟩ := fun h ↦
        liftAttachBlockCut_ne_newBlock hconn0 u₀ hM _
          ((RelIso.apply_symm_apply φ₁ _).symm.trans ((congrArg φ₁ h).trans hφ₁_blk))
      rw [pathGraph_adj] at hi1_adj hi2_adj; dsimp at hi1_adj hi2_adj
      have heq12 : i₁ = i₂ := Fin.ext (by
        have h1 : i₁.val ≠ 2 * (r + 1) := fun h ↦ hne1 (Fin.ext h)
        have h2 : i₂.val ≠ 2 * (r + 1) := fun h ↦ hne2 (Fin.ext h)
        omega)
      have h12 := congrArg φ₁ heq12
      simp only [i₁, i₂, RelIso.apply_symm_apply, liftAttachBlockCut_inl] at h12
      exact hDne (Set.image_injective.mpr Sum.inl_injective (Subtype.ext_iff.mp (Sum.inl.inj h12)))
    have hB_lift_eq : ∀ s : Fin (r + 1), ∃ Ds : G₀.BlockVertex,
        φ₁ ⟨2 * s.val, by omega⟩ = liftAttachBlockCut hconn0 u₀ hM (.inl Ds) ∧
        Subtype.val '' (Ds : Set ↥U) = B_t s.castSucc := fun s ↦ by
      have hsp1 : φ₁ ⟨2 * s.val, by omega⟩ =
          .inl ⟨eDecomp.symm '' B_t s.castSucc,
            (eDecomp.symm.isBlock_image_iff).mpr (blockAlongPath φ hfin s.castSucc).2⟩ := by
        have hsp0 := blockAlongPath_spec φ hfin s.castSucc
        simp only [Fin.val_castSucc] at hsp0
        simp only [φ₁, RelIso.trans_apply]; rw [hsp0, Iso.blockCutGraphIso_apply_inl]
      rcases hC : φ₁ ⟨2 * s.val, by omega⟩ with C | a
      · have hCne : C.1 ≠ attachRightSet u₀ (Fin (M - 1)) := fun hCeq ↦ by
          have hEq : φ₁ ⟨2 * s.val, by omega⟩ = .inl (attachCycleNewBlock hconn0 u₀ hM) :=
            hC.trans (congrArg Sum.inl (Subtype.ext (hCeq.trans
              (attachCycleNewBlock_coe hconn0 u₀ hM).symm)))
          have hidx := congrArg Fin.val (φ₁.injective (hEq.trans hφ₁_blk.symm))
          dsimp at hidx; have := s.isLt; omega
        obtain ⟨Ds, hDs, hCDs⟩ := ((isBlock_attachCycle_iff hconn0 u₀ hM).mp C.2).resolve_left hCne
        refine ⟨⟨Ds, hDs⟩, ?_, ?_⟩
        · rw [liftAttachBlockCut_inl]; exact congrArg Sum.inl (Subtype.ext hCDs)
        · have hCD' : Sum.inl '' Ds = eDecomp.symm '' B_t s.castSucc :=
            hCDs.symm.trans (Subtype.ext_iff.mp (Sum.inl.inj (hC.symm.trans hsp1)))
          have himg := congrArg (Set.image eDecomp) hCD'
          rw [Set.image_image, Set.image_image] at himg
          have hL : (fun x : ↥U ↦ eDecomp (Sum.inl x)) = Subtype.val :=
            funext (attachCycleDecompIso_inl hv₀U hv₀R hcov hinter hedges hM ψ hψ0)
          have hR : (fun x : V ↦ eDecomp (eDecomp.symm x)) = id :=
            funext (RelIso.apply_symm_apply _)
          simpa [hL, hR] using himg
      · exact nomatch hC.symm.trans hsp1
    obtain ⟨B_last0, hlast_lift, hlast_sub⟩ := hB_lift_eq (Fin.last r)
    have huB_last0 : u₀ ∈ (B_last0 : Set ↥U) := by
      have hv_in : v₀ ∈ B_t (Fin.last r).castSucc :=
        (mem_blockAlongPath_cutAlongPath_iff φ hfin _ _).mpr (Or.inl rfl)
      rw [← hlast_sub] at hv_in; obtain ⟨x, hx, hxv⟩ := hv_in
      exact (Subtype.ext hxv : x = u₀) ▸ hx
    have hN_eq : 2 * (r + 2) - 1 = (2 * (r + 1) - 1) + 2 := by omega
    let φ₁' : pathGraph ((2 * (r + 1) - 1) + 2) ≃g (attachCycle G₀ u₀ M).blockCutGraph :=
      (pathGraphCongr hN_eq.symm).trans φ₁
    have hcut' : φ₁' ⟨2 * (r + 1) - 1, by omega⟩ = .inr (attachCycleNewCut hconn0 u₀ hM) := by
      have hc : pathGraphCongr hN_eq.symm ⟨2 * (r + 1) - 1, by omega⟩ = ⟨2 * r + 1, by omega⟩ := by
        ext; rw [pathGraphCongr_apply]; dsimp; omega
      change φ₁ (pathGraphCongr hN_eq.symm ⟨2 * (r + 1) - 1, by omega⟩) = _; rw [hc, hφ₁_cut]
    have hblk' : φ₁' ⟨(2 * (r + 1) - 1) + 1, by omega⟩ =
        .inl (attachCycleNewBlock hconn0 u₀ hM) := by
      have hc : pathGraphCongr hN_eq.symm ⟨(2 * (r + 1) - 1) + 1, by omega⟩ =
          ⟨2 * (r + 1), by omega⟩ := by
        ext; rw [pathGraphCongr_apply]; dsimp; omega
      change φ₁ (pathGraphCongr hN_eq.symm ⟨(2 * (r + 1) - 1) + 1, by omega⟩) = _; rw [hc, hφ₁_blk]
    let φ₀ : pathGraph (2 * (r + 1) - 1) ≃g G₀.blockCutGraph :=
      attachCycleBlockCutRestrict hconn0 hncut0 B_last0 huB_last0 hM φ₁' hcut' hblk'
    have hφ₀_lt : ∀ j : Fin (2 * (r + 1) - 1),
        liftAttachBlockCut hconn0 u₀ hM (φ₀ j) = φ₁ ⟨j.val, by omega⟩ := fun j ↦ by
      have hsp := attachCycleBlockCutRestrict_spec hconn0 hncut0 B_last0 huB_last0 hM φ₁'
        hcut' hblk' j
      have hc : pathGraphCongr hN_eq.symm ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := by
        ext; rw [pathGraphCongr_apply]; simp
      change _ = φ₁ (pathGraphCongr hN_eq.symm ⟨j.val, by omega⟩) at hsp; rwa [hc] at hsp
    have hB0 : ∀ B, G₀.IsBlock B → ∃ n ≥ 3, Nonempty (G₀.induce B ≃g cycleGraph n) := fun D hD ↦ by
      have hC := (isBlock_attachCycle_iff hconn0 u₀ hM).mpr (Or.inr ⟨D, hD, rfl⟩)
      obtain ⟨n, hn, ⟨ψD⟩⟩ := hB _ ((eDecomp.isBlock_image_iff).mpr hC)
      exact ⟨n, hn, ⟨(attachCycleInlInduceIso G₀ u₀ M D).trans
        ((eDecomp.induce eDecomp.injective.injOn.bijOn_image).trans ψD)⟩⟩
    have hfin0 := isBlock_finite_of_iso_cycleGraph hB0
    have hφ₀_blk_eq : ∀ t : Fin (r + 1),
        Subtype.val '' (blockAlongPath φ₀ hfin0 t : Set ↥U) = B_t t.castSucc := fun t ↦ by
      obtain ⟨Dt, hDt, hDt_sub⟩ := hB_lift_eq t
      have h1 := hφ₀_lt ⟨2 * t.val, by omega⟩
      dsimp at h1; rw [blockAlongPath_spec φ₀ hfin0 t, hDt] at h1
      obtain rfl := Sum.inl.inj (liftAttachBlockCut_injective hconn0 u₀ hM h1)
      exact hDt_sub
    have hφB0 : ∀ (t : Fin (r + 1)) (B : G₀.BlockVertex),
        φ₀ ⟨2 * t.val, by omega⟩ = .inl B →
          Nonempty (G₀.induce (B : Set ↥U) ≃g cycleGraph (m' t)) := fun t B hBt ↦ by
      obtain rfl := Sum.inl.inj (hBt.symm.trans (blockAlongPath_spec φ₀ hfin0 t))
      obtain ⟨ψt⟩ := hφB t.castSucc _ (blockAlongPath_spec φ hfin t.castSucc)
      have himg : eDecomp '' (Sum.inl '' (blockAlongPath φ₀ hfin0 t : Set ↥U)) =
          B_t t.castSucc := by
        rw [Set.image_image]
        simpa [eDecomp, attachCycleDecompIso_inl] using hφ₀_blk_eq t
      exact ⟨(attachCycleInlInduceIso G₀ u₀ M _).trans
        ((himg ▸ eDecomp.induce eDecomp.injective.injOn.bijOn_image).trans ψt)⟩
    have hcut_eq : ∀ i : Fin r,
        ((cutAlongPath φ₀ hfin0 i : ↥U) : V) = (cutAlongPath φ hfin ⟨i.val, by omega⟩ : V) :=
      fun i ↦ by
        have h1 := hφ₀_lt ⟨2 * i.val + 1, by omega⟩
        dsimp at h1; rw [cutAlongPath_spec φ₀ hfin0 i, liftAttachBlockCut_inr] at h1
        have hsp := cutAlongPath_spec φ hfin ⟨i.val, by omega⟩
        have hsp1 : φ₁ ⟨2 * i.val + 1, by omega⟩ = .inr ⟨eDecomp.symm _,
            (eDecomp.symm.isCutVertex_iff).mpr (cutAlongPath φ hfin ⟨i.val, by omega⟩).2⟩ := by
          simp only [φ₁, RelIso.trans_apply, hsp, Iso.blockCutGraphIso_apply_inr]
        have hval := congrArg eDecomp (Subtype.ext_iff.mp (Sum.inr.inj (h1.trans hsp1)))
        simpa [eDecomp, RelIso.apply_symm_apply] using hval
    have hdist_G₀ : ∀ x y : ↥U, G₀.dist x y = G.dist x.1 y.1 := fun x y ↦ by
      rw [← dist_attachCycle_inl_inl hconn0 u₀ hM x y, ← eDecomp.dist_eq (Sum.inl x) (Sum.inl y)]
      simp [eDecomp, attachCycleDecompIso_inl]
    have hφd0 : ∀ (i : Fin (r + 1 - 2)) (c₁ c₂ : G₀.CutVertex),
        φ₀ ⟨2 * i.val + 1, by omega⟩ = .inr c₁ →
          φ₀ ⟨2 * (i.val + 1) + 1, by omega⟩ = .inr c₂ → G₀.dist c₁.1 c₂.1 = d' i := by
      intro i c₁ c₂ hc₁ hc₂
      obtain rfl := Sum.inr.inj (hc₁.symm.trans (cutAlongPath_spec φ₀ hfin0 ⟨i.val, by omega⟩))
      obtain rfl := Sum.inr.inj (hc₂.symm.trans (cutAlongPath_spec φ₀ hfin0 ⟨i.val + 1, by omega⟩))
      rw [hdist_G₀, hcut_eq ⟨i.val, by omega⟩, hcut_eq ⟨i.val + 1, by omega⟩]
      exact hφd ⟨i.val, by omega⟩ _ _ (cutAlongPath_spec φ hfin ⟨i.val, by omega⟩)
        (cutAlongPath_spec φ hfin ⟨i.val + 1, by omega⟩)
    obtain ⟨eU, heU_first, heU_last, heU_c0, heU_cLast⟩ :=
      nonempty_iso_variableCyclicSnake_aux (r + 1) (by omega) hconn0 hm' hB0 φ₀ hφB0 hφd0
    have hu_in_phi0 : u₀ ∈ (blockAlongPath φ₀ hfin0 ⟨r, by omega⟩ : Set ↥U) := by
      have hbl := hφ₀_lt ⟨2 * (Fin.last r).val, by omega⟩
      rw [blockAlongPath_spec φ₀ hfin0 (Fin.last r)] at hbl
      have hbl' := hbl.trans ((congrArg φ₁ (Fin.ext rfl)).trans hlast_lift)
      exact (show (⟨r, by omega⟩ : Fin (r + 1)) = Fin.last r from Fin.ext rfl) ▸
        Sum.inl.inj (liftAttachBlockCut_injective hconn0 u₀ hM hbl') ▸ huB_last0
    have hd_last : ∀ r' (_hr : r = r' + 1),
        G₀.dist (cutAlongPath φ₀ hfin0 ⟨r', by omega⟩ : ↥U) u₀ = d ⟨r', by omega⟩ ∧
        1 ≤ d ⟨r', by omega⟩ ∧ d ⟨r', by omega⟩ ≤ m ⟨r' + 1, by omega⟩ / 2 := by
      rintro r' rfl
      have h1 : G₀.dist (cutAlongPath φ₀ hfin0 ⟨r', by omega⟩ : ↥U) u₀ = d ⟨r', by omega⟩ := by
        rw [hdist_G₀, hcut_eq ⟨r', by omega⟩]
        exact hφd ⟨r', by omega⟩ _ _ (cutAlongPath_spec φ hfin ⟨r', by omega⟩)
          (cutAlongPath_spec φ hfin ⟨r' + 1, by omega⟩)
      have hS_full : G.IsVariableCyclicSnakeWithString (r' + 3) m d :=
        isVariableCyclicSnakeWithString_iff.mpr ⟨hconn, by omega, hm, hB, φ, hφB, hφd⟩
      have hbds := hS_full.bounds ⟨r', by omega⟩
      have hidx : (⟨(⟨r', by omega⟩ : Fin (r' + 3 - 2)).val + 1, by omega⟩ : Fin (r' + 3)) =
          ⟨r' + 1, by omega⟩ := Fin.ext (by simp)
      rw [hidx] at hbds
      exact ⟨h1, hbds⟩
    obtain ⟨eU', heU'_u₀, heU'_first, heU'_c0⟩ := step_align_attachVertex G₀ u₀ hncut0 hfin0 hm'
      eU heU_first heU_last heU_c0 heU_cLast hu_in_phi0 hd_last
    let eS := variableCyclicSnakeSuccIso r m d hm'
    let e : G ≃g variableCyclicSnake (r + 2) m d :=
      eDecomp.symm.trans ((attachCycleCongrLeft eU' heU'_u₀ M).trans eS.symm)
    have he_inl : ∀ x : ↥U, e x.1 = Sum.inl (eU' x) := fun x ↦ by
      have hx : eDecomp (Sum.inl x) = x.1 :=
        attachCycleDecompIso_inl hv₀U hv₀R hcov hinter hedges hM ψ hψ0 x
      rw [← hx]
      simp [e, eS, attachCycleCongrLeft_apply_inl]; rfl
    refine ⟨e, ?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have hB0_U : (blockAlongPath φ hfin ⟨0, hk⟩ : Set V) =
          Subtype.val '' (blockAlongPath φ₀ hfin0 ⟨0, by omega⟩ : Set ↥U) :=
        (hφ₀_blk_eq ⟨0, by omega⟩).symm
      rw [hB0_U, Set.image_image, variableSnakeFirstBlock_def]
      ext z; simp only [mem_image, mem_range]; constructor
      · rintro ⟨x, hx, rfl⟩
        rw [he_inl]
        have hxF : eU' x ∈ variableSnakeFirstBlock (r + 1) m' d' hm' (by omega) :=
          heU'_first ▸ mem_image_of_mem _ hx
        rw [variableSnakeFirstBlock_def, mem_range] at hxF
        obtain ⟨a, ha⟩ := hxF
        exact ⟨a, by rw [variableSnakeBaseEmb_succ_apply, ha]⟩
      · rintro ⟨a, rfl⟩
        have haF : variableSnakeBaseEmb (r + 1) m' d' hm' (by omega) a ∈
            eU' '' (blockAlongPath φ₀ hfin0 ⟨0, by omega⟩ : Set ↥U) := by
          rw [heU'_first, variableSnakeFirstBlock_def, mem_range]; exact ⟨a, rfl⟩
        obtain ⟨x, hx, hxe⟩ := haF
        exact ⟨x, hx, by rw [he_inl, hxe, variableSnakeBaseEmb_succ_apply]⟩
    · have himg : eDecomp '' attachRightSet u₀ (Fin (M - 1)) = R :=
        attachCycleDecompIso_image_right hv₀U hv₀R hcov hinter hedges hM ψ hψ0
      have hR_eq : (blockAlongPath φ hfin ⟨r + 2 - 1, by omega⟩ : Set V) = R := rfl
      rw [hR_eq, ← himg, Set.image_image, variableSnakeLastBlock_succ]
      have he_inr : ∀ i : Fin (M - 1), e (eDecomp (Sum.inr i)) = Sum.inr i := fun i ↦ by
        simp [e, eS, attachCycleCongrLeft_apply_inr]; rfl
      have he_u0 : e (eDecomp (Sum.inl u₀)) = Sum.inl (eU' u₀) := by
        simp [e, eS, attachCycleCongrLeft_apply_inl]; rfl
      ext z
      let z' : VariableSnakeCarrier (r + 1) m' ⊕ Fin (M - 1) := z
      change (∃ a ∈ attachRightSet u₀ (Fin (M - 1)),
          (e (eDecomp a) : VariableSnakeCarrier (r + 1) m' ⊕ Fin (M - 1)) = z') ↔
        z' ∈ attachRightSet (variableSnakeAttachVertex (r + 1) m' dNext hm' (by omega))
          (Fin (M - 1))
      rw [mem_attachRightSet_iff]; constructor
      · rintro ⟨a, ha, ha_eq⟩
        rw [mem_attachRightSet_iff] at ha
        rcases ha with rfl | ⟨i, rfl⟩
        · exact Or.inl (ha_eq.symm.trans (he_u0.trans (congrArg Sum.inl heU'_u₀)))
        · exact Or.inr ⟨i, ha_eq.symm.trans (he_inr i)⟩
      · intro hz
        rcases hz with rfl | ⟨i, rfl⟩
        · exact ⟨Sum.inl u₀, (mem_attachRightSet_inl u₀ u₀).mpr rfl,
            he_u0.trans (congrArg Sum.inl heU'_u₀)⟩
        · exact ⟨Sum.inr i, mem_attachRightSet_inr u₀ i, he_inr i⟩
    · rw [variableSnakeBaseEmb_succ_apply]
      by_cases hr0 : r = 0
      · have hc0_eq : (cutAlongPath φ hfin ⟨0, by omega⟩ : V) = u₀.1 :=
          congrArg (fun idx : Fin (r + 1) ↦ (cutAlongPath φ hfin idx : V)) (Fin.ext hr0.symm)
        rw [hc0_eq, he_inl, heU'_u₀]
        exact congrArg Sum.inl (variableSnakeAttachVertex_one_eq_baseEmb hr0 m' d' dNext hm')
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hc0_eq : (cutAlongPath φ hfin ⟨0, by omega⟩ : V) =
            (cutAlongPath φ₀ hfin0 ⟨0, by omega⟩ : ↥U).1 :=
          (hcut_eq ⟨0, hr1⟩).symm
        rw [hc0_eq, he_inl, heU'_c0 (by omega)]
    · change e v₀ = _
      rw [show v₀ = u₀.1 from rfl, he_inl, heU'_u₀, variableSnakeLastCut_succ]

/-! ### 2. Isomorphism Classification and Pointed Reversal Corollaries -/

/-- Classification of variable cyclic snakes with string up to graph isomorphism. -/
theorem IsVariableCyclicSnakeWithString.nonempty_iso_variableCyclicSnake
    {V : Type*} {G : SimpleGraph V} {k : ℕ} {m : Fin k → ℕ} {d : Fin (k - 2) → ℕ}
    (h : G.IsVariableCyclicSnakeWithString k m d) :
    Nonempty (G ≃g variableCyclicSnake k m d) :=
  let ⟨hconn, hk, hm, hB, φ, hφB, hφd⟩ := isVariableCyclicSnakeWithString_iff.mp h
  let ⟨e, _⟩ := nonempty_iso_variableCyclicSnake_aux k hk hconn hm hB φ hφB hφd
  ⟨e⟩

/-- Classification of uniform `(k, n)`-cyclic snakes with string `d` up to graph isomorphism. -/
theorem IsCyclicSnakeWithString.nonempty_iso_cyclicSnake
    {V : Type*} {G : SimpleGraph V} {k n : ℕ} {d : Fin (k - 2) → ℕ}
    (h : G.IsCyclicSnakeWithString k n d) :
    Nonempty (G ≃g cyclicSnake k n d) :=
  let ⟨e⟩ := (isCyclicSnakeWithString_iff_variable.mp h).nonempty_iso_variableCyclicSnake
  ⟨e.trans (cyclicSnakeIsoVariable k n d).symm⟩

/-- Given a `(k, n)`-cyclic snake `G` and any end-block `B₀` containing at most one cut vertex
of `G`, there exists a block-cut path isomorphism `φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph`
whose initial block at `0` is `B₀`. -/
theorem IsCyclicSnake.exists_blockCutGraphIso_firstBlock
    {V : Type*} {G : SimpleGraph V} {k n : ℕ} {B₀ : Set V}
    (hG : G.IsCyclicSnake k n) (hB₀ : G.IsBlock B₀)
    (hend : (B₀ ∩ {w : V | G.IsCutVertex w}).ncard ≤ 1) :
    ∃ φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph,
      φ ⟨0, by have := hG.one_le; omega⟩ = .inl ⟨B₀, hB₀⟩ := by
  obtain ⟨-, hk, hn, ⟨φ⟩, hB⟩ := isCyclicSnake_iff.mp hG
  have hfin := isBlock_finite_of_iso_cycleGraph fun B hBb ↦ ⟨n, hn, hB B hBb⟩
  have : Finite V := finite_of_blockCutGraph_iso_pathGraph ⟨φ⟩ fun B hBb ↦ ⟨n, hn, hB B hBb⟩
  let t := (blockAlongPathEquiv φ hfin).symm ⟨B₀, hB₀⟩
  have ht : blockAlongPath φ hfin t = ⟨B₀, hB₀⟩ :=
    (blockAlongPathEquiv_apply φ hfin t).symm.trans
      ((blockAlongPathEquiv φ hfin).apply_symm_apply ⟨B₀, hB₀⟩)
  by_cases ht0 : t.val = 0
  · refine ⟨φ, ?_⟩
    rw [show (⟨0, by omega⟩ : Fin (2 * k - 1)) = ⟨2 * t.val, by omega⟩ from Fin.ext (by simp [ht0]),
      blockAlongPath_spec φ hfin t, ht]
  · by_cases htl : t.val = k - 1
    · refine ⟨(pathGraphRevIso (2 * k - 1)).trans φ, ?_⟩
      rw [show (⟨0, by omega⟩ : Fin (2 * k - 1)) = ⟨2 * (⟨0, hk⟩ : Fin k).val, by omega⟩ from rfl,
        blockAlongPath_spec _ hfin ⟨0, hk⟩, blockAlongPath_pathGraphRevIso]
      have hrev : (⟨0, hk⟩ : Fin k).rev = t := Fin.ext (by dsimp; omega)
      rw [hrev, ht]
    · have hk2 : 2 ≤ k := by have := t.isLt; omega
      let i : Fin (k - 2) := ⟨t.val - 1, by have := t.isLt; omega⟩
      have ht_eq : t = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hpair := blockAlongPath_succ_inter_isCutVertex_eq_pair φ hfin i
      rw [← ht_eq, ht] at hpair
      rw [hpair, Set.ncard_pair (cutAlongPath_coe_ne_succ φ hfin i)] at hend
      omega

private lemma isCyclicSnakeWithString_of_phi
    {V : Type*} {G : SimpleGraph V} {k n : ℕ} (hconn : G.Connected) (hk : 1 ≤ k) (hn : 3 ≤ n)
    (hB : ∀ B, G.IsBlock B → Nonempty (G.induce B ≃g cycleGraph n))
    (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph) :
    let _hfin := isBlock_finite_of_iso_cycleGraph fun B hBb ↦ ⟨n, hn, hB B hBb⟩
    ∃ d : Fin (k - 2) → ℕ, G.IsCyclicSnakeWithString k n d ∧
      ∀ i c₁ c₂, φ ⟨2 * i.val + 1, by omega⟩ = .inr c₁ →
        φ ⟨2 * (i.val + 1) + 1, by omega⟩ = .inr c₂ → G.dist (c₁ : V) (c₂ : V) = d i := by
  let hfin := isBlock_finite_of_iso_cycleGraph fun B hBb ↦ ⟨n, hn, hB B hBb⟩
  refine ⟨fun i ↦ G.dist (cutAlongPath φ hfin ⟨i.val, by omega⟩ : V)
      (cutAlongPath φ hfin ⟨i.val + 1, by omega⟩ : V), ?_, fun i c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  · exact isCyclicSnakeWithString_iff.mpr ⟨hconn, hk, fun _ ↦ hn,
      fun B hBb ↦ ⟨n, hn, hB B hBb⟩, φ, fun _ B _ ↦ hB B.1 B.2, fun i c₁ c₂ hc₁ hc₂ ↦ by
        obtain rfl := Sum.inr.inj (hc₁.symm.trans (cutAlongPath_spec φ hfin ⟨i.val, by omega⟩))
        obtain rfl := Sum.inr.inj (hc₂.symm.trans (cutAlongPath_spec φ hfin ⟨i.val + 1, by omega⟩))
        rfl⟩
  · obtain rfl := Sum.inr.inj (hc₁.symm.trans (cutAlongPath_spec φ hfin ⟨i.val, by omega⟩))
    obtain rfl := Sum.inr.inj (hc₂.symm.trans (cutAlongPath_spec φ hfin ⟨i.val + 1, by omega⟩))
    rfl

/-- Pointed first-block classification for `(k, n)`-cyclic snakes along a chosen block-cut path
orientation `φ`: `G` is isomorphic to `cyclicSnake k n d` via an isomorphism sending `B₀` onto
`cyclicSnakeFirstBlock k n d` (and sending the unique cut vertex of `B₀` to `cyclicSnakeBaseEmb 0`
when `2 ≤ k`). -/
theorem IsCyclicSnake.exists_iso_cyclicSnake_firstBlock_of_phi
    {V : Type*} {G : SimpleGraph V} {k n : ℕ} {B₀ : Set V}
    (hG : G.IsCyclicSnake k n) (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hB₀ : G.IsBlock B₀) (hφ0 : φ ⟨0, by have := hG.one_le; omega⟩ = .inl ⟨B₀, hB₀⟩) :
    ∃ d : Fin (k - 2) → ℕ, (∀ i, 1 ≤ d i ∧ d i ≤ n / 2) ∧
      ∃ e : G ≃g cyclicSnake k n d,
        e '' B₀ = cyclicSnakeFirstBlock k n d hG.three_le hG.one_le ∧
        ∀ (_hk2 : 2 ≤ k) (c : G.CutVertex), (c : V) ∈ B₀ →
          e c.1 = cyclicSnakeBaseEmb k n d hG.three_le hG.one_le
            ⟨0, by have := hG.three_le; omega⟩ := by
  obtain ⟨hconn, hk, hn, -, hB⟩ := isCyclicSnake_iff.mp hG
  have hfin := isBlock_finite_of_iso_cycleGraph fun B hBb ↦ ⟨n, hn, hB B hBb⟩
  obtain ⟨d, hS, hφd⟩ := isCyclicSnakeWithString_of_phi hconn hk hn hB φ
  obtain ⟨e, he_first, -, he_c0, -⟩ := nonempty_iso_variableCyclicSnake_aux k hk hconn
    (fun _ ↦ hn) (fun B hBb ↦ ⟨n, hn, hB B hBb⟩) φ (fun _ B _ ↦ hB B.1 B.2) hφd
  have hφ0' : φ ⟨2 * (⟨0, hk⟩ : Fin k).val, by omega⟩ = .inl ⟨B₀, hB₀⟩ := by
    simpa only [show (⟨2 * (⟨0, hk⟩ : Fin k).val, by omega⟩ : Fin (2 * k - 1)) =
      ⟨0, by omega⟩ from rfl] using hφ0
  have hB0_eq : (blockAlongPath φ hfin ⟨0, hk⟩ : Set V) = B₀ :=
    congrArg Subtype.val (Sum.inl.inj ((blockAlongPath_spec φ hfin ⟨0, hk⟩).symm.trans hφ0'))
  let e' : G ≃g cyclicSnake k n d := e.trans (cyclicSnakeIsoVariable k n d).symm
  refine ⟨d, fun i ↦ IsCyclicSnakeWithString.bounds hS i, e', ?_, fun hk2 c hcB ↦ ?_⟩
  · rw [← hB0_eq, cyclicSnakeFirstBlock_eq_variable, ← he_first]
    ext z; simp [e']
  · have hc_int : (c : V) ∈ (blockAlongPath φ hfin ⟨0, hk⟩ : Set V) ∩ {x | G.IsCutVertex x} :=
      ⟨hB0_eq.symm ▸ hcB, c.2⟩
    rw [blockAlongPath_zero_inter_isCutVertex_eq_singleton hk2, mem_singleton_iff] at hc_int
    rw [hc_int]; simp [e', he_c0 hk2, cyclicSnakeBaseEmb_apply]

/-- Intrinsic pointed end-block classification for `(k, n)`-cyclic snakes: any end-block `B₀`
with `(B₀ ∩ {w | G.IsCutVertex w}).ncard ≤ 1` maps onto `cyclicSnakeFirstBlock k n d` under some
isomorphism `G ≃g cyclicSnake k n d`. -/
theorem IsCyclicSnake.exists_iso_cyclicSnake_firstBlock
    {V : Type*} {G : SimpleGraph V} {k n : ℕ} {B₀ : Set V}
    (hG : G.IsCyclicSnake k n) (hB₀ : G.IsBlock B₀)
    (hend : (B₀ ∩ {w : V | G.IsCutVertex w}).ncard ≤ 1) :
    ∃ d : Fin (k - 2) → ℕ, (∀ i, 1 ≤ d i ∧ d i ≤ n / 2) ∧
      ∃ e : G ≃g cyclicSnake k n d,
        e '' B₀ = cyclicSnakeFirstBlock k n d hG.three_le hG.one_le ∧
        ∀ (_hk2 : 2 ≤ k) (c : G.CutVertex), (c : V) ∈ B₀ →
          e c.1 = cyclicSnakeBaseEmb k n d hG.three_le hG.one_le
            ⟨0, by have := hG.three_le; omega⟩ := by
  obtain ⟨φ, hφ0⟩ := hG.exists_blockCutGraphIso_firstBlock hB₀ hend
  exact hG.exists_iso_cyclicSnake_firstBlock_of_phi φ hB₀ hφ0

/-- Reversed pointed end-block classification: reversing `φ` places the initial block `B₀` as the
terminal block `variableSnakeLastBlock` of `cyclicSnake k n d`. -/
theorem IsCyclicSnake.exists_iso_cyclicSnake_lastBlock_of_firstBlock
    {V : Type*} {G : SimpleGraph V} {k n : ℕ} {B₀ : Set V}
    (hG : G.IsCyclicSnake k n) (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hB₀ : G.IsBlock B₀) (hφ0 : φ ⟨0, by have := hG.one_le; omega⟩ = .inl ⟨B₀, hB₀⟩) :
    ∃ d : Fin (k - 2) → ℕ, (∀ i, 1 ≤ d i ∧ d i ≤ n / 2) ∧
      ∃ e : G ≃g cyclicSnake k n d,
        e '' B₀ = variableSnakeLastBlock k (fun _ ↦ n) d (fun _ ↦ hG.three_le) hG.one_le ∧
        ∀ hk2 : 2 ≤ k, ∀ c : G.CutVertex, (c : V) ∈ B₀ →
          e c.1 = variableSnakeLastCut k (fun _ ↦ n) d (fun _ ↦ hG.three_le) hk2 := by
  obtain ⟨hconn, hk, hn, -, hB⟩ := isCyclicSnake_iff.mp hG
  have hfin := isBlock_finite_of_iso_cycleGraph fun B hBb ↦ ⟨n, hn, hB B hBb⟩
  let φ' := (pathGraphRevIso (2 * k - 1)).trans φ
  obtain ⟨d, hS, hφd⟩ := isCyclicSnakeWithString_of_phi hconn hk hn hB φ'
  obtain ⟨e, -, he_last, -, he_cLast⟩ := nonempty_iso_variableCyclicSnake_aux k hk hconn
    (fun _ ↦ hn) (fun B hBb ↦ ⟨n, hn, hB B hBb⟩) φ' (fun _ B _ ↦ hB B.1 B.2) hφd
  have hφ0' : φ ⟨2 * (⟨0, hk⟩ : Fin k).val, by omega⟩ = .inl ⟨B₀, hB₀⟩ := by
    simpa only [show (⟨2 * (⟨0, hk⟩ : Fin k).val, by omega⟩ : Fin (2 * k - 1)) =
      ⟨0, by omega⟩ from rfl] using hφ0
  have hB0_eq : (blockAlongPath φ' hfin ⟨k - 1, by omega⟩ : Set V) = B₀ := by
    rw [blockAlongPath_pathGraphRevIso]
    have hrev : (⟨k - 1, by omega⟩ : Fin k).rev = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
    rw [hrev]
    exact congrArg Subtype.val (Sum.inl.inj ((blockAlongPath_spec φ hfin ⟨0, hk⟩).symm.trans hφ0'))
  let e' : G ≃g cyclicSnake k n d := e.trans (cyclicSnakeIsoVariable k n d).symm
  refine ⟨d, fun i ↦ IsCyclicSnakeWithString.bounds hS i, e', ?_, fun hk2 c hcB ↦ ?_⟩
  · rw [← hB0_eq, ← he_last]; ext z; simp [e']
  · have hrev_c : (blockAlongPath φ' hfin ⟨k - 1, by omega⟩ : Set V) = B₀ := hB0_eq
    have hc_int : (c : V) ∈ (blockAlongPath φ' hfin ⟨k - 1, by omega⟩ : Set V) ∩
        {x | G.IsCutVertex x} := ⟨hrev_c.symm ▸ hcB, c.2⟩
    rw [blockAlongPath_last_inter_isCutVertex_eq_singleton hk2, mem_singleton_iff] at hc_int
    rw [hc_int]; simp [e', he_cLast hk2]

end Classification

/-! ### 3. Concrete Positive and Negative Cyclic Snake Witnesses -/

section ConcreteWitnesses

/-- `cycleGraph 4` is a `(1, 4)`-cyclic snake. -/
theorem isCyclicSnake_cycleGraph_four : (cycleGraph 4).IsCyclicSnake 1 4 :=
  isCyclicSnake_iff.mpr ⟨connected_cycleGraph_four, le_rfl, by omega, ⟨by
    have hbij : Function.Bijective (fun _ : Fin 1 ↦
        (.inl ⟨Set.univ, isBlock_cycleGraph_four_iff.mpr rfl⟩ :
          (cycleGraph 4).BlockCutVertex)) :=
      ⟨fun i j _ ↦ Fin.ext (by omega), by
        rintro (B | c)
        · exact ⟨0, congrArg Sum.inl (Subtype.ext (isBlock_cycleGraph_four_iff.mp B.2).symm)⟩
        · exact False.elim (not_isCutVertex_cycleGraph_four c.1 c.2)⟩
    exact ⟨Equiv.ofBijective _ hbij, fun {i j} ↦ by
      have hij : i = j := Fin.ext (by omega); subst hij
      exact ⟨fun h ↦ absurd rfl h.ne, fun h ↦ absurd rfl h.ne⟩⟩⟩,
    fun B hB ↦ by rw [isBlock_cycleGraph_four_iff.mp hB]; exact ⟨(cycleGraph 4).induceUnivIso⟩⟩

/-- `twoSquareCactus` is a `(2, 4)`-cyclic snake. -/
theorem isCyclicSnake_twoSquareCactus : twoSquareCactus.IsCyclicSnake 2 4 := by
  have h1 := isCyclicSnake_cyclicSnake (k := 2) (n := 4) (d := Fin.elim0) (by omega) (by omega)
    (fun i ↦ Fin.elim0 i)
  let eBase : cycleGraph 4 ≃g
      cyclicSnake (0 + 1) 4 (fun i ↦ Fin.elim0 ⟨i.val, by omega⟩) :=
    ⟨Equiv.refl _, fun {a b} ↦ by rw [cyclicSnake_one]; exact Iff.rfl⟩
  have heBase0 : eBase (0 : Fin 4) = variableSnakeAttachVertex (0 + 1) (fun _ ↦ 4)
      (if _ : 1 ≤ 0 then Fin.elim0 ⟨0 - 1, by omega⟩ else 1) (fun _ ↦ by omega)
      (by omega) := by
    rw [variableSnakeAttachVertex_one]; rfl
  have hA : ({0, 2} : Set (Fin 3)) = {i : Fin 3 | i.val = 0 ∨ i.val + 1 = 3} := by
    ext i; fin_cases i <;> decide
  let e0 : twoSquareCactus ≃g attachCycle (cycleGraph 4) 0 4 :=
    ⟨Equiv.refl _, fun {a b} ↦ by rw [twoSquareCactus_def, attachCycle_def, hA]; exact Iff.rfl⟩
  let e : twoSquareCactus ≃g cyclicSnake 2 4 Fin.elim0 :=
    (e0.trans (attachCycleCongrLeft eBase heBase0 4)).trans
      (cyclicSnakeSuccIso 0 4 (by omega) Fin.elim0).symm
  exact (Iso.isCyclicSnake_iff e).mp h1

/-- `pathGraph 3` is not a `(2, 3)`-cyclic snake because its blocks are `K_2` edge blocks rather
than `3`-cycles. -/
theorem not_isCyclicSnake_pathGraph_three : ¬(pathGraph 3).IsCyclicSnake 2 3 :=
  fun h ↦ not_isUniformCactus_pathGraph_three_three h.isUniformCactus

/-- Three `4`-cycles sharing a single cut vertex `Sum.inl (Sum.inl 0)`, whose block-cut graph is
`K_{1,3}` rather than a path graph. -/
def threeSquareBouquet : SimpleGraph ((Fin 4 ⊕ Fin 3) ⊕ Fin 3) :=
  attachCycle (attachCycle (cycleGraph 4) 0 4) (Sum.inl 0) 4

theorem threeSquareBouquet_def :
    threeSquareBouquet = attachCycle (attachCycle (cycleGraph 4) 0 4) (Sum.inl 0) 4 := by rfl

/-- `threeSquareBouquet` is a `4`-uniform cactus graph. -/
theorem isUniformCactus_threeSquareBouquet : threeSquareBouquet.IsUniformCactus 4 :=
  (isUniformCactus_cycleGraph_four.attachCycle 0).attachCycle (Sum.inl 0)

/-- `threeSquareBouquet` has `3` blocks. -/
theorem blockCount_threeSquareBouquet : threeSquareBouquet.blockCount = 3 := by
  have h1 : (attachCycle (cycleGraph 4) 0 4).Connected :=
    connected_attachCycle connected_cycleGraph_four 0 (by omega)
  have h2 : (attachCycle (cycleGraph 4) 0 4).blockCount = 2 := by
    rw [blockCount_attachCycle connected_cycleGraph_four (Set.toFinite _) 0 (by omega),
      blockCount_cycleGraph_four]
  rw [threeSquareBouquet_def, blockCount_attachCycle h1 (Set.toFinite _) (Sum.inl 0) (by omega), h2]

/-- `threeSquareBouquet` is a `4`-uniform cactus with `3` blocks that is not a `(3, 4)`-cyclic
snake: its central cut vertex belongs to all `3` blocks (`degree ≥ 3`), whereas every cut vertex of
a cyclic snake belongs to only `2` blocks. -/
theorem not_isCyclicSnake_threeSquareBouquet : ¬threeSquareBouquet.IsCyclicSnake 3 4 := by
  intro hS
  obtain ⟨-, -, -, ⟨φ⟩, -⟩ := isCyclicSnake_iff.mp hS
  let v : (Fin 4 ⊕ Fin 3) ⊕ Fin 3 := Sum.inl (Sum.inl 0)
  have hconn1 : (attachCycle (cycleGraph 4) 0 4).Connected :=
    connected_attachCycle connected_cycleGraph_four 0 (by omega)
  have hv_cut : threeSquareBouquet.IsCutVertex v := by
    rw [threeSquareBouquet_def, isCutVertex_attachCycle_iff_of_connected hconn1 _ (by omega)]
    exact ⟨Sum.inl 0, rfl, Or.inr rfl⟩
  let c : threeSquareBouquet.CutVertex := ⟨v, hv_cut⟩
  let B₁ : threeSquareBouquet.BlockVertex :=
    ⟨Sum.inl '' (Sum.inl '' Set.univ),
      (isBlock_attachCycle_iff hconn1 _ (by omega)).mpr (Or.inr ⟨_,
        (isBlock_attachCycle_iff connected_cycleGraph_four 0 (by omega)).mpr
          (Or.inr ⟨Set.univ, isBlock_cycleGraph_four_iff.mpr rfl, rfl⟩), rfl⟩)⟩
  let B₂ : threeSquareBouquet.BlockVertex :=
    ⟨Sum.inl '' attachRightSet 0 (Fin 3),
      (isBlock_attachCycle_iff hconn1 _ (by omega)).mpr (Or.inr ⟨_,
        (isBlock_attachCycle_iff connected_cycleGraph_four 0 (by omega)).mpr (Or.inl rfl), rfl⟩)⟩
  let B₃ : threeSquareBouquet.BlockVertex :=
    ⟨attachRightSet (Sum.inl 0) (Fin 3),
      (isBlock_attachCycle_iff hconn1 _ (by omega)).mpr (Or.inl rfl)⟩
  have hne12 : B₁ ≠ B₂ := fun h ↦ by
    have hv := congrArg (fun B : threeSquareBouquet.BlockVertex ↦
      Sum.inl (Sum.inr (0 : Fin 3)) ∈ (B : Set ((Fin 4 ⊕ Fin 3) ⊕ Fin 3))) h
    simp [B₁, B₂] at hv
  have hne13 : B₁ ≠ B₃ := fun h ↦ by
    have hv := congrArg (fun B : threeSquareBouquet.BlockVertex ↦
      Sum.inr (0 : Fin 3) ∈ (B : Set ((Fin 4 ⊕ Fin 3) ⊕ Fin 3))) h
    simp [B₁, B₃] at hv
  have hne23 : B₂ ≠ B₃ := fun h ↦ by
    have hv := congrArg (fun B : threeSquareBouquet.BlockVertex ↦
      Sum.inr (0 : Fin 3) ∈ (B : Set ((Fin 4 ⊕ Fin 3) ⊕ Fin 3))) h
    simp [B₂, B₃] at hv
  have h1 : (pathGraph 5).Adj (φ.symm (.inr c)) (φ.symm (.inl B₁)) := by
    rw [← φ.map_adj_iff, RelIso.apply_symm_apply, RelIso.apply_symm_apply,
      blockCutGraph_adj_cutVertex_block]
    exact ⟨Sum.inl 0, ⟨0, mem_univ _, rfl⟩, rfl⟩
  have h2 : (pathGraph 5).Adj (φ.symm (.inr c)) (φ.symm (.inl B₂)) := by
    rw [← φ.map_adj_iff, RelIso.apply_symm_apply, RelIso.apply_symm_apply,
      blockCutGraph_adj_cutVertex_block]
    exact ⟨Sum.inl 0, (mem_attachRightSet_inl 0 0).mpr rfl, rfl⟩
  have h3 : (pathGraph 5).Adj (φ.symm (.inr c)) (φ.symm (.inl B₃)) := by
    rw [← φ.map_adj_iff, RelIso.apply_symm_apply, RelIso.apply_symm_apply,
      blockCutGraph_adj_cutVertex_block]
    exact (mem_attachRightSet_inl _ _).mpr rfl
  rw [pathGraph_adj] at h1 h2 h3
  have hinj12 : φ.symm (.inl B₁) ≠ φ.symm (.inl B₂) :=
    fun h ↦ hne12 (Sum.inl.inj (φ.symm.injective h))
  have hinj13 : φ.symm (.inl B₁) ≠ φ.symm (.inl B₃) :=
    fun h ↦ hne13 (Sum.inl.inj (φ.symm.injective h))
  have hinj23 : φ.symm (.inl B₂) ≠ φ.symm (.inl B₃) :=
    fun h ↦ hne23 (Sum.inl.inj (φ.symm.injective h))
  have h12 : (φ.symm (.inl B₁)).val ≠ (φ.symm (.inl B₂)).val := fun e ↦ hinj12 (Fin.ext e)
  have h13 : (φ.symm (.inl B₁)).val ≠ (φ.symm (.inl B₃)).val := fun e ↦ hinj13 (Fin.ext e)
  have h23 : (φ.symm (.inl B₂)).val ≠ (φ.symm (.inl B₃)).val := fun e ↦ hinj23 (Fin.ext e)
  omega

end ConcreteWitnesses

end SimpleGraph
