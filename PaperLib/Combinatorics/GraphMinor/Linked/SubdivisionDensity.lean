module

public import PaperLib.Combinatorics.GraphMinor.Linked.LinearLinked
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Linear Edge-Density Bounds for Excluded Subdivisions

This module derives linear edge-density upper bounds for finite graphs omitting a subdivision
(topological minor) of a fixed finite graph $H$:

1. **Subdivision embedding from linkedness and minimum degree**
   (`SimpleGraph.isTopologicalMinor_of_isLinked`): every finite $(|W| + |E(H)|)$-linked graph $G$
   with $\delta(G) \ge 2|W| + 2|E(H)|$ contains a subdivision (topological minor) of $H$.
2. **Linear edge bound for $H$ without isolated vertices**
   (`SimpleGraph.card_edgeFinset_le_of_not_isTopologicalMinor_of_no_isolated`,
   `SimpleGraph.card_edgeFinset_le_hundred_mul_of_not_isTopologicalMinor_of_no_isolated`): if $H$
   has no isolated vertices and $G$ is $H$-subdivision-free, then
   $|E(G)| \le 99\,|E(H)|\,|V(G)| \le 100\,|E(H)|\,|V(G)|$.
3. **Linear edge bound for arbitrary $H$**
   (`SimpleGraph.card_edgeFinset_le_of_not_isTopologicalMinor_const`): for arbitrary finite $H$
   (possibly with isolated vertices) and $C \ge \max\{2|W|^3 + 1, 100\,|E(H)| + 1\}$, every
   $H$-subdivision-free graph $G$ satisfies $|E(G)| \le C\,|V(G)|$.
4. **Concrete witnesses**: $K_4$ is $2$-linked, $C_4$ is not $2$-linked, and the isolated-vertex
   condition in (2) is sharp on $H = 3K_1$, $G = K_2$.

## Main declarations

* `SimpleGraph.isTopologicalMinor_of_isLinked`.
* `SimpleGraph.card_edgeFinset_le_of_not_isTopologicalMinor_of_no_isolated`,
  `SimpleGraph.card_edgeFinset_le_hundred_mul_of_not_isTopologicalMinor_of_no_isolated`,
  `SimpleGraph.card_edgeFinset_le_of_not_isTopologicalMinor_const`.
* `SimpleGraph.isLinked_completeGraph_fin4_two`, `SimpleGraph.not_isLinked_cycleGraph_fin4_two`,
  `SimpleGraph.not_card_edgeFinset_le_hundred_mul_of_isolated`.
-/

@[expose] public section

open Finset
open PaperLib.SimpleGraph

namespace SimpleGraph

section SubdivisionFromLinked

variable {W V : Type*}

private lemma exists_distinct_neighbors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B₀ : Finset V) :
    ∀ {M : ℕ} (base : Fin M → V), (∀ i, #B₀ + M ≤ G.degree (base i)) →
      ∃ g : Fin M → V, Function.Injective g ∧ Disjoint (Finset.univ.image g) B₀ ∧
        ∀ i, G.Adj (base i) (g i)
  | 0, _, _ =>
    ⟨Fin.elim0, fun i ↦ i.elim0, by simp, fun i ↦ i.elim0⟩
  | M + 1, base, hdeg => by
    classical
    obtain ⟨g₀, hg₀_inj, hg₀_disj, hg₀_adj⟩ :=
      exists_distinct_neighbors G B₀ (fun i : Fin M ↦ base i.castSucc)
        fun i ↦ Nat.le_trans (by omega) (hdeg i.castSucc)
    let used : Finset V := B₀ ∪ Finset.univ.image g₀
    have hused_card : #used < #(G.neighborFinset (base (Fin.last M))) := by
      have h1 : #used ≤ #B₀ + #((Finset.univ : Finset (Fin M)).image g₀) := card_union_le _ _
      have h2 : #((Finset.univ : Finset (Fin M)).image g₀) ≤ M :=
        (card_image_le).trans (by simp)
      rw [card_neighborFinset_eq_degree]
      have h3 := hdeg (Fin.last M)
      omega
    obtain ⟨v, hvN, hv_not⟩ : ∃ v ∈ G.neighborFinset (base (Fin.last M)), v ∉ used := by
      by_contra hall
      push Not at hall
      exact hused_card.not_ge (card_le_card hall)
    have hvB₀ : v ∉ B₀ := fun h ↦ hv_not (mem_union_left _ h)
    have hvg₀ : ∀ i : Fin M, g₀ i ≠ v := fun i h ↦
      hv_not (mem_union_right _ (mem_image.mpr ⟨i, mem_univ i, h⟩))
    let g : Fin (M + 1) → V := Fin.lastCases v g₀
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
          simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact False.elim (hvg₀ j hij.symm)
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact False.elim (hvg₀ i hij)
        | cast j =>
          simp only [g, Fin.lastCases_castSucc] at hij
          exact congrArg Fin.castSucc (hg₀_inj hij)
    · rw [Finset.disjoint_left]
      intro z hz hzB₀
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      induction i using Fin.lastCases with
      | last => exact hvB₀ (by simpa [g] using hzB₀)
      | cast i =>
        exact Finset.disjoint_left.mp hg₀_disj
          (mem_image_of_mem g₀ (mem_univ i)) (by simpa [g] using hzB₀)
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [g, Fin.lastCases_last]
        exact (mem_neighborFinset G (base (Fin.last M)) v).mp hvN
      | cast i =>
        simp only [g, Fin.lastCases_castSucc]
        exact hg₀_adj i

/-- **Subdivision embedding from linkedness and minimum degree**: if $G$ is
$(|W| + |E(H)|)$-linked and $\delta(G) \ge 2|W| + 2|E(H)|$, then $H$ is a topological minor of $G$
(i.e. $G$ contains a subdivision of $H$). -/
theorem isTopologicalMinor_of_isLinked [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hlink : IsLinked (Fintype.card W + #H.edgeFinset) G)
    (hdeg : 2 * Fintype.card W + 2 * #H.edgeFinset ≤ G.minDegree) :
    H.IsTopologicalMinor G := by
  classical
  rcases isEmpty_or_nonempty W with hW_emp | hW_non
  · refine ⟨isEmptyElim, fun w ↦ hW_emp.elim w,
      ⟨fun u ↦ hW_emp.elim u, fun u ↦ hW_emp.elim u, fun u ↦ hW_emp.elim u,
       fun u ↦ hW_emp.elim u, fun u ↦ hW_emp.elim u⟩⟩
  have hV_card : 2 * (Fintype.card W + #H.edgeFinset) ≤ Fintype.card V := by
    have h1 := hlink.1
    rw [ENat.card_eq_coe_fintype_card] at h1
    exact_mod_cast h1
  have hWV_le : Fintype.card W ≤ Fintype.card V := by omega
  let eqW := Fintype.equivFin W
  let eqV := Fintype.equivFin V
  let f : W ↪ V := eqW.toEmbedding.trans
    ((Fin.castLEEmb hWV_le).trans eqV.symm.toEmbedding)
  let nW : ℕ := Fintype.card W
  let m : ℕ := #H.edgeFinset
  let eqE : H.edgeFinset ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe H.edgeFinset)
  let M : ℕ := nW + (m + m)
  let baseW : Fin M → W := fun idx ↦
    if h1 : idx.1 < nW then eqW.symm ⟨idx.1, h1⟩
    else if h2 : idx.1 - nW < m then
      (Quot.out ((eqE.symm ⟨idx.1 - nW, h2⟩).1)).1
    else
      (Quot.out ((eqE.symm ⟨idx.1 - nW - m, by omega⟩).1)).2
  let B₀ : Finset V := Finset.univ.image f
  have hB₀_card : #B₀ = nW := by
    rw [card_image_of_injective _ f.injective, card_univ]
  have hdeg_base : ∀ i : Fin M, #B₀ + M ≤ G.degree (f (baseW i)) := fun i ↦ by
    have := G.minDegree_le_degree (f (baseW i))
    omega
  obtain ⟨g, hg_inj, hg_disj, hg_adj⟩ :=
    exists_distinct_neighbors G B₀ (fun i ↦ f (baseW i)) hdeg_base
  let idxY : W → Fin M := fun w ↦ ⟨(eqW w).1, by omega⟩
  let idxX₁ : H.edgeFinset → Fin M := fun e ↦ ⟨nW + (eqE e).1, by omega⟩
  let idxX₂ : H.edgeFinset → Fin M := fun e ↦ ⟨nW + m + (eqE e).1, by omega⟩
  have h_idxY_base : ∀ w, baseW (idxY w) = w := fun w ↦ by
    dsimp [baseW, idxY]
    split_ifs with hlt
    · simp
    all_goals exact absurd (eqW w).isLt hlt
  have h_idxX₁_base : ∀ e : H.edgeFinset,
      baseW (idxX₁ e) = (Quot.out e.1).1 := fun e ↦ by
    have hlt1 : ¬ (idxX₁ e).1 < nW := by dsimp [idxX₁]; omega
    have hlt2 : (idxX₁ e).1 - nW < m := by dsimp [idxX₁]; omega
    have heq : eqE.symm ⟨(idxX₁ e).1 - nW, hlt2⟩ = e :=
      eqE.symm_apply_eq.mpr (Fin.ext (by dsimp [idxX₁]; omega))
    dsimp [baseW]
    split_ifs
    exact congrArg (fun x ↦ (Quot.out x.1).1) heq
  have h_idxX₂_base : ∀ e : H.edgeFinset,
      baseW (idxX₂ e) = (Quot.out e.1).2 := fun e ↦ by
    have hlt1 : ¬ (idxX₂ e).1 < nW := by dsimp [idxX₂]; omega
    have hlt2 : ¬ (idxX₂ e).1 - nW < m := by dsimp [idxX₂]; omega
    have heq : eqE.symm ⟨(idxX₂ e).1 - nW - m, by omega⟩ = e :=
      eqE.symm_apply_eq.mpr (Fin.ext (by dsimp [idxX₂]; omega))
    dsimp [baseW]
    split_ifs
    exact congrArg (fun x ↦ (Quot.out x.1).2) heq
  let termFun : Fin (nW + m) ⊕ Fin (nW + m) → V
    | .inl j =>
      if hj : j.1 < nW then f (eqW.symm ⟨j.1, hj⟩)
      else g (idxX₁ (eqE.symm ⟨j.1 - nW, by omega⟩))
    | .inr j =>
      if hj : j.1 < nW then g (idxY (eqW.symm ⟨j.1, hj⟩))
      else g (idxX₂ (eqE.symm ⟨j.1 - nW, by omega⟩))
  have hterm_inj : Function.Injective termFun := by
    have hg_ne_f : ∀ i w, g i ≠ f w := fun i w h ↦
      Finset.disjoint_left.mp hg_disj (mem_image_of_mem g (mem_univ i))
        (h ▸ mem_image_of_mem f (mem_univ w))
    rintro (a | a) (b | b) hab
    · dsimp [termFun] at hab
      split_ifs at hab with ha hb hb
      · have := f.injective hab
        have := eqW.symm.injective this
        exact congrArg Sum.inl (Fin.ext (by
          simpa using congrArg Fin.val this))
      · exact False.elim (hg_ne_f _ _ hab.symm)
      · exact False.elim (hg_ne_f _ _ hab)
      · have h1 := hg_inj hab
        have h2 : eqE.symm ⟨a.1 - nW, by omega⟩ = eqE.symm ⟨b.1 - nW, by omega⟩ := by
          apply eqE.injective
          ext
          have := congrArg Fin.val h1
          dsimp [idxX₁] at this
          omega
        have := eqE.symm.injective h2
        exact congrArg Sum.inl (Fin.ext (by
          have := congrArg Fin.val this; dsimp at this; omega))
    · dsimp [termFun] at hab
      split_ifs at hab with ha hb hb
      · exact False.elim (hg_ne_f _ _ hab.symm)
      · exact False.elim (hg_ne_f _ _ hab.symm)
      · have h1 := congrArg Fin.val (hg_inj hab)
        dsimp [idxX₁, idxY] at h1
        simp only [Equiv.apply_symm_apply] at h1
        omega
      · have h1 := congrArg Fin.val (hg_inj hab)
        dsimp [idxX₁, idxX₂] at h1
        simp only [Equiv.apply_symm_apply] at h1
        omega
    · dsimp [termFun] at hab
      split_ifs at hab with ha hb hb
      · exact False.elim (hg_ne_f _ _ hab)
      · have h1 := congrArg Fin.val (hg_inj hab)
        dsimp [idxY, idxX₁] at h1
        simp only [Equiv.apply_symm_apply] at h1
        omega
      · exact False.elim (hg_ne_f _ _ hab)
      · have h1 := congrArg Fin.val (hg_inj hab)
        dsimp [idxX₂, idxX₁] at h1
        simp only [Equiv.apply_symm_apply] at h1
        omega
    · dsimp [termFun] at hab
      split_ifs at hab with ha hb hb
      · have h1 := hg_inj hab
        have h2 : eqW.symm ⟨a.1, ha⟩ = eqW.symm ⟨b.1, hb⟩ := by
          apply eqW.injective
          ext
          have := congrArg Fin.val h1
          dsimp [idxY] at this
          omega
        have := eqW.symm.injective h2
        exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val this))
      · have h1 := congrArg Fin.val (hg_inj hab)
        dsimp [idxY, idxX₂] at h1
        simp only [Equiv.apply_symm_apply] at h1
        omega
      · have h1 := congrArg Fin.val (hg_inj hab)
        dsimp [idxX₂, idxY] at h1
        simp only [Equiv.apply_symm_apply] at h1
        omega
      · have h1 := hg_inj hab
        have h2 : eqE.symm ⟨a.1 - nW, by omega⟩ = eqE.symm ⟨b.1 - nW, by omega⟩ := by
          apply eqE.injective
          ext
          have := congrArg Fin.val h1
          dsimp [idxX₂] at this
          omega
        have := eqE.symm.injective h2
        exact congrArg Sum.inr (Fin.ext (by
          have := congrArg Fin.val this; dsimp at this; omega))
  let term : Fin (nW + m) ⊕ Fin (nW + m) ↪ V := ⟨termFun, hterm_inj⟩
  obtain ⟨P, hP_path, hP_disj⟩ := hlink.2 term
  let jW : W → Fin (nW + m) := fun w ↦ ⟨(eqW w).1, by omega⟩
  let jE : H.edgeFinset → Fin (nW + m) := fun e ↦ ⟨nW + (eqE e).1, by omega⟩
  have hterm_W_l : ∀ w, term (.inl (jW w)) = f w := fun w ↦ by
    dsimp [term, termFun, jW]
    split_ifs with hlt
    · simp
    · exact absurd (eqW w).isLt hlt
  have hterm_E_l : ∀ e : H.edgeFinset, term (.inl (jE e)) = g (idxX₁ e) := fun e ↦ by
    dsimp [term, termFun, jE]
    split_ifs with hlt
    · omega
    · congr 2
      apply eqE.symm_apply_eq.mpr
      ext
      dsimp
      omega
  have hterm_E_r : ∀ e : H.edgeFinset, term (.inr (jE e)) = g (idxX₂ e) := fun e ↦ by
    dsimp [term, termFun, jE]
    split_ifs with hlt
    · omega
    · congr 2
      apply eqE.symm_apply_eq.mpr
      ext
      dsimp
      omega
  have hf_not_in_PE : ∀ (w : W) (e : H.edgeFinset), f w ∉ (P (jE e)).support := by
    intro w e hmem
    have hne : jW w ≠ jE e := fun h ↦ by
      have := congrArg Fin.val h
      dsimp [jW, jE] at this
      have := (eqW w).isLt
      omega
    have hstart : f w ∈ (P (jW w)).support := by
      rw [← hterm_W_l w]
      exact Walk.start_mem_support _
    exact List.disjoint_left.mp (hP_disj hne) hstart hmem
  have h_edge_walk : ∀ ⦃u v : W⦄ (h : H.Adj u v),
      ∃ Q : G.Walk (f u) (f v), Q.IsPath ∧
        (∀ w : W, f w ∈ Q.support → w = u ∨ w = v) ∧
        (∀ z ∈ Q.support, z = f u ∨ z = f v ∨
          z ∈ (P (jE ⟨s(u, v), mem_edgeFinset.mpr h⟩)).support) := by
    intro u v h
    let e : H.edgeFinset := ⟨s(u, v), mem_edgeFinset.mpr h⟩
    let Q₀ := P (jE e)
    have hQ₀_path : Q₀.IsPath := hP_path (jE e)
    have hadj₁ : G.Adj (f (Quot.out e.1).1) (g (idxX₁ e)) := by
      rw [← h_idxX₁_base e]; exact hg_adj (idxX₁ e)
    have hadj₂ : G.Adj (f (Quot.out e.1).2) (g (idxX₂ e)) := by
      rw [← h_idxX₂_base e]; exact hg_adj (idxX₂ e)
    have hQ₀_l : term (.inl (jE e)) = g (idxX₁ e) := hterm_E_l e
    have hQ₀_r : term (.inr (jE e)) = g (idxX₂ e) := hterm_E_r e
    let Q_mid : G.Walk (g (idxX₁ e)) (g (idxX₂ e)) := Q₀.copy hQ₀_l hQ₀_r
    have hQ_mid_path : Q_mid.IsPath := (Walk.isPath_copy _ _ _).mpr hQ₀_path
    have hQ_mid_supp : ∀ z, z ∈ Q_mid.support ↔ z ∈ Q₀.support := fun z ↦ by
      rw [Walk.support_copy]
    have hne_f : f u ≠ f v := fun heq ↦ h.ne (f.injective heq)
    have hout := Sym2.eq_iff.mp (Quot.out_eq e.1)
    rcases hout with ⟨hu_out, hv_out⟩ | ⟨hv_out, hu_out⟩
    · have ha₁ : G.Adj (f u) (g (idxX₁ e)) := hu_out ▸ hadj₁
      have ha₂ : G.Adj (g (idxX₂ e)) (f v) := (hv_out ▸ hadj₂).symm
      let Q : G.Walk (f u) (f v) := Walk.cons ha₁ (Q_mid.append ha₂.toWalk)
      have hQ_supp : Q.support = f u :: (Q_mid.support ++ [f v]) := by
        simp [Q, Walk.support_cons, Walk.support_append, Adj.toWalk]
      have hQ_path : Q.IsPath := by
        rw [Walk.isPath_def, hQ_supp]
        have hnodup_mid : Q_mid.support.Nodup := hQ_mid_path.support_nodup
        have hfu_not : f u ∉ Q_mid.support ++ [f v] := by
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨(hQ_mid_supp (f u)).not.mpr (hf_not_in_PE u e), hne_f⟩
        have hfv_not : f v ∉ Q_mid.support :=
          (hQ_mid_supp (f v)).not.mpr (hf_not_in_PE v e)
        have hnodup_tail : (Q_mid.support ++ [f v]).Nodup :=
          hnodup_mid.append (List.nodup_singleton _) fun x hx hx2 ↦ by
            simp only [List.mem_singleton] at hx2
            exact hfv_not (hx2 ▸ hx)
        exact List.nodup_cons.mpr ⟨hfu_not, hnodup_tail⟩
      refine ⟨Q, hQ_path, fun w hw ↦ ?_, fun z hz ↦ ?_⟩
      · rw [hQ_supp, List.mem_cons, List.mem_append, List.mem_singleton] at hw
        rcases hw with h1 | h2 | h3
        · exact Or.inl (f.injective h1)
        · exact False.elim (hf_not_in_PE w e ((hQ_mid_supp (f w)).mp h2))
        · exact Or.inr (f.injective h3)
      · rw [hQ_supp, List.mem_cons, List.mem_append, List.mem_singleton] at hz
        rcases hz with rfl | h2 | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ((hQ_mid_supp z).mp h2))
        · exact Or.inr (Or.inl rfl)
    · have ha₁ : G.Adj (f u) (g (idxX₂ e)) := hu_out ▸ hadj₂
      have ha₂ : G.Adj (g (idxX₁ e)) (f v) := (hv_out ▸ hadj₁).symm
      let Q : G.Walk (f u) (f v) := Walk.cons ha₁ (Q_mid.reverse.append ha₂.toWalk)
      have hQ_supp : Q.support = f u :: (Q_mid.reverse.support ++ [f v]) := by
        simp [Q, Walk.support_cons, Walk.support_append, Adj.toWalk]
      have hQ_path : Q.IsPath := by
        rw [Walk.isPath_def, hQ_supp]
        have hnodup_mid : Q_mid.reverse.support.Nodup := hQ_mid_path.reverse.support_nodup
        have hfu_not : f u ∉ Q_mid.reverse.support ++ [f v] := by
          simp only [List.mem_append, List.mem_singleton, Walk.support_reverse, List.mem_reverse,
            not_or]
          exact ⟨(hQ_mid_supp (f u)).not.mpr (hf_not_in_PE u e), hne_f⟩
        have hfv_not : f v ∉ Q_mid.reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]
          exact (hQ_mid_supp (f v)).not.mpr (hf_not_in_PE v e)
        have hnodup_tail : (Q_mid.reverse.support ++ [f v]).Nodup :=
          hnodup_mid.append (List.nodup_singleton _) fun x hx hx2 ↦ by
            simp only [List.mem_singleton] at hx2
            exact hfv_not (hx2 ▸ hx)
        exact List.nodup_cons.mpr ⟨hfu_not, hnodup_tail⟩
      refine ⟨Q, hQ_path, fun w hw ↦ ?_, fun z hz ↦ ?_⟩
      · rw [hQ_supp, List.mem_cons, List.mem_append, List.mem_singleton,
          Walk.support_reverse, List.mem_reverse] at hw
        rcases hw with h1 | h2 | h3
        · exact Or.inl (f.injective h1)
        · exact False.elim (hf_not_in_PE w e ((hQ_mid_supp (f w)).mp h2))
        · exact Or.inr (f.injective h3)
      · rw [hQ_supp, List.mem_cons, List.mem_append, List.mem_singleton,
          Walk.support_reverse, List.mem_reverse] at hz
        rcases hz with rfl | h2 | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ((hQ_mid_supp z).mp h2))
        · exact Or.inr (Or.inl rfl)
  choose P_edge hP_edge_path hP_edge_avoid hP_edge_supp using h_edge_walk
  refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized f.injective P_edge hP_edge_path
    hP_edge_avoid ?_⟩
  intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
  let e₁ : H.edgeFinset := ⟨s(u₁, v₁), mem_edgeFinset.mpr h₁⟩
  let e₂ : H.edgeFinset := ⟨s(u₂, v₂), mem_edgeFinset.mpr h₂⟩
  have he_ne : e₁ ≠ e₂ := fun h ↦ hne (congrArg Subtype.val h)
  have hj_ne : jE e₁ ≠ jE e₂ := fun h ↦ he_ne (by
    apply eqE.injective
    ext
    have := congrArg Fin.val h
    dsimp [jE] at this
    omega)
  have h1' := hP_edge_supp h₁ z hz₁
  have h2' := hP_edge_supp h₂ z hz₂
  rcases h1' with rfl | rfl | hzP₁
  · exact ⟨Or.inl rfl, by
      rcases h2' with h2_eq | h2_eq | hzP₂
      · exact Or.inl h2_eq
      · exact Or.inr h2_eq
      · exact False.elim (hf_not_in_PE u₁ e₂ hzP₂)⟩
  · exact ⟨Or.inr rfl, by
      rcases h2' with h2_eq | h2_eq | hzP₂
      · exact Or.inl h2_eq
      · exact Or.inr h2_eq
      · exact False.elim (hf_not_in_PE v₁ e₂ hzP₂)⟩
  · rcases h2' with rfl | rfl | hzP₂
    · exact False.elim (hf_not_in_PE u₂ e₁ hzP₁)
    · exact False.elim (hf_not_in_PE v₂ e₁ hzP₁)
    · exact False.elim (List.disjoint_left.mp (hP_disj hj_ne) hzP₁ hzP₂)

end SubdivisionFromLinked

section SubdivisionDensity

variable {W V : Type*}

/-- **Linear edge bound for excluded subdivisions (no isolated vertices)**: if $H$ has no
isolated vertices and $G$ is finite and $H$-subdivision-free, then
$|E(G)| \le 99\,|E(H)|\,|V(G)|$. -/
theorem card_edgeFinset_le_of_not_isTopologicalMinor_of_no_isolated [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hiso : ∀ w : W, ∃ u : W, H.Adj w u) (hfree : ¬ H.IsTopologicalMinor G) :
    #G.edgeFinset ≤ 99 * #H.edgeFinset * Fintype.card V := by
  classical
  have hm_pos : 1 ≤ #H.edgeFinset := by
    by_contra hlt
    push Not at hlt
    have hm0 : #H.edgeFinset = 0 := by omega
    rcases isEmpty_or_nonempty W with hW_emp | hW_non
    · exact hfree ⟨isEmptyElim, fun w ↦ hW_emp.elim w,
        ⟨fun u ↦ hW_emp.elim u, fun u ↦ hW_emp.elim u, fun u ↦ hW_emp.elim u,
         fun u ↦ hW_emp.elim u, fun u ↦ hW_emp.elim u⟩⟩
    · obtain ⟨w⟩ := hW_non
      obtain ⟨u, hu⟩ := hiso w
      have hmem : s(w, u) ∈ H.edgeFinset := mem_edgeFinset.mpr hu
      have := card_pos.mpr ⟨s(w, u), hmem⟩
      omega
  have hW_le : Fintype.card W ≤ 2 * #H.edgeFinset := by
    have hsum := H.sum_degrees_eq_twice_card_edges
    have hge : Fintype.card W ≤ ∑ w : W, H.degree w := by
      calc Fintype.card W = ∑ _w : W, 1 := by simp
        _ ≤ ∑ w : W, H.degree w := Finset.sum_le_sum fun w _ ↦ by
          obtain ⟨u, hu⟩ := hiso w
          rw [← card_neighborFinset_eq_degree]
          exact card_pos.mpr ⟨u, (mem_neighborFinset H w u).mpr hu⟩
    omega
  let k : ℕ := Fintype.card W + #H.edgeFinset
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  have hk_le : k ≤ 3 * #H.edgeFinset := by dsimp [k]; omega
  by_contra hgt
  push Not at hgt
  have h33_le : 33 * k ≤ 99 * #H.edgeFinset := by omega
  have hedge : 33 * k * Fintype.card V < #G.edgeFinset :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (Fintype.card V) h33_le) hgt
  obtain ⟨S, hS_card, hS_conn, hS_minDeg, hS_edge⟩ :=
    exists_induce_isVertexConnected_of_card_edgeFinset_gt_mul G
      (by omega : 1 ≤ 2 * k) (by omega : 2 * (2 * k) ≤ 33 * k) hedge
  have hS_fintype : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  have hS_linked : IsLinked k (G.induce (S : Set V)) :=
    isLinked_of_isVertexConnected_of_card_edgeFinset_gt (G.induce (S : Set V)) hk_pos hS_conn
      (by rw [hS_fintype]; exact hS_card) (by rw [hS_fintype]; exact hS_edge)
  have h_sub_S : H.IsTopologicalMinor (G.induce (S : Set V)) :=
    isTopologicalMinor_of_isLinked hS_linked (by
      have : 2 * Fintype.card W + 2 * #H.edgeFinset = 2 * k := by dsimp [k]; omega
      omega)
  have h_S_le : (G.induce (S : Set V)).IsTopologicalMinor G :=
    IsContained.isTopologicalMinor ⟨⟨Subtype.val, fun h ↦ h⟩, Subtype.val_injective⟩
  exact hfree (h_sub_S.trans h_S_le)

/-- Corollary with factor `100` (`|E(G)| ≤ 100 |E(H)| |V(G)|`) matching standard citations. -/
theorem card_edgeFinset_le_hundred_mul_of_not_isTopologicalMinor_of_no_isolated
    [Fintype W] [Fintype V] {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hiso : ∀ w : W, ∃ u : W, H.Adj w u) (hfree : ¬ H.IsTopologicalMinor G) :
    #G.edgeFinset ≤ 100 * #H.edgeFinset * Fintype.card V := by
  have h := card_edgeFinset_le_of_not_isTopologicalMinor_of_no_isolated hiso hfree
  calc #G.edgeFinset ≤ 99 * #H.edgeFinset * Fintype.card V := h
    _ ≤ 100 * #H.edgeFinset * Fintype.card V :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- **Linear edge bound for excluded subdivisions (arbitrary finite $H$)**: if $H$ is an arbitrary
finite simple graph on $W$ (possibly with isolated vertices),
$C \ge \max(2|W|^3 + 1, 100|E(H)| + 1)$, and $G$ is $H$-subdivision-free, then
$|E(G)| \le C |V(G)|$. -/
theorem card_edgeFinset_le_of_not_isTopologicalMinor_const [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : ℕ} (hC : max (2 * Fintype.card W ^ 3 + 1) (100 * #H.edgeFinset + 1) ≤ C)
    (hfree : ¬ H.IsTopologicalMinor G) :
    #G.edgeFinset ≤ C * Fintype.card V := by
  classical
  have hC1 : 2 * Fintype.card W ^ 3 + 1 ≤ C := le_trans (le_max_left _ _) hC
  have hC2 : 100 * #H.edgeFinset + 1 ≤ C := le_trans (le_max_right _ _) hC
  by_contra hgt
  push Not at hgt
  have hV_pos : 2 ≤ Fintype.card V := by
    by_contra hlt
    push Not at hlt
    have hch := card_edgeFinset_le_choose_two G
    have hch0 : (Fintype.card V).choose 2 = 0 := by
      have : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
      rcases this with h | h <;> simp [h]
    omega
  by_cases hV_small : Fintype.card V ≤ 2 * Fintype.card W ^ 2
  · have hW_pos : 1 ≤ Fintype.card W := by
      by_contra h0
      have hW0 : Fintype.card W = 0 := by omega
      rw [hW0] at hV_small
      omega
    have hch := card_edgeFinset_le_choose_two G
    have h2 : 2 * (Fintype.card V).choose 2 ≤ Fintype.card V * Fintype.card V := by
      rw [Nat.choose_two_right]
      have : Fintype.card V * (Fintype.card V - 1) ≤ Fintype.card V * Fintype.card V :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    have h3 : Fintype.card V * Fintype.card V ≤ 2 * Fintype.card W ^ 2 * Fintype.card V :=
      Nat.mul_le_mul_right _ hV_small
    have h4 : Fintype.card W ^ 2 ≤ Fintype.card W ^ 3 := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ hW_pos
    have h5 : 2 * Fintype.card W ^ 2 ≤ 2 * Fintype.card W ^ 3 :=
      Nat.mul_le_mul_left 2 h4
    have h6 : 2 * Fintype.card W ^ 2 * Fintype.card V < C * Fintype.card V := by
      have hC_gt : 2 * Fintype.card W ^ 2 < C := by omega
      exact Nat.mul_lt_mul_of_pos_right hC_gt (by omega)
    omega
  · push Not at hV_small
    let W₀ : Finset W := Finset.univ.filter fun w ↦ 0 < H.degree w
    let I_W : Finset W := Finset.univ \ W₀
    let r : ℕ := #I_W
    have hr_le_W : r ≤ Fintype.card W := card_le_univ I_W
    have hr_lt_V : r < Fintype.card V := by
      have hW_le_sq : Fintype.card W ≤ 2 * Fintype.card W ^ 2 := by
        rcases Nat.eq_zero_or_pos (Fintype.card W) with h0 | hpos
        · simp [h0]
        · have : Fintype.card W ≤ Fintype.card W * Fintype.card W :=
            Nat.le_mul_of_pos_right _ hpos
          have : Fintype.card W ^ 2 = Fintype.card W * Fintype.card W := Nat.pow_two _
          omega
      omega
    obtain ⟨I, _, hI_card⟩ :=
      Finset.exists_subset_card_eq (hr_lt_V.le : r ≤ #(Finset.univ : Finset V))
    let S : Finset V := Finset.univ \ I
    let G' := G.induce (S : Set V)
    have hS_card : #S = Fintype.card V - r := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hI_card]
    have h_edge_cov : #G.edgeFinset ≤ #G'.edgeFinset + r * Fintype.card V := by
      let E_in : Finset (Sym2 V) := G'.edgeFinset.image (Sym2.map Subtype.val)
      let E_out : Finset (Sym2 V) := (I ×ˢ Finset.univ).image fun p : V × V ↦ s(p.1, p.2)
      have hsub : G.edgeFinset ⊆ E_in ∪ E_out := by
        intro e he
        rw [mem_edgeFinset] at he
        induction e with
        | h a b =>
          have hab : G.Adj a b := G.mem_edgeSet.mp he
          by_cases ha : a ∈ I
          · exact mem_union_right _ (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, mem_univ _⟩, rfl⟩)
          · by_cases hb : b ∈ I
            · exact mem_union_right _ (mem_image.mpr
                ⟨(b, a), mem_product.mpr ⟨hb, mem_univ _⟩, Sym2.eq_swap⟩)
            · refine mem_union_left _ (mem_image.mpr
                ⟨s(⟨a, mem_sdiff.mpr ⟨mem_univ _, ha⟩⟩, ⟨b, mem_sdiff.mpr ⟨mem_univ _, hb⟩⟩),
                  mem_edgeFinset.mpr hab, rfl⟩)
      have h1 : #E_in = #G'.edgeFinset :=
        card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
      have h2 : #E_out ≤ r * Fintype.card V := by
        calc #E_out ≤ #(I ×ˢ (Finset.univ : Finset V)) := card_image_le
          _ = #I * Fintype.card V := by rw [card_product, card_univ]
          _ = r * Fintype.card V := by rw [hI_card]
      have h3 := (card_le_card hsub).trans (card_union_le _ _)
      omega
    let H' := H.induce (W₀ : Set W)
    have hH'_edge : #H'.edgeFinset ≤ #H.edgeFinset := by
      have himg : H'.edgeFinset.image (Sym2.map Subtype.val) ⊆ H.edgeFinset := by
        intro e he
        obtain ⟨e', he', rfl⟩ := mem_image.mp he
        rw [mem_edgeFinset] at he' ⊢
        induction e' with
        | h a b => exact H.mem_edgeSet.mpr (H.mem_edgeSet.mp he')
      have hcard := card_le_card himg
      rwa [card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at hcard
    have hC_bound : 99 * #H'.edgeFinset + r ≤ C := by
      have h99 : 99 * #H'.edgeFinset + r ≤ 99 * #H.edgeFinset + r := by omega
      suffices hmain : 99 * #H.edgeFinset + r ≤ C by omega
      by_cases hr1 : r ≤ #H.edgeFinset + 1
      · omega
      · push Not at hr1
        by_cases hm0 : #H.edgeFinset = 0
        · rw [hm0, mul_zero, zero_add]
          have hw_le_cube : Fintype.card W ≤ 2 * Fintype.card W ^ 3 + 1 := by
            rcases Nat.eq_zero_or_pos (Fintype.card W) with h0 | hpos
            · simp [h0]
            · have : 1 ≤ Fintype.card W * Fintype.card W := Nat.mul_pos hpos hpos
              calc Fintype.card W ≤ Fintype.card W * (Fintype.card W * Fintype.card W) :=
                    Nat.le_mul_of_pos_right _ this
                _ = Fintype.card W ^ 3 := by rw [pow_succ, pow_two, Nat.mul_assoc]
                _ ≤ 2 * Fintype.card W ^ 3 + 1 := by omega
          omega
        · have hm_pos : 1 ≤ #H.edgeFinset := by omega
          obtain ⟨e₀, he₀⟩ := card_pos.mp hm_pos
          have hr_le_sub : r + 2 ≤ Fintype.card W := by
            induction e₀ using Sym2.ind with
            | _ a b =>
              have hab : H.Adj a b := H.mem_edgeSet.mp (mem_edgeFinset.mp he₀)
              have haW₀ : a ∈ W₀ := mem_filter.mpr ⟨mem_univ _, by
                rw [← card_neighborFinset_eq_degree]
                exact card_pos.mpr ⟨b, (mem_neighborFinset H a b).mpr hab⟩⟩
              have hbW₀ : b ∈ W₀ := mem_filter.mpr ⟨mem_univ _, by
                rw [← card_neighborFinset_eq_degree]
                exact card_pos.mpr ⟨a, (mem_neighborFinset H b a).mpr hab.symm⟩⟩
              have hdisj : Disjoint I_W {a, b} := by
                rw [Finset.disjoint_left]
                intro w hwI hwp
                have hw_not : w ∉ W₀ := (mem_sdiff.mp hwI).2
                simp only [mem_insert, mem_singleton] at hwp
                rcases hwp with rfl | rfl <;> exact hw_not (by assumption)
              have hunion := card_le_univ (I_W ∪ {a, b})
              rw [card_union_of_disjoint hdisj, card_pair hab.ne] at hunion
              exact hunion
          by_cases hW8 : Fintype.card W ≤ 7
          · have h1 : Fintype.card W = 0 ∨ Fintype.card W = 1 ∨ Fintype.card W = 2 ∨
                Fintype.card W = 3 ∨ Fintype.card W = 4 ∨ Fintype.card W = 5 ∨
                Fintype.card W = 6 ∨ Fintype.card W = 7 := by omega
            rcases h1 with h | h | h | h | h | h | h | h <;>
              (rw [h] at hr_le_sub hC1; omega)
          · have hW8' : 8 ≤ Fintype.card W := by omega
            have h100 : 100 * Fintype.card W ≤ 2 * Fintype.card W ^ 3 := by
              have hsq : 64 ≤ Fintype.card W * Fintype.card W := Nat.mul_le_mul hW8' hW8'
              calc 100 * Fintype.card W ≤ 2 * 64 * Fintype.card W := by omega
                _ ≤ 2 * (Fintype.card W * Fintype.card W) * Fintype.card W :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hsq)
                _ = 2 * Fintype.card W ^ 3 := by
                  rw [pow_succ, pow_two, Nat.mul_assoc, Nat.mul_assoc]
            have h99_lt : 99 * #H.edgeFinset + r ≤ 100 * Fintype.card W := by omega
            omega
    have hG'_edge : 99 * #H'.edgeFinset * Fintype.card (S : Set V) < #G'.edgeFinset := by
      have h1 : r * Fintype.card V + (C - r) * Fintype.card V = C * Fintype.card V := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : r ≤ C)]
      have h2 : (C - r) * Fintype.card V < #G'.edgeFinset := by omega
      have hS_coe : Fintype.card (S : Set V) = #S := Fintype.card_coe S
      have h3 : 99 * #H'.edgeFinset * Fintype.card (S : Set V) ≤ (C - r) * Fintype.card V := by
        rw [hS_coe, hS_card]
        exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
      exact lt_of_le_of_lt h3 h2
    have hH'_iso : ∀ w : (W₀ : Set W), ∃ u : (W₀ : Set W), H'.Adj w u := by
      rintro ⟨w, hw⟩
      have hdeg_pos : 0 < H.degree w := (mem_filter.mp hw).2
      rw [← card_neighborFinset_eq_degree] at hdeg_pos
      obtain ⟨u, hu⟩ := card_pos.mp hdeg_pos
      have hwu : H.Adj w u := (mem_neighborFinset H w u).mp hu
      have huW₀ : u ∈ W₀ := mem_filter.mpr ⟨mem_univ _, by
        rw [← card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨w, (mem_neighborFinset H u w).mpr hwu.symm⟩⟩
      exact ⟨⟨u, huW₀⟩, hwu⟩
    have h_sub_H' : H'.IsTopologicalMinor G' := by
      by_contra hnot
      exact (card_edgeFinset_le_of_not_isTopologicalMinor_of_no_isolated hH'_iso hnot).not_gt
        hG'_edge
    obtain ⟨f', hf'_inj, P', hP'_symm, hP'_path, hP'_avoid, hP'_disj⟩ := h_sub_H'
    have hI_card_eq : Fintype.card (I_W : Set W) = Fintype.card (I : Set V) := by
      change Fintype.card I_W = Fintype.card I
      rw [Fintype.card_coe, Fintype.card_coe, hI_card]
    let eIso := Fintype.equivOfCardEq hI_card_eq
    let f : W → V := fun w ↦
      if hw : w ∈ W₀ then (f' ⟨w, hw⟩).1
      else (eIso ⟨w, mem_sdiff.mpr ⟨mem_univ _, hw⟩⟩).1
    have hf_inj : Function.Injective f := by
      intro w₁ w₂ hw
      dsimp [f] at hw
      split_ifs at hw with h1 h2 h2
      · exact congrArg Subtype.val (hf'_inj (Subtype.ext hw))
      · have hS1 : (f' ⟨w₁, h1⟩).1 ∈ S := (f' ⟨w₁, h1⟩).2
        have hI2 : (eIso ⟨w₂, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩).1 ∈ I :=
          (eIso ⟨w₂, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩).2
        exact False.elim ((mem_sdiff.mp hS1).2 (hw ▸ hI2))
      · have hS2 : (f' ⟨w₂, h2⟩).1 ∈ S := (f' ⟨w₂, h2⟩).2
        have hI1 : (eIso ⟨w₁, mem_sdiff.mpr ⟨mem_univ _, h1⟩⟩).1 ∈ I :=
          (eIso ⟨w₁, mem_sdiff.mpr ⟨mem_univ _, h1⟩⟩).2
        exact False.elim ((mem_sdiff.mp hS2).2 (hw.symm ▸ hI1))
      · have := eIso.injective (Subtype.ext hw)
        exact congrArg Subtype.val this
    have hadj_W₀ : ∀ {u v : W}, H.Adj u v → u ∈ W₀ ∧ v ∈ W₀ := fun {u v} huv ↦
      ⟨mem_filter.mpr ⟨mem_univ _, by
        rw [← card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨v, (mem_neighborFinset H u v).mpr huv⟩⟩,
       mem_filter.mpr ⟨mem_univ _, by
        rw [← card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨u, (mem_neighborFinset H v u).mpr huv.symm⟩⟩⟩
    have hf_W₀ : ∀ {w : W} (hw : w ∈ W₀), f w = (f' ⟨w, hw⟩).1 := fun hw ↦ by
      dsimp [f]; split_ifs; rfl
    let P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v) := fun u v h ↦
      let hu := (hadj_W₀ h).1
      let hv := (hadj_W₀ h).2
      ((P' (show H'.Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)).map
        ⟨Subtype.val, fun hadj ↦ hadj⟩).copy (hf_W₀ hu).symm (hf_W₀ hv).symm
    refine hfree ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf_inj P ?_ ?_ ?_⟩
    · intro u v h
      dsimp [P]
      rw [Walk.isPath_copy]
      exact (hP'_path _).map Subtype.val_injective
    · intro u v h w hw
      dsimp [P] at hw
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw
      obtain ⟨z, hz, hzf⟩ := hw
      by_cases hw0 : w ∈ W₀
      · rw [hf_W₀ hw0] at hzf
        have hzeq : f' ⟨w, hw0⟩ = z := Subtype.ext hzf.symm
        rcases hP'_avoid _ ⟨w, hw0⟩ (hzeq ▸ hz) with hzu | hzv
        · exact Or.inl (congrArg Subtype.val hzu)
        · exact Or.inr (congrArg Subtype.val hzv)
      · have hI : f w ∈ I := by
          dsimp [f]; split_ifs
          exact (eIso ⟨w, mem_sdiff.mpr ⟨mem_univ _, hw0⟩⟩).2
        have hS : z.1 ∈ S := z.2
        have hzf' : z.1 = f w := hzf
        exact False.elim ((mem_sdiff.mp hS).2 (hzf' ▸ hI))
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
      dsimp [P] at hz₁ hz₂
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz₁ hz₂
      obtain ⟨z₁, hz₁', rfl⟩ := hz₁
      obtain ⟨z₂, hz₂', hzz⟩ := hz₂
      have hzeq : z₁ = z₂ := Subtype.ext hzz.symm
      have hne' : s((⟨u₁, (hadj_W₀ h₁).1⟩ : (W₀ : Set W)), ⟨v₁, (hadj_W₀ h₁).2⟩) ≠
          s((⟨u₂, (hadj_W₀ h₂).1⟩ : (W₀ : Set W)), ⟨v₂, (hadj_W₀ h₂).2⟩) := by
        intro heq
        apply hne
        rcases Sym2.eq_iff.mp heq with ⟨h_1, h_2⟩ | ⟨h_1, h_2⟩
        · have hu : u₁ = u₂ := congrArg Subtype.val h_1
          have hv : v₁ = v₂ := congrArg Subtype.val h_2
          rw [hu, hv]
        · have hu : u₁ = v₂ := congrArg Subtype.val h_1
          have hv : v₁ = u₂ := congrArg Subtype.val h_2
          rw [hu, hv, Sym2.eq_swap]
      have hd := hP'_disj _ _ hne' z₁ hz₁' (hzeq ▸ hz₂')
      refine ⟨?_, ?_⟩
      · rcases hd.1 with h | h
        · exact Or.inl (hf_W₀ (hadj_W₀ h₁).1 ▸ congrArg Subtype.val h)
        · exact Or.inr (hf_W₀ (hadj_W₀ h₁).2 ▸ congrArg Subtype.val h)
      · rcases hd.2 with h | h
        · exact Or.inl (hf_W₀ (hadj_W₀ h₂).1 ▸ congrArg Subtype.val h)
        · exact Or.inr (hf_W₀ (hadj_W₀ h₂).2 ▸ congrArg Subtype.val h)

end SubdivisionDensity

section Witnesses

/-- Nontrivial base case: $K_4$ is $2$-linked. -/
theorem isLinked_completeGraph_fin4_two : IsLinked 2 (⊤ : SimpleGraph (Fin 4)) :=
  isLinked_top 2 (by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast (by decide : 2 * 2 ≤ Fintype.card (Fin 4)))

/-- Sharpness witness: $C_4$ is $2$-regular on $4$ vertices and is not $2$-linked
(the opposite pairs `(0, 2)` and `(1, 3)` cannot be joined by vertex-disjoint paths). -/
theorem not_isLinked_cycleGraph_fin4_two : ¬ IsLinked 2 (cycleGraph 4) := by
  intro h
  let fFun : Fin 2 ⊕ Fin 2 → Fin 4
    | .inl 0 => 0
    | .inl 1 => 1
    | .inr 0 => 2
    | .inr 1 => 3
  have hf_inj : Function.Injective fFun := by decide
  obtain ⟨P, -, hdisj⟩ := h.2 ⟨fFun, hf_inj⟩
  have hdisj01 := hdisj (by decide : (0 : Fin 2) ≠ 1)
  have h1_in_P0 : (1 : Fin 4) ∈ (P 0).support ∨ (3 : Fin 4) ∈ (P 0).support := by
    have hadj : ∀ b : Fin 4, (cycleGraph 4).Adj 0 b → b = 1 ∨ b = 3 := by decide
    match hP0 : P 0 with
    | .cons h0b _ =>
      rcases hadj _ h0b with rfl | rfl
      · exact Or.inl (by simp [Walk.support_cons])
      · exact Or.inr (by simp [Walk.support_cons])
  have h1_in_P1 : (1 : Fin 4) ∈ (P 1).support := (P 1).start_mem_support
  have h3_in_P1 : (3 : Fin 4) ∈ (P 1).support := (P 1).end_mem_support
  rcases h1_in_P0 with h1 | h3
  · exact List.disjoint_left.mp hdisj01 h1 h1_in_P1
  · exact List.disjoint_left.mp hdisj01 h3 h3_in_P1

/-- Hypothesis-sharpness counterexample for
`SimpleGraph.card_edgeFinset_le_of_not_isTopologicalMinor_of_no_isolated`: without the no-isolated-
vertices hypothesis on $H$, $H = 3K_1$ and $G = K_2$ satisfy $\neg(H \preceq_{\mathrm{top}} G)$
while $|E(G)| = 1 > 0 = 100\,|E(H)|\,|V(G)|$. -/
theorem not_card_edgeFinset_le_hundred_mul_of_isolated :
    ¬ (⊥ : SimpleGraph (Fin 3)).IsTopologicalMinor (⊤ : SimpleGraph (Fin 2)) ∧
      100 * #(⊥ : SimpleGraph (Fin 3)).edgeFinset * Fintype.card (Fin 2) <
        #(⊤ : SimpleGraph (Fin 2)).edgeFinset := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, -⟩
    have hle : Fintype.card (Fin 3) ≤ Fintype.card (Fin 2) := Fintype.card_le_of_injective f hf
    simp at hle
  · rw [edgeFinset_bot, Finset.card_empty, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    simp

end Witnesses

end SimpleGraph
