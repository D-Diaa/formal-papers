/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ReverseSidorenko.KernelInequality

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Graphical Brascamp–Lieb and Triangle-Free Reverse Sidorenko Inequalities

This module proves under standard Lean axioms the finite graphical Brascamp–Lieb inequality and
weighted triangle-free reverse Sidorenko theorem of Sah, Sawhney, Stoner, and Zhao
(*Inventiones Mathematicae* **221** (2020), 665–711, Theorems 1.12 and 1.9):

1. **Edge-kernel partition functions and complete-bipartite edge factors
   (`\label{def:rs_tf_kernel_hom}`)**:
   - `SimpleGraph.edgeKernelWeight`, `SimpleGraph.kernelHomCount`, and
     `SimpleGraph.edgeBicliqueFactor`: orientation-free edge-kernel homomorphism counts and local
     complete-bipartite degree factors, with constant-matrix bridge
     `SimpleGraph.kernelHomCount_matrix_eq`.
2. **Global maximum-degree vertex-deletion induction and `d`-regular consequence
   (`\label{thm:rs_tf_graphical_bl}`, `\label{cor:rs_tf_regular_matrix}`)**:
   - `SimpleGraph.kernelHomCount_le_prod_edgeBicliqueFactor_of_cliqueFree_three`: Theorem 1.12 of
     Sah–Sawhney–Stoner–Zhao (2020) on finite triangle-free simple graphs without isolated vertices.
   - `SimpleGraph.isRegularOfDegree_matrixHomCount_pow_le_of_cliqueFree_three`: cleared-exponent
     `d`-regular weighted triangle-free reverse Sidorenko inequality (Theorem 1.9).

## Main declarations

* `SimpleGraph.edgeKernelWeight`, `SimpleGraph.edgeKernelWeight_eq_prod`,
  `SimpleGraph.kernelHomCount`, `SimpleGraph.kernelHomCount_matrix_eq`,
  `SimpleGraph.edgeBicliqueFactor`, `SimpleGraph.edgeBicliqueFactor_mk_of_symm`
* `SimpleGraph.kernelHomCount_le_prod_edgeBicliqueFactor_of_cliqueFree_three`
* `SimpleGraph.isRegularOfDegree_matrixHomCount_pow_le_of_cliqueFree_three`
-/

open scoped BigOperators

namespace SimpleGraph

public section KernelBrascampLieb

/-- Orientation-free multiplicative edge weight of `φ : U → V` with respect to an edge kernel
`f : U → U → V → V → ℝ`. -/
noncomputable def edgeKernelWeight {U V : Type*} [Fintype U] (H : SimpleGraph U)
    (f : U → U → V → V → ℝ) (φ : U → V) : ℝ := by
  classical
  exact ∏ e ∈ H.edgeFinset,
    Sym2.lift ⟨fun u v ↦ (f u v (φ u) (φ v) + f v u (φ v) (φ u)) / 2, fun _ _ ↦ by ring⟩ e

/-- Under `[DecidableRel H.Adj]`, `SimpleGraph.edgeKernelWeight` unfolds to the product over
`H.edgeFinset`. -/
lemma edgeKernelWeight_eq_prod {U V : Type*} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (f : U → U → V → V → ℝ) (φ : U → V) :
    H.edgeKernelWeight f φ =
      ∏ e ∈ H.edgeFinset,
        Sym2.lift
          ⟨fun u v ↦ (f u v (φ u) (φ v) + f v u (φ v) (φ u)) / 2, fun _ _ ↦ by ring⟩ e := by
  rw [edgeKernelWeight]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext e
  simp [mem_edgeFinset]

/-- Partition function `∑_{φ : U → V} H.edgeKernelWeight f φ` of an edge kernel `f` on `H`. -/
noncomputable def kernelHomCount {U V : Type*} [Fintype U] [Fintype V] (H : SimpleGraph U)
    (f : U → U → V → V → ℝ) : ℝ := by
  classical exact ∑ φ : U → V, H.edgeKernelWeight f φ

private lemma kernelHomCount_eq_sum {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    (H : SimpleGraph U) (f : U → U → V → V → ℝ) :
    H.kernelHomCount f = ∑ φ : U → V, H.edgeKernelWeight f φ := by
  rw [kernelHomCount]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext φ
  simp [@Finset.mem_univ (U → V) _]

/-- Constant-kernel specialization: `H.kernelHomCount (fun _ _ x y ↦ W x y)` equals
`H.matrixHomCount W`. -/
@[simp]
theorem kernelHomCount_matrix_eq {U V : Type*} [Fintype U] [Fintype V] (H : SimpleGraph U)
    (W : Matrix V V ℝ) :
    H.kernelHomCount (fun _ _ x y ↦ W x y) = H.matrixHomCount W := by
  classical
  rw [H.kernelHomCount_eq_sum, H.matrixHomCount_eq_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [H.edgeKernelWeight_eq_prod, H.matrixHomWeight_eq_prod_edgeFinset]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => rfl

/-- Orientation-free local complete-bipartite bound factor
`bicliqueKernelCount (d_u) (d_v) (f u v) ^ (1 / (d_u * d_v))` on an unordered pair `Sym2 U`. -/
noncomputable def edgeBicliqueFactor {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) [DecidableRel H.Adj] (f : U → U → V → V → ℝ) : Sym2 U → ℝ :=
  Sym2.lift
    ⟨fun u v ↦
      ((bicliqueKernelCount (H.degree u) (H.degree v) (f u v)) ^
          (1 / ((H.degree u : ℝ) * (H.degree v : ℝ))) +
        (bicliqueKernelCount (H.degree v) (H.degree u) (f v u)) ^
          (1 / ((H.degree v : ℝ) * (H.degree u : ℝ)))) / 2,
     fun _ _ ↦ by ring⟩

/-- On a symmetric kernel `f`, `H.edgeBicliqueFactor f s(u, v)` equals
`bicliqueKernelCount (H.degree u) (H.degree v) (f u v) ^ (1 / (H.degree u * H.degree v))`. -/
lemma edgeBicliqueFactor_mk_of_symm {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) [DecidableRel H.Adj] {f : U → U → V → V → ℝ}
    (hf_symm : ∀ u v x y, f u v x y = f v u y x) (u v : U) :
    H.edgeBicliqueFactor f s(u, v) =
      (bicliqueKernelCount (H.degree u) (H.degree v) (f u v)) ^
        (1 / ((H.degree u : ℝ) * (H.degree v : ℝ))) := by
  change ((bicliqueKernelCount (H.degree u) (H.degree v) (f u v)) ^
      (1 / ((H.degree u : ℝ) * (H.degree v : ℝ))) +
    (bicliqueKernelCount (H.degree v) (H.degree u) (f v u)) ^
      (1 / ((H.degree v : ℝ) * (H.degree u : ℝ)))) / 2 = _
  have hswap : f v u = Function.swap (f u v) := funext fun y ↦ funext fun x ↦ hf_symm v u y x
  rw [hswap, ← bicliqueKernelCount_swap, mul_comm (H.degree v : ℝ) (H.degree u : ℝ)]
  ring

private lemma prod_sym2_vertex_mul {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset (Sym2 α)) (hloopless : ∀ e ∈ s, ¬ e.IsDiag) (wt : α → ℝ) :
    (∏ e ∈ s, Sym2.lift ⟨fun a b ↦ wt a * wt b, fun _ _ ↦ by ring⟩ e) =
      ∏ a : α, (wt a) ^ (s.filter fun e ↦ a ∈ e).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert e s he ih =>
    have hdiag_e : ¬ e.IsDiag := hloopless e (Finset.mem_insert_self e s)
    have ih' := ih fun e' he' ↦ hloopless e' (Finset.mem_insert_of_mem he')
    rw [Finset.prod_insert he, ih']
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := mt Sym2.mk_isDiag_iff.mpr hdiag_e
      have hcard : ∀ a : α,
          ((insert s(u, v) s).filter fun e' ↦ a ∈ e').card =
            (if a = u ∨ a = v then 1 else 0) + (s.filter fun e' ↦ a ∈ e').card := fun a ↦ by
        rw [Finset.filter_insert]
        by_cases hmem : a ∈ s(u, v)
        · have hor : a = u ∨ a = v := Sym2.mem_iff.mp hmem
          have hnot_filt : s(u, v) ∉ s.filter (fun e' ↦ a ∈ e') :=
            fun hf ↦ he (Finset.mem_of_mem_filter _ hf)
          simp only [hmem, hor, ↓reduceIte, Finset.card_insert_of_notMem hnot_filt, add_comm]
        · have hnor : ¬ (a = u ∨ a = v) := fun hor ↦ hmem (Sym2.mem_iff.mpr hor)
          simp only [hmem, hnor, ↓reduceIte, zero_add]
      simp_rw [hcard, pow_add]
      rw [Finset.prod_mul_distrib]
      congr 1
      have hite :
          (∏ a : α, (wt a) ^ (if a = u ∨ a = v then 1 else 0)) =
            ∏ a ∈ ({u, v} : Finset α), wt a := by
        have h1 :
            (∏ a : α, (wt a) ^ (if a = u ∨ a = v then 1 else 0)) =
              ∏ a : α, if a ∈ ({u, v} : Finset α) then wt a else 1 :=
          Finset.prod_congr rfl fun a _ ↦ by
            by_cases h : a = u ∨ a = v <;> simp [h]
        rw [h1, ← Finset.prod_filter]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext a
        simp
      rw [hite, Finset.prod_pair huv]
      rfl

/-- **Finite Graphical Brascamp–Lieb Inequality for Triangle-Free Graphs** (Sah, Sawhney, Stoner,
and Zhao, *Invent. Math.* **221** (2020), Theorem 1.12 on finite spaces): for every finite
triangle-free simple graph `H` without isolated vertices and every symmetric nonnegative edge kernel
`f : U → U → V → V → ℝ`,
`H.kernelHomCount f ≤ ∏ e ∈ H.edgeFinset, H.edgeBicliqueFactor f e`. -/
theorem kernelHomCount_le_prod_edgeBicliqueFactor_of_cliqueFree_three.{u, v}
    {U : Type u} {V : Type v} [Fintype U] [Fintype V] (H : SimpleGraph U) [DecidableRel H.Adj]
    (htri : H.CliqueFree 3) (hdeg_pos : ∀ u : U, 1 ≤ H.degree u)
    {f : U → U → V → V → ℝ} (hf_symm : ∀ u v x y, f u v x y = f v u y x)
    (hf_nn : ∀ u v x y, 0 ≤ f u v x y) :
    H.kernelHomCount f ≤ ∏ e ∈ H.edgeFinset, H.edgeBicliqueFactor f e := by
  classical
  suffices hmain : ∀ (k : ℕ) {U' : Type u} [Fintype U'] (hk : Fintype.card U' = k)
      (G : SimpleGraph U') [DecidableRel G.Adj],
      G.CliqueFree 3 → (∀ u : U', 1 ≤ G.degree u) →
      ∀ {g : U' → U' → V → V → ℝ},
        (∀ u v x y, g u v x y = g v u y x) → (∀ u v x y, 0 ≤ g u v x y) →
        G.kernelHomCount g ≤ ∏ e ∈ G.edgeFinset, G.edgeBicliqueFactor g e from
    hmain (Fintype.card U) rfl H htri hdeg_pos hf_symm hf_nn
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U' _ hk G _ hG_tri hG_deg g hg_symm hg_nn
    rcases isEmpty_or_nonempty U' with hU'_empty | hU'_ne
    · have hemp : G.edgeFinset = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        induction e using Sym2.ind with | _ u _ => exact isEmptyElim u
      rw [G.kernelHomCount_eq_sum, Finset.univ_unique, Finset.sum_singleton,
        G.edgeKernelWeight_eq_prod, hemp, Finset.prod_empty, Finset.prod_empty]
    · rcases isEmpty_or_nonempty V with hV_empty | hV_ne
      · have hfun_empty : IsEmpty (U' → V) := ⟨fun φ ↦ isEmptyElim (φ (Classical.arbitrary U'))⟩
        rw [G.kernelHomCount_eq_sum, Finset.univ_eq_empty, Finset.sum_empty]
        refine Finset.prod_nonneg fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          rw [edgeBicliqueFactor_mk_of_symm G hg_symm]
          exact Real.rpow_nonneg (bicliqueKernelCount_nonneg _ _ (hg_nn u v)) _
      · obtain ⟨w, _, hw_max⟩ :=
          Finset.exists_max_image Finset.univ (fun u : U' ↦ G.degree u) Finset.univ_nonempty
        let Δ : ℕ := G.degree w
        have hΔ_pos : 1 ≤ Δ := hG_deg w
        have hdeg_le_Δ : ∀ u : U', G.degree u ≤ Δ := fun u ↦ hw_max u (Finset.mem_univ u)
        let Nw : Finset U' := G.neighborFinset w
        have hw_not_Nw : w ∉ Nw := G.notMem_neighborFinset_self w
        have hNw_card : Nw.card = Δ := G.card_neighborFinset_eq_degree w
        have hNw_indep : ∀ u₁ ∈ Nw, ∀ u₂ ∈ Nw, ¬ G.Adj u₁ u₂ := by
          intro u₁ hu₁ u₂ hu₂ hadj
          have hwu₁ : G.Adj w u₁ := (G.mem_neighborFinset w u₁).mp hu₁
          have hwu₂ : G.Adj w u₂ := (G.mem_neighborFinset w u₂).mp hu₂
          have hne_wu₁ : w ≠ u₁ := hwu₁.ne
          have hne_wu₂ : w ≠ u₂ := hwu₂.ne
          have hne_12 : u₁ ≠ u₂ := hadj.ne
          refine hG_tri {w, u₁, u₂} ⟨?_, ?_⟩
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact False.elim (hab rfl)
            · exact hwu₁
            · exact hwu₂
            · exact hwu₁.symm
            · exact False.elim (hab rfl)
            · exact hadj
            · exact hwu₂.symm
            · exact hadj.symm
            · exact False.elim (hab rfl)
          · rw [Finset.card_insert_of_notMem (by simp [hne_wu₁, hne_wu₂]),
              Finset.card_pair hne_12]
        let N1 : Finset U' := Nw.filter fun u ↦ G.degree u = 1
        let N2 : Finset U' := Nw.filter fun u ↦ 2 ≤ G.degree u
        have hN12_disj : Disjoint N1 N2 :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hN12_union : N1 ∪ N2 = Nw := by
          ext u
          simp only [N1, N2, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
          · intro hu
            have hdu := hG_deg u
            by_cases h1 : G.degree u = 1
            · exact Or.inl ⟨hu, h1⟩
            · exact Or.inr ⟨hu, by omega⟩
        have hN1_adj_iff : ∀ u ∈ N1, ∀ v : U', G.Adj u v ↔ v = w := by
          intro u hu v
          have hu_Nw : u ∈ Nw := (Finset.mem_filter.mp hu).1
          have hdu : G.degree u = 1 := (Finset.mem_filter.mp hu).2
          have hwu : G.Adj u w := ((G.mem_neighborFinset w u).mp hu_Nw).symm
          have hcard1 : (G.neighborFinset u).card = 1 := by
            rw [G.card_neighborFinset_eq_degree u, hdu]
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
          have hw_mem : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hwu
          rw [hz, Finset.mem_singleton] at hw_mem
          subst hw_mem
          rw [← G.mem_neighborFinset u v, hz, Finset.mem_singleton]
        let S' : Finset U' := Finset.univ \ insert w N1
        let R : Finset U' := Finset.univ \ insert w Nw
        have hN2_sub_S' : N2 ⊆ S' := by
          intro u hu
          have hu_Nw : u ∈ Nw := (Finset.mem_filter.mp hu).1
          have hdu : 2 ≤ G.degree u := (Finset.mem_filter.mp hu).2
          simp only [S', N1, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_filter, not_or]
          exact ⟨fun hEq ↦ hw_not_Nw (hEq ▸ hu_Nw), fun ⟨_, h1⟩ ↦ by omega⟩
        have hR_sub_S' : R ⊆ S' := by
          intro u hu
          simp only [R, S', N1, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_filter, not_or] at hu ⊢
          exact ⟨hu.1, fun h ↦ hu.2 h.1⟩
        have hN2_R_disj : Disjoint N2 R := by
          refine Finset.disjoint_left.mpr fun u hu2 huR ↦ ?_
          have hu_Nw : u ∈ Nw := (Finset.mem_filter.mp hu2).1
          simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            not_or] at huR
          exact huR.2 hu_Nw
        have hS'_eq_union : S' = N2 ∪ R := by
          ext u
          simp only [S', R, N1, N2, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_filter, Finset.mem_insert, not_or]
          constructor
          · rintro ⟨huw, hnot1⟩
            by_cases huNw : u ∈ Nw
            · have hdu := hG_deg u
              have hne1 : G.degree u ≠ 1 := fun h1 ↦ hnot1 ⟨huNw, h1⟩
              exact Or.inl ⟨huNw, by omega⟩
            · exact Or.inr ⟨huw, huNw⟩
          · rintro (⟨huNw, hge2⟩ | ⟨huw, huNw⟩)
            · exact ⟨fun hEq ↦ hw_not_Nw (hEq ▸ huNw), fun ⟨_, h1⟩ ↦ by omega⟩
            · exact ⟨huw, fun ⟨h, _⟩ ↦ huNw h⟩
        let G' : SimpleGraph ↥S' := G.comap Subtype.val
        have hS'_card_lt : Fintype.card ↥S' < k := by
          rw [← hk, Fintype.card_coe]
          have hw_not_S' : w ∉ S' := by simp [S']
          exact Finset.card_lt_card
            ⟨Finset.subset_univ S', fun hall ↦ hw_not_S' (hall (Finset.mem_univ w))⟩
        have hG'_tri : G'.CliqueFree 3 := by
          intro c ⟨hcl, hcard⟩
          refine hG_tri (c.map ⟨Subtype.val, Subtype.val_injective⟩)
            ⟨?_, by rw [Finset.card_map, hcard]⟩
          intro x hx y hy hne
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
          exact hcl ha hb fun h ↦ hne (congrArg Subtype.val h)
        have hG'_deg_N2 : ∀ a : ↥S', a.1 ∈ N2 → G'.degree a = G.degree a.1 - 1 := by
          intro a ha2
          have ha_Nw : a.1 ∈ Nw := (Finset.mem_filter.mp ha2).1
          have hwa : G.Adj a.1 w := ((G.mem_neighborFinset w a.1).mp ha_Nw).symm
          have hmap :
              (G'.neighborFinset a).map ⟨Subtype.val, Subtype.val_injective⟩ =
                (G.neighborFinset a.1).erase w := by
            ext v
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset,
              Finset.mem_erase]
            constructor
            · rintro ⟨b, hb, rfl⟩
              have hb_ne_w : b.1 ≠ w := by
                have hbS' := b.2
                simp only [S', Finset.mem_sdiff, Finset.mem_insert, not_or] at hbS'
                exact hbS'.2.1
              exact ⟨hb_ne_w, hb⟩
            · rintro ⟨hv_ne_w, hadj⟩
              have hv_not_Nw : v ∉ Nw := fun hvNw ↦ hNw_indep a.1 ha_Nw v hvNw hadj
              have hv_R : v ∈ R := by simp [R, hv_ne_w, hv_not_Nw]
              exact ⟨⟨v, hR_sub_S' hv_R⟩, hadj, rfl⟩
          rw [← G'.card_neighborFinset_eq_degree a, ← Finset.card_map
            ⟨Subtype.val, Subtype.val_injective⟩, hmap,
            Finset.card_erase_of_mem ((G.mem_neighborFinset a.1 w).mpr hwa),
            G.card_neighborFinset_eq_degree a.1]
        have hG'_deg_R : ∀ a : ↥S', a.1 ∈ R → G'.degree a = G.degree a.1 := by
          intro a haR
          have haR' := haR
          simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            not_or] at haR'
          have hmap :
              (G'.neighborFinset a).map ⟨Subtype.val, Subtype.val_injective⟩ =
                G.neighborFinset a.1 := by
            ext v
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset]
            constructor
            · rintro ⟨b, hb, rfl⟩
              exact hb
            · intro hadj
              have hv_ne_w : v ≠ w := fun hEq ↦ haR'.2 ((G.mem_neighborFinset w a.1).mpr
                (hEq ▸ hadj.symm))
              have hv_not_N1 : v ∉ N1 := fun hv1 ↦
                haR'.1 ((hN1_adj_iff v hv1 a.1).mp hadj.symm)
              have hv_S' : v ∈ S' := by simp [S', hv_ne_w, hv_not_N1]
              exact ⟨⟨v, hv_S'⟩, hadj, rfl⟩
          rw [← G'.card_neighborFinset_eq_degree a, ← Finset.card_map
            ⟨Subtype.val, Subtype.val_injective⟩, hmap, G.card_neighborFinset_eq_degree a.1]
        have hG'_deg_pos : ∀ a : ↥S', 1 ≤ G'.degree a := by
          intro a
          have ha_mem : a.1 ∈ N2 ∪ R := hS'_eq_union ▸ a.2
          rcases Finset.mem_union.mp ha_mem with ha2 | haR
          · have h2 : 2 ≤ G.degree a.1 := (Finset.mem_filter.mp ha2).2
            rw [hG'_deg_N2 a ha2]
            omega
          · rw [hG'_deg_R a haR]
            exact hG_deg a.1
        let wt : V → ↥S' → V → ℝ := fun xw a ya ↦
          if a.1 ∈ N2 then (g w a.1 xw ya) ^ (1 / ((G.degree a.1 - 1 : ℕ) : ℝ)) else 1
        let g' : V → ↥S' → ↥S' → V → V → ℝ := fun xw a b ya yb ↦
          wt xw a ya * wt xw b yb * g a.1 b.1 ya yb
        have hwt_nn : ∀ xw a ya, 0 ≤ wt xw a ya := fun xw a ya ↦ by
          dsimp only [wt]
          split_ifs
          · exact Real.rpow_nonneg (hg_nn w a.1 xw ya) _
          · norm_num
        have hg'_symm : ∀ xw a b ya yb, g' xw a b ya yb = g' xw b a yb ya := fun xw a b ya yb ↦ by
          dsimp only [g']
          rw [hg_symm a.1 b.1 ya yb]
          ring
        have hg'_nn : ∀ xw a b ya yb, 0 ≤ g' xw a b ya yb := fun xw a b ya yb ↦
          mul_nonneg (mul_nonneg (hwt_nn xw a ya) (hwt_nn xw b yb)) (hg_nn a.1 b.1 ya yb)
        have hedge_G_partition :
            G.edgeFinset =
              N1.image (fun u ↦ s(w, u)) ∪
                (N2.image (fun u ↦ s(w, u)) ∪
                  G'.edgeFinset.image (Sym2.map Subtype.val)) := by
          ext e
          induction e using Sym2.ind with
          | _ x y =>
            simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, Finset.mem_image]
            constructor
            · intro hadj
              by_cases hxw : x = w
              · rw [hxw] at hadj ⊢
                have hyNw : y ∈ Nw := (G.mem_neighborFinset w y).mpr hadj
                rcases Finset.mem_union.mp (hN12_union ▸ hyNw) with hy1 | hy2
                · exact Or.inl ⟨y, hy1, rfl⟩
                · exact Or.inr (Or.inl ⟨y, hy2, rfl⟩)
              · by_cases hyw : y = w
                · rw [hyw] at hadj ⊢
                  have hxNw : x ∈ Nw := (G.mem_neighborFinset w x).mpr hadj.symm
                  rcases Finset.mem_union.mp (hN12_union ▸ hxNw) with hx1 | hx2
                  · exact Or.inl ⟨x, hx1, Sym2.eq_swap⟩
                  · exact Or.inr (Or.inl ⟨x, hx2, Sym2.eq_swap⟩)
                · have hxN1 : x ∉ N1 := fun hx1 ↦ hyw ((hN1_adj_iff x hx1 y).mp hadj)
                  have hyN1 : y ∉ N1 := fun hy1 ↦ hxw ((hN1_adj_iff y hy1 x).mp hadj.symm)
                  have hxS' : x ∈ S' := by simp [S', hxw, hxN1]
                  have hyS' : y ∈ S' := by simp [S', hyw, hyN1]
                  exact Or.inr (Or.inr ⟨s(⟨x, hxS'⟩, ⟨y, hyS'⟩), hadj, rfl⟩)
            · rintro (⟨u, hu1, hEq⟩ | ⟨u, hu2, hEq⟩ | ⟨e', he', hEq⟩)
              · have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (Finset.mem_filter.mp hu1).1
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hwu
                · exact hwu.symm
              · have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (Finset.mem_filter.mp hu2).1
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hwu
                · exact hwu.symm
              · induction e' using Sym2.ind with
                | _ a b =>
                  have hab' : G.Adj a.1 b.1 := he'
                  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hab'
                  · exact hab'.symm
        have hdisj_1_2 :
            Disjoint (N1.image fun u ↦ s(w, u)) (N2.image fun u ↦ s(w, u)) := by
          refine Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_image.mp h2
          have hu₁_ne_w : u₁ ≠ w := fun h ↦ hw_not_Nw (h ▸ (Finset.mem_filter.mp hu₁).1)
          rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact Finset.disjoint_left.mp hN12_disj hu₁ hu₂
          · exact hu₁_ne_w rfl
        have hdisj_w_G' :
            ∀ ssub : Finset U', Disjoint (ssub.image fun u ↦ s(w, u))
              (G'.edgeFinset.image (Sym2.map Subtype.val)) := by
          intro ssub
          refine Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨e', _, hEq⟩ := Finset.mem_image.mp h2
          induction e' using Sym2.ind with
          | _ a b =>
            have ha_ne_w : a.1 ≠ w := by
              have ha := a.2; simp only [S', Finset.mem_sdiff, Finset.mem_insert, not_or] at ha
              exact ha.2.1
            have hb_ne_w : b.1 ≠ w := by
              have hb := b.2; simp only [S', Finset.mem_sdiff, Finset.mem_insert, not_or] at hb
              exact hb.2.1
            rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ha_ne_w h1
            · exact hb_ne_w h2
        have hinj_sw : Function.Injective (fun u : U' ↦ s(w, u)) := by
          intro u₁ u₂ hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨rfl, rfl⟩
          · exact h
          · rfl
        have hinj_map : Function.Injective (Sym2.map (Subtype.val : ↥S' → U')) :=
          Sym2.map.injective Subtype.val_injective
        have hZ_decomp :
            G.kernelHomCount g =
              ∑ xw : V, (∏ u ∈ N1, ∑ y : V, g w u xw y) * G'.kernelHomCount (g' xw) := by
          let eqvU : U' ≃ Unit ⊕ (↥N1 ⊕ ↥S') :=
            { toFun := fun u ↦
                if huw : u = w then .inl ()
                else if hu1 : u ∈ N1 then .inr (.inl ⟨u, hu1⟩)
                else .inr (.inr ⟨u, by simp [S', huw, hu1]⟩)
              invFun := fun
                | .inl () => w
                | .inr (.inl u1) => u1.1
                | .inr (.inr uS) => uS.1
              left_inv := fun u ↦ by
                by_cases huw : u = w
                · subst huw; simp
                · by_cases hu1 : u ∈ N1 <;> simp [huw, hu1]
              right_inv := fun x ↦ by
                rcases x with ⟨⟩ | (⟨u1, hu1⟩ | ⟨uS, huS⟩)
                · simp
                · have hne : u1 ≠ w := fun h ↦ hw_not_Nw (h ▸ (Finset.mem_filter.mp hu1).1)
                  simp [hne, hu1]
                · have hS := huS
                  simp only [S', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                    not_or] at hS
                  simp [hS.1, hS.2] }
          let eqvUnit : (Unit → V) ≃ V :=
            { toFun := fun f ↦ f ()
              invFun := fun v _ ↦ v
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          let eqvArr : (U' → V) ≃ V × ((↥N1 → V) × (↥S' → V)) :=
            (Equiv.arrowCongr eqvU (Equiv.refl V)).trans
              ((Equiv.sumArrowEquivProdArrow Unit (↥N1 ⊕ ↥S') V).trans
                (Equiv.prodCongr eqvUnit
                  (Equiv.sumArrowEquivProdArrow ↥N1 ↥S' V)))
          have heqv_w : ∀ (xw : V) (φ1 : ↥N1 → V) (φ' : ↥S' → V),
              eqvArr.symm (xw, (φ1, φ')) w = xw := fun _ _ _ ↦ by
            simp [eqvArr, eqvUnit, eqvU]
          have heqv_N1 : ∀ (xw : V) (φ1 : ↥N1 → V) (φ' : ↥S' → V) (u : ↥N1),
              eqvArr.symm (xw, (φ1, φ')) u.1 = φ1 u := fun _ _ _ u ↦ by
            have hne : u.1 ≠ w := fun h ↦ hw_not_Nw (h ▸ (Finset.mem_filter.mp u.2).1)
            simp [eqvArr, eqvUnit, eqvU, hne, u.2]
          have heqv_S' : ∀ (xw : V) (φ1 : ↥N1 → V) (φ' : ↥S' → V) (a : ↥S'),
              eqvArr.symm (xw, (φ1, φ')) a.1 = φ' a := fun _ _ _ a ↦ by
            have hS := a.2
            simp only [S', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              not_or] at hS
            simp [eqvArr, eqvUnit, eqvU, hS.1, hS.2]
          rw [G.kernelHomCount_eq_sum, ← eqvArr.symm.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun xw _ ↦ ?_
          rw [Fintype.sum_prod_type]
          have hwt_eq : ∀ (φ1 : ↥N1 → V) (φ' : ↥S' → V),
              G.edgeKernelWeight g (eqvArr.symm (xw, (φ1, φ'))) =
                (∏ u : ↥N1, g w u.1 xw (φ1 u)) * G'.edgeKernelWeight (g' xw) φ' :=
            fun φ1 φ' ↦ by
              let φ := eqvArr.symm (xw, (φ1, φ'))
              have hφw : φ w = xw := heqv_w xw φ1 φ'
              have hφ1 : ∀ u : ↥N1, φ u.1 = φ1 u := heqv_N1 xw φ1 φ'
              have hφS : ∀ a : ↥S', φ a.1 = φ' a := heqv_S' xw φ1 φ'
              rw [G.edgeKernelWeight_eq_prod, hedge_G_partition,
                Finset.prod_union (Finset.disjoint_union_right.mpr
                  ⟨hdisj_1_2, hdisj_w_G' N1⟩),
                Finset.prod_union (hdisj_w_G' N2),
                Finset.prod_image hinj_sw.injOn, Finset.prod_image hinj_sw.injOn,
                Finset.prod_image hinj_map.injOn]
              have hp1 :
                  (∏ u ∈ N1, Sym2.lift ⟨fun a b ↦ (g a b (φ a) (φ b) + g b a (φ b) (φ a)) / 2,
                    fun _ _ ↦ by ring⟩ s(w, u)) =
                    ∏ u : ↥N1, g w u.1 xw (φ1 u) := by
                rw [← Finset.prod_coe_sort N1]
                refine Finset.prod_congr rfl fun u _ ↦ ?_
                change (g w u.1 (φ w) (φ u.1) + g u.1 w (φ u.1) (φ w)) / 2 = _
                rw [hg_symm u.1 w, hφw, hφ1 u]
                ring
              have hpG' :
                  G'.edgeKernelWeight (g' xw) φ' =
                    (∏ u ∈ N2, g w u xw (φ u)) *
                      ∏ e' ∈ G'.edgeFinset,
                        Sym2.lift ⟨fun a b ↦ (g a b (φ a) (φ b) + g b a (φ b) (φ a)) / 2,
                          fun _ _ ↦ by ring⟩ (e'.map Subtype.val) := by
                rw [G'.edgeKernelWeight_eq_prod]
                have hsplit_e : ∀ e' ∈ G'.edgeFinset,
                    Sym2.lift
                        ⟨fun a b ↦ (g' xw a b (φ' a) (φ' b) + g' xw b a (φ' b) (φ' a)) / 2,
                          fun _ _ ↦ by ring⟩ e' =
                    Sym2.lift ⟨fun a b ↦ wt xw a (φ' a) * wt xw b (φ' b), fun _ _ ↦ by ring⟩ e' *
                      Sym2.lift ⟨fun a b ↦ (g a b (φ a) (φ b) + g b a (φ b) (φ a)) / 2,
                        fun _ _ ↦ by ring⟩ (e'.map Subtype.val) := fun e' _ ↦ by
                  induction e' using Sym2.ind with
                  | _ a b =>
                    change (g' xw a b (φ' a) (φ' b) + g' xw b a (φ' b) (φ' a)) / 2 =
                      (wt xw a (φ' a) * wt xw b (φ' b)) *
                        ((g a.1 b.1 (φ a.1) (φ b.1) + g b.1 a.1 (φ b.1) (φ a.1)) / 2)
                    dsimp only [g']
                    rw [hφS a, hφS b]
                    ring
                rw [Finset.prod_congr rfl hsplit_e, Finset.prod_mul_distrib]
                congr 1
                have hloopless : ∀ e' ∈ G'.edgeFinset, ¬ e'.IsDiag :=
                  fun e' he' ↦ G'.not_isDiag_of_mem_edgeSet (G'.mem_edgeFinset.mp he')
                rw [prod_sym2_vertex_mul G'.edgeFinset hloopless (fun a ↦ wt xw a (φ' a))]
                have hinc : ∀ a : ↥S',
                    (G'.edgeFinset.filter fun e' ↦ a ∈ e').card = G'.degree a := fun a ↦ by
                  have hfeq :
                      (G'.edgeFinset.filter fun e' ↦ a ∈ e') = G'.incidenceFinset a := by
                    ext e'
                    simp [mem_incidenceFinset, mem_edgeFinset, incidenceSet]
                  rw [hfeq, G'.card_incidenceFinset_eq_degree a]
                simp_rw [hinc]
                have hterm : ∀ a : ↥S',
                    (wt xw a (φ' a)) ^ (G'.degree a) =
                      if a.1 ∈ N2 then g w a.1 xw (φ a.1) else 1 := fun a ↦ by
                  dsimp only [wt]
                  split_ifs with ha2
                  · have h2 : 2 ≤ G.degree a.1 := (Finset.mem_filter.mp ha2).2
                    have hd_eq := hG'_deg_N2 a ha2
                    have hd_pos : (0 : ℝ) < (G.degree a.1 - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
                    rw [hd_eq, ← Real.rpow_natCast _ (G.degree a.1 - 1),
                      ← Real.rpow_mul (hg_nn w a.1 xw (φ' a)),
                      one_div_mul_cancel hd_pos.ne', Real.rpow_one, ← hφS a]
                  · exact one_pow _
                simp_rw [hterm, ← Finset.prod_filter]
                let embN2 : ↥N2 ↪ ↥S' :=
                  ⟨fun u ↦ ⟨u.1, hN2_sub_S' u.2⟩,
                   fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
                have hfilt_eq :
                    (Finset.univ.filter fun a : ↥S' ↦ a.1 ∈ N2) =
                      (Finset.univ : Finset ↥N2).map embN2 := by
                  ext a
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embN2]
                  exact ⟨fun h ↦ ⟨⟨a.1, h⟩, Subtype.ext rfl⟩,
                    fun ⟨u, hu⟩ ↦ hu ▸ u.2⟩
                rw [hfilt_eq, Finset.prod_map]
                exact Finset.prod_coe_sort N2 (fun u ↦ g w u xw (φ u))
              have hp2 :
                  (∏ u ∈ N2, Sym2.lift ⟨fun a b ↦ (g a b (φ a) (φ b) + g b a (φ b) (φ a)) / 2,
                    fun _ _ ↦ by ring⟩ s(w, u)) =
                    ∏ u ∈ N2, g w u xw (φ u) := by
                refine Finset.prod_congr rfl fun u _ ↦ ?_
                change (g w u (φ w) (φ u) + g u w (φ u) (φ w)) / 2 = _
                rw [hg_symm u w, hφw]
                ring
              rw [hp1, hp2, hpG']
          simp_rw [hwt_eq]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul]
          rw [← Finset.mul_sum, ← G'.kernelHomCount_eq_sum,
            (Fintype.prod_sum fun (u : ↥N1) (y : V) ↦ g w u.1 xw y).symm,
            Finset.prod_coe_sort N1 (fun u ↦ ∑ y : V, g w u xw y)]
        have hIH : ∀ xw : V,
            G'.kernelHomCount (g' xw) ≤ ∏ e' ∈ G'.edgeFinset, G'.edgeBicliqueFactor (g' xw) e' :=
          fun xw ↦ ih (Fintype.card ↥S') hS'_card_lt rfl G' hG'_tri hG'_deg_pos
            (hg'_symm xw) (hg'_nn xw)
        let ER : Finset (Sym2 ↥S') :=
          G'.edgeFinset.filter fun e' ↦ ∀ a ∈ e', a.1 ∈ R
        let E_touch : Finset (Sym2 ↥S') :=
          G'.edgeFinset.filter fun e' ↦ ¬ (∀ a ∈ e', a.1 ∈ R)
        have hER_disj : Disjoint ER E_touch :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hER_union : ER ∪ E_touch = G'.edgeFinset := by
          ext e'
          simp only [ER, E_touch, Finset.mem_union, Finset.mem_filter]
          tauto
        let starEdge : (u : U') → (hu : u ∈ N2) → Finset (Sym2 ↥S') := fun u hu ↦
          (G'.neighborFinset ⟨u, hN2_sub_S' hu⟩).image fun b ↦ s(⟨u, hN2_sub_S' hu⟩, b)
        have hE_touch_eq : E_touch = N2.attach.biUnion (fun u ↦ starEdge u.1 u.2) := by
          ext e'
          induction e' using Sym2.ind with
          | _ a b =>
            simp only [E_touch, Finset.mem_filter, mem_edgeFinset, mem_edgeSet,
              Finset.mem_biUnion, Finset.mem_attach, true_and, starEdge, Finset.mem_image,
              mem_neighborFinset]
            constructor
            · rintro ⟨hab, hnotR⟩
              have ha_u : a.1 ∈ N2 ∪ R := hS'_eq_union ▸ a.2
              have hb_u : b.1 ∈ N2 ∪ R := hS'_eq_union ▸ b.2
              rcases Finset.mem_union.mp ha_u with ha2 | haR
              · exact ⟨⟨a.1, ha2⟩, b, hab, rfl⟩
              · rcases Finset.mem_union.mp hb_u with hb2 | hbR
                · exact ⟨⟨b.1, hb2⟩, a, hab.symm, Sym2.eq_swap⟩
                · exfalso
                  apply hnotR
                  intro c hc
                  rcases Sym2.mem_iff.mp hc with rfl | rfl <;> assumption
            · rintro ⟨⟨u, hu2⟩, c, huc, hEq⟩
              have hu_not_R : u ∉ R := Finset.disjoint_left.mp hN2_R_disj hu2
              rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨huc, fun hall ↦ hu_not_R (hall ⟨u, hN2_sub_S' hu2⟩ (Sym2.mem_mk_left _ _))⟩
              · exact ⟨huc.symm,
                  fun hall ↦ hu_not_R (hall ⟨u, hN2_sub_S' hu2⟩ (Sym2.mem_mk_right _ _))⟩
        have hstar_disj :
            Set.PairwiseDisjoint (N2.attach : Set {u // u ∈ N2})
              (fun u ↦ starEdge u.1 u.2) := by
          rintro ⟨u₁, hu₁⟩ _ ⟨u₂, hu₂⟩ _ hne
          refine Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_
          obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨b₂, _, hEq⟩ := Finset.mem_image.mp h2
          have hadj₁ : G.Adj u₁ b₁.1 := (G'.mem_neighborFinset _ b₁).mp hb₁
          have hb₁_not_N2 : b₁.1 ∉ N2 := fun hb₁2 ↦
            hNw_indep u₁ (Finset.mem_filter.mp hu₁).1 b₁.1 (Finset.mem_filter.mp hb₁2).1 hadj₁
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne (Subtype.ext (congrArg Subtype.val h1).symm)
          · exact hb₁_not_N2 (congrArg Subtype.val h1 ▸ hu₂)
        have hER_const : ∀ xw : V, ∀ e' ∈ ER,
            G'.edgeBicliqueFactor (g' xw) e' = G.edgeBicliqueFactor g (e'.map Subtype.val) := by
          intro xw e' he'
          obtain ⟨_, hallR⟩ := Finset.mem_filter.mp he'
          induction e' using Sym2.ind with
          | _ a b =>
            have haR : a.1 ∈ R := hallR a (Sym2.mem_mk_left a b)
            have hbR : b.1 ∈ R := hallR b (Sym2.mem_mk_right a b)
            have ha_not2 : a.1 ∉ N2 := Finset.disjoint_right.mp hN2_R_disj haR
            have hb_not2 : b.1 ∉ N2 := Finset.disjoint_right.mp hN2_R_disj hbR
            have hg'_eq : g' xw a b = g a.1 b.1 := by
              ext ya yb
              simp [g', wt, ha_not2, hb_not2]
            have hmap_ab : s(a, b).map Subtype.val = s(a.1, b.1) := rfl
            rw [edgeBicliqueFactor_mk_of_symm G' (hg'_symm xw),
              hmap_ab, edgeBicliqueFactor_mk_of_symm G hg_symm,
              hG'_deg_R a haR, hG'_deg_R b hbR, hg'_eq]
        let A : U' → V → ℝ := fun u xw ↦
          if hu1 : u ∈ N1 then ∑ y : V, g w u xw y
          else if hu2 : u ∈ N2 then
            ∏ b ∈ G'.neighborFinset ⟨u, hN2_sub_S' hu2⟩,
              G'.edgeBicliqueFactor (g' xw) s(⟨u, hN2_sub_S' hu2⟩, b)
          else 1
        have hA_nn : ∀ u ∈ Nw, ∀ xw : V, 0 ≤ A u xw := by
          intro u _ xw
          dsimp only [A]
          split_ifs with hu1 hu2
          · exact Finset.sum_nonneg fun y _ ↦ hg_nn w u xw y
          · refine Finset.prod_nonneg fun b _ ↦ ?_
            rw [edgeBicliqueFactor_mk_of_symm G' (hg'_symm xw)]
            exact Real.rpow_nonneg (bicliqueKernelCount_nonneg _ _ (hg'_nn xw _ b)) _
          · norm_num
        have hstep_xw : ∀ xw : V,
            (∏ u ∈ N1, ∑ y : V, g w u xw y) * G'.kernelHomCount (g' xw) ≤
              (∏ e' ∈ ER, G.edgeBicliqueFactor g (e'.map Subtype.val)) *
                ∏ u ∈ Nw, A u xw := fun xw ↦ by
          have h1 :
              (∏ u ∈ N1, ∑ y : V, g w u xw y) * G'.kernelHomCount (g' xw) ≤
                (∏ u ∈ N1, ∑ y : V, g w u xw y) *
                  ∏ e' ∈ G'.edgeFinset, G'.edgeBicliqueFactor (g' xw) e' :=
            mul_le_mul_of_nonneg_left (hIH xw)
              (Finset.prod_nonneg fun u _ ↦ Finset.sum_nonneg fun y _ ↦ hg_nn w u xw y)
          refine h1.trans (le_of_eq ?_)
          rw [← hER_union, Finset.prod_union hER_disj, Finset.prod_congr rfl (hER_const xw),
            hE_touch_eq, Finset.prod_biUnion hstar_disj, ← hN12_union,
            Finset.prod_union hN12_disj]
          have hpN1 : (∏ u ∈ N1, A u xw) = ∏ u ∈ N1, ∑ y : V, g w u xw y :=
            Finset.prod_congr rfl fun u hu1 ↦ by simp [A, hu1]
          have hpN2 :
              (∏ u ∈ N2, A u xw) =
                ∏ u ∈ N2.attach, ∏ e' ∈ starEdge u.1 u.2, G'.edgeBicliqueFactor (g' xw) e' := by
            rw [← Finset.prod_attach N2 (fun u ↦ A u xw)]
            refine Finset.prod_congr rfl fun ⟨u, hu2⟩ _ ↦ ?_
            have hnot1 : u ∉ N1 := Finset.disjoint_right.mp hN12_disj hu2
            simp only [A, starEdge, hnot1, hu2, ↓reduceDIte]
            have hinj_b :
                Function.Injective (fun b : ↥S' ↦ s((⟨u, hN2_sub_S' hu2⟩ : ↥S'), b)) := by
              intro b₁ b₂ hEq
              rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
              · exact h
              · exact h2.trans h1
            rw [Finset.prod_image hinj_b.injOn]
          rw [hpN1, hpN2]
          ring
        have hZ_le_sum :
            G.kernelHomCount g ≤
              (∏ e' ∈ ER, G.edgeBicliqueFactor g (e'.map Subtype.val)) *
                ∑ xw : V, ∏ u ∈ Nw, A u xw := by
          rw [hZ_decomp, Finset.mul_sum]
          exact Finset.sum_le_sum fun xw _ ↦ hstep_xw xw
        have hNw_ne : Nw.Nonempty := Finset.card_pos.mp (by omega)
        have hhold_Nw := Finset.sum_prod_le_prod_sum_pow_rpow (Finset.univ : Finset V) hNw_ne A
          (fun u hu _ _ ↦ hA_nn u hu _)
        rw [hNw_card] at hhold_Nw
        have hbound_N1 : ∀ u ∈ N1,
            (∑ xw : V, (A u xw) ^ Δ) ^ (1 / (Δ : ℝ)) = G.edgeBicliqueFactor g s(w, u) := by
          intro u hu1
          have hdu1 : G.degree u = 1 := (Finset.mem_filter.mp hu1).2
          have hA_eq : ∀ xw : V, A u xw = ∑ y : V, g w u xw y := fun xw ↦ by simp [A, hu1]
          simp_rw [hA_eq]
          rw [edgeBicliqueFactor_mk_of_symm G hg_symm w u]
          change (∑ xw : V, (∑ y : V, g w u xw y) ^ Δ) ^ (1 / (Δ : ℝ)) =
            (bicliqueKernelCount Δ (G.degree u) (g w u)) ^ (1 / ((Δ : ℝ) * (G.degree u : ℝ)))
          rw [hdu1, Nat.cast_one, mul_one]
          congr 1
          rw [bicliqueKernelCount_def]
          let e1 : V ≃ (Fin 1 → V) :=
            { toFun := fun x _ ↦ x
              invFun := fun h ↦ h 0
              left_inv := fun _ ↦ rfl
              right_inv := fun h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ rfl }
          rw [← e1.sum_comp]
          refine Finset.sum_congr rfl fun xw _ ↦
            congrArg (· ^ Δ) (Finset.sum_congr rfl fun y _ ↦ ?_)
          rw [Fin.prod_univ_one]
          rfl
        have hbound_N2 : ∀ u (hu2 : u ∈ N2),
            (∑ xw : V, (A u xw) ^ Δ) ^ (1 / (Δ : ℝ)) ≤
              G.edgeBicliqueFactor g s(w, u) *
                ∏ b ∈ G'.neighborFinset ⟨u, hN2_sub_S' hu2⟩,
                  G.edgeBicliqueFactor g s(u, b.1) := by
          intro u hu2
          let uS : ↥S' := ⟨u, hN2_sub_S' hu2⟩
          let γ : ℕ := G.degree u
          have hγ : 2 ≤ γ := (Finset.mem_filter.mp hu2).2
          have hnot1 : u ∉ N1 := Finset.disjoint_right.mp hN12_disj hu2
          let Nu' : Finset ↥S' := G'.neighborFinset uS
          have hNu'_card : Nu'.card = γ - 1 := by
            rw [G'.card_neighborFinset_eq_degree uS, hG'_deg_N2 uS hu2]
          have hNu'_ne : Nu'.Nonempty := Finset.card_pos.mp (by omega)
          have hA_u : ∀ xw : V,
              (A u xw) ^ Δ =
                ∏ b ∈ Nu', (G'.edgeBicliqueFactor (g' xw) s(uS, b)) ^ Δ := fun xw ↦ by
            simp only [A, hnot1, hu2, ↓reduceDIte]
            exact (Finset.prod_pow Nu' Δ _).symm
          simp_rw [hA_u]
          have hhold_u := Finset.sum_prod_le_prod_sum_pow_rpow (Finset.univ : Finset V) hNu'_ne
            (fun b xw ↦ (G'.edgeBicliqueFactor (g' xw) s(uS, b)) ^ Δ)
            (fun b _ xw _ ↦ pow_nonneg (by
              rw [edgeBicliqueFactor_mk_of_symm G' (hg'_symm xw)]
              exact Real.rpow_nonneg (bicliqueKernelCount_nonneg _ _ (hg'_nn xw uS b)) _) Δ)
          rw [hNu'_card] at hhold_u
          have hΔ_pos_r : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ_pos
          have hγ_pos_r : (0 : ℝ) < γ := Nat.cast_pos.mpr (by omega)
          have hγ1_pos_r : (0 : ℝ) < (γ - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
          have hhold_u_rpow := Real.rpow_le_rpow
            (Finset.sum_nonneg fun xw _ ↦ Finset.prod_nonneg fun b _ ↦ pow_nonneg (by
              rw [edgeBicliqueFactor_mk_of_symm G' (hg'_symm xw)]
              exact Real.rpow_nonneg (bicliqueKernelCount_nonneg _ _ (hg'_nn xw uS b)) _) Δ)
            hhold_u (by positivity : (0 : ℝ) ≤ 1 / (Δ : ℝ))
          rw [← Real.finsetProd_rpow Nu' _ fun b _ ↦ Real.rpow_nonneg
            (Finset.sum_nonneg fun xw _ ↦ pow_nonneg (pow_nonneg (by
              rw [edgeBicliqueFactor_mk_of_symm G' (hg'_symm xw)]
              exact Real.rpow_nonneg (bicliqueKernelCount_nonneg _ _ (hg'_nn xw uS b)) _) Δ)
              (γ - 1)) _] at hhold_u_rpow
          have hloc_b : ∀ b ∈ Nu',
              (((∑ xw : V, ((G'.edgeBicliqueFactor (g' xw) s(uS, b)) ^ Δ) ^ (γ - 1)) ^
                (1 / ((γ - 1 : ℕ) : ℝ))) ^ (1 / (Δ : ℝ))) ≤
              (G.edgeBicliqueFactor g s(w, u)) ^ (1 / ((γ - 1 : ℕ) : ℝ)) *
                G.edgeBicliqueFactor g s(u, b.1) := by
            intro b hb
            have hadj_ub : G.Adj u b.1 := (G'.mem_neighborFinset uS b).mp hb
            have hb_not_Nw : b.1 ∉ Nw := fun hbNw ↦
              hNw_indep u (Finset.mem_filter.mp hu2).1 b.1 hbNw hadj_ub
            have hb_R : b.1 ∈ R := by
              have hbS := b.2
              simp only [S', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                not_or] at hbS
              simp [R, hbS.1, hb_not_Nw]
            let β : ℕ := G.degree b.1
            have hβ_pos : 1 ≤ β := hG_deg b.1
            have hβ_le_Δ : β ≤ Δ := hdeg_le_Δ b.1
            have hβ_pos_r : (0 : ℝ) < β := Nat.cast_pos.mpr hβ_pos
            have hdeg_uS : G'.degree uS = γ - 1 := hG'_deg_N2 uS hu2
            have hdeg_b : G'.degree b = β := hG'_deg_R b hb_R
            have hb_not2 : b.1 ∉ N2 := Finset.disjoint_right.mp hN2_R_disj hb_R
            have hg'_ub : ∀ xw : V,
                g' xw uS b = fun ya yb ↦
                  (g w u xw ya) ^ (1 / ((γ - 1 : ℕ) : ℝ)) * g u b.1 ya yb := fun xw ↦ by
              ext ya yb
              simp [g', wt, uS, γ, hu2, hb_not2]
            have hterm_eq : ∀ xw : V,
                ((G'.edgeBicliqueFactor (g' xw) s(uS, b)) ^ Δ) ^ (γ - 1) =
                  (bicliqueKernelCount (γ - 1) β
                    (fun ya yb ↦ (g w u xw ya) ^ (1 / ((γ - 1 : ℕ) : ℝ)) * g u b.1 ya yb)) ^
                    ((Δ : ℝ) / (β : ℝ)) := fun xw ↦ by
              rw [edgeBicliqueFactor_mk_of_symm G' (hg'_symm xw), hdeg_uS, hdeg_b, hg'_ub xw]
              have hbic_nn :
                  0 ≤ bicliqueKernelCount (γ - 1) β
                    (fun ya yb ↦ (g w u xw ya) ^ (1 / ((γ - 1 : ℕ) : ℝ)) * g u b.1 ya yb) :=
                bicliqueKernelCount_nonneg _ _ fun ya yb ↦
                  mul_nonneg (Real.rpow_nonneg (hg_nn w u xw ya) _) (hg_nn u b.1 ya yb)
              rw [← Real.rpow_natCast _ Δ, ← Real.rpow_natCast _ (γ - 1),
                ← Real.rpow_mul (Real.rpow_nonneg hbic_nn _), ← Real.rpow_mul hbic_nn]
              congr 1
              field_simp [hγ1_pos_r.ne', hβ_pos_r.ne']
            simp_rw [hterm_eq]
            have h33 := bicliqueKernelCount_local_pow_le (g w u) (g u b.1) (hg_nn w u)
              (hg_nn u b.1) hβ_pos hβ_le_Δ hγ
            have hsum_nn :
                0 ≤ ∑ xw : V,
                  (bicliqueKernelCount (γ - 1) β
                    (fun ya yb ↦ (g w u xw ya) ^ (1 / ((γ - 1 : ℕ) : ℝ)) * g u b.1 ya yb)) ^
                    ((Δ : ℝ) / (β : ℝ)) :=
              Finset.sum_nonneg fun xw _ ↦ Real.rpow_nonneg (bicliqueKernelCount_nonneg _ _
                fun ya yb ↦ mul_nonneg (Real.rpow_nonneg (hg_nn w u xw ya) _)
                  (hg_nn u b.1 ya yb)) _
            rw [← Real.rpow_mul hsum_nn]
            have hexp_root : (0 : ℝ) ≤ 1 / ((γ : ℝ) * ((γ - 1 : ℕ) : ℝ) * (Δ : ℝ)) := by
              positivity
            have h33_rpow := Real.rpow_le_rpow (pow_nonneg hsum_nn γ) h33 hexp_root
            have hlhs_simp :
                ((∑ xw : V,
                  (bicliqueKernelCount (γ - 1) β
                    (fun ya yb ↦ (g w u xw ya) ^ (1 / ((γ - 1 : ℕ) : ℝ)) * g u b.1 ya yb)) ^
                    ((Δ : ℝ) / (β : ℝ))) ^ γ) ^
                  (1 / ((γ : ℝ) * ((γ - 1 : ℕ) : ℝ) * (Δ : ℝ))) =
                (∑ xw : V,
                  (bicliqueKernelCount (γ - 1) β
                    (fun ya yb ↦ (g w u xw ya) ^ (1 / ((γ - 1 : ℕ) : ℝ)) * g u b.1 ya yb)) ^
                    ((Δ : ℝ) / (β : ℝ))) ^
                  (1 / ((γ - 1 : ℕ) : ℝ) * (1 / (Δ : ℝ))) := by
              rw [← Real.rpow_natCast _ γ, ← Real.rpow_mul hsum_nn]
              congr 1
              field_simp [hγ_pos_r.ne', hγ1_pos_r.ne', hΔ_pos_r.ne']
            have hK23_nn : 0 ≤ bicliqueKernelCount γ β (g u b.1) :=
              bicliqueKernelCount_nonneg _ _ (hg_nn u b.1)
            have hK12_nn : 0 ≤ bicliqueKernelCount Δ γ (g w u) :=
              bicliqueKernelCount_nonneg _ _ (hg_nn w u)
            have hrhs_simp :
                (((bicliqueKernelCount γ β (g u b.1)) ^ ((Δ : ℝ) / (β : ℝ))) ^ (γ - 1) *
                  bicliqueKernelCount Δ γ (g w u)) ^
                  (1 / ((γ : ℝ) * ((γ - 1 : ℕ) : ℝ) * (Δ : ℝ))) =
                (G.edgeBicliqueFactor g s(w, u)) ^ (1 / ((γ - 1 : ℕ) : ℝ)) *
                  G.edgeBicliqueFactor g s(u, b.1) := by
              rw [Real.mul_rpow (pow_nonneg (Real.rpow_nonneg hK23_nn _) _) hK12_nn,
                ← Real.rpow_natCast _ (γ - 1), ← Real.rpow_mul (Real.rpow_nonneg hK23_nn _),
                ← Real.rpow_mul hK23_nn, edgeBicliqueFactor_mk_of_symm G hg_symm w u,
                edgeBicliqueFactor_mk_of_symm G hg_symm u b.1]
              change (bicliqueKernelCount γ β (g u b.1)) ^ _ *
                  (bicliqueKernelCount Δ γ (g w u)) ^ _ =
                ((bicliqueKernelCount Δ γ (g w u)) ^ (1 / ((Δ : ℝ) * (γ : ℝ)))) ^
                  (1 / ((γ - 1 : ℕ) : ℝ)) *
                  (bicliqueKernelCount γ β (g u b.1)) ^ (1 / ((γ : ℝ) * (β : ℝ)))
              rw [← Real.rpow_mul hK12_nn, mul_comm]
              congr 1
              · congr 1
                field_simp [hγ_pos_r.ne', hγ1_pos_r.ne', hΔ_pos_r.ne']
              · congr 1
                field_simp [hγ_pos_r.ne', hγ1_pos_r.ne', hΔ_pos_r.ne', hβ_pos_r.ne']
            rwa [hlhs_simp, hrhs_simp] at h33_rpow
          refine hhold_u_rpow.trans ((Finset.prod_le_prod₀ (fun b _ ↦ Real.rpow_nonneg
            (Real.rpow_nonneg (Finset.sum_nonneg fun xw _ ↦ pow_nonneg (pow_nonneg (by
              rw [edgeBicliqueFactor_mk_of_symm G' (hg'_symm xw)]
              exact Real.rpow_nonneg (bicliqueKernelCount_nonneg _ _ (hg'_nn xw uS b)) _) Δ)
              (γ - 1)) _) _) hloc_b).trans
            (le_of_eq ?_))
          rw [Finset.prod_mul_distrib, Finset.prod_const, hNu'_card,
            ← Real.rpow_natCast _ (γ - 1),
            ← Real.rpow_mul (by
              rw [edgeBicliqueFactor_mk_of_symm G hg_symm]
              exact Real.rpow_nonneg (bicliqueKernelCount_nonneg _ _ (hg_nn w u)) _),
            one_div_mul_cancel hγ1_pos_r.ne', Real.rpow_one]
        have hprod_Nw :
            (∏ u ∈ Nw, (∑ xw : V, (A u xw) ^ Δ) ^ (1 / (Δ : ℝ))) ≤
              (∏ u ∈ N1, G.edgeBicliqueFactor g s(w, u)) *
                ((∏ u ∈ N2, G.edgeBicliqueFactor g s(w, u)) *
                  ∏ e' ∈ E_touch, G.edgeBicliqueFactor g (e'.map Subtype.val)) := by
          rw [← hN12_union, Finset.prod_union hN12_disj]
          have hp1 :
              (∏ u ∈ N1, (∑ xw : V, (A u xw) ^ Δ) ^ (1 / (Δ : ℝ))) =
                ∏ u ∈ N1, G.edgeBicliqueFactor g s(w, u) :=
            Finset.prod_congr rfl hbound_N1
          rw [hp1]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun u _ ↦ by
            rw [edgeBicliqueFactor_mk_of_symm G hg_symm]
            exact Real.rpow_nonneg (bicliqueKernelCount_nonneg _ _ (hg_nn w u)) _)
          rw [← Finset.prod_attach N2 (fun u ↦ (∑ xw : V, (A u xw) ^ Δ) ^ (1 / (Δ : ℝ)))]
          have hp2 :
              (∏ u ∈ N2.attach, (∑ xw : V, (A u.1 xw) ^ Δ) ^ (1 / (Δ : ℝ))) ≤
                ∏ u ∈ N2.attach,
                  (G.edgeBicliqueFactor g s(w, u.1) *
                    ∏ b ∈ G'.neighborFinset ⟨u.1, hN2_sub_S' u.2⟩,
                      G.edgeBicliqueFactor g s(u.1, b.1)) :=
            Finset.prod_le_prod₀
              (fun (u : {u // u ∈ N2}) _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun xw _ ↦
                pow_nonneg (hA_nn u.1 ((Finset.mem_filter.mp u.2).1) xw) Δ) _)
              (fun (u : {u // u ∈ N2}) _ ↦ hbound_N2 u.1 u.2)
          refine hp2.trans (le_of_eq ?_)
          rw [Finset.prod_mul_distrib,
            Finset.prod_attach N2 (fun u ↦ G.edgeBicliqueFactor g s(w, u)),
            hE_touch_eq, Finset.prod_biUnion hstar_disj]
          congr 1
          refine Finset.prod_congr rfl fun ⟨u, hu2⟩ _ ↦ ?_
          dsimp only [starEdge]
          have hinj_b :
              Function.Injective (fun b : ↥S' ↦ s((⟨u, hN2_sub_S' hu2⟩ : ↥S'), b)) := by
            intro b₁ b₂ hEq
            rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
            · exact h
            · exact h2.trans h1
          rw [Finset.prod_image hinj_b.injOn]
          rfl
        have hrhs_G :
            (∏ e ∈ G.edgeFinset, G.edgeBicliqueFactor g e) =
              (∏ e' ∈ ER, G.edgeBicliqueFactor g (e'.map Subtype.val)) *
                ((∏ u ∈ N1, G.edgeBicliqueFactor g s(w, u)) *
                  ((∏ u ∈ N2, G.edgeBicliqueFactor g s(w, u)) *
                    ∏ e' ∈ E_touch, G.edgeBicliqueFactor g (e'.map Subtype.val))) := by
          rw [hedge_G_partition, Finset.prod_union (Finset.disjoint_union_right.mpr
              ⟨hdisj_1_2, hdisj_w_G' N1⟩),
            Finset.prod_union (hdisj_w_G' N2),
            Finset.prod_image hinj_sw.injOn, Finset.prod_image hinj_sw.injOn,
            Finset.prod_image hinj_map.injOn, ← hER_union, Finset.prod_union hER_disj]
          ring
        rw [hrhs_G]
        refine hZ_le_sum.trans (mul_le_mul_of_nonneg_left (hhold_Nw.trans hprod_Nw) ?_)
        refine Finset.prod_nonneg fun e' _ ↦ ?_
        induction e' using Sym2.ind with
        | _ a b =>
          have hmap_ab : s(a, b).map Subtype.val = s(a.1, b.1) := rfl
          rw [hmap_ab, edgeBicliqueFactor_mk_of_symm G hg_symm]
          exact Real.rpow_nonneg (bicliqueKernelCount_nonneg _ _ (hg_nn a.1 b.1)) _

/-- **`d`-Regular Weighted Triangle-Free Reverse Sidorenko Inequality** (Sah, Sawhney, Stoner, and
Zhao, *Invent. Math.* **221** (2020), Theorem 1.9): for every finite `d`-regular triangle-free
simple graph `H` and every symmetric matrix `W : Matrix V V ℝ` with nonnegative entries,
`H.matrixHomCount W ^ (2 * d) ≤ (completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W ^ |U|`. -/
theorem isRegularOfDegree_matrixHomCount_pow_le_of_cliqueFree_three
    {U V : Type*} [Fintype U] [Fintype V] {H : SimpleGraph U} [DecidableRel H.Adj]
    {d : ℕ} (hreg : H.IsRegularOfDegree d) (htri : H.CliqueFree 3)
    {W : Matrix V V ℝ} (hW_symm : W.IsSymm) (hW_nn : ∀ x y, 0 ≤ W x y) :
    H.matrixHomCount W ^ (2 * d) ≤
      (_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W ^ Fintype.card U := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [matrixHomCount_of_isEmpty_left]
  · rcases isEmpty_or_nonempty U with hU | hU
    · simp
    · have hdeg_pos : ∀ u : U, 1 ≤ H.degree u := fun u ↦ by rw [hreg u]; exact hd
      let f : U → U → V → V → ℝ := fun _ _ x y ↦ W x y
      have hf_symm : ∀ u v x y, f u v x y = f v u y x := fun _ _ x y ↦ (hW_symm.apply x y).symm
      have hf_nn : ∀ u v x y, 0 ≤ f u v x y := fun _ _ x y ↦ hW_nn x y
      have hbl := H.kernelHomCount_le_prod_edgeBicliqueFactor_of_cliqueFree_three htri hdeg_pos
        hf_symm hf_nn
      rw [H.kernelHomCount_matrix_eq W] at hbl
      let K : ℝ := (_root_.completeBipartiteGraph (Fin d) (Fin d)).matrixHomCount W
      have hK_nn : 0 ≤ K := matrixHomCount_nonneg _ hW_nn
      have hedge_eq : ∀ e ∈ H.edgeFinset,
          H.edgeBicliqueFactor f e = K ^ (1 / ((d : ℝ) * (d : ℝ))) := fun e _ ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          rw [edgeBicliqueFactor_mk_of_symm H hf_symm u v, hreg u, hreg v,
            bicliqueKernelCount_matrix_eq d d hW_symm]
      rw [Finset.prod_congr rfl hedge_eq, Finset.prod_const] at hbl
      have hhandshake : 2 * H.edgeFinset.card = Fintype.card U * d := by
        have hs := H.sum_degrees_eq_twice_card_edges
        have hsum_d : (∑ v : U, H.degree v) = Fintype.card U * d := by
          rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ,
            smul_eq_mul]
        omega
      have hn_pos : 1 ≤ Fintype.card U := Fintype.card_pos
      have hm_pos : 1 ≤ H.edgeFinset.card := by
        have hpos : 0 < 2 * H.edgeFinset.card := by
          rw [hhandshake]
          exact Nat.mul_pos hn_pos hd
        omega
      have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      rcases eq_or_lt_of_le hK_nn with hK0 | hK_pos
      · have h0_rpow : (0 : ℝ) ^ (1 / ((d : ℝ) * (d : ℝ))) = 0 :=
          Real.zero_rpow (by positivity)
        rw [← hK0, h0_rpow, zero_pow (by omega)] at hbl
        have hZ0 : H.matrixHomCount W = 0 := le_antisymm hbl (H.matrixHomCount_nonneg hW_nn)
        rw [hZ0, zero_pow (by omega)]
        exact pow_nonneg hK_nn _
      · have hpow := pow_le_pow_left₀ (H.matrixHomCount_nonneg hW_nn) hbl (2 * d)
        refine hpow.trans (le_of_eq ?_)
        rw [← Real.rpow_natCast _ H.edgeFinset.card, ← Real.rpow_natCast _ (2 * d),
          ← Real.rpow_mul (Real.rpow_nonneg hK_nn _), ← Real.rpow_mul hK_nn,
          ← Real.rpow_natCast K (Fintype.card U)]
        congr 1
        have hh_r : (2 : ℝ) * (H.edgeFinset.card : ℝ) = (Fintype.card U : ℝ) * (d : ℝ) := by
          exact_mod_cast hhandshake
        push_cast
        field_simp [hd_pos_r.ne']
        nlinarith [hh_r]

end KernelBrascampLieb

end SimpleGraph
