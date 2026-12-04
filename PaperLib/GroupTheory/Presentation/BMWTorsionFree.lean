/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Presentation.BMWPresentation
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.OrderOfElement

import PaperLib.GroupTheory.Presentation.BMWCayleyTree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card

/-!
# Torsion-Freeness of Positive Burger--Mozes--Wise Groups

Simplicial-tree fixed-point/edge-inversion lemma for finite-order automorphisms and
torsion-freeness of every group defined by a positive Burger--Mozes--Wise (BMW) presentation
(Caprace 2019, Prop. 4.2(ii), generalized to all positive BMW presentations):

1. **Finite-order tree automorphisms**: `SimpleGraph.IsTree.exists_fixed_or_inverted_edge_of_finite`
   and `SimpleGraph.IsTree.exists_fixed_or_inverted_edge_of_isOfFinOrder` show that any
   automorphism of a finite tree, and hence any finite-order automorphism of an arbitrary
   simplicial tree, either fixes a vertex or inverts an edge.
2. **Torsion-freeness of positive BMW groups**: `Group.IsPositiveBMWPresentation.isTorsionFree`
   and `Group.IsPositiveBMWPresentation.isMulTorsionFree` prove that `PresentedGroup R` is
   torsion-free whenever `R` is a positive BMW presentation on `A ⊕ X`.
3. **Examples and necessity of positivity**: `Group.isTorsionFree_presentedGroup_bmwCommRelators`
   and `Group.isTorsionFree_presentedGroup_bmwKleinRelators` confirm torsion-freeness on both
   balanced and unbalanced positive BMW presentations, while
   `Group.exists_orderTwo_presentedGroup_bmwZ2ProdZ2Relators` and
   `Group.not_isTorsionFree_presentedGroup_bmwZ2ProdZ2Relators` demonstrate that positivity
   (absence of order-two relators) is necessary.

## Main declarations

* `SimpleGraph.IsTree.exists_fixed_or_inverted_edge_of_finite`
* `SimpleGraph.IsTree.exists_fixed_or_inverted_edge_of_isOfFinOrder`
* `Group.IsPositiveBMWPresentation.isTorsionFree`
* `Group.IsPositiveBMWPresentation.isMulTorsionFree`
* `Group.isTorsionFree_presentedGroup_bmwCommRelators`
* `Group.isTorsionFree_presentedGroup_bmwKleinRelators`
* `Group.exists_orderTwo_presentedGroup_bmwZ2ProdZ2Relators`
* `Group.not_isTorsionFree_presentedGroup_bmwZ2ProdZ2Relators`

## References

* P.-E. Caprace, *Finite and infinite quotients of discrete and indiscrete groups* (2019),
  Prop. 4.2(ii).
* J.-P. Serre, *Trees*, Springer-Verlag (1980), fixed-point/edge-inversion lemma for
  finite-order tree automorphisms.
-/

public section

/-! ### 1. Finite-Order Automorphisms of Simplicial Trees -/

namespace SimpleGraph

section TreeAutomorphisms

private lemma walk_exists_two_adj_of_isPath_interior {V : Type*} {G : SimpleGraph V} :
    ∀ {a b z : V} (p : G.Walk a b), p.IsPath → z ∈ p.support → z ≠ a → z ≠ b →
      ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj z w₁ ∧ G.Adj z w₂
  | a, _, z, .nil, _, hz, hza, _ => by
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact False.elim (hza hz)
  | a, b, z, .cons hadj q, hp, hz, hza, hzb => by
      rename_i c
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzq
      · exact False.elim (hza rfl)
      · by_cases hzc : z = c
        · subst hzc
          cases q with
          | nil => exact False.elim (hzb rfl)
          | cons hadj' q' =>
              rename_i d
              have hs := hp.support_nodup
              rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hs
              have had : a ≠ d := by
                intro h
                subst h
                exact hs.1 (List.mem_cons_of_mem _ (Walk.start_mem_support q'))
              exact ⟨a, d, had, hadj.symm, hadj'⟩
        · exact walk_exists_two_adj_of_isPath_interior q hp.of_cons hzq hzc hzb

private def walkInduceOfSubset {V : Type*} {G : SimpleGraph V} (S : Set V) :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ S),
      (G.induce S).Walk ⟨a, hp a (Walk.start_mem_support p)⟩ ⟨b, hp b (Walk.end_mem_support p)⟩
  | _, _, .nil, _ => Walk.nil
  | _, _, .cons (v := v) hadj q, hp =>
      Walk.cons (v := ⟨v, hp v (List.mem_cons_of_mem _ (Walk.start_mem_support q))⟩)
        (SimpleGraph.induce_adj.mpr hadj)
        (walkInduceOfSubset S q fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

private lemma exists_fixed_or_inverted_edge_of_card_eq :
    ∀ (n : ℕ) {W : Type*} [Fintype W] {T : SimpleGraph W} (_ : T.IsTree)
      (_ : Fintype.card W = n) (g : T ≃g T),
      (∃ v : W, g v = v) ∨ (∃ u v : W, T.Adj u v ∧ g u = v ∧ g v = u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ T hT hcard g
    classical
    obtain ⟨w₀⟩ := hT.connected.nonempty
    have hpos : 0 < n := hcard ▸ Fintype.card_pos_iff.mpr ⟨w₀⟩
    by_cases h1 : n = 1
    · obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp (hcard.trans h1)
      exact Or.inl ⟨v, hv (g v)⟩
    · by_cases h2 : n = 2
      · have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨v, hvu⟩ := exists_ne w₀
        have hall : ∀ x : W, x = w₀ ∨ x = v := by
          have hfin : ({w₀, v} : Finset W) = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [Finset.card_pair hvu.symm, hcard, h2]
          intro x
          have hx : x ∈ ({w₀, v} : Finset W) := hfin ▸ Finset.mem_univ x
          simpa using hx
        have hadj : T.Adj w₀ v := by
          obtain ⟨p⟩ := hT.connected w₀ v
          cases p with
          | nil => exact False.elim (hvu rfl)
          | @cons _ z _ hstep _ =>
              rcases hall z with rfl | rfl
              · exact False.elim (hstep.ne rfl)
              · exact hstep
        rcases hall (g w₀) with hgw₀ | hgw₀
        · exact Or.inl ⟨w₀, hgw₀⟩
        · rcases hall (g v) with hgv | hgv
          · exact Or.inr ⟨w₀, v, hadj, hgw₀, hgv⟩
          · exact False.elim (hvu (g.injective (hgv.trans hgw₀.symm)))
      · have hge3 : 3 ≤ n := by omega
        have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        let L : Set W := {w : W | T.degree w = 1}
        let S : Set W := Lᶜ
        obtain ⟨vL, hvL⟩ := hT.exists_vert_degree_one_of_nontrivial
        have hS_ne : S.Nonempty := by
          by_contra hS_empty
          rw [Set.not_nonempty_iff_eq_empty] at hS_empty
          have hdeg_all : ∀ w : W, T.degree w = 1 := fun w ↦ by
            by_contra hne
            have hw : w ∈ S := hne
            rw [hS_empty] at hw
            exact hw
          have hsum : ∑ w : W, T.degree w = n := by
            simp [hdeg_all, hcard]
          have hhand := T.sum_degrees_eq_twice_card_edges
          have hedges := hT.card_edgeFinset
          omega
        have hS_lt : Fintype.card S < n := by
          rw [← hcard]
          apply Fintype.card_subtype_lt (x := vL)
          intro hv
          exact hv hvL
        have hS_tree : (T.induce S).IsTree := by
          have : Nonempty S := hS_ne.to_subtype
          refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩, hT.isAcyclic.induce S⟩
          obtain ⟨p, hp, _⟩ := hT.existsUnique_path x y
          have hsupp : ∀ z ∈ p.support, z ∈ S := by
            intro z hz
            by_cases hzx : z = x
            · exact hzx ▸ hx
            · by_cases hzy : z = y
              · exact hzy ▸ hy
              · obtain ⟨w₁, w₂, hne, hadj₁, hadj₂⟩ :=
                  walk_exists_two_adj_of_isPath_interior p hp hz hzx hzy
                have h2le : 2 ≤ T.degree z := by
                  rw [← card_neighborFinset_eq_degree]
                  have hsub : ({w₁, w₂} : Finset W) ⊆ T.neighborFinset z := by
                    intro w hw
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rw [mem_neighborFinset]
                    rcases hw with rfl | rfl
                    · exact hadj₁
                    · exact hadj₂
                  have hc := Finset.card_le_card hsub
                  rwa [Finset.card_pair hne] at hc
                change T.degree z ≠ 1
                omega
          exact ⟨walkInduceOfSubset S p hsupp⟩
        have hS_inv : ∀ w : W, w ∈ S ↔ g w ∈ S := fun w ↦ by
          change T.degree w ≠ 1 ↔ T.degree (g w) ≠ 1
          rw [g.degree_eq w]
        let gS : T.induce S ≃g T.induce S :=
          { toFun := fun w ↦ ⟨g w.1, (hS_inv w.1).mp w.2⟩
            invFun := fun w ↦ ⟨g.symm w.1,
              (hS_inv (g.symm w.1)).mpr (by rw [g.apply_symm_apply]; exact w.2)⟩
            left_inv := fun w ↦ Subtype.ext (g.symm_apply_apply w.1)
            right_inv := fun w ↦ Subtype.ext (g.apply_symm_apply w.1)
            map_rel_iff' := fun {a b} ↦ g.map_rel_iff }
        have hres := ih (Fintype.card S) hS_lt hS_tree rfl gS
        rcases hres with ⟨⟨v, _⟩, hv⟩ | ⟨⟨u, _⟩, ⟨v, _⟩, huv, hgu, hgv⟩
        · exact Or.inl ⟨v, congrArg Subtype.val hv⟩
        · exact Or.inr ⟨u, v, huv, congrArg Subtype.val hgu, congrArg Subtype.val hgv⟩

/-- Every automorphism of a finite simplicial tree either fixes a vertex or inverts an edge. -/
theorem IsTree.exists_fixed_or_inverted_edge_of_finite {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (f : T ≃g T) :
    (∃ v : V, f v = v) ∨ (∃ u v : V, T.Adj u v ∧ f u = v ∧ f v = u) := by
  let _ : Fintype V := Fintype.ofFinite V
  exact exists_fixed_or_inverted_edge_of_card_eq (Fintype.card V) hT rfl f

private lemma tree_path_map_iso {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (f : T ≃g T) (u v : V) :
    ((hT.existsUnique_path u v).choose.map f.toHom) =
      (hT.existsUnique_path (f u) (f v)).choose := by
  have hp : ((hT.existsUnique_path u v).choose.map f.toHom).IsPath :=
    (hT.existsUnique_path u v).choose_spec.1.map f.injective
  exact (hT.existsUnique_path (f u) (f v)).unique hp
    (hT.existsUnique_path (f u) (f v)).choose_spec.1

/-- Every finite-order automorphism of a simplicial tree either fixes a vertex or inverts an
edge. -/
theorem IsTree.exists_fixed_or_inverted_edge_of_isOfFinOrder {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) (f : T ≃g T) (hf : IsOfFinOrder f) :
    (∃ v : V, f v = v) ∨ (∃ u v : V, T.Adj u v ∧ f u = v ∧ f v = u) := by
  classical
  obtain ⟨n, hn, hfn⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  obtain ⟨v₀⟩ := hT.connected.nonempty
  let O : Finset V := Finset.univ.image (fun k : Fin n ↦ (f ^ k.val) v₀)
  have hv₀_O : v₀ ∈ O := by
    rw [Finset.mem_image]
    exact ⟨⟨0, hn⟩, Finset.mem_univ _, by simp⟩
  have hpow_mod : ∀ m : ℕ, f ^ m = f ^ (m % n) := fun m ↦ by
    have hdiv : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hfn, one_pow, one_mul]
  have hO_map : ∀ u ∈ O, f u ∈ O := by
    intro u hu
    rw [Finset.mem_image] at hu ⊢
    obtain ⟨k, _, rfl⟩ := hu
    refine ⟨⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩, Finset.mem_univ _, ?_⟩
    rw [← hpow_mod (k.val + 1), pow_succ']
    rfl
  have hO_symm : ∀ u ∈ O, f.symm u ∈ O := by
    intro u hu
    rw [Finset.mem_image] at hu ⊢
    obtain ⟨k, _, rfl⟩ := hu
    have hinv : f⁻¹ = f ^ (n - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hn]
      exact hfn
    refine ⟨⟨(n - 1 + k.val) % n, Nat.mod_lt _ hn⟩, Finset.mem_univ _, ?_⟩
    rw [← hpow_mod (n - 1 + k.val), pow_add, ← hinv]
    rfl
  let pathOf (u v : V) : T.Walk u v := (hT.existsUnique_path u v).choose
  let H : Finset V := O.biUnion fun u ↦ O.biUnion fun v ↦ (pathOf u v).support.toFinset
  have hv₀_H : v₀ ∈ H := by
    simp only [H, Finset.mem_biUnion, List.mem_toFinset]
    exact ⟨v₀, hv₀_O, v₀, hv₀_O, Walk.start_mem_support _⟩
  have hH_map : ∀ x ∈ H, f x ∈ H := by
    intro x hx
    simp only [H, Finset.mem_biUnion, List.mem_toFinset] at hx ⊢
    obtain ⟨u, hu, v, hv, hsupp⟩ := hx
    refine ⟨f u, hO_map u hu, f v, hO_map v hv, ?_⟩
    dsimp only [pathOf] at hsupp ⊢
    rw [← tree_path_map_iso hT f u v, Walk.support_map]
    exact List.mem_map_of_mem hsupp
  have hH_symm : ∀ x ∈ H, f.symm x ∈ H := by
    intro x hx
    simp only [H, Finset.mem_biUnion, List.mem_toFinset] at hx ⊢
    obtain ⟨u, hu, v, hv, hsupp⟩ := hx
    refine ⟨f.symm u, hO_symm u hu, f.symm v, hO_symm v hv, ?_⟩
    dsimp only [pathOf] at hsupp ⊢
    rw [← tree_path_map_iso hT f.symm u v, Walk.support_map]
    exact List.mem_map_of_mem hsupp
  have hH_tree : (T.induce (H : Set V)).IsTree := by
    have : Nonempty (H : Set V) := ⟨⟨v₀, hv₀_H⟩⟩
    refine ⟨⟨?_⟩, hT.isAcyclic.induce (H : Set V)⟩
    have hreach_v0 : ∀ x : (H : Set V), (T.induce (H : Set V)).Reachable ⟨v₀, hv₀_H⟩ x := by
      rintro ⟨x, hx⟩
      simp only [H, Finset.mem_coe, Finset.mem_biUnion, List.mem_toFinset] at hx
      obtain ⟨u, hu, v, hv, hsupp⟩ := hx
      have hu_H : u ∈ (H : Set V) := by
        simp only [H, Finset.mem_coe, Finset.mem_biUnion, List.mem_toFinset]
        exact ⟨u, hu, v, hv, Walk.start_mem_support _⟩
      have hp1 : (T.induce (H : Set V)).Reachable ⟨v₀, hv₀_H⟩ ⟨u, hu_H⟩ := by
        refine ⟨walkInduceOfSubset (H : Set V) (pathOf v₀ u) fun z hz ↦ ?_⟩
        simp only [H, Finset.mem_coe, Finset.mem_biUnion, List.mem_toFinset]
        exact ⟨v₀, hv₀_O, u, hu, hz⟩
      have hp2 : (T.induce (H : Set V)).Reachable ⟨u, hu_H⟩ ⟨x, hx⟩ := by
        refine ⟨walkInduceOfSubset (H : Set V) ((pathOf u v).takeUntil x hsupp) fun z hz ↦ ?_⟩
        simp only [H, Finset.mem_coe, Finset.mem_biUnion, List.mem_toFinset]
        exact ⟨u, hu, v, hv, Walk.support_takeUntil_subset_support _ _ hz⟩
      exact hp1.trans hp2
    intro x y
    exact (hreach_v0 x).symm.trans (hreach_v0 y)
  let fH : T.induce (H : Set V) ≃g T.induce (H : Set V) :=
    { toFun := fun x ↦ ⟨f x.1, hH_map x.1 x.2⟩
      invFun := fun x ↦ ⟨f.symm x.1, hH_symm x.1 x.2⟩
      left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (f.apply_symm_apply x.1)
      map_rel_iff' := fun {a b} ↦ f.map_rel_iff }
  rcases hH_tree.exists_fixed_or_inverted_edge_of_finite fH with
    ⟨⟨v, _⟩, hv⟩ | ⟨⟨u, _⟩, ⟨v, _⟩, huv, hfu, hfv⟩
  · exact Or.inl ⟨v, congrArg Subtype.val hv⟩
  · exact Or.inr ⟨u, v, huv, congrArg Subtype.val hfu, congrArg Subtype.val hfv⟩

end TreeAutomorphisms

end SimpleGraph

/-! ### 2. Torsion-Freeness of Positive BMW Presentations -/

namespace Group

section PositiveBMWTorsionFree

private lemma act_mul_smul {G V : Type*} [Group G] (act : MulAction G V) (g h : G) (v : V) :
    act.smul (g * h) v = act.smul g (act.smul h v) := act.mul_smul g h v

private lemma act_one_smul {G V : Type*} [Group G] (act : MulAction G V) (v : V) :
    act.smul 1 v = v := act.one_smul v

private def actIsoHom {G V : Type*} [Group G] {T : SimpleGraph V}
    (act : MulAction G V)
    (hAdj : ∀ (g : G) {u v : V}, T.Adj u v → T.Adj (act.smul g u) (act.smul g v)) :
    G →* (T ≃g T) where
  toFun g :=
    { toFun := act.smul g
      invFun := act.smul g⁻¹
      left_inv := fun v ↦ by rw [← act_mul_smul, inv_mul_cancel, act_one_smul]
      right_inv := fun v ↦ by rw [← act_mul_smul, mul_inv_cancel, act_one_smul]
      map_rel_iff' := fun {u v} ↦
        ⟨fun h ↦ by
            change T.Adj (act.smul g u) (act.smul g v) at h
            have h' := hAdj g⁻¹ h
            rwa [← act_mul_smul, ← act_mul_smul, inv_mul_cancel, act_one_smul, act_one_smul] at h',
         fun h ↦ hAdj g h⟩ }
  map_one' := by
    ext v
    exact act_one_smul act v
  map_mul' g h := by
    ext v
    exact act_mul_smul act g h v

private lemma actIsoHom_apply {G V : Type*} [Group G] {T : SimpleGraph V}
    (act : MulAction G V)
    (hAdj : ∀ (g : G) {u v : V}, T.Adj u v → T.Adj (act.smul g u) (act.smul g v))
    (g : G) (v : V) : actIsoHom act hAdj g v = act.smul g v := rfl

private lemma not_both_left_in_boxProd_four_cycle {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsAcyclic)
    {q₀ q₁ q₂ q₃ : V₁ × V₂}
    (h02 : q₀ ≠ q₂) (h13 : q₁ ≠ q₃)
    (h01 : T₁.Adj q₀.1 q₁.1) (e01 : q₀.2 = q₁.2)
    (h12 : T₁.Adj q₁.1 q₂.1) (e12 : q₁.2 = q₂.2)
    (h23 : (T₁.boxProd T₂).Adj q₂ q₃) (h30 : (T₁.boxProd T₂).Adj q₃ q₀) : False := by
  have h02₁ : q₀.1 ≠ q₂.1 := fun h ↦ h02 (Prod.ext h (e01.trans e12))
  rw [SimpleGraph.boxProd_adj] at h23 h30
  rcases h23 with ⟨a23, b23⟩ | ⟨a23, b23⟩ <;> rcases h30 with ⟨a30, b30⟩ | ⟨a30, b30⟩
  · have h13₁ : q₁.1 ≠ q₃.1 := fun h ↦ h13 (Prod.ext h (e12.trans b23))
    let p : T₁.Walk q₀.1 q₂.1 := .cons h01 (.cons h12 .nil)
    let p' : T₁.Walk q₀.1 q₂.1 := .cons a30.symm (.cons a23.symm .nil)
    have hp : p.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp [p, h01.ne, h12.ne, h02₁]
    have hp' : p'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp [p', a30.symm.ne, a23.symm.ne, h02₁]
    have heq := congrArg (fun x : T₁.Path q₀.1 q₂.1 ↦ x.1.snd)
      ((hT₁.subsingleton_path q₀.1 q₂.1).elim ⟨p, hp⟩ ⟨p', hp'⟩)
    exact h13₁ heq
  · exact a30.ne (b23.symm.trans (e12.symm.trans e01.symm))
  · exact a23.ne (e12.symm.trans (e01.symm.trans b30.symm))
  · exact h02₁ (b30.symm.trans b23.symm)

private lemma square_eq_one_of_four {G : Type*} [Group G] {a a' x x' : G}
    (h : a * x * a' * x' = 1 ∨ a' * x' * a * x = 1 ∨
      a⁻¹ * x'⁻¹ * a'⁻¹ * x⁻¹ = 1 ∨ a'⁻¹ * x⁻¹ * a⁻¹ * x'⁻¹ = 1) :
    a * x * a' * x' = 1 := by
  rcases h with h | h | h | h
  · exact h
  · calc a * x * a' * x' = (a' * x')⁻¹ * (a' * x' * a * x) * (a' * x') := by group
      _ = 1 := by rw [h]; group
  · have h2 : x * a' * x' * a = 1 := by
      simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv h
    calc a * x * a' * x' = a * (x * a' * x' * a) * a⁻¹ := by group
      _ = 1 := by rw [h2]; group
  · have h2 : x' * a * x * a' = 1 := by
      simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv h
    calc a * x * a' * x' = x'⁻¹ * (x' * a * x * a') * x' := by group
      _ = 1 := by rw [h2]; group

private lemma injective_and_range_eq_of_subset_range_of_card_eq {α β : Type*} [Fintype α]
    {f : α → β} {S : Set β} (hsub : S ⊆ Set.range f) (hcard : Nat.card S = Fintype.card α) :
    Function.Injective f ∧ S = Set.range f := by
  classical
  have hfinR : (Set.range f).Finite := Set.finite_range f
  have hfinS : S.Finite := hfinR.subset hsub
  let _ : Fintype S := hfinS.fintype
  let _ : Fintype (Set.range f) := hfinR.fintype
  have hS_le_img : hfinS.toFinset ⊆ Finset.univ.image f := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    obtain ⟨a, rfl⟩ := hsub hy
    exact Finset.mem_image_of_mem f (Finset.mem_univ a)
  have hcardS : hfinS.toFinset.card = Fintype.card α := by
    rw [← hcard, Nat.card_eq_fintype_card, Set.Finite.card_toFinset]
  have hle1 : Fintype.card α ≤ (Finset.univ.image f).card := by
    rw [← hcardS]
    exact Finset.card_le_card hS_le_img
  have hle2 : (Finset.univ.image f).card ≤ Fintype.card α :=
    Finset.card_image_le
  have hcard_img : (Finset.univ.image f).card = Finset.univ.card :=
    le_antisymm hle2 hle1
  have hinj : Function.Injective f := by
    intro a₁ a₂ h
    exact Finset.card_image_iff.mp hcard_img (Finset.mem_univ a₁) (Finset.mem_univ a₂) h
  have heq_fin : hfinS.toFinset = Finset.univ.image f :=
    Finset.eq_of_subset_of_card_le hS_le_img (by rw [hcardS, hcard_img]; rfl)
  refine ⟨hinj, Set.ext fun y ↦ ?_⟩
  rw [← Set.Finite.mem_toFinset hfinS, heq_fin, Finset.mem_image]
  simp

private def evalSignGen {A X : Type*} (R : Set (FreeGroup (A ⊕ X))) :
    (A ⊕ X) × Bool → PresentedGroup R :=
  fun p ↦ if p.2 then PresentedGroup.of p.1 else (PresentedGroup.of p.1)⁻¹

private lemma evalSignGen_not_sign {A X : Type*} {R : Set (FreeGroup (A ⊕ X))}
    (s : A ⊕ X) (b : Bool) :
    evalSignGen R (s, !b) = (evalSignGen R (s, b))⁻¹ := by
  cases b <;> simp [evalSignGen]

private lemma evalSignGen_inl_eq_mk {A X : Type*} {R : Set (FreeGroup (A ⊕ X))}
    (a : A) (b : Bool) :
    evalSignGen R (Sum.inl a, b) = PresentedGroup.mk R (bmwSignedGenA a b) := by
  cases b <;> simp [evalSignGen, bmwSignedGenA_def] <;> rfl

private lemma evalSignGen_inr_eq_mk {A X : Type*} {R : Set (FreeGroup (A ⊕ X))}
    (x : X) (b : Bool) :
    evalSignGen R (Sum.inr x, b) = PresentedGroup.mk R (bmwSignedGenX x b) := by
  cases b <;> simp [evalSignGen, bmwSignedGenX_def] <;> rfl

private lemma positiveBMW_corner_rel {A X : Type*} {R : Set (FreeGroup (A ⊕ X))}
    (hR : IsPositiveBMWPresentation R)
    (u : BMWSignedLetter (bmwOrderTwoGensA R)) (v : BMWSignedLetter (bmwOrderTwoGensX R)) :
    ∃ (u' : BMWSignedLetter (bmwOrderTwoGensA R)) (v' : BMWSignedLetter (bmwOrderTwoGensX R)),
      (bmwSquareWord u u' v v' ∈ R ∨
        bmwSquareWord u' u v' v ∈ R ∨
        bmwSquareWord u.inv u'.inv v'.inv v.inv ∈ R ∨
        bmwSquareWord u'.inv u.inv v.inv v'.inv ∈ R) ∧
      evalSignGen R (Sum.inl u.gen, u.sign) * evalSignGen R (Sum.inr v.gen, v.sign) *
        evalSignGen R (Sum.inl u'.gen, u'.sign) * evalSignGen R (Sum.inr v'.gen, v'.sign) = 1 := by
  obtain ⟨⟨u', v'⟩, hmem, _⟩ := hR.1.2.2.2 u v
  refine ⟨u', v', hmem, ?_⟩
  have hmk : ∀ (a a' : BMWSignedLetter (bmwOrderTwoGensA R))
      (x x' : BMWSignedLetter (bmwOrderTwoGensX R)),
      bmwSquareWord a a' x x' ∈ R →
        evalSignGen R (Sum.inl a.gen, a.sign) * evalSignGen R (Sum.inr x.gen, x.sign) *
          evalSignGen R (Sum.inl a'.gen, a'.sign) * evalSignGen R (Sum.inr x'.gen, x'.sign) = 1 :=
    fun a a' x x' hr ↦ by
      rw [evalSignGen_inl_eq_mk, evalSignGen_inr_eq_mk, evalSignGen_inl_eq_mk,
        evalSignGen_inr_eq_mk, ← map_mul, ← map_mul, ← map_mul]
      exact PresentedGroup.one_of_mem hr
  have hinvA : ∀ a : BMWSignedLetter (bmwOrderTwoGensA R),
      evalSignGen R (Sum.inl a.inv.gen, a.inv.sign) = (evalSignGen R (Sum.inl a.gen, a.sign))⁻¹ :=
    fun a ↦ by
      have ha : a.gen ∉ bmwOrderTwoGensA R :=
        not_sq_mem_of_isPositivePresentation hR.2 (Sum.inl a.gen)
      rw [BMWSignedLetter.inv_gen, BMWSignedLetter.inv_sign_of_notMem ha, evalSignGen_not_sign]
  have hinvX : ∀ x : BMWSignedLetter (bmwOrderTwoGensX R),
      evalSignGen R (Sum.inr x.inv.gen, x.inv.sign) = (evalSignGen R (Sum.inr x.gen, x.sign))⁻¹ :=
    fun x ↦ by
      have hx : x.gen ∉ bmwOrderTwoGensX R :=
        not_sq_mem_of_isPositivePresentation hR.2 (Sum.inr x.gen)
      rw [BMWSignedLetter.inv_gen, BMWSignedLetter.inv_sign_of_notMem hx, evalSignGen_not_sign]
  apply square_eq_one_of_four
  rcases hmem with h | h | h | h
  · exact Or.inl (hmk u u' v v' h)
  · exact Or.inr (Or.inl (hmk u' u v' v h))
  · have h1 := hmk u.inv u'.inv v'.inv v.inv h
    rw [hinvA u, hinvX v', hinvA u', hinvX v] at h1
    exact Or.inr (Or.inr (Or.inl h1))
  · have h1 := hmk u'.inv u.inv v.inv v'.inv h
    rw [hinvA u', hinvX v, hinvA u, hinvX v'] at h1
    exact Or.inr (Or.inr (Or.inr h1))

private lemma card_eq_two_mul_of_empty {α : Type*} [Fintype α] {S : Set α} (hS : S = ∅) :
    2 * Nat.card {x : α // x ∉ S} + Nat.card S = 2 * Fintype.card α := by
  subst hS
  have e : {x : α // x ∉ (∅ : Set α)} ≃ α :=
    ⟨fun x ↦ x.1, fun x ↦ ⟨x, Set.notMem_empty x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, show Nat.card (∅ : Set α) = 0 by simp, add_zero]

/-- **Caprace (2019), Prop. 4.2(ii) (generalized to all positive BMW presentations)**:
Every group defined by a positive BMW presentation is torsion-free. -/
theorem IsPositiveBMWPresentation.isTorsionFree {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))} (hR : IsPositiveBMWPresentation R) :
    ∀ g : PresentedGroup R, IsOfFinOrder g → g = 1 := by
  classical
  intro g hg
  by_contra hg_ne
  have : Finite A := hR.1.1
  have : Finite X := hR.1.2.1
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype X := Fintype.ofFinite X
  obtain ⟨V₁, V₂, T₁, T₂, hLF₁, hLF₂, act₁, act₂, φ, hT₁, hT₂, hdeg₁, hdeg₂,
    hAdj₁, hAdj₂, hFree, hTrans, hphi⟩ := hR.1.cayleyGraph_iso_boxProd
  let _ := hLF₁
  let _ := hLF₂
  have hA_empty := bmwOrderTwoGensA_eq_empty_of_isPositive hR.2
  have hX_empty := bmwOrderTwoGensX_eq_empty_of_isPositive hR.2
  have hdeg₁' : ∀ v : V₁, Nat.card (T₁.neighborSet v) = 2 * Fintype.card A :=
    fun v ↦ (hdeg₁ v).trans (card_eq_two_mul_of_empty hA_empty)
  have hdeg₂' : ∀ v : V₂, Nat.card (T₂.neighborSet v) = 2 * Fintype.card X :=
    fun v ↦ (hdeg₂ v).trans (card_eq_two_mul_of_empty hX_empty)
  set o := φ 1
  have hphi_one : ∀ h : PresentedGroup R, φ h = (act₁.smul h o.1, act₂.smul h o.2) := fun h ↦ by
    simpa [o] using hphi h 1
  -- Step 1: Pigeonhole injectivity of signed generators and identification with neighborSet 1.
  let Cay := SimpleGraph.mulCayley (Set.range (PresentedGroup.of (rels := R)))
  have hsub_range : Cay.neighborSet 1 ⊆ Set.range (evalSignGen R) := by
    intro k hk
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.mulCayley_adj] at hk
    simp only [inv_one, one_mul, mul_one] at hk
    rcases hk.2 with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact ⟨(s, true), hs⟩
    · exact ⟨(s, false), by
        change (PresentedGroup.of s)⁻¹ = k
        rw [hs, inv_inv]⟩
  have hcard_nb1 : Nat.card (Cay.neighborSet 1) = Fintype.card ((A ⊕ X) × Bool) := by
    let eNb : Cay.neighborSet 1 ≃ (T₁.boxProd T₂).neighborSet o :=
      ⟨fun k ↦ ⟨φ k.1, φ.map_rel_iff.mpr k.2⟩,
       fun p ↦ ⟨φ.symm p.1, φ.map_rel_iff.mp (by rw [φ.apply_symm_apply]; exact p.2)⟩,
       fun k ↦ Subtype.ext (φ.symm_apply_apply k.1),
       fun p ↦ Subtype.ext (φ.apply_symm_apply p.1)⟩
    have hbox_card : Nat.card ((T₁.boxProd T₂).neighborSet o) =
        2 * Fintype.card A + 2 * Fintype.card X := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
        SimpleGraph.degree_boxProd, ← SimpleGraph.card_neighborSet_eq_degree,
        ← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, hdeg₁', hdeg₂']
    rw [Nat.card_congr eNb, hbox_card, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
    ring
  obtain ⟨heval_inj, hnb1_eq⟩ :=
    injective_and_range_eq_of_subset_range_of_card_eq hsub_range hcard_nb1
  -- Step 2: Factor separation between A-generators and X-generators.
  let moves₁ (k : PresentedGroup R) : Prop := T₁.Adj o.1 (φ k).1 ∧ (φ k).2 = o.2
  let moves₂ (k : PresentedGroup R) : Prop := T₂.Adj o.2 (φ k).2 ∧ (φ k).1 = o.1
  have hmoves_or : ∀ p : (A ⊕ X) × Bool,
      moves₁ (evalSignGen R p) ∨ moves₂ (evalSignGen R p) := fun p ↦ by
    have hmem : evalSignGen R p ∈ Cay.neighborSet 1 := by
      rw [hnb1_eq]
      exact ⟨p, rfl⟩
    have hadj : (T₁.boxProd T₂).Adj o (φ (evalSignGen R p)) := φ.map_rel_iff.mpr hmem
    rw [SimpleGraph.boxProd_adj] at hadj
    exact hadj.imp (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩)
  have hnot_both : ∀ k, ¬(moves₁ k ∧ moves₂ k) := fun k ⟨h1, h2⟩ ↦ h1.1.ne h2.2.symm
  have hmoves₁_inv : ∀ k, moves₁ k → moves₁ k⁻¹ := fun k ⟨h1, h2⟩ ↦ by
    dsimp only [moves₁]
    rw [hphi_one] at h1 h2 ⊢
    refine ⟨?_, ?_⟩
    · have h' := hAdj₁ k⁻¹ h1
      rw [← act_mul_smul, inv_mul_cancel, act_one_smul] at h'
      exact h'.symm
    · have h' := congrArg (act₂.smul k⁻¹) h2
      simpa [← act_mul_smul, act_one_smul] using h'.symm
  have hmoves₁_sign : ∀ (s : A ⊕ X) (b : Bool),
      moves₁ (evalSignGen R (s, b)) ↔ moves₁ (evalSignGen R (s, true)) := fun s b ↦ by
    cases b
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · simpa [evalSignGen] using hmoves₁_inv _ h
      · simpa [evalSignGen] using hmoves₁_inv _ h
    · rfl
  have hsep : ∀ (a : A) (x : X),
      moves₁ (evalSignGen R (Sum.inl a, true)) ↔ ¬ moves₁ (evalSignGen R (Sum.inr x, true)) := by
    intro a x
    let ua : BMWSignedLetter (bmwOrderTwoGensA R) :=
      ⟨a, true, fun _ ↦ rfl⟩
    let vx : BMWSignedLetter (bmwOrderTwoGensX R) :=
      ⟨x, true, fun _ ↦ rfl⟩
    obtain ⟨u', v', _, hrel⟩ := positiveBMW_corner_rel hR ua vx
    set u := evalSignGen R (Sum.inl a, true)
    set v := evalSignGen R (Sum.inr x, true)
    set u'g := evalSignGen R (Sum.inl u'.gen, u'.sign)
    set v'g := evalSignGen R (Sum.inr v'.gen, v'.sign)
    have hadj_mul : ∀ (w z : PresentedGroup R), z ∈ Cay.neighborSet 1 → Cay.Adj w (w * z) := by
      intro w z hz
      rw [SimpleGraph.mem_neighborSet] at hz
      have h1 := (@SimpleGraph.mulCayley_adj_mul_iff_right (PresentedGroup R) _ _
        (Set.range (PresentedGroup.of (rels := R))) 1 z w).mpr hz
      simpa [mul_one] using h1
    have hu'_nb : u'g ∈ Cay.neighborSet 1 := by rw [hnb1_eq]; exact ⟨_, rfl⟩
    have hv'_nb : v'g ∈ Cay.neighborSet 1 := by rw [hnb1_eq]; exact ⟨_, rfl⟩
    have huv_u' : u * v * u'g = v'g⁻¹ := eq_inv_of_mul_eq_one_left hrel
    have h23 : (T₁.boxProd T₂).Adj (φ (u * v)) (φ v'g⁻¹) := by
      rw [← huv_u']
      exact φ.map_rel_iff.mpr (hadj_mul (u * v) u'g hu'_nb)
    have h30 : (T₁.boxProd T₂).Adj (φ v'g⁻¹) (φ 1) := by
      have h1 : Cay.Adj v'g⁻¹ (v'g⁻¹ * v'g) := hadj_mul v'g⁻¹ v'g hv'_nb
      rw [inv_mul_cancel] at h1
      exact φ.map_rel_iff.mpr h1
    have h02 : φ 1 ≠ φ (u * v) := fun h ↦ by
      have h1 : u * v = 1 := (φ.injective h).symm
      have huv_inv : u = v⁻¹ := eq_inv_of_mul_eq_one_left h1
      rw [show v⁻¹ = evalSignGen R (Sum.inr x, false) by simp [v, evalSignGen]] at huv_inv
      exact Sum.inl_ne_inr (Prod.mk.inj (heval_inj huv_inv)).1
    have h13 : φ u ≠ φ v'g⁻¹ := fun h ↦ by
      have hu_eq : u = v'g⁻¹ := φ.injective h
      rw [← evalSignGen_not_sign] at hu_eq
      exact Sum.inl_ne_inr (Prod.mk.inj (heval_inj hu_eq)).1
    constructor
    · intro hu1 hv1
      have h12_left : T₁.Adj (φ u).1 (φ (u * v)).1 ∧ (φ u).2 = (φ (u * v)).2 := by
        rw [hphi u v, hphi_one u]
        exact ⟨hAdj₁ u hv1.1, by rw [hv1.2]⟩
      exact not_both_left_in_boxProd_four_cycle hT₁.isAcyclic h02 h13
        hu1.1 hu1.2.symm h12_left.1 h12_left.2 h23 h30
    · intro hnv1
      by_contra hnu1
      have hu2 : moves₂ u := (hmoves_or (Sum.inl a, true)).resolve_left hnu1
      have hv2 : moves₂ v := (hmoves_or (Sum.inr x, true)).resolve_left hnv1
      have h12_right : T₂.Adj (φ u).2 (φ (u * v)).2 ∧ (φ u).1 = (φ (u * v)).1 := by
        rw [hphi u v, hphi_one u]
        exact ⟨hAdj₂ u hv2.1, by rw [hv2.2]⟩
      let swap : T₁.boxProd T₂ ≃g T₂.boxProd T₁ := SimpleGraph.boxProdComm T₁ T₂
      exact not_both_left_in_boxProd_four_cycle hT₂.isAcyclic
        (fun h ↦ h02 (swap.injective h)) (fun h ↦ h13 (swap.injective h))
        (show T₂.Adj (swap (φ 1)).1 (swap (φ u)).1 from hu2.1)
        (show (swap (φ 1)).2 = (swap (φ u)).2 from hu2.2.symm)
        (show T₂.Adj (swap (φ u)).1 (swap (φ (u * v))).1 from h12_right.1)
        (show (swap (φ u)).2 = (swap (φ (u * v))).2 from h12_right.2)
        (swap.map_rel_iff.mpr h23) (swap.map_rel_iff.mpr h30)
  -- Step 3: Apply the tree fixed-point / edge-inversion theorem to g on T₁ and T₂.
  have hg_tree₁ := hT₁.exists_fixed_or_inverted_edge_of_isOfFinOrder
    (actIsoHom act₁ hAdj₁ g) ((actIsoHom act₁ hAdj₁).isOfFinOrder hg)
  have hg_tree₂ := hT₂.exists_fixed_or_inverted_edge_of_isOfFinOrder
    (actIsoHom act₂ hAdj₂ g) ((actIsoHom act₂ hAdj₂).isOfFinOrder hg)
  simp only [actIsoHom_apply] at hg_tree₁ hg_tree₂
  have hno_inv_nb : ∀ g' : PresentedGroup R, g' * g' = 1 → g' ∈ Cay.neighborSet 1 → False := by
    intro g' hg'2 hg'nb
    rw [hnb1_eq] at hg'nb
    obtain ⟨⟨s, b⟩, hs⟩ := hg'nb
    have hinv_eq : evalSignGen R (s, b) = evalSignGen R (s, !b) := by
      rw [evalSignGen_not_sign, hs]
      exact eq_inv_of_mul_eq_one_left hg'2
    have hb := (Prod.mk.inj (heval_inj hinv_eq)).2
    cases b <;> cases hb
  have hno_fix_invert_step : ∀ (k : PresentedGroup R), g * g = 1 →
      (T₁.boxProd T₂).Adj (φ k) (φ (g * k)) → False := by
    intro k hg2 hadj
    let g' := k⁻¹ * g * k
    have hg'2 : g' * g' = 1 := by
      calc g' * g' = k⁻¹ * (g * g) * k := by simp [g', mul_assoc]
        _ = 1 := by rw [hg2]; group
    have hkg' : k * g' = g * k := by simp [g', mul_assoc]
    have hnb_g' : g' ∈ Cay.neighborSet 1 := by
      have hcay : Cay.Adj k (k * g') := φ.map_rel_iff.mp (hkg'.symm ▸ hadj)
      exact (@SimpleGraph.mulCayley_adj_mul_iff_right (PresentedGroup R) _ _
        (Set.range (PresentedGroup.of (rels := R))) 1 g' k).mp (by simpa [mul_one] using hcay)
    exact hno_inv_nb g' hg'2 hnb_g'
  rcases hg_tree₁ with ⟨v₁, hv₁⟩ | ⟨u₁, w₁, hu₁w₁, hgu₁, hgw₁⟩
  · rcases hg_tree₂ with ⟨v₂, hv₂⟩ | ⟨u₂, w₂, hu₂w₂, hgu₂, hgw₂⟩
    · exact hg_ne (hFree g ⟨(v₁, v₂), Prod.ext hv₁ hv₂⟩)
    · -- Case A: fixes v₁ in T₁ and inverts {u₂, w₂} in T₂.
      have hg2 : g * g = 1 := hFree (g * g) ⟨(v₁, u₂), Prod.ext
        (by change act₁.smul (g * g) v₁ = v₁; rw [act_mul_smul, hv₁, hv₁])
        (by change act₂.smul (g * g) u₂ = u₂; rw [act_mul_smul, hgu₂, hgw₂])⟩
      obtain ⟨k, hk⟩ := hTrans o (v₁, u₂)
      have hphik : φ k = (v₁, u₂) := (hphi_one k).trans hk
      refine hno_fix_invert_step k hg2 ?_
      rw [hphi g k, hphik]
      change (T₁.boxProd T₂).Adj (v₁, u₂) (act₁.smul g v₁, act₂.smul g u₂)
      rw [hv₁, hgu₂, SimpleGraph.boxProd_adj_right]
      exact hu₂w₂
  · rcases hg_tree₂ with ⟨v₂, hv₂⟩ | ⟨u₂, w₂, hu₂w₂, hgu₂, hgw₂⟩
    · -- Case B: inverts {u₁, w₁} in T₁ and fixes v₂ in T₂.
      have hg2 : g * g = 1 := hFree (g * g) ⟨(u₁, v₂), Prod.ext
        (by change act₁.smul (g * g) u₁ = u₁; rw [act_mul_smul, hgu₁, hgw₁])
        (by change act₂.smul (g * g) v₂ = v₂; rw [act_mul_smul, hv₂, hv₂])⟩
      obtain ⟨k, hk⟩ := hTrans o (u₁, v₂)
      have hphik : φ k = (u₁, v₂) := (hphi_one k).trans hk
      refine hno_fix_invert_step k hg2 ?_
      rw [hphi g k, hphik]
      change (T₁.boxProd T₂).Adj (u₁, v₂) (act₁.smul g u₁, act₂.smul g v₂)
      rw [hgu₁, hv₂, SimpleGraph.boxProd_adj_left]
      exact hu₁w₁
    · -- Step 4 (Case C): Rule out simultaneous edge inversions in T₁ and T₂.
      have hg2 : g * g = 1 := hFree (g * g) ⟨(u₁, u₂), Prod.ext
        (by change act₁.smul (g * g) u₁ = u₁; rw [act_mul_smul, hgu₁, hgw₁])
        (by change act₂.smul (g * g) u₂ = u₂; rw [act_mul_smul, hgu₂, hgw₂])⟩
      obtain ⟨k, hk⟩ := hTrans o (u₁, u₂)
      have hphik : φ k = (u₁, u₂) := (hphi_one k).trans hk
      let g' := k⁻¹ * g * k
      have hg'2 : g' * g' = 1 := by
        calc g' * g' = k⁻¹ * (g * g) * k := by simp [g', mul_assoc]
          _ = 1 := by rw [hg2]; group
      have hkg' : φ (k * g') = (w₁, w₂) := by
        rw [show k * g' = g * k by simp [g', mul_assoc], hphi g k, hphik]
        exact Prod.ext hgu₁ hgu₂
      have hkg'_act : (act₁.smul k (φ g').1, act₂.smul k (φ g').2) = (w₁, w₂) := by
        rw [← hphi k g', hkg']
      have hw₁' : T₁.Adj o.1 (φ g').1 := by
        have h1 := hAdj₁ k⁻¹ hu₁w₁
        rw [← (Prod.mk.inj hk).1, ← (Prod.mk.inj hkg'_act).1,
          ← act_mul_smul, ← act_mul_smul, inv_mul_cancel, act_one_smul, act_one_smul] at h1
        exact h1
      have hw₂' : T₂.Adj o.2 (φ g').2 := by
        have h2 := hAdj₂ k⁻¹ hu₂w₂
        rw [← (Prod.mk.inj hk).2, ← (Prod.mk.inj hkg'_act).2,
          ← act_mul_smul, ← act_mul_smul, inv_mul_cancel, act_one_smul, act_one_smul] at h2
        exact h2
      let u := φ.symm ((φ g').1, o.2)
      let v := u⁻¹ * g'
      have hphi_u : φ u = ((φ g').1, o.2) := φ.apply_symm_apply _
      have hu_m1 : moves₁ u := ⟨by rw [hphi_u]; exact hw₁', by rw [hphi_u]⟩
      have huv_eq : u * v = g' := mul_inv_cancel_left u g'
      have hv_m2 : moves₂ v := by
        have huv_phi : (act₁.smul u (φ v).1, act₂.smul u (φ v).2) = φ g' := by
          rw [← hphi u v, huv_eq]
        have hu_o₁ : act₁.smul u o.1 = (φ g').1 := by
          have := (congrArg Prod.fst (hphi_one u)).symm
          rwa [hphi_u] at this
        have hu_o₂ : act₂.smul u o.2 = o.2 := by
          have := (congrArg Prod.snd (hphi_one u)).symm
          rwa [hphi_u] at this
        have hv₁ : (φ v).1 = o.1 := by
          have h1 : act₁.smul u (φ v).1 = act₁.smul u o.1 :=
            (congrArg Prod.fst huv_phi).trans hu_o₁.symm
          have h1' := congrArg (act₁.smul u⁻¹) h1
          simpa [← act_mul_smul, act_one_smul] using h1'
        have hv₂ : T₂.Adj o.2 (φ v).2 := by
          have h2 := hAdj₂ u⁻¹ hw₂'
          have h2_eq : act₂.smul u (φ v).2 = (φ g').2 := congrArg Prod.snd huv_phi
          have huinv_o₂ : act₂.smul u⁻¹ o.2 = o.2 := by
            have := congrArg (act₂.smul u⁻¹) hu_o₂
            simpa [← act_mul_smul, act_one_smul] using this.symm
          rw [huinv_o₂, ← h2_eq, ← act_mul_smul, inv_mul_cancel, act_one_smul] at h2
          exact h2
        exact ⟨hv₂, hv₁⟩
      have hu_nb : u ∈ Cay.neighborSet 1 :=
        φ.map_rel_iff.mp (SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hu_m1.1, hu_m1.2.symm⟩))
      have hv_nb : v ∈ Cay.neighborSet 1 :=
        φ.map_rel_iff.mp (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hv_m2.1, hv_m2.2.symm⟩))
      rw [hnb1_eq] at hu_nb hv_nb
      obtain ⟨⟨s₁, b₁⟩, hs₁⟩ := hu_nb
      obtain ⟨⟨s₂, b₂⟩, hs₂⟩ := hv_nb
      have hne_side :
          ∃ (a : A) (sa : Bool) (x : X) (sx : Bool),
            evalSignGen R (Sum.inl a, sa) * evalSignGen R (Sum.inr x, sx) *
              evalSignGen R (Sum.inl a, sa) * evalSignGen R (Sum.inr x, sx) = 1 := by
        have hA_ne : Nonempty A := by
          have hpos : 0 < Nat.card (T₁.neighborSet o.1) :=
            Nat.card_pos_iff.mpr ⟨⟨(φ g').1, hw₁'⟩, inferInstance⟩
          rw [hdeg₁'] at hpos
          exact Fintype.card_pos_iff.mp (by omega)
        have hX_ne : Nonempty X := by
          have hpos : 0 < Nat.card (T₂.neighborSet o.2) :=
            Nat.card_pos_iff.mpr ⟨⟨(φ g').2, hw₂'⟩, inferInstance⟩
          rw [hdeg₂'] at hpos
          exact Fintype.card_pos_iff.mp (by omega)
        obtain ⟨a₀⟩ := hA_ne
        obtain ⟨x₀⟩ := hX_ne
        have hnv_m1 : ¬ moves₁ v := fun h ↦ hnot_both v ⟨h, hv_m2⟩
        cases s₁ with
        | inl a =>
          cases s₂ with
          | inl a' =>
            have h1 : moves₁ (evalSignGen R (Sum.inl a, true)) :=
              (hmoves₁_sign (Sum.inl a) b₁).mp (hs₁.symm ▸ hu_m1)
            have h2 : ¬ moves₁ (evalSignGen R (Sum.inl a', true)) :=
              fun h ↦ hnv_m1 (hs₂ ▸ (hmoves₁_sign (Sum.inl a') b₂).mpr h)
            exact False.elim (h2 ((hsep a' x₀).mpr ((hsep a x₀).mp h1)))
          | inr x =>
            refine ⟨a, b₁, x, b₂, ?_⟩
            rw [hs₁, hs₂]
            calc u * v * u * v = (u * v) * (u * v) := by group
              _ = 1 := by rw [huv_eq, hg'2]
        | inr x =>
          cases s₂ with
          | inl a =>
            refine ⟨a, b₂, x, b₁, ?_⟩
            rw [hs₁, hs₂]
            calc v * u * v * u = u⁻¹ * ((u * v) * (u * v)) * u := by group
              _ = 1 := by rw [huv_eq, hg'2]; group
          | inr x' =>
            have h1 : moves₁ (evalSignGen R (Sum.inr x, true)) :=
              (hmoves₁_sign (Sum.inr x) b₁).mp (hs₁.symm ▸ hu_m1)
            have h2 : ¬ moves₁ (evalSignGen R (Sum.inr x', true)) :=
              fun h ↦ hnv_m1 (hs₂ ▸ (hmoves₁_sign (Sum.inr x') b₂).mpr h)
            have hna₀ : ¬ moves₁ (evalSignGen R (Sum.inl a₀, true)) :=
              fun h ↦ (hsep a₀ x).mp h h1
            exact False.elim (h2 (by_contra fun hnx' ↦ hna₀ ((hsep a₀ x').mpr hnx')))
      obtain ⟨a, sa, x, sx, hsq_one⟩ := hne_side
      let u_let : BMWSignedLetter (bmwOrderTwoGensA R) :=
        ⟨a, sa, fun h ↦ False.elim (not_sq_mem_of_isPositivePresentation hR.2 (Sum.inl a) h)⟩
      let v_let : BMWSignedLetter (bmwOrderTwoGensX R) :=
        ⟨x, sx, fun h ↦ False.elim (not_sq_mem_of_isPositivePresentation hR.2 (Sum.inr x) h)⟩
      obtain ⟨u'_let, v'_let, hmem_sq, hrel_sq⟩ := positiveBMW_corner_rel hR u_let v_let
      set u₀ := evalSignGen R (Sum.inl a, sa)
      set v₀ := evalSignGen R (Sum.inr x, sx)
      set u₀' := evalSignGen R (Sum.inl u'_let.gen, u'_let.sign)
      set v₀' := evalSignGen R (Sum.inr v'_let.gen, v'_let.sign)
      have hprod_eq : u₀ * v₀ = u₀' * v₀' := by
        have h1 : u₀ * v₀ * (u₀ * v₀) = u₀ * v₀ * (u₀' * v₀') := by
          rw [← mul_assoc (u₀ * v₀), hsq_one, ← mul_assoc (u₀ * v₀), hrel_sq]
        exact mul_left_cancel h1
      have hu₀_eq : u₀ = u₀' := by
        by_cases hA1 : moves₁ (evalSignGen R (Sum.inl a, true))
        · have hu₀_1 : moves₁ u₀ := (hmoves₁_sign (Sum.inl a) sa).mpr hA1
          have hv₀_2 : moves₂ v₀ := (hmoves_or (Sum.inr x, sx)).resolve_left
            (fun h ↦ (hsep a x).mp hA1 ((hmoves₁_sign (Sum.inr x) sx).mp h))
          have hu₀'_1 : moves₁ u₀' := (hmoves₁_sign (Sum.inl u'_let.gen) u'_let.sign).mpr
            ((hsep u'_let.gen x).mpr ((hsep a x).mp hA1))
          have hv₀'_2 : moves₂ v₀' := (hmoves_or (Sum.inr v'_let.gen, v'_let.sign)).resolve_left
            (fun h ↦ (hsep a v'_let.gen).mp hA1
              ((hmoves₁_sign (Sum.inr v'_let.gen) v'_let.sign).mp h))
          apply φ.injective
          apply Prod.ext
          · have h1 := congrArg (fun z ↦ (φ z).1) hprod_eq
            rw [hphi u₀ v₀, hphi u₀' v₀'] at h1
            dsimp only at h1
            rw [hv₀_2.2, hv₀'_2.2] at h1
            rwa [hphi_one u₀, hphi_one u₀']
          · exact hu₀_1.2.trans hu₀'_1.2.symm
        · have hu₀_2 : moves₂ u₀ := (hmoves_or (Sum.inl a, sa)).resolve_left
            (fun h ↦ hA1 ((hmoves₁_sign (Sum.inl a) sa).mp h))
          have hv₀_1 : moves₁ v₀ := (hmoves₁_sign (Sum.inr x) sx).mpr
            (by_contra fun h ↦ hA1 ((hsep a x).mpr h))
          have hu₀'_2 : moves₂ u₀' := (hmoves_or (Sum.inl u'_let.gen, u'_let.sign)).resolve_left
            (fun h ↦ hA1 ((hsep a x).mpr ((hsep u'_let.gen x).mp
              ((hmoves₁_sign (Sum.inl u'_let.gen) u'_let.sign).mp h))))
          have hv₀'_1 : moves₁ v₀' := (hmoves₁_sign (Sum.inr v'_let.gen) v'_let.sign).mpr
            (by_contra fun h ↦ hA1 ((hsep a v'_let.gen).mpr h))
          apply φ.injective
          apply Prod.ext
          · exact hu₀_2.2.trans hu₀'_2.2.symm
          · have h2 := congrArg (fun z ↦ (φ z).2) hprod_eq
            rw [hphi u₀ v₀, hphi u₀' v₀'] at h2
            dsimp only at h2
            rw [hv₀_1.2, hv₀'_1.2] at h2
            rwa [hphi_one u₀, hphi_one u₀']
      have hv₀_eq : v₀ = v₀' := mul_left_cancel (hu₀_eq ▸ hprod_eq)
      have hu_let_eq : u'_let = u_let := by
        have h := heval_inj hu₀_eq.symm
        exact BMWSignedLetter.ext (Sum.inl.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
      have hv_let_eq : v'_let = v_let := by
        have h := heval_inj hv₀_eq.symm
        exact BMWSignedLetter.ext (Sum.inr.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
      subst hu_let_eq hv_let_eq
      rcases hmem_sq with h | h | h | h <;>
        · obtain ⟨h1, h2, h3⟩ := positive_square_sign_constraints hR.2 h
          exact h3 ⟨h2, h1⟩

/-- Every group defined by a positive BMW presentation satisfies `IsMulTorsionFree`. -/
theorem IsPositiveBMWPresentation.isMulTorsionFree {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))} (hR : IsPositiveBMWPresentation R) :
    IsMulTorsionFree (PresentedGroup R) :=
  isMulTorsionFree_iff_not_isOfFinOrder.mpr fun _ hne hfin ↦ hne (hR.isTorsionFree _ hfin)

end PositiveBMWTorsionFree

/-! ### 3. Examples and Necessity of Positivity -/

section Examples

/-- Balanced positive example: `PresentedGroup Group.bmwCommRelators` (`≃ ℤ × ℤ`) is
torsion-free. -/
theorem isTorsionFree_presentedGroup_bmwCommRelators :
    ∀ g : PresentedGroup bmwCommRelators, IsOfFinOrder g → g = 1 :=
  isPositiveBMWPresentation_bmwCommRelators.isTorsionFree

/-- Unbalanced positive example: `PresentedGroup Group.bmwKleinRelators` (the Klein-bottle
group) is torsion-free. -/
theorem isTorsionFree_presentedGroup_bmwKleinRelators :
    ∀ g : PresentedGroup bmwKleinRelators, IsOfFinOrder g → g = 1 :=
  isPositiveBMWPresentation_bmwKleinRelators.isTorsionFree

/-- Non-positive example: `PresentedGroup Group.bmwZ2ProdZ2Relators` (`≃ ℤ/2ℤ × ℤ/2ℤ`, a
non-positive BMW presentation with `R₂ ≠ ∅`) contains a nontrivial element of order `2`. -/
theorem exists_orderTwo_presentedGroup_bmwZ2ProdZ2Relators :
    ∃ g : PresentedGroup bmwZ2ProdZ2Relators, g ≠ 1 ∧ IsOfFinOrder g ∧ orderOf g = 2 := by
  let g : PresentedGroup bmwZ2ProdZ2Relators := PresentedGroup.of (Sum.inl ())
  have hg2 : g ^ 2 = 1 := by
    have hmem : (FreeGroup.of (Sum.inl ())) ^ 2 ∈ bmwZ2ProdZ2Relators := Set.mem_insert _ _
    have h1 := PresentedGroup.one_of_mem hmem
    rw [map_pow] at h1
    exact h1
  let f : Unit ⊕ Unit → Multiplicative (ZMod 2)
    | Sum.inl () => Multiplicative.ofAdd (1 : ZMod 2)
    | Sum.inr () => 1
  let hom : PresentedGroup bmwZ2ProdZ2Relators →* Multiplicative (ZMod 2) :=
    PresentedGroup.toGroup (f := f) fun r hr ↦ by
      rw [bmwZ2ProdZ2Relators_def] at hr
      rcases hr with rfl | rfl | rfl
      · rw [map_pow, FreeGroup.lift_apply_of]
        decide
      · rw [map_pow, FreeGroup.lift_apply_of]
        decide
      · rw [bmwSquareRel_def, bmwSignedGenA_true, bmwSignedGenX_true, map_mul, map_mul, map_mul,
          FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
        decide
  have hg_ne : g ≠ 1 := fun h1 ↦ by
    have hmap : hom g = 1 := by rw [h1, map_one]
    have hval : hom g = Multiplicative.ofAdd (1 : ZMod 2) := by
      change PresentedGroup.toGroup _ (PresentedGroup.of (Sum.inl ())) = _
      rw [PresentedGroup.toGroup.of]
    rw [hval] at hmap
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hmap
  refine ⟨g, hg_ne, isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hg2⟩, ?_⟩
  exact orderOf_eq_prime hg2 hg_ne

/-- Positivity cannot be dropped from `Group.IsPositiveBMWPresentation.isTorsionFree`, as
`PresentedGroup Group.bmwZ2ProdZ2Relators` is not torsion-free. -/
theorem not_isTorsionFree_presentedGroup_bmwZ2ProdZ2Relators :
    ¬ (∀ g : PresentedGroup bmwZ2ProdZ2Relators, IsOfFinOrder g → g = 1) := by
  intro htf
  obtain ⟨g, hne, hfin, _⟩ := exists_orderTwo_presentedGroup_bmwZ2ProdZ2Relators
  exact hne (htf g hfin)

end Examples

end Group

end
