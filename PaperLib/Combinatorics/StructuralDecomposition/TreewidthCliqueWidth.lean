module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.StructuralDecomposition.CliqueWidth

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Treewidth Bounds from Feedback Vertex Sets and Clique-Width Bounds from Treewidth

This module proves two fundamental structural parameter inequalities on finite simple graphs under
standard Lean axioms:

1. **Treewidth from feedback vertex number (`treewidth_le_feedbackVertexNum_add_one`)**:
   Adding a minimum feedback vertex set `S` of `G` to every bag of a width-`≤ 1` tree decomposition
   of the forest `G \ S` produces a tree decomposition of `G` of width at most `|S| + 1`, giving
   `G.treewidth ≤ G.feedbackVertexNum.toNat + 1`.
2. **Clique-width from treewidth (`cliqueWidth_le_two_pow_treewidth_add_one`)**:
   Following Corneil and Rotics (2005), every finite graph `G` of treewidth at most `k` admits a
   clique-width `(2 ^ (k + 1) + 1)`-expression (`G.HasCliqueWidth (2 ^ (k + 1) + 1)`), giving
   `G.cliqueWidth ≤ 2 ^ (G.treewidth + 1) + 1`. Using a global proper `(k + 1)`-coloring of the
   bag-completion graph of `(T, X)`, each bottom-up subtree state encodes future adjacencies to the
   current root bag by a subset mask in `Fin (k + 1) → Bool` plus one fresh introduction label.

## Main results

* `PaperLib.SimpleGraph.hasTreewidthLe_feedbackVertexNum_add_one`: every finite graph `G` has
  `G.HasTreewidthLe (G.feedbackVertexNum.toNat + 1)`.
* `PaperLib.SimpleGraph.treewidth_le_feedbackVertexNum_add_one`:
  `G.treewidth ≤ G.feedbackVertexNum.toNat + 1`.
* `PaperLib.SimpleGraph.hasCliqueWidth_two_pow_add_one_of_hasTreewidthLe`: if `G.HasTreewidthLe k`
  on a finite vertex type, then `G.HasCliqueWidth (2 ^ (k + 1) + 1)`.
* `PaperLib.SimpleGraph.cliqueWidth_le_two_pow_treewidth_add_one`:
  `G.cliqueWidth ≤ 2 ^ (G.treewidth + 1) + 1`.

## References

* H. L. Bodlaender, *A tourist guide through treewidth*, Acta Cybernet. 11(1–2):1–21, 1993.
* D. G. Corneil and U. Rotics, *On the relationship between clique-width and treewidth*, SIAM J.
  Comput. 34(4):825–847, 2005, `doi:10.1137/S0097539701385351`.
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

section FeedbackToTreewidth

variable {V : Type*}

/-- Every finite simple graph `G` has treewidth at most `G.feedbackVertexNum.toNat + 1`, obtained
by adding a minimum feedback vertex set `S` to every bag of a width-`≤ 1` tree decomposition of the
acyclic graph `G.induce Sᶜ`. -/
theorem hasTreewidthLe_feedbackVertexNum_add_one [Finite V] (G : SimpleGraph V) :
    G.HasTreewidthLe (G.feedbackVertexNum.toNat + 1) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS_card, hS_fvs⟩ := G.feedbackVertexNum_exists
  have hS_fin : S.Finite := Set.toFinite S
  have hS_toNat : S.ncard = G.feedbackVertexNum.toNat := by
    rw [← hS_card, ← hS_fin.cast_ncard_eq]
    rfl
  have hacyc : (G.induce (Sᶜ : Set V)).IsAcyclic := G.isFeedbackVertexSet_iff.mp hS_fvs
  have htw1 : (G.induce (Sᶜ : Set V)).HasTreewidthLe 1 :=
    (G.induce (Sᶜ : Set V)).hasTreewidthLe_treewidth.mono
      (SimpleGraph.treewidth_le_one_iff_isAcyclic.mpr hacyc)
  obtain ⟨n, T, X, hTD, hbags⟩ := htw1
  obtain ⟨t₀⟩ := hTD.isTree.connected.nonempty
  let X' : Fin n → Set V := fun t ↦ Subtype.val '' X t ∪ S
  rw [← hS_toNat]
  refine ⟨n, T, X', ⟨hTD.isTree, ?_, ?_, ?_⟩, fun t ↦ ⟨Set.toFinite _, ?_⟩⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hv : v ∈ S
    · exact ⟨t₀, Or.inr hv⟩
    · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex ⟨v, hv⟩
      exact ⟨t, Or.inl ⟨⟨v, hv⟩, ht, rfl⟩⟩
  · intro u v hadj
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · exact ⟨t₀, Or.inr hu, Or.inr hv⟩
      · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex ⟨v, hv⟩
        exact ⟨t, Or.inr hu, Or.inl ⟨⟨v, hv⟩, ht, rfl⟩⟩
    · by_cases hv : v ∈ S
      · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex ⟨u, hu⟩
        exact ⟨t, Or.inl ⟨⟨u, hu⟩, ht, rfl⟩, Or.inr hv⟩
      · obtain ⟨t, htu, htv⟩ := hTD.exists_bag_of_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hadj
        exact ⟨t, Or.inl ⟨⟨u, hu⟩, htu, rfl⟩, Or.inl ⟨⟨v, hv⟩, htv, rfl⟩⟩
  · intro v
    by_cases hv : v ∈ S
    · have huniv : {t : Fin n | v ∈ X' t} = Set.univ := by
        ext t; simp [X', hv]
      rw [huniv]
      intro a b
      obtain ⟨p⟩ := hTD.isTree.connected.preconnected a.1 b.1
      exact ⟨p.induce Set.univ fun _ _ ↦ trivial⟩
    · have hfib : {t : Fin n | v ∈ X' t} = {t : Fin n | ⟨v, hv⟩ ∈ X t} := by
        ext t
        simp only [Set.mem_ofPred_eq, X', Set.mem_union, Set.mem_image, Subtype.exists]
        refine ⟨?_, fun h ↦ Or.inl ⟨v, hv, h, rfl⟩⟩
        rintro (⟨w, hw, hwX, rfl⟩ | hvS)
        · exact hwX
        · exact (hv hvS).elim
      rw [hfib]
      exact hTD.preconnected_fiber ⟨v, hv⟩
  · have hunion : (X' t).ncard ≤ (Subtype.val '' X t).ncard + S.ncard :=
      Set.ncard_union_le (Subtype.val '' X t) S
    have himg : (Subtype.val '' X t).ncard = (X t).ncard :=
      Set.ncard_image_of_injective (X t) Subtype.coe_injective
    have hxt := (hbags t).2
    omega

/-- On any finite simple graph `G`, `G.treewidth ≤ G.feedbackVertexNum.toNat + 1`. -/
theorem treewidth_le_feedbackVertexNum_add_one [Finite V] (G : SimpleGraph V) :
    G.treewidth ≤ G.feedbackVertexNum.toNat + 1 :=
  SimpleGraph.treewidth_le_iff.mpr (hasTreewidthLe_feedbackVertexNum_add_one G)

end FeedbackToTreewidth

section TreewidthToCliqueWidth

private abbrev Mask (k : ℕ) : Type := Fin (k + 1) → Bool

private noncomputable def maskEquiv (k : ℕ) : Mask k ≃ Fin (2 ^ (k + 1)) :=
  (Fintype.equivFin (Mask k)).trans <| (Fin.castOrderIso <| by
    simp [Mask, Fintype.card_fin, Fintype.card_bool]).toEquiv

private noncomputable def encMask {k : ℕ} : Option (Mask k) → Fin (2 ^ (k + 1) + 1)
  | some m => Fin.castSucc (maskEquiv k m)
  | none => Fin.last (2 ^ (k + 1))

private lemma encMask_injective (k : ℕ) : Function.Injective (@encMask k) := by
  rintro (_ | m₁) (_ | m₂) h
  · rfl
  · exact (Fin.castSucc_ne_last _ h.symm).elim
  · exact (Fin.castSucc_ne_last _ h).elim
  · exact congrArg some ((maskEquiv k).injective (Fin.castSucc_inj.mp h))

private lemma encMask_some_ne_none {k : ℕ} (m : Mask k) :
    encMask (some m) ≠ encMask none :=
  Fin.castSucc_ne_last _

/-- Bundled clique-width `(2 ^ (k + 1) + 1)`-expression realizing `H : SimpleGraph U` (`U : Type`)
with each vertex `x` carrying label `encMask (some (target (iso.toEquiv x)))`. -/
private structure CwState (k : ℕ) {U : Type} (H : SimpleGraph U)
    (target : U → Mask k) : Type where
  expr : CwExpr (2 ^ (k + 1) + 1)
  iso : expr.graph ≃g H
  label_eq : ∀ x : expr.Vertex, expr.label x = encMask (some (target (iso.toEquiv x)))

private lemma nonempty_cwState_congr {k : ℕ} {U₁ U₂ : Type} {H₁ : SimpleGraph U₁}
    {H₂ : SimpleGraph U₂} {t₁ : U₁ → Mask k} {t₂ : U₂ → Mask k}
    (e : H₁ ≃g H₂) (ht : ∀ u, t₁ u = t₂ (e.toEquiv u)) (h : Nonempty (CwState k H₁ t₁)) :
    Nonempty (CwState k H₂ t₂) := by
  obtain ⟨s⟩ := h
  exact ⟨⟨s.expr, s.iso.trans e, fun x ↦ by rw [s.label_eq x, ht (s.iso.toEquiv x)]; rfl⟩⟩

private lemma nonempty_emptyCwState (k : ℕ) {U : Type} (hempty : IsEmpty U) (H : SimpleGraph U)
    (target : U → Mask k) : Nonempty (CwState k H target) :=
  ⟨{ expr := .empty
     iso :=
       { toEquiv := ⟨fun x ↦ x.elim, fun u ↦ hempty.elim u, fun x ↦ x.elim, fun u ↦ hempty.elim u⟩
         map_rel_iff' := fun {x} ↦ x.elim }
     label_eq := fun x ↦ x.elim }⟩

private lemma nonempty_unionCwState {k : ℕ} {U₁ U₂ : Type} {H₁ : SimpleGraph U₁}
    {H₂ : SimpleGraph U₂} {t₁ : U₁ → Mask k} {t₂ : U₂ → Mask k}
    (h₁ : Nonempty (CwState k H₁ t₁)) (h₂ : Nonempty (CwState k H₂ t₂)) :
    Nonempty (CwState k (H₁ ⊕g H₂) (Sum.elim t₁ t₂)) := by
  obtain ⟨s₁⟩ := h₁; obtain ⟨s₂⟩ := h₂
  refine ⟨⟨.union s₁.expr s₂.expr,
    { toEquiv := s₁.iso.toEquiv.sumCongr s₂.iso.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        rw [CwExpr.graph_union]
        rcases a with a | a <;> rcases b with b | b
        · simpa using s₁.iso.map_rel_iff
        · simp
        · simp
        · simpa using s₂.iso.map_rel_iff },
    fun x ↦ ?_⟩⟩
  rcases x with x | y
  · exact s₁.label_eq x
  · exact s₂.label_eq y

/-- Sequential relabeling along an idempotent mask map `f` (`∀ m, f (f m) = f m`). -/
private lemma projectCwState_aux {k : ℕ} {U : Type} {H : SimpleGraph U}
    {target : U → Mask k} (s : CwState k H target) (f : Mask k → Mask k)
    (hf_idem : ∀ m, f (f m) = f m) :
    ∀ (l : List (Mask k)), l.Nodup → (∀ m ∈ l, f m ≠ m) →
      ∃ (e : CwExpr (2 ^ (k + 1) + 1)) (iso : e.graph ≃g H),
        ∀ x : e.Vertex,
          e.label x =
            encMask (some (if target (iso.toEquiv.toFun x) ∈ l then f (target (iso.toEquiv.toFun x))
              else target (iso.toEquiv.toFun x)))
  | [], _, _ => ⟨s.expr, s.iso, fun x ↦ by simpa using s.label_eq x⟩
  | m :: l, hnodup, hne_mem => by
      classical
      have hm_not : m ∉ l := (List.nodup_cons.mp hnodup).1
      have hnodup_l : l.Nodup := (List.nodup_cons.mp hnodup).2
      have hne_l : ∀ m' ∈ l, f m' ≠ m' := fun m' hm' ↦ hne_mem m' (List.mem_cons_of_mem m hm')
      have hfm_ne : f m ≠ m := hne_mem m List.mem_cons_self
      have henc_ne : encMask (some m) ≠ encMask (some (f m)) :=
        fun h ↦ hfm_ne (Option.some.inj (encMask_injective k h)).symm
      obtain ⟨e_l, iso_l, hlab_l⟩ := projectCwState_aux s f hf_idem l hnodup_l hne_l
      let e' := CwExpr.relabel (encMask (some m)) (encMask (some (f m))) henc_ne e_l
      refine ⟨e', iso_l, fun x ↦ ?_⟩
      change (if e_l.label x = encMask (some m) then encMask (some (f m)) else e_l.label x) = _
      rw [hlab_l x]
      generalize target (iso_l.toEquiv.toFun x) = t
      by_cases htm : t = m
      · subst htm
        have hnot_mem : (if t ∈ l then f t else t) = t := ite_eq_right hm_not
        rw [hnot_mem]
        simp
      · have hcur_ne : (if t ∈ l then f t else t) ≠ m := by
          split_ifs with htl
          · intro hft
            exact hfm_ne (by rw [← hft, hf_idem t])
          · exact htm
        have henc_cur_ne :
            encMask (some (if t ∈ l then f t else t)) ≠ encMask (some m) :=
          fun h ↦ hcur_ne (Option.some.inj (encMask_injective k h))
        rw [ite_eq_right_iff.mpr fun h ↦ (henc_cur_ne h).elim]
        congr 2
        have hmem_iff : (t ∈ m :: l) ↔ t ∈ l := by simp [htm]
        simp [hmem_iff]

private lemma nonempty_projectCwState {k : ℕ} {U : Type} {H : SimpleGraph U}
    {target : U → Mask k} (hs : Nonempty (CwState k H target)) (keep : Mask k) :
    Nonempty (CwState k H (fun u i ↦ target u i && keep i)) := by
  classical
  obtain ⟨s⟩ := hs
  let f : Mask k → Mask k := fun m i ↦ m i && keep i
  have hf_idem : ∀ m, f (f m) = f m := fun m ↦ by funext i; simp [f]
  let ms : List (Mask k) := (Finset.univ.filter fun m : Mask k ↦ f m ≠ m).toList
  have hnodup : ms.Nodup := Finset.nodup_toList _
  have hne_mem : ∀ m ∈ ms, f m ≠ m := fun m hm ↦
    (Finset.mem_filter.mp (Finset.mem_toList.mp hm)).2
  obtain ⟨e', iso', hlab'⟩ := projectCwState_aux s f hf_idem ms hnodup hne_mem
  refine ⟨⟨e', iso', fun x ↦ ?_⟩⟩
  rw [hlab' x]
  congr 2
  generalize target (iso'.toEquiv.toFun x) = t
  by_cases h : f t = t
  · split_ifs
    · exact rfl
    · exact h.symm
  · have hmem : t ∈ ms :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact ite_eq_left hmem

/-- Graph obtained from `H : SimpleGraph U` by adjoining one vertex `Unit` adjacent to
`{u | p u}`. -/
private def snocGraph {U : Type} (H : SimpleGraph U) (p : U → Bool) : SimpleGraph (U ⊕ Unit) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr () => p u = true
    | .inr (), .inl u => p u = true
    | .inr (), .inr () => False
  symm := ⟨fun a b h ↦ by
    rcases a with u | ⟨⟩ <;> rcases b with v | ⟨⟩
    exacts [H.adj_symm h, h, h, h]⟩
  loopless.irrefl
    | .inl u, h => H.loopless.irrefl u h
    | .inr (), h => h

private lemma joinNoneList_aux {k : ℕ} {U : Type} {H : SimpleGraph U}
    {target : U → Mask k} (s : CwState k H target) :
    ∀ (l : List (Mask k)),
      ∃ (e : CwExpr (2 ^ (k + 1) + 1)) (eqV : e.Vertex ≃ U ⊕ Unit),
        (∀ x, e.label x = match eqV.toFun x with
          | Sum.inl u => encMask (some (target u))
          | Sum.inr () => encMask none) ∧
        (∀ x y, e.graph.Adj x y ↔
          (snocGraph H (fun u ↦ decide (target u ∈ l))).Adj (eqV.toFun x) (eqV.toFun y))
  | [] => by
      let e₀ : CwExpr (2 ^ (k + 1) + 1) := .union s.expr (.vertex (encMask none))
      let eqV : e₀.Vertex ≃ U ⊕ Unit := s.iso.toEquiv.sumCongr (Equiv.refl Unit)
      refine ⟨e₀, eqV, ?_, ?_⟩
      · rintro (x | ⟨⟩)
        · exact s.label_eq x
        · rfl
      · rintro (x | ⟨⟩) (y | ⟨⟩)
        · exact s.iso.map_rel_iff.symm
        · exact ⟨False.elim, fun h ↦ Bool.false_ne_true h⟩
        · exact ⟨False.elim, fun h ↦ Bool.false_ne_true h⟩
        · exact Iff.rfl
  | m :: l => by
      classical
      obtain ⟨e_l, eqV, hlab, hadj⟩ := joinNoneList_aux s l
      let e' := CwExpr.join (encMask (some m)) (encMask none) (encMask_some_ne_none m) e_l
      refine ⟨e', eqV, hlab, fun x y ↦ ?_⟩
      change (e_l.graph.Adj x y ∨
          (e_l.label x = encMask (some m) ∧ e_l.label y = encMask none) ∨
          (e_l.label x = encMask none ∧ e_l.label y = encMask (some m))) ↔ _
      rw [hadj x y, hlab x, hlab y]
      have hinj : ∀ {a b : Mask k}, encMask (some a) = encMask (some b) ↔ a = b :=
        fun {a b} ↦ ⟨fun h ↦ Option.some.inj (encMask_injective k h), fun h ↦ h ▸ rfl⟩
      rcases eqV.toFun x with u | ⟨⟩ <;> rcases eqV.toFun y with v | ⟨⟩
      · refine ⟨?_, fun h ↦ Or.inl h⟩
        rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact h
        · exact (encMask_some_ne_none (target v) h2).elim
        · exact (encMask_some_ne_none (target u) h1).elim
      · change (decide (target u ∈ l) = true ∨
            (encMask (some (target u)) = encMask (some m) ∧ encMask none = encMask none) ∨
            (encMask (some (target u)) = encMask none ∧ encMask none = encMask (some m))) ↔
          decide (target u ∈ m :: l) = true
        simp only [decide_eq_true_eq, List.mem_cons, hinj]
        refine ⟨?_, ?_⟩
        · rintro (hl | ⟨htu, _⟩ | ⟨h1, _⟩)
          · exact Or.inr hl
          · exact Or.inl htu
          · exact (encMask_some_ne_none (target u) h1).elim
        · rintro (htu | hl)
          · exact Or.inr (Or.inl ⟨htu, trivial⟩)
          · exact Or.inl hl
      · change (decide (target v ∈ l) = true ∨
            (encMask none = encMask (some m) ∧ encMask (some (target v)) = encMask none) ∨
            (encMask none = encMask none ∧ encMask (some (target v)) = encMask (some m))) ↔
          decide (target v ∈ m :: l) = true
        simp only [decide_eq_true_eq, List.mem_cons, hinj]
        refine ⟨?_, ?_⟩
        · rintro (hl | ⟨h1, _⟩ | ⟨_, htv⟩)
          · exact Or.inr hl
          · exact (encMask_some_ne_none m h1.symm).elim
          · exact Or.inl htv
        · rintro (htv | hl)
          · exact Or.inr (Or.inr ⟨trivial, htv⟩)
          · exact Or.inl hl
      · change (False ∨
            (encMask none = encMask (some m) ∧ encMask none = encMask none) ∨
            (encMask none = encMask none ∧ encMask none = encMask (some m))) ↔ False
        refine ⟨?_, False.elim⟩
        rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact h
        · exact encMask_some_ne_none m h1.symm
        · exact encMask_some_ne_none m h2.symm

private lemma nonempty_snocCwState {k : ℕ} {U : Type} {H : SimpleGraph U}
    {target : U → Mask k} (hs : Nonempty (CwState k H target)) (c₀ : Fin (k + 1))
    (m₀ : Mask k) :
    Nonempty (CwState k (snocGraph H (fun u ↦ target u c₀)) (Sum.elim target (fun _ ↦ m₀))) := by
  classical
  obtain ⟨s⟩ := hs
  let ms : List (Mask k) := (Finset.univ.filter fun m : Mask k ↦ m c₀ = true).toList
  obtain ⟨e₁, eqV, hlab₁, hadj₁⟩ := joinNoneList_aux s ms
  let e₂ := CwExpr.relabel (encMask none) (encMask (some m₀)) (encMask_some_ne_none m₀).symm e₁
  have hpred : (fun u ↦ decide (target u ∈ ms)) = (fun u ↦ target u c₀) := by
    funext u; simp [ms]
  refine ⟨⟨e₂, { toEquiv := eqV, map_rel_iff' := fun {x y} ↦ ?_ }, fun x ↦ ?_⟩⟩
  · change (snocGraph H (fun u ↦ target u c₀)).Adj (eqV.toFun x) (eqV.toFun y) ↔ e₁.graph.Adj x y
    rw [← hpred, hadj₁ x y]
  · change (if e₁.label x = encMask none then encMask (some m₀) else e₁.label x) =
      encMask (some (Sum.elim target (fun _ ↦ m₀) (eqV.toFun x)))
    rw [hlab₁ x]
    rcases eqV.toFun x with u | ⟨⟩
    · exact ite_eq_right_iff.mpr fun h ↦ (encMask_some_ne_none (target u) h).elim
    · simp

/-- Target neighborhood mask of `v : V` toward a bag `B : Set V` under coloring `col`. -/
private def bagMask {V : Type} [Fintype V] {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Fin (k + 1)) (B : Set V) [DecidablePred (· ∈ B)] (v : V) : Mask k :=
  fun c ↦ decide (∃ w, w ∈ B ∧ col w = c ∧ G.Adj v w)

/-- Adding vertices of `L ⊆ B` one by one via `nonempty_snocCwState`. -/
private lemma nonempty_addBagVerticesCwState {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : V → Fin (k + 1))
    (B : Set V) [DecidablePred (· ∈ B)]
    (hcolB : ∀ ⦃x y : V⦄, x ∈ B → y ∈ B → x ≠ y → col x ≠ col y) :
    ∀ (L : List V), L.Nodup → (∀ u ∈ L, u ∈ B) →
      ∀ (S : Finset V), (∀ u ∈ L, u ∉ S) →
        Nonempty (CwState k (G.induce (S : Set V)) (fun u ↦ bagMask G col B u.1)) →
        Nonempty (CwState k (G.induce ((S ∪ L.toFinset : Finset V) : Set V))
          (fun u ↦ bagMask G col B u.1))
  | [], _, _, S, _, hst => by
      have heq : (S ∪ ([] : List V).toFinset) = S := by simp
      rwa [heq]
  | u₀ :: L, hnodup, hLB, S, hdisj, hst => by
      have hu₀L : u₀ ∉ L := (List.nodup_cons.mp hnodup).1
      have hnodupL : L.Nodup := (List.nodup_cons.mp hnodup).2
      have hLB' : ∀ u ∈ L, u ∈ B := fun u hu ↦ hLB u (List.mem_cons_of_mem u₀ hu)
      have hu₀B : u₀ ∈ B := hLB u₀ List.mem_cons_self
      have hu₀S : u₀ ∉ S := hdisj u₀ List.mem_cons_self
      have hst₁ := nonempty_snocCwState hst (col u₀) (bagMask G col B u₀)
      let isoSnoc : snocGraph (G.induce (S : Set V))
          (fun u ↦ bagMask G col B u.1 (col u₀)) ≃g
          G.induce ((insert u₀ S : Finset V) : Set V) :=
        { toEquiv :=
            { toFun := Sum.elim (fun u ↦ ⟨u.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem u.2)⟩)
                (fun _ ↦ ⟨u₀, Finset.mem_coe.mpr (Finset.mem_insert_self u₀ S)⟩)
              invFun := fun z ↦
                if h : z.1 = u₀ then .inr ()
                else .inl ⟨z.1, (Finset.mem_insert.mp (Finset.mem_coe.mp z.2)).resolve_left h⟩
              left_inv := by
                rintro (⟨v, hv⟩ | ⟨⟩)
                · have hne : v ≠ u₀ := fun h ↦ hu₀S (h ▸ hv)
                  simp [hne]
                · simp
              right_inv := fun ⟨v, hv⟩ ↦ by
                by_cases h : v = u₀ <;> simp [h] }
          map_rel_iff' := fun {a b} ↦ by
            rcases a with ⟨u, hu⟩ | ⟨⟩ <;> rcases b with ⟨v, hv⟩ | ⟨⟩
            · exact Iff.rfl
            · change G.Adj u u₀ ↔ bagMask G col B u (col u₀) = true
              simp only [bagMask, decide_eq_true_eq]
              refine ⟨fun h ↦ ⟨u₀, hu₀B, rfl, h⟩, fun ⟨w, hwB, hcw, hadj⟩ ↦ ?_⟩
              have hwu₀ : w = u₀ := by
                by_contra hne
                exact hcolB hwB hu₀B hne hcw
              exact hwu₀ ▸ hadj
            · change G.Adj u₀ v ↔ bagMask G col B v (col u₀) = true
              simp only [bagMask, decide_eq_true_eq]
              refine ⟨fun h ↦ ⟨u₀, hu₀B, rfl, h.symm⟩, fun ⟨w, hwB, hcw, hadj⟩ ↦ ?_⟩
              have hwu₀ : w = u₀ := by
                by_contra hne
                exact hcolB hwB hu₀B hne hcw
              exact (hwu₀ ▸ hadj).symm
            · simp [snocGraph] }
      have hst₂ : Nonempty (CwState k (G.induce ((insert u₀ S : Finset V) : Set V))
          (fun z ↦ bagMask G col B z.1)) :=
        nonempty_cwState_congr isoSnoc (fun x ↦ by rcases x with ⟨u, hu⟩ | ⟨⟩ <;> rfl) hst₁
      have hdisj' : ∀ u ∈ L, u ∉ insert u₀ S := fun u hu hmem ↦ by
        rcases Finset.mem_insert.mp hmem with rfl | huS
        · exact hu₀L hu
        · exact hdisj u (List.mem_cons_of_mem u₀ hu) huS
      have hst₃ := nonempty_addBagVerticesCwState G col B hcolB L hnodupL hLB' (insert u₀ S)
        hdisj' hst₂
      have hunion_eq : insert u₀ S ∪ L.toFinset = S ∪ (u₀ :: L).toFinset := by
        ext x; simp
      rwa [← hunion_eq]

private lemma mem_foldr_union {V α : Type} [DecidableEq V] (part : α → Finset V) :
    ∀ (l : List α) (v : V),
      v ∈ l.foldr (fun a acc ↦ part a ∪ acc) ∅ ↔ ∃ a ∈ l, v ∈ part a
  | [], _ => by simp
  | a :: l, v => by
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, mem_foldr_union part l v]
      exact ⟨fun h ↦ h.elim (fun ha ↦ ⟨a, Or.inl rfl, ha⟩) fun ⟨b, hb, hvb⟩ ↦ ⟨b, Or.inr hb, hvb⟩,
        fun ⟨b, hb, hvb⟩ ↦ hb.elim (fun hba ↦ Or.inl (hba ▸ hvb)) fun hbl ↦ Or.inr ⟨b, hbl, hvb⟩⟩

/-- Disjoint union of `CwState`s across a list of pairwise-non-interacting vertex subsets. -/
private lemma nonempty_unionFinsetListCwState {V : Type} [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) (target : V → Mask k) :
    ∀ {α : Type} (cs : List α), cs.Nodup →
      (part : α → Finset V) →
      (∀ a ∈ cs, ∀ b ∈ cs, a ≠ b → Disjoint (part a) (part b)) →
      (∀ a ∈ cs, ∀ b ∈ cs, a ≠ b → ∀ u ∈ part a, ∀ v ∈ part b, ¬ G.Adj u v) →
      (∀ a ∈ cs, Nonempty (CwState k (G.induce (part a : Set V)) (fun u ↦ target u.1))) →
      Nonempty (CwState k
        (G.induce ((cs.foldr (fun a acc ↦ part a ∪ acc) ∅ : Finset V) : Set V))
        (fun u ↦ target u.1))
  | _, [], _, _, _, _, _ =>
      nonempty_emptyCwState k ⟨fun ⟨_, h⟩ ↦ Finset.notMem_empty _ h⟩ _ _
  | _, c :: cs, hnodup, part, hdisj, hno_adj, hst => by
      have hc_not : c ∉ cs := (List.nodup_cons.mp hnodup).1
      have hnodup_cs : cs.Nodup := (List.nodup_cons.mp hnodup).2
      let rest : Finset V := cs.foldr (fun a acc ↦ part a ∪ acc) ∅
      have hdisj_c_rest : Disjoint (part c) rest := Finset.disjoint_left.mpr fun v hvc hvr ↦ by
        obtain ⟨a, ha, hva⟩ := (mem_foldr_union part cs v).mp hvr
        exact Finset.disjoint_left.mp
          (hdisj c List.mem_cons_self a (List.mem_cons_of_mem c ha)
            (fun h ↦ hc_not (h ▸ ha))) hvc hva
      have hno_c_rest : ∀ u ∈ part c, ∀ v ∈ rest, ¬ G.Adj u v := fun u huc v hvr hadj ↦ by
        obtain ⟨a, ha, hva⟩ := (mem_foldr_union part cs v).mp hvr
        exact hno_adj c List.mem_cons_self a (List.mem_cons_of_mem c ha)
          (fun h ↦ hc_not (h ▸ ha)) u huc v hva hadj
      have hst_c := hst c List.mem_cons_self
      have hst_rest := nonempty_unionFinsetListCwState G target cs hnodup_cs part
        (fun a ha b hb hab ↦
          hdisj a (List.mem_cons_of_mem c ha) b (List.mem_cons_of_mem c hb) hab)
        (fun a ha b hb hab ↦
          hno_adj a (List.mem_cons_of_mem c ha) b (List.mem_cons_of_mem c hb) hab)
        (fun a ha ↦ hst a (List.mem_cons_of_mem c ha))
      have hst_sum := nonempty_unionCwState hst_c hst_rest
      let isoSum : G.induce (part c : Set V) ⊕g G.induce (rest : Set V) ≃g
          G.induce ((part c ∪ rest : Finset V) : Set V) :=
        { toEquiv :=
            { toFun := Sum.elim
                (fun u ↦ ⟨u.1, Finset.mem_coe.mpr (Finset.mem_union_left _ u.2)⟩)
                (fun v ↦ ⟨v.1, Finset.mem_coe.mpr (Finset.mem_union_right _ v.2)⟩)
              invFun := fun z ↦
                if h : z.1 ∈ part c then .inl ⟨z.1, h⟩
                else .inr ⟨z.1, (Finset.mem_union.mp (Finset.mem_coe.mp z.2)).resolve_left h⟩
              left_inv := by
                rintro (⟨u, hu⟩ | ⟨v, hv⟩)
                · have hu' : u ∈ part c := Finset.mem_coe.mp hu
                  simp [hu']
                · have hnot : v ∉ part c := Finset.disjoint_right.mp hdisj_c_rest hv
                  simp [hnot]
              right_inv := fun ⟨z, hz⟩ ↦ by
                by_cases h : z ∈ part c <;> simp [h] }
          map_rel_iff' := fun {x y} ↦ by
            rcases x with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases y with ⟨v, hv⟩ | ⟨v, hv⟩
            · exact Iff.rfl
            · refine ⟨fun hadj ↦ (hno_c_rest u hu v hv hadj).elim, fun h ↦ ?_⟩
              simp at h
            · refine ⟨fun hadj ↦ (hno_c_rest v hv u hu hadj.symm).elim, fun h ↦ ?_⟩
              simp at h
            · exact Iff.rfl }
      exact nonempty_cwState_congr isoSum (fun x ↦ by rcases x with ⟨u, hu⟩ | ⟨v, hv⟩ <;> rfl)
        hst_sum

/-- Connected components of `T.induce {t // t ≠ r}` in a tree `T` are trees with a neighbor of `r`
lying on every `T`-path from `r` into the component. -/
private lemma isTree_connectedComponent_compl_singleton {I : Type}
    {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (C : (T.induce ({t : I | t ≠ r})).ConnectedComponent) :
    C.toSimpleGraph.IsTree ∧
      ∃ c : C, T.Adj r c.1.1 ∧
        ∀ (s : C) {w : T.Walk r s.1.1}, w.IsPath → c.1.1 ∈ w.support := by
  have hinj : Function.Injective (fun x : C ↦ x.1.1) :=
    Subtype.coe_injective.comp Subtype.coe_injective
  let φ : C.toSimpleGraph →g T :=
    { toFun := fun x ↦ x.1.1
      map_rel' := fun h ↦ h }
  have htreeC : C.toSimpleGraph.IsTree := by
    refine ⟨C.connected_toSimpleGraph, fun x p hp ↦ ?_⟩
    exact hT.isAcyclic (p.map φ) (hp.map hinj)
  obtain ⟨x₀⟩ := C.connected_toSimpleGraph.nonempty
  obtain ⟨p₀, hp₀, _⟩ := hT.existsUnique_path r x₀.1.1
  have hy₀_ne : x₀.1.1 ≠ r := x₀.1.2
  generalize hy₀ : x₀.1.1 = y₀ at p₀ hp₀ hy₀_ne
  cases p₀ with
  | nil => exact (hy₀_ne rfl).elim
  | @cons _ c_val _ hadj_rc q₀ =>
      subst hy₀
      have hr_not_q₀ : r ∉ q₀.support := fun hmem ↦ by
        have hnodup := hp₀.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 hmem
      have hc_ne_r : c_val ≠ r := hadj_rc.ne.symm
      have hq₀_avoid : ∀ z ∈ q₀.support, z ∈ ({t : I | t ≠ r} : Set I) :=
        fun z hz heq ↦ hr_not_q₀ (heq ▸ hz)
      let q_ind : (T.induce ({t : I | t ≠ r})).Walk ⟨c_val, hc_ne_r⟩ x₀.1 :=
        q₀.induce ({t : I | t ≠ r}) hq₀_avoid
      have hc_eq : (T.induce ({t : I | t ≠ r})).connectedComponentMk ⟨c_val, hc_ne_r⟩ = C :=
        (ConnectedComponent.eq.mpr ⟨q_ind⟩).trans x₀.2
      let c : C := ⟨⟨c_val, hc_ne_r⟩, hc_eq⟩
      refine ⟨htreeC, c, hadj_rc, fun s w hw ↦ ?_⟩
      obtain ⟨qC, hqC_path, _⟩ := htreeC.existsUnique_path c s
      let qT : T.Walk c.1.1 s.1.1 := qC.map φ
      have hqT_path : qT.IsPath := hqC_path.map hinj
      have hr_not_qT : r ∉ qT.support := by
        intro hr
        rw [Walk.support_map, List.mem_map] at hr
        obtain ⟨z, _, hzr⟩ := hr
        exact z.1.2 hzr
      have hcons_path : (Walk.cons hadj_rc qT).IsPath := hqT_path.cons hr_not_qT
      have hw_eq : w = Walk.cons hadj_rc qT :=
        (hT.existsUnique_path r s.1.1).unique hw hcons_path
      rw [hw_eq, Walk.support_cons, List.mem_cons]
      exact Or.inr qT.start_mem_support

/-- Bottom-up induction proving existence of a `CwState` on `G.induce U` with masks relative to
`X r`. -/
private lemma nonempty_treeCwState_aux {V : Type} [Fintype V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : V → Fin (k + 1)) :
    ∀ (n : ℕ) {I : Type} [Fintype I],
      Fintype.card I = n →
      ∀ (T : SimpleGraph I), T.IsTree → ∀ (r : I) (X : I → Set V)
        [∀ t, DecidablePred (· ∈ X t)],
        (∀ t : I, ∀ ⦃x y : V⦄, x ∈ X t → y ∈ X t → x ≠ y → col x ≠ col y) →
        (∀ v : V, (T.induce {t : I | v ∈ X t}).Preconnected) →
        ∀ (U : Finset V),
          (∀ u ∈ U, ∃ t : I, u ∈ X t) →
          (∀ u ∈ U, ∀ w : V, G.Adj u w → ∃ s : I, u ∈ X s ∧ w ∈ X s) →
          Nonempty (CwState k (G.induce (U : Set V)) (fun u ↦ bagMask G col (X r) u.1)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro I _ hn T hT r X _ hcolX hfib U hU_cov hU_glob
    classical
    let U_in : Finset V := U.filter (· ∈ X r)
    let U_out : Finset V := U.filter (· ∉ X r)
    have hU_union : U_out ∪ U_in = U := by
      ext v
      simp only [U_out, U_in, Finset.mem_union, Finset.mem_filter]
      tauto
    have hU_disj : ∀ u ∈ U_in.toList, u ∉ U_out := fun u hu hmem ↦ by
      have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
      have h2 := (Finset.mem_filter.mp hmem).2
      exact h2 h1
    have hst_out : Nonempty (CwState k (G.induce (U_out : Set V))
        (fun u ↦ bagMask G col (X r) u.1)) := by
      by_cases hsubI : Subsingleton I
      · have hU_out_empty : U_out = ∅ := by
          ext u
          simp only [U_out, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro huU
          obtain ⟨t, hut⟩ := hU_cov u huU
          have htr : t = r := Subsingleton.elim t r
          exact not_not.mpr (htr ▸ hut)
        have hempty : IsEmpty (U_out : Set V) := ⟨fun ⟨u, hu⟩ ↦ by
          rw [hU_out_empty] at hu; exact Finset.notMem_empty u hu⟩
        exact nonempty_emptyCwState k hempty _ _
      · let I' := ({t : I | t ≠ r} : Set I)
        let T' := T.induce I'
        have hfinCC : Finite T'.ConnectedComponent :=
          Finite.of_surjective T'.connectedComponentMk Quot.exists_rep
        let _ : Fintype T'.ConnectedComponent := Fintype.ofFinite T'.ConnectedComponent
        let comps : List T'.ConnectedComponent :=
          (Finset.univ : Finset T'.ConnectedComponent).toList
        let part (C : T'.ConnectedComponent) : Finset V :=
          U_out.filter fun u ↦ ∃ x : C, u ∈ X x.1.1
        have hsame_comp : ∀ {u : V}, u ∉ X r → ∀ {s₁ s₂ : I} (hs₁ : u ∈ X s₁) (hs₂ : u ∈ X s₂)
            (hne₁ : s₁ ≠ r) (hne₂ : s₂ ≠ r),
            T'.connectedComponentMk ⟨s₁, hne₁⟩ = T'.connectedComponentMk ⟨s₂, hne₂⟩ := by
          intro u hur s₁ s₂ hs₁ hs₂ hne₁ hne₂
          obtain ⟨p⟩ := hfib u ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
          let ψ : T.induce {t : I | u ∈ X t} →g T' :=
            { toFun := fun z ↦ ⟨z.1, fun hzr ↦ hur (hzr ▸ z.2)⟩
              map_rel' := fun h ↦ h }
          exact ConnectedComponent.eq.mpr ⟨p.map ψ⟩
        have hpart_disj : ∀ C₁ ∈ comps, ∀ C₂ ∈ comps, C₁ ≠ C₂ →
            Disjoint (part C₁) (part C₂) := by
          intro C₁ _ C₂ _ hne
          refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
          obtain ⟨hu_out, ⟨x₁, hx₁⟩⟩ := Finset.mem_filter.mp hu₁
          obtain ⟨_, ⟨x₂, hx₂⟩⟩ := Finset.mem_filter.mp hu₂
          have hur : u ∉ X r := (Finset.mem_filter.mp hu_out).2
          have heq := hsame_comp hur hx₁ hx₂ x₁.1.2 x₂.1.2
          exact x₁.2.symm.trans (heq.trans x₂.2)
        have hpart_no_adj : ∀ C₁ ∈ comps, ∀ C₂ ∈ comps, C₁ ≠ C₂ →
            ∀ u ∈ part C₁, ∀ v ∈ part C₂, ¬ G.Adj u v := by
          intro C₁ _ C₂ _ hne u hu₁ v hu₂ hadj
          obtain ⟨hu_out, ⟨x₁, hx₁⟩⟩ := Finset.mem_filter.mp hu₁
          obtain ⟨hv_out, ⟨x₂, hx₂⟩⟩ := Finset.mem_filter.mp hu₂
          obtain ⟨huU, hur⟩ := Finset.mem_filter.mp hu_out
          obtain ⟨_, hvr⟩ := Finset.mem_filter.mp hv_out
          obtain ⟨s, hus, hvs⟩ := hU_glob u huU v hadj
          have hsr : s ≠ r := fun h ↦ hur (h ▸ hus)
          have heq₁ : C₁ = T'.connectedComponentMk ⟨s, hsr⟩ :=
            x₁.2.symm.trans (hsame_comp hur hx₁ hus x₁.1.2 hsr)
          have heq₂ : T'.connectedComponentMk ⟨s, hsr⟩ = C₂ :=
            (hsame_comp hvr hvs hx₂ hsr x₂.1.2).trans x₂.2
          exact hne (heq₁.trans heq₂)
        have hcomp_state : ∀ C ∈ comps,
            Nonempty (CwState k (G.induce (part C : Set V))
              (fun u ↦ bagMask G col (X r) u.1)) := by
          intro C _
          obtain ⟨htreeC, c, _, hpath_hit⟩ :=
            isTree_connectedComponent_compl_singleton hT r C
          have hcard_lt : Fintype.card C < n := by
            rw [← hn]
            exact Fintype.card_lt_of_injective_of_notMem (fun x : C ↦ x.1.1)
              (Subtype.coe_injective.comp Subtype.coe_injective) (b := r)
              fun ⟨x, hxr⟩ ↦ x.1.2 hxr
          have hfibC : ∀ v : V, (C.toSimpleGraph.induce {x : C | v ∈ X x.1.1}).Preconnected := by
            intro v a b
            obtain ⟨qC, hqC_path, _⟩ := htreeC.existsUnique_path a.1 b.1
            let φ : C.toSimpleGraph →g T := { toFun := fun x ↦ x.1.1, map_rel' := fun h ↦ h }
            have hinj : Function.Injective (fun x : C ↦ x.1.1) :=
              Subtype.coe_injective.comp Subtype.coe_injective
            have hqT_path : (qC.map φ).IsPath := hqC_path.map hinj
            have hsupp : ∀ z ∈ qC.support, z ∈ ({x : C | v ∈ X x.1.1} : Set C) := by
              intro z hz
              have hz_map : z.1.1 ∈ (qC.map φ).support := by
                rw [Walk.support_map]
                exact List.mem_map_of_mem (f := φ) hz
              exact (hT.preconnected_induce_iff_forall_isPath_subset.mp (hfib v))
                a.2 b.2 hqT_path hz_map
            exact ⟨qC.induce _ hsupp⟩
          have hcovC : ∀ u ∈ part C, ∃ x : C, u ∈ X x.1.1 :=
            fun u hu ↦ (Finset.mem_filter.mp hu).2
          have hglobC : ∀ u ∈ part C, ∀ w : V, G.Adj u w →
              ∃ s : C, u ∈ X s.1.1 ∧ w ∈ X s.1.1 := by
            intro u hu w hadj
            obtain ⟨hu_out, ⟨x, hx⟩⟩ := Finset.mem_filter.mp hu
            obtain ⟨huU, hur⟩ := Finset.mem_filter.mp hu_out
            obtain ⟨s, hus, hws⟩ := hU_glob u huU w hadj
            have hsr : s ≠ r := fun h ↦ hur (h ▸ hus)
            have hsC : (⟨s, hsr⟩ : I') ∈ C := by
              change T'.connectedComponentMk ⟨s, hsr⟩ = C
              exact (hsame_comp hur hx hus x.1.2 hsr).symm.trans x.2
            exact ⟨⟨⟨s, hsr⟩, hsC⟩, hus, hws⟩
          have hstC_raw := ih (Fintype.card C) hcard_lt rfl C.toSimpleGraph htreeC c
            (fun x : C ↦ X x.1.1) (fun x ↦ hcolX x.1.1) hfibC (part C) hcovC hglobC
          let keepC : Mask k := fun i ↦ decide (∃ w, w ∈ X r ∩ X c.1.1 ∧ col w = i)
          have hstC_proj := nonempty_projectCwState hstC_raw keepC
          have hmask_eq : (fun u : (part C : Set V) ↦ fun i ↦
              bagMask G col (X c.1.1) u.1 i && keepC i) =
              (fun u : (part C : Set V) ↦ bagMask G col (X r) u.1) := by
            funext ⟨u, hu⟩ i
            apply Bool.eq_iff_iff.mpr
            simp only [bagMask, keepC, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨⟨w₁, hw₁c, hcw₁, hadj₁⟩, ⟨w₂, ⟨hw₂r, hw₂c⟩, hcw₂⟩⟩
              have hw_eq : w₁ = w₂ := by
                by_contra hne
                exact hcolX c.1.1 hw₁c hw₂c hne (hcw₁.trans hcw₂.symm)
              exact ⟨w₁, hw_eq ▸ hw₂r, hcw₁, hadj₁⟩
            · rintro ⟨w, hwr, hcw, hadj⟩
              obtain ⟨s, _, hws⟩ := hglobC u hu w hadj
              obtain ⟨p_rs, hp_rs, _⟩ := hT.existsUnique_path r s.1.1
              have hwc : w ∈ X c.1.1 :=
                (hT.preconnected_induce_iff_forall_isPath_subset.mp (hfib w))
                  hwr hws hp_rs (hpath_hit s hp_rs)
              exact ⟨⟨w, hwc, hcw, hadj⟩, ⟨w, ⟨hwr, hwc⟩, hcw⟩⟩
          rwa [hmask_eq] at hstC_proj
        have hst_fold := nonempty_unionFinsetListCwState G (fun v ↦ bagMask G col (X r) v) comps
          (Finset.nodup_toList _) part hpart_disj hpart_no_adj hcomp_state
        have hfold_eq : comps.foldr (fun C acc ↦ part C ∪ acc) ∅ = U_out := by
          ext v
          rw [mem_foldr_union]
          refine ⟨fun ⟨C, _, hv⟩ ↦ (Finset.mem_filter.mp hv).1, fun hv_out ↦ ?_⟩
          obtain ⟨hvU, hvr⟩ := Finset.mem_filter.mp hv_out
          obtain ⟨t, hvt⟩ := hU_cov v hvU
          have htr : t ≠ r := fun h ↦ hvr (h ▸ hvt)
          let C₀ : T'.ConnectedComponent := T'.connectedComponentMk ⟨t, htr⟩
          refine ⟨C₀, Finset.mem_toList.mpr (Finset.mem_univ C₀),
            Finset.mem_filter.mpr ⟨hv_out, ⟨⟨t, htr⟩, rfl⟩, hvt⟩⟩
        rwa [hfold_eq] at hst_fold
    have hU_in_B : ∀ u ∈ U_in.toList, u ∈ X r := fun u hu ↦
      (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
    have hst_all := nonempty_addBagVerticesCwState G col (X r) (hcolX r) U_in.toList
      (Finset.nodup_toList _) hU_in_B U_out hU_disj hst_out
    have hunion_in : U_out ∪ U_in.toList.toFinset = U := by
      simpa using hU_union
    rwa [hunion_in] at hst_all

/-- **Corneil–Rotics theorem**: every finite simple graph `G` of treewidth at most `k` has
clique-width at most `2 ^ (k + 1) + 1`. -/
theorem hasCliqueWidth_two_pow_add_one_of_hasTreewidthLe {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (h : G.HasTreewidthLe k) :
    G.HasCliqueWidth (2 ^ (k + 1) + 1) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let eFin : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.comap eFin
  let isoG : G₀ ≃g G := { toEquiv := eFin, map_rel_iff' := Iff.rfl }
  rw [← isoG.hasCliqueWidth_iff]
  have h₀ : G₀.HasTreewidthLe k := isoG.hasTreewidthLe_iff.mpr h
  obtain ⟨n, T, X, hTD, hbags⟩ := h₀
  obtain ⟨r₀⟩ := hTD.isTree.connected.nonempty
  let H : SimpleGraph (Fin (Fintype.card V)) :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ t : Fin n, u ∈ X t ∧ v ∈ X t
      symm := ⟨fun _ _ ⟨hne, t, hu, hv⟩ ↦ ⟨hne.symm, t, hv, hu⟩⟩
      loopless.irrefl := fun _ ⟨hne, _⟩ ↦ hne rfl }
  have hTD_H : H.IsTreeDecompositionOfWidthLe T X k :=
    ⟨⟨hTD.isTree, hTD.iUnion_eq_univ, fun _ _ ⟨_, hex⟩ ↦ hex, hTD.preconnected_fiber⟩, hbags⟩
  have htw_H : H.treewidth ≤ k :=
    SimpleGraph.treewidth_le_iff.mpr ⟨n, T, X, hTD_H⟩
  have hcol_H : H.Colorable (k + 1) :=
    H.colorable_treewidth_add_one.mono (Nat.add_le_add_right htw_H 1)
  obtain ⟨col⟩ := hcol_H
  have hcolX : ∀ (t : Fin n) ⦃x y : Fin (Fintype.card V)⦄,
      x ∈ X t → y ∈ X t → x ≠ y → col x ≠ col y :=
    fun t x y hx hy hne ↦ col.valid ⟨hne, t, hx, hy⟩
  obtain ⟨st⟩ := nonempty_treeCwState_aux G₀ col (Fintype.card (Fin n)) rfl T hTD.isTree r₀ X
    hcolX hTD.preconnected_fiber Finset.univ
    (fun u _ ↦ hTD.exists_mem_of_vertex u)
    (fun _ _ _ hadj ↦ hTD.exists_bag_of_adj hadj)
  let isoUniv : G₀.induce ((Finset.univ : Finset (Fin (Fintype.card V))) :
      Set (Fin (Fintype.card V))) ≃g G₀ :=
    { toEquiv := ⟨fun u ↦ u.1, fun u ↦ ⟨u, Finset.mem_coe.mpr (Finset.mem_univ u)⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
      map_rel_iff' := Iff.rfl }
  exact ⟨st.expr, ⟨st.iso.trans isoUniv⟩⟩

/-- Every finite simple graph `G` satisfies `G.cliqueWidth ≤ 2 ^ (G.treewidth + 1) + 1`. -/
theorem cliqueWidth_le_two_pow_treewidth_add_one {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.cliqueWidth ≤ 2 ^ (G.treewidth + 1) + 1 := by
  have hcw : G.HasCliqueWidth (2 ^ (G.treewidth + 1) + 1) :=
    hasCliqueWidth_two_pow_add_one_of_hasTreewidthLe G.hasTreewidthLe_treewidth
  exact Nat.sInf_le hcw

-- Non-vacuity witness on `cycleGraph 4` (`feedbackVertexNum = 1`, `treewidth = 2`,
-- `cliqueWidth ≤ 2 ^ 3 + 1 = 9`)
example : (SimpleGraph.cycleGraph 4).treewidth ≤
      (SimpleGraph.cycleGraph 4).feedbackVertexNum.toNat + 1 ∧
    (SimpleGraph.cycleGraph 4).cliqueWidth ≤
      2 ^ ((SimpleGraph.cycleGraph 4).treewidth + 1) + 1 :=
  ⟨treewidth_le_feedbackVertexNum_add_one _, cliqueWidth_le_two_pow_treewidth_add_one _⟩

end TreewidthToCliqueWidth

end PaperLib.SimpleGraph
