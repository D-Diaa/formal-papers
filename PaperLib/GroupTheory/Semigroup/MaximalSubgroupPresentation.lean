module

public import PaperLib.GroupTheory.Semigroup.SingularSquarePresentation
public import PaperLib.GroupTheory.Semigroup.SubgroupPresentation

import Mathlib.Basic.Finite.Sum

/-!
# Gray–Ruškuc Spanning-Tree Presentations of Maximal Subgroups of $\mathrm{IG}(E(S))$

Spanning-tree Ruškuc elimination and singular-square group presentations for maximal subgroups of
the free idempotent-generated semigroup $\mathrm{IG}(E(S))$:

1. **Shared Ruškuc elimination engine**: spanning-tree Schreier systems `treeSchreier` on
   `grahamHoughtonGraph S e₀` and the reusable environment `Semigroup.IdempotentElimEnv` together
   with `Semigroup.IdempotentElimEnv.sharedRuskucEquiv`, eliminating Ruškuc generators into
   `SingularSquareGroup` / `PresentedGroup` modulo `oneRels`, `sqRels`, and presentation-specific
   relators.
2. **Gray–Ruškuc spanning-tree presentation (`thm:ig-spanning-tree-pres`)**:
   `Semigroup.igMaximalSubgroupMulEquivSingularSquare` and
   `Semigroup.exists_spanningTree_igMaximalSubgroupMulEquivSingularSquare`.
3. **Free-group collapse (`cor:ig-no-sq-free`)**:
   `Semigroup.igMaximalSubgroupMulEquivFreeGroup` and exact finite rank formulas
   `Semigroup.ncard_compl_treeEdges_add_card_vertices`, `Semigroup.ncard_compl_treeEdges_eq`, and
   `Semigroup.ncard_compl_treeEdges_regularStar_eq`.
4. **`[Nontrivial]` non-vacuity and separation witnesses**: cyclic free-group collapse on
   `LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)` and a non-degenerate singular square
   in a $\mathcal{D}$-class of `(Function.End (Fin 4))ᵐᵒᵖ`.

## Main declarations

- `Semigroup.of_isIdempotentElem_of_subset`, `Semigroup.IdempotentElimEnv`,
  `Semigroup.IdempotentElimEnv.sharedRuskucEquiv`, `Semigroup.IdempotentElimEnv.elimGen`,
  `Semigroup.IdempotentElimEnv.elimGen_idempotentGenRels`,
  `Semigroup.IdempotentElimEnv.presGenMap_oneRels_and_sqRels`.
- `Semigroup.igMaximalSubgroupMulEquivSingularSquare`,
  `Semigroup.exists_spanningTree_igMaximalSubgroupMulEquivSingularSquare`,
  `Semigroup.igMaximalSubgroupMulEquivFreeGroup`,
  `Semigroup.ncard_compl_treeEdges_add_card_vertices`,
  `Semigroup.ncard_compl_treeEdges_eq`, `Semigroup.ncard_compl_treeEdges_regularStar_eq`.
- `Semigroup.exists_nontrivial_ig_freeGroup_collapse`,
  `Semigroup.exists_nontrivial_nondegenerate_dClass_square`.
-/

section

namespace Semigroup

/-! ### 1. Spanning-Tree Schreier Systems and Ruškuc Elimination Engine -/

section TreeSchreierAndElimination

open PresentedSemigroup

section TreeWalks

variable {S : Type*} [Semigroup S] {e₀ : IdempotentPoset S}
  {T : SimpleGraph (GHVertex e₀)} (hTle : T ≤ grahamHoughtonGraph S e₀)

private noncomputable def edgeIdem
    {i : Quotient (greenRDSetoid e₀.val)} {j : Quotient (greenLDSetoid e₀.val)}
    (h : T.Adj (Sum.inl i) (Sum.inr j)) : DIdempotent e₀ :=
  Classical.choose (existsUnique_dIdempotent_of_ghAdjRL (hTle h)).exists

private lemma edgeIdem_rVertex {i : Quotient (greenRDSetoid e₀.val)}
    {j : Quotient (greenLDSetoid e₀.val)} (h : T.Adj (Sum.inl i) (Sum.inr j)) :
    (edgeIdem hTle h).rVertex = i :=
  (Classical.choose_spec (existsUnique_dIdempotent_of_ghAdjRL (hTle h)).exists).1

private lemma edgeIdem_lVertex {i : Quotient (greenRDSetoid e₀.val)}
    {j : Quotient (greenLDSetoid e₀.val)} (h : T.Adj (Sum.inl i) (Sum.inr j)) :
    (edgeIdem hTle h).lVertex = j :=
  (Classical.choose_spec (existsUnique_dIdempotent_of_ghAdjRL (hTle h)).exists).2

private lemma edgeIdem_mem_treeEdges {i : Quotient (greenRDSetoid e₀.val)}
    {j : Quotient (greenLDSetoid e₀.val)} (h : T.Adj (Sum.inl i) (Sum.inr j)) :
    edgeIdem hTle h ∈ treeEdges T := by
  change T.Adj (Sum.inl (edgeIdem hTle h).rVertex) (Sum.inr (edgeIdem hTle h).lVertex)
  rwa [edgeIdem_rVertex, edgeIdem_lVertex]

private lemma eq_edgeIdem {i : Quotient (greenRDSetoid e₀.val)}
    {j : Quotient (greenLDSetoid e₀.val)} (h : T.Adj (Sum.inl i) (Sum.inr j))
    {e : DIdempotent e₀} (hR : e.rVertex = i) (hL : e.lVertex = j) :
    e = edgeIdem hTle h :=
  DIdempotent.eq_of_rVertex_eq_of_lVertex_eq
    (hR.trans (edgeIdem_rVertex hTle h).symm) (hL.trans (edgeIdem_lVertex hTle h).symm)

private noncomputable def walkWord :
    ∀ {u v : GHVertex e₀}, T.Walk u v → FreeMonoid (IdempotentPoset S)
  | _, _, .nil => 1
  | _, _, @SimpleGraph.Walk.cons _ _ u x _ h w =>
    match u, x, h with
    | Sum.inl _, Sum.inr _, h => FreeMonoid.of (edgeIdem hTle h).val * walkWord w
    | Sum.inr _, Sum.inl _, _ => walkWord w
    | Sum.inl _, Sum.inl _, h => False.elim (hTle h)
    | Sum.inr _, Sum.inr _, h => False.elim (hTle h)

private lemma walkWord_append {u v w : GHVertex e₀} (p : T.Walk u v) (q : T.Walk v w) :
    walkWord hTle (p.append q) = walkWord hTle p * walkWord hTle q := by
  induction p with
  | nil => simp [walkWord]
  | @cons u x _ h p ih =>
    cases u <;> cases x
    · exact False.elim (hTle h)
    · simp only [SimpleGraph.Walk.cons_append, walkWord, mul_assoc, ih]
    · simp only [SimpleGraph.Walk.cons_append, walkWord, ih]
    · exact False.elim (hTle h)

private lemma walkWord_concat_inr {u : GHVertex e₀}
    {i : Quotient (greenRDSetoid e₀.val)} {j : Quotient (greenLDSetoid e₀.val)}
    (p : T.Walk u (Sum.inl i)) (h : T.Adj (Sum.inl i) (Sum.inr j)) :
    walkWord hTle (p.concat h) = walkWord hTle p * FreeMonoid.of (edgeIdem hTle h).val := by
  rw [SimpleGraph.Walk.concat_eq_append, walkWord_append]; simp [walkWord]

private lemma walkWord_concat_inl {u : GHVertex e₀}
    {j : Quotient (greenLDSetoid e₀.val)} {i : Quotient (greenRDSetoid e₀.val)}
    (p : T.Walk u (Sum.inr j)) (h : T.Adj (Sum.inr j) (Sum.inl i)) :
    walkWord hTle (p.concat h) = walkWord hTle p := by
  rw [SimpleGraph.Walk.concat_eq_append, walkWord_append]; simp [walkWord]

private lemma ig_step {a : FreeIdempotentSemigroup S} (ha : GreenR a (igOf e₀))
    {e₁ e₂ : IdempotentPoset S} (hL : GreenL (igProjHom a) e₁.val) (hR : GreenR e₁.val e₂.val) :
    GreenR (a * igOf e₂) a ∧ GreenL (a * igOf e₂) (igOf e₂) := by
  obtain ⟨_, _, hg_proj, hg_ig⟩ := exists_greenL_igOf_of_greenR ha
  have hLa : GreenL a (igOf e₁) := hg_ig.trans (greenL_igOf_iff.mpr (hg_proj.symm.trans hL))
  obtain ⟨h12, h21⟩ := igOf_mul_igOf_of_greenR hR
  have hL2 := hLa.mul_right (igOf e₂); rw [h12] at hL2
  refine ⟨⟨⟨igOf e₂, (WithOne.coe_mul _ _).symm⟩, ?_⟩, hL2⟩
  obtain ⟨s, hs⟩ := hLa.1; refine ⟨igOf e₁, ?_⟩
  rw [WithOne.coe_mul, ← hs, mul_assoc s, mul_assoc s, ← WithOne.coe_mul, ← WithOne.coe_mul,
    h12, h21]

private lemma ig_walkWord :
    ∀ {v : GHVertex e₀} (q : T.Walk v (Sum.inr (DIdempotent.self e₀).lVertex)),
      let a : FreeIdempotentSemigroup S := mulWithOneRight (igOf e₀)
        (evalWord (idempotentGenRels S) (walkWord hTle q.reverse))
      GreenR a (igOf e₀) ∧
        (∀ j, v = Sum.inr j → ∀ f : DIdempotent e₀, f.lVertex = j → GreenL a (igOf f.val)) ∧
        (∀ i, v = Sum.inl i → ∃ e : DIdempotent e₀, e.rVertex = i ∧ GreenL a (igOf e.val))
  | _, .nil => by
    refine ⟨GreenR.refl _, fun j₀ hj₀ f hf ↦ ?_, fun _ hi ↦ False.elim (Sum.inr_ne_inl hi)⟩
    have hL : GreenL e₀.val f.val.val := (DIdempotent.lVertex_eq_iff (e := DIdempotent.self e₀)
      (f := f)).mp ((Sum.inr.inj hj₀).trans hf.symm)
    rw [SimpleGraph.Walk.reverse_nil, walkWord, map_one]
    change GreenL (mulWithOneRight (of (idempotentGenRels S) e₀) 1) (igOf f.val)
    rw [mulWithOneRight_one]; exact greenL_igOf_iff.mpr hL
  | _, @SimpleGraph.Walk.cons _ _ v u _ h q' => by
    have ih := ig_walkWord q'; have hrev := SimpleGraph.Walk.reverse_cons h q'
    rcases v with i | j <;> rcases u with i' | j'
    · exact False.elim (hTle h)
    · have hwalk : walkWord hTle (SimpleGraph.Walk.cons h q').reverse =
          walkWord hTle q'.reverse := by rw [hrev]; exact walkWord_concat_inl hTle q'.reverse h.symm
      rw [hwalk]
      refine ⟨ih.1, fun _ h0 ↦ False.elim (Sum.inl_ne_inr h0), fun i₀ hi₀ ↦ ?_⟩
      rcases Sum.inl.inj hi₀ with rfl
      exact ⟨edgeIdem hTle h, edgeIdem_rVertex hTle h,
        ih.2.1 j' rfl _ (edgeIdem_lVertex hTle h)⟩
    · obtain ⟨e, heR, heL⟩ := ih.2.2 i' rfl
      have hwalk : walkWord hTle (SimpleGraph.Walk.cons h q').reverse =
          walkWord hTle q'.reverse * FreeMonoid.of (edgeIdem hTle h.symm).val := by
        rw [hrev]; exact walkWord_concat_inr hTle q'.reverse h.symm
      let e₂ := edgeIdem hTle h.symm
      have hstep := ig_step ih.1 (by simpa only [igProjHom_igOf] using heL.map igProjHom)
        (DIdempotent.rVertex_eq_iff.mp (heR.trans (edgeIdem_rVertex hTle h.symm).symm))
      have ha_eq : (mulWithOneRight (igOf e₀) (evalWord (idempotentGenRels S)
            (walkWord hTle (SimpleGraph.Walk.cons h q').reverse)) :
          FreeIdempotentSemigroup S) =
          mulWithOneRight (igOf e₀) (evalWord (idempotentGenRels S) (walkWord hTle q'.reverse)) *
            igOf e₂.val := by
        rw [hwalk, map_mul, evalWord_of]
        change mulWithOneRight (of (idempotentGenRels S) e₀) _ = _
        rw [mulWithOneRight_mul, mulWithOneRight_coe]; rfl
      rw [ha_eq]
      refine ⟨hstep.1.trans ih.1, fun j₀ hj₀ f hf ↦ ?_, fun _ h0 ↦ False.elim (Sum.inr_ne_inl h0)⟩
      exact hstep.2.trans (greenL_igOf_iff.mpr (DIdempotent.lVertex_eq_iff.mp
        (((edgeIdem_lVertex hTle h.symm).trans (Sum.inr.inj hj₀)).trans hf.symm)))
    · exact False.elim (hTle h)

end TreeWalks

section TreePaths

variable {S : Type*} [Semigroup S] {e₀ : IdempotentPoset S}
  {T : SimpleGraph (GHVertex e₀)} (hTle : T ≤ grahamHoughtonGraph S e₀) (hT : T.IsTree)

private noncomputable def treePath (v : GHVertex e₀) :
    T.Path (Sum.inr (DIdempotent.self e₀).lVertex) v :=
  ⟨Classical.choose (hT.existsUnique_path _ v).exists,
    Classical.choose_spec (hT.existsUnique_path _ v).exists⟩

private lemma treePath_eq_of_isPath {v : GHVertex e₀}
    {p : T.Walk (Sum.inr (DIdempotent.self e₀).lVertex) v} (hp : p.IsPath) :
    p = (treePath hT v).1 := (hT.existsUnique_path _ v).unique hp (treePath hT v).2

private noncomputable def treeSchreier (j : Quotient (greenLDSetoid e₀.val)) :
    FreeMonoid (IdempotentPoset S) := walkWord hTle (treePath hT (Sum.inr j)).1

private lemma treeSchreier_j₀ : treeSchreier hTle hT (DIdempotent.self e₀).lVertex = 1 := by
  dsimp [treeSchreier]; rw [← treePath_eq_of_isPath hT SimpleGraph.Walk.IsPath.nil]; rfl

private lemma treePath_reverse_step {v u : GHVertex e₀} {h : T.Adj v u}
    {q : T.Walk u (Sum.inr (DIdempotent.self e₀).lVertex)}
    (hq : (treePath hT v).1.reverse = SimpleGraph.Walk.cons h q) :
    (treePath hT v).1 = (treePath hT u).1.concat h.symm := by
  have hp := (treePath hT v).2; have hp' := (treePath hT v).1.reverse_reverse
  rw [hq, SimpleGraph.Walk.reverse_cons] at hp'
  have hq_path : q.reverse.IsPath := by rw [← hp'] at hp; exact hp.of_append_left
  change (treePath hT v).1 = _
  rw [← hp', ← SimpleGraph.Walk.concat_eq_append, treePath_eq_of_isPath hT hq_path]

include hTle hT

private lemma exists_treePred (i : Quotient (greenRDSetoid e₀.val)) :
    ∃ (j : Quotient (greenLDSetoid e₀.val)) (h : T.Adj (Sum.inr j) (Sum.inl i)),
      (treePath hT (Sum.inl i)).1 = (treePath hT (Sum.inr j)).1.concat h := by
  cases hq : (treePath hT (Sum.inl i)).1.reverse with
  | @cons _ u _ h q =>
    rcases u with i' | j
    · exact False.elim (hTle h.symm)
    · exact ⟨j, h.symm, treePath_reverse_step hT hq⟩

private noncomputable def treePred (i : Quotient (greenRDSetoid e₀.val)) :
    Quotient (greenLDSetoid e₀.val) := Classical.choose (exists_treePred hTle hT i)

private lemma treePred_adj (i : Quotient (greenRDSetoid e₀.val)) :
    T.Adj (Sum.inr (treePred hTle hT i)) (Sum.inl i) :=
  Classical.choose (Classical.choose_spec (exists_treePred hTle hT i))

private lemma treePath_inl_eq (i : Quotient (greenRDSetoid e₀.val)) :
    (treePath hT (Sum.inl i)).1 =
      (treePath hT (Sum.inr (treePred hTle hT i))).1.concat (treePred_adj hTle hT i) :=
  Classical.choose_spec (Classical.choose_spec (exists_treePred hTle hT i))

private noncomputable def treePredIdem (i : Quotient (greenRDSetoid e₀.val)) : DIdempotent e₀ :=
  edgeIdem hTle (treePred_adj hTle hT i).symm

private lemma treePredIdem_rVertex (i : Quotient (greenRDSetoid e₀.val)) :
    (treePredIdem hTle hT i).rVertex = i := edgeIdem_rVertex hTle _

private lemma treePredIdem_lVertex (i : Quotient (greenRDSetoid e₀.val)) :
    (treePredIdem hTle hT i).lVertex = treePred hTle hT i := edgeIdem_lVertex hTle _

private lemma treePredIdem_mem_treeEdges (i : Quotient (greenRDSetoid e₀.val)) :
    treePredIdem hTle hT i ∈ treeEdges T := edgeIdem_mem_treeEdges hTle _

private lemma exists_treePath_inr_concat {j : Quotient (greenLDSetoid e₀.val)}
    (hj : j ≠ (DIdempotent.self e₀).lVertex) :
    ∃ (i : Quotient (greenRDSetoid e₀.val)) (h : T.Adj (Sum.inl i) (Sum.inr j)),
      (treePath hT (Sum.inr j)).1 = (treePath hT (Sum.inl i)).1.concat h := by
  cases hq : (treePath hT (Sum.inr j)).1.reverse with
  | nil => exact absurd rfl hj
  | @cons _ u _ h q =>
    rcases u with i | j'
    · exact ⟨i, h.symm, treePath_reverse_step hT hq⟩
    · exact False.elim (hTle h.symm)

private lemma treeSchreier_prefix_closed :
    ∀ (j : Quotient (greenLDSetoid e₀.val)) (u v : FreeMonoid (IdempotentPoset S)),
      treeSchreier hTle hT j = u * v → ∃ k, treeSchreier hTle hT k = u := by
  intro j u v
  suffices H : ∀ (n : ℕ) (j : Quotient (greenLDSetoid e₀.val))
      (u v : FreeMonoid (IdempotentPoset S)), v.toList.length = n →
        treeSchreier hTle hT j = u * v → ∃ k, treeSchreier hTle hT k = u from
    H v.toList.length j u v rfl
  intro n; induction n with
  | zero =>
    intro j u v hn huv
    rw [show v = 1 from FreeMonoid.ext (by simpa using hn), mul_one] at huv; exact ⟨j, huv⟩
  | succ m ih =>
    intro j u v hn huv
    obtain ⟨xs, x, hxs⟩ := (List.eq_nil_or_concat v.toList).resolve_left
      fun he ↦ by rw [he] at hn; simp at hn
    have hv' : v = FreeMonoid.ofList xs * FreeMonoid.of x := FreeMonoid.ext (by
      simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.concat_eq_append] using hxs)
    have hne : j ≠ (DIdempotent.self e₀).lVertex := by
      rintro rfl
      have h0 := congrArg (fun z : FreeMonoid (IdempotentPoset S) ↦ z.toList.length) huv
      rw [treeSchreier_j₀, hv', ← mul_assoc] at h0; simp at h0
    obtain ⟨i, hadj, hp⟩ := exists_treePath_inr_concat hTle hT hne
    have hsch : treeSchreier hTle hT j =
        treeSchreier hTle hT (treePred hTle hT i) * FreeMonoid.of (edgeIdem hTle hadj).val := by
      dsimp [treeSchreier]; rw [hp, walkWord_concat_inr, treePath_inl_eq, walkWord_concat_inl]
    rw [hsch, hv', ← mul_assoc] at huv
    have hrev := congrArg (fun z : FreeMonoid (IdempotentPoset S) ↦ z.toList.reverse) huv
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append] at hrev
    have hu_eq : treeSchreier hTle hT (treePred hTle hT i) = u * FreeMonoid.ofList xs :=
      FreeMonoid.ext <| List.reverse_injective (by
        simpa only [FreeMonoid.toList_mul, List.reverse_append] using (List.cons.inj hrev).2)
    have hlen : (FreeMonoid.ofList xs).toList.length = m := by
      have h1 := congrArg List.length hxs; simp only [List.length_concat, hn] at h1
      simpa only [FreeMonoid.toList_ofList] using (Nat.add_right_cancel h1).symm
    exact ih (treePred hTle hT i) u (FreeMonoid.ofList xs) hlen hu_eq

private lemma treeEdges_dichotomy {e : DIdempotent e₀} (he : e ∈ treeEdges T) :
    e.lVertex = treePred hTle hT e.rVertex ∨
      treeSchreier hTle hT (treePred hTle hT e.rVertex) * FreeMonoid.of e.val =
        treeSchreier hTle hT e.lVertex := by
  have hadj : T.Adj (Sum.inl e.rVertex) (Sum.inr e.lVertex) := he
  by_cases hsupp : Sum.inr e.lVertex ∈ (treePath hT (Sum.inl e.rVertex)).1.support
  · left
    have hpen := hT.isAcyclic.eq_penultimate_of_adj_end (treePath hT (Sum.inl e.rVertex)).2
      hadj hsupp
    rw [treePath_inl_eq hTle hT e.rVertex, SimpleGraph.Walk.penultimate_concat] at hpen
    exact Sum.inr.inj hpen
  · right
    have hp_eq : (treePath hT (Sum.inr e.lVertex)).1 =
        (treePath hT (Sum.inl e.rVertex)).1.concat hadj :=
      (treePath_eq_of_isPath hT ((treePath hT (Sum.inl e.rVertex)).2.concat hsupp _)).symm
    dsimp [treeSchreier]
    rw [hp_eq, walkWord_concat_inr, treePath_inl_eq hTle hT e.rVertex, walkWord_concat_inl,
      ← eq_edgeIdem hTle hadj rfl rfl]

private lemma ig_treeSchreier (j : Quotient (greenLDSetoid e₀.val)) :
    let a : FreeIdempotentSemigroup S :=
      mulWithOneRight (igOf e₀) (evalWord (idempotentGenRels S) (treeSchreier hTle hT j))
    GreenR a (igOf e₀) ∧ ∀ f : DIdempotent e₀, f.lVertex = j → GreenL a (igOf f.val) := by
  have h := ig_walkWord hTle (treePath hT (Sum.inr j)).1.reverse
  rw [SimpleGraph.Walk.reverse_reverse] at h; exact ⟨h.1, h.2.1 j rfl⟩

private noncomputable def treeRep
    (R : Set (FreeSemigroup (IdempotentPoset S) × FreeSemigroup (IdempotentPoset S))) :
    Quotient (greenLDSetoid e₀.val) → PresentedSemigroup R := fun j ↦
  mulWithOneRight (of R e₀) (evalWord R (treeSchreier hTle hT j))

private lemma treeRep_j₀
    (R : Set (FreeSemigroup (IdempotentPoset S) × FreeSemigroup (IdempotentPoset S))) :
    treeRep hTle hT R (DIdempotent.self e₀).lVertex = of R e₀ := by
  dsimp only [treeRep]; rw [treeSchreier_j₀, map_one, mulWithOneRight_one]

end TreePaths

private lemma greenR_mul_eq_self {S : Type*} [Semigroup S] {a b : IdempotentPoset S}
    (h : GreenR a.val b.val) : b.val * a.val = a.val :=
  b.isIdempotent.mul_eq_right_of_greenRLE h.1

private lemma greenR_self_mul {S : Type*} [Semigroup S] {a b : IdempotentPoset S}
    (h : GreenR a.val b.val) : a.val * b.val = b.val :=
  a.isIdempotent.mul_eq_right_of_greenRLE h.2

private def qHomOfSubset {S : Type*} [Semigroup S]
    {R : Set (FreeSemigroup (IdempotentPoset S) × FreeSemigroup (IdempotentPoset S))}
    (hsub : idempotentGenRels S ⊆ R) :
    PresentedSemigroup (idempotentGenRels S) →ₙ* PresentedSemigroup R :=
  PresentedSemigroup.lift (of R) fun _ _ hmem ↦ by
    have hl : ∀ w, FreeSemigroup.lift (of R) w = PresentedSemigroup.mk R w :=
      DFunLike.congr_fun (by ext x; rfl)
    rw [hl, hl]; exact mk_eq_mk_of_mem (hsub hmem)

private lemma qHomOfSubset_mulWithOneRight {S : Type*} [Semigroup S]
    {R : Set (FreeSemigroup (IdempotentPoset S) × FreeSemigroup (IdempotentPoset S))}
    (hsub : idempotentGenRels S ⊆ R) (e₀ : IdempotentPoset S)
    (w : FreeMonoid (IdempotentPoset S)) :
    qHomOfSubset hsub (mulWithOneRight (igOf e₀) (evalWord (idempotentGenRels S) w) :
        FreeIdempotentSemigroup S) = mulWithOneRight (of R e₀) (evalWord R w) := by
  have H : ∀ (a : PresentedSemigroup (idempotentGenRels S)) (w : FreeMonoid (IdempotentPoset S)),
      qHomOfSubset hsub (mulWithOneRight a (evalWord (idempotentGenRels S) w)) =
        mulWithOneRight (qHomOfSubset hsub a) (evalWord R w) := by
    intro a w; induction w using FreeMonoid.inductionOn' generalizing a with
    | one => simp only [map_one, mulWithOneRight_one]
    | of_mul x w' ih =>
      rw [map_mul, evalWord_of, mulWithOneRight_mul, mulWithOneRight_coe, map_mul, evalWord_of,
        mulWithOneRight_mul, mulWithOneRight_coe, ih (a * of (idempotentGenRels S) x), map_mul]
      rfl
  exact H (of (idempotentGenRels S) e₀) w

private lemma greenR_mul_right_of_greenL {S : Type*} [Semigroup S] {a b e : S}
    (hL : GreenL a b) (hR : GreenR (a * e) a) : GreenR (b * e) b := by
  refine ⟨greenRLE_mul_right b e, ?_⟩
  obtain ⟨p, hp⟩ := hL.2; obtain ⟨q, hq⟩ := hR.2; refine ⟨q, ?_⟩
  cases p with
  | one =>
    rw [show a = b from WithOne.coe_inj.mp (by simpa only [one_mul] using hp)] at hq; exact hq
  | coe s =>
    have hba : s * a = b := WithOne.coe_inj.mp (by simpa only [WithOne.coe_mul] using hp)
    calc (↑(b * e) : WithOne S) * q = ↑s * (↑(a * e) * q) := by
          rw [← hba]; simp only [WithOne.coe_mul, mul_assoc]
      _ = ↑b := by rw [hq, ← WithOne.coe_mul, hba]

end TreeSchreierAndElimination

end Semigroup

end

@[expose] public section

namespace Semigroup

open PresentedSemigroup in
/-- For any presentation `R` extending `idempotentGenRels S`, every generator `of R e` is
idempotent. -/
theorem of_isIdempotentElem_of_subset {S : Type*} [Semigroup S]
    {R : Set (FreeSemigroup (IdempotentPoset S) × FreeSemigroup (IdempotentPoset S))}
    (hsub : idempotentGenRels S ⊆ R) (e : IdempotentPoset S) :
    IsIdempotentElem (of R e) := by
  change of R e * of R e = of R e
  have h := mk_eq_mk_of_mem
    (hsub (mem_idempotentGenRels_iff.mpr ⟨e, e, IsBasicPair.refl e, rfl, rfl⟩))
  simpa only [map_mul, mk_of] using
    h.trans (congrArg (of R) (IdempotentPoset.ext e.isIdempotent.eq))

/-- Environment for spanning-tree Ruškuc elimination on a semigroup presentation `R` extending
`idempotentGenRels S` with a retraction `π : PresentedSemigroup R →ₙ* S` lifting Green's
$\mathcal{L}$-relation on the $\mathcal{R}$-class of `of R e₀`. -/
structure IdempotentElimEnv {S : Type*} [Semigroup S] (e₀ : IdempotentPoset S)
    (T : SimpleGraph (GHVertex e₀))
    (R : Set (FreeSemigroup (IdempotentPoset S) × FreeSemigroup (IdempotentPoset S))) where
  /-- Inclusion of the spanning tree `T` into `grahamHoughtonGraph S e₀`. -/
  hTle : T ≤ grahamHoughtonGraph S e₀
  /-- Proof that `T` is a tree. -/
  hT : T.IsTree
  /-- Inclusion of `idempotentGenRels S` into `R`. -/
  hsub : idempotentGenRels S ⊆ R
  /-- Natural projection homomorphism from `PresentedSemigroup R` to `S`. -/
  π : PresentedSemigroup R →ₙ* S
  /-- Agreement of `π` on idempotent generators. -/
  hπ_of : ∀ e, π (PresentedSemigroup.of R e) = e.val
  /-- Lifting of Green's $\mathcal{L}$-relation along `π` on the $\mathcal{R}$-class of
  `of R e₀`. -/
  hLift : ∀ a b : PresentedSemigroup R,
    GreenR a (PresentedSemigroup.of R e₀) → GreenR b (PresentedSemigroup.of R e₀) →
      (GreenL a b ↔ GreenL (π a) (π b))

/-- Base idempotent `of R e₀` in `IdempotentPoset (PresentedSemigroup R)`. -/
abbrev IdempotentElimEnv.eR₀ {S : Type*} [Semigroup S] {e₀ : IdempotentPoset S}
    {T : SimpleGraph (GHVertex e₀)}
    {R : Set (FreeSemigroup (IdempotentPoset S) × FreeSemigroup (IdempotentPoset S))}
    (ctx : IdempotentElimEnv e₀ T R) : IdempotentPoset (PresentedSemigroup R) :=
  ⟨PresentedSemigroup.of R e₀, of_isIdempotentElem_of_subset ctx.hsub e₀⟩

/-- Value coercion of `ctx.eR₀`. -/
@[simp]
theorem IdempotentElimEnv.eR₀_val {S : Type*} [Semigroup S] {e₀ : IdempotentPoset S}
    {T : SimpleGraph (GHVertex e₀)}
    {R : Set (FreeSemigroup (IdempotentPoset S) × FreeSemigroup (IdempotentPoset S))}
    (ctx : IdempotentElimEnv e₀ T R) :
    ctx.eR₀.val = PresentedSemigroup.of R e₀ := rfl

end Semigroup

end

public section

namespace Semigroup

section SharedGroup

open PresentedSemigroup

namespace IdempotentElimEnv

variable {S : Type*} [Semigroup S] {e₀ : IdempotentPoset S} {T : SimpleGraph (GHVertex e₀)}
  {R : Set (FreeSemigroup (IdempotentPoset S) × FreeSemigroup (IdempotentPoset S))}
  (ctx : IdempotentElimEnv e₀ T R)

/-- Spanning-tree Schreier representatives indexed by $\mathcal{L}$-classes in $D_{e_0}$. -/
noncomputable def rep : Quotient (greenLDSetoid e₀.val) → PresentedSemigroup R :=
  treeRep ctx.hTle ctx.hT R

private lemma rep_j₀ : ctx.rep (DIdempotent.self e₀).lVertex = of R e₀ :=
  treeRep_j₀ ctx.hTle ctx.hT R

/-- Every Schreier representative is $\mathcal{R}$-equivalent to `of R e₀`. -/
theorem rep_greenR (j : Quotient (greenLDSetoid e₀.val)) : GreenR (ctx.rep j) (of R e₀) := by
  have h := (ig_treeSchreier ctx.hTle ctx.hT j).1.map (qHomOfSubset ctx.hsub)
  dsimp only [rep, treeRep]; rwa [qHomOfSubset_mulWithOneRight] at h

/-- Every Schreier representative `ctx.rep j` is $\mathcal{L}$-equivalent to `of R f.val` for
any `f` with `f.lVertex = j`. -/
theorem rep_greenL_of {j : Quotient (greenLDSetoid e₀.val)} (f : DIdempotent e₀)
    (hf : f.lVertex = j) : GreenL (ctx.rep j) (of R f.val) := by
  have h := ((ig_treeSchreier ctx.hTle ctx.hT j).2 f hf).map (qHomOfSubset ctx.hsub)
  dsimp only [rep, treeRep]; rwa [qHomOfSubset_mulWithOneRight] at h

/-- Distinct $\mathcal{L}$-classes have $\mathcal{L}$-inequivalent representatives. -/
theorem rep_hinj : ∀ j k, GreenL (ctx.rep j) (ctx.rep k) → j = k := fun j k hL ↦ by
  obtain ⟨fj, hfj⟩ := DIdempotent.lVertex_surjective (e₀ := e₀) j
  obtain ⟨fk, hfk⟩ := DIdempotent.lVertex_surjective (e₀ := e₀) k
  have hLj := (ctx.rep_greenL_of fj hfj).map ctx.π
  have hLk := (ctx.rep_greenL_of fk hfk).map ctx.π; rw [ctx.hπ_of] at hLj hLk
  exact hfj.symm.trans ((DIdempotent.lVertex_eq_iff.mpr
    (hLj.symm.trans ((hL.map ctx.π).trans hLk))).trans hfk)

/-- Every element in the $\mathcal{R}$-class of `of R e₀` is $\mathcal{L}$-equivalent to a
unique representative `ctx.rep j`. -/
theorem rep_hsurj : ∀ a, GreenR a (of R e₀) → ∃ j, GreenL a (ctx.rep j) := fun a ha ↦ by
  have haR : GreenR (ctx.π a) e₀.val := by simpa only [ctx.hπ_of] using ha.map ctx.π
  let j : Quotient (greenLDSetoid e₀.val) :=
    Quotient.mk (greenLDSetoid e₀.val) ⟨ctx.π a, haR.greenD⟩
  obtain ⟨f, hf⟩ := DIdempotent.lVertex_surjective (e₀ := e₀) j
  have hLf : GreenL (ctx.π a) f.val.val := Quotient.eq (r := greenLDSetoid e₀.val) |>.mp hf.symm
  have hLj : GreenL (ctx.π (ctx.rep j)) f.val.val := by
    simpa only [ctx.hπ_of] using (ctx.rep_greenL_of f hf).map ctx.π
  exact ⟨j, (ctx.hLift a (ctx.rep j) ha (ctx.rep_greenR j)).mpr (hLf.trans hLj.symm)⟩

/-- Ruškuc generators for the maximal subgroup at `ctx.eR₀`. -/
abbrev Gen := RuskucGen ctx.eR₀ ctx.rep ctx.rep_hsurj

/-- Ruškuc defining relators over `ctx.Gen` induced by the spanning-tree Schreier system. -/
noncomputable def Rels : Set (FreeGroup ctx.Gen) :=
  ruskucRels ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj
    (treeSchreier ctx.hTle ctx.hT)

private lemma isSchreier :
    IsSchreierSystem ctx.eR₀ (DIdempotent.self e₀).lVertex ctx.rep ctx.rep_hsurj
      (treeSchreier ctx.hTle ctx.hT) :=
  ⟨treeSchreier_j₀ ctx.hTle ctx.hT, treeSchreier_prefix_closed ctx.hTle ctx.hT, fun j ↦
    (ruskucAct_eq_some_iff ctx.rep_hinj).mpr
      ⟨by rw [ctx.rep_j₀, mem_greenRClass_iff]; exact ctx.rep_greenR j,
       by rw [ctx.rep_j₀]; exact GreenL.refl _⟩⟩

/-- Computing the Ruškuc partial action from a basic-pair witness `(u₁, e, u₂)`. -/
theorem ruskucAct_of_elimWitness {t : Quotient (greenLDSetoid e₀.val)}
    {e : IdempotentPoset S} {u₁ u₂ : DIdempotent e₀}
    (hR : u₁.rVertex = u₂.rVertex) (hL₁ : u₁.lVertex = t)
    (he₁ : e.val * u₁.val.val = u₁.val.val) (he₂ : u₁.val.val * e.val = u₂.val.val) :
    ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj t ↑(of R e) = some u₂.lVertex := by
  let rep_ig : FreeIdempotentSemigroup S :=
    mulWithOneRight (igOf e₀) (evalWord (idempotentGenRels S) (treeSchreier ctx.hTle ctx.hT t))
  have hRig := (ig_treeSchreier ctx.hTle ctx.hT t).1
  have hLig := (ig_treeSchreier ctx.hTle ctx.hT t).2 u₁ hL₁
  have hmul : igOf u₁.val * igOf e = igOf u₂.val :=
    (igOf_mul_igOf_of_isBasicPair (biorderR_iff.mpr he₁.symm).isBasicPair).trans
      (congrArg igOf (IdempotentPoset.ext he₂))
  have h21 := (igOf_mul_igOf_of_greenR (DIdempotent.rVertex_eq_iff.mp hR)).2
  have hRstep : GreenR (rep_ig * igOf e) rep_ig := by
    refine ⟨⟨igOf e, (WithOne.coe_mul _ _).symm⟩, ⟨igOf u₁.val, ?_⟩⟩
    obtain ⟨s, hs⟩ := hLig.1
    rw [WithOne.coe_mul, ← hs, mul_assoc s, mul_assoc s, ← WithOne.coe_mul, ← WithOne.coe_mul,
      hmul, h21]
  have hLstep : GreenL (rep_ig * igOf e) (igOf u₂.val) := by
    have hL2 := hLig.mul_right (igOf e); rwa [hmul] at hL2
  let q := qHomOfSubset ctx.hsub
  have hRq := (hRstep.trans hRig).map q; have hLq := hLstep.map q
  have hqm : q (rep_ig * igOf e) = q rep_ig * q (igOf e) := q.map_mul _ _
  rw [hqm, show q rep_ig = ctx.rep t from qHomOfSubset_mulWithOneRight ctx.hsub e₀ _,
    show q (igOf e) = of R e from rfl, show q (igOf e₀) = of R e₀ from rfl] at hRq
  rw [hqm, show q rep_ig = ctx.rep t from qHomOfSubset_mulWithOneRight ctx.hsub e₀ _,
    show q (igOf e) = of R e from rfl, show q (igOf u₂.val) = of R u₂.val from rfl] at hLq
  exact (ruskucAct_eq_some_iff ctx.rep_hinj).mpr
    ⟨by rw [mulWithOneRight_coe, mem_greenRClass_iff]; exact hRq,
     by rw [mulWithOneRight_coe]; exact hLq.trans (ctx.rep_greenL_of u₂ rfl).symm⟩

private lemma ruskucAct_treePred (f : DIdempotent e₀) :
    ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj
      (treePred ctx.hTle ctx.hT f.rVertex) ↑(of R f.val) = some f.lVertex :=
  have hR := DIdempotent.rVertex_eq_iff.mp (treePredIdem_rVertex ctx.hTle ctx.hT f.rVertex)
  ctx.ruskucAct_of_elimWitness (treePredIdem_rVertex ctx.hTle ctx.hT f.rVertex)
    (treePredIdem_lVertex ctx.hTle ctx.hT f.rVertex) (greenR_mul_eq_self hR) (greenR_self_mul hR)

/-- Existence of an elimination witness `(u₁, u₂)` realizing `ruskucAct t (of R e) = some k`. -/
theorem exists_elimWitness {t k : Quotient (greenLDSetoid e₀.val)} {e : IdempotentPoset S}
    (htk : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj t ↑(of R e) = some k) :
    ∃ u₁ u₂ : DIdempotent e₀, u₁.rVertex = u₂.rVertex ∧ u₁.lVertex = t ∧ u₂.lVertex = k ∧
      e.val * u₁.val.val = u₁.val.val ∧ u₁.val.val * e.val = u₂.val.val := by
  obtain ⟨hRt_mem, hLt⟩ := (ruskucAct_eq_some_iff ctx.rep_hinj).mp htk
  have hRt : GreenR (ctx.rep t * of R e) (ctx.rep t) :=
    (mem_greenRClass_iff.mp hRt_mem).trans (ctx.rep_greenR t).symm
  obtain ⟨g, hgt⟩ := DIdempotent.lVertex_surjective (e₀ := e₀) t
  have hLg_pi : GreenL (ctx.π (ctx.rep t)) g.val.val := by
    simpa only [ctx.hπ_of] using (ctx.rep_greenL_of g hgt).map ctx.π
  have hRge := greenR_mul_right_of_greenL hLg_pi
    (by simpa only [map_mul, ctx.hπ_of] using hRt.map ctx.π)
  obtain ⟨v, hv⟩ := hRge.2
  let v' : S := match v with | 1 => g.val.val | (w : S) => w
  have hgev : g.val.val * e.val * v' = g.val.val := by
    cases v with
    | one =>
      have hge := WithOne.coe_inj.mp (by simpa only [mul_one] using hv)
      change g.val.val * e.val * g.val.val = g.val.val; rw [hge, g.val.isIdempotent.eq]
    | coe w => exact WithOne.coe_inj.mp (by simpa only [WithOne.coe_mul] using hv)
  let u₁_val : S := e.val * v' * g.val.val
  have hu₁_idem : IsIdempotentElem u₁_val := by
    change (e.val * v' * g.val.val) * (e.val * v' * g.val.val) = e.val * v' * g.val.val
    calc e.val * v' * g.val.val * (e.val * v' * g.val.val) =
          e.val * v' * (g.val.val * e.val * v') * g.val.val := by simp only [mul_assoc]
      _ = u₁_val := by rw [hgev, mul_assoc, g.val.isIdempotent.eq]
  have hLu₁g : GreenL u₁_val g.val.val :=
    ⟨⟨((e.val * v' : S) : WithOne S), by simp only [u₁_val, WithOne.coe_mul, mul_assoc]⟩,
     ⟨g.val.val, by
       rw [← WithOne.coe_mul, WithOne.coe_inj]
       calc g.val.val * (e.val * v' * g.val.val) = (g.val.val * e.val * v') * g.val.val := by
             simp only [mul_assoc]
         _ = g.val.val := by rw [hgev, g.val.isIdempotent.eq]⟩⟩
  let u₁ : DIdempotent e₀ := ⟨⟨u₁_val, hu₁_idem⟩, hLu₁g.greenD.trans g.greenD⟩
  have heu₁ : e.val * u₁_val = u₁_val := by simp only [u₁_val, ← mul_assoc, e.isIdempotent.eq]
  have hu₂_idem :=
    (biorderR_iff (e := u₁.val) (f := e).mpr heu₁.symm).isBasicPair.isIdempotentElem_mul
  have hRu₂u₁ : GreenR (u₁_val * e.val) u₁_val :=
    ⟨⟨e.val, (WithOne.coe_mul _ _).symm⟩, ⟨((v' * g.val.val : S) : WithOne S), by
      rw [← WithOne.coe_mul, WithOne.coe_inj, mul_assoc u₁_val, ← mul_assoc e.val]
      exact hu₁_idem.eq⟩⟩
  let u₂ : DIdempotent e₀ := ⟨⟨u₁_val * e.val, hu₂_idem⟩, hRu₂u₁.greenD.trans u₁.greenD⟩
  obtain ⟨fk, hfk⟩ := DIdempotent.lVertex_surjective (e₀ := e₀) k
  have hLk_pi : GreenL (ctx.π (ctx.rep k)) fk.val.val := by
    simpa only [ctx.hπ_of] using (ctx.rep_greenL_of fk hfk).map ctx.π
  have hLt_pi : GreenL (ctx.π (ctx.rep t) * e.val) (ctx.π (ctx.rep k)) := by
    simpa only [mulWithOneRight_coe, map_mul, ctx.hπ_of] using hLt.map ctx.π
  have hLu₂ := ((hLu₁g.mul_right e.val).trans (hLg_pi.symm.mul_right e.val)).trans
    (hLt_pi.trans hLk_pi)
  exact ⟨u₁, u₂, DIdempotent.rVertex_eq_iff.mpr hRu₂u₁.symm,
    (DIdempotent.lVertex_eq_iff.mpr hLu₁g).trans hgt,
    (DIdempotent.lVertex_eq_iff.mpr hLu₂).trans hfk, heu₁, rfl⟩

private lemma genOfDIdem_mem (f : DIdempotent e₀) :
    ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj
      (treePred ctx.hTle ctx.hT f.rVertex) ↑(of R f.val) ≠ none := by
  rw [ctx.ruskucAct_treePred f]; exact Option.some_ne_none _

/-- Canonical Ruškuc generator `[treePred f.rVertex, f]` corresponding to `f : DIdempotent e₀`. -/
noncomputable def genOfDIdem (f : DIdempotent e₀) : ctx.Gen :=
  ⟨(treePred ctx.hTle ctx.hT f.rVertex, f.val), ctx.genOfDIdem_mem f⟩

/-- Rewriting a binary presentation relation `(of x * of y, of z) ∈ R` into
`PresentedGroup ctx.Rels`. -/
theorem of_mul_eq_of_mem_R {j j₁ l : Quotient (greenLDSetoid e₀.val)} {x y z : IdempotentPoset S}
    (hmem : (FreeSemigroup.of x * FreeSemigroup.of y, FreeSemigroup.of z) ∈ R)
    (hx : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R x) = some j₁)
    (hy : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j₁ ↑(of R y) = some l)
    (hx_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R x) ≠ none)
    (hy_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j₁ ↑(of R y) ≠ none)
    (hz_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R z) ≠ none) :
    (PresentedGroup.of ⟨(j, x), hx_ne⟩ : PresentedGroup ctx.Rels) *
        PresentedGroup.of ⟨(j₁, y), hy_ne⟩ = PresentedGroup.of ⟨(j, z), hz_ne⟩ := by
  have hw₁ : FreeSemigroup.toFreeMonoid (FreeSemigroup.of x * FreeSemigroup.of y) =
      FreeMonoid.of x * FreeMonoid.of y := rfl
  have hw₂ : FreeSemigroup.toFreeMonoid (FreeSemigroup.of z) = FreeMonoid.of z := rfl
  have hact_prod : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j
      (evalWord R (FreeSemigroup.toFreeMonoid
        (FreeSemigroup.of x * FreeSemigroup.of y))) ≠ none := by
    rw [hw₁, map_mul, evalWord_of, evalWord_of,
      ruskucAct_mul_eq_some ctx.rep_greenR ctx.rep_hinj hx, hy]; exact Option.some_ne_none _
  have hact_z : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j
      (evalWord R (FreeSemigroup.toFreeMonoid (FreeSemigroup.of z))) ≠ none := by
    rw [hw₂, evalWord_of]; exact hz_ne
  have hrel := PresentedGroup.one_of_mem (show _ ∈ ctx.Rels from
    mem_ruskucRels_iff.mpr (Or.inr ⟨j, _, _, hmem, hact_prod, hact_z, rfl⟩))
  rw [map_mul, map_inv] at hrel; replace hrel := eq_of_mul_inv_eq_one hrel
  have hrw₁ := ruskucRewrite_of_mul ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj
    j x (FreeMonoid.of y) (hw₁ ▸ hact_prod) hx_ne hx (by simpa only [evalWord_of] using hy_ne)
  rw [ruskucRewrite_of] at hrw₁
  have hrw₂ := ruskucRewrite_of ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj
    j z (by simpa only [hw₂, evalWord_of] using hz_ne)
  change PresentedGroup.mk ctx.Rels _ = PresentedGroup.mk ctx.Rels _ at hrel
  rw [show ruskucRewrite ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj j
      (FreeSemigroup.toFreeMonoid (FreeSemigroup.of x * FreeSemigroup.of y)) hact_prod =
      FreeGroup.of ⟨(j, x), hx_ne⟩ * FreeGroup.of ⟨(j₁, y), hy_ne⟩ from hrw₁,
    show ruskucRewrite ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj j
      (FreeSemigroup.toFreeMonoid (FreeSemigroup.of z)) hact_z =
      FreeGroup.of ⟨(j, z), hz_ne⟩ from hrw₂, map_mul] at hrel
  exact hrel

/-- Rewriting a binary presentation relation `(of x.val * of y, of z.val) ∈ R` at `x.rVertex =
z.rVertex` directly on the canonical generator `ctx.genOfDIdem`. -/
theorem of_genOfDIdem_mul_eq {x z : DIdempotent e₀} {y : IdempotentPoset S}
    {l : Quotient (greenLDSetoid e₀.val)} (hR : x.rVertex = z.rVertex)
    (hmem : (FreeSemigroup.of x.val * FreeSemigroup.of y, FreeSemigroup.of z.val) ∈ R)
    (hy : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj x.lVertex ↑(of R y) = some l)
    (hy_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj x.lVertex ↑(of R y) ≠ none) :
    (PresentedGroup.of (ctx.genOfDIdem x) : PresentedGroup ctx.Rels) *
        PresentedGroup.of ⟨(x.lVertex, y), hy_ne⟩ = PresentedGroup.of (ctx.genOfDIdem z) := by
  have htp := congrArg (treePred ctx.hTle ctx.hT) hR
  have hz_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj
      (treePred ctx.hTle ctx.hT x.rVertex) ↑(of R z.val) ≠ none := by
    rw [htp]; exact ctx.genOfDIdem_mem z
  have hmul := ctx.of_mul_eq_of_mem_R hmem (ctx.ruskucAct_treePred x) hy
    (ctx.genOfDIdem_mem x) hy_ne hz_ne
  rwa [show (⟨(treePred ctx.hTle ctx.hT x.rVertex, z.val), hz_ne⟩ : ctx.Gen) =
      ctx.genOfDIdem z from Subtype.ext (Prod.ext htp rfl)] at hmul

/-- Ruškuc elimination identity `g_{u₁}⁻¹ * g_{u₂} = [u₁.lVertex, e]` in
`PresentedGroup ctx.Rels`. -/
theorem ruskuc_elim_eq {u₁ u₂ : DIdempotent e₀} {e : IdempotentPoset S}
    (hR : u₁.rVertex = u₂.rVertex) (he₁ : e.val * u₁.val.val = u₁.val.val)
    (he₂ : u₁.val.val * e.val = u₂.val.val)
    (he_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj u₁.lVertex ↑(of R e) ≠ none) :
    (PresentedGroup.of (ctx.genOfDIdem u₁) : PresentedGroup ctx.Rels)⁻¹ *
        PresentedGroup.of (ctx.genOfDIdem u₂) = PresentedGroup.of ⟨(u₁.lVertex, e), he_ne⟩ := by
  have hmem : (FreeSemigroup.of u₁.val * FreeSemigroup.of e, FreeSemigroup.of u₂.val) ∈ R :=
    ctx.hsub (mem_idempotentGenRels_iff.mpr ⟨u₁.val, e, (biorderR_iff.mpr he₁.symm).isBasicPair,
      rfl, congrArg FreeSemigroup.of (IdempotentPoset.ext he₂.symm)⟩)
  have hj := congrArg (treePred ctx.hTle ctx.hT) hR
  have hmul := ctx.of_mul_eq_of_mem_R hmem (ctx.ruskucAct_treePred u₁)
    (ctx.ruskucAct_of_elimWitness hR rfl he₁ he₂) (ctx.genOfDIdem_mem u₁) he_ne
    (by rw [hj]; exact ctx.genOfDIdem_mem u₂)
  rw [show (⟨(treePred ctx.hTle ctx.hT u₁.rVertex, u₂.val),
      by rw [hj]; exact ctx.genOfDIdem_mem u₂⟩ : ctx.Gen) = ctx.genOfDIdem u₂ from
    Subtype.ext (Prod.ext hj rfl)] at hmul
  exact (eq_inv_mul_iff_mul_eq.mpr hmul).symm

/-- Eliminated generator `a_{u₁}⁻¹ * a_{u₂}` associated to a Ruškuc generator `p : ctx.Gen`. -/
noncomputable def elimGen {relsG : Set (FreeGroup (DIdempotent e₀))} (p : ctx.Gen) :
    PresentedGroup relsG :=
  let hex := ctx.exists_elimWitness (Option.some_get (Option.isSome_iff_ne_none.mpr p.2)).symm
  (PresentedGroup.of (Classical.choose hex))⁻¹ *
    PresentedGroup.of (Classical.choose (Classical.choose_spec hex))

/-- Any basic-pair witness `(u₁, u₂)` for `p : ctx.Gen` evaluates `ctx.elimGen p` modulo
`sqRels e₀`. -/
theorem elimGen_eq {relsG : Set (FreeGroup (DIdempotent e₀))} (hsq : sqRels e₀ ⊆ relsG)
    {p : ctx.Gen} {k : Quotient (greenLDSetoid e₀.val)}
    (hk : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj p.1.1 ↑(of R p.1.2) = some k)
    {u₁ u₂ : DIdempotent e₀} (hR : u₁.rVertex = u₂.rVertex) (hL₁ : u₁.lVertex = p.1.1)
    (hL₂ : u₂.lVertex = k) (he₁ : p.1.2.val * u₁.val.val = u₁.val.val)
    (he₂ : u₁.val.val * p.1.2.val = u₂.val.val) :
    (ctx.elimGen p : PresentedGroup relsG) = (PresentedGroup.of u₁)⁻¹ * PresentedGroup.of u₂ := by
  let hex := ctx.exists_elimWitness (Option.some_get (Option.isSome_iff_ne_none.mpr p.2)).symm
  let v₁ := Classical.choose hex; let v₂ := Classical.choose (Classical.choose_spec hex)
  obtain ⟨hvR, hvL₁, hvL₂, hve₁, hve₂⟩ := Classical.choose_spec (Classical.choose_spec hex)
  have hk_get : (ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj p.1.1 ↑(of R p.1.2)).get
      (Option.isSome_iff_ne_none.mpr p.2) = k := Option.some.inj ((Option.some_get _).trans hk)
  have hsq_lr : IsLRSingularSquareWith v₁.val.val v₂.val.val u₁.val.val u₂.val.val p.1.2.val :=
    ⟨⟨v₁.val.isIdempotent, v₂.val.isIdempotent, u₁.val.isIdempotent, u₂.val.isIdempotent,
      DIdempotent.rVertex_eq_iff.mp hvR, DIdempotent.rVertex_eq_iff.mp hR,
      DIdempotent.lVertex_eq_iff.mp (hvL₁.trans hL₁.symm),
      DIdempotent.lVertex_eq_iff.mp ((hvL₂.trans hk_get).trans hL₂.symm)⟩,
     p.1.2.isIdempotent, hve₁, he₁, hve₂, he₂⟩
  have h1 : PresentedGroup.mk relsG ((FreeGroup.of v₁)⁻¹ * FreeGroup.of v₂ *
      ((FreeGroup.of u₁)⁻¹ * FreeGroup.of u₂)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (hsq ⟨v₁, v₂, u₁, u₂, Or.inl ⟨p.1.2.val, hsq_lr⟩, rfl⟩)
  simp only [map_mul, map_inv] at h1; exact eq_of_mul_inv_eq_one h1

private lemma elimGen_genOfDIdem {relsG : Set (FreeGroup (DIdempotent e₀))}
    (h1 : oneRels (treeEdges T) ⊆ relsG) (hsq : sqRels e₀ ⊆ relsG) (f : DIdempotent e₀) :
    (ctx.elimGen (ctx.genOfDIdem f) : PresentedGroup relsG) = PresentedGroup.of f := by
  have hR := DIdempotent.rVertex_eq_iff.mp (treePredIdem_rVertex ctx.hTle ctx.hT f.rVertex)
  have hel := ctx.elimGen_eq hsq (p := ctx.genOfDIdem f) (ctx.ruskucAct_treePred f)
    (treePredIdem_rVertex ctx.hTle ctx.hT f.rVertex)
    (treePredIdem_lVertex ctx.hTle ctx.hT f.rVertex) rfl
    (greenR_mul_eq_self hR) (greenR_self_mul hR)
  have htree : (PresentedGroup.of (treePredIdem ctx.hTle ctx.hT f.rVertex) :
      PresentedGroup relsG) = 1 :=
    PresentedGroup.one_of_mem (h1 ⟨_, treePredIdem_mem_treeEdges ctx.hTle ctx.hT f.rVertex, rfl⟩)
  rw [hel, htree, inv_one, one_mul]

private lemma elimGen_schreier {relsG : Set (FreeGroup (DIdempotent e₀))}
    (h1 : oneRels (treeEdges T) ⊆ relsG) (hsq : sqRels e₀ ⊆ relsG)
    {j k : Quotient (greenLDSetoid e₀.val)} {x : IdempotentPoset S}
    {hx : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R x) ≠ none}
    (hs : treeSchreier ctx.hTle ctx.hT j * FreeMonoid.of x = treeSchreier ctx.hTle ctx.hT k) :
    (ctx.elimGen ⟨(j, x), hx⟩ : PresentedGroup relsG) = 1 := by
  have hne : k ≠ (DIdempotent.self e₀).lVertex := by
    rintro rfl
    have h0 := congrArg (fun z : FreeMonoid (IdempotentPoset S) ↦ z.toList.length) hs
    rw [treeSchreier_j₀] at h0; simp at h0
  obtain ⟨i, hadj, hp⟩ := exists_treePath_inr_concat ctx.hTle ctx.hT hne
  let e := edgeIdem ctx.hTle hadj
  have hsch : treeSchreier ctx.hTle ctx.hT k =
      treeSchreier ctx.hTle ctx.hT (treePred ctx.hTle ctx.hT i) * FreeMonoid.of e.val := by
    dsimp [treeSchreier]
    rw [hp, walkWord_concat_inr, treePath_inl_eq ctx.hTle ctx.hT i, walkWord_concat_inl]
  rw [hsch] at hs
  have hrev := congrArg (fun z : FreeMonoid (IdempotentPoset S) ↦ z.toList.reverse) hs
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append] at hrev
  have htree_eq : treeSchreier ctx.hTle ctx.hT j =
      treeSchreier ctx.hTle ctx.hT (treePred ctx.hTle ctx.hT i) :=
    FreeMonoid.ext <| List.reverse_injective (List.cons.inj hrev).2
  have hj_eq : j = treePred ctx.hTle ctx.hT i := Option.some.inj
    ((ctx.isSchreier.2.2 j).symm.trans (by rw [htree_eq, ctx.isSchreier.2.2]))
  rw [show (⟨(j, x), hx⟩ : ctx.Gen) = ctx.genOfDIdem e from Subtype.ext (Prod.ext
      (hj_eq.trans (congrArg _ (edgeIdem_rVertex ctx.hTle hadj).symm)) (List.cons.inj hrev).1),
    ctx.elimGen_genOfDIdem h1 hsq e]
  exact PresentedGroup.one_of_mem (h1 ⟨e, edgeIdem_mem_treeEdges ctx.hTle hadj, rfl⟩)

/-- Lifting a binary relator `(of x * of y, of z) ∈ R` through `ctx.elimGen` reduces to a single
multiplicative identity `elimGen (j, x) * elimGen (j₁, y) = elimGen (j, z)`. -/
theorem elimGen_lift_of_mul {relsG : Set (FreeGroup (DIdempotent e₀))}
    {j : Quotient (greenLDSetoid e₀.val)} {x y z : IdempotentPoset S}
    (hmem : (FreeSemigroup.of x * FreeSemigroup.of y, FreeSemigroup.of z) ∈ R)
    (hu : ruskucAct ctx.eR₀.val ctx.rep ctx.rep_hsurj j
      (evalWord R (FreeSemigroup.toFreeMonoid (FreeSemigroup.of x * FreeSemigroup.of y))) ≠ none)
    (hv : ruskucAct ctx.eR₀.val ctx.rep ctx.rep_hsurj j
      (evalWord R (FreeSemigroup.toFreeMonoid (FreeSemigroup.of z))) ≠ none)
    (hEq : ∀ {j₁ l : Quotient (greenLDSetoid e₀.val)}
        {hx_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R x) ≠ none}
        {hy_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j₁ ↑(of R y) ≠ none}
        {hz_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R z) ≠ none},
      ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R x) = some j₁ →
      ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j₁ ↑(of R y) = some l →
      ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R z) = some l →
      (ctx.elimGen ⟨(j, x), hx_ne⟩ : PresentedGroup relsG) * ctx.elimGen ⟨(j₁, y), hy_ne⟩ =
        ctx.elimGen ⟨(j, z), hz_ne⟩) :
    FreeGroup.lift (fun p ↦ (ctx.elimGen p : PresentedGroup relsG))
        (ruskucRewrite ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj j
          (FreeSemigroup.toFreeMonoid (FreeSemigroup.of x * FreeSemigroup.of y)) hu) =
      FreeGroup.lift (fun p ↦ (ctx.elimGen p : PresentedGroup relsG))
        (ruskucRewrite ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj j
          (FreeSemigroup.toFreeMonoid (FreeSemigroup.of z)) hv) := by
  have hw_u : FreeSemigroup.toFreeMonoid (FreeSemigroup.of x * FreeSemigroup.of y) =
      FreeMonoid.of x * FreeMonoid.of y := rfl
  have hw_v : FreeSemigroup.toFreeMonoid (FreeSemigroup.of z) = FreeMonoid.of z := rfl
  have hx_ne := ruskucAct_mul_ne_none_left ctx.rep_greenR ctx.rep_hinj
    (by simpa only [hw_u, map_mul, evalWord_of] using hu)
  let j₁ := (ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R x)).get
    (Option.isSome_iff_ne_none.mpr hx_ne)
  have hj₁ : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R x) = some j₁ :=
    (Option.some_get _).symm
  have hy_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j₁ ↑(of R y) ≠ none := by
    rw [← ruskucAct_mul_eq_some ctx.rep_greenR ctx.rep_hinj hj₁]
    simpa only [hw_u, map_mul, evalWord_of] using hu
  let l := (ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j₁ ↑(of R y)).get
    (Option.isSome_iff_ne_none.mpr hy_ne)
  have hl : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j₁ ↑(of R y) = some l :=
    (Option.some_get _).symm
  have hz_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R z) ≠ none := by
    change ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j (evalWord R (FreeMonoid.of z)) ≠ none at hv
    rwa [evalWord_of] at hv
  have hact_z : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R z) = some l := by
    have heq_of :
        evalWord R (FreeSemigroup.toFreeMonoid (FreeSemigroup.of x * FreeSemigroup.of y)) =
          evalWord R (FreeSemigroup.toFreeMonoid (FreeSemigroup.of z)) := by
      simp only [evalWord_toFreeMonoid]; exact congrArg WithOne.coe (mk_eq_mk_of_mem hmem)
    rw [← evalWord_of R z, ← hw_v, ← heq_of, hw_u, map_mul, evalWord_of, evalWord_of,
      ruskucAct_mul_eq_some ctx.rep_greenR ctx.rep_hinj hj₁, hl]
  have hmul_rw := ruskucRewrite_of_mul ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj
    j x (FreeMonoid.of y) (hw_u ▸ hu) hx_ne hj₁ (by simpa only [evalWord_of] using hy_ne)
  rw [ruskucRewrite_of] at hmul_rw
  have hv_rw := ruskucRewrite_of ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj
    j z (hw_v ▸ hv)
  rw [show ruskucRewrite ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj j
    (FreeSemigroup.toFreeMonoid (FreeSemigroup.of x * FreeSemigroup.of y)) hu =
    FreeGroup.of ⟨(j, x), hx_ne⟩ * FreeGroup.of ⟨(j₁, y), hy_ne⟩ from hmul_rw,
    show ruskucRewrite ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj j
    (FreeSemigroup.toFreeMonoid (FreeSemigroup.of z)) hv = FreeGroup.of ⟨(j, z), hz_ne⟩ from hv_rw,
    map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  exact hEq hj₁ hl hact_z

private lemma elimGen_mul_assoc_aux {relsG : Set (FreeGroup (DIdempotent e₀))}
    (hsq : sqRels e₀ ⊆ relsG) {j j₁ l : Quotient (greenLDSetoid e₀.val)}
    {e f ef : IdempotentPoset S} (hef_val : ef.val = e.val * f.val)
    {he_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R e) ≠ none}
    {hf_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j₁ ↑(of R f) ≠ none}
    {hef_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R ef) ≠ none}
    (hj₁ : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R e) = some j₁)
    (hl : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j₁ ↑(of R f) = some l)
    (hact_ef : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj j ↑(of R ef) = some l)
    {u₁ u₂ : DIdempotent e₀} (huR : u₁.rVertex = u₂.rVertex) (huL₁ : u₁.lVertex = j)
    (huL₂ : u₂.lVertex = l) (hefu₁ : ef.val * u₁.val.val = u₁.val.val)
    (hu₁ef : u₁.val.val * ef.val = u₂.val.val)
    (heu₁ : e.val * u₁.val.val = u₁.val.val) (hfu₁ : f.val * u₁.val.val = u₁.val.val) :
    (ctx.elimGen ⟨(j, e), he_ne⟩ : PresentedGroup relsG) * ctx.elimGen ⟨(j₁, f), hf_ne⟩ =
      ctx.elimGen ⟨(j, ef), hef_ne⟩ := by
  have hu₃_idem :=
    (biorderR_iff (e := u₁.val) (f := e).mpr heu₁.symm).isBasicPair.isIdempotentElem_mul
  have hu₃R : GreenR (u₁.val.val * e.val) u₁.val.val := by
    refine ⟨⟨e.val, (WithOne.coe_mul _ _).symm⟩, ?_⟩
    obtain ⟨v, hv_r⟩ := (DIdempotent.rVertex_eq_iff.mp huR).1
    refine ⟨↑f.val * v, ?_⟩
    calc (↑(u₁.val.val * e.val) : WithOne S) * (↑f.val * v) =
          ↑(u₁.val.val * (e.val * f.val)) * v := by simp only [WithOne.coe_mul, mul_assoc]
      _ = ↑u₁.val.val := by rw [← hef_val, hu₁ef, hv_r]
  let u₃ : DIdempotent e₀ := ⟨⟨u₁.val.val * e.val, hu₃_idem⟩, hu₃R.greenD.trans u₁.greenD⟩
  have hu₃L : u₃.lVertex = j₁ := Option.some.inj
    ((ctx.ruskucAct_of_elimWitness (u₂ := u₃)
      (DIdempotent.rVertex_eq_iff.mpr hu₃R.symm) huL₁ heu₁ rfl).symm.trans hj₁)
  have hfu₃ : f.val * u₃.val.val = u₃.val.val := by
    change f.val * (u₁.val.val * e.val) = u₁.val.val * e.val; rw [← mul_assoc, hfu₁]
  have hu₃f : u₃.val.val * f.val = u₂.val.val := by
    change (u₁.val.val * e.val) * f.val = u₂.val.val; rw [mul_assoc, ← hef_val, hu₁ef]
  rw [ctx.elimGen_eq hsq (p := ⟨(j, e), he_ne⟩) hj₁ (DIdempotent.rVertex_eq_iff.mpr hu₃R.symm)
      huL₁ hu₃L heu₁ rfl,
    ctx.elimGen_eq hsq (p := ⟨(j₁, f), hf_ne⟩) hl
      ((DIdempotent.rVertex_eq_iff.mpr hu₃R).trans huR) hu₃L huL₂ hfu₃ hu₃f,
    ctx.elimGen_eq hsq (p := ⟨(j, ef), hef_ne⟩) hact_ef huR huL₁ huL₂ hefu₁ hu₁ef]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- All rewritten `idempotentGenRels S` relators vanish under `ctx.elimGen` modulo `sqRels e₀`. -/
theorem elimGen_idempotentGenRels {relsG : Set (FreeGroup (DIdempotent e₀))}
    (hsq : sqRels e₀ ⊆ relsG) (j : Quotient (greenLDSetoid e₀.val))
    {u v : FreeSemigroup (IdempotentPoset S)} (huv : (u, v) ∈ idempotentGenRels S)
    (hu : ruskucAct ctx.eR₀.val ctx.rep ctx.rep_hsurj j
      (evalWord R (FreeSemigroup.toFreeMonoid u)) ≠ none)
    (hv : ruskucAct ctx.eR₀.val ctx.rep ctx.rep_hsurj j
      (evalWord R (FreeSemigroup.toFreeMonoid v)) ≠ none) :
    FreeGroup.lift (fun p ↦ (ctx.elimGen p : PresentedGroup relsG))
        (ruskucRewrite ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj j
          (FreeSemigroup.toFreeMonoid u) hu) =
      FreeGroup.lift (fun p ↦ (ctx.elimGen p : PresentedGroup relsG))
        (ruskucRewrite ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj j
          (FreeSemigroup.toFreeMonoid v) hv) := by
  obtain ⟨e, f, hbp, rfl, rfl⟩ := mem_idempotentGenRels_iff.mp huv
  let ef : IdempotentPoset S := ⟨e.val * f.val, hbp.isIdempotentElem_mul⟩
  refine ctx.elimGen_lift_of_mul (ctx.hsub huv) hu hv
    fun {j₁ l he_ne hf_ne hef_ne} hj₁ hl hact_ef ↦ ?_
  obtain ⟨u₁, u₂, huR, huL₁, huL₂, hefu₁, hu₁ef⟩ := ctx.exists_elimWitness hact_ef
  rcases hbp with hL_ef | hR_ef | hL_fe | hR_fe
  · have h_ef : ef = e := IdempotentPoset.ext hL_ef.mul_eq_left
    obtain ⟨v₁, v₂, hvR, hvL₁, hvL₂, hfv₁, hv₁f⟩ := ctx.exists_elimWitness hl
    have hv_eq := DIdempotent.eq_of_rVertex_eq_of_lVertex_eq hvR
      (hvL₁.trans ((Option.some.inj (hj₁.symm.trans (h_ef ▸ hact_ef))).trans hvL₂.symm))
    rw [ctx.elimGen_eq hsq (p := ⟨(j₁, f), hf_ne⟩) hl hvR hvL₁ hvL₂ hfv₁ hv₁f,
      hv_eq, inv_mul_cancel, mul_one]
    congr 1; exact Subtype.ext (Prod.ext rfl h_ef.symm)
  · have heu₁ : e.val * u₁.val.val = u₁.val.val := by
      calc e.val * u₁.val.val = e.val * (ef.val * u₁.val.val) := by rw [hefu₁]
        _ = u₁.val.val := by simp only [ef, ← mul_assoc, e.isIdempotent.eq]; exact hefu₁
    have hfu₁ : f.val * u₁.val.val = u₁.val.val := by
      calc f.val * u₁.val.val = (f.val * e.val) * u₁.val.val := by rw [mul_assoc, heu₁]
        _ = u₁.val.val := by rw [hR_ef.mul_eq_right, heu₁]
    exact ctx.elimGen_mul_assoc_aux hsq rfl hj₁ hl hact_ef huR huL₁ huL₂ hefu₁ hu₁ef heu₁ hfu₁
  · have hfe : f.val * e.val = f.val := hL_fe.mul_eq_left
    have heu₁ : e.val * u₁.val.val = u₁.val.val := by
      calc e.val * u₁.val.val = e.val * (ef.val * u₁.val.val) := by rw [hefu₁]
        _ = u₁.val.val := by simp only [ef, ← mul_assoc, e.isIdempotent.eq]; exact hefu₁
    have hk_idem :=
      (biorderR_iff (e := u₁.val) (f := e).mpr heu₁.symm).isBasicPair.isIdempotentElem_mul
    have hkR : GreenR (u₁.val.val * e.val) u₁.val.val := by
      refine ⟨⟨e.val, (WithOne.coe_mul _ _).symm⟩, ?_⟩
      obtain ⟨v, hv_r⟩ := (DIdempotent.rVertex_eq_iff.mp huR).1
      refine ⟨↑f.val * v, ?_⟩
      calc (↑(u₁.val.val * e.val) : WithOne S) * (↑f.val * v) =
            ↑(u₁.val.val * (e.val * f.val)) * v := by simp only [WithOne.coe_mul, mul_assoc]
        _ = ↑u₁.val.val := by rw [show u₁.val.val * (e.val * f.val) = u₂.val.val from hu₁ef, hv_r]
    let k : DIdempotent e₀ := ⟨⟨u₁.val.val * e.val, hk_idem⟩, hkR.greenD.trans u₁.greenD⟩
    have hkL : k.lVertex = j₁ := Option.some.inj ((ctx.ruskucAct_of_elimWitness (u₂ := k)
      (DIdempotent.rVertex_eq_iff.mpr hkR.symm) huL₁ heu₁ rfl).symm.trans hj₁)
    have hRu₂k : GreenR u₂.val.val k.val.val :=
      (DIdempotent.rVertex_eq_iff.mp huR).symm.trans hkR.symm
    have hk'k : u₂.val.val * k.val.val = k.val.val := greenR_self_mul hRu₂k
    have hkf : k.val.val * f.val = u₂.val.val := by
      change (u₁.val.val * e.val) * f.val = u₂.val.val; rw [mul_assoc]; exact hu₁ef
    have hw_idem : IsIdempotentElem (f.val * k.val.val) := by
      change (f.val * k.val.val) * (f.val * k.val.val) = f.val * k.val.val
      calc f.val * k.val.val * (f.val * k.val.val) =
            f.val * ((k.val.val * f.val) * k.val.val) := by simp only [mul_assoc]
        _ = f.val * k.val.val := by rw [hkf, hk'k]
    have hLwk : GreenL (f.val * k.val.val) k.val.val :=
      ⟨⟨f.val, (WithOne.coe_mul _ _).symm⟩,
       ⟨k.val.val, by rw [← WithOne.coe_mul, WithOne.coe_inj, ← mul_assoc, hkf, hk'k]⟩⟩
    let w : DIdempotent e₀ := ⟨⟨f.val * k.val.val, hw_idem⟩, hLwk.greenD.trans k.greenD⟩
    have hfw : f.val * w.val.val = w.val.val := by
      change f.val * (f.val * k.val.val) = f.val * k.val.val; rw [← mul_assoc, f.isIdempotent.eq]
    have hwf_idem :=
      (biorderR_iff (e := w.val) (f := f).mpr hfw.symm).isBasicPair.isIdempotentElem_mul
    have hRwf : GreenR (w.val.val * f.val) w.val.val :=
      ⟨⟨f.val, (WithOne.coe_mul _ _).symm⟩, ⟨k.val.val, by
        rw [← WithOne.coe_mul, WithOne.coe_inj, mul_assoc]; exact hw_idem.eq⟩⟩
    let wf : DIdempotent e₀ := ⟨⟨w.val.val * f.val, hwf_idem⟩, hRwf.greenD.trans w.greenD⟩
    have hwfL : wf.lVertex = l :=
      (DIdempotent.lVertex_eq_iff.mpr (by simpa only [hkf] using hLwk.mul_right f.val)).trans huL₂
    have hwe : w.val.val * e.val = w.val.val := by
      change f.val * (u₁.val.val * e.val) * e.val = f.val * (u₁.val.val * e.val)
      simp only [mul_assoc, e.isIdempotent.eq]
    have hwfe : wf.val.val * e.val = wf.val.val := by
      change w.val.val * f.val * e.val = w.val.val * f.val; rw [mul_assoc, hfe]
    have hew : e.val * w.val.val = k.val.val := by
      change e.val * (f.val * (u₁.val.val * e.val)) = u₁.val.val * e.val
      calc e.val * (f.val * (u₁.val.val * e.val)) = (ef.val * u₁.val.val) * e.val := by
            simp only [ef, mul_assoc]
        _ = u₁.val.val * e.val := by rw [hefu₁]
    have hewf : e.val * wf.val.val = u₂.val.val := by
      change e.val * (w.val.val * f.val) = u₂.val.val; rw [← mul_assoc, hew, hkf]
    have hdu := isDUSingularSquareWith_iff.mpr
      ⟨⟨k.val.isIdempotent, u₂.val.isIdempotent, w.val.isIdempotent, wf.val.isIdempotent,
        hRu₂k.symm, hRwf.symm, hLwk.symm, by simpa only [hkf] using hLwk.symm.mul_right f.val⟩,
       e.isIdempotent, hwe, hwfe, hew, hewf⟩
    have hsq_du : (PresentedGroup.of k : PresentedGroup relsG)⁻¹ * PresentedGroup.of u₂ =
        (PresentedGroup.of w)⁻¹ * PresentedGroup.of wf := by
      have h1 := PresentedGroup.one_of_mem
        (hsq ⟨k, u₂, w, wf, Or.inr (Or.inr (Or.inr ⟨e.val, hdu⟩)), rfl⟩)
      simp only [map_mul, map_inv] at h1; exact eq_of_mul_inv_eq_one h1
    rw [ctx.elimGen_eq hsq (p := ⟨(j, e), he_ne⟩) hj₁ (DIdempotent.rVertex_eq_iff.mpr hkR.symm)
        huL₁ hkL heu₁ rfl,
      ctx.elimGen_eq hsq (p := ⟨(j₁, f), hf_ne⟩) hl (DIdempotent.rVertex_eq_iff.mpr hRwf.symm)
        ((DIdempotent.lVertex_eq_iff.mpr hLwk).trans hkL) hwfL hfw rfl,
      ctx.elimGen_eq hsq (p := ⟨(j, ef), hef_ne⟩) hact_ef huR huL₁ huL₂ hefu₁ hu₁ef, ← hsq_du]
    simp only [mul_assoc, mul_inv_cancel_left]
  · have he_f : e.val * f.val = f.val := hR_fe.mul_eq_right
    have hfu₁ : f.val * u₁.val.val = u₁.val.val := by simpa only [ef, he_f] using hefu₁
    have heu₁ : e.val * u₁.val.val = u₁.val.val := by
      calc e.val * u₁.val.val = (e.val * f.val) * u₁.val.val := by rw [mul_assoc, hfu₁]
        _ = u₁.val.val := by rw [he_f, hfu₁]
    exact ctx.elimGen_mul_assoc_aux hsq rfl hj₁ hl hact_ef huR huL₁ huL₂ hefu₁ hu₁ef heu₁ hfu₁

/-- The map `f ↦ [treePred f.rVertex, f]` into `PresentedGroup ctx.Rels` kills `treeEdges T`
and satisfies all singular-square relations in `sqRels e₀`. -/
theorem presGenMap_oneRels_and_sqRels :
    let φ : DIdempotent e₀ → PresentedGroup ctx.Rels := fun f ↦
      PresentedGroup.of (ctx.genOfDIdem f)
    (∀ e ∈ treeEdges T, φ e = 1) ∧
      (∀ e f g h : DIdempotent e₀, IsSingularSquare e.val.val f.val.val g.val.val h.val.val →
        (φ e)⁻¹ * φ f = (φ g)⁻¹ * φ h) := by
  let φ : DIdempotent e₀ → PresentedGroup ctx.Rels := fun f ↦
    PresentedGroup.of (ctx.genOfDIdem f)
  refine ⟨fun e he ↦ ?_, fun e f g h hsq ↦ ?_⟩
  · rcases treeEdges_dichotomy ctx.hTle ctx.hT he with hpred | hsch
    · have helim := ctx.ruskuc_elim_eq (u₁ := e) (u₂ := e) (e := e.val) rfl
        e.val.isIdempotent.eq e.val.isIdempotent.eq (by rw [hpred]; exact ctx.genOfDIdem_mem e)
      rw [inv_mul_cancel] at helim
      have hgen : (⟨(e.lVertex, e.val), by rw [hpred]; exact ctx.genOfDIdem_mem e⟩ : ctx.Gen) =
          ctx.genOfDIdem e := Subtype.ext (Prod.ext hpred rfl)
      rw [hgen] at helim; exact helim.symm
    · have hR := DIdempotent.rVertex_eq_iff.mp (treePredIdem_rVertex ctx.hTle ctx.hT e.rVertex)
      exact PresentedGroup.one_of_mem (show _ ∈ ctx.Rels from mem_ruskucRels_iff.mpr
        (Or.inl ⟨_, e.val, ctx.genOfDIdem_mem e, e.lVertex,
          ctx.ruskucAct_of_elimWitness (treePredIdem_rVertex ctx.hTle ctx.hT e.rVertex)
            (treePredIdem_lVertex ctx.hTle ctx.hT e.rVertex)
            (greenR_mul_eq_self hR) (greenR_self_mul hR), hsch, rfl⟩))
  · have hLR : ∀ {a b c d : DIdempotent e₀} {u : S},
        IsLRSingularSquareWith a.val.val b.val.val c.val.val d.val.val u →
        (φ a)⁻¹ * φ b = (φ c)⁻¹ * φ d := by
      intro a b c d u ⟨hsq_id, hu, hua, huc, hau, hcu⟩
      let u' : IdempotentPoset S := ⟨u, hu⟩
      have hact_a := ctx.ruskucAct_of_elimWitness (e := u')
        (DIdempotent.rVertex_eq_iff.mpr hsq_id.2.2.2.2.1) rfl hua hau
      have hact_c := ctx.ruskucAct_of_elimWitness (e := u')
        (DIdempotent.rVertex_eq_iff.mpr hsq_id.2.2.2.2.2.1) rfl huc hcu
      have ha_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj a.lVertex ↑(of R u') ≠ none := by
        rw [hact_a]; exact Option.some_ne_none _
      have hc_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj c.lVertex ↑(of R u') ≠ none := by
        rw [hact_c]; exact Option.some_ne_none _
      have hgen : (⟨(a.lVertex, u'), ha_ne⟩ : ctx.Gen) = ⟨(c.lVertex, u'), hc_ne⟩ :=
        Subtype.ext (Prod.ext (DIdempotent.lVertex_eq_iff.mpr hsq_id.2.2.2.2.2.2.1) rfl)
      rw [ctx.ruskuc_elim_eq (DIdempotent.rVertex_eq_iff.mpr hsq_id.2.2.2.2.1) hua hau ha_ne,
        ctx.ruskuc_elim_eq (DIdempotent.rVertex_eq_iff.mpr hsq_id.2.2.2.2.2.1) huc hcu hc_ne, hgen]
    have hUD : ∀ {a b c d : DIdempotent e₀} {u : S},
        IsUDSingularSquareWith a.val.val b.val.val c.val.val d.val.val u →
        (φ a)⁻¹ * φ b = (φ c)⁻¹ * φ d := by
      intro a b c d u ⟨hsq_id, hu, hau, hbu, hua, hub⟩
      let u' : IdempotentPoset S := ⟨u, hu⟩
      have hRab := hsq_id.2.2.2.2.1; have hRcd := hsq_id.2.2.2.2.2.1
      have hLac : a.lVertex = c.lVertex := DIdempotent.lVertex_eq_iff.mpr hsq_id.2.2.2.2.2.2.1
      have hLbd : b.lVertex = d.lVertex := DIdempotent.lVertex_eq_iff.mpr hsq_id.2.2.2.2.2.2.2
      have hba := greenR_mul_eq_self hRab; have hab := greenR_self_mul hRab
      have hdc := greenR_mul_eq_self hRcd; have hcd := greenR_self_mul hRcd
      have huc : u * c.val.val = c.val.val := by rw [← hua, ← mul_assoc, hu.eq]
      have hcu : c.val.val * u = c.val.val := by rw [← hua, mul_assoc, hau]
      have hact_ab := ctx.ruskucAct_of_elimWitness (DIdempotent.rVertex_eq_iff.mpr hRab) rfl hba hab
      have hact_cd := ctx.ruskucAct_of_elimWitness (DIdempotent.rVertex_eq_iff.mpr hRcd) rfl hdc hcd
      have hact_cu := ctx.ruskucAct_of_elimWitness (e := u') rfl rfl huc hcu
      have hact_au : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj a.lVertex ↑(of R u') =
          some a.lVertex := by rw [hLac]; exact hact_cu
      have hact_ad : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj a.lVertex ↑(of R d.val) =
          some b.lVertex := by rw [hLac, hLbd]; exact hact_cd
      have hab_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj a.lVertex ↑(of R b.val) ≠ none :=
        hact_ab ▸ Option.some_ne_none _
      have hcd_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj c.lVertex ↑(of R d.val) ≠ none :=
        hact_cd ▸ Option.some_ne_none _
      have hcu_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj c.lVertex ↑(of R u') ≠ none :=
        hact_cu ▸ Option.some_ne_none _
      have hau_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj a.lVertex ↑(of R u') ≠ none :=
        hact_au ▸ Option.some_ne_none _
      have had_ne : ruskucAct (of R e₀) ctx.rep ctx.rep_hsurj a.lVertex ↑(of R d.val) ≠ none :=
        hact_ad ▸ Option.some_ne_none _
      have hcu_eq := ctx.ruskuc_elim_eq rfl huc hcu hcu_ne; rw [inv_mul_cancel] at hcu_eq
      have hau_eq : (1 : PresentedGroup ctx.Rels) =
          PresentedGroup.of ⟨(a.lVertex, u'), hau_ne⟩ :=
        hcu_eq.trans (congrArg PresentedGroup.of (Subtype.ext (Prod.ext hLac.symm rfl)))
      have hmem_ub : (FreeSemigroup.of u' * FreeSemigroup.of b.val, FreeSemigroup.of d.val) ∈ R :=
        ctx.hsub (mem_idempotentGenRels_iff.mpr
          ⟨u', b.val, (biorderL_iff.mpr hbu.symm).isBasicPair.symm, rfl,
           congrArg FreeSemigroup.of (IdempotentPoset.ext hub.symm)⟩)
      have hmul_ub := ctx.of_mul_eq_of_mem_R hmem_ub hact_au hact_ab hau_ne hab_ne had_ne
      rw [← hau_eq, one_mul] at hmul_ub
      have hcd_eq' : (PresentedGroup.of ⟨(a.lVertex, d.val), had_ne⟩ : PresentedGroup ctx.Rels) =
          PresentedGroup.of ⟨(c.lVertex, d.val), hcd_ne⟩ :=
        congrArg PresentedGroup.of (Subtype.ext (Prod.ext hLac rfl))
      rw [ctx.ruskuc_elim_eq (DIdempotent.rVertex_eq_iff.mpr hRab) hba hab hab_ne,
        ctx.ruskuc_elim_eq (DIdempotent.rVertex_eq_iff.mpr hRcd) hdc hcd hcd_ne, hmul_ub, hcd_eq']
    rcases hsq with ⟨u, h1⟩ | ⟨u, h2⟩ | ⟨u, h3⟩ | ⟨u, h4⟩
    · exact hLR h1
    · have h := hLR h2; exact inv_inj.mp (by simpa only [mul_inv_rev, inv_inv] using h)
    · exact hUD h3
    · exact (hUD h4).symm

/-- Shared Ruškuc-to-singular-square elimination isomorphism for any presentation `R` extending
`idempotentGenRels S`. -/
noncomputable def sharedRuskucEquiv {relsG : Set (FreeGroup (DIdempotent e₀))}
    (h1 : oneRels (treeEdges T) ⊆ relsG) (hsq : sqRels e₀ ⊆ relsG)
    (hRelR : ∀ j u v, (u, v) ∈ R →
      ∀ (hu : ruskucAct ctx.eR₀.val ctx.rep ctx.rep_hsurj j
          (evalWord R (FreeSemigroup.toFreeMonoid u)) ≠ none)
        (hv : ruskucAct ctx.eR₀.val ctx.rep ctx.rep_hsurj j
          (evalWord R (FreeSemigroup.toFreeMonoid v)) ≠ none),
        FreeGroup.lift (fun p ↦ (ctx.elimGen p : PresentedGroup relsG))
          (ruskucRewrite ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj j
            (FreeSemigroup.toFreeMonoid u) hu) =
        FreeGroup.lift (fun p ↦ (ctx.elimGen p : PresentedGroup relsG))
          (ruskucRewrite ctx.eR₀ ctx.rep ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj j
            (FreeSemigroup.toFreeMonoid v) hv))
    (hRelG : ∀ r ∈ relsG, FreeGroup.lift
      (fun f : DIdempotent e₀ ↦ (PresentedGroup.of (ctx.genOfDIdem f) :
        PresentedGroup ctx.Rels)) r = 1) :
    IdempotentPoset.MaximalSubgroup ctx.eR₀ ≃* PresentedGroup relsG :=
  let r' := Classical.choose (exists_isSchreierInv ctx.eR₀ (DIdempotent.self e₀).lVertex ctx.rep
    ctx.rep_hinj ctx.rep_hsurj ctx.rep_j₀ ctx.isSchreier.2.2)
  let hr' := Classical.choose_spec (exists_isSchreierInv ctx.eR₀ (DIdempotent.self e₀).lVertex
    ctx.rep ctx.rep_hinj ctx.rep_hsurj ctx.rep_j₀ ctx.isSchreier.2.2)
  let eRuskuc := maximalSubgroupMulEquivRuskuc ctx.eR₀ (DIdempotent.self e₀).lVertex ctx.rep
    ctx.rep_greenR ctx.rep_hinj ctx.rep_hsurj ctx.rep_j₀ (treeSchreier ctx.hTle ctx.hT) r'
    ctx.isSchreier hr'
  let fwd : PresentedGroup ctx.Rels →* PresentedGroup relsG :=
    PresentedGroup.toGroup (f := ctx.elimGen) fun g hg ↦ by
      rcases mem_ruskucRels_iff.mp hg with
        ⟨j, x, hx, k, hact, hs, rfl⟩ | ⟨j, u, v, huv, hu, hv, rfl⟩
      · rw [FreeGroup.lift_apply_of]; exact ctx.elimGen_schreier h1 hsq hs
      · rw [map_mul, map_inv, mul_inv_eq_one]; exact hRelR j u v huv hu hv
  let bwd : PresentedGroup relsG →* PresentedGroup ctx.Rels :=
    PresentedGroup.toGroup (f := fun f ↦ PresentedGroup.of (ctx.genOfDIdem f)) hRelG
  have hleft : bwd.comp fwd = MonoidHom.id _ := by
    ext p; rcases p with ⟨⟨t, e⟩, hp⟩
    change bwd (ctx.elimGen ⟨(t, e), hp⟩) = PresentedGroup.of _
    let hex := ctx.exists_elimWitness (Option.some_get (Option.isSome_iff_ne_none.mpr hp)).symm
    obtain ⟨hR, hL₁, _, he₁, he₂⟩ := Classical.choose_spec (Classical.choose_spec hex)
    dsimp only [elimGen, bwd]
    rw [map_mul, map_inv, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of,
      ctx.ruskuc_elim_eq hR he₁ he₂ (by rw [hL₁]; exact hp)]
    congr 1; exact Subtype.ext (Prod.ext hL₁ rfl)
  have hright : fwd.comp bwd = MonoidHom.id _ := by
    ext f; change fwd (PresentedGroup.of (ctx.genOfDIdem f)) = PresentedGroup.of f
    dsimp only [fwd]; rw [PresentedGroup.toGroup.of]; exact ctx.elimGen_genOfDIdem h1 hsq f
  eRuskuc.trans (fwd.toMulEquiv bwd hleft hright)

end IdempotentElimEnv

end SharedGroup

/-! ### 2. Gray–Ruškuc Spanning-Tree Presentation and Free-Group Collapse -/

section IGSpanningTreePresentation

open PresentedSemigroup

private noncomputable def igElimEnv {S : Type*} [Semigroup S] (e₀ : IdempotentPoset S)
    {T : SimpleGraph (GHVertex e₀)} (hTle : T ≤ grahamHoughtonGraph S e₀) (hT : T.IsTree) :
    IdempotentElimEnv e₀ T (idempotentGenRels S) where
  hTle := hTle; hT := hT; hsub := Set.Subset.refl _; π := igProjHom
  hπ_of := igProjHom_igOf; hLift _ _ ha hb := greenL_iff_igProjHom_of_greenR ha hb

/-- **Gray–Ruškuc spanning-tree presentation** (`thm:ig-spanning-tree-pres`): for any semigroup
$S$, idempotent $e_0 \in E(S)$, and spanning tree $T$ of the Graham–Houghton graph $\mathrm{GH}(D)$,
the maximal subgroup $H_{x_{e_0}} \le \mathrm{IG}(E(S))$ is isomorphic to the singular-square
presentation `SingularSquareGroup S e₀ (treeEdges T)`. -/
noncomputable def igMaximalSubgroupMulEquivSingularSquare {S : Type*} [Semigroup S]
    (e₀ : IdempotentPoset S) {T : SimpleGraph (GHVertex e₀)}
    (hTle : T ≤ grahamHoughtonGraph S e₀) (hT : T.IsTree) :
    IdempotentPoset.MaximalSubgroup ⟨igOf e₀, igOf_isIdempotentElem e₀⟩ ≃*
      SingularSquareGroup S e₀ (treeEdges T) :=
  (igElimEnv e₀ hTle hT).sharedRuskucEquiv Set.subset_union_left Set.subset_union_right
    (fun j _ _ huv hu hv ↦
      (igElimEnv e₀ hTle hT).elimGen_idempotentGenRels Set.subset_union_right j huv hu hv)
    (fun r hr ↦ by
      have ⟨h1, hsq⟩ := (igElimEnv e₀ hTle hT).presGenMap_oneRels_and_sqRels
      rcases hr with ⟨e, he, rfl⟩ | ⟨e, f, g, h, hsq', rfl⟩
      · simpa only [FreeGroup.lift_apply_of] using h1 e he
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
        exact hsq e f g h hsq')

/-- On any spanning-tree edge `e ∈ treeEdges T`, the inverse of
`igMaximalSubgroupMulEquivSingularSquare` kills `SingularSquareGroup.ofGen e`. -/
theorem igMaximalSubgroupMulEquivSingularSquare_symm_ofGen_treeEdges
    {S : Type*} [Semigroup S] (e₀ : IdempotentPoset S) {T : SimpleGraph (GHVertex e₀)}
    (hTle : T ≤ grahamHoughtonGraph S e₀) (hT : T.IsTree) {e : DIdempotent e₀}
    (he : e ∈ treeEdges T) :
    (igMaximalSubgroupMulEquivSingularSquare e₀ hTle hT).symm
      (SingularSquareGroup.ofGen e) = 1 := by
  rw [SingularSquareGroup.ofGen_eq_one_of_mem he, map_one]

/-- Singular-square evaluation identity for `(igMaximalSubgroupMulEquivSingularSquare ...).symm`
on `SingularSquareGroup.ofGen`. -/
theorem igMaximalSubgroupMulEquivSingularSquare_symm_inv_mul_eq
    {S : Type*} [Semigroup S] (e₀ : IdempotentPoset S) {T : SimpleGraph (GHVertex e₀)}
    (hTle : T ≤ grahamHoughtonGraph S e₀) (hT : T.IsTree) {e f g h : DIdempotent e₀}
    (hsq : IsSingularSquare e.val.val f.val.val g.val.val h.val.val) :
    ((igMaximalSubgroupMulEquivSingularSquare e₀ hTle hT).symm
        (SingularSquareGroup.ofGen e))⁻¹ *
      (igMaximalSubgroupMulEquivSingularSquare e₀ hTle hT).symm (SingularSquareGroup.ofGen f) =
      ((igMaximalSubgroupMulEquivSingularSquare e₀ hTle hT).symm
          (SingularSquareGroup.ofGen g))⁻¹ *
        (igMaximalSubgroupMulEquivSingularSquare e₀ hTle hT).symm
          (SingularSquareGroup.ofGen h) := by
  rw [← map_inv, ← map_mul, ← map_inv, ← map_mul,
    SingularSquareGroup.inv_mul_eq_of_isSingularSquare hsq]

/-- Existence form of `thm:ig-spanning-tree-pres`: if $S$ is idempotent-generated, then there
exists a spanning tree $T$ of $\mathrm{GH}(D_{e_0})$ presenting $H_{x_{e_0}} \le \mathrm{IG}(E(S))$
as `SingularSquareGroup S e₀ (treeEdges T)`. -/
theorem exists_spanningTree_igMaximalSubgroupMulEquivSingularSquare {S : Type*} [Semigroup S]
    (hGen : Subsemigroup.closure (Set.range (IdempotentPoset.val : IdempotentPoset S → S)) = ⊤)
    (e₀ : IdempotentPoset S) :
    ∃ T : SimpleGraph (GHVertex e₀), T ≤ grahamHoughtonGraph S e₀ ∧ T.IsTree ∧
      Nonempty (IdempotentPoset.MaximalSubgroup ⟨igOf e₀, igOf_isIdempotentElem e₀⟩ ≃*
        SingularSquareGroup S e₀ (treeEdges T)) := by
  obtain ⟨T, hTle, hT⟩ := exists_spanningTree_grahamHoughtonGraph hGen e₀
  exact ⟨T, hTle, hT, ⟨igMaximalSubgroupMulEquivSingularSquare e₀ hTle hT⟩⟩

/-- **Free-group collapse** (`cor:ig-no-sq-free`): if every singular square in $D_{e_0}$ is
degenerate, then $H_{x_{e_0}} \le \mathrm{IG}(E(S))$ is isomorphic to the free group on
`{e : DIdempotent e₀ // e ∉ treeEdges T}`. -/
noncomputable def igMaximalSubgroupMulEquivFreeGroup {S : Type*} [Semigroup S]
    (e₀ : IdempotentPoset S) {T : SimpleGraph (GHVertex e₀)}
    (hTle : T ≤ grahamHoughtonGraph S e₀) (hT : T.IsTree)
    (hNoSq : ∀ e f g h : DIdempotent e₀,
      IsSingularSquare e.val.val f.val.val g.val.val h.val.val →
        (e = f ∧ g = h) ∨ (e = g ∧ f = h)) :
    IdempotentPoset.MaximalSubgroup ⟨igOf e₀, igOf_isIdempotentElem e₀⟩ ≃*
      FreeGroup {e : DIdempotent e₀ // e ∉ treeEdges T} :=
  (igMaximalSubgroupMulEquivSingularSquare e₀ hTle hT).trans
    (SingularSquareGroup.mulEquivFreeGroupOfNoNondeg hNoSq)

/-- Finite rank identity (additive form) for `cor:ig-no-sq-free`:
$|E_D \setminus T| + |I| + |J| = |E_D| + 1$. -/
theorem ncard_compl_treeEdges_add_card_vertices {S : Type*} [Semigroup S]
    (e₀ : IdempotentPoset S) [Finite (DIdempotent e₀)] {T : SimpleGraph (GHVertex e₀)}
    (hTle : T ≤ grahamHoughtonGraph S e₀) (hT : T.IsTree) :
    Nat.card {e : DIdempotent e₀ // e ∉ treeEdges T} +
        Nat.card (Quotient (greenRDSetoid e₀.val)) +
        Nat.card (Quotient (greenLDSetoid e₀.val)) = Nat.card (DIdempotent e₀) + 1 := by
  classical
  have : Finite (Quotient (greenRDSetoid e₀.val)) :=
    Finite.of_surjective _ DIdempotent.rVertex_surjective
  have : Finite (Quotient (greenLDSetoid e₀.val)) :=
    Finite.of_surjective _ DIdempotent.lVertex_surjective
  have hEdge : Nat.card (treeEdges T) + 1 =
      Nat.card (Quotient (greenRDSetoid e₀.val)) + Nat.card (Quotient (greenLDSetoid e₀.val)) := by
    rw [Nat.card_congr (treeEdgesEquivEdgeSet hTle), Nat.card_coe_set_eq,
      hT.ncard_edgeSet_add_one, Nat.card_sum]
  have hPart : Nat.card (treeEdges T) + Nat.card {e : DIdempotent e₀ // e ∉ treeEdges T} =
      Nat.card (DIdempotent e₀) := by
    change Nat.card (treeEdges T) + Nat.card ↑(treeEdges T)ᶜ = Nat.card (DIdempotent e₀)
    rw [← Nat.card_sum, Nat.card_congr (Equiv.Set.sumCompl (treeEdges T))]
  omega

/-- Guarded `ℕ`-subtraction rank formula for `cor:ig-no-sq-free`:
$1 \le |I| + |J|$, $|I| + |J| - 1 \le |E_D|$, and $|E_D \setminus T| = |E_D| - (|I| + |J| - 1)$. -/
theorem ncard_compl_treeEdges_eq {S : Type*} [Semigroup S]
    (e₀ : IdempotentPoset S) [Finite (DIdempotent e₀)] {T : SimpleGraph (GHVertex e₀)}
    (hTle : T ≤ grahamHoughtonGraph S e₀) (hT : T.IsTree) :
    1 ≤ Nat.card (Quotient (greenRDSetoid e₀.val)) + Nat.card (Quotient (greenLDSetoid e₀.val)) ∧
      Nat.card (Quotient (greenRDSetoid e₀.val)) +
          Nat.card (Quotient (greenLDSetoid e₀.val)) - 1 ≤ Nat.card (DIdempotent e₀) ∧
      Nat.card {e : DIdempotent e₀ // e ∉ treeEdges T} = Nat.card (DIdempotent e₀) -
        (Nat.card (Quotient (greenRDSetoid e₀.val)) +
          Nat.card (Quotient (greenLDSetoid e₀.val)) - 1) := by
  have h := ncard_compl_treeEdges_add_card_vertices e₀ hTle hT
  have : Finite (Quotient (greenRDSetoid e₀.val)) :=
    Finite.of_surjective _ DIdempotent.rVertex_surjective
  have : Nonempty (Quotient (greenRDSetoid e₀.val)) := ⟨(DIdempotent.self e₀).rVertex⟩
  have hpos : 0 < Nat.card (Quotient (greenRDSetoid e₀.val)) := Nat.card_pos
  omega

/-- Guarded regular $*$-semigroup rank formula for `cor:ig-no-sq-free`:
$1 \le |P_D|$, $2 |P_D| - 1 \le |E_D|$, and $|E_D \setminus T| = |E_D| - (2 |P_D| - 1)$. -/
theorem ncard_compl_treeEdges_regularStar_eq {S : Type*} [RegularStarSemigroup S]
    (e₀ : IdempotentPoset S) [Finite (DIdempotent e₀)] {T : SimpleGraph (GHVertex e₀)}
    (hTle : T ≤ grahamHoughtonGraph S e₀) (hT : T.IsTree) :
    1 ≤ Nat.card (DProj e₀) ∧ 2 * Nat.card (DProj e₀) - 1 ≤ Nat.card (DIdempotent e₀) ∧
      Nat.card {e : DIdempotent e₀ // e ∉ treeEdges T} =
        Nat.card (DIdempotent e₀) - (2 * Nat.card (DProj e₀) - 1) := by
  have h := ncard_compl_treeEdges_add_card_vertices e₀ hTle hT
  have : Finite (DProj e₀) := inferInstance
  have : Nonempty (DProj e₀) :=
    ⟨⟨(DIdempotent.self e₀).mulStar, (DIdempotent.self e₀).mulStar_mem_dProj⟩⟩
  have hpos : 0 < Nat.card (DProj e₀) := Nat.card_pos
  rw [← Nat.card_congr (dProjEquivRVertex e₀), ← Nat.card_congr (dProjEquivLVertex e₀)] at h
  omega

end IGSpanningTreePresentation

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

/-- Positive `[Nontrivial]` witness for `cor:ig-no-sq-free`: on the $2 \times 2$ rectangular band
`B = LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)`, every singular square is degenerate,
and for any spanning tree `T` of $\mathrm{GH}(D_{e_0})$ the maximal subgroup
$H_{x_{e_0}} \le \mathrm{IG}(E(B))$ is infinite cyclic (`FreeGroup Unit`) and `Nontrivial`. -/
theorem exists_nontrivial_ig_freeGroup_collapse :
    let B := LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)
    let e₀ : IdempotentPoset B := ⟨(⟨0⟩, ⟨0⟩), rfl⟩
    Nontrivial B ∧ ∃ T : SimpleGraph (GHVertex e₀), T ≤ grahamHoughtonGraph B e₀ ∧ T.IsTree ∧
      Nontrivial (IdempotentPoset.MaximalSubgroup ⟨igOf e₀, igOf_isIdempotentElem e₀⟩) ∧
      Nonempty (IdempotentPoset.MaximalSubgroup ⟨igOf e₀, igOf_isIdempotentElem e₀⟩ ≃*
        FreeGroup Unit) := by
  let B := LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)
  let e₀ : IdempotentPoset B := ⟨(⟨0⟩, ⟨0⟩), rfl⟩
  have hRB : IsRectangularBand B := isRectangularBand_prod
    (LeftZeroSemigroup.isLeftZeroSemigroup (Fin 2))
    (RightZeroSemigroup.isRightZeroSemigroup (Fin 2))
  have hGen : Subsemigroup.closure
      (Set.range (IdempotentPoset.val : IdempotentPoset B → B)) = ⊤ :=
    SetLike.ext fun x ↦ ⟨fun _ ↦ trivial,
      fun _ ↦ Subsemigroup.subset_closure ⟨⟨x, hRB.isBand x⟩, rfl⟩⟩
  have hR_iff : ∀ x y : B, GreenR x y ↔ x.1 = y.1 := fun x y ↦
    ⟨fun ⟨⟨u, hu⟩, _⟩ ↦ by
      cases u with
      | one => exact congrArg Prod.fst (WithOne.coe_inj.mp (by simpa only [mul_one] using hu)).symm
      | coe w => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact (congrArg Prod.fst hu).symm,
     fun h ↦ ⟨⟨x, by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Prod.ext h.symm rfl⟩,
       ⟨y, by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Prod.ext h rfl⟩⟩⟩
  have hL_iff : ∀ x y : B, GreenL x y ↔ x.2 = y.2 := fun x y ↦
    ⟨fun ⟨⟨u, hu⟩, _⟩ ↦ by
      cases u with
      | one => exact congrArg Prod.snd (WithOne.coe_inj.mp (by simpa only [one_mul] using hu)).symm
      | coe w => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact (congrArg Prod.snd hu).symm,
     fun h ↦ ⟨⟨x, by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Prod.ext rfl h.symm⟩,
       ⟨y, by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Prod.ext rfl h⟩⟩⟩
  have hD : ∀ x : B, GreenD x e₀.val := fun x ↦
    ⟨(e₀.val.1, x.2), (hL_iff _ _).mpr rfl, (hR_iff _ _).mpr rfl⟩
  obtain ⟨T, hTle, hT⟩ := exists_spanningTree_grahamHoughtonGraph hGen e₀
  have hNoSq : ∀ e f g h : DIdempotent e₀,
      IsSingularSquare e.val.val f.val.val g.val.val h.val.val →
        (e = f ∧ g = h) ∨ (e = g ∧ f = h) := fun e f g h hsq ↦ by
    rcases hRB.eq_of_isSingularSquare hsq with hef | heg
    · exact Or.inl ⟨DIdempotent.ext (IdempotentPoset.ext hef),
        DIdempotent.ext (IdempotentPoset.ext (hsq.isIdempotentSquare.eq_top_iff_eq_bottom.mp hef))⟩
    · exact Or.inr ⟨DIdempotent.ext (IdempotentPoset.ext heg),
        DIdempotent.ext (IdempotentPoset.ext (hsq.isIdempotentSquare.eq_left_iff_eq_right.mp heg))⟩
  let eqD : DIdempotent e₀ ≃ Fin 2 × Fin 2 :=
    ⟨fun e ↦ (e.val.val.1.val, e.val.val.2.val), fun p ↦ ⟨⟨(⟨p.1⟩, ⟨p.2⟩), rfl⟩, hD _⟩,
      fun _ ↦ DIdempotent.ext (IdempotentPoset.ext (Prod.ext rfl rfl)), fun ⟨_, _⟩ ↦ rfl⟩
  let eqR : Quotient (greenRDSetoid e₀.val) ≃ Fin 2 :=
    ⟨Quotient.lift (fun x ↦ x.1.1.val) fun _ _ h ↦
        congrArg LeftZeroSemigroup.val ((hR_iff _ _).mp h),
      fun i ↦ Quotient.mk _ ⟨(⟨i⟩, ⟨0⟩), hD _⟩,
      fun q ↦ Quotient.inductionOn q fun _ ↦ Quotient.sound ((hR_iff _ _).mpr rfl), fun _ ↦ rfl⟩
  let eqL : Quotient (greenLDSetoid e₀.val) ≃ Fin 2 :=
    ⟨Quotient.lift (fun x ↦ x.1.2.val) fun _ _ h ↦
        congrArg RightZeroSemigroup.val ((hL_iff _ _).mp h),
      fun j ↦ Quotient.mk _ ⟨(⟨0⟩, ⟨j⟩), hD _⟩,
      fun q ↦ Quotient.inductionOn q fun _ ↦ Quotient.sound ((hL_iff _ _).mpr rfl), fun _ ↦ rfl⟩
  have : Finite (DIdempotent e₀) := Finite.of_equiv _ eqD.symm
  have hRank := ncard_compl_treeEdges_add_card_vertices e₀ hTle hT
  rw [Nat.card_congr eqD, Nat.card_congr eqR, Nat.card_congr eqL, Nat.card_prod,
    Nat.card_fin] at hRank
  have hCard1 : Nat.card {e : DIdempotent e₀ // e ∉ treeEdges T} = 1 := by omega
  obtain ⟨eqU⟩ := Finite.card_eq.mp (hCard1.trans (Nat.card_unique (α := Unit)).symm)
  let eGrp := (igMaximalSubgroupMulEquivFreeGroup e₀ hTle hT hNoSq).trans
    (FreeGroup.freeGroupCongr eqU)
  have : Nontrivial (FreeGroup Unit) := ⟨⟨FreeGroup.of (), 1, fun h ↦ by
    have h1 := congrArg (FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)) h; simp at h1⟩⟩
  exact ⟨inferInstance, T, hTle, hT, eGrp.symm.injective.nontrivial, ⟨eGrp⟩⟩

/-- Positive `[Nontrivial]` witness of a non-degenerate singular square inside a $\mathcal{D}$-class
of `(Function.End (Fin 4))ᵐᵒᵖ`, showing that `sqRels` carries genuinely nontrivial relations. -/
theorem exists_nontrivial_nondegenerate_dClass_square :
    let S := (Function.End (Fin 4))ᵐᵒᵖ
    Nontrivial S ∧ ∃ (e₀ : IdempotentPoset S) (e f g h : DIdempotent e₀),
      e ≠ f ∧ e ≠ g ∧ g ≠ h ∧ f ≠ h ∧ IsSingularSquare e.val.val f.val.val g.val.val h.val.val ∧
      ∀ (T : SimpleGraph (GHVertex e₀)) (hTle : T ≤ grahamHoughtonGraph S e₀) (hT : T.IsTree),
        let φ := (igMaximalSubgroupMulEquivSingularSquare e₀ hTle hT).symm
        (φ (SingularSquareGroup.ofGen e))⁻¹ * φ (SingularSquareGroup.ofGen f) =
          (φ (SingularSquareGroup.ofGen g))⁻¹ * φ (SingularSquareGroup.ofGen h) := by
  let S := (Function.End (Fin 4))ᵐᵒᵖ
  obtain ⟨hN, a, b, c, d, u, hab, hac, hcd, hbd, hLR, hsq⟩ :=
    endFin4_nontrivial_singularSquare_witnesses
  have hsqOp : IsSingularSquare (MulOpposite.op a) (MulOpposite.op c)
      (MulOpposite.op b) (MulOpposite.op d) := isSingularSquare_op_iff.mpr hsq
  have hIdOp := hsqOp.isIdempotentSquare
  let e₀ : IdempotentPoset S := ⟨MulOpposite.op a, hIdOp.1⟩
  let e' : DIdempotent e₀ := DIdempotent.self e₀
  let f' : DIdempotent e₀ := ⟨⟨MulOpposite.op c, hIdOp.2.1⟩, hIdOp.2.2.2.2.1.symm.greenD⟩
  let g' : DIdempotent e₀ := ⟨⟨MulOpposite.op b, hIdOp.2.2.1⟩, hIdOp.2.2.2.2.2.2.1.symm.greenD⟩
  let h' : DIdempotent e₀ :=
    ⟨⟨MulOpposite.op d, hIdOp.2.2.2.1⟩, hIdOp.2.2.2.2.2.1.symm.greenD.trans g'.greenD⟩
  refine ⟨MulOpposite.op_injective.nontrivial, e₀, e', f', g', h',
    fun h ↦ hac (MulOpposite.op_injective (congrArg (fun x : DIdempotent e₀ ↦ x.val.val) h)),
    fun h ↦ hab (MulOpposite.op_injective (congrArg (fun x : DIdempotent e₀ ↦ x.val.val) h)),
    fun h ↦ hbd (MulOpposite.op_injective (congrArg (fun x : DIdempotent e₀ ↦ x.val.val) h)),
    fun h ↦ hcd (MulOpposite.op_injective (congrArg (fun x : DIdempotent e₀ ↦ x.val.val) h)),
    hsqOp, fun T hTle hT ↦ igMaximalSubgroupMulEquivSingularSquare_symm_inv_mul_eq e₀ hTle hT hsqOp⟩

end NontrivialWitnesses

end Semigroup
