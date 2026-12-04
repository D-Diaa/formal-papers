module

public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatRed
public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatCut
public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatEdge

/-!
# The Planar Flatness Theorem and Subset-Planarity Corollary

Assembles all reduction cases into the full **Planar Flatness Theorem**
(`SimpleGraph.exists_cross_or_flatDecomp`): for any finite graph `F` equipped with an injective
simple cycle `C : Fin m → W` (`m ≥ 3`), either `F` contains a cross on `C` (`HasCross F C`) or
`F` admits a flat decomposition (`FlatDecomp F C`) whose flaps attach on `≤ 3` vertices inside
pairwise-distinct non-outer faces of a planar map with outer face `C`.

Also establishes the subset-restricted planarity corollary
`SimpleGraph.isWagnerPlanar_induce_of_flatDecomp_subsingleton_inter`: if `fd : FlatDecomp F C`
intersects a subset `S_H ⊆ W` in at most one vertex per flap, then `(F.induce S_H).IsWagnerPlanar`.
-/

@[expose] public section

namespace SimpleGraph

open Equiv

universe u

/-- **The Planar Flatness Theorem**: Every finite simple graph `F` with a simple cycle `C` of
length `m ≥ 3` either has a cross across `C` (`HasCross F C`) or admits a flat decomposition
(`FlatDecomp F C`). -/
theorem exists_cross_or_flatDecomp {W : Type u} [Finite W] (F : SimpleGraph W)
    {m : ℕ} (hm : 3 ≤ m) {C : Fin m → W} (hC : Function.Injective C)
    (hCadj : ∀ i : Fin m, F.Adj (C i) (C (finRotate m i))) :
    HasCross F C ∨ Nonempty (FlatDecomp F C) := by
  classical
  have hmain : ∀ N : ℕ, ∀ (X : Type u) [Fintype X], Fintype.card X = N →
      ∀ (E : ℕ) (G : SimpleGraph X),
        (Finset.univ.filter (fun p : X × X ↦ G.Adj p.1 p.2)).card = E →
        ∀ {k : ℕ}, 3 ≤ k → ∀ (C' : Fin k → X), Function.Injective C' →
          (∀ i : Fin k, G.Adj (C' i) (C' (finRotate k i))) →
          HasCross G C' ∨ Nonempty (FlatDecomp G C') := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ihN =>
      intro X _ hcardX E
      induction E using Nat.strongRecOn with
      | ind E ihE =>
        intro G hcardE k hk C' hC' hC'adj
        -- Vertex-count induction hypothesis packaged for all strict subsets `S ⊂ Set.univ`.
        have ihV : ∀ (S : Set X), (∃ z, z ∉ S) → ∀ (G' : SimpleGraph S) {k' : ℕ}, 3 ≤ k' →
            ∀ (C'' : Fin k' → S), Function.Injective C'' →
            (∀ i, G'.Adj (C'' i) (C'' (finRotate k' i))) →
            HasCross G' C'' ∨ Nonempty (FlatDecomp G' C'') := by
          intro S ⟨z, hz⟩ G' k' hk' C'' hC'' hC''adj
          have hlt : Fintype.card S < N := by
            rw [← hcardX, Fintype.card_subtype]
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
            have hzmem : z ∈ Finset.univ.filter (fun x : X ↦ x ∈ S) := by
              rw [heq]; exact Finset.mem_univ z
            exact hz (Finset.mem_filter.mp hzmem).2
          exact ihN (Fintype.card S) hlt S rfl _ G' rfl hk' C'' hC'' hC''adj
        -- Case 0: `k = 3` (triangle base case).
        by_cases hk3 : k = 3
        · subst hk3
          exact Or.inr (flatDecomp_of_three G hC')
        have hk4 : 4 ≤ k := by omega
        -- Case 1: `C'` has a chord.
        by_cases hchord : ∃ i j : Fin k,
            G.Adj (C' i) (C' j) ∧ j ≠ finRotate k i ∧ i ≠ finRotate k j
        · obtain ⟨a, b, hab, hnot1, hnot2⟩ := hchord
          rcases exists_cross_or_sep2_of_chord hk4 hC' hab hnot1 hnot2 with
            hcross | ⟨A, B, hsep, hcard2, hA, hB⟩
          · exact Or.inl hcross
          · exact exists_cross_or_flatDecomp_of_sep2 hk hC' hC'adj hsep hcard2 hA hB ihV
        have hnochord : ∀ i j : Fin k, G.Adj (C' i) (C' j) →
            j = finRotate k i ∨ i = finRotate k j := by
          intro i j hij
          by_contra hnot
          push Not at hnot
          exact hchord ⟨i, j, hij, hnot.1, hnot.2⟩
        -- Case 2: `G` has a `≤ 2`-separation splitting `C'`.
        by_cases hsep2 : ∃ A B : Set X, G.IsSeparation A B ∧ (A ∩ B).encard ≤ 2 ∧
            ((A \ B) ∩ Set.range C').Nonempty ∧ ((B \ A) ∩ Set.range C').Nonempty
        · obtain ⟨A, B, hsep, hcard2, hA, hB⟩ := hsep2
          exact exists_cross_or_flatDecomp_of_sep2 hk hC' hC'adj hsep hcard2 hA hB ihV
        have hno2 : ∀ A B : Set X, G.IsSeparation A B → (A ∩ B).encard ≤ 2 →
            ((A \ B) ∩ Set.range C').Nonempty → ((B \ A) ∩ Set.range C').Nonempty → False := by
          intro A B hsep hcard2 hA hB
          exact hsep2 ⟨A, B, hsep, hcard2, hA, hB⟩
        -- Case 3: `G` has a `≤ 3`-separation isolating a nonempty set from `C'`.
        by_cases hsep3 : ∃ A B : Set X, G.IsSeparation A B ∧ Set.range C' ⊆ B ∧
            (A ∩ B).encard ≤ 3 ∧ (A \ B).Nonempty
        · obtain ⟨A, B, hsep, hCB, hcard3, hne⟩ := hsep3
          exact exists_cross_or_flatDecomp_of_sep3 hk hC' hC'adj hsep hCB hcard3 hne ihV
        have hno3 : ∀ A B : Set X, G.IsSeparation A B → Set.range C' ⊆ B →
            (A ∩ B).encard ≤ 3 → (A \ B).Nonempty → False := by
          intro A B hsep hCB hcard3 hne
          exact hsep3 ⟨A, B, hsep, hCB, hcard3, hne⟩
        -- Case 4a: All vertices lie on `C'`.
        by_cases hall : ∀ x : X, x ∈ Set.range C'
        · exact Or.inr (flatDecomp_of_eq_range_no_chord G hk hC' hall hnochord)
        -- Case 4b: Some vertex lies outside `C'`; by `hno3`, some edge joins `C'` to `(range C')ᶜ`.
        push Not at hall
        obtain ⟨y₀, hy₀⟩ := hall
        have hedge : ∃ (i₀ : Fin k) (y : X), y ∉ Set.range C' ∧ G.Adj (C' i₀) y := by
          by_contra hno_edge
          push Not at hno_edge
          let A : Set X := (Set.range C')ᶜ
          let B : Set X := Set.range C'
          have hsep : G.IsSeparation A B := by
            refine ⟨Set.compl_union_self _, fun a ha b hb hab ↦ ?_⟩
            obtain ⟨i, rfl⟩ := hb.1
            exact hno_edge i a ha.1 hab.symm
          have hcard0 : (A ∩ B).encard ≤ 3 := by
            have hempty : A ∩ B = ∅ := Set.compl_inter_self _
            rw [hempty, Set.encard_empty]; exact zero_le
          exact hno3 A B hsep le_rfl hcard0 ⟨y₀, hy₀, hy₀⟩
        obtain ⟨i₀, y, hy, hxy⟩ := hedge
        let Gdel : SimpleGraph X := delEdgeGraph G (C' i₀) y
        have hltE : (Finset.univ.filter (fun p : X × X ↦ Gdel.Adj p.1 p.2)).card < E := by
          rw [← hcardE]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun p hp ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩, fun heq ↦ ?_⟩
          have hmem : (C' i₀, y) ∈ Finset.univ.filter (fun p : X × X ↦ Gdel.Adj p.1 p.2) := by
            rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
          exact (Finset.mem_filter.mp hmem).2.2 (Or.inl ⟨rfl, rfl⟩)
        have hC'del : ∀ i : Fin k, Gdel.Adj (C' i) (C' (finRotate k i)) := fun i ↦
          ⟨hC'adj i, fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ hy ⟨_, h2⟩) (fun ⟨h1, _⟩ ↦ hy ⟨_, h1⟩)⟩
        rcases ihE _ hltE Gdel rfl hk C' hC' hC'del with hcross_del | hfd
        · -- Lift cross from `Gdel ≤ G` to `G`.
          left
          obtain ⟨a, b, c, d, hord, p, q, hdisj⟩ := hcross_del
          let fG : Gdel →g G := ⟨id, fun h ↦ h.1⟩
          refine ⟨a, b, c, d, hord, p.map fG, q.map fG, fun z hzp hzq ↦ ?_⟩
          rw [Walk.support_map, List.mem_map] at hzp hzq
          obtain ⟨x₁, hx₁, rfl⟩ := hzp
          obtain ⟨x₂, hx₂, heq⟩ := hzq
          change x₂ = x₁ at heq
          exact hdisj hx₁ (heq ▸ hx₂)
        · -- Reattach `(C' i₀, y)` via Case 4A (`y ∈ fd₀.U`) or Case 4B-2 (`y ∉ fd₀.U`).
          obtain ⟨fd₀⟩ := hfd
          by_cases hyU : y ∈ fd₀.U
          · exact exists_cross_or_flatDecomp_of_inU hk4 hC' hC'adj hnochord hno2 hno3
              i₀ hy hxy fd₀ hyU
          · exact exists_cross_or_flatDecomp_of_flap hk4 hC' hC'adj hnochord hno2 hno3
              i₀ hy hxy fd₀ hyU ihV
  rcases nonempty_fintype W with ⟨_⟩
  exact hmain (Fintype.card W) W rfl _ F rfl hm C hC hCadj

/-- **Subset-Restricted Planarity from a Flat Decomposition**: If `fd : FlatDecomp F C`
intersects a subset `S_H ⊆ W` in at most one vertex per flap, then the induced subgraph
`F.induce S_H` is Wagner-planar. -/
theorem isWagnerPlanar_induce_of_flatDecomp_subsingleton_inter {W : Type u}
    {F : SimpleGraph W} {m : ℕ} {C : Fin m → W}
    (fd : FlatDecomp F C) {S_H : Set W}
    (hsub : ∀ j : Fin fd.r, (fd.flap j ∩ S_H).Subsingleton) :
    (F.induce S_H).IsWagnerPlanar := by
  classical
  let S : ℕ → Set W := fun t ↦
    fd.U ∪ {w | ∃ j : Fin fd.r, j.1 < t ∧ w ∈ fd.flap j ∩ S_H}
  have hstep : ∀ t : ℕ, t ≤ fd.r →
      ∃ (M_t : Q4CMap (S t)) (ι_t : Fin fd.M.n ↪ Fin M_t.n),
        (∀ d, (M_t.vtx (ι_t d)).1 = (fd.M.vtx d).1) ∧
        (∀ u v : S t, F.Adj u.1 v.1 → M_t.toSimpleGraph.Adj u v) ∧
        (∀ j : Fin fd.r, t ≤ j.1 → ∀ d, fd.M.facePerm.SameCycle (fd.fdart j) d →
          M_t.facePerm (ι_t d) = ι_t (fd.M.facePerm d)) ∧
        (∀ j : Fin fd.r, t ≤ j.1 → ∀ d₁ d₂, fd.M.facePerm.SameCycle (fd.fdart j) d₁ →
          (M_t.facePerm.SameCycle (ι_t d₁) (ι_t d₂) ↔ fd.M.facePerm.SameCycle d₁ d₂)) := by
    intro t
    induction t with
    | zero =>
      intro _
      let e₀ : fd.U ≃ S 0 :=
        { toFun := fun u ↦ ⟨u.1, Or.inl u.2⟩
          invFun := fun u ↦ ⟨u.1, by
            rcases u.2 with h | ⟨j, hj, _⟩
            · exact h
            · omega⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      refine ⟨fd.M.relabel e₀, Function.Embedding.refl _, fun _ ↦ rfl, ?_,
        fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ Iff.rfl⟩
      intro u v huv
      obtain ⟨hne, d, h1, h2⟩ := fd.hle (e₀.symm u) (e₀.symm v) huv
      refine ⟨fun h ↦ hne (congrArg e₀.symm h), d, ?_, ?_⟩
      · change e₀ (fd.M.vtx d) = u; rw [h1, e₀.apply_symm_apply]
      · change e₀ (fd.M.vtx (fd.M.α d)) = v; rw [h2, e₀.apply_symm_apply]
    | succ t ih =>
      intro ht
      obtain ⟨M_t, ι_t, hv_t, hadj_t, hf_t, hsc_t⟩ := ih (Nat.le_of_succ_le ht)
      let j₀ : Fin fd.r := ⟨t, ht⟩
      have hSt_sub : S t ⊆ S (t + 1) := by
        rintro w (hU | ⟨j, hj, hw⟩)
        · exact Or.inl hU
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hw⟩
      by_cases hne : (fd.flap j₀ ∩ S_H).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        have hfl_eq : ∀ w ∈ fd.flap j₀ ∩ S_H, w = p₀ := fun w hw ↦ hsub j₀ hw hp₀
        have hp_not_St : p₀ ∉ S t := by
          rintro (hU | ⟨j, hj, hw⟩)
          · exact fd.hflap_sub j₀ hp₀.1 hU
          · have hjne : j₀ ≠ j := fun h ↦ by
              have hval : t = j.1 := congrArg Fin.val h; omega
            exact Set.disjoint_left.mp (fd.hflap_disj hjne) hp₀.1 hw.1
        have hp_in_Sn : p₀ ∈ S (t + 1) := Or.inr ⟨j₀, Nat.lt_succ_self t, hp₀⟩
        have hSn_cases : ∀ w ∈ S (t + 1), w = p₀ ∨ w ∈ S t := by
          rintro w (hU | ⟨j, hj, hw⟩)
          · exact Or.inr (Or.inl hU)
          · by_cases hlt : j.1 < t
            · exact Or.inr (Or.inr ⟨j, hlt, hw⟩)
            · have heq : j = j₀ := Fin.ext (show j.1 = t by omega)
              exact Or.inl (hfl_eq w (heq ▸ hw))
        obtain ⟨M_opt, ι_opt, hv_opt, hadj_opt, hstar_opt, hf_opt, hsc_opt⟩ :=
          M_t.exists_addStarInFace (ι_t (fd.fdart j₀))
        let e_opt : Option (S t) ≃ S (t + 1) :=
          { toFun := fun o ↦ match o with
              | none => ⟨p₀, hp_in_Sn⟩
              | some x => ⟨x.1, hSt_sub x.2⟩
            invFun := fun y ↦
              if h : y.1 = p₀ then none
              else some ⟨y.1, (hSn_cases y.1 y.2).resolve_left h⟩
            left_inv := fun o ↦ by
              cases o with
              | none => simp
              | some x =>
                have hne' : x.1 ≠ p₀ := fun h ↦ hp_not_St (h ▸ x.2)
                simp [hne']
            right_inv := fun y ↦ by
              by_cases h : y.1 = p₀
              · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
              · simp only [h, ↓reduceDIte] }
        let M_n : Q4CMap (S (t + 1)) := M_opt.relabel e_opt
        let ι_n : Fin fd.M.n ↪ Fin M_n.n := ι_t.trans ι_opt
        refine ⟨M_n, ι_n, ?_, ?_, ?_, ?_⟩
        · intro d
          change (e_opt (M_opt.vtx (ι_opt (ι_t d)))).1 = (fd.M.vtx d).1
          rw [hv_opt]; exact hv_t d
        · intro u v huv
          have hstep_rel : ∀ a b : Option (S t), M_opt.toSimpleGraph.Adj a b →
              M_n.toSimpleGraph.Adj (e_opt a) (e_opt b) := fun a b ⟨hne', d, h1, h2⟩ ↦
            ⟨fun h ↦ hne' (e_opt.injective h), d, congrArg e_opt h1, congrArg e_opt h2⟩
          have hstar_v : ∀ w : S (t + 1), F.Adj p₀ w.1 →
              M_n.toSimpleGraph.Adj ⟨p₀, hp_in_Sn⟩ w := by
            intro w hw
            rcases fd.hflap_adj j₀ p₀ w.1 hp₀.1 hw with hwf | ⟨z, hz, hwz⟩
            · exfalso
              rcases hSn_cases w.1 w.2 with hw_eq | hwSt
              · exact F.ne_of_adj hw hw_eq.symm
              · rcases hwSt with hwU | ⟨j, hj, hwj⟩
                · exact fd.hflap_sub j₀ hwf hwU
                · have hjne : j₀ ≠ j := fun h ↦ by
                    have hval : t = j.1 := congrArg Fin.val h; omega
                  exact Set.disjoint_left.mp (fd.hflap_disj hjne) hwf hwj.1
            · obtain ⟨d, hsc_d, hdv⟩ := fd.hΩ_sub j₀ hz
              have hzSt : z.1 ∈ S t := Or.inl z.2
              have hv_face : (⟨z.1, hzSt⟩ : S t) ∈ M_t.faceVerts (ι_t (fd.fdart j₀)) := by
                refine ⟨ι_t d,
                  (hsc_t j₀ le_rfl (fd.fdart j₀) d (Perm.SameCycle.refl _ _)).mpr hsc_d,
                  Subtype.ext ?_⟩
                rw [hv_t, hdv]
              have h1 := hstep_rel none (some ⟨z.1, hzSt⟩) (hstar_opt ⟨z.1, hzSt⟩ hv_face)
              have hw_eq : e_opt (some ⟨z.1, hzSt⟩) = w := Subtype.ext hwz.symm
              rwa [hw_eq] at h1
          by_cases hu : u.1 = p₀
          · have hu_eq : u = ⟨p₀, hp_in_Sn⟩ := Subtype.ext hu
            rw [hu_eq]
            exact hstar_v v (hu ▸ huv)
          · by_cases hv : v.1 = p₀
            · have hv_eq : v = ⟨p₀, hp_in_Sn⟩ := Subtype.ext hv
              rw [hv_eq]
              exact (hstar_v u (hv ▸ huv.symm)).symm
            · have huSt : u.1 ∈ S t := (hSn_cases u.1 u.2).resolve_left hu
              have hvSt : v.1 ∈ S t := (hSn_cases v.1 v.2).resolve_left hv
              have h1 := hstep_rel (some ⟨u.1, huSt⟩) (some ⟨v.1, hvSt⟩)
                (hadj_opt _ _ (hadj_t ⟨u.1, huSt⟩ ⟨v.1, hvSt⟩ huv))
              have hu_eq : e_opt (some ⟨u.1, huSt⟩) = u := Subtype.ext rfl
              have hv_eq : e_opt (some ⟨v.1, hvSt⟩) = v := Subtype.ext rfl
              rwa [hu_eq, hv_eq] at h1
        · intro j hj d hsc_d
          have hne' : j₀ ≠ j := fun h ↦ by
            have hval : t = j.1 := congrArg Fin.val h; omega
          have hnot_sc : ¬ M_t.facePerm.SameCycle (ι_t (fd.fdart j₀)) (ι_t d) := by
            rw [hsc_t j₀ le_rfl (fd.fdart j₀) d (Perm.SameCycle.refl _ _)]
            intro h
            exact fd.hfdart_disj hne' (h.trans hsc_d.symm)
          change M_opt.facePerm (ι_opt (ι_t d)) = ι_opt (ι_t (fd.M.facePerm d))
          rw [hf_opt (ι_t d) hnot_sc, hf_t j (by omega) d hsc_d]
        · intro j hj d₁ d₂ hsc_d₁
          have hne' : j₀ ≠ j := fun h ↦ by
            have hval : t = j.1 := congrArg Fin.val h; omega
          have hnot_sc : ¬ M_t.facePerm.SameCycle (ι_t (fd.fdart j₀)) (ι_t d₁) := by
            rw [hsc_t j₀ le_rfl (fd.fdart j₀) d₁ (Perm.SameCycle.refl _ _)]
            intro h
            exact fd.hfdart_disj hne' (h.trans hsc_d₁.symm)
          change M_opt.facePerm.SameCycle (ι_opt (ι_t d₁)) (ι_opt (ι_t d₂)) ↔ _
          rw [hsc_opt (ι_t d₁) (ι_t d₂) hnot_sc, hsc_t j (by omega) d₁ d₂ hsc_d₁]
      · -- Empty intersection `fd.flap j₀ ∩ S_H = ∅`: `S (t + 1) = S t`.
        have hSn_sub : S (t + 1) ⊆ S t := by
          rintro w (hU | ⟨j, hj, hw⟩)
          · exact Or.inl hU
          · by_cases hlt : j.1 < t
            · exact Or.inr ⟨j, hlt, hw⟩
            · have heq : j = j₀ := Fin.ext (show j.1 = t by omega)
              exact (hne ⟨w, heq ▸ hw⟩).elim
        let e_eq : S t ≃ S (t + 1) :=
          { toFun := fun x ↦ ⟨x.1, hSt_sub x.2⟩
            invFun := fun y ↦ ⟨y.1, hSn_sub y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        refine ⟨M_t.relabel e_eq, ι_t, fun d ↦ hv_t d, ?_,
          fun j hj d hsc ↦ hf_t j (by omega) d hsc,
          fun j hj d₁ d₂ hsc ↦ hsc_t j (by omega) d₁ d₂ hsc⟩
        intro u v huv
        obtain ⟨hne', d, h1, h2⟩ := hadj_t (e_eq.symm u) (e_eq.symm v) huv
        refine ⟨fun h ↦ hne' (congrArg e_eq.symm h), d, ?_, ?_⟩
        · change e_eq (M_t.vtx d) = u; rw [h1, e_eq.apply_symm_apply]
        · change e_eq (M_t.vtx (M_t.α d)) = v; rw [h2, e_eq.apply_symm_apply]
  obtain ⟨M_r, _, _, hadj_r, _, _⟩ := hstep fd.r le_rfl
  have hSH_sub : S_H ⊆ S fd.r := by
    intro w hw
    rcases fd.hcov w with hU | ⟨j, hj⟩
    · exact Or.inl hU
    · exact Or.inr ⟨j, j.2, hj, hw⟩
  let fEmb : (F.induce S_H) ↪g (F.induce (S fd.r)) :=
    { toFun := fun x ↦ ⟨x.1, hSH_sub x.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S fd.r → W) h)
      map_rel_iff' := Iff.rfl }
  have hminor : IsMinor (F.induce S_H) M_r.toSimpleGraph :=
    fEmb.isMinor.trans (IsMinor.of_le hadj_r)
  have hwp := M_r.isWagnerPlanar
  exact ⟨fun h5 ↦ hwp.1 (h5.trans hminor), fun h33 ↦ hwp.2 (h33.trans hminor)⟩

end SimpleGraph
