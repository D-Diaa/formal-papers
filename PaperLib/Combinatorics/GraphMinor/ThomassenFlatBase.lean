module

public import PaperLib.Combinatorics.GraphMinor.ThomassenMapCross
public import PaperLib.Combinatorics.GraphMinor.Contraction

/-!
# Flat Decompositions, Chord Insertion, Two-Connected Faces, and Face-Preserving Contraction

This module provides the core structural foundation for the flatness / two-paths theorem used in
Thomassen's quasi-4-connected dichotomy proof:

* `SimpleGraph.FlatDecomp`: a planar map `M` on `U ⊆ W` with outer face cycle `C`, together with
  pairwise disjoint flaps placed in distinct non-outer faces of `M`, each attaching to at most `3`
  vertices on its face boundary.
* `SimpleGraph.isWagnerPlanar_of_flatDecomp_of_relQuasiFourConnected`: if every `≤ 3`-separation
  separating a nonempty subset from `C` has subsingleton side, then `FlatDecomp F C` implies
  `F.IsWagnerPlanar`.
* `SimpleGraph.Q4CMap.exists_addChordInSameFace`: adding a chord between two distinct darts of
  the same face cycle, splitting that face while preserving all other faces verbatim.
* `SimpleGraph.Q4CMap.face_vtx_injective_of_twoConnected`: in a simple `2`-connected planar
  map, no vertex appears twice on the same face cycle.
* `SimpleGraph.Q4CMap.exists_contractEdge_facePerm`: edge contraction preserving `facePerm`
  via a dart bijection.
* Base cases `flatDecomp_of_three` (`m = 3`) and `flatDecomp_of_eq_range_no_chord`
  (`W = Set.range C` chordless).
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

variable {W : Type*}

/-! ### 1. Flat Decompositions and Planarity under Relative Quasi-4-Connectivity -/

/-- A **flat decomposition** of `(F, C)` consists of a sphere map `M` on `U ⊆ W` with outer face
cycle `C`, plus `r` pairwise disjoint flaps `flap j ⊆ Uᶜ` living in pairwise distinct non-outer
faces `fdart j` of `M`, each attaching only to `Ω j ⊆ M.faceVerts (fdart j)` of size `≤ 3`. -/
structure FlatDecomp (F : SimpleGraph W) {m : ℕ} (C : Fin m → W) where
  /-- Vertex set of the planar map base `M`. -/
  U : Set W
  hCU : ∀ i, C i ∈ U
  /-- Underlying sphere map on `U`. -/
  M : Q4CMap U
  /-- Outer face cycle of `M` tracing `C`. -/
  fc : M.FaceCycle (fun i ↦ ⟨C i, hCU i⟩)
  hle : ∀ u v : U, F.Adj u.1 v.1 → M.toSimpleGraph.Adj u v
  /-- Number of flaps attached to non-outer faces of `M`. -/
  r : ℕ
  /-- Vertex sets of the `r` pairwise disjoint flaps. -/
  flap : Fin r → Set W
  /-- Non-outer face representative dart for each flap. -/
  fdart : Fin r → Fin M.n
  /-- Attachment set of each flap inside `U`. -/
  Ω : Fin r → Set U
  hflap_sub : ∀ j, flap j ⊆ Uᶜ
  hflap_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (flap j₁) (flap j₂))
  hcov : ∀ w, w ∈ U ∨ ∃ j, w ∈ flap j
  hfdart_not_out : ∀ j (hm : 0 < m), ¬ M.facePerm.SameCycle (fc.dart ⟨0, hm⟩) (fdart j)
  hfdart_disj : Pairwise (fun j₁ j₂ ↦ ¬ M.facePerm.SameCycle (fdart j₁) (fdart j₂))
  hΩ_card : ∀ j, (Ω j).encard ≤ 3
  hΩ_sub : ∀ j, Ω j ⊆ M.faceVerts (fdart j)
  hflap_adj : ∀ j v w, v ∈ flap j → F.Adj v w → w ∈ flap j ∨ ∃ u ∈ Ω j, w = u.1

/-- Prune empty flaps from a `FlatDecomp`, keeping every surviving flap nonempty. -/
theorem FlatDecomp.exists_pruned {F : SimpleGraph W} {m : ℕ} {C : Fin m → W}
    (fd : FlatDecomp F C) :
    ∃ fd' : FlatDecomp F C, fd'.U = fd.U ∧ ∀ j, (fd'.flap j).Nonempty := by
  classical
  let T := {j : Fin fd.r // (fd.flap j).Nonempty}
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  refine ⟨{
    U := fd.U
    hCU := fd.hCU
    M := fd.M
    fc := fd.fc
    hle := fd.hle
    r := Fintype.card T
    flap := fun k ↦ fd.flap (e.symm k).1
    fdart := fun k ↦ fd.fdart (e.symm k).1
    Ω := fun k ↦ fd.Ω (e.symm k).1
    hflap_sub := fun k ↦ fd.hflap_sub (e.symm k).1
    hflap_disj := fun k₁ k₂ hne ↦
      fd.hflap_disj (fun h ↦ hne (e.symm.injective (Subtype.ext h)))
    hcov := fun w ↦ by
      rcases fd.hcov w with hw | ⟨j, hj⟩
      · exact Or.inl hw
      · refine Or.inr ⟨e ⟨j, ⟨w, hj⟩⟩, ?_⟩
        simpa using hj
    hfdart_not_out := fun k hm ↦ fd.hfdart_not_out (e.symm k).1 hm
    hfdart_disj := fun k₁ k₂ hne ↦
      fd.hfdart_disj (fun h ↦ hne (e.symm.injective (Subtype.ext h)))
    hΩ_card := fun k ↦ fd.hΩ_card (e.symm k).1
    hΩ_sub := fun k ↦ fd.hΩ_sub (e.symm k).1
    hflap_adj := fun k v w hv hvw ↦ fd.hflap_adj (e.symm k).1 v w hv hvw
  }, rfl, fun k ↦ (e.symm k).2⟩

/-- Transport a `FlatDecomp` across a vertex bijection. -/
def FlatDecomp.relabel {W' : Type*} {F : SimpleGraph W} {F' : SimpleGraph W'}
    {m : ℕ} {C : Fin m → W} (e : W ≃ W')
    (hadj : ∀ u v, F'.Adj (e u) (e v) → F.Adj u v)
    (fd : FlatDecomp F C) : FlatDecomp F' (e ∘ C) :=
  let U' : Set W' := e '' fd.U
  let eU : fd.U ≃ U' :=
    { toFun := fun u ↦ ⟨e u.1, ⟨u.1, u.2, rfl⟩⟩
      invFun := fun u' ↦ ⟨e.symm u'.1, by
        rcases u'.2 with ⟨w, hw, hw'⟩; rw [← hw', e.symm_apply_apply]; exact hw⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun u' ↦ Subtype.ext (e.apply_symm_apply u'.1) }
  let M' : Q4CMap U' := fd.M.relabel eU
  { U := U'
    hCU := fun i ↦ ⟨C i, fd.hCU i, rfl⟩
    M := M'
    fc :=
      { dart := fd.fc.dart
        hstep := fd.fc.hstep
        hvtx := fun i ↦ Subtype.ext (congrArg e (congrArg Subtype.val (fd.fc.hvtx i)))
        hinj := fd.fc.hinj }
    hle := fun u v huv ↦ by
      have huv' : F.Adj (eU.symm u).1 (eU.symm v).1 := by
        apply hadj
        have h1 : e (eU.symm u).1 = u.1 := e.apply_symm_apply u.1
        have h2 : e (eU.symm v).1 = v.1 := e.apply_symm_apply v.1
        rwa [h1, h2]
      obtain ⟨hne, d, h1, h2⟩ := fd.hle (eU.symm u) (eU.symm v) huv'
      refine ⟨fun h ↦ hne (congrArg eU.symm h), d, ?_, ?_⟩
      · change eU (fd.M.vtx d) = u; rw [h1, eU.apply_symm_apply]
      · change eU (fd.M.vtx (fd.M.α d)) = v; rw [h2, eU.apply_symm_apply]
    r := fd.r
    flap := fun j ↦ e '' fd.flap j
    fdart := fd.fdart
    Ω := fun j ↦ eU '' fd.Ω j
    hflap_sub := fun j ↦ by
      rintro w' ⟨w, hw, rfl⟩ ⟨u, hu, heq⟩
      exact fd.hflap_sub j hw (e.injective heq ▸ hu)
    hflap_disj := fun j₁ j₂ hne ↦
      Set.disjoint_image_of_injective e.injective (fd.hflap_disj hne)
    hcov := fun w' ↦ by
      rcases fd.hcov (e.symm w') with hu | ⟨j, hj⟩
      · left; exact ⟨e.symm w', hu, e.apply_symm_apply w'⟩
      · right; exact ⟨j, e.symm w', hj, e.apply_symm_apply w'⟩
    hfdart_not_out := fd.hfdart_not_out
    hfdart_disj := fd.hfdart_disj
    hΩ_card := fun j ↦ by
      rw [eU.injective.encard_image]
      exact fd.hΩ_card j
    hΩ_sub := fun j ↦ by
      rintro u' ⟨u, hu, rfl⟩
      obtain ⟨d, hsc, hdv⟩ := fd.hΩ_sub j hu
      exact ⟨d, hsc, congrArg eU hdv⟩
    hflap_adj := fun j v' w' hv' hvw' ↦ by
      rcases hv' with ⟨v, hv, rfl⟩
      have hvw : F.Adj v (e.symm w') := hadj v (e.symm w') (by simpa using hvw')
      rcases fd.hflap_adj j v (e.symm w') hv hvw with hw | ⟨u, hu, heq⟩
      · left; exact ⟨e.symm w', hw, e.apply_symm_apply w'⟩
      · right; refine ⟨eU u, ⟨u, hu, rfl⟩, ?_⟩
        change w' = e u.1
        rw [← heq, e.apply_symm_apply] }

/-- Under relative quasi-4-connectivity across `C`, any `FlatDecomp F C` yields `F.IsWagnerPlanar`
by inserting each singleton flap into its dedicated face via `exists_addStarInFace`. -/
theorem isWagnerPlanar_of_flatDecomp_of_relQuasiFourConnected {F : SimpleGraph W}
    {m : ℕ} {C : Fin m → W}
    (hrel : ∀ ⦃A B : Set W⦄, F.IsSeparation A B → Set.range C ⊆ B → (A ∩ B).encard ≤ 3 →
      (A \ B).Subsingleton)
    (fd₀ : FlatDecomp F C) : F.IsWagnerPlanar := by
  classical
  obtain ⟨fd, _, hne_flap⟩ := fd₀.exists_pruned
  have hsub_flap : ∀ j : Fin fd.r, (fd.flap j).Subsingleton := by
    intro j
    let A : Set W := fd.flap j ∪ Subtype.val '' fd.Ω j
    let B : Set W := (fd.flap j)ᶜ
    have hsep : F.IsSeparation A B := by
      refine ⟨?_, ?_⟩
      · ext w; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true, A, B]
        tauto
      · intro u hu v hv huv
        have hu_f : u ∈ fd.flap j := by
          rcases hu.1 with h | h
          · exact h
          · exact (hu.2 (fun hmem ↦ by
              rcases h with ⟨z, _, rfl⟩
              exact fd.hflap_sub j hmem z.2)).elim
        have hv_nf : v ∉ fd.flap j := hv.1
        rcases fd.hflap_adj j u v hu_f huv with hvf | ⟨z, hz, rfl⟩
        · exact hv_nf hvf
        · exact hv.2 (Or.inr ⟨z, hz, rfl⟩)
    have hCB : Set.range C ⊆ B := by
      rintro w ⟨i, rfl⟩ hmem
      exact fd.hflap_sub j hmem (fd.hCU i)
    have hinter : A ∩ B = Subtype.val '' fd.Ω j := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, A, B]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact (h2 h1).elim
        · exact h1
      · rintro ⟨u, hu, rfl⟩
        refine ⟨Or.inr ⟨u, hu, rfl⟩, fun hmem ↦ fd.hflap_sub j hmem u.2⟩
    have hcard : (A ∩ B).encard ≤ 3 := by
      rw [hinter, Subtype.val_injective.encard_image]
      exact fd.hΩ_card j
    have hdiff : A \ B = fd.flap j := by
      ext w
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, not_not, A, B]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩
    rw [← hdiff]
    exact hrel hsep hCB hcard
  let p : Fin fd.r → W := fun j ↦ Classical.choose (hne_flap j)
  have hp_mem : ∀ j, p j ∈ fd.flap j := fun j ↦ Classical.choose_spec (hne_flap j)
  have hflap_eq : ∀ j, fd.flap j = {p j} := fun j ↦ by
    ext w
    exact ⟨fun hw ↦ hsub_flap j hw (hp_mem j), fun hw ↦ hw ▸ hp_mem j⟩
  let S : ℕ → Set W := fun t ↦ fd.U ∪ {w | ∃ j : Fin fd.r, j.1 < t ∧ w = p j}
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
      have hp_not_St : p j₀ ∉ S t := by
        rintro (hU | ⟨j, hj, heq⟩)
        · exact fd.hflap_sub j₀ (hp_mem j₀) hU
        · have hjne : j₀ ≠ j := fun h ↦ by
            have hval : t = j.1 := congrArg Fin.val h
            omega
          exact Set.disjoint_left.mp (fd.hflap_disj hjne) (hp_mem j₀) (heq ▸ hp_mem j)
      have hp_in_Sn : p j₀ ∈ S (t + 1) := Or.inr ⟨j₀, Nat.lt_succ_self t, rfl⟩
      have hSt_sub : S t ⊆ S (t + 1) := by
        rintro w (hU | ⟨j, hj, rfl⟩)
        · exact Or.inl hU
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      have hSn_cases : ∀ w ∈ S (t + 1), w = p j₀ ∨ w ∈ S t := by
        rintro w (hU | ⟨j, hj, rfl⟩)
        · exact Or.inr (Or.inl hU)
        · by_cases hlt : j.1 < t
          · exact Or.inr (Or.inr ⟨j, hlt, rfl⟩)
          · have heq : j = j₀ := Fin.ext (show j.1 = t by omega)
            exact Or.inl (congrArg p heq)
      obtain ⟨M_opt, ι_opt, hv_opt, hadj_opt, hstar_opt, hf_opt, hsc_opt⟩ :=
        M_t.exists_addStarInFace (ι_t (fd.fdart j₀))
      let e_opt : Option (S t) ≃ S (t + 1) :=
        { toFun := fun o ↦ match o with
            | none => ⟨p j₀, hp_in_Sn⟩
            | some x => ⟨x.1, hSt_sub x.2⟩
          invFun := fun y ↦
            if h : y.1 = p j₀ then none
            else some ⟨y.1, (hSn_cases y.1 y.2).resolve_left h⟩
          left_inv := fun o ↦ by
            cases o with
            | none => simp
            | some x =>
              have hne : x.1 ≠ p j₀ := fun h ↦ hp_not_St (h ▸ x.2)
              simp [hne]
          right_inv := fun y ↦ by
            by_cases h : y.1 = p j₀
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
            M_n.toSimpleGraph.Adj (e_opt a) (e_opt b) := fun a b ⟨hne, d, h1, h2⟩ ↦
          ⟨fun h ↦ hne (e_opt.injective h), d, congrArg e_opt h1, congrArg e_opt h2⟩
        have hstar_v : ∀ w : S (t + 1), F.Adj (p j₀) w.1 →
            M_n.toSimpleGraph.Adj ⟨p j₀, hp_in_Sn⟩ w := by
          intro w hw
          rcases fd.hflap_adj j₀ (p j₀) w.1 (hp_mem j₀) hw with hwf | ⟨z, hz, hwz⟩
          · rw [hflap_eq] at hwf
            exact (F.ne_of_adj hw hwf.symm).elim
          · obtain ⟨d, hsc_d, hdv⟩ := fd.hΩ_sub j₀ hz
            have hzSt : z.1 ∈ S t := Or.inl z.2
            have hv_face : (⟨z.1, hzSt⟩ : S t) ∈ M_t.faceVerts (ι_t (fd.fdart j₀)) := by
              refine ⟨ι_t d, (hsc_t j₀ le_rfl (fd.fdart j₀) d (Perm.SameCycle.refl _ _)).mpr hsc_d,
                Subtype.ext ?_⟩
              rw [hv_t, hdv]
            have h1 := hstep_rel none (some ⟨z.1, hzSt⟩) (hstar_opt ⟨z.1, hzSt⟩ hv_face)
            have hw_eq : e_opt (some ⟨z.1, hzSt⟩) = w := Subtype.ext hwz.symm
            rwa [hw_eq] at h1
        by_cases hu : u.1 = p j₀
        · have hu_eq : u = ⟨p j₀, hp_in_Sn⟩ := Subtype.ext hu
          rw [hu_eq]
          exact hstar_v v (hu ▸ huv)
        · by_cases hv : v.1 = p j₀
          · have hv_eq : v = ⟨p j₀, hp_in_Sn⟩ := Subtype.ext hv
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
        have hne : j₀ ≠ j := fun h ↦ by
          have hval : t = j.1 := congrArg Fin.val h; omega
        have hnot_sc : ¬ M_t.facePerm.SameCycle (ι_t (fd.fdart j₀)) (ι_t d) := by
          rw [hsc_t j₀ le_rfl (fd.fdart j₀) d (Perm.SameCycle.refl _ _)]
          intro h
          exact fd.hfdart_disj hne (h.trans hsc_d.symm)
        change M_opt.facePerm (ι_opt (ι_t d)) = ι_opt (ι_t (fd.M.facePerm d))
        rw [hf_opt (ι_t d) hnot_sc, hf_t j (by omega) d hsc_d]
      · intro j hj d₁ d₂ hsc_d₁
        have hne : j₀ ≠ j := fun h ↦ by
          have hval : t = j.1 := congrArg Fin.val h; omega
        have hnot_sc : ¬ M_t.facePerm.SameCycle (ι_t (fd.fdart j₀)) (ι_t d₁) := by
          rw [hsc_t j₀ le_rfl (fd.fdart j₀) d₁ (Perm.SameCycle.refl _ _)]
          intro h
          exact fd.hfdart_disj hne (h.trans hsc_d₁.symm)
        change M_opt.facePerm.SameCycle (ι_opt (ι_t d₁)) (ι_opt (ι_t d₂)) ↔ _
        rw [hsc_opt (ι_t d₁) (ι_t d₂) hnot_sc, hsc_t j (by omega) d₁ d₂ hsc_d₁]
  obtain ⟨M_r, _, _, hadj_r, _, _⟩ := hstep fd.r le_rfl
  have hSr_mem : ∀ w : W, w ∈ S fd.r := by
    intro w
    rcases fd.hcov w with hU | ⟨j, hj⟩
    · exact Or.inl hU
    · rw [hflap_eq] at hj
      exact Or.inr ⟨j, j.2, hj⟩
  let e_fin : S fd.r ≃ W :=
    { toFun := Subtype.val
      invFun := fun w ↦ ⟨w, hSr_mem w⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let M_fin : Q4CMap W := M_r.relabel e_fin
  have hle_fin : F ≤ M_fin.toSimpleGraph := by
    intro u v huv
    obtain ⟨hne, d, h1, h2⟩ := hadj_r ⟨u, hSr_mem u⟩ ⟨v, hSr_mem v⟩ huv
    refine ⟨fun h ↦ hne (Subtype.ext h), d, ?_, ?_⟩
    · exact congrArg Subtype.val h1
    · exact congrArg Subtype.val h2
  have hwp := M_fin.isWagnerPlanar
  exact ⟨fun h5 ↦ hwp.1 (h5.trans (IsMinor.of_le hle_fin)),
         fun h33 ↦ hwp.2 (h33.trans (IsMinor.of_le hle_fin))⟩

namespace Q4CMap

/-! ### 2. Adding a Chord in a Face (`exists_addChordInSameFace`) -/

/-- Add a chord `{p_new, q_new}` between two distinct darts `q ≠ y` on the same face cycle of `M`.
Splits the face of `q` into two distinct faces (one containing `q_new` and `ι q`, the other
containing `p_new` and `ι y`) while preserving every other face cycle verbatim. -/
theorem exists_addChordInSameFace (M : Q4CMap W) (q y : Fin M.n)
    (hqy : q ≠ y) (hsc : M.facePerm.SameCycle q y) :
    ∃ (M' : Q4CMap W) (ι : Fin M.n ↪ Fin M'.n) (p_new q_new : Fin M'.n),
      p_new ∉ Set.range ι ∧ q_new ∉ Set.range ι ∧ p_new ≠ q_new ∧
      (∀ d', d' = p_new ∨ d' = q_new ∨ d' ∈ Set.range ι) ∧
      (∀ d, M'.vtx (ι d) = M.vtx d) ∧ M'.vtx p_new = M.vtx q ∧ M'.vtx q_new = M.vtx y ∧
      M'.α p_new = q_new ∧ M'.α q_new = p_new ∧ (∀ d, M'.α (ι d) = ι (M.α d)) ∧
      M'.ρ (ι q) = p_new ∧ M'.ρ p_new = ι (M.ρ q) ∧
      M'.ρ (ι y) = q_new ∧ M'.ρ q_new = ι (M.ρ y) ∧
      (∀ d, d ≠ q → d ≠ y → M'.ρ (ι d) = ι (M.ρ d)) ∧
      M.toSimpleGraph ≤ M'.toSimpleGraph ∧
      (M.vtx q ≠ M.vtx y → M'.toSimpleGraph.Adj (M.vtx q) (M.vtx y)) ∧
      M'.facePerm (ι q) = q_new ∧ M'.facePerm q_new = ι (M.facePerm y) ∧
      M'.facePerm (ι y) = p_new ∧ M'.facePerm p_new = ι (M.facePerm q) ∧
      (∀ d, d ≠ q → d ≠ y → M'.facePerm (ι d) = ι (M.facePerm d)) ∧
      ¬ M'.facePerm.SameCycle p_new q_new ∧
      (∀ d, ¬ M.facePerm.SameCycle q d →
        ¬ M'.facePerm.SameCycle p_new (ι d) ∧ ¬ M'.facePerm.SameCycle q_new (ι d)) ∧
      (∀ d₁ d₂, ¬ M.facePerm.SameCycle q d₁ →
        (M'.facePerm.SameCycle (ι d₁) (ι d₂) ↔ M.facePerm.SameCycle d₁ d₂)) := by
  classical
  obtain ⟨M₁, ι₁, p₀, hp₀_out, hcov₁, hv₁, hvp₀, hαp₀, hα₁, hρ₁_q, hρ₁_p₀, hρ₁_ne,
    hf₁_q, hf₁_p₀, hf₁_ne⟩ := M.exists_insertDart q
  obtain ⟨M₂, ι₂, q_new, hqn_out, hcov₂, hv₂, hvqn, hαqn, hα₂, hρ₂_y, hρ₂_qn, hρ₂_ne,
    hf₂_y, hf₂_qn, hf₂_ne⟩ := M₁.exists_insertDart (ι₁ y)
  let ι : Fin M.n ↪ Fin M₂.n := ι₁.trans ι₂
  have hι : ∀ d, ι d = ι₂ (ι₁ d) := fun _ ↦ rfl
  let p_new : Fin M₂.n := ι₂ p₀
  have hp_out : p_new ∉ Set.range ι := fun ⟨d, hd⟩ ↦ hp₀_out ⟨d, ι₂.injective hd⟩
  have hqn_out' : q_new ∉ Set.range ι := fun ⟨d, hd⟩ ↦ hqn_out ⟨ι₁ d, hd⟩
  have hpqn : p_new ≠ q_new := fun h ↦ hqn_out ⟨p₀, h⟩
  have hι_ne_p : ∀ d, ι d ≠ p_new := fun d h ↦ hp_out ⟨d, h⟩
  have hι_ne_qn : ∀ d, ι d ≠ q_new := fun d h ↦ hqn_out' ⟨d, h⟩
  have hp₀_ne_y : p₀ ≠ ι₁ y := fun h ↦ hp₀_out ⟨y, h.symm⟩
  have hι₁_qy : ι₁ q ≠ ι₁ y := fun h ↦ hqy (ι₁.injective h)
  have hsc₁ : M₁.facePerm.SameCycle p₀ (ι₁ y) := by
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    have hstep : ∀ t : ℕ, (∀ s < t, (M.facePerm ^ s) q ≠ q ∨ s = 0) →
        t = 0 ∨ M₁.facePerm.SameCycle p₀ (ι₁ ((M.facePerm ^ t) q)) := by
      intro t
      induction t with
      | zero => intro _; exact Or.inl rfl
      | succ t iht =>
        intro havoid
        right
        cases t with
        | zero =>
          rw [pow_one]
          exact ⟨1, by rw [zpow_one]; exact hf₁_p₀⟩
        | succ t' =>
          have hprev : M₁.facePerm.SameCycle p₀ (ι₁ ((M.facePerm ^ (t' + 1)) q)) :=
            (iht (fun s hs ↦ havoid s (by omega))).resolve_left (by omega)
          have hne_q : (M.facePerm ^ (t' + 1)) q ≠ q :=
            (havoid (t' + 1) (by omega)).resolve_right (by omega)
          refine hprev.trans ⟨1, ?_⟩
          rw [zpow_one, hf₁_ne _ hne_q, ← Perm.mul_apply, ← pow_succ']
    have hex₁ : ∃ t, (M.facePerm ^ t) q = y := ⟨k, hk⟩
    let t_min := Nat.find hex₁
    have ht_eq : (M.facePerm ^ t_min) q = y := Nat.find_spec hex₁
    have ht_pos : 0 < t_min := by
      by_contra h0
      have h0' : t_min = 0 := by omega
      rw [h0', pow_zero, Perm.one_apply] at ht_eq
      exact hqy ht_eq
    have hav : ∀ s < t_min, (M.facePerm ^ s) q ≠ q ∨ s = 0 := by
      intro s hs
      by_cases hs0 : s = 0
      · exact Or.inr hs0
      · left
        intro hsq
        have hlt : t_min - s < t_min := by omega
        have hsub : (M.facePerm ^ (t_min - s)) q = y := by
          calc (M.facePerm ^ (t_min - s)) q
              = (M.facePerm ^ (t_min - s)) ((M.facePerm ^ s) q) := by rw [hsq]
            _ = (M.facePerm ^ (t_min - s + s)) q := by rw [← Perm.mul_apply, ← pow_add]
            _ = (M.facePerm ^ t_min) q := by congr 2; omega
            _ = y := ht_eq
        exact Nat.find_min hex₁ hlt hsub
    have hres := (hstep t_min hav).resolve_left (by omega)
    rwa [ht_eq] at hres
  have hsc₂ : M₂.facePerm.SameCycle p_new q_new := by
    obtain ⟨k, hk⟩ := hsc₁.exists_nat_pow_eq
    have hstep : ∀ t : ℕ, (∀ s < t, (M₁.facePerm ^ s) p₀ ≠ ι₁ y) →
        M₂.facePerm.SameCycle p_new (ι₂ ((M₁.facePerm ^ t) p₀)) := by
      intro t
      induction t with
      | zero => intro _; exact Perm.SameCycle.refl _ _
      | succ t iht =>
        intro havoid
        have hprev := iht (fun s hs ↦ havoid s (by omega))
        refine hprev.trans ⟨1, ?_⟩
        rw [zpow_one, hf₂_ne _ (havoid t (by omega)), ← Perm.mul_apply, ← pow_succ']
    have hex₂ : ∃ t, (M₁.facePerm ^ t) p₀ = ι₁ y := ⟨k, hk⟩
    let t_min := Nat.find hex₂
    have ht_eq : (M₁.facePerm ^ t_min) p₀ = ι₁ y := Nat.find_spec hex₂
    have h1 := hstep t_min (fun s hs h ↦ Nat.find_min hex₂ hs h)
    rw [ht_eq] at h1
    exact h1.trans ⟨1, by rw [zpow_one]; exact hf₂_y⟩
  have hαp₂ : M₂.α p_new = p_new := by rw [hα₂, hαp₀]
  let M' := M₂.addChord p_new q_new hpqn hαp₂ hαqn hsc₂
  let ι' : Fin M.n ↪ Fin M'.n := ι
  let p' : Fin M'.n := p_new
  let q' : Fin M'.n := q_new
  let f₂ : Perm (Fin M'.n) := M₂.facePerm
  have hf'_eq : M'.facePerm = Equiv.swap p' q' * f₂ := Equiv.ext fun d' ↦ by
    change (Equiv.swap p_new q_new * M₂.α * M₂.ρ) d' = (Equiv.swap p_new q_new * M₂.facePerm) d'
    rw [mul_assoc]; rfl
  have hf'_app : ∀ d' : Fin M'.n, M'.facePerm d' = Equiv.swap p' q' (M₂.facePerm d') := fun d' ↦ by
    rw [hf'_eq, Perm.mul_apply]; rfl
  have hfp_q : M'.facePerm (ι' q) = q' := by
    rw [hf'_app]; change Equiv.swap p_new q_new (M₂.facePerm (ι₂ (ι₁ q))) = q_new
    rw [hf₂_ne _ hι₁_qy, hf₁_q]; exact Equiv.swap_apply_left _ _
  have hfp_qn : M'.facePerm q' = ι' (M.facePerm y) := by
    rw [hf'_app]; change Equiv.swap p_new q_new (M₂.facePerm q_new) = ι (M.facePerm y)
    rw [hf₂_qn, hf₁_ne y hqy.symm]
    exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_qn _)
  have hfp_y : M'.facePerm (ι' y) = p' := by
    rw [hf'_app]; change Equiv.swap p_new q_new (M₂.facePerm (ι₂ (ι₁ y))) = p_new
    rw [hf₂_y]; exact Equiv.swap_apply_right _ _
  have hfp_p : M'.facePerm p' = ι' (M.facePerm q) := by
    rw [hf'_app]; change Equiv.swap p_new q_new (M₂.facePerm (ι₂ p₀)) = ι (M.facePerm q)
    rw [hf₂_ne p₀ hp₀_ne_y, hf₁_p₀]
    exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_qn _)
  have hfp_other : ∀ d, d ≠ q → d ≠ y → M'.facePerm (ι' d) = ι' (M.facePerm d) := by
    intro d hdq hdy
    have h1 : ι₁ d ≠ ι₁ y := fun h ↦ hdy (ι₁.injective h)
    rw [hf'_app]; change Equiv.swap p_new q_new (M₂.facePerm (ι₂ (ι₁ d))) = ι (M.facePerm d)
    rw [hf₂_ne _ h1, hf₁_ne d hdq]
    exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_qn _)
  have hnot_sc_pq : ¬ M'.facePerm.SameCycle p' q' := by
    intro hsc'
    have h1 : orbitCount M'.facePerm = orbitCount f₂ + 1 := by
      rw [hf'_eq]; exact orbitCount_swap_mul_of_sameCycle hpqn hsc₂
    have h2 : orbitCount (Equiv.swap p' q' * M'.facePerm) = orbitCount M'.facePerm + 1 :=
      orbitCount_swap_mul_of_sameCycle hpqn hsc'
    have h3 : Equiv.swap p' q' * M'.facePerm = f₂ := by
      rw [hf'_eq, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [h3] at h2
    omega
  have hpow_out : ∀ d, ¬ M.facePerm.SameCycle q d → ∀ t : ℤ,
      (M'.facePerm ^ t) (ι' d) = ι' ((M.facePerm ^ t) d) := by
    intro d hnd t
    induction t using Int.induction_on with
    | zero => rfl
    | succ t iht =>
      rw [add_comm (t : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply, iht]
      have hne_q : (M.facePerm ^ (t : ℤ)) d ≠ q := fun h ↦
        hnd (Perm.SameCycle.symm ⟨(t : ℤ), h⟩)
      have hne_y : (M.facePerm ^ (t : ℤ)) d ≠ y := fun h ↦
        hnd (hsc.trans (Perm.SameCycle.symm ⟨(t : ℤ), h⟩))
      exact hfp_other _ hne_q hne_y
    | pred t iht =>
      rw [show (-↑t - 1 : ℤ) = -1 + (-↑t) by ring, zpow_add, zpow_add, Perm.mul_apply,
        Perm.mul_apply, zpow_neg_one, zpow_neg_one, iht]
      apply M'.facePerm.injective
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      have hne_q : M.facePerm⁻¹ ((M.facePerm ^ (-↑t : ℤ)) d) ≠ q := fun h ↦
        hnd (Perm.SameCycle.symm ⟨-1 + (-↑t : ℤ), by rw [zpow_add, zpow_neg_one]; exact h⟩)
      have hne_y : M.facePerm⁻¹ ((M.facePerm ^ (-↑t : ℤ)) d) ≠ y := fun h ↦
        hnd (hsc.trans (Perm.SameCycle.symm
          ⟨-1 + (-↑t : ℤ), by rw [zpow_add, zpow_neg_one]; exact h⟩))
      rw [hfp_other _ hne_q hne_y, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  refine ⟨M', ι', p', q', hp_out, hqn_out', hpqn, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfp_q, hfp_qn, hfp_y, hfp_p, hfp_other, hnot_sc_pq, ?_, ?_⟩
  · intro d'
    rcases hcov₂ d' with h | ⟨d₁, h⟩
    · exact Or.inr (Or.inl h)
    · rcases hcov₁ d₁ with h₁ | ⟨d, h₁⟩
      · exact Or.inl (h.symm.trans (congrArg ι₂ h₁))
      · exact Or.inr (Or.inr ⟨d, (congrArg ι₂ h₁).trans h⟩)
  · intro d; change M₂.vtx (ι₂ (ι₁ d)) = M.vtx d; rw [hv₂, hv₁]
  · change M₂.vtx (ι₂ p₀) = M.vtx q; rw [hv₂, hvp₀]
  · change M₂.vtx q_new = M.vtx y; rw [hvqn, hv₁]
  · change (Equiv.swap p_new q_new * M₂.α) p_new = q_new
    rw [Perm.mul_apply, hαp₂, Equiv.swap_apply_left]
  · change (Equiv.swap p_new q_new * M₂.α) q_new = p_new
    rw [Perm.mul_apply, hαqn, Equiv.swap_apply_right]
  · intro d
    change (Equiv.swap p_new q_new * M₂.α) (ι d) = ι (M.α d)
    rw [Perm.mul_apply, hι, hα₂, hα₁]
    exact Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_qn _)
  · change M₂.ρ (ι₂ (ι₁ q)) = ι₂ p₀; rw [hρ₂_ne _ hι₁_qy, hρ₁_q]
  · change M₂.ρ (ι₂ p₀) = ι₂ (ι₁ (M.ρ q)); rw [hρ₂_ne _ hp₀_ne_y, hρ₁_p₀]
  · change M₂.ρ (ι₂ (ι₁ y)) = q_new; exact hρ₂_y
  · change M₂.ρ q_new = ι₂ (ι₁ (M.ρ y)); rw [hρ₂_qn, hρ₁_ne y hqy.symm]
  · intro d hdq hdy
    change M₂.ρ (ι₂ (ι₁ d)) = ι₂ (ι₁ (M.ρ d))
    rw [hρ₂_ne _ (fun h ↦ hdy (ι₁.injective h)), hρ₁_ne d hdq]
  · rintro u v ⟨hne, d, h1, h2⟩
    refine ⟨hne, ι' d, ?_, ?_⟩
    · change M₂.vtx (ι₂ (ι₁ d)) = u; rw [hv₂, hv₁, h1]
    · change M₂.vtx ((Equiv.swap p_new q_new * M₂.α) (ι d)) = v
      rw [Perm.mul_apply, hι, hα₂, hα₁, ← hι,
        Equiv.swap_apply_of_ne_of_ne (hι_ne_p _) (hι_ne_qn _), hι, hv₂, hv₁, h2]
  · intro hne
    refine ⟨hne, p', ?_, ?_⟩
    · change M₂.vtx (ι₂ p₀) = M.vtx q; rw [hv₂, hvp₀]
    · change M₂.vtx ((Equiv.swap p_new q_new * M₂.α) p_new) = M.vtx y
      rw [Perm.mul_apply, hαp₂, Equiv.swap_apply_left, hvqn, hv₁]
  · intro d hnd
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
    · have ht' : (M'.facePerm ^ (-t)) (ι' d) = p' := by
        rw [← ht, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
      rw [hpow_out d hnd (-t)] at ht'
      exact hι_ne_p _ ht'
    · have ht' : (M'.facePerm ^ (-t)) (ι' d) = q' := by
        rw [← ht, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
      rw [hpow_out d hnd (-t)] at ht'
      exact hι_ne_qn _ ht'
  · intro d₁ d₂ hnd₁
    constructor
    · rintro ⟨t, ht⟩
      rw [hpow_out d₁ hnd₁ t] at ht
      exact ⟨t, ι'.injective ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [hpow_out d₁ hnd₁ t, ht]⟩

/-! ### 3. Face Vertex Injectivity in 2-Connected Simple Maps -/

/-- In a simple `2`-connected `Q4CMap`, no vertex appears at two distinct darts of the same
face cycle. -/
theorem face_vtx_injective_of_twoConnected (M : Q4CMap W) (hsim : M.IsSimple)
    (h2conn : ∀ v : W, (M.toSimpleGraph.induce ({v}ᶜ : Set W)).Connected)
    {d₁ d₂ : Fin M.n} (hsc : M.facePerm.SameCycle d₁ d₂) (hv : M.vtx d₁ = M.vtx d₂) :
    d₁ = d₂ := by
  classical
  by_contra hne
  set v := M.vtx d₁
  obtain ⟨M', ι, e₁, e₂, he₁_out, he₂_out, he₁₂, _, hve₁, _, hαe₁, _, hα_ι,
    hv_p, hv_q, hv_other, _, _, _, _, _, _,
    _, hf_e₁, hf_q, _, hf_other⟩ := M.exists_splitVertex d₁ d₂ hne hv
  have hsc_e : M'.facePerm.SameCycle e₁ e₂ := by
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    have hex : ∃ t, (M.facePerm ^ t) d₁ = d₂ := ⟨k, hk⟩
    let t_min := Nat.find hex
    have ht_eq : (M.facePerm ^ t_min) d₁ = d₂ := Nat.find_spec hex
    have ht_pos : 0 < t_min := by
      by_contra h0
      have h0' : t_min = 0 := by omega
      rw [h0', pow_zero, Perm.one_apply] at ht_eq
      exact hne ht_eq
    have hstep : ∀ t : ℕ, 1 ≤ t → t ≤ t_min →
        (M'.facePerm ^ t) e₁ = ι ((M.facePerm ^ t) d₁) := by
      intro t ht1
      induction t with
      | zero => omega
      | succ t iht =>
        intro hle
        cases t with
        | zero =>
          rw [pow_one, pow_one]
          exact hf_e₁
        | succ t' =>
          have hprev := iht (by omega) (by omega)
          have hne_d₂ : (M.facePerm ^ (t' + 1)) d₁ ≠ d₂ :=
            Nat.find_min hex (by omega)
          have hne_d₁ : (M.facePerm ^ (t' + 1)) d₁ ≠ d₁ := by
            intro hsq
            have hlt : t_min - (t' + 1) < t_min := by omega
            have hsub : (M.facePerm ^ (t_min - (t' + 1))) d₁ = d₂ := by
              calc (M.facePerm ^ (t_min - (t' + 1))) d₁
                  = (M.facePerm ^ (t_min - (t' + 1))) ((M.facePerm ^ (t' + 1)) d₁) := by rw [hsq]
                _ = (M.facePerm ^ (t_min - (t' + 1) + (t' + 1))) d₁ := by
                      rw [← Perm.mul_apply, ← pow_add]
                _ = (M.facePerm ^ t_min) d₁ := by congr 2; omega
                _ = d₂ := ht_eq
            exact Nat.find_min hex hlt hsub
          rw [pow_succ', Perm.mul_apply, hprev, hf_other _ hne_d₁ hne_d₂]
          congr 1
          rw [← Perm.mul_apply, ← pow_succ']
    have h1 := hstep t_min ht_pos le_rfl
    rw [ht_eq] at h1
    exact ⟨(t_min + 1 : ℕ), by
      rw [zpow_natCast, pow_succ', Perm.mul_apply, h1, hf_q]⟩
  let α' := deleteInvolution M'.α e₁
  let H := Subgroup.closure ({M'.ρ, α'} : Set (Perm (Fin M'.n)))
  have hρH : M'.ρ ∈ H := Subgroup.subset_closure (by simp)
  have hα'H : α' ∈ H := Subgroup.subset_closure (by simp)
  have hreach_same_vtx : ∀ a b : Fin M'.n, M'.vtx a = M'.vtx b → ∃ g : H, g • a = b := by
    intro a b hab
    obtain ⟨t, ht⟩ := ((M'.hvtx_sameCycle a b).mpr hab).exists_nat_pow_eq
    exact ⟨⟨M'.ρ ^ t, pow_mem hρH t⟩, ht⟩
  have hstep_edge : ∀ d : Fin M.n, ∃ g : H, g • ι d = ι (M.α d) := by
    intro d
    have h1 : ι d ≠ e₁ := fun h ↦ he₁_out ⟨d, h⟩
    have h2 : ι d ≠ M'.α e₁ := fun h ↦ he₂_out ⟨d, h.trans hαe₁⟩
    refine ⟨⟨α', hα'H⟩, ?_⟩
    change deleteInvolution M'.α e₁ (ι d) = ι (M.α d)
    rw [deleteInvolution_apply_of_ne M'.hα h1 h2, hα_ι]
  have hreach_compl : ∀ (x y : ({v}ᶜ : Set W)),
      ∀ dx dy : Fin M'.n, M'.vtx dx = some x.1 → M'.vtx dy = some y.1 →
        ∃ g : H, g • dx = dy := by
    intro x y
    obtain ⟨p⟩ := h2conn v x y
    induction p with
    | nil =>
      intro dx dy hdx hdy
      exact hreach_same_vtx dx dy (hdx.trans hdy.symm)
    | @cons a b c hab p' ih =>
      intro da dc hda hdc
      obtain ⟨_, d, hd1, hd2⟩ := hab
      have hda_eq : M'.vtx (ι d) = some a.1 := by
        rw [hv_other d (hd1.symm ▸ a.2), hd1]; rfl
      have hdb_eq : M'.vtx (ι (M.α d)) = some b.1 := by
        rw [hv_other _ (hd2.symm ▸ b.2), hd2]; rfl
      obtain ⟨g1, hg1⟩ := hreach_same_vtx da (ι d) (hda.trans hda_eq.symm)
      obtain ⟨g2, hg2⟩ := hstep_edge d
      obtain ⟨g3, hg3⟩ := ih (ι (M.α d)) dc hdb_eq hdc
      exact ⟨g3 * g2 * g1, by rw [mul_smul, mul_smul, hg1, hg2, hg3]⟩
  have hαd₁_ne : M.vtx (M.α d₁) ≠ v := (hsim.2.1 d₁).symm
  have hαd₂_ne : M.vtx (M.α d₂) ≠ v := by rw [hv]; exact (hsim.2.1 d₂).symm
  let w₀ : ({v}ᶜ : Set W) := ⟨M.vtx (M.α d₁), hαd₁_ne⟩
  let d₀ : Fin M'.n := ι (M.α d₁)
  have hd₀_vtx : M'.vtx d₀ = some w₀.1 := hv_other _ hαd₁_ne
  have hreach_d₀ : ∀ a : Fin M'.n, ∃ g : H, g • d₀ = a := by
    intro a
    cases ha : M'.vtx a with
    | none =>
      obtain ⟨g1, hg1⟩ := hstep_edge (M.α d₁)
      rw [M.hα] at hg1
      obtain ⟨g2, hg2⟩ := hreach_same_vtx (ι d₁) a (hv_p.trans ha.symm)
      exact ⟨g2 * g1, by rw [mul_smul, hg1, hg2]⟩
    | some u =>
      by_cases huv : u = v
      · subst huv
        obtain ⟨g1, hg1⟩ := hreach_compl w₀ ⟨M.vtx (M.α d₂), hαd₂_ne⟩ d₀ (ι (M.α d₂))
          hd₀_vtx (hv_other _ hαd₂_ne)
        obtain ⟨g2, hg2⟩ := hstep_edge (M.α d₂)
        rw [M.hα] at hg2
        obtain ⟨g3, hg3⟩ := hreach_same_vtx (ι d₂) a (hv_q.trans ha.symm)
        exact ⟨g3 * g2 * g1, by rw [mul_smul, mul_smul, hg1, hg2, hg3]⟩
      · exact hreach_compl w₀ ⟨u, huv⟩ d₀ a hd₀_vtx ha
  have hpre : IsPretransitive H (Fin M'.n) := ⟨fun a b ↦ by
    obtain ⟨g1, hg1⟩ := hreach_d₀ a
    obtain ⟨g2, hg2⟩ := hreach_d₀ b
    exact ⟨g2 * g1⁻¹, by rw [mul_smul, ← hg1, inv_smul_smul, hg2]⟩⟩
  let _ : Nonempty (Fin M'.n) := M'.nonempty_darts
  have h4 : dartEulerChar M'.ρ α' = dartEulerChar M'.ρ M'.α + 2 :=
    dartEulerChar_delete_of_sameCycle_face (ρ := M'.ρ) (α := M'.α)
      (by rw [hαe₁]; exact he₁₂.symm) (by rw [← facePerm_def, hαe₁]; exact hsc_e)
  have hle := dartEulerChar_le_two_of_isPretransitive (ρ := M'.ρ) (α := α') hpre
  rw [M'.heuler] at h4
  omega

/-! ### 4. Face-Preserving Edge Contraction (`exists_contractEdge_facePerm`) -/

/-- Contract a non-loop edge `{d, M.α d}`, identifying `v := M.vtx (M.α d)` with `u := M.vtx d`,
yielding a `Q4CMap` with a dart bijection `e : Fin M.n ≃ Fin M'.n` conjugating `facePerm`
identically, `ρ` to `swap d (M.α d) * M.ρ`, and `α` to `deleteInvolution M.α d`. -/
theorem exists_contractEdge_facePerm (M : Q4CMap W) (d : Fin M.n)
    (hne : M.vtx d ≠ M.vtx (M.α d)) :
    ∃ (M' : Q4CMap {w : W // w ≠ M.vtx (M.α d)}) (e : Fin M.n ≃ Fin M'.n),
      (∀ x, M'.facePerm (e x) = e (M.facePerm x)) ∧
      (∀ x, M'.ρ (e x) = e ((Equiv.swap d (M.α d) * M.ρ) x)) ∧
      (∀ x, M'.α (e x) = e (deleteInvolution M.α d x)) ∧
      (∀ x, M.vtx x ≠ M.vtx (M.α d) → (M'.vtx (e x)).1 = M.vtx x) ∧
      (∀ x, M.vtx x = M.vtx (M.α d) → (M'.vtx (e x)).1 = M.vtx d) ∧
      (∀ a b : {w : W // w ≠ M.vtx (M.α d)},
        M.toSimpleGraph.Adj a.1 b.1 → M'.toSimpleGraph.Adj a b) := by
  classical
  set u := M.vtx d
  set v := M.vtx (M.α d)
  let q : W → {w : W // w ≠ v} := fun w ↦ if h : w = v then ⟨u, hne⟩ else ⟨w, h⟩
  have hnot_sc : ¬ M.ρ.SameCycle d (M.α d) := fun h ↦ hne ((M.hvtx_sameCycle d (M.α d)).mp h)
  let ρ' := contractRot M.ρ M.α d
  have hρ'_def : ρ' = Equiv.swap d (M.α d) * M.ρ := contractRot_def M.ρ M.α d
  let α' := deleteInvolution M.α d
  have hconn' : IsPretransitive (Subgroup.closure {ρ', α'}) (Fin M.n) :=
    isPretransitive_closure_contractRot_deleteInvolution hnot_sc M.hconn
  have heuler' : dartEulerChar ρ' α' = 2 := by
    rw [dartEulerChar_contract_of_not_sameCycle M.hα hnot_sc, M.heuler]
  have hab' : (Equiv.swap d (M.α d) * M.ρ).SameCycle d (M.α d) :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (M.ρ.injective.mem_periodicPts (M.α d)) hnot_sc
  have hsame' : ∀ x y : Fin M.n, ρ'.SameCycle x y ↔ q (M.vtx x) = q (M.vtx y) := by
    intro x y
    rw [hρ'_def]
    constructor
    · intro hxy
      rcases hxy.sameCycle_or_of_swap_mul with h1 | ⟨hx, hy⟩
      · exact congrArg q ((M.hvtx_sameCycle x y).mp h1)
      · have hqx : q (M.vtx x) = ⟨u, hne⟩ := by
          rcases hx with h1 | h1
          · have hxu : M.vtx x = u := (M.hvtx_sameCycle x d).mp h1
            simp [q, hxu, hne]
          · have hxv : M.vtx x = v := (M.hvtx_sameCycle x (M.α d)).mp h1
            simp [q, hxv]
        have hqy : q (M.vtx y) = ⟨u, hne⟩ := by
          rcases hy with h1 | h1
          · have hyu : M.vtx y = u := (M.hvtx_sameCycle y d).mp h1
            simp [q, hyu, hne]
          · have hyv : M.vtx y = v := (M.hvtx_sameCycle y (M.α d)).mp h1
            simp [q, hyv]
        exact hqx.trans hqy.symm
    · intro hqxy
      by_cases hxy : M.vtx x = M.vtx y
      · exact hab'.swap_mul_of_sameCycle ((M.hvtx_sameCycle x y).mpr hxy)
      · have hcases : (M.vtx x = u ∧ M.vtx y = v) ∨ (M.vtx x = v ∧ M.vtx y = u) := by
          dsimp only [q] at hqxy
          split_ifs at hqxy with hx hy hy
          · exact (hxy (hx.trans hy.symm)).elim
          · right; exact ⟨hx, (congrArg Subtype.val hqxy).symm⟩
          · left; exact ⟨congrArg Subtype.val hqxy, hy⟩
          · exact (hxy (congrArg Subtype.val hqxy)).elim
        rcases hcases with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
        · have hx := hab'.swap_mul_of_sameCycle ((M.hvtx_sameCycle x d).mpr hxu)
          have hy := hab'.swap_mul_of_sameCycle ((M.hvtx_sameCycle y (M.α d)).mpr hyv)
          exact (hx.trans hab').trans hy.symm
        · have hx := hab'.swap_mul_of_sameCycle ((M.hvtx_sameCycle x (M.α d)).mpr hxv)
          have hy := hab'.swap_mul_of_sameCycle ((M.hvtx_sameCycle y d).mpr hyu)
          exact (hx.trans hab'.symm).trans hy.symm
  have hsurj' : Function.Surjective (q ∘ M.vtx) := by
    rintro ⟨w, hw⟩
    obtain ⟨x, hx⟩ := M.hvtx_surj w
    exact ⟨x, by simp [q, hx, hw]⟩
  let M' : Q4CMap {w : W // w ≠ v} :=
    { n := M.n, ρ := ρ', α := α', vtx := q ∘ M.vtx,
      hα := involutive_deleteInvolution M.hα d, hconn := hconn', hn := M.hn,
      hvtx_surj := hsurj', hvtx_sameCycle := hsame', heuler := heuler' }
  refine ⟨M', Equiv.refl _, ?_, fun x ↦ by rw [← hρ'_def]; rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro z
    change (deleteInvolution M.α d * contractRot M.ρ M.α d) z = (M.α * M.ρ) z
    rw [deleteInvolution_def, contractRot_def, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
      Perm.mul_apply]
    set x := M.ρ z
    by_cases h1 : x = d
    · rw [h1, Equiv.swap_apply_left, M.hα, Equiv.swap_apply_left]
    · by_cases h2 : x = M.α d
      · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right, M.hα]
      · have h3 : M.α x ≠ d := fun h ↦ h2 (by rw [← M.hα x, h])
        have h4 : M.α x ≠ M.α d := fun h ↦ h1 (M.α.injective h)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  · intro x hx
    change (q (M.vtx x)).1 = M.vtx x
    simp [q, hx]
  · intro x hx
    change (q (M.vtx x)).1 = u
    simp [q, hx]
  · rintro a b ⟨hneq, x, h1, h2⟩
    refine ⟨fun h ↦ hneq (congrArg Subtype.val h), x, ?_, ?_⟩
    · apply Subtype.ext; change (q (M.vtx x)).1 = a.1; simp [q, h1, a.2]
    · have hxd : x ≠ d := fun h ↦ b.2 (by rw [← h2, h])
      have hxαd : x ≠ M.α d := fun h ↦ a.2 (by rw [← h1, h])
      apply Subtype.ext
      change (q (M.vtx (deleteInvolution M.α d x))).1 = b.1
      rw [deleteInvolution_apply_of_ne M.hα hxd hxαd]
      simp [q, h2, b.2]

end Q4CMap

/-! ### 5. Base Cases (`m = 3` and Chordless `W = Set.range C`) -/

/-- Base case `m = 3`: every `3`-cycle `C` in `F` immediately admits a `FlatDecomp` with
`U = Set.range C` and a single flap `Uᶜ` in the inner triangle face. -/
theorem flatDecomp_of_three (F : SimpleGraph W) {C : Fin 3 → W} (hC : Function.Injective C) :
    Nonempty (FlatDecomp F C) := by
  classical
  obtain ⟨M₀, fc₀, d_in, hnot_sc, hverts_in, _, hadj₀⟩ := Q4CMap.exists_cycleMap 3 (by omega)
  let U : Set W := Set.range C
  let eC : Fin 3 ≃ U := Equiv.ofBijective (fun i ↦ ⟨C i, ⟨i, rfl⟩⟩)
    ⟨fun i j h ↦ hC (congrArg Subtype.val h), fun ⟨w, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  let M : Q4CMap U := M₀.relabel eC
  let fc : M.FaceCycle (fun i ↦ ⟨C i, ⟨i, rfl⟩⟩) :=
    { dart := fc₀.dart
      hstep := fc₀.hstep
      hvtx := fun i ↦ congrArg eC (fc₀.hvtx i)
      hinj := fc₀.hinj }
  refine ⟨{
    U := U
    hCU := fun i ↦ ⟨i, rfl⟩
    M := M
    fc := fc
    hle := fun u v huv ↦ by
      have hne : eC.symm u ≠ eC.symm v := fun h ↦
        F.ne_of_adj huv (congrArg Subtype.val (eC.symm.injective h))
      have hadj_fin : M₀.toSimpleGraph.Adj (eC.symm u) (eC.symm v) := by
        have h3 : eC.symm v = finRotate 3 (eC.symm u) ∨ eC.symm u = finRotate 3 (eC.symm v) := by
          generalize eC.symm u = a at hne ⊢
          generalize eC.symm v = b at hne ⊢
          fin_cases a <;> fin_cases b <;> simp at hne ⊢
        rcases h3 with h3 | h3
        · rw [h3]; exact hadj₀ _ (by omega)
        · rw [h3]; exact (hadj₀ _ (by omega)).symm
      obtain ⟨hneq, d, h1, h2⟩ := hadj_fin
      refine ⟨fun h ↦ hneq (congrArg eC.symm h), d, ?_, ?_⟩
      · change eC (M₀.vtx d) = u; rw [h1, eC.apply_symm_apply]
      · change eC (M₀.vtx (M₀.α d)) = v; rw [h2, eC.apply_symm_apply]
    r := 1
    flap := fun _ ↦ Uᶜ
    fdart := fun _ ↦ d_in
    Ω := fun _ ↦ Set.univ
    hflap_sub := fun _ ↦ le_rfl
    hflap_disj := fun j₁ j₂ hne ↦ (hne (Subsingleton.elim j₁ j₂)).elim
    hcov := fun w ↦ by by_cases hw : w ∈ U <;> [exact Or.inl hw; exact Or.inr ⟨0, hw⟩]
    hfdart_not_out := fun _ _ ↦ hnot_sc
    hfdart_disj := fun j₁ j₂ hne ↦ (hne (Subsingleton.elim j₁ j₂)).elim
    hΩ_card := fun _ ↦ by
      have heq : (Set.univ : Set U) = Set.range eC := (Equiv.range_eq_univ eC).symm
      rw [heq, eC.injective.encard_range]
      simp
    hΩ_sub := fun _ u _ ↦ by
      have hmem : eC.symm u ∈ M₀.faceVerts d_in := hverts_in.symm ▸ Set.mem_univ _
      obtain ⟨d, hsc, hdv⟩ := hmem
      exact ⟨d, hsc, by change eC (M₀.vtx d) = u; rw [hdv, eC.apply_symm_apply]⟩
    hflap_adj := fun _ _ w _ _ ↦ by
      by_cases hw : w ∈ U
      · exact Or.inr ⟨⟨w, hw⟩, Set.mem_univ _, rfl⟩
      · exact Or.inl hw
  }⟩

/-- Base case when `W = Set.range C` and `C` has no chords: `U = Set.univ`, `r = 0`. -/
theorem flatDecomp_of_eq_range_no_chord (F : SimpleGraph W) {m : ℕ} (hm : 3 ≤ m)
    {C : Fin m → W} (hC : Function.Injective C)
    (hcov : ∀ w : W, w ∈ Set.range C)
    (hnochord : ∀ i j : Fin m, F.Adj (C i) (C j) →
      j = finRotate m i ∨ i = finRotate m j) :
    Nonempty (FlatDecomp F C) := by
  classical
  obtain ⟨M₀, fc₀, _, _, _, _, hadj₀⟩ := Q4CMap.exists_cycleMap m (by omega)
  let eC : Fin m ≃ (Set.univ : Set W) := Equiv.ofBijective (fun i ↦ ⟨C i, Set.mem_univ _⟩)
    ⟨fun i j h ↦ hC (congrArg Subtype.val h), fun ⟨w, _⟩ ↦ by
      obtain ⟨i, rfl⟩ := hcov w; exact ⟨i, rfl⟩⟩
  let M : Q4CMap (Set.univ : Set W) := M₀.relabel eC
  let fc : M.FaceCycle (fun i ↦ ⟨C i, Set.mem_univ _⟩) :=
    { dart := fc₀.dart
      hstep := fc₀.hstep
      hvtx := fun i ↦ congrArg eC (fc₀.hvtx i)
      hinj := fc₀.hinj }
  refine ⟨{
    U := Set.univ
    hCU := fun _ ↦ Set.mem_univ _
    M := M
    fc := fc
    hle := fun u v huv ↦ by
      have hu : C (eC.symm u) = u.1 := congrArg Subtype.val (eC.apply_symm_apply u)
      have hv : C (eC.symm v) = v.1 := congrArg Subtype.val (eC.apply_symm_apply v)
      have huv' : F.Adj (C (eC.symm u)) (C (eC.symm v)) := by rwa [hu, hv]
      have hadj_fin : M₀.toSimpleGraph.Adj (eC.symm u) (eC.symm v) := by
        rcases hnochord _ _ huv' with h | h
        · rw [h]; exact hadj₀ _ (by omega)
        · rw [h]; exact (hadj₀ _ (by omega)).symm
      obtain ⟨hneq, d, h1, h2⟩ := hadj_fin
      refine ⟨fun h ↦ hneq (congrArg eC.symm h), d, ?_, ?_⟩
      · change eC (M₀.vtx d) = u; rw [h1, eC.apply_symm_apply]
      · change eC (M₀.vtx (M₀.α d)) = v; rw [h2, eC.apply_symm_apply]
    r := 0
    flap := fun j ↦ j.elim0
    fdart := fun j ↦ j.elim0
    Ω := fun j ↦ j.elim0
    hflap_sub := fun j ↦ j.elim0
    hflap_disj := fun j ↦ j.elim0
    hcov := fun w ↦ Or.inl (Set.mem_univ w)
    hfdart_not_out := fun j ↦ j.elim0
    hfdart_disj := fun j ↦ j.elim0
    hΩ_card := fun j ↦ j.elim0
    hΩ_sub := fun j ↦ j.elim0
    hflap_adj := fun j ↦ j.elim0
  }⟩

end SimpleGraph
