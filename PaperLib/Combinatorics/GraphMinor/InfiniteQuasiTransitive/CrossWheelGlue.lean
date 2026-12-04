module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.CrossSep
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.FourSepWheel
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.JordanOrder
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.MapReduction

/-!
# Planar Map Gluing Steps for Non-Crossing Outer Cycles

This module packages the geometric lifting steps used in the strong induction for Thomassen's
non-crossing outer-cycle planarity theorem:

* `SimpleGraph.exists_map_of_degLeThree`: reinserting an internal vertex of degree `≤ 3`.
* `SimpleGraph.exists_map_of_chordSplit`: gluing two planar maps along a chord of the outer cycle.
* `SimpleGraph.exists_map_of_fourSepWheel`: verifying cyclic rim order around a 4-wheel hub,
  deleting the wheel center, and gluing the interior 4-separation map into the exposed 4-gon face.
-/

@[expose] public section

namespace SimpleGraph

universe u

open CombMap

/-! ### Section 1: Map Transport and Face-Cycle Unrotation Helpers -/

private lemma encard_pair_le_two {α : Type*} (a b : α) : ({a, b} : Set α).encard ≤ 2 := by
  calc ({a, b} : Set α).encard ≤ ({b} : Set α).encard + 1 := Set.encard_insert_le {b} a
    _ = 2 := by rw [Set.encard_singleton]; norm_num

private lemma encard_triple_le_three {α : Type*} (a b c : α) :
    ({a, b, c} : Set α).encard ≤ 3 := by
  calc ({a, b, c} : Set α).encard ≤ ({b, c} : Set α).encard + 1 :=
        Set.encard_insert_le {b, c} a
    _ ≤ 2 + 1 := by gcongr; exact encard_pair_le_two b c
    _ = 3 := by norm_num

/-- Transport a simple planar combinatorial map along a vertex bijection `e : V₁ ≃ V₂` that
identifies `M.toSimpleGraph` with `G` and maps the outer face cycle `C₁` to `C₂`. -/
lemma exists_map_reindex {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap V₁ D) (hP : M.IsPlanar) (hS : M.IsSimple)
    {G : SimpleGraph V₂} {C₁ : List V₁} {C₂ : List V₂} (e : V₁ ≃ V₂)
    (hadj : ∀ a b : V₁, M.toSimpleGraph.Adj a b ↔ G.Adj (e a) (e b))
    (hF : M.HasFaceCycle C₁) (hC : C₁.map e = C₂) :
    ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap V₂ D'),
      M'.IsPlanar ∧ M'.IsSimple ∧ M'.toSimpleGraph = G ∧ M'.HasFaceCycle C₂ := by
  let M' := M.reindexVert e
  have hP' : M'.IsPlanar := (M.isPlanar_reindexVert e).mpr hP
  have hS' : M'.IsSimple := (isSimple_reindexVert M e).mpr hS
  have hG' : M'.toSimpleGraph = G := by
    ext u w
    have h1 := (M.toSimpleGraphReindexIso e).map_rel_iff (a := e.symm u) (b := e.symm w)
    change M'.toSimpleGraph.Adj (e (e.symm u)) (e (e.symm w)) ↔
      M.toSimpleGraph.Adj (e.symm u) (e.symm w) at h1
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    rw [h1, hadj, e.apply_symm_apply, e.apply_symm_apply]
  obtain ⟨d₀, hd₀⟩ := hF
  have hF' : M'.HasFaceCycle C₂ := ⟨d₀, hC ▸ hd₀.reindexVert e⟩
  exact ⟨D, inferInstance, inferInstance, M', hP', hS', hG', hF'⟩

/-- Unrotate a facial cycle `C.rotate r` back to `C`. -/
lemma hasFaceCycle_of_rotate {V : Type u} [Fintype V] [DecidableEq V]
    {D : Type} [Fintype D] [DecidableEq D]
    {M : CombMap V D} {C : List V} (hpos : 0 < C.length) (r : ℕ)
    (hF : M.HasFaceCycle (C.rotate r)) : M.HasFaceCycle C := by
  obtain ⟨d₀, hd₀⟩ := hF
  let s := C.length - r % C.length
  have hrot := hd₀.rotate (by rw [List.length_rotate]; exact hpos) s
  have hC_eq : (C.rotate r).rotate s = C := by
    rw [List.rotate_rotate, ← List.rotate_mod,
      show (r + s) % C.length = (r % C.length + s) % C.length by simp [Nat.add_mod]]
    have hle : r % C.length < C.length := Nat.mod_lt r hpos
    rw [show r % C.length + s = C.length by omega, Nat.mod_self, List.rotate_zero]
  exact ⟨(M.φ ^ s) d₀, hC_eq ▸ hrot⟩

/-! ### Section 2: Case 1 — Reinserting a Degree-`≤ 3` Internal Vertex -/

/-- Given a simple planar map `M'` for the `degLeThree_reduction` graph `G'` on `{u // u ≠ v}`
with outer face cycle `C'`, reinsert the degree-`≤ 3` internal vertex `v ∉ C` to obtain a simple
planar map `M` for `G` with outer face cycle `C`. -/
theorem exists_map_of_degLeThree {U : Type u} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} {C : List U}
    (hconn : G.Connected) (hC : G.HasCycle C) (hw : G.WeakFourConn C)
    {v : U} (hv : v ∉ C) (hdeg : (G.neighborSet v).encard ≤ 3)
    {D' : Type} [Fintype D'] [DecidableEq D']
    (M' : CombMap {u : U // u ≠ v} D')
    (hP' : M'.IsPlanar) (hS' : M'.IsSimple)
    (hG' : M'.toSimpleGraph = SimpleGraph.fromRel (fun a b : {u : U // u ≠ v} ↦
      G.Adj a.1 b.1 ∨ (G.Adj v a.1 ∧ G.Adj v b.1)))
    (hF' : M'.HasFaceCycle (C.pmap (fun u hu ↦ ⟨u, hu⟩) (fun _ hu h ↦ hv (h ▸ hu))))
    (hconn' : M'.toSimpleGraph.Connected) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (M : CombMap U D),
      M.IsPlanar ∧ M.IsSimple ∧ M.toSimpleGraph = G ∧ M.HasFaceCycle C := by
  classical
  let U' := {u : U // u ≠ v}
  let C' : List U' := C.pmap (fun u hu ↦ ⟨u, hu⟩) (fun _ hu h ↦ hv (h ▸ hu))
  have hC'_len : C'.length = C.length := List.length_pmap
  have h3' : 3 ≤ C'.length := hC'_len.symm ▸ hC.1
  have hnd' : C'.Nodup := by
    refine List.Nodup.pmap (fun a _ b _ h ↦ congrArg Subtype.val h) hC.2.1
  have hpos : 0 < C.length := by omega
  obtain ⟨d_out, hfc⟩ := hF'
  let _ : Nonempty D' := ⟨d_out⟩
  have hno' := M'.noIsolated_of_faceCycle hconn' h3' hnd'
  let e : Option U' ≃ U :=
    { toFun := fun o ↦ match o with | none => v | some u => u.1
      invFun := fun u ↦ if h : u = v then none else some ⟨u, h⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some u => simp [u.2]
      right_inv := fun u ↦ by
        by_cases h : u = v <;> simp [h] }
  let G_opt : SimpleGraph (Option U') := G.comap e
  have hG_some : ∀ u w : U', G_opt.Adj (some u) (some w) → M'.toSimpleGraph.Adj u w := by
    intro u w hab
    rw [hG']
    exact ⟨fun h ↦ G.ne_of_adj hab (congrArg Subtype.val h), Or.inl (Or.inl hab)⟩
  have hG_C : ∀ i : Fin C'.length, G_opt.Adj (some (C'.get i))
      (some (C'.get ⟨(i.1 + 1) % C'.length, Nat.mod_lt _ (by omega)⟩)) := fun i ↦ by
    have hi : i.1 < C.length := by rw [← hC'_len]; exact i.2
    have h1 : e (some (C'.get i)) = C.get ⟨i.1, hi⟩ := by
      simp [e, C', List.get_eq_getElem]
    have h2 : e (some (C'.get ⟨(i.1 + 1) % C'.length, Nat.mod_lt _ (by omega)⟩)) =
        C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hpos⟩ := by
      simp [e, C', hC'_len, List.get_eq_getElem]
    change G.Adj (e (some (C'.get i))) _
    rw [h1, h2]
    exact hC.2.2 ⟨i.1, hi⟩
  -- Enumerate the `G`-neighbors of `v` as a finset `S : Finset U'` with `1 ≤ S.card ≤ 3`.
  let S : Finset U' := Finset.univ.filter (fun u : U' ↦ G.Adj v u.1)
  have hS_le : S.card ≤ 3 := by
    have hsub : Subtype.val '' (S : Set U') ⊆ G.neighborSet v := by
      rintro _ ⟨u, hu, rfl⟩
      exact (Finset.mem_filter.mp hu).2
    have h1 : (S.card : ℕ∞) = (Subtype.val '' (S : Set U')).encard := by
      rw [Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (h1 ▸ (Set.encard_le_encard hsub).trans hdeg)
  have hS_pos : 0 < S.card := by
    have hc0 : C.get ⟨0, hpos⟩ ∈ C := List.get_mem C ⟨0, hpos⟩
    obtain ⟨p⟩ := hconn v (C.get ⟨0, hpos⟩)
    cases p with
    | nil => exact absurd hc0 hv
    | @cons _ w _ hvw _ =>
      exact Finset.card_pos.mpr
        ⟨⟨w, hvw.ne.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
  have hN_adj : ∀ a b : U', a ≠ b → G.Adj v a.1 → G.Adj v b.1 →
      M'.toSimpleGraph.Adj a b :=
    fun a b hne ha hb ↦ by rw [hG']; exact ⟨hne, Or.inl (Or.inr ⟨ha, hb⟩)⟩
  have hcase :
      (∃ x : U', ∀ u : U', G_opt.Adj none (some u) ↔ u = x) ∨
      (∃ x y : U', M'.toSimpleGraph.Adj x y ∧
        ∀ u : U', G_opt.Adj none (some u) ↔ u = x ∨ u = y) ∨
      (∃ d₀ : D', (M'.φ ^ 3) d₀ = d₀ ∧ M'.faceOf d₀ ≠ M'.faceOf d_out ∧
        M'.src d₀ ≠ M'.tgt d₀ ∧ M'.tgt d₀ ≠ M'.tgt (M'.φ d₀) ∧
        M'.tgt (M'.φ d₀) ≠ M'.src d₀ ∧
        ∀ u : U', G_opt.Adj none (some u) ↔
          u = M'.src d₀ ∨ u = M'.tgt d₀ ∨ u = M'.tgt (M'.φ d₀)) := by
    have hcard_cases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases hcard_cases with h1 | h2 | h3
    · left
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      refine ⟨x, fun u ↦ ?_⟩
      change G.Adj v u.1 ↔ u = x
      rw [← Finset.mem_singleton, ← hx]
      simp [S]
    · right; left
      obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp h2
      have hxS : x ∈ S := by rw [hSxy]; simp
      have hyS : y ∈ S := by rw [hSxy]; simp
      have hvx : G.Adj v x.1 := (Finset.mem_filter.mp hxS).2
      have hvy : G.Adj v y.1 := (Finset.mem_filter.mp hyS).2
      refine ⟨x, y, hN_adj x y hxy hvx hvy, fun u ↦ ?_⟩
      change G.Adj v u.1 ↔ u = x ∨ u = y
      have hmem : u ∈ S ↔ u = x ∨ u = y := by rw [hSxy]; simp
      simpa [S] using hmem
    · right; right
      obtain ⟨x, y, z, hxy, hxz, hyz, hSxyz⟩ := Finset.card_eq_three.mp h3
      have hxS : x ∈ S := by rw [hSxyz]; simp
      have hyS : y ∈ S := by rw [hSxyz]; simp
      have hzS : z ∈ S := by rw [hSxyz]; simp
      have hvx : G.Adj v x.1 := (Finset.mem_filter.mp hxS).2
      have hvy : G.Adj v y.1 := (Finset.mem_filter.mp hyS).2
      have hvz : G.Adj v z.1 := (Finset.mem_filter.mp hzS).2
      have hxy' : M'.toSimpleGraph.Adj x y := hN_adj x y hxy hvx hvy
      have hyz' : M'.toSimpleGraph.Adj y z := hN_adj y z hyz hvy hvz
      have hzx' : M'.toSimpleGraph.Adj z x := hN_adj z x hxz.symm hvz hvx
      have hempty : ∀ A' B' : Set U', M'.toSimpleGraph.IsSeparation A' B' →
          (∀ d : D', M'.faceOf d = M'.faceOf d_out → M'.src d ∈ A') →
          A' ∩ B' = {x, y, z} → B' \ A' = ∅ := by
        intro A' B' hsep' hfoutA hinter'
        have hC'A : ∀ u ∈ C', u ∈ A' := fun u hu ↦ by
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu
          have hsrc := hfc.src_pow i
          rw [hi] at hsrc
          exact hsrc ▸ hfoutA ((M'.φ ^ i.1) d_out) (M'.faceOf_φ_pow i.1 d_out)
        let A : Set U := Subtype.val '' A'
        let B : Set U := Subtype.val '' B' ∪ {v}
        have hsep : G.IsSeparation A B := by
          refine ⟨?_, ?_⟩
          · ext u
            simp only [A, B, Set.mem_union, Set.mem_image, Set.mem_singleton_iff,
              Set.mem_univ, iff_true]
            by_cases huv : u = v
            · exact Or.inr (Or.inr huv)
            · rcases (hsep'.1.symm ▸ Set.mem_univ (⟨u, huv⟩ : U')) with hA | hB
              · exact Or.inl ⟨⟨u, huv⟩, hA, rfl⟩
              · exact Or.inr (Or.inl ⟨⟨u, huv⟩, hB, rfl⟩)
          · intro a ha b hb hadj
            obtain ⟨a', ha'A, rfl⟩ := ha.1
            have ha'nB : a' ∉ B' := fun h ↦ ha.2 (Or.inl ⟨a', h, rfl⟩)
            rcases hb.1 with ⟨b', hb'B, rfl⟩ | rfl
            · have hb'nA : b' ∉ A' := fun h ↦ hb.2 ⟨b', h, rfl⟩
              exact hsep'.2 ⟨ha'A, ha'nB⟩ ⟨hb'B, hb'nA⟩ (hG_some a' b' hadj)
            · have ha'S : a' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩
              have ha'in : a' ∈ A' ∩ B' := by
                rw [hinter']; rw [hSxyz] at ha'S; simpa using ha'S
              exact ha'nB ha'in.2
        have hCA : ∀ u ∈ C, u ∈ A := fun u hu ↦
          ⟨⟨u, fun h ↦ hv (h ▸ hu)⟩, hC'A _ (List.mem_pmap.mpr ⟨u, hu, rfl⟩), rfl⟩
        have hAB_sub : A ∩ B ⊆ Subtype.val '' (A' ∩ B') := by
          rintro u ⟨⟨a', ha'A, rfl⟩, ⟨b', hb'B, hb'eq⟩ | hv_eq⟩
          · exact ⟨a', ⟨ha'A, Subtype.ext hb'eq ▸ hb'B⟩, rfl⟩
          · exact absurd hv_eq a'.2
        have hAB_card : (A ∩ B).encard ≤ 3 := by
          calc (A ∩ B).encard ≤ (Subtype.val '' (A' ∩ B')).encard :=
                Set.encard_le_encard hAB_sub
            _ ≤ (A' ∩ B').encard := Set.encard_image_le _ _
            _ = ({x, y, z} : Set U').encard := by rw [hinter']
            _ ≤ 3 := encard_triple_le_three x y z
        have hsub := hw A B hsep hCA hAB_card
        have hv_mem : v ∈ B \ A :=
          ⟨Or.inr rfl, by rintro ⟨a', _, ha'v⟩; exact a'.2 ha'v⟩
        ext w
        simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro hwB
        by_contra hwnA
        have hw_mem : w.1 ∈ B \ A :=
          ⟨Or.inl ⟨w, hwB, rfl⟩,
            by rintro ⟨a', ha'A, heq⟩; exact hwnA (Subtype.ext heq ▸ ha'A)⟩
        exact w.2 (hsub hw_mem hv_mem)
      obtain ⟨d₀, htri, hdiff, hsrc, hor⟩ :=
        M'.jordan_triangle_isFace hconn' hP' hS' hno' (M'.faceOf d_out) hxy' hyz' hzx' hempty
      refine ⟨d₀, htri, hdiff, ?_, ?_, ?_, fun u ↦ ?_⟩
      · rcases hor with ⟨ht1, _⟩ | ⟨ht1, _⟩ <;> rw [hsrc, ht1] <;> assumption
      · rcases hor with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ <;> rw [ht1, ht2]
        · exact hyz
        · exact hyz.symm
      · rcases hor with ⟨_, ht2⟩ | ⟨_, ht2⟩ <;> rw [hsrc, ht2]
        · exact hxz.symm
        · exact hxy.symm
      · change G.Adj v u.1 ↔ _
        have hmem : u ∈ S ↔ u = x ∨ u = y ∨ u = z := by rw [hSxyz]; simp
        have hu_iff : G.Adj v u.1 ↔ u = x ∨ u = y ∨ u = z := by simpa [S] using hmem
        rw [hu_iff, hsrc]
        rcases hor with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · rw [ht1, ht2]
        · rw [ht1, ht2]
          exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
            fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  obtain ⟨D_opt, _, _, M_opt, hP_opt, hS_opt, hG_opt, hF_opt⟩ :=
    M'.exists_insert_deg_le_three hP' hS' hconn' h3' hnd' hfc hG_some hG_C hcase
  have hmapC : (C'.map some).map e = C := by
    rw [List.map_map]
    refine List.ext_get (by simp [C']) fun i h1 h2 ↦ ?_
    simp [e, C']
  exact exists_map_reindex M_opt hP_opt hS_opt e
    (fun a b ↦ by rw [hG_opt]; rfl) hF_opt hmapC

/-! ### Section 3: Case 2 — Gluing Along a Chord of `C` -/

/-- Given simple planar maps `M₁, M₂` for the two sides of a `chord_split`, glue them along the
shared chord `x — y`, reindex to `U`, and unrotate the outer face cycle back to `C`. -/
theorem exists_map_of_chordSplit {U : Type u} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} {C : List U} (hC : G.HasCycle C)
    {r : ℕ} {x y : U} {A B : List U} {V₁ V₂ : Set U} [Fintype V₁] [Fintype V₂]
    (h1 : ∀ u ∈ x :: y :: A, u ∈ V₁) (h2 : ∀ u ∈ y :: x :: B, u ∈ V₂)
    (hCr_eq : C.rotate r = x :: B ++ y :: A)
    (hA_len : 1 ≤ A.length) (hB_len : 1 ≤ B.length)
    (hV_union : V₁ ∪ V₂ = Set.univ) (hV_inter : V₁ ∩ V₂ = {x, y})
    (hV_sep : G.IsSeparation V₁ V₂)
    {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂] [DecidableEq D₁] [DecidableEq D₂]
    (M₁ : CombMap V₁ D₁) (M₂ : CombMap V₂ D₂)
    (hP₁ : M₁.IsPlanar) (hS₁ : M₁.IsSimple) (hconn₁ : M₁.toSimpleGraph.Connected)
    (hG₁ : M₁.toSimpleGraph = G.induce V₁)
    (hF₁ : M₁.HasFaceCycle ((x :: y :: A).pmap (fun u hu ↦ ⟨u, hu⟩) h1))
    (hP₂ : M₂.IsPlanar) (hS₂ : M₂.IsSimple) (hconn₂ : M₂.toSimpleGraph.Connected)
    (hG₂ : M₂.toSimpleGraph = G.induce V₂)
    (hF₂ : M₂.HasFaceCycle ((y :: x :: B).pmap (fun u hu ↦ ⟨u, hu⟩) h2)) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (M : CombMap U D),
      M.IsPlanar ∧ M.IsSimple ∧ M.toSimpleGraph = G ∧ M.HasFaceCycle C := by
  classical
  have hpos : 0 < C.length := by have := hC.1; omega
  have hx₁ : x ∈ V₁ := h1 x (by simp)
  have hy₁ : y ∈ V₁ := h1 y (by simp)
  have hx₂ : x ∈ V₂ := h2 x (by simp)
  have hy₂ : y ∈ V₂ := h2 y (by simp)
  let x₁ : V₁ := ⟨x, hx₁⟩
  let y₁ : V₁ := ⟨y, hy₁⟩
  let x₂ : V₂ := ⟨x, hx₂⟩
  let y₂ : V₂ := ⟨y, hy₂⟩
  let A' : List V₁ := A.pmap (fun u hu ↦ ⟨u, hu⟩) (fun u hu ↦ h1 u (by simp [hu]))
  let B' : List V₂ := B.pmap (fun u hu ↦ ⟨u, hu⟩) (fun u hu ↦ h2 u (by simp [hu]))
  have hC₁_eq : (x :: y :: A).pmap (fun u hu ↦ ⟨u, hu⟩) h1 = x₁ :: y₁ :: A' := rfl
  have hC₂_eq : (y :: x :: B).pmap (fun u hu ↦ ⟨u, hu⟩) h2 = y₂ :: x₂ :: B' := rfl
  rw [hC₁_eq] at hF₁
  rw [hC₂_eq] at hF₂
  obtain ⟨d₁, hfc₁⟩ := hF₁
  obtain ⟨d₂, hfc₂⟩ := hF₂
  have hCr_nd : (x :: B ++ y :: A).Nodup := hCr_eq ▸ (List.nodup_rotate.mpr hC.2.1)
  have hnd₁ : (x₁ :: y₁ :: A').Nodup := by
    rw [← hC₁_eq]
    refine List.Nodup.pmap (fun a _ b _ h ↦ congrArg Subtype.val h) ?_
    have hcons := List.nodup_cons.mp hCr_nd
    have happ := List.nodup_append.mp hcons.2
    refine List.nodup_cons.mpr ⟨fun h ↦ hcons.1 (List.mem_append_right _ h), happ.2.1⟩
  have hnd₂ : (y₂ :: x₂ :: B').Nodup := by
    rw [← hC₂_eq]
    refine List.Nodup.pmap (fun a _ b _ h ↦ congrArg Subtype.val h) ?_
    have hcons := List.nodup_cons.mp hCr_nd
    have happ := List.nodup_append.mp hcons.2
    refine List.nodup_cons.mpr ⟨fun h ↦ ?_,
      List.nodup_cons.mpr ⟨fun h ↦ hcons.1 (List.mem_append_left _ h), happ.1⟩⟩
    rcases List.mem_cons.mp h with rfl | hyB
    · exact hcons.1 (List.mem_append_right _ List.mem_cons_self)
    · exact happ.2.2 y hyB y List.mem_cons_self rfl
  obtain ⟨D_g, _, _, M_g, hP_g, hS_g, _, hF_g, hadj_g⟩ :=
    exists_glueAlongEdge M₁ M₂ hP₁ hS₁ hconn₁ hP₂ hS₂ hconn₂
      (by simpa [A'] using hA_len) hnd₁ hfc₁ (by simpa [B'] using hB_len) hnd₂ hfc₂
  let W₂ := {v : V₂ // v ≠ x₂ ∧ v ≠ y₂}
  have hW₂_nV₁ : ∀ w : W₂, w.1.1 ∉ V₁ := fun w hw₁ ↦ by
    have hin : w.1.1 ∈ V₁ ∩ V₂ := ⟨hw₁, w.1.2⟩
    rw [hV_inter] at hin
    rcases hin with h | h
    · exact w.2.1 (Subtype.ext h)
    · exact w.2.2 (Subtype.ext h)
  let e : (V₁ ⊕ W₂) ≃ U :=
    { toFun := fun s ↦ match s with | Sum.inl u => u.1 | Sum.inr w => w.1.1
      invFun := fun u ↦
        if h : u ∈ V₁ then Sum.inl ⟨u, h⟩
        else Sum.inr ⟨⟨u, (hV_union.symm ▸ Set.mem_univ u).resolve_left h⟩,
          fun h' ↦ h (by have hv : u = x := congrArg Subtype.val h'; exact hv ▸ hx₁),
          fun h' ↦ h (by have hv : u = y := congrArg Subtype.val h'; exact hv ▸ hy₁)⟩
      left_inv := fun s ↦ by
        cases s with
        | inl u => simp [u.2]
        | inr w => simp [hW₂_nV₁ w]
      right_inv := fun u ↦ by
        by_cases h : u ∈ V₁ <;> simp [h] }
  have hadj_e : ∀ a b : V₁ ⊕ W₂, M_g.toSimpleGraph.Adj a b ↔ G.Adj (e a) (e b) := by
    intro a b
    rw [hadj_g]
    cases a with
    | inl u =>
      cases b with
      | inl w => simp [e, hG₁]
      | inr w =>
        simp only [e, hG₂]
        constructor
        · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h
        · intro hadj
          have hu_in : u.1 ∈ V₁ ∩ V₂ := by
            refine ⟨u.2, ?_⟩
            by_contra hu2
            exact hV_sep.2 ⟨u.2, hu2⟩ ⟨w.1.2, hW₂_nV₁ w⟩ hadj
          rw [hV_inter] at hu_in
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_in
          rcases hu_in with h | h
          · exact Or.inl ⟨Subtype.ext h, by simpa [x₂, ← h] using hadj⟩
          · exact Or.inr ⟨Subtype.ext h, by simpa [y₂, ← h] using hadj⟩
    | inr u =>
      cases b with
      | inl w =>
        simp only [e, hG₂]
        constructor
        · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h
        · intro hadj
          have hw_in : w.1 ∈ V₁ ∩ V₂ := by
            refine ⟨w.2, ?_⟩
            by_contra hw2
            exact hV_sep.2 ⟨w.2, hw2⟩ ⟨u.1.2, hW₂_nV₁ u⟩ hadj.symm
          rw [hV_inter] at hw_in
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw_in
          rcases hw_in with h | h
          · exact Or.inl ⟨Subtype.ext h, by simpa [x₂, ← h] using hadj⟩
          · exact Or.inr ⟨Subtype.ext h, by simpa [y₂, ← h] using hadj⟩
      | inr w => simp [e, hG₂]
  let toV : V₂ → V₁ ⊕ W₂ := fun v ↦
    if hx : v = x₂ then Sum.inl x₁
    else if hy : v = y₂ then Sum.inl y₁
    else Sum.inr ⟨v, hx, hy⟩
  have he_toV : ∀ v : V₂, e (toV v) = v.1 := fun v ↦ by
    dsimp [toV, e]
    split_ifs with hx hy
    · exact (congrArg Subtype.val hx).symm
    · exact (congrArg Subtype.val hy).symm
    · rfl
  have hC_map : (Sum.inl x₁ :: B'.map toV ++ Sum.inl y₁ :: A'.map Sum.inl).map e =
      C.rotate r := by
    rw [hCr_eq]
    simp only [List.cons_append, List.map_cons, List.map_append, List.map_map]
    congr 1
    congr 1
    · refine List.ext_get (by simp [B']) fun i h1 h2 ↦ ?_
      simp [B', Function.comp, he_toV]
    · congr 1
      refine List.ext_get (by simp [A']) fun i h1 h2 ↦ ?_
      simp [A', e]
  obtain ⟨D, _, _, M, hP, hS, hG, hFr⟩ :=
    exists_map_reindex M_g hP_g hS_g e hadj_e hF_g hC_map
  exact ⟨D, inferInstance, inferInstance, M, hP, hS, hG, hasFaceCycle_of_rotate hpos r hFr⟩

/-! ### Section 4: Case 4 — Wheel Center Deletion and 4-Gon Face Gluing -/

/-- Next index mod 4 on `Fin 4`. -/
private def next4 : Fin 4 → Fin 4
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0

private lemma next4_surj : Function.Surjective next4 := by
  intro j; fin_cases j
  · exact ⟨3, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- Auxiliary: eliminating diagonals `u₁—u₃` and `u₂—u₄` from a connected graph containing
the 4-cycle `u₁—u₂—u₃—u₄—u₁` preserves connectedness. -/
private lemma connected_delete_diags {B : Type u} {G_B : SimpleGraph B}
    (hconn : G_B.Connected) (u₁ u₂ u₃ u₄ : B)
    (h12 : G_B.Adj u₁ u₂) (h23 : G_B.Adj u₂ u₃)
    (h34 : G_B.Adj u₃ u₄) (h41 : G_B.Adj u₄ u₁)
    (d12 : u₁ ≠ u₂) (d13 : u₁ ≠ u₃) (d14 : u₁ ≠ u₄)
    (d23 : u₂ ≠ u₃) (d24 : u₂ ≠ u₄) (d34 : u₃ ≠ u₄) :
    let G_c : SimpleGraph B :=
      { Adj := fun a b ↦ G_B.Adj a b ∧
          ¬ ((a = u₁ ∧ b = u₃) ∨ (a = u₃ ∧ b = u₁) ∨
             (a = u₂ ∧ b = u₄) ∨ (a = u₄ ∧ b = u₂))
        symm := ⟨fun _ _ ⟨hab, hnd⟩ ↦ ⟨hab.symm, by tauto⟩⟩
        loopless := ⟨fun a ⟨h, _⟩ ↦ G_B.loopless.irrefl a h⟩ }
    G_c.Connected := by
  intro G_c
  have hc12 : G_c.Adj u₁ u₂ := ⟨h12, by
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact d23 h
    · exact d13 h
    · exact d12 h
    · exact d14 h⟩
  have hc23 : G_c.Adj u₂ u₃ := ⟨h23, by
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
    · exact d12.symm h
    · exact d23 h
    · exact d34 h
    · exact d24 h⟩
  have hc34 : G_c.Adj u₃ u₄ := ⟨h34, by
    rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact d13.symm h
    · exact d14.symm h
    · exact d23.symm h
    · exact d34 h⟩
  have hc41 : G_c.Adj u₄ u₁ := ⟨h41, by
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
    · exact d14.symm h
    · exact d34.symm h
    · exact d24.symm h
    · exact d12 h⟩
  have hstep : ∀ a b : B, G_B.Adj a b → G_c.Reachable a b := fun a b hab ↦ by
    by_cases hdiag : (a = u₁ ∧ b = u₃) ∨ (a = u₃ ∧ b = u₁) ∨
        (a = u₂ ∧ b = u₄) ∨ (a = u₄ ∧ b = u₂)
    · rcases hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc12.reachable.trans hc23.reachable
      · exact hc23.symm.reachable.trans hc12.symm.reachable
      · exact hc23.reachable.trans hc34.reachable
      · exact hc34.symm.reachable.trans hc23.symm.reachable
    · exact (show G_c.Adj a b from ⟨hab, hdiag⟩).reachable
  refine (connected_iff G_c).mpr ⟨fun a b ↦ ?_, ⟨u₁⟩⟩
  obtain ⟨p⟩ := hconn a b
  induction p with
  | nil => exact .refl _
  | @cons _ _ _ hab _ ih => exact (hstep _ _ hab).trans ih

/-- Length, nodup, and hub-avoidance properties of lifting `C` into `Option A`. -/
private lemma cycleOption_props {U : Type u} {G : SimpleGraph U} {C : List U} (hC : G.HasCycle C)
    {A : Set U} (hCA : ∀ u ∈ C, u ∈ A) :
    3 ≤ (C.pmap (fun u hu ↦ (some ⟨u, hu⟩ : Option A)) hCA).length ∧
      (C.pmap (fun u hu ↦ (some ⟨u, hu⟩ : Option A)) hCA).Nodup ∧
      (none : Option A) ∉ C.pmap (fun u hu ↦ (some ⟨u, hu⟩ : Option A)) hCA :=
  ⟨by rw [List.length_pmap]; exact hC.1,
    List.Nodup.pmap (fun _ _ _ _ h ↦ congrArg Subtype.val (Option.some.inj h)) hC.2.1,
    fun h ↦ by obtain ⟨_, _, h'⟩ := List.mem_pmap.mp h; cases h'⟩

/-- Verify that the four rim vertices appear in cyclic order around the wheel hub `none` in
`M_A`. -/
private lemma fourSepWheel_rim_order {U : Type u} [DecidableEq U]
    {G : SimpleGraph U} {C : List U} (hC : G.HasCycle C)
    {A B : Set U} [Fintype A] (hCA : ∀ u ∈ C, u ∈ A)
    {w₁ w₂ w₃ w₄ : U}
    (hw1 : w₁ ∈ A ∩ B) (hw2 : w₂ ∈ A ∩ B)
    (hw3 : w₃ ∈ A ∩ B) (hw4 : w₄ ∈ A ∩ B)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄)
    {D_A : Type} [Fintype D_A] [DecidableEq D_A]
    (M_A : CombMap (Option A) D_A)
    (hP_A : M_A.IsPlanar) (hS_A : M_A.IsSimple) (hconn_A : M_A.toSimpleGraph.Connected)
    (hG_A : M_A.toSimpleGraph = SimpleGraph.fromRel (fun a b : Option A ↦
      match a, b with
      | some x, some y => G.Adj x.1 y.1 ∨
          (x.1 = w₁ ∧ y.1 = w₂) ∨ (x.1 = w₂ ∧ y.1 = w₃) ∨
          (x.1 = w₃ ∧ y.1 = w₄) ∨ (x.1 = w₄ ∧ y.1 = w₁)
      | none, some y => y.1 ∈ ({w₁, w₂, w₃, w₄} : Set U)
      | some x, none => x.1 ∈ ({w₁, w₂, w₃, w₄} : Set U)
      | none, none => False))
    (hF_A : M_A.HasFaceCycle (C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA)) :
    ∃ e : Fin 4 → D_A,
      (∀ i : Fin 4, M_A.src (e i) = none) ∧
      (M_A.σ (e 0) = e 1 ∧ M_A.σ (e 1) = e 2 ∧ M_A.σ (e 2) = e 3 ∧ M_A.σ (e 3) = e 0) ∧
      Function.Injective e ∧
      Function.Injective (fun i : Fin 4 ↦ M_A.tgt (e i)) ∧
      M_A.tgt (e 0) = some ⟨w₁, hw1.1⟩ ∧
      M_A.tgt (e 2) = some ⟨w₃, hw3.1⟩ ∧
      ((M_A.tgt (e 1) = some ⟨w₂, hw2.1⟩ ∧ M_A.tgt (e 3) = some ⟨w₄, hw4.1⟩) ∨
       (M_A.tgt (e 1) = some ⟨w₄, hw4.1⟩ ∧ M_A.tgt (e 3) = some ⟨w₂, hw2.1⟩)) := by
  classical
  obtain ⟨h3_A, hnd_A, _⟩ := cycleOption_props hC hCA
  obtain ⟨d_out_A, _⟩ := hF_A
  let _ : Nonempty D_A := ⟨d_out_A⟩
  have hno_A := M_A.noIsolated_of_faceCycle hconn_A h3_A hnd_A
  let wA0 : Option A := some ⟨w₁, hw1.1⟩
  let wA1 : Option A := some ⟨w₂, hw2.1⟩
  let wA2 : Option A := some ⟨w₃, hw3.1⟩
  let wA3 : Option A := some ⟨w₄, hw4.1⟩
  have hwA_ne01 : wA0 ≠ wA1 := fun h ↦ h12 (congrArg Subtype.val (Option.some.inj h))
  have hwA_ne02 : wA0 ≠ wA2 := fun h ↦ h13 (congrArg Subtype.val (Option.some.inj h))
  have hwA_ne03 : wA0 ≠ wA3 := fun h ↦ h14 (congrArg Subtype.val (Option.some.inj h))
  have hwA_ne12 : wA1 ≠ wA2 := fun h ↦ h23 (congrArg Subtype.val (Option.some.inj h))
  have hwA_ne13 : wA1 ≠ wA3 := fun h ↦ h24 (congrArg Subtype.val (Option.some.inj h))
  have hwA_ne23 : wA2 ≠ wA3 := fun h ↦ h34 (congrArg Subtype.val (Option.some.inj h))
  have hadj_hub : ∀ z : Option A, M_A.toSimpleGraph.Adj none z ↔
      z = wA0 ∨ z = wA1 ∨ z = wA2 ∨ z = wA3 := fun z ↦ by
    rw [hG_A]
    cases z with
    | none => simp
    | some a =>
      simp only [SimpleGraph.fromRel_adj, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        or_self, Set.mem_insert_iff, Set.mem_singleton_iff, wA0, wA1, wA2, wA3,
        Option.some.injEq, Subtype.ext_iff]
  have hrim01 : M_A.toSimpleGraph.Adj wA0 wA1 := by
    rw [hG_A]; exact ⟨hwA_ne01, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hrim12 : M_A.toSimpleGraph.Adj wA1 wA2 := by
    rw [hG_A]; exact ⟨hwA_ne12, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hrim23 : M_A.toSimpleGraph.Adj wA2 wA3 := by
    rw [hG_A]; exact ⟨hwA_ne23, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  have hrim30 : M_A.toSimpleGraph.Adj wA3 wA0 := by
    rw [hG_A]; exact ⟨hwA_ne03.symm, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  obtain ⟨d_hub, hhub_src, hhub_tgt⟩ :=
    M_A.exists_dart_of_adj ((hadj_hub wA0).mpr (Or.inl rfl))
  obtain ⟨deg, hdeg_pos, hpow_deg, hmin, hall_hub⟩ := M_A.exists_sigma_period d_hub
  have hsrc_pow : ∀ t, M_A.src ((M_A.σ ^ t) d_hub) = none := fun t ↦ by
    rw [M_A.src_σ_pow, hhub_src]
  have htgt_in : ∀ t,
      M_A.tgt ((M_A.σ ^ t) d_hub) ∈ ({wA0, wA1, wA2, wA3} : Finset (Option A)) :=
    fun t ↦ by
      have hadj : M_A.toSimpleGraph.Adj none (M_A.tgt ((M_A.σ ^ t) d_hub)) :=
        ⟨by rw [← hsrc_pow t]; exact hS_A.1 _, (M_A.σ ^ t) d_hub, hsrc_pow t, rfl⟩
      have h4 := (hadj_hub _).mp hadj
      simpa using h4
  have hdeg_eq4 : deg = 4 := by
    let f : Fin deg → ({wA0, wA1, wA2, wA3} : Finset (Option A)) :=
      fun t ↦ ⟨M_A.tgt ((M_A.σ ^ t.1) d_hub), htgt_in t.1⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun i j hij ↦ Fin.ext (M_A.tgt_σ_pow_injective hS_A d_hub hmin i.2 j.2
          (congrArg Subtype.val hij)), fun ⟨z, hz⟩ ↦ ?_⟩
      have hz' : z = wA0 ∨ z = wA1 ∨ z = wA2 ∨ z = wA3 := by simpa using hz
      obtain ⟨d, hds, hdt⟩ := M_A.exists_dart_of_adj ((hadj_hub z).mpr hz')
      obtain ⟨t, ht, htd⟩ := (hall_hub d).mp (hds.trans hhub_src.symm)
      exact ⟨⟨t, ht⟩, Subtype.ext (by dsimp [f]; rw [htd, hdt])⟩
    have hcard_finset : ({wA0, wA1, wA2, wA3} : Finset (Option A)).card = 4 := by
      simp [hwA_ne01, hwA_ne02, hwA_ne03, hwA_ne12, hwA_ne13, hwA_ne23]
    have hc := Fintype.card_congr (Equiv.ofBijective f hf_bij)
    rw [Fintype.card_fin, Fintype.card_coe, hcard_finset] at hc
    exact hc
  let e : Fin 4 → D_A := fun i ↦ (M_A.σ ^ i.1) d_hub
  have hsrc_e : ∀ i : Fin 4, M_A.src (e i) = none := fun i ↦ hsrc_pow i.1
  have hσ_e : M_A.σ (e 0) = e 1 ∧ M_A.σ (e 1) = e 2 ∧
      M_A.σ (e 2) = e 3 ∧ M_A.σ (e 3) = e 0 := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · change M_A.σ ((M_A.σ ^ 1) d_hub) = (M_A.σ ^ 2) d_hub
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · change M_A.σ ((M_A.σ ^ 2) d_hub) = (M_A.σ ^ 3) d_hub
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · change M_A.σ ((M_A.σ ^ 3) d_hub) = (M_A.σ ^ 0) d_hub
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show 3 + 1 = deg by omega, hpow_deg, pow_zero,
        Equiv.Perm.one_apply]
  have hσ_next : ∀ i : Fin 4, M_A.σ (e i) = e (next4 i) := fun i ↦ by
    fin_cases i <;> simp [next4, hσ_e]
  have he_tgt_inj : Function.Injective (fun i : Fin 4 ↦ M_A.tgt (e i)) := fun i j hij ↦
    Fin.ext (M_A.tgt_σ_pow_injective hS_A d_hub hmin (by omega) (by omega) hij)
  have he_inj : Function.Injective e := fun i j hij ↦ he_tgt_inj (congrArg M_A.tgt hij)
  have he0_tgt : M_A.tgt (e 0) = wA0 := by simpa [e] using hhub_tgt
  have hno_opp_adj : ∀ {u_opp : Option A}, M_A.tgt (e 2) = u_opp →
      M_A.toSimpleGraph.Adj wA0 u_opp →
      M_A.toSimpleGraph.Adj (M_A.tgt (e 1)) (M_A.tgt (e 3)) → False := by
    intro u_opp he2 hu_adj h13_adj
    have h0_none : M_A.toSimpleGraph.Adj none wA0 := (hadj_hub wA0).mpr (Or.inl rfl)
    have hu_none : M_A.toSimpleGraph.Adj u_opp none :=
      ((hadj_hub u_opp).mpr (by rw [← he2]; simpa [e] using htgt_in 2)).symm
    let p : M_A.toSimpleGraph.Walk none none :=
      .cons h0_none (.cons hu_adj (.cons hu_none .nil))
    have hne1 : (none : Option A) ≠ wA0 := h0_none.ne
    have hne2 : wA0 ≠ u_opp := hu_adj.ne
    have hne3 : u_opp ≠ none := hu_none.ne
    have hp_supp : p.support = [none, wA0, u_opp, none] := rfl
    have hp_edges : p.edges = [s(none, wA0), s(wA0, u_opp), s(u_opp, none)] := rfl
    have hp_cyc : p.IsCycle := by
      refine ⟨⟨?_, by simp [p]⟩, ?_⟩
      · simp [Walk.isTrail_def, hp_edges, hne1, hne2, hne3, hne1.symm, hne3.symm]
      · simp only [hp_supp, List.tail_cons, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, and_true]
        exact ⟨fun h ↦ h.elim hne2 (fun h' ↦ hne1 h'.symm), hne3, id⟩
    obtain ⟨Inside, _, hcross, hsep_p, hinter_p, _⟩ :=
      M_A.jordan_cycle_sep hconn_A hP_A hS_A hno_A (M_A.faceOf d_out_A) p hp_cyc
    have hface_σ : ∀ i : Fin 4,
        M_A.faceOf (M_A.α (e i)) = M_A.faceOf (e (next4 i)) := fun i ↦ by
      rw [← hσ_next i, ← M_A.faceOf_φ (M_A.α (e i)), M_A.φ_apply, M_A.α_invol]
    have h0_mem : s(M_A.src (e 0), M_A.tgt (e 0)) ∈ p.edges := by
      rw [hsrc_e 0, he0_tgt, hp_edges]; simp
    have h1_nmem : s(M_A.src (e 1), M_A.tgt (e 1)) ∉ p.edges := by
      rw [hsrc_e 1, hp_edges]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff]
      rintro ((⟨_, ht⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, ht⟩))
      · exact absurd (he_tgt_inj (ht.trans he0_tgt.symm)) (by decide)
      · exact hne1 h
      · exact hne1 h
      · exact hne3 h.symm
      · exact hne3 h.symm
      · exact absurd (he_tgt_inj (ht.trans he2.symm)) (by decide)
    have h3_nmem : s(M_A.src (e 3), M_A.tgt (e 3)) ∉ p.edges := by
      rw [hsrc_e 3, hp_edges]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff]
      rintro ((⟨_, ht⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, ht⟩))
      · exact absurd (he_tgt_inj (ht.trans he0_tgt.symm)) (by decide)
      · exact hne1 h
      · exact hne1 h
      · exact hne3 h.symm
      · exact hne3 h.symm
      · exact absurd (he_tgt_inj (ht.trans he2.symm)) (by decide)
    have hf0 : M_A.faceOf (e 0) ∈ Inside ↔ M_A.faceOf (e 1) ∉ Inside := by
      have h := hface_σ 0; simp only [next4] at h
      rw [← h]; exact (hcross (e 0)).mpr h0_mem
    have hf1 : M_A.faceOf (e 1) ∈ Inside ↔ M_A.faceOf (e 2) ∈ Inside := by
      have h := hface_σ 1; simp only [next4] at h
      rw [← h]; have := (hcross (e 1)).not.mpr h1_nmem; tauto
    have hf3 : M_A.faceOf (e 3) ∈ Inside ↔ M_A.faceOf (e 0) ∈ Inside := by
      have h := hface_σ 3; simp only [next4] at h
      rw [← h]; have := (hcross (e 3)).not.mpr h3_nmem; tauto
    have hdiff20 : M_A.faceOf (e 2) ∈ Inside ↔ M_A.faceOf (e 0) ∉ Inside := by tauto
    have h1_not_inter : M_A.tgt (e 1) ∉
        ({v | ∃ d : D_A, M_A.src d = v ∧ M_A.faceOf d ∉ Inside} ∩
         {v | ∃ d : D_A, M_A.src d = v ∧ M_A.faceOf d ∈ Inside}) := by
      rw [hinter_p]; simp only [Set.mem_ofPred_eq, hp_supp, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro (h | h | h | h)
      · exact hS_A.1 (e 1) (by rw [hsrc_e 1, h])
      · exact absurd (he_tgt_inj (h.trans he0_tgt.symm)) (by decide)
      · exact absurd (he_tgt_inj (h.trans he2.symm)) (by decide)
      · exact hS_A.1 (e 1) (by rw [hsrc_e 1, h])
    have h3_not_inter : M_A.tgt (e 3) ∉
        ({v | ∃ d : D_A, M_A.src d = v ∧ M_A.faceOf d ∉ Inside} ∩
         {v | ∃ d : D_A, M_A.src d = v ∧ M_A.faceOf d ∈ Inside}) := by
      rw [hinter_p]; simp only [Set.mem_ofPred_eq, hp_supp, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro (h | h | h | h)
      · exact hS_A.1 (e 3) (by rw [hsrc_e 3, h])
      · exact absurd (he_tgt_inj (h.trans he0_tgt.symm)) (by decide)
      · exact absurd (he_tgt_inj (h.trans he2.symm)) (by decide)
      · exact hS_A.1 (e 3) (by rw [hsrc_e 3, h])
    have hsrc_α1 : M_A.src (M_A.α (e 1)) = M_A.tgt (e 1) := M_A.src_α (e 1)
    have hsrc_α3 : M_A.src (M_A.α (e 3)) = M_A.tgt (e 3) := M_A.src_α (e 3)
    by_cases h2in : M_A.faceOf (e 2) ∈ Inside
    · have h0out : M_A.faceOf (e 0) ∉ Inside := hdiff20.mp h2in
      have h1in : M_A.tgt (e 1) ∈ {v | ∃ d : D_A, M_A.src d = v ∧ M_A.faceOf d ∈ Inside} :=
        ⟨M_A.α (e 1), hsrc_α1, by rw [hface_σ 1]; exact h2in⟩
      have h3out : M_A.tgt (e 3) ∈ {v | ∃ d : D_A, M_A.src d = v ∧ M_A.faceOf d ∉ Inside} :=
        ⟨M_A.α (e 3), hsrc_α3, by rw [hface_σ 3]; exact h0out⟩
      exact hsep_p.2 ⟨h3out, fun h ↦ h3_not_inter ⟨h3out, h⟩⟩
        ⟨h1in, fun h ↦ h1_not_inter ⟨h, h1in⟩⟩ h13_adj.symm
    · have h0in : M_A.faceOf (e 0) ∈ Inside := by tauto
      have h1out : M_A.tgt (e 1) ∈ {v | ∃ d : D_A, M_A.src d = v ∧ M_A.faceOf d ∉ Inside} :=
        ⟨M_A.α (e 1), hsrc_α1, by rw [hface_σ 1]; exact h2in⟩
      have h3in : M_A.tgt (e 3) ∈ {v | ∃ d : D_A, M_A.src d = v ∧ M_A.faceOf d ∈ Inside} :=
        ⟨M_A.α (e 3), hsrc_α3, by rw [hface_σ 3]; exact h0in⟩
      exact hsep_p.2 ⟨h1out, fun h ↦ h1_not_inter ⟨h1out, h⟩⟩
        ⟨h3in, fun h ↦ h3_not_inter ⟨h, h3in⟩⟩ h13_adj
  have he_mem : ∀ i : Fin 4, M_A.tgt (e i) = wA0 ∨ M_A.tgt (e i) = wA1 ∨
      M_A.tgt (e i) = wA2 ∨ M_A.tgt (e i) = wA3 := fun i ↦ by simpa using htgt_in i.1
  have he2_tgt : M_A.tgt (e 2) = wA2 := by
    rcases he_mem 2 with h0 | h1 | h2 | h3
    · exact absurd (he_tgt_inj (h0.trans he0_tgt.symm)) (by decide)
    · exfalso
      have h13_set : (M_A.tgt (e 1) = wA2 ∧ M_A.tgt (e 3) = wA3) ∨
          (M_A.tgt (e 1) = wA3 ∧ M_A.tgt (e 3) = wA2) := by
        rcases he_mem 1 with ha | ha | ha | ha <;> rcases he_mem 3 with hb | hb | hb | hb
        all_goals first
          | exact absurd (he_tgt_inj (ha.trans he0_tgt.symm)) (by decide)
          | exact absurd (he_tgt_inj (hb.trans he0_tgt.symm)) (by decide)
          | exact absurd (he_tgt_inj (ha.trans h1.symm)) (by decide)
          | exact absurd (he_tgt_inj (hb.trans h1.symm)) (by decide)
          | exact absurd (he_tgt_inj (ha.trans hb.symm)) (by decide)
          | exact Or.inl ⟨ha, hb⟩
          | exact Or.inr ⟨ha, hb⟩
      exact hno_opp_adj h1 hrim01 (h13_set.elim (fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ hrim23)
        (fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ hrim23.symm))
    · exact h2
    · exfalso
      have h13_set : (M_A.tgt (e 1) = wA1 ∧ M_A.tgt (e 3) = wA2) ∨
          (M_A.tgt (e 1) = wA2 ∧ M_A.tgt (e 3) = wA1) := by
        rcases he_mem 1 with ha | ha | ha | ha <;> rcases he_mem 3 with hb | hb | hb | hb
        all_goals first
          | exact absurd (he_tgt_inj (ha.trans he0_tgt.symm)) (by decide)
          | exact absurd (he_tgt_inj (hb.trans he0_tgt.symm)) (by decide)
          | exact absurd (he_tgt_inj (ha.trans h3.symm)) (by decide)
          | exact absurd (he_tgt_inj (hb.trans h3.symm)) (by decide)
          | exact absurd (he_tgt_inj (ha.trans hb.symm)) (by decide)
          | exact Or.inl ⟨ha, hb⟩
          | exact Or.inr ⟨ha, hb⟩
      exact hno_opp_adj h3 hrim30.symm (h13_set.elim (fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ hrim12)
        (fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ hrim12.symm))
  have horient : (M_A.tgt (e 1) = wA1 ∧ M_A.tgt (e 3) = wA3) ∨
      (M_A.tgt (e 1) = wA3 ∧ M_A.tgt (e 3) = wA1) := by
    rcases he_mem 1 with ha | ha | ha | ha <;> rcases he_mem 3 with hb | hb | hb | hb
    all_goals first
      | exact absurd (he_tgt_inj (ha.trans he0_tgt.symm)) (by decide)
      | exact absurd (he_tgt_inj (hb.trans he0_tgt.symm)) (by decide)
      | exact absurd (he_tgt_inj (ha.trans he2_tgt.symm)) (by decide)
      | exact absurd (he_tgt_inj (hb.trans he2_tgt.symm)) (by decide)
      | exact absurd (he_tgt_inj (ha.trans hb.symm)) (by decide)
      | exact Or.inl ⟨ha, hb⟩
      | exact Or.inr ⟨ha, hb⟩
  exact ⟨e, hsrc_e, hσ_e, he_inj, he_tgt_inj, he0_tgt, he2_tgt, horient⟩

/-- Verify that all four wheel triangles around `none` are faces of `M_A`. -/
private lemma fourSepWheel_hub_faces {U : Type u} [DecidableEq U]
    {G : SimpleGraph U} {C : List U}
    (hC : G.HasCycle C)
    (hdeg4 : ∀ v : U, v ∉ C → 4 ≤ (G.neighborSet v).encard)
    {A B : Set U} [Fintype A]
    (hsep : G.IsSeparation A B) (hCA : ∀ u ∈ C, u ∈ A)
    {w₁ w₂ w₃ w₄ : U}
    (hw1 : w₁ ∈ A ∩ B) (hw2 : w₂ ∈ A ∩ B)
    (hw3 : w₃ ∈ A ∩ B) (hw4 : w₄ ∈ A ∩ B)
    (h12 : w₁ ≠ w₂) (h14 : w₁ ≠ w₄) (h23 : w₂ ≠ w₃) (h34 : w₃ ≠ w₄)
    (hAB_eq : A ∩ B = {w₁, w₂, w₃, w₄})
    {D_A : Type} [Fintype D_A] [DecidableEq D_A]
    (M_A : CombMap (Option A) D_A)
    (hP_A : M_A.IsPlanar) (hS_A : M_A.IsSimple) (hconn_A : M_A.toSimpleGraph.Connected)
    (hG_A : M_A.toSimpleGraph = SimpleGraph.fromRel (fun a b : Option A ↦
      match a, b with
      | some x, some y => G.Adj x.1 y.1 ∨
          (x.1 = w₁ ∧ y.1 = w₂) ∨ (x.1 = w₂ ∧ y.1 = w₃) ∨
          (x.1 = w₃ ∧ y.1 = w₄) ∨ (x.1 = w₄ ∧ y.1 = w₁)
      | none, some y => y.1 ∈ ({w₁, w₂, w₃, w₄} : Set U)
      | some x, none => x.1 ∈ ({w₁, w₂, w₃, w₄} : Set U)
      | none, none => False))
    (hF_A : M_A.HasFaceCycle (C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA))
    (hw4_A : M_A.toSimpleGraph.WeakFourConn (C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA))
    (e : Fin 4 → D_A)
    (hsrc_e : ∀ i : Fin 4, M_A.src (e i) = none)
    (hσ_e : M_A.σ (e 0) = e 1 ∧ M_A.σ (e 1) = e 2 ∧ M_A.σ (e 2) = e 3 ∧ M_A.σ (e 3) = e 0)
    (he_inj : Function.Injective e)
    (he_tgt_inj : Function.Injective (fun i : Fin 4 ↦ M_A.tgt (e i)))
    (he0_tgt : M_A.tgt (e 0) = some ⟨w₁, hw1.1⟩)
    (he2_tgt : M_A.tgt (e 2) = some ⟨w₃, hw3.1⟩)
    (horient : (M_A.tgt (e 1) = some ⟨w₂, hw2.1⟩ ∧ M_A.tgt (e 3) = some ⟨w₄, hw4.1⟩) ∨
      (M_A.tgt (e 1) = some ⟨w₄, hw4.1⟩ ∧ M_A.tgt (e 3) = some ⟨w₂, hw2.1⟩)) :
    ∀ j : Fin 4, (M_A.φ ^ 3) (e j) = e j := by
  classical
  let C_A : List (Option A) := C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA
  obtain ⟨h3_A, hnd_A, _⟩ := cycleOption_props hC hCA
  obtain ⟨d_out_A, hfc_A⟩ := hF_A
  let _ : Nonempty D_A := ⟨d_out_A⟩
  have hno_A := M_A.noIsolated_of_faceCycle hconn_A h3_A hnd_A
  let wA0 : Option A := some ⟨w₁, hw1.1⟩
  let wA1 : Option A := some ⟨w₂, hw2.1⟩
  let wA2 : Option A := some ⟨w₃, hw3.1⟩
  let wA3 : Option A := some ⟨w₄, hw4.1⟩
  have hrim01 : M_A.toSimpleGraph.Adj wA0 wA1 := by
    rw [hG_A]; exact ⟨fun h ↦ h12 (congrArg Subtype.val (Option.some.inj h)),
      Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hrim12 : M_A.toSimpleGraph.Adj wA1 wA2 := by
    rw [hG_A]; exact ⟨fun h ↦ h23 (congrArg Subtype.val (Option.some.inj h)),
      Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hrim23 : M_A.toSimpleGraph.Adj wA2 wA3 := by
    rw [hG_A]; exact ⟨fun h ↦ h34 (congrArg Subtype.val (Option.some.inj h)),
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  have hrim30 : M_A.toSimpleGraph.Adj wA3 wA0 := by
    rw [hG_A]; exact ⟨fun h ↦ h14.symm (congrArg Subtype.val (Option.some.inj h)),
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  have hσ_next : ∀ i : Fin 4, M_A.σ (e i) = e (next4 i) := fun i ↦ by
    fin_cases i
    · exact hσ_e.1
    · exact hσ_e.2.1
    · exact hσ_e.2.2.1
    · exact hσ_e.2.2.2
  have hconsec_adj : ∀ i : Fin 4,
      M_A.toSimpleGraph.Adj (M_A.tgt (e i)) (M_A.tgt (e (next4 i))) := by
    intro i
    rcases horient with ⟨he1, he3⟩ | ⟨he1, he3⟩
    · fin_cases i
      · change M_A.toSimpleGraph.Adj (M_A.tgt (e 0)) (M_A.tgt (e 1))
        rw [he0_tgt, he1]; exact hrim01
      · change M_A.toSimpleGraph.Adj (M_A.tgt (e 1)) (M_A.tgt (e 2))
        rw [he1, he2_tgt]; exact hrim12
      · change M_A.toSimpleGraph.Adj (M_A.tgt (e 2)) (M_A.tgt (e 3))
        rw [he2_tgt, he3]; exact hrim23
      · change M_A.toSimpleGraph.Adj (M_A.tgt (e 3)) (M_A.tgt (e 0))
        rw [he3, he0_tgt]; exact hrim30
    · fin_cases i
      · change M_A.toSimpleGraph.Adj (M_A.tgt (e 0)) (M_A.tgt (e 1))
        rw [he0_tgt, he1]; exact hrim30.symm
      · change M_A.toSimpleGraph.Adj (M_A.tgt (e 1)) (M_A.tgt (e 2))
        rw [he1, he2_tgt]; exact hrim23.symm
      · change M_A.toSimpleGraph.Adj (M_A.tgt (e 2)) (M_A.tgt (e 3))
        rw [he2_tgt, he3]; exact hrim12.symm
      · change M_A.toSimpleGraph.Adj (M_A.tgt (e 3)) (M_A.tgt (e 0))
        rw [he3, he0_tgt]; exact hrim01.symm
  intro j
  obtain ⟨i, rfl⟩ := next4_surj j
  have hxy : M_A.toSimpleGraph.Adj none (M_A.tgt (e i)) :=
    ⟨by rw [← hsrc_e i]; exact hS_A.1 _, e i, hsrc_e i, rfl⟩
  have hyz : M_A.toSimpleGraph.Adj (M_A.tgt (e i)) (M_A.tgt (e (next4 i))) := hconsec_adj i
  have hzx : M_A.toSimpleGraph.Adj (M_A.tgt (e (next4 i))) none :=
    SimpleGraph.Adj.symm
      ⟨by rw [← hsrc_e (next4 i)]; exact hS_A.1 _, e (next4 i), hsrc_e (next4 i), rfl⟩
  have hempty : ∀ A' B' : Set (Option A), M_A.toSimpleGraph.IsSeparation A' B' →
      (∀ d : D_A, M_A.faceOf d = M_A.faceOf d_out_A → M_A.src d ∈ A') →
      A' ∩ B' = {none, M_A.tgt (e i), M_A.tgt (e (next4 i))} → B' \ A' = ∅ := by
    intro A' B' hsep' hfoutA hinter'
    have hCA' : ∀ z ∈ C_A, z ∈ A' := fun z hz ↦ by
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hz
      have hsrc := hfc_A.src_pow k
      rw [hk] at hsrc
      exact hsrc ▸ hfoutA ((M_A.φ ^ k.1) d_out_A) (M_A.faceOf_φ_pow k.1 d_out_A)
    have hAB3 : (A' ∩ B').encard ≤ 3 := by
      rw [hinter']
      exact encard_triple_le_three none (M_A.tgt (e i)) (M_A.tgt (e (next4 i)))
    have hsub := hw4_A A' B' hsep' hCA' hAB3
    ext z
    simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hzB
    by_contra hznA
    have hz_diff : z ∈ B' \ A' := ⟨hzB, hznA⟩
    have hN_sub : ∀ y : Option A, M_A.toSimpleGraph.Adj z y →
        y = none ∨ y = M_A.tgt (e i) ∨ y = M_A.tgt (e (next4 i)) := fun y hzy ↦ by
      have hyA : y ∈ A' := by
        by_contra hynA
        have hyB : y ∈ B' := (hsep'.1.symm ▸ Set.mem_univ y).resolve_left hynA
        exact hzy.ne (hsub hz_diff ⟨hyB, hynA⟩)
      have hyB : y ∈ B' := by
        by_contra hynB
        exact hsep'.2 ⟨hyA, hynB⟩ hz_diff hzy.symm
      have hy_in : y ∈ A' ∩ B' := ⟨hyA, hyB⟩
      rw [hinter'] at hy_in
      simpa using hy_in
    cases z with
    | none =>
      have : (none : Option A) ∈ A' ∩ B' := by rw [hinter']; simp
      exact hznA this.1
    | some a =>
      by_cases haAB : a.1 ∈ A ∩ B
      · rw [hAB_eq] at haAB
        have hsome_in : some a = wA0 ∨ some a = wA1 ∨ some a = wA2 ∨ some a = wA3 := by
          simpa [wA0, wA1, wA2, wA3, Subtype.ext_iff] using haAB
        obtain ⟨k, hk⟩ : ∃ k : Fin 4, M_A.tgt (e k) = some a := by
          rcases hsome_in with h | h | h | h
          · exact ⟨0, he0_tgt.trans h.symm⟩
          · rcases horient with ⟨h1, _⟩ | ⟨_, h3⟩
            · exact ⟨1, h1.trans h.symm⟩
            · exact ⟨3, h3.trans h.symm⟩
          · exact ⟨2, he2_tgt.trans h.symm⟩
          · rcases horient with ⟨_, h3⟩ | ⟨h1, _⟩
            · exact ⟨3, h3.trans h.symm⟩
            · exact ⟨1, h1.trans h.symm⟩
        have hki : k ≠ i := fun h ↦ by
          have : M_A.tgt (e i) ∈ A' ∩ B' := by rw [hinter']; simp
          exact hznA ((hk.symm.trans (congrArg (fun t ↦ M_A.tgt (e t)) h)) ▸ this.1)
        have hkni : k ≠ next4 i := fun h ↦ by
          have : M_A.tgt (e (next4 i)) ∈ A' ∩ B' := by rw [hinter']; simp
          exact hznA ((hk.symm.trans (congrArg (fun t ↦ M_A.tgt (e t)) h)) ▸ this.1)
        have hother : ∃ l : Fin 4, l ≠ i ∧ l ≠ next4 i ∧
            M_A.toSimpleGraph.Adj (M_A.tgt (e k)) (M_A.tgt (e l)) := by
          fin_cases i <;> fin_cases k
          all_goals first
            | exact absurd rfl hki
            | exact absurd rfl hkni
            | exact ⟨2, by decide, by decide, (hconsec_adj 2).symm⟩
            | exact ⟨3, by decide, by decide, hconsec_adj 2⟩
            | exact ⟨3, by decide, by decide, (hconsec_adj 3).symm⟩
            | exact ⟨0, by decide, by decide, hconsec_adj 3⟩
            | exact ⟨0, by decide, by decide, (hconsec_adj 0).symm⟩
            | exact ⟨1, by decide, by decide, hconsec_adj 0⟩
            | exact ⟨1, by decide, by decide, (hconsec_adj 1).symm⟩
            | exact ⟨2, by decide, by decide, hconsec_adj 1⟩
        obtain ⟨l, hli, hlni, hadj_kl⟩ := hother
        rcases hN_sub (M_A.tgt (e l)) (hk ▸ hadj_kl) with h0 | h1 | h2
        · exact hS_A.1 (e l) (by rw [hsrc_e l, h0])
        · exact hli (he_tgt_inj h1)
        · exact hlni (he_tgt_inj h2)
      · have ha_nC : a.1 ∉ C := fun h ↦
          hznA (hCA' (some a) (List.mem_pmap.mpr ⟨a.1, h, rfl⟩))
        obtain ⟨ui, hui⟩ : ∃ u : A, M_A.tgt (e i) = some u := by
          cases h : M_A.tgt (e i) with
          | none => exact absurd (hsrc_e i ▸ h.symm) (hS_A.1 (e i))
          | some u => exact ⟨u, rfl⟩
        obtain ⟨uni, huni⟩ : ∃ u : A, M_A.tgt (e (next4 i)) = some u := by
          cases h : M_A.tgt (e (next4 i)) with
          | none => exact absurd (hsrc_e (next4 i) ▸ h.symm) (hS_A.1 (e (next4 i)))
          | some u => exact ⟨u, rfl⟩
        have hN_G : G.neighborSet a.1 ⊆ {ui.1, uni.1} := fun y hay ↦ by
          have hyA : y ∈ A := by
            by_contra hynA
            have hyB : y ∈ B := (hsep.1.symm ▸ Set.mem_univ y).resolve_left hynA
            exact hsep.2 ⟨a.2, fun haB ↦ haAB ⟨a.2, haB⟩⟩ ⟨hyB, hynA⟩ hay
          have hadj_A : M_A.toSimpleGraph.Adj (some a) (some ⟨y, hyA⟩) := by
            rw [hG_A]; exact ⟨fun h ↦ hay.ne (congrArg Subtype.val (Option.some.inj h)),
              Or.inl (Or.inl hay)⟩
          rcases hN_sub (some ⟨y, hyA⟩) hadj_A with h0 | h1 | h2
          · cases h0
          · rw [hui] at h1; exact Or.inl (congrArg Subtype.val (Option.some.inj h1))
          · rw [huni] at h2; exact Or.inr (congrArg Subtype.val (Option.some.inj h2))
        have hcard2 : (G.neighborSet a.1).encard ≤ 2 :=
          (Set.encard_le_encard hN_G).trans (encard_pair_le_two ui.1 uni.1)
        exact absurd ((hdeg4 a.1 ha_nC).trans hcard2) (by decide)
  obtain ⟨d₀, htri0, _, hsrc0, hor0⟩ :=
    M_A.jordan_triangle_isFace hconn_A hP_A hS_A hno_A (M_A.faceOf d_out_A) hxy hyz hzx hempty
  have hprev_eq : M_A.σ (M_A.α ((M_A.φ ^ 2) d₀)) = d₀ := by
    rw [← M_A.φ_apply, ← Equiv.Perm.mul_apply, ← pow_succ']
    exact htri0
  have hprev_src : M_A.src (M_A.α ((M_A.φ ^ 2) d₀)) = none := by
    calc M_A.src (M_A.α ((M_A.φ ^ 2) d₀))
        = M_A.src (M_A.σ (M_A.α ((M_A.φ ^ 2) d₀))) := (M_A.src_σ _).symm
      _ = M_A.src d₀ := congrArg M_A.src hprev_eq
      _ = none := hsrc0
  have hprev_tgt : M_A.tgt (M_A.α ((M_A.φ ^ 2) d₀)) = M_A.tgt (M_A.φ d₀) := by
    rw [M_A.tgt_α, pow_two, Equiv.Perm.mul_apply, M_A.src_φ]
  rcases hor0 with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
  · exfalso
    have hd0 : d₀ = e i := hS_A.2 d₀ (e i) (hsrc0.trans (hsrc_e i).symm) ht1
    have hdp : M_A.α ((M_A.φ ^ 2) d₀) = e (next4 i) :=
      hS_A.2 _ (e (next4 i)) (hprev_src.trans (hsrc_e (next4 i)).symm) (hprev_tgt.trans ht2)
    rw [hdp, hd0, hσ_next] at hprev_eq
    have hbad : next4 (next4 i) = i := he_inj hprev_eq
    fin_cases i <;> simp [next4] at hbad
  · have hd0 : d₀ = e (next4 i) :=
      hS_A.2 d₀ (e (next4 i)) (hsrc0.trans (hsrc_e (next4 i)).symm) ht1
    exact hd0 ▸ htri0

private lemma exists_reindexVert_of_equiv {V : Type u} {W : Type u} {D : Type}
    {_ : Fintype V} [Fintype W] {_ : Fintype D}
    {_ : DecidableEq V} [DecidableEq W] {_ : DecidableEq D}
    (M : CombMap V D) (e : V ≃ W) :
    ∃ M' : CombMap W D,
      (M'.IsPlanar ↔ M.IsPlanar) ∧
      (M'.IsSimple ↔ M.IsSimple) ∧
      (∀ u v : W, M'.toSimpleGraph.Adj u v ↔ M.toSimpleGraph.Adj (e.symm u) (e.symm v)) ∧
      (∀ (C : List V) (d : D), M.IsFaceCycleAt C d → M'.IsFaceCycleAt (C.map e) d) := by
  refine ⟨M.reindexVert e, M.isPlanar_reindexVert e, isSimple_reindexVert M e,
    fun u v ↦ ?_, fun C d h ↦ h.reindexVert e⟩
  have h1 := (M.toSimpleGraphReindexIso e).map_rel_iff (a := e.symm u) (b := e.symm v)
  change (M.reindexVert e).toSimpleGraph.Adj (e (e.symm u)) (e (e.symm v)) ↔
    M.toSimpleGraph.Adj (e.symm u) (e.symm v) at h1
  rwa [e.apply_symm_apply, e.apply_symm_apply] at h1

/-- Glue the diagonal-stripped map `M_Bo` into the 4-gon face `F₁` of `M_A'`, reindex to `U`,
and trim non-`G` rim edges to recover a simple planar map for `G` with outer face cycle `C`. -/
private lemma fourSepWheel_glue_step {U : Type u} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} {C : List U} (hC : G.HasCycle C)
    {A B : Set U} [Fintype A] [Fintype B]
    (hsep : G.IsSeparation A B) (hCA : ∀ u ∈ C, u ∈ A)
    {D_A' D_B : Type} [Fintype D_A'] [Fintype D_B] [DecidableEq D_A'] [DecidableEq D_B]
    (M_A' : CombMap {x : Option A // x ≠ none} D_A')
    (hP_A' : M_A'.IsPlanar) (hS_A' : M_A'.IsSimple) (hconn_A' : M_A'.toSimpleGraph.Connected)
    (hG_A'_sub : ∀ (a b : A), G.Adj a.1 b.1 →
      M_A'.toSimpleGraph.Adj ⟨some a, Option.some_ne_none _⟩ ⟨some b, Option.some_ne_none _⟩)
    {F₁ : List {x : Option A // x ≠ none}} (hF₁_len : F₁.length = 4) (hF₁_nd : F₁.Nodup)
    {d_out' d_4 : D_A'}
    (hfc_out' : M_A'.IsFaceCycleAt
      ((C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA).pmap (fun u hu ↦ ⟨u, hu⟩)
        (fun _ hu h ↦ by obtain ⟨_, _, h'⟩ := List.mem_pmap.mp hu; cases h'.trans h))
      d_out')
    (hfc_4 : M_A'.IsFaceCycleAt F₁ d_4)
    (hface_ne : M_A'.faceOf d_out' ≠ M_A'.faceOf d_4)
    (G_Bc : SimpleGraph B) (hG_Bc_conn : G_Bc.Connected)
    (hG_Bc_sub : ∀ (u v : B), G.Adj u.1 v.1 → (u.1 ∉ A ∨ v.1 ∉ A) → G_Bc.Adj u v)
    (F₂ : List B) (hF₂_len : F₂.length = 4) (hF₂_nd : F₂.Nodup)
    (hF₂_set : ∀ u : B, u ∈ F₂ ↔ u.1 ∈ A ∩ B)
    (hF₂_match : ∀ i : Fin 4, (F₁.get ⟨i.1, by omega⟩).1.map Subtype.val =
      some (F₂.get ⟨i.1, by omega⟩).1)
    (hF₂_diag : ∀ i j : Fin 4, (i.1 + 1) % 4 ≠ j.1 → (j.1 + 1) % 4 ≠ i.1 →
      ¬ G_Bc.Adj (F₂.get ⟨i.1, by omega⟩) (F₂.get ⟨j.1, by omega⟩))
    (hF₂_rev_adj : ∀ i : Fin F₂.reverse.length,
      G_Bc.Adj (F₂.reverse.get i)
        (F₂.reverse.get
          ⟨(i.1 + 1) % F₂.reverse.length, Nat.mod_lt _ (by simp [hF₂_len])⟩))
    (M_Bo : CombMap B D_B) (hP_Bo : M_Bo.IsPlanar) (hS_Bo : M_Bo.IsSimple)
    (hG_Bc_le : G_Bc ≤ M_Bo.toSimpleGraph)
    (hF_Bo : M_Bo.HasFaceCycle F₂.reverse) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (M : CombMap U D),
      M.IsPlanar ∧ M.IsSimple ∧ M.toSimpleGraph = G ∧ M.HasFaceCycle C := by
  classical
  let VA' := {x : Option A // x ≠ none}
  let C_A : List (Option A) := C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA
  let C_A' : List VA' := C_A.pmap (fun u hu ↦ ⟨u, hu⟩)
    (fun _ hu h ↦ by obtain ⟨_, _, h'⟩ := List.mem_pmap.mp hu; cases h'.trans h)
  obtain ⟨D_Bc, _, _, M_Bc, hP_Bc, hS_Bc, hG_Bc, ⟨d₂, hfc₂⟩⟩ :=
    M_Bo.exists_deleteNonEdges hP_Bo hS_Bo hG_Bc_le (by simp [hF₂_len]) hF_Bo hF₂_rev_adj
  have hnochord : ∀ i j : Fin F₁.length,
      M_A'.toSimpleGraph.Adj (F₁.get i) (F₁.get j) →
      M_Bc.toSimpleGraph.Adj (F₂.get ⟨i.1, by omega⟩) (F₂.get ⟨j.1, by omega⟩) →
      (i.1 + 1) % F₁.length = j.1 ∨ (j.1 + 1) % F₁.length = i.1 := by
    intro i j _ h2
    by_contra hnot; push Not at hnot
    exact hF₂_diag ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      (by simpa [hF₁_len] using hnot.1) (by simpa [hF₁_len] using hnot.2) (hG_Bc ▸ h2)
  obtain ⟨D_g, _, _, M_g, emb, hP_g, hS_g, _, hface_g, _, hadj_g⟩ :=
    exists_glueAlongFaceCycle M_A' M_Bc hP_A' hS_A' hconn_A' hP_Bc hS_Bc
      (hG_Bc.symm ▸ hG_Bc_conn) (by omega) (hF₂_len.trans hF₁_len.symm)
      hF₁_nd hF₂_nd hfc_4 hfc₂ hnochord
  let optA : VA' → A := fun x ↦ x.1.get (Option.isSome_iff_ne_none.mpr x.2)
  let valA' : VA' → U := fun x ↦ (optA x).1
  have hvalA'_some : ∀ x : VA', x.1 = some (optA x) := fun x ↦ (Option.some_get _).symm
  have hvalA'_mem : ∀ x : VA', valA' x ∈ A := fun x ↦ (optA x).2
  have hvalA'_opt : ∀ x : VA', x.1.map Subtype.val = some (valA' x) := fun x ↦ by
    rw [hvalA'_some x]; rfl
  have hvalA'_inj : Function.Injective valA' := fun x y hxy ↦
    Subtype.ext (by rw [hvalA'_some x, hvalA'_some y]; exact congrArg some (Subtype.ext hxy))
  have hBnF₂_nA : ∀ b : {b : B // b ∉ F₂}, b.1.1 ∉ A := fun b hbA ↦
    b.2 ((hF₂_set b.1).mpr ⟨hbA, b.1.2⟩)
  let e_g : (VA' ⊕ {b : B // b ∉ F₂}) ≃ U :=
    { toFun := fun z ↦ match z with | Sum.inl x => valA' x | Sum.inr b => b.1.1
      invFun := fun u ↦
        if h : u ∈ A then Sum.inl ⟨some ⟨u, h⟩, Option.some_ne_none _⟩
        else Sum.inr ⟨⟨u, (hsep.1.symm ▸ Set.mem_univ u).resolve_left h⟩,
          fun hmem ↦ h ((hF₂_set _).mp hmem).1⟩
      left_inv := fun z ↦ by
        cases z with
        | inl x =>
          simp only [hvalA'_mem x, ↓reduceDIte]
          congr 1; apply Subtype.ext; exact (hvalA'_some x).symm
        | inr b => simp [hBnF₂_nA b]
      right_inv := fun u ↦ by
        by_cases h : u ∈ A <;> simp [valA', optA, h] }
  obtain ⟨M_pre, hP_iff, hS_iff, hadj_pre, hfc_pre⟩ := exists_reindexVert_of_equiv M_g e_g
  have hP_pre : M_pre.IsPlanar := hP_iff.mpr hP_g
  have hS_pre : M_pre.IsSimple := hS_iff.mpr hS_g
  have hG_le : G ≤ M_pre.toSimpleGraph := by
    intro u v huv
    rw [hadj_pre, hadj_g]
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · simp only [e_g, Equiv.coe_fn_symm_mk, huA, hvA, ↓reduceDIte]
      exact Or.inl (hG_A'_sub ⟨u, huA⟩ ⟨v, hvA⟩ huv)
    · simp only [e_g, Equiv.coe_fn_symm_mk, huA, hvA, ↓reduceDIte]
      have hvB : v ∈ B := (hsep.1.symm ▸ Set.mem_univ v).resolve_left hvA
      have huB : u ∈ B := by
        by_contra hunB; exact hsep.2 ⟨huA, hunB⟩ ⟨hvB, hvA⟩ huv
      have huF₂ : (⟨u, huB⟩ : B) ∈ F₂ := (hF₂_set ⟨u, huB⟩).mpr ⟨huA, huB⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp huF₂
      let i' : Fin F₁.length := ⟨i.1, by omega⟩
      refine ⟨i', ?_, ?_⟩
      · apply hvalA'_inj
        have hm := hF₂_match ⟨i.1, by omega⟩
        rw [hvalA'_opt] at hm
        have hget : F₂.get ⟨i.1, by omega⟩ = F₂.get i := rfl
        rw [hget, hi] at hm
        exact (Option.some.inj hm).trans rfl
      · rw [hG_Bc]
        have hget : F₂.get ⟨i'.1, by omega⟩ = ⟨u, huB⟩ := hi
        rw [hget]
        exact hG_Bc_sub ⟨u, huB⟩ ⟨v, hvB⟩ huv (Or.inr hvA)
    · simp only [e_g, Equiv.coe_fn_symm_mk, huA, hvA, ↓reduceDIte]
      have huB : u ∈ B := (hsep.1.symm ▸ Set.mem_univ u).resolve_left huA
      have hvB : v ∈ B := by
        by_contra hvnB; exact hsep.2 ⟨hvA, hvnB⟩ ⟨huB, huA⟩ huv.symm
      have hvF₂ : (⟨v, hvB⟩ : B) ∈ F₂ := (hF₂_set ⟨v, hvB⟩).mpr ⟨hvA, hvB⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hvF₂
      let i' : Fin F₁.length := ⟨i.1, by omega⟩
      refine ⟨i', ?_, ?_⟩
      · apply hvalA'_inj
        have hm := hF₂_match ⟨i.1, by omega⟩
        rw [hvalA'_opt] at hm
        have hget : F₂.get ⟨i.1, by omega⟩ = F₂.get i := rfl
        rw [hget, hi] at hm
        exact (Option.some.inj hm).trans rfl
      · rw [hG_Bc]
        have hget : F₂.get ⟨i'.1, by omega⟩ = ⟨v, hvB⟩ := hi
        rw [hget]
        exact hG_Bc_sub ⟨u, huB⟩ ⟨v, hvB⟩ huv (Or.inl huA)
    · simp only [e_g, Equiv.coe_fn_symm_mk, huA, hvA, ↓reduceDIte]
      rw [hG_Bc]
      exact hG_Bc_sub _ _ huv (Or.inl huA)
  have hF_pre : M_pre.HasFaceCycle C := by
    have hfc_glued := hface_g d_out' hface_ne C_A' hfc_out'
    have hfc_re := hfc_pre _ _ hfc_glued
    have hC_eq : (C_A'.map Sum.inl).map e_g = C := by
      rw [List.map_map]
      refine List.ext_get (by simp [C_A', C_A]) fun i h1 h2 ↦ ?_
      simp [C_A', C_A, e_g, valA', optA]
    exact ⟨emb ⟨d_out', hface_ne⟩, hC_eq ▸ hfc_re⟩
  exact M_pre.exists_deleteNonEdges hP_pre hS_pre hG_le hC.1 hF_pre hC.2.2

/-- Given the hub-deleted map `M_A'` with exposed 4-gon face `[s 0, s 3, s 2, s 1]` and the
interior map `M_B` on `B`, delete the two diagonals from `G_B`, orient `M_B` to match `s`, and
delegate to `fourSepWheel_glue_step`. -/
private lemma fourSepWheel_glue_B {U : Type u} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} {C : List U} (hC : G.HasCycle C)
    {A B : Set U} [Fintype A] [Fintype B]
    (hsep : G.IsSeparation A B) (hCA : ∀ u ∈ C, u ∈ A)
    {w₁ w₂ w₃ w₄ : U}
    (hw1 : w₁ ∈ A ∩ B) (hw2 : w₂ ∈ A ∩ B)
    (hw3 : w₃ ∈ A ∩ B) (hw4 : w₄ ∈ A ∩ B)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄)
    (hAB_eq : A ∩ B = {w₁, w₂, w₃, w₄})
    {D_A' D_B : Type} [Fintype D_A'] [Fintype D_B] [DecidableEq D_A'] [DecidableEq D_B]
    (M_A' : CombMap {x : Option A // x ≠ none} D_A')
    (hP_A' : M_A'.IsPlanar) (hS_A' : M_A'.IsSimple) (hconn_A' : M_A'.toSimpleGraph.Connected)
    (hG_A'_sub : ∀ (a b : A), G.Adj a.1 b.1 →
      M_A'.toSimpleGraph.Adj ⟨some a, Option.some_ne_none _⟩ ⟨some b, Option.some_ne_none _⟩)
    (s : Fin 4 → {x : Option A // x ≠ none}) (hs_inj : Function.Injective s)
    (hs0 : (s 0).1 = some ⟨w₁, hw1.1⟩) (hs2 : (s 2).1 = some ⟨w₃, hw3.1⟩)
    (horient : ((s 1).1 = some ⟨w₂, hw2.1⟩ ∧ (s 3).1 = some ⟨w₄, hw4.1⟩) ∨
      ((s 1).1 = some ⟨w₄, hw4.1⟩ ∧ (s 3).1 = some ⟨w₂, hw2.1⟩))
    {d_out' d_4 : D_A'}
    (hfc_out' : M_A'.IsFaceCycleAt
      ((C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA).pmap (fun u hu ↦ ⟨u, hu⟩)
        (fun _ hu h ↦ by obtain ⟨_, _, h'⟩ := List.mem_pmap.mp hu; cases h'.trans h))
      d_out')
    (hfc_4 : M_A'.IsFaceCycleAt [s 0, s 3, s 2, s 1] d_4)
    (hface_ne : M_A'.faceOf d_out' ≠ M_A'.faceOf d_4)
    (M_B : CombMap B D_B) (hP_B : M_B.IsPlanar) (hS_B : M_B.IsSimple)
    (hconn_B : M_B.toSimpleGraph.Connected)
    (hG_B : M_B.toSimpleGraph = SimpleGraph.fromRel (fun a b : B ↦
      G.Adj a.1 b.1 ∨
      (a.1 = w₁ ∧ b.1 = w₂) ∨ (a.1 = w₂ ∧ b.1 = w₃) ∨
      (a.1 = w₃ ∧ b.1 = w₄) ∨ (a.1 = w₄ ∧ b.1 = w₁)))
    (hF_B : M_B.HasFaceCycle
      [⟨w₁, hw1.2⟩, ⟨w₂, hw2.2⟩, ⟨w₃, hw3.2⟩, ⟨w₄, hw4.2⟩]) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (M : CombMap U D),
      M.IsPlanar ∧ M.IsSimple ∧ M.toSimpleGraph = G ∧ M.HasFaceCycle C := by
  classical
  let F₁ : List {x : Option A // x ≠ none} := [s 0, s 3, s 2, s 1]
  have hF₁_nd : F₁.Nodup := by
    simp only [F₁, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true]
    refine ⟨?_, ?_, ?_, id⟩
    · rintro (h | h | h) <;> exact absurd (hs_inj h) (by decide)
    · rintro (h | h) <;> exact absurd (hs_inj h) (by decide)
    · intro h; exact absurd (hs_inj h) (by decide)
  let b1 : B := ⟨w₁, hw1.2⟩
  let b2 : B := ⟨w₂, hw2.2⟩
  let b3 : B := ⟨w₃, hw3.2⟩
  let b4 : B := ⟨w₄, hw4.2⟩
  let C_B : List B := [b1, b2, b3, b4]
  have hb_ne12 : b1 ≠ b2 := fun h ↦ h12 (congrArg Subtype.val h)
  have hb_ne13 : b1 ≠ b3 := fun h ↦ h13 (congrArg Subtype.val h)
  have hb_ne14 : b1 ≠ b4 := fun h ↦ h14 (congrArg Subtype.val h)
  have hb_ne23 : b2 ≠ b3 := fun h ↦ h23 (congrArg Subtype.val h)
  have hb_ne24 : b2 ≠ b4 := fun h ↦ h24 (congrArg Subtype.val h)
  have hb_ne34 : b3 ≠ b4 := fun h ↦ h34 (congrArg Subtype.val h)
  have hb_adj12 : M_B.toSimpleGraph.Adj b1 b2 := by
    rw [hG_B]; exact ⟨hb_ne12, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hb_adj23 : M_B.toSimpleGraph.Adj b2 b3 := by
    rw [hG_B]; exact ⟨hb_ne23, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hb_adj34 : M_B.toSimpleGraph.Adj b3 b4 := by
    rw [hG_B]; exact ⟨hb_ne34, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  have hb_adj41 : M_B.toSimpleGraph.Adj b4 b1 := by
    rw [hG_B]; exact ⟨hb_ne14.symm, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  let G_Bc : SimpleGraph B :=
    { Adj := fun a b ↦ M_B.toSimpleGraph.Adj a b ∧
        ¬ ((a = b1 ∧ b = b3) ∨ (a = b3 ∧ b = b1) ∨
           (a = b2 ∧ b = b4) ∨ (a = b4 ∧ b = b2))
      symm := ⟨fun _ _ ⟨hab, hnd⟩ ↦ ⟨hab.symm, by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hnd (Or.inr (Or.inl ⟨h2, h1⟩))
        · exact hnd (Or.inl ⟨h2, h1⟩)
        · exact hnd (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
        · exact hnd (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))⟩⟩
      loopless := ⟨fun a ⟨h, _⟩ ↦ M_B.toSimpleGraph.loopless.irrefl a h⟩ }
  have hG_Bc_conn : G_Bc.Connected :=
    connected_delete_diags hconn_B b1 b2 b3 b4 hb_adj12 hb_adj23 hb_adj34 hb_adj41
      hb_ne12 hb_ne13 hb_ne14 hb_ne23 hb_ne24 hb_ne34
  have hG_Bc_le : G_Bc ≤ M_B.toSimpleGraph := fun _ _ h ↦ h.1
  have hG_Bc_sub : ∀ (u v : B), G.Adj u.1 v.1 → (u.1 ∉ A ∨ v.1 ∉ A) → G_Bc.Adj u v := by
    intro u v huv hor
    refine ⟨by rw [hG_B]; exact ⟨fun h ↦ huv.ne (congrArg Subtype.val h), Or.inl (Or.inl huv)⟩,
      ?_⟩
    rintro (⟨hu1, hv3⟩ | ⟨hu3, hv1⟩ | ⟨hu2, hv4⟩ | ⟨hu4, hv2⟩)
    · exact hor.elim (fun h ↦ h (congrArg Subtype.val hu1 ▸ hw1.1))
        (fun h ↦ h (congrArg Subtype.val hv3 ▸ hw3.1))
    · exact hor.elim (fun h ↦ h (congrArg Subtype.val hu3 ▸ hw3.1))
        (fun h ↦ h (congrArg Subtype.val hv1 ▸ hw1.1))
    · exact hor.elim (fun h ↦ h (congrArg Subtype.val hu2 ▸ hw2.1))
        (fun h ↦ h (congrArg Subtype.val hv4 ▸ hw4.1))
    · exact hor.elim (fun h ↦ h (congrArg Subtype.val hu4 ▸ hw4.1))
        (fun h ↦ h (congrArg Subtype.val hv2 ▸ hw2.1))
  have hF_B_nd : C_B.Nodup := by
    simp only [C_B, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true]
    refine ⟨?_, ?_, hb_ne34, id⟩
    · exact fun h ↦ h.elim hb_ne12 (fun h ↦ h.elim hb_ne13 hb_ne14)
    · exact fun h ↦ h.elim hb_ne23 hb_ne24
  have hno_B := M_B.noIsolated_of_faceCycle hconn_B (by simp [C_B]) hF_B_nd
  have hc12 : G_Bc.Adj b1 b2 := ⟨hb_adj12, by
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact hb_ne23 h
    · exact hb_ne13 h
    · exact hb_ne12 h
    · exact hb_ne14 h⟩
  have hc23 : G_Bc.Adj b2 b3 := ⟨hb_adj23, by
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
    · exact hb_ne12.symm h
    · exact hb_ne23 h
    · exact hb_ne34 h
    · exact hb_ne24 h⟩
  have hc34 : G_Bc.Adj b3 b4 := ⟨hb_adj34, by
    rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact hb_ne13.symm h
    · exact hb_ne14.symm h
    · exact hb_ne23.symm h
    · exact hb_ne34 h⟩
  have hc41 : G_Bc.Adj b4 b1 := ⟨hb_adj41, by
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
    · exact hb_ne14.symm h
    · exact hb_ne34.symm h
    · exact hb_ne24.symm h
    · exact hb_ne12 h⟩
  have hdiag13 : ¬ G_Bc.Adj b1 b3 := fun h ↦ h.2 (Or.inl ⟨rfl, rfl⟩)
  have hdiag31 : ¬ G_Bc.Adj b3 b1 := fun h ↦ h.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hdiag24 : ¬ G_Bc.Adj b2 b4 := fun h ↦ h.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hdiag42 : ¬ G_Bc.Adj b4 b2 := fun h ↦ h.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hfin4_diag : ∀ i j : Fin 4, (i.1 + 1) % 4 ≠ j.1 → (j.1 + 1) % 4 ≠ i.1 →
      i.1 = j.1 ∨ (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) ∨
      (i.1 = 1 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 1) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ h1 h2; omega
  obtain ⟨d_B, hfc_B⟩ := hF_B
  rcases horient with ⟨hs1, hs3⟩ | ⟨hs1, hs3⟩
  · let F₂ : List B := [b1, b4, b3, b2]
    have hF₂_nd : F₂.Nodup := by
      simp only [F₂, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true]
      refine ⟨?_, ?_, hb_ne23.symm, id⟩
      · exact fun h ↦ h.elim hb_ne14 (fun h ↦ h.elim hb_ne13 hb_ne12)
      · exact fun h ↦ h.elim hb_ne34.symm hb_ne24.symm
    have hF₂_rev : F₂.reverse = C_B.rotate 1 := rfl
    refine fourSepWheel_glue_step hC hsep hCA M_A' hP_A' hS_A' hconn_A' hG_A'_sub
      rfl hF₁_nd hfc_out' hfc_4 hface_ne G_Bc hG_Bc_conn hG_Bc_sub F₂ rfl hF₂_nd
      (fun u ↦ by
        rw [hAB_eq]; simp only [F₂, List.mem_cons, List.not_mem_nil, or_false,
          Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, b1, b2, b3, b4]
        constructor
        · rintro (h | h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
        · rintro (h | h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h))
      (fun ⟨i, hi⟩ ↦ by
        interval_cases i
        · change Option.map Subtype.val (s 0).1 = some w₁; rw [hs0]; rfl
        · change Option.map Subtype.val (s 3).1 = some w₄; rw [hs3]; rfl
        · change Option.map Subtype.val (s 2).1 = some w₃; rw [hs2]; rfl
        · change Option.map Subtype.val (s 1).1 = some w₂; rw [hs1]; rfl)
      (fun ⟨i, hi⟩ ⟨j, hj⟩ h1 h2 hadj ↦ by
        rcases hfin4_diag ⟨i, hi⟩ ⟨j, hj⟩ h1 h2 with
          rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact G_Bc.loopless.irrefl _ hadj
        · exact hdiag13 hadj
        · exact hdiag31 hadj
        · exact hdiag42 hadj
        · exact hdiag24 hadj)
      (fun ⟨i, hi⟩ ↦ by
        have hi4 : i < 4 := by simpa [F₂] using hi
        interval_cases i
        · exact hc23
        · exact hc34
        · exact hc41
        · simpa [F₂] using hc12)
      M_B hP_B hS_B hG_Bc_le ⟨(M_B.φ ^ 1) d_B, hF₂_rev ▸ hfc_B.rotate (by simp) 1⟩
  · refine fourSepWheel_glue_step hC hsep hCA M_A' hP_A' hS_A' hconn_A' hG_A'_sub
      rfl hF₁_nd hfc_out' hfc_4 hface_ne G_Bc hG_Bc_conn hG_Bc_sub C_B rfl hF_B_nd
      (fun u ↦ by
        rw [hAB_eq]; simp only [C_B, List.mem_cons, List.not_mem_nil, or_false,
          Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, b1, b2, b3, b4])
      (fun ⟨i, hi⟩ ↦ by
        interval_cases i
        · change Option.map Subtype.val (s 0).1 = some w₁; rw [hs0]; rfl
        · change Option.map Subtype.val (s 3).1 = some w₂; rw [hs3]; rfl
        · change Option.map Subtype.val (s 2).1 = some w₃; rw [hs2]; rfl
        · change Option.map Subtype.val (s 1).1 = some w₄; rw [hs1]; rfl)
      (fun ⟨i, hi⟩ ⟨j, hj⟩ h1 h2 hadj ↦ by
        rcases hfin4_diag ⟨i, hi⟩ ⟨j, hj⟩ h1 h2 with
          rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact G_Bc.loopless.irrefl _ hadj
        · exact hdiag13 hadj
        · exact hdiag31 hadj
        · exact hdiag24 hadj
        · exact hdiag42 hadj)
      (fun ⟨i, hi⟩ ↦ by
        have hi4 : i < 4 := by simpa [C_B] using hi
        interval_cases i
        · exact hc34.symm
        · exact hc23.symm
        · exact hc12.symm
        · simpa [C_B] using hc41.symm)
      M_B.mirror ((M_B.isPlanar_mirror hno_B).mpr hP_B) (M_B.isSimple_mirror.mpr hS_B)
      (M_B.toSimpleGraph_mirror.symm ▸ hG_Bc_le) ⟨_, hfc_B.mirror (by simp)⟩

/-- Given simple planar maps `M_A` (for the 4-wheel `G_A` on `Option A` with outer face `C_A`) and
`M_B` (for `G_B` on `B` with outer 4-cycle `C_B`), verify that the rim vertices appear in cyclic
order around the wheel center `none`, that all four wheel triangles are faces, delete `none`, glue
`M_B` (oriented and stripped of diagonals) into the exposed 4-gon face, and trim non-`G` rim edges
to obtain a simple planar map for `G` with outer face cycle `C`. -/
theorem exists_map_of_fourSepWheel {U : Type u} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} {C : List U}
    (hC : G.HasCycle C)
    (hdeg4 : ∀ v : U, v ∉ C → 4 ≤ (G.neighborSet v).encard)
    {A B : Set U} [Fintype A] [Fintype B]
    (hsep : G.IsSeparation A B) (hCA : ∀ u ∈ C, u ∈ A)
    {w₁ w₂ w₃ w₄ : U}
    (hw1 : w₁ ∈ A ∩ B) (hw2 : w₂ ∈ A ∩ B)
    (hw3 : w₃ ∈ A ∩ B) (hw4 : w₄ ∈ A ∩ B)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄)
    (hAB_eq : A ∩ B = {w₁, w₂, w₃, w₄})
    {D_A D_B : Type} [Fintype D_A] [Fintype D_B] [DecidableEq D_A] [DecidableEq D_B]
    (M_A : CombMap (Option A) D_A) (M_B : CombMap B D_B)
    (hP_A : M_A.IsPlanar) (hS_A : M_A.IsSimple) (hconn_A : M_A.toSimpleGraph.Connected)
    (hG_A : M_A.toSimpleGraph = SimpleGraph.fromRel (fun a b : Option A ↦
      match a, b with
      | some x, some y => G.Adj x.1 y.1 ∨
          (x.1 = w₁ ∧ y.1 = w₂) ∨ (x.1 = w₂ ∧ y.1 = w₃) ∨
          (x.1 = w₃ ∧ y.1 = w₄) ∨ (x.1 = w₄ ∧ y.1 = w₁)
      | none, some y => y.1 ∈ ({w₁, w₂, w₃, w₄} : Set U)
      | some x, none => x.1 ∈ ({w₁, w₂, w₃, w₄} : Set U)
      | none, none => False))
    (hF_A : M_A.HasFaceCycle (C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA))
    (hw4_A : M_A.toSimpleGraph.WeakFourConn (C.pmap (fun u hu ↦ some ⟨u, hu⟩) hCA))
    (hP_B : M_B.IsPlanar) (hS_B : M_B.IsSimple) (hconn_B : M_B.toSimpleGraph.Connected)
    (hG_B : M_B.toSimpleGraph = SimpleGraph.fromRel (fun a b : B ↦
      G.Adj a.1 b.1 ∨
      (a.1 = w₁ ∧ b.1 = w₂) ∨ (a.1 = w₂ ∧ b.1 = w₃) ∨
      (a.1 = w₃ ∧ b.1 = w₄) ∨ (a.1 = w₄ ∧ b.1 = w₁)))
    (hF_B : M_B.HasFaceCycle
      [⟨w₁, hw1.2⟩, ⟨w₂, hw2.2⟩, ⟨w₃, hw3.2⟩, ⟨w₄, hw4.2⟩]) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (M : CombMap U D),
      M.IsPlanar ∧ M.IsSimple ∧ M.toSimpleGraph = G ∧ M.HasFaceCycle C := by
  classical
  obtain ⟨h3_A, hnd_A, hnone_nCA⟩ := cycleOption_props hC hCA
  obtain ⟨d_out_A, hfc_A⟩ := hF_A
  obtain ⟨e, hsrc_e, hσ_e, he_inj, he_tgt_inj, he0_tgt, he2_tgt, horient⟩ :=
    fourSepWheel_rim_order hC hCA hw1 hw2 hw3 hw4 h12 h13 h14 h23 h24 h34
      M_A hP_A hS_A hconn_A hG_A ⟨d_out_A, hfc_A⟩
  have htri := fourSepWheel_hub_faces hC hdeg4 hsep hCA hw1 hw2 hw3 hw4 h12 h14 h23 h34 hAB_eq
    M_A hP_A hS_A hconn_A hG_A ⟨d_out_A, hfc_A⟩ hw4_A e hsrc_e hσ_e he_inj he_tgt_inj
    he0_tgt he2_tgt horient
  obtain ⟨D_A', _, _, M_A', hP_A', hS_A', hconn_A', ⟨d_out', d_4, hfc_out', hfc_4, hface_ne⟩,
    hadj_A'⟩ := M_A.exists_delete_wheel_center hP_A hS_A hconn_A h3_A hnd_A hfc_A
      hnone_nCA e hsrc_e hσ_e he_inj htri
  let s : Fin 4 → {x : Option A // x ≠ none} := fun i ↦
    ⟨M_A.tgt (e i), by rw [← hsrc_e i]; exact (hS_A.1 (e i)).symm⟩
  have hs_inj : Function.Injective s := fun i j hij ↦ he_tgt_inj (congrArg Subtype.val hij)
  have hG_A'_sub : ∀ (a b : A), G.Adj a.1 b.1 →
      M_A'.toSimpleGraph.Adj ⟨some a, Option.some_ne_none _⟩ ⟨some b, Option.some_ne_none _⟩ := by
    intro a b hab
    rw [hadj_A', hG_A]
    exact ⟨fun h ↦ hab.ne (congrArg Subtype.val (Option.some.inj h)), Or.inl (Or.inl hab)⟩
  exact fourSepWheel_glue_B hC hsep hCA hw1 hw2 hw3 hw4 h12 h13 h14 h23 h24 h34 hAB_eq
    M_A' hP_A' hS_A' hconn_A' hG_A'_sub s hs_inj he0_tgt he2_tgt horient
    hfc_out' hfc_4 hface_ne M_B hP_B hS_B hconn_B hG_B hF_B

end SimpleGraph
