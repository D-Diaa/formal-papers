module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.MirrorScheme
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.WalkAlgebra
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.MirrorTree
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarEmbed
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.CanonicalMap
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarAccess
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.TutteDecomp
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarOmit

/-!
# Local Planarity of the Mirror Double and Hamann's Theorem

This module completes the proof of Hamann's planar closed-walk generation theorem:

1. `SimpleGraph.mirrorGraph_isLocalPlanarScheme_and_isWagnerPlanar`: assembles the finite
   mirror-tree planar realizations from `MirrorTree` and `BufferEmbed` into the master local
   planarity criterion `PlanarEmbed.isLocalPlanarScheme_and_isWagnerPlanar_of_finite_embed` to
   establish that `(mirrorGraph G R, mirrorRotScheme R)` is locally planar and Wagner-planar.
2. `SimpleGraph.hasBoundedClosedWalkGenerator_of_threeConnected_isWagnerPlanar`: applies the
   all-finite-faces theorem `PlanarAccess.hasBoundedClosedWalkGenerator_of_allFiniteFaces` to
   `mirrorGraph G R` and retracts the bounded closed-walk generator back to `G` along
   `mirrorRetract G R`.
3. `SimpleGraph.hamann_hasFiniteOrbitClosedWalkGenerator_of_isWagnerPlanar_proved`: combines
   Tutte's 3-connected reduction
   (`TutteDecomp.hasBoundedClosedWalkGenerator_of_forall_threeConnected`) with
   `WalkAlgebra.hasFiniteOrbitClosedWalkGenerator_of_bounded` to prove Hamann's theorem in full
   generality.
-/

public section

namespace SimpleGraph

universe u

section MirrorLocalPlanarity

/-- Finite set of all tails (suffixes) of a reduced word, represented as a `Finset`. -/
private def allTailsList {α : Type u} [DecidableEq (RedWord α)] :
    ∀ (l : List α), l.IsChain (· ≠ ·) → Finset (RedWord α)
  | [], _ => {RedWord.nil}
  | a :: t, h => insert ⟨a :: t, h⟩ (allTailsList t h.tail)

private lemma self_mem_allTailsList {α : Type u} [DecidableEq (RedWord α)] :
    ∀ (l : List α) (h : l.IsChain (· ≠ ·)), ⟨l, h⟩ ∈ allTailsList l h
  | [], _ => Finset.mem_singleton_self RedWord.nil
  | a :: t, h => Finset.mem_insert_self ⟨a :: t, h⟩ (allTailsList t h.tail)

private lemma nil_mem_allTailsList {α : Type u} [DecidableEq (RedWord α)] :
    ∀ (l : List α) (h : l.IsChain (· ≠ ·)), RedWord.nil ∈ allTailsList l h
  | [], _ => Finset.mem_singleton_self RedWord.nil
  | _ :: t, h => Finset.mem_insert_of_mem (nil_mem_allTailsList t h.tail)

private lemma tailWord_mem_allTailsList {α : Type u} [DecidableEq (RedWord α)] :
    ∀ (l : List α) (h : l.IsChain (· ≠ ·)) (w : RedWord α),
      w ∈ allTailsList l h → tailWord w ∈ allTailsList l h
  | [], _, w, hw => by
    simp only [allTailsList, Finset.mem_singleton] at hw
    subst hw
    exact Finset.mem_singleton_self RedWord.nil
  | a :: t, h, w, hw => by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact Finset.mem_insert_of_mem (self_mem_allTailsList t h.tail)
    · exact Finset.mem_insert_of_mem (tailWord_mem_allTailsList t h.tail w hw')

/-- **Local Planarity and Wagner Planarity of `mirrorGraph G R`**: for every locally finite
3-connected graph `G` with locally planar rotation scheme `R`, the face-mirror graph
`mirrorGraph G R` is locally planar with rotation scheme `mirrorRotScheme R` and Wagner-planar. -/
theorem mirrorGraph_isLocalPlanarScheme_and_isWagnerPlanar {V : Type u}
    {G : SimpleGraph V} [G.LocallyFinite] (h3 : G.IsVertexConnected 3)
    {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R) :
    (mirrorGraph G R).IsLocalPlanarScheme (mirrorRotScheme R) ∧
      (mirrorGraph G R).IsWagnerPlanar := by
  have hconn : (mirrorGraph G R).Connected :=
    (mirrorGraph_isVertexConnected_three h3 hL).connected (by decide)
  refine @isLocalPlanarScheme_and_isWagnerPlanar_of_finite_embed _
    (mirrorGraph G R) (mirrorGraphLocallyFinite G R) hconn (mirrorRotScheme R) ?_
  intro F hF_fin
  classical
  let F_fin : Finset (MirrorV G R) := hF_fin.toFinset
  have hF_mem : ∀ x, x ∈ F_fin ↔ x ∈ F := fun x ↦ hF_fin.mem_toFinset
  -- Step 1: Collect a finite tail-closed tree `T₀` of sheets covering all vertices in `F`
  -- (and both sheets adjacent to every rim vertex in `F`).
  let seeds : Finset (RedWord (InfFace G R)) :=
    insert RedWord.nil (F_fin.biUnion fun x ↦ match x with
      | .inl (w, _) => {w}
      | .inr (w_e, d) => {w_e.1, stepLeft ⟦d⟧ w_e.1})
  let T₀ : Finset (RedWord (InfFace G R)) := seeds.biUnion fun w ↦ allTailsList w.1 w.2
  have hT₀ : IsTailClosed T₀ := by
    refine ⟨Finset.mem_biUnion.mpr ⟨RedWord.nil, Finset.mem_insert_self _ _,
      nil_mem_allTailsList [] List.isChain_nil⟩, fun w hw ↦ ?_⟩
    obtain ⟨s, hs, hws⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_biUnion.mpr ⟨s, hs, tailWord_mem_allTailsList s.1 s.2 w hws⟩
  have hseed_mem : ∀ w ∈ seeds, w ∈ T₀ := fun w hw ↦
    Finset.mem_biUnion.mpr ⟨w, hw, self_mem_allTailsList w.1 w.2⟩
  have hT₀_inl : ∀ w v, (.inl (w, v) : MirrorV G R) ∈ F → w ∈ T₀ := fun w v hx ↦
    hseed_mem w (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨.inl (w, v), (hF_mem _).mpr hx, Finset.mem_singleton_self w⟩))
  have hT₀_inr_e : ∀ w_e d, (.inr (w_e, d) : MirrorV G R) ∈ F → w_e.1 ∈ T₀ := fun w_e d hx ↦
    hseed_mem w_e.1 (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨.inr (w_e, d), (hF_mem _).mpr hx,
        Finset.mem_insert_self w_e.1 _⟩))
  have hT₀_inr_o : ∀ w_e d, (.inr (w_e, d) : MirrorV G R) ∈ F → stepLeft ⟦d⟧ w_e.1 ∈ T₀ :=
    fun w_e d hx ↦ hseed_mem (stepLeft ⟦d⟧ w_e.1) (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨.inr (w_e, d), (hF_mem _).mpr hx,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  -- Step 2: Collect the finite base vertex set `S_V` and relevant infinite-face darts `D_rel`.
  let S_V : Set V := {v | ∃ w, (.inl (w, v) : MirrorV G R) ∈ F}
  have hSV_fin : S_V.Finite :=
    (hF_fin.image (mirrorRetract G R)).subset fun v ⟨w, hw⟩ ↦ ⟨.inl (w, v), hw, rfl⟩
  let D_rel : Set (InfDart R) :=
    {d | ∃ w_e, (.inr (w_e, d) : MirrorV G R) ∈ F} ∪
    {d | d.1.fst ∈ S_V ∨ d.1.snd ∈ S_V}
  have hD_rel_fin : D_rel.Finite := by
    have hD1_fin : {d : InfDart R | ∃ w_e, (.inr (w_e, d) : MirrorV G R) ∈ F}.Finite := by
      let D1 : Finset (InfDart R) := F_fin.biUnion fun x ↦ match x with
        | .inr (_, d) => {d}
        | .inl _ => ∅
      refine D1.finite_toSet.subset ?_
      rintro d ⟨w_e, hx⟩
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨.inr (w_e, d), (hF_mem _).mpr hx, Finset.mem_singleton_self d⟩)
    have hD2_fin : {d : InfDart R | d.1.fst ∈ S_V ∨ d.1.snd ∈ S_V}.Finite := by
      have hfst_fin : ∀ v : V, {e : G.Dart | e.fst = v}.Finite := fun v ↦
        Set.Finite.of_finite_image
          (((G.neighborFinset v).finite_toSet).subset (by
            rintro _ ⟨e, rfl, rfl⟩
            exact (G.mem_neighborFinset _ _).mpr e.adj))
          (fun e₁ he₁ e₂ he₂ hsnd ↦ Dart.ext _ _ (Prod.ext (he₁.trans he₂.symm) hsnd))
      have hsnd_fin : ∀ v : V, {e : G.Dart | e.snd = v}.Finite := fun v ↦
        (hfst_fin v).preimage (f := Dart.symm)
          (fun e₁ _ e₂ _ h ↦ by rw [← Dart.symm_symm e₁, ← Dart.symm_symm e₂, h])
      have hE_fin : {e : G.Dart | e.fst ∈ S_V ∨ e.snd ∈ S_V}.Finite := by
        refine ((hSV_fin.biUnion fun v _ ↦ hfst_fin v).union
          (hSV_fin.biUnion fun v _ ↦ hsnd_fin v)).subset ?_
        rintro e (hf | hs)
        · exact Or.inl (Set.mem_biUnion hf rfl)
        · exact Or.inr (Set.mem_biUnion hs rfl)
      exact hE_fin.preimage Subtype.val_injective.injOn
    exact hD1_fin.union hD2_fin
  -- Step 3: Build pairwise face-disjoint rim segments `segs` covering all letters of `T₀` and
  -- strictly containing every dart of `D_rel` in their interior.
  let 𝔽 : Finset (InfFace G R) :=
    (T₀.biUnion fun w ↦ w.1.toFinset) ∪
    (hD_rel_fin.toFinset.image (fun d : InfDart R ↦ (⟦d⟧ : InfFace G R)))
  let base (f : InfFace G R) : InfDart R := Quotient.out f
  have hbase : ∀ f : InfFace G R, (⟦base f⟧ : InfFace G R) = f := fun f ↦ Quotient.out_eq f
  let zOf (f : InfFace G R) (d : InfDart R) : ℤ :=
    if h : (infFacePerm R).SameCycle (base f) d then h.choose else 0
  have hzOf_spec : ∀ {f : InfFace G R} {d : InfDart R},
      (⟦d⟧ : InfFace G R) = f → (infFacePerm R ^ zOf f d) (base f) = d := by
    intro f d hd
    have hsc : (infFacePerm R).SameCycle (base f) d := Quotient.exact ((hbase f).trans hd.symm)
    dsimp only [zOf]
    rw [dite_eq_left hsc]
    exact hsc.choose_spec
  let Zf (f : InfFace G R) : Finset ℤ :=
    insert (0 : ℤ)
      ((hD_rel_fin.toFinset.filter (fun d ↦ (⟦d⟧ : InfFace G R) = f)).image (zOf f))
  let aOf (f : InfFace G R) : ℤ := (Zf f).min' (Finset.insert_nonempty _ _) - 1
  let bOf (f : InfFace G R) : ℤ := (Zf f).max' (Finset.insert_nonempty _ _) + 1
  have hab : ∀ f : InfFace G R, aOf f + 2 ≤ bOf f := fun f ↦ by
    have hle := Finset.min'_le (Zf f) _ (Finset.max'_mem (Zf f) (Finset.insert_nonempty _ _))
    dsimp only [aOf, bOf]
    omega
  let segOf (f : InfFace G R) : InfDart R × ℕ :=
    ((infFacePerm R ^ aOf f) (base f), (bOf f - aOf f).toNat)
  have hseg_face : ∀ f : InfFace G R, (⟦(segOf f).1⟧ : InfFace G R) = f := fun f ↦
    (Quotient.sound (Equiv.Perm.SameCycle.symm
      (⟨aOf f, rfl⟩ : (infFacePerm R).SameCycle (base f) (segOf f).1))).trans (hbase f)
  let segs : List (InfDart R × ℕ) := 𝔽.toList.map segOf
  have hdist : segs.Pairwise (fun s₁ s₂ ↦ ¬ (infFacePerm R).SameCycle s₁.1 s₂.1) :=
    List.pairwise_map.mpr (𝔽.nodup_toList.imp fun {f₁ f₂} hne hsc ↦
      hne (by rw [← hseg_face f₁, ← hseg_face f₂]; exact Quotient.sound hsc))
  have hlen : ∀ j : Fin segs.length, 1 ≤ (segs.get j).2 := by
    intro j
    let j_f : Fin 𝔽.toList.length := ⟨j.1, by simpa only [segs, List.length_map] using j.2⟩
    have hseg_j : segs.get j = segOf (𝔽.toList.get j_f) := by
      rw [List.get_eq_getElem]
      dsimp only [segs, j_f]
      rw [List.getElem_map]
      rfl
    rw [hseg_j]
    have := hab (𝔽.toList.get j_f)
    dsimp only [segOf]
    omega
  have hletters : ∀ w ∈ T₀, ∀ f ∈ w.1, f ∈ Set.range (segFace segs) := by
    intro w hw f hf
    have hf𝔽 : f ∈ 𝔽 := Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hf⟩)
    obtain ⟨j_f, hjf⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hf𝔽)
    let j : Fin segs.length := ⟨j_f.1, by simp only [segs, List.length_map]; exact j_f.2⟩
    refine ⟨j, ?_⟩
    have hseg_j : segs.get j = segOf f := by
      rw [List.get_eq_getElem]
      dsimp only [segs, j]
      rw [List.getElem_map, ← hjf]
      rfl
    change (⟦(segs.get j).1⟧ : InfFace G R) = f
    rw [hseg_j]
    exact hseg_face f
  have hD_rel_int : ∀ d ∈ D_rel, d ∈ RimInt segs := by
    intro d hd
    let f : InfFace G R := ⟦d⟧
    have hd_fin : d ∈ hD_rel_fin.toFinset := hD_rel_fin.mem_toFinset.mpr hd
    have hf𝔽 : f ∈ 𝔽 := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, hd_fin, rfl⟩)
    obtain ⟨j_f, hjf⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hf𝔽)
    let j : Fin segs.length := ⟨j_f.1, by simp only [segs, List.length_map]; exact j_f.2⟩
    have hseg_j : segs.get j = segOf f := by
      rw [List.get_eq_getElem]
      dsimp only [segs, j]
      rw [List.getElem_map, ← hjf]
      rfl
    have hz_mem : zOf f d ∈ Zf f := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd_fin, rfl⟩, rfl⟩)
    have hmin_le : (Zf f).min' (Finset.insert_nonempty _ _) ≤ zOf f d :=
      Finset.min'_le _ _ hz_mem
    have hle_max : zOf f d ≤ (Zf f).max' (Finset.insert_nonempty _ _) :=
      Finset.le_max' _ _ hz_mem
    have ha_lt : aOf f < zOf f d := by dsimp only [aOf]; omega
    have hz_lt : zOf f d < bOf f := by dsimp only [bOf]; omega
    let kNat : ℕ := (zOf f d - aOf f).toNat
    have hk_lt : kNat < (segs.get j).2 := by
      rw [hseg_j]; dsimp only [segOf, kNat]; omega
    let k : Fin ((segs.get j).2 + 1) := ⟨kNat, by omega⟩
    refine ⟨j, k, by dsimp only [k, kNat]; omega, hk_lt, ?_⟩
    have hkz : (k.1 : ℤ) = zOf f d - aOf f := by dsimp only [k, kNat]; omega
    symm
    change (infFacePerm R ^ (k.1 : ℤ)) (segs.get j).1 = d
    rw [hkz, hseg_j]
    dsimp only [segOf]
    rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
    exact hzOf_spec rfl
  -- Step 4: Realize the finite planar buffer and glue it along `T₀` using `MirrorTree`.
  obtain ⟨B, hSV_B, U_buf, hU_buf_fin, M_buf, R_buf, ι_buf, hP_buf, hι_buf_inj,
    hadj_buf, hseg_B, hface_buf, hv_buf, hrim_buf⟩ :=
    exists_finite_planar_buffer G h3 hL S_V hSV_fin segs hdist
  have _ : Finite U_buf := hU_buf_fin
  obtain ⟨U, hU_fin, M, RM, ι_T, hpatch⟩ :=
    exists_mirror_tree_patch h3 hL hdist hlen hseg_B hP_buf hι_buf_inj hadj_buf
      hface_buf hv_buf hrim_buf T₀ hT₀ hletters
  obtain ⟨hPM, hι_T_inj, hadj_T, _, hint_v, hint_glued⟩ := hpatch
  -- Step 5: Restrict `ι_T` from `MirrorDom T₀ B segs` to `F` and check all hypotheses.
  have hF_sub : F ⊆ MirrorDom T₀ B segs := by
    rintro (⟨w, v⟩ | ⟨w_e, d⟩) hx
    · exact mem_mirrorDom_inl.mpr ⟨hT₀_inl w v hx, hSV_B ⟨w, hx⟩⟩
    · obtain ⟨j, k, _, _, rfl⟩ := hD_rel_int d (Or.inl ⟨w_e, hx⟩)
      exact mem_mirrorDom_inr.mpr ⟨Or.inl (hT₀_inr_e w_e _ hx), ⟨j, k, rfl⟩⟩
  let ι : F → U := fun x ↦ ι_T ⟨x.1, hF_sub x.2⟩
  refine ⟨U, hU_fin, M, RM, ι, hPM,
    fun x y h ↦ Subtype.ext (congrArg (fun z : MirrorDom T₀ B segs ↦ z.1) (hι_T_inj h)),
    fun x y ↦ hadj_T ⟨x.1, hF_sub x.2⟩ ⟨y.1, hF_sub y.2⟩, ?_⟩
  intro x hnb
  have hxT_int : ∀ (z : MirrorDom T₀ B segs), z.1 = x.1 →
      (∀ u : U, M.Adj (ι_T z) u → ∃ y : MirrorDom T₀ B segs, u = ι_T y) ∧
      ∀ (d : (mirrorGraph G R).Dart), d.fst = z.1 →
        ∀ (y : MirrorDom T₀ B segs), d.snd = y.1 →
        ∀ (hadj : M.Adj (ι_T z) (ι_T y)),
        ∃ r : MirrorDom T₀ B segs,
          (RM.rot ⟨(ι_T z, ι_T y), hadj⟩).snd = ι_T r ∧
            ((mirrorRotScheme R).rot d).snd = r.1 := by
    intro z hz
    rcases hx_eq : x.1 with ⟨w, v⟩ | ⟨w_e, d⟩
    · have hxF : (.inl (w, v) : MirrorV G R) ∈ F := hx_eq ▸ x.2
      have hw : w ∈ T₀ := hT₀_inl w v hxF
      have hvS : v ∈ S_V := ⟨w, hxF⟩
      have hvB : v ∈ B := hSV_B hvS
      have hd_int : ∀ d : InfDart R, (d.1.fst = v ∨ d.1.snd = v) → d ∈ RimInt segs := by
        intro d hd
        rcases hd with h | h
        · exact hD_rel_int d (Or.inr (Or.inl (h ▸ hvS)))
        · exact hD_rel_int d (Or.inr (Or.inr (h ▸ hvS)))
      have hz_eq : z = mirrorDomMk hw ⟨.inl v, hvB⟩ := by
        apply Subtype.ext
        change z.1 = sheetMk G R w (.inl v)
        rw [hz, hx_eq, sheetMk_inl]
      subst hz_eq
      exact hint_v w hw v hvS hvB hd_int
    · have hxF : (.inr (w_e, d) : MirrorV G R) ∈ F := hx_eq ▸ x.2
      obtain ⟨j, k, hk0, hkm, rfl⟩ := hD_rel_int d (Or.inl ⟨w_e, hxF⟩)
      have hw_e : w_e.1 ∈ T₀ := hT₀_inr_e w_e _ hxF
      have hw_o : stepLeft (segFace segs j) w_e.1 ∈ T₀ := by
        rw [← segFace_segDart segs j k]
        exact hT₀_inr_o w_e _ hxF
      have hz_eq : z = mirrorRimMk (B := B) hw_e j k := by
        apply Subtype.ext
        change z.1 = sheetMk G R w_e.1 (.inr (segDart (segs.get j) k))
        rw [hz, hx_eq, sheetMk_inr]
        exact congrArg Sum.inr (Prod.ext (Subtype.ext (evenWord_of_even w_e.2 _).symm) rfl)
      subst hz_eq
      exact hint_glued w_e.1 hw_e j hw_o k hk0 hkm
  let xT : MirrorDom T₀ B segs := ⟨x.1, hF_sub x.2⟩
  have hcur := hxT_int xT rfl
  refine ⟨fun u hu ↦ ?_, fun d hdfst y hdsnd hadj ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := hcur.1 u hu
    exact ⟨⟨y.1, hnb y.1 ((hadj_T xT y).mp hu)⟩, rfl⟩
  · obtain ⟨r, hrM, hrH⟩ := hcur.2 d hdfst ⟨y.1, hF_sub y.2⟩ hdsnd hadj
    have hadj_xr : (mirrorGraph G R).Adj x.1 r.1 := by
      rw [← hdfst, ← (mirrorRotScheme R).fst_rot d, ← hrH]
      exact ((mirrorRotScheme R).rot d).adj
    exact ⟨⟨r.1, hnb r.1 hadj_xr⟩, hrM, hrH⟩

end MirrorLocalPlanarity

section HamannMainTheorem

/-- **3-Connected Hamann Theorem**: every locally finite, 3-vertex-connected, quasi-transitive,
Wagner-planar simple graph admits a bounded-length closed-walk generator. -/
theorem hasBoundedClosedWalkGenerator_of_threeConnected_isWagnerPlanar {V : Type u}
    (G : SimpleGraph V) [G.LocallyFinite] (h3 : G.IsVertexConnected 3)
    (hplan : G.IsWagnerPlanar) (hqt : G.IsQuasiTransitive) :
    G.HasBoundedClosedWalkGenerator := by
  obtain ⟨R, hL⟩ := exists_isLocalPlanarScheme_of_threeConnected_isWagnerPlanar h3 hplan
  obtain ⟨hLM, hplanM⟩ := mirrorGraph_isLocalPlanarScheme_and_isWagnerPlanar h3 hL
  obtain ⟨N, hgenM⟩ :=
    @hasBoundedClosedWalkGenerator_of_allFiniteFaces _ (mirrorGraph G R)
      (mirrorGraphLocallyFinite G R) (mirrorGraph_isVertexConnected_three h3 hL)
      hplanM (mirrorGraph_isQuasiTransitive h3 hL hqt) (mirrorRotScheme R) hLM
      (mirrorRotScheme_hasFiniteFace_all R)
  refine ⟨N, fun L hL ↦ ?_⟩
  let liftV : V → MirrorV G R := fun v ↦ .inl (RedWord.nil, v)
  have hlift_step : ∀ u v, G.WalkStep u v → (mirrorGraph G R).WalkStep (liftV u) (liftV v) := by
    intro u v h
    rcases h with rfl | huv
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, huv⟩
  have hL'_cl : (mirrorGraph G R).IsClosedSeqWalk (L.map liftV) :=
    isClosedSeqWalk_map_of_walkStep liftV hlift_step hL
  have hgen' : (mirrorGraph G R).ClosedWalkGenerated
      {W ∈ (mirrorGraph G R).closedSeqWalks | W.length ≤ N} (L.map liftV) :=
    hgenM hL'_cl
  have hpush := ClosedWalkGenerated.map_walkStep (mirrorRetract G R)
    (fun _ _ h ↦ mirrorRetract_walkStep G R h) hgen'
  have hmap_id : (L.map liftV).map (mirrorRetract G R) = L := by
    rw [List.map_map]
    exact List.map_id L
  rw [hmap_id] at hpush
  refine hpush.mono ?_
  rintro _ ⟨W, ⟨hWcl, hWlen⟩, rfl⟩
  exact ⟨isClosedSeqWalk_map_of_walkStep (mirrorRetract G R)
    (fun _ _ h ↦ mirrorRetract_walkStep G R h) hWcl, by simpa using hWlen⟩

/-- **Hamann's Planar Closed-Walk Generation Theorem** (pure-proof under standard Lean axioms):
every locally finite
Wagner-planar simple graph `G` equipped with a quasi-transitive isometric action of a group `Γ`
admits a finite-orbit `Γ`-generating set for all closed vertex-sequence walks. -/
theorem hamann_hasFiniteOrbitClosedWalkGenerator_of_isWagnerPlanar_proved {V : Type u}
    (G : SimpleGraph V) [G.LocallyFinite] (hplan : G.IsWagnerPlanar)
    (Γ : Type u) [Group Γ] [MulAction Γ V] (hqt : G.IsQuasiTransitiveAction Γ) :
    G.HasFiniteOrbitClosedWalkGenerator Γ := by
  have _ : Finite (MulAction.orbitRel.Quotient Γ V) := hqt.1
  have _ : G.IsIsometricAction Γ := hqt.2
  let qmap : MulAction.orbitRel.Quotient Γ V → MulAction.orbitRel.Quotient (G ≃g G) V :=
    Quotient.map' id fun _ _ ⟨g, hg⟩ ↦ ⟨G.mulActionIso g, hg⟩
  have hqsurj : Function.Surjective qmap := fun q ↦
    let ⟨w, hw⟩ := Quotient.exists_rep q; ⟨⟦w⟧, hw⟩
  have hqtG : G.IsQuasiTransitive := Finite.of_surjective qmap hqsurj
  have hbdd : G.HasBoundedClosedWalkGenerator :=
    hasBoundedClosedWalkGenerator_of_forall_threeConnected G hplan hqtG
      fun _ H _ h3H hpH hqH ↦
        hasBoundedClosedWalkGenerator_of_threeConnected_isWagnerPlanar H h3H hpH hqH
  exact hasFiniteOrbitClosedWalkGenerator_of_bounded hqt hbdd

end HamannMainTheorem

end SimpleGraph
