module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.FaceBuffer
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.SegmentAttach

/-!
# Finite Planar Realization of Infinite-Face Buffers

This module constructs finite genus-0 planar maps realizing arbitrary finite portions of the
buffered graph `(bufGraph G R, bufRotScheme R)` around any finite collection of pairwise distinct
infinite faces.

## Main declarations

* `SimpleGraph.segDart`, `SimpleGraph.RimSet`, `SimpleGraph.RimInt`, `SimpleGraph.BufDom`: finite
  buffered domains determined by a vertex subset `B` and a list of infinite-face segments.
* `SimpleGraph.exists_finite_planar_buffer`: given a locally finite 3-connected graph `G` with
  locally planar rotation scheme `R`, a finite vertex set `S_V`, and pairwise face-disjoint
  segments `segs`, produces a finite genus-0 planar map `(U, M, RM)` realizing `BufDom B segs`
  with exact adjacency, exact facial rim paths ready for `FacialGlue.glueRot`, and exact full
  neighborhoods and rotations at all interior vertices.
-/

@[expose] public section

namespace SimpleGraph

section FiniteBuffer

universe u

/-- The `k`-th infinite-face dart along segment `s = (d₀, m)`. -/
def segDart {V : Type u} {G : SimpleGraph V} {R : G.RotationScheme}
    (s : InfDart R × ℕ) (k : Fin (s.2 + 1)) : InfDart R :=
  (infFacePerm R ^ (k.1 : ℤ)) s.1

@[simp] lemma segDart_zero {V : Type u} {G : SimpleGraph V} {R : G.RotationScheme}
    (s : InfDart R × ℕ) : segDart s 0 = s.1 := rfl

lemma segDart_succ {V : Type u} {G : SimpleGraph V} {R : G.RotationScheme}
    (s : InfDart R × ℕ) (i : Fin s.2) :
    infFacePerm R (segDart s i.castSucc) = segDart s i.succ := by
  simp only [segDart, Fin.val_castSucc, Fin.val_succ]
  rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]

lemma segDart_sameCycle {V : Type u} {G : SimpleGraph V} {R : G.RotationScheme}
    (s : InfDart R × ℕ) (k : Fin (s.2 + 1)) :
    (infFacePerm R).SameCycle s.1 (segDart s k) :=
  ⟨(k.1 : ℤ), rfl⟩

/-- Infinite-face darts occurring on any segment in `segs`. -/
def RimSet {V : Type u} {G : SimpleGraph V} {R : G.RotationScheme}
    (segs : List (InfDart R × ℕ)) : Set (InfDart R) :=
  {d | ∃ (j : Fin segs.length) (k : Fin ((segs.get j).2 + 1)), d = segDart (segs.get j) k}

/-- Infinite-face darts occurring strictly in the interior `0 < k < m` of some segment in `segs`. -/
def RimInt {V : Type u} {G : SimpleGraph V} {R : G.RotationScheme}
    (segs : List (InfDart R × ℕ)) : Set (InfDart R) :=
  {d | ∃ (j : Fin segs.length) (k : Fin ((segs.get j).2 + 1)),
    0 < k.1 ∧ k.1 < (segs.get j).2 ∧ d = segDart (segs.get j) k}

/-- Finite domain in `BufV G R` covered by vertex set `B` and rim segments `segs`. -/
def BufDom {V : Type u} {G : SimpleGraph V} {R : G.RotationScheme}
    (B : Set V) (segs : List (InfDart R × ℕ)) : Set (BufV G R) :=
  {x | match x with
    | .inl v => v ∈ B
    | .inr d => d ∈ RimSet segs}

@[simp] lemma mem_bufDom_inl {V : Type u} {G : SimpleGraph V} {R : G.RotationScheme}
    {B : Set V} {segs : List (InfDart R × ℕ)} {v : V} :
    (.inl v : BufV G R) ∈ BufDom B segs ↔ v ∈ B := Iff.rfl

@[simp] lemma mem_bufDom_inr {V : Type u} {G : SimpleGraph V} {R : G.RotationScheme}
    {B : Set V} {segs : List (InfDart R × ℕ)} {d : InfDart R} :
    (.inr d : BufV G R) ∈ BufDom B segs ↔ d ∈ RimSet segs := Iff.rfl


/-- **Finite Planar Realization of Infinite-Face Buffers**: given a locally finite 3-connected
graph `G` with locally planar rotation scheme `R`, a finite set `S_V ⊆ V`, and a list of
segments `segs` on pairwise distinct infinite faces, there exists a finite superset `B ⊇ S_V` and
a finite genus-0 planar map `(U, M, RM)` with `U : Type u` realizing `BufDom B segs` via an
injective map `ι : BufDom B segs → U` such that:
1. Adjacency on `BufDom B segs` matches `bufGraph G R` verbatim.
2. Each segment `j` yields an injective facial rim path `p j` in `(M, RM)` satisfying `hface₁`.
3. Every `v ∈ S_V` whose incident infinite-face darts lie in `RimInt segs` has full neighborhood
   in `ι '' BufDom B segs` and `RM.rot` matching `bufRotScheme R`.
4. Every strictly interior rim vertex `.inr (segDart (segs.get j) k)` (`0 < k < m`) has full
   neighborhood in `ι '' BufDom B segs` and `RM.rot` matching `bufRotScheme R`. -/
theorem exists_finite_planar_buffer {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    (S_V : Set V) (hSV_fin : S_V.Finite)
    (segs : List (InfDart R × ℕ))
    (hdist : segs.Pairwise (fun s₁ s₂ ↦ ¬ (infFacePerm R).SameCycle s₁.1 s₂.1)) :
    ∃ (B : Set V) (_ : S_V ⊆ B) (U : Type u) (_ : Finite U) (M : SimpleGraph U)
      (RM : M.RotationScheme) (ι : BufDom B segs → U),
      IsPlanarMap RM ∧ Function.Injective ι ∧
      (∀ x y : BufDom B segs, M.Adj (ι x) (ι y) ↔ (bufGraph G R).Adj x.1 y.1) ∧
      (∀ (j : Fin segs.length) (k : Fin ((segs.get j).2 + 1)),
        (segDart (segs.get j) k).1.fst ∈ B ∧ (segDart (segs.get j) k).1.snd ∈ B) ∧
      (∀ (j : Fin segs.length) (i : Fin (segs.get j).2) (hi : i.1 + 1 < (segs.get j).2),
        let x0 : BufDom B segs := ⟨.inr (segDart (segs.get j) i.castSucc),
          ⟨j, i.castSucc, rfl⟩⟩
        let x1 : BufDom B segs := ⟨.inr (segDart (segs.get j) i.succ),
          ⟨j, i.succ, rfl⟩⟩
        let x2 : BufDom B segs := ⟨.inr (segDart (segs.get j) ⟨i.1 + 2, by omega⟩),
          ⟨j, ⟨i.1 + 2, by omega⟩, rfl⟩⟩
        ∀ (h1 : M.Adj (ι x0) (ι x1)) (h2 : M.Adj (ι x1) (ι x2)),
          RM.facePerm ⟨(ι x0, ι x1), h1⟩ = ⟨(ι x1, ι x2), h2⟩) ∧
      (∀ (v : V), v ∈ S_V → ∀ (hvB : v ∈ B),
        (∀ d : InfDart R, (d.1.fst = v ∨ d.1.snd = v) → d ∈ RimInt segs) →
        let x : BufDom B segs := ⟨.inl v, hvB⟩
        (∀ u : U, M.Adj (ι x) u → ∃ y : BufDom B segs, u = ι y) ∧
        ∀ (d : (bufGraph G R).Dart), d.fst = x.1 → ∀ (y : BufDom B segs), d.snd = y.1 →
          ∀ (hadj : M.Adj (ι x) (ι y)),
          ∃ r : BufDom B segs,
            (RM.rot ⟨(ι x, ι y), hadj⟩).snd = ι r ∧ ((bufRotScheme R).rot d).snd = r.1) ∧
      (∀ (j : Fin segs.length) (k : Fin ((segs.get j).2 + 1)),
        0 < k.1 → k.1 < (segs.get j).2 →
        let x : BufDom B segs := ⟨.inr (segDart (segs.get j) k), ⟨j, k, rfl⟩⟩
        (∀ u : U, M.Adj (ι x) u → ∃ y : BufDom B segs, u = ι y) ∧
        ∀ (d : (bufGraph G R).Dart), d.fst = x.1 → ∀ (y : BufDom B segs), d.snd = y.1 →
          ∀ (hadj : M.Adj (ι x) (ι y)),
          ∃ r : BufDom B segs,
            (RM.rot ⟨(ι x, ι y), hadj⟩).snd = ι r ∧
              ((bufRotScheme R).rot d).snd = r.1) := by
  classical
  have hconn : G.Connected := h3.connected (by decide)
  -- Distinctness of infinite faces across `j₁ ≠ j₂ : Fin segs.length`.
  have hdist_fin : ∀ (j₁ j₂ : Fin segs.length), j₁ ≠ j₂ →
      ¬ (infFacePerm R).SameCycle (segs.get j₁).1 (segs.get j₂).1 := by
    intro j₁ j₂ hne
    rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · exact List.pairwise_iff_get.mp hdist j₁ j₂ hlt
    · exact fun h ↦ List.pairwise_iff_get.mp hdist j₂ j₁ hgt h.symm
  -- Injectivity of `(j, k) ↦ segDart (segs.get j) k`.
  have hseg_inj : ∀ (j₁ j₂ : Fin segs.length) (k₁ : Fin ((segs.get j₁).2 + 1))
      (k₂ : Fin ((segs.get j₂).2 + 1)),
      segDart (segs.get j₁) k₁ = segDart (segs.get j₂) k₂ →
        j₁ = j₂ ∧ k₁.1 = k₂.1 := by
    intro j₁ j₂ k₁ k₂ h
    have hj : j₁ = j₂ := by
      by_contra hne
      have hsc : (infFacePerm R).SameCycle (segs.get j₁).1 (segs.get j₂).1 :=
        (segDart_sameCycle (segs.get j₁) k₁).trans
          (h ▸ (segDart_sameCycle (segs.get j₂) k₂).symm)
      exact hdist_fin j₁ j₂ hne hsc
    subst hj
    have hk : (k₁.1 : ℤ) = (k₂.1 : ℤ) :=
      infFacePerm_zpow_injective h3 hL (segs.get j₁).1 h
    exact ⟨rfl, Int.ofNat.inj hk⟩
  -- Build `S_core` containing `S_V` and all endpoints of all segment darts.
  let RimIdx := Σ j : Fin segs.length, Fin ((segs.get j).2 + 1)
  have _ : Finite RimIdx := inferInstance
  let segVerts : Set V :=
    ⋃ p : RimIdx, {(segDart (segs.get p.1) p.2).1.fst, (segDart (segs.get p.1) p.2).1.snd}
  have hsegV_fin : segVerts.Finite := Set.finite_iUnion fun _ ↦ Set.toFinite _
  let S_core : Set V := S_V ∪ segVerts
  have hScore_fin : S_core.Finite := hSV_fin.union hsegV_fin
  obtain ⟨B, hB_sub, hB_fin, hB4, hB2⟩ :=
    exists_finite_twoConnected_superset h3 (closedNbhd_finite G hScore_fin)
  have hSV_B : S_V ⊆ B := fun v hv ↦ hB_sub (Or.inl (Or.inl hv))
  have hSB_core : ∀ v ∈ S_core, v ∈ B ∧ ∀ w : V, G.Adj v w → w ∈ B :=
    closedNbhd_spec hB_sub
  have hBne : B.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; subst h; simp at hB4
  have _ : Finite (CompContractV G B) := finite_compContractV hconn hB_fin hBne
  obtain ⟨RB, hPRB, hRB_agree⟩ := hL S_core B hScore_fin hB_fin hB4 hB2 hSB_core
  -- Construct base planar map on `U := CompContractV G B ⊕ ULift.{u} RimIdx`.
  let U := CompContractV G B ⊕ ULift.{u} RimIdx
  have _ : Finite U := inferInstance
  let M₀ : SimpleGraph U :=
    sumGraph (componentContract G B) (⊥ : SimpleGraph (ULift.{u} RimIdx))
  let R₀ : M₀.RotationScheme := sumRot RB (botRot (ULift.{u} RimIdx))
  have hP₀ : IsPlanarMap R₀ := isPlanarMap_sum hPRB isPlanarMap_botRot
  -- Helper: lift a `G`-dart whose endpoints lie in `B` to `M₀.Dart`.
  let liftGDart (d : G.Dart) (h1 : d.fst ∈ B) (h2 : d.snd ∈ B) : M₀.Dart :=
    ⟨(.inl (.inl ⟨d.fst, h1⟩), .inl (.inl ⟨d.snd, h2⟩)),
      (componentContract_adj_inl_inl _ _).mpr d.adj⟩
  have hR₀_fp_of_snd : ∀ (d : G.Dart) (h1 : d.fst ∈ B) (h2 : d.snd ∈ S_core),
      let h2B : d.snd ∈ B := (hSB_core d.snd h2).1
      let h3B : (R.facePerm d).snd ∈ B :=
        (hSB_core d.snd h2).2 (R.facePerm d).snd ((R.fst_facePerm d) ▸ (R.facePerm d).adj)
      R₀.facePerm (liftGDart d h1 h2B) =
        liftGDart (R.facePerm d) ((R.fst_facePerm d).symm ▸ h2B) h3B := by
    intro d h1 h2 h2B h3B
    rw [RotationScheme.facePerm_apply]
    have hstep := hRB_agree d.symm h2
    let dB : (componentContract G B).Dart :=
      ⟨(.inl ⟨d.snd, h2B⟩, .inl ⟨d.fst, h1⟩),
        (componentContract_adj_inl_inl _ _).mpr d.adj.symm⟩
    change (sumRot RB (botRot _)).rot ⟨(.inl dB.fst, .inl dB.snd), dB.adj⟩ = _
    rw [sumRot_rot_inl RB (botRot _) dB]
    apply Dart.ext; apply Prod.ext
    · exact congrArg Sum.inl
        (hstep.1.trans (congrArg Sum.inl (Subtype.ext (R.fst_facePerm d).symm)))
    · exact congrArg Sum.inl (hstep.2.trans (congrArg Sum.inl (Subtype.ext rfl)))
  -- Set up segment inputs for `attachBufferSegments`.
  have hseg_mem_core : ∀ (j : Fin segs.length) (k : Fin ((segs.get j).2 + 1)),
      (segDart (segs.get j) k).1.fst ∈ S_core ∧ (segDart (segs.get j) k).1.snd ∈ S_core :=
    fun j k ↦
      ⟨Or.inr (Set.mem_iUnion.mpr ⟨⟨j, k⟩, Or.inl rfl⟩),
       Or.inr (Set.mem_iUnion.mpr ⟨⟨j, k⟩, Or.inr rfl⟩)⟩
  let d_in_inf (j : Fin segs.length) : InfDart R := (infFacePerm R)⁻¹ (segs.get j).1
  have hdin_snd_core : ∀ j : Fin segs.length, (d_in_inf j).1.snd ∈ S_core := fun j ↦ by
    rw [infFacePerm_inv_snd]; exact (hseg_mem_core j 0).1
  have hdin_fst_B : ∀ j : Fin segs.length, (d_in_inf j).1.fst ∈ B := fun j ↦
    (hSB_core _ (hdin_snd_core j)).2 _ (d_in_inf j).1.adj.symm
  let m : Fin segs.length → ℕ := fun j ↦ (segs.get j).2
  let d_in : Fin segs.length → M₀.Dart := fun j ↦
    liftGDart (d_in_inf j).1 (hdin_fst_B j) (hSB_core _ (hdin_snd_core j)).1
  let e : (j : Fin segs.length) → Fin (m j + 1) → M₀.Dart := fun j k ↦
    liftGDart (segDart (segs.get j) k).1
      (hSB_core _ (hseg_mem_core j k).1).1 (hSB_core _ (hseg_mem_core j k).2).1
  let b : (j : Fin segs.length) → Fin (m j + 1) → U := fun j k ↦ .inr (ULift.up ⟨j, k⟩)
  have hchain0 : ∀ j : Fin segs.length, R₀.facePerm (d_in j) = e j 0 := fun j ↦ by
    have hfp := hR₀_fp_of_snd (d_in_inf j).1 (hdin_fst_B j) (hdin_snd_core j)
    have hval : R.facePerm (d_in_inf j).1 = (segs.get j).1.1 :=
      congrArg Subtype.val ((infFacePerm R).apply_symm_apply (segs.get j).1)
    exact hfp.trans (Dart.ext _ _ (Prod.ext
      (congrArg Sum.inl (congrArg Sum.inl
        (Subtype.ext (congrArg (fun w : G.Dart ↦ w.fst) hval))))
      (congrArg Sum.inl (congrArg Sum.inl
        (Subtype.ext (congrArg (fun w : G.Dart ↦ w.snd) hval))))))
  have hchain : ∀ (j : Fin segs.length) (i : Fin (m j)),
      R₀.facePerm (e j i.castSucc) = e j i.succ := fun j i ↦ by
    have hfp := hR₀_fp_of_snd (segDart (segs.get j) i.castSucc).1
      (hSB_core _ (hseg_mem_core j i.castSucc).1).1 (hseg_mem_core j i.castSucc).2
    have hval : R.facePerm (segDart (segs.get j) i.castSucc).1 = (segDart (segs.get j) i.succ).1 :=
      congrArg Subtype.val (segDart_succ (segs.get j) i)
    exact hfp.trans (Dart.ext _ _ (Prod.ext
      (congrArg Sum.inl (congrArg Sum.inl
        (Subtype.ext (congrArg (fun w : G.Dart ↦ w.fst) hval))))
      (congrArg Sum.inl (congrArg Sum.inl
        (Subtype.ext (congrArg (fun w : G.Dart ↦ w.snd) hval))))))
  have hlift_inj : ∀ {d₁ d₂ : G.Dart} {h1a h1b h2a h2b},
      liftGDart d₁ h1a h1b = liftGDart d₂ h2a h2b → d₁ = d₂ := fun h ↦
    Dart.ext _ _ (Prod.ext
      (congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj (congrArg (fun w : M₀.Dart ↦ w.fst) h))))
      (congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj (congrArg (fun w : M₀.Dart ↦ w.snd) h)))))
  have he_inj : ∀ j : Fin segs.length, Function.Injective (e j) := fun j k₁ k₂ h ↦
    Fin.ext (hseg_inj j j k₁ k₂ (Subtype.ext (hlift_inj h))).2
  have hdin_ne : ∀ (j : Fin segs.length) (k : Fin (m j + 1)), d_in j ≠ e j k := fun j k h ↦ by
    have heq : d_in_inf j = segDart (segs.get j) k := Subtype.ext (hlift_inj h)
    have hz : (-1 : ℤ) = (k.1 : ℤ) :=
      infFacePerm_zpow_injective h3 hL (segs.get j).1 (by
        simpa only [d_in_inf, segDart, zpow_neg_one] using heq)
    omega
  have hdisj_dart : ∀ (j₁ j₂ : Fin segs.length), j₁ ≠ j₂ →
      d_in j₁ ≠ d_in j₂ ∧
      (∀ k : Fin (m j₂ + 1), d_in j₁ ≠ e j₂ k) ∧
      (∀ k₁ k₂, e j₁ k₁ ≠ e j₂ k₂) := by
    intro j₁ j₂ hne
    have hsc_in : ∀ j, (infFacePerm R).SameCycle (segs.get j).1 (d_in_inf j) := fun j ↦
      ⟨-1, rfl⟩
    refine ⟨fun h ↦ hdist_fin j₁ j₂ hne
        ((hsc_in j₁).trans ((Subtype.ext (hlift_inj h)) ▸ (hsc_in j₂).symm)),
      fun k h ↦ hdist_fin j₁ j₂ hne
        ((hsc_in j₁).trans ((Subtype.ext (hlift_inj h)) ▸ (segDart_sameCycle _ k).symm)),
      fun k₁ k₂ h ↦ hne (hseg_inj j₁ j₂ k₁ k₂ (Subtype.ext (hlift_inj h))).1⟩
  have hb_inj : ∀ (j₁ j₂ : Fin segs.length)
      (k₁ : Fin (m j₁ + 1)) (k₂ : Fin (m j₂ + 1)),
      b j₁ k₁ = b j₂ k₂ → j₁ = j₂ ∧ k₁.1 = k₂.1 := by
    intro j₁ j₂ k₁ k₂ h
    have hs : (⟨j₁, k₁⟩ : RimIdx) = ⟨j₂, k₂⟩ := ULift.up.inj (Sum.inr.inj h)
    cases hs
    exact ⟨rfl, rfl⟩
  have hb_iso : ∀ (j : Fin segs.length) (k : Fin (m j + 1)) (w : U), ¬ M₀.Adj (b j k) w := by
    intro j k w hw; rcases w with _ | _ <;> exact hw
  obtain ⟨M, RM, hle, hPM, hadj_M, hfp_old, hfp_rim, hfp_edge, hfp_corn⟩ :=
    attachBufferSegments hP₀ m d_in e b hchain0 hchain he_inj hdin_ne hdisj_dart hb_inj hb_iso
  -- Define embedding `ι : BufDom B segs → U`.
  let ι : BufDom B segs → U := fun x ↦
    match x with
    | ⟨.inl v, hv⟩ => .inl (.inl ⟨v, hv⟩)
    | ⟨.inr _, hd⟩ => b hd.choose hd.choose_spec.choose
  have hι_inl : ∀ (v : V) (hv : v ∈ B), ι ⟨.inl v, hv⟩ = .inl (.inl ⟨v, hv⟩) :=
    fun _ _ ↦ rfl
  have hι_inr : ∀ (j : Fin segs.length) (k : Fin (m j + 1))
      (hm : segDart (segs.get j) k ∈ RimSet segs),
      ι ⟨.inr (segDart (segs.get j) k), hm⟩ = b j k := by
    intro j k hm
    change b hm.choose hm.choose_spec.choose = b j k
    have heq : segDart (segs.get j) k = segDart (segs.get hm.choose) hm.choose_spec.choose :=
      hm.choose_spec.choose_spec
    obtain ⟨hj, hk⟩ := hseg_inj j hm.choose k hm.choose_spec.choose heq
    have hpair_eq : ∀ {j₁ j₂ : Fin segs.length}
        {k₁ : Fin (m j₁ + 1)} {k₂ : Fin (m j₂ + 1)},
        j₁ = j₂ → k₁.1 = k₂.1 → (⟨j₁, k₁⟩ : RimIdx) = ⟨j₂, k₂⟩ := by
      rintro j₁ _ k₁ k₂ rfl hk'; exact congrArg (Sigma.mk j₁) (Fin.ext hk')
    have hpair : (⟨hm.choose, hm.choose_spec.choose⟩ : RimIdx) = ⟨j, k⟩ :=
      hpair_eq hj.symm hk.symm
    exact congrArg (fun p : RimIdx ↦ Sum.inr (ULift.up p)) hpair
  have hι_inj : Function.Injective ι := by
    rintro ⟨v₁ | d₁, h1⟩ ⟨v₂ | d₂, h2⟩ h
    · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj h))))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · obtain ⟨j₁, k₁, rfl⟩ := h1
      obtain ⟨j₂, k₂, rfl⟩ := h2
      rw [hι_inr j₁ k₁ ⟨j₁, k₁, rfl⟩, hι_inr j₂ k₂ ⟨j₂, k₂, rfl⟩] at h
      obtain ⟨hj, hk⟩ := hb_inj j₁ j₂ k₁ k₂ h
      subst hj
      have hk' : k₁ = k₂ := Fin.ext hk
      subst hk'; rfl
  -- Exact adjacency on `BufDom B segs`.
  have hι_adj : ∀ x y : BufDom B segs, M.Adj (ι x) (ι y) ↔ (bufGraph G R).Adj x.1 y.1 := by
    rintro ⟨u | d₁, h1⟩ ⟨v | d₂, h2⟩
    · rw [hι_inl u h1, hι_inl v h2, hadj_M]
      constructor
      · rintro (h | ⟨j, k, ⟨hb, _⟩ | ⟨hb, _⟩⟩ | ⟨j, i, ⟨hb, _⟩ | ⟨hb, _⟩⟩)
        · exact (componentContract_adj_inl_inl (G := G) (B := B) ⟨u, h1⟩ ⟨v, h2⟩).mp h
        · exact (Sum.inl_ne_inr hb).elim
        · exact (Sum.inl_ne_inr hb).elim
        · exact (Sum.inl_ne_inr hb).elim
        · exact (Sum.inl_ne_inr hb).elim
      · intro h; exact Or.inl ((componentContract_adj_inl_inl _ _).mpr h)
    · obtain ⟨j, k, rfl⟩ := h2
      rw [hι_inl u h1, hι_inr j k ⟨j, k, rfl⟩, hadj_M]
      constructor
      · rintro (h | ⟨j', k', ⟨hb, _⟩ | ⟨hb, hxy⟩⟩ |
          ⟨j', i', ⟨hb, _⟩ | ⟨_, hb⟩⟩)
        · exact h.elim
        · exact (Sum.inl_ne_inr hb).elim
        · obtain ⟨hj, hk⟩ := hb_inj j j' k k' hb
          subst hj; have hk' : k = k' := Fin.ext hk; subst hk'
          rcases hxy with hfst | hsnd
          · exact Or.inl (congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj hfst))).symm
          · exact Or.inr (congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj hsnd))).symm
        · exact (Sum.inl_ne_inr hb).elim
        · exact (Sum.inl_ne_inr hb).elim
      · rintro (hf | hs)
        · exact Or.inr (Or.inl ⟨j, k, Or.inr ⟨rfl, Or.inl
            (congrArg Sum.inl (congrArg Sum.inl (Subtype.ext hf.symm)))⟩⟩)
        · exact Or.inr (Or.inl ⟨j, k, Or.inr ⟨rfl, Or.inr
            (congrArg Sum.inl (congrArg Sum.inl (Subtype.ext hs.symm)))⟩⟩)
    · obtain ⟨j, k, rfl⟩ := h1
      rw [hι_inr j k ⟨j, k, rfl⟩, hι_inl v h2, hadj_M]
      constructor
      · rintro (h | ⟨j', k', ⟨hb, hxy⟩ | ⟨hb, _⟩⟩ |
          ⟨j', i', ⟨_, hb⟩ | ⟨hb, _⟩⟩)
        · exact h.elim
        · obtain ⟨hj, hk⟩ := hb_inj j j' k k' hb
          subst hj; have hk' : k = k' := Fin.ext hk; subst hk'
          rcases hxy with hfst | hsnd
          · exact Or.inl (congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj hfst))).symm
          · exact Or.inr (congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj hsnd))).symm
        · exact (Sum.inl_ne_inr hb).elim
        · exact (Sum.inl_ne_inr hb).elim
        · exact (Sum.inl_ne_inr hb).elim
      · rintro (hf | hs)
        · exact Or.inr (Or.inl ⟨j, k, Or.inl ⟨rfl, Or.inl
            (congrArg Sum.inl (congrArg Sum.inl (Subtype.ext hf.symm)))⟩⟩)
        · exact Or.inr (Or.inl ⟨j, k, Or.inl ⟨rfl, Or.inr
            (congrArg Sum.inl (congrArg Sum.inl (Subtype.ext hs.symm)))⟩⟩)
    · obtain ⟨j₁, k₁, rfl⟩ := h1
      obtain ⟨j₂, k₂, rfl⟩ := h2
      rw [hι_inr j₁ k₁ ⟨j₁, k₁, rfl⟩, hι_inr j₂ k₂ ⟨j₂, k₂, rfl⟩, hadj_M]
      constructor
      · rintro (h | ⟨j', k', ⟨_, hxy | hxy⟩ | ⟨_, hxy | hxy⟩⟩ |
          ⟨j', i', ⟨h1b, h2b⟩ | ⟨h1b, h2b⟩⟩)
        · exact h.elim
        · exact (Sum.inr_ne_inl hxy).elim
        · exact (Sum.inr_ne_inl hxy).elim
        · exact (Sum.inr_ne_inl hxy).elim
        · exact (Sum.inr_ne_inl hxy).elim
        · rcases hb_inj j₁ j' k₁ i'.castSucc h1b with ⟨rfl, hk1⟩
          rcases hb_inj j₂ j₁ k₂ i'.succ h2b with ⟨rfl, hk2⟩
          have hk1' : k₁ = i'.castSucc := Fin.ext hk1
          have hk2' : k₂ = i'.succ := Fin.ext hk2
          subst hk1'; subst hk2'
          exact Or.inl (segDart_succ (segs.get j₂) i')
        · rcases hb_inj j₂ j' k₂ i'.castSucc h1b with ⟨rfl, hk1⟩
          rcases hb_inj j₁ j₂ k₁ i'.succ h2b with ⟨rfl, hk2⟩
          have hk1' : k₂ = i'.castSucc := Fin.ext hk1
          have hk2' : k₁ = i'.succ := Fin.ext hk2
          subst hk1'; subst hk2'
          exact Or.inr (segDart_succ (segs.get j₁) i')
      · rintro (h12 | h21)
        · have hsc : (infFacePerm R).SameCycle (segs.get j₁).1 (segs.get j₂).1 :=
            ((segDart_sameCycle _ k₁).trans ⟨1, by rw [zpow_one]; exact h12⟩).trans
              (segDart_sameCycle _ k₂).symm
          have hj : j₁ = j₂ := by_contra fun hne ↦ hdist_fin j₁ j₂ hne hsc
          subst hj
          have hstep : (infFacePerm R ^ ((k₁.1 : ℤ) + 1)) (segs.get j₁).1 =
              (infFacePerm R ^ (k₂.1 : ℤ)) (segs.get j₁).1 := by
            rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact h12
          have hk_eq : (k₁.1 : ℤ) + 1 = (k₂.1 : ℤ) :=
            infFacePerm_zpow_injective h3 hL (segs.get j₁).1 hstep
          let i : Fin (m j₁) := ⟨k₁.1, by have := k₂.isLt; dsimp only [m]; omega⟩
          have hk1' : k₁ = i.castSucc := Fin.ext rfl
          have hk2' : k₂ = i.succ := Fin.ext (by simp [i]; omega)
          exact Or.inr (Or.inr ⟨j₁, i, Or.inl ⟨by rw [hk1'], by rw [hk2']⟩⟩)
        · have hsc : (infFacePerm R).SameCycle (segs.get j₂).1 (segs.get j₁).1 :=
            ((segDart_sameCycle _ k₂).trans ⟨1, by rw [zpow_one]; exact h21⟩).trans
              (segDart_sameCycle _ k₁).symm
          have hj : j₂ = j₁ := by_contra fun hne ↦ hdist_fin j₂ j₁ hne hsc
          subst hj
          have hstep : (infFacePerm R ^ ((k₂.1 : ℤ) + 1)) (segs.get j₂).1 =
              (infFacePerm R ^ (k₁.1 : ℤ)) (segs.get j₂).1 := by
            rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact h21
          have hk_eq : (k₂.1 : ℤ) + 1 = (k₁.1 : ℤ) :=
            infFacePerm_zpow_injective h3 hL (segs.get j₂).1 hstep
          let i : Fin (m j₂) := ⟨k₂.1, by have := k₁.isLt; dsimp only [m]; omega⟩
          have hk2' : k₂ = i.castSucc := Fin.ext rfl
          have hk1' : k₁ = i.succ := Fin.ext (by simp [i]; omega)
          exact Or.inr (Or.inr ⟨j₂, i, Or.inr ⟨by rw [hk2'], by rw [hk1']⟩⟩)
  -- Helper: `RM.rot d = RM.facePerm d.symm`.
  have hrot_eq_fp : ∀ d : M.Dart, RM.rot d = RM.facePerm d.symm := fun d ↦ by
    rw [RotationScheme.facePerm_apply, Dart.symm_symm]
  refine ⟨B, hSV_B, U, inferInstance, M, RM, ι, hPM, hι_inj, hι_adj,
    fun j k ↦ ⟨(hSB_core _ (hseg_mem_core j k).1).1, (hSB_core _ (hseg_mem_core j k).2).1⟩,
    ?_, ?_, ?_⟩
  · -- Rim path `RM.facePerm`.
    intro j i hi x0 x1 x2 h1 h2
    have hx0 : ι x0 = b j i.castSucc := hι_inr j i.castSucc _
    have hx1 : ι x1 = b j i.succ := hι_inr j i.succ _
    have hx2 : ι x2 = b j ⟨i.1 + 2, by dsimp only [m]; omega⟩ :=
      hι_inr j ⟨i.1 + 2, by dsimp only [m]; omega⟩ _
    have h1' : M.Adj (b j i.castSucc) (b j i.succ) := hx0 ▸ hx1 ▸ h1
    have h2' : M.Adj (b j ⟨i.1 + 1, by dsimp only [m]; omega⟩)
        (b j ⟨i.1 + 2, by dsimp only [m]; omega⟩) :=
      hx1 ▸ hx2 ▸ h2
    have hst := hfp_rim j i hi h1' h2'
    have hd1 : (⟨(ι x0, ι x1), h1⟩ : M.Dart) = ⟨(b j i.castSucc, b j i.succ), h1'⟩ :=
      Dart.ext _ _ (Prod.ext hx0 hx1)
    have hd2 : (⟨(b j ⟨i.1 + 1, by dsimp only [m]; omega⟩,
        b j ⟨i.1 + 2, by dsimp only [m]; omega⟩), h2'⟩ : M.Dart) =
        ⟨(ι x1, ι x2), h2⟩ := Dart.ext _ _ (Prod.ext hx1.symm hx2.symm)
    rw [hd1, hst, hd2]
  · -- Full neighborhood and exact `RM.rot` at interior `v ∈ S_V`.
    intro v hvS hvB hrim x
    have hvCore : v ∈ S_core := Or.inl hvS
    refine ⟨fun u hu ↦ ?_, fun d hdfst y hdsnd hadj ↦ ?_⟩
    · rw [hι_inl v hvB, hadj_M] at hu
      rcases hu with hM₀ | ⟨j, k, ⟨hb, _⟩ | ⟨rfl, _⟩⟩ |
        ⟨j, i, ⟨hb, _⟩ | ⟨_, hb⟩⟩
      · rcases u with c | r
        · rcases c with w | comp
          · exact ⟨⟨.inl w.1, w.2⟩, rfl⟩
          · -- Impossible since `closedNbhd G S_core ⊆ B`!
            obtain ⟨_, v', hv', w', hw', hvw'⟩ := hM₀
            have hv'_eq : v' = v := hv'
            exact (hw'.1 ((hSB_core v hvCore).2 w' (hv'_eq ▸ hvw'))).elim
        · exact hM₀.elim
      · exact (Sum.inl_ne_inr hb).elim
      · exact ⟨⟨.inr (segDart (segs.get j) k), ⟨j, k, rfl⟩⟩, (hι_inr j k _).symm⟩
      · exact (Sum.inl_ne_inr hb).elim
      · exact (Sum.inl_ne_inr hb).elim
    · -- Match `RM.rot` with `bufRotScheme R` at `.inl v`.
      rcases d with ⟨⟨u' | d₁, w' | d₂⟩, hd_adj⟩
      · have hu : u' = v := Sum.inl.inj hdfst; subst hu
        let a : G.Dart := ⟨(u', w'), hd_adj⟩
        have hwB : w' ∈ B := (hSB_core u' hvCore).2 w' hd_adj
        have hy_eq : y = ⟨.inl w', hwB⟩ := Subtype.ext hdsnd.symm
        subst hy_eq
        by_cases hfin : R.HasFiniteFace a.symm
        · -- Old finite-face dart: `a.symm` is never `d_in j` or `e j k`.
          have hrB : (R.rot a).snd ∈ B := by
            have hfst : (R.rot a).fst = u' := R.fst_rot a
            exact (hSB_core u' hvCore).2 (R.rot a).snd (hfst ▸ (R.rot a).adj)
          let r : BufDom B segs := ⟨.inl (R.rot a).snd, hrB⟩
          refine ⟨r, ?_, ?_⟩
          · rw [hrot_eq_fp]
            have hsym_eq : (⟨(ι x, ι ⟨.inl w', hwB⟩), hadj⟩ : M.Dart).symm =
                dartLiftOfLe hle (liftGDart a.symm hwB hvB) := rfl
            rw [hsym_eq, hfp_old (liftGDart a.symm hwB hvB) (fun j ↦
              ⟨fun h ↦ (d_in_inf j).2 ((hlift_inj h) ▸ hfin),
               fun k h ↦ (segDart (segs.get j) k).2 ((hlift_inj h) ▸ hfin)⟩)]
            have hfp0 := hR₀_fp_of_snd a.symm hwB hvCore
            rw [hfp0]
            rfl
          · change ((bufRotScheme R).rot ⟨(.inl a.fst, .inl a.snd), a.adj⟩).snd =
              .inl (R.rot a).snd
            rw [bufRotScheme_rot_inl_inl_fin R a hfin]
        · -- Old infinite-face dart: `d_inf := ⟨a.symm, hfin⟩ ∈ RimInt segs`.
          let d_inf : InfDart R := ⟨a.symm, hfin⟩
          have hd_int : d_inf ∈ RimInt segs := hrim d_inf (Or.inr rfl)
          obtain ⟨j, k, _, _, hdk⟩ := hd_int
          let r : BufDom B segs := ⟨.inr d_inf, ⟨j, k, hdk⟩⟩
          refine ⟨r, ?_, ?_⟩
          · rw [hrot_eq_fp]
            have hsym_eq : (⟨(ι x, ι ⟨.inl w', hwB⟩), hadj⟩ : M.Dart).symm =
                dartLiftOfLe hle (e j k) := by
              apply Dart.ext; apply Prod.ext
              · exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext
                  (congrArg (fun z : InfDart R ↦ z.1.fst) hdk)))
              · exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext
                  (congrArg (fun z : InfDart R ↦ z.1.snd) hdk)))
            have hsr : M.Adj (e j k).snd (b j k) :=
              (hadj_M _ _).mpr (Or.inr (Or.inl ⟨j, k, Or.inr ⟨rfl, Or.inr rfl⟩⟩))
            have hfr : M.Adj (b j k) (e j k).fst :=
              (hadj_M _ _).mpr (Or.inr (Or.inl ⟨j, k, Or.inl ⟨rfl, Or.inl rfl⟩⟩))
            rw [hsym_eq, (hfp_edge j k hsr hfr).1]
            change b j k = ι r
            have hr_eq : r = ⟨.inr (segDart (segs.get j) k), ⟨j, k, rfl⟩⟩ :=
              Subtype.ext (congrArg Sum.inr hdk)
            rw [hr_eq, hι_inr j k ⟨j, k, rfl⟩]
          · change ((bufRotScheme R).rot ⟨(.inl a.fst, .inl a.snd), a.adj⟩).snd = .inr d_inf
            rw [bufRotScheme_rot_inl_inl_inf R a hfin]
      · have hu : u' = v := Sum.inl.inj hdfst; subst hu
        have hd2_int : d₂ ∈ RimInt segs := hrim d₂ hd_adj
        obtain ⟨j, k, hk0, hkm, hdk⟩ := hd2_int
        have hy_eq : y = ⟨.inr (segDart (segs.get j) k), ⟨j, k, rfl⟩⟩ :=
          Subtype.ext (hdsnd.symm.trans (congrArg Sum.inr hdk))
        subst hy_eq
        by_cases hs : d₂.1.snd = u'
        · -- `d₂.1.snd = u'`: `rot` advances to `infFacePerm R d₂`.
          let i : Fin (m j) := ⟨k.1, hkm⟩
          let r : BufDom B segs := ⟨.inr (segDart (segs.get j) i.succ), ⟨j, i.succ, rfl⟩⟩
          refine ⟨r, ?_, ?_⟩
          · rw [hrot_eq_fp]
            have h1c : M.Adj (b j i.castSucc) (e j i.castSucc).snd :=
              (hadj_M _ _).mpr (Or.inr (Or.inl ⟨j, i.castSucc, Or.inl ⟨rfl, Or.inr rfl⟩⟩))
            have hfst_i : (e j i.succ).fst = (e j i.castSucc).snd := by
              rw [← hchain j i]; exact R₀.fst_facePerm (e j i.castSucc)
            have h2c : M.Adj (e j i.castSucc).snd (b j i.succ) :=
              (hadj_M _ _).mpr
                (Or.inr (Or.inl ⟨j, i.succ, Or.inr ⟨rfl, Or.inl hfst_i.symm⟩⟩))
            have h3c : M.Adj (b j i.succ) (b j i.castSucc) :=
              (hadj_M _ _).mpr (Or.inr (Or.inr ⟨j, i, Or.inr ⟨rfl, rfl⟩⟩))
            have hsym_eq : (⟨(ι x, ι ⟨.inr (segDart (segs.get j) k), ⟨j, k, rfl⟩⟩),
                hadj⟩ : M.Dart).symm = ⟨(b j i.castSucc, (e j i.castSucc).snd), h1c⟩ := by
              apply Dart.ext; apply Prod.ext
              · exact hι_inr j k _
              · exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext
                  (hs.symm.trans (congrArg (fun z : InfDart R ↦ z.1.snd) hdk))))
            rw [hsym_eq, (hfp_corn j i h1c h2c h3c).1]
            exact (hι_inr j i.succ _).symm
          · have hrot := bufRotScheme_rot_inl_inr_snd R d₂
            have hd_eq : (⟨(.inl u', .inr d₂), hd_adj⟩ : (bufGraph G R).Dart) =
                ⟨(.inl d₂.1.snd, .inr d₂), Or.inr rfl⟩ :=
              Dart.ext _ _ (Prod.ext (congrArg Sum.inl hs.symm) rfl)
            rw [hd_eq, hrot]
            exact congrArg Sum.inr ((congrArg (infFacePerm R) hdk).trans (segDart_succ _ i))
        · -- `d₂.1.fst = u'`: `rot` advances to `.inl d₂.1.snd`.
          have hf : d₂.1.fst = u' := hd_adj.resolve_right hs
          have hwB : d₂.1.snd ∈ B := (hSB_core u' hvCore).2 d₂.1.snd (hf ▸ d₂.1.adj)
          let r : BufDom B segs := ⟨.inl d₂.1.snd, hwB⟩
          refine ⟨r, ?_, ?_⟩
          · rw [hrot_eq_fp]
            have hsr : M.Adj (e j k).snd (b j k) :=
              (hadj_M _ _).mpr (Or.inr (Or.inl ⟨j, k, Or.inr ⟨rfl, Or.inr rfl⟩⟩))
            have hfr : M.Adj (b j k) (e j k).fst :=
              (hadj_M _ _).mpr (Or.inr (Or.inl ⟨j, k, Or.inl ⟨rfl, Or.inl rfl⟩⟩))
            have hsym_eq : (⟨(ι x, ι ⟨.inr (segDart (segs.get j) k), ⟨j, k, rfl⟩⟩),
                hadj⟩ : M.Dart).symm = ⟨(b j k, (e j k).fst), hfr⟩ := by
              apply Dart.ext; apply Prod.ext
              · exact hι_inr j k _
              · exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext
                  (hf.symm.trans (congrArg (fun z : InfDart R ↦ z.1.fst) hdk))))
            rw [hsym_eq, (hfp_edge j k hsr hfr).2.2]
            exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext
              (congrArg (fun z : InfDart R ↦ z.1.snd) hdk).symm))
          · have hrot := bufRotScheme_rot_inl_inr_fst R d₂
            have hd_eq : (⟨(.inl u', .inr d₂), hd_adj⟩ : (bufGraph G R).Dart) =
                ⟨(.inl d₂.1.fst, .inr d₂), Or.inl rfl⟩ :=
              Dart.ext _ _ (Prod.ext (congrArg Sum.inl hf.symm) rfl)
            rw [hd_eq, hrot]
      · exact (Sum.inr_ne_inl hdfst).elim
      · exact (Sum.inr_ne_inl hdfst).elim
  · -- Full neighborhood and exact `RM.rot` at interior rim vertex `b j k` (`0 < k < m j`).
    intro j k hk0 hkm x
    let dk := segDart (segs.get j) k
    have hx_eq : ι x = b j k := hι_inr j k _
    refine ⟨fun u hu ↦ ?_, fun d hdfst y hdsnd hadj ↦ ?_⟩
    · rw [hx_eq, hadj_M] at hu
      rcases hu with hM₀ | ⟨j', k', ⟨hb, hxy⟩ | ⟨_, hb⟩⟩ |
        ⟨j', i', ⟨hb, hxy⟩ | ⟨hxy, hb⟩⟩
      · exact hb_iso j k u hM₀ |>.elim
      · obtain ⟨hj, hk⟩ := hb_inj j j' k k' hb
        subst hj; have hk' : k = k' := Fin.ext hk; subst hk'
        rcases hxy with rfl | rfl
        · exact ⟨⟨.inl dk.1.fst, (hSB_core _ (hseg_mem_core j k).1).1⟩, rfl⟩
        · exact ⟨⟨.inl dk.1.snd, (hSB_core _ (hseg_mem_core j k).2).1⟩, rfl⟩
      · rcases hb with h1 | h1
        · exact (Sum.inr_ne_inl h1).elim
        · exact (Sum.inr_ne_inl h1).elim
      · obtain ⟨hj, _⟩ := hb_inj j j' k i'.castSucc hb; subst hj
        subst hxy
        exact ⟨⟨.inr (segDart (segs.get j) i'.succ), ⟨j, i'.succ, rfl⟩⟩,
          (hι_inr j i'.succ _).symm⟩
      · obtain ⟨hj, _⟩ := hb_inj j j' k i'.succ hb; subst hj
        subst hxy
        exact ⟨⟨.inr (segDart (segs.get j) i'.castSucc), ⟨j, i'.castSucc, rfl⟩⟩,
          (hι_inr j i'.castSucc _).symm⟩
    · -- Match 4-cycle of `RM.rot` at `b j k` with `bufRotScheme_rot_inr_cycle`.
      let i_next : Fin (m j) := ⟨k.1, hkm⟩
      let i_prev : Fin (m j) := ⟨k.1 - 1, by dsimp only [m]; omega⟩
      have hkp : i_prev.succ = k := Fin.ext (by simp [i_prev]; omega)
      have hkn : i_next.castSucc = k := Fin.ext rfl
      have hcyc := bufRotScheme_rot_inr_cycle R dk
      rcases d with ⟨⟨u' | d₁, v' | d₂⟩, hd_adj⟩
      · exact (Sum.inl_ne_inr hdfst).elim
      · exact (Sum.inl_ne_inr hdfst).elim
      · have hd1 : d₁ = dk := Sum.inr.inj hdfst; subst hd1
        rcases hd_adj with rfl | rfl
        · -- `b j k → dk.1.fst` rotates to `b j i_prev.castSucc`.
          let r : BufDom B segs := ⟨.inr (segDart (segs.get j) i_prev.castSucc),
            ⟨j, i_prev.castSucc, rfl⟩⟩
          refine ⟨r, ?_, ?_⟩
          · rw [hrot_eq_fp]
            have h1c : M.Adj (b j i_prev.castSucc) (e j i_prev.castSucc).snd :=
              (hadj_M _ _).mpr
                (Or.inr (Or.inl ⟨j, i_prev.castSucc, Or.inl ⟨rfl, Or.inr rfl⟩⟩))
            have hfst_p : (e j i_prev.succ).fst = (e j i_prev.castSucc).snd := by
              rw [← hchain j i_prev]; exact R₀.fst_facePerm (e j i_prev.castSucc)
            have h2c : M.Adj (e j i_prev.castSucc).snd (b j i_prev.succ) :=
              (hadj_M _ _).mpr
                (Or.inr (Or.inl ⟨j, i_prev.succ, Or.inr ⟨rfl, Or.inl hfst_p.symm⟩⟩))
            have h3c : M.Adj (b j i_prev.succ) (b j i_prev.castSucc) :=
              (hadj_M _ _).mpr (Or.inr (Or.inr ⟨j, i_prev, Or.inr ⟨rfl, rfl⟩⟩))
            have hsym_eq : (⟨(ι x, ι y), hadj⟩ : M.Dart).symm =
                ⟨((e j i_prev.castSucc).snd, b j i_prev.succ), h2c⟩ := by
              apply Dart.ext; apply Prod.ext
              · change ι y = (e j i_prev.castSucc).snd
                have hy_eq : y = ⟨.inl dk.1.fst, (hSB_core _ (hseg_mem_core j k).1).1⟩ :=
                  Subtype.ext hdsnd.symm
                rw [hy_eq, hι_inl]
                exact (congrArg Sum.inl (congrArg Sum.inl (Subtype.ext
                  (congrArg (fun z : Fin (m j + 1) ↦
                    (segDart (segs.get j) z).1.fst) hkp.symm)))).trans
                  hfst_p
              · change ι x = b j i_prev.succ
                rw [hx_eq, ← hkp]
            rw [hsym_eq, (hfp_corn j i_prev h1c h2c h3c).2.1]
            exact (hι_inr j i_prev.castSucc _).symm
          · rw [hcyc.2.2.1]
            have hprev_eq : (infFacePerm R)⁻¹ dk = segDart (segs.get j) i_prev.castSucc := by
              apply (infFacePerm R).injective
              rw [Equiv.Perm.inv_def, (infFacePerm R).apply_symm_apply, segDart_succ, hkp]
            exact congrArg Sum.inr hprev_eq
        · -- `b j k → dk.1.snd` rotates to `dk.1.fst`.
          let r : BufDom B segs := ⟨.inl dk.1.fst, (hSB_core _ (hseg_mem_core j k).1).1⟩
          refine ⟨r, ?_, ?_⟩
          · rw [hrot_eq_fp]
            have hsr : M.Adj (e j k).snd (b j k) :=
              (hadj_M _ _).mpr (Or.inr (Or.inl ⟨j, k, Or.inr ⟨rfl, Or.inr rfl⟩⟩))
            have hfr : M.Adj (b j k) (e j k).fst :=
              (hadj_M _ _).mpr (Or.inr (Or.inl ⟨j, k, Or.inl ⟨rfl, Or.inl rfl⟩⟩))
            have hsym_eq : (⟨(ι x, ι y), hadj⟩ : M.Dart).symm =
                ⟨((e j k).snd, b j k), hsr⟩ := by
              apply Dart.ext; apply Prod.ext
              · change ι y = (e j k).snd
                have hy_eq : y = ⟨.inl dk.1.snd, (hSB_core _ (hseg_mem_core j k).2).1⟩ :=
                  Subtype.ext hdsnd.symm
                rw [hy_eq, hι_inl]
              · exact hx_eq
            rw [hsym_eq, (hfp_edge j k hsr hfr).2.1]
          · rw [hcyc.2.1]
      · have hd1 : d₁ = dk := Sum.inr.inj hdfst; subst hd1
        rcases hd_adj with rfl | hback
        · -- `b j k → b j i_next.succ` rotates to `dk.1.snd`.
          let r : BufDom B segs := ⟨.inl dk.1.snd, (hSB_core _ (hseg_mem_core j k).2).1⟩
          refine ⟨r, ?_, ?_⟩
          · rw [hrot_eq_fp]
            have h1c : M.Adj (b j i_next.castSucc) (e j i_next.castSucc).snd :=
              (hadj_M _ _).mpr
                (Or.inr (Or.inl ⟨j, i_next.castSucc, Or.inl ⟨rfl, Or.inr rfl⟩⟩))
            have hfst_n : (e j i_next.succ).fst = (e j i_next.castSucc).snd := by
              rw [← hchain j i_next]; exact R₀.fst_facePerm (e j i_next.castSucc)
            have h2c : M.Adj (e j i_next.castSucc).snd (b j i_next.succ) :=
              (hadj_M _ _).mpr
                (Or.inr (Or.inl ⟨j, i_next.succ, Or.inr ⟨rfl, Or.inl hfst_n.symm⟩⟩))
            have h3c : M.Adj (b j i_next.succ) (b j i_next.castSucc) :=
              (hadj_M _ _).mpr (Or.inr (Or.inr ⟨j, i_next, Or.inr ⟨rfl, rfl⟩⟩))
            have hsym_eq : (⟨(ι x, ι y), hadj⟩ : M.Dart).symm =
                ⟨(b j i_next.succ, b j i_next.castSucc), h3c⟩ := by
              apply Dart.ext; apply Prod.ext
              · change ι y = b j i_next.succ
                have hy_eq : y = ⟨.inr (segDart (segs.get j) i_next.succ),
                    ⟨j, i_next.succ, rfl⟩⟩ :=
                  Subtype.ext (hdsnd.symm.trans (congrArg Sum.inr (segDart_succ _ i_next)))
                rw [hy_eq]; exact hι_inr j i_next.succ ⟨j, i_next.succ, rfl⟩
              · change ι x = b j i_next.castSucc
                rw [hx_eq, ← hkn]
            rw [hsym_eq, (hfp_corn j i_next h1c h2c h3c).2.2]; rfl
          · rw [hcyc.1]
        · -- `b j k → b j i_prev.castSucc` rotates to `b j i_next.succ`.
          have hd2_eq : d₂ = (infFacePerm R)⁻¹ dk := by
            rw [← hback]; exact ((infFacePerm R).symm_apply_apply d₂).symm
          have hprev_eq : (infFacePerm R)⁻¹ dk = segDart (segs.get j) i_prev.castSucc := by
            apply (infFacePerm R).injective
            rw [Equiv.Perm.inv_def, (infFacePerm R).apply_symm_apply, segDart_succ, hkp]
          let r : BufDom B segs := ⟨.inr (segDart (segs.get j) i_next.succ),
            ⟨j, i_next.succ, rfl⟩⟩
          refine ⟨r, ?_, ?_⟩
          · rw [hrot_eq_fp]
            have hi_lt : i_prev.1 + 1 < m j := by simp only [i_prev, m]; omega
            have h1r : M.Adj (b j i_prev.castSucc) (b j i_prev.succ) :=
              (hadj_M _ _).mpr (Or.inr (Or.inr ⟨j, i_prev, Or.inl ⟨rfl, rfl⟩⟩))
            have h2r : M.Adj (b j ⟨i_prev.1 + 1, by omega⟩)
                (b j ⟨i_prev.1 + 2, by omega⟩) :=
              (hadj_M _ _).mpr (Or.inr (Or.inr ⟨j, i_next, Or.inl
                ⟨congrArg (b j) (Fin.ext (by simp [i_prev, i_next]; omega)),
                 congrArg (b j) (Fin.ext (by simp [i_prev, i_next]; omega))⟩⟩))
            have hsym_eq : (⟨(ι x, ι y), hadj⟩ : M.Dart).symm =
                ⟨(b j i_prev.castSucc, b j i_prev.succ), h1r⟩ := by
              apply Dart.ext; apply Prod.ext
              · change ι y = b j i_prev.castSucc
                have hy_eq : y = ⟨.inr (segDart (segs.get j) i_prev.castSucc),
                    ⟨j, i_prev.castSucc, rfl⟩⟩ :=
                  Subtype.ext (hdsnd.symm.trans (congrArg Sum.inr (hd2_eq.trans hprev_eq)))
                rw [hy_eq]; exact hι_inr j i_prev.castSucc ⟨j, i_prev.castSucc, rfl⟩
              · change ι x = b j i_prev.succ
                rw [hx_eq, ← hkp]
            rw [hsym_eq, hfp_rim j i_prev hi_lt h1r h2r]
            change b j ⟨i_prev.1 + 2, by omega⟩ = ι r
            have hi2 : (⟨i_prev.1 + 2, by omega⟩ : Fin (m j + 1)) = i_next.succ :=
              Fin.ext (by simp [i_prev, i_next]; omega)
            rw [hi2]
            exact (hι_inr j i_next.succ ⟨j, i_next.succ, rfl⟩).symm
          · have hd_eq : (⟨(.inr dk, .inr d₂), Or.inr hback⟩ : (bufGraph G R).Dart) =
                ⟨(.inr dk, .inr ((infFacePerm R)⁻¹ dk)),
                  Or.inr ((infFacePerm R).apply_symm_apply dk)⟩ :=
              Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr hd2_eq))
            rw [hd_eq, hcyc.2.2.2]
            exact congrArg Sum.inr (segDart_succ _ i_next)

end FiniteBuffer

end SimpleGraph
