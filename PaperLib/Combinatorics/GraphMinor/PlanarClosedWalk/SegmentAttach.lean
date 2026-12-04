module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.EdgeInsert

/-!
# Triangulated Rim-Segment Attachment on Finite Planar Maps

This module constructs genus-0 planar map surgery attaching one or several disjoint triangulated
rim segments along facial dart chains inside a finite planar map.

## Main declarations

* `SimpleGraph.isPlanarMap_botRot`: the empty graph on a finite vertex set is a genus-0 planar map.
* `SimpleGraph.dartLiftOfLe`: lift of a dart along a subgraph inclusion `M ≤ M'`.
* `SimpleGraph.attachBufferSegment`: attaches a single triangulated rim segment `b 0, ..., b m`
  along a facial dart chain `d_in ↦ e 0 ↦ ... ↦ e m` using pendant and chord insertions from
  `EdgeInsert.lean`, preserving `IsPlanarMap` and exact `facePerm` outside `{d_in, e 0, ..., e m}`.
* `SimpleGraph.attachBufferSegments`: iterates `attachBufferSegment` over finitely many pairwise
  dart-disjoint facial chains.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Empty Planar Map and Single-Segment Attachment -/

section SegmentAttachment

variable {U : Type*}

/-- The empty graph `⊥` on any vertex type is a genus-0 planar map. -/
theorem isPlanarMap_botRot : IsPlanarMap (botRot U) := by
  rw [isPlanarMap_iff]
  have hE : Nat.card (⊥ : SimpleGraph U).edgeSet = 0 := by
    have hEmp : IsEmpty (⊥ : SimpleGraph U).edgeSet := ⟨fun ⟨e, he⟩ ↦
      Sym2.inductionOn e (fun _ _ h ↦ h) he⟩
    exact (Nat.card_congr (@Equiv.equivOfIsEmpty _ Empty hEmp inferInstance)).trans (by simp)
  have hO : permOrbitCount (botRot U).facePerm = 0 := by
    rw [permOrbitCount_def]
    have hEmpty : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid (botRot U).facePerm)) :=
      ⟨fun q ↦ Quotient.inductionOn q fun d ↦ d.adj⟩
    exact (Nat.card_congr (@Equiv.equivOfIsEmpty _ Empty hEmpty inferInstance)).trans (by simp)
  have hI : isoCount (⊥ : SimpleGraph U) = Nat.card U := by
    change Nat.card {v : U // ∀ w, ¬ (⊥ : SimpleGraph U).Adj v w} = Nat.card U
    exact Nat.card_congr
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, fun _ h ↦ h⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hC : compCount (⊥ : SimpleGraph U) = Nat.card U := by
    change Nat.card (⊥ : SimpleGraph U).ConnectedComponent = Nat.card U
    refine Nat.card_congr
      (Equiv.ofBijective (⊥ : SimpleGraph U).connectedComponentMk ⟨?_, ?_⟩).symm
    · intro a b hab
      obtain ⟨w⟩ := ConnectedComponent.exact hab
      cases w with
      | nil => rfl
      | cons h _ => exact h.elim
    · intro c
      exact ConnectedComponent.ind (fun a ↦ ⟨a, rfl⟩) c
  change (Nat.card U : ℤ) - (Nat.card (⊥ : SimpleGraph U).edgeSet : ℤ) +
    ((permOrbitCount (botRot U).facePerm + isoCount (⊥ : SimpleGraph U) : ℕ) : ℤ) =
    2 * (compCount (⊥ : SimpleGraph U) : ℤ)
  rw [hE, hO, hI, hC]
  omega

/-- Helper lifting a dart along a subgraph inclusion `M ≤ M'`. -/
def dartLiftOfLe {M M' : SimpleGraph U} (hle : M ≤ M') (d : M.Dart) : M'.Dart :=
  ⟨d.toProd, hle d.adj⟩

@[simp] lemma dartLiftOfLe_fst {M M' : SimpleGraph U} (hle : M ≤ M') (d : M.Dart) :
    (dartLiftOfLe hle d).fst = d.fst := rfl

@[simp] lemma dartLiftOfLe_snd {M M' : SimpleGraph U} (hle : M ≤ M') (d : M.Dart) :
    (dartLiftOfLe hle d).snd = d.snd := rfl

@[simp] lemma dartLiftOfLe_symm {M M' : SimpleGraph U} (hle : M ≤ M') (d : M.Dart) :
    (dartLiftOfLe hle d).symm = dartLiftOfLe hle d.symm := rfl

private lemma dartLiftOfLe_addEdgeDartLift {M M₁ : SimpleGraph U} {u v : U} (hne : u ≠ v)
    (hle : M ≤ M₁) (hle' : M ≤ addEdgeGraph M₁ u v) (d : M.Dart) :
    addEdgeDartLift hne (dartLiftOfLe hle d) = dartLiftOfLe hle' d := rfl

private lemma le_addEdgeGraph (M : SimpleGraph U) (u v : U) : M ≤ addEdgeGraph M u v :=
  le_sup_left

private lemma dart_ne_of_snd_isolated {M : SimpleGraph U} {d : M.Dart} {x : U}
    (hiso : ∀ w : U, ¬ M.Adj x w) : d.snd ≠ x := fun h ↦ hiso d.fst (h ▸ d.adj.symm)

private lemma dart_ne_of_fst_isolated {M : SimpleGraph U} {d : M.Dart} {x : U}
    (hiso : ∀ w : U, ¬ M.Adj x w) : d.fst ≠ x := fun h ↦ hiso d.snd (h ▸ d.adj)

/-- Attach a triangulated buffer rim `b 0, ..., b m` along a facial chain
`d_in ↦ e 0 ↦ e 1 ↦ ... ↦ e m` in a finite genus-0 planar map `(M, R)`.

The resulting graph `M'` on the SAME vertex type `U` adds ONLY the spoke edges
`(b k, (e k).fst)`, `(b k, (e k).snd)` and rim edges `(b k, b (k + 1))`, preserves `IsPlanarMap`,
keeps `facePerm` unchanged on every old dart outside `{d_in, e 0, ..., e m}`, satisfies the
outer facial rim chain `facePerm (b k → b (k + 1)) = (b (k + 1) → b (k + 2))`, and realizes all
edge-triangle and corner-triangle `facePerm` 3-cycles. -/
theorem attachBufferSegment [Finite U] {M : SimpleGraph U} {R : M.RotationScheme}
    (hP : IsPlanarMap R) {m : ℕ} (d_in : M.Dart) (e : Fin (m + 1) → M.Dart)
    (b : Fin (m + 1) → U)
    (hchain0 : R.facePerm d_in = e 0)
    (hchain : ∀ i : Fin m, R.facePerm (e i.castSucc) = e i.succ)
    (he_inj : Function.Injective e)
    (hdin_ne : ∀ k : Fin (m + 1), d_in ≠ e k)
    (hb_inj : Function.Injective b)
    (hb_iso : ∀ (k : Fin (m + 1)) (w : U), ¬ M.Adj (b k) w) :
    ∃ (M' : SimpleGraph U) (R' : M'.RotationScheme) (hle : M ≤ M'),
      IsPlanarMap R' ∧
      (∀ x y : U, M'.Adj x y ↔
        M.Adj x y ∨
        (∃ k : Fin (m + 1),
          (x = b k ∧ (y = (e k).fst ∨ y = (e k).snd)) ∨
          (y = b k ∧ (x = (e k).fst ∨ x = (e k).snd))) ∨
        (∃ i : Fin m,
          (x = b i.castSucc ∧ y = b i.succ) ∨
          (y = b i.castSucc ∧ x = b i.succ))) ∧
      (∀ d : M.Dart, d ≠ d_in → (∀ k : Fin (m + 1), d ≠ e k) →
        R'.facePerm (dartLiftOfLe hle d) = dartLiftOfLe hle (R.facePerm d)) ∧
      (∀ (i : Fin m) (hi : i.1 + 1 < m)
          (h1 : M'.Adj (b i.castSucc) (b i.succ))
          (h2 : M'.Adj (b ⟨i.1 + 1, by omega⟩) (b ⟨i.1 + 2, by omega⟩)),
        R'.facePerm ⟨(b i.castSucc, b i.succ), h1⟩ =
          ⟨(b ⟨i.1 + 1, by omega⟩, b ⟨i.1 + 2, by omega⟩), h2⟩) ∧
      (∀ (k : Fin (m + 1))
          (hs : M'.Adj (e k).snd (b k)) (hf : M'.Adj (b k) (e k).fst),
        R'.facePerm (dartLiftOfLe hle (e k)) = ⟨((e k).snd, b k), hs⟩ ∧
        R'.facePerm ⟨((e k).snd, b k), hs⟩ = ⟨(b k, (e k).fst), hf⟩ ∧
        R'.facePerm ⟨(b k, (e k).fst), hf⟩ = dartLiftOfLe hle (e k)) ∧
      (∀ (i : Fin m)
          (h1 : M'.Adj (b i.castSucc) (e i.castSucc).snd)
          (h2 : M'.Adj (e i.castSucc).snd (b i.succ))
          (h3 : M'.Adj (b i.succ) (b i.castSucc)),
        R'.facePerm ⟨(b i.castSucc, (e i.castSucc).snd), h1⟩ =
          ⟨((e i.castSucc).snd, b i.succ), h2⟩ ∧
        R'.facePerm ⟨((e i.castSucc).snd, b i.succ), h2⟩ =
          ⟨(b i.succ, b i.castSucc), h3⟩ ∧
        R'.facePerm ⟨(b i.succ, b i.castSucc), h3⟩ =
          ⟨(b i.castSucc, (e i.castSucc).snd), h1⟩) := by
  classical
  have hfst_succ : ∀ i : Fin m, (e i.succ).fst = (e i.castSucc).snd := fun i ↦ by
    rw [← hchain i]; exact R.fst_facePerm (e i.castSucc)
  have hdin_snd : d_in.snd = (e 0).fst := by
    have h := R.fst_facePerm d_in; rw [hchain0] at h; exact h.symm
  -- Inductive construction of stages `r = 0, 1, ..., m`.
  have hstage : ∀ (r : ℕ) (hr : r ≤ m),
      ∃ (Mr : SimpleGraph U) (Rr : Mr.RotationScheme) (hle : M ≤ Mr),
        IsPlanarMap Rr ∧
        (∀ x y : U, Mr.Adj x y ↔
          M.Adj x y ∨
          (∃ k : Fin (m + 1), k.1 ≤ r ∧
            ((x = b k ∧ (y = (e k).fst ∨ y = (e k).snd)) ∨
             (y = b k ∧ (x = (e k).fst ∨ x = (e k).snd)))) ∨
          (∃ i : Fin m, i.1 < r ∧
            ((x = b i.castSucc ∧ y = b i.succ) ∨
             (y = b i.castSucc ∧ x = b i.succ)))) ∧
        (∀ d : M.Dart, d ≠ d_in → (∀ k : Fin (m + 1), k.1 ≤ r → d ≠ e k) →
          Rr.facePerm (dartLiftOfLe hle d) = dartLiftOfLe hle (R.facePerm d)) ∧
        (∀ (hcur : Mr.Adj (b ⟨r, by omega⟩) (e ⟨r, by omega⟩).snd),
          Rr.facePerm ⟨(b ⟨r, by omega⟩, (e ⟨r, by omega⟩).snd), hcur⟩ =
            dartLiftOfLe hle (R.facePerm (e ⟨r, by omega⟩))) ∧
        (∀ (p : Mr.Dart),
          (r = 0 → p.fst = (e 0).fst ∧ p.snd = b 0) →
          (∀ (hpos : 0 < r),
            p.fst = b ⟨r - 1, by omega⟩ ∧ p.snd = b ⟨r, by omega⟩) →
          ∀ (hcur : Mr.Adj (b ⟨r, by omega⟩) (e ⟨r, by omega⟩).snd),
            Rr.facePerm p = ⟨(b ⟨r, by omega⟩, (e ⟨r, by omega⟩).snd), hcur⟩) ∧
        (∀ (i : Fin m) (hi : i.1 + 1 < r)
            (h1 : Mr.Adj (b i.castSucc) (b i.succ))
            (h2 : Mr.Adj (b ⟨i.1 + 1, by omega⟩) (b ⟨i.1 + 2, by omega⟩)),
          Rr.facePerm ⟨(b i.castSucc, b i.succ), h1⟩ =
            ⟨(b ⟨i.1 + 1, by omega⟩, b ⟨i.1 + 2, by omega⟩), h2⟩) ∧
        (∀ (k : Fin (m + 1)) (hk : k.1 ≤ r)
            (hs : Mr.Adj (e k).snd (b k)) (hf : Mr.Adj (b k) (e k).fst),
          Rr.facePerm (dartLiftOfLe hle (e k)) = ⟨((e k).snd, b k), hs⟩ ∧
          Rr.facePerm ⟨((e k).snd, b k), hs⟩ = ⟨(b k, (e k).fst), hf⟩ ∧
          Rr.facePerm ⟨(b k, (e k).fst), hf⟩ = dartLiftOfLe hle (e k)) ∧
        (∀ (i : Fin m) (hi : i.1 < r)
            (h1 : Mr.Adj (b i.castSucc) (e i.castSucc).snd)
            (h2 : Mr.Adj (e i.castSucc).snd (b i.succ))
            (h3 : Mr.Adj (b i.succ) (b i.castSucc)),
          Rr.facePerm ⟨(b i.castSucc, (e i.castSucc).snd), h1⟩ =
            ⟨((e i.castSucc).snd, b i.succ), h2⟩ ∧
          Rr.facePerm ⟨((e i.castSucc).snd, b i.succ), h2⟩ =
            ⟨(b i.succ, b i.castSucc), h3⟩ ∧
          Rr.facePerm ⟨(b i.succ, b i.castSucc), h3⟩ =
            ⟨(b i.castSucc, (e i.castSucc).snd), h1⟩) := by
    intro r
    induction r with
    | zero =>
      intro _
      -- Stage 0: pendant `((e 0).fst, b 0)` at `d_in`, then chord `(b 0, (e 0).snd)`.
      have hne1 : (e 0).fst ≠ b 0 := dart_ne_of_fst_isolated (hb_iso 0)
      let M1 := addEdgeGraph M (e 0).fst (b 0)
      let R1 := addPendantRot R hne1 (hb_iso 0) d_in hdin_snd
      have hP1 : IsPlanarMap R1 := addPendantRot_isPlanarMap hP hne1 (hb_iso 0) d_in hdin_snd
      let d1_1 : M1.Dart := addEdgeNewDart M hne1
      let d2_1 : M1.Dart := addEdgeDartLift hne1 (e 0)
      have hne2 : d1_1.snd ≠ d2_1.snd := (dart_ne_of_snd_isolated (hb_iso 0)).symm
      have hnadj2 : ¬ M1.Adj d1_1.snd d2_1.snd := by
        change ¬ (addEdgeGraph M (e 0).fst (b 0)).Adj (b 0) (e 0).snd
        rw [addEdgeGraph_adj_iff M hne1]
        rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hb_iso 0 _ h
        · exact hne1 h1.symm
        · exact (e 0).adj.ne h2.symm
      have hsc2 : R1.facePerm.SameCycle d1_1 d2_1 := by
        refine ⟨2, ?_⟩
        rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply,
          addPendantRot_facePerm_new, addPendantRot_facePerm_new_symm, hchain0]
      let M2 := addEdgeGraph M1 d1_1.snd d2_1.snd
      let R2 := addFaceChordRot R1 d1_1 d2_1 hne2 hnadj2
      have hP2 : IsPlanarMap R2 := addFaceChordRot_isPlanarMap hP1 d1_1 d2_1 hne2 hnadj2 hsc2
      have hle01 : M ≤ M1 := le_addEdgeGraph M _ _
      have hle12 : M1 ≤ M2 := le_addEdgeGraph M1 _ _
      have hle02 : M ≤ M2 := hle01.trans hle12
      refine ⟨M2, R2, hle02, hP2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x y
        rw [addEdgeGraph_adj_iff M1 hne2, addEdgeGraph_adj_iff M hne1]
        constructor
        · rintro ((h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩)
          · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩)
          · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩)
          · exact Or.inr (Or.inl ⟨0, le_rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩)
        · rintro (h | ⟨k, hk, hxy⟩ | ⟨i, hi, _⟩)
          · exact Or.inl (Or.inl h)
          · have hk0 : k = 0 := Fin.ext (Nat.le_zero.mp hk)
            subst hk0
            rcases hxy with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
            · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · omega
      · intro d hdin hne0
        have h1ne : addEdgeDartLift hne1 d ≠ d1_1 := fun h ↦
          hne1 ((congrArg (fun z : M1.Dart ↦ z.snd) h).symm.trans rfl |> fun hs ↦
            (dart_ne_of_snd_isolated (hb_iso 0) hs.symm).elim)
        have h2ne : addEdgeDartLift hne1 d ≠ d2_1 := fun h ↦
          hne0 0 le_rfl (addEdgeDartLift_injective hne1 h)
        have hlift_eq : dartLiftOfLe hle02 d = addEdgeDartLift hne2 (addEdgeDartLift hne1 d) := rfl
        rw [hlift_eq, addFaceChordRot_facePerm_old_ne R1 d1_1 d2_1 hne2 hnadj2 h1ne h2ne,
          addPendantRot_facePerm_old_ne R hne1 (hb_iso 0) d_in hdin_snd hdin]; rfl
      · intro hcur
        change R2.facePerm ⟨(b 0, (e 0).snd), hcur⟩ = dartLiftOfLe hle02 (R.facePerm (e 0))
        have heq : (⟨(b 0, (e 0).snd), hcur⟩ : M2.Dart) = addEdgeNewDart M1 hne2 :=
          Dart.ext _ _ rfl
        rw [heq, addFaceChordRot_facePerm_new]
        have hne_e0 : e 0 ≠ d_in := (hdin_ne 0).symm
        rw [addPendantRot_facePerm_old_ne R hne1 (hb_iso 0) d_in hdin_snd hne_e0]; rfl
      · intro p hp0 _ hcur
        obtain ⟨hf, hs⟩ := hp0 rfl
        have hp_eq : p = addEdgeDartLift hne2 d1_1 := Dart.ext _ _ (Prod.ext hf hs)
        rw [hp_eq, addFaceChordRot_facePerm_d1]; exact Dart.ext _ _ rfl
      · intro i hi; omega
      · intro k hk hs hf
        have hk0 : k = 0 := Fin.ext (Nat.le_zero.mp hk)
        subst hk0
        have heq_e : dartLiftOfLe hle02 (e 0) = addEdgeDartLift hne2 d2_1 := rfl
        have heq_s : (⟨((e 0).snd, b 0), hs⟩ : M2.Dart) = (addEdgeNewDart M1 hne2).symm :=
          Dart.ext _ _ rfl
        have heq_f : (⟨(b 0, (e 0).fst), hf⟩ : M2.Dart) = addEdgeDartLift hne2 d1_1.symm :=
          Dart.ext _ _ rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [heq_e, addFaceChordRot_facePerm_d2, ← heq_s]
        · rw [heq_s, addFaceChordRot_facePerm_new_symm, addPendantRot_facePerm_new, ← heq_f]
        · have h1ne : d1_1.symm ≠ d1_1 := d1_1.symm_ne
          have h2ne : d1_1.symm ≠ d2_1 := fun h ↦
            dart_ne_of_fst_isolated (hb_iso 0) (congrArg (fun z : M1.Dart ↦ z.fst) h).symm
          rw [heq_f, addFaceChordRot_facePerm_old_ne R1 d1_1 d2_1 hne2 hnadj2 h1ne h2ne,
            addPendantRot_facePerm_new_symm, hchain0]; rfl
      · intro i hi; omega
    | succ r ih =>
      intro hr
      obtain ⟨Mr, Rr, hle_r, hPr, hadj_r, hfp_old_r, hfp_cur_r, hfp_prev_r, hfp_rim_r,
        hfp_edge_r, hfp_corn_r⟩ := ih (by omega)
      let r0 : Fin (m + 1) := ⟨r, by omega⟩
      let r1 : Fin (m + 1) := ⟨r + 1, by omega⟩
      let r_edge : Fin m := ⟨r, by omega⟩
      have h_e1_fst : (e r1).fst = (e r0).snd := hfst_succ r_edge
      have h_br1_iso : ∀ w : U, ¬ Mr.Adj (b r1) w := by
        intro w hw
        rw [hadj_r] at hw
        rcases hw with
          hM | ⟨k, hk, ⟨hb, _⟩ | ⟨_, hb⟩⟩ | ⟨i, hi, ⟨hb, _⟩ | ⟨_, hb⟩⟩
        · exact hb_iso r1 w hM
        · have := congrArg Fin.val (hb_inj hb); simp only [r1] at this; omega
        · rcases hb with h1 | h1
          · exact dart_ne_of_fst_isolated (hb_iso r1) h1.symm
          · exact dart_ne_of_snd_isolated (hb_iso r1) h1.symm
        · have := congrArg Fin.val (hb_inj hb); simp only [r1, Fin.val_castSucc] at this; omega
        · have := congrArg Fin.val (hb_inj hb); simp only [r1, Fin.val_succ] at this; omega
      -- Helper: darts `d_in_step = (b r0 → (e r0).snd)` and `prev_r` in `Mr`.
      have hcur_r : Mr.Adj (b r0) (e r0).snd :=
        (hadj_r _ _).mpr (Or.inr (Or.inl ⟨r0, le_rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩))
      let d_cur : Mr.Dart := ⟨(b r0, (e r0).snd), hcur_r⟩
      have hprev_ex : ∃ p : Mr.Dart,
          (r = 0 → p.fst = (e 0).fst ∧ p.snd = b 0) ∧
          (∀ hpos : 0 < r, p.fst = b ⟨r - 1, by omega⟩ ∧ p.snd = b r0) ∧
          p.snd = b r0 ∧ Rr.facePerm p = d_cur := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · have hp_adj : Mr.Adj (e 0).fst (b 0) :=
            (hadj_r _ _).mpr (Or.inr (Or.inl ⟨0, le_rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩))
          let p : Mr.Dart := ⟨((e 0).fst, b 0), hp_adj⟩
          exact ⟨p, fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ by omega, rfl,
            hfp_prev_r p (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by omega) hcur_r⟩
        · let i_prev : Fin m := ⟨r - 1, by omega⟩
          have hp_adj : Mr.Adj (b i_prev.castSucc) (b i_prev.succ) :=
            (hadj_r _ _).mpr (Or.inr (Or.inr ⟨i_prev, by simp [i_prev]; omega,
              Or.inl ⟨rfl, rfl⟩⟩))
          have hsucc_eq : i_prev.succ = r0 := Fin.ext (by simp [i_prev, r0]; omega)
          let p : Mr.Dart := ⟨(b ⟨r - 1, by omega⟩, b r0), hsucc_eq ▸ hp_adj⟩
          exact ⟨p, fun h ↦ by omega, fun _ ↦ ⟨rfl, rfl⟩, rfl,
            hfp_prev_r p (fun h ↦ by omega) (fun _ ↦ ⟨rfl, rfl⟩) hcur_r⟩
      obtain ⟨p_prev, hp_zero, hp_pos, hp_snd, hfp_p⟩ := hprev_ex
      -- Step 1: Pendant `((e r0).snd, b r1)` at `d_cur`.
      have hneA : (e r0).snd ≠ b r1 := dart_ne_of_snd_isolated (hb_iso r1)
      let MA := addEdgeGraph Mr (e r0).snd (b r1)
      let RA := addPendantRot Rr hneA h_br1_iso d_cur rfl
      have hPA : IsPlanarMap RA := addPendantRot_isPlanarMap hPr hneA h_br1_iso d_cur rfl
      -- Step 2: Chord `(b r0, b r1)` from `p_prev` to `((e r0).snd → b r1)`.
      let d1_B : MA.Dart := addEdgeDartLift hneA p_prev
      let d2_B : MA.Dart := addEdgeNewDart Mr hneA
      have hd1B_snd : d1_B.snd = b r0 := hp_snd
      have hneB : d1_B.snd ≠ d2_B.snd := by
        rw [hd1B_snd]; intro h
        have := congrArg Fin.val (hb_inj h); simp only [r0, r1] at this; omega
      have hnadjB : ¬ MA.Adj d1_B.snd d2_B.snd := by
        rw [hd1B_snd]; change ¬ (addEdgeGraph Mr (e r0).snd (b r1)).Adj (b r0) (b r1)
        rw [addEdgeGraph_adj_iff Mr hneA]
        rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact h_br1_iso _ h.symm
        · exact dart_ne_of_snd_isolated (hb_iso r0) h1.symm
        · exact hneA h2.symm
      have hscB : RA.facePerm.SameCycle d1_B d2_B := by
        refine ⟨2, ?_⟩
        rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        have hp_ne_cur : p_prev ≠ d_cur := fun h ↦
          dart_ne_of_snd_isolated (hb_iso r0)
            (hp_snd.symm.trans (congrArg (fun z ↦ z.snd) h)).symm
        rw [addPendantRot_facePerm_old_ne Rr hneA h_br1_iso d_cur rfl hp_ne_cur, hfp_p,
          addPendantRot_facePerm_in]
      let MB := addEdgeGraph MA d1_B.snd d2_B.snd
      let RB := addFaceChordRot RA d1_B d2_B hneB hnadjB
      have hPB : IsPlanarMap RB := addFaceChordRot_isPlanarMap hPA d1_B d2_B hneB hnadjB hscB
      -- Step 3: Chord `(b r1, (e r1).snd)` from `(b r0 → b r1)` to `e r1`.
      let d1_C : MB.Dart := addEdgeNewDart MA hneB
      let d2_C : MB.Dart := addEdgeDartLift hneB (addEdgeDartLift hneA (dartLiftOfLe hle_r (e r1)))
      have hneC : d1_C.snd ≠ d2_C.snd := (dart_ne_of_snd_isolated (hb_iso r1)).symm
      have hnadjC : ¬ MB.Adj d1_C.snd d2_C.snd := by
        rw [addEdgeGraph_adj_iff MA hneB, addEdgeGraph_adj_iff Mr hneA]
        rintro ((h | ⟨h1, _⟩ | ⟨_, h2⟩) | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact h_br1_iso _ h
        · exact dart_ne_of_snd_isolated (hb_iso r1) h1.symm
        · exact (e r1).adj.ne (h_e1_fst.trans h2.symm)
        · exact hneB h1.symm
        · exact dart_ne_of_snd_isolated (hb_iso r0) (h2.trans hd1B_snd)
      have hfp_er0 : R.facePerm (e r0) = e r1 := hchain r_edge
      have hscC : RB.facePerm.SameCycle d1_C d2_C := by
        refine ⟨2, ?_⟩
        rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply,
          addFaceChordRot_facePerm_new]
        rw [addPendantRot_facePerm_new]
        have hne_s1 : d2_B.symm ≠ d1_B := fun h ↦
          dart_ne_of_snd_isolated (hb_iso r0)
            ((congrArg (fun z : MA.Dart ↦ z.snd) h).trans hd1B_snd)
        have hne_s2 : d2_B.symm ≠ d2_B := d2_B.symm_ne
        rw [addFaceChordRot_facePerm_old_ne RA d1_B d2_B hneB hnadjB hne_s1 hne_s2,
          addPendantRot_facePerm_new_symm, hfp_cur_r hcur_r, hfp_er0]
      let MC := addEdgeGraph MB d1_C.snd d2_C.snd
      let RC := addFaceChordRot RB d1_C d2_C hneC hnadjC
      have hPC : IsPlanarMap RC := addFaceChordRot_isPlanarMap hPB d1_C d2_C hneC hnadjC hscC
      have hle_rA : Mr ≤ MA := le_addEdgeGraph Mr _ _
      have hle_AB : MA ≤ MB := le_addEdgeGraph MA _ _
      have hle_BC : MB ≤ MC := le_addEdgeGraph MB _ _
      have hle_rC : Mr ≤ MC := (hle_rA.trans hle_AB).trans hle_BC
      have hle_C : M ≤ MC := hle_r.trans hle_rC
      -- Key lifting helper: a dart of `Mr` outside `{d_cur, p_prev, dartLiftOfLe hle_r (e r1)}`
      -- preserves `facePerm` across all three steps `Mr → MA → MB → MC`.
      have hfp_pres_Mr : ∀ z : Mr.Dart, z ≠ d_cur → z ≠ p_prev →
          z ≠ dartLiftOfLe hle_r (e r1) →
          RC.facePerm (dartLiftOfLe hle_rC z) = dartLiftOfLe hle_rC (Rr.facePerm z) := by
        intro z hz1 hz2 hz3
        have hzA1 : addEdgeDartLift hneA z ≠ d1_B := fun h ↦
          hz2 (addEdgeDartLift_injective hneA h)
        have hzA2 : addEdgeDartLift hneA z ≠ d2_B := fun h ↦ by
          have hs : z.snd = b r1 := congrArg (fun w : MA.Dart ↦ w.snd) h
          exact h_br1_iso z.fst (hs ▸ z.adj.symm)
        have hzB1 : addEdgeDartLift hneB (addEdgeDartLift hneA z) ≠ d1_C := fun h ↦ by
          have hs : z.snd = b r1 := congrArg (fun w : MB.Dart ↦ w.snd) h
          exact h_br1_iso z.fst (hs ▸ z.adj.symm)
        have hzB2 : addEdgeDartLift hneB (addEdgeDartLift hneA z) ≠ d2_C := fun h ↦
          hz3 (addEdgeDartLift_injective hneA (addEdgeDartLift_injective hneB h))
        have hlift : dartLiftOfLe hle_rC z =
            addEdgeDartLift hneC (addEdgeDartLift hneB (addEdgeDartLift hneA z)) := rfl
        rw [hlift, addFaceChordRot_facePerm_old_ne RB d1_C d2_C hneC hnadjC hzB1 hzB2,
          addFaceChordRot_facePerm_old_ne RA d1_B d2_B hneB hnadjB hzA1 hzA2,
          addPendantRot_facePerm_old_ne Rr hneA h_br1_iso d_cur rfl hz1]; rfl
      refine ⟨MC, RC, hle_C, hPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- Adjacency of `MC`.
        intro x y
        rw [addEdgeGraph_adj_iff MB hneC, addEdgeGraph_adj_iff MA hneB,
          addEdgeGraph_adj_iff Mr hneA, hd1B_snd, hadj_r]
        constructor
        · rintro ((((hM | ⟨k, hk, hxy⟩ | ⟨i, hi, hxy⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl hM
          · exact Or.inr (Or.inl ⟨k, by omega, hxy⟩)
          · exact Or.inr (Or.inr ⟨i, by omega, hxy⟩)
          · exact Or.inr (Or.inl ⟨r1, le_rfl, Or.inr ⟨rfl, Or.inl h_e1_fst.symm⟩⟩)
          · exact Or.inr (Or.inl ⟨r1, le_rfl, Or.inl ⟨rfl, Or.inl h_e1_fst.symm⟩⟩)
          · exact Or.inr (Or.inr ⟨r_edge, Nat.lt_succ_self r, Or.inl ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inr ⟨r_edge, Nat.lt_succ_self r, Or.inr ⟨rfl, rfl⟩⟩)
          · exact Or.inr (Or.inl ⟨r1, le_rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩)
          · exact Or.inr (Or.inl ⟨r1, le_rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩)
        · rintro (hM | ⟨k, hk, hxy⟩ | ⟨i, hi, hxy⟩)
          · exact Or.inl (Or.inl (Or.inl (Or.inl hM)))
          · rcases Nat.lt_or_eq_of_le hk with hlt | heq
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨k, by omega, hxy⟩))))
            · have hkr1 : k = r1 := Fin.ext heq
              subst hkr1
              rcases hxy with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
              · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨rfl, h_e1_fst⟩)))
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨h_e1_fst, rfl⟩)))
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨i, hlt, hxy⟩))))
            · have hir : i = r_edge := Fin.ext heq
              subst hir
              rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · -- `facePerm` unchanged on old darts of `M` outside `{d_in, e 0, ..., e r1}`.
        intro d hdin hne_k
        have h1 : dartLiftOfLe hle_r d ≠ d_cur := fun h ↦
          dart_ne_of_fst_isolated (hb_iso r0) (congrArg (fun w : Mr.Dart ↦ w.fst) h)
        have h2 : dartLiftOfLe hle_r d ≠ p_prev := fun h ↦
          dart_ne_of_snd_isolated (hb_iso r0)
            ((congrArg (fun w : Mr.Dart ↦ w.snd) h).trans hp_snd)
        have h3 : dartLiftOfLe hle_r d ≠ dartLiftOfLe hle_r (e r1) := fun h ↦
          hne_k r1 le_rfl (Dart.ext _ _ (congrArg (fun w : Mr.Dart ↦ w.toProd) h))
        have hstep := hfp_pres_Mr (dartLiftOfLe hle_r d) h1 h2 h3
        rw [hfp_old_r d hdin (fun k hk ↦ hne_k k (by omega))] at hstep
        exact hstep
      · -- Frontier dart `(b r1 → (e r1).snd)`.
        intro hcur
        have heq : (⟨(b r1, (e r1).snd), hcur⟩ : MC.Dart) = addEdgeNewDart MB hneC :=
          Dart.ext _ _ rfl
        rw [heq, addFaceChordRot_facePerm_new]
        have hne1 : addEdgeDartLift hneA (dartLiftOfLe hle_r (e r1)) ≠ d1_B := fun h ↦
          dart_ne_of_snd_isolated (hb_iso r0)
            ((congrArg (fun w : MA.Dart ↦ w.snd) h).trans hp_snd)
        have hne2 : addEdgeDartLift hneA (dartLiftOfLe hle_r (e r1)) ≠ d2_B := fun h ↦
          dart_ne_of_snd_isolated (hb_iso r1) (congrArg (fun w : MA.Dart ↦ w.snd) h)
        have hne_cur : dartLiftOfLe hle_r (e r1) ≠ d_cur := fun h ↦
          dart_ne_of_fst_isolated (hb_iso r0) (congrArg (fun w : Mr.Dart ↦ w.fst) h)
        rw [addFaceChordRot_facePerm_old_ne RA d1_B d2_B hneB hnadjB hne1 hne2,
          addPendantRot_facePerm_old_ne Rr hneA h_br1_iso d_cur rfl hne_cur]
        rw [hfp_old_r (e r1) (hdin_ne r1).symm (fun k hk h ↦ by
          have := congrArg Fin.val (he_inj h); simp only [r1] at this; omega)]; rfl
      · -- Frontier `prevDart` (`b r0 → b r1`).
        intro p _ hp_pos' hcur
        obtain ⟨hf, hs⟩ := hp_pos' (Nat.succ_pos r)
        have hp_eq : p = addEdgeDartLift hneC d1_C :=
          Dart.ext _ _ (Prod.ext (hf.trans hd1B_snd.symm) hs)
        rw [hp_eq, addFaceChordRot_facePerm_d1]
        exact Dart.ext _ _ rfl
      · -- Rim path `facePerm` for `i.1 + 1 < r + 1`.
        intro i hi h1 h2
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · -- Old rim edge `i.1 + 1 < r`, preserved by `hfp_pres_Mr`.
          have h1r : Mr.Adj (b i.castSucc) (b i.succ) :=
            (hadj_r _ _).mpr (Or.inr (Or.inr ⟨i, by omega, Or.inl ⟨rfl, rfl⟩⟩))
          let i1 : Fin m := ⟨i.1 + 1, by omega⟩
          have h2r : Mr.Adj (b ⟨i.1 + 1, by omega⟩) (b ⟨i.1 + 2, by omega⟩) :=
            (hadj_r _ _).mpr (Or.inr (Or.inr ⟨i1, by simp [i1]; omega, Or.inl ⟨rfl, rfl⟩⟩))
          let z : Mr.Dart := ⟨(b i.castSucc, b i.succ), h1r⟩
          have hz1 : z ≠ d_cur := fun h ↦
            dart_ne_of_snd_isolated (hb_iso i.succ) (congrArg (fun w ↦ w.snd) h).symm
          have hz2 : z ≠ p_prev := fun h ↦ by
            have := congrArg Fin.val (hb_inj ((congrArg (fun w ↦ w.snd) h).trans hp_snd))
            simp only [Fin.val_succ, r0] at this; omega
          have hz3 : z ≠ dartLiftOfLe hle_r (e r1) := fun h ↦
            dart_ne_of_fst_isolated (hb_iso i.castSucc) (congrArg (fun w ↦ w.fst) h).symm
          have hstep := hfp_pres_Mr z hz1 hz2 hz3
          rw [hfp_rim_r i hlt h1r h2r] at hstep
          exact hstep
        · -- Newly closed rim edge `i.1 + 1 = r` (so `r > 0`, `z = p_prev`!).
          have hrpos : 0 < r := by omega
          obtain ⟨hpf, hps⟩ := hp_pos hrpos
          have hz_eq : (⟨(b i.castSucc, b i.succ), h1⟩ : MC.Dart) =
              addEdgeDartLift hneC (addEdgeDartLift hneB d1_B) := by
            apply Dart.ext; apply Prod.ext
            · change b i.castSucc = p_prev.fst
              rw [hpf]; congr 1; exact Fin.ext (by simp; omega)
            · change b i.succ = p_prev.snd
              rw [hps]; congr 1; exact Fin.ext (by simp [r0]; omega)
          have hne1 : addEdgeDartLift hneB d1_B ≠ d1_C := fun h ↦
            hneB (congrArg (fun w : MB.Dart ↦ w.snd) h)
          have hne2 : addEdgeDartLift hneB d1_B ≠ d2_C := fun h ↦
            dart_ne_of_snd_isolated (hb_iso r0)
              ((congrArg (fun w : MB.Dart ↦ w.snd) h).symm.trans hd1B_snd)
          rw [hz_eq, addFaceChordRot_facePerm_old_ne RB d1_C d2_C hneC hnadjC hne1 hne2,
            addFaceChordRot_facePerm_d1]
          apply Dart.ext; apply Prod.ext
          · change d1_B.snd = b ⟨i.1 + 1, by omega⟩
            rw [hd1B_snd]; congr 1; exact Fin.ext (by simp [r0]; omega)
          · change b r1 = b ⟨i.1 + 2, by omega⟩
            congr 1; exact Fin.ext (by simp [r1]; omega)
      · -- Edge triangles for `k.1 ≤ r + 1`.
        intro k hk hs hf
        rcases Nat.lt_or_eq_of_le hk with hlt | heq
        · -- Old edge triangle `k.1 ≤ r`, all 3 darts preserved by `hfp_pres_Mr`.
          have hsr : Mr.Adj (e k).snd (b k) :=
            (hadj_r _ _).mpr (Or.inr (Or.inl ⟨k, by omega, Or.inr ⟨rfl, Or.inr rfl⟩⟩))
          have hfr : Mr.Adj (b k) (e k).fst :=
            (hadj_r _ _).mpr (Or.inr (Or.inl ⟨k, by omega, Or.inl ⟨rfl, Or.inl rfl⟩⟩))
          have hkr0 : k.1 ≤ r := by omega
          have htri := hfp_edge_r k hkr0 hsr hfr
          have he1 : dartLiftOfLe hle_r (e k) ≠ d_cur := fun h ↦
            dart_ne_of_fst_isolated (hb_iso r0) (congrArg (fun w ↦ w.fst) h)
          have he2 : dartLiftOfLe hle_r (e k) ≠ p_prev := fun h ↦
            dart_ne_of_snd_isolated (hb_iso r0)
              ((congrArg (fun w ↦ w.snd) h).trans hp_snd)
          have he3 : dartLiftOfLe hle_r (e k) ≠ dartLiftOfLe hle_r (e r1) := fun h ↦ by
            have := congrArg Fin.val (he_inj (Dart.ext _ _ (congrArg (fun w ↦ w.toProd) h)))
            simp only [r1] at this; omega
          let zs : Mr.Dart := ⟨((e k).snd, b k), hsr⟩
          have hs1 : zs ≠ d_cur := fun h ↦
            dart_ne_of_snd_isolated (hb_iso r0) (congrArg (fun w ↦ w.fst) h)
          have hs2 : zs ≠ p_prev := fun h ↦ by
            rcases Nat.eq_zero_or_pos r with rfl | hpos
            · obtain ⟨hpf, hps⟩ := hp_zero rfl
              have hk0 : k = 0 := Fin.ext (Nat.le_zero.mp hkr0)
              subst hk0
              exact (e 0).adj.ne ((congrArg (fun w ↦ w.fst) h).trans hpf).symm
            · obtain ⟨hpf, _⟩ := hp_pos hpos
              exact dart_ne_of_snd_isolated (hb_iso ⟨r - 1, by omega⟩)
                ((congrArg (fun w ↦ w.fst) h).trans hpf)
          have hs3 : zs ≠ dartLiftOfLe hle_r (e r1) := fun h ↦
            dart_ne_of_snd_isolated (hb_iso k) (congrArg (fun w ↦ w.snd) h).symm
          let zf : Mr.Dart := ⟨(b k, (e k).fst), hfr⟩
          have hf1 : zf ≠ d_cur := fun h ↦ by
            have hk_eq : k = r0 := hb_inj (congrArg (fun w ↦ w.fst) h)
            subst hk_eq
            exact (e r0).adj.ne (congrArg (fun w ↦ w.snd) h)
          have hf2 : zf ≠ p_prev := fun h ↦
            dart_ne_of_fst_isolated (hb_iso r0)
              ((congrArg (fun w ↦ w.snd) h).trans hp_snd)
          have hf3 : zf ≠ dartLiftOfLe hle_r (e r1) := fun h ↦
            dart_ne_of_fst_isolated (hb_iso k) (congrArg (fun w ↦ w.fst) h).symm
          refine ⟨?_, ?_, ?_⟩
          · have hst := hfp_pres_Mr (dartLiftOfLe hle_r (e k)) he1 he2 he3
            rw [htri.1] at hst; exact hst
          · have hst := hfp_pres_Mr zs hs1 hs2 hs3
            rw [htri.2.1] at hst; exact hst
          · have hst := hfp_pres_Mr zf hf1 hf2 hf3
            rw [htri.2.2] at hst; exact hst
        · -- New edge triangle for `k = r1`.
          have hkr1 : k = r1 := Fin.ext heq
          subst hkr1
          have heq_e : dartLiftOfLe hle_C (e r1) = addEdgeDartLift hneC d2_C := rfl
          have heq_s : (⟨((e r1).snd, b r1), hs⟩ : MC.Dart) = (addEdgeNewDart MB hneC).symm :=
            Dart.ext _ _ rfl
          have heq_f : (⟨(b r1, (e r1).fst), hf⟩ : MC.Dart) =
              addEdgeDartLift hneC (addEdgeDartLift hneB d2_B.symm) :=
            Dart.ext _ _ (Prod.ext rfl h_e1_fst)
          refine ⟨?_, ?_, ?_⟩
          · rw [heq_e, addFaceChordRot_facePerm_d2, ← heq_s]
          · rw [heq_s, addFaceChordRot_facePerm_new_symm, addFaceChordRot_facePerm_new,
              addPendantRot_facePerm_new, ← heq_f]
          · have hB1 : addEdgeDartLift hneB d2_B.symm ≠ d1_C := fun h ↦
              dart_ne_of_snd_isolated (hb_iso r1) (congrArg (fun w : MB.Dart ↦ w.snd) h)
            have hB2 : addEdgeDartLift hneB d2_B.symm ≠ d2_C := fun h ↦
              dart_ne_of_fst_isolated (hb_iso r1) (congrArg (fun w : MB.Dart ↦ w.fst) h).symm
            have hA1 : d2_B.symm ≠ d1_B := fun h ↦
              dart_ne_of_snd_isolated (hb_iso r0)
                ((congrArg (fun w : MA.Dart ↦ w.snd) h).trans hd1B_snd)
            have hA2 : d2_B.symm ≠ d2_B := d2_B.symm_ne
            rw [heq_f, addFaceChordRot_facePerm_old_ne RB d1_C d2_C hneC hnadjC hB1 hB2,
              addFaceChordRot_facePerm_old_ne RA d1_B d2_B hneB hnadjB hA1 hA2,
              addPendantRot_facePerm_new_symm, hfp_cur_r hcur_r, hfp_er0]; rfl
      · -- Corner triangles for `i.1 < r + 1`.
        intro i hi h1 h2 h3
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · -- Old corner triangle `i.1 < r`, all 3 darts preserved by `hfp_pres_Mr`.
          have h1r : Mr.Adj (b i.castSucc) (e i.castSucc).snd :=
            (hadj_r _ _).mpr (Or.inr (Or.inl ⟨i.castSucc, by simp; omega,
              Or.inl ⟨rfl, Or.inr rfl⟩⟩))
          have h2r : Mr.Adj (e i.castSucc).snd (b i.succ) :=
            (hadj_r _ _).mpr (Or.inr (Or.inl ⟨i.succ, by simp; omega,
              Or.inr ⟨rfl, Or.inl (hfst_succ i).symm⟩⟩))
          have h3r : Mr.Adj (b i.succ) (b i.castSucc) :=
            (hadj_r _ _).mpr (Or.inr (Or.inr ⟨i, hlt, Or.inr ⟨rfl, rfl⟩⟩))
          have htri := hfp_corn_r i hlt h1r h2r h3r
          let z1 : Mr.Dart := ⟨(b i.castSucc, (e i.castSucc).snd), h1r⟩
          have hz1_1 : z1 ≠ d_cur := fun h ↦ by
            have := congrArg Fin.val (hb_inj (congrArg (fun w ↦ w.fst) h))
            simp only [Fin.val_castSucc, r0] at this; omega
          have hz1_2 : z1 ≠ p_prev := fun h ↦
            dart_ne_of_snd_isolated (hb_iso r0)
              ((congrArg (fun w ↦ w.snd) h).trans hp_snd)
          have hz1_3 : z1 ≠ dartLiftOfLe hle_r (e r1) := fun h ↦
            dart_ne_of_fst_isolated (hb_iso i.castSucc) (congrArg (fun w ↦ w.fst) h).symm
          let z2 : Mr.Dart := ⟨((e i.castSucc).snd, b i.succ), h2r⟩
          have hz2_1 : z2 ≠ d_cur := fun h ↦
            dart_ne_of_snd_isolated (hb_iso r0) (congrArg (fun w ↦ w.fst) h)
          have hz2_2 : z2 ≠ p_prev := fun h ↦ by
            rcases Nat.eq_zero_or_pos r with rfl | hpos
            · omega
            · obtain ⟨hpf, _⟩ := hp_pos hpos
              exact dart_ne_of_snd_isolated (hb_iso ⟨r - 1, by omega⟩)
                ((congrArg (fun w ↦ w.fst) h).trans hpf)
          have hz2_3 : z2 ≠ dartLiftOfLe hle_r (e r1) := fun h ↦
            dart_ne_of_snd_isolated (hb_iso i.succ) (congrArg (fun w ↦ w.snd) h).symm
          let z3 : Mr.Dart := ⟨(b i.succ, b i.castSucc), h3r⟩
          have hz3_1 : z3 ≠ d_cur := fun h ↦
            dart_ne_of_snd_isolated (hb_iso i.castSucc) (congrArg (fun w ↦ w.snd) h).symm
          have hz3_2 : z3 ≠ p_prev := fun h ↦ by
            have := congrArg Fin.val (hb_inj ((congrArg (fun w ↦ w.snd) h).trans hp_snd))
            simp only [Fin.val_castSucc, r0] at this; omega
          have hz3_3 : z3 ≠ dartLiftOfLe hle_r (e r1) := fun h ↦
            dart_ne_of_fst_isolated (hb_iso i.succ) (congrArg (fun w ↦ w.fst) h).symm
          refine ⟨?_, ?_, ?_⟩
          · have hst := hfp_pres_Mr z1 hz1_1 hz1_2 hz1_3
            rw [htri.1] at hst; exact hst
          · have hst := hfp_pres_Mr z2 hz2_1 hz2_2 hz2_3
            rw [htri.2.1] at hst; exact hst
          · have hst := hfp_pres_Mr z3 hz3_1 hz3_2 hz3_3
            rw [htri.2.2] at hst; exact hst
        · -- New corner triangle for `i = r_edge`.
          have hir : i = r_edge := Fin.ext heq
          subst hir
          have heq1 : (⟨(b r0, (e r0).snd), h1⟩ : MC.Dart) =
              addEdgeDartLift hneC (addEdgeDartLift hneB (addEdgeDartLift hneA d_cur)) := rfl
          have heq2 : (⟨((e r0).snd, b r1), h2⟩ : MC.Dart) =
              addEdgeDartLift hneC (addEdgeDartLift hneB d2_B) := rfl
          have heq3 : (⟨(b r1, b r0), h3⟩ : MC.Dart) = addEdgeDartLift hneC d1_C.symm :=
            Dart.ext _ _ (Prod.ext rfl hd1B_snd.symm)
          refine ⟨?_, ?_, ?_⟩
          · have hB1 : addEdgeDartLift hneB (addEdgeDartLift hneA d_cur) ≠ d1_C := fun h ↦
              dart_ne_of_snd_isolated (hb_iso r1) (congrArg (fun w : MB.Dart ↦ w.snd) h)
            have hB2 : addEdgeDartLift hneB (addEdgeDartLift hneA d_cur) ≠ d2_C := fun h ↦
              dart_ne_of_fst_isolated (hb_iso r0) (congrArg (fun w : MB.Dart ↦ w.fst) h).symm
            have hA1 : addEdgeDartLift hneA d_cur ≠ d1_B := fun h ↦
              dart_ne_of_snd_isolated (hb_iso r0)
                ((congrArg (fun w : MA.Dart ↦ w.snd) h).trans hp_snd)
            have hA2 : addEdgeDartLift hneA d_cur ≠ d2_B := fun h ↦
              dart_ne_of_snd_isolated (hb_iso r1) (congrArg (fun w : MA.Dart ↦ w.snd) h)
            change RC.facePerm ⟨(b r0, (e r0).snd), h1⟩ = ⟨((e r0).snd, b r1), h2⟩
            rw [heq1, addFaceChordRot_facePerm_old_ne RB d1_C d2_C hneC hnadjC hB1 hB2,
              addFaceChordRot_facePerm_old_ne RA d1_B d2_B hneB hnadjB hA1 hA2,
              addPendantRot_facePerm_in, ← heq2]
          · have hB1 : addEdgeDartLift hneB d2_B ≠ d1_C := fun h ↦
              dart_ne_of_snd_isolated (hb_iso r0)
                ((congrArg (fun w : MB.Dart ↦ w.fst) h).trans hd1B_snd)
            have hB2 : addEdgeDartLift hneB d2_B ≠ d2_C := fun h ↦
              dart_ne_of_snd_isolated (hb_iso r1) (congrArg (fun w : MB.Dart ↦ w.snd) h).symm
            change RC.facePerm ⟨((e r0).snd, b r1), h2⟩ = ⟨(b r1, b r0), h3⟩
            rw [heq2, addFaceChordRot_facePerm_old_ne RB d1_C d2_C hneC hnadjC hB1 hB2,
              addFaceChordRot_facePerm_d2, ← heq3]
          · have hB1 : d1_C.symm ≠ d1_C := d1_C.symm_ne
            have hB2 : d1_C.symm ≠ d2_C := fun h ↦
              dart_ne_of_fst_isolated (hb_iso r1) (congrArg (fun w : MB.Dart ↦ w.fst) h).symm
            have hp_ne_cur : p_prev ≠ d_cur := fun h ↦
              dart_ne_of_snd_isolated (hb_iso r0)
                (hp_snd.symm.trans (congrArg (fun z ↦ z.snd) h)).symm
            change RC.facePerm ⟨(b r1, b r0), h3⟩ = ⟨(b r0, (e r0).snd), h1⟩
            rw [heq3, addFaceChordRot_facePerm_old_ne RB d1_C d2_C hneC hnadjC hB1 hB2,
              addFaceChordRot_facePerm_new_symm,
              addPendantRot_facePerm_old_ne Rr hneA h_br1_iso d_cur rfl hp_ne_cur, hfp_p, ← heq1]
  -- Extract final stage `r = m`.
  obtain ⟨Mm, Rm, hle_m, hPm, hadj_m, hfp_old_m, _, _, hfp_rim_m, hfp_edge_m, hfp_corn_m⟩ :=
    hstage m le_rfl
  refine ⟨Mm, Rm, hle_m, hPm, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [hadj_m]
    simp only [Nat.le_of_lt_succ (Fin.isLt _), true_and, Fin.isLt]
  · intro d hdin hne
    exact hfp_old_m d hdin (fun k _ ↦ hne k)
  · intro i hi h1 h2
    exact hfp_rim_m i hi h1 h2
  · intro k hs hf
    exact hfp_edge_m k (Nat.le_of_lt_succ k.isLt) hs hf
  · intro i h1 h2 h3
    exact hfp_corn_m i i.isLt h1 h2 h3


/-- Multi-segment attachment on a fixed finite vertex set `U` by induction on `n ≤ L`. -/
theorem attachBufferSegments {U : Type*} [Finite U] {M₀ : SimpleGraph U}
    {R₀ : M₀.RotationScheme} (hP₀ : IsPlanarMap R₀)
    {L : ℕ} (m : Fin L → ℕ)
    (d_in : Fin L → M₀.Dart)
    (e : (j : Fin L) → Fin (m j + 1) → M₀.Dart)
    (b : (j : Fin L) → Fin (m j + 1) → U)
    (hchain0 : ∀ j : Fin L, R₀.facePerm (d_in j) = e j 0)
    (hchain : ∀ (j : Fin L) (i : Fin (m j)), R₀.facePerm (e j i.castSucc) = e j i.succ)
    (he_inj : ∀ j : Fin L, Function.Injective (e j))
    (hdin_ne : ∀ (j : Fin L) (k : Fin (m j + 1)), d_in j ≠ e j k)
    (hdisj_dart : ∀ (j₁ j₂ : Fin L), j₁ ≠ j₂ →
      d_in j₁ ≠ d_in j₂ ∧
      (∀ k : Fin (m j₂ + 1), d_in j₁ ≠ e j₂ k) ∧
      (∀ k₁ k₂, e j₁ k₁ ≠ e j₂ k₂))
    (hb_inj : ∀ (j₁ j₂ : Fin L) (k₁ : Fin (m j₁ + 1)) (k₂ : Fin (m j₂ + 1)),
      b j₁ k₁ = b j₂ k₂ → j₁ = j₂ ∧ k₁.1 = k₂.1)
    (hb_iso : ∀ (j : Fin L) (k : Fin (m j + 1)) (w : U), ¬ M₀.Adj (b j k) w) :
    ∃ (M : SimpleGraph U) (RM : M.RotationScheme) (hle : M₀ ≤ M),
      IsPlanarMap RM ∧
      (∀ x y : U, M.Adj x y ↔
        M₀.Adj x y ∨
        (∃ (j : Fin L) (k : Fin (m j + 1)),
          (x = b j k ∧ (y = (e j k).fst ∨ y = (e j k).snd)) ∨
          (y = b j k ∧ (x = (e j k).fst ∨ x = (e j k).snd))) ∨
        (∃ (j : Fin L) (i : Fin (m j)),
          (x = b j i.castSucc ∧ y = b j i.succ) ∨
          (y = b j i.castSucc ∧ x = b j i.succ))) ∧
      (∀ d : M₀.Dart, (∀ j : Fin L, d ≠ d_in j ∧ ∀ k : Fin (m j + 1), d ≠ e j k) →
        RM.facePerm (dartLiftOfLe hle d) = dartLiftOfLe hle (R₀.facePerm d)) ∧
      (∀ (j : Fin L) (i : Fin (m j)) (hi : i.1 + 1 < m j)
          (h1 : M.Adj (b j i.castSucc) (b j i.succ))
          (h2 : M.Adj (b j ⟨i.1 + 1, by omega⟩) (b j ⟨i.1 + 2, by omega⟩)),
        RM.facePerm ⟨(b j i.castSucc, b j i.succ), h1⟩ =
          ⟨(b j ⟨i.1 + 1, by omega⟩, b j ⟨i.1 + 2, by omega⟩), h2⟩) ∧
      (∀ (j : Fin L) (k : Fin (m j + 1))
          (hs : M.Adj (e j k).snd (b j k)) (hf : M.Adj (b j k) (e j k).fst),
        RM.facePerm (dartLiftOfLe hle (e j k)) = ⟨((e j k).snd, b j k), hs⟩ ∧
        RM.facePerm ⟨((e j k).snd, b j k), hs⟩ = ⟨(b j k, (e j k).fst), hf⟩ ∧
        RM.facePerm ⟨(b j k, (e j k).fst), hf⟩ = dartLiftOfLe hle (e j k)) ∧
      (∀ (j : Fin L) (i : Fin (m j))
          (h1 : M.Adj (b j i.castSucc) (e j i.castSucc).snd)
          (h2 : M.Adj (e j i.castSucc).snd (b j i.succ))
          (h3 : M.Adj (b j i.succ) (b j i.castSucc)),
        RM.facePerm ⟨(b j i.castSucc, (e j i.castSucc).snd), h1⟩ =
          ⟨((e j i.castSucc).snd, b j i.succ), h2⟩ ∧
        RM.facePerm ⟨((e j i.castSucc).snd, b j i.succ), h2⟩ =
          ⟨(b j i.succ, b j i.castSucc), h3⟩ ∧
        RM.facePerm ⟨(b j i.succ, b j i.castSucc), h3⟩ =
          ⟨(b j i.castSucc, (e j i.castSucc).snd), h1⟩) := by
  have hind : ∀ (n : ℕ) (hn : n ≤ L),
      ∃ (Mn : SimpleGraph U) (Rn : Mn.RotationScheme) (hle : M₀ ≤ Mn),
        IsPlanarMap Rn ∧
        (∀ x y : U, Mn.Adj x y ↔
          M₀.Adj x y ∨
          (∃ (j : Fin L), j.1 < n ∧ ∃ k : Fin (m j + 1),
            (x = b j k ∧ (y = (e j k).fst ∨ y = (e j k).snd)) ∨
            (y = b j k ∧ (x = (e j k).fst ∨ x = (e j k).snd))) ∨
          (∃ (j : Fin L), j.1 < n ∧ ∃ i : Fin (m j),
            (x = b j i.castSucc ∧ y = b j i.succ) ∨
            (y = b j i.castSucc ∧ x = b j i.succ))) ∧
        (∀ d : M₀.Dart, (∀ j : Fin L, j.1 < n → d ≠ d_in j ∧ ∀ k, d ≠ e j k) →
          Rn.facePerm (dartLiftOfLe hle d) = dartLiftOfLe hle (R₀.facePerm d)) ∧
        (∀ (j : Fin L), j.1 < n → ∀ (i : Fin (m j)) (hi : i.1 + 1 < m j)
            (h1 : Mn.Adj (b j i.castSucc) (b j i.succ))
            (h2 : Mn.Adj (b j ⟨i.1 + 1, by omega⟩) (b j ⟨i.1 + 2, by omega⟩)),
          Rn.facePerm ⟨(b j i.castSucc, b j i.succ), h1⟩ =
            ⟨(b j ⟨i.1 + 1, by omega⟩, b j ⟨i.1 + 2, by omega⟩), h2⟩) ∧
        (∀ (j : Fin L), j.1 < n → ∀ (k : Fin (m j + 1))
            (hs : Mn.Adj (e j k).snd (b j k)) (hf : Mn.Adj (b j k) (e j k).fst),
          Rn.facePerm (dartLiftOfLe hle (e j k)) = ⟨((e j k).snd, b j k), hs⟩ ∧
          Rn.facePerm ⟨((e j k).snd, b j k), hs⟩ = ⟨(b j k, (e j k).fst), hf⟩ ∧
          Rn.facePerm ⟨(b j k, (e j k).fst), hf⟩ = dartLiftOfLe hle (e j k)) ∧
        (∀ (j : Fin L), j.1 < n → ∀ (i : Fin (m j))
            (h1 : Mn.Adj (b j i.castSucc) (e j i.castSucc).snd)
            (h2 : Mn.Adj (e j i.castSucc).snd (b j i.succ))
            (h3 : Mn.Adj (b j i.succ) (b j i.castSucc)),
          Rn.facePerm ⟨(b j i.castSucc, (e j i.castSucc).snd), h1⟩ =
            ⟨((e j i.castSucc).snd, b j i.succ), h2⟩ ∧
          Rn.facePerm ⟨((e j i.castSucc).snd, b j i.succ), h2⟩ =
            ⟨(b j i.succ, b j i.castSucc), h3⟩ ∧
          Rn.facePerm ⟨(b j i.succ, b j i.castSucc), h3⟩ =
            ⟨(b j i.castSucc, (e j i.castSucc).snd), h1⟩) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨M₀, R₀, le_rfl, hP₀, ?_, ?_, ?_, ?_, ?_⟩
      · intro x y; simp
      · intro d _; rfl
      · intro j hj; omega
      · intro j hj; omega
      · intro j hj; omega
    | succ n ih =>
      intro hn
      obtain ⟨Mn, Rn, hle_n, hPn, hadj_n, hfp_old_n, hfp_rim_n, hfp_edge_n, hfp_corn_n⟩ :=
        ih (by omega)
      let j₀ : Fin L := ⟨n, hn⟩
      let d_in' : Mn.Dart := dartLiftOfLe hle_n (d_in j₀)
      let e' : Fin (m j₀ + 1) → Mn.Dart := fun k ↦ dartLiftOfLe hle_n (e j₀ k)
      have hchain0' : Rn.facePerm d_in' = e' 0 := by
        rw [hfp_old_n (d_in j₀) (fun j hj ↦ by
          have hne : j₀ ≠ j := fun h ↦ by
            have := congrArg Fin.val h; simp only [j₀] at this; omega
          exact ⟨(hdisj_dart j₀ j hne).1, (hdisj_dart j₀ j hne).2.1⟩)]
        exact congrArg (dartLiftOfLe hle_n) (hchain0 j₀)
      have hchain' : ∀ i : Fin (m j₀), Rn.facePerm (e' i.castSucc) = e' i.succ := fun i ↦ by
        rw [hfp_old_n (e j₀ i.castSucc) (fun j hj ↦ by
          have hne : j ≠ j₀ := fun h ↦ by
            have := congrArg Fin.val h; simp only [j₀] at this; omega
          exact ⟨((hdisj_dart j j₀ hne).2.1 i.castSucc).symm,
            fun k ↦ ((hdisj_dart j j₀ hne).2.2 k i.castSucc).symm⟩)]
        exact congrArg (dartLiftOfLe hle_n) (hchain j₀ i)
      have he_inj' : Function.Injective e' := fun k₁ k₂ h ↦
        he_inj j₀ (Dart.ext _ _ (congrArg (fun w : Mn.Dart ↦ w.toProd) h))
      have hdin_ne' : ∀ k : Fin (m j₀ + 1), d_in' ≠ e' k := fun k h ↦
        hdin_ne j₀ k (Dart.ext _ _ (congrArg (fun w : Mn.Dart ↦ w.toProd) h))
      have hb_inj' : Function.Injective (b j₀) := fun k₁ k₂ h ↦
        Fin.ext (hb_inj j₀ j₀ k₁ k₂ h).2
      have hb_iso' : ∀ (k : Fin (m j₀ + 1)) (w : U), ¬ Mn.Adj (b j₀ k) w := by
        intro k w hw
        rw [hadj_n] at hw
        rcases hw with hM₀ | ⟨j, hj, k', ⟨hb, _⟩ | ⟨_, hb⟩⟩ |
          ⟨j, hj, i', ⟨hb, _⟩ | ⟨_, hb⟩⟩
        · exact hb_iso j₀ k w hM₀
        · have := congrArg Fin.val (hb_inj j₀ j k k' hb).1; simp only [j₀] at this; omega
        · rcases hb with h1 | h1
          · exact dart_ne_of_fst_isolated (hb_iso j₀ k) h1.symm
          · exact dart_ne_of_snd_isolated (hb_iso j₀ k) h1.symm
        · have := congrArg Fin.val (hb_inj j₀ j k i'.castSucc hb).1
          simp only [j₀] at this; omega
        · have := congrArg Fin.val (hb_inj j₀ j k i'.succ hb).1
          simp only [j₀] at this; omega
      obtain ⟨M', R', hle_step, hP', hadj', hfp_old', hfp_rim', hfp_edge', hfp_corn'⟩ :=
        attachBufferSegment hPn d_in' e' (b j₀) hchain0' hchain' he_inj' hdin_ne' hb_inj' hb_iso'
      have hle_tot : M₀ ≤ M' := hle_n.trans hle_step
      refine ⟨M', R', hle_tot, hP', ?_, ?_, ?_, ?_, ?_⟩
      · intro x y
        rw [hadj', hadj_n]
        constructor
        · rintro ((hM₀ | ⟨j, hj, k, hxy⟩ | ⟨j, hj, i, hxy⟩) |
            ⟨k, hxy⟩ | ⟨i, hxy⟩)
          · exact Or.inl hM₀
          · exact Or.inr (Or.inl ⟨j, by omega, k, hxy⟩)
          · exact Or.inr (Or.inr ⟨j, by omega, i, hxy⟩)
          · exact Or.inr (Or.inl ⟨j₀, Nat.lt_succ_self n, k, hxy⟩)
          · exact Or.inr (Or.inr ⟨j₀, Nat.lt_succ_self n, i, hxy⟩)
        · rintro (hM₀ | ⟨j, hj, k, hxy⟩ | ⟨j, hj, i, hxy⟩)
          · exact Or.inl (Or.inl hM₀)
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
            · exact Or.inl (Or.inr (Or.inl ⟨j, hlt, k, hxy⟩))
            · have hj0 : j = j₀ := Fin.ext heq; subst hj0
              exact Or.inr (Or.inl ⟨k, hxy⟩)
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
            · exact Or.inl (Or.inr (Or.inr ⟨j, hlt, i, hxy⟩))
            · have hj0 : j = j₀ := Fin.ext heq; subst hj0
              exact Or.inr (Or.inr ⟨i, hxy⟩)
      · intro d hd
        have h1 : dartLiftOfLe hle_n d ≠ d_in' := fun h ↦
          (hd j₀ (Nat.lt_succ_self n)).1
            (Dart.ext _ _ (congrArg (fun w : Mn.Dart ↦ w.toProd) h))
        have h2 : ∀ k : Fin (m j₀ + 1), dartLiftOfLe hle_n d ≠ e' k := fun k h ↦
          (hd j₀ (Nat.lt_succ_self n)).2 k
            (Dart.ext _ _ (congrArg (fun w : Mn.Dart ↦ w.toProd) h))
        have hst := hfp_old' (dartLiftOfLe hle_n d) h1 h2
        rw [hfp_old_n d (fun j hj ↦ hd j (by omega))] at hst
        exact hst
      · intro j hj i hi h1 h2
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · have h1n : Mn.Adj (b j i.castSucc) (b j i.succ) :=
            (hadj_n _ _).mpr (Or.inr (Or.inr ⟨j, hlt, i, Or.inl ⟨rfl, rfl⟩⟩))
          let i1 : Fin (m j) := ⟨i.1 + 1, hi⟩
          have h2n : Mn.Adj (b j ⟨i.1 + 1, by omega⟩) (b j ⟨i.1 + 2, by omega⟩) :=
            (hadj_n _ _).mpr (Or.inr (Or.inr ⟨j, hlt, i1, Or.inl ⟨rfl, rfl⟩⟩))
          let z : Mn.Dart := ⟨(b j i.castSucc, b j i.succ), h1n⟩
          have hz1 : z ≠ d_in' := fun h ↦
            dart_ne_of_fst_isolated (hb_iso j i.castSucc) (congrArg (fun w ↦ w.fst) h).symm
          have hz2 : ∀ k, z ≠ e' k := fun k h ↦
            dart_ne_of_fst_isolated (hb_iso j i.castSucc) (congrArg (fun w ↦ w.fst) h).symm
          have hst := hfp_old' z hz1 hz2
          rw [hfp_rim_n j hlt i hi h1n h2n] at hst
          exact hst
        · have hj0 : j = j₀ := Fin.ext heq; subst hj0
          exact hfp_rim' i hi h1 h2
      · intro j hj k hs hf
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · have hne : j ≠ j₀ := fun h ↦ by
            have := congrArg Fin.val h; simp only [j₀] at this; omega
          have hsn : Mn.Adj (e j k).snd (b j k) :=
            (hadj_n _ _).mpr (Or.inr (Or.inl ⟨j, hlt, k, Or.inr ⟨rfl, Or.inr rfl⟩⟩))
          have hfn : Mn.Adj (b j k) (e j k).fst :=
            (hadj_n _ _).mpr (Or.inr (Or.inl ⟨j, hlt, k, Or.inl ⟨rfl, Or.inl rfl⟩⟩))
          have htri := hfp_edge_n j hlt k hsn hfn
          have he1 : dartLiftOfLe hle_n (e j k) ≠ d_in' := fun h ↦
            ((hdisj_dart j₀ j hne.symm).2.1 k).symm
              (Dart.ext _ _ (congrArg (fun w : Mn.Dart ↦ w.toProd) h))
          have he2 : ∀ k', dartLiftOfLe hle_n (e j k) ≠ e' k' := fun k' h ↦
            (hdisj_dart j j₀ hne).2.2 k k'
              (Dart.ext _ _ (congrArg (fun w : Mn.Dart ↦ w.toProd) h))
          let zs : Mn.Dart := ⟨((e j k).snd, b j k), hsn⟩
          have hs1 : zs ≠ d_in' := fun h ↦
            dart_ne_of_snd_isolated (hb_iso j k) (congrArg (fun w ↦ w.snd) h).symm
          have hs2 : ∀ k', zs ≠ e' k' := fun k' h ↦
            dart_ne_of_snd_isolated (hb_iso j k) (congrArg (fun w ↦ w.snd) h).symm
          let zf : Mn.Dart := ⟨(b j k, (e j k).fst), hfn⟩
          have hf1 : zf ≠ d_in' := fun h ↦
            dart_ne_of_fst_isolated (hb_iso j k) (congrArg (fun w ↦ w.fst) h).symm
          have hf2 : ∀ k', zf ≠ e' k' := fun k' h ↦
            dart_ne_of_fst_isolated (hb_iso j k) (congrArg (fun w ↦ w.fst) h).symm
          refine ⟨?_, ?_, ?_⟩
          · have hst := hfp_old' (dartLiftOfLe hle_n (e j k)) he1 he2
            rw [htri.1] at hst; exact hst
          · have hst := hfp_old' zs hs1 hs2
            rw [htri.2.1] at hst; exact hst
          · have hst := hfp_old' zf hf1 hf2
            rw [htri.2.2] at hst; exact hst
        · have hj0 : j = j₀ := Fin.ext heq; subst hj0
          exact hfp_edge' k hs hf
      · intro j hj i h1 h2 h3
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · have h1n : Mn.Adj (b j i.castSucc) (e j i.castSucc).snd :=
            (hadj_n _ _).mpr
              (Or.inr (Or.inl ⟨j, hlt, i.castSucc, Or.inl ⟨rfl, Or.inr rfl⟩⟩))
          have hfst_i : (e j i.succ).fst = (e j i.castSucc).snd := by
            rw [← hchain j i]; exact R₀.fst_facePerm (e j i.castSucc)
          have h2n : Mn.Adj (e j i.castSucc).snd (b j i.succ) :=
            (hadj_n _ _).mpr
              (Or.inr (Or.inl ⟨j, hlt, i.succ, Or.inr ⟨rfl, Or.inl hfst_i.symm⟩⟩))
          have h3n : Mn.Adj (b j i.succ) (b j i.castSucc) :=
            (hadj_n _ _).mpr (Or.inr (Or.inr ⟨j, hlt, i, Or.inr ⟨rfl, rfl⟩⟩))
          have htri := hfp_corn_n j hlt i h1n h2n h3n
          let z1 : Mn.Dart := ⟨(b j i.castSucc, (e j i.castSucc).snd), h1n⟩
          have hz1_1 : z1 ≠ d_in' := fun h ↦
            dart_ne_of_fst_isolated (hb_iso j i.castSucc) (congrArg (fun w ↦ w.fst) h).symm
          have hz1_2 : ∀ k', z1 ≠ e' k' := fun k' h ↦
            dart_ne_of_fst_isolated (hb_iso j i.castSucc) (congrArg (fun w ↦ w.fst) h).symm
          let z2 : Mn.Dart := ⟨((e j i.castSucc).snd, b j i.succ), h2n⟩
          have hz2_1 : z2 ≠ d_in' := fun h ↦
            dart_ne_of_snd_isolated (hb_iso j i.succ) (congrArg (fun w ↦ w.snd) h).symm
          have hz2_2 : ∀ k', z2 ≠ e' k' := fun k' h ↦
            dart_ne_of_snd_isolated (hb_iso j i.succ) (congrArg (fun w ↦ w.snd) h).symm
          let z3 : Mn.Dart := ⟨(b j i.succ, b j i.castSucc), h3n⟩
          have hz3_1 : z3 ≠ d_in' := fun h ↦
            dart_ne_of_fst_isolated (hb_iso j i.succ) (congrArg (fun w ↦ w.fst) h).symm
          have hz3_2 : ∀ k', z3 ≠ e' k' := fun k' h ↦
            dart_ne_of_fst_isolated (hb_iso j i.succ) (congrArg (fun w ↦ w.fst) h).symm
          refine ⟨?_, ?_, ?_⟩
          · have hst := hfp_old' z1 hz1_1 hz1_2
            rw [htri.1] at hst; exact hst
          · have hst := hfp_old' z2 hz2_1 hz2_2
            rw [htri.2.1] at hst; exact hst
          · have hst := hfp_old' z3 hz3_1 hz3_2
            rw [htri.2.2] at hst; exact hst
        · have hj0 : j = j₀ := Fin.ext heq; subst hj0
          exact hfp_corn' i h1 h2 h3
  obtain ⟨M, RM, hle, hP, hadj, hfp_old, hfp_rim, hfp_edge, hfp_corn⟩ := hind L le_rfl
  refine ⟨M, RM, hle, hP, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; rw [hadj]; simp
  · intro d hd; exact hfp_old d (fun j _ ↦ hd j)
  · intro j i hi h1 h2; exact hfp_rim j j.isLt i hi h1 h2
  · intro j k hs hf; exact hfp_edge j j.isLt k hs hf
  · intro j i h1 h2 h3; exact hfp_corn j j.isLt i h1 h2 h3


end SegmentAttachment

end SimpleGraph
