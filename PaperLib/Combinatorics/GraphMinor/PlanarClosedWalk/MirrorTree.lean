module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.MirrorScheme
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.BufferEmbed
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.GluePlanar

/-!
# Finite Planar Realization of Mirror-Tree Patches

Inductively glues finite genus-0 planar buffers from `BufferEmbed` along facial rim segments using
`FacialGlue.glueRot` and `GluePlanar.glueRot_isPlanarMap` to construct finite genus-0 planar
realizations of arbitrary finite tail-closed trees of sheets in `mirrorGraph G R`.

## Main declarations

* `SimpleGraph.RotationScheme.facePerm_rev_of_facePerm`,
  `SimpleGraph.RotationScheme.rot_rev_match_of_rot_match`: orientation-reversal transfer lemmas.
* `SimpleGraph.tailWord`, `SimpleGraph.IsTailClosed`, `SimpleGraph.MirrorDom`: finite tree-shaped
  domains of `mirrorGraph G R`.
* `SimpleGraph.IsMirrorPatch`: planar realization invariant on `MirrorDom T B segs`.
* `SimpleGraph.exists_mirror_tree_patch`: main inductive theorem realizing any finite tail-closed
  sheet tree `T` inside a finite genus-0 planar map.
-/

@[expose] public section

namespace SimpleGraph

universe u

section OrientationTransfer

lemma RotationScheme.facePerm_rev_of_facePerm {W : Type*} {H : SimpleGraph W}
    (RH : H.RotationScheme) {d₁ d₂ : H.Dart} (h : RH.facePerm d₁ = d₂) :
    RH.rev.facePerm d₂.symm = d₁.symm := by
  rw [RotationScheme.facePerm_apply, Dart.symm_symm]
  change RH.rot⁻¹ d₂ = d₁.symm
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  exact h.symm

lemma RotationScheme.rot_rev_match_of_rot_match {U W : Type*} {M : SimpleGraph U}
    (RM : M.RotationScheme) {H : SimpleGraph W} (RH : H.RotationScheme)
    {D : Set W} {ι : D → U} (hι_inj : Function.Injective ι)
    (hadj : ∀ a b : D, M.Adj (ι a) (ι b) ↔ H.Adj a.1 b.1)
    {x : D} (hfull : ∀ u : U, M.Adj (ι x) u → ∃ y : D, u = ι y)
    (hrot : ∀ (d : H.Dart), d.fst = x.1 → ∀ (y : D), d.snd = y.1 →
      ∀ (ha : M.Adj (ι x) (ι y)),
      ∃ r : D, (RM.rot ⟨(ι x, ι y), ha⟩).snd = ι r ∧ (RH.rot d).snd = r.1)
    (d : H.Dart) (hdfst : d.fst = x.1) (y : D) (hdsnd : d.snd = y.1)
    (ha : M.Adj (ι x) (ι y)) :
    ∃ r : D, (RM.rev.rot ⟨(ι x, ι y), ha⟩).snd = ι r ∧ (RH.rev.rot d).snd = r.1 := by
  let e_inv : M.Dart := RM.rev.rot ⟨(ι x, ι y), ha⟩
  have he_fst : e_inv.fst = ι x := RM.rev.fst_rot ⟨(ι x, ι y), ha⟩
  obtain ⟨r, hr⟩ := hfull e_inv.snd (he_fst ▸ e_inv.adj)
  have ha_r : M.Adj (ι x) (ι r) := hr ▸ (he_fst ▸ e_inv.adj)
  have he_eq : e_inv = ⟨(ι x, ι r), ha_r⟩ := Dart.ext _ _ (Prod.ext he_fst hr)
  have he_rot : RM.rot ⟨(ι x, ι r), ha_r⟩ = ⟨(ι x, ι y), ha⟩ := by
    rw [← he_eq]
    change RM.rot (RM.rot⁻¹ _) = _
    rw [Equiv.Perm.inv_def, RM.rot.apply_symm_apply]
  let d_r : H.Dart := ⟨(x.1, r.1), (hadj x r).mp ha_r⟩
  obtain ⟨r', hr'M, hr'H⟩ := hrot d_r rfl r rfl ha_r
  rw [he_rot] at hr'M
  have hyr' : y = r' := hι_inj hr'M
  have hrot_dr : RH.rot d_r = d := by
    apply Dart.ext; apply Prod.ext
    · exact (RH.fst_rot d_r).trans hdfst.symm
    · exact hr'H.trans (congrArg Subtype.val hyr'.symm |>.trans hdsnd.symm)
  have hrev_d : RH.rev.rot d = d_r := by
    change RH.rot⁻¹ d = d_r
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    exact hrot_dr.symm
  exact ⟨r, hr, congrArg (fun z : H.Dart ↦ z.snd) hrev_d⟩

lemma bufRotScheme_rev_rot_inr_cycle {V : Type u} {G : SimpleGraph V}
    (R : G.RotationScheme) (d : InfDart R) :
    (bufRotScheme R).rev.rot ⟨(.inr d, .inl d.1.snd), Or.inr rfl⟩ =
      ⟨(.inr d, .inr (infFacePerm R d)), Or.inl rfl⟩ ∧
    (bufRotScheme R).rev.rot ⟨(.inr d, .inl d.1.fst), Or.inl rfl⟩ =
      ⟨(.inr d, .inl d.1.snd), Or.inr rfl⟩ ∧
    (bufRotScheme R).rev.rot ⟨(.inr d, .inr ((infFacePerm R)⁻¹ d)),
        Or.inr ((infFacePerm R).apply_symm_apply d)⟩ =
      ⟨(.inr d, .inl d.1.fst), Or.inl rfl⟩ ∧
    (bufRotScheme R).rev.rot ⟨(.inr d, .inr (infFacePerm R d)), Or.inl rfl⟩ =
      ⟨(.inr d, .inr ((infFacePerm R)⁻¹ d)), Or.inr ((infFacePerm R).apply_symm_apply d)⟩ := by
  have h := bufRotScheme_rot_inr_cycle R d
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (bufRotScheme R).rot⁻¹ _ = _
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact h.1.symm
  · change (bufRotScheme R).rot⁻¹ _ = _
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact h.2.1.symm
  · change (bufRotScheme R).rot⁻¹ _ = _
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact h.2.2.1.symm
  · change (bufRotScheme R).rot⁻¹ _ = _
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact h.2.2.2.symm

end OrientationTransfer

section TreeWords

/-- Tail of a reduced word (sending `RedWord.nil` to `RedWord.nil`). -/
def tailWord {α : Type u} : RedWord α → RedWord α
  | ⟨[], _⟩ => RedWord.nil
  | ⟨_ :: t, h⟩ => ⟨t, h.tail⟩

@[simp] lemma tailWord_nil {α : Type u} : tailWord (RedWord.nil (α := α)) = RedWord.nil := rfl

lemma tailWord_length_lt {α : Type u} {w : RedWord α} (hw : w ≠ RedWord.nil) :
    (tailWord w).1.length < w.1.length := by
  rcases w with ⟨_ | ⟨a, t⟩, h⟩
  · exact (hw rfl).elim
  · simp [tailWord]

lemma stepLeft_head_eq_tailWord {α : Type u} {a : α} {t : List α}
    (h : (a :: t).IsChain (· ≠ ·)) :
    stepLeft a ⟨a :: t, h⟩ = tailWord ⟨a :: t, h⟩ := by
  apply Subtype.ext
  change (@ite _ (a = a) (Classical.propDecidable _) t (a :: a :: t)) = t
  exact ite_eq_left rfl

lemma stepLeft_ne_head_length {α : Type u} {a b : α} {t : List α}
    (h : (a :: t).IsChain (· ≠ ·)) (hne : b ≠ a) :
    (stepLeft b ⟨a :: t, h⟩).1.length = (a :: t).length + 1 := by
  change (@ite _ (b = a) (Classical.propDecidable _) t (b :: a :: t)).length = (a :: t).length + 1
  rw [ite_eq_right hne]
  rfl

/-- A finite set of reduced words is tail-closed if it contains `RedWord.nil` and is closed under
taking tails. -/
def IsTailClosed {α : Type u} (T : Finset (RedWord α)) : Prop :=
  RedWord.nil ∈ T ∧ ∀ w ∈ T, tailWord w ∈ T

lemma exists_max_length_mem {α : Type u} {T : Finset (RedWord α)} (hne : T.Nonempty) :
    ∃ w₀ ∈ T, ∀ w ∈ T, w.1.length ≤ w₀.1.length := by
  obtain ⟨w₀, hw₀, hmax⟩ := T.exists_max_image (fun w : RedWord α ↦ w.1.length) hne
  exact ⟨w₀, hw₀, hmax⟩

lemma isTailClosed_erase_max {α : Type u} [DecidableEq (RedWord α)] {T : Finset (RedWord α)}
    (hT : IsTailClosed T) {w₀ : RedWord α} (hne : w₀ ≠ RedWord.nil)
    (hmax : ∀ w ∈ T, w.1.length ≤ w₀.1.length) :
    IsTailClosed (T.erase w₀) := by
  refine ⟨Finset.mem_erase.mpr ⟨hne.symm, hT.1⟩, fun w hw ↦ ?_⟩
  have hwT : w ∈ T := Finset.mem_of_mem_erase hw
  refine Finset.mem_erase.mpr ⟨?_, hT.2 w hwT⟩
  by_cases hnil : w = RedWord.nil
  · subst hnil; simp [hne.symm]
  · intro heq
    have hlt := tailWord_length_lt hnil
    have hle := hmax w hwT
    rw [heq] at hlt
    omega

lemma stepLeft_mem_erase_max_iff {α : Type u} [DecidableEq (RedWord α)] {T : Finset (RedWord α)}
    (hT : IsTailClosed T) {a : α} {t : List α} (hch : (a :: t).IsChain (· ≠ ·))
    (hw₀T : (⟨a :: t, hch⟩ : RedWord α) ∈ T)
    (hmax : ∀ w ∈ T, w.1.length ≤ (a :: t).length) (b : α) :
    stepLeft b ⟨a :: t, hch⟩ ∈ T.erase ⟨a :: t, hch⟩ ↔ b = a := by
  constructor
  · intro hb
    by_contra hne
    have hbT : stepLeft b ⟨a :: t, hch⟩ ∈ T := Finset.mem_of_mem_erase hb
    have hlen := stepLeft_ne_head_length hch hne
    have hle := hmax _ hbT
    omega
  · intro hba; subst hba
    rw [stepLeft_head_eq_tailWord hch]
    have hne : (⟨b :: t, hch⟩ : RedWord α) ≠ RedWord.nil := fun h ↦
      List.cons_ne_nil b t (congrArg Subtype.val h)
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, hT.2 _ hw₀T⟩
    have hlt := tailWord_length_lt hne
    rw [h] at hlt; omega

end TreeWords

section MirrorPatches

variable {V : Type u} {G : SimpleGraph V} {R : G.RotationScheme}

/-- Infinite face represented by segment `j` of `segs`. -/
def segFace (segs : List (InfDart R × ℕ)) (j : Fin segs.length) : InfFace G R :=
  ⟦(segs.get j).1⟧

lemma segFace_segDart (segs : List (InfDart R × ℕ)) (j : Fin segs.length)
    (k : Fin ((segs.get j).2 + 1)) :
    (⟦segDart (segs.get j) k⟧ : InfFace G R) = segFace segs j :=
  Quotient.sound (segDart_sameCycle (segs.get j) k).symm

lemma segFace_injective {segs : List (InfDart R × ℕ)}
    (hdist : segs.Pairwise (fun s₁ s₂ ↦ ¬ (infFacePerm R).SameCycle s₁.1 s₂.1)) :
    Function.Injective (segFace segs) := by
  intro j₁ j₂ h
  by_contra hne
  have hsc : (infFacePerm R).SameCycle (segs.get j₁).1 (segs.get j₂).1 := Quotient.exact h
  rcases Nat.lt_or_gt_of_ne (fun heq ↦ hne (Fin.ext heq)) with hlt | hgt
  · exact List.pairwise_iff_get.mp hdist j₁ j₂ hlt hsc
  · exact List.pairwise_iff_get.mp hdist j₂ j₁ hgt hsc.symm

lemma segDart_injective [G.LocallyFinite] (h3 : G.IsVertexConnected 3)
    (hL : G.IsLocalPlanarScheme R) {segs : List (InfDart R × ℕ)}
    (hdist : segs.Pairwise (fun s₁ s₂ ↦ ¬ (infFacePerm R).SameCycle s₁.1 s₂.1))
    {j₁ j₂ : Fin segs.length} {k₁ : Fin ((segs.get j₁).2 + 1)}
    {k₂ : Fin ((segs.get j₂).2 + 1)}
    (h : segDart (segs.get j₁) k₁ = segDart (segs.get j₂) k₂) :
    j₁ = j₂ ∧ k₁.1 = k₂.1 := by
  have hj : j₁ = j₂ := segFace_injective hdist (by
    rw [← segFace_segDart segs j₁ k₁, ← segFace_segDart segs j₂ k₂, h])
  subst hj
  have hz : (k₁.1 : ℤ) = (k₂.1 : ℤ) := infFacePerm_zpow_injective h3 hL (segs.get j₁).1 h
  exact ⟨rfl, Int.ofNat.inj hz⟩

/-- Mirror domain covered by sheets `T`, vertex set `B`, and rim segments `segs`. -/
def MirrorDom (T : Finset (RedWord (InfFace G R))) (B : Set V)
    (segs : List (InfDart R × ℕ)) : Set (MirrorV G R) :=
  {x | ∃ w ∈ T, ∃ a ∈ BufDom B segs, x = sheetMk G R w a}

lemma sheetMk_mem_mirrorDom {T : Finset (RedWord (InfFace G R))} {B : Set V}
    {segs : List (InfDart R × ℕ)} {w : RedWord (InfFace G R)} (hw : w ∈ T)
    {a : BufV G R} (ha : a ∈ BufDom B segs) :
    sheetMk G R w a ∈ MirrorDom T B segs :=
  ⟨w, hw, a, ha, rfl⟩

@[simp] lemma mem_mirrorDom_inl {T : Finset (RedWord (InfFace G R))} {B : Set V}
    {segs : List (InfDart R × ℕ)} {w : RedWord (InfFace G R)} {v : V} :
    (.inl (w, v) : MirrorV G R) ∈ MirrorDom T B segs ↔ w ∈ T ∧ v ∈ B := by
  constructor
  · rintro ⟨w', hw', a, ha, h⟩
    rcases a with u | d
    · simp only [sheetMk_inl, Sum.inl.injEq, Prod.mk.injEq] at h
      exact ⟨h.1 ▸ hw', h.2 ▸ ha⟩
    · simp only [sheetMk_inr] at h; exact (Sum.inl_ne_inr h).elim
  · rintro ⟨hw, hv⟩; exact ⟨w, hw, .inl v, hv, rfl⟩

@[simp] lemma mem_mirrorDom_inr {T : Finset (RedWord (InfFace G R))} {B : Set V}
    {segs : List (InfDart R × ℕ)} {w_e : EvenWord (InfFace G R)} {d : InfDart R} :
    (.inr (w_e, d) : MirrorV G R) ∈ MirrorDom T B segs ↔
      (w_e.1 ∈ T ∨ stepLeft ⟦d⟧ w_e.1 ∈ T) ∧ d ∈ RimSet segs := by
  constructor
  · rintro ⟨w, hw, a, ha, h⟩
    rcases a with u | d'
    · simp only [sheetMk_inl] at h; exact (Sum.inr_ne_inl h).elim
    · simp only [sheetMk_inr, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨hwe, rfl⟩ := h
      refine ⟨?_, ha⟩
      rcases eq_evenWord_or_stepLeft w ⟦d⟧ with h1 | h1
      · left; rwa [hwe, ← h1]
      · right; rwa [hwe, ← h1]
  · rintro ⟨hw | hw, hd⟩
    · refine ⟨w_e.1, hw, .inr d, hd, ?_⟩
      simp only [sheetMk_inr, Subtype.ext (evenWord_of_even w_e.2 ⟦d⟧)]
    · refine ⟨stepLeft ⟦d⟧ w_e.1, hw, .inr d, hd, ?_⟩
      simp only [sheetMk_inr, evenWord_stepLeft, Subtype.ext (evenWord_of_even w_e.2 ⟦d⟧)]

/-- Element of `MirrorDom T B segs` coming from sheet `w` and buffer vertex `a : BufDom B segs`. -/
noncomputable def mirrorDomMk {T : Finset (RedWord (InfFace G R))} {B : Set V}
    {segs : List (InfDart R × ℕ)} {w : RedWord (InfFace G R)} (hw : w ∈ T)
    (a : BufDom B segs) : MirrorDom T B segs :=
  ⟨sheetMk G R w a.1, sheetMk_mem_mirrorDom hw a.2⟩

/-- Shorthand for rim vertex `k` along segment `j` on sheet `w` inside `MirrorDom T B segs`. -/
noncomputable def mirrorRimMk {T : Finset (RedWord (InfFace G R))} {B : Set V}
    {segs : List (InfDart R × ℕ)} {w : RedWord (InfFace G R)} (hw : w ∈ T)
    (j : Fin segs.length) (k : Fin ((segs.get j).2 + 1)) : MirrorDom T B segs :=
  mirrorDomMk hw ⟨.inr (segDart (segs.get j) k), ⟨j, k, rfl⟩⟩

lemma mirrorRimMk_stepLeft {T : Finset (RedWord (InfFace G R))} {B : Set V}
    {segs : List (InfDart R × ℕ)} {w : RedWord (InfFace G R)} (hw : w ∈ T)
    (j : Fin segs.length) (hw' : stepLeft (segFace segs j) w ∈ T)
    (k : Fin ((segs.get j).2 + 1)) :
    mirrorRimMk (B := B) hw' j k = mirrorRimMk (B := B) hw j k := by
  apply Subtype.ext
  change sheetMk G R (stepLeft (segFace segs j) w) (.inr (segDart (segs.get j) k)) =
    sheetMk G R w (.inr (segDart (segs.get j) k))
  rw [← segFace_segDart segs j k, sheetMk_inr_stepLeft]

/-- Planar realization invariant for a finite sheet patch `T` of `mirrorGraph G R` on
`MirrorDom T B segs`. -/
def IsMirrorPatch (T : Finset (RedWord (InfFace G R))) (B : Set V)
    (segs : List (InfDart R × ℕ)) (S_V : Set V) {U : Type u}
    (M : SimpleGraph U) (RM : M.RotationScheme) (ι : MirrorDom T B segs → U) : Prop :=
  IsPlanarMap RM ∧
  Function.Injective ι ∧
  (∀ x y : MirrorDom T B segs, M.Adj (ι x) (ι y) ↔ (mirrorGraph G R).Adj x.1 y.1) ∧
  -- Unglued rim paths: facial boundary orientation & interior rim neighborhoods/rotations.
  (∀ (w : RedWord (InfFace G R)) (hw : w ∈ T) (j : Fin segs.length),
    stepLeft (segFace segs j) w ∉ T →
    (Even w.1.length →
      ∀ (i : Fin (segs.get j).2) (hi : i.1 + 1 < (segs.get j).2)
        (h1 : M.Adj (ι (mirrorRimMk hw j i.castSucc)) (ι (mirrorRimMk hw j i.succ)))
        (h2 : M.Adj (ι (mirrorRimMk hw j i.succ))
          (ι (mirrorRimMk hw j ⟨i.1 + 2, by omega⟩))),
        RM.facePerm ⟨(ι (mirrorRimMk hw j i.castSucc), ι (mirrorRimMk hw j i.succ)), h1⟩ =
          ⟨(ι (mirrorRimMk hw j i.succ), ι (mirrorRimMk hw j ⟨i.1 + 2, by omega⟩)), h2⟩) ∧
    (¬ Even w.1.length →
      ∀ (i : Fin (segs.get j).2) (hi : i.1 + 1 < (segs.get j).2)
        (h1 : M.Adj (ι (mirrorRimMk hw j ⟨i.1 + 2, by omega⟩)) (ι (mirrorRimMk hw j i.succ)))
        (h2 : M.Adj (ι (mirrorRimMk hw j i.succ)) (ι (mirrorRimMk hw j i.castSucc))),
        RM.facePerm ⟨(ι (mirrorRimMk hw j ⟨i.1 + 2, by omega⟩),
            ι (mirrorRimMk hw j i.succ)), h1⟩ =
          ⟨(ι (mirrorRimMk hw j i.succ), ι (mirrorRimMk hw j i.castSucc)), h2⟩) ∧
    (∀ (k : Fin ((segs.get j).2 + 1)), 0 < k.1 → k.1 < (segs.get j).2 →
      let x := mirrorRimMk (B := B) hw j k
      (∀ u : U, M.Adj (ι x) u → ∃ a : BufDom B segs, u = ι (mirrorDomMk hw a)) ∧
      ∀ (d : (bufGraph G R).Dart), d.fst = .inr (segDart (segs.get j) k) →
        ∀ (a : BufDom B segs), d.snd = a.1 →
        ∀ (ha : M.Adj (ι x) (ι (mirrorDomMk hw a))),
        ∃ r : BufDom B segs,
          (RM.rot ⟨(ι x, ι (mirrorDomMk hw a)), ha⟩).snd = ι (mirrorDomMk hw r) ∧
          ((if Even w.1.length then bufRotScheme R else (bufRotScheme R).rev).rot d).snd = r.1)) ∧
  -- Interior `S_V`-vertices: full neighborhood & exact `mirrorRotScheme R` rotation.
  (∀ (w : RedWord (InfFace G R)) (hw : w ∈ T) (v : V), v ∈ S_V → ∀ (hvB : v ∈ B),
    (∀ d : InfDart R, (d.1.fst = v ∨ d.1.snd = v) → d ∈ RimInt segs) →
    let x : MirrorDom T B segs := mirrorDomMk hw ⟨.inl v, hvB⟩
    (∀ u : U, M.Adj (ι x) u → ∃ y : MirrorDom T B segs, u = ι y) ∧
    ∀ (d : (mirrorGraph G R).Dart), d.fst = x.1 → ∀ (y : MirrorDom T B segs), d.snd = y.1 →
      ∀ (ha : M.Adj (ι x) (ι y)),
      ∃ r : MirrorDom T B segs,
        (RM.rot ⟨(ι x, ι y), ha⟩).snd = ι r ∧ ((mirrorRotScheme R).rot d).snd = r.1) ∧
  -- Glued interior rim vertices: full neighborhood & exact `mirrorRotScheme R` rotation.
  (∀ (w : RedWord (InfFace G R)) (hw : w ∈ T) (j : Fin segs.length),
    stepLeft (segFace segs j) w ∈ T →
    ∀ (k : Fin ((segs.get j).2 + 1)), 0 < k.1 → k.1 < (segs.get j).2 →
    let x := mirrorRimMk (B := B) hw j k
    (∀ u : U, M.Adj (ι x) u → ∃ y : MirrorDom T B segs, u = ι y) ∧
    ∀ (d : (mirrorGraph G R).Dart), d.fst = x.1 → ∀ (y : MirrorDom T B segs), d.snd = y.1 →
      ∀ (ha : M.Adj (ι x) (ι y)),
      ∃ r : MirrorDom T B segs,
        (RM.rot ⟨(ι x, ι y), ha⟩).snd = ι r ∧ ((mirrorRotScheme R).rot d).snd = r.1)

/-- Single-sheet planar realization for ANY sheet `w` (even or odd orientation). -/
lemma single_sheet_patch {B : Set V} {segs : List (InfDart R × ℕ)} {S_V : Set V}
    {U : Type u} {M : SimpleGraph U} {R_buf : M.RotationScheme}
    {ι_buf : BufDom B segs → U}
    (hP : IsPlanarMap R_buf) (hι_inj : Function.Injective ι_buf)
    (hadj : ∀ x y : BufDom B segs, M.Adj (ι_buf x) (ι_buf y) ↔ (bufGraph G R).Adj x.1 y.1)
    (hface : ∀ (j : Fin segs.length) (i : Fin (segs.get j).2) (hi : i.1 + 1 < (segs.get j).2),
      let x0 : BufDom B segs := ⟨.inr (segDart (segs.get j) i.castSucc), ⟨j, i.castSucc, rfl⟩⟩
      let x1 : BufDom B segs := ⟨.inr (segDart (segs.get j) i.succ), ⟨j, i.succ, rfl⟩⟩
      let x2 : BufDom B segs :=
        ⟨.inr (segDart (segs.get j) ⟨i.1 + 2, by omega⟩), ⟨j, ⟨i.1 + 2, by omega⟩, rfl⟩⟩
      ∀ (h1 : M.Adj (ι_buf x0) (ι_buf x1)) (h2 : M.Adj (ι_buf x1) (ι_buf x2)),
        R_buf.facePerm ⟨(ι_buf x0, ι_buf x1), h1⟩ = ⟨(ι_buf x1, ι_buf x2), h2⟩)
    (hv_int : ∀ (v : V), v ∈ S_V → ∀ (hvB : v ∈ B),
      (∀ d : InfDart R, (d.1.fst = v ∨ d.1.snd = v) → d ∈ RimInt segs) →
      let x : BufDom B segs := ⟨.inl v, hvB⟩
      (∀ u : U, M.Adj (ι_buf x) u → ∃ y : BufDom B segs, u = ι_buf y) ∧
      ∀ (d : (bufGraph G R).Dart), d.fst = x.1 → ∀ (y : BufDom B segs), d.snd = y.1 →
        ∀ (ha : M.Adj (ι_buf x) (ι_buf y)),
        ∃ r : BufDom B segs,
          (R_buf.rot ⟨(ι_buf x, ι_buf y), ha⟩).snd = ι_buf r ∧
            ((bufRotScheme R).rot d).snd = r.1)
    (hrim_int : ∀ (j : Fin segs.length) (k : Fin ((segs.get j).2 + 1)),
      0 < k.1 → k.1 < (segs.get j).2 →
      let x : BufDom B segs := ⟨.inr (segDart (segs.get j) k), ⟨j, k, rfl⟩⟩
      (∀ u : U, M.Adj (ι_buf x) u → ∃ y : BufDom B segs, u = ι_buf y) ∧
      ∀ (d : (bufGraph G R).Dart), d.fst = x.1 → ∀ (y : BufDom B segs), d.snd = y.1 →
        ∀ (ha : M.Adj (ι_buf x) (ι_buf y)),
        ∃ r : BufDom B segs,
          (R_buf.rot ⟨(ι_buf x, ι_buf y), ha⟩).snd = ι_buf r ∧
            ((bufRotScheme R).rot d).snd = r.1)
    (w : RedWord (InfFace G R)) :
    let RM : M.RotationScheme := if Even w.1.length then R_buf else R_buf.rev
    ∃ ι : MirrorDom {w} B segs → U,
      (∀ a : BufDom B segs, ι (mirrorDomMk (Finset.mem_singleton_self w) a) = ι_buf a) ∧
      IsMirrorPatch {w} B segs S_V M RM ι := by
  classical
  intro RM
  have hmem_ex : ∀ x : MirrorDom {w} B segs, ∃ a : BufDom B segs, x.1 = sheetMk G R w a.1 := by
    rintro ⟨x, w', hw', a, ha, hx⟩
    exact ⟨⟨a, ha⟩, hx.trans (by rw [Finset.mem_singleton.mp hw'])⟩
  let unlift : MirrorDom {w} B segs → BufDom B segs := fun x ↦ (hmem_ex x).choose
  have hunlift_spec : ∀ x, x.1 = sheetMk G R w (unlift x).1 := fun x ↦ (hmem_ex x).choose_spec
  have hunlift_mk : ∀ a : BufDom B segs,
      unlift (mirrorDomMk (Finset.mem_singleton_self w) a) = a := fun a ↦
    Subtype.ext (sheetMk_injective G R w (hunlift_spec _).symm)
  let ι : MirrorDom {w} B segs → U := fun x ↦ ι_buf (unlift x)
  have hι_mk : ∀ a : BufDom B segs,
      ι (mirrorDomMk (Finset.mem_singleton_self w) a) = ι_buf a := fun a ↦
    congrArg ι_buf (hunlift_mk a)
  refine ⟨ι, hι_mk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [RM]; split_ifs
    · exact hP
    · exact RotationScheme.isPlanarMap_rev.mpr hP
  · intro x y h
    have hu : unlift x = unlift y := hι_inj h
    exact Subtype.ext ((hunlift_spec x).trans (by rw [hu]; exact (hunlift_spec y).symm))
  · intro x y
    rw [hadj (unlift x) (unlift y), ← mirrorGraph_adj_sheetMk G R w, ← hunlift_spec x,
      ← hunlift_spec y]
  · intro w' hw' j _
    have hw_eq : w' = w := Finset.mem_singleton.mp hw'
    subst w'
    refine ⟨fun he i hi h1 h2 ↦ ?_, fun ho i hi h1 h2 ↦ ?_, fun k hk0 hkm ↦ ?_⟩
    · dsimp only [RM]; rw [ite_eq_left he]
      have h0 : ι (mirrorRimMk hw' j i.castSucc) =
          ι_buf ⟨.inr (segDart (segs.get j) i.castSucc), ⟨j, i.castSucc, rfl⟩⟩ := hι_mk _
      have h1e : ι (mirrorRimMk hw' j i.succ) =
          ι_buf ⟨.inr (segDart (segs.get j) i.succ), ⟨j, i.succ, rfl⟩⟩ := hι_mk _
      have h2e : ι (mirrorRimMk hw' j ⟨i.1 + 2, by omega⟩) =
          ι_buf ⟨.inr (segDart (segs.get j) ⟨i.1 + 2, by omega⟩), ⟨j, ⟨i.1 + 2, by omega⟩, rfl⟩⟩ :=
        hι_mk _
      have h1' : M.Adj (ι_buf ⟨.inr (segDart (segs.get j) i.castSucc), ⟨j, i.castSucc, rfl⟩⟩)
          (ι_buf ⟨.inr (segDart (segs.get j) i.succ), ⟨j, i.succ, rfl⟩⟩) := h0 ▸ h1e ▸ h1
      have h2' : M.Adj (ι_buf ⟨.inr (segDart (segs.get j) i.succ), ⟨j, i.succ, rfl⟩⟩)
          (ι_buf ⟨.inr (segDart (segs.get j) ⟨i.1 + 2, by omega⟩),
            ⟨j, ⟨i.1 + 2, by omega⟩, rfl⟩⟩) := h1e ▸ h2e ▸ h2
      have hd1 : (⟨(ι (mirrorRimMk hw' j i.castSucc), ι (mirrorRimMk hw' j i.succ)), h1⟩ :
          M.Dart) = ⟨(_, _), h1'⟩ := Dart.ext _ _ (Prod.ext h0 h1e)
      have hd2 : (⟨(ι (mirrorRimMk hw' j i.succ), ι (mirrorRimMk hw' j ⟨i.1 + 2, by omega⟩)), h2⟩ :
          M.Dart) = ⟨(_, _), h2'⟩ := Dart.ext _ _ (Prod.ext h1e h2e)
      rw [hd1, hd2]; exact hface j i hi h1' h2'
    · dsimp only [RM]; rw [ite_eq_right ho]
      have h0 : ι (mirrorRimMk hw' j i.castSucc) =
          ι_buf ⟨.inr (segDart (segs.get j) i.castSucc), ⟨j, i.castSucc, rfl⟩⟩ := hι_mk _
      have h1e : ι (mirrorRimMk hw' j i.succ) =
          ι_buf ⟨.inr (segDart (segs.get j) i.succ), ⟨j, i.succ, rfl⟩⟩ := hι_mk _
      have h2e : ι (mirrorRimMk hw' j ⟨i.1 + 2, by omega⟩) =
          ι_buf ⟨.inr (segDart (segs.get j) ⟨i.1 + 2, by omega⟩), ⟨j, ⟨i.1 + 2, by omega⟩, rfl⟩⟩ :=
        hι_mk _
      have h1' : M.Adj (ι_buf ⟨.inr (segDart (segs.get j) i.castSucc), ⟨j, i.castSucc, rfl⟩⟩)
          (ι_buf ⟨.inr (segDart (segs.get j) i.succ), ⟨j, i.succ, rfl⟩⟩) := h0 ▸ h1e ▸ h2.symm
      have h2' : M.Adj (ι_buf ⟨.inr (segDart (segs.get j) i.succ), ⟨j, i.succ, rfl⟩⟩)
          (ι_buf ⟨.inr (segDart (segs.get j) ⟨i.1 + 2, by omega⟩),
            ⟨j, ⟨i.1 + 2, by omega⟩, rfl⟩⟩) := h1e ▸ h2e ▸ h1.symm
      have hfp := RotationScheme.facePerm_rev_of_facePerm R_buf (hface j i hi h1' h2')
      have hd1 : (⟨(ι (mirrorRimMk hw' j ⟨i.1 + 2, by omega⟩), ι (mirrorRimMk hw' j i.succ)), h1⟩ :
          M.Dart) = (⟨(_, _), h2'⟩ : M.Dart).symm := Dart.ext _ _ (Prod.ext h2e h1e)
      have hd2 : (⟨(ι (mirrorRimMk hw' j i.succ), ι (mirrorRimMk hw' j i.castSucc)), h2⟩ :
          M.Dart) = (⟨(_, _), h1'⟩ : M.Dart).symm := Dart.ext _ _ (Prod.ext h1e h0)
      rw [hd1, hd2]; exact hfp
    · obtain ⟨hfull, hrot⟩ := hrim_int j k hk0 hkm
      let xb : BufDom B segs := ⟨.inr (segDart (segs.get j) k), ⟨j, k, rfl⟩⟩
      have hxeq : ι (mirrorRimMk hw' j k) = ι_buf xb := hι_mk xb
      refine ⟨fun u hu ↦ ?_, fun d hdfst a hdsnd ha ↦ ?_⟩
      · obtain ⟨a, rfl⟩ := hfull u (hxeq ▸ hu)
        exact ⟨a, (hι_mk a).symm⟩
      · have ha' : M.Adj (ι_buf xb) (ι_buf a) := hxeq ▸ (hι_mk a) ▸ ha
        have hdeq : (⟨(ι (mirrorRimMk hw' j k), ι (mirrorDomMk hw' a)), ha⟩ : M.Dart) =
            ⟨(ι_buf xb, ι_buf a), ha'⟩ := Dart.ext _ _ (Prod.ext hxeq (hι_mk a))
        by_cases he : Even w.1.length
        · dsimp only [RM]; rw [ite_eq_left he, ite_eq_left he, hdeq]
          obtain ⟨r, hrM, hrB⟩ := hrot d hdfst a hdsnd ha'
          exact ⟨r, hrM.trans (hι_mk r).symm, hrB⟩
        · dsimp only [RM]; rw [ite_eq_right he, ite_eq_right he, hdeq]
          obtain ⟨r, hrM, hrB⟩ := RotationScheme.rot_rev_match_of_rot_match R_buf (bufRotScheme R)
            hι_inj hadj hfull hrot d hdfst a hdsnd ha'
          exact ⟨r, hrM.trans (hι_mk r).symm, hrB⟩
  · intro w' hw' v hvS hvB hinf
    have hw_eq : w' = w := Finset.mem_singleton.mp hw'
    subst w'
    obtain ⟨hfull, hrot⟩ := hv_int v hvS hvB hinf
    let xb : BufDom B segs := ⟨.inl v, hvB⟩
    have hxeq : ι (mirrorDomMk hw' xb) = ι_buf xb := hι_mk xb
    refine ⟨fun u hu ↦ ?_, fun d hdfst y hdsnd ha ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := hfull u (hxeq ▸ hu)
      exact ⟨mirrorDomMk hw' a, (hι_mk a).symm⟩
    · let a : BufDom B segs := unlift y
      have hy_eq : y = mirrorDomMk hw' a := Subtype.ext (hunlift_spec y)
      have ha' : M.Adj (ι_buf xb) (ι_buf a) := hxeq ▸ (hy_eq ▸ ha) |> fun h ↦ (hι_mk a) ▸ h
      have hyeq : ι y = ι_buf a := by rw [hy_eq, hι_mk a]
      have hdeq : (⟨(ι (mirrorDomMk hw' xb), ι y), ha⟩ : M.Dart) =
          ⟨(ι_buf xb, ι_buf a), ha'⟩ := Dart.ext _ _ (Prod.ext hxeq hyeq)
      have hbadj : (bufGraph G R).Adj xb.1 a.1 := (hadj xb a).mp ha'
      let db : (bufGraph G R).Dart := ⟨(xb.1, a.1), hbadj⟩
      have hd_sheet : d = sheetDart w db :=
        Dart.ext _ _ (Prod.ext hdfst (hdsnd.trans (hunlift_spec y)))
      by_cases he : Even w.1.length
      · dsimp only [RM]; rw [ite_eq_left he, hdeq]
        obtain ⟨r, hrM, hrB⟩ := hrot db rfl a rfl ha'
        refine ⟨mirrorDomMk hw' r, hrM.trans (hι_mk r).symm, ?_⟩
        rw [hd_sheet, mirrorRotScheme_rot_sheetDart_even R he db ⟨v, rfl⟩, sheetDart_snd, hrB]; rfl
      · dsimp only [RM]; rw [ite_eq_right he, hdeq]
        obtain ⟨r, hrM, hrB⟩ := RotationScheme.rot_rev_match_of_rot_match R_buf (bufRotScheme R)
          hι_inj hadj hfull hrot db rfl a rfl ha'
        refine ⟨mirrorDomMk hw' r, hrM.trans (hι_mk r).symm, ?_⟩
        rw [hd_sheet, mirrorRotScheme_rot_sheetDart_odd R he db ⟨v, rfl⟩, sheetDart_snd, hrB]; rfl
  · intro w' hw' j hstep
    have hw_eq : w' = w := Finset.mem_singleton.mp hw'
    subst w'
    exact (stepLeft_ne_self (segFace segs j) w (Finset.mem_singleton.mp hstep)).elim

/-- Symmetric two-patch gluing theorem: glues two disjoint mirror patches `T₁` and `T₂` meeting
along a single shared rim face `j₀` between an even sheet `w_e ∈ T₁` and its odd neighbor
`w_o = stepLeft (segFace segs j₀) w_e ∈ T₂`. -/
lemma glue_mirror_patches [G.LocallyFinite] [DecidableEq (RedWord (InfFace G R))]
    (h3 : G.IsVertexConnected 3)
    (hL : G.IsLocalPlanarScheme R) {B : Set V} {segs : List (InfDart R × ℕ)} {S_V : Set V}
    (hdist : segs.Pairwise (fun s₁ s₂ ↦ ¬ (infFacePerm R).SameCycle s₁.1 s₂.1))
    (hlen : ∀ j : Fin segs.length, 1 ≤ (segs.get j).2)
    (hseg_B : ∀ (j : Fin segs.length) (k : Fin ((segs.get j).2 + 1)),
      (segDart (segs.get j) k).1.fst ∈ B ∧ (segDart (segs.get j) k).1.snd ∈ B)
    {T₁ T₂ : Finset (RedWord (InfFace G R))} (hdisj : Disjoint T₁ T₂)
    {U₁ U₂ : Type u} [Finite U₁] [Finite U₂]
    {M₁ : SimpleGraph U₁} {M₂ : SimpleGraph U₂}
    {R₁ : M₁.RotationScheme} {R₂ : M₂.RotationScheme}
    {ι₁ : MirrorDom T₁ B segs → U₁} {ι₂ : MirrorDom T₂ B segs → U₂}
    (hpatch₁ : IsMirrorPatch T₁ B segs S_V M₁ R₁ ι₁)
    (hpatch₂ : IsMirrorPatch T₂ B segs S_V M₂ R₂ ι₂)
    (j₀ : Fin segs.length) {w_e : RedWord (InfFace G R)} (hwe : w_e ∈ T₁)
    (hwe_even : Even w_e.1.length)
    (hwo : stepLeft (segFace segs j₀) w_e ∈ T₂)
    (hsep : ∀ w₁ ∈ T₁, ∀ w₂ ∈ T₂, ∀ j : Fin segs.length,
      stepLeft (segFace segs j) w₁ = w₂ ↔
        w₁ = w_e ∧ w₂ = stepLeft (segFace segs j₀) w_e ∧ j = j₀) :
    ∃ (Ug : Type u) (_ : Finite Ug) (Mg : SimpleGraph Ug) (Rg : Mg.RotationScheme)
      (ιg : MirrorDom (T₁ ∪ T₂) B segs → Ug),
      IsMirrorPatch (T₁ ∪ T₂) B segs S_V Mg Rg ιg := by
  classical
  obtain ⟨hP₁, hι₁_inj, hadj₁, hunglued₁, hint_v₁, hint_glued₁⟩ := hpatch₁
  obtain ⟨hP₂, hι₂_inj, hadj₂, hunglued₂, hint_v₂, hint_glued₂⟩ := hpatch₂
  let w_o : RedWord (InfFace G R) := stepLeft (segFace segs j₀) w_e
  have hwo_odd : ¬ Even w_o.1.length :=
    (even_stepLeft_iff (segFace segs j₀) w_e).not.mpr (not_not.mpr hwe_even)
  have hwo_not_T₁ : w_o ∉ T₁ := Finset.disjoint_right.mp hdisj hwo
  have hwe_not_T₂ : w_e ∉ T₂ := Finset.disjoint_left.mp hdisj hwe
  have hstep_wo : stepLeft (segFace segs j₀) w_o = w_e := stepLeft_involutive _ _
  have hstep_wo_not_T₂ : stepLeft (segFace segs j₀) w_o ∉ T₂ := by rw [hstep_wo]; exact hwe_not_T₂
  let m : ℕ := (segs.get j₀).2
  have hm : 1 ≤ m := hlen j₀
  let p₁ : Fin (m + 1) → U₁ := fun k ↦ ι₁ (mirrorRimMk hwe j₀ k)
  let p₂ : Fin (m + 1) → U₂ := fun k ↦ ι₂ (mirrorRimMk hwo j₀ k)
  have hp₁_inj : Function.Injective p₁ := fun k₁ k₂ h ↦ by
    have hv := congrArg Subtype.val (hι₁_inj h)
    simp only [mirrorRimMk, mirrorDomMk, sheetMk_inr, Sum.inr.injEq, Prod.mk.injEq] at hv
    exact Fin.ext (segDart_injective h3 hL hdist hv.2).2
  have hp₂_inj : Function.Injective p₂ := fun k₁ k₂ h ↦ by
    have hv := congrArg Subtype.val (hι₂_inj h)
    simp only [mirrorRimMk, mirrorDomMk, sheetMk_inr, Sum.inr.injEq, Prod.mk.injEq] at hv
    exact Fin.ext (segDart_injective h3 hL hdist hv.2).2
  have hseg_adj : ∀ (i k : Fin (m + 1)),
      (bufGraph G R).Adj (.inr (segDart (segs.get j₀) i)) (.inr (segDart (segs.get j₀) k)) ↔
        i.1 + 1 = k.1 ∨ k.1 + 1 = i.1 := fun i k ↦ by
    rw [bufGraph_adj_inr_inr]
    constructor
    · rintro (h | h)
      · left
        have hz : ((i.1 : ℤ) + 1) = (k.1 : ℤ) := infFacePerm_zpow_injective h3 hL (segs.get j₀).1
          (by dsimp only; rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact h)
        omega
      · right
        have hz : ((k.1 : ℤ) + 1) = (i.1 : ℤ) := infFacePerm_zpow_injective h3 hL (segs.get j₀).1
          (by dsimp only; rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact h)
        omega
    · rintro (h | h)
      · left
        have hi : i.1 < m := by omega
        have hk : k = (⟨i.1, hi⟩ : Fin m).succ := Fin.ext (by simp [h])
        rw [hk]; exact segDart_succ (segs.get j₀) ⟨i.1, hi⟩
      · right
        have hk : k.1 < m := by omega
        have hi : i = (⟨k.1, hk⟩ : Fin m).succ := Fin.ext (by simp [h])
        rw [hi]; exact segDart_succ (segs.get j₀) ⟨k.1, hk⟩
  have hp₁_adj : ∀ i k : Fin (m + 1), M₁.Adj (p₁ i) (p₁ k) ↔ i.1 + 1 = k.1 ∨ k.1 + 1 = i.1 :=
    fun i k ↦ by
      dsimp only [p₁]
      rw [hadj₁]
      dsimp only [mirrorRimMk, mirrorDomMk]
      rw [mirrorGraph_adj_sheetMk, hseg_adj]
  have hp₂_adj : ∀ i k : Fin (m + 1), M₂.Adj (p₂ i) (p₂ k) ↔ i.1 + 1 = k.1 ∨ k.1 + 1 = i.1 :=
    fun i k ↦ by
      dsimp only [p₂]
      rw [hadj₂]
      dsimp only [mirrorRimMk, mirrorDomMk]
      rw [mirrorGraph_adj_sheetMk, hseg_adj]
  have hface₁ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₁.facePerm (gluePathDart₁ hp₁_adj i) = gluePathDart₁ hp₁_adj ⟨i.1 + 1, hi⟩ :=
    fun i hi ↦ (hunglued₁ w_e hwe j₀ hwo_not_T₁).1 hwe_even i hi _ _
  have hface₂ : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      R₂.facePerm (gluePathDart₂ hp₂_adj ⟨i.1 + 1, hi⟩) = gluePathDart₂ hp₂_adj i :=
    fun i hi ↦ (hunglued₂ w_o hwo j₀ hstep_wo_not_T₂).2.1 hwo_odd i hi _ _
  let Ug := GlueV U₁ p₂
  have _ : Finite {u : U₂ // u ∉ Set.range p₂} := Subtype.finite
  have _ : Finite Ug := inferInstance
  let Mg := glueGraph M₁ M₂ p₁ p₂
  let Rg := glueRot R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
  have hPg : IsPlanarMap Rg :=
    glueRot_isPlanarMap hP₁ hP₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂
  -- Characterize the intersection `MirrorDom T₁ B segs ∩ MirrorDom T₂ B segs`.
  have hinter : ∀ x : MirrorV G R,
      x ∈ MirrorDom T₁ B segs → x ∈ MirrorDom T₂ B segs →
      ∃ k : Fin (m + 1), x = (mirrorRimMk (B := B) hwe j₀ k).1 := by
    intro x hx₁ hx₂
    rcases x with ⟨w, v⟩ | ⟨w_ev, d⟩
    · exact (Finset.disjoint_left.mp hdisj (mem_mirrorDom_inl.mp hx₁).1
        (mem_mirrorDom_inl.mp hx₂).1).elim
    · obtain ⟨hw₁, j, k, rfl⟩ := mem_mirrorDom_inr.mp hx₁
      obtain ⟨hw₂, _⟩ := mem_mirrorDom_inr.mp hx₂
      have hf : (⟦segDart (segs.get j) k⟧ : InfFace G R) = segFace segs j :=
        segFace_segDart segs j k
      rw [hf] at hw₁ hw₂
      rcases hw₁ with h1 | h1 <;> rcases hw₂ with h2 | h2
      · exact (Finset.disjoint_left.mp hdisj h1 h2).elim
      · obtain ⟨rfl, _, rfl⟩ := (hsep w_ev.1 h1 _ h2 j).mp rfl
        refine ⟨k, ?_⟩
        simp only [mirrorRimMk, mirrorDomMk, sheetMk_inr,
          Subtype.ext (evenWord_of_even w_ev.2 _)]
      · have hstep : stepLeft (segFace segs j) (stepLeft (segFace segs j) w_ev.1) = w_ev.1 :=
          stepLeft_involutive _ _
        obtain ⟨h1_eq, h2_eq, rfl⟩ := (hsep _ h1 w_ev.1 h2 j).mp hstep
        have hwe_odd : ¬ Even w_e.1.length := by
          rw [← h1_eq]; exact (even_stepLeft_iff _ _).not.mpr (not_not.mpr w_ev.2)
        exact (hwe_odd hwe_even).elim
      · exact (Finset.disjoint_left.mp hdisj h1 h2).elim
  have hrim_eq : ∀ k : Fin (m + 1),
      (mirrorRimMk (B := B) hwo j₀ k).1 = (mirrorRimMk (B := B) hwe j₀ k).1 := fun k ↦ by
    change sheetMk G R (stepLeft (segFace segs j₀) w_e) (.inr (segDart (segs.get j₀) k)) =
      sheetMk G R w_e (.inr (segDart (segs.get j₀) k))
    rw [← segFace_segDart segs j₀ k, sheetMk_inr_stepLeft]
  -- Membership split on `MirrorDom (T₁ ∪ T₂) B segs`.
  have hunion_mem : ∀ x : MirrorDom (T₁ ∪ T₂) B segs,
      x.1 ∈ MirrorDom T₁ B segs ∨ x.1 ∈ MirrorDom T₂ B segs := by
    rintro ⟨x, w, hw, a, ha, rfl⟩
    rcases Finset.mem_union.mp hw with hw₁ | hw₂
    · exact Or.inl ⟨w, hw₁, a, ha, rfl⟩
    · exact Or.inr ⟨w, hw₂, a, ha, rfl⟩
  -- Define `ιg : MirrorDom (T₁ ∪ T₂) B segs → Ug` agreeing with `glueInl ∘ ι₁` and `glueInr ∘ ι₂`.
  let ιg : MirrorDom (T₁ ∪ T₂) B segs → Ug := fun x ↦
    if hx₁ : x.1 ∈ MirrorDom T₁ B segs then
      glueInl p₂ (ι₁ ⟨x.1, hx₁⟩)
    else
      glueInr p₁ p₂ (ι₂ ⟨x.1, (hunion_mem x).resolve_left hx₁⟩)
  have hιg_inl : ∀ {y : MirrorDom (T₁ ∪ T₂) B segs} (x : MirrorDom T₁ B segs),
      y.1 = x.1 → ιg y = glueInl p₂ (ι₁ x) := by
    intro y x hy
    have hy₁ : y.1 ∈ MirrorDom T₁ B segs := hy ▸ x.2
    simp only [ιg, hy₁, ↓reduceDIte]
    exact congrArg (fun z ↦ glueInl p₂ (ι₁ z)) (Subtype.ext hy)
  have hιg_inr : ∀ {y : MirrorDom (T₁ ∪ T₂) B segs} (x : MirrorDom T₂ B segs),
      y.1 = x.1 → ιg y = glueInr p₁ p₂ (ι₂ x) := by
    intro y x hy
    by_cases hy₁ : y.1 ∈ MirrorDom T₁ B segs
    · simp only [ιg, hy₁, ↓reduceDIte]
      obtain ⟨k, hk⟩ := hinter y.1 hy₁ (hy ▸ x.2)
      have hx1_eq : (⟨y.1, hy₁⟩ : MirrorDom T₁ B segs) = mirrorRimMk hwe j₀ k := Subtype.ext hk
      have hx2_eq : x = mirrorRimMk hwo j₀ k :=
        Subtype.ext (hy.symm.trans (hk.trans (hrim_eq k).symm))
      rw [hx1_eq, hx2_eq]
      exact (glueInr_path p₁ hp₂_inj k).symm
    · simp only [ιg, hy₁, ↓reduceDIte]
      exact congrArg (fun z ↦ glueInr p₁ p₂ (ι₂ z)) (Subtype.ext hy)
  -- Helper: vertices of `T₁` outside `MirrorDom T₂` map outside `Set.range p₁`, and vice versa.
  have hnot_range_p₁ : ∀ x : MirrorDom T₁ B segs,
      x.1 ∉ MirrorDom T₂ B segs → ι₁ x ∉ Set.range p₁ := by
    rintro x hx₂ ⟨k, hk⟩
    have hx_eq : x = mirrorRimMk hwe j₀ k := hι₁_inj hk.symm
    exact hx₂ (by rw [hx_eq, ← hrim_eq k]; exact (mirrorRimMk hwo j₀ k).2)
  have hnot_range_p₂ : ∀ x : MirrorDom T₂ B segs,
      x.1 ∉ MirrorDom T₁ B segs → ι₂ x ∉ Set.range p₂ := by
    rintro x hx₁ ⟨k, hk⟩
    have hx_eq : x = mirrorRimMk hwo j₀ k := hι₂_inj hk.symm
    exact hx₁ (by rw [hx_eq, hrim_eq k]; exact (mirrorRimMk hwe j₀ k).2)
  -- Injectivity of `ιg`.
  have hιg_inj : Function.Injective ιg := by
    intro x y h
    by_cases hx₁ : x.1 ∈ MirrorDom T₁ B segs <;> by_cases hy₁ : y.1 ∈ MirrorDom T₁ B segs
    · simp only [ιg, hx₁, hy₁, ↓reduceDIte] at h
      exact Subtype.ext (congrArg (fun z : MirrorDom T₁ B segs ↦ z.1)
        (hι₁_inj (glueInl_injective p₂ h)))
    · simp only [ιg, hx₁, hy₁, ↓reduceDIte] at h
      obtain ⟨k, hk₁, hk₂⟩ := (glueInl_eq_glueInr_iff hp₂_inj _ _).mp h
      have hy_eq : (⟨y.1, (hunion_mem y).resolve_left hy₁⟩ : MirrorDom T₂ B segs) =
          mirrorRimMk hwo j₀ k := hι₂_inj hk₂.symm
      exact (hy₁ (by
        have := congrArg Subtype.val hy_eq
        rw [this, hrim_eq k]; exact (mirrorRimMk hwe j₀ k).2)).elim
    · simp only [ιg, hx₁, hy₁, ↓reduceDIte] at h
      obtain ⟨k, hk₁, hk₂⟩ := (glueInl_eq_glueInr_iff hp₂_inj _ _).mp h.symm
      have hx_eq : (⟨x.1, (hunion_mem x).resolve_left hx₁⟩ : MirrorDom T₂ B segs) =
          mirrorRimMk hwo j₀ k := hι₂_inj hk₂.symm
      exact (hx₁ (by
        have := congrArg Subtype.val hx_eq
        rw [this, hrim_eq k]; exact (mirrorRimMk hwe j₀ k).2)).elim
    · simp only [ιg, hx₁, hy₁, ↓reduceDIte] at h
      exact Subtype.ext (congrArg (fun z : MirrorDom T₂ B segs ↦ z.1)
        (hι₂_inj (glueInr_injective hp₁_inj h)))
  -- Cross-adjacency helper between `T₁` and `T₂ \ T₁`.
  have hcross : ∀ (x : MirrorDom T₁ B segs) (y : MirrorDom T₂ B segs),
      y.1 ∉ MirrorDom T₁ B segs →
      ((mirrorGraph G R).Adj x.1 y.1 ↔
        ∃ k : Fin (m + 1), p₁ k = ι₁ x ∧ M₂.Adj (p₂ k) (ι₂ y)) := by
    intro x y hy₁
    constructor
    · intro hxy
      rcases hx_case : x.1 with ⟨wx, u⟩ | ⟨w_ex, dx⟩ <;>
        rcases hy_case : y.1 with ⟨wy, v⟩ | ⟨w_ey, dy⟩
      · rw [hx_case, hy_case] at hxy
        exact (Finset.disjoint_left.mp hdisj (mem_mirrorDom_inl.mp (hx_case ▸ x.2)).1
          (hxy.1 ▸ (mem_mirrorDom_inl.mp (hy_case ▸ y.2)).1)).elim
      · rw [hx_case, hy_case] at hxy
        have hwx : wx ∈ T₁ := (mem_mirrorDom_inl.mp (hx_case ▸ x.2)).1
        have hdy : dy ∈ RimSet segs := (mem_mirrorDom_inr.mp (hy_case ▸ y.2)).2
        have : y.1 ∈ MirrorDom T₁ B segs := by
          rw [hy_case]
          exact ⟨wx, hwx, .inr dy, hdy, by
            simp only [sheetMk_inr, evenWord_eq_of_eq_or_stepLeft hxy.1]⟩
        exact (hy₁ this).elim
      · rw [hx_case, hy_case] at hxy
        have hwy : wy ∈ T₂ := (mem_mirrorDom_inl.mp (hy_case ▸ y.2)).1
        have hdx : dx ∈ RimSet segs := (mem_mirrorDom_inr.mp (hx_case ▸ x.2)).2
        have hx₂ : x.1 ∈ MirrorDom T₂ B segs := by
          rw [hx_case]
          exact ⟨wy, hwy, .inr dx, hdx, by
            simp only [sheetMk_inr, evenWord_eq_of_eq_or_stepLeft hxy.1]⟩
        obtain ⟨k, hk⟩ := hinter x.1 x.2 hx₂
        refine ⟨k, congrArg ι₁ (Subtype.ext hk.symm), ?_⟩
        rw [hadj₂, hrim_eq k, ← hk, hx_case, hy_case]; exact hxy
      · rw [hx_case, hy_case] at hxy
        obtain ⟨hw_eq, hd_adj⟩ := hxy
        have hface_eq : (⟦dx⟧ : InfFace G R) = ⟦dy⟧ := by
          rcases hd_adj with h | h
          · rw [← h, infFace_mk_infFacePerm]
          · rw [← h, infFace_mk_infFacePerm]
        have hwx := (mem_mirrorDom_inr.mp (hx_case ▸ x.2)).1
        have hdy : dy ∈ RimSet segs := (mem_mirrorDom_inr.mp (hy_case ▸ y.2)).2
        have : y.1 ∈ MirrorDom T₁ B segs := by
          rw [hy_case, mem_mirrorDom_inr]
          exact ⟨by rw [← hw_eq, ← hface_eq]; exact hwx, hdy⟩
        exact (hy₁ this).elim
    · rintro ⟨k, hk, hadj2⟩
      have hx_eq : x = mirrorRimMk hwe j₀ k := hι₁_inj hk.symm
      rw [hadj₂] at hadj2
      rw [hx_eq, ← hrim_eq k]; exact hadj2
  -- Exact adjacency on `MirrorDom (T₁ ∪ T₂) B segs`.
  have hadjg : ∀ x y : MirrorDom (T₁ ∪ T₂) B segs,
      Mg.Adj (ιg x) (ιg y) ↔ (mirrorGraph G R).Adj x.1 y.1 := by
    intro x y
    by_cases hx₁ : x.1 ∈ MirrorDom T₁ B segs <;> by_cases hy₁ : y.1 ∈ MirrorDom T₁ B segs
    · simp only [ιg, hx₁, hy₁, ↓reduceDIte]
      exact (hadj₁ ⟨x.1, hx₁⟩ ⟨y.1, hy₁⟩)
    · let y₂ : MirrorDom T₂ B segs := ⟨y.1, (hunion_mem y).resolve_left hy₁⟩
      have hy₂_not : ι₂ y₂ ∉ Set.range p₂ := hnot_range_p₂ y₂ hy₁
      simp only [ιg, hx₁, hy₁, ↓reduceDIte]
      change Mg.Adj (Sum.inl (ι₁ ⟨x.1, hx₁⟩)) (glueInr p₁ p₂ (ι₂ y₂)) ↔ _
      rw [glueInr_of_notMem p₁ p₂ hy₂_not]
      exact (hcross ⟨x.1, hx₁⟩ y₂ hy₁).symm
    · let x₂ : MirrorDom T₂ B segs := ⟨x.1, (hunion_mem x).resolve_left hx₁⟩
      have hx₂_not : ι₂ x₂ ∉ Set.range p₂ := hnot_range_p₂ x₂ hx₁
      simp only [ιg, hx₁, hy₁, ↓reduceDIte]
      change Mg.Adj (glueInr p₁ p₂ (ι₂ x₂)) (Sum.inl (ι₁ ⟨y.1, hy₁⟩)) ↔ _
      rw [glueInr_of_notMem p₁ p₂ hx₂_not]
      constructor
      · rintro ⟨k, hk, hM⟩
        exact ((hcross ⟨y.1, hy₁⟩ x₂ hx₁).mpr ⟨k, hk, hM.symm⟩).symm
      · intro hxy
        obtain ⟨k, hk, hM⟩ := (hcross ⟨y.1, hy₁⟩ x₂ hx₁).mp hxy.symm
        exact ⟨k, hk, hM.symm⟩
    · let x₂ : MirrorDom T₂ B segs := ⟨x.1, (hunion_mem x).resolve_left hx₁⟩
      let y₂ : MirrorDom T₂ B segs := ⟨y.1, (hunion_mem y).resolve_left hy₁⟩
      simp only [ιg, hx₁, hy₁, ↓reduceDIte]
      rw [glueGraph_adj_glueInr_iff hp₁_inj hp₂_inj hp₁_adj hp₂_adj, hadj₂]
  -- Disjointness helpers for non-glued rims of `T₁` and `T₂`.
  have hrim_not_T₂ : ∀ {w : RedWord (InfFace G R)} (hw : w ∈ T₁) (j : Fin segs.length),
      (w ≠ w_e ∨ j ≠ j₀) → ∀ k : Fin ((segs.get j).2 + 1),
      (mirrorRimMk (B := B) hw j k).1 ∉ MirrorDom T₂ B segs := by
    intro w hw j hne k hmem
    obtain ⟨k', hk'⟩ := hinter _ (mirrorRimMk hw j k).2 hmem
    simp only [mirrorRimMk, mirrorDomMk, sheetMk_inr, Sum.inr.injEq, Prod.mk.injEq] at hk'
    have hj : j = j₀ := (segDart_injective h3 hL hdist hk'.2).1
    subst hj
    have hweq : w ≠ w_e := hne.resolve_right (not_not.mpr rfl)
    have hev : evenWord w (segFace segs j) = evenWord w_e (segFace segs j) :=
      calc evenWord w (segFace segs j)
          = evenWord w ⟦segDart (segs.get j) k⟧ := by rw [segFace_segDart segs j k]
        _ = evenWord w_e ⟦segDart (segs.get j) k'⟧ := hk'.1
        _ = evenWord w_e (segFace segs j) := by rw [segFace_segDart segs j k']
    rcases eq_evenWord_or_stepLeft w (segFace segs j) with h1 | h1
    · rw [hev, evenWord_of_even hwe_even] at h1; exact hweq h1
    · rw [hev, evenWord_of_even hwe_even] at h1
      have hmem1 : stepLeft (segFace segs j) w_e ∈ T₁ := h1 ▸ hw
      exact hwo_not_T₁ hmem1
  have hrim_not_T₁ : ∀ {w : RedWord (InfFace G R)} (hw : w ∈ T₂) (j : Fin segs.length),
      (w ≠ w_o ∨ j ≠ j₀) → ∀ k : Fin ((segs.get j).2 + 1),
      (mirrorRimMk (B := B) hw j k).1 ∉ MirrorDom T₁ B segs := by
    intro w hw j hne k hmem
    obtain ⟨k', hk'⟩ := hinter _ hmem (mirrorRimMk hw j k).2
    simp only [mirrorRimMk, mirrorDomMk, sheetMk_inr, Sum.inr.injEq, Prod.mk.injEq] at hk'
    have hj : j = j₀ := (segDart_injective h3 hL hdist hk'.2).1
    subst hj
    have hwoq : w ≠ w_o := hne.resolve_right (not_not.mpr rfl)
    have hev : evenWord w (segFace segs j) = evenWord w_e (segFace segs j) :=
      calc evenWord w (segFace segs j)
          = evenWord w ⟦segDart (segs.get j) k⟧ := by rw [segFace_segDart segs j k]
        _ = evenWord w_e ⟦segDart (segs.get j) k'⟧ := hk'.1
        _ = evenWord w_e (segFace segs j) := by rw [segFace_segDart segs j k']
    rcases eq_evenWord_or_stepLeft w (segFace segs j) with h1 | h1
    · rw [hev, evenWord_of_even hwe_even] at h1
      exact hwe_not_T₂ (h1 ▸ hw)
    · rw [hev, evenWord_of_even hwe_even] at h1; exact hwoq h1
  -- Reusable transport of full-neighborhood + rotation from `T₁` (outside `range p₁`).
  have htrans₁ : ∀ (x : MirrorDom T₁ B segs) (xg : MirrorDom (T₁ ∪ T₂) B segs), xg.1 = x.1 →
      x.1 ∉ MirrorDom T₂ B segs →
      (∀ u : U₁, M₁.Adj (ι₁ x) u → ∃ y : MirrorDom T₁ B segs, u = ι₁ y) →
      (∀ u : Ug, Mg.Adj (ιg xg) u → ∃ y : MirrorDom T₁ B segs, u = glueInl p₂ (ι₁ y)) ∧
      ∀ (y : MirrorDom (T₁ ∪ T₂) B segs) (ha : Mg.Adj (ιg xg) (ιg y)),
        ∃ (y₁ : MirrorDom T₁ B segs) (hy : y₁.1 = y.1) (ha₁ : M₁.Adj (ι₁ x) (ι₁ y₁)),
          Rg.rot ⟨(ιg xg, ιg y), ha⟩ = glueDartInl M₂ p₁ p₂ (R₁.rot ⟨(ι₁ x, ι₁ y₁), ha₁⟩) := by
    intro x xg hxeq hx₂ hfull₁
    have hnot1 : ι₁ x ∉ Set.range p₁ := hnot_range_p₁ x hx₂
    have hxg : ιg xg = .inl (ι₁ x) := hιg_inl x hxeq
    refine ⟨fun u hu ↦ ?_, fun y ha ↦ ?_⟩
    · obtain ⟨u₁, rfl, hM₁⟩ := glueGraph_adj_inl_of_notMem hnot1 (hxg ▸ hu)
      obtain ⟨y₁, rfl⟩ := hfull₁ u₁ hM₁
      exact ⟨y₁, rfl⟩
    · obtain ⟨u₁, hu₁, hM₁⟩ := glueGraph_adj_inl_of_notMem hnot1 (hxg ▸ ha)
      obtain ⟨y₁, rfl⟩ := hfull₁ u₁ hM₁
      let y₁g : MirrorDom (T₁ ∪ T₂) B segs :=
        ⟨y₁.1, let ⟨w, hw, a, ha, h⟩ := y₁.2; ⟨w, Finset.mem_union_left T₂ hw, a, ha, h⟩⟩
      have hy_eq : y = y₁g := hιg_inj (hu₁.trans (hιg_inl y₁ rfl).symm)
      refine ⟨y₁, (congrArg Subtype.val hy_eq).symm, hM₁, ?_⟩
      have hd_eq : (⟨(ιg xg, ιg y), ha⟩ : Mg.Dart) =
          glueDartInl M₂ p₁ p₂ ⟨(ι₁ x, ι₁ y₁), hM₁⟩ := Dart.ext _ _ (Prod.ext hxg hu₁)
      rw [hd_eq]
      exact glueRot_rot_inl_of_notMem R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ hnot1
  -- Reusable transport of full-neighborhood + rotation from `T₂` (outside `range p₂`).
  have htrans₂ : ∀ (x : MirrorDom T₂ B segs) (xg : MirrorDom (T₁ ∪ T₂) B segs), xg.1 = x.1 →
      x.1 ∉ MirrorDom T₁ B segs →
      (∀ u : U₂, M₂.Adj (ι₂ x) u → ∃ y : MirrorDom T₂ B segs, u = ι₂ y) →
      (∀ u : Ug, Mg.Adj (ιg xg) u → ∃ y : MirrorDom T₂ B segs, u = glueInr p₁ p₂ (ι₂ y)) ∧
      ∀ (y : MirrorDom (T₁ ∪ T₂) B segs) (ha : Mg.Adj (ιg xg) (ιg y)),
        ∃ (y₂ : MirrorDom T₂ B segs) (hy : y₂.1 = y.1) (ha₂ : M₂.Adj (ι₂ x) (ι₂ y₂)),
          Rg.rot ⟨(ιg xg, ιg y), ha⟩ =
            glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj (R₂.rot ⟨(ι₂ x, ι₂ y₂), ha₂⟩) := by
    intro x xg hxeq hx₁ hfull₂
    have hnot2 : ι₂ x ∉ Set.range p₂ := hnot_range_p₂ x hx₁
    have hxg : ιg xg = glueInr p₁ p₂ (ι₂ x) := hιg_inr x hxeq
    refine ⟨fun u hu ↦ ?_, fun y ha ↦ ?_⟩
    · obtain ⟨u₂, rfl, hM₂⟩ := glueGraph_adj_inr_of_notMem hp₂_inj hnot2 (hxg ▸ hu)
      obtain ⟨y₂, rfl⟩ := hfull₂ u₂ hM₂
      exact ⟨y₂, rfl⟩
    · obtain ⟨u₂, hu₂, hM₂⟩ := glueGraph_adj_inr_of_notMem hp₂_inj hnot2 (hxg ▸ ha)
      obtain ⟨y₂, rfl⟩ := hfull₂ u₂ hM₂
      let y₂g : MirrorDom (T₁ ∪ T₂) B segs :=
        ⟨y₂.1, let ⟨w, hw, a, ha, h⟩ := y₂.2; ⟨w, Finset.mem_union_right T₁ hw, a, ha, h⟩⟩
      have hy_eq : y = y₂g := hιg_inj (hu₂.trans (hιg_inr y₂ rfl).symm)
      refine ⟨y₂, (congrArg Subtype.val hy_eq).symm, hM₂, ?_⟩
      have hd_eq : (⟨(ιg xg, ιg y), ha⟩ : Mg.Dart) =
          glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj ⟨(ι₂ x, ι₂ y₂), hM₂⟩ :=
        Dart.ext _ _ (Prod.ext hxg hu₂)
      rw [hd_eq]
      exact glueRot_rot_inr_of_notMem R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁ hface₂ hnot2
  -- Assemble the 6 conditions of `IsMirrorPatch (T₁ ∪ T₂) B segs S_V Mg Rg ιg`.
  refine ⟨Ug, inferInstance, Mg, Rg, ιg, hPg, hιg_inj, hadjg, ?_, ?_, ?_⟩
  · -- Condition 4: Unglued rim boundaries in `T₁ ∪ T₂`.
    intro w hw j hnot_union
    rcases Finset.mem_union.mp hw with hw₁ | hw₂
    · have hnot₁ : stepLeft (segFace segs j) w ∉ T₁ :=
        fun h ↦ hnot_union (Finset.mem_union_left T₂ h)
      have hne : w ≠ w_e ∨ j ≠ j₀ := by
        by_contra hc; push Not at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact hnot_union (Finset.mem_union_right T₁ hwo)
      obtain ⟨hf_ev, hf_od, hint⟩ := hunglued₁ w hw₁ j hnot₁
      refine ⟨fun he i hi h1 h2 ↦ ?_, fun ho i hi h1 h2 ↦ ?_, fun k hk0 hkm ↦ ?_⟩
      · have hnot_snd : ι₁ (mirrorRimMk hw₁ j i.succ) ∉ Set.range p₁ :=
          hnot_range_p₁ _ (hrim_not_T₂ hw₁ j hne i.succ)
        have heq0 : ιg (mirrorRimMk hw j i.castSucc) =
            .inl (ι₁ (mirrorRimMk hw₁ j i.castSucc)) := hιg_inl _ rfl
        have heq1 : ιg (mirrorRimMk hw j i.succ) =
            .inl (ι₁ (mirrorRimMk hw₁ j i.succ)) := hιg_inl _ rfl
        have heq2 : ιg (mirrorRimMk hw j ⟨i.1 + 2, by omega⟩) =
            .inl (ι₁ (mirrorRimMk hw₁ j ⟨i.1 + 2, by omega⟩)) := hιg_inl _ rfl
        have h1' : M₁.Adj (ι₁ (mirrorRimMk hw₁ j i.castSucc)) (ι₁ (mirrorRimMk hw₁ j i.succ)) := by
          rw [heq0, heq1] at h1; exact h1
        have h2' : M₁.Adj (ι₁ (mirrorRimMk hw₁ j i.succ))
            (ι₁ (mirrorRimMk hw₁ j ⟨i.1 + 2, by omega⟩)) := by
          rw [heq1, heq2] at h2; exact h2
        have hd1 : (⟨(ιg _, ιg _), h1⟩ : Mg.Dart) = glueDartInl M₂ p₁ p₂ ⟨(_, _), h1'⟩ :=
          Dart.ext _ _ (Prod.ext heq0 heq1)
        have hd2 : (⟨(ιg _, ιg _), h2⟩ : Mg.Dart) = glueDartInl M₂ p₁ p₂ ⟨(_, _), h2'⟩ :=
          Dart.ext _ _ (Prod.ext heq1 heq2)
        rw [hd1, hd2, glueRot_facePerm_inl_of_snd_notMem R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj
          hface₁ hface₂ hnot_snd, hf_ev he i hi h1' h2']
      · have hnot_snd : ι₁ (mirrorRimMk hw₁ j i.succ) ∉ Set.range p₁ :=
          hnot_range_p₁ _ (hrim_not_T₂ hw₁ j hne i.succ)
        have heq0 : ιg (mirrorRimMk hw j i.castSucc) =
            .inl (ι₁ (mirrorRimMk hw₁ j i.castSucc)) := hιg_inl _ rfl
        have heq1 : ιg (mirrorRimMk hw j i.succ) =
            .inl (ι₁ (mirrorRimMk hw₁ j i.succ)) := hιg_inl _ rfl
        have heq2 : ιg (mirrorRimMk hw j ⟨i.1 + 2, by omega⟩) =
            .inl (ι₁ (mirrorRimMk hw₁ j ⟨i.1 + 2, by omega⟩)) := hιg_inl _ rfl
        have h1' : M₁.Adj (ι₁ (mirrorRimMk hw₁ j ⟨i.1 + 2, by omega⟩))
            (ι₁ (mirrorRimMk hw₁ j i.succ)) := by rw [heq2, heq1] at h1; exact h1
        have h2' : M₁.Adj (ι₁ (mirrorRimMk hw₁ j i.succ))
            (ι₁ (mirrorRimMk hw₁ j i.castSucc)) := by rw [heq1, heq0] at h2; exact h2
        have hd1 : (⟨(ιg _, ιg _), h1⟩ : Mg.Dart) = glueDartInl M₂ p₁ p₂ ⟨(_, _), h1'⟩ :=
          Dart.ext _ _ (Prod.ext heq2 heq1)
        have hd2 : (⟨(ιg _, ιg _), h2⟩ : Mg.Dart) = glueDartInl M₂ p₁ p₂ ⟨(_, _), h2'⟩ :=
          Dart.ext _ _ (Prod.ext heq1 heq0)
        rw [hd1, hd2, glueRot_facePerm_inl_of_snd_notMem R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj
          hface₁ hface₂ hnot_snd, hf_od ho i hi h1' h2']
      · obtain ⟨hfull, hrot⟩ := hint k hk0 hkm
        have hnot1 : ι₁ (mirrorRimMk hw₁ j k) ∉ Set.range p₁ :=
          hnot_range_p₁ _ (hrim_not_T₂ hw₁ j hne k)
        have hx_eq : ιg (mirrorRimMk hw j k) = .inl (ι₁ (mirrorRimMk hw₁ j k)) := hιg_inl _ rfl
        refine ⟨fun u hu ↦ ?_, fun d hdfst a hdsnd ha ↦ ?_⟩
        · obtain ⟨u₁, rfl, hM₁⟩ := glueGraph_adj_inl_of_notMem hnot1 (hx_eq ▸ hu)
          obtain ⟨a, rfl⟩ := hfull u₁ hM₁
          exact ⟨a, (hιg_inl (mirrorDomMk hw₁ a) rfl).symm⟩
        · have ha_eq : ιg (mirrorDomMk hw a) = .inl (ι₁ (mirrorDomMk hw₁ a)) := hιg_inl _ rfl
          have ha₁ : M₁.Adj (ι₁ (mirrorRimMk hw₁ j k)) (ι₁ (mirrorDomMk hw₁ a)) := by
            rw [hx_eq, ha_eq] at ha; exact ha
          have hd_eq : (⟨(ιg _, ιg _), ha⟩ : Mg.Dart) = glueDartInl M₂ p₁ p₂ ⟨(_, _), ha₁⟩ :=
            Dart.ext _ _ (Prod.ext hx_eq ha_eq)
          rw [hd_eq, glueRot_rot_inl_of_notMem R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁
            hface₂ hnot1]
          obtain ⟨r, hrM, hrB⟩ := hrot d hdfst a hdsnd ha₁
          exact ⟨r, by change Sum.inl _ = _; rw [hrM]; exact (hιg_inl _ rfl).symm, hrB⟩
    · have hnot₂ : stepLeft (segFace segs j) w ∉ T₂ :=
        fun h ↦ hnot_union (Finset.mem_union_right T₁ h)
      have hne : w ≠ w_o ∨ j ≠ j₀ := by
        by_contra hc; push Not at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact hnot_union (Finset.mem_union_left T₂ (hstep_wo.symm ▸ hwe))
      obtain ⟨hf_ev, hf_od, hint⟩ := hunglued₂ w hw₂ j hnot₂
      refine ⟨fun he i hi h1 h2 ↦ ?_, fun ho i hi h1 h2 ↦ ?_, fun k hk0 hkm ↦ ?_⟩
      · have hnot_snd : ι₂ (mirrorRimMk hw₂ j i.succ) ∉ Set.range p₂ :=
          hnot_range_p₂ _ (hrim_not_T₁ hw₂ j hne i.succ)
        have heq0 : ιg (mirrorRimMk hw j i.castSucc) =
            glueInr p₁ p₂ (ι₂ (mirrorRimMk hw₂ j i.castSucc)) := hιg_inr _ rfl
        have heq1 : ιg (mirrorRimMk hw j i.succ) =
            glueInr p₁ p₂ (ι₂ (mirrorRimMk hw₂ j i.succ)) := hιg_inr _ rfl
        have heq2 : ιg (mirrorRimMk hw j ⟨i.1 + 2, by omega⟩) =
            glueInr p₁ p₂ (ι₂ (mirrorRimMk hw₂ j ⟨i.1 + 2, by omega⟩)) := hιg_inr _ rfl
        have h1' : M₂.Adj (ι₂ (mirrorRimMk hw₂ j i.castSucc)) (ι₂ (mirrorRimMk hw₂ j i.succ)) :=
          (glueGraph_adj_glueInr_iff hp₁_inj hp₂_inj hp₁_adj hp₂_adj _ _).mp (heq0 ▸ heq1 ▸ h1)
        have h2' : M₂.Adj (ι₂ (mirrorRimMk hw₂ j i.succ))
            (ι₂ (mirrorRimMk hw₂ j ⟨i.1 + 2, by omega⟩)) :=
          (glueGraph_adj_glueInr_iff hp₁_inj hp₂_inj hp₁_adj hp₂_adj _ _).mp (heq1 ▸ heq2 ▸ h2)
        have hd1 : (⟨(ιg _, ιg _), h1⟩ : Mg.Dart) =
            glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj ⟨(_, _), h1'⟩ :=
          Dart.ext _ _ (Prod.ext heq0 heq1)
        have hd2 : (⟨(ιg _, ιg _), h2⟩ : Mg.Dart) =
            glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj ⟨(_, _), h2'⟩ :=
          Dart.ext _ _ (Prod.ext heq1 heq2)
        rw [hd1, hd2, glueRot_facePerm_inr_of_snd_notMem R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj
          hface₁ hface₂ hnot_snd, hf_ev he i hi h1' h2']
      · have hnot_snd : ι₂ (mirrorRimMk hw₂ j i.succ) ∉ Set.range p₂ :=
          hnot_range_p₂ _ (hrim_not_T₁ hw₂ j hne i.succ)
        have heq0 : ιg (mirrorRimMk hw j i.castSucc) =
            glueInr p₁ p₂ (ι₂ (mirrorRimMk hw₂ j i.castSucc)) := hιg_inr _ rfl
        have heq1 : ιg (mirrorRimMk hw j i.succ) =
            glueInr p₁ p₂ (ι₂ (mirrorRimMk hw₂ j i.succ)) := hιg_inr _ rfl
        have heq2 : ιg (mirrorRimMk hw j ⟨i.1 + 2, by omega⟩) =
            glueInr p₁ p₂ (ι₂ (mirrorRimMk hw₂ j ⟨i.1 + 2, by omega⟩)) := hιg_inr _ rfl
        have h1' : M₂.Adj (ι₂ (mirrorRimMk hw₂ j ⟨i.1 + 2, by omega⟩))
            (ι₂ (mirrorRimMk hw₂ j i.succ)) :=
          (glueGraph_adj_glueInr_iff hp₁_inj hp₂_inj hp₁_adj hp₂_adj _ _).mp (heq2 ▸ heq1 ▸ h1)
        have h2' : M₂.Adj (ι₂ (mirrorRimMk hw₂ j i.succ))
            (ι₂ (mirrorRimMk hw₂ j i.castSucc)) :=
          (glueGraph_adj_glueInr_iff hp₁_inj hp₂_inj hp₁_adj hp₂_adj _ _).mp (heq1 ▸ heq0 ▸ h2)
        have hd1 : (⟨(ιg _, ιg _), h1⟩ : Mg.Dart) =
            glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj ⟨(_, _), h1'⟩ :=
          Dart.ext _ _ (Prod.ext heq2 heq1)
        have hd2 : (⟨(ιg _, ιg _), h2⟩ : Mg.Dart) =
            glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj ⟨(_, _), h2'⟩ :=
          Dart.ext _ _ (Prod.ext heq1 heq0)
        rw [hd1, hd2, glueRot_facePerm_inr_of_snd_notMem R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj
          hface₁ hface₂ hnot_snd, hf_od ho i hi h1' h2']
      · obtain ⟨hfull, hrot⟩ := hint k hk0 hkm
        have hnot2 : ι₂ (mirrorRimMk hw₂ j k) ∉ Set.range p₂ :=
          hnot_range_p₂ _ (hrim_not_T₁ hw₂ j hne k)
        have hx_eq : ιg (mirrorRimMk hw j k) = glueInr p₁ p₂ (ι₂ (mirrorRimMk hw₂ j k)) :=
          hιg_inr _ rfl
        refine ⟨fun u hu ↦ ?_, fun d hdfst a hdsnd ha ↦ ?_⟩
        · obtain ⟨u₂, rfl, hM₂⟩ := glueGraph_adj_inr_of_notMem hp₂_inj hnot2 (hx_eq ▸ hu)
          obtain ⟨a, rfl⟩ := hfull u₂ hM₂
          exact ⟨a, (hιg_inr (mirrorDomMk hw₂ a) rfl).symm⟩
        · have ha_eq : ιg (mirrorDomMk hw a) = glueInr p₁ p₂ (ι₂ (mirrorDomMk hw₂ a)) :=
            hιg_inr _ rfl
          have ha₂ : M₂.Adj (ι₂ (mirrorRimMk hw₂ j k)) (ι₂ (mirrorDomMk hw₂ a)) :=
            (glueGraph_adj_glueInr_iff hp₁_inj hp₂_inj hp₁_adj hp₂_adj _ _).mp (hx_eq ▸ ha_eq ▸ ha)
          have hd_eq : (⟨(ιg _, ιg _), ha⟩ : Mg.Dart) =
              glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj ⟨(_, _), ha₂⟩ :=
            Dart.ext _ _ (Prod.ext hx_eq ha_eq)
          rw [hd_eq, glueRot_rot_inr_of_notMem R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj hface₁
            hface₂ hnot2]
          obtain ⟨r, hrM, hrB⟩ := hrot d hdfst a hdsnd ha₂
          exact ⟨r, by change glueInr p₁ p₂ _ = _; rw [hrM]; exact (hιg_inr _ rfl).symm, hrB⟩
  · -- Condition 5: Interior `S_V`-vertices in `T₁ ∪ T₂`.
    intro w hw v hvS hvB hinf
    rcases Finset.mem_union.mp hw with hw₁ | hw₂
    · have hnot2 : (mirrorDomMk (B := B) (segs := segs) hw₁ ⟨.inl v, hvB⟩).1 ∉
          MirrorDom T₂ B segs := fun h ↦
        Finset.disjoint_left.mp hdisj hw₁ (mem_mirrorDom_inl.mp h).1
      obtain ⟨hfull₁, hrot₁⟩ := hint_v₁ w hw₁ v hvS hvB hinf
      obtain ⟨hfullg, hrotg⟩ := htrans₁ _ (mirrorDomMk hw ⟨.inl v, hvB⟩) rfl hnot2 hfull₁
      refine ⟨fun u hu ↦ ?_, fun d hdfst y hdsnd ha ↦ ?_⟩
      · obtain ⟨y₁, rfl⟩ := hfullg u hu
        exact ⟨⟨y₁.1, let ⟨w', hw', a, ha, h⟩ := y₁.2;
          ⟨w', Finset.mem_union_left T₂ hw', a, ha, h⟩⟩, (hιg_inl y₁ rfl).symm⟩
      · obtain ⟨y₁, hy₁, ha₁, hrot_eq⟩ := hrotg y ha
        rw [hrot_eq]
        obtain ⟨r₁, hrM, hrR⟩ := hrot₁ d hdfst y₁ (hdsnd.trans hy₁.symm) ha₁
        exact ⟨⟨r₁.1, let ⟨w', hw', a, ha, h⟩ := r₁.2;
          ⟨w', Finset.mem_union_left T₂ hw', a, ha, h⟩⟩,
          by change Sum.inl _ = _; rw [hrM]; exact (hιg_inl r₁ rfl).symm, hrR⟩
    · have hnot1 : (mirrorDomMk (B := B) (segs := segs) hw₂ ⟨.inl v, hvB⟩).1 ∉
          MirrorDom T₁ B segs := fun h ↦
        Finset.disjoint_right.mp hdisj hw₂ (mem_mirrorDom_inl.mp h).1
      obtain ⟨hfull₂, hrot₂⟩ := hint_v₂ w hw₂ v hvS hvB hinf
      obtain ⟨hfullg, hrotg⟩ := htrans₂ _ (mirrorDomMk hw ⟨.inl v, hvB⟩) rfl hnot1 hfull₂
      refine ⟨fun u hu ↦ ?_, fun d hdfst y hdsnd ha ↦ ?_⟩
      · obtain ⟨y₂, rfl⟩ := hfullg u hu
        exact ⟨⟨y₂.1, let ⟨w', hw', a, ha, h⟩ := y₂.2;
          ⟨w', Finset.mem_union_right T₁ hw', a, ha, h⟩⟩, (hιg_inr y₂ rfl).symm⟩
      · obtain ⟨y₂, hy₂, ha₂, hrot_eq⟩ := hrotg y ha
        rw [hrot_eq]
        obtain ⟨r₂, hrM, hrR⟩ := hrot₂ d hdfst y₂ (hdsnd.trans hy₂.symm) ha₂
        exact ⟨⟨r₂.1, let ⟨w', hw', a, ha, h⟩ := r₂.2;
          ⟨w', Finset.mem_union_right T₁ hw', a, ha, h⟩⟩,
          by change glueInr p₁ p₂ _ = _; rw [hrM]; exact (hιg_inr r₂ rfl).symm, hrR⟩
  · -- Condition 6: Glued interior rim vertices in `T₁ ∪ T₂`.
    intro w hw j hstep_union k hk0 hkm
    by_cases hnew : (w = w_e ∨ w = w_o) ∧ j = j₀
    · -- Newly glued rim `(w_e, j₀)` = `(w_o, j₀)`!
      obtain ⟨hw_eo, rfl⟩ := hnew
      have hx_eq_we : mirrorRimMk (B := B) hw j k =
          mirrorRimMk (B := B) (Finset.mem_union_left T₂ hwe) j k := by
        apply Subtype.ext
        rcases hw_eo with rfl | rfl
        · rfl
        · exact hrim_eq k
      -- Reduce to the canonical representative `x := mirrorRimMk (mem_union_left T₂ hwe) j k`.
      let x : MirrorDom (T₁ ∪ T₂) B segs := mirrorRimMk (Finset.mem_union_left T₂ hwe) j k
      have hιx : ιg x = .inl (p₁ k) := hιg_inl (mirrorRimMk hwe j k) rfl
      obtain ⟨hfull_e, hrot_e⟩ := (hunglued₁ w_e hwe j hwo_not_T₁).2.2 k hk0 hkm
      obtain ⟨hfull_o, hrot_o⟩ := (hunglued₂ w_o hwo j hstep_wo_not_T₂).2.2 k hk0 hkm
      have hfull_x : ∀ u : Ug, Mg.Adj (ιg x) u → ∃ y : MirrorDom (T₁ ∪ T₂) B segs, u = ιg y := by
        intro u hu
        rw [hιx] at hu
        rcases u with u₁ | ⟨u₂, hu₂⟩
        · obtain ⟨a, rfl⟩ := hfull_e u₁ hu
          exact ⟨mirrorDomMk (Finset.mem_union_left T₂ hwe) a,
            (hιg_inl (mirrorDomMk hwe a) rfl).symm⟩
        · obtain ⟨i, hi, hM₂⟩ := hu
          have hik : i = k := hp₁_inj hi
          subst hik
          obtain ⟨a, ha_eq⟩ := hfull_o u₂ hM₂
          refine ⟨mirrorDomMk (Finset.mem_union_right T₁ hwo) a, ?_⟩
          rw [hιg_inr (mirrorDomMk hwo a) rfl, ← ha_eq, glueInr_of_notMem p₁ p₂ hu₂]
      -- Verify all 6 darts from `x` via `glueRot_rot_path_interior`.
      have hrot_x : ∀ (d : (mirrorGraph G R).Dart), d.fst = x.1 →
          ∀ (y : MirrorDom (T₁ ∪ T₂) B segs), d.snd = y.1 →
          ∀ (ha : Mg.Adj (ιg x) (ιg y)),
          ∃ r : MirrorDom (T₁ ∪ T₂) B segs,
            (Rg.rot ⟨(ιg x, ιg y), ha⟩).snd = ιg r ∧ ((mirrorRotScheme R).rot d).snd = r.1 := by
        intro d hdfst y hdsnd ha
        let dk : InfDart R := segDart (segs.get j) k
        let i_prev : Fin m := ⟨k.1 - 1, by omega⟩
        let i_next : Fin m := ⟨k.1, hkm⟩
        have hkp : i_prev.succ = k := Fin.ext (by simp [i_prev]; omega)
        have hkn : i_next.castSucc = k := Fin.ext (by simp [i_next])
        have hnext_d : infFacePerm R dk = segDart (segs.get j) i_next.succ := by
          dsimp only [dk]; rw [← hkn]; exact segDart_succ (segs.get j) i_next
        have hprev_d : (infFacePerm R)⁻¹ dk = segDart (segs.get j) i_prev.castSucc := by
          apply (infFacePerm R).injective
          dsimp only [dk]
          rw [Equiv.Perm.inv_def, (infFacePerm R).apply_symm_apply, ← hkp]
          exact (segDart_succ (segs.get j) i_prev).symm
        let w_ev : EvenWord (InfFace G R) := ⟨w_e, hwe_even⟩
        have hev_we : ∀ f : InfFace G R, evenWord w_e f = w_ev := fun f ↦
          Subtype.ext (evenWord_of_even hwe_even f)
        have hface_dk : (⟦dk⟧ : InfFace G R) = segFace segs j := segFace_segDart segs j k
        have hx_val : x.1 = .inr (w_ev, dk) := by
          change sheetMk G R w_e (.inr dk) = _
          simp only [sheetMk_inr, hev_we]
        have hwo_eq : stepLeft ⟦dk⟧ w_ev.1 = w_o := by rw [hface_dk]
        have hcycM := mirrorRotScheme_rot_inr_cycle R w_ev dk
        have hcycE := bufRotScheme_rot_inr_cycle R dk
        have hcycO := bufRotScheme_rev_rot_inr_cycle R dk
        have hgp := glueRot_rot_path_interior R₁ R₂ hm hp₁_inj hp₂_inj hp₁_adj hp₂_adj
          hface₁ hface₂ k hk0 hkm
        -- Helper: compute `R₁.rot` on a dart of `M₁` from `p₁ k` via `hrot_e`.
        have hR1_rot : ∀ (a : BufDom B segs) (hd : (bufGraph G R).Adj (.inr dk) a.1)
            (hM₁ : M₁.Adj (p₁ k) (ι₁ (mirrorDomMk hwe a))),
            ∃ r : BufDom B segs,
              (R₁.rot ⟨(p₁ k, ι₁ (mirrorDomMk hwe a)), hM₁⟩).snd = ι₁ (mirrorDomMk hwe r) ∧
              ((bufRotScheme R).rot ⟨(.inr dk, a.1), hd⟩).snd = r.1 := by
          intro a hd hM₁
          obtain ⟨r, hrM, hrB⟩ := hrot_e ⟨(.inr dk, a.1), hd⟩ rfl a rfl hM₁
          rw [ite_eq_left hwe_even] at hrB
          exact ⟨r, hrM, hrB⟩
        -- Helper: compute `R₂.rot` on a dart of `M₂` from `p₂ k` via `hrot_o`.
        have hR2_rot : ∀ (a : BufDom B segs) (hd : (bufGraph G R).Adj (.inr dk) a.1)
            (hM₂ : M₂.Adj (p₂ k) (ι₂ (mirrorDomMk hwo a))),
            ∃ r : BufDom B segs,
              (R₂.rot ⟨(p₂ k, ι₂ (mirrorDomMk hwo a)), hM₂⟩).snd = ι₂ (mirrorDomMk hwo r) ∧
              ((bufRotScheme R).rev.rot ⟨(.inr dk, a.1), hd⟩).snd = r.1 := by
          intro a hd hM₂
          obtain ⟨r, hrM, hrB⟩ := hrot_o ⟨(.inr dk, a.1), hd⟩ rfl a rfl hM₂
          rw [ite_eq_right hwo_odd] at hrB
          exact ⟨r, hrM, hrB⟩
        -- Enumerate all 6 possibilities for `d` from `x.1 = .inr (w_ev, dk)`.
        rcases d with ⟨⟨dx, dy⟩, hd_adj⟩
        have hdx : dx = .inr (w_ev, dk) := hdfst.trans hx_val
        subst dx
        rcases dy with ⟨wy, uy⟩ | ⟨w_ey, dy'⟩
        · -- Mixed dart `.inr (w_ev, dk) → .inl (wy, uy)`.
          obtain ⟨hwy_eq, huy_eq⟩ := (mirrorGraph_adj_inr_inl G R _ _ _ _).mp hd_adj
          rcases hwy_eq with hwy | hwy
          · subst wy
            rcases huy_eq with huy | huy
            · subst uy -- `e2: dk → (w_e, dk.fst)`, rotates to `e3: dk → prev`.
              let a_fst : BufDom B segs := ⟨.inl dk.1.fst, (hseg_B j k).1⟩
              let a_prev : BufDom B segs :=
                ⟨.inr (segDart (segs.get j) i_prev.castSucc), ⟨j, i_prev.castSucc, rfl⟩⟩
              have hy_eq : y = mirrorDomMk (Finset.mem_union_left T₂ hwe) a_fst :=
                Subtype.ext hdsnd.symm
              have hbadj : (bufGraph G R).Adj (.inr dk) a_fst.1 :=
                (bufGraph_adj_inr_inl G R _ _).mpr (Or.inl rfl)
              have hM₁ : M₁.Adj (p₁ k) (ι₁ (mirrorDomMk hwe a_fst)) :=
                (hadj₁ _ _).mpr ((mirrorGraph_adj_sheetMk G R w_e _ _).mpr hbadj)
              have hne_prev : (⟨(p₁ k, ι₁ (mirrorDomMk hwe a_fst)), hM₁⟩ : M₁.Dart) ≠
                  (gluePathDart₁ hp₁_adj i_prev).symm := fun h ↦ by
                have := congrArg (fun z : MirrorDom T₁ B segs ↦ z.1)
                  (hι₁_inj (congrArg (fun z : M₁.Dart ↦ z.snd) h))
                exact Sum.inl_ne_inr this
              have hd_inl : (⟨(ιg x, ιg y), ha⟩ : Mg.Dart) =
                  glueDartInl M₂ p₁ p₂ ⟨(p₁ k, ι₁ (mirrorDomMk hwe a_fst)), hM₁⟩ :=
                Dart.ext _ _ (Prod.ext hιx (show ιg y = _ from by rw [hy_eq]; exact hιg_inl _ rfl))
              rw [hd_inl, hgp.1 _ rfl hne_prev]
              obtain ⟨r, hrM, hrB⟩ := hR1_rot a_fst hbadj hM₁
              rw [hcycE.2.2.1] at hrB
              have hr_eq : r = a_prev := Subtype.ext (hrB.symm.trans (congrArg Sum.inr hprev_d))
              refine ⟨mirrorDomMk (Finset.mem_union_left T₂ hwe) a_prev, ?_, ?_⟩
              · change Sum.inl _ = _; rw [hrM, hr_eq]; exact (hιg_inl _ rfl).symm
              · rw [hcycM.2.2.1]
                change .inr (w_ev, (infFacePerm R)⁻¹ dk) = sheetMk G R w_e (.inr _)
                simp only [sheetMk_inr, hprev_d, hev_we]
            · subst uy -- `e1: dk → (w_e, dk.snd)`, rotates to `e2: dk → (w_e, dk.fst)`.
              let a_snd : BufDom B segs := ⟨.inl dk.1.snd, (hseg_B j k).2⟩
              let a_fst : BufDom B segs := ⟨.inl dk.1.fst, (hseg_B j k).1⟩
              have hy_eq : y = mirrorDomMk (Finset.mem_union_left T₂ hwe) a_snd :=
                Subtype.ext hdsnd.symm
              have hbadj : (bufGraph G R).Adj (.inr dk) a_snd.1 :=
                (bufGraph_adj_inr_inl G R _ _).mpr (Or.inr rfl)
              have hM₁ : M₁.Adj (p₁ k) (ι₁ (mirrorDomMk hwe a_snd)) :=
                (hadj₁ _ _).mpr ((mirrorGraph_adj_sheetMk G R w_e _ _).mpr hbadj)
              have hne_prev : (⟨(p₁ k, ι₁ (mirrorDomMk hwe a_snd)), hM₁⟩ : M₁.Dart) ≠
                  (gluePathDart₁ hp₁_adj i_prev).symm := fun h ↦ by
                have := congrArg (fun z : MirrorDom T₁ B segs ↦ z.1)
                  (hι₁_inj (congrArg (fun z : M₁.Dart ↦ z.snd) h))
                exact Sum.inl_ne_inr this
              have hd_inl : (⟨(ιg x, ιg y), ha⟩ : Mg.Dart) =
                  glueDartInl M₂ p₁ p₂ ⟨(p₁ k, ι₁ (mirrorDomMk hwe a_snd)), hM₁⟩ :=
                Dart.ext _ _ (Prod.ext hιx (show ιg y = _ from by rw [hy_eq]; exact hιg_inl _ rfl))
              rw [hd_inl, hgp.1 _ rfl hne_prev]
              obtain ⟨r, hrM, hrB⟩ := hR1_rot a_snd hbadj hM₁
              rw [hcycE.2.1] at hrB
              have hr_eq : r = a_fst := Subtype.ext hrB.symm
              refine ⟨mirrorDomMk (Finset.mem_union_left T₂ hwe) a_fst, ?_, ?_⟩
              · change Sum.inl _ = _; rw [hrM, hr_eq]; exact (hιg_inl _ rfl).symm
              · rw [hcycM.2.1]; rfl
          · subst wy -- Odd-sheet side: `wy = stepLeft ⟦dk⟧ w_e = w_o`.
            rcases huy_eq with huy | huy
            · subst uy -- `e4: dk → (w_o, dk.fst)`, rotates to `e5: dk → (w_o, dk.snd)`.
              let a_fst : BufDom B segs := ⟨.inl dk.1.fst, (hseg_B j k).1⟩
              let a_snd : BufDom B segs := ⟨.inl dk.1.snd, (hseg_B j k).2⟩
              have hy_eq : y = mirrorDomMk (Finset.mem_union_right T₁ hwo) a_fst :=
                Subtype.ext (hdsnd.symm.trans (congrArg Sum.inl (Prod.ext hwo_eq rfl)))
              have hbadj : (bufGraph G R).Adj (.inr dk) a_fst.1 :=
                (bufGraph_adj_inr_inl G R _ _).mpr (Or.inl rfl)
              have hM₂ : M₂.Adj (p₂ k) (ι₂ (mirrorDomMk hwo a_fst)) :=
                (hadj₂ _ _).mpr ((mirrorGraph_adj_sheetMk G R w_o _ _).mpr hbadj)
              have hne_next : (⟨(p₂ k, ι₂ (mirrorDomMk hwo a_fst)), hM₂⟩ : M₂.Dart) ≠
                  (gluePathDart₂ hp₂_adj i_next).symm := fun h ↦ by
                have := congrArg (fun z : MirrorDom T₂ B segs ↦ z.1)
                  (hι₂_inj (congrArg (fun z : M₂.Dart ↦ z.snd) h))
                exact Sum.inl_ne_inr this
              have hd_inr : (⟨(ιg x, ιg y), ha⟩ : Mg.Dart) =
                  glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj
                    ⟨(p₂ k, ι₂ (mirrorDomMk hwo a_fst)), hM₂⟩ :=
                Dart.ext _ _ (Prod.ext (hιx.trans (glueInr_path p₁ hp₂_inj k).symm)
                  (show ιg y = _ from by rw [hy_eq]; exact hιg_inr _ rfl))
              rw [hd_inr, hgp.2.2.1 _ rfl hne_next]
              obtain ⟨r, hrM, hrB⟩ := hR2_rot a_fst hbadj hM₂
              rw [hcycO.2.1] at hrB
              have hr_eq : r = a_snd := Subtype.ext hrB.symm
              refine ⟨mirrorDomMk (Finset.mem_union_right T₁ hwo) a_snd, ?_, ?_⟩
              · change glueInr p₁ p₂ _ = _; rw [hrM, hr_eq]; exact (hιg_inr _ rfl).symm
              · rw [hcycM.2.2.2.2.1]
                exact congrArg Sum.inl (Prod.ext hwo_eq rfl)
            · subst uy -- `e5: dk → (w_o, dk.snd)`, rotates to `e0: dk → next`.
              let a_snd : BufDom B segs := ⟨.inl dk.1.snd, (hseg_B j k).2⟩
              let a_next : BufDom B segs :=
                ⟨.inr (segDart (segs.get j) i_next.succ), ⟨j, i_next.succ, rfl⟩⟩
              have hy_eq : y = mirrorDomMk (Finset.mem_union_right T₁ hwo) a_snd :=
                Subtype.ext (hdsnd.symm.trans (congrArg Sum.inl (Prod.ext hwo_eq rfl)))
              have hbadj : (bufGraph G R).Adj (.inr dk) a_snd.1 :=
                (bufGraph_adj_inr_inl G R _ _).mpr (Or.inr rfl)
              have hM₂ : M₂.Adj (p₂ k) (ι₂ (mirrorDomMk hwo a_snd)) :=
                (hadj₂ _ _).mpr ((mirrorGraph_adj_sheetMk G R w_o _ _).mpr hbadj)
              have hne_next : (⟨(p₂ k, ι₂ (mirrorDomMk hwo a_snd)), hM₂⟩ : M₂.Dart) ≠
                  (gluePathDart₂ hp₂_adj i_next).symm := fun h ↦ by
                have := congrArg (fun z : MirrorDom T₂ B segs ↦ z.1)
                  (hι₂_inj (congrArg (fun z : M₂.Dart ↦ z.snd) h))
                exact Sum.inl_ne_inr this
              have hd_inr : (⟨(ιg x, ιg y), ha⟩ : Mg.Dart) =
                  glueDartInr hp₁_inj hp₂_inj hp₁_adj hp₂_adj
                    ⟨(p₂ k, ι₂ (mirrorDomMk hwo a_snd)), hM₂⟩ :=
                Dart.ext _ _ (Prod.ext (hιx.trans (glueInr_path p₁ hp₂_inj k).symm)
                  (show ιg y = _ from by rw [hy_eq]; exact hιg_inr _ rfl))
              rw [hd_inr, hgp.2.2.1 _ rfl hne_next]
              obtain ⟨r, hrM, hrB⟩ := hR2_rot a_snd hbadj hM₂
              rw [hcycO.1] at hrB
              have hr_eq : r = a_next := Subtype.ext (hrB.symm.trans (congrArg Sum.inr hnext_d))
              refine ⟨mirrorDomMk (Finset.mem_union_right T₁ hwo) a_next, ?_, ?_⟩
              · change glueInr p₁ p₂ _ = _; rw [hrM, hr_eq]; exact (hιg_inr _ rfl).symm
              · rw [hcycM.2.2.2.2.2]
                change .inr (w_ev, infFacePerm R dk) = sheetMk G R w_o (.inr _)
                rw [← hnext_d, sheetMk_inr]
                exact congrArg Sum.inr (Prod.ext (by
                  rw [infFace_mk_infFacePerm, hface_dk]
                  exact (hev_we _).symm.trans (evenWord_stepLeft w_e (segFace segs j)).symm) rfl)
        · -- Rim dart `.inr (w_ev, dk) → .inr (w_ey, dy')`.
          obtain ⟨hw_ey, hdy_eq⟩ := (mirrorGraph_adj_inr_inr G R _ _ _ _).mp hd_adj
          subst w_ey
          rcases hdy_eq with hdy | hback
          · subst dy' -- `e0: dk → next`, rotates to `e1: dk → (w_e, dk.snd)`.
            let a_next : BufDom B segs :=
              ⟨.inr (segDart (segs.get j) i_next.succ), ⟨j, i_next.succ, rfl⟩⟩
            let a_snd : BufDom B segs := ⟨.inl dk.1.snd, (hseg_B j k).2⟩
            have hy_eq : y = mirrorDomMk (Finset.mem_union_left T₂ hwe) a_next := by
              apply Subtype.ext; rw [← hdsnd]
              change .inr (w_ev, infFacePerm R dk) = sheetMk G R w_e (.inr _)
              simp only [sheetMk_inr, hnext_d, hev_we]
            have hbadj : (bufGraph G R).Adj (.inr dk) a_next.1 :=
              (bufGraph_adj_inr_inr G R _ _).mpr (Or.inl hnext_d)
            have hM₁ : M₁.Adj (p₁ k) (ι₁ (mirrorDomMk hwe a_next)) :=
              (hadj₁ _ _).mpr ((mirrorGraph_adj_sheetMk G R w_e _ _).mpr hbadj)
            have hne_prev : (⟨(p₁ k, ι₁ (mirrorDomMk hwe a_next)), hM₁⟩ : M₁.Dart) ≠
                (gluePathDart₁ hp₁_adj i_prev).symm := fun h ↦ by
              have hval := congrArg Fin.val (hp₁_inj (congrArg (fun z : M₁.Dart ↦ z.snd) h))
              simp only [Fin.val_succ, Fin.val_castSucc, i_next, i_prev] at hval; omega
            have hd_inl : (⟨(ιg x, ιg y), ha⟩ : Mg.Dart) =
                glueDartInl M₂ p₁ p₂ ⟨(p₁ k, ι₁ (mirrorDomMk hwe a_next)), hM₁⟩ :=
              Dart.ext _ _ (Prod.ext hιx (show ιg y = _ from by rw [hy_eq]; exact hιg_inl _ rfl))
            rw [hd_inl, hgp.1 _ rfl hne_prev]
            obtain ⟨r, hrM, hrB⟩ := hR1_rot a_next hbadj hM₁
            have hde : (⟨(.inr dk, a_next.1), hbadj⟩ : (bufGraph G R).Dart) =
                ⟨(.inr dk, .inr (infFacePerm R dk)),
                  (bufGraph_adj_inr_inr G R _ _).mpr (Or.inl rfl)⟩ :=
              Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr hnext_d.symm))
            rw [hde, hcycE.1] at hrB
            have hr_eq : r = a_snd := Subtype.ext hrB.symm
            refine ⟨mirrorDomMk (Finset.mem_union_left T₂ hwe) a_snd, ?_, ?_⟩
            · change Sum.inl _ = _; rw [hrM, hr_eq]; exact (hιg_inl _ rfl).symm
            · rw [hcycM.1]; rfl
          · -- `e3: dk → prev` = `(gluePathDart₁ i_prev).symm`, rotates via `hgp.2.1` to `e4`!
            have hdy_prev : dy' = (infFacePerm R)⁻¹ dk := by
              rw [← hback, Equiv.Perm.inv_def, (infFacePerm R).symm_apply_apply]
            subst dy'
            let a_prev : BufDom B segs :=
              ⟨.inr (segDart (segs.get j) i_prev.castSucc), ⟨j, i_prev.castSucc, rfl⟩⟩
            let a_fst : BufDom B segs := ⟨.inl dk.1.fst, (hseg_B j k).1⟩
            have hy_eq : y = mirrorDomMk (Finset.mem_union_left T₂ hwe) a_prev := by
              apply Subtype.ext; rw [← hdsnd]
              change .inr (w_ev, (infFacePerm R)⁻¹ dk) = sheetMk G R w_e (.inr _)
              simp only [sheetMk_inr, hprev_d, hev_we]
            have hd_inl : (⟨(ιg x, ιg y), ha⟩ : Mg.Dart) =
                glueDartInl M₂ p₁ p₂ (gluePathDart₁ hp₁_adj i_prev).symm :=
              Dart.ext _ _ (Prod.ext (hιx.trans (congrArg (fun i ↦ Sum.inl (p₁ i)) hkp.symm))
                (show ιg y = _ from by rw [hy_eq]; exact hιg_inl _ rfl))
            rw [hd_inl, hgp.2.1]
            have hbadj : (bufGraph G R).Adj (.inr dk) a_prev.1 :=
              (bufGraph_adj_inr_inr G R _ _).mpr
                (Or.inr (by rw [← hprev_d]; exact (infFacePerm R).apply_symm_apply dk))
            have hM₂ : M₂.Adj (p₂ k) (ι₂ (mirrorDomMk hwo a_prev)) :=
              (hadj₂ _ _).mpr ((mirrorGraph_adj_sheetMk G R w_o _ _).mpr hbadj)
            have hgp2_eq : gluePathDart₂ hp₂_adj i_prev =
                ⟨(p₂ k, ι₂ (mirrorDomMk hwo a_prev)), hM₂⟩ :=
              Dart.ext _ _ (Prod.ext (congrArg p₂ hkp) rfl)
            rw [hgp2_eq]
            obtain ⟨r, hrM, hrB⟩ := hR2_rot a_prev hbadj hM₂
            have hdo : (⟨(.inr dk, a_prev.1), hbadj⟩ : (bufGraph G R).Dart) =
                ⟨(.inr dk, .inr ((infFacePerm R)⁻¹ dk)),
                  (bufGraph_adj_inr_inr G R _ _).mpr
                    (Or.inr ((infFacePerm R).apply_symm_apply dk))⟩ :=
              Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr hprev_d.symm))
            rw [hdo, hcycO.2.2.1] at hrB
            have hr_eq : r = a_fst := Subtype.ext hrB.symm
            refine ⟨mirrorDomMk (Finset.mem_union_right T₁ hwo) a_fst, ?_, ?_⟩
            · change glueInr p₁ p₂ _ = _; rw [hrM, hr_eq]; exact (hιg_inr _ rfl).symm
            · rw [hcycM.2.2.2.1]
              exact congrArg Sum.inl (Prod.ext hwo_eq rfl)
      rw [hx_eq_we]
      exact ⟨hfull_x, hrot_x⟩
    · -- Already-glued rim inside `T₁` or inside `T₂` (disjoint from the gluing path!).
      rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · have hne : w ≠ w_e ∨ j ≠ j₀ := by
          by_contra hc; push Not at hc
          exact hnew ⟨Or.inl hc.1, hc.2⟩
        have hstep₁ : stepLeft (segFace segs j) w ∈ T₁ := by
          rcases Finset.mem_union.mp hstep_union with h1 | h2
          · exact h1
          · obtain ⟨rfl, _, rfl⟩ := (hsep w hw₁ _ h2 j).mp rfl
            exact (hnew ⟨Or.inl rfl, rfl⟩).elim
        obtain ⟨hfull₁, hrot₁⟩ := hint_glued₁ w hw₁ j hstep₁ k hk0 hkm
        obtain ⟨hfullg, hrotg⟩ :=
          htrans₁ _ (mirrorRimMk hw j k) rfl (hrim_not_T₂ hw₁ j hne k) hfull₁
        refine ⟨fun u hu ↦ ?_, fun d hdfst y hdsnd ha ↦ ?_⟩
        · obtain ⟨y₁, rfl⟩ := hfullg u hu
          exact ⟨⟨y₁.1, let ⟨w', hw', a, ha, h⟩ := y₁.2;
            ⟨w', Finset.mem_union_left T₂ hw', a, ha, h⟩⟩, (hιg_inl y₁ rfl).symm⟩
        · obtain ⟨y₁, hy₁, ha₁, hrot_eq⟩ := hrotg y ha
          rw [hrot_eq]
          obtain ⟨r₁, hrM, hrR⟩ := hrot₁ d hdfst y₁ (hdsnd.trans hy₁.symm) ha₁
          exact ⟨⟨r₁.1, let ⟨w', hw', a, ha, h⟩ := r₁.2;
            ⟨w', Finset.mem_union_left T₂ hw', a, ha, h⟩⟩,
            by change Sum.inl _ = _; rw [hrM]; exact (hιg_inl r₁ rfl).symm, hrR⟩
      · have hne : w ≠ w_o ∨ j ≠ j₀ := by
          by_contra hc; push Not at hc
          exact hnew ⟨Or.inr hc.1, hc.2⟩
        have hstep₂ : stepLeft (segFace segs j) w ∈ T₂ := by
          rcases Finset.mem_union.mp hstep_union with h1 | h2
          · have hst := (hsep _ h1 w hw₂ j).mp (stepLeft_involutive _ _)
            exact (hnew ⟨Or.inr hst.2.1, hst.2.2⟩).elim
          · exact h2
        obtain ⟨hfull₂, hrot₂⟩ := hint_glued₂ w hw₂ j hstep₂ k hk0 hkm
        obtain ⟨hfullg, hrotg⟩ :=
          htrans₂ _ (mirrorRimMk hw j k) rfl (hrim_not_T₁ hw₂ j hne k) hfull₂
        refine ⟨fun u hu ↦ ?_, fun d hdfst y hdsnd ha ↦ ?_⟩
        · obtain ⟨y₂, rfl⟩ := hfullg u hu
          exact ⟨⟨y₂.1, let ⟨w', hw', a, ha, h⟩ := y₂.2;
            ⟨w', Finset.mem_union_right T₁ hw', a, ha, h⟩⟩, (hιg_inr y₂ rfl).symm⟩
        · obtain ⟨y₂, hy₂, ha₂, hrot_eq⟩ := hrotg y ha
          rw [hrot_eq]
          obtain ⟨r₂, hrM, hrR⟩ := hrot₂ d hdfst y₂ (hdsnd.trans hy₂.symm) ha₂
          exact ⟨⟨r₂.1, let ⟨w', hw', a, ha, h⟩ := r₂.2;
            ⟨w', Finset.mem_union_right T₁ hw', a, ha, h⟩⟩,
            by change glueInr p₁ p₂ _ = _; rw [hrM]; exact (hιg_inr r₂ rfl).symm, hrR⟩

/-- **Inductive Mirror-Tree Planar Realization**: given a finite genus-0 planar buffer realizing
`BufDom B segs` (with `segs` pairwise face-disjoint and each length `≥ 1`), every finite
tail-closed sheet tree `T` whose letters all lie in `Set.range (segFace segs)` admits a finite
genus-0 planar map satisfying `IsMirrorPatch T B segs S_V`. -/
theorem exists_mirror_tree_patch [G.LocallyFinite] (h3 : G.IsVertexConnected 3)
    (hL : G.IsLocalPlanarScheme R) {B : Set V} {segs : List (InfDart R × ℕ)} {S_V : Set V}
    (hdist : segs.Pairwise (fun s₁ s₂ ↦ ¬ (infFacePerm R).SameCycle s₁.1 s₂.1))
    (hlen : ∀ j : Fin segs.length, 1 ≤ (segs.get j).2)
    (hseg_B : ∀ (j : Fin segs.length) (k : Fin ((segs.get j).2 + 1)),
      (segDart (segs.get j) k).1.fst ∈ B ∧ (segDart (segs.get j) k).1.snd ∈ B)
    {U_buf : Type u} [Finite U_buf] {M_buf : SimpleGraph U_buf} {R_buf : M_buf.RotationScheme}
    {ι_buf : BufDom B segs → U_buf}
    (hP_buf : IsPlanarMap R_buf) (hι_buf_inj : Function.Injective ι_buf)
    (hadj_buf : ∀ x y : BufDom B segs,
      M_buf.Adj (ι_buf x) (ι_buf y) ↔ (bufGraph G R).Adj x.1 y.1)
    (hface_buf : ∀ (j : Fin segs.length) (i : Fin (segs.get j).2) (hi : i.1 + 1 < (segs.get j).2),
      let x0 : BufDom B segs := ⟨.inr (segDart (segs.get j) i.castSucc), ⟨j, i.castSucc, rfl⟩⟩
      let x1 : BufDom B segs := ⟨.inr (segDart (segs.get j) i.succ), ⟨j, i.succ, rfl⟩⟩
      let x2 : BufDom B segs :=
        ⟨.inr (segDart (segs.get j) ⟨i.1 + 2, by omega⟩), ⟨j, ⟨i.1 + 2, by omega⟩, rfl⟩⟩
      ∀ (h1 : M_buf.Adj (ι_buf x0) (ι_buf x1)) (h2 : M_buf.Adj (ι_buf x1) (ι_buf x2)),
        R_buf.facePerm ⟨(ι_buf x0, ι_buf x1), h1⟩ = ⟨(ι_buf x1, ι_buf x2), h2⟩)
    (hv_buf : ∀ (v : V), v ∈ S_V → ∀ (hvB : v ∈ B),
      (∀ d : InfDart R, (d.1.fst = v ∨ d.1.snd = v) → d ∈ RimInt segs) →
      let x : BufDom B segs := ⟨.inl v, hvB⟩
      (∀ u : U_buf, M_buf.Adj (ι_buf x) u → ∃ y : BufDom B segs, u = ι_buf y) ∧
      ∀ (d : (bufGraph G R).Dart), d.fst = x.1 → ∀ (y : BufDom B segs), d.snd = y.1 →
        ∀ (ha : M_buf.Adj (ι_buf x) (ι_buf y)),
        ∃ r : BufDom B segs,
          (R_buf.rot ⟨(ι_buf x, ι_buf y), ha⟩).snd = ι_buf r ∧
            ((bufRotScheme R).rot d).snd = r.1)
    (hrim_buf : ∀ (j : Fin segs.length) (k : Fin ((segs.get j).2 + 1)),
      0 < k.1 → k.1 < (segs.get j).2 →
      let x : BufDom B segs := ⟨.inr (segDart (segs.get j) k), ⟨j, k, rfl⟩⟩
      (∀ u : U_buf, M_buf.Adj (ι_buf x) u → ∃ y : BufDom B segs, u = ι_buf y) ∧
      ∀ (d : (bufGraph G R).Dart), d.fst = x.1 → ∀ (y : BufDom B segs), d.snd = y.1 →
        ∀ (ha : M_buf.Adj (ι_buf x) (ι_buf y)),
        ∃ r : BufDom B segs,
          (R_buf.rot ⟨(ι_buf x, ι_buf y), ha⟩).snd = ι_buf r ∧
            ((bufRotScheme R).rot d).snd = r.1)
    (T : Finset (RedWord (InfFace G R))) (hT : IsTailClosed T)
    (hletters : ∀ w ∈ T, ∀ f ∈ w.1, f ∈ Set.range (segFace segs)) :
    ∃ (U : Type u) (_ : Finite U) (M : SimpleGraph U) (RM : M.RotationScheme)
      (ι : MirrorDom T B segs → U),
      IsMirrorPatch T B segs S_V M RM ι := by
  classical
  -- Strong induction on `T.card`.
  have main : ∀ (n : ℕ) (T : Finset (RedWord (InfFace G R))), T.card = n →
      IsTailClosed T → (∀ w ∈ T, ∀ f ∈ w.1, f ∈ Set.range (segFace segs)) →
      ∃ (U : Type u) (_ : Finite U) (M : SimpleGraph U) (RM : M.RotationScheme)
        (ι : MirrorDom T B segs → U),
        IsMirrorPatch T B segs S_V M RM ι := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hcard hT hlet
      obtain ⟨w₀, hw₀T, hmax⟩ := exists_max_length_mem ⟨RedWord.nil, hT.1⟩
      by_cases hnil : w₀ = RedWord.nil
      · -- Base case: `T = {RedWord.nil}`.
        have hT_eq : T = {RedWord.nil} := by
          ext w
          simp only [Finset.mem_singleton]
          constructor
          · intro hw
            have hle := hmax w hw
            rw [hnil] at hle
            exact Subtype.ext (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle))
          · rintro rfl; exact hT.1
        subst hT_eq
        obtain ⟨ι, _, hpatch⟩ := single_sheet_patch hP_buf hι_buf_inj hadj_buf hface_buf
          hv_buf hrim_buf RedWord.nil
        exact ⟨U_buf, inferInstance, M_buf, _, ι, hpatch⟩
      · -- Inductive step: peel off the maximum-length leaf `w₀ = f₀ :: t₀`.
        rcases hw₀_eq : w₀ with ⟨_ | ⟨f₀, t₀⟩, hch⟩
        · exact (hnil (Subtype.ext (congrArg Subtype.val hw₀_eq))).elim
        · have hw₀T' : (⟨f₀ :: t₀, hch⟩ : RedWord (InfFace G R)) ∈ T := hw₀_eq ▸ hw₀T
          have hmax' : ∀ w ∈ T, w.1.length ≤ (f₀ :: t₀).length := fun w hw ↦ by
            have h := hmax w hw; rw [hw₀_eq] at h; exact h
          obtain ⟨j₀, hj₀⟩ := hlet _ hw₀T' f₀ (List.mem_cons_self ..)
          let T' := T.erase w₀
          have hT'_closed : IsTailClosed T' := isTailClosed_erase_max hT hnil hmax
          have hT'_let : ∀ w ∈ T', ∀ f ∈ w.1, f ∈ Set.range (segFace segs) :=
            fun w hw ↦ hlet w (Finset.mem_of_mem_erase hw)
          have hT'_card : T'.card < n := by
            rw [← hcard]; exact Finset.card_erase_lt_of_mem hw₀T
          obtain ⟨U', hU'fin, M', R', ι', hpatch'⟩ :=
            ih T'.card hT'_card T' rfl hT'_closed hT'_let
          obtain ⟨ι₀, _, hpatch₀⟩ := single_sheet_patch hP_buf hι_buf_inj hadj_buf hface_buf
            hv_buf hrim_buf w₀
          let t_w : RedWord (InfFace G R) := tailWord w₀
          have ht_eq : stepLeft (segFace segs j₀) w₀ = t_w := by
            dsimp only [t_w]; rw [hj₀, hw₀_eq]; exact stepLeft_head_eq_tailWord hch
          have ht_mem : t_w ∈ T' := by
            dsimp only [T']
            rw [← ht_eq, hj₀, hw₀_eq]
            exact (stepLeft_mem_erase_max_iff hT hch hw₀T' hmax' f₀).mpr rfl
          have hstep_t : stepLeft (segFace segs j₀) t_w = w₀ := by
            rw [← ht_eq, stepLeft_involutive]
          have hstep_iff : ∀ j : Fin segs.length,
              stepLeft (segFace segs j) w₀ ∈ T' ↔ j = j₀ := fun j ↦ by
            dsimp only [T']
            rw [hw₀_eq, stepLeft_mem_erase_max_iff hT hch hw₀T' hmax', ← hj₀]
            exact (segFace_injective hdist).eq_iff
          have hdisj' : Disjoint T' {w₀} := Finset.disjoint_singleton_right.mpr
            (Finset.notMem_erase w₀ T)
          have hunion_r : T' ∪ {w₀} = T := by
            rw [Finset.union_singleton, Finset.insert_erase hw₀T]
          have hunion_l : {w₀} ∪ T' = T := by rw [Finset.union_comm]; exact hunion_r
          by_cases ht_even : Even t_w.1.length
          · -- Parent `t_w ∈ T'` is EVEN, leaf `w₀` is ODD.
            have hsep : ∀ w₁ ∈ T', ∀ w₂ ∈ ({w₀} : Finset _), ∀ j : Fin segs.length,
                stepLeft (segFace segs j) w₁ = w₂ ↔
                  w₁ = t_w ∧ w₂ = stepLeft (segFace segs j₀) t_w ∧ j = j₀ := by
              intro w₁ hw₁ w₂ hw₂ j
              rw [Finset.mem_singleton.mp hw₂, hstep_t]
              constructor
              · intro hst
                have hinv : stepLeft (segFace segs j) w₀ = w₁ := by
                  rw [← hst, stepLeft_involutive]
                have hj : j = j₀ := (hstep_iff j).mp (hinv ▸ hw₁)
                subst hj
                exact ⟨hinv.symm.trans ht_eq, rfl, rfl⟩
              · rintro ⟨rfl, _, rfl⟩; exact hstep_t
            obtain ⟨Ug, hUgfin, Mg, Rg, ιg, hpg⟩ :=
              glue_mirror_patches h3 hL hdist hlen hseg_B hdisj' hpatch' hpatch₀ j₀ ht_mem
                ht_even (by rw [hstep_t]; exact Finset.mem_singleton_self w₀) hsep
            revert ιg hpg; rw [hunion_r]; intro ιg hpg
            exact ⟨Ug, hUgfin, Mg, Rg, ιg, hpg⟩
          · -- Parent `t_w ∈ T'` is ODD, leaf `w₀` is EVEN.
            have hw₀_even : Even w₀.1.length := by
              rw [← hstep_t]
              exact (even_stepLeft_iff (segFace segs j₀) t_w).mpr ht_even
            have hsep : ∀ w₁ ∈ ({w₀} : Finset _), ∀ w₂ ∈ T', ∀ j : Fin segs.length,
                stepLeft (segFace segs j) w₁ = w₂ ↔
                  w₁ = w₀ ∧ w₂ = stepLeft (segFace segs j₀) w₀ ∧ j = j₀ := by
              intro w₁ hw₁ w₂ hw₂ j
              rw [Finset.mem_singleton.mp hw₁]
              constructor
              · intro hst
                have hj : j = j₀ := (hstep_iff j).mp (hst ▸ hw₂)
                subst hj
                exact ⟨rfl, hst.symm, rfl⟩
              · rintro ⟨_, rfl, rfl⟩; rfl
            obtain ⟨Ug, hUgfin, Mg, Rg, ιg, hpg⟩ :=
              glue_mirror_patches h3 hL hdist hlen hseg_B hdisj'.symm hpatch₀ hpatch' j₀
                (Finset.mem_singleton_self w₀) hw₀_even (by rw [ht_eq]; exact ht_mem) hsep
            revert ιg hpg; rw [hunion_l]; intro ιg hpg
            exact ⟨Ug, hUgfin, Mg, Rg, ιg, hpg⟩
  exact main T.card T rfl hT hletters

end MirrorPatches

end SimpleGraph
