/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Surface.CappedSurface

import TauCeti.Analysis.Complex.Circle

/-!
# Homeomorphisms of Capped Bordered Surfaces

This module establishes two homeomorphism properties of `PaperLib.CappedBorderedSurface P` for a
compact bordered subsurface `P`:

1. `PaperLib.CappedBorderedSurface.complCentersHomeomorphInterior`: removing the finite set of
   capping disk centers from `CappedBorderedSurface P` yields a space homeomorphic to
   `interior P.carrier`.
2. `PaperLib.CappedBorderedSurface.homeomorphOfBorderedHomeomorph` and
   `PaperLib.CappedBorderedSurface.homeomorphOfBorderedHomeomorph_image_centers`: every
   homeomorphism `e : ↥P.carrier ≃ₜ ↥Q.carrier` extends via radial cone extensions on the capping
   disks to a homeomorphism `CappedBorderedSurface P ≃ₜ CappedBorderedSurface Q` mapping
   `centers P` onto `centers Q`.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.CappedBorderedSurface.complCentersHomeomorphInterior`
- `PaperLib.CappedBorderedSurface.homeomorphOfBorderedHomeomorph`
- `PaperLib.CappedBorderedSurface.homeomorphOfBorderedHomeomorph_image_centers`

## References

- Ian Richards, *On the Classification of Noncompact Surfaces*, Trans. Amer. Math. Soc. 106 (1963),
  259–269, DOI: `10.1090/s0002-9947-1963-0143186-0`.
- John M. Lee, *Introduction to Topological Manifolds*, 2nd ed., Springer, New York, 2011,
  DOI: `10.1007/978-1-4419-7940-7`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

universe u v

namespace PaperLib

open CappedConstruction

namespace CappedBorderedSurface

/-! ### 1. Complement of the Capping Disk Centers -/

private def reparamIoo : Set.Ioo (-1 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1 where
  toFun t :=
    ⟨max ((t.1 + 1) / 3) t.1,
      lt_max_of_lt_left (by linarith [t.2.1]),
      max_lt (by linarith [t.2.2]) t.2.2⟩
  invFun s :=
    ⟨min (3 * s.1 - 1) s.1,
      lt_min (by linarith [s.2.1]) (by linarith [s.2.1]),
      min_lt_of_right_lt s.2.2⟩
  left_inv t := by
    apply Subtype.ext
    dsimp only
    by_cases ht : t.1 ≤ 1 / 2
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  right_inv s := by
    apply Subtype.ext
    dsimp only
    by_cases hs : s.1 ≤ 1 / 2
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  continuous_toFun :=
    Continuous.subtype_mk
      ((((continuous_subtype_val.add continuous_const).div_const 3).max continuous_subtype_val)) _
  continuous_invFun :=
    Continuous.subtype_mk
      ((((continuous_const.mul continuous_subtype_val).sub continuous_const).min
        continuous_subtype_val)) _

private lemma reparamIoo_eq_of_half_le (t : Set.Ioo (-1 : ℝ) 1) (ht : (1 / 2 : ℝ) ≤ t.1) :
    (reparamIoo t : ℝ) = t.1 :=
  max_eq_right (by linarith)

private lemma reparamIoo_symm_eq_of_half_le (s : Set.Ioo (0 : ℝ) 1) (hs : (1 / 2 : ℝ) ≤ s.1) :
    (reparamIoo.symm s : ℝ) = s.1 :=
  min_eq_right (by linarith)

private def embedPosIoo (s : Set.Ioo (0 : ℝ) 1) : Set.Ioo (-1 : ℝ) 1 :=
  ⟨s.1, by linarith [s.2.1], s.2.2⟩

private lemma continuous_embedPosIoo : Continuous embedPosIoo :=
  Continuous.subtype_mk continuous_subtype_val _

private lemma openInt_subset_compl_centers {S : Type u} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) :
    openInt P ⊆ (centers P)ᶜ := by
  rintro x ⟨_, ⟨p, -, rfl⟩, rfl⟩ ⟨c, hc⟩
  rw [mk_eq_iff] at hc
  obtain ⟨hz, -⟩ := hc
  have hnorm : ‖(0 : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  simp at hnorm

private lemma openCol_subset_compl_centers {S : Type u} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S)
    {col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier}
    (hcol_zero : ∀ b, col (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1)
    (hcol_nbd : ∀ b (t : Set.Ico (0 : ℝ) 1), 0 < (t : ℝ) →
      col (b, t) ∉ TopologicalSpace.manifoldBoundary2 ↥P.carrier)
    (c : BndComp P) :
    openCol P col c ⊆ (centers P)ᶜ := by
  rintro x hx ⟨c', hc'⟩
  dsimp only at hc'
  have hpre : Sum.inr (c', (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1)) ∈
      mk P ⁻¹' openCol P col c := by
    change mk P (Sum.inr _) ∈ openCol P col c
    rw [hc']
    exact hx
  rw [preimage_openCol P hcol_zero hcol_nbd c] at hpre
  rcases hpre with ⟨_, -, heq⟩ | ⟨⟨_, z⟩, ⟨-, hz⟩, heq⟩
  · cases heq
  · have hz0 : z = ⟨0, mem_closedBall_self zero_le_one⟩ := congrArg Prod.snd (Sum.inr.inj heq)
    have hz_pos : 0 < ‖(z : ℂ)‖ := hz
    rw [hz0, norm_zero] at hz_pos
    exact lt_irrefl 0 hz_pos

private lemma openCol_disjoint {S : Type u} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S)
    {col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier}
    (hcol_emb : IsOpenEmbedding col)
    (hcol_zero : ∀ b, col (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1)
    (hcol_nbd : ∀ b (t : Set.Ico (0 : ℝ) 1), 0 < (t : ℝ) →
      col (b, t) ∉ TopologicalSpace.manifoldBoundary2 ↥P.carrier)
    {c₁ c₂ : BndComp P} (hne : c₁ ≠ c₂) :
    Disjoint (openCol P col c₁) (openCol P col c₂) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨a, rfl⟩ := mk_surjective P y
  have ha₁ : a ∈ preCol P col c₁ := by
    rw [← preimage_openCol P hcol_zero hcol_nbd c₁]; exact hy₁
  have ha₂ : a ∈ preCol P col c₂ := by
    rw [← preimage_openCol P hcol_zero hcol_nbd c₂]; exact hy₂
  rcases ha₁ with ⟨_, ⟨⟨b₁, t₁⟩, ⟨hb₁, -⟩, rfl⟩, rfl⟩ | ⟨⟨c₁', z₁⟩, ⟨hc₁', -⟩, rfl⟩
  · rcases ha₂ with ⟨_, ⟨⟨b₂, t₂⟩, ⟨hb₂, -⟩, rfl⟩, heq⟩ | ⟨_, -, heq⟩
    · have hbt := hcol_emb.injective (Sum.inl.inj heq)
      have hb_eq : b₂ = b₁ := congrArg Prod.fst hbt
      have hc1 : ConnectedComponents.mk b₁ = c₁ := hb₁
      have hc2 : ConnectedComponents.mk b₂ = c₂ := hb₂
      exact hne (hc1.symm.trans (by rw [← hb_eq, hc2]))
    · cases heq
  · rcases ha₂ with ⟨_, -, heq⟩ | ⟨⟨c₂', z₂⟩, ⟨hc₂', -⟩, heq⟩
    · cases heq
    · have hc_eq : c₂' = c₁' := congrArg Prod.fst (Sum.inr.inj heq)
      exact hne (hc₁'.symm.trans (hc_eq.symm.trans hc₂'))

private lemma homeomorphOpenCol_mem_openInt_iff {S : Type u} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) (hS : _root_.IsTopologicalSurface S)
    {col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier}
    (hcol_emb : IsOpenEmbedding col)
    (hcol_zero : ∀ b, col (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1)
    (hcol_nbd : ∀ b (t : Set.Ico (0 : ℝ) 1), 0 < (t : ℝ) →
      col (b, t) ∉ TopologicalSpace.manifoldBoundary2 ↥P.carrier)
    (c : BndComp P) (p : Circle × Set.Ioo (-1 : ℝ) 1) :
    (homeomorphOpenCol P hcol_emb hcol_zero hcol_nbd c p).1 ∈ openInt P ↔ 0 < (p.2 : ℝ) := by
  constructor
  · intro hmem
    by_cases ht : 0 ≤ (p.2 : ℝ)
    · rw [homeomorphOpenCol_apply_nonneg P hcol_emb hcol_zero hcol_nbd c p.1 p.2 ht] at hmem
      by_contra hle
      have ht0 : (p.2 : ℝ) = 0 := le_antisymm (not_lt.mp hle) ht
      have hteq : (⟨p.2.1, ht, p.2.2.2⟩ : Set.Ico (0 : ℝ) 1) = ⟨0, le_rfl, zero_lt_one⟩ :=
        Subtype.ext ht0
      rw [hteq, hcol_zero] at hmem
      have hpre : Sum.inl (bndCircleEquiv P c (Circle.homeomorphSphere p.1)).1.1 ∈
          mk P ⁻¹' openInt P := hmem
      rw [preimage_openInt P hS] at hpre
      obtain ⟨q, hq_int, hq_eq⟩ := hpre
      have hq_val := Sum.inl.inj hq_eq
      have hnot_bnd :=
        (CompactBorderedSubsurface.notMem_manifoldBoundary2_iff_mem_interior hS
          P.isSurfaceWithBoundary q.2).mpr hq_int
      rw [hq_val] at hnot_bnd
      exact hnot_bnd (bndCircleEquiv P c (Circle.homeomorphSphere p.1)).1.2
    · rw [homeomorphOpenCol_apply_neg P hcol_emb hcol_zero hcol_nbd c p.1 p.2 (not_le.mp ht)]
        at hmem
      have hpre : Sum.inr _ ∈ mk P ⁻¹' openInt P := hmem
      rw [preimage_openInt P hS] at hpre
      obtain ⟨_, -, heq⟩ := hpre
      cases heq
  · intro hpos
    rw [homeomorphOpenCol_apply_nonneg P hcol_emb hcol_zero hcol_nbd c p.1 p.2 hpos.le]
    let b := (bndCircleEquiv P c (Circle.homeomorphSphere p.1)).1
    let t0 : Set.Ico (0 : ℝ) 1 := ⟨p.2.1, hpos.le, p.2.2.2⟩
    have hnot : col (b, t0) ∉ TopologicalSpace.manifoldBoundary2 ↥P.carrier :=
      hcol_nbd b t0 hpos
    have hint : (col (b, t0)).1 ∈ interior P.carrier :=
      (CompactBorderedSubsurface.notMem_manifoldBoundary2_iff_mem_interior hS
        P.isSurfaceWithBoundary (col (b, t0)).2).mp hnot
    exact ⟨Sum.inl (col (b, t0)), ⟨col (b, t0), hint, rfl⟩, rfl⟩

private def halfColSet {S : Type u} [TopologicalSpace S] (P : CompactBorderedSubsurface S)
    (col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier) :
    Set (CappedBorderedSurface P) :=
  mk P '' (Sum.inl '' (col '' (Set.univ ×ˢ {t : Set.Ico (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 2})))

private lemma isClosed_halfColSet {S : Type u} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) (hS : _root_.IsTopologicalSurface S)
    {col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier}
    (hcol_emb : IsOpenEmbedding col) :
    IsClosed (halfColSet P col) := by
  have : T2Space S := hS.toT2Space
  have : CompactSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
    isCompact_iff_compactSpace.mp P.isSurfaceWithBoundary.isClosed_manifoldBoundary2.isCompact
  let f : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Icc (0 : ℝ) (1 / 2) →
      CappedBorderedSurface P := fun p ↦
    mk P (Sum.inl (col (p.1, ⟨p.2.1, p.2.2.1, by linarith [p.2.2.2]⟩)))
  have hf_cont : Continuous f :=
    (isQuotientMap_mk P).continuous.comp (continuous_inl.comp (hcol_emb.continuous.comp
      (continuous_fst.prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _))))
  have hrange : halfColSet P col = Set.range f := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨⟨b, t⟩, ⟨-, ht⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(b, ⟨t.1, t.2.1, ht⟩), rfl⟩
    · rintro ⟨⟨b, t⟩, rfl⟩
      exact ⟨Sum.inl (col (b, ⟨t.1, t.2.1, by linarith [t.2.2]⟩)),
        ⟨col (b, ⟨t.1, t.2.1, by linarith [t.2.2]⟩),
          ⟨(b, ⟨t.1, t.2.1, by linarith [t.2.2]⟩), ⟨mem_univ _, t.2.2⟩, rfl⟩, rfl⟩, rfl⟩
  rw [hrange]
  exact (isCompact_range hf_cont).isClosed

private lemma half_lt_of_notMem_halfColSet {S : Type u} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) (hS : _root_.IsTopologicalSurface S)
    {col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier}
    (hcol_emb : IsOpenEmbedding col)
    (hcol_zero : ∀ b, col (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1)
    (hcol_nbd : ∀ b (t : Set.Ico (0 : ℝ) 1), 0 < (t : ℝ) →
      col (b, t) ∉ TopologicalSpace.manifoldBoundary2 ↥P.carrier)
    (c : BndComp P) (p : Circle × Set.Ioo (-1 : ℝ) 1)
    (hp_int : (homeomorphOpenCol P hcol_emb hcol_zero hcol_nbd c p).1 ∈ openInt P)
    (hp_not : (homeomorphOpenCol P hcol_emb hcol_zero hcol_nbd c p).1 ∉ halfColSet P col) :
    (1 / 2 : ℝ) < (p.2 : ℝ) := by
  have hpos : 0 < (p.2 : ℝ) :=
    (homeomorphOpenCol_mem_openInt_iff P hS hcol_emb hcol_zero hcol_nbd c p).mp hp_int
  by_contra hle
  have ht_le : (p.2 : ℝ) ≤ 1 / 2 := not_lt.mp hle
  apply hp_not
  rw [homeomorphOpenCol_apply_nonneg P hcol_emb hcol_zero hcol_nbd c p.1 p.2 hpos.le]
  exact ⟨Sum.inl _, ⟨_, ⟨((bndCircleEquiv P c (Circle.homeomorphSphere p.1)).1,
    ⟨p.2.1, hpos.le, p.2.2.2⟩), ⟨mem_univ _, ht_le⟩, rfl⟩, rfl⟩, rfl⟩

private lemma compl_centers_mem_openInt_of_not_openCol {S : Type u} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) (hS : _root_.IsTopologicalSurface S)
    {col : TopologicalSpace.manifoldBoundary2 ↥P.carrier × Set.Ico (0 : ℝ) 1 → ↥P.carrier}
    (hcol_zero : ∀ b, col (b, ⟨0, le_rfl, zero_lt_one⟩) = b.1)
    {x : CappedBorderedSurface P} (hx : x ∉ centers P) (hnot : ∀ c, x ∉ openCol P col c) :
    x ∈ openInt P ∧ x ∉ halfColSet P col := by
  obtain ⟨a, rfl⟩ := mk_surjective P x
  rcases a with p | ⟨c, z⟩
  · have hp_not_range : p ∉ Set.range col := by
      rintro ⟨⟨b, t⟩, rfl⟩
      apply hnot (ConnectedComponents.mk b)
      exact ⟨Sum.inl (col (b, t)),
        Or.inl ⟨col (b, t), ⟨(b, t), ⟨rfl, mem_univ _⟩, rfl⟩, rfl⟩, rfl⟩
    have hp_not_bnd : p ∉ TopologicalSpace.manifoldBoundary2 ↥P.carrier := fun hb ↦
      hp_not_range ⟨(⟨p, hb⟩, ⟨0, le_rfl, zero_lt_one⟩), hcol_zero ⟨p, hb⟩⟩
    have hp_int : p.1 ∈ interior P.carrier :=
      (CompactBorderedSubsurface.notMem_manifoldBoundary2_iff_mem_interior hS
        P.isSurfaceWithBoundary p.2).mp hp_not_bnd
    refine ⟨⟨Sum.inl p, ⟨p, hp_int, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨_, ⟨_, ⟨⟨b, t⟩, -, rfl⟩, rfl⟩, heq⟩
    rw [mk_eq_iff] at heq
    exact hp_not_range ⟨(b, t), heq⟩
  · exfalso
    have hz_ne : (z : ℂ) ≠ 0 := by
      intro hz0
      apply hx
      refine ⟨c, ?_⟩
      change mk P (Sum.inr (c, ⟨0, mem_closedBall_self zero_le_one⟩)) = mk P (Sum.inr (c, z))
      have hz_eq : (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1) = z :=
        Subtype.ext hz0.symm
      rw [hz_eq]
    apply hnot c
    exact ⟨Sum.inr (c, z), Or.inr ⟨(c, z), ⟨rfl, norm_pos_iff.mpr hz_ne⟩, rfl⟩, rfl⟩

/-- Removing the finite set `centers P` of capping disk centers from `CappedBorderedSurface P`
produces a space homeomorphic to `interior P.carrier`. -/
def complCentersHomeomorphInterior {S : Type u} [TopologicalSpace S]
    (P : CompactBorderedSubsurface S) (hS : _root_.IsTopologicalSurface S) :
    ↥(centers P)ᶜ ≃ₜ ↥(interior P.carrier) := by
  classical
  let col := P.exists_boundaryCollar.choose
  have ⟨hcol_emb, hcol_zero, hcol_nbd⟩ := P.exists_boundaryCollar.choose_spec
  let eCol := fun c ↦ homeomorphOpenCol P hcol_emb hcol_zero hcol_nbd c
  have hcol_disj : ∀ {c₁ c₂ : BndComp P} {x : CappedBorderedSurface P},
      x ∈ openCol P col c₁ → x ∈ openCol P col c₂ → c₁ = c₂ := fun h1 h2 ↦
    by_contra fun hne ↦ Set.disjoint_left.mp (openCol_disjoint P hcol_emb hcol_zero hcol_nbd hne)
      h1 h2
  let colFwd (c : BndComp P) (x : CappedBorderedSurface P) (hx : x ∈ openCol P col c) :
      ↥(openInt P) :=
    let p := (eCol c).symm ⟨x, hx⟩
    ⟨(eCol c (p.1, embedPosIoo (reparamIoo p.2))).1,
      (homeomorphOpenCol_mem_openInt_iff P hS hcol_emb hcol_zero hcol_nbd c _).mpr
        (reparamIoo p.2).2.1⟩
  let colInv (c : BndComp P) (y : CappedBorderedSurface P) (hy_col : y ∈ openCol P col c)
      (hy_int : y ∈ openInt P) : ↥(centers P)ᶜ :=
    let p := (eCol c).symm ⟨y, hy_col⟩
    have hp_pos : 0 < (p.2 : ℝ) := by
      have hmem : (eCol c p).1 ∈ openInt P := by
        simpa only [p, Homeomorph.apply_symm_apply] using hy_int
      exact (homeomorphOpenCol_mem_openInt_iff P hS hcol_emb hcol_zero hcol_nbd c p).mp hmem
    ⟨(eCol c (p.1, reparamIoo.symm ⟨p.2.1, hp_pos, p.2.2.2⟩)).1,
      openCol_subset_compl_centers P hcol_zero hcol_nbd c (eCol c _).2⟩
  let toOpenInt : ↥(centers P)ᶜ → ↥(openInt P) := fun x ↦
    if h : ∃ c, x.1 ∈ openCol P col c then
      colFwd h.choose x.1 h.choose_spec
    else
      ⟨x.1, (compl_centers_mem_openInt_of_not_openCol P hS hcol_zero x.2
        (not_exists.mp h)).1⟩
  let fromOpenInt : ↥(openInt P) → ↥(centers P)ᶜ := fun y ↦
    if h : ∃ c, y.1 ∈ openCol P col c then
      colInv h.choose y.1 h.choose_spec y.2
    else
      ⟨y.1, openInt_subset_compl_centers P y.2⟩
  have hto_col : ∀ (c : BndComp P) (x : ↥(centers P)ᶜ) (hx : x.1 ∈ openCol P col c),
      toOpenInt x = colFwd c x.1 hx := by
    intro c x hx
    have hex : ∃ c', x.1 ∈ openCol P col c' := ⟨c, hx⟩
    simp only [toOpenInt, hex, ↓reduceDIte]
    have hc : hex.choose = c := hcol_disj hex.choose_spec hx
    subst hc; rfl
  have hfrom_col : ∀ (c : BndComp P) (y : ↥(openInt P)) (hy : y.1 ∈ openCol P col c),
      fromOpenInt y = colInv c y.1 hy y.2 := by
    intro c y hy
    have hex : ∃ c', y.1 ∈ openCol P col c' := ⟨c, hy⟩
    simp only [fromOpenInt, hex, ↓reduceDIte]
    have hc : hex.choose = c := hcol_disj hex.choose_spec hy
    subst hc; rfl
  have hto_out : ∀ (x : ↥(centers P)ᶜ), x.1 ∈ openInt P → x.1 ∉ halfColSet P col →
      (toOpenInt x).1 = x.1 := by
    intro x hx_int hx_not
    by_cases hex : ∃ c, x.1 ∈ openCol P col c
    · obtain ⟨c, hx_col⟩ := hex
      rw [hto_col c x hx_col]
      dsimp only [colFwd]
      let p := (eCol c).symm ⟨x.1, hx_col⟩
      have hp_eq : (eCol c p).1 = x.1 :=
        congrArg Subtype.val ((eCol c).apply_symm_apply ⟨x.1, hx_col⟩)
      have hp_half : (1 / 2 : ℝ) < (p.2 : ℝ) :=
        half_lt_of_notMem_halfColSet P hS hcol_emb hcol_zero hcol_nbd c p
          (hp_eq.symm ▸ hx_int) (hp_eq.symm ▸ hx_not)
      have hrep : embedPosIoo (reparamIoo p.2) = p.2 :=
        Subtype.ext (reparamIoo_eq_of_half_le p.2 hp_half.le)
      change (eCol c (p.1, embedPosIoo (reparamIoo p.2))).1 = x.1
      rw [hrep]
      exact hp_eq
    · simp only [toOpenInt, hex, ↓reduceDIte]
  have hfrom_out : ∀ (y : ↥(openInt P)), y.1 ∉ halfColSet P col →
      (fromOpenInt y).1 = y.1 := by
    intro y hy_not
    by_cases hex : ∃ c, y.1 ∈ openCol P col c
    · obtain ⟨c, hy_col⟩ := hex
      rw [hfrom_col c y hy_col]
      dsimp only [colInv]
      let p := (eCol c).symm ⟨y.1, hy_col⟩
      have hp_eq : (eCol c p).1 = y.1 :=
        congrArg Subtype.val ((eCol c).apply_symm_apply ⟨y.1, hy_col⟩)
      have hp_half : (1 / 2 : ℝ) < (p.2 : ℝ) :=
        half_lt_of_notMem_halfColSet P hS hcol_emb hcol_zero hcol_nbd c p
          (hp_eq.symm ▸ y.2) (hp_eq.symm ▸ hy_not)
      have hp_pos : 0 < (p.2 : ℝ) := by linarith
      have hrep : reparamIoo.symm ⟨p.2.1, hp_pos, p.2.2.2⟩ = p.2 :=
        Subtype.ext (reparamIoo_symm_eq_of_half_le ⟨p.2.1, hp_pos, p.2.2.2⟩ hp_half.le)
      change (eCol c (p.1, reparamIoo.symm ⟨p.2.1, hp_pos, p.2.2.2⟩)).1 = y.1
      rw [hrep]
      exact hp_eq
    · simp only [fromOpenInt, hex, ↓reduceDIte]
  have hleft : ∀ x : ↥(centers P)ᶜ, fromOpenInt (toOpenInt x) = x := by
    intro x
    by_cases hex : ∃ c, x.1 ∈ openCol P col c
    · obtain ⟨c, hx_col⟩ := hex
      have hy_eq : toOpenInt x = colFwd c x.1 hx_col := hto_col c x hx_col
      have hy_col : (toOpenInt x).1 ∈ openCol P col c := by
        rw [hy_eq]; exact (eCol c _).2
      rw [hfrom_col c (toOpenInt x) hy_col]
      apply Subtype.ext
      dsimp only [colInv]
      let p := (eCol c).symm ⟨x.1, hx_col⟩
      have harg : (⟨(toOpenInt x).1, hy_col⟩ : ↥(openCol P col c)) =
          eCol c (p.1, embedPosIoo (reparamIoo p.2)) :=
        Subtype.ext (congrArg (Subtype.val : ↥(openInt P) → CappedBorderedSurface P) hy_eq)
      have hsymm : (eCol c).symm ⟨(toOpenInt x).1, hy_col⟩ =
          (p.1, embedPosIoo (reparamIoo p.2)) := by
        rw [harg, Homeomorph.symm_apply_apply]
      have hsub : (⟨((eCol c).symm ⟨(toOpenInt x).1, hy_col⟩).2.1,
          (homeomorphOpenCol_mem_openInt_iff P hS hcol_emb hcol_zero hcol_nbd c _).mp
            (by simpa only [eCol, Homeomorph.apply_symm_apply] using (toOpenInt x).2),
          ((eCol c).symm ⟨(toOpenInt x).1, hy_col⟩).2.2.2⟩ : Set.Ioo (0 : ℝ) 1) =
          reparamIoo p.2 := Subtype.ext (congrArg (fun q ↦ (q.2 : ℝ)) hsymm)
      have hfst : ((eCol c).symm ⟨(toOpenInt x).1, hy_col⟩).1 = p.1 := by
        rw [hsymm]
      rw [hfst, hsub, Homeomorph.symm_apply_apply]
      exact congrArg Subtype.val ((eCol c).apply_symm_apply ⟨x.1, hx_col⟩)
    · have hnot := not_exists.mp hex
      have hmem := compl_centers_mem_openInt_of_not_openCol P hS hcol_zero x.2 hnot
      apply Subtype.ext
      have h1 : (toOpenInt x).1 = x.1 := hto_out x hmem.1 hmem.2
      rw [hfrom_out (toOpenInt x) (h1.symm ▸ hmem.2), h1]
  have hright : ∀ y : ↥(openInt P), toOpenInt (fromOpenInt y) = y := by
    intro y
    by_cases hex : ∃ c, y.1 ∈ openCol P col c
    · obtain ⟨c, hy_col⟩ := hex
      have hx_eq : fromOpenInt y = colInv c y.1 hy_col y.2 := hfrom_col c y hy_col
      have hx_col : (fromOpenInt y).1 ∈ openCol P col c := by
        rw [hx_eq]; exact (eCol c _).2
      rw [hto_col c (fromOpenInt y) hx_col]
      apply Subtype.ext
      dsimp only [colFwd]
      let p := (eCol c).symm ⟨y.1, hy_col⟩
      have hp_pos : 0 < (p.2 : ℝ) := by
        have hmem : (eCol c p).1 ∈ openInt P := by
          simpa only [p, Homeomorph.apply_symm_apply] using y.2
        exact (homeomorphOpenCol_mem_openInt_iff P hS hcol_emb hcol_zero hcol_nbd c p).mp hmem
      have harg : (⟨(fromOpenInt y).1, hx_col⟩ : ↥(openCol P col c)) =
          eCol c (p.1, reparamIoo.symm ⟨p.2.1, hp_pos, p.2.2.2⟩) :=
        Subtype.ext (congrArg (Subtype.val : ↥(centers P)ᶜ → CappedBorderedSurface P) hx_eq)
      have hsymm : (eCol c).symm ⟨(fromOpenInt y).1, hx_col⟩ =
          (p.1, reparamIoo.symm ⟨p.2.1, hp_pos, p.2.2.2⟩) := by
        rw [harg, Homeomorph.symm_apply_apply]
      rw [hsymm]
      have hpair : (p.1, embedPosIoo (reparamIoo (reparamIoo.symm ⟨p.2.1, hp_pos, p.2.2.2⟩))) =
          p := by
        rw [Homeomorph.apply_symm_apply]
        exact Prod.ext rfl (Subtype.ext rfl)
      rw [hpair]
      exact congrArg Subtype.val ((eCol c).apply_symm_apply ⟨y.1, hy_col⟩)
    · have hnot := not_exists.mp hex
      have hmem := compl_centers_mem_openInt_of_not_openCol P hS hcol_zero
        (openInt_subset_compl_centers P y.2) hnot
      apply Subtype.ext
      have h1 : (fromOpenInt y).1 = y.1 := hfrom_out y hmem.2
      rw [hto_out (fromOpenInt y) (h1.symm ▸ y.2) (h1.symm ▸ hmem.2), h1]
  have hW_open : IsOpen (openInt P \ halfColSet P col) :=
    (isOpen_openInt P hS).sdiff (isClosed_halfColSet P hS hcol_emb)
  have hcont_to : Continuous toOpenInt := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hex : ∃ c, x.1 ∈ openCol P col c
    · obtain ⟨c, hx_col⟩ := hex
      let U : Set ↥(centers P)ᶜ := Subtype.val ⁻¹' openCol P col c
      have hU_open : IsOpen U :=
        (isOpen_openCol P hcol_emb hcol_zero hcol_nbd c).preimage continuous_subtype_val
      have hcont_on : ContinuousOn toOpenInt U := by
        rw [continuousOn_iff_continuous_domRestrict]
        let g : ↥U → ↥(openInt P) := fun u ↦ colFwd c u.1.1 u.2
        have hg_cont : Continuous g := by
          have hsymm : Continuous (fun u : ↥U ↦ (eCol c).symm ⟨u.1.1, u.2⟩) :=
            (eCol c).symm.continuous.comp
              (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
          exact (continuous_subtype_val.comp ((eCol c).continuous.comp
            ((continuous_fst.comp hsymm).prodMk
              (continuous_embedPosIoo.comp (reparamIoo.continuous.comp
                (continuous_snd.comp hsymm)))))).subtype_mk _
        exact hg_cont.congr fun u ↦ (hto_col c u.1 u.2).symm
      exact hcont_on.continuousAt (hU_open.mem_nhds hx_col)
    · have hmem := compl_centers_mem_openInt_of_not_openCol P hS hcol_zero x.2 (not_exists.mp hex)
      let U : Set ↥(centers P)ᶜ := Subtype.val ⁻¹' (openInt P \ halfColSet P col)
      have hU_open : IsOpen U := hW_open.preimage continuous_subtype_val
      have hcont_on : ContinuousOn toOpenInt U := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hid : Continuous (fun u : ↥U ↦ (⟨u.1.1, u.2.1⟩ : ↥(openInt P))) :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        exact hid.congr fun u ↦ Subtype.ext (hto_out u.1 u.2.1 u.2.2).symm
      exact hcont_on.continuousAt (hU_open.mem_nhds hmem)
  have hcont_from : Continuous fromOpenInt := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hex : ∃ c, y.1 ∈ openCol P col c
    · obtain ⟨c, hy_col⟩ := hex
      let V : Set ↥(openInt P) := Subtype.val ⁻¹' openCol P col c
      have hV_open : IsOpen V :=
        (isOpen_openCol P hcol_emb hcol_zero hcol_nbd c).preimage continuous_subtype_val
      have hcont_on : ContinuousOn fromOpenInt V := by
        rw [continuousOn_iff_continuous_domRestrict]
        let g : ↥V → ↥(centers P)ᶜ := fun v ↦ colInv c v.1.1 v.2 v.1.2
        have hg_cont : Continuous g := by
          have hsymm : Continuous (fun v : ↥V ↦ (eCol c).symm ⟨v.1.1, v.2⟩) :=
            (eCol c).symm.continuous.comp
              (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
          have hpos_val : Continuous (fun v : ↥V ↦
              (⟨((eCol c).symm ⟨v.1.1, v.2⟩).2.1,
                (homeomorphOpenCol_mem_openInt_iff P hS hcol_emb hcol_zero hcol_nbd c _).mp
                  (by simpa only [eCol, Homeomorph.apply_symm_apply] using v.1.2),
                ((eCol c).symm ⟨v.1.1, v.2⟩).2.2.2⟩ : Set.Ioo (0 : ℝ) 1)) :=
            Continuous.subtype_mk (continuous_subtype_val.comp (continuous_snd.comp hsymm)) _
          exact (continuous_subtype_val.comp ((eCol c).continuous.comp
            ((continuous_fst.comp hsymm).prodMk
              (reparamIoo.symm.continuous.comp hpos_val)))).subtype_mk _
        exact hg_cont.congr fun v ↦ (hfrom_col c v.1 v.2).symm
      exact hcont_on.continuousAt (hV_open.mem_nhds hy_col)
    · have hmem := compl_centers_mem_openInt_of_not_openCol P hS hcol_zero
        (openInt_subset_compl_centers P y.2) (not_exists.mp hex)
      let V : Set ↥(openInt P) := Subtype.val ⁻¹' (openInt P \ halfColSet P col)
      have hV_open : IsOpen V := hW_open.preimage continuous_subtype_val
      have hcont_on : ContinuousOn fromOpenInt V := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hid : Continuous (fun v : ↥V ↦
            (⟨v.1.1, openInt_subset_compl_centers P v.1.2⟩ : ↥(centers P)ᶜ)) :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        exact hid.congr fun v ↦ Subtype.ext (hfrom_out v.1 v.2.2).symm
      exact hcont_on.continuousAt (hV_open.mem_nhds hmem)
  let hComplOpenInt : ↥(centers P)ᶜ ≃ₜ ↥(openInt P) :=
    { toFun := toOpenInt
      invFun := fromOpenInt
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_to
      continuous_invFun := hcont_from }
  exact hComplOpenInt.trans (homeomorphOpenInt P hS).symm

/-! ### 2. Functoriality Under Bordered Surface Homeomorphisms -/

private def radialConeFun (φ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1)
    (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  if hz : (z : ℂ) = 0 then
    ⟨0, mem_closedBall_self zero_le_one⟩
  else
    let w : sphere (0 : ℂ) 1 :=
      ⟨(‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ),
        mem_sphere_zero_iff_norm.mpr (by
          have hpos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr hz
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
            inv_mul_cancel₀ hpos.ne'])⟩
    ⟨‖(z : ℂ)‖ • (φ w : ℂ),
      mem_closedBall_zero_iff.mpr (by
        have hφ : ‖(φ w : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp (φ w).2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hφ, mul_one]
        exact mem_closedBall_zero_iff.mp z.2)⟩

private lemma norm_radialConeFun (φ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1)
    (z : closedBall (0 : ℂ) 1) :
    ‖(radialConeFun φ z : ℂ)‖ = ‖(z : ℂ)‖ := by
  by_cases hz : (z : ℂ) = 0
  · simp [radialConeFun, hz]
  · simp only [radialConeFun, hz, ↓reduceDIte]
    have hφ : ∀ w : sphere (0 : ℂ) 1, ‖(φ w : ℂ)‖ = 1 :=
      fun w ↦ mem_sphere_zero_iff_norm.mp (φ w).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hφ, mul_one]

private lemma radialConeFun_zero (φ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1) :
    radialConeFun φ ⟨0, mem_closedBall_self zero_le_one⟩ =
      ⟨0, mem_closedBall_self zero_le_one⟩ := by
  simp [radialConeFun]

private lemma radialConeFun_of_mem_sphere (φ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1)
    (z : closedBall (0 : ℂ) 1) (hz : (z : ℂ) ∈ sphere (0 : ℂ) 1) :
    (radialConeFun φ z : ℂ) = (φ ⟨z.1, hz⟩ : ℂ) := by
  have hnorm : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hne : (z : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  simp only [radialConeFun, hne, ↓reduceDIte, hnorm, one_smul]
  congr 2
  apply Subtype.ext
  simp

private lemma radialConeFun_left_inv (φ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1)
    (z : closedBall (0 : ℂ) 1) :
    radialConeFun φ.symm (radialConeFun φ z) = z := by
  by_cases hz : (z : ℂ) = 0
  · apply Subtype.ext
    have hz_eq : z = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hz
    rw [hz_eq, radialConeFun_zero, radialConeFun_zero]
  · have hpos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr hz
    have hnorm_fz : ‖(radialConeFun φ z : ℂ)‖ = ‖(z : ℂ)‖ := norm_radialConeFun φ z
    have hfz_ne : (radialConeFun φ z : ℂ) ≠ 0 :=
      norm_pos_iff.mp (hnorm_fz.symm ▸ hpos)
    let w : sphere (0 : ℂ) 1 :=
      ⟨(‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
            inv_mul_cancel₀ hpos.ne'])⟩
    have hfz_val : (radialConeFun φ z : ℂ) = ‖(z : ℂ)‖ • (φ w : ℂ) := by
      simp only [radialConeFun, hz, ↓reduceDIte]
      rfl
    have hunit : (⟨(‖(radialConeFun φ z : ℂ)‖⁻¹ : ℝ) • (radialConeFun φ z : ℂ),
        mem_sphere_zero_iff_norm.mpr (by
          have hpos' : 0 < ‖(radialConeFun φ z : ℂ)‖ := norm_pos_iff.mpr hfz_ne
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos'),
            inv_mul_cancel₀ hpos'.ne'])⟩ : sphere (0 : ℂ) 1) = φ w := by
      apply Subtype.ext
      change (‖(radialConeFun φ z : ℂ)‖⁻¹ : ℝ) • (radialConeFun φ z : ℂ) = (φ w : ℂ)
      rw [hnorm_fz, hfz_val, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    apply Subtype.ext
    rw [radialConeFun, dite_eq_right (fun h ↦ (hfz_ne h).elim)]
    change ‖(radialConeFun φ z : ℂ)‖ • (φ.symm _ : ℂ) = (z : ℂ)
    rw [hunit, Homeomorph.symm_apply_apply, hnorm_fz]
    change ‖(z : ℂ)‖ • ((‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ)) = (z : ℂ)
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private lemma continuous_radialConeFun (φ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1) :
    Continuous (radialConeFun φ) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : (z₀ : ℂ) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun z hz ↦ ?_⟩
    have hz₀_eq : z₀ = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hz₀
    rw [hz₀_eq] at hz ⊢
    rw [radialConeFun_zero]
    change dist (radialConeFun φ z : ℂ) 0 < ε
    rw [dist_zero_right, norm_radialConeFun]
    simpa [Subtype.dist_eq, dist_zero_right] using hz
  · let U : Set (closedBall (0 : ℂ) 1) := {z | (z : ℂ) ≠ 0}
    have hU_open : IsOpen U := isOpen_ne.preimage continuous_subtype_val
    have hcont_on : ContinuousOn (radialConeFun φ) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      let g : ↥U → closedBall (0 : ℂ) 1 := fun u ↦
        let w : sphere (0 : ℂ) 1 :=
          ⟨(‖(u.1 : ℂ)‖⁻¹ : ℝ) • (u.1 : ℂ),
            mem_sphere_zero_iff_norm.mpr (by
              have hpos : 0 < ‖(u.1 : ℂ)‖ := norm_pos_iff.mpr u.2
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
                inv_mul_cancel₀ hpos.ne'])⟩
        ⟨‖(u.1 : ℂ)‖ • (φ w : ℂ),
          mem_closedBall_zero_iff.mpr (by
            have hφ : ‖(φ w : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp (φ w).2
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hφ, mul_one]
            exact mem_closedBall_zero_iff.mp u.1.2)⟩
      have hw_cont : Continuous (fun u : ↥U ↦
          (⟨(‖(u.1 : ℂ)‖⁻¹ : ℝ) • (u.1 : ℂ),
            mem_sphere_zero_iff_norm.mpr (by
              have hpos : 0 < ‖(u.1 : ℂ)‖ := norm_pos_iff.mpr u.2
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
                inv_mul_cancel₀ hpos.ne'])⟩ : sphere (0 : ℂ) 1)) :=
        Continuous.subtype_mk
          ((((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
            (fun u ↦ norm_ne_zero_iff.mpr u.2)).smul
            (continuous_subtype_val.comp continuous_subtype_val))) _
      have hg_cont : Continuous g :=
        Continuous.subtype_mk
          ((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).smul
            (continuous_subtype_val.comp (φ.continuous.comp hw_cont))) _
      exact hg_cont.congr fun u ↦ by
        change g u = radialConeFun φ u.1
        have hu : (u.1 : ℂ) ≠ 0 := u.2
        simp only [g, radialConeFun, hu, ↓reduceDIte]
    exact hcont_on.continuousAt (hU_open.mem_nhds hz₀)

private def radialConeHomeomorph (φ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun := radialConeFun φ
  invFun := radialConeFun φ.symm
  left_inv := radialConeFun_left_inv φ
  right_inv := radialConeFun_left_inv φ.symm
  continuous_toFun := continuous_radialConeFun φ
  continuous_invFun := continuous_radialConeFun φ.symm

private def bndHomeomorph {S₁ : Type u} {S₂ : Type v}
    [TopologicalSpace S₁] [TopologicalSpace S₂]
    {P : CompactBorderedSubsurface S₁} {Q : CompactBorderedSubsurface S₂}
    (e : ↥P.carrier ≃ₜ ↥Q.carrier) :
    TopologicalSpace.manifoldBoundary2 ↥P.carrier ≃ₜ
      TopologicalSpace.manifoldBoundary2 ↥Q.carrier where
  toFun b := ⟨e b.1, (e.mem_manifoldBoundary2_iff b.1).mpr b.2⟩
  invFun b := ⟨e.symm b.1, (e.symm.mem_manifoldBoundary2_iff b.1).mpr b.2⟩
  left_inv b := Subtype.ext (e.symm_apply_apply b.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _

private def connectedComponentsHomeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ₜ ConnectedComponents Y where
  toFun := (ConnectedComponents.continuous_coe.comp e.continuous).connectedComponentsLift
  invFun := (ConnectedComponents.continuous_coe.comp e.symm.continuous).connectedComponentsLift
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsLift_apply_coe, Function.comp_apply,
      Continuous.connectedComponentsLift_apply_coe, Function.comp_apply, e.symm_apply_apply]
  right_inv c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsLift_apply_coe, Function.comp_apply,
      Continuous.connectedComponentsLift_apply_coe, Function.comp_apply, e.apply_symm_apply]
  continuous_toFun :=
    (ConnectedComponents.continuous_coe.comp e.continuous).connectedComponentsLift_continuous
  continuous_invFun :=
    (ConnectedComponents.continuous_coe.comp e.symm.continuous).connectedComponentsLift_continuous

private lemma connectedComponentsHomeomorph_mk {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    connectedComponentsHomeomorph e (ConnectedComponents.mk x) =
      ConnectedComponents.mk (e x) :=
  Continuous.connectedComponentsLift_apply_coe
    (ConnectedComponents.continuous_coe.comp e.continuous) x

private def bndCompSubHomeomorph {S₁ : Type u} {S₂ : Type v}
    [TopologicalSpace S₁] [TopologicalSpace S₂]
    {P : CompactBorderedSubsurface S₁} {Q : CompactBorderedSubsurface S₂}
    (e : ↥P.carrier ≃ₜ ↥Q.carrier) (c : BndComp P) :
    ↥((ConnectedComponents.mk : _ → _) ⁻¹' {c}) ≃ₜ
      ↥((ConnectedComponents.mk : _ → _) ⁻¹'
        {connectedComponentsHomeomorph (bndHomeomorph e) c}) where
  toFun b :=
    ⟨bndHomeomorph e b.1, by
      change ConnectedComponents.mk (bndHomeomorph e b.1) =
        connectedComponentsHomeomorph (bndHomeomorph e) c
      rw [← connectedComponentsHomeomorph_mk]
      exact congrArg (connectedComponentsHomeomorph (bndHomeomorph e)) b.2⟩
  invFun b :=
    ⟨(bndHomeomorph e).symm b.1, by
      change ConnectedComponents.mk ((bndHomeomorph e).symm b.1) = c
      apply (connectedComponentsHomeomorph (bndHomeomorph e)).injective
      rw [connectedComponentsHomeomorph_mk, Homeomorph.apply_symm_apply]
      exact b.2⟩
  left_inv b := Subtype.ext ((bndHomeomorph e).symm_apply_apply b.1)
  right_inv b := Subtype.ext ((bndHomeomorph e).apply_symm_apply b.1)
  continuous_toFun :=
    Continuous.subtype_mk ((bndHomeomorph e).continuous.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk ((bndHomeomorph e).symm.continuous.comp continuous_subtype_val) _

private def inducedCircleHomeomorph {S₁ : Type u} {S₂ : Type v}
    [TopologicalSpace S₁] [TopologicalSpace S₂]
    {P : CompactBorderedSubsurface S₁} {Q : CompactBorderedSubsurface S₂}
    (e : ↥P.carrier ≃ₜ ↥Q.carrier) (c : BndComp P) :
    sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
  (bndCircleEquiv P c).trans
    ((bndCompSubHomeomorph e c).trans
      (bndCircleEquiv Q (connectedComponentsHomeomorph (bndHomeomorph e) c)).symm)

private def capDisksHomeomorph {S₁ : Type u} {S₂ : Type v}
    [TopologicalSpace S₁] [TopologicalSpace S₂]
    {P : CompactBorderedSubsurface S₁} {Q : CompactBorderedSubsurface S₂}
    (e : ↥P.carrier ≃ₜ ↥Q.carrier) :
    (BndComp P × closedBall (0 : ℂ) 1) ≃ₜ (BndComp Q × closedBall (0 : ℂ) 1) where
  toFun p :=
    (connectedComponentsHomeomorph (bndHomeomorph e) p.1,
      radialConeHomeomorph (inducedCircleHomeomorph e p.1) p.2)
  invFun q :=
    ((connectedComponentsHomeomorph (bndHomeomorph e)).symm q.1,
      (radialConeHomeomorph
        (inducedCircleHomeomorph e
          ((connectedComponentsHomeomorph (bndHomeomorph e)).symm q.1))).symm q.2)
  left_inv := fun ⟨c, z⟩ ↦ by
    dsimp only
    have hc : (connectedComponentsHomeomorph (bndHomeomorph e)).symm
        (connectedComponentsHomeomorph (bndHomeomorph e) c) = c :=
      (connectedComponentsHomeomorph (bndHomeomorph e)).symm_apply_apply c
    refine Prod.ext hc ?_
    rw [hc]
    exact (radialConeHomeomorph (inducedCircleHomeomorph e c)).symm_apply_apply z
  right_inv := fun ⟨c', z'⟩ ↦ by
    dsimp only
    have hc := (connectedComponentsHomeomorph (bndHomeomorph e)).apply_symm_apply c'
    refine Prod.ext hc ?_
    exact (radialConeHomeomorph
      (inducedCircleHomeomorph e
        ((connectedComponentsHomeomorph (bndHomeomorph e)).symm c'))).apply_symm_apply z'
  continuous_toFun := by
    have : LocallyConnectedSpace (TopologicalSpace.manifoldBoundary2 ↥P.carrier) :=
      CompactBorderedSubsurface.locallyConnectedSpace_manifoldBoundary2 P.isSurfaceWithBoundary
    have : DiscreteTopology (BndComp P) :=
      inferInstanceAs (DiscreteTopology (ConnectedComponents _))
    refine continuous_prod_of_discrete_left.mpr fun c ↦ ?_
    dsimp only
    exact continuous_const.prodMk (radialConeHomeomorph (inducedCircleHomeomorph e c)).continuous
  continuous_invFun := by
    have : LocallyConnectedSpace (TopologicalSpace.manifoldBoundary2 ↥Q.carrier) :=
      CompactBorderedSubsurface.locallyConnectedSpace_manifoldBoundary2 Q.isSurfaceWithBoundary
    have : DiscreteTopology (BndComp Q) :=
      inferInstanceAs (DiscreteTopology (ConnectedComponents _))
    refine continuous_prod_of_discrete_left.mpr fun c' ↦ ?_
    dsimp only
    exact continuous_const.prodMk
      (radialConeHomeomorph
        (inducedCircleHomeomorph e
          ((connectedComponentsHomeomorph (bndHomeomorph e)).symm c'))).symm.continuous

private def capPreHomeomorph {S₁ : Type u} {S₂ : Type v}
    [TopologicalSpace S₁] [TopologicalSpace S₂]
    {P : CompactBorderedSubsurface S₁} {Q : CompactBorderedSubsurface S₂}
    (e : ↥P.carrier ≃ₜ ↥Q.carrier) :
    CapPre P ≃ₜ CapPre Q :=
  e.sumCongr (capDisksHomeomorph e)

private lemma capPreHomeomorph_inl {S₁ : Type u} {S₂ : Type v}
    [TopologicalSpace S₁] [TopologicalSpace S₂]
    {P : CompactBorderedSubsurface S₁} {Q : CompactBorderedSubsurface S₂}
    (e : ↥P.carrier ≃ₜ ↥Q.carrier) (p : ↥P.carrier) :
    capPreHomeomorph e (Sum.inl p) = Sum.inl (e p) := rfl

private lemma capPreHomeomorph_inr {S₁ : Type u} {S₂ : Type v}
    [TopologicalSpace S₁] [TopologicalSpace S₂]
    {P : CompactBorderedSubsurface S₁} {Q : CompactBorderedSubsurface S₂}
    (e : ↥P.carrier ≃ₜ ↥Q.carrier) (c : BndComp P) (z : closedBall (0 : ℂ) 1) :
    capPreHomeomorph e (Sum.inr (c, z)) =
      Sum.inr (connectedComponentsHomeomorph (bndHomeomorph e) c,
        radialConeHomeomorph (inducedCircleHomeomorph e c) z) := rfl

private lemma capRel_capPreHomeomorph_iff {S₁ : Type u} {S₂ : Type v}
    [TopologicalSpace S₁] [TopologicalSpace S₂]
    {P : CompactBorderedSubsurface S₁} {Q : CompactBorderedSubsurface S₂}
    (e : ↥P.carrier ≃ₜ ↥Q.carrier) (a b : CapPre P) :
    CapRel Q (capPreHomeomorph e a) (capPreHomeomorph e b) ↔ CapRel P a b := by
  have hcross : ∀ (p : ↥P.carrier) (c : BndComp P) (z : closedBall (0 : ℂ) 1),
      (∃ hz' : (radialConeFun (inducedCircleHomeomorph e c) z : ℂ) ∈ sphere (0 : ℂ) 1,
        (bndCircleEquiv Q (connectedComponentsHomeomorph (bndHomeomorph e) c)
          ⟨(radialConeFun (inducedCircleHomeomorph e c) z : ℂ), hz'⟩).1.1 = e p) ↔
      (∃ hz : (z : ℂ) ∈ sphere (0 : ℂ) 1,
        (bndCircleEquiv P c ⟨(z : ℂ), hz⟩).1.1 = p) := by
    intro p c z
    constructor
    · rintro ⟨hz', hp'⟩
      have hz : (z : ℂ) ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm] at hz' ⊢
        rwa [norm_radialConeFun] at hz'
      refine ⟨hz, e.injective ?_⟩
      have hrad := radialConeFun_of_mem_sphere (inducedCircleHomeomorph e c) z hz
      have hpt : (⟨(radialConeFun (inducedCircleHomeomorph e c) z : ℂ), hz'⟩ : sphere (0 : ℂ) 1) =
          inducedCircleHomeomorph e c ⟨z.1, hz⟩ := Subtype.ext hrad
      rw [hpt] at hp'
      have heval : (bndCircleEquiv Q (connectedComponentsHomeomorph (bndHomeomorph e) c)
          (inducedCircleHomeomorph e c ⟨z.1, hz⟩)).1.1 = e (bndCircleEquiv P c ⟨z.1, hz⟩).1.1 := by
        dsimp only [inducedCircleHomeomorph, Homeomorph.trans_apply]
        rw [Homeomorph.apply_symm_apply]
        rfl
      rw [← heval]
      exact hp'
    · rintro ⟨hz, rfl⟩
      have hz' : (radialConeFun (inducedCircleHomeomorph e c) z : ℂ) ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_radialConeFun]
        exact mem_sphere_zero_iff_norm.mp hz
      refine ⟨hz', ?_⟩
      have hrad := radialConeFun_of_mem_sphere (inducedCircleHomeomorph e c) z hz
      have hpt : (⟨(radialConeFun (inducedCircleHomeomorph e c) z : ℂ), hz'⟩ : sphere (0 : ℂ) 1) =
          inducedCircleHomeomorph e c ⟨z.1, hz⟩ := Subtype.ext hrad
      rw [hpt]
      dsimp only [inducedCircleHomeomorph, Homeomorph.trans_apply]
      rw [Homeomorph.apply_symm_apply]
      rfl
  cases a with
  | inl p₁ =>
    cases b with
    | inl p₂ =>
      rw [capPreHomeomorph_inl, capPreHomeomorph_inl]
      change e p₁ = e p₂ ↔ p₁ = p₂
      exact e.injective.eq_iff
    | inr cz =>
      rcases cz with ⟨c, z⟩
      rw [capPreHomeomorph_inl, capPreHomeomorph_inr]
      exact hcross p₁ c z
  | inr cz₁ =>
    rcases cz₁ with ⟨c₁, z₁⟩
    cases b with
    | inl p₂ =>
      rw [capPreHomeomorph_inr, capPreHomeomorph_inl]
      exact hcross p₂ c₁ z₁
    | inr cz₂ =>
      rcases cz₂ with ⟨c₂, z₂⟩
      rw [capPreHomeomorph_inr, capPreHomeomorph_inr]
      change (connectedComponentsHomeomorph (bndHomeomorph e) c₁,
          radialConeHomeomorph (inducedCircleHomeomorph e c₁) z₁) =
        (connectedComponentsHomeomorph (bndHomeomorph e) c₂,
          radialConeHomeomorph (inducedCircleHomeomorph e c₂) z₂) ↔ (c₁, z₁) = (c₂, z₂)
      constructor
      · intro h
        have hc : c₁ = c₂ :=
          (connectedComponentsHomeomorph (bndHomeomorph e)).injective (congrArg Prod.fst h)
        subst hc
        have hz : z₁ = z₂ :=
          (radialConeHomeomorph (inducedCircleHomeomorph e c₁)).injective (congrArg Prod.snd h)
        exact Prod.ext rfl hz
      · intro h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rfl

/-- Any homeomorphism `e : ↥P.carrier ≃ₜ ↥Q.carrier` between compact bordered subsurfaces induces
a homeomorphism `CappedBorderedSurface P ≃ₜ CappedBorderedSurface Q` via radial cone extensions on
the capping disks. -/
def homeomorphOfBorderedHomeomorph {S₁ : Type u} {S₂ : Type v}
    [TopologicalSpace S₁] [TopologicalSpace S₂]
    {P : CompactBorderedSubsurface S₁} {Q : CompactBorderedSubsurface S₂}
    (e : ↥P.carrier ≃ₜ ↥Q.carrier) :
    CappedBorderedSurface P ≃ₜ CappedBorderedSurface Q where
  toFun x :=
    Quotient.lift (fun a ↦ mk Q (capPreHomeomorph e a))
      (fun a b hab ↦ (mk_eq_iff Q).mpr ((capRel_capPreHomeomorph_iff e a b).mpr hab))
      x.toQuot
  invFun y :=
    Quotient.lift (fun b ↦ mk P ((capPreHomeomorph e).symm b))
      (fun a b hab ↦ (mk_eq_iff P).mpr (by
        rw [← capRel_capPreHomeomorph_iff e, Homeomorph.apply_symm_apply,
          Homeomorph.apply_symm_apply]
        exact hab))
      y.toQuot
  left_inv x := by
    obtain ⟨a, rfl⟩ := mk_surjective P x
    change mk P ((capPreHomeomorph e).symm (capPreHomeomorph e a)) = mk P a
    rw [Homeomorph.symm_apply_apply]
  right_inv y := by
    obtain ⟨b, rfl⟩ := mk_surjective Q y
    change mk Q (capPreHomeomorph e ((capPreHomeomorph e).symm b)) = mk Q b
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := by
    rw [(isQuotientMap_mk P).continuous_iff]
    exact (isQuotientMap_mk Q).continuous.comp (capPreHomeomorph e).continuous
  continuous_invFun := by
    rw [(isQuotientMap_mk Q).continuous_iff]
    exact (isQuotientMap_mk P).continuous.comp (capPreHomeomorph e).symm.continuous

private lemma homeomorphOfBorderedHomeomorph_mk {S₁ : Type u} {S₂ : Type v}
    [TopologicalSpace S₁] [TopologicalSpace S₂]
    {P : CompactBorderedSubsurface S₁} {Q : CompactBorderedSubsurface S₂}
    (e : ↥P.carrier ≃ₜ ↥Q.carrier) (a : CapPre P) :
    homeomorphOfBorderedHomeomorph e (mk P a) = mk Q (capPreHomeomorph e a) := rfl

/-- The induced capped-surface homeomorphism `homeomorphOfBorderedHomeomorph e` maps the capping
disk centers `centers P` onto `centers Q`. -/
theorem homeomorphOfBorderedHomeomorph_image_centers {S₁ : Type u} {S₂ : Type v}
    [TopologicalSpace S₁] [TopologicalSpace S₂]
    {P : CompactBorderedSubsurface S₁} {Q : CompactBorderedSubsurface S₂}
    (e : ↥P.carrier ≃ₜ ↥Q.carrier) :
    homeomorphOfBorderedHomeomorph e '' centers P = centers Q := by
  ext y
  constructor
  · rintro ⟨x, ⟨c, rfl⟩, rfl⟩
    dsimp only
    rw [homeomorphOfBorderedHomeomorph_mk, capPreHomeomorph_inr]
    refine ⟨connectedComponentsHomeomorph (bndHomeomorph e) c, ?_⟩
    dsimp only
    congr 2
    exact Prod.ext rfl (radialConeFun_zero _).symm
  · rintro ⟨c', rfl⟩
    let c := (connectedComponentsHomeomorph (bndHomeomorph e)).symm c'
    refine ⟨mk P (Sum.inr (c, ⟨0, mem_closedBall_self zero_le_one⟩)), ⟨c, rfl⟩, ?_⟩
    rw [homeomorphOfBorderedHomeomorph_mk, capPreHomeomorph_inr]
    dsimp only
    congr 2
    exact Prod.ext ((connectedComponentsHomeomorph (bndHomeomorph e)).apply_symm_apply c')
      (radialConeFun_zero _)

end CappedBorderedSurface

end PaperLib
