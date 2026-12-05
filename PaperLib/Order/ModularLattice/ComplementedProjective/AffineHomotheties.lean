module

public import PaperLib.Order.ModularLattice.ComplementedProjective.AffineSpace

import Mathlib.Order.Grade

/-!
# Affine Homotheties in Higher-Rank Projective Geometries

This module proves the existence and uniqueness of affine homotheties (central dilatations fixing
an origin `o`) in the synthetic affine space obtained by removing a hyperplane (coatom) `H` from
a finite-dimensional irreducible projective geometry of rank greater than `3`.

## Main definitions

- `PaperLib.Order.ProjectiveGeometry.homothetyOfPoints`: the unique affine dilatation fixing an
  origin `o` and sending a point `a ≠ o` to a collinear point `b ≠ o`.

## Main results

- `PaperLib.Order.ProjectiveGeometry.homothety_apply_mem_line`: every dilatation fixing `o` maps
  every affine point `x` onto the projective line `G.line o x`.
- `PaperLib.Order.ProjectiveGeometry.exists_homothety_apply_eq`: existence of an affine homothety
  fixing `o` and sending `a` to `b` via a spatial pyramid argument in rank `> 3`.
- `PaperLib.Order.ProjectiveGeometry.existsUnique_homothety_apply_eq`: uniqueness and existence of
  such a homothety.
- `PaperLib.Order.ProjectiveGeometry.homothetyOfPoints_apply_origin`,
  `PaperLib.Order.ProjectiveGeometry.homothetyOfPoints_apply`,
  `PaperLib.Order.ProjectiveGeometry.eq_homothetyOfPoints`,
  `PaperLib.Order.ProjectiveGeometry.homothetyOfPoints_self`, and
  `PaperLib.Order.ProjectiveGeometry.homothetyOfPoints_inv`: equational API for
  `homothetyOfPoints`.

## References

- Emil Artin, *Geometric Algebra*, Interscience (1957), Ch. II.
- Claude-Alain Faure and Alfred Frölicher, *Modern Projective Geometry*, Kluwer (2000), Ch. 6 & 10.
- Garrett Birkhoff, *Lattice Theory*, 3rd ed., AMS (1967), Ch. IV & VIII.
-/

public section

universe u

namespace PaperLib.Order.ProjectiveGeometry

private abbrev PG (P : Type u) := _root_.Order.ProjectiveGeometry P

private abbrev Sub {P : Type u} (G : PG P) := _root_.Order.ProjectiveGeometry.Subspace G

private abbrev atom {P : Type u} {G : PG P} (p : P) : Sub G :=
  _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p

section BasicHelpers

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}

/-- Every dilatation fixing an affine origin `o` maps any affine point `x` onto `G.line o x`. -/
theorem homothety_apply_mem_line
    [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]
    {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}
    {δ : AffineDilatation hH} {o : AffinePoint G H} (ho : δ o = o)
    (x : AffinePoint G H) :
    (δ x).1 ∈ G.line o.1 x.1 := by
  by_cases hox : o = x
  · subst hox
    rw [ho]
    exact G.mem_line_left o.1 o.1
  · have hmem := δ.map_mem_line hox
    rwa [ho, line_eq_line_affineDir hH hox] at hmem

private lemma val_ne {H : Sub G} {a b : AffinePoint G H} (hab : a ≠ b) : a.1 ≠ b.1 :=
  fun h ↦ hab (Subtype.ext h)

private lemma ne_left_of_notMem_line {H : Sub G} {o a x : AffinePoint G H}
    (hx : x.1 ∉ G.line o.1 a.1) : o ≠ x :=
  fun h ↦ hx (h ▸ G.mem_line_left o.1 a.1)

private lemma ne_right_of_notMem_line {H : Sub G} {o a x : AffinePoint G H}
    (hx : x.1 ∉ G.line o.1 a.1) : a ≠ x :=
  fun h ↦ hx (h ▸ G.mem_line_right o.1 a.1)

private lemma eq_of_mem_line_hyperplane {H : Sub G} {x c p : P}
    (hx : x ∉ H) (hc : c ∈ H) (hp : p ∈ H) (hmem : p ∈ G.line x c) : p = c := by
  by_contra hpc
  have hxc : x ≠ c := fun h ↦ hx (h ▸ hc)
  have hline : G.line p c = G.line x c :=
    G.line_eq_of_mem_of_ne hxc hmem (G.mem_line_right x c) hpc
  exact hx (H.line_mem hp hc (hline ▸ G.mem_line_left x c))

private lemma line_eq_of_mem_affine {H : Sub G} {o a b : AffinePoint G H}
    (hoa : o ≠ a) (hob : o ≠ b) (hb : b.1 ∈ G.line o.1 a.1) :
    G.line o.1 b.1 = G.line o.1 a.1 :=
  G.line_eq_of_mem (val_ne hoa) hb (val_ne hob).symm

private lemma mem_line_swap_right {H : Sub G} {o a b : AffinePoint G H}
    (hoa : o ≠ a) (hob : o ≠ b) (hb : b.1 ∈ G.line o.1 a.1) :
    a.1 ∈ G.line o.1 b.1 := by
  rw [line_eq_of_mem_affine hoa hob hb]
  exact G.mem_line_right o.1 a.1

private lemma mem_atom_sup {p q r : P} :
    r ∈ atom (G := G) p ⊔ atom (G := G) q ↔ r ∈ G.line p q :=
  _root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint p q r

private lemma atom_le_iff {p : P} {U : Sub G} : atom (G := G) p ≤ U ↔ p ∈ U :=
  _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff p U

private lemma mem_atom_self (p : P) : p ∈ atom (G := G) p :=
  (_root_.Order.ProjectiveGeometry.Subspace.mem_atomOfPoint p p).mpr rfl

private lemma left_mem_sup_atom (p q : P) : p ∈ atom (G := G) p ⊔ atom (G := G) q :=
  mem_atom_sup.mpr (G.mem_line_left p q)

private lemma right_mem_sup_atom (p q : P) : q ∈ atom (G := G) p ⊔ atom (G := G) q :=
  mem_atom_sup.mpr (G.mem_line_right p q)

private lemma notMem_line_left_of_notMem_plane {H : Sub G} {o a x y : AffinePoint G H}
    (hy : y.1 ∉ atom (G := G) o.1 ⊔ atom (G := G) a.1 ⊔ atom (G := G) x.1) :
    y.1 ∉ G.line o.1 a.1 :=
  fun hm ↦ hy ((le_sup_left : atom o.1 ⊔ atom a.1 ≤ _) (mem_atom_sup.mpr hm))

private lemma notMem_line_ox_of_notMem_plane {H : Sub G} {o a x y : AffinePoint G H}
    (hy : y.1 ∉ atom (G := G) o.1 ⊔ atom (G := G) a.1 ⊔ atom (G := G) x.1) :
    y.1 ∉ G.line o.1 x.1 := fun hm ↦ by
  have hoW : o.1 ∈ atom (G := G) o.1 ⊔ atom (G := G) a.1 ⊔ atom (G := G) x.1 :=
    (le_sup_left : atom o.1 ⊔ atom a.1 ≤ _) (left_mem_sup_atom o.1 a.1)
  have hxW : x.1 ∈ atom (G := G) o.1 ⊔ atom (G := G) a.1 ⊔ atom (G := G) x.1 :=
    (le_sup_right : atom x.1 ≤ _) (mem_atom_self x.1)
  exact hy ((atom (G := G) o.1 ⊔ atom (G := G) a.1 ⊔ atom (G := G) x.1).line_mem hoW hxW hm)

private lemma notMem_line_other_of_mem {H : Sub G} {o a z x : AffinePoint G H}
    (hoa : o ≠ a) (hz : z.1 ∉ G.line o.1 a.1) (hxo : x ≠ o) (hx_oa : x.1 ∈ G.line o.1 a.1) :
    x.1 ∉ G.line o.1 z.1 := fun hm ↦ by
  have hl1 : G.line o.1 x.1 = G.line o.1 a.1 := line_eq_of_mem_affine hoa hxo.symm hx_oa
  have hl2 : G.line o.1 x.1 = G.line o.1 z.1 :=
    line_eq_of_mem_affine (ne_left_of_notMem_line hz) hxo.symm hm
  exact hz (hl1 ▸ hl2 ▸ G.mem_line_right o.1 z.1)

end BasicHelpers

section HomPtConstruction

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

private lemma homPt_exists {H : Sub G} (hH : IsCoatom H)
    {o a b x : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hx : x.1 ∉ G.line o.1 a.1) :
    ∃! p : P, p ∈ G.line o.1 x.1 ∧
      p ∈ G.line b.1 (affineDir hH (ne_right_of_notMem_line hx)) := by
  have hox : o ≠ x := ne_left_of_notMem_line hx
  have hax : a ≠ x := ne_right_of_notMem_line hx
  let d : P := affineDir hH hax
  have hdH : d ∈ H := affineDir_mem_hyperplane hH hax
  have hbd : b.1 ≠ d := fun h ↦ b.2 (h ▸ hdH)
  let W : Sub G := atom o.1 ⊔ atom a.1 ⊔ atom x.1
  let L₁ : Sub G := atom o.1 ⊔ atom x.1
  let L₂ : Sub G := atom b.1 ⊔ atom d
  have hWrk : PaperLib.Order.rank W = 3 := rank_sup_three_eq_three (val_ne hoa) hx
  have hL₁rk : PaperLib.Order.rank L₁ = 2 := rank_sup_atomOfPoint_eq_two (val_ne hox)
  have hL₂rk : PaperLib.Order.rank L₂ = 2 := rank_sup_atomOfPoint_eq_two hbd
  have hL₁le : L₁ ≤ W :=
    sup_le (le_sup_left.trans le_sup_left) le_sup_right
  have hbW : b.1 ∈ W :=
    (le_sup_left : atom o.1 ⊔ atom a.1 ≤ W) (mem_atom_sup.mpr hb)
  have hdW : d ∈ W := by
    have haW : a.1 ∈ W := (le_sup_left : atom o.1 ⊔ atom a.1 ≤ W) (right_mem_sup_atom o.1 a.1)
    have hxW : x.1 ∈ W := (le_sup_right : atom x.1 ≤ W) (mem_atom_self x.1)
    exact W.line_mem haW hxW (affineDir_mem_line hH hax)
  have hL₂le : L₂ ≤ W := sup_le (atom_le_iff.mpr hbW) (atom_le_iff.mpr hdW)
  have hLne : L₁ ≠ L₂ := fun heq ↦ by
    have hbL₁ : b.1 ∈ L₁ := heq ▸ left_mem_sup_atom b.1 d
    have hb_ox : b.1 ∈ G.line o.1 x.1 := mem_atom_sup.mp hbL₁
    have hline : G.line o.1 b.1 = G.line o.1 x.1 := line_eq_of_mem_affine hox hob hb_ox
    have hline2 : G.line o.1 b.1 = G.line o.1 a.1 := line_eq_of_mem_affine hoa hob hb
    exact hx (hline2 ▸ hline ▸ G.mem_line_right o.1 x.1)
  obtain ⟨p, ⟨hp₁, hp₂⟩, huniq⟩ :=
    exists_unique_inter_of_rank_two_le_rank_three hWrk hL₁rk hL₂rk hL₁le hL₂le hLne
  refine ⟨p, ⟨mem_atom_sup.mp hp₁, mem_atom_sup.mp hp₂⟩, fun q ⟨hq₁, hq₂⟩ ↦
    huniq q ⟨mem_atom_sup.mpr hq₁, mem_atom_sup.mpr hq₂⟩⟩

private lemma homPt_notMem_H {H : Sub G} (hH : IsCoatom H)
    {o a b x : AffinePoint G H} (hoa : o ≠ a) (hx : x.1 ∉ G.line o.1 a.1)
    {p : P} (hp₁ : p ∈ G.line o.1 x.1)
    (hp₂ : p ∈ G.line b.1 (affineDir hH (ne_right_of_notMem_line hx))) :
    p ∉ H := by
  intro hpH
  have hox : o ≠ x := ne_left_of_notMem_line hx
  have hax : a ≠ x := ne_right_of_notMem_line hx
  have hp_ox : p = affineDir hH hox := eq_affineDir_of_mem hH hox hpH hp₁
  have hp_ax : p = affineDir hH hax :=
    eq_of_mem_line_hyperplane b.2 (affineDir_mem_hyperplane hH hax) hpH hp₂
  have hdir_eq : affineDir hH hox.symm = affineDir hH hax.symm := by
    rw [affineDir_comm hH hox, affineDir_comm hH hax, ← hp_ox, ← hp_ax]
  have ha_mem : a.1 ∈ G.line x.1 o.1 :=
    (collinear_iff_affineDir_eq hH hox.symm hax.symm).mpr hdir_eq.symm
  have hxa : G.line o.1 a.1 = G.line x.1 o.1 :=
    G.line_eq_of_mem_of_ne (val_ne hox.symm) (G.mem_line_right x.1 o.1) ha_mem (val_ne hoa)
  exact hx (hxa ▸ G.mem_line_left x.1 o.1)

/-- Local construction of the homothety image of `x ∉ G.line o a`. -/
private noncomputable def homPt {H : Sub G} (hH : IsCoatom H)
    {o a b x : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hx : x.1 ∉ G.line o.1 a.1) :
    AffinePoint G H :=
  let h := homPt_exists hH hoa hob hb hx
  ⟨Classical.choose h,
    homPt_notMem_H hH hoa hx (Classical.choose_spec h).1.1 (Classical.choose_spec h).1.2⟩

private lemma homPt_mem_line_ox {H : Sub G} (hH : IsCoatom H)
    {o a b x : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hx : x.1 ∉ G.line o.1 a.1) :
    (homPt hH hoa hob hb hx).1 ∈ G.line o.1 x.1 :=
  (Classical.choose_spec (homPt_exists hH hoa hob hb hx)).1.1

private lemma homPt_mem_line_bdir {H : Sub G} (hH : IsCoatom H)
    {o a b x : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hx : x.1 ∉ G.line o.1 a.1) :
    (homPt hH hoa hob hb hx).1 ∈
      G.line b.1 (affineDir hH (ne_right_of_notMem_line hx)) :=
  (Classical.choose_spec (homPt_exists hH hoa hob hb hx)).1.2

private lemma eq_homPt_of_mem_line_dir {H : Sub G} (hH : IsCoatom H)
    {o a b x y : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hx : x.1 ∉ G.line o.1 a.1)
    (hy₁ : y.1 ∈ G.line o.1 x.1)
    (hy₂ : y.1 ∈ G.line b.1 (affineDir hH (ne_right_of_notMem_line hx))) :
    y = homPt hH hoa hob hb hx :=
  Subtype.ext ((Classical.choose_spec (homPt_exists hH hoa hob hb hx)).2 y.1 ⟨hy₁, hy₂⟩)

private lemma homPt_congr_target {H : Sub G} (hH : IsCoatom H)
    {o a b₁ b₂ x : AffinePoint G H} (hoa : o ≠ a) (hob₁ : o ≠ b₁) (hob₂ : o ≠ b₂)
    (hb₁ : b₁.1 ∈ G.line o.1 a.1) (hb₂ : b₂.1 ∈ G.line o.1 a.1)
    (hx : x.1 ∉ G.line o.1 a.1) (hbeq : b₁ = b₂) :
    homPt hH hoa hob₁ hb₁ hx = homPt hH hoa hob₂ hb₂ hx := by
  apply eq_homPt_of_mem_line_dir hH hoa hob₂ hb₂ hx
  · exact homPt_mem_line_ox hH hoa hob₁ hb₁ hx
  · rw [← hbeq]
    exact homPt_mem_line_bdir hH hoa hob₁ hb₁ hx

private lemma homPt_ne_origin {H : Sub G} (hH : IsCoatom H)
    {o a b x : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hx : x.1 ∉ G.line o.1 a.1) :
    homPt hH hoa hob hb hx ≠ o := by
  intro heq
  have hax : a ≠ x := ne_right_of_notMem_line hx
  have ho_mem : o.1 ∈ G.line b.1 (affineDir hH hax) := by
    have h := homPt_mem_line_bdir hH hoa hob hb hx
    rwa [heq] at h
  have hbd : b.1 ≠ affineDir hH hax := fun h ↦ b.2 (h ▸ affineDir_mem_hyperplane hH hax)
  have hline : G.line b.1 o.1 = G.line b.1 (affineDir hH hax) :=
    G.line_eq_of_mem hbd ho_mem (val_ne hob.symm).symm
  have hd_mem : affineDir hH hax ∈ G.line o.1 b.1 := by
    rw [G.line_comm, hline]
    exact G.mem_line_right b.1 (affineDir hH hax)
  have hd_oa : affineDir hH hax ∈ G.line o.1 a.1 := by
    rwa [line_eq_of_mem_affine hoa hob hb] at hd_mem
  have hd_eq : affineDir hH hax = affineDir hH hoa :=
    eq_affineDir_of_mem hH hoa (affineDir_mem_hyperplane hH hax) hd_oa
  have hd_eq' : affineDir hH hax = affineDir hH hoa.symm := by
    rwa [affineDir_comm hH hoa]
  have hx_mem : x.1 ∈ G.line a.1 o.1 :=
    (collinear_iff_affineDir_eq hH hoa.symm hax).mpr hd_eq'
  exact hx (G.line_comm a.1 o.1 ▸ hx_mem)

private lemma homPt_ne_target {H : Sub G} (hH : IsCoatom H)
    {o a b x : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hx : x.1 ∉ G.line o.1 a.1) :
    b ≠ homPt hH hoa hob hb hx := by
  intro heq
  have hb_ox : b.1 ∈ G.line o.1 x.1 := by
    have h := homPt_mem_line_ox hH hoa hob hb hx
    rwa [← heq] at h
  have hox : o ≠ x := ne_left_of_notMem_line hx
  have hline1 : G.line o.1 b.1 = G.line o.1 x.1 := line_eq_of_mem_affine hox hob hb_ox
  have hline2 : G.line o.1 b.1 = G.line o.1 a.1 := line_eq_of_mem_affine hoa hob hb
  exact hx (hline2 ▸ hline1 ▸ G.mem_line_right o.1 x.1)

private lemma homPt_dir_target {H : Sub G} (hH : IsCoatom H)
    {o a b x : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hx : x.1 ∉ G.line o.1 a.1) :
    affineDir hH (homPt_ne_target hH hoa hob hb hx) =
      affineDir hH (ne_right_of_notMem_line hx) := by
  have hax : a ≠ x := ne_right_of_notMem_line hx
  have hbx' := homPt_ne_target hH hoa hob hb hx
  have hmem := homPt_mem_line_bdir hH hoa hob hb hx
  have hline : G.line b.1 (homPt hH hoa hob hb hx).1 = G.line b.1 (affineDir hH hax) :=
    G.line_eq_of_mem (fun h ↦ b.2 (h ▸ affineDir_mem_hyperplane hH hax)) hmem (val_ne hbx').symm
  exact (eq_affineDir_of_mem hH hbx' (affineDir_mem_hyperplane hH hax)
    (hline ▸ G.mem_line_right b.1 (affineDir hH hax))).symm

private lemma homPt_notMem_line_ob {H : Sub G} (hH : IsCoatom H)
    {o a b x : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hx : x.1 ∉ G.line o.1 a.1) :
    (homPt hH hoa hob hb hx).1 ∉ G.line o.1 b.1 := by
  intro hm
  have hm' : (homPt hH hoa hob hb hx).1 ∈ G.line o.1 a.1 := by
    rwa [line_eq_of_mem_affine hoa hob hb] at hm
  have hox : o ≠ x := ne_left_of_notMem_line hx
  have hox' : o ≠ homPt hH hoa hob hb hx := (homPt_ne_origin hH hoa hob hb hx).symm
  have hline1 : G.line o.1 (homPt hH hoa hob hb hx).1 = G.line o.1 x.1 :=
    line_eq_of_mem_affine hox hox' (homPt_mem_line_ox hH hoa hob hb hx)
  have hline2 : G.line o.1 (homPt hH hoa hob hb hx).1 = G.line o.1 a.1 :=
    line_eq_of_mem_affine hoa hox' hm'
  exact hx (hline2 ▸ hline1 ▸ G.mem_line_right o.1 x.1)

private lemma homPt_symm {H : Sub G} (hH : IsCoatom H)
    {o a b x : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hx : x.1 ∉ G.line o.1 a.1) :
    homPt hH hob hoa (mem_line_swap_right hoa hob hb)
      (homPt_notMem_line_ob hH hoa hob hb hx) = x := by
  symm
  apply eq_homPt_of_mem_line_dir hH hob hoa (mem_line_swap_right hoa hob hb)
    (homPt_notMem_line_ob hH hoa hob hb hx)
  · have hox : o ≠ x := ne_left_of_notMem_line hx
    have hox' : o ≠ homPt hH hoa hob hb hx := (homPt_ne_origin hH hoa hob hb hx).symm
    have hline : G.line o.1 (homPt hH hoa hob hb hx).1 = G.line o.1 x.1 :=
      line_eq_of_mem_affine hox hox' (homPt_mem_line_ox hH hoa hob hb hx)
    rw [hline]
    exact G.mem_line_right o.1 x.1
  · have hax : a ≠ x := ne_right_of_notMem_line hx
    have hdir : affineDir hH
        (ne_right_of_notMem_line (homPt_notMem_line_ob hH hoa hob hb hx)) =
        affineDir hH hax := homPt_dir_target hH hoa hob hb hx
    rw [hdir, line_eq_line_affineDir hH hax]
    exact G.mem_line_right a.1 x.1

end HomPtConstruction

section PyramidLemma

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

/-- **3D Spatial Pyramid Lemma**: if `x ∉ line(o, a)` and `y ∉ o ⊔ a ⊔ x`, then `homPt` preserves
the affine direction between `x` and `y`. -/
private lemma homPt_dir_eq_of_notMem_plane {H : Sub G} (hH : IsCoatom H)
    {o a b x y : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hx : x.1 ∉ G.line o.1 a.1)
    (hy : y.1 ∉ atom (G := G) o.1 ⊔ atom (G := G) a.1 ⊔ atom (G := G) x.1) :
    ∃ (hxy : x ≠ y)
      (hx'y' : homPt hH hoa hob hb hx ≠
        homPt hH hoa hob hb (notMem_line_left_of_notMem_plane hy)),
      affineDir hH hx'y' = affineDir hH hxy := by
  have hy' : y.1 ∉ G.line o.1 a.1 := notMem_line_left_of_notMem_plane hy
  let x' := homPt hH hoa hob hb hx
  let y' := homPt hH hoa hob hb hy'
  have hox : o ≠ x := ne_left_of_notMem_line hx
  have hoy : o ≠ y := ne_left_of_notMem_line hy'
  have hax : a ≠ x := ne_right_of_notMem_line hx
  have hay : a ≠ y := ne_right_of_notMem_line hy'
  have hxy : x ≠ y := fun h ↦ hy (h ▸ (le_sup_right : atom x.1 ≤ _) (mem_atom_self x.1))
  have hy_not_ox : y.1 ∉ G.line o.1 x.1 := notMem_line_ox_of_notMem_plane hy
  have hx'y' : x' ≠ y' := by
    intro heq
    have hox' : o ≠ x' := (homPt_ne_origin hH hoa hob hb hx).symm
    have hl1 : G.line o.1 x'.1 = G.line o.1 x.1 :=
      line_eq_of_mem_affine hox hox' (homPt_mem_line_ox hH hoa hob hb hx)
    have hl2 : G.line o.1 x'.1 = G.line o.1 y.1 :=
      line_eq_of_mem_affine hoy hox' (heq ▸ homPt_mem_line_ox hH hoa hob hb hy')
    exact hy_not_ox (hl1 ▸ hl2 ▸ G.mem_line_right o.1 y.1)
  refine ⟨hxy, hx'y', ?_⟩
  let dx : P := affineDir hH hax
  let dy : P := affineDir hH hay
  let dxy : P := affineDir hH hxy
  -- Rank-4 ambient subspace U = o ⊔ a ⊔ x ⊔ y
  let W₀ : Sub G := atom o.1 ⊔ atom a.1 ⊔ atom x.1
  let U : Sub G := W₀ ⊔ atom y.1
  have hW₀rk : PaperLib.Order.rank W₀ = 3 := rank_sup_three_eq_three (val_ne hoa) hx
  have hUrk : PaperLib.Order.rank U = 4 := by
    rw [rank_sup_atomOfPoint_of_notMem hy, hW₀rk]
  -- Plane W₁ = o ⊔ x ⊔ y ≤ U
  let W₁ : Sub G := atom o.1 ⊔ atom x.1 ⊔ atom y.1
  have hW₁rk : PaperLib.Order.rank W₁ = 3 := rank_sup_three_eq_three (val_ne hox) hy_not_ox
  have hW₁le : W₁ ≤ U := sup_le
    (sup_le ((le_sup_left.trans le_sup_left).trans le_sup_left) (le_sup_right.trans le_sup_left))
    le_sup_right
  -- Plane Paxy = a ⊔ x ⊔ y ≤ U and its hyperplane trace Paxy ⊓ H = dx ⊔ dy
  let Paxy : Sub G := atom a.1 ⊔ atom x.1 ⊔ atom y.1
  have hy_not_ax : y.1 ∉ G.line a.1 x.1 := fun hm ↦ by
    have haW : a.1 ∈ W₀ := (le_sup_left : atom o.1 ⊔ atom a.1 ≤ W₀) (right_mem_sup_atom o.1 a.1)
    have hxW : x.1 ∈ W₀ := (le_sup_right : atom x.1 ≤ W₀) (mem_atom_self x.1)
    exact hy (W₀.line_mem haW hxW hm)
  have hPaxy_rk : PaperLib.Order.rank Paxy = 3 := rank_sup_three_eq_three (val_ne hax) hy_not_ax
  have hdx_ne_dy : dx ≠ dy := fun heq ↦
    hy_not_ax ((collinear_iff_affineDir_eq hH hax hay).mpr heq.symm)
  have hPaxy_notH : ¬ Paxy ≤ H := fun hle ↦ a.2 (hle
    ((le_sup_left : atom a.1 ⊔ atom x.1 ≤ Paxy) (left_mem_sup_atom a.1 x.1)))
  have hPaxyH_rk : PaperLib.Order.rank (Paxy ⊓ H) = 2 := by
    have := rank_inf_coatom_add_one hH hPaxy_notH
    omega
  have hdx_Paxy : dx ∈ Paxy :=
    (le_sup_left : atom a.1 ⊔ atom x.1 ≤ Paxy) (mem_atom_sup.mpr (affineDir_mem_line hH hax))
  have hdy_Paxy : dy ∈ Paxy := by
    have haP : a.1 ∈ Paxy := (le_sup_left : atom a.1 ⊔ atom x.1 ≤ Paxy) (left_mem_sup_atom a.1 x.1)
    have hyP : y.1 ∈ Paxy := (le_sup_right : atom y.1 ≤ Paxy) (mem_atom_self y.1)
    exact Paxy.line_mem haP hyP (affineDir_mem_line hH hay)
  have hdxdy_le_PaxyH : atom dx ⊔ atom dy ≤ Paxy ⊓ H :=
    sup_le (atom_le_iff.mpr ⟨hdx_Paxy, affineDir_mem_hyperplane hH hax⟩)
      (atom_le_iff.mpr ⟨hdy_Paxy, affineDir_mem_hyperplane hH hay⟩)
  have hdxdy_eq_PaxyH : atom dx ⊔ atom dy = Paxy ⊓ H :=
    eq_of_le_of_rank_eq hdxdy_le_PaxyH
      ((rank_sup_atomOfPoint_eq_two hdx_ne_dy).trans hPaxyH_rk.symm)
  -- Plane W₂ = dx ⊔ dy ⊔ b ≤ U
  let W₂ : Sub G := atom dx ⊔ atom dy ⊔ atom b.1
  have hb_not_dxdy : b.1 ∉ G.line dx dy := fun hm ↦
    b.2 (H.line_mem (affineDir_mem_hyperplane hH hax) (affineDir_mem_hyperplane hH hay) hm)
  have hW₂rk : PaperLib.Order.rank W₂ = 3 := rank_sup_three_eq_three hdx_ne_dy hb_not_dxdy
  have hPaxy_le_U : Paxy ≤ U := sup_le
    (sup_le ((le_sup_right.trans le_sup_left).trans le_sup_left) (le_sup_right.trans le_sup_left))
    le_sup_right
  have hbU : b.1 ∈ U :=
    ((le_sup_left : atom o.1 ⊔ atom a.1 ≤ W₀).trans le_sup_left) (mem_atom_sup.mpr hb)
  have hW₂le : W₂ ≤ U :=
    sup_le (hdxdy_le_PaxyH.trans (inf_le_left.trans hPaxy_le_U)) (atom_le_iff.mpr hbU)
  -- W₁ ≠ W₂ because otherwise b ∈ W₁ implies a ∈ W₁ implies U ≤ W₁ (rank 4 ≤ 3)
  have hWne : W₁ ≠ W₂ := fun heq ↦ by
    have hbW₁ : b.1 ∈ W₁ := heq ▸ (le_sup_right : atom b.1 ≤ W₂) (mem_atom_self b.1)
    have hoW₁ : o.1 ∈ W₁ := (le_sup_left : atom o.1 ⊔ atom x.1 ≤ W₁) (left_mem_sup_atom o.1 x.1)
    have haW₁ : a.1 ∈ W₁ := W₁.line_mem hoW₁ hbW₁ (mem_line_swap_right hoa hob hb)
    have hUleW₁ : U ≤ W₁ := sup_le
      (sup_le (sup_le (le_sup_left.trans le_sup_left) (atom_le_iff.mpr haW₁))
        (le_sup_right.trans le_sup_left))
      le_sup_right
    have hrk := PaperLib.Order.rank_mono hUleW₁
    omega
  -- Modularity: rank (W₁ ⊓ W₂) = 2
  have hsup_ne : W₁ ≠ W₁ ⊔ W₂ := fun heq ↦ by
    have h21 : W₂ ≤ W₁ := le_sup_right.trans heq.symm.le
    exact hWne (eq_of_le_of_rank_eq h21 (hW₂rk.trans hW₁rk.symm)).symm
  have hsup_gt : 3 < PaperLib.Order.rank (W₁ ⊔ W₂) :=
    hW₁rk ▸ PaperLib.Order.rank_strictMono (le_sup_left.lt_of_ne hsup_ne)
  have hsup_le_rk : PaperLib.Order.rank (W₁ ⊔ W₂) ≤ 4 :=
    hUrk ▸ PaperLib.Order.rank_mono (sup_le hW₁le hW₂le)
  have hmod := rank_sup_add_rank_inf W₁ W₂
  have hinf_rk : PaperLib.Order.rank (W₁ ⊓ W₂) = 2 := by omega
  -- Show x', y', dxy ∈ W₁ ⊓ W₂
  have hx'W₁ : x'.1 ∈ W₁ :=
    (le_sup_left : atom o.1 ⊔ atom x.1 ≤ W₁) (mem_atom_sup.mpr (homPt_mem_line_ox hH hoa hob hb hx))
  have hx'W₂ : x'.1 ∈ W₂ := by
    have hbW₂ : b.1 ∈ W₂ := (le_sup_right : atom b.1 ≤ W₂) (mem_atom_self b.1)
    have hdxW₂ : dx ∈ W₂ := (le_sup_left : atom dx ⊔ atom dy ≤ W₂) (left_mem_sup_atom dx dy)
    exact W₂.line_mem hbW₂ hdxW₂ (homPt_mem_line_bdir hH hoa hob hb hx)
  have hy'W₁ : y'.1 ∈ W₁ := by
    have hoW₁ : o.1 ∈ W₁ := (le_sup_left : atom o.1 ⊔ atom x.1 ≤ W₁) (left_mem_sup_atom o.1 x.1)
    have hyW₁ : y.1 ∈ W₁ := (le_sup_right : atom y.1 ≤ W₁) (mem_atom_self y.1)
    exact W₁.line_mem hoW₁ hyW₁ (homPt_mem_line_ox hH hoa hob hb hy')
  have hy'W₂ : y'.1 ∈ W₂ := by
    have hbW₂ : b.1 ∈ W₂ := (le_sup_right : atom b.1 ≤ W₂) (mem_atom_self b.1)
    have hdyW₂ : dy ∈ W₂ := (le_sup_left : atom dx ⊔ atom dy ≤ W₂) (right_mem_sup_atom dx dy)
    exact W₂.line_mem hbW₂ hdyW₂ (homPt_mem_line_bdir hH hoa hob hb hy')
  have hdxy_W₁ : dxy ∈ W₁ := by
    have hxW₁ : x.1 ∈ W₁ := (le_sup_left : atom o.1 ⊔ atom x.1 ≤ W₁) (right_mem_sup_atom o.1 x.1)
    have hyW₁ : y.1 ∈ W₁ := (le_sup_right : atom y.1 ≤ W₁) (mem_atom_self y.1)
    exact W₁.line_mem hxW₁ hyW₁ (affineDir_mem_line hH hxy)
  have hdxy_W₂ : dxy ∈ W₂ := by
    have hxP : x.1 ∈ Paxy := (le_sup_left : atom a.1 ⊔ atom x.1 ≤ Paxy) (right_mem_sup_atom a.1 x.1)
    have hyP : y.1 ∈ Paxy := (le_sup_right : atom y.1 ≤ Paxy) (mem_atom_self y.1)
    have hdxy_PaxyH : dxy ∈ Paxy ⊓ H := ⟨Paxy.line_mem hxP hyP (affineDir_mem_line hH hxy),
      affineDir_mem_hyperplane hH hxy⟩
    exact (le_sup_left : atom dx ⊔ atom dy ≤ W₂) (hdxdy_eq_PaxyH.symm ▸ hdxy_PaxyH)
  -- Conclude W₁ ⊓ W₂ = atom x' ⊔ atom y', hence dxy ∈ line x' y'
  have hx'y'_le : atom x'.1 ⊔ atom y'.1 ≤ W₁ ⊓ W₂ :=
    sup_le (atom_le_iff.mpr ⟨hx'W₁, hx'W₂⟩) (atom_le_iff.mpr ⟨hy'W₁, hy'W₂⟩)
  have hx'y'_eq : atom x'.1 ⊔ atom y'.1 = W₁ ⊓ W₂ :=
    eq_of_le_of_rank_eq hx'y'_le ((rank_sup_atomOfPoint_eq_two (val_ne hx'y')).trans hinf_rk.symm)
  have hdxy_line : dxy ∈ G.line x'.1 y'.1 :=
    mem_atom_sup.mp (hx'y'_eq.symm ▸ (⟨hdxy_W₁, hdxy_W₂⟩ : dxy ∈ W₁ ⊓ W₂))
  exact (eq_affineDir_of_mem hH hx'y' (affineDir_mem_hyperplane hH hxy) hdxy_line).symm

/-- When `y ∉ o ⊔ a ⊔ x`, computing the image of `y` via reference `(o, a, b)` coincides with
computing it via reference `(o, x, homPt (o, a, b) x)`. -/
private lemma homPt_eq_homPt_of_notMem_plane {H : Sub G} (hH : IsCoatom H)
    {o a b x y : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hx : x.1 ∉ G.line o.1 a.1)
    (hy : y.1 ∉ atom (G := G) o.1 ⊔ atom (G := G) a.1 ⊔ atom (G := G) x.1) :
    homPt hH hoa hob hb (notMem_line_left_of_notMem_plane hy) =
      homPt hH (ne_left_of_notMem_line hx)
        (homPt_ne_origin hH hoa hob hb hx).symm
        (homPt_mem_line_ox hH hoa hob hb hx)
        (notMem_line_ox_of_notMem_plane hy) := by
  obtain ⟨_, hx'y', hdir⟩ := homPt_dir_eq_of_notMem_plane hH hoa hob hb hx hy
  apply eq_homPt_of_mem_line_dir
  · exact homPt_mem_line_ox hH hoa hob hb (notMem_line_left_of_notMem_plane hy)
  · rw [← hdir, line_eq_line_affineDir hH hx'y']
    exact G.mem_line_right _ _

/-- **General Independence Lemma**: for any `z ∉ G.line o a` with `z' = homPt (o, a, b) z` and
any `x ∉ G.line o a ∪ G.line o z`, computing the image of `x` from `(o, a, b)` equals computing
it from `(o, z, z')`. -/
private lemma homPt_eq_homPt_general (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H)
    {o a b z x : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hz : z.1 ∉ G.line o.1 a.1)
    (hx_oa : x.1 ∉ G.line o.1 a.1) (hx_oz : x.1 ∉ G.line o.1 z.1) :
    homPt hH hoa hob hb hx_oa =
      homPt hH (ne_left_of_notMem_line hz)
        (homPt_ne_origin hH hoa hob hb hz).symm
        (homPt_mem_line_ox hH hoa hob hb hz)
        hx_oz := by
  by_cases hx_plane : x.1 ∉ atom (G := G) o.1 ⊔ atom (G := G) a.1 ⊔ atom (G := G) z.1
  · exact homPt_eq_homPt_of_notMem_plane hH hoa hob hb hz hx_plane
  · push Not at hx_plane
    let W : Sub G := atom o.1 ⊔ atom a.1 ⊔ atom z.1
    have hWrk : PaperLib.Order.rank W = 3 := rank_sup_three_eq_three (val_ne hoa) hz
    obtain ⟨w₀, hw₀H, hw₀W⟩ := exists_notMem_coatom_and_notMem hG hH (hWrk.symm ▸ hht)
    let w : AffinePoint G H := ⟨w₀, hw₀H⟩
    have hw_not_W : w.1 ∉ W := hw₀W
    have hw_not_oa : w.1 ∉ G.line o.1 a.1 := notMem_line_left_of_notMem_plane hw_not_W
    have hw_not_oz : w.1 ∉ G.line o.1 z.1 := notMem_line_ox_of_notMem_plane hw_not_W
    have hw_eq := homPt_eq_homPt_of_notMem_plane hH hoa hob hb hz hw_not_W
    have hx_not_oaw : x.1 ∉ atom (G := G) o.1 ⊔ atom (G := G) a.1 ⊔ atom (G := G) w.1 := by
      intro hx_in
      let P₁ : Sub G := atom o.1 ⊔ atom a.1 ⊔ atom x.1
      let P₂ : Sub G := atom o.1 ⊔ atom a.1 ⊔ atom w.1
      have hP₁rk : PaperLib.Order.rank P₁ = 3 := rank_sup_three_eq_three (val_ne hoa) hx_oa
      have hP₂rk : PaperLib.Order.rank P₂ = 3 := rank_sup_three_eq_three (val_ne hoa) hw_not_oa
      have hP₁eqP₂ : P₁ = P₂ :=
        eq_of_le_of_rank_eq (sup_le le_sup_left (atom_le_iff.mpr hx_in)) (hP₁rk.trans hP₂rk.symm)
      have hP₁leW : P₁ ≤ W := sup_le le_sup_left (atom_le_iff.mpr hx_plane)
      exact hw_not_W (hP₁leW (hP₁eqP₂ ▸ (le_sup_right : atom w.1 ≤ P₂) (mem_atom_self w.1)))
    have hx_not_ozw : x.1 ∉ atom (G := G) o.1 ⊔ atom (G := G) z.1 ⊔ atom (G := G) w.1 := by
      intro hx_in
      have hoz : o ≠ z := ne_left_of_notMem_line hz
      let P₁ : Sub G := atom o.1 ⊔ atom z.1 ⊔ atom x.1
      let P₂ : Sub G := atom o.1 ⊔ atom z.1 ⊔ atom w.1
      have hP₁rk : PaperLib.Order.rank P₁ = 3 := rank_sup_three_eq_three (val_ne hoz) hx_oz
      have hP₂rk : PaperLib.Order.rank P₂ = 3 := rank_sup_three_eq_three (val_ne hoz) hw_not_oz
      have hP₁eqP₂ : P₁ = P₂ :=
        eq_of_le_of_rank_eq (sup_le le_sup_left (atom_le_iff.mpr hx_in)) (hP₁rk.trans hP₂rk.symm)
      have hP₁leW : P₁ ≤ W :=
        sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right) (atom_le_iff.mpr hx_plane)
      exact hw_not_W (hP₁leW (hP₁eqP₂ ▸ (le_sup_right : atom w.1 ≤ P₂) (mem_atom_self w.1)))
    have h1 := homPt_eq_homPt_of_notMem_plane hH hoa hob hb hw_not_oa hx_not_oaw
    have h2 := homPt_eq_homPt_of_notMem_plane hH (ne_left_of_notMem_line hz)
      (homPt_ne_origin hH hoa hob hb hz).symm
      (homPt_mem_line_ox hH hoa hob hb hz)
      hw_not_oz hx_not_ozw
    have h3 := homPt_congr_target hH (ne_left_of_notMem_line hw_not_oa)
      (homPt_ne_origin hH hoa hob hb hw_not_oa).symm
      (homPt_ne_origin hH (ne_left_of_notMem_line hz)
        (homPt_ne_origin hH hoa hob hb hz).symm
        (homPt_mem_line_ox hH hoa hob hb hz) hw_not_oz).symm
      (homPt_mem_line_ox hH hoa hob hb hw_not_oa)
      (homPt_mem_line_ox hH (ne_left_of_notMem_line hz)
        (homPt_ne_origin hH hoa hob hb hz).symm
        (homPt_mem_line_ox hH hoa hob hb hz) hw_not_oz)
      (notMem_line_ox_of_notMem_plane hx_not_oaw)
      hw_eq
    exact h1.trans (h3.trans h2.symm)

end PyramidLemma

section GlobalHomothety

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

private lemma exists_off_line (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H)
    {o a : AffinePoint G H} (hoa : o ≠ a) :
    ∃ z : AffinePoint G H, z.1 ∉ G.line o.1 a.1 := by
  let L : Sub G := atom o.1 ⊔ atom a.1
  have hLrk : PaperLib.Order.rank L = 2 := rank_sup_atomOfPoint_eq_two (val_ne hoa)
  have hlt : PaperLib.Order.rank L < PaperLib.Order.rank (⊤ : Sub G) := by omega
  obtain ⟨z₀, hz₀H, hz₀L⟩ := exists_notMem_coatom_and_notMem hG hH hlt
  exact ⟨⟨z₀, hz₀H⟩, fun hm ↦ hz₀L (mem_atom_sup.mpr hm)⟩

/-- Global point map of the homothety sending `o ↦ o` and `a ↦ b`. -/
private noncomputable def homMap (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (x : AffinePoint G H) : AffinePoint G H := by
  classical
  exact if hx : x.1 ∉ G.line o.1 a.1 then
    homPt hH hoa hob hb hx
  else if hxo : x = o then
    o
  else
    let z := Classical.choose (exists_off_line hG hht hH hoa)
    have hz : z.1 ∉ G.line o.1 a.1 := Classical.choose_spec (exists_off_line hG hht hH hoa)
    homPt hH (ne_left_of_notMem_line hz)
      (homPt_ne_origin hH hoa hob hb hz).symm
      (homPt_mem_line_ox hH hoa hob hb hz)
      (notMem_line_other_of_mem hoa hz hxo (of_not_not hx))

private lemma homMap_apply_of_notMem (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) {x : AffinePoint G H}
    (hx : x.1 ∉ G.line o.1 a.1) :
    homMap hG hht hH hoa hob hb x = homPt hH hoa hob hb hx := by
  unfold homMap
  split_ifs
  rfl

private lemma homMap_apply_origin (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) :
    homMap hG hht hH hoa hob hb o = o := by
  unfold homMap
  split_ifs with h1 h2
  · rfl
  · exact absurd rfl h2
  · exact absurd (G.mem_line_left o.1 a.1) h1

private lemma homMap_apply_of_notMem_z (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H)
    {o a b z x : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hz : z.1 ∉ G.line o.1 a.1) (hx_oz : x.1 ∉ G.line o.1 z.1) :
    homMap hG hht hH hoa hob hb x =
      homPt hH (ne_left_of_notMem_line hz)
        (homPt_ne_origin hH hoa hob hb hz).symm
        (homPt_mem_line_ox hH hoa hob hb hz)
        hx_oz := by
  by_cases hx_oa : x.1 ∉ G.line o.1 a.1
  · rw [homMap_apply_of_notMem hG hht hH hoa hob hb hx_oa]
    exact homPt_eq_homPt_general hG hht hH hoa hob hb hz hx_oa hx_oz
  · have hxo : x ≠ o := (ne_left_of_notMem_line hx_oz).symm
    have hdef : homMap hG hht hH hoa hob hb x =
        let z₀ := Classical.choose (exists_off_line hG hht hH hoa)
        have hz₀ : z₀.1 ∉ G.line o.1 a.1 := Classical.choose_spec (exists_off_line hG hht hH hoa)
        homPt hH (ne_left_of_notMem_line hz₀)
          (homPt_ne_origin hH hoa hob hb hz₀).symm
          (homPt_mem_line_ox hH hoa hob hb hz₀)
          (notMem_line_other_of_mem hoa hz₀ hxo (of_not_not hx_oa)) := by
      unfold homMap
      split_ifs with h1
      · rfl
      · exact absurd h1 hx_oa
    rw [hdef]
    dsimp only
    let z₀ := Classical.choose (exists_off_line hG hht hH hoa)
    have hz₀ : z₀.1 ∉ G.line o.1 a.1 := Classical.choose_spec (exists_off_line hG hht hH hoa)
    have hzx_oz₀ : x.1 ∉ G.line o.1 z₀.1 :=
      notMem_line_other_of_mem hoa hz₀ hxo (of_not_not hx_oa)
    by_cases hzz₀ : z.1 ∉ G.line o.1 z₀.1
    · have hz'_eq := homPt_eq_homPt_general hG hht hH hoa hob hb hz₀ hz hzz₀
      have hgen := homPt_eq_homPt_general hG hht hH (ne_left_of_notMem_line hz₀)
        (homPt_ne_origin hH hoa hob hb hz₀).symm
        (homPt_mem_line_ox hH hoa hob hb hz₀)
        hzz₀ hzx_oz₀ hx_oz
      exact hgen.trans (homPt_congr_target hH _ _ _ _ _ _ hz'_eq.symm)
    · push Not at hzz₀
      let W : Sub G := atom o.1 ⊔ atom a.1 ⊔ atom z₀.1
      have hWrk : PaperLib.Order.rank W = 3 := rank_sup_three_eq_three (val_ne hoa) hz₀
      obtain ⟨w₀, hw₀H, hw₀W⟩ := exists_notMem_coatom_and_notMem hG hH (hWrk.symm ▸ hht)
      let w : AffinePoint G H := ⟨w₀, hw₀H⟩
      have hw_not_W : w.1 ∉ W := hw₀W
      have hw_not_oa : w.1 ∉ G.line o.1 a.1 := notMem_line_left_of_notMem_plane hw_not_W
      have hw_not_oz₀ : w.1 ∉ G.line o.1 z₀.1 := notMem_line_ox_of_notMem_plane hw_not_W
      have hlz : G.line o.1 z.1 = G.line o.1 z₀.1 :=
        line_eq_of_mem_affine (ne_left_of_notMem_line hz₀) (ne_left_of_notMem_line hz) hzz₀
      have hw_not_oz : w.1 ∉ G.line o.1 z.1 := by rwa [hlz]
      have hx_not_ow : x.1 ∉ G.line o.1 w.1 :=
        notMem_line_other_of_mem hoa hw_not_oa hxo (of_not_not hx_oa)
      have hw_eq₁ := homPt_eq_homPt_general hG hht hH hoa hob hb hz₀ hw_not_oa hw_not_oz₀
      have hw_eq₂ := homPt_eq_homPt_general hG hht hH hoa hob hb hz hw_not_oa hw_not_oz
      have hg₁ := homPt_eq_homPt_general hG hht hH (ne_left_of_notMem_line hz₀)
        (homPt_ne_origin hH hoa hob hb hz₀).symm
        (homPt_mem_line_ox hH hoa hob hb hz₀)
        hw_not_oz₀ hzx_oz₀ hx_not_ow
      have hg₂ := homPt_eq_homPt_general hG hht hH (ne_left_of_notMem_line hz)
        (homPt_ne_origin hH hoa hob hb hz).symm
        (homPt_mem_line_ox hH hoa hob hb hz)
        hw_not_oz hx_oz hx_not_ow
      exact hg₁.trans
        ((homPt_congr_target hH _ _ _ _ _ _ (hw_eq₁.symm.trans hw_eq₂)).trans hg₂.symm)

private lemma homMap_apply_a (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) :
    homMap hG hht hH hoa hob hb a = b := by
  obtain ⟨z, hz⟩ := exists_off_line hG hht hH hoa
  have ha_oz : a.1 ∉ G.line o.1 z.1 :=
    notMem_line_other_of_mem hoa hz hoa.symm (G.mem_line_right o.1 a.1)
  rw [homMap_apply_of_notMem_z hG hht hH hoa hob hb hz ha_oz]
  symm
  apply eq_homPt_of_mem_line_dir
  · exact hb
  · have hza : z ≠ a := (ne_right_of_notMem_line hz).symm
    have hbz' := homPt_ne_target hH hoa hob hb hz
    have hdir := homPt_dir_target hH hoa hob hb hz
    have hdir' : affineDir hH hza = affineDir hH hbz'.symm := by
      rw [affineDir_comm hH hbz', affineDir_comm hH hza.symm, hdir]
    rw [hdir', line_eq_line_affineDir hH hbz'.symm]
    exact G.mem_line_right _ _

private lemma homMap_mem_line_ox (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (x : AffinePoint G H) :
    (homMap hG hht hH hoa hob hb x).1 ∈ G.line o.1 x.1 := by
  by_cases hx : x.1 ∉ G.line o.1 a.1
  · rw [homMap_apply_of_notMem hG hht hH hoa hob hb hx]
    exact homPt_mem_line_ox hH hoa hob hb hx
  · by_cases hxo : x = o
    · subst hxo
      rw [homMap_apply_origin]
      exact G.mem_line_left x.1 x.1
    · obtain ⟨z, hz⟩ := exists_off_line hG hht hH hoa
      have hx_oz := notMem_line_other_of_mem hoa hz hxo (of_not_not hx)
      rw [homMap_apply_of_notMem_z hG hht hH hoa hob hb hz hx_oz]
      exact homPt_mem_line_ox hH _ _ _ hx_oz

private lemma homMap_ne_origin (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) {x : AffinePoint G H} (hox : o ≠ x) :
    homMap hG hht hH hoa hob hb x ≠ o := by
  by_cases hx : x.1 ∉ G.line o.1 a.1
  · rw [homMap_apply_of_notMem hG hht hH hoa hob hb hx]
    exact homPt_ne_origin hH hoa hob hb hx
  · obtain ⟨z, hz⟩ := exists_off_line hG hht hH hoa
    have hx_oz := notMem_line_other_of_mem hoa hz hox.symm (of_not_not hx)
    rw [homMap_apply_of_notMem_z hG hht hH hoa hob hb hz hx_oz]
    exact homPt_ne_origin hH _ _ _ hx_oz

/-- **Master Identity**: for any `u ≠ o` and any `x ∉ G.line o u`, `homMap x` equals
`homPt (o, u, homMap u) x`. -/
private lemma homMap_eq_homPt (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H)
    {o a b u x : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (hou : o ≠ u) (hx : x.1 ∉ G.line o.1 u.1) :
    homMap hG hht hH hoa hob hb x =
      homPt hH hou (homMap_ne_origin hG hht hH hoa hob hb hou).symm
        (homMap_mem_line_ox hG hht hH hoa hob hb u) hx := by
  by_cases hu : u.1 ∉ G.line o.1 a.1
  · have hu_eq := homMap_apply_of_notMem hG hht hH hoa hob hb hu
    rw [homMap_apply_of_notMem_z hG hht hH hoa hob hb hu hx]
    exact homPt_congr_target hH _ _ _ _ _ _ hu_eq.symm
  · push Not at hu
    have hl_ou : G.line o.1 u.1 = G.line o.1 a.1 := line_eq_of_mem_affine hoa hou hu
    have hx_oa : x.1 ∉ G.line o.1 a.1 := by rwa [← hl_ou]
    let W : Sub G := atom o.1 ⊔ atom a.1 ⊔ atom x.1
    have hWrk : PaperLib.Order.rank W = 3 := rank_sup_three_eq_three (val_ne hoa) hx_oa
    obtain ⟨z₀, hz₀H, hz₀W⟩ := exists_notMem_coatom_and_notMem hG hH (hWrk.symm ▸ hht)
    let z : AffinePoint G H := ⟨z₀, hz₀H⟩
    have hz_W : z.1 ∉ W := hz₀W
    have hz_oa : z.1 ∉ G.line o.1 a.1 := notMem_line_left_of_notMem_plane hz_W
    have hx_oz : x.1 ∉ G.line o.1 z.1 := fun hm ↦ by
      have hz_ox := notMem_line_ox_of_notMem_plane hz_W
      have hl : G.line o.1 x.1 = G.line o.1 z.1 :=
        line_eq_of_mem_affine (ne_left_of_notMem_line hz_oa) (ne_left_of_notMem_line hx_oa) hm
      exact hz_ox (hl ▸ G.mem_line_right o.1 z.1)
    have hu_oz : u.1 ∉ G.line o.1 z.1 := notMem_line_other_of_mem hoa hz_oa hou.symm hu
    have hu_eq := homMap_apply_of_notMem_z hG hht hH hoa hob hb hz_oa hu_oz
    have hx_eq := homMap_apply_of_notMem_z hG hht hH hoa hob hb hz_oa hx_oz
    have hgen := homPt_eq_homPt_general hG hht hH (ne_left_of_notMem_line hz_oa)
      (homPt_ne_origin hH hoa hob hb hz_oa).symm
      (homPt_mem_line_ox hH hoa hob hb hz_oa)
      hu_oz hx_oz hx
    exact hx_eq.trans (hgen.trans (homPt_congr_target hH _ _ _ _ _ _ hu_eq.symm))

/-- `homMap (o, b, a)` is the left inverse of `homMap (o, a, b)`. -/
private lemma homMap_left_inv (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) (x : AffinePoint G H) :
    homMap hG hht hH hob hoa (mem_line_swap_right hoa hob hb)
      (homMap hG hht hH hoa hob hb x) = x := by
  by_cases hx : x.1 ∉ G.line o.1 a.1
  · rw [homMap_apply_of_notMem hG hht hH hoa hob hb hx]
    have hx'_not := homPt_notMem_line_ob hH hoa hob hb hx
    rw [homMap_apply_of_notMem hG hht hH hob hoa (mem_line_swap_right hoa hob hb) hx'_not]
    exact homPt_symm hH hoa hob hb hx
  · by_cases hxo : x = o
    · subst hxo
      rw [homMap_apply_origin, homMap_apply_origin]
    · obtain ⟨z, hz⟩ := exists_off_line hG hht hH hoa
      have hx_oz := notMem_line_other_of_mem hoa hz hxo (of_not_not hx)
      let z' := homPt hH hoa hob hb hz
      have hz'_not_ob : z'.1 ∉ G.line o.1 b.1 := homPt_notMem_line_ob hH hoa hob hb hz
      have hinv_z' : homMap hG hht hH hob hoa (mem_line_swap_right hoa hob hb) z' = z := by
        rw [homMap_apply_of_notMem hG hht hH hob hoa (mem_line_swap_right hoa hob hb) hz'_not_ob]
        exact homPt_symm hH hoa hob hb hz
      have hx'_mem := homMap_apply_of_notMem_z hG hht hH hoa hob hb hz hx_oz
      rw [hx'_mem]
      have hx'_not_oz' := homPt_notMem_line_ob hH (ne_left_of_notMem_line hz)
        (homPt_ne_origin hH hoa hob hb hz).symm
        (homPt_mem_line_ox hH hoa hob hb hz) hx_oz
      have hmaster := homMap_eq_homPt hG hht hH hob hoa (mem_line_swap_right hoa hob hb)
        (homPt_ne_origin hH hoa hob hb hz).symm hx'_not_oz'
      have hsymm := homPt_symm hH (ne_left_of_notMem_line hz)
        (homPt_ne_origin hH hoa hob hb hz).symm
        (homPt_mem_line_ox hH hoa hob hb hz) hx_oz
      exact hmaster.trans ((homPt_congr_target hH _ _ _ _ _ _ hinv_z').trans hsymm)

private lemma homMap_injective (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) :
    Function.Injective (homMap hG hht hH hoa hob hb) :=
  Function.LeftInverse.injective (homMap_left_inv hG hht hH hoa hob hb)

/-- `homMap` preserves affine directions for all distinct pairs `x ≠ y`. -/
private lemma homMap_dir (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) {x y : AffinePoint G H} (hxy : x ≠ y) :
    affineDir hH ((homMap_injective hG hht hH hoa hob hb).ne hxy) = affineDir hH hxy := by
  let f := homMap hG hht hH hoa hob hb
  have hne : f x ≠ f y := (homMap_injective hG hht hH hoa hob hb).ne hxy
  by_cases hxo : x = o
  · subst hxo
    have hfo : f x = x := homMap_apply_origin hG hht hH hoa hob hb
    have hmem : (f y).1 ∈ G.line x.1 y.1 := homMap_mem_line_ox hG hht hH hoa hob hb y
    have hline : G.line (f x).1 (f y).1 = G.line x.1 y.1 := by
      rw [hfo]
      exact line_eq_of_mem_affine hxy (homMap_ne_origin hG hht hH hoa hob hb hxy).symm hmem
    exact eq_affineDir_of_mem hH hxy (affineDir_mem_hyperplane hH hne)
      (hline ▸ affineDir_mem_line hH hne)
  · by_cases hyo : y = o
    · subst hyo
      have hfo : f y = y := homMap_apply_origin hG hht hH hoa hob hb
      have hmem : (f x).1 ∈ G.line y.1 x.1 := homMap_mem_line_ox hG hht hH hoa hob hb x
      have hline : G.line (f x).1 (f y).1 = G.line x.1 y.1 := by
        rw [hfo, G.line_comm (f x).1 y.1, G.line_comm x.1 y.1]
        exact line_eq_of_mem_affine hxy.symm (homMap_ne_origin hG hht hH hoa hob hb hxy.symm).symm
          hmem
      exact eq_affineDir_of_mem hH hxy (affineDir_mem_hyperplane hH hne)
        (hline ▸ affineDir_mem_line hH hne)
    · by_cases hy_ox : y.1 ∈ G.line o.1 x.1
      · have hox : o ≠ x := Ne.symm hxo
        have hoy : o ≠ y := Ne.symm hyo
        have hfx_ox : (f x).1 ∈ G.line o.1 x.1 := homMap_mem_line_ox hG hht hH hoa hob hb x
        have hfy_oy : (f y).1 ∈ G.line o.1 y.1 := homMap_mem_line_ox hG hht hH hoa hob hb y
        have hl_oy : G.line o.1 y.1 = G.line o.1 x.1 := line_eq_of_mem_affine hox hoy hy_ox
        have hfy_ox : (f y).1 ∈ G.line o.1 x.1 := hl_oy ▸ hfy_oy
        have hl1 : G.line (f x).1 (f y).1 = G.line o.1 x.1 :=
          G.line_eq_of_mem_of_ne (val_ne hox) hfx_ox hfy_ox (val_ne hne)
        have hl2 : G.line x.1 y.1 = G.line o.1 x.1 :=
          G.line_eq_of_mem_of_ne (val_ne hox) (G.mem_line_right o.1 x.1) hy_ox (val_ne hxy)
        exact eq_affineDir_of_mem hH hxy (affineDir_mem_hyperplane hH hne)
          (hl2 ▸ hl1 ▸ affineDir_mem_line hH hne)
      · have hox : o ≠ x := Ne.symm hxo
        let W : Sub G := atom o.1 ⊔ atom x.1 ⊔ atom y.1
        have hWrk : PaperLib.Order.rank W = 3 := rank_sup_three_eq_three (val_ne hox) hy_ox
        obtain ⟨w₀, hw₀H, hw₀W⟩ := exists_notMem_coatom_and_notMem hG hH (hWrk.symm ▸ hht)
        let w : AffinePoint G H := ⟨w₀, hw₀H⟩
        have hw_W : w.1 ∉ W := hw₀W
        have how : o ≠ w := ne_left_of_notMem_line (notMem_line_left_of_notMem_plane hw_W)
        have hx_ow : x.1 ∉ G.line o.1 w.1 := fun hm ↦ by
          have hw_ox := notMem_line_left_of_notMem_plane hw_W
          have hl : G.line o.1 x.1 = G.line o.1 w.1 := line_eq_of_mem_affine how hox hm
          exact hw_ox (hl ▸ G.mem_line_right o.1 w.1)
        have hy_not_owx : y.1 ∉ atom (G := G) o.1 ⊔ atom (G := G) w.1 ⊔ atom (G := G) x.1 := by
          intro hy_in
          let P₁ : Sub G := atom o.1 ⊔ atom w.1 ⊔ atom x.1
          have hP₁rk : PaperLib.Order.rank P₁ = 3 := rank_sup_three_eq_three (val_ne how) hx_ow
          have hWleP₁ : W ≤ P₁ := sup_le
            (sup_le (le_sup_left.trans le_sup_left) le_sup_right) (atom_le_iff.mpr hy_in)
          have hWeqP₁ : W = P₁ := eq_of_le_of_rank_eq hWleP₁ (hWrk.trans hP₁rk.symm)
          exact hw_W (hWeqP₁ ▸ (le_sup_left : atom o.1 ⊔ atom w.1 ≤ P₁)
            (right_mem_sup_atom o.1 w.1))
        have hy_ow : y.1 ∉ G.line o.1 w.1 := notMem_line_left_of_notMem_plane hy_not_owx
        have hfx := homMap_eq_homPt hG hht hH hoa hob hb how hx_ow
        have hfy := homMap_eq_homPt hG hht hH hoa hob hb how hy_ow
        obtain ⟨_, hx'y', hdir⟩ := homPt_dir_eq_of_notMem_plane hH how
          (homMap_ne_origin hG hht hH hoa hob hb how).symm
          (homMap_mem_line_ox hG hht hH hoa hob hb w)
          hx_ow hy_not_owx
        have hdir_eq : affineDir hH hne = affineDir hH hx'y' := by
          apply eq_affineDir_of_mem hH hx'y' (affineDir_mem_hyperplane hH hne)
          have hm := affineDir_mem_line hH hne
          simpa only [f, hfx, hfy] using hm
        exact hdir_eq.trans hdir

end GlobalHomothety

section PublicAPI

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

/-- **Existence of affine homotheties**: in a finite-dimensional irreducible projective geometry of
rank greater than `3`, given an origin `o` and two collinear points `a, b ≠ o` outside a hyperplane
`H`, there exists an affine dilatation fixing `o` and mapping `a` to `b`. -/
theorem exists_homothety_apply_eq (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) :
    ∃ δ : AffineDilatation hH, δ o = o ∧ δ a = b := by
  let δ : AffineDilatation hH :=
    { toEquiv :=
        { toFun := homMap hG hht hH hoa hob hb
          invFun := homMap hG hht hH hob hoa (mem_line_swap_right hoa hob hb)
          left_inv := homMap_left_inv hG hht hH hoa hob hb
          right_inv := homMap_left_inv hG hht hH hob hoa (mem_line_swap_right hoa hob hb) }
      map_dir := fun hxy ↦ homMap_dir hG hht hH hoa hob hb hxy }
  exact ⟨δ, homMap_apply_origin hG hht hH hoa hob hb, homMap_apply_a hG hht hH hoa hob hb⟩

/-- **Existence and uniqueness of affine homotheties**: in rank `> 3`, there is a unique affine
dilatation fixing `o` and sending `a ≠ o` to a collinear point `b ≠ o`. -/
theorem existsUnique_homothety_apply_eq (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) :
    ∃! δ : AffineDilatation hH, δ o = o ∧ δ a = b := by
  obtain ⟨δ, hδo, hδa⟩ := exists_homothety_apply_eq hG hht hH hoa hob hb
  have hht2 : 2 < PaperLib.Order.rank (⊤ : Sub G) := by omega
  refine ⟨δ, ⟨hδo, hδa⟩, fun δ' ⟨hδ'o, hδ'a⟩ ↦ ?_⟩
  exact AffineDilatation.eq_of_eq_of_eq hG hht2 hoa (hδ'o.trans hδo.symm) (hδ'a.trans hδa.symm)

/-- The unique affine homothety fixing `o` and mapping `a ≠ o` to a collinear point `b ≠ o`. -/
noncomputable def homothetyOfPoints (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) : AffineDilatation hH :=
  Classical.choose (exists_homothety_apply_eq hG hht hH hoa hob hb)

/-- `homothetyOfPoints` fixes the origin `o`. -/
@[simp]
theorem homothetyOfPoints_apply_origin (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) :
    homothetyOfPoints hG hht hH hoa hob hb o = o :=
  (Classical.choose_spec (exists_homothety_apply_eq hG hht hH hoa hob hb)).1

/-- `homothetyOfPoints` maps `a` to `b`. -/
@[simp]
theorem homothetyOfPoints_apply (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) :
    homothetyOfPoints hG hht hH hoa hob hb a = b :=
  (Classical.choose_spec (exists_homothety_apply_eq hG hht hH hoa hob hb)).2

/-- Any affine dilatation fixing `o` and sending `a` to `b` equals `homothetyOfPoints`. -/
theorem eq_homothetyOfPoints (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1) {δ : AffineDilatation hH}
    (ho : δ o = o) (ha : δ a = b) :
    δ = homothetyOfPoints hG hht hH hoa hob hb := by
  have hht2 : 2 < PaperLib.Order.rank (⊤ : Sub G) := by omega
  exact AffineDilatation.eq_of_eq_of_eq hG hht2 hoa
    (ho.trans (homothetyOfPoints_apply_origin hG hht hH hoa hob hb).symm)
    (ha.trans (homothetyOfPoints_apply hG hht hH hoa hob hb).symm)

/-- The homothety fixing `o` and fixing `a ≠ o` is the identity dilatation. -/
@[simp]
theorem homothetyOfPoints_self (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {o a : AffinePoint G H} (hoa : o ≠ a) :
    homothetyOfPoints hG hht hH hoa hoa (G.mem_line_right o.1 a.1) = 1 :=
  (eq_homothetyOfPoints hG hht hH hoa hoa (G.mem_line_right o.1 a.1) rfl rfl).symm

/-- The inverse of the homothety sending `a` to `b` with center `o` is the homothety sending `b` to
`a` with center `o`. -/
theorem homothetyOfPoints_inv (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {o a b : AffinePoint G H} (hoa : o ≠ a) (hob : o ≠ b)
    (hb : b.1 ∈ G.line o.1 a.1)
    (ha : a.1 ∈ G.line o.1 b.1 := by
      rw [G.line_eq_of_mem (fun h ↦ hoa (Subtype.ext h)) hb (fun h ↦ hob (Subtype.ext h.symm))]
      exact G.mem_line_right o.1 a.1) :
    (homothetyOfPoints hG hht hH hoa hob hb)⁻¹ =
      homothetyOfPoints hG hht hH hob hoa ha := by
  apply eq_homothetyOfPoints hG hht hH hob hoa ha
  · apply EquivLike.injective (homothetyOfPoints hG hht hH hoa hob hb)
    simp
  · apply EquivLike.injective (homothetyOfPoints hG hht hH hoa hob hb)
    simp

end PublicAPI

end PaperLib.Order.ProjectiveGeometry
