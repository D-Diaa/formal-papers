module

public import PaperLib.Order.ModularLattice.ComplementedProjective.AffineSpace

import Mathlib.Order.Grade

/-!
# Existence and Commutativity of Affine Translations

This module establishes the existence, uniqueness, direction theory, and commutativity of
translations in the affine space obtained by removing a hyperplane (coatom) `H` from a
finite-dimensional irreducible projective geometry `Order.ProjectiveGeometry P` of rank at least
`4`, via the three-dimensional spatial prism argument (Artin; Faure–Frölicher).

## Main definitions

- `PaperLib.Order.ProjectiveGeometry.translationOfPoints`: the unique translation mapping an
  affine point `a` to an affine point `b` in rank strictly greater than `3`.
- `PaperLib.Order.ProjectiveGeometry.translationDir`: the constant direction on `H` of a
  non-identity translation in rank strictly greater than `2`.

## Main results

- **Existence and uniqueness**: `exists_translation_apply_eq`,
  `existsUnique_translation_apply_eq`, and the functional calculus of `translationOfPoints`
  (`translationOfPoints_isTranslation`, `translationOfPoints_apply`, `eq_translationOfPoints`,
  `translationOfPoints_self`, `translationOfPoints_inv`, `translationOfPoints_mul`).
- **Translation directions**: `translationDir_eq_affineDir`, `translationDir_mem_hyperplane`,
  `translation_apply_mem_line`, `translationDir_inv`, `exists_translation_with_dir`, and
  `translation_mem_line_of_apply_mem_line`.
- **Commutativity**: `translation_comm` and `translationSubgroup_comm`, proving that the
  translation group of any affine space of projective rank strictly greater than `3` is abelian.

## References

- Emil Artin, *Geometric Algebra*, Interscience (1957), Ch. II.
- Claude-Alain Faure and Alfred Frölicher, *Modern Projective Geometry*, Kluwer (2000), Ch. 6 & 10.
- Garrett Birkhoff, *Lattice Theory*, 3rd ed., AMS (1967), Ch. IV & VIII.
-/

public section

universe u

namespace PaperLib.Order.ProjectiveGeometry

private abbrev Sub {P : Type u} (G : _root_.Order.ProjectiveGeometry P) :=
  _root_.Order.ProjectiveGeometry.Subspace G

private abbrev pt {P : Type u} {G : _root_.Order.ProjectiveGeometry P} (p : P) : Sub G :=
  _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p

section BasicHelpers

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}

private lemma val_ne {H : Sub G} {a b : AffinePoint G H} (hab : a ≠ b) : a.1 ≠ b.1 :=
  fun h ↦ hab (Subtype.ext h)

private lemma mem_pt (p : P) : p ∈ pt (G := G) p :=
  (_root_.Order.ProjectiveGeometry.Subspace.mem_atomOfPoint p p).mpr rfl

private lemma pt_le_of_mem {U : Sub G} {p : P} (hp : p ∈ U) : pt (G := G) p ≤ U :=
  (_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff p U).mpr hp

private lemma mem_sup_pt {p q r : P} : r ∈ pt (G := G) p ⊔ pt (G := G) q ↔ r ∈ G.line p q :=
  _root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint p q r

private lemma eq_of_mem_line_hyperplane {H : Sub G} {x c p : P}
    (hx : x ∉ H) (hc : c ∈ H) (hp : p ∈ H) (hpl : p ∈ G.line x c) : p = c := by
  by_contra hne
  have hxc : x ≠ c := fun h ↦ hx (h ▸ hc)
  have hline : G.line p c = G.line x c :=
    G.line_eq_of_mem_of_ne hxc hpl (G.mem_line_right x c) hne
  exact hx (H.line_mem hp hc (hline ▸ G.mem_line_left x c))

private lemma ne_left_of_notMem_line {H : Sub G} {a b x : AffinePoint G H}
    (hx : x.1 ∉ G.line a.1 b.1) : a ≠ x :=
  fun h ↦ hx (h ▸ G.mem_line_left a.1 b.1)

end BasicHelpers

section Helpers

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

private lemma exists_affinePoint {H : Sub G} (hH : IsCoatom H) :
    Nonempty (AffinePoint G H) := by
  have hlt : PaperLib.Order.rank H < PaperLib.Order.rank (⊤ : Sub G) := by
    have := rank_coatom_add_one hH
    omega
  obtain ⟨p, -, hp⟩ := exists_mem_notMem_of_rank_lt hlt
  exact ⟨⟨p, hp⟩⟩

private lemma affineDir_congr_right {H : Sub G} (hH : IsCoatom H)
    {a b b' : AffinePoint G H} (hb : b = b') (h₁ : a ≠ b) (h₂ : a ≠ b') :
    affineDir hH h₁ = affineDir hH h₂ := by
  subst hb
  rfl

private lemma affineDir_eq_of_mem_line {H : Sub G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) {c : P} (hc : c ∈ H) (hb : b.1 ∈ G.line a.1 c) :
    affineDir hH hab = c := by
  have hac : a.1 ≠ c := fun h ↦ a.2 (h ▸ hc)
  have hline : G.line a.1 b.1 = G.line a.1 c :=
    G.line_eq_of_mem hac hb (val_ne hab).symm
  exact (eq_affineDir_of_mem hH hab hc (hline ▸ G.mem_line_right a.1 c)).symm

private lemma notMem_line_of_dir_eq {H : Sub G} (hH : IsCoatom H)
    {u₁ v₁ u₂ v₂ x : AffinePoint G H} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂)
    (hdir : affineDir hH h₁ = affineDir hH h₂) (hu₂ : u₂.1 ∉ G.line u₁.1 v₁.1)
    (hx : x.1 ∈ G.line u₁.1 v₁.1) : x.1 ∉ G.line u₂.1 v₂.1 := by
  intro hx₂
  let c : P := affineDir hH h₁
  have hcH : c ∈ H := affineDir_mem_hyperplane hH h₁
  have hxc : x.1 ≠ c := fun h ↦ x.2 (h ▸ hcH)
  have hc₂ : c ∈ G.line u₂.1 v₂.1 := by
    change affineDir hH h₁ ∈ G.line u₂.1 v₂.1
    rw [hdir]
    exact affineDir_mem_line hH h₂
  have hline₁ : G.line x.1 c = G.line u₁.1 v₁.1 :=
    G.line_eq_of_mem_of_ne (val_ne h₁) hx (affineDir_mem_line hH h₁) hxc
  have hline₂ : G.line x.1 c = G.line u₂.1 v₂.1 :=
    G.line_eq_of_mem_of_ne (val_ne h₂) hx₂ hc₂ hxc
  exact hu₂ (hline₁ ▸ hline₂ ▸ G.mem_line_left u₂.1 v₂.1)

private lemma notMem_plane_swap {H : Sub G} {W : Sub G}
    {u v x w : AffinePoint G H} (huv : u ≠ v) (huW : u.1 ∈ W) (hvW : v.1 ∈ W)
    (hxW : x.1 ∈ W) (hx : x.1 ∉ G.line u.1 v.1) (hwW : w.1 ∉ W) :
    x.1 ∉ pt (G := G) u.1 ⊔ pt (G := G) v.1 ⊔ pt (G := G) w.1 := by
  intro hmem
  have hw_not : w.1 ∉ G.line u.1 v.1 := fun h ↦ hwW (W.line_mem huW hvW h)
  have hrk_w : PaperLib.Order.rank (pt (G := G) u.1 ⊔ pt (G := G) v.1 ⊔ pt (G := G) w.1) = 3 :=
    rank_sup_three_eq_three (val_ne huv) hw_not
  have hrk_x : PaperLib.Order.rank (pt (G := G) u.1 ⊔ pt (G := G) v.1 ⊔ pt (G := G) x.1) = 3 :=
    rank_sup_three_eq_three (val_ne huv) hx
  have hle : pt (G := G) u.1 ⊔ pt (G := G) v.1 ⊔ pt (G := G) x.1 ≤
      pt (G := G) u.1 ⊔ pt (G := G) v.1 ⊔ pt (G := G) w.1 :=
    sup_le le_sup_left (pt_le_of_mem hmem)
  have heq := eq_of_le_of_rank_eq hle (hrk_x.trans hrk_w.symm)
  have hleW : pt (G := G) u.1 ⊔ pt (G := G) v.1 ⊔ pt (G := G) x.1 ≤ W :=
    sup_le (sup_le (pt_le_of_mem huW) (pt_le_of_mem hvW)) (pt_le_of_mem hxW)
  have hw_in : w.1 ∈ pt (G := G) u.1 ⊔ pt (G := G) v.1 ⊔ pt (G := G) w.1 :=
    (le_sup_right : pt (G := G) w.1 ≤ _) (mem_pt w.1)
  exact hwW (hleW (heq ▸ hw_in))

/-! ### 1. Parallelogram Point Construction (`transPt`) -/

private lemma exists_unique_transPt {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1) :
    ∃! p : P, p ∈ G.line x.1 (affineDir hH hab) ∧
      p ∈ G.line b.1 (affineDir hH (ne_left_of_notMem_line hx)) := by
  let c : P := affineDir hH hab
  let hax : a ≠ x := ne_left_of_notMem_line hx
  let dx : P := affineDir hH hax
  have hcH : c ∈ H := affineDir_mem_hyperplane hH hab
  have hdxH : dx ∈ H := affineDir_mem_hyperplane hH hax
  have hxc : x.1 ≠ c := fun h ↦ x.2 (h ▸ hcH)
  have hbdx : b.1 ≠ dx := fun h ↦ b.2 (h ▸ hdxH)
  let W : Sub G := pt (G := G) a.1 ⊔ pt (G := G) b.1 ⊔ pt (G := G) x.1
  let L₁ : Sub G := pt (G := G) x.1 ⊔ pt (G := G) c
  let L₂ : Sub G := pt (G := G) b.1 ⊔ pt (G := G) dx
  have hWrk : PaperLib.Order.rank W = 3 := rank_sup_three_eq_three (val_ne hab) hx
  have hL₁rk : PaperLib.Order.rank L₁ = 2 := rank_sup_atomOfPoint_eq_two hxc
  have hL₂rk : PaperLib.Order.rank L₂ = 2 := rank_sup_atomOfPoint_eq_two hbdx
  have haW : a.1 ∈ W := (le_sup_left : pt a.1 ⊔ pt b.1 ≤ W)
    (mem_sup_pt.mpr (G.mem_line_left a.1 b.1))
  have hbW : b.1 ∈ W := (le_sup_left : pt a.1 ⊔ pt b.1 ≤ W)
    (mem_sup_pt.mpr (G.mem_line_right a.1 b.1))
  have hxW : x.1 ∈ W := (le_sup_right : pt x.1 ≤ W) (mem_pt x.1)
  have hcW : c ∈ W := W.line_mem haW hbW (affineDir_mem_line hH hab)
  have hdxW : dx ∈ W := W.line_mem haW hxW (affineDir_mem_line hH hax)
  have hL₁le : L₁ ≤ W := sup_le (pt_le_of_mem hxW) (pt_le_of_mem hcW)
  have hL₂le : L₂ ≤ W := sup_le (pt_le_of_mem hbW) (pt_le_of_mem hdxW)
  have hLne : L₁ ≠ L₂ := fun heq ↦ by
    have hbL₁ : b.1 ∈ L₁ := heq ▸ (mem_sup_pt.mpr (G.mem_line_left b.1 dx))
    have hb_line : b.1 ∈ G.line x.1 c := mem_sup_pt.mp hbL₁
    have hbc : b.1 ≠ c := fun h ↦ b.2 (h ▸ hcH)
    have hline1 : G.line b.1 c = G.line x.1 c :=
      G.line_eq_of_mem_of_ne hxc hb_line (G.mem_line_right x.1 c) hbc
    have hline2 : G.line b.1 c = G.line a.1 b.1 :=
      G.line_eq_of_mem_of_ne (val_ne hab) (G.mem_line_right a.1 b.1)
        (affineDir_mem_line hH hab) hbc
    exact hx (hline2 ▸ hline1 ▸ G.mem_line_left x.1 c)
  obtain ⟨p, ⟨hp₁, hp₂⟩, huniq⟩ :=
    exists_unique_inter_of_rank_two_le_rank_three hWrk hL₁rk hL₂rk hL₁le hL₂le hLne
  exact ⟨p, ⟨mem_sup_pt.mp hp₁, mem_sup_pt.mp hp₂⟩,
    fun q ⟨hq₁, hq₂⟩ ↦ huniq q ⟨mem_sup_pt.mpr hq₁, mem_sup_pt.mpr hq₂⟩⟩

private noncomputable def transPt {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1) : AffinePoint G H := by
  let p := Classical.choose (exists_unique_transPt hH hab hx)
  have hp := (Classical.choose_spec (exists_unique_transPt hH hab hx)).1
  have hpH : p ∉ H := by
    intro hmem
    have h1 : p = affineDir hH hab :=
      eq_of_mem_line_hyperplane x.2 (affineDir_mem_hyperplane hH hab) hmem hp.1
    have h2 : p = affineDir hH (ne_left_of_notMem_line hx) :=
      eq_of_mem_line_hyperplane b.2 (affineDir_mem_hyperplane hH _) hmem hp.2
    have hdir : affineDir hH (ne_left_of_notMem_line hx) = affineDir hH hab := h2.symm.trans h1
    exact hx ((collinear_iff_affineDir_eq hH hab (ne_left_of_notMem_line hx)).mpr hdir)
  exact ⟨p, hpH⟩

private lemma transPt_congr_right {H : Sub G} (hH : IsCoatom H)
    {a b b' x : AffinePoint G H} (hb : b = b') (h₁ : a ≠ b) (h₂ : a ≠ b')
    (hx₁ : x.1 ∉ G.line a.1 b.1) (hx₂ : x.1 ∉ G.line a.1 b'.1) :
    transPt hH h₁ hx₁ = transPt hH h₂ hx₂ := by
  subst hb
  rfl

private lemma transPt_mem_line_dir {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1) :
    (transPt hH hab hx).1 ∈ G.line x.1 (affineDir hH hab) :=
  (Classical.choose_spec (exists_unique_transPt hH hab hx)).1.1

private lemma transPt_mem_line_side {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1) (hax : a ≠ x) :
    (transPt hH hab hx).1 ∈ G.line b.1 (affineDir hH hax) :=
  (Classical.choose_spec (exists_unique_transPt hH hab hx)).1.2

private lemma eq_transPt_of_mem_lines {H : Sub G} (hH : IsCoatom H)
    {a b x q : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1) (hax : a ≠ x)
    (hq₁ : q.1 ∈ G.line x.1 (affineDir hH hab))
    (hq₂ : q.1 ∈ G.line b.1 (affineDir hH hax)) :
    q = transPt hH hab hx :=
  Subtype.ext ((Classical.choose_spec (exists_unique_transPt hH hab hx)).2 q.1 ⟨hq₁, hq₂⟩)

private lemma transPt_ne_self {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1) :
    transPt hH hab hx ≠ x := by
  intro heq
  have hax : a ≠ x := ne_left_of_notMem_line hx
  have hval : (transPt hH hab hx).1 = x.1 := congrArg Subtype.val heq
  have hx_mem : x.1 ∈ G.line b.1 (affineDir hH hax) := by
    rw [← hval]
    exact transPt_mem_line_side hH hab hx hax
  have hbx : b ≠ x := fun h ↦ hx (h ▸ G.mem_line_right a.1 b.1)
  have hdir : affineDir hH hbx = affineDir hH hax :=
    affineDir_eq_of_mem_line hH hbx (affineDir_mem_hyperplane hH hax) hx_mem
  have hdir' : affineDir hH hbx.symm = affineDir hH hax.symm := by
    rw [affineDir_comm hH hbx, affineDir_comm hH hax]
    exact hdir
  have hb_line : b.1 ∈ G.line x.1 a.1 :=
    (collinear_iff_affineDir_eq hH hax.symm hbx.symm).mpr hdir'
  have hline : G.line a.1 b.1 = G.line a.1 x.1 :=
    G.line_eq_of_mem (val_ne hax) (G.line_comm x.1 a.1 ▸ hb_line) (val_ne hab).symm
  exact hx (hline ▸ G.mem_line_right a.1 x.1)

private lemma transPt_dir_self {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1)
    (h : x ≠ transPt hH hab hx) :
    affineDir hH h = affineDir hH hab :=
  affineDir_eq_of_mem_line hH h (affineDir_mem_hyperplane hH hab) (transPt_mem_line_dir hH hab hx)

private lemma transPt_ne_right {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1) :
    transPt hH hab hx ≠ b := by
  intro heq
  have hval : (transPt hH hab hx).1 = b.1 := congrArg Subtype.val heq
  have hb_mem : b.1 ∈ G.line x.1 (affineDir hH hab) := by
    rw [← hval]
    exact transPt_mem_line_dir hH hab hx
  have hxb : x ≠ b := fun h ↦ hx (h ▸ G.mem_line_right a.1 b.1)
  have hdir : affineDir hH hxb = affineDir hH hab :=
    affineDir_eq_of_mem_line hH hxb (affineDir_mem_hyperplane hH hab) hb_mem
  have hdir' : affineDir hH hxb.symm = affineDir hH hab.symm := by
    rw [affineDir_comm hH hxb, affineDir_comm hH hab]
    exact hdir
  exact hx (G.line_comm b.1 a.1 ▸ (collinear_iff_affineDir_eq hH hab.symm hxb.symm).mpr hdir')

private lemma transPt_dir_right {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1)
    (hbx' : b ≠ transPt hH hab hx) (hax : a ≠ x) :
    affineDir hH hbx' = affineDir hH hax :=
  affineDir_eq_of_mem_line hH hbx' (affineDir_mem_hyperplane hH hax)
    (transPt_mem_line_side hH hab hx hax)

private lemma transPt_notMem_line {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1) :
    (transPt hH hab hx).1 ∉ G.line a.1 b.1 := by
  intro hmem
  have hbx' : b ≠ transPt hH hab hx := (transPt_ne_right hH hab hx).symm
  have hax : a ≠ x := ne_left_of_notMem_line hx
  have h1 : affineDir hH hbx' = affineDir hH hab.symm :=
    affineDir_eq_of_collinear hH hab.symm hbx' (G.line_comm a.1 b.1 ▸ hmem)
  rw [affineDir_comm hH hab, transPt_dir_right hH hab hx hbx' hax] at h1
  exact hx ((collinear_iff_affineDir_eq hH hab hax).mpr h1)

private lemma transPt_symm {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1)
    (hx' : (transPt hH hab hx).1 ∉ G.line b.1 a.1) :
    transPt hH hab.symm hx' = x := by
  symm
  let x' := transPt hH hab hx
  have hxx' : x ≠ x' := (transPt_ne_self hH hab hx).symm
  have hbx' : b ≠ x' := (transPt_ne_right hH hab hx).symm
  have hax : a ≠ x := ne_left_of_notMem_line hx
  refine eq_transPt_of_mem_lines hH hab.symm hx' hbx' ?_ ?_
  · have hdir : affineDir hH hab.symm = affineDir hH hxx'.symm := by
      rw [affineDir_comm hH hab, affineDir_comm hH hxx', transPt_dir_self hH hab hx hxx']
    rw [hdir, line_eq_line_affineDir hH hxx'.symm]
    exact G.mem_line_right x'.1 x.1
  · have hdir : affineDir hH hbx' = affineDir hH hax := transPt_dir_right hH hab hx hbx' hax
    rw [hdir, line_eq_line_affineDir hH hax]
    exact G.mem_line_right a.1 x.1

private lemma left_notMem_line_transPt {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1) :
    a.1 ∉ G.line x.1 (transPt hH hab hx).1 := by
  intro hmem
  have hxx' : x ≠ transPt hH hab hx := (transPt_ne_self hH hab hx).symm
  have hxa : x ≠ a := (ne_left_of_notMem_line hx).symm
  have hdir : affineDir hH hxa = affineDir hH hxx' :=
    affineDir_eq_of_collinear hH hxx' hxa hmem
  rw [affineDir_comm hH hxa.symm, transPt_dir_self hH hab hx hxx'] at hdir
  exact hx ((collinear_iff_affineDir_eq hH hab hxa.symm).mpr hdir)

private lemma transPt_eq_left {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1)
    (h : x ≠ transPt hH hab hx) (ha : a.1 ∉ G.line x.1 (transPt hH hab hx).1) :
    transPt hH h ha = b := by
  symm
  have hxa : x ≠ a := (ne_left_of_notMem_line hx).symm
  have hbx' : b ≠ transPt hH hab hx := (transPt_ne_right hH hab hx).symm
  refine eq_transPt_of_mem_lines hH h ha hxa ?_ ?_
  · rw [transPt_dir_self hH hab hx h, line_eq_line_affineDir hH hab]
    exact G.mem_line_right a.1 b.1
  · have hdir : affineDir hH hxa = affineDir hH hbx'.symm := by
      rw [affineDir_comm hH hxa.symm, affineDir_comm hH hbx',
        transPt_dir_right hH hab hx hbx' hxa.symm]
    rw [hdir, line_eq_line_affineDir hH hbx'.symm]
    exact G.mem_line_right (transPt hH hab hx).1 b.1

/-! ### 2. Three-Dimensional Spatial Prism Lemma -/

private lemma transPt_dir_eq_of_notMem_plane {H : Sub G} (hH : IsCoatom H)
    {a b x y : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1)
    (hy : y.1 ∉ pt (G := G) a.1 ⊔ pt (G := G) b.1 ⊔ pt (G := G) x.1)
    (hy_line : y.1 ∉ G.line a.1 b.1) :
    ∃ (hxy : x ≠ y) (hx'y' : transPt hH hab hx ≠ transPt hH hab hy_line),
      affineDir hH hx'y' = affineDir hH hxy := by
  let x' := transPt hH hab hx
  let y' := transPt hH hab hy_line
  let c : P := affineDir hH hab
  let hax : a ≠ x := ne_left_of_notMem_line hx
  let hay : a ≠ y := ne_left_of_notMem_line hy_line
  let dx : P := affineDir hH hax
  let dy : P := affineDir hH hay
  let W₀ : Sub G := pt (G := G) a.1 ⊔ pt (G := G) b.1 ⊔ pt (G := G) x.1
  let U : Sub G := W₀ ⊔ pt (G := G) y.1
  have hW₀rk : PaperLib.Order.rank W₀ = 3 := rank_sup_three_eq_three (val_ne hab) hx
  have hUrk : PaperLib.Order.rank U = 4 := by
    rw [rank_sup_atomOfPoint_of_notMem hy, hW₀rk]
  have haW₀ : a.1 ∈ W₀ := (le_sup_left : pt a.1 ⊔ pt b.1 ≤ W₀)
    (mem_sup_pt.mpr (G.mem_line_left a.1 b.1))
  have hbW₀ : b.1 ∈ W₀ := (le_sup_left : pt a.1 ⊔ pt b.1 ≤ W₀)
    (mem_sup_pt.mpr (G.mem_line_right a.1 b.1))
  have hxW₀ : x.1 ∈ W₀ := (le_sup_right : pt x.1 ≤ W₀) (mem_pt x.1)
  have hcW₀ : c ∈ W₀ := W₀.line_mem haW₀ hbW₀ (affineDir_mem_line hH hab)
  have haU : a.1 ∈ U := (le_sup_left : W₀ ≤ U) haW₀
  have hbU : b.1 ∈ U := (le_sup_left : W₀ ≤ U) hbW₀
  have hxU : x.1 ∈ U := (le_sup_left : W₀ ≤ U) hxW₀
  have hcU : c ∈ U := (le_sup_left : W₀ ≤ U) hcW₀
  have hyU : y.1 ∈ U := (le_sup_right : pt y.1 ≤ U) (mem_pt y.1)
  have hdxU : dx ∈ U := U.line_mem haU hxU (affineDir_mem_line hH hax)
  have hdyU : dy ∈ U := U.line_mem haU hyU (affineDir_mem_line hH hay)
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hxW₀)
  have hdx_ne_dy : dx ≠ dy := fun h ↦ by
    have hy_ax : y.1 ∈ G.line a.1 x.1 :=
      (collinear_iff_affineDir_eq hH hax hay).mpr h.symm
    exact hy (W₀.line_mem haW₀ hxW₀ hy_ax)
  have hc_not_xy : c ∉ G.line x.1 y.1 := fun hm ↦ by
    have hxc : x.1 ≠ c := fun h ↦ x.2 (h ▸ affineDir_mem_hyperplane hH hab)
    have hline : G.line x.1 c = G.line x.1 y.1 := G.line_eq_of_mem (val_ne hxy) hm hxc.symm
    exact hy (W₀.line_mem hxW₀ hcW₀ (hline ▸ G.mem_line_right x.1 y.1))
  have hb_not_dxdy : b.1 ∉ G.line dx dy := fun hm ↦
    b.2 (H.line_mem (affineDir_mem_hyperplane hH hax) (affineDir_mem_hyperplane hH hay) hm)
  let W₁ : Sub G := pt (G := G) x.1 ⊔ pt (G := G) y.1 ⊔ pt (G := G) c
  let W₂ : Sub G := pt (G := G) dx ⊔ pt (G := G) dy ⊔ pt (G := G) b.1
  have hW₁rk : PaperLib.Order.rank W₁ = 3 := rank_sup_three_eq_three (val_ne hxy) hc_not_xy
  have hW₂rk : PaperLib.Order.rank W₂ = 3 := rank_sup_three_eq_three hdx_ne_dy hb_not_dxdy
  have hW₁le : W₁ ≤ U := sup_le (sup_le (pt_le_of_mem hxU) (pt_le_of_mem hyU)) (pt_le_of_mem hcU)
  have hW₂le : W₂ ≤ U := sup_le (sup_le (pt_le_of_mem hdxU) (pt_le_of_mem hdyU)) (pt_le_of_mem hbU)
  have hy_not_ax : y.1 ∉ G.line a.1 x.1 := fun hm ↦ hy (W₀.line_mem haW₀ hxW₀ hm)
  let Q : Sub G := pt (G := G) a.1 ⊔ pt (G := G) x.1 ⊔ pt (G := G) y.1
  have hQrk : PaperLib.Order.rank Q = 3 := rank_sup_three_eq_three (val_ne hax) hy_not_ax
  have hWne : W₁ ≠ W₂ := fun heq ↦ by
    have hxW₂ : x.1 ∈ W₂ := heq ▸ (le_sup_left : pt x.1 ⊔ pt y.1 ≤ W₁)
      (mem_sup_pt.mpr (G.mem_line_left x.1 y.1))
    have hyW₂ : y.1 ∈ W₂ := heq ▸ (le_sup_left : pt x.1 ⊔ pt y.1 ≤ W₁)
      (mem_sup_pt.mpr (G.mem_line_right x.1 y.1))
    have hdxW₂ : dx ∈ W₂ := (le_sup_left : pt dx ⊔ pt dy ≤ W₂)
      (mem_sup_pt.mpr (G.mem_line_left dx dy))
    have haW₂ : a.1 ∈ W₂ := by
      have hline : G.line x.1 dx = G.line a.1 x.1 := by
        dsimp only [dx]
        rw [← affineDir_comm hH hax, line_eq_line_affineDir hH hax.symm, G.line_comm]
      exact W₂.line_mem hxW₂ hdxW₂ (hline ▸ G.mem_line_left a.1 x.1)
    have hQle : Q ≤ W₂ :=
      sup_le (sup_le (pt_le_of_mem haW₂) (pt_le_of_mem hxW₂)) (pt_le_of_mem hyW₂)
    have hQeq : Q = W₂ := eq_of_le_of_rank_eq hQle (hQrk.trans hW₂rk.symm)
    have hbQ : b.1 ∈ Q := hQeq ▸ (le_sup_right : pt b.1 ≤ W₂) (mem_pt b.1)
    have haQ : a.1 ∈ Q := (le_sup_left : pt a.1 ⊔ pt x.1 ≤ Q)
      (mem_sup_pt.mpr (G.mem_line_left a.1 x.1))
    have hxQ : x.1 ∈ Q := (le_sup_left : pt a.1 ⊔ pt x.1 ≤ Q)
      (mem_sup_pt.mpr (G.mem_line_right a.1 x.1))
    have hW₀le : W₀ ≤ Q := sup_le (sup_le (pt_le_of_mem haQ) (pt_le_of_mem hbQ)) (pt_le_of_mem hxQ)
    have hW₀eq : W₀ = Q := eq_of_le_of_rank_eq hW₀le (hW₀rk.trans hQrk.symm)
    have hyW₀ : y.1 ∈ W₀ := hW₀eq ▸ (le_sup_right : pt y.1 ≤ Q) (mem_pt y.1)
    exact hy hyW₀
  have hsup_ne : W₁ ≠ W₁ ⊔ W₂ := fun heq ↦
    hWne (eq_of_le_of_rank_eq (le_sup_right.trans heq.symm.le) (hW₂rk.trans hW₁rk.symm)).symm
  have hsup_gt : 3 < PaperLib.Order.rank (W₁ ⊔ W₂) :=
    hW₁rk ▸ PaperLib.Order.rank_strictMono (le_sup_left.lt_of_ne hsup_ne)
  have hsup_le_rk : PaperLib.Order.rank (W₁ ⊔ W₂) ≤ 4 :=
    hUrk ▸ PaperLib.Order.rank_mono (sup_le hW₁le hW₂le)
  have hinf_rk : PaperLib.Order.rank (W₁ ⊓ W₂) = 2 := by
    have hmod := rank_sup_add_rank_inf W₁ W₂
    omega
  have hx'W₁ : x'.1 ∈ W₁ := W₁.line_mem
    ((le_sup_left : pt x.1 ⊔ pt y.1 ≤ W₁) (mem_sup_pt.mpr (G.mem_line_left x.1 y.1)))
    ((le_sup_right : pt c ≤ W₁) (mem_pt c)) (transPt_mem_line_dir hH hab hx)
  have hx'W₂ : x'.1 ∈ W₂ := W₂.line_mem
    ((le_sup_right : pt b.1 ≤ W₂) (mem_pt b.1))
    ((le_sup_left : pt dx ⊔ pt dy ≤ W₂) (mem_sup_pt.mpr (G.mem_line_left dx dy)))
    (transPt_mem_line_side hH hab hx hax)
  have hy'W₁ : y'.1 ∈ W₁ := W₁.line_mem
    ((le_sup_left : pt x.1 ⊔ pt y.1 ≤ W₁) (mem_sup_pt.mpr (G.mem_line_right x.1 y.1)))
    ((le_sup_right : pt c ≤ W₁) (mem_pt c)) (transPt_mem_line_dir hH hab hy_line)
  have hy'W₂ : y'.1 ∈ W₂ := W₂.line_mem
    ((le_sup_right : pt b.1 ≤ W₂) (mem_pt b.1))
    ((le_sup_left : pt dx ⊔ pt dy ≤ W₂) (mem_sup_pt.mpr (G.mem_line_right dx dy)))
    (transPt_mem_line_side hH hab hy_line hay)
  have hx'y' : x' ≠ y' := fun heq ↦ by
    have h1 := transPt_dir_right hH hab hx (transPt_ne_right hH hab hx).symm hax
    have h2 := transPt_dir_right hH hab hy_line (transPt_ne_right hH hab hy_line).symm hay
    have heq_dir := affineDir_congr_right hH heq (transPt_ne_right hH hab hx).symm
      (transPt_ne_right hH hab hy_line).symm
    exact hdx_ne_dy (h1.symm.trans (heq_dir.trans h2))
  let dxy : P := affineDir hH hxy
  have hdxyW₁ : dxy ∈ W₁ := W₁.line_mem
    ((le_sup_left : pt x.1 ⊔ pt y.1 ≤ W₁) (mem_sup_pt.mpr (G.mem_line_left x.1 y.1)))
    ((le_sup_left : pt x.1 ⊔ pt y.1 ≤ W₁) (mem_sup_pt.mpr (G.mem_line_right x.1 y.1)))
    (affineDir_mem_line hH hxy)
  have hdxyW₂ : dxy ∈ W₂ := by
    have hQnotH : ¬ Q ≤ H := fun hle ↦
      a.2 (hle ((le_sup_left : pt a.1 ⊔ pt x.1 ≤ Q) (mem_sup_pt.mpr (G.mem_line_left a.1 x.1))))
    have hQH_rk : PaperLib.Order.rank (Q ⊓ H) = 2 := by
      have := rank_inf_coatom_add_one hH hQnotH
      omega
    have haQ : a.1 ∈ Q := (le_sup_left : pt a.1 ⊔ pt x.1 ≤ Q)
      (mem_sup_pt.mpr (G.mem_line_left a.1 x.1))
    have hxQ : x.1 ∈ Q := (le_sup_left : pt a.1 ⊔ pt x.1 ≤ Q)
      (mem_sup_pt.mpr (G.mem_line_right a.1 x.1))
    have hyQ : y.1 ∈ Q := (le_sup_right : pt y.1 ≤ Q) (mem_pt y.1)
    have hdx_in : dx ∈ Q ⊓ H := ⟨Q.line_mem haQ hxQ (affineDir_mem_line hH hax),
      affineDir_mem_hyperplane hH hax⟩
    have hdy_in : dy ∈ Q ⊓ H := ⟨Q.line_mem haQ hyQ (affineDir_mem_line hH hay),
      affineDir_mem_hyperplane hH hay⟩
    have hle_dxdy : pt (G := G) dx ⊔ pt (G := G) dy ≤ Q ⊓ H :=
      sup_le (pt_le_of_mem hdx_in) (pt_le_of_mem hdy_in)
    have heq_dxdy : pt (G := G) dx ⊔ pt (G := G) dy = Q ⊓ H :=
      eq_of_le_of_rank_eq hle_dxdy ((rank_sup_atomOfPoint_eq_two hdx_ne_dy).trans hQH_rk.symm)
    have hdxy_in : dxy ∈ Q ⊓ H := ⟨Q.line_mem hxQ hyQ (affineDir_mem_line hH hxy),
      affineDir_mem_hyperplane hH hxy⟩
    exact (le_sup_left : pt dx ⊔ pt dy ≤ W₂) (heq_dxdy ▸ hdxy_in)
  have hle_x'y' : pt (G := G) x'.1 ⊔ pt (G := G) y'.1 ≤ W₁ ⊓ W₂ :=
    sup_le (pt_le_of_mem ⟨hx'W₁, hx'W₂⟩) (pt_le_of_mem ⟨hy'W₁, hy'W₂⟩)
  have heq_x'y' : pt (G := G) x'.1 ⊔ pt (G := G) y'.1 = W₁ ⊓ W₂ :=
    eq_of_le_of_rank_eq hle_x'y' ((rank_sup_atomOfPoint_eq_two (val_ne hx'y')).trans hinf_rk.symm)
  have hdxy_line : dxy ∈ G.line x'.1 y'.1 := mem_sup_pt.mp (heq_x'y' ▸ ⟨hdxyW₁, hdxyW₂⟩)
  exact ⟨hxy, hx'y',
    (eq_affineDir_of_mem hH hx'y' (affineDir_mem_hyperplane hH hxy) hdxy_line).symm⟩

private lemma transPt_eq_transPt_of_notMem_plane {H : Sub G} (hH : IsCoatom H)
    {a b x y : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1)
    (hy : y.1 ∉ pt (G := G) a.1 ⊔ pt (G := G) b.1 ⊔ pt (G := G) x.1)
    (hy_ab : y.1 ∉ G.line a.1 b.1)
    (h : x ≠ transPt hH hab hx) (hy_xx' : y.1 ∉ G.line x.1 (transPt hH hab hx).1) :
    transPt hH h hy_xx' = transPt hH hab hy_ab := by
  symm
  obtain ⟨hxy, hx'y', hdir⟩ := transPt_dir_eq_of_notMem_plane hH hab hx hy hy_ab
  refine eq_transPt_of_mem_lines hH h hy_xx' hxy ?_ ?_
  · rw [transPt_dir_self hH hab hx h]
    exact transPt_mem_line_dir hH hab hy_ab
  · rw [← hdir, line_eq_line_affineDir hH hx'y']
    exact G.mem_line_right (transPt hH hab hx).1 (transPt hH hab hy_ab).1

private lemma transPt_eq_transPt_general (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {a b z x : AffinePoint G H} (hab : a ≠ b) (hz : z.1 ∉ G.line a.1 b.1)
    (hx_ab : x.1 ∉ G.line a.1 b.1) (hzz' : z ≠ transPt hH hab hz)
    (hx_zz' : x.1 ∉ G.line z.1 (transPt hH hab hz).1) :
    transPt hH hzz' hx_zz' = transPt hH hab hx_ab := by
  let W : Sub G := pt (G := G) a.1 ⊔ pt (G := G) b.1 ⊔ pt (G := G) z.1
  by_cases hxW : x.1 ∉ W
  · exact transPt_eq_transPt_of_notMem_plane hH hab hz hxW hx_ab hzz' hx_zz'
  · push Not at hxW
    have hWrk : PaperLib.Order.rank W = 3 := rank_sup_three_eq_three (val_ne hab) hz
    obtain ⟨w₀, hw₀H, hw₀W⟩ := exists_notMem_coatom_and_notMem hG hH (hWrk.symm ▸ hht)
    let w : AffinePoint G H := ⟨w₀, hw₀H⟩
    have haW : a.1 ∈ W := (le_sup_left : pt a.1 ⊔ pt b.1 ≤ W)
      (mem_sup_pt.mpr (G.mem_line_left a.1 b.1))
    have hbW : b.1 ∈ W := (le_sup_left : pt a.1 ⊔ pt b.1 ≤ W)
      (mem_sup_pt.mpr (G.mem_line_right a.1 b.1))
    have hzW : z.1 ∈ W := (le_sup_right : pt z.1 ≤ W) (mem_pt z.1)
    have hz'W : (transPt hH hab hz).1 ∈ W :=
      W.line_mem hzW (W.line_mem haW hbW (affineDir_mem_line hH hab))
        (transPt_mem_line_dir hH hab hz)
    have hw_ab : w.1 ∉ G.line a.1 b.1 := fun hm ↦ hw₀W (W.line_mem haW hbW hm)
    have hw_zz' : w.1 ∉ G.line z.1 (transPt hH hab hz).1 := fun hm ↦ hw₀W (W.line_mem hzW hz'W hm)
    have hw'_eq : transPt hH hzz' hw_zz' = transPt hH hab hw_ab :=
      transPt_eq_transPt_of_notMem_plane hH hab hz hw₀W hw_ab hzz' hw_zz'
    have hx_not_abw : x.1 ∉ pt (G := G) a.1 ⊔ pt (G := G) b.1 ⊔ pt (G := G) w.1 :=
      notMem_plane_swap hab haW hbW hxW hx_ab hw₀W
    have hx_not_zz'w : x.1 ∉ pt (G := G) z.1 ⊔ pt (G := G) (transPt hH hab hz).1 ⊔
        pt (G := G) w.1 :=
      notMem_plane_swap hzz' hzW hz'W hxW hx_zz' hw₀W
    have hww' : w ≠ transPt hH hab hw_ab := (transPt_ne_self hH hab hw_ab).symm
    have hx_ww' : x.1 ∉ G.line w.1 (transPt hH hab hw_ab).1 := by
      intro hm
      let Wabw : Sub G := pt (G := G) a.1 ⊔ pt (G := G) b.1 ⊔ pt (G := G) w.1
      have ha' : a.1 ∈ Wabw := (le_sup_left : pt a.1 ⊔ pt b.1 ≤ Wabw)
        (mem_sup_pt.mpr (G.mem_line_left a.1 b.1))
      have hb' : b.1 ∈ Wabw := (le_sup_left : pt a.1 ⊔ pt b.1 ≤ Wabw)
        (mem_sup_pt.mpr (G.mem_line_right a.1 b.1))
      have hw' : w.1 ∈ Wabw := (le_sup_right : pt w.1 ≤ Wabw) (mem_pt w.1)
      have hw'_mem : (transPt hH hab hw_ab).1 ∈ Wabw :=
        Wabw.line_mem hw' (Wabw.line_mem ha' hb' (affineDir_mem_line hH hab))
          (transPt_mem_line_dir hH hab hw_ab)
      exact hx_not_abw (Wabw.line_mem hw' hw'_mem hm)
    have hx_ww'_zz' : x.1 ∉ G.line w.1 (transPt hH hzz' hw_zz').1 := by
      rwa [hw'_eq]
    have h1 := transPt_eq_transPt_of_notMem_plane hH hab hw_ab hx_not_abw hx_ab hww' hx_ww'
    have h2 := transPt_eq_transPt_of_notMem_plane hH hzz' hw_zz' hx_not_zz'w hx_zz'
      (transPt_ne_self hH hzz' hw_zz').symm hx_ww'_zz'
    have h12 := transPt_congr_right hH hw'_eq (transPt_ne_self hH hzz' hw_zz').symm hww'
      hx_ww'_zz' hx_ww'
    exact h2.symm.trans (h12.trans h1)

/-! ### 3. Global Translation Map Construction -/

private lemma exists_base_notMem_line (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) :
    ∃ z : AffinePoint G H, z.1 ∉ G.line a.1 b.1 := by
  let Lab : Sub G := pt (G := G) a.1 ⊔ pt (G := G) b.1
  have hLab_rk : PaperLib.Order.rank Lab = 2 := rank_sup_atomOfPoint_eq_two (val_ne hab)
  obtain ⟨z₀, hz₀H, hz₀L⟩ := exists_notMem_coatom_and_notMem hG hH (hLab_rk.symm ▸ hht)
  exact ⟨⟨z₀, hz₀H⟩, fun hm ↦ hz₀L (mem_sup_pt.mpr hm)⟩

private noncomputable def transMap (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) (x : AffinePoint G H) : AffinePoint G H := by
  classical
  exact if hx : x.1 ∉ G.line a.1 b.1 then
    transPt hH hab hx
  else
    let z₀ := Classical.choose (exists_base_notMem_line hG (by omega) hH hab)
    have hz₀ : z₀.1 ∉ G.line a.1 b.1 :=
      Classical.choose_spec (exists_base_notMem_line hG (by omega) hH hab)
    have hzz' : z₀ ≠ transPt hH hab hz₀ := (transPt_ne_self hH hab hz₀).symm
    have hx_zz' : x.1 ∉ G.line z₀.1 (transPt hH hab hz₀).1 :=
      notMem_line_of_dir_eq hH hab hzz' (transPt_dir_self hH hab hz₀ hzz').symm hz₀
        (not_not.mp hx)
    transPt hH hzz' hx_zz'

private lemma transMap_eq_of_notMem_base (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b) (hx : x.1 ∉ G.line a.1 b.1) :
    transMap hG hht hH hab x = transPt hH hab hx := by
  dsimp only [transMap]
  split_ifs
  rfl

private lemma transMap_eq_of_notMem_aux (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {a b x : AffinePoint G H} (hab : a ≠ b)
    (hx' : x.1 ∉ G.line (Classical.choose (exists_base_notMem_line hG (by omega) hH hab)).1
      (transPt hH hab (Classical.choose_spec (exists_base_notMem_line hG (by omega) hH hab))).1) :
    transMap hG hht hH hab x =
      transPt hH (transPt_ne_self hH hab
        (Classical.choose_spec (exists_base_notMem_line hG (by omega) hH hab))).symm hx' := by
  dsimp only [transMap]
  split_ifs with hx
  · rfl
  · exact (transPt_eq_transPt_general hG hht hH hab _ hx _ hx').symm

private lemma transMap_apply_left (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) :
    transMap hG hht hH hab a = b := by
  have hz₀ := Classical.choose_spec (exists_base_notMem_line hG (by omega) hH hab)
  have ha' := left_notMem_line_transPt hH hab hz₀
  rw [transMap_eq_of_notMem_aux hG hht hH hab ha']
  exact transPt_eq_left hH hab hz₀ _ ha'

private lemma transMap_ne_self (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) (x : AffinePoint G H) :
    transMap hG hht hH hab x ≠ x := by
  dsimp only [transMap]
  split_ifs with hx
  · exact transPt_ne_self hH _ _
  · exact transPt_ne_self hH hab hx

private lemma transMap_dir_self (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) (x : AffinePoint G H)
    (h : x ≠ transMap hG hht hH hab x) :
    affineDir hH h = affineDir hH hab := by
  by_cases hx : x.1 ∉ G.line a.1 b.1
  · have hfx := transMap_eq_of_notMem_base hG hht hH hab hx
    exact (affineDir_congr_right hH hfx h (transPt_ne_self hH hab hx).symm).trans
      (transPt_dir_self hH hab hx (transPt_ne_self hH hab hx).symm)
  · let z₀ := Classical.choose (exists_base_notMem_line hG (by omega) hH hab)
    have hz₀ : z₀.1 ∉ G.line a.1 b.1 :=
      Classical.choose_spec (exists_base_notMem_line hG (by omega) hH hab)
    have hzz' : z₀ ≠ transPt hH hab hz₀ := (transPt_ne_self hH hab hz₀).symm
    have hx' : x.1 ∉ G.line z₀.1 (transPt hH hab hz₀).1 :=
      notMem_line_of_dir_eq hH hab hzz' (transPt_dir_self hH hab hz₀ hzz').symm hz₀
        (not_not.mp hx)
    have hfx := transMap_eq_of_notMem_aux hG hht hH hab hx'
    exact (affineDir_congr_right hH hfx h (transPt_ne_self hH hzz' hx').symm).trans
      ((transPt_dir_self hH hzz' hx' (transPt_ne_self hH hzz' hx').symm).trans
        (transPt_dir_self hH hab hz₀ hzz'))

private lemma transMap_eq_transPt_of_shared_base (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {a b p q u x : AffinePoint G H} (hab : a ≠ b) (hpq : p ≠ q)
    (hu_pq : u.1 ∉ G.line p.1 q.1) (hx_pq : x.1 ∉ G.line p.1 q.1)
    (hfu : transMap hG hht hH hab u = transPt hH hpq hu_pq)
    (hfx : transMap hG hht hH hab x = transPt hH hpq hx_pq)
    (hu : u ≠ transMap hG hht hH hab u)
    (hx : x.1 ∉ G.line u.1 (transMap hG hht hH hab u).1) :
    transMap hG hht hH hab x = transPt hH hu hx := by
  have hu' : u ≠ transPt hH hpq hu_pq := by rwa [← hfu]
  have hx' : x.1 ∉ G.line u.1 (transPt hH hpq hu_pq).1 := by rwa [← hfu]
  have hgen := transPt_eq_transPt_general hG hht hH hpq hu_pq hx_pq hu' hx'
  exact hfx.trans (hgen.symm.trans (transPt_congr_right hH hfu.symm hu' hu hx' hx))

private lemma transMap_eq_transPt (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {a b u x : AffinePoint G H} (hab : a ≠ b)
    (hu : u ≠ transMap hG hht hH hab u) (hx : x.1 ∉ G.line u.1 (transMap hG hht hH hab u).1) :
    transMap hG hht hH hab x = transPt hH hu hx := by
  let z₀ := Classical.choose (exists_base_notMem_line hG (by omega) hH hab)
  have hz₀ : z₀.1 ∉ G.line a.1 b.1 :=
    Classical.choose_spec (exists_base_notMem_line hG (by omega) hH hab)
  have hzz' : z₀ ≠ transPt hH hab hz₀ := (transPt_ne_self hH hab hz₀).symm
  by_cases hboth_ab : u.1 ∉ G.line a.1 b.1 ∧ x.1 ∉ G.line a.1 b.1
  · exact transMap_eq_transPt_of_shared_base hG hht hH hab hab hboth_ab.1 hboth_ab.2
      (transMap_eq_of_notMem_base hG hht hH hab hboth_ab.1)
      (transMap_eq_of_notMem_base hG hht hH hab hboth_ab.2) hu hx
  by_cases hboth_zz' :
      u.1 ∉ G.line z₀.1 (transPt hH hab hz₀).1 ∧ x.1 ∉ G.line z₀.1 (transPt hH hab hz₀).1
  · exact transMap_eq_transPt_of_shared_base hG hht hH hab hzz' hboth_zz'.1 hboth_zz'.2
      (transMap_eq_of_notMem_aux hG hht hH hab hboth_zz'.1)
      (transMap_eq_of_notMem_aux hG hht hH hab hboth_zz'.2) hu hx
  let W₀ : Sub G := pt (G := G) a.1 ⊔ pt (G := G) b.1 ⊔ pt (G := G) z₀.1
  have hW₀rk : PaperLib.Order.rank W₀ = 3 := rank_sup_three_eq_three (val_ne hab) hz₀
  obtain ⟨w₀, hw₀H, hw₀W⟩ := exists_notMem_coatom_and_notMem hG hH (hW₀rk.symm ▸ hht)
  let w : AffinePoint G H := ⟨w₀, hw₀H⟩
  have haW : a.1 ∈ W₀ := (le_sup_left : pt a.1 ⊔ pt b.1 ≤ W₀)
    (mem_sup_pt.mpr (G.mem_line_left a.1 b.1))
  have hbW : b.1 ∈ W₀ := (le_sup_left : pt a.1 ⊔ pt b.1 ≤ W₀)
    (mem_sup_pt.mpr (G.mem_line_right a.1 b.1))
  have hzW : z₀.1 ∈ W₀ := (le_sup_right : pt z₀.1 ≤ W₀) (mem_pt z₀.1)
  have hz'W : (transPt hH hab hz₀).1 ∈ W₀ :=
    W₀.line_mem hzW (W₀.line_mem haW hbW (affineDir_mem_line hH hab))
      (transPt_mem_line_dir hH hab hz₀)
  have hwb : w.1 ∉ G.line a.1 b.1 := fun hm ↦ hw₀W (W₀.line_mem haW hbW hm)
  have hwz : w.1 ∉ G.line z₀.1 (transPt hH hab hz₀).1 := fun hm ↦ hw₀W (W₀.line_mem hzW hz'W hm)
  have hww' : w ≠ transMap hG hht hH hab w := (transMap_ne_self hG hht hH hab w).symm
  have hfw_dir : affineDir hH hww' = affineDir hH hab :=
    transMap_dir_self hG hht hH hab w hww'
  have hnot_ww' : ∀ y : AffinePoint G H,
      (y.1 ∈ G.line a.1 b.1 ∨ y.1 ∈ G.line z₀.1 (transPt hH hab hz₀).1) →
      ∃ hy : y.1 ∉ G.line w.1 (transMap hG hht hH hab w).1,
        transMap hG hht hH hab y = transPt hH hww' hy := by
    intro y hy
    rcases hy with hy_ab | hy_zz'
    · have hy_not_zz' : y.1 ∉ G.line z₀.1 (transPt hH hab hz₀).1 :=
        notMem_line_of_dir_eq hH hab hzz' (transPt_dir_self hH hab hz₀ hzz').symm hz₀ hy_ab
      have hy_ww' : y.1 ∉ G.line w.1 (transMap hG hht hH hab w).1 :=
        notMem_line_of_dir_eq hH hab hww' hfw_dir.symm hwb hy_ab
      exact ⟨hy_ww', transMap_eq_transPt_of_shared_base hG hht hH hab hzz' hwz hy_not_zz'
        (transMap_eq_of_notMem_aux hG hht hH hab hwz)
        (transMap_eq_of_notMem_aux hG hht hH hab hy_not_zz') hww' hy_ww'⟩
    · have hy_not_ab : y.1 ∉ G.line a.1 b.1 :=
        notMem_line_of_dir_eq hH hzz' hab (transPt_dir_self hH hab hz₀ hzz')
          (left_notMem_line_transPt hH hab hz₀) hy_zz'
      have hy_ww' : y.1 ∉ G.line w.1 (transMap hG hht hH hab w).1 :=
        notMem_line_of_dir_eq hH hzz' hww'
          ((transPt_dir_self hH hab hz₀ hzz').trans hfw_dir.symm) hwz hy_zz'
      exact ⟨hy_ww', transMap_eq_transPt_of_shared_base hG hht hH hab hab hwb hy_not_ab
        (transMap_eq_of_notMem_base hG hht hH hab hwb)
        (transMap_eq_of_notMem_base hG hht hH hab hy_not_ab) hww' hy_ww'⟩
  have hu_or : u.1 ∈ G.line a.1 b.1 ∨ u.1 ∈ G.line z₀.1 (transPt hH hab hz₀).1 := by
    by_contra! h
    have hx_ab : x.1 ∈ G.line a.1 b.1 := by
      by_contra h'
      exact hboth_ab ⟨h.1, h'⟩
    have hx_zz' : x.1 ∈ G.line z₀.1 (transPt hH hab hz₀).1 := by
      by_contra h'
      exact hboth_zz' ⟨h.2, h'⟩
    exact notMem_line_of_dir_eq hH hab hzz' (transPt_dir_self hH hab hz₀ hzz').symm hz₀
      hx_ab hx_zz'
  have hx_or : x.1 ∈ G.line a.1 b.1 ∨ x.1 ∈ G.line z₀.1 (transPt hH hab hz₀).1 := by
    by_contra! h
    have hu_ab : u.1 ∈ G.line a.1 b.1 := by
      by_contra h'
      exact hboth_ab ⟨h', h.1⟩
    have hu_zz' : u.1 ∈ G.line z₀.1 (transPt hH hab hz₀).1 := by
      by_contra h'
      exact hboth_zz' ⟨h', h.2⟩
    exact notMem_line_of_dir_eq hH hab hzz' (transPt_dir_self hH hab hz₀ hzz').symm hz₀
      hu_ab hu_zz'
  obtain ⟨hu_ww', hfu_w⟩ := hnot_ww' u hu_or
  obtain ⟨hx_ww', hfx_w⟩ := hnot_ww' x hx_or
  exact transMap_eq_transPt_of_shared_base hG hht hH hab hww' hu_ww' hx_ww' hfu_w hfx_w hu hx

private lemma transMap_left_inv (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) (x : AffinePoint G H) :
    transMap hG hht hH hab.symm (transMap hG hht hH hab x) = x := by
  by_cases hx : x.1 ∉ G.line a.1 b.1
  · have hfx := transMap_eq_of_notMem_base hG hht hH hab hx
    have hfx_not : (transPt hH hab hx).1 ∉ G.line b.1 a.1 :=
      G.line_comm a.1 b.1 ▸ transPt_notMem_line hH hab hx
    rw [hfx, transMap_eq_of_notMem_base hG hht hH hab.symm hfx_not]
    exact transPt_symm hH hab hx hfx_not
  · push Not at hx
    obtain ⟨u, hu⟩ := exists_base_notMem_line hG (by omega) hH hab
    let u' := transPt hH hab hu
    have hfu : transMap hG hht hH hab u = u' := transMap_eq_of_notMem_base hG hht hH hab hu
    have hu'_not : u'.1 ∉ G.line b.1 a.1 := G.line_comm a.1 b.1 ▸ transPt_notMem_line hH hab hu
    have hgu' : transMap hG hht hH hab.symm u' = u := by
      rw [transMap_eq_of_notMem_base hG hht hH hab.symm hu'_not]
      exact transPt_symm hH hab hu hu'_not
    have huu' : u ≠ u' := (transPt_ne_self hH hab hu).symm
    have hx_uu' : x.1 ∉ G.line u.1 u'.1 :=
      notMem_line_of_dir_eq hH hab huu' (transPt_dir_self hH hab hu huu').symm hu hx
    have hu_f : u ≠ transMap hG hht hH hab u := by rwa [hfu]
    have hx_f : x.1 ∉ G.line u.1 (transMap hG hht hH hab u).1 := by rwa [hfu]
    have hfx : transMap hG hht hH hab x = transPt hH huu' hx_uu' :=
      (transMap_eq_transPt hG hht hH hab hu_f hx_f).trans
        (transPt_congr_right hH hfu hu_f huu' hx_f hx_uu')
    have hfx_not : (transPt hH huu' hx_uu').1 ∉ G.line u'.1 u.1 :=
      G.line_comm u.1 u'.1 ▸ transPt_notMem_line hH huu' hx_uu'
    have hu'_g : u' ≠ transMap hG hht hH hab.symm u' := by
      rw [hgu']
      exact huu'.symm
    have hfx_g : (transPt hH huu' hx_uu').1 ∉ G.line u'.1 (transMap hG hht hH hab.symm u').1 := by
      rwa [hgu']
    rw [hfx]
    exact (transMap_eq_transPt hG hht hH hab.symm hu'_g hfx_g).trans
      ((transPt_congr_right hH hgu' hu'_g huu'.symm hfx_g hfx_not).trans
        (transPt_symm hH huu' hx_uu' hfx_not))

private noncomputable def transDilatation (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) : AffineDilatation hH where
  toEquiv :=
    { toFun := transMap hG hht hH hab
      invFun := transMap hG hht hH hab.symm
      left_inv := transMap_left_inv hG hht hH hab
      right_inv := transMap_left_inv hG hht hH hab.symm }
  map_dir := by
    intro x y hxy
    let f := transMap hG hht hH hab
    have hfx_ne : x ≠ f x := (transMap_ne_self hG hht hH hab x).symm
    have hfy_ne : y ≠ f y := (transMap_ne_self hG hht hH hab y).symm
    have hfinj : Function.Injective f :=
      Function.LeftInverse.injective (transMap_left_inv hG hht hH hab)
    have hfxy : f x ≠ f y := hfinj.ne hxy
    by_cases hy : y.1 ∉ G.line x.1 (f x).1
    · have hfy_eq : f y = transPt hH hfx_ne hy :=
        transMap_eq_transPt hG hht hH hab hfx_ne hy
      have hfxy' : f x ≠ transPt hH hfx_ne hy := by rwa [← hfy_eq]
      exact (affineDir_congr_right hH hfy_eq hfxy hfxy').trans
        (transPt_dir_right hH hfx_ne hy hfxy' hxy)
    · push Not at hy
      let c : P := affineDir hH hab
      have hcH : c ∈ H := affineDir_mem_hyperplane hH hab
      have hxc : x.1 ≠ c := fun h ↦ x.2 (h ▸ hcH)
      have hyc : y.1 ≠ c := fun h ↦ y.2 (h ▸ hcH)
      have hfx_dir : affineDir hH hfx_ne = c := transMap_dir_self hG hht hH hab x hfx_ne
      have hfy_dir : affineDir hH hfy_ne = c := transMap_dir_self hG hht hH hab y hfy_ne
      have hy_xc : y.1 ∈ G.line x.1 c := by
        rwa [← hfx_dir, line_eq_line_affineDir hH hfx_ne]
      have hxy_dir : affineDir hH hxy = c := affineDir_eq_of_mem_line hH hxy hcH hy_xc
      have hfx_xc : (f x).1 ∈ G.line x.1 c := by
        rw [← hfx_dir, line_eq_line_affineDir hH hfx_ne]
        exact G.mem_line_right x.1 (f x).1
      have hfy_yc : (f y).1 ∈ G.line y.1 c := by
        rw [← hfy_dir, line_eq_line_affineDir hH hfy_ne]
        exact G.mem_line_right y.1 (f y).1
      have hline_yc : G.line y.1 c = G.line x.1 c :=
        G.line_eq_of_mem_of_ne hxc hy_xc (G.mem_line_right x.1 c) hyc
      have hfy_xc : (f y).1 ∈ G.line x.1 c := hline_yc ▸ hfy_yc
      have hline_f : G.line (f x).1 (f y).1 = G.line x.1 c :=
        G.line_eq_of_mem_of_ne hxc hfx_xc hfy_xc (val_ne hfxy)
      have hc_in : c ∈ G.line (f x).1 (f y).1 := hline_f ▸ G.mem_line_right x.1 c
      exact (eq_affineDir_of_mem hH hfxy hcH hc_in).symm.trans hxy_dir.symm

end Helpers

/-! ### 4. Existence, Uniqueness, and Functional Calculus of Translations -/

section ExistenceAndUniqueness

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

/-- In a finite-dimensional irreducible projective geometry of rank greater than `3`, for any two
affine points `a, b` outside a hyperplane `H`, there exists a translation mapping `a` to `b`. -/
theorem exists_translation_apply_eq (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a b : AffinePoint G H) :
    ∃ τ : AffineDilatation hH, τ.IsTranslation ∧ τ a = b := by
  by_cases hab : a = b
  · subst hab
    exact ⟨1, AffineDilatation.isTranslation_one, rfl⟩
  · refine ⟨transDilatation hG hht hH hab, ?_, transMap_apply_left hG hht hH hab⟩
    exact AffineDilatation.isTranslation_iff.mpr (Or.inr (transMap_ne_self hG hht hH hab))

/-- In a finite-dimensional irreducible projective geometry of rank greater than `3`, there is a
unique translation mapping `a` to `b`. -/
theorem existsUnique_translation_apply_eq (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a b : AffinePoint G H) :
    ∃! τ : AffineDilatation hH, τ.IsTranslation ∧ τ a = b := by
  obtain ⟨τ, hτ, hτa⟩ := exists_translation_apply_eq hG hht hH a b
  exact ⟨τ, ⟨hτ, hτa⟩, fun σ ⟨hσ, hσa⟩ ↦
    hσ.eq_of_apply_eq hG (by omega) hτ (hσa.trans hτa.symm)⟩

/-- The unique affine translation mapping `a` to `b` in rank strictly greater than `3`. -/
noncomputable def translationOfPoints (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a b : AffinePoint G H) : AffineDilatation hH :=
  Classical.choose (exists_translation_apply_eq hG hht hH a b)

/-- `translationOfPoints` is a translation. -/
theorem translationOfPoints_isTranslation (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a b : AffinePoint G H) :
    (translationOfPoints hG hht hH a b).IsTranslation :=
  (Classical.choose_spec (exists_translation_apply_eq hG hht hH a b)).1

/-- `translationOfPoints` maps `a` to `b`. -/
@[simp]
theorem translationOfPoints_apply (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a b : AffinePoint G H) :
    translationOfPoints hG hht hH a b a = b :=
  (Classical.choose_spec (exists_translation_apply_eq hG hht hH a b)).2

/-- Characterization of `translationOfPoints`: any translation sending `a` to `b` coincides with
`translationOfPoints`. -/
theorem eq_translationOfPoints (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {τ : AffineDilatation hH} (hτ : τ.IsTranslation)
    {a b : AffinePoint G H} (hab : τ a = b) :
    τ = translationOfPoints hG hht hH a b :=
  hτ.eq_of_apply_eq hG (by omega) (translationOfPoints_isTranslation hG hht hH a b)
    (hab.trans (translationOfPoints_apply hG hht hH a b).symm)

/-- The translation from `a` to `a` is the identity. -/
@[simp]
theorem translationOfPoints_self (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a : AffinePoint G H) :
    translationOfPoints hG hht hH a a = 1 :=
  (eq_translationOfPoints hG hht hH AffineDilatation.isTranslation_one rfl).symm

/-- The inverse of the translation from `a` to `b` is the translation from `b` to `a`. -/
theorem translationOfPoints_inv (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a b : AffinePoint G H) :
    (translationOfPoints hG hht hH a b)⁻¹ = translationOfPoints hG hht hH b a := by
  have hinv_apply : (translationOfPoints hG hht hH a b)⁻¹ b = a := by
    have h := congrArg (fun x ↦ (translationOfPoints hG hht hH a b)⁻¹ x)
      (translationOfPoints_apply hG hht hH a b)
    simpa only [AffineDilatation.inv_apply_apply] using h.symm
  exact eq_translationOfPoints hG hht hH
    (translationOfPoints_isTranslation hG hht hH a b).inv hinv_apply

/-- Composition of point-to-point translations satisfies the Chasles relation. -/
theorem translationOfPoints_mul (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a b c : AffinePoint G H) :
    translationOfPoints hG hht hH b c * translationOfPoints hG hht hH a b =
      translationOfPoints hG hht hH a c :=
  eq_translationOfPoints hG hht hH
    ((translationOfPoints_isTranslation hG hht hH b c).mul hG (by omega)
      (translationOfPoints_isTranslation hG hht hH a b))
    (by simp only [AffineDilatation.mul_apply, translationOfPoints_apply])

end ExistenceAndUniqueness

/-! ### 5. Translation Directions and Commutativity -/

section DirectionAndCommutativity

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

private lemma exists_translationDir (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {τ : AffineDilatation hH} (hτ : τ.IsTranslation) (hne : τ ≠ 1) :
    ∃ c : P, ∀ x : AffinePoint G H, c = affineDir hH (hτ.ne_of_ne_one hne x).symm := by
  obtain ⟨x₀⟩ := exists_affinePoint hH
  exact ⟨affineDir hH (hτ.ne_of_ne_one hne x₀).symm,
    fun x ↦ hτ.dir_eq hG hht hne x₀ x⟩

/-- The constant direction point on the hyperplane `H` associated with a non-identity
translation in rank strictly greater than `2`. -/
noncomputable def translationDir (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {τ : AffineDilatation hH} (hτ : τ.IsTranslation) (hne : τ ≠ 1) : P :=
  Classical.choose (exists_translationDir hG hht hH hτ hne)

/-- `translationDir` equals the affine direction from any point `x` to `τ x`. -/
theorem translationDir_eq_affineDir (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {τ : AffineDilatation hH} (hτ : τ.IsTranslation) (hne : τ ≠ 1)
    (x : AffinePoint G H) :
    translationDir hG hht hH hτ hne = affineDir hH (hτ.ne_of_ne_one hne x).symm :=
  Classical.choose_spec (exists_translationDir hG hht hH hτ hne) x

/-- The direction of any non-identity translation lies on the hyperplane `H`. -/
theorem translationDir_mem_hyperplane (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {τ : AffineDilatation hH} (hτ : τ.IsTranslation) (hne : τ ≠ 1) :
    translationDir hG hht hH hτ hne ∈ H := by
  obtain ⟨x₀⟩ := exists_affinePoint hH
  rw [translationDir_eq_affineDir hG hht hH hτ hne x₀]
  exact affineDir_mem_hyperplane hH _

/-- Every affine point `x` is mapped by `τ` onto the projective line through `x` and
`translationDir`. -/
theorem translation_apply_mem_line (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {τ : AffineDilatation hH} (hτ : τ.IsTranslation) (hne : τ ≠ 1)
    (x : AffinePoint G H) :
    (τ x).1 ∈ G.line x.1 (translationDir hG hht hH hτ hne) := by
  rw [translationDir_eq_affineDir hG hht hH hτ hne x,
    line_eq_line_affineDir hH (hτ.ne_of_ne_one hne x).symm]
  exact G.mem_line_right x.1 (τ x).1

/-- The inverse of a non-identity translation has the same direction. -/
theorem translationDir_inv (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {τ : AffineDilatation hH} (hτ : τ.IsTranslation) (hne : τ ≠ 1) :
    translationDir hG hht hH hτ.inv (inv_ne_one.mpr hne) =
      translationDir hG hht hH hτ hne := by
  obtain ⟨x₀⟩ := exists_affinePoint hH
  rw [translationDir_eq_affineDir hG hht hH hτ.inv (inv_ne_one.mpr hne) x₀,
    translationDir_eq_affineDir hG hht hH hτ hne (τ⁻¹ x₀)]
  apply eq_affineDir_of_mem hH (hτ.ne_of_ne_one hne (τ⁻¹ x₀)).symm
    (affineDir_mem_hyperplane hH _)
  have hmem := affineDir_mem_line hH (hτ.inv.ne_of_ne_one (inv_ne_one.mpr hne) x₀).symm
  have h1 : (τ (τ⁻¹ x₀)).1 = x₀.1 := congrArg Subtype.val (AffineDilatation.apply_inv_apply τ x₀)
  rw [G.line_comm]
  simpa only [h1] using hmem

/-- In rank strictly greater than `3`, every direction point `c ∈ H` is realized by a
non-identity translation. -/
theorem exists_translation_with_dir (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {c : P} (hc : c ∈ H) :
    ∃ (τ : AffineDilatation hH) (hτ : τ.IsTranslation) (hne : τ ≠ 1),
      translationDir hG (by omega) hH hτ hne = c := by
  obtain ⟨a⟩ := exists_affinePoint hH
  obtain ⟨b, hab, hdir⟩ := exists_affinePoint_on_line_hyperplane hG hH a hc
  let τ := translationOfPoints hG hht hH a b
  have hτ : τ.IsTranslation := translationOfPoints_isTranslation hG hht hH a b
  have hτa : τ a = b := translationOfPoints_apply hG hht hH a b
  have hne : τ ≠ 1 := fun h ↦ hab (hτa.symm.trans (by rw [h]; rfl)).symm
  refine ⟨τ, hτ, hne, ?_⟩
  rw [translationDir_eq_affineDir hG (by omega) hH hτ hne a]
  exact (affineDir_congr_right hH hτa (hτ.ne_of_ne_one hne a).symm hab).trans hdir

/-- If an affine dilatation maps an affine point `a` into a line `G.line a b`, then it preserves
all affine points of that line. -/
theorem translation_mem_line_of_apply_mem_line
    {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}
    {δ : AffineDilatation hH}
    {a b : AffinePoint G H} (hab : a ≠ b) (ha : (δ a).1 ∈ G.line a.1 b.1) :
    ∀ x : AffinePoint G H, x.1 ∈ G.line a.1 b.1 → (δ x).1 ∈ G.line a.1 b.1 := by
  intro x hx
  have hne : δ a ≠ δ b := (EquivLike.injective δ).ne hab
  have hdir_mem : affineDir hH hab ∈ G.line a.1 b.1 := affineDir_mem_line hH hab
  have hδa_ne_dir : (δ a).1 ≠ affineDir hH hab :=
    fun h ↦ (δ a).2 (h ▸ affineDir_mem_hyperplane hH hab)
  have hline_dir : G.line (δ a).1 (affineDir hH hab) = G.line a.1 b.1 :=
    G.line_eq_of_mem_of_ne (val_ne hab) ha hdir_mem hδa_ne_dir
  have hδb_mem : (δ b).1 ∈ G.line a.1 b.1 := hline_dir ▸ δ.map_mem_line hab
  have hline_δ : G.line (δ a).1 (δ b).1 = G.line a.1 b.1 :=
    G.line_eq_of_mem_of_ne (val_ne hab) ha hδb_mem (val_ne hne)
  exact hline_δ ▸ δ.map_mem_line_of_mem hx

private lemma translationDir_congr (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : Sub G)) {H : Sub G} (hH : IsCoatom H)
    {σ τ : AffineDilatation hH} (heq : σ = τ)
    (hσ : σ.IsTranslation) (hσ1 : σ ≠ 1) (hτ : τ.IsTranslation) (hτ1 : τ ≠ 1) :
    translationDir hG hht hH hσ hσ1 = translationDir hG hht hH hτ hτ1 := by
  subst heq
  rfl

/-- In a finite-dimensional irreducible projective geometry of rank greater than `3`, any two
affine translations commute. -/
theorem translation_comm (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {σ τ : AffineDilatation hH} (hσ : σ.IsTranslation) (hτ : τ.IsTranslation) :
    σ * τ = τ * σ := by
  by_cases hσ1 : σ = 1
  · simp only [hσ1, one_mul, mul_one]
  by_cases hτ1 : τ = 1
  · simp only [hτ1, one_mul, mul_one]
  have hht2 : 2 < PaperLib.Order.rank (⊤ : Sub G) := by omega
  obtain ⟨o⟩ := exists_affinePoint hH
  by_cases hdir : translationDir hG hht2 hH hσ hσ1 ≠ translationDir hG hht2 hH hτ hτ1
  · rw [translationDir_eq_affineDir hG hht2 hH hσ hσ1 o,
      translationDir_eq_affineDir hG hht2 hH hτ hτ1 o] at hdir
    exact hσ.comm_of_dir_ne hG hht2 hτ hσ1 hτ1 o hdir
  · push Not at hdir
    let cσ : P := translationDir hG hht2 hH hσ hσ1
    have hlt : PaperLib.Order.rank (pt (G := G) cσ) < PaperLib.Order.rank H := by
      have hHrk := rank_coatom_add_one hH
      rw [rank_atomOfPoint]
      omega
    obtain ⟨d, hdH, hdc⟩ := exists_mem_notMem_of_rank_lt hlt
    have hdc_ne : d ≠ cσ := fun h ↦
      hdc ((_root_.Order.ProjectiveGeometry.Subspace.mem_atomOfPoint cσ d).mpr h)
    obtain ⟨ρ, hρ, hρ1, hρdir⟩ := exists_translation_with_dir hG hht hH hdH
    have hcomm_ρ : σ * ρ = ρ * σ := by
      have hne_dir : affineDir hH (hσ.ne_of_ne_one hσ1 o).symm ≠
          affineDir hH (hρ.ne_of_ne_one hρ1 o).symm := by
        rw [← translationDir_eq_affineDir hG hht2 hH hσ hσ1 o,
          ← translationDir_eq_affineDir hG hht2 hH hρ hρ1 o, hρdir]
        exact hdc_ne.symm
      exact hσ.comm_of_dir_ne hG hht2 hρ hσ1 hρ1 o hne_dir
    have hτρ : (τ * ρ).IsTranslation := hτ.mul hG hht2 hρ
    have hτρ1 : τ * ρ ≠ 1 := by
      intro h1
      have hρ_eq : ρ = τ⁻¹ := eq_inv_of_mul_eq_one_right h1
      have hdir_eq := translationDir_congr hG hht2 hH hρ_eq hρ hρ1 hτ.inv (inv_ne_one.mpr hτ1)
      rw [hρdir, translationDir_inv hG hht2 hH hτ hτ1] at hdir_eq
      exact hdc_ne (hdir_eq.trans hdir.symm)
    have hτρ_dir_ne : translationDir hG hht2 hH hτρ hτρ1 ≠ cσ := by
      intro heq
      have h1 : ((τ * ρ) o).1 ∈ G.line o.1 cσ :=
        heq ▸ translation_apply_mem_line hG hht2 hH hτρ hτρ1 o
      have h2 : (τ⁻¹ ((τ * ρ) o)).1 ∈ G.line ((τ * ρ) o).1 cσ := by
        have hdir_inv : translationDir hG hht2 hH hτ.inv (inv_ne_one.mpr hτ1) = cσ :=
          (translationDir_inv hG hht2 hH hτ hτ1).trans hdir.symm
        exact hdir_inv ▸ translation_apply_mem_line hG hht2 hH hτ.inv (inv_ne_one.mpr hτ1)
          ((τ * ρ) o)
      have hcσH : cσ ∈ H := translationDir_mem_hyperplane hG hht2 hH hσ hσ1
      have hocσ : o.1 ≠ cσ := fun h ↦ o.2 (h ▸ hcσH)
      have hτρo_cσ : ((τ * ρ) o).1 ≠ cσ := fun h ↦ ((τ * ρ) o).2 (h ▸ hcσH)
      have hline : G.line ((τ * ρ) o).1 cσ = G.line o.1 cσ :=
        G.line_eq_of_mem_of_ne hocσ h1 (G.mem_line_right o.1 cσ) hτρo_cσ
      have hρo_mem : (ρ o).1 ∈ G.line o.1 cσ := by
        have hsimp : τ⁻¹ ((τ * ρ) o) = ρ o := by
          simp only [AffineDilatation.mul_apply, AffineDilatation.inv_apply_apply]
        exact hsimp ▸ hline ▸ h2
      have hdir_ρ : affineDir hH (hρ.ne_of_ne_one hρ1 o).symm = cσ :=
        affineDir_eq_of_mem_line hH (hρ.ne_of_ne_one hρ1 o).symm hcσH hρo_mem
      rw [← translationDir_eq_affineDir hG hht2 hH hρ hρ1 o, hρdir] at hdir_ρ
      exact hdc_ne hdir_ρ
    have hcomm_τρ : σ * (τ * ρ) = (τ * ρ) * σ := by
      have hne_dir : affineDir hH (hσ.ne_of_ne_one hσ1 o).symm ≠
          affineDir hH (hτρ.ne_of_ne_one hτρ1 o).symm := by
        rw [← translationDir_eq_affineDir hG hht2 hH hσ hσ1 o,
          ← translationDir_eq_affineDir hG hht2 hH hτρ hτρ1 o]
        exact hτρ_dir_ne.symm
      exact hσ.comm_of_dir_ne hG hht2 hτρ hσ1 hτρ1 o hne_dir
    have hcancel : (σ * τ) * ρ = (τ * σ) * ρ := by
      calc (σ * τ) * ρ = σ * (τ * ρ) := mul_assoc σ τ ρ
        _ = (τ * ρ) * σ := hcomm_τρ
        _ = τ * (ρ * σ) := mul_assoc τ ρ σ
        _ = τ * (σ * ρ) := by rw [hcomm_ρ]
        _ = (τ * σ) * ρ := (mul_assoc τ σ ρ).symm
    exact mul_right_cancel hcancel

/-- The translation subgroup of an affine space of projective rank greater than `3` is abelian. -/
theorem translationSubgroup_comm (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (σ τ : translationSubgroup hG (by omega) hH) :
    σ * τ = τ * σ :=
  Subtype.ext (translation_comm hG hht hH
    ((mem_translationSubgroup_iff hG (by omega) hH σ.1).mp σ.2)
    ((mem_translationSubgroup_iff hG (by omega) hH τ.1).mp τ.2))

end DirectionAndCommutativity

end PaperLib.Order.ProjectiveGeometry
