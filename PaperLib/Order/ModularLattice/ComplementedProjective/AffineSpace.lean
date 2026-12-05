module

public import PaperLib.Order.Lattice.AtomisticModular
public import Mathlib.Algebra.Group.Subgroup.Defs

import Mathlib.Order.Grade

/-!
# Affine Spaces, Dilatations, and Translations in Projective Geometries

This module develops the synthetic affine geometry obtained by removing a hyperplane (coatom) `H`
from a finite-dimensional projective geometry `Order.ProjectiveGeometry P`, following Artin and
Faure–Frölicher.

## Main definitions

- `PaperLib.Order.ProjectiveGeometry.AffinePoint`: affine points `{p : P // p ∉ H}` outside a
  hyperplane `H`.
- `PaperLib.Order.ProjectiveGeometry.affineDir`: the unique direction point in `H` on the
  projective line through two distinct affine points.
- `PaperLib.Order.ProjectiveGeometry.AffineDilatation`: bijections of `AffinePoint G H`
  preserving all directions, equipped with `EquivLike` and `Group` instances.
- `PaperLib.Order.ProjectiveGeometry.AffineDilatation.IsTranslation`: affine dilatations that are
  either the identity or fixed-point-free.
- `PaperLib.Order.ProjectiveGeometry.translationSubgroup`: the subgroup of all translations of
  the affine space associated with a hyperplane in a finite-dimensional irreducible projective
  geometry of rank at least `3`.

## Main results

- **Rank and incidence**: modularity rank additivity `rank_sup_add_rank_inf`, rank-one
  characterization `rank_eq_one_iff`, unique line intersection in a plane
  `exists_unique_inter_of_rank_two_le_rank_three`, existence of avoiding coatoms
  `exists_coatom_notMem`, hyperplane rank drop `rank_inf_coatom_add_one`, and existence of affine
  points outside proper subspaces `exists_notMem_coatom_and_notMem`.
- **Affine directions**: characterization `eq_affineDir_of_mem`, symmetry `affineDir_comm`,
  collinearity `collinear_iff_affineDir_eq`, and existence of affine points in any direction
  `exists_affinePoint_on_line_hyperplane`.
- **Dilatations and translations**: 2-point rigidity `AffineDilatation.eq_one_of_two_fixed` and
  `AffineDilatation.eq_of_eq_of_eq`, direction constancy `AffineDilatation.IsTranslation.dir_eq`,
  closure under composition `AffineDilatation.IsTranslation.mul`, 1-point rigidity
  `AffineDilatation.IsTranslation.eq_of_apply_eq`, and commutativity of non-parallel translations
  `AffineDilatation.IsTranslation.comm_of_dir_ne`.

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

/-! ### 1. Rank and Subspace Incidence -/

section RankAndIncidence

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

/-- Modularity rank identity in the finite-dimensional subspace lattice of `G`. -/
theorem rank_sup_add_rank_inf (U V : _root_.Order.ProjectiveGeometry.Subspace G) :
    PaperLib.Order.rank (U ⊔ V) + PaperLib.Order.rank (U ⊓ V) =
      PaperLib.Order.rank U + PaperLib.Order.rank V :=
  PaperLib.Order.isModularPair_iff_rank_add.mp
    (PaperLib.Order.isModularPair_of_isModularLattice U V)

/-- Every point subspace `atomOfPoint p` has rank `1`. -/
theorem rank_atomOfPoint (p : P) :
    PaperLib.Order.rank (_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p) = 1 := by
  have hcov : (⊥ : Sub G) ⋖ _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p :=
    (_root_.Order.ProjectiveGeometry.Subspace.isAtom_atomOfPoint (G := G) p).bot_covBy
  have hr := (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp hcov).2
  simpa only [PaperLib.Order.rank_bot, zero_add] using hr

/-- A subspace has rank `1` if and only if it is the atomic subspace of a point. -/
theorem rank_eq_one_iff (U : _root_.Order.ProjectiveGeometry.Subspace G) :
    PaperLib.Order.rank U = 1 ↔
      ∃ p : P, U = _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p := by
  rw [← _root_.Order.ProjectiveGeometry.Subspace.isAtom_iff]
  constructor
  · intro hU
    rw [← bot_covBy_iff, PaperLib.Order.covBy_iff_le_and_rank_eq_add_one]
    exact ⟨bot_le, by simp [hU]⟩
  · intro hU
    have hr := (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp hU.bot_covBy).2
    simpa only [PaperLib.Order.rank_bot, zero_add] using hr

/-- Adjoining a point `p ∉ U` increases the rank of `U` by `1`. -/
theorem rank_sup_atomOfPoint_of_notMem {U : _root_.Order.ProjectiveGeometry.Subspace G} {p : P}
    (hp : p ∉ U) :
    PaperLib.Order.rank (U ⊔ _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p) =
      PaperLib.Order.rank U + 1 := by
  have hinf : U ⊓ _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p = ⊥ := by
    ext q
    simp only [_root_.Order.ProjectiveGeometry.Subspace.mem_inf,
      _root_.Order.ProjectiveGeometry.Subspace.mem_atomOfPoint,
      _root_.Order.ProjectiveGeometry.Subspace.mem_bot, iff_false, not_and]
    intro hq hqp
    exact hp (hqp ▸ hq)
  have hmod := rank_sup_add_rank_inf U
    (_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p)
  rw [hinf, PaperLib.Order.rank_bot, rank_atomOfPoint, add_zero] at hmod
  exact hmod

/-- The join of two distinct points has rank `2`. -/
theorem rank_sup_atomOfPoint_eq_two {p q : P} (hpq : p ≠ q) :
    PaperLib.Order.rank (_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p ⊔
      _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) q) = 2 := by
  have hq : q ∉ _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p := by
    rw [_root_.Order.ProjectiveGeometry.Subspace.mem_atomOfPoint]
    exact hpq.symm
  rw [rank_sup_atomOfPoint_of_notMem hq, rank_atomOfPoint]

/-- The join of three non-collinear points has rank `3`. -/
theorem rank_sup_three_eq_three {p q r : P} (hpq : p ≠ q) (hr : r ∉ G.line p q) :
    PaperLib.Order.rank (_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p ⊔
      _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) q ⊔
      _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) r) = 3 := by
  have hr' : r ∉ _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p ⊔
      _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) q := by
    rwa [_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint]
  rw [rank_sup_atomOfPoint_of_notMem hr', rank_sup_atomOfPoint_eq_two hpq]

/-- Two comparable subspaces of equal rank are equal. -/
theorem eq_of_le_of_rank_eq {U V : _root_.Order.ProjectiveGeometry.Subspace G}
    (hle : U ≤ V) (hrk : PaperLib.Order.rank U = PaperLib.Order.rank V) : U = V :=
  hle.eq_of_not_lt fun hlt ↦ (PaperLib.Order.rank_strictMono hlt).ne hrk

/-- If `PaperLib.Order.rank U < PaperLib.Order.rank V`, there is a point in `V` outside `U`. -/
theorem exists_mem_notMem_of_rank_lt {U V : _root_.Order.ProjectiveGeometry.Subspace G}
    (hlt : PaperLib.Order.rank U < PaperLib.Order.rank V) : ∃ p : P, p ∈ V ∧ p ∉ U := by
  by_contra! h
  have hle : V ≤ U := fun p hp ↦ h p hp
  exact hlt.not_ge (PaperLib.Order.rank_mono hle)

/-- Two distinct rank-2 subspaces inside a rank-3 subspace intersect in a unique point. -/
theorem exists_unique_inter_of_rank_two_le_rank_three
    {W L₁ L₂ : _root_.Order.ProjectiveGeometry.Subspace G}
    (hW : PaperLib.Order.rank W = 3) (hL₁ : PaperLib.Order.rank L₁ = 2)
    (hL₂ : PaperLib.Order.rank L₂ = 2) (h₁ : L₁ ≤ W) (h₂ : L₂ ≤ W) (hne : L₁ ≠ L₂) :
    ∃! p : P, p ∈ L₁ ∧ p ∈ L₂ := by
  have hsup_le : L₁ ⊔ L₂ ≤ W := sup_le h₁ h₂
  have hsup_rk_le : PaperLib.Order.rank (L₁ ⊔ L₂) ≤ 3 :=
    hW ▸ PaperLib.Order.rank_mono hsup_le
  have hsup_ne : L₁ ≠ L₁ ⊔ L₂ := fun heq ↦ by
    have h21 : L₂ ≤ L₁ := le_sup_right.trans heq.symm.le
    exact hne (eq_of_le_of_rank_eq h21 (hL₂.trans hL₁.symm)).symm
  have hsup_gt : 2 < PaperLib.Order.rank (L₁ ⊔ L₂) :=
    hL₁ ▸ PaperLib.Order.rank_strictMono (le_sup_left.lt_of_ne hsup_ne)
  have hsup_eq : PaperLib.Order.rank (L₁ ⊔ L₂) = 3 := by omega
  have hmod := rank_sup_add_rank_inf L₁ L₂
  have hinf_rk : PaperLib.Order.rank (L₁ ⊓ L₂) = 1 := by omega
  obtain ⟨p, hp⟩ := (rank_eq_one_iff (L₁ ⊓ L₂)).mp hinf_rk
  refine ⟨p, ?_, ?_⟩
  · have hm : p ∈ L₁ ⊓ L₂ := by
      rw [hp, _root_.Order.ProjectiveGeometry.Subspace.mem_atomOfPoint]
    exact (_root_.Order.ProjectiveGeometry.Subspace.mem_inf L₁ L₂ p).mp hm
  · intro q ⟨hq₁, hq₂⟩
    have hm : q ∈ L₁ ⊓ L₂ := (_root_.Order.ProjectiveGeometry.Subspace.mem_inf L₁ L₂ q).mpr
      ⟨hq₁, hq₂⟩
    rw [hp, _root_.Order.ProjectiveGeometry.Subspace.mem_atomOfPoint] at hm
    exact hm

/-- Two distinct rank-2 subspaces share at most one point. -/
theorem eq_of_mem_inter_of_rank_two_ne
    {L₁ L₂ : _root_.Order.ProjectiveGeometry.Subspace G}
    (hL₁ : PaperLib.Order.rank L₁ = 2) (hL₂ : PaperLib.Order.rank L₂ = 2) (hne : L₁ ≠ L₂)
    {p q : P} (hp₁ : p ∈ L₁) (hp₂ : p ∈ L₂) (hq₁ : q ∈ L₁) (hq₂ : q ∈ L₂) : p = q := by
  by_contra hpq
  have hle₁ : _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p ⊔
      _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) q ≤ L₁ :=
    sup_le ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff p L₁).mpr hp₁)
      ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff q L₁).mpr hq₁)
  have hle₂ : _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p ⊔
      _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) q ≤ L₂ :=
    sup_le ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff p L₂).mpr hp₂)
      ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff q L₂).mpr hq₂)
  have hrk := rank_sup_atomOfPoint_eq_two (G := G) hpq
  have heq₁ := eq_of_le_of_rank_eq hle₁ (hrk.trans hL₁.symm)
  have heq₂ := eq_of_le_of_rank_eq hle₂ (hrk.trans hL₂.symm)
  exact hne (heq₁.symm.trans heq₂)

/-- Every point `p₀` is avoided by some coatom (hyperplane) of `Subspace G`. -/
theorem exists_coatom_notMem (p₀ : P) :
    ∃ H : _root_.Order.ProjectiveGeometry.Subspace G, IsCoatom H ∧ p₀ ∉ H := by
  have _ : ComplementedLattice (Sub G) :=
    _root_.Order.isAtomistic_iff_complemented_of_finiteDimensionalOrder.mp inferInstance
  obtain ⟨H, hcompl⟩ := exists_isCompl
    (_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p₀)
  have hcov : H ⋖ _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p₀ ⊔ H :=
    covBy_sup_of_inf_covBy_left <| by
      rw [hcompl.inf_eq_bot]
      exact (_root_.Order.ProjectiveGeometry.Subspace.isAtom_atomOfPoint (G := G) p₀).bot_covBy
  rw [hcompl.sup_eq_top] at hcov
  refine ⟨H, covBy_top_iff.mp hcov, fun hp₀ ↦ ?_⟩
  have hm : p₀ ∈ _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p₀ ⊓ H :=
    ⟨(_root_.Order.ProjectiveGeometry.Subspace.mem_atomOfPoint p₀ p₀).mpr rfl, hp₀⟩
  rw [hcompl.inf_eq_bot] at hm
  exact _root_.Order.ProjectiveGeometry.Subspace.mem_bot p₀ hm

/-- Every coatom `H` has rank one less than `⊤`. -/
theorem rank_coatom_add_one {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H) :
    PaperLib.Order.rank H + 1 =
      PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G) :=
  (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp (covBy_top_iff.mpr hH)).2.symm

/-- Intersecting a subspace `U ≰ H` with a coatom `H` drops its rank by `1`. -/
theorem rank_inf_coatom_add_one {H U : _root_.Order.ProjectiveGeometry.Subspace G}
    (hH : IsCoatom H) (hU : ¬ U ≤ H) :
    PaperLib.Order.rank (U ⊓ H) + 1 = PaperLib.Order.rank U := by
  have hsup : U ⊔ H = ⊤ :=
    (covBy_top_iff.mpr hH).eq_or_eq le_sup_right le_top |>.resolve_left fun heq ↦
      hU (le_sup_left.trans heq.le)
  have hmod := rank_sup_add_rank_inf U H
  have hHrk := rank_coatom_add_one hH
  rw [hsup] at hmod
  omega

/-- In an irreducible projective geometry, any coatom `H` and any proper subspace `U` can be
avoided simultaneously by a point `z`. -/
theorem exists_notMem_coatom_and_notMem (hG : G.IsIrreducible)
    {H U : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (hU : PaperLib.Order.rank U <
      PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G)) :
    ∃ z : P, z ∉ H ∧ z ∉ U := by
  obtain ⟨q, -, hqU⟩ := exists_mem_notMem_of_rank_lt hU
  by_cases hqH : q ∉ H
  · exact ⟨q, hqH, hqU⟩
  · push Not at hqH
    by_cases hUH : U ≤ H
    · obtain ⟨o, -, hoH⟩ := exists_mem_notMem_of_rank_lt
        (show PaperLib.Order.rank H < PaperLib.Order.rank (⊤ : Sub G) by
          have := rank_coatom_add_one hH; omega)
      exact ⟨o, hoH, fun hoU ↦ hoH (hUH hoU)⟩
    · have hex : ∃ a : P, a ∈ U ∧ a ∉ H := by
        by_contra! hall
        exact hUH fun a ha ↦ hall a ha
      obtain ⟨a, haU, haH⟩ := hex
      have haq : a ≠ q := fun heq ↦ haH (heq ▸ hqH)
      obtain ⟨r, hr_line, hra, hrq⟩ := ((_root_.Order.ProjectiveGeometry.isIrreducible_iff G).mp
        hG).2 a q haq
      refine ⟨r, fun hrH ↦ haH ?_, fun hrU ↦ hqU ?_⟩
      · have hline : G.line q r = G.line q a :=
          G.line_eq_of_mem haq.symm (G.line_comm a q ▸ hr_line) hrq
        exact H.line_mem hqH hrH (hline ▸ G.mem_line_right q a)
      · have hline : G.line a r = G.line a q := G.line_eq_of_mem haq hr_line hra
        exact U.line_mem haU hrU (hline ▸ G.mem_line_right a q)

end RankAndIncidence

/-! ### 2. Affine Points and Directions -/

/-- Affine points relative to a hyperplane (coatom) `H` are points outside `H`. -/
abbrev AffinePoint {P : Type u} (G : _root_.Order.ProjectiveGeometry P)
    (H : _root_.Order.ProjectiveGeometry.Subspace G) : Type u :=
  {p : P // p ∉ H}

section AffineDirections

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

private lemma exists_mem_hyperplane_and_line {H : Sub G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) :
    ∃ c : P, c ∈ H ∧ c ∈ G.line a.1 b.1 := by
  let L : Sub G := _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) a.1 ⊔
    _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) b.1
  have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
  have hLrk : PaperLib.Order.rank L = 2 := rank_sup_atomOfPoint_eq_two hab'
  have hLnotH : ¬ L ≤ H := fun hle ↦ a.2 (hle
    ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint a.1 b.1 a.1).mpr
      (G.mem_line_left a.1 b.1)))
  have hinf_rk : PaperLib.Order.rank (L ⊓ H) = 1 := by
    have := rank_inf_coatom_add_one hH hLnotH
    omega
  obtain ⟨c, hc⟩ := (rank_eq_one_iff (L ⊓ H)).mp hinf_rk
  have hcm : c ∈ L ⊓ H := by
    rw [hc, _root_.Order.ProjectiveGeometry.Subspace.mem_atomOfPoint]
  obtain ⟨hcL, hcH⟩ := (_root_.Order.ProjectiveGeometry.Subspace.mem_inf L H c).mp hcm
  exact ⟨c, hcH, (_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint a.1 b.1 c).mp hcL⟩

/-- The unique direction point on the hyperplane `H` determined by two distinct affine points. -/
noncomputable def affineDir {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) : P :=
  Classical.choose (exists_mem_hyperplane_and_line hH hab)

/-- The direction of two distinct affine points lies on the hyperplane `H`. -/
theorem affineDir_mem_hyperplane {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) : affineDir hH hab ∈ H :=
  (Classical.choose_spec (exists_mem_hyperplane_and_line hH hab)).1

/-- The direction of two distinct affine points lies on their projective line. -/
theorem affineDir_mem_line {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) : affineDir hH hab ∈ G.line a.1 b.1 :=
  (Classical.choose_spec (exists_mem_hyperplane_and_line hH hab)).2

/-- The direction of `a` and `b` is distinct from `a`. -/
theorem affineDir_ne_left {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) : affineDir hH hab ≠ a.1 :=
  fun heq ↦ a.2 (heq ▸ affineDir_mem_hyperplane hH hab)

/-- The direction of `a` and `b` is distinct from `b`. -/
theorem affineDir_ne_right {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) : affineDir hH hab ≠ b.1 :=
  fun heq ↦ b.2 (heq ▸ affineDir_mem_hyperplane hH hab)

/-- Uniqueness of the direction point: any point in `H ∩ G.line a b` equals `affineDir hH hab`. -/
theorem eq_affineDir_of_mem {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) {c : P} (hcH : c ∈ H) (hcline : c ∈ G.line a.1 b.1) :
    c = affineDir hH hab := by
  by_contra hne
  have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
  have hline : G.line c (affineDir hH hab) = G.line a.1 b.1 :=
    G.line_eq_of_mem_of_ne hab' hcline (affineDir_mem_line hH hab) hne
  have haH : a.1 ∈ H := H.line_mem hcH (affineDir_mem_hyperplane hH hab)
    (hline ▸ G.mem_line_left a.1 b.1)
  exact a.2 haH

/-- The direction of two distinct affine points is symmetric. -/
theorem affineDir_comm {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) : affineDir hH hab.symm = affineDir hH hab :=
  eq_affineDir_of_mem hH hab (affineDir_mem_hyperplane hH hab.symm)
    (G.line_comm b.1 a.1 ▸ affineDir_mem_line hH hab.symm)

/-- The projective line through `a` and `affineDir hH hab` equals `G.line a b`. -/
theorem line_eq_line_affineDir {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) :
    G.line a.1 (affineDir hH hab) = G.line a.1 b.1 :=
  G.line_eq_of_mem (fun h ↦ hab (Subtype.ext h)) (affineDir_mem_line hH hab)
    (affineDir_ne_left hH hab)

/-- Collinear affine points determine the same direction. -/
theorem affineDir_eq_of_collinear {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {a b c : AffinePoint G H} (hab : a ≠ b) (hac : a ≠ c) (hc : c.1 ∈ G.line a.1 b.1) :
    affineDir hH hac = affineDir hH hab := by
  have hline : G.line a.1 c.1 = G.line a.1 b.1 :=
    G.line_eq_of_mem (fun h ↦ hab (Subtype.ext h)) hc (fun h ↦ hac (Subtype.ext h.symm))
  exact eq_affineDir_of_mem hH hab (affineDir_mem_hyperplane hH hac)
    (hline ▸ affineDir_mem_line hH hac)

/-- Collinearity of three affine points is equivalent to equality of directions. -/
theorem collinear_iff_affineDir_eq {H : _root_.Order.ProjectiveGeometry.Subspace G}
    (hH : IsCoatom H) {a b c : AffinePoint G H} (hab : a ≠ b) (hac : a ≠ c) :
    c.1 ∈ G.line a.1 b.1 ↔ affineDir hH hac = affineDir hH hab := by
  refine ⟨affineDir_eq_of_collinear hH hab hac, fun hdir ↦ ?_⟩
  rw [← line_eq_line_affineDir hH hab, ← hdir, line_eq_line_affineDir hH hac]
  exact G.mem_line_right a.1 c.1

/-- In an irreducible projective geometry, every direction `c ∈ H` from an affine point `a`
contains another affine point `b`. -/
theorem exists_affinePoint_on_line_hyperplane (hG : G.IsIrreducible)
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a : AffinePoint G H) {c : P} (hcH : c ∈ H) :
    ∃ b : AffinePoint G H, ∃ hab : a ≠ b, affineDir hH hab = c := by
  have hac : a.1 ≠ c := fun h ↦ a.2 (h ▸ hcH)
  obtain ⟨r, hr_line, hra, hrc⟩ := ((_root_.Order.ProjectiveGeometry.isIrreducible_iff G).mp
    hG).2 a.1 c hac
  have hrH : r ∉ H := fun h ↦ by
    have hline : G.line c r = G.line c a.1 :=
      G.line_eq_of_mem hac.symm (G.line_comm a.1 c ▸ hr_line) hrc
    exact a.2 (H.line_mem hcH h (hline ▸ G.mem_line_right c a.1))
  let b : AffinePoint G H := ⟨r, hrH⟩
  have hab : a ≠ b := fun h ↦ hra (congrArg Subtype.val h).symm
  have hcline : c ∈ G.line a.1 b.1 := by
    have hline : G.line a.1 r = G.line a.1 c := G.line_eq_of_mem hac hr_line hra
    exact hline ▸ G.mem_line_right a.1 c
  exact ⟨b, hab, (eq_affineDir_of_mem hH hab hcH hcline).symm⟩

end AffineDirections

/-! ### 3. Affine Dilatations and Translations -/

/-- An affine dilatation is a bijection of `AffinePoint G H` preserving all directions on `H`. -/
@[ext]
structure AffineDilatation {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
    [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H) where
  /-- The underlying bijection on affine points. -/
  toEquiv : AffinePoint G H ≃ AffinePoint G H
  /-- Preservation of affine directions. -/
  map_dir : ∀ {a b : AffinePoint G H} (hab : a ≠ b),
    affineDir hH (toEquiv.injective.ne hab) = affineDir hH hab

namespace AffineDilatation

section GroupStructure

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]
variable {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}

/-- `EquivLike` instance for `AffineDilatation hH`. -/
instance instEquivLike : EquivLike (AffineDilatation hH) (AffinePoint G H) (AffinePoint G H) where
  coe δ := δ.toEquiv
  inv δ := δ.toEquiv.symm
  left_inv δ := δ.toEquiv.left_inv
  right_inv δ := δ.toEquiv.right_inv
  coe_injective' _ _ h _ := AffineDilatation.ext (Equiv.ext (congrFun h))

/-- Coercion of `δ.toEquiv` coincides with coercion of `δ`. -/
@[simp]
theorem coe_toEquiv (δ : AffineDilatation hH) : ⇑δ.toEquiv = δ :=
  rfl

/-- `Group` structure on `AffineDilatation hH` under composition. -/
instance instGroup : Group (AffineDilatation hH) where
  one :=
    { toEquiv := Equiv.refl _
      map_dir := fun _ ↦ rfl }
  mul δ₁ δ₂ :=
    { toEquiv := δ₂.toEquiv.trans δ₁.toEquiv
      map_dir := fun {a b} hab ↦ by
        have h₂ : δ₂.toEquiv a ≠ δ₂.toEquiv b := δ₂.toEquiv.injective.ne hab
        exact (δ₁.map_dir h₂).trans (δ₂.map_dir hab) }
  inv δ :=
    { toEquiv := δ.toEquiv.symm
      map_dir := fun {a b} hab ↦ by
        have h' : δ.toEquiv.symm a ≠ δ.toEquiv.symm b := δ.toEquiv.symm.injective.ne hab
        have h1 := δ.map_dir h'
        have h2 : affineDir hH (δ.toEquiv.injective.ne h') = affineDir hH hab := by
          apply eq_affineDir_of_mem hH hab (affineDir_mem_hyperplane hH _)
          have hmem := affineDir_mem_line hH (δ.toEquiv.injective.ne h')
          have ha_eq : (δ.toEquiv (δ.toEquiv.symm a)).1 = a.1 :=
            congrArg Subtype.val (δ.toEquiv.apply_symm_apply a)
          have hb_eq : (δ.toEquiv (δ.toEquiv.symm b)).1 = b.1 :=
            congrArg Subtype.val (δ.toEquiv.apply_symm_apply b)
          simpa only [ha_eq, hb_eq] using hmem
        exact h1.symm.trans h2 }
  mul_assoc _ _ _ := AffineDilatation.ext (Equiv.ext fun _ ↦ rfl)
  one_mul _ := AffineDilatation.ext (Equiv.ext fun _ ↦ rfl)
  mul_one _ := AffineDilatation.ext (Equiv.ext fun _ ↦ rfl)
  inv_mul_cancel δ := AffineDilatation.ext (Equiv.ext fun x ↦ δ.toEquiv.symm_apply_apply x)

/-- Evaluation of the identity dilatation. -/
@[simp]
theorem one_apply (x : AffinePoint G H) : (1 : AffineDilatation hH) x = x :=
  rfl

/-- Evaluation of a product of dilatations. -/
@[simp]
theorem mul_apply (δ₁ δ₂ : AffineDilatation hH) (x : AffinePoint G H) :
    (δ₁ * δ₂) x = δ₁ (δ₂ x) :=
  rfl

/-- Evaluation of the inverse dilatation. -/
theorem inv_apply (δ : AffineDilatation hH) (x : AffinePoint G H) :
    δ⁻¹ x = δ.toEquiv.symm x :=
  rfl

/-- Left cancellation of `δ` with `δ⁻¹` on points. -/
@[simp]
theorem apply_inv_apply (δ : AffineDilatation hH) (x : AffinePoint G H) :
    δ (δ⁻¹ x) = x :=
  δ.toEquiv.apply_symm_apply x

/-- Right cancellation of `δ⁻¹` with `δ` on points. -/
@[simp]
theorem inv_apply_apply (δ : AffineDilatation hH) (x : AffinePoint G H) :
    δ⁻¹ (δ x) = x :=
  δ.toEquiv.symm_apply_apply x

end GroupStructure

section DilatationProperties

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]
variable {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}

/-- The image `δ b` lies on the line through `δ a` with direction `affineDir hH hab`. -/
theorem map_mem_line (δ : AffineDilatation hH) {a b : AffinePoint G H} (hab : a ≠ b) :
    (δ b).1 ∈ G.line (δ a).1 (affineDir hH hab) := by
  have hne : δ a ≠ δ b := (EquivLike.injective δ).ne hab
  have hdir : affineDir hH hne = affineDir hH hab := δ.map_dir hab
  rw [← hdir, line_eq_line_affineDir hH hne]
  exact G.mem_line_right (δ a).1 (δ b).1

/-- Every dilatation preserves collinearity of affine points. -/
theorem map_mem_line_of_mem (δ : AffineDilatation hH) {a b x : AffinePoint G H}
    (hx : x.1 ∈ G.line a.1 b.1) : (δ x).1 ∈ G.line (δ a).1 (δ b).1 := by
  by_cases hab : a = b
  · subst hab
    rw [G.mem_line_self_iff] at hx
    have hxa : x = a := Subtype.ext hx
    subst hxa
    exact G.mem_line_left (δ x).1 (δ x).1
  · by_cases hax : a = x
    · subst hax
      exact G.mem_line_left (δ a).1 (δ b).1
    · have hdir : affineDir hH hax = affineDir hH hab :=
        affineDir_eq_of_collinear hH hab hax hx
      have hne : δ a ≠ δ b := (EquivLike.injective δ).ne hab
      rw [← line_eq_line_affineDir hH hne, δ.map_dir hab, ← hdir]
      exact δ.map_mem_line hax

private lemma fixed_of_notMem_line {δ : AffineDilatation hH} {a b x : AffinePoint G H}
    (hab : a ≠ b) (ha : δ a = a) (hb : δ b = b) (hx : x.1 ∉ G.line a.1 b.1) : δ x = x := by
  have hax : a ≠ x := fun h ↦ hx (h ▸ G.mem_line_left a.1 b.1)
  have hbx : b ≠ x := fun h ↦ hx (h ▸ G.mem_line_right a.1 b.1)
  let L₁ : Sub G := _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) a.1 ⊔
    _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) x.1
  let L₂ : Sub G := _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) b.1 ⊔
    _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) x.1
  have hL₁rk : PaperLib.Order.rank L₁ = 2 :=
    rank_sup_atomOfPoint_eq_two (fun h ↦ hax (Subtype.ext h))
  have hL₂rk : PaperLib.Order.rank L₂ = 2 :=
    rank_sup_atomOfPoint_eq_two (fun h ↦ hbx (Subtype.ext h))
  have hLne : L₁ ≠ L₂ := fun heq ↦ by
    have hbL₁ : b.1 ∈ L₁ := heq ▸ ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint
      b.1 x.1 b.1).mpr (G.mem_line_left b.1 x.1))
    have hb_line : b.1 ∈ G.line a.1 x.1 :=
      (_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint a.1 x.1 b.1).mp hbL₁
    have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have hline : G.line a.1 b.1 = G.line a.1 x.1 :=
      G.line_eq_of_mem (fun h ↦ hax (Subtype.ext h)) hb_line hab'.symm
    exact hx (hline ▸ G.mem_line_right a.1 x.1)
  have hdx₁ : (δ x).1 ∈ L₁ := by
    rw [_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint,
      ← line_eq_line_affineDir hH hax]
    simpa only [ha] using δ.map_mem_line hax
  have hdx₂ : (δ x).1 ∈ L₂ := by
    rw [_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint,
      ← line_eq_line_affineDir hH hbx]
    simpa only [hb] using δ.map_mem_line hbx
  have hx₁ : x.1 ∈ L₁ := (_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint
    a.1 x.1 x.1).mpr (G.mem_line_right a.1 x.1)
  have hx₂ : x.1 ∈ L₂ := (_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint
    b.1 x.1 x.1).mpr (G.mem_line_right b.1 x.1)
  exact Subtype.ext (eq_of_mem_inter_of_rank_two_ne hL₁rk hL₂rk hLne hdx₁ hdx₂ hx₁ hx₂)

/-- Two-point rigidity: in an irreducible geometry of rank at least `3`, a dilatation fixing two
distinct affine points is the identity. -/
theorem eq_one_of_two_fixed (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {δ : AffineDilatation hH} {a b : AffinePoint G H} (hab : a ≠ b)
    (ha : δ a = a) (hb : δ b = b) : δ = 1 := by
  refine AffineDilatation.ext (Equiv.ext fun x ↦ ?_)
  change δ x = x
  by_cases hx : x.1 ∉ G.line a.1 b.1
  · exact fixed_of_notMem_line hab ha hb hx
  · push Not at hx
    by_cases hxa : x = a
    · exact hxa ▸ ha
    · let Lab : Sub G := _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) a.1 ⊔
        _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) b.1
      have hLab_rk : PaperLib.Order.rank Lab = 2 :=
        rank_sup_atomOfPoint_eq_two (fun h ↦ hab (Subtype.ext h))
      obtain ⟨z₀, hz₀H, hz₀Lab⟩ := exists_notMem_coatom_and_notMem hG hH (hLab_rk.symm ▸ hht)
      let z : AffinePoint G H := ⟨z₀, hz₀H⟩
      have hz_not : z.1 ∉ G.line a.1 b.1 := fun hm ↦
        hz₀Lab ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint a.1 b.1 z₀).mpr hm)
      have haz : a ≠ z := fun h ↦ hz_not (h ▸ G.mem_line_left a.1 b.1)
      have hz_fix : δ z = z := fixed_of_notMem_line hab ha hb hz_not
      have hx_not : x.1 ∉ G.line a.1 z.1 := fun hm ↦ by
        have hline : G.line a.1 x.1 = G.line a.1 z.1 :=
          G.line_eq_of_mem (fun h ↦ hz_not (h ▸ G.mem_line_left a.1 b.1)) hm
            (fun h ↦ hxa (Subtype.ext h))
        have hline2 : G.line a.1 x.1 = G.line a.1 b.1 :=
          G.line_eq_of_mem (fun h ↦ hab (Subtype.ext h)) hx (fun h ↦ hxa (Subtype.ext h))
        exact hz_not (hline2 ▸ hline ▸ G.mem_line_right a.1 z.1)
      exact fixed_of_notMem_line haz ha hz_fix hx_not

/-- Two dilatations agreeing on two distinct affine points are equal. -/
theorem eq_of_eq_of_eq (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {δ₁ δ₂ : AffineDilatation hH} {a b : AffinePoint G H} (hab : a ≠ b)
    (ha : δ₁ a = δ₂ a) (hb : δ₁ b = δ₂ b) : δ₁ = δ₂ := by
  have h1 : δ₂⁻¹ * δ₁ = 1 := eq_one_of_two_fixed hG hht hab
    (by simp [ha]) (by simp [hb])
  calc δ₁ = δ₂ * (δ₂⁻¹ * δ₁) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    _ = δ₂ := by rw [h1, mul_one]

/-- A dilatation is a translation if it is the identity or has no fixed points. -/
def IsTranslation (δ : AffineDilatation hH) : Prop :=
  δ = 1 ∨ ∀ x : AffinePoint G H, δ x ≠ x

/-- Characterization of `IsTranslation`. -/
theorem isTranslation_iff {δ : AffineDilatation hH} :
    δ.IsTranslation ↔ δ = 1 ∨ ∀ x : AffinePoint G H, δ x ≠ x :=
  Iff.rfl

/-- A fixed-point-free dilatation is a translation. -/
theorem isTranslation_of_forall_ne {δ : AffineDilatation hH}
    (hfree : ∀ x : AffinePoint G H, δ x ≠ x) : δ.IsTranslation :=
  Or.inr hfree

/-- The identity dilatation is a translation. -/
theorem isTranslation_one : (1 : AffineDilatation hH).IsTranslation :=
  Or.inl rfl

/-- The inverse of a translation is a translation. -/
theorem IsTranslation.inv {τ : AffineDilatation hH} (hτ : τ.IsTranslation) :
    τ⁻¹.IsTranslation := by
  rcases hτ with rfl | hfree
  · exact Or.inl inv_one
  · refine Or.inr fun x hx ↦ hfree x ?_
    have h := congrArg τ hx
    simpa only [apply_inv_apply] using h.symm

/-- Any conjugate of a translation in the dilatation group is a translation. -/
theorem IsTranslation.conj {τ : AffineDilatation hH} (hτ : τ.IsTranslation)
    (δ : AffineDilatation hH) : (δ * τ * δ⁻¹).IsTranslation := by
  rcases hτ with rfl | hfree
  · exact Or.inl (by simp)
  · refine Or.inr fun x hx ↦ hfree (δ⁻¹ x) ?_
    apply EquivLike.injective δ
    simpa only [mul_apply, apply_inv_apply] using hx

/-- A non-identity translation has no fixed points. -/
theorem IsTranslation.ne_of_ne_one {τ : AffineDilatation hH} (hτ : τ.IsTranslation)
    (hne : τ ≠ 1) (x : AffinePoint G H) : τ x ≠ x :=
  hτ.resolve_left hne x

private lemma IsTranslation.dir_eq_of_notMem_line {τ : AffineDilatation hH}
    (hτ : τ.IsTranslation) (hne : τ ≠ 1) {x y : AffinePoint G H}
    (hy : y.1 ∉ G.line x.1 (τ x).1) :
    affineDir hH (hτ.ne_of_ne_one hne x).symm = affineDir hH (hτ.ne_of_ne_one hne y).symm := by
  have hxne : x ≠ τ x := (hτ.ne_of_ne_one hne x).symm
  have hyne : y ≠ τ y := (hτ.ne_of_ne_one hne y).symm
  have hxy : x ≠ y := fun h ↦ hy (h ▸ G.mem_line_left x.1 (τ x).1)
  let L₁ : Sub G := _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) x.1 ⊔
    _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) (τ x).1
  let L₂ : Sub G := _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) y.1 ⊔
    _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) (τ y).1
  let W : Sub G := L₁ ⊔ _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) y.1
  have hWrk : PaperLib.Order.rank W = 3 :=
    rank_sup_three_eq_three (fun h ↦ hxne (Subtype.ext h)) hy
  have hL₁rk : PaperLib.Order.rank L₁ = 2 :=
    rank_sup_atomOfPoint_eq_two (fun h ↦ hxne (Subtype.ext h))
  have hL₂rk : PaperLib.Order.rank L₂ = 2 :=
    rank_sup_atomOfPoint_eq_two (fun h ↦ hyne (Subtype.ext h))
  have htyW : (τ y).1 ∈ W := by
    have hdir_mem : affineDir hH hxy ∈ W := by
      have hxW : x.1 ∈ W := (le_sup_left : L₁ ≤ W)
        ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint
          x.1 (τ x).1 x.1).mpr (G.mem_line_left x.1 (τ x).1))
      have hyW : y.1 ∈ W :=
        (le_sup_right : _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) y.1 ≤ W)
          ((_root_.Order.ProjectiveGeometry.Subspace.mem_atomOfPoint y.1 y.1).mpr rfl)
      exact W.line_mem hxW hyW (affineDir_mem_line hH hxy)
    have htxW : (τ x).1 ∈ W := (le_sup_left : L₁ ≤ W)
      ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint x.1 (τ x).1 (τ x).1).mpr
        (G.mem_line_right x.1 (τ x).1))
    exact W.line_mem htxW hdir_mem (τ.map_mem_line hxy)
  have hL₂le : L₂ ≤ W :=
    sup_le le_sup_right ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff _ W).mpr htyW)
  have hLne : L₁ ≠ L₂ := fun heq ↦ hy <| by
    have hyL₁ : y.1 ∈ L₁ := heq ▸ ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint
      y.1 (τ y).1 y.1).mpr (G.mem_line_left y.1 (τ y).1))
    exact (_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint x.1 (τ x).1 y.1).mp hyL₁
  obtain ⟨z, ⟨hz₁, hz₂⟩, huniq⟩ :=
    exists_unique_inter_of_rank_two_le_rank_three hWrk hL₁rk hL₂rk le_sup_left hL₂le hLne
  have hz₁' : z ∈ G.line x.1 (τ x).1 :=
    (_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint x.1 (τ x).1 z).mp hz₁
  have hz₂' : z ∈ G.line y.1 (τ y).1 :=
    (_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint y.1 (τ y).1 z).mp hz₂
  have hzH : z ∈ H := by
    by_contra hznotH
    let z' : AffinePoint G H := ⟨z, hznotH⟩
    have hτz₁ : (τ z').1 ∈ G.line x.1 (τ x).1 := by
      have h1 : (τ (τ x)).1 ∈ G.line (τ x).1 (affineDir hH hxne) := τ.map_mem_line hxne
      have h2 : G.line (τ x).1 (affineDir hH hxne) = G.line x.1 (τ x).1 := by
        rw [← affineDir_comm hH hxne, line_eq_line_affineDir hH hxne.symm, G.line_comm]
      have htx_line : (τ (τ x)).1 ∈ G.line x.1 (τ x).1 := h2 ▸ h1
      have hline_eq : G.line (τ x).1 (τ (τ x)).1 = G.line x.1 (τ x).1 :=
        G.line_eq_of_mem_of_ne (fun h ↦ hxne (Subtype.ext h)) (G.mem_line_right x.1 (τ x).1)
          htx_line (fun h ↦ (hτ.ne_of_ne_one hne (τ x)) (Subtype.ext h.symm))
      exact hline_eq ▸ τ.map_mem_line_of_mem hz₁'
    have hτz₂ : (τ z').1 ∈ G.line y.1 (τ y).1 := by
      have h1 : (τ (τ y)).1 ∈ G.line (τ y).1 (affineDir hH hyne) := τ.map_mem_line hyne
      have h2 : G.line (τ y).1 (affineDir hH hyne) = G.line y.1 (τ y).1 := by
        rw [← affineDir_comm hH hyne, line_eq_line_affineDir hH hyne.symm, G.line_comm]
      have hty_line : (τ (τ y)).1 ∈ G.line y.1 (τ y).1 := h2 ▸ h1
      have hline_eq : G.line (τ y).1 (τ (τ y)).1 = G.line y.1 (τ y).1 :=
        G.line_eq_of_mem_of_ne (fun h ↦ hyne (Subtype.ext h)) (G.mem_line_right y.1 (τ y).1)
          hty_line (fun h ↦ (hτ.ne_of_ne_one hne (τ y)) (Subtype.ext h.symm))
      exact hline_eq ▸ τ.map_mem_line_of_mem hz₂'
    have htz_eq : (τ z').1 = z := huniq (τ z').1
      ⟨(_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint x.1 (τ x).1 _).mpr hτz₁,
        (_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint y.1 (τ y).1 _).mpr hτz₂⟩
    exact hτ.ne_of_ne_one hne z' (Subtype.ext htz_eq)
  have h1 : z = affineDir hH hxne := eq_affineDir_of_mem hH hxne hzH hz₁'
  have h2 : z = affineDir hH hyne := eq_affineDir_of_mem hH hyne hzH hz₂'
  exact h1.symm.trans h2

/-- Every non-identity translation has a constant direction across all affine points. -/
theorem IsTranslation.dir_eq (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {τ : AffineDilatation hH} (hτ : τ.IsTranslation) (hne : τ ≠ 1)
    (x y : AffinePoint G H) :
    affineDir hH (hτ.ne_of_ne_one hne x).symm = affineDir hH (hτ.ne_of_ne_one hne y).symm := by
  by_cases hy : y.1 ∉ G.line x.1 (τ x).1
  · exact hτ.dir_eq_of_notMem_line hne hy
  · push Not at hy
    have hxne : x ≠ τ x := (hτ.ne_of_ne_one hne x).symm
    let L₁ : Sub G := _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) x.1 ⊔
      _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) (τ x).1
    have hL₁rk : PaperLib.Order.rank L₁ = 2 :=
      rank_sup_atomOfPoint_eq_two (fun h ↦ hxne (Subtype.ext h))
    obtain ⟨z₀, hz₀H, hz₀L₁⟩ := exists_notMem_coatom_and_notMem hG hH (hL₁rk.symm ▸ hht)
    let z : AffinePoint G H := ⟨z₀, hz₀H⟩
    have hz_not : z.1 ∉ G.line x.1 (τ x).1 := fun hm ↦
      hz₀L₁ ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint x.1 (τ x).1 z₀).mpr hm)
    have hxz : affineDir hH hxne = affineDir hH (hτ.ne_of_ne_one hne z).symm :=
      hτ.dir_eq_of_notMem_line hne hz_not
    have hy_not_z : y.1 ∉ G.line z.1 (τ z).1 := fun hyz ↦ by
      have hzne : z ≠ τ z := (hτ.ne_of_ne_one hne z).symm
      have hc : affineDir hH hzne ∈ H := affineDir_mem_hyperplane hH hzne
      have hyc : y.1 ≠ affineDir hH hzne := fun h ↦ y.2 (h ▸ hc)
      have hline1 : G.line y.1 (affineDir hH hzne) = G.line x.1 (τ x).1 :=
        G.line_eq_of_mem_of_ne (fun h ↦ hxne (Subtype.ext h)) hy
          (hxz ▸ affineDir_mem_line hH hxne) hyc
      have hline2 : G.line y.1 (affineDir hH hzne) = G.line z.1 (τ z).1 :=
        G.line_eq_of_mem_of_ne (fun h ↦ hzne (Subtype.ext h)) hyz
          (affineDir_mem_line hH hzne) hyc
      exact hz_not (hline1 ▸ hline2 ▸ G.mem_line_left z.1 (τ z).1)
    exact hxz.trans (hτ.dir_eq_of_notMem_line hne hy_not_z)

/-- The product of two translations is a translation. -/
theorem IsTranslation.mul (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {σ τ : AffineDilatation hH} (hσ : σ.IsTranslation) (hτ : τ.IsTranslation) :
    (σ * τ).IsTranslation := by
  by_cases hσ1 : σ = 1
  · simpa only [hσ1, one_mul] using hτ
  by_cases hτ1 : τ = 1
  · simpa only [hτ1, mul_one] using hσ
  by_contra hnot
  have hfix : ∃ o : AffinePoint G H, (σ * τ) o = o := by
    by_contra! hfree
    exact hnot (Or.inr hfree)
  obtain ⟨o, ho⟩ := hfix
  have hτo_eq : τ o = σ⁻¹ o := by
    apply EquivLike.injective σ
    simpa only [mul_apply, apply_inv_apply] using ho
  have hσ_dir : ∀ x : AffinePoint G H,
      affineDir hH (hσ.ne_of_ne_one hσ1 x).symm =
        affineDir hH (hτ.ne_of_ne_one hτ1 o).symm := fun x ↦ by
    have h1 := hσ.dir_eq hG hht hσ1 x (σ⁻¹ o)
    have h2 : affineDir hH (hσ.ne_of_ne_one hσ1 (σ⁻¹ o)).symm =
        affineDir hH (hτ.ne_of_ne_one hτ1 o).symm := by
      apply eq_affineDir_of_mem hH (hτ.ne_of_ne_one hτ1 o).symm
        (affineDir_mem_hyperplane hH _)
      have hmem := affineDir_mem_line hH (hσ.ne_of_ne_one hσ1 (σ⁻¹ o)).symm
      have h1_eq : (σ (σ⁻¹ o)).1 = o.1 := congrArg Subtype.val (apply_inv_apply σ o)
      have h2_eq : (σ⁻¹ o).1 = (τ o).1 := congrArg Subtype.val hτo_eq.symm
      rw [G.line_comm]
      simpa only [h1_eq, h2_eq] using hmem
    exact h1.trans h2
  let c : P := affineDir hH (hτ.ne_of_ne_one hτ1 o).symm
  have hcH : c ∈ H := affineDir_mem_hyperplane hH _
  have hoc : o.1 ≠ c := fun h ↦ o.2 (h ▸ hcH)
  let Loc : Sub G := _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) o.1 ⊔
    _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) c
  have hLoc_rk : PaperLib.Order.rank Loc = 2 := rank_sup_atomOfPoint_eq_two hoc
  obtain ⟨y₀, hy₀H, hy₀Loc⟩ := exists_notMem_coatom_and_notMem hG hH (hLoc_rk.symm ▸ hht)
  let y : AffinePoint G H := ⟨y₀, hy₀H⟩
  have hy_not : y.1 ∉ G.line o.1 c := fun hm ↦
    hy₀Loc ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint o.1 c y₀).mpr hm)
  have hoy : o ≠ y := fun h ↦ hy_not (h ▸ G.mem_line_left o.1 c)
  have hyc : y.1 ≠ c := fun h ↦ y.2 (h ▸ hcH)
  have hτy_mem : (τ y).1 ∈ G.line y.1 c := by
    have hdir := hτ.dir_eq hG hht hτ1 y o
    change affineDir hH (hτ.ne_of_ne_one hτ1 y).symm = c at hdir
    rw [← hdir, line_eq_line_affineDir hH (hτ.ne_of_ne_one hτ1 y).symm]
    exact G.mem_line_right y.1 (τ y).1
  have hστy_yc : ((σ * τ) y).1 ∈ G.line y.1 c := by
    have h1 : (σ (τ y)).1 ∈ G.line (τ y).1 c := by
      have hdir := hσ_dir (τ y)
      change affineDir hH (hσ.ne_of_ne_one hσ1 (τ y)).symm = c at hdir
      rw [← hdir, line_eq_line_affineDir hH (hσ.ne_of_ne_one hσ1 (τ y)).symm]
      exact G.mem_line_right (τ y).1 (σ (τ y)).1
    have hline : G.line (τ y).1 c = G.line y.1 c :=
      G.line_eq_of_mem_of_ne hyc hτy_mem (G.mem_line_right y.1 c) (fun h ↦ (τ y).2 (h ▸ hcH))
    simpa only [mul_apply, hline] using h1
  have hστy_oy : ((σ * τ) y).1 ∈ G.line o.1 y.1 := by
    have h1 := (σ * τ).map_mem_line hoy
    rwa [ho, line_eq_line_affineDir hH hoy] at h1
  let Lyc : Sub G := _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) y.1 ⊔
    _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) c
  let Loy : Sub G := _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) o.1 ⊔
    _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) y.1
  have hLyc_rk : PaperLib.Order.rank Lyc = 2 := rank_sup_atomOfPoint_eq_two hyc
  have hLoy_rk : PaperLib.Order.rank Loy = 2 :=
    rank_sup_atomOfPoint_eq_two (fun h ↦ hoy (Subtype.ext h))
  have hLne : Lyc ≠ Loy := fun heq ↦ by
    have hoLyc : o.1 ∈ Lyc := heq ▸ ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint
      o.1 y.1 o.1).mpr (G.mem_line_left o.1 y.1))
    have ho_line : o.1 ∈ G.line y.1 c :=
      (_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint y.1 c o.1).mp hoLyc
    have hline : G.line o.1 c = G.line y.1 c :=
      G.line_eq_of_mem_of_ne hyc ho_line (G.mem_line_right y.1 c) hoc
    exact hy_not (hline ▸ G.mem_line_left y.1 c)
  have hy_fix : (σ * τ) y = y := Subtype.ext <|
    eq_of_mem_inter_of_rank_two_ne hLyc_rk hLoy_rk hLne
      ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint y.1 c _).mpr hστy_yc)
      ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint o.1 y.1 _).mpr hστy_oy)
      ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint y.1 c _).mpr
        (G.mem_line_left y.1 c))
      ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint o.1 y.1 _).mpr
        (G.mem_line_right o.1 y.1))
  exact hnot (Or.inl (eq_one_of_two_fixed hG hht hoy ho hy_fix))

/-- One-point rigidity for translations: two translations agreeing at one affine point coincide. -/
theorem IsTranslation.eq_of_apply_eq (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {σ τ : AffineDilatation hH} (hσ : σ.IsTranslation) (hτ : τ.IsTranslation)
    {a : AffinePoint G H} (ha : σ a = τ a) : σ = τ := by
  have htr : (τ⁻¹ * σ).IsTranslation := hτ.inv.mul hG hht hσ
  have hfix : (τ⁻¹ * σ) a = a := by simp [ha]
  have h1 : τ⁻¹ * σ = 1 := by
    rcases htr with h | hfree
    · exact h
    · exact (hfree a hfix).elim
  calc σ = τ * (τ⁻¹ * σ) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    _ = τ := by rw [h1, mul_one]

/-- Two non-identity translations with distinct directions commute. -/
theorem IsTranslation.comm_of_dir_ne (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {σ τ : AffineDilatation hH} (hσ : σ.IsTranslation) (hτ : τ.IsTranslation)
    (hσ1 : σ ≠ 1) (hτ1 : τ ≠ 1) (o : AffinePoint G H)
    (hdir : affineDir hH (hσ.ne_of_ne_one hσ1 o).symm ≠
      affineDir hH (hτ.ne_of_ne_one hτ1 o).symm) :
    σ * τ = τ * σ := by
  let cσ : P := affineDir hH (hσ.ne_of_ne_one hσ1 o).symm
  let cτ : P := affineDir hH (hτ.ne_of_ne_one hτ1 o).symm
  have hcσH : cσ ∈ H := affineDir_mem_hyperplane hH _
  have hcτH : cτ ∈ H := affineDir_mem_hyperplane hH _
  have hσo_cτ : (σ o).1 ≠ cτ := fun h ↦ (σ o).2 (h ▸ hcτH)
  have hτo_cσ : (τ o).1 ≠ cσ := fun h ↦ (τ o).2 (h ▸ hcσH)
  let L₁ : Sub G := _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) (σ o).1 ⊔
    _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) cτ
  let L₂ : Sub G := _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) (τ o).1 ⊔
    _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) cσ
  have hL₁rk : PaperLib.Order.rank L₁ = 2 := rank_sup_atomOfPoint_eq_two hσo_cτ
  have hL₂rk : PaperLib.Order.rank L₂ = 2 := rank_sup_atomOfPoint_eq_two hτo_cσ
  have hLne : L₁ ≠ L₂ := fun heq ↦ by
    have hcσL₁ : cσ ∈ L₁ := heq ▸ ((_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint
      (τ o).1 cσ cσ).mpr (G.mem_line_right (τ o).1 cσ))
    have hcσ_line : cσ ∈ G.line (σ o).1 cτ :=
      (_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint (σ o).1 cτ cσ).mp hcσL₁
    have hline : G.line cσ cτ = G.line (σ o).1 cτ :=
      G.line_eq_of_mem_of_ne hσo_cτ hcσ_line (G.mem_line_right (σ o).1 cτ) hdir
    exact (σ o).2 (H.line_mem hcσH hcτH (hline ▸ G.mem_line_left (σ o).1 cτ))
  have hp₁_L₁ : ((σ * τ) o).1 ∈ L₁ := by
    rw [_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint]
    exact σ.map_mem_line (hτ.ne_of_ne_one hτ1 o).symm
  have hp₂_L₁ : ((τ * σ) o).1 ∈ L₁ := by
    rw [_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint]
    have hd := hτ.dir_eq hG hht hτ1 (σ o) o
    change affineDir hH (hτ.ne_of_ne_one hτ1 (σ o)).symm = cτ at hd
    rw [← hd, line_eq_line_affineDir hH (hτ.ne_of_ne_one hτ1 (σ o)).symm]
    exact G.mem_line_right (σ o).1 (τ (σ o)).1
  have hp₁_L₂ : ((σ * τ) o).1 ∈ L₂ := by
    rw [_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint]
    have hd := hσ.dir_eq hG hht hσ1 (τ o) o
    change affineDir hH (hσ.ne_of_ne_one hσ1 (τ o)).symm = cσ at hd
    rw [← hd, line_eq_line_affineDir hH (hσ.ne_of_ne_one hσ1 (τ o)).symm]
    exact G.mem_line_right (τ o).1 (σ (τ o)).1
  have hp₂_L₂ : ((τ * σ) o).1 ∈ L₂ := by
    rw [_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint]
    exact τ.map_mem_line (hσ.ne_of_ne_one hσ1 o).symm
  have hpt : (σ * τ) o = (τ * σ) o := Subtype.ext <|
    eq_of_mem_inter_of_rank_two_ne hL₁rk hL₂rk hLne hp₁_L₁ hp₁_L₂ hp₂_L₁ hp₂_L₂
  exact (hσ.mul hG hht hτ).eq_of_apply_eq hG hht (hτ.mul hG hht hσ) hpt

end DilatationProperties

end AffineDilatation

section TranslationSubgroup

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

/-- The subgroup of all translations of the affine space associated with a hyperplane `H`
in a finite-dimensional irreducible projective geometry of rank at least `3`. -/
def translationSubgroup (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H) :
    Subgroup (AffineDilatation hH) where
  carrier := {δ | δ.IsTranslation}
  one_mem' := AffineDilatation.isTranslation_one
  mul_mem' hσ hτ := hσ.mul hG hht hτ
  inv_mem' hτ := hτ.inv

/-- Membership in `translationSubgroup` is equivalent to `AffineDilatation.IsTranslation`. -/
@[simp]
theorem mem_translationSubgroup_iff (hG : G.IsIrreducible)
    (hht : 2 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (δ : AffineDilatation hH) :
    δ ∈ translationSubgroup hG hht hH ↔ δ.IsTranslation :=
  Iff.rfl

end TranslationSubgroup

end PaperLib.Order.ProjectiveGeometry
