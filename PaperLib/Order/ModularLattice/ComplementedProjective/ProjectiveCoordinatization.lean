module

public import PaperLib.Order.ModularLattice.ComplementedProjective.TraceEndomorphism

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Grade

/-!
# Projective Coordinatization Over a Division Ring

This module completes the synthetic Veblen–Young coordinatization theorem for every
finite-dimensional irreducible projective geometry `Order.ProjectiveGeometry P` of lattice rank
strictly greater than `3`. Using the translation vector space `AffineTranslation hG hht hH` over
the coordinate division ring `TraceEndomorphism hG hht hH` constructed in `TraceEndomorphism`, it
assigns homogeneous coordinate lines in `TraceEndomorphism hG hht hH × AffineTranslation hG hht hH`
to projective points, establishes an order isomorphism between the subspace lattice and the
product submodule lattice, and identifies the latter with `Submodule D (Fin m → D)` for
`m = Order.rank (⊤ : Order.ProjectiveGeometry.Subspace G) > 3`.

## Main definitions

- `PaperLib.Order.ProjectiveGeometry.coordPointSubmodule`: the one-dimensional left submodule of
  `TraceEndomorphism hG hht hH × AffineTranslation hG hht hH` associated to a projective point.
- `PaperLib.Order.ProjectiveGeometry.subspaceOrderIsoSubmoduleProd`: the order isomorphism between
  the projective subspace lattice and the submodule lattice of
  `TraceEndomorphism hG hht hH × AffineTranslation hG hht hH`.

## Main results

- **Point–atom bijection**: `coordPointSubmodule_isAtom`, `coordPointSubmodule_injective`, and
  `exists_coordPointSubmodule_eq_of_isAtom`.
- **Collinearity correspondence**: `mem_line_iff_coordPointSubmodule_le_sup`.
- **Veblen–Young coordinatization**: `veblenYoung_divisionRing_coordinatization`.

## References

- Emil Artin, *Geometric Algebra*, Interscience (1957), Ch. II.
- Claude-Alain Faure and Alfred Frölicher, *Modern Projective Geometry*, Kluwer (2000), Ch. 10.
- Garrett Birkhoff, *Lattice Theory*, 3rd ed., AMS (1967), Ch. IV & VIII.
-/

public section

universe u

namespace PaperLib.Order.ProjectiveGeometry

private abbrev Sub {P : Type u} (G : _root_.Order.ProjectiveGeometry P) :=
  _root_.Order.ProjectiveGeometry.Subspace G

section SubmoduleHelpers

private lemma span_singleton_isAtom {D M : Type*} [DivisionRing D] [AddCommGroup M] [Module D M]
    {v : M} (hv : v ≠ 0) : IsAtom (Submodule.span D ({v} : Set M)) := by
  refine ⟨Submodule.span_singleton_eq_bot.not.mpr hv, fun K hK ↦ ?_⟩
  by_contra hbot
  obtain ⟨u, huK, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hK.le huK)
  have hc0 : c ≠ 0 := fun h ↦ hu0 (by rw [h, zero_smul] at hc; exact hc.symm)
  have hvK : v ∈ K := by
    have hcu : c⁻¹ • u = v := by rw [← hc, inv_smul_smul₀ hc0]
    exact hcu ▸ K.smul_mem c⁻¹ huK
  exact hK.ne (le_antisymm hK.le ((Submodule.span_singleton_le_iff_mem v K).mpr hvK))

private lemma eq_span_singleton_of_isAtom {D M : Type*} [DivisionRing D] [AddCommGroup M]
    [Module D M] {L : Submodule D M} (hL : IsAtom L) {v : M} (hv : v ∈ L) (hv0 : v ≠ 0) :
    L = Submodule.span D ({v} : Set M) :=
  ((hL.le_iff_eq (Submodule.span_singleton_eq_bot.not.mpr hv0)).mp
    ((Submodule.span_singleton_le_iff_mem v L).mpr hv)).symm

private lemma span_singleton_eq_iff {D M : Type*} [DivisionRing D] [AddCommGroup M] [Module D M]
    {v w : M} (hv : v ≠ 0) :
    Submodule.span D ({v} : Set M) = Submodule.span D ({w} : Set M) ↔
      ∃ c : D, c ≠ 0 ∧ c • w = v := by
  constructor
  · intro heq
    have hvw : v ∈ Submodule.span D ({w} : Set M) := by
      rw [← heq]
      exact Submodule.mem_span_singleton_self v
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvw
    exact ⟨c, fun h ↦ hv (by rw [h, zero_smul] at hc; exact hc.symm), hc⟩
  · rintro ⟨c, hc0, hc⟩
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_span_singleton.mpr ⟨c, hc⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc0]⟩

private lemma mem_sup_span_singleton_iff {D M : Type*} [DivisionRing D] [AddCommGroup M]
    [Module D M] {v w x : M} :
    x ∈ Submodule.span D ({v} : Set M) ⊔ Submodule.span D ({w} : Set M) ↔
      ∃ c₁ c₂ : D, c₁ • v + c₂ • w = x := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨c₁, c₂, rfl⟩
  · rintro ⟨c₁, c₂, rfl⟩
    exact ⟨c₁ • v, Submodule.mem_span_singleton.mpr ⟨c₁, rfl⟩,
      c₂ • w, Submodule.mem_span_singleton.mpr ⟨c₂, rfl⟩, rfl⟩

end SubmoduleHelpers

section GeometricHelpers

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]
variable {hG : G.IsIrreducible}
variable {hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G)}
variable {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}

private lemma affineDir_congr {a₁ b₁ a₂ b₂ : AffinePoint G H} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    affineDir hH h₁ = affineDir hH h₂ := by
  subst ha hb
  rfl

private lemma affineDir_eq_of_mem_line {a b : AffinePoint G H} (hab : a ≠ b) {c : P}
    (hc : c ∈ H) (hb : b.1 ∈ G.line a.1 c) :
    affineDir hH hab = c := by
  have hac : a.1 ≠ c := fun h ↦ a.2 (h ▸ hc)
  have hline : G.line a.1 b.1 = G.line a.1 c :=
    G.line_eq_of_mem hac hb (fun h ↦ hab (Subtype.ext h.symm))
  exact (eq_affineDir_of_mem hH hab hc (hline ▸ G.mem_line_right a.1 c)).symm

private lemma vecOfPoints_ne_zero {a b : AffinePoint G H} (hab : a ≠ b) :
    AffineTranslation.vecOfPoints hG hht hH a b ≠ 0 := by
  intro h0
  have hval := congrArg (fun τ : AffineTranslation hG hht hH ↦ τ.val a) h0
  simp only [AffineTranslation.vecOfPoints_apply, AffineTranslation.zero_val,
    AffineDilatation.one_apply] at hval
  exact hab hval.symm

private lemma vecOfPoints_dir {a b : AffinePoint G H} (hab : a ≠ b) :
    (AffineTranslation.vecOfPoints hG hht hH a b).dir (vecOfPoints_ne_zero hab) =
      affineDir hH hab := by
  rw [AffineTranslation.dir_eq_affineDir (vecOfPoints_ne_zero hab) a]
  exact affineDir_congr rfl (AffineTranslation.vecOfPoints_apply hG hht hH a b) _ hab

private lemma dir_congr {σ τ : AffineTranslation hG hht hH} (h : σ = τ)
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) : σ.dir hσ = τ.dir hτ := by
  subst h
  rfl

omit [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)] in
private lemma eq_of_mem_line_hyperplane {a : AffinePoint G H} {c r : P}
    (hc : c ∈ H) (hr : r ∈ H) (hmem : r ∈ G.line a.1 c) : r = c := by
  by_contra hrc
  have hac : a.1 ≠ c := fun h ↦ a.2 (h ▸ hc)
  have hline : G.line r c = G.line a.1 c :=
    G.line_eq_of_mem_of_ne hac hmem (G.mem_line_right a.1 c) hrc
  exact a.2 (H.line_mem hr hc (hline.symm ▸ G.mem_line_left a.1 c))

end GeometricHelpers

/-! ### 1. Homogeneous Coordinates of Points -/

section HomogeneousCoordinates

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

/-- The one-dimensional left submodule of
`TraceEndomorphism hG hht hH × AffineTranslation hG hht hH` representing a projective point `p`
with respect to a hyperplane `H` and an affine origin `o : AffinePoint G H`. -/
noncomputable def coordPointSubmodule (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (o : AffinePoint G H) (p : P) :
    Submodule (TraceEndomorphism hG hht hH)
      (TraceEndomorphism hG hht hH × AffineTranslation hG hht hH) := by
  classical
  exact if hp : p ∈ H then
    Submodule.span (TraceEndomorphism hG hht hH)
      {((0 : TraceEndomorphism hG hht hH),
        (AffineTranslation.exists_with_dir hG hht hH hp).choose)}
  else
    Submodule.span (TraceEndomorphism hG hht hH)
      {((1 : TraceEndomorphism hG hht hH),
        AffineTranslation.vecOfPoints hG hht hH o ⟨p, hp⟩)}

/-- For an affine point `p ∉ H`, `coordPointSubmodule` is spanned by `(1, vecOfPoints o p)`. -/
theorem coordPointSubmodule_of_notMem (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (o : AffinePoint G H) {p : P} (hp : p ∉ H) :
    coordPointSubmodule hG hht hH o p =
      Submodule.span (TraceEndomorphism hG hht hH)
        {((1 : TraceEndomorphism hG hht hH),
          AffineTranslation.vecOfPoints hG hht hH o ⟨p, hp⟩)} := by
  classical
  change (if hp' : p ∈ H then _ else _) = _
  split_ifs
  rfl

/-- For any nonzero translation `τ` with direction `p`, `coordPointSubmodule` of `p` is spanned by
`(0, τ)`, independently of the chosen representative translation. -/
theorem coordPointSubmodule_of_dir (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (o : AffinePoint G H) {τ : AffineTranslation hG hht hH} (hτ : τ ≠ 0) :
    coordPointSubmodule hG hht hH o (τ.dir hτ) =
      Submodule.span (TraceEndomorphism hG hht hH)
        {((0 : TraceEndomorphism hG hht hH), τ)} := by
  classical
  have hp : τ.dir hτ ∈ H := τ.dir_mem_hyperplane hτ
  change (if hp' : τ.dir hτ ∈ H then _ else _) = _
  split_ifs
  set hex := AffineTranslation.exists_with_dir hG hht hH hp
  have hτ₀ : hex.choose ≠ 0 := hex.choose_spec.1
  have hdir₀ : hex.choose.dir hτ₀ = τ.dir hτ := hex.choose_spec.2
  have hv₀ : ((0 : TraceEndomorphism hG hht hH), hex.choose) ≠ 0 :=
    fun h ↦ hτ₀ (congrArg Prod.snd h)
  rw [span_singleton_eq_iff hv₀]
  obtain ⟨c, hc0, hc⟩ := TraceEndomorphism.exists_smul_eq_of_dir_eq hτ hτ₀ hdir₀.symm
  exact ⟨c, hc0, Prod.ext (smul_zero c) hc⟩

/-- Every projective point maps to an atom (one-dimensional submodule) of `D × T`. -/
theorem coordPointSubmodule_isAtom (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (o : AffinePoint G H) (p : P) :
    IsAtom (coordPointSubmodule hG hht hH o p) := by
  by_cases hp : p ∈ H
  · obtain ⟨τ, hτ, rfl⟩ := AffineTranslation.exists_with_dir hG hht hH hp
    rw [coordPointSubmodule_of_dir hG hht hH o hτ]
    exact span_singleton_isAtom (fun h ↦ hτ (congrArg Prod.snd h))
  · rw [coordPointSubmodule_of_notMem hG hht hH o hp]
    exact span_singleton_isAtom (fun h ↦ one_ne_zero (congrArg Prod.fst h))

/-- The homogeneous coordinate map `coordPointSubmodule` is injective on points. -/
theorem coordPointSubmodule_injective (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (o : AffinePoint G H) :
    Function.Injective (coordPointSubmodule hG hht hH o) := by
  intro p q heq
  by_cases hp : p ∈ H <;> by_cases hq : q ∈ H
  · obtain ⟨τp, hτp, rfl⟩ := AffineTranslation.exists_with_dir hG hht hH hp
    obtain ⟨τq, hτq, rfl⟩ := AffineTranslation.exists_with_dir hG hht hH hq
    rw [coordPointSubmodule_of_dir hG hht hH o hτp,
      coordPointSubmodule_of_dir hG hht hH o hτq] at heq
    have hvp : ((0 : TraceEndomorphism hG hht hH), τp) ≠ 0 :=
      fun h ↦ hτp (congrArg Prod.snd h)
    obtain ⟨c, hc0, hc⟩ := (span_singleton_eq_iff hvp).mp heq
    have hct : c • τq = τp := congrArg Prod.snd hc
    have hdir : (c • τq).dir (TraceEndomorphism.smul_ne_zero hc0 hτq) = τq.dir hτq :=
      TraceEndomorphism.dir_smul hc0 hτq
    calc
      τp.dir hτp = (c • τq).dir (TraceEndomorphism.smul_ne_zero hc0 hτq) := by
        subst hct
        rfl
      _ = τq.dir hτq := hdir
  · obtain ⟨τp, hτp, rfl⟩ := AffineTranslation.exists_with_dir hG hht hH hp
    rw [coordPointSubmodule_of_dir hG hht hH o hτp,
      coordPointSubmodule_of_notMem hG hht hH o hq] at heq
    have hmem : ((1 : TraceEndomorphism hG hht hH),
        AffineTranslation.vecOfPoints hG hht hH o ⟨q, hq⟩) ∈
        Submodule.span (TraceEndomorphism hG hht hH)
          {((0 : TraceEndomorphism hG hht hH), τp)} := by
      rw [heq]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h01 : (0 : TraceEndomorphism hG hht hH) = 1 := by
      simpa only [Prod.smul_fst, smul_zero] using congrArg Prod.fst hc
    exact (zero_ne_one h01).elim
  · obtain ⟨τq, hτq, rfl⟩ := AffineTranslation.exists_with_dir hG hht hH hq
    rw [coordPointSubmodule_of_notMem hG hht hH o hp,
      coordPointSubmodule_of_dir hG hht hH o hτq] at heq
    have hmem : ((1 : TraceEndomorphism hG hht hH),
        AffineTranslation.vecOfPoints hG hht hH o ⟨p, hp⟩) ∈
        Submodule.span (TraceEndomorphism hG hht hH)
          {((0 : TraceEndomorphism hG hht hH), τq)} := by
      rw [← heq]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h01 : (0 : TraceEndomorphism hG hht hH) = 1 := by
      simpa only [Prod.smul_fst, smul_zero] using congrArg Prod.fst hc
    exact (zero_ne_one h01).elim
  · rw [coordPointSubmodule_of_notMem hG hht hH o hp,
      coordPointSubmodule_of_notMem hG hht hH o hq] at heq
    have hvp : ((1 : TraceEndomorphism hG hht hH),
        AffineTranslation.vecOfPoints hG hht hH o ⟨p, hp⟩) ≠ 0 :=
      fun h ↦ one_ne_zero (congrArg Prod.fst h)
    obtain ⟨c, -, hc⟩ := (span_singleton_eq_iff hvp).mp heq
    have hc1 : c = 1 := by
      simpa only [Prod.smul_fst, smul_eq_mul, mul_one] using congrArg Prod.fst hc
    have hvec : AffineTranslation.vecOfPoints hG hht hH o ⟨q, hq⟩ =
        AffineTranslation.vecOfPoints hG hht hH o ⟨p, hp⟩ := by
      have h2 := congrArg Prod.snd hc
      simpa only [Prod.smul_snd, hc1, one_smul] using h2
    have hpt := congrArg (fun τ : AffineTranslation hG hht hH ↦ τ.val o) hvec
    simp only [AffineTranslation.vecOfPoints_apply] at hpt
    exact (congrArg Subtype.val hpt).symm

/-- Every atom (one-dimensional submodule) of `D × T` is `coordPointSubmodule` of some point. -/
theorem exists_coordPointSubmodule_eq_of_isAtom (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (o : AffinePoint G H)
    {L : Submodule (TraceEndomorphism hG hht hH)
      (TraceEndomorphism hG hht hH × AffineTranslation hG hht hH)}
    (hL : IsAtom L) :
    ∃ p : P, coordPointSubmodule hG hht hH o p = L := by
  obtain ⟨⟨lam, τ⟩, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL.1
  by_cases hlam : lam = 0
  · subst hlam
    have hτ : τ ≠ 0 := fun h ↦ hne (Prod.ext rfl h)
    refine ⟨τ.dir hτ, ?_⟩
    rw [coordPointSubmodule_of_dir hG hht hH o hτ]
    exact (eq_span_singleton_of_isAtom hL hmem hne).symm
  · let w : TraceEndomorphism hG hht hH × AffineTranslation hG hht hH :=
      lam⁻¹ • (lam, τ)
    have hw_eq : w = (1, lam⁻¹ • τ) := Prod.ext (inv_mul_cancel₀ hlam) rfl
    have hw_mem : w ∈ L := L.smul_mem lam⁻¹ hmem
    have hw_ne : w ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst (hw_eq.symm.trans h))
    let x : AffinePoint G H := (lam⁻¹ • τ).val o
    have hvec : lam⁻¹ • τ = AffineTranslation.vecOfPoints hG hht hH o x :=
      AffineTranslation.eq_vecOfPoints rfl
    refine ⟨x.1, ?_⟩
    rw [coordPointSubmodule_of_notMem hG hht hH o x.2, ← hvec, ← hw_eq]
    exact (eq_span_singleton_of_isAtom hL hw_mem hw_ne).symm

end HomogeneousCoordinates

/-! ### 2. Collinearity Correspondence -/

section Collinearity

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]
variable {hG : G.IsIrreducible}
variable {hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G)}
variable {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}

private lemma mem_line_iff_le_sup_affine_affine (o : AffinePoint G H)
    {a b : AffinePoint G H} (hab : a ≠ b) (r : P) :
    r ∈ G.line a.1 b.1 ↔
      coordPointSubmodule hG hht hH o r ≤
        coordPointSubmodule hG hht hH o a.1 ⊔ coordPointSubmodule hG hht hH o b.1 := by
  let va : AffineTranslation hG hht hH := AffineTranslation.vecOfPoints hG hht hH o a
  let vb : AffineTranslation hG hht hH := AffineTranslation.vecOfPoints hG hht hH o b
  let τab : AffineTranslation hG hht hH := AffineTranslation.vecOfPoints hG hht hH a b
  have hτab_ne : τab ≠ 0 := vecOfPoints_ne_zero hab
  have hsub_ab : vb - va = τab := AffineTranslation.vecOfPoints_sub hG hht hH o a b
  rw [coordPointSubmodule_of_notMem hG hht hH o a.2,
    coordPointSubmodule_of_notMem hG hht hH o b.2]
  by_cases hr : r ∈ H
  · obtain ⟨τr, hτr, rfl⟩ := AffineTranslation.exists_with_dir hG hht hH hr
    rw [coordPointSubmodule_of_dir hG hht hH o hτr, Submodule.span_singleton_le_iff_mem,
      mem_sup_span_singleton_iff]
    constructor
    · intro hmem
      have hdir_eq : τab.dir hτab_ne = τr.dir hτr := by
        rw [vecOfPoints_dir hab]
        exact (eq_affineDir_of_mem hH hab (τr.dir_mem_hyperplane hτr) hmem).symm
      obtain ⟨c, -, hc⟩ := TraceEndomorphism.exists_smul_eq_of_dir_eq hτab_ne hτr hdir_eq
      refine ⟨-c, c, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst, smul_eq_mul, mul_one, Prod.fst_add, neg_add_cancel]
      · change (-c) • va + c • vb = τr
        rw [neg_smul, ← sub_eq_neg_add, ← smul_sub, hsub_ab, hc]
    · rintro ⟨c₁, c₂, hc⟩
      have hc1 : c₁ + c₂ = 0 := by
        simpa only [Prod.smul_fst, smul_eq_mul, mul_one, Prod.fst_add] using congrArg Prod.fst hc
      have hc1_eq : c₁ = -c₂ := eq_neg_of_add_eq_zero_left hc1
      have h2 : c₂ • τab = τr := by
        have h : c₁ • va + c₂ • vb = τr := congrArg Prod.snd hc
        rw [hc1_eq, neg_smul, ← sub_eq_neg_add, ← smul_sub, hsub_ab] at h
        exact h
      have hc2_ne : c₂ ≠ 0 := fun h ↦ hτr (by rw [h, zero_smul] at h2; exact h2.symm)
      have hdir_eq : τr.dir hτr = affineDir hH hab := by
        have h1 : (c₂ • τab).dir (TraceEndomorphism.smul_ne_zero hc2_ne hτab_ne) =
            τab.dir hτab_ne := TraceEndomorphism.dir_smul hc2_ne hτab_ne
        have h0 : τr.dir hτr = (c₂ • τab).dir (TraceEndomorphism.smul_ne_zero hc2_ne hτab_ne) :=
          dir_congr h2.symm hτr _
        exact h0.trans (h1.trans (vecOfPoints_dir hab))
      rw [hdir_eq]
      exact affineDir_mem_line hH hab
  · let x : AffinePoint G H := ⟨r, hr⟩
    let vx : AffineTranslation hG hht hH := AffineTranslation.vecOfPoints hG hht hH o x
    let τax : AffineTranslation hG hht hH := AffineTranslation.vecOfPoints hG hht hH a x
    have hsub_ax : vx - va = τax := AffineTranslation.vecOfPoints_sub hG hht hH o a x
    rw [coordPointSubmodule_of_notMem hG hht hH o hr, Submodule.span_singleton_le_iff_mem,
      mem_sup_span_singleton_iff]
    constructor
    · intro hmem
      by_cases hax : a = x
      · refine ⟨1, 0, Prod.ext (by simp) ?_⟩
        change (1 : TraceEndomorphism hG hht hH) • va +
          (0 : TraceEndomorphism hG hht hH) • vb = vx
        rw [one_smul, zero_smul, add_zero]
        dsimp only [va, vx]
        rw [hax]
      · have hτax_ne : τax ≠ 0 := vecOfPoints_ne_zero hax
        have hdir_eq : τab.dir hτab_ne = τax.dir hτax_ne := by
          rw [vecOfPoints_dir hab, vecOfPoints_dir hax]
          exact ((collinear_iff_affineDir_eq hH hab hax).mp hmem).symm
        obtain ⟨c₂, -, hc₂⟩ := TraceEndomorphism.exists_smul_eq_of_dir_eq hτab_ne hτax_ne hdir_eq
        refine ⟨1 - c₂, c₂, Prod.ext ?_ ?_⟩
        · simp only [Prod.smul_fst, smul_eq_mul, mul_one, Prod.fst_add, sub_add_cancel]
        · have hcalc : (1 - c₂) • va + c₂ • vb = va + c₂ • (vb - va) := by
            rw [sub_smul, one_smul, smul_sub, sub_add_eq_add_sub, add_sub_assoc]
          change (1 - c₂) • va + c₂ • vb = vx
          rw [hcalc, hsub_ab, hc₂, ← hsub_ax, add_sub_cancel]
    · rintro ⟨c₁, c₂, hc⟩
      have hc1 : c₁ + c₂ = 1 := by
        simpa only [Prod.smul_fst, smul_eq_mul, mul_one, Prod.fst_add] using congrArg Prod.fst hc
      have hc1_eq : c₁ = 1 - c₂ := eq_sub_of_add_eq hc1
      have h2 : c₂ • τab = τax := by
        have h : (1 - c₂) • va + c₂ • vb = vx := by
          have hsnd : c₁ • va + c₂ • vb = vx := congrArg Prod.snd hc
          rwa [hc1_eq] at hsnd
        have hcalc : (1 - c₂) • va + c₂ • vb = va + c₂ • (vb - va) := by
          rw [sub_smul, one_smul, smul_sub, sub_add_eq_add_sub, add_sub_assoc]
        rw [hcalc, hsub_ab] at h
        rw [← hsub_ax, ← h, add_sub_cancel_left]
      by_cases hax : a = x
      · change x.1 ∈ G.line a.1 b.1
        rw [← hax]
        exact G.mem_line_left a.1 b.1
      · have hτax_ne : τax ≠ 0 := vecOfPoints_ne_zero hax
        have hc2_ne : c₂ ≠ 0 := fun h ↦ hτax_ne (by rw [h, zero_smul] at h2; exact h2.symm)
        have hdir_eq : affineDir hH hax = affineDir hH hab := by
          rw [← vecOfPoints_dir (hG := hG) (hht := hht) hax,
            ← vecOfPoints_dir (hG := hG) (hht := hht) hab]
          have h1 : (c₂ • τab).dir (TraceEndomorphism.smul_ne_zero hc2_ne hτab_ne) =
              τab.dir hτab_ne := TraceEndomorphism.dir_smul hc2_ne hτab_ne
          have h0 : τax.dir hτax_ne =
              (c₂ • τab).dir (TraceEndomorphism.smul_ne_zero hc2_ne hτab_ne) :=
            dir_congr h2.symm hτax_ne _
          exact h0.trans h1
        exact (collinear_iff_affineDir_eq hH hab hax).mpr hdir_eq

private lemma mem_line_iff_le_sup_affine_hyperplane (o : AffinePoint G H)
    {a : AffinePoint G H} {q : P} (hq : q ∈ H) (r : P) :
    r ∈ G.line a.1 q ↔
      coordPointSubmodule hG hht hH o r ≤
        coordPointSubmodule hG hht hH o a.1 ⊔ coordPointSubmodule hG hht hH o q := by
  obtain ⟨b, hab, hdir⟩ := exists_affinePoint_on_line_hyperplane hG hH a hq
  have hline : G.line a.1 q = G.line a.1 b.1 := by
    rw [← hdir]
    exact line_eq_line_affineDir hH hab
  let va : AffineTranslation hG hht hH := AffineTranslation.vecOfPoints hG hht hH o a
  let vb : AffineTranslation hG hht hH := AffineTranslation.vecOfPoints hG hht hH o b
  let τab : AffineTranslation hG hht hH := AffineTranslation.vecOfPoints hG hht hH a b
  have hτab_ne : τab ≠ 0 := vecOfPoints_ne_zero hab
  have hq_dir : τab.dir hτab_ne = q := (vecOfPoints_dir hab).trans hdir
  have hsub_ab : vb - va = τab := AffineTranslation.vecOfPoints_sub hG hht hH o a b
  have hsup : coordPointSubmodule hG hht hH o a.1 ⊔ coordPointSubmodule hG hht hH o q =
      coordPointSubmodule hG hht hH o a.1 ⊔ coordPointSubmodule hG hht hH o b.1 := by
    rw [coordPointSubmodule_of_notMem hG hht hH o a.2,
      coordPointSubmodule_of_notMem hG hht hH o b.2,
      ← hq_dir, coordPointSubmodule_of_dir hG hht hH o hτab_ne]
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_singleton_le_iff_mem, mem_sup_span_singleton_iff]
      refine ⟨-1, 1, Prod.ext (by simp) ?_⟩
      change (-1 : TraceEndomorphism hG hht hH) • va + (1 : TraceEndomorphism hG hht hH) • vb = τab
      rw [neg_smul, one_smul, one_smul, ← sub_eq_neg_add, hsub_ab]
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_singleton_le_iff_mem, mem_sup_span_singleton_iff]
      refine ⟨1, 1, Prod.ext (by simp) ?_⟩
      change (1 : TraceEndomorphism hG hht hH) • va + (1 : TraceEndomorphism hG hht hH) • τab = vb
      rw [one_smul, one_smul, ← hsub_ab, add_sub_cancel]
  rw [hline, hsup]
  exact mem_line_iff_le_sup_affine_affine o hab r

private lemma mem_line_iff_le_sup_hyperplane_hyperplane (o : AffinePoint G H)
    {p q : P} (hp : p ∈ H) (hq : q ∈ H) (hpq : p ≠ q) (r : P) :
    r ∈ G.line p q ↔
      coordPointSubmodule hG hht hH o r ≤
        coordPointSubmodule hG hht hH o p ⊔ coordPointSubmodule hG hht hH o q := by
  obtain ⟨τp, hτp, rfl⟩ := AffineTranslation.exists_with_dir hG hht hH hp
  obtain ⟨τq, hτq, rfl⟩ := AffineTranslation.exists_with_dir hG hht hH hq
  rw [coordPointSubmodule_of_dir hG hht hH o hτp,
    coordPointSubmodule_of_dir hG hht hH o hτq]
  by_cases hr : r ∈ H
  · obtain ⟨τr, hτr, rfl⟩ := AffineTranslation.exists_with_dir hG hht hH hr
    rw [coordPointSubmodule_of_dir hG hht hH o hτr, Submodule.span_singleton_le_iff_mem,
      mem_sup_span_singleton_iff]
    let p' : P := τp.dir hτp
    let q' : P := τq.dir hτq
    let r' : P := τr.dir hτr
    let plane : Sub G :=
      _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p' ⊔
        _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) q' ⊔
        _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) o.1
    have ho_not_line : o.1 ∉ G.line p' q' := fun h ↦ o.2 (H.line_mem hp hq h)
    have hplane_rk : PaperLib.Order.rank plane = 3 := rank_sup_three_eq_three hpq ho_not_line
    have hp_plane : p' ∈ plane :=
      ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff p' plane).mp
        (le_sup_left.trans le_sup_left))
    have hq_plane : q' ∈ plane :=
      ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff q' plane).mp
        (le_sup_right.trans le_sup_left))
    have ho_plane : o.1 ∈ plane :=
      ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff o.1 plane).mp le_sup_right)
    have hplane_inf_H :
        plane ⊓ H =
          _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p' ⊔
            _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) q' := by
      have hle :
          _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p' ⊔
            _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) q' ≤ plane ⊓ H :=
        le_inf le_sup_left
          (sup_le ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff p' H).mpr hp)
            ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff q' H).mpr hq))
      have hnotle : ¬ plane ≤ H := fun h ↦ o.2 (h ho_plane)
      have hrk_inf : PaperLib.Order.rank (plane ⊓ H) = 2 := by
        have := rank_inf_coatom_add_one hH hnotle
        omega
      exact (eq_of_le_of_rank_eq hle ((rank_sup_atomOfPoint_eq_two hpq).trans hrk_inf.symm)).symm
    constructor
    · intro hmem
      by_cases hrp : r' = p'
      · obtain ⟨c, -, hc⟩ := TraceEndomorphism.exists_smul_eq_of_dir_eq hτp hτr hrp.symm
        exact ⟨c, 0, Prod.ext (by simp) (by simpa only [Prod.smul_snd, Prod.snd_add, zero_smul,
          add_zero] using hc)⟩
      by_cases hrq : r' = q'
      · obtain ⟨c, -, hc⟩ := TraceEndomorphism.exists_smul_eq_of_dir_eq hτq hτr hrq.symm
        exact ⟨0, c, Prod.ext (by simp) (by simpa only [Prod.smul_snd, Prod.snd_add, zero_smul,
          zero_add] using hc)⟩
      have hr_plane : r' ∈ plane := by
        have h1 : r' ∈ plane ⊓ H := by
          rw [hplane_inf_H, _root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint]
          exact hmem
        exact ((_root_.Order.ProjectiveGeometry.Subspace.mem_inf plane H r').mp h1).1
      let z : AffinePoint G H := τr.val o
      have hz_plane : z.1 ∈ plane := plane.line_mem ho_plane hr_plane (τr.apply_mem_line hτr o)
      let L₁ : Sub G :=
        _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) o.1 ⊔
          _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) p'
      let L₂ : Sub G :=
        _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) z.1 ⊔
          _root_.Order.ProjectiveGeometry.Subspace.atomOfPoint (G := G) q'
      have hop : o.1 ≠ p' := fun h ↦ o.2 (h ▸ hp)
      have hzq : z.1 ≠ q' := fun h ↦ z.2 (h ▸ hq)
      have hL₁_rk : PaperLib.Order.rank L₁ = 2 := rank_sup_atomOfPoint_eq_two hop
      have hL₂_rk : PaperLib.Order.rank L₂ = 2 := rank_sup_atomOfPoint_eq_two hzq
      have hL₁_le : L₁ ≤ plane :=
        sup_le
          ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff o.1 plane).mpr ho_plane)
          ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff p' plane).mpr hp_plane)
      have hL₂_le : L₂ ≤ plane :=
        sup_le
          ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff z.1 plane).mpr hz_plane)
          ((_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint_le_iff q' plane).mpr hq_plane)
      have hL₁_ne_L₂ : L₁ ≠ L₂ := by
        intro heq
        have hqL₁ : q' ∈ L₁ := by
          rw [heq, _root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint]
          exact G.mem_line_right z.1 q'
        rw [_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint] at hqL₁
        exact hpq (eq_of_mem_line_hyperplane hp hq hqL₁).symm
      obtain ⟨w_pt, ⟨hwL₁, hwL₂⟩, -⟩ :=
        exists_unique_inter_of_rank_two_le_rank_three hplane_rk hL₁_rk hL₂_rk hL₁_le hL₂_le
          hL₁_ne_L₂
      rw [_root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint] at hwL₁ hwL₂
      have hwH : w_pt ∉ H := by
        intro hw_in
        have hwp : w_pt = p' := eq_of_mem_line_hyperplane hp hw_in hwL₁
        have hwq : w_pt = q' := eq_of_mem_line_hyperplane hq hw_in hwL₂
        exact hpq (hwp.symm.trans hwq)
      let w : AffinePoint G H := ⟨w_pt, hwH⟩
      have hlam : ∃ lam : TraceEndomorphism hG hht hH,
          lam • τp = AffineTranslation.vecOfPoints hG hht hH o w := by
        by_cases how : o = w
        · exact ⟨0, by rw [zero_smul, how, AffineTranslation.vecOfPoints_self]⟩
        · have hdir_ow :
              (AffineTranslation.vecOfPoints hG hht hH o w).dir (vecOfPoints_ne_zero how) = p' :=
            (vecOfPoints_dir how).trans (affineDir_eq_of_mem_line how hp hwL₁)
          obtain ⟨lam, -, hlam⟩ := TraceEndomorphism.exists_smul_eq_of_dir_eq hτp
            (vecOfPoints_ne_zero how) hdir_ow.symm
          exact ⟨lam, hlam⟩
      have hmu : ∃ mu : TraceEndomorphism hG hht hH,
          mu • τq = AffineTranslation.vecOfPoints hG hht hH w z := by
        by_cases hwz : w = z
        · exact ⟨0, by rw [zero_smul, hwz, AffineTranslation.vecOfPoints_self]⟩
        · have hwq_ne : w.1 ≠ q' := fun h ↦ w.2 (h ▸ hq)
          have hline_wzq : G.line w.1 q' = G.line z.1 q' :=
            G.line_eq_of_mem_of_ne hzq hwL₂ (G.mem_line_right z.1 q') hwq_ne
          have hz_mem : z.1 ∈ G.line w.1 q' := hline_wzq.symm ▸ G.mem_line_left z.1 q'
          have hdir_wz :
              (AffineTranslation.vecOfPoints hG hht hH w z).dir (vecOfPoints_ne_zero hwz) = q' :=
            (vecOfPoints_dir hwz).trans (affineDir_eq_of_mem_line hwz hq hz_mem)
          obtain ⟨mu, -, hmu⟩ := TraceEndomorphism.exists_smul_eq_of_dir_eq hτq
            (vecOfPoints_ne_zero hwz) hdir_wz.symm
          exact ⟨mu, hmu⟩
      obtain ⟨lam, hlam⟩ := hlam
      obtain ⟨mu, hmu⟩ := hmu
      refine ⟨lam, mu, Prod.ext (by simp) ?_⟩
      change lam • τp + mu • τq = τr
      rw [hlam, hmu, AffineTranslation.vecOfPoints_add]
      exact (AffineTranslation.eq_vecOfPoints rfl).symm
    · rintro ⟨lam, mu, hc⟩
      have h2 : lam • τp + mu • τq = τr := congrArg Prod.snd hc
      let x : AffinePoint G H := (mu • τq).val o
      have hτqo_plane : (τq.val o).1 ∈ plane :=
        plane.line_mem ho_plane hq_plane (τq.apply_mem_line hτq o)
      have hx_plane : x.1 ∈ plane :=
        plane.line_mem ho_plane hτqo_plane (TraceEndomorphism.smul_apply_mem_line mu τq o)
      have hτpx_plane : (τp.val x).1 ∈ plane :=
        plane.line_mem hx_plane hp_plane (τp.apply_mem_line hτp x)
      have hτro_eq : τr.val o = (lam • τp).val x := by
        rw [← h2, AffineTranslation.add_val, AffineDilatation.mul_apply]
      have hτro_plane : (τr.val o).1 ∈ plane := by
        rw [hτro_eq]
        exact plane.line_mem hx_plane hτpx_plane (TraceEndomorphism.smul_apply_mem_line lam τp x)
      have hr_plane : r' ∈ plane := by
        have hmem_line : r' ∈ G.line o.1 (τr.val o).1 := by
          change τr.dir hτr ∈ G.line o.1 (τr.val o).1
          rw [AffineTranslation.dir_eq_affineDir hτr o]
          exact affineDir_mem_line hH (τr.ne_of_ne_zero hτr o).symm
        exact plane.line_mem ho_plane hτro_plane hmem_line
      have hr_inf : r' ∈ plane ⊓ H :=
        (_root_.Order.ProjectiveGeometry.Subspace.mem_inf plane H r').mpr ⟨hr_plane, hr⟩
      rw [hplane_inf_H, _root_.Order.ProjectiveGeometry.Subspace.mem_sup_atomOfPoint] at hr_inf
      exact hr_inf
  · rw [coordPointSubmodule_of_notMem hG hht hH o hr, Submodule.span_singleton_le_iff_mem,
      mem_sup_span_singleton_iff]
    constructor
    · intro hmem
      exact (hr (H.line_mem hp hq hmem)).elim
    · rintro ⟨c₁, c₂, hc⟩
      have h01 : (0 : TraceEndomorphism hG hht hH) = 1 := by
        simpa only [Prod.smul_fst, smul_zero, Prod.fst_add, add_zero] using congrArg Prod.fst hc
      exact (zero_ne_one h01).elim

/-- **Collinearity correspondence**: for distinct points `p ≠ q`, a point `r` lies on the
projective line `G.line p q` if and only if its homogeneous coordinate line lies in the join of
those of `p` and `q`. -/
theorem mem_line_iff_coordPointSubmodule_le_sup (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (o : AffinePoint G H) {p q : P} (hpq : p ≠ q) (r : P) :
    r ∈ G.line p q ↔
      coordPointSubmodule hG hht hH o r ≤
        coordPointSubmodule hG hht hH o p ⊔ coordPointSubmodule hG hht hH o q := by
  by_cases hp : p ∈ H <;> by_cases hq : q ∈ H
  · exact mem_line_iff_le_sup_hyperplane_hyperplane o hp hq hpq r
  · rw [G.line_comm, sup_comm]
    exact mem_line_iff_le_sup_affine_hyperplane o (a := ⟨q, hq⟩) hp r
  · exact mem_line_iff_le_sup_affine_hyperplane o (a := ⟨p, hp⟩) hq r
  · exact mem_line_iff_le_sup_affine_affine o (a := ⟨p, hp⟩) (b := ⟨q, hq⟩)
      (fun h ↦ hpq (congrArg Subtype.val h)) r

end Collinearity

/-! ### 3. Subspace Lattice Isomorphism and Veblen–Young Coordinatization -/

section Coordinatization

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

/-- **Product submodule coordinatization**: the subspace lattice of `G` is order-isomorphic to the
submodule lattice of `TraceEndomorphism hG hht hH × AffineTranslation hG hht hH`. -/
noncomputable def subspaceOrderIsoSubmoduleProd (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (o : AffinePoint G H) :
    _root_.Order.ProjectiveGeometry.Subspace G ≃o
      Submodule (TraceEndomorphism hG hht hH)
        (TraceEndomorphism hG hht hH × AffineTranslation hG hht hH) := by
  let D := TraceEndomorphism hG hht hH
  let T := AffineTranslation hG hht hH
  let φ : P → Submodule D (D × T) := coordPointSubmodule hG hht hH o
  let Φ : Sub G → Submodule D (D × T) := fun U ↦ ⨆ p ∈ U, φ p
  let Ψ : Submodule D (D × T) → Sub G := fun M ↦
    { carrier := {p : P | φ p ≤ M}
      line_subset := fun p q hp hq r hr ↦ by
        by_cases hpq : p = q
        · subst hpq
          rw [G.mem_line_self_iff] at hr
          exact hr ▸ hp
        · exact ((mem_line_iff_coordPointSubmodule_le_sup hG hht hH o hpq r).mp hr).trans
            (sup_le hp hq) }
  have hΦ_mono : Monotone Φ := fun U V hUV ↦
    iSup₂_le fun p hp ↦ le_iSup₂ (f := fun p (_ : p ∈ V) ↦ φ p) p (hUV hp)
  have hΨ_mono : Monotone Ψ := fun M N hMN p hp ↦ hp.trans hMN
  have hright : Function.RightInverse Ψ Φ := by
    intro M
    apply le_antisymm
    · exact iSup₂_le fun p hp ↦ hp
    · intro v hv
      by_cases hv0 : v = 0
      · rw [hv0]
        exact zero_mem _
      · have hspan_atom : IsAtom (Submodule.span D ({v} : Set (D × T))) :=
          span_singleton_isAtom hv0
        obtain ⟨p, hp⟩ := exists_coordPointSubmodule_eq_of_isAtom hG hht hH o hspan_atom
        have hpM : p ∈ Ψ M := by
          change coordPointSubmodule hG hht hH o p ≤ M
          rw [hp, Submodule.span_singleton_le_iff_mem]
          exact hv
        have hvφ : v ∈ φ p := by
          change v ∈ coordPointSubmodule hG hht hH o p
          rw [hp]
          exact Submodule.mem_span_singleton_self v
        exact le_iSup₂ (f := fun q (_ : q ∈ Ψ M) ↦ φ q) p hpM hvφ
  have hleft : Function.LeftInverse Ψ Φ := by
    intro U
    apply _root_.Order.ProjectiveGeometry.Subspace.ext
    intro r
    constructor
    · intro hr
      let SU : Submodule D (D × T) :=
        { carrier := {v : D × T | v = 0 ∨ ∃ p ∈ U, v ∈ φ p}
          zero_mem' := Or.inl rfl
          smul_mem' := fun c v hv ↦ by
            rcases hv with rfl | ⟨p, hpU, hvp⟩
            · exact Or.inl (smul_zero c)
            · exact Or.inr ⟨p, hpU, (φ p).smul_mem c hvp⟩
          add_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ by
            by_cases h1 : v₁ = 0
            · rwa [h1, zero_add]
            by_cases h2 : v₂ = 0
            · rwa [h2, add_zero]
            by_cases h12 : v₁ + v₂ = 0
            · exact Or.inl h12
            rcases hv₁ with rfl | ⟨p₁, hp₁U, hv₁p⟩
            · exact (h1 rfl).elim
            rcases hv₂ with rfl | ⟨p₂, hp₂U, hv₂p⟩
            · exact (h2 rfl).elim
            by_cases hp12 : p₁ = p₂
            · subst hp12
              exact Or.inr ⟨p₁, hp₁U, (φ p₁).add_mem hv₁p hv₂p⟩
            · have hsum_atom : IsAtom (Submodule.span D ({v₁ + v₂} : Set (D × T))) :=
                span_singleton_isAtom h12
              obtain ⟨q, hq⟩ := exists_coordPointSubmodule_eq_of_isAtom hG hht hH o hsum_atom
              have hq_le : φ q ≤ φ p₁ ⊔ φ p₂ := by
                change coordPointSubmodule hG hht hH o q ≤ φ p₁ ⊔ φ p₂
                rw [hq, Submodule.span_singleton_le_iff_mem]
                exact Submodule.mem_sup.mpr ⟨v₁, hv₁p, v₂, hv₂p, rfl⟩
              have hq_line : q ∈ G.line p₁ p₂ :=
                (mem_line_iff_coordPointSubmodule_le_sup hG hht hH o hp12 q).mpr hq_le
              have hqU : q ∈ U := U.line_mem hp₁U hp₂U hq_line
              have hv_q : v₁ + v₂ ∈ φ q := by
                change v₁ + v₂ ∈ coordPointSubmodule hG hht hH o q
                rw [hq]
                exact Submodule.mem_span_singleton_self (v₁ + v₂)
              exact Or.inr ⟨q, hqU, hv_q⟩ }
      have hΦ_le : Φ U ≤ SU := iSup₂_le fun p hpU v hv ↦ Or.inr ⟨p, hpU, hv⟩
      have hr_atom : IsAtom (φ r) := coordPointSubmodule_isAtom hG hht hH o r
      obtain ⟨v, hv_r, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr_atom.1
      have hv_SU : v ∈ SU := hΦ_le (hr hv_r)
      rcases hv_SU with rfl | ⟨p, hpU, hv_p⟩
      · exact (hv0 rfl).elim
      · have hp_atom : IsAtom (φ p) := coordPointSubmodule_isAtom hG hht hH o p
        have heq : φ r = φ p :=
          (eq_span_singleton_of_isAtom hr_atom hv_r hv0).trans
            (eq_span_singleton_of_isAtom hp_atom hv_p hv0).symm
        have hrp : r = p := coordPointSubmodule_injective hG hht hH o heq
        exact hrp ▸ hpU
    · intro hrU
      exact le_iSup₂ (f := fun p (_ : p ∈ U) ↦ φ p) r hrU
  exact
    { toFun := Φ
      invFun := Ψ
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        intro U V
        constructor
        · intro h
          have h' : Ψ (Φ U) ≤ Ψ (Φ V) := hΨ_mono h
          rwa [hleft U, hleft V] at h'
        · intro h
          exact hΦ_mono h }

end Coordinatization

private lemma length_fin_fun_divisionRing (D : Type u) [DivisionRing D] (k : ℕ) :
    Module.length D (Fin k → D) = k := by
  have hsimple : IsSimpleModule D D := by
    rw [isSimpleModule_iff]
    refine ⟨fun I ↦ ?_⟩
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · refine Or.inr ?_
      obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      have h1 : (1 : D) ∈ I := by
        have : x⁻¹ • x = (1 : D) := inv_mul_cancel₀ hx0
        exact this ▸ I.smul_mem x⁻¹ hxI
      exact eq_top_iff.mpr fun y _ ↦ by
        simpa only [smul_eq_mul, mul_one] using I.smul_mem y h1
  rw [Module.length_pi, Module.length_eq_one_iff.mpr hsimple, mul_one, ENat.card_eq_coe_natCard,
    Nat.card_fin]

/-- **Veblen–Young Coordinatization Theorem**: every finite-dimensional irreducible projective
geometry `G` on `P : Type u` of lattice rank `m = Order.rank (⊤ : Subspace G) > 3` has its
subspace lattice order-isomorphic to the submodule lattice `Submodule D (Fin m → D)` over a
division ring `D : Type u`, which is finite whenever `P` is finite. -/
theorem veblenYoung_divisionRing_coordinatization
    {P : Type u} (G : _root_.Order.ProjectiveGeometry P)
    [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]
    (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G)) :
    ∃ (D : Type u) (_ : DivisionRing D) (m : ℕ),
      3 < m ∧ m = PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G) ∧
      (Finite P → Finite D) ∧
      Nonempty (_root_.Order.ProjectiveGeometry.Subspace G ≃o Submodule D (Fin m → D)) := by
  obtain ⟨p₀⟩ := (G.isIrreducible_iff.mp hG).1
  obtain ⟨H, hH, hp₀⟩ := exists_coatom_notMem (G := G) p₀
  let o : AffinePoint G H := ⟨p₀, hp₀⟩
  let D : Type u := TraceEndomorphism hG hht hH
  let T : Type u := AffineTranslation hG hht hH
  let e₁ : Sub G ≃o Submodule D (D × T) := subspaceOrderIsoSubmoduleProd hG hht hH o
  have hdim_eq₁ : _root_.Order.krullDim (Sub G) = _root_.Order.krullDim (Submodule D (D × T)) :=
    _root_.Order.krullDim_eq_of_orderIso e₁
  have hfinDim : FiniteDimensionalOrder (Submodule D (D × T)) := by
    rw [_root_.Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top, ← hdim_eq₁,
      ← _root_.Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top]
    infer_instance
  have hfinLen : IsFiniteLength D (D × T) :=
    (Module.finiteDimensionalOrder_submodule_iff (R := D) (M := D × T)).mp hfinDim
  have hnoeth : IsNoetherian D (D × T) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinLen).1
  have hfinMod : Module.Finite D (D × T) := Module.finite_def.mpr (IsNoetherian.noetherian ⊤)
  let k : ℕ := Module.finrank D (D × T)
  let b : Module.Basis (Fin k) D (D × T) := Module.finBasis D (D × T)
  let e₂ : Submodule D (D × T) ≃o Submodule D (Fin k → D) :=
    Submodule.orderIsoMapComap b.equivFun
  let e : Sub G ≃o Submodule D (Fin k → D) := e₁.trans e₂
  have hkm : k = PaperLib.Order.rank (⊤ : Sub G) := by
    have h1 : (PaperLib.Order.rank (⊤ : Sub G) : WithBot ℕ∞) = _root_.Order.krullDim (Sub G) :=
      _root_.Order.ProjectiveGeometry.Subspace.coe_rank_top G
    have h2 : _root_.Order.krullDim (Sub G) = _root_.Order.krullDim (Submodule D (Fin k → D)) :=
      _root_.Order.krullDim_eq_of_orderIso e
    have h3 : (Module.length D (Fin k → D) : WithBot ℕ∞) =
        _root_.Order.krullDim (Submodule D (Fin k → D)) :=
      Module.coe_length D (Fin k → D)
    have h4 : Module.length D (Fin k → D) = k := length_fin_fun_divisionRing D k
    have hcast : (PaperLib.Order.rank (⊤ : Sub G) : WithBot ℕ∞) = ((k : ℕ∞) : WithBot ℕ∞) := by
      rw [h1, h2, ← h3, h4]
    exact (Nat.cast_injective (WithBot.coe_injective hcast)).symm
  refine ⟨D, inferInstance, PaperLib.Order.rank (⊤ : Sub G), hht, rfl, ?_, ?_⟩
  · intro _
    exact TraceEndomorphism.finite_of_finite_point hG hht hH
  · exact ⟨hkm ▸ e⟩

end PaperLib.Order.ProjectiveGeometry
