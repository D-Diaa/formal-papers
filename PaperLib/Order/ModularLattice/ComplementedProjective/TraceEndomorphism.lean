module

public import PaperLib.Order.ModularLattice.ComplementedProjective.AffineTranslations
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Finite.Defs

import PaperLib.Order.ModularLattice.ComplementedProjective.AffineHomotheties
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Grade

/-!
# Trace-Preserving Endomorphisms and the Coordinate Division Ring

This module constructs the coordinate division ring `TraceEndomorphism hG hht hH` of a
finite-dimensional irreducible projective geometry `Order.ProjectiveGeometry P` of lattice rank
strictly greater than `3` as the ring of trace-preserving endomorphisms of the additive translation
group `AffineTranslation hG hht hH` of an affine chart outside a hyperplane (coatom) `H`, and
equips `AffineTranslation hG hht hH` with its canonical left vector space structure over this
division ring, following Artin and Faure–Frölicher.

## Main definitions

- `PaperLib.Order.ProjectiveGeometry.AffineTranslation`: the additive abelian group of translations
  of the affine chart outside a hyperplane `H`, with point-to-point vector map
  `AffineTranslation.vecOfPoints` and direction map `AffineTranslation.dir`.
- `PaperLib.Order.ProjectiveGeometry.TraceEndomorphism`: trace-preserving additive endomorphisms of
  `AffineTranslation hG hht hH`, equipped with `Ring`, `Nontrivial`, and `DivisionRing` instances
  and acting on `AffineTranslation hG hht hH` via a `Module` instance.
- `PaperLib.Order.ProjectiveGeometry.TraceEndomorphism.conjEnd`: the trace-preserving endomorphism
  induced by conjugation by an affine dilatation.

## Main results

- **Conjugation**: `TraceEndomorphism.conjEnd_one`, `TraceEndomorphism.conjEnd_mul`, and
  `TraceEndomorphism.conjEnd_apply_origin`.
- **One-vector rigidity**: `TraceEndomorphism.eq_zero_of_apply_eq_zero` and
  `TraceEndomorphism.eq_of_apply_eq`.
- **Division ring and direction transitivity**: `TraceEndomorphism.exists_homothety_conjEnd_eq`,
  `TraceEndomorphism.instDivisionRing`, `TraceEndomorphism.exists_smul_eq_of_dir_eq`, and
  `TraceEndomorphism.finite_of_finite_point`.

## References

- Emil Artin, *Geometric Algebra*, Interscience (1957), Ch. II, §5.
- Claude-Alain Faure and Alfred Frölicher, *Modern Projective Geometry*, Kluwer (2000), Ch. 10.
- Garrett Birkhoff, *Lattice Theory*, 3rd ed., AMS (1967), Ch. IV & VIII.
-/

public section

universe u

namespace PaperLib.Order.ProjectiveGeometry

private abbrev Sub {P : Type u} (G : _root_.Order.ProjectiveGeometry P) :=
  _root_.Order.ProjectiveGeometry.Subspace G

section PrivateHelpers

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

private lemma exists_affinePoint {H : Sub G} (hH : IsCoatom H) :
    Nonempty (AffinePoint G H) := by
  have hlt : PaperLib.Order.rank H < PaperLib.Order.rank (⊤ : Sub G) := by
    have := rank_coatom_add_one hH
    omega
  obtain ⟨p, -, hp⟩ := exists_mem_notMem_of_rank_lt hlt
  exact ⟨⟨p, hp⟩⟩

private lemma exists_mem_hyperplane (hht : 3 < PaperLib.Order.rank (⊤ : Sub G))
    {H : Sub G} (hH : IsCoatom H) : ∃ c : P, c ∈ H := by
  have hlt : PaperLib.Order.rank (⊥ : Sub G) < PaperLib.Order.rank H := by
    have := rank_coatom_add_one hH
    rw [PaperLib.Order.rank_bot]
    omega
  obtain ⟨c, hcH, -⟩ := exists_mem_notMem_of_rank_lt hlt
  exact ⟨c, hcH⟩

private lemma affineDir_eq_of_mem_line {H : Sub G} (hH : IsCoatom H)
    {a b : AffinePoint G H} (hab : a ≠ b) {c : P} (hc : c ∈ H) (hb : b.1 ∈ G.line a.1 c) :
    affineDir hH hab = c := by
  have hac : a.1 ≠ c := fun h ↦ a.2 (h ▸ hc)
  have hline : G.line a.1 b.1 = G.line a.1 c :=
    G.line_eq_of_mem hac hb (fun h ↦ hab (Subtype.ext h.symm))
  exact (eq_affineDir_of_mem hH hab hc (hline ▸ G.mem_line_right a.1 c)).symm

private lemma affineDir_congr {H : Sub G} (hH : IsCoatom H)
    {a₁ b₁ a₂ b₂ : AffinePoint G H} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    affineDir hH h₁ = affineDir hH h₂ := by
  subst ha hb
  rfl

end PrivateHelpers

/-! ### 1. The Additive Translation Group -/

/-- The additive group of affine translations of the affine chart outside a hyperplane `H` in a
finite-dimensional irreducible projective geometry of rank strictly greater than `3`. -/
@[ext]
structure AffineTranslation {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
    [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]
    (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H) where
  /-- The underlying affine dilatation. -/
  val : AffineDilatation hH
  /-- Proof that the underlying dilatation is a translation. -/
  isTranslation : val.IsTranslation

namespace AffineTranslation

section GroupAPI

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]
variable {hG : G.IsIrreducible}
variable {hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G)}
variable {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}

/-- Zero translation (the identity dilatation). -/
instance instZero : Zero (AffineTranslation hG hht hH) :=
  ⟨⟨1, AffineDilatation.isTranslation_one⟩⟩

/-- Addition of translations (composition of dilatations). -/
instance instAdd : Add (AffineTranslation hG hht hH) :=
  ⟨fun σ τ ↦ ⟨σ.val * τ.val, σ.isTranslation.mul hG (by omega) τ.isTranslation⟩⟩

/-- Negation of a translation (inverse dilatation). -/
instance instNeg : Neg (AffineTranslation hG hht hH) :=
  ⟨fun τ ↦ ⟨τ.val⁻¹, τ.isTranslation.inv⟩⟩

/-- Subtraction of translations. -/
instance instSub : Sub (AffineTranslation hG hht hH) :=
  ⟨fun σ τ ↦ ⟨σ.val * τ.val⁻¹, σ.isTranslation.mul hG (by omega) τ.isTranslation.inv⟩⟩

/-- Additive abelian group structure on `AffineTranslation hG hht hH`, with addition given by
composition of translations. -/
instance instAddCommGroup : AddCommGroup (AffineTranslation hG hht hH) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc σ τ ρ := AffineTranslation.ext (mul_assoc σ.val τ.val ρ.val)
  zero_add τ := AffineTranslation.ext (one_mul τ.val)
  add_zero τ := AffineTranslation.ext (mul_one τ.val)
  add_comm σ τ := AffineTranslation.ext (translation_comm hG hht hH σ.isTranslation τ.isTranslation)
  neg_add_cancel τ := AffineTranslation.ext (inv_mul_cancel τ.val)
  sub_eq_add_neg _ _ := rfl

/-- The underlying dilatation of the zero translation is `1`. -/
@[simp]
theorem zero_val : (0 : AffineTranslation hG hht hH).val = 1 :=
  rfl

/-- The underlying dilatation of a sum of translations is the product of their dilatations. -/
@[simp]
theorem add_val (σ τ : AffineTranslation hG hht hH) : (σ + τ).val = σ.val * τ.val :=
  rfl

/-- The underlying dilatation of the negation of a translation is its inverse dilatation. -/
@[simp]
theorem neg_val (τ : AffineTranslation hG hht hH) : (-τ).val = τ.val⁻¹ :=
  rfl

/-- The underlying dilatation of a difference of translations is `σ.val * τ.val⁻¹`. -/
@[simp]
theorem sub_val (σ τ : AffineTranslation hG hht hH) : (σ - τ).val = σ.val * τ.val⁻¹ :=
  rfl

/-- A nonzero additive translation has non-identity underlying dilatation. -/
theorem val_ne_one {τ : AffineTranslation hG hht hH} (hτ : τ ≠ 0) : τ.val ≠ 1 :=
  fun h ↦ hτ (AffineTranslation.ext h)

/-- A nonzero additive translation moves every affine point. -/
theorem ne_of_ne_zero {τ : AffineTranslation hG hht hH} (hτ : τ ≠ 0) (x : AffinePoint G H) :
    τ.val x ≠ x :=
  τ.isTranslation.ne_of_ne_one (val_ne_one hτ) x

/-- One-point rigidity: two additive translations agreeing at one affine point coincide. -/
theorem eq_of_apply_eq {σ τ : AffineTranslation hG hht hH} {a : AffinePoint G H}
    (ha : σ.val a = τ.val a) : σ = τ :=
  AffineTranslation.ext (σ.isTranslation.eq_of_apply_eq hG (by omega) τ.isTranslation ha)

end GroupAPI

section VecOfPoints

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

/-- The unique additive translation mapping `a` to `b`. -/
noncomputable def vecOfPoints (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a b : AffinePoint G H) : AffineTranslation hG hht hH :=
  ⟨translationOfPoints hG hht hH a b, translationOfPoints_isTranslation hG hht hH a b⟩

/-- `vecOfPoints` maps `a` to `b`. -/
@[simp]
theorem vecOfPoints_apply (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a b : AffinePoint G H) :
    (vecOfPoints hG hht hH a b).val a = b :=
  translationOfPoints_apply hG hht hH a b

/-- Any additive translation sending `a` to `b` equals `vecOfPoints hG hht hH a b`. -/
theorem eq_vecOfPoints {hG : G.IsIrreducible}
    {hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G)}
    {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}
    {τ : AffineTranslation hG hht hH} {a b : AffinePoint G H} (hab : τ.val a = b) :
    τ = vecOfPoints hG hht hH a b :=
  AffineTranslation.ext (eq_translationOfPoints hG hht hH τ.isTranslation hab)

/-- The translation from `a` to `a` is `0`. -/
@[simp]
theorem vecOfPoints_self (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a : AffinePoint G H) :
    vecOfPoints hG hht hH a a = 0 :=
  AffineTranslation.ext (translationOfPoints_self hG hht hH a)

/-- Negating the translation from `a` to `b` yields the translation from `b` to `a`. -/
theorem vecOfPoints_neg (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a b : AffinePoint G H) :
    -vecOfPoints hG hht hH a b = vecOfPoints hG hht hH b a :=
  AffineTranslation.ext (translationOfPoints_inv hG hht hH a b)

/-- Chasles relation for additive point-to-point translations. -/
theorem vecOfPoints_add (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (a b c : AffinePoint G H) :
    vecOfPoints hG hht hH a b + vecOfPoints hG hht hH b c = vecOfPoints hG hht hH a c := by
  rw [add_comm]
  exact AffineTranslation.ext (translationOfPoints_mul hG hht hH a b c)

/-- Difference of position vectors from an origin `o` recovers the point-to-point translation. -/
theorem vecOfPoints_sub (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    (o a b : AffinePoint G H) :
    vecOfPoints hG hht hH o b - vecOfPoints hG hht hH o a = vecOfPoints hG hht hH a b := by
  rw [sub_eq_add_neg, vecOfPoints_neg, add_comm]
  exact vecOfPoints_add hG hht hH a o b

end VecOfPoints

section Direction

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]
variable {hG : G.IsIrreducible}
variable {hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G)}
variable {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}

/-- The constant direction point on the hyperplane `H` of a nonzero additive translation. -/
noncomputable def dir {τ : AffineTranslation hG hht hH} (hτ : τ ≠ 0) : P :=
  translationDir hG (by omega) hH τ.isTranslation (val_ne_one hτ)

/-- The direction of a nonzero translation equals the affine direction from any `x` to `τ x`. -/
theorem dir_eq_affineDir {τ : AffineTranslation hG hht hH} (hτ : τ ≠ 0) (x : AffinePoint G H) :
    τ.dir hτ = affineDir hH (τ.ne_of_ne_zero hτ x).symm :=
  translationDir_eq_affineDir hG (by omega) hH τ.isTranslation (val_ne_one hτ) x

/-- The direction of a nonzero translation lies on the hyperplane `H`. -/
theorem dir_mem_hyperplane {τ : AffineTranslation hG hht hH} (hτ : τ ≠ 0) : τ.dir hτ ∈ H :=
  translationDir_mem_hyperplane hG (by omega) hH τ.isTranslation (val_ne_one hτ)

/-- Every affine point `x` is mapped by `τ` onto the projective line through `x` and `τ.dir`. -/
theorem apply_mem_line {τ : AffineTranslation hG hht hH} (hτ : τ ≠ 0) (x : AffinePoint G H) :
    (τ.val x).1 ∈ G.line x.1 (τ.dir hτ) :=
  translation_apply_mem_line hG (by omega) hH τ.isTranslation (val_ne_one hτ) x

/-- Negating a nonzero translation preserves its direction. -/
theorem dir_neg {τ : AffineTranslation hG hht hH} (hτ : τ ≠ 0) :
    (-τ).dir (neg_ne_zero.mpr hτ) = τ.dir hτ :=
  translationDir_inv hG (by omega) hH τ.isTranslation (val_ne_one hτ)

/-- Every direction point `c ∈ H` is realized by a nonzero additive translation. -/
theorem exists_with_dir (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H)
    {c : P} (hc : c ∈ H) :
    ∃ (τ : AffineTranslation hG hht hH) (hτ : τ ≠ 0), τ.dir hτ = c := by
  obtain ⟨δ, hδ, hδ1, hdir⟩ := exists_translation_with_dir hG hht hH hc
  let τ : AffineTranslation hG hht hH := ⟨δ, hδ⟩
  have hτ : τ ≠ 0 := fun h ↦ hδ1 (congrArg AffineTranslation.val h)
  exact ⟨τ, hτ, hdir⟩

/-- There exists at least one nonzero additive translation. -/
theorem exists_ne_zero (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H) :
    ∃ τ : AffineTranslation hG hht hH, τ ≠ 0 := by
  obtain ⟨c, hcH⟩ := exists_mem_hyperplane hht hH
  obtain ⟨τ, hτ, -⟩ := exists_with_dir hG hht hH hcH
  exact ⟨τ, hτ⟩

private lemma dir_congr {σ τ : AffineTranslation hG hht hH} (h : σ = τ)
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) : σ.dir hσ = τ.dir hτ := by
  subst h
  rfl

end Direction

end AffineTranslation

/-! ### 2. Trace-Preserving Endomorphisms -/

/-- A trace-preserving additive endomorphism of the translation group `AffineTranslation hG hht hH`:
every translation `τ` is mapped to a translation preserving the projective line through `x` and
`τ x` for all affine points `x`. -/
@[ext]
structure TraceEndomorphism {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
    [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]
    (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H) where
  /-- The underlying additive endomorphism of the translation group. -/
  toAddMonoidHom : AffineTranslation hG hht hH →+ AffineTranslation hG hht hH
  /-- Trace preservation: for every translation `τ` and affine point `x`, `(α τ)(x) ∈ line x (τ x)`.
  -/
  map_mem_line : ∀ (τ : AffineTranslation hG hht hH) (x : AffinePoint G H),
    ((toAddMonoidHom τ).val x).1 ∈ G.line x.1 (τ.val x).1

namespace TraceEndomorphism

section RingAndModule

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]
variable {hG : G.IsIrreducible}
variable {hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G)}
variable {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}

private lemma dir_of_apply_ne_zero (α : TraceEndomorphism hG hht hH)
    {τ : AffineTranslation hG hht hH} (hατ : α.toAddMonoidHom τ ≠ 0) (hτ : τ ≠ 0) :
    (α.toAddMonoidHom τ).dir hατ = τ.dir hτ := by
  obtain ⟨x⟩ := exists_affinePoint hH
  rw [AffineTranslation.dir_eq_affineDir hατ x, AffineTranslation.dir_eq_affineDir hτ x]
  exact affineDir_eq_of_collinear hH (τ.ne_of_ne_zero hτ x).symm
    ((α.toAddMonoidHom τ).ne_of_ne_zero hατ x).symm (α.map_mem_line τ x)

/-- Zero trace-preserving endomorphism. -/
instance instZero : Zero (TraceEndomorphism hG hht hH) :=
  ⟨{ toAddMonoidHom := 0
     map_mem_line := fun τ x ↦ G.mem_line_left x.1 (τ.val x).1 }⟩

/-- Identity trace-preserving endomorphism. -/
instance instOne : One (TraceEndomorphism hG hht hH) :=
  ⟨{ toAddMonoidHom := AddMonoidHom.id _
     map_mem_line := fun τ x ↦ G.mem_line_right x.1 (τ.val x).1 }⟩

/-- Pointwise addition of trace-preserving endomorphisms. -/
instance instAdd : Add (TraceEndomorphism hG hht hH) :=
  ⟨fun α β ↦
    { toAddMonoidHom := α.toAddMonoidHom + β.toAddMonoidHom
      map_mem_line := fun τ x ↦ by
        by_cases hτ : τ = 0
        · subst hτ
          have h0 : (α.toAddMonoidHom + β.toAddMonoidHom) 0 = 0 := map_zero _
          rw [h0]
          exact G.mem_line_left x.1 _
        · have hne : x ≠ τ.val x := (τ.ne_of_ne_zero hτ x).symm
          exact translation_mem_line_of_apply_mem_line hne
            (α.map_mem_line τ x) ((β.toAddMonoidHom τ).val x) (β.map_mem_line τ x) }⟩

/-- Pointwise negation of a trace-preserving endomorphism. -/
instance instNeg : Neg (TraceEndomorphism hG hht hH) :=
  ⟨fun α ↦
    { toAddMonoidHom := -α.toAddMonoidHom
      map_mem_line := fun τ x ↦ by
        by_cases hατ : α.toAddMonoidHom τ = 0
        · have h0 : (-α.toAddMonoidHom) τ = 0 := by
            change -(α.toAddMonoidHom τ) = 0
            rw [hατ, neg_zero]
          rw [h0]
          exact G.mem_line_left x.1 (τ.val x).1
        · have hτ : τ ≠ 0 := fun h ↦ hατ (by rw [h, map_zero])
          have hdir_eq : (α.toAddMonoidHom τ).dir hατ = τ.dir hτ := by
            rw [AffineTranslation.dir_eq_affineDir hατ x, AffineTranslation.dir_eq_affineDir hτ x]
            exact affineDir_eq_of_collinear hH (τ.ne_of_ne_zero hτ x).symm
              ((α.toAddMonoidHom τ).ne_of_ne_zero hατ x).symm (α.map_mem_line τ x)
          have hdir : (-(α.toAddMonoidHom τ)).dir (neg_ne_zero.mpr hατ) = τ.dir hτ :=
            (AffineTranslation.dir_neg hατ).trans hdir_eq
          have hmem := (-(α.toAddMonoidHom τ)).apply_mem_line (neg_ne_zero.mpr hατ) x
          rw [hdir, AffineTranslation.dir_eq_affineDir hτ x,
            line_eq_line_affineDir hH (τ.ne_of_ne_zero hτ x).symm] at hmem
          exact hmem }⟩

/-- Composition multiplication of trace-preserving endomorphisms. -/
instance instMul : Mul (TraceEndomorphism hG hht hH) :=
  ⟨fun α β ↦
    { toAddMonoidHom := α.toAddMonoidHom.comp β.toAddMonoidHom
      map_mem_line := fun τ x ↦ by
        by_cases hβτ : β.toAddMonoidHom τ = 0
        · have h0 : α.toAddMonoidHom (β.toAddMonoidHom τ) = 0 := by rw [hβτ, map_zero]
          change ((α.toAddMonoidHom (β.toAddMonoidHom τ)).val x).1 ∈ G.line x.1 (τ.val x).1
          rw [h0]
          exact G.mem_line_left x.1 (τ.val x).1
        · have hτ : τ ≠ 0 := fun h ↦ hβτ (by rw [h, map_zero])
          have hne_τ : x.1 ≠ (τ.val x).1 := fun h ↦ τ.ne_of_ne_zero hτ x (Subtype.ext h.symm)
          have hne_β : ((β.toAddMonoidHom τ).val x).1 ≠ x.1 :=
            fun h ↦ (β.toAddMonoidHom τ).ne_of_ne_zero hβτ x (Subtype.ext h)
          have hline : G.line x.1 ((β.toAddMonoidHom τ).val x).1 = G.line x.1 (τ.val x).1 :=
            G.line_eq_of_mem hne_τ (β.map_mem_line τ x) hne_β
          exact hline ▸ α.map_mem_line (β.toAddMonoidHom τ) x }⟩

/-- Associative unital ring structure on `TraceEndomorphism hG hht hH`. -/
instance instRing : Ring (TraceEndomorphism hG hht hH) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := TraceEndomorphism.ext (add_assoc _ _ _)
  zero_add _ := TraceEndomorphism.ext (zero_add _)
  add_zero _ := TraceEndomorphism.ext (add_zero _)
  add_comm _ _ := TraceEndomorphism.ext (add_comm _ _)
  neg_add_cancel _ := TraceEndomorphism.ext (neg_add_cancel _)
  left_distrib α _ _ :=
    TraceEndomorphism.ext (AddMonoidHom.ext fun _ ↦ map_add α.toAddMonoidHom _ _)
  right_distrib _ _ _ := TraceEndomorphism.ext (AddMonoidHom.ext fun _ ↦ rfl)
  zero_mul _ := TraceEndomorphism.ext (AddMonoidHom.ext fun _ ↦ rfl)
  mul_zero α := TraceEndomorphism.ext (AddMonoidHom.ext fun _ ↦ map_zero α.toAddMonoidHom)
  mul_assoc _ _ _ := TraceEndomorphism.ext (AddMonoidHom.ext fun _ ↦ rfl)
  one_mul _ := TraceEndomorphism.ext (AddMonoidHom.ext fun _ ↦ rfl)
  mul_one _ := TraceEndomorphism.ext (AddMonoidHom.ext fun _ ↦ rfl)

/-- The ring of trace-preserving endomorphisms is nontrivial. -/
instance instNontrivial : Nontrivial (TraceEndomorphism hG hht hH) where
  exists_pair_ne := by
    obtain ⟨τ₀, hτ₀⟩ := AffineTranslation.exists_ne_zero hG hht hH
    refine ⟨1, 0, fun h ↦ hτ₀ ?_⟩
    have hval := congrArg (fun α : TraceEndomorphism hG hht hH ↦ α.toAddMonoidHom τ₀) h
    exact hval

/-- Canonical left module structure of `AffineTranslation hG hht hH` over
`TraceEndomorphism hG hht hH` given by evaluation. -/
instance instModule :
    Module (TraceEndomorphism hG hht hH) (AffineTranslation hG hht hH) where
  smul α τ := α.toAddMonoidHom τ
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero α := map_zero α.toAddMonoidHom
  smul_add α σ τ := map_add α.toAddMonoidHom σ τ
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

/-- Scalar multiplication by a trace-preserving endomorphism is evaluation. -/
theorem smul_apply (α : TraceEndomorphism hG hht hH) (τ : AffineTranslation hG hht hH) :
    α • τ = α.toAddMonoidHom τ :=
  rfl

/-- Scalar multiplication preserves traces on affine points. -/
theorem smul_apply_mem_line (α : TraceEndomorphism hG hht hH) (τ : AffineTranslation hG hht hH)
    (x : AffinePoint G H) :
    ((α • τ).val x).1 ∈ G.line x.1 (τ.val x).1 :=
  α.map_mem_line τ x

end RingAndModule

/-! ### 3. Conjugation by Affine Dilatations -/

section Conjugation

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]

/-- Conjugation by an affine dilatation defines a trace-preserving endomorphism of the
translation group. -/
def conjEnd (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}
    (δ : AffineDilatation hH) : TraceEndomorphism hG hht hH where
  toAddMonoidHom :=
    { toFun := fun τ ↦ ⟨δ * τ.val * δ⁻¹, τ.isTranslation.conj δ⟩
      map_zero' := AffineTranslation.ext (by simp)
      map_add' := fun σ τ ↦ AffineTranslation.ext (by
        change δ * (σ.val * τ.val) * δ⁻¹ = (δ * σ.val * δ⁻¹) * (δ * τ.val * δ⁻¹)
        simp only [mul_assoc, inv_mul_cancel_left]) }
  map_mem_line := fun τ x ↦ by
    by_cases hτ : τ = 0
    · subst hτ
      have h1 : δ * (0 : AffineTranslation hG hht hH).val * δ⁻¹ = 1 := by simp
      change ((δ * (0 : AffineTranslation hG hht hH).val * δ⁻¹) x).1 ∈ G.line x.1 _
      rw [h1]
      exact G.mem_line_left x.1 _
    · let y : AffinePoint G H := δ⁻¹ x
      have hyne : y ≠ τ.val y := (τ.ne_of_ne_zero hτ y).symm
      have hδy : δ y = x := AffineDilatation.apply_inv_apply δ x
      have hne_conj : x ≠ (δ * τ.val * δ⁻¹) x := by
        change x ≠ δ (τ.val y)
        rw [← hδy]
        exact (EquivLike.injective δ).ne hyne
      have hdir_conj : affineDir hH hne_conj = affineDir hH (τ.ne_of_ne_zero hτ x).symm := by
        have h1 : affineDir hH hne_conj = affineDir hH ((EquivLike.injective δ).ne hyne) :=
          affineDir_congr hH hδy.symm rfl hne_conj _
        have h2 : affineDir hH ((EquivLike.injective δ).ne hyne) = affineDir hH hyne :=
          δ.map_dir hyne
        have h3 : affineDir hH hyne = affineDir hH (τ.ne_of_ne_zero hτ x).symm := by
          rw [← AffineTranslation.dir_eq_affineDir hτ y, ← AffineTranslation.dir_eq_affineDir hτ x]
        exact h1.trans (h2.trans h3)
      exact (collinear_iff_affineDir_eq hH (τ.ne_of_ne_zero hτ x).symm hne_conj).mpr hdir_conj

/-- Evaluation of `conjEnd` on a translation. -/
@[simp]
theorem conjEnd_smul_val {hG : G.IsIrreducible}
    {hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G)}
    {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}
    (δ : AffineDilatation hH) (τ : AffineTranslation hG hht hH) :
    (conjEnd hG hht δ • τ).val = δ * τ.val * δ⁻¹ := by
  rw [smul_apply]
  rfl

/-- Conjugation by the identity dilatation is `1`. -/
@[simp]
theorem conjEnd_one (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H) :
    conjEnd hG hht (1 : AffineDilatation hH) = 1 :=
  TraceEndomorphism.ext (AddMonoidHom.ext fun τ ↦ AffineTranslation.ext (by
    change 1 * τ.val * 1⁻¹ = τ.val
    simp))

/-- Conjugation is multiplicative in the dilatation. -/
theorem conjEnd_mul (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}
    (δ₁ δ₂ : AffineDilatation hH) :
    conjEnd hG hht (δ₁ * δ₂) = conjEnd hG hht δ₁ * conjEnd hG hht δ₂ :=
  TraceEndomorphism.ext (AddMonoidHom.ext fun τ ↦ AffineTranslation.ext (by
    change (δ₁ * δ₂) * τ.val * (δ₁ * δ₂)⁻¹ = δ₁ * (δ₂ * τ.val * δ₂⁻¹) * δ₁⁻¹
    simp only [mul_inv_rev, mul_assoc]))

/-- When `δ` fixes an origin `o`, evaluating `(conjEnd δ • τ)` at `o` yields `δ (τ o)`. -/
theorem conjEnd_apply_origin {hG : G.IsIrreducible}
    {hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G)}
    {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}
    {δ : AffineDilatation hH} {o : AffinePoint G H} (ho : δ o = o)
    (τ : AffineTranslation hG hht hH) :
    (conjEnd hG hht δ • τ).val o = δ (τ.val o) := by
  have hinv : δ⁻¹ o = o := by
    apply EquivLike.injective δ
    simpa only [AffineDilatation.apply_inv_apply] using ho.symm
  change δ (τ.val (δ⁻¹ o)) = δ (τ.val o)
  rw [hinv]

end Conjugation

/-! ### 4. Rigidity, Division Ring Structure, and Direction Transitivity -/

section DivisionRingAndTransitivity

variable {P : Type u} {G : _root_.Order.ProjectiveGeometry P}
variable [FiniteDimensionalOrder (_root_.Order.ProjectiveGeometry.Subspace G)]
variable {hG : G.IsIrreducible}
variable {hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G)}
variable {H : _root_.Order.ProjectiveGeometry.Subspace G} {hH : IsCoatom H}

private lemma apply_eq_zero_of_dir_ne {α : TraceEndomorphism hG hht hH}
    {τ₀ τ : AffineTranslation hG hht hH} (hτ₀ : τ₀ ≠ 0) (hτ : τ ≠ 0)
    (h0 : α • τ₀ = 0) (hdir : τ.dir hτ ≠ τ₀.dir hτ₀) : α • τ = 0 := by
  by_contra hατ
  have hsum_eq : α • (τ + τ₀) = α • τ := by
    rw [smul_add, h0, add_zero]
  have hαsum : α • (τ + τ₀) ≠ 0 := by rwa [hsum_eq]
  have hsum : τ + τ₀ ≠ 0 := fun h ↦ hαsum (by rw [h, smul_zero])
  have hdir_sum : (τ + τ₀).dir hsum = τ.dir hτ := by
    have h1 := dir_of_apply_ne_zero α hαsum hsum
    have h2 := dir_of_apply_ne_zero α hατ hτ
    have h3 := AffineTranslation.dir_congr hsum_eq hαsum hατ
    exact h1.symm.trans (h3.trans h2)
  obtain ⟨o⟩ := exists_affinePoint hH
  let c : P := τ.dir hτ
  have hcH : c ∈ H := τ.dir_mem_hyperplane hτ
  have h1 : ((τ + τ₀).val o).1 ∈ G.line o.1 c := by
    have hmem := (τ + τ₀).apply_mem_line hsum o
    rwa [hdir_sum] at hmem
  have h2 : ((-τ).val ((τ + τ₀).val o)).1 ∈ G.line ((τ + τ₀).val o).1 c := by
    have hmem := (-τ).apply_mem_line (neg_ne_zero.mpr hτ) ((τ + τ₀).val o)
    rwa [AffineTranslation.dir_neg hτ] at hmem
  have hoc : o.1 ≠ c := fun h ↦ o.2 (h ▸ hcH)
  have hpc : ((τ + τ₀).val o).1 ≠ c := fun h ↦ ((τ + τ₀).val o).2 (h ▸ hcH)
  have hline : G.line ((τ + τ₀).val o).1 c = G.line o.1 c :=
    G.line_eq_of_mem_of_ne hoc h1 (G.mem_line_right o.1 c) hpc
  have hsimp : (-τ).val ((τ + τ₀).val o) = τ₀.val o := by
    simp only [AffineTranslation.neg_val, AffineTranslation.add_val,
      AffineDilatation.mul_apply, AffineDilatation.inv_apply_apply]
  have hτ₀_mem : (τ₀.val o).1 ∈ G.line o.1 c := hsimp ▸ hline ▸ h2
  have hdir_τ₀ : affineDir hH (τ₀.ne_of_ne_zero hτ₀ o).symm = c :=
    affineDir_eq_of_mem_line hH (τ₀.ne_of_ne_zero hτ₀ o).symm hcH hτ₀_mem
  rw [← AffineTranslation.dir_eq_affineDir hτ₀ o] at hdir_τ₀
  exact hdir hdir_τ₀.symm

/-- **One-vector rigidity**: a trace-preserving endomorphism vanishing on a single nonzero
translation is zero. -/
theorem eq_zero_of_apply_eq_zero {α : TraceEndomorphism hG hht hH}
    {τ₀ : AffineTranslation hG hht hH} (hτ₀ : τ₀ ≠ 0) (h : α • τ₀ = 0) : α = 0 := by
  refine TraceEndomorphism.ext (AddMonoidHom.ext fun τ ↦ ?_)
  change α • τ = 0
  by_cases hτ : τ = 0
  · rw [hτ, smul_zero]
  by_cases hdir : τ.dir hτ ≠ τ₀.dir hτ₀
  · exact apply_eq_zero_of_dir_ne hτ₀ hτ h hdir
  · push Not at hdir
    let c₀ : P := τ₀.dir hτ₀
    have hlt : PaperLib.Order.rank (_root_.Order.ProjectiveGeometry.Subspace.atomOfPoint
        (G := G) c₀) < PaperLib.Order.rank H := by
      have hHrk := rank_coatom_add_one hH
      rw [rank_atomOfPoint]
      omega
    obtain ⟨d, hdH, hdc⟩ := exists_mem_notMem_of_rank_lt hlt
    have hdc_ne : d ≠ c₀ := fun heq ↦
      hdc ((_root_.Order.ProjectiveGeometry.Subspace.mem_atomOfPoint c₀ d).mpr heq)
    obtain ⟨σ, hσ, hσdir⟩ := AffineTranslation.exists_with_dir hG hht hH hdH
    have hασ : α • σ = 0 :=
      apply_eq_zero_of_dir_ne hτ₀ hσ h (hσdir.symm ▸ hdc_ne)
    have hτ_ne_σ : τ.dir hτ ≠ σ.dir hσ := by
      rw [hdir, hσdir]
      exact hdc_ne.symm
    exact apply_eq_zero_of_dir_ne hσ hτ hασ hτ_ne_σ

/-- Two trace-preserving endomorphisms agreeing on a single nonzero translation coincide. -/
theorem eq_of_apply_eq {α β : TraceEndomorphism hG hht hH}
    {τ₀ : AffineTranslation hG hht hH} (hτ₀ : τ₀ ≠ 0) (h : α • τ₀ = β • τ₀) : α = β := by
  have hsub : (α - β) • τ₀ = 0 := by
    rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_apply_eq_zero hτ₀ hsub)

/-- Scaling a nonzero translation by a nonzero trace-preserving endomorphism is nonzero. -/
theorem smul_ne_zero {α : TraceEndomorphism hG hht hH}
    {τ : AffineTranslation hG hht hH} (hα : α ≠ 0) (hτ : τ ≠ 0) : α • τ ≠ 0 :=
  fun h ↦ hα (eq_zero_of_apply_eq_zero hτ h)

/-- Scaling a nonzero translation by a nonzero trace-preserving endomorphism preserves its
direction. -/
theorem dir_smul {α : TraceEndomorphism hG hht hH}
    {τ : AffineTranslation hG hht hH} (hα : α ≠ 0) (hτ : τ ≠ 0) :
    (α • τ).dir (smul_ne_zero hα hτ) = τ.dir hτ :=
  dir_of_apply_ne_zero α (smul_ne_zero hα hτ) hτ

/-- Every nonzero trace-preserving endomorphism is induced by conjugation by an affine homothety
fixing any chosen origin `o`. -/
theorem exists_homothety_conjEnd_eq {α : TraceEndomorphism hG hht hH} (hα : α ≠ 0)
    (o : AffinePoint G H) :
    ∃ δ : AffineDilatation hH, δ o = o ∧ conjEnd hG hht δ = α := by
  obtain ⟨τ₀, hτ₀⟩ := AffineTranslation.exists_ne_zero hG hht hH
  have hατ₀ : α • τ₀ ≠ 0 := smul_ne_zero hα hτ₀
  let a : AffinePoint G H := τ₀.val o
  let b : AffinePoint G H := (α • τ₀).val o
  have hoa : o ≠ a := (τ₀.ne_of_ne_zero hτ₀ o).symm
  have hob : o ≠ b := ((α • τ₀).ne_of_ne_zero hατ₀ o).symm
  have hb : b.1 ∈ G.line o.1 a.1 := α.map_mem_line τ₀ o
  obtain ⟨δ, hδo, hδa⟩ := exists_homothety_apply_eq hG hht hH hoa hob hb
  refine ⟨δ, hδo, ?_⟩
  apply eq_of_apply_eq hτ₀
  apply AffineTranslation.eq_of_apply_eq (a := o)
  rw [conjEnd_apply_origin hδo τ₀]
  exact hδa

/-- The ring of trace-preserving endomorphisms is a division ring. -/
noncomputable instance instDivisionRing : DivisionRing (TraceEndomorphism hG hht hH) :=
  DivisionRing.ofIsUnitOrEqZero fun α ↦ by
    by_cases hα : α = 0
    · exact Or.inr hα
    · refine Or.inl ?_
      obtain ⟨o⟩ := exists_affinePoint hH
      obtain ⟨δ, -, hδ⟩ := exists_homothety_conjEnd_eq hα o
      exact ⟨⟨α, conjEnd hG hht δ⁻¹,
        by rw [← hδ, ← conjEnd_mul, mul_inv_cancel, conjEnd_one],
        by rw [← hδ, ← conjEnd_mul, inv_mul_cancel, conjEnd_one]⟩, rfl⟩

/-- **Direction transitivity**: any two nonzero translations with the same direction are nonzero
scalar multiples of one another. -/
theorem exists_smul_eq_of_dir_eq {τ₁ τ₂ : AffineTranslation hG hht hH}
    (h₁ : τ₁ ≠ 0) (h₂ : τ₂ ≠ 0) (hdir : τ₁.dir h₁ = τ₂.dir h₂) :
    ∃ c : TraceEndomorphism hG hht hH, c ≠ 0 ∧ c • τ₁ = τ₂ := by
  obtain ⟨o⟩ := exists_affinePoint hH
  let a : AffinePoint G H := τ₁.val o
  let b : AffinePoint G H := τ₂.val o
  have hoa : o ≠ a := (τ₁.ne_of_ne_zero h₁ o).symm
  have hob : o ≠ b := (τ₂.ne_of_ne_zero h₂ o).symm
  have hb : b.1 ∈ G.line o.1 a.1 := by
    rw [collinear_iff_affineDir_eq hH hoa hob, ← AffineTranslation.dir_eq_affineDir h₂ o,
      ← AffineTranslation.dir_eq_affineDir h₁ o, hdir]
  obtain ⟨δ, hδo, hδa⟩ := exists_homothety_apply_eq hG hht hH hoa hob hb
  let c : TraceEndomorphism hG hht hH := conjEnd hG hht δ
  have hc : c ≠ 0 := by
    intro h0
    have h1 : c * conjEnd hG hht δ⁻¹ = 1 := by
      dsimp only [c]
      rw [← conjEnd_mul, mul_inv_cancel, conjEnd_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  refine ⟨c, hc, AffineTranslation.eq_of_apply_eq (a := o) ?_⟩
  rw [conjEnd_apply_origin hδo τ₁]
  exact hδa

/-- If the point set `P` is finite, then the coordinate division ring `TraceEndomorphism hG hht hH`
is finite. -/
theorem finite_of_finite_point [Finite P] (hG : G.IsIrreducible)
    (hht : 3 < PaperLib.Order.rank (⊤ : _root_.Order.ProjectiveGeometry.Subspace G))
    {H : _root_.Order.ProjectiveGeometry.Subspace G} (hH : IsCoatom H) :
    Finite (TraceEndomorphism hG hht hH) := by
  obtain ⟨o⟩ := exists_affinePoint hH
  obtain ⟨τ₀, hτ₀⟩ := AffineTranslation.exists_ne_zero hG hht hH
  refine Finite.of_injective (fun α : TraceEndomorphism hG hht hH ↦ ((α • τ₀).val o).1) ?_
  intro α β h
  apply eq_of_apply_eq hτ₀
  exact AffineTranslation.eq_of_apply_eq (a := o) (Subtype.ext h)

end DivisionRingAndTransitivity

end TraceEndomorphism

end PaperLib.Order.ProjectiveGeometry
