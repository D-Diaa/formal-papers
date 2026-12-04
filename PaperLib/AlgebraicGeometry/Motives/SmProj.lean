module

public import PaperLib.AlgebraicGeometry.Chow.HigherChow.Excision
public import PaperLib.AlgebraicGeometry.IntersectionTheory.CartierIntersection
public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import PaperLib.AlgebraicGeometry.Motives.SmashNilpotence
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Segre
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.SmoothHypersurface
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Rigid

import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.CategoryTheory.Monoidal.Linear

/-!
# Smooth Projective Schemes, Matrix Braiding, and Rational Chow Groups

Let $k$ be a field. This module (under standard Lean axioms) develops the categorical and
scheme-theoretic foundations
underlying Grothendieck's category of rational Chow motives over $k$:

1. **Braided, symmetric, and monoidal $R$-linear matrix envelopes**:
   equips `CategoryTheory.Mat_ C` with its monomial braiding `Mat_.braidingIso`,
   `BraidedCategory (Mat_ C)`, `(Mat_.embedding C).Braided`, `SymmetricCategory (Mat_ C)`, and
   `MonoidalLinear R (Mat_ C)` so that `Karoubi (Mat_ C)` inherits a complete $R$-linear symmetric
   monoidal rigid structure via
   `PaperLib.AlgebraicGeometry.Motives.ProjectiveChowMotive.BraidedKaroubi`.
2. **The category `AlgebraicGeometry.SmProj k` of smooth projective $k$-schemes**:
   bundles a scheme `X.scheme : Scheme.{u}` over `Spec k` equipped with
   `[X.scheme.IsProjectiveOver k]` and `[SmoothOfRelativeDimension X.dim (X.scheme ↘ Spec k)]`,
   derives `IsNoetherian X.scheme`, `IsLocallyNoetherian X.scheme`, and `CompactSpace X.scheme`,
   defines the category structure of `k`-morphisms, and constructs `SmProj.spec`,
   `SmProj.projectiveSpace`, `SmProj.prod` (with unit and swap isomorphisms), `SmProj.hypersurface`,
   and `SmProj.hypersurfaceOfGeTwo` (with coordinate renaming isomorphisms and threefold bridges).
3. **Rational Chow group equivalences and fundamental cycle nonvanishing (under standard Lean
   axioms)**:
   lifts `ChowGroup.equivOfIso` and `ChowGroup.equivIntOfUnique` to `ℚ`-linear equivalences on
   `PaperLib.AlgebraicGeometry.HigherChow.rationalChowGroup`, proves vanishing in nonzero
   dimensions on one-point schemes, and proves via flatness of `ℚ` over `ℤ` that on any nonempty
   integral `X : SmProj k` the rational fundamental cycle class `[X]_ℚ ∈ CH_{X.dim}(X)_ℚ` is
   nonzero.
4. **Odd-hypersurface Chow–Künneth criterion**:
   defines `AlgebraicGeometry.HasOddHypersurfaceChowKunneth` in general `ℚ`-linear rigid symmetric
   monoidal categories and proves `HasOddHypersurfaceChowKunneth.isOddlyFiniteDim_primitive`.

## Main declarations

- `CategoryTheory.Mat_.braidingIso`, `CategoryTheory.Mat_.instBraidedCategory`,
  `CategoryTheory.Mat_.instBraidedEmbedding`, `CategoryTheory.Mat_.instSymmetricCategory`,
  `CategoryTheory.Mat_.instMonoidalLinear`
- `AlgebraicGeometry.SmProj`, `AlgebraicGeometry.SmProj.Hom`,
  `AlgebraicGeometry.SmProj.spec`, `AlgebraicGeometry.SmProj.projectiveSpace`,
  `AlgebraicGeometry.SmProj.prod`, `AlgebraicGeometry.SmProj.specProdIso`,
  `AlgebraicGeometry.SmProj.prodSpecIso`, `AlgebraicGeometry.SmProj.prodCommIso`,
  `AlgebraicGeometry.SmProj.hypersurface`, `AlgebraicGeometry.SmProj.hypersurfaceRenameIso`,
  `AlgebraicGeometry.SmProj.hypersurfaceOfGeTwo`, `AlgebraicGeometry.SmProj.hypersurfaceOfGeTwoIso`
- `AlgebraicGeometry.rationalChowGroupLinearEquivOfIso`,
  `AlgebraicGeometry.rationalChowGroupUniqueZeroEquiv`,
  `AlgebraicGeometry.subsingleton_rationalChowGroup_of_unique_of_ne_zero`,
  `AlgebraicGeometry.SmProj.fundamentalRationalChowClass`,
  `AlgebraicGeometry.SmProj.fundamentalRationalChowClass_ne_zero`,
  `AlgebraicGeometry.SmProj.nontrivial_rationalChowGroup_dim`
- `AlgebraicGeometry.HasOddHypersurfaceChowKunneth`,
  `AlgebraicGeometry.HasOddHypersurfaceChowKunneth.isOddlyFiniteDim_primitive`
-/

@[expose] public section

open scoped TensorProduct ZeroObject
open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory MvPolynomial
open AlgebraicGeometry PaperLib.AlgebraicGeometry.HigherChow PaperLib.AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

/-! ### 1. Braided, Symmetric, and Monoidal Linear Structures on `Mat_ C` -/

namespace CategoryTheory.Mat_

section Braided

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]

/-- The monomial braiding isomorphism `M ⊗ N ≅ N ⊗ M` on `Mat_ C` over `Equiv.prodComm M.ι N.ι`
with entries `β_ (M.X p.1) (N.X p.2)`. -/
noncomputable def braidingIso (M N : Mat_ C) : M ⊗ N ≅ N ⊗ M :=
  isoOfEquiv (Equiv.prodComm M.ι N.ι) fun p ↦ β_ (M.X p.1) (N.X p.2)

theorem braidingIso_hom_comp_apply (M N : Mat_ C) {Q : Mat_ C} (g : N ⊗ M ⟶ Q)
    (p : (M ⊗ N).ι) (k : Q.ι) :
    ((braidingIso M N).hom ≫ g) p k = (β_ (M.X p.1) (N.X p.2)).hom ≫ g (p.2, p.1) k :=
  isoOfEquiv_hom_comp_apply _ _ g p k

theorem comp_braidingIso_inv_apply (M N : Mat_ C) {Q : Mat_ C} (f : Q ⟶ N ⊗ M)
    (k : Q.ι) (p : (M ⊗ N).ι) :
    (f ≫ (braidingIso M N).inv) k p = f k (p.2, p.1) ≫ (β_ (M.X p.1) (N.X p.2)).inv :=
  comp_isoOfEquiv_inv_apply _ _ f k p

variable [MonoidalPreadditive C]

theorem braidingIso_hom_whiskerRight_comp_apply (M N P : Mat_ C) {Q : Mat_ C}
    (g : (N ⊗ M) ⊗ P ⟶ Q) (p : ((M ⊗ N) ⊗ P).ι) (k : Q.ι) :
    ((braidingIso M N).hom ▷ P ≫ g) p k =
      ((β_ (M.X p.1.1) (N.X p.1.2)).hom ▷ P.X p.2) ≫ g ((p.1.2, p.1.1), p.2) k :=
  isoOfEquiv_hom_whiskerRight_comp_apply _ _ P g p k

theorem whiskerLeft_braidingIso_hom_comp_apply (M N P : Mat_ C) {Q : Mat_ C}
    (g : M ⊗ P ⊗ N ⟶ Q) (p : (M ⊗ N ⊗ P).ι) (k : Q.ι) :
    ((M ◁ (braidingIso N P).hom) ≫ g) p k =
      (M.X p.1 ◁ (β_ (N.X p.2.1) (P.X p.2.2)).hom) ≫ g (p.1, p.2.2, p.2.1) k :=
  whiskerLeft_isoOfEquiv_hom_comp_apply M _ _ g p k

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] in
theorem isoOfEquiv_inv_comp_apply {M₁ M₂ Q : Mat_ C} (e : M₁.ι ≃ M₂.ι)
    (φ : ∀ i, M₁.X i ≅ M₂.X (e i)) (g : M₁ ⟶ Q) (i : M₁.ι) (k : Q.ι) :
    ((isoOfEquiv e φ).inv ≫ g) (e i) k = (φ i).inv ≫ g i k := by
  rw [comp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [isoOfEquiv_inv_apply, e.injective.ne hj]
  · simp

omit [BraidedCategory C] [MonoidalPreadditive C] in
theorem associator_inv_comp_apply (M N P : Mat_ C) {Q : Mat_ C} (g : (M ⊗ N) ⊗ P ⟶ Q)
    (p : (M ⊗ N ⊗ P).ι) (k : Q.ι) :
    ((α_ M N P).inv ≫ g) p k =
      (α_ (M.X p.1) (N.X p.2.1) (P.X p.2.2)).inv ≫ g ((p.1, p.2.1), p.2.2) k :=
  isoOfEquiv_inv_comp_apply (M₁ := (M ⊗ N) ⊗ P) (M₂ := M ⊗ N ⊗ P)
    (Equiv.prodAssoc M.ι N.ι P.ι) (fun q ↦ α_ (M.X q.1.1) (N.X q.1.2) (P.X q.2))
    g ((p.1, p.2.1), p.2.2) k

/-- The additive matrix envelope `Mat_ C` of a braided monoidal preadditive category is braided. -/
noncomputable instance instBraidedCategory : BraidedCategory (Mat_ C) where
  braiding := braidingIso
  braiding_naturality_right M {X Y} f := by
    rw [← Iso.eq_comp_inv, Category.assoc]
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [braidingIso_hom_comp_apply, comp_braidingIso_inv_apply, whiskerLeft_apply,
      whiskerRight_apply]
    by_cases hi : i = i'
    · subst hi
      simp
    · simp [hi]
  braiding_naturality_left {X Y} f N := by
    rw [← Iso.eq_comp_inv, Category.assoc]
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [braidingIso_hom_comp_apply, comp_braidingIso_inv_apply, whiskerLeft_apply,
      whiskerRight_apply]
    by_cases hj : j = j'
    · subst hj
      simp
    · simp [hj]
  hexagon_forward M N P := by
    refine (Category.comp_id _).symm.trans (Eq.trans ?_ (Category.comp_id _))
    ext ⟨⟨i, j⟩, l⟩ q
    simp only [Category.assoc, associator_hom_comp_apply, braidingIso_hom_comp_apply,
      braidingIso_hom_whiskerRight_comp_apply, whiskerLeft_braidingIso_hom_comp_apply]
    simp
  hexagon_reverse M N P := by
    rw [← cancel_epi (α_ M N P).hom, ← cancel_mono (α_ P M N).hom]
    refine (Category.comp_id _).symm.trans (Eq.trans ?_ (Category.comp_id _))
    ext ⟨⟨i, j⟩, l⟩ q
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      braidingIso_hom_comp_apply, associator_hom_comp_apply, associator_inv_comp_apply,
      braidingIso_hom_whiskerRight_comp_apply, whiskerLeft_braidingIso_hom_comp_apply]
    simp

/-- Definitional unfolding of the braiding on `Mat_ C` as `braidingIso`. -/
theorem braiding_eq (M N : Mat_ C) : β_ M N = braidingIso M N := rfl

/-- The one-term embedding `Mat_.embedding C : C ⥤ Mat_ C` is braided strong monoidal. -/
noncomputable instance instBraidedEmbedding : (embedding C).Braided where
  braided X Y := by
    rw [embedding_μ, embedding_μ, braiding_eq]
    ext ⟨a, b⟩ u
    obtain rfl := Subsingleton.elim a default
    obtain rfl := Subsingleton.elim b default
    obtain rfl := Subsingleton.elim u default
    rw [braidingIso_hom_comp_apply]
    simp only [comp_apply, Fintype.sum_unique, embedding_map_apply, embeddingTensorIso_hom_apply]
    change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X)
    simp

end Braided

section Symmetric

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [SymmetricCategory C]

/-- If `C` is symmetric monoidal preadditive, then `Mat_ C` is symmetric monoidal. -/
noncomputable instance instSymmetricCategory : SymmetricCategory (Mat_ C) where
  symmetry M N := by
    refine (Category.comp_id _).symm.trans ?_
    rw [Category.assoc, braiding_eq, braiding_eq]
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [braidingIso_hom_comp_apply]
    simp

end Symmetric

section MonoidalLinear

universe w v u

variable {R : Type w} [Semiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

/-- If `C` is monoidal `R`-linear over a semiring `R`, then `Mat_ C` is monoidal `R`-linear. -/
instance instMonoidalLinear : MonoidalLinear R (Mat_ C) where
  whiskerLeft_smul M {_ _} r f := by
    ext p q
    simp [← id_tensorHom]
  smul_whiskerRight r {_ _} f N := by
    ext p q
    simp [← tensorHom_id]

end MonoidalLinear

end CategoryTheory.Mat_

/-! ### 2. Smooth Projective Schemes `SmProj k` over a Field `k` -/

namespace AlgebraicGeometry

universe u

/-- A smooth projective scheme of pure relative dimension `dim` over a base field `k`, bundling a
scheme `X.scheme : Scheme.{u}` over `Spec (.of k)` equipped with `[X.scheme.IsProjectiveOver k]`
and `[SmoothOfRelativeDimension X.dim (X.scheme ↘ Spec (.of k))]`. -/
structure SmProj (k : Type u) [Field k] where
  /-- Underlying scheme in `Scheme.{u}`. -/
  scheme : Scheme.{u}
  /-- Structure morphism to `Spec k`. -/
  [over : scheme.Over (Spec (.of k))]
  /-- Projectivity over `k`. -/
  [isProjective : scheme.IsProjectiveOver k]
  /-- Pure relative dimension over `Spec k`. -/
  dim : ℕ
  /-- Smoothness of relative dimension `dim` over `Spec k`. -/
  [smooth : SmoothOfRelativeDimension dim (scheme ↘ Spec (.of k))]

attribute [instance] SmProj.over SmProj.isProjective SmProj.smooth

namespace SmProj

section Basic

variable {k : Type u} [Field k]

/-- Every `X : SmProj k` has a smooth structure morphism `X.scheme ↘ Spec k`. -/
instance instSmoothOver (X : SmProj k) : Smooth (X.scheme ↘ Spec (.of k)) :=
  SmoothOfRelativeDimension.smooth X.dim (X.scheme ↘ Spec (.of k))

/-- Every `X : SmProj k` has a proper structure morphism `X.scheme ↘ Spec k`. -/
instance instIsProperOver (X : SmProj k) : IsProper (X.scheme ↘ Spec (.of k)) :=
  Scheme.IsProjectiveOver.isProper (R := k) (X := X.scheme)

/-- Every `X : SmProj k` is a Noetherian scheme. -/
instance instIsNoetherian (X : SmProj k) : IsNoetherian X.scheme :=
  TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X.scheme ↘ Spec (.of k))

/-- Every `X : SmProj k` is locally Noetherian. -/
instance instIsLocallyNoetherian (X : SmProj k) : IsLocallyNoetherian X.scheme :=
  (instIsNoetherian X).toIsLocallyNoetherian

/-- Every `X : SmProj k` has quasi-compact underlying topological space. -/
instance instCompactSpace (X : SmProj k) : CompactSpace X.scheme :=
  (instIsNoetherian X).toCompactSpace

/-- On any nonempty `X : SmProj k`, the topological Krull dimension of `X.scheme` equals `X.dim`. -/
theorem topologicalKrullDim_eq (X : SmProj k) [Nonempty X.scheme] :
    topologicalKrullDim X.scheme = X.dim :=
  TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (X.scheme ↘ Spec (.of k))

/-- A `k`-morphism between smooth projective `k`-schemes `X` and `Y`. -/
@[ext]
structure Hom (X Y : SmProj k) where
  /-- Underlying morphism of schemes. -/
  hom : X.scheme ⟶ Y.scheme
  /-- Compatibility with the structure morphisms to `Spec k`. -/
  [isOver : hom.IsOver (Spec (.of k))]

attribute [instance] Hom.isOver

/-- Category structure on `SmProj k` of `k`-morphisms of smooth projective `k`-schemes. -/
instance instCategory : Category.{u} (SmProj k) where
  Hom := Hom
  id X := ⟨𝟙 X.scheme⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

@[simp]
theorem id_hom (X : SmProj k) : (𝟙 X : X ⟶ X).hom = 𝟙 X.scheme := rfl

@[simp]
theorem comp_hom {X Y Z : SmProj k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism in `SmProj k` from a `Spec k`-compatible isomorphism of schemes. -/
def isoOfSchemeIso {X Y : SmProj k} (e : X.scheme ≅ Y.scheme)
    [e.hom.IsOver (Spec (.of k))] : X ≅ Y where
  hom := ⟨e.hom⟩
  inv :=
    have : e.inv.IsOver (Spec (.of k)) :=
      ⟨by rw [Iso.inv_comp_eq, ← comp_over e.hom (Spec (.of k))]⟩
    ⟨e.inv⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- Extract the underlying isomorphism of schemes from an isomorphism in `SmProj k`. -/
def schemeIsoOfIso {X Y : SmProj k} (e : X ≅ Y) : X.scheme ≅ Y.scheme where
  hom := e.hom.hom
  inv := e.inv.hom
  hom_inv_id := congrArg Hom.hom e.hom_inv_id
  inv_hom_id := congrArg Hom.hom e.inv_hom_id

@[simp]
theorem schemeIsoOfIso_hom {X Y : SmProj k} (e : X ≅ Y) :
    (schemeIsoOfIso e).hom = e.hom.hom := rfl

@[simp]
theorem schemeIsoOfIso_inv {X Y : SmProj k} (e : X ≅ Y) :
    (schemeIsoOfIso e).inv = e.inv.hom := rfl

end Basic

section Constructors

/-- The base point `Spec k` as a `0`-dimensional smooth projective `k`-scheme. -/
noncomputable def spec (k : Type u) [Field k] : SmProj k :=
  let S : Scheme.{u} := Spec (.of k)
  let _ : S.Over S := ⟨𝟙 S⟩
  have hEq : (S ↘ S) = 𝟙 S := rfl
  have _ : IsProjective (S ↘ S) := hEq ▸ isProjective_id S
  have _ : S.IsProjectiveOver k := IsProjective.isProjectiveOver k S
  have _ : SmoothOfRelativeDimension 0 (S ↘ S) :=
    hEq ▸ (inferInstance : SmoothOfRelativeDimension 0 (𝟙 S))
  { scheme := S, dim := 0 }

@[simp]
theorem spec_scheme (k : Type u) [Field k] : (spec k).scheme = Spec (.of k) := rfl

@[simp]
theorem spec_dim (k : Type u) [Field k] : (spec k).dim = 0 := rfl

/-- The underlying topological space of `SmProj.spec k` has a unique point. -/
noncomputable instance instUniqueSpec (k : Type u) [Field k] : Unique (spec k).scheme :=
  inferInstanceAs (Unique (Spec (.of k)))

/-- Canonical terminal `k`-morphism `X ⟶ SmProj.spec k`. -/
noncomputable def toSpec {k : Type u} [Field k] (X : SmProj k) : X ⟶ spec k :=
  { hom := X.scheme ↘ Spec (.of k)
    isOver := ⟨Category.comp_id _⟩ }

@[simp]
theorem toSpec_hom {k : Type u} [Field k] (X : SmProj k) :
    (toSpec X).hom = (X.scheme ↘ Spec (.of k)) := rfl

/-- Projective `n`-space `ℙ^n_k` as an `n`-dimensional smooth projective `k`-scheme. -/
noncomputable def projectiveSpace (k : Type u) [Field k] (n : ℕ) : SmProj k where
  scheme := AlgebraicGeometry.projectiveSpace k n
  dim := n

@[simp]
theorem projectiveSpace_scheme (k : Type u) [Field k] (n : ℕ) :
    (projectiveSpace k n).scheme = AlgebraicGeometry.projectiveSpace k n := rfl

@[simp]
theorem projectiveSpace_dim (k : Type u) [Field k] (n : ℕ) :
    (projectiveSpace k n).dim = n := rfl

/-- Fiber product `X ×_k Y` of two smooth projective `k`-schemes over `Spec k`, of pure relative
dimension `X.dim + Y.dim`. -/
noncomputable def prod {k : Type u} [Field k] (X Y : SmProj k) : SmProj k :=
  let P : Scheme.{u} := pullback (X.scheme ↘ Spec (.of k)) (Y.scheme ↘ Spec (.of k))
  have hoverEq : (P ↘ Spec (.of k)) =
      pullback.fst (X.scheme ↘ Spec (.of k)) (Y.scheme ↘ Spec (.of k)) ≫
        (X.scheme ↘ Spec (.of k)) := pullback.condition.symm
  have hsmComp : SmoothOfRelativeDimension (X.dim + Y.dim)
      (pullback.fst (X.scheme ↘ Spec (.of k)) (Y.scheme ↘ Spec (.of k)) ≫
        (X.scheme ↘ Spec (.of k))) :=
    Nat.add_comm X.dim Y.dim ▸ inferInstance
  { scheme := P
    isProjective := Scheme.instIsProjectiveOverPullback k
    dim := X.dim + Y.dim
    smooth := hoverEq.symm ▸ hsmComp }

@[simp]
theorem prod_scheme {k : Type u} [Field k] (X Y : SmProj k) :
    (X.prod Y).scheme = pullback (X.scheme ↘ Spec (.of k)) (Y.scheme ↘ Spec (.of k)) := rfl

@[simp]
theorem prod_dim {k : Type u} [Field k] (X Y : SmProj k) :
    (X.prod Y).dim = X.dim + Y.dim := rfl

/-- First projection `X.prod Y ⟶ X` in `SmProj k`. -/
noncomputable def fst {k : Type u} [Field k] (X Y : SmProj k) : X.prod Y ⟶ X :=
  { hom := pullback.fst (X.scheme ↘ Spec (.of k)) (Y.scheme ↘ Spec (.of k))
    isOver := ⟨pullback.condition⟩ }

@[simp]
theorem fst_hom {k : Type u} [Field k] (X Y : SmProj k) :
    (fst X Y).hom = pullback.fst (X.scheme ↘ Spec (.of k)) (Y.scheme ↘ Spec (.of k)) := rfl

/-- Second projection `X.prod Y ⟶ Y` in `SmProj k`. -/
noncomputable def snd {k : Type u} [Field k] (X Y : SmProj k) : X.prod Y ⟶ Y :=
  { hom := pullback.snd (X.scheme ↘ Spec (.of k)) (Y.scheme ↘ Spec (.of k))
    isOver := ⟨rfl⟩ }

@[simp]
theorem snd_hom {k : Type u} [Field k] (X Y : SmProj k) :
    (snd X Y).hom = pullback.snd (X.scheme ↘ Spec (.of k)) (Y.scheme ↘ Spec (.of k)) := rfl

/-- Universal morphism into `X.prod Y` from a pair of `k`-morphisms `Z ⟶ X` and `Z ⟶ Y`. -/
noncomputable def prodLift {k : Type u} [Field k] {Z X Y : SmProj k} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Z ⟶ X.prod Y :=
  have hcond : f.hom ≫ (X.scheme ↘ Spec (.of k)) = g.hom ≫ (Y.scheme ↘ Spec (.of k)) := by
    rw [comp_over f.hom (Spec (.of k)), comp_over g.hom (Spec (.of k))]
  { hom := pullback.lift f.hom g.hom hcond
    isOver := ⟨by
      change pullback.lift f.hom g.hom hcond ≫ pullback.snd _ _ ≫ (Y.scheme ↘ Spec (.of k)) = _
      rw [pullback.lift_snd_assoc, comp_over g.hom (Spec (.of k))]⟩ }

@[simp]
theorem prodLift_fst {k : Type u} [Field k] {Z X Y : SmProj k} (f : Z ⟶ X) (g : Z ⟶ Y) :
    prodLift f g ≫ fst X Y = f :=
  Hom.ext (pullback.lift_fst _ _ _)

@[simp]
theorem prodLift_snd {k : Type u} [Field k] {Z X Y : SmProj k} (f : Z ⟶ X) (g : Z ⟶ Y) :
    prodLift f g ≫ snd X Y = g :=
  Hom.ext (pullback.lift_snd _ _ _)

/-- Extensionality for `k`-morphisms into a fiber product `X.prod Y` in `SmProj k`. -/
theorem hom_ext_prod {k : Type u} [Field k] {Z X Y : SmProj k} {u v : Z ⟶ X.prod Y}
    (h₁ : u ≫ fst X Y = v ≫ fst X Y) (h₂ : u ≫ snd X Y = v ≫ snd X Y) : u = v :=
  Hom.ext <| pullback.hom_ext (congrArg Hom.hom h₁) (congrArg Hom.hom h₂)

/-- Left unit isomorphism `(SmProj.spec k).prod X ≅ X` in `SmProj k`. -/
noncomputable def specProdIso {k : Type u} [Field k] (X : SmProj k) : (spec k).prod X ≅ X where
  hom := snd (spec k) X
  inv := prodLift (toSpec X) (𝟙 X)
  hom_inv_id := hom_ext_prod
    (Hom.ext <| by
      rw [Category.assoc, prodLift_fst]
      simp only [comp_hom, snd_hom, toSpec_hom, Category.id_comp]
      exact pullback.condition.symm)
    (by simp)
  inv_hom_id := prodLift_snd _ _

/-- Right unit isomorphism `X.prod (SmProj.spec k) ≅ X` in `SmProj k`. -/
noncomputable def prodSpecIso {k : Type u} [Field k] (X : SmProj k) : X.prod (spec k) ≅ X where
  hom := fst X (spec k)
  inv := prodLift (𝟙 X) (toSpec X)
  hom_inv_id := hom_ext_prod
    (by simp)
    (Hom.ext <| by
      rw [Category.assoc, prodLift_snd]
      simp only [comp_hom, fst_hom, toSpec_hom, Category.id_comp]
      exact pullback.condition)
  inv_hom_id := prodLift_fst _ _

/-- Symmetry isomorphism `X.prod Y ≅ Y.prod X` in `SmProj k`. -/
noncomputable def prodCommIso {k : Type u} [Field k] (X Y : SmProj k) : X.prod Y ≅ Y.prod X where
  hom := prodLift (snd X Y) (fst X Y)
  inv := prodLift (snd Y X) (fst Y X)
  hom_inv_id := hom_ext_prod (by simp) (by simp)
  inv_hom_id := hom_ext_prod (by simp) (by simp)

/-- The underlying topological space of `(SmProj.spec k).prod (SmProj.spec k)` has a unique
point. -/
noncomputable instance instUniqueSpecProdSpec (k : Type u) [Field k] :
    Unique ((spec k).prod (spec k)).scheme :=
  let e := schemeIsoOfIso (specProdIso (spec k))
  have hl : Function.LeftInverse e.inv e.hom := fun x ↦ by
    rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
    rfl
  have hr : Function.RightInverse e.inv e.hom := fun y ↦ by
    rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
    rfl
  (Equiv.mk e.hom e.inv hl hr).unique

end Constructors

section Hypersurfaces

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The smooth projective hypersurface `Proj (k[X_0, …, X_{n+1}] / (G)) ⊂ ℙ^{n+1}_k` of dimension
`n` cut out by a smooth homogeneous polynomial `G : MvPolynomial (Fin (n + 2)) k` of degree `d` over
an algebraically closed field `k`. -/
noncomputable def hypersurface {k : Type u} [Field k] [IsAlgClosed k] {n d : ℕ}
    {G : MvPolynomial (Fin (n + 2)) k} (hG : IsSmoothHypersurfaceForm d G) : SmProj k where
  scheme := projectiveHypersurface hG.isHomogeneous
  dim := n
  smooth := projectiveHypersurface.smoothOfRelativeDimension_of_isSmoothForm hG

@[simp]
theorem hypersurface_scheme {k : Type u} [Field k] [IsAlgClosed k] {n d : ℕ}
    {G : MvPolynomial (Fin (n + 2)) k} (hG : IsSmoothHypersurfaceForm d G) :
    (hypersurface hG).scheme = projectiveHypersurface hG.isHomogeneous := rfl

@[simp]
theorem hypersurface_dim {k : Type u} [Field k] [IsAlgClosed k] {n d : ℕ}
    {G : MvPolynomial (Fin (n + 2)) k} (hG : IsSmoothHypersurfaceForm d G) :
    (hypersurface hG).dim = n := rfl

/-- Over an algebraically closed field `k`, every smooth projective hypersurface of positive degree
`d > 0` is nonempty. -/
theorem nonempty_hypersurface {k : Type u} [Field k] [IsAlgClosed k] {n d : ℕ}
    {G : MvPolynomial (Fin (n + 2)) k} (hG : IsSmoothHypersurfaceForm d G) (hd : 0 < d) :
    Nonempty (hypersurface hG).scheme :=
  projectiveHypersurface.nonempty_of_isAlgClosed hG.isHomogeneous hd

/-- A nonzero `k`-rational zero `v` of `G` defines a canonical `k`-rational point morphism
`SmProj.spec k ⟶ SmProj.hypersurface hG` in `SmProj k`. -/
noncomputable def pointHom {k : Type u} [Field k] [IsAlgClosed k] {n d : ℕ}
    {G : MvPolynomial (Fin (n + 2)) k} (hG : IsSmoothHypersurfaceForm d G)
    {v : Fin (n + 2) → k} (hv : v ≠ 0) (hvG : eval v G = 0) :
    spec k ⟶ hypersurface hG :=
  { hom := projectiveHypersurface.pointHomOfTuple hG.isHomogeneous hv (by simpa using hvG)
    isOver := ⟨by
      change projectiveHypersurface.pointHomOfTuple _ _ _ ≫
          (projectiveHypersurface hG.isHomogeneous ↘ Spec (.of k)) = 𝟙 (Spec (.of k))
      rw [projectiveHypersurface.pointHomOfTuple_over]
      change Spec.map (𝟙 (CommRingCat.of k)) = 𝟙 (Spec (.of k))
      exact Spec.map_id (.of k)⟩ }

/-- Over an algebraically closed field `k`, every smooth projective hypersurface of dimension
`n ≥ 1` and positive degree `d > 0` is an integral scheme. -/
theorem isIntegral_hypersurface {k : Type u} [Field k] [IsAlgClosed k] {n d : ℕ}
    {G : MvPolynomial (Fin (n + 2)) k} (hG : IsSmoothHypersurfaceForm d G)
    (hn : 1 ≤ n) (hd : 0 < d) : IsIntegral (hypersurface hG).scheme :=
  projectiveHypersurface.isIntegral (K := k) hG.isHomogeneous
    (fun b hb hbG ↦ hG.exists_pderiv_ne_zero hb (by simpa using hbG)) hn hd

/-- Over an algebraically closed field `k`, every smooth projective hypersurface in `ℙ^4_k`
(`n = 3`) of positive degree `d > 0` is a smooth projective threefold over `k`. -/
theorem isSmoothProjectiveThreefoldOver_hypersurface {k : Type u} [Field k] [IsAlgClosed k]
    {d : ℕ} {G : MvPolynomial (Fin 5) k} (hG : IsSmoothHypersurfaceForm d G) (hd : 0 < d) :
    (hypersurface hG).scheme.IsSmoothProjectiveThreefoldOver k :=
  projectiveHypersurface.isSmoothProjectiveThreefoldOver (K := k) hG.isHomogeneous hd
    (fun b hb hbG ↦ hG.exists_pderiv_ne_zero hb (by simpa using hbG))

/-- Quotient `R`-algebra isomorphism induced by renaming homogeneous coordinates along `σ`. -/
noncomputable def quotRenameAlgEquiv {R : Type u} [CommRing R] {m₁ m₂ d : ℕ}
    (σ : Fin (m₁ + 1) ≃ Fin (m₂ + 1)) {G₁ : MvPolynomial (Fin (m₁ + 1)) R}
    {G₂ : MvPolynomial (Fin (m₂ + 1)) R} (h₁ : G₁.IsHomogeneous d) (h₂ : G₂.IsHomogeneous d)
    (hG : rename σ G₁ = G₂) :
    (MvPolynomial (Fin (m₁ + 1)) R ⧸ (projectiveHypersurface.ideal h₁).toIdeal) ≃ₐ[R]
      (MvPolynomial (Fin (m₂ + 1)) R ⧸ (projectiveHypersurface.ideal h₂).toIdeal) :=
  have hmap : (projectiveHypersurface.ideal h₂).toIdeal =
      Ideal.map (renameEquiv R σ).toRingHom (projectiveHypersurface.ideal h₁).toIdeal := by
    rw [projectiveHypersurface.toIdeal_ideal, projectiveHypersurface.toIdeal_ideal, Ideal.map_span,
      Set.image_singleton]
    change Ideal.span {G₂} = Ideal.span {rename σ G₁}
    rw [hG]
  Ideal.quotientEquivAlg (projectiveHypersurface.ideal h₁).toIdeal
    (projectiveHypersurface.ideal h₂).toIdeal (renameEquiv R σ) hmap

/-- Coordinate-renaming quotient equivalences preserve homogeneous degree-`i` pieces. -/
theorem quotRenameAlgEquiv_mem_quotientGrading {R : Type u} [CommRing R] {m₁ m₂ d : ℕ}
    (σ : Fin (m₁ + 1) ≃ Fin (m₂ + 1)) {G₁ : MvPolynomial (Fin (m₁ + 1)) R}
    {G₂ : MvPolynomial (Fin (m₂ + 1)) R} (h₁ : G₁.IsHomogeneous d) (h₂ : G₂.IsHomogeneous d)
    (hG : rename σ G₁ = G₂) {i : ℕ}
    {x : MvPolynomial (Fin (m₁ + 1)) R ⧸ (projectiveHypersurface.ideal h₁).toIdeal}
    (hx : x ∈ (projectiveHypersurface.ideal h₁).quotientGrading i) :
    quotRenameAlgEquiv σ h₁ h₂ hG x ∈ (projectiveHypersurface.ideal h₂).quotientGrading i := by
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  have hp' := ((mem_homogeneousSubmodule i p).mp hp).rename_isHomogeneous (f := σ)
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (projectiveHypersurface.ideal h₂).toIdeal
    ((mem_homogeneousSubmodule i _).mpr hp')

/-- Graded ring homomorphism on `(projectiveHypersurface.ideal h₁).quotientGrading` induced by a
coordinate bijection `σ` sending `G₁` to `G₂`. -/
noncomputable def quotRenameGradedHom {R : Type u} [CommRing R] {m₁ m₂ d : ℕ}
    (σ : Fin (m₁ + 1) ≃ Fin (m₂ + 1)) {G₁ : MvPolynomial (Fin (m₁ + 1)) R}
    {G₂ : MvPolynomial (Fin (m₂ + 1)) R} (h₁ : G₁.IsHomogeneous d) (h₂ : G₂.IsHomogeneous d)
    (hG : rename σ G₁ = G₂) :
    (projectiveHypersurface.ideal h₁).quotientGrading →+*ᵍ
      (projectiveHypersurface.ideal h₂).quotientGrading where
  toRingHom := (quotRenameAlgEquiv σ h₁ h₂ hG).toRingHom
  map_mem := quotRenameAlgEquiv_mem_quotientGrading σ h₁ h₂ hG

/-- Coordinate bijection `σ : Fin (n₁ + 2) ≃ Fin (n₂ + 2)` sending `G₁` to `G₂` induces an
isomorphism `hypersurface h₁ ≅ hypersurface h₂` in `SmProj k`. -/
noncomputable def hypersurfaceRenameIso {k : Type u} [Field k] [IsAlgClosed k] {n₁ n₂ d : ℕ}
    (σ : Fin (n₁ + 2) ≃ Fin (n₂ + 2)) {G₁ : MvPolynomial (Fin (n₁ + 2)) k}
    {G₂ : MvPolynomial (Fin (n₂ + 2)) k} (h₁ : IsSmoothHypersurfaceForm d G₁)
    (h₂ : IsSmoothHypersurfaceForm d G₂) (hG : rename σ G₁ = G₂) :
    hypersurface h₁ ≅ hypersurface h₂ :=
  have hG' : rename σ.symm G₂ = G₁ := by
    rw [← hG, rename_rename, Equiv.symm_comp_self, rename_id_apply]
  have hgf : Function.RightInverse
      (quotRenameGradedHom σ h₁.isHomogeneous h₂.isHomogeneous hG)
      (quotRenameGradedHom σ.symm h₂.isHomogeneous h₁.isHomogeneous hG') := fun x ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (rename σ.symm (rename σ p)) = Ideal.Quotient.mk _ p
    rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]
  have hfg : Function.LeftInverse
      (quotRenameGradedHom σ h₁.isHomogeneous h₂.isHomogeneous hG)
      (quotRenameGradedHom σ.symm h₂.isHomogeneous h₁.isHomogeneous hG') := fun y ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk _ (rename σ (rename σ.symm p)) = Ideal.Quotient.mk _ p
    rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]
  let eScheme : (hypersurface h₁).scheme ≅ (hypersurface h₂).scheme :=
    Proj.mapIso
      (quotRenameGradedHom σ.symm h₂.isHomogeneous h₁.isHomogeneous hG')
      (quotRenameGradedHom σ h₁.isHomogeneous h₂.isHomogeneous hG) hgf hfg
  have _ : eScheme.hom.IsOver (Spec (.of k)) := ⟨by
    change (Proj.mapIso
        (quotRenameGradedHom σ.symm h₂.isHomogeneous h₁.isHomogeneous hG')
        (quotRenameGradedHom σ h₁.isHomogeneous h₂.isHomogeneous hG) hgf hfg).hom ≫
        (projectiveHypersurface h₂.isHomogeneous ↘ Spec (.of k)) =
      (projectiveHypersurface h₁.isHomogeneous ↘ Spec (.of k))
    rw [Proj.mapIso_hom, HomogeneousIdeal.over_proj_quotientGrading]
    refine Proj.map_toSpecCoeff _
      (quotRenameGradedHom σ.symm h₂.isHomogeneous h₁.isHomogeneous hG') _ fun c ↦ Subtype.ext ?_
    change quotRenameAlgEquiv σ.symm h₂.isHomogeneous h₁.isHomogeneous hG'
      (algebraMap k _ c) = algebraMap k _ c
    exact (quotRenameAlgEquiv σ.symm h₂.isHomogeneous h₁.isHomogeneous hG').commutes c⟩
  isoOfSchemeIso eScheme

/-- Smooth projective hypersurface in `ℙ^{N-1}_k` cut out by `G : MvPolynomial (Fin N) k` for any
`N ≥ 2`, packaged directly in `SmProj k` of dimension `N - 2`. -/
noncomputable def hypersurfaceOfGeTwo {k : Type u} [Field k] [IsAlgClosed k] {N d : ℕ}
    (hN : 2 ≤ N) {G : MvPolynomial (Fin N) k} (hG : IsSmoothHypersurfaceForm d G) : SmProj k :=
  hypersurface
    ((IsSmoothHypersurfaceForm.rename_iff (finCongr (Nat.sub_add_cancel hN).symm)).mpr hG)

@[simp]
theorem hypersurfaceOfGeTwo_dim {k : Type u} [Field k] [IsAlgClosed k] {N d : ℕ}
    (hN : 2 ≤ N) {G : MvPolynomial (Fin N) k} (hG : IsSmoothHypersurfaceForm d G) :
    (hypersurfaceOfGeTwo hN hG).dim = N - 2 := by
  unfold hypersurfaceOfGeTwo
  exact hypersurface_dim _

/-- Over an algebraically closed field `k`, every `hypersurfaceOfGeTwo` of positive degree `d > 0`
is nonempty. -/
theorem nonempty_hypersurfaceOfGeTwo {k : Type u} [Field k] [IsAlgClosed k] {N d : ℕ}
    (hN : 2 ≤ N) {G : MvPolynomial (Fin N) k} (hG : IsSmoothHypersurfaceForm d G) (hd : 0 < d) :
    Nonempty (hypersurfaceOfGeTwo hN hG).scheme :=
  nonempty_hypersurface _ hd

/-- Over an algebraically closed field `k`, every `hypersurfaceOfGeTwo` in `ℙ^{N-1}_k` with
`3 ≤ N` (dimension `N - 2 ≥ 1`) and positive degree `d > 0` is an integral scheme. -/
theorem isIntegral_hypersurfaceOfGeTwo {k : Type u} [Field k] [IsAlgClosed k] {N d : ℕ}
    (hN : 2 ≤ N) (hN₃ : 3 ≤ N) {G : MvPolynomial (Fin N) k} (hG : IsSmoothHypersurfaceForm d G)
    (hd : 0 < d) : IsIntegral (hypersurfaceOfGeTwo hN hG).scheme :=
  isIntegral_hypersurface _ (by omega) hd

/-- Canonical isomorphism `hypersurfaceOfGeTwo hN hG ≅ hypersurface hG'` whenever `N = n + 2` and
`G` casts to `G'` along `finCongr`. -/
noncomputable def hypersurfaceOfGeTwoIso {k : Type u} [Field k] [IsAlgClosed k] {N n d : ℕ}
    (hN : 2 ≤ N) (hEq : N = n + 2) {G : MvPolynomial (Fin N) k}
    {G' : MvPolynomial (Fin (n + 2)) k} (hG : IsSmoothHypersurfaceForm d G)
    (hG' : IsSmoothHypersurfaceForm d G')
    (hpoly : rename (finCongr hEq) G = G') :
    hypersurfaceOfGeTwo hN hG ≅ hypersurface hG' := by
  refine hypersurfaceRenameIso
    ((finCongr (Nat.sub_add_cancel hN)).trans (finCongr hEq)) _ hG' ?_
  rw [rename_rename]
  have hcomp :
      (((finCongr (Nat.sub_add_cancel hN)).trans (finCongr hEq)) ∘
        ⇑(finCongr (Nat.sub_add_cancel hN).symm)) = ⇑(finCongr hEq) :=
    funext fun i ↦ Fin.ext rfl
  rw [hcomp, hpoly]

/-- Equality of polynomials along `N₁ = N₂` induces a canonical isomorphism between their
`hypersurfaceOfGeTwo` schemes in `SmProj k`. -/
noncomputable def hypersurfaceOfGeTwoCongr {k : Type u} [Field k] [IsAlgClosed k] {N₁ N₂ d : ℕ}
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) (hEq : N₁ = N₂)
    {G₁ : MvPolynomial (Fin N₁) k} {G₂ : MvPolynomial (Fin N₂) k}
    (h₁ : IsSmoothHypersurfaceForm d G₁) (h₂ : IsSmoothHypersurfaceForm d G₂)
    (hpoly : rename (finCongr hEq) G₁ = G₂) :
    hypersurfaceOfGeTwo hN₁ h₁ ≅ hypersurfaceOfGeTwo hN₂ h₂ := by
  refine hypersurfaceRenameIso
    ((finCongr (Nat.sub_add_cancel hN₁)).trans
      ((finCongr hEq).trans (finCongr (Nat.sub_add_cancel hN₂).symm))) _ _ ?_
  rw [rename_rename]
  have hcomp :
      (((finCongr (Nat.sub_add_cancel hN₁)).trans
          ((finCongr hEq).trans (finCongr (Nat.sub_add_cancel hN₂).symm))) ∘
        ⇑(finCongr (Nat.sub_add_cancel hN₁).symm)) =
      (⇑(finCongr (Nat.sub_add_cancel hN₂).symm) ∘ ⇑(finCongr hEq)) :=
    funext fun i ↦ Fin.ext rfl
  rw [hcomp, ← rename_rename, hpoly]

end Hypersurfaces

end SmProj

/-! ### 3. Rational Chow Group Equivalences and Fundamental Cycle Nonvanishing (under standard Lean
  axioms) -/

section RationalChowStandardLeanAxioms

/-- Any isomorphism `e : Z ≅ X` of locally Noetherian schemes induces a `ℚ`-linear equivalence
`rationalChowGroup Z m ≃ₗ[ℚ] rationalChowGroup X m`. -/
noncomputable def rationalChowGroupLinearEquivOfIso {Z X : Scheme.{u}} [IsLocallyNoetherian Z]
    [IsLocallyNoetherian X] (e : Z ≅ X) (m : ℤ) :
    rationalChowGroup Z m ≃ₗ[ℚ] rationalChowGroup X m :=
  LinearEquiv.baseChange ℤ ℚ (ChowGroup Z m) (ChowGroup X m)
    (ChowGroup.equivOfIso e (k := m)).toIntLinearEquiv

@[simp]
theorem rationalChowGroupLinearEquivOfIso_one_tmul {Z X : Scheme.{u}} [IsLocallyNoetherian Z]
    [IsLocallyNoetherian X] (e : Z ≅ X) (m : ℤ) (c : ChowGroup Z m) :
    rationalChowGroupLinearEquivOfIso e m (1 ⊗ₜ[ℤ] c) = 1 ⊗ₜ[ℤ] ChowGroup.equivOfIso e c := rfl

/-- Canonical `ℚ`-linear right-unit isomorphism `ℚ ⊗[ℤ] ℤ ≃ₗ[ℚ] ℚ`. -/
noncomputable def ratTensorIntLinearEquiv : (ℚ ⊗[ℤ] ℤ) ≃ₗ[ℚ] ℚ where
  toFun := TensorProduct.rid ℤ ℚ
  invFun q := (TensorProduct.rid ℤ ℚ).symm q
  left_inv x := (TensorProduct.rid ℤ ℚ).left_inv x
  right_inv q := (TensorProduct.rid ℤ ℚ).right_inv q
  map_add' x y := (TensorProduct.rid ℤ ℚ).map_add x y
  map_smul' q x := by
    induction x using TensorProduct.inductionOn with
    | tmul r n =>
      change TensorProduct.rid ℤ ℚ ((q * r) ⊗ₜ[ℤ] n) = q * TensorProduct.rid ℤ ℚ (r ⊗ₜ[ℤ] n)
      simp only [TensorProduct.rid_tmul, zsmul_eq_mul]
      ring
    | add a b ha hb =>
      rw [smul_add, map_add, map_add, ha, hb, RingHom.id_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, mul_add]

/-- On any locally Noetherian scheme `X` with a unique underlying point (such as `Spec k` or
`Spec k ×_k Spec k`), evaluation at the unique point induces a canonical `ℚ`-linear isomorphism
`rationalChowGroup X 0 ≃ₗ[ℚ] ℚ`. -/
noncomputable def rationalChowGroupUniqueZeroEquiv (X : Scheme.{u}) [IsLocallyNoetherian X]
    [Unique X] : rationalChowGroup X 0 ≃ₗ[ℚ] ℚ :=
  (LinearEquiv.baseChange ℤ ℚ (ChowGroup X 0) ℤ
    (ChowGroup.equivIntOfUnique X).toIntLinearEquiv).trans ratTensorIntLinearEquiv

/-- On any locally Noetherian scheme `X` with a unique underlying point, `rationalChowGroup X m` is
a subsingleton for every `m ≠ 0`. -/
theorem subsingleton_rationalChowGroup_of_unique_of_ne_zero (X : Scheme.{u})
    [IsLocallyNoetherian X] [Unique X] {m : ℤ} (hm : m ≠ 0) :
    Subsingleton (rationalChowGroup X m) := by
  have hInt : Subsingleton (ChowGroup X m) := by
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · exact ChowGroup.subsingleton_of_neg X hneg
    · have hdim (x : X) : Order.height x = 0 :=
        Order.height_eq_zero.mpr fun y _ ↦ (Subsingleton.elim x y).le
      have hempty : pointsOfDimension X m = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          obtain ⟨n, hn, hnm⟩ := mem_pointsOfDimension.mp hx
          rw [hdim x] at hn
          norm_cast at hn
          omega
      have hbot : cyclesOfDimension X m = ⊥ :=
        eq_bot_iff.mpr fun c hc ↦ by
          ext x
          by_contra hx
          have hmem := mem_cyclesOfDimension_iff.mp hc (Function.mem_support.mpr hx)
          rw [hempty] at hmem
          exact hmem
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨α, rfl⟩ := cycleClass_surjective a
      obtain ⟨β, rfl⟩ := cycleClass_surjective b
      have hα : (α : AlgebraicCycle X ℤ) = 0 := AddSubgroup.mem_bot.mp (hbot ▸ α.2)
      have hβ : (β : AlgebraicCycle X ℤ) = 0 := AddSubgroup.mem_bot.mp (hbot ▸ β.2)
      rw [Subtype.ext (hα.trans hβ.symm)]
  refine ⟨fun x y ↦ ?_⟩
  have h0 : ∀ z : ℚ ⊗[ℤ] ChowGroup X m, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul q c => rw [Subsingleton.elim c 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [h0 x, h0 y]

namespace SmProj

/-- The rational fundamental cycle class `[X]_ℚ = 1 ⊗ [X] ∈ CH_{X.dim}(X)_ℚ` of a nonempty
integral smooth projective `k`-scheme `X`. -/
noncomputable def fundamentalRationalChowClass {k : Type u} [Field k] (X : SmProj k)
    [Nonempty X.scheme] [IsIntegral X.scheme] : rationalChowGroup X.scheme X.dim :=
  (1 : ℚ) ⊗ₜ[ℤ] cycleClass
    ⟨AlgebraicCycle.fundamentalCycle X.scheme,
      fundamentalCycle_mem_cyclesOfDimension k X.topologicalKrullDim_eq⟩

/-- **Nonvanishing of the rational fundamental cycle (under standard Lean axioms)**: on any nonempty
  integral smooth
projective `k`-scheme `X`, `[X]_ℚ ≠ 0` in `rationalChowGroup X.scheme X.dim`. -/
theorem fundamentalRationalChowClass_ne_zero {k : Type u} [Field k] (X : SmProj k)
    [Nonempty X.scheme] [IsIntegral X.scheme] :
    X.fundamentalRationalChowClass ≠ 0 := by
  have hrat_bot : RatEquiv X.scheme X.dim = ⊥ :=
    TauCeti.AlgebraicGeometry.LineBundleClass.ratEquiv_top_eq_bot k X.topologicalKrullDim_eq
  let c₀ : cyclesOfDimension X.scheme X.dim :=
    ⟨AlgebraicCycle.fundamentalCycle X.scheme,
      fundamentalCycle_mem_cyclesOfDimension k X.topologicalKrullDim_eq⟩
  have hgen_one : (c₀ : AlgebraicCycle X.scheme ℤ) (genericPoint X.scheme) = 1 := by
    change AlgebraicCycle.fundamentalCycle X.scheme (genericPoint X.scheme) = 1
    rw [AlgebraicCycle.fundamentalCycle_eq_primeCycle_of_isIntegral,
      AlgebraicCycle.primeCycle_apply_self]
  let f : ℤ →ₗ[ℤ] ChowGroup X.scheme X.dim :=
    LinearMap.toSpanSingleton ℤ (ChowGroup X.scheme X.dim) (cycleClass c₀)
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro n hn
    change n • cycleClass c₀ = 0 at hn
    rw [← map_zsmul, cycleClass_eq_zero_iff, hrat_bot, AddSubgroup.mem_bot] at hn
    have heval := congrArg (fun z : cyclesOfDimension X.scheme X.dim ↦
      (z : AlgebraicCycle X.scheme ℤ) (genericPoint X.scheme)) hn
    simpa [hgen_one] using heval
  have hflat : Function.Injective (LinearMap.lTensor ℚ f) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) f hf_inj
  have himg : LinearMap.lTensor ℚ f ((1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) = X.fundamentalRationalChowClass := by
    rw [LinearMap.lTensor_tmul]
    simp [f, c₀, fundamentalRationalChowClass]
  have hne : ((1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) ≠ (0 : ℚ ⊗[ℤ] ℤ) := fun h0 ↦ by
    have hrid := congrArg (TensorProduct.rid ℤ ℚ) h0
    simp only [TensorProduct.rid_tmul, one_smul, map_zero] at hrid
    exact one_ne_zero hrid
  rw [← himg]
  exact hflat.ne_iff.mpr hne

/-- Every nonempty integral smooth projective `k`-scheme `X` has a nontrivial top-dimensional
rational Chow group `CH_{X.dim}(X)_ℚ = CH^0(X)_ℚ`. -/
theorem nontrivial_rationalChowGroup_dim {k : Type u} [Field k] (X : SmProj k)
    [Nonempty X.scheme] [IsIntegral X.scheme] :
    Nontrivial (rationalChowGroup X.scheme X.dim) :=
  ⟨⟨X.fundamentalRationalChowClass, 0, X.fundamentalRationalChowClass_ne_zero⟩⟩

/-- Base-case (under standard Lean axioms) witness on `Spec k`: `CH_0(Spec k)_ℚ` is nontrivial while
  `CH_m(Spec k)_ℚ`
is a subsingleton for every `m ≠ 0`. -/
theorem rationalChowGroup_spec_sharpness (k : Type u) [Field k] :
    Nontrivial (rationalChowGroup (spec k).scheme 0) ∧
      ∀ m : ℤ, m ≠ 0 → Subsingleton (rationalChowGroup (spec k).scheme m) :=
  ⟨(rationalChowGroupUniqueZeroEquiv (spec k).scheme).symm.injective.nontrivial,
    fun _ hm ↦ subsingleton_rationalChowGroup_of_unique_of_ne_zero (spec k).scheme hm⟩

end SmProj

end RationalChowStandardLeanAxioms

/-! ### 4. Odd-Hypersurface Chow–Künneth Decompositions in Rigid Tensor Categories -/

section OddHypersurfaceChowKunneth

universe v₁ u₁

private lemma hasZeroObject_of_hasFiniteBiproducts {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] : HasZeroObject C :=
  ⟨⨁ (Fin.elim0 : Fin 0 → C),
    ⟨fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ biproduct.hom_ext' _ _ fun i ↦ i.elim0⟩⟩,
     fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ biproduct.hom_ext _ _ fun i ↦ i.elim0⟩⟩⟩⟩

/-- An object `X` admits an *odd-hypersurface Chow–Künneth decomposition* relative to a
`TateLineBundle` `T` if it decomposes as `X ≅ P ⊞ ⨁ j, T.line (twists j)` where some positive
symmetrizer of the primitive middle summand `P` is numerically trivial. -/
def HasOddHypersurfaceChowKunneth {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℚ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C] [RigidCategory C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] (T : TateLineBundle C) (X : C) : Prop :=
  ∃ (P : C) (k : ℕ) (twists : Fin k → ℤ),
    Nonempty (X ≅ P ⊞ ⨁ (fun j : Fin k ↦ T.line (twists j))) ∧
      ∃ m : ℕ, 0 < m ∧
        TauCeti.symmetrizer P m ∈
          (PaperLib.CategoryTheory.negligibleIdeal C).hom
            (TauCeti.tensorPow P m) (TauCeti.tensorPow P m)

/-- Definitional unfolding of `AlgebraicGeometry.HasOddHypersurfaceChowKunneth`. -/
theorem hasOddHypersurfaceChowKunneth_def {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [Linear ℚ C] [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C]
    [RigidCategory C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    (T : TateLineBundle C) (X : C) :
    HasOddHypersurfaceChowKunneth T X ↔
      ∃ (P : C) (k : ℕ) (twists : Fin k → ℤ),
        Nonempty (X ≅ P ⊞ ⨁ (fun j : Fin k ↦ T.line (twists j))) ∧
          ∃ m : ℕ, 0 < m ∧
            TauCeti.symmetrizer P m ∈
              (PaperLib.CategoryTheory.negligibleIdeal C).hom
                (TauCeti.tensorPow P m) (TauCeti.tensorPow P m) :=
  Iff.rfl

/-- When `X` is Kimura finite-dimensional and satisfies `HasOddHypersurfaceChowKunneth T X`, its
primitive middle summand `P` is oddly finite-dimensional (by retract closure and conservativity
lifting of the numerically trivial symmetrizer). -/
theorem HasOddHypersurfaceChowKunneth.isOddlyFiniteDim_primitive {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [Linear ℚ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℚ C]
    [SymmetricCategory C] [RigidCategory C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    [IsIdempotentComplete C] {T : TateLineBundle C} {X : C}
    (hCK : HasOddHypersurfaceChowKunneth T X) (hX : TauCeti.IsKimuraFiniteDim X) :
    ∃ (P : C) (k : ℕ) (twists : Fin k → ℤ),
      Nonempty (X ≅ P ⊞ ⨁ (fun j : Fin k ↦ T.line (twists j))) ∧
        TauCeti.IsOddlyFiniteDim P := by
  have : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts
  obtain ⟨P, k, twists, ⟨e⟩, m, hm, hsym⟩ := hCK
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
  have hP_kim : TauCeti.IsKimuraFiniteDim P :=
    hX.of_retract ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
  exact ⟨P, k, twists, ⟨e⟩,
    TauCeti.isOddlyFiniteDim_of_symmetrizer_mem_negligibleIdeal hP_kim hsym⟩

end OddHypersurfaceChowKunneth

end AlgebraicGeometry
