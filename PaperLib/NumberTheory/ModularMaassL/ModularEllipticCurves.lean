module

public import PaperLib.AlgebraicGeometry.AbelianVariety.GL2Type
public import PaperLib.AlgebraicGeometry.ModularCurve.AnalyticGenus
public import PaperLib.AlgebraicGeometry.ModularCurve.CoarseModuli
public import PaperLib.AlgebraicGeometry.ModularCurve.DiamondDegeneracy.Degeneracy
public import PaperLib.AlgebraicGeometry.ModularCurve.DiamondDegeneracy.Diamond
public import PaperLib.NumberTheory.FaltingsMordell.GaloisIsogeny
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.UniversalProperty
public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
public import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime

import PaperLib.AlgebraicGeometry.AbelianVariety.EtaleIsogeny
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Modular Curves, Rational Tate Endomorphism Actions, and Elliptic Curve Isogenies

Connects algebraic moduli schemes of elliptic curves with rational $\ell$-adic Tate endomorphism
actions, Eichler--Shimura Frobenius compatibility predicates, differential Manin scaling laws, and
isogeny arithmetic of elliptic curves over `ℚ` under standard Lean axioms:

1. **Coarse moduli schemes $Y_1(N)_B$, diamond quotients $Y_0(N)_B$, the $j$-line $\mathbb{A}^1_B$,
   and level-$1$ compactification $\mathbb{P}^1_K$**.
2. **Rational $\ell$-adic Tate endomorphism action and Eichler--Shimura Frobenius compatibility**:
   covariant `ℚ`-algebra action `AbelianVariety.ratEndTateAlgHom`, elliptic rational endomorphism
   field `ℚ`, product non-simplicity, and the local Eichler--Shimura Frobenius compatibility
   predicate `IsShimuraFrobeniusCompatible`.
3. **Isogeny equivalences, Manin differential constants, strong multiplicity one, and good
   reduction**: affine/abelian-variety isogeny equivalence, pullback differential constants and
   Manin scaling, quadratic-twist non-isogeny at `j = 1728`, strong-multiplicity-one newform
   identification, and a non-degenerate good-reduction witness outside `2` over `ℚ`.

## References

- P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Modular Functions of
  One Variable II, Lecture Notes in Math. 349, Springer, 1973, 143–316.
- N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985.
- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer GTM 106, 2009.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open UpperHalfPlane ValuativeRel

universe u

/-! ### 1. Coarse Moduli Schemes $Y_1(N)_B$, Diamond Quotient $Y_0(N)_B$, and the $j$-Line -/

namespace ModularCurve

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ModuliProblem
open AlgebraicGeometry.EllObj TauCeti.AlgebraicGeometry.EllObj
open TauCeti.AlgebraicGeometry.AbelianVariety

section FineAndCoarseYOne

variable (B : Scheme.{u}) (N : ℕ) [NeZero N]

/-- Canonical classifying family of Drinfeld `[Γ₁(N)]`-structures into `Y₁(N)_B` (`4 ≤ N`
invertible on `B`). -/
def yOneClassifyingFamily (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    (gammaOne B N).ClassifyingFamily (EllObj.yOne B N).structureMap :=
  representableClassifyingFamily (gammaOneRepresentableBy (B := B) (hN := hN) h4)

/-- Definitional unfolding of `yOneClassifyingFamily`. -/
theorem yOneClassifyingFamily_def (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    yOneClassifyingFamily B N hN h4 =
      representableClassifyingFamily (gammaOneRepresentableBy (B := B) (hN := hN) h4) := by rfl

@[simp, grind =]
theorem yOneClassifyingFamily_toSchemeHom (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N)
    {X : EllObj B} (α : (gammaOne B N).obj (op X)) :
    (yOneClassifyingFamily B N hN h4).toSchemeHom α =
      ((gammaOneRepresentableBy (B := B) (hN := hN) h4).homEquiv.symm α).base := by
  rw [yOneClassifyingFamily_def, representableClassifyingFamily_toSchemeHom]

/-- For `4 ≤ N` invertible on `B`, `Y₁(N)_B` is a coarse moduli scheme for `[Γ₁(N)]`. -/
theorem isCoarseModuli_yOne (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    IsCoarseModuli (yOneClassifyingFamily B N hN h4) :=
  isCoarseModuli_representable (gammaOneRepresentableBy (B := B) (hN := hN) h4)

/-- Over an affine base `B` on which `4 ≤ N` is invertible, `Y₁(N)_B` is affine, smooth, and
coarse moduli for `[Γ₁(N)]`. -/
theorem yOne_affine_smooth_coarseModuli [IsAffine B]
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    IsAffine (EllObj.yOne B N).base ∧ Smooth (EllObj.yOne B N).structureMap ∧
      IsCoarseModuli (yOneClassifyingFamily B N hN h4) :=
  ⟨EllObj.isAffine_yOne_base B N hN, EllObj.smooth_yOne_structureMap B N hN h4,
    isCoarseModuli_yOne B N hN h4⟩

end FineAndCoarseYOne

section CoarseY0Diamond

/-- Global coordinate ring `Γ(Y₁(N)_B, ⊤)` wrapped as a dedicated carrier for the `(ZMod N)ˣ`
diamond `MulSemiringAction` (`4 ≤ N`). -/
structure YOneCoordRing (B : Scheme.{u}) (N : ℕ) [NeZero N] : Type u where
  /-- Underlying global section in `Γ((yOne B N).base, ⊤)`. -/
  val : Γ((yOne B N).base, ⊤)

@[ext] theorem YOneCoordRing.ext {B : Scheme.{u}} {N : ℕ} [NeZero N] {x y : YOneCoordRing B N}
    (h : x.val = y.val) : x = y := by cases x; cases y; congr

/-- Underlying bijection `YOneCoordRing B N ≃ Γ((yOne B N).base, ⊤)`. -/
abbrev yOneCoordEquiv (B : Scheme.{u}) (N : ℕ) [NeZero N] :
    YOneCoordRing B N ≃ Γ((yOne B N).base, ⊤) :=
  ⟨YOneCoordRing.val, YOneCoordRing.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Commutative ring structure on `YOneCoordRing B N` transported from `Γ((yOne B N).base, ⊤)`. -/
instance instCommRingYOneCoordRing (B : Scheme.{u}) (N : ℕ) [NeZero N] :
    CommRing (YOneCoordRing B N) := (yOneCoordEquiv B N).commRing

/-- Canonical ring isomorphism `YOneCoordRing B N ≃+* Γ((yOne B N).base, ⊤)`. -/
def yOneCoordRingEquiv (B : Scheme.{u}) (N : ℕ) [NeZero N] :
    YOneCoordRing B N ≃+* Γ((yOne B N).base, ⊤) := (yOneCoordEquiv B N).ringEquiv

@[simp, grind =] theorem yOneCoordRingEquiv_apply (B : Scheme.{u}) (N : ℕ) [NeZero N]
    (x : YOneCoordRing B N) : yOneCoordRingEquiv B N x = x.val := by rfl

@[simp, grind =] theorem yOneCoordRingEquiv_symm_val (B : Scheme.{u}) (N : ℕ) [NeZero N]
    (s : Γ((yOne B N).base, ⊤)) : ((yOneCoordRingEquiv B N).symm s).val = s := by rfl

/-- `Γ(B, ⊤)`-algebra structure on `YOneCoordRing B N` induced by `(yOne B N).structureMap`. -/
instance instAlgebraBaseYOneCoordRing (B : Scheme.{u}) (N : ℕ) [NeZero N] :
    Algebra Γ(B, ⊤) (YOneCoordRing B N) :=
  ((yOneCoordRingEquiv B N).symm.toRingHom.comp (yOne B N).structureMap.appTop.hom).toAlgebra

private lemma yOneDiamondBase_one (B : Scheme.{u}) (N : ℕ) [NeZero N] (h4 : 4 ≤ N) :
    ((yOneDiamondAction B h4 1).asIso.hom).base = 𝟙 (yOne B N).base := by
  rw [map_one, Aut.one_asIso, Iso.refl_hom, EllObj.id_base]

private lemma yOneDiamondBase_mul (B : Scheme.{u}) (N : ℕ) [NeZero N] (h4 : 4 ≤ N)
    (u v : (ZMod N)ˣ) :
    ((yOneDiamondAction B h4 (.op (u * v))).asIso.hom).base =
      ((yOneDiamondAction B h4 (.op u)).asIso.hom).base ≫
        ((yOneDiamondAction B h4 (.op v)).asIso.hom).base := by
  have hmul : (yOneDiamondAction B h4 (.op (u * v))).asIso.hom =
      (yOneDiamondAction B h4 (.op u)).asIso.hom ≫ (yOneDiamondAction B h4 (.op v)).asIso.hom := by
    rw [MulOpposite.op_mul, map_mul, Aut.mul_asIso, Iso.trans_hom]
  exact congrArg EllObj.Hom.base hmul

private lemma yOneDiamondBase_structureMap (B : Scheme.{u}) (N : ℕ) [NeZero N] (h4 : 4 ≤ N)
    (u : (ZMod N)ˣ) :
    ((yOneDiamondAction B h4 (.op u)).asIso.hom).base ≫ (yOne B N).structureMap =
      (yOne B N).structureMap :=
  ((yOneDiamondAction B h4 (.op u)).asIso.hom).base_structureMap

/-- Diamond `(ZMod N)ˣ`-action by ring automorphisms on `YOneCoordRing B N` (`4 ≤ N`). -/
instance instMulSemiringActionUnitsYOneCoordRing (B : Scheme.{u}) (N : ℕ) [NeZero N]
    [Fact (4 ≤ N)] : MulSemiringAction (ZMod N)ˣ (YOneCoordRing B N) where
  smul u x := ⟨((yOneDiamondAction B Fact.out (.op u)).asIso.hom).base.appTop x.val⟩
  one_smul x := YOneCoordRing.ext <| by
    change ((yOneDiamondAction B Fact.out 1).asIso.hom).base.appTop x.val = x.val
    rw [yOneDiamondBase_one, Scheme.Hom.id_appTop, CommRingCat.id_apply]
  mul_smul u v x := YOneCoordRing.ext <| by
    change ((yOneDiamondAction B Fact.out (.op (u * v))).asIso.hom).base.appTop x.val = _
    rw [yOneDiamondBase_mul, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]; rfl
  smul_zero u := YOneCoordRing.ext (map_zero _)
  smul_add u x y := YOneCoordRing.ext (map_add _ x.val y.val)
  smul_one u := YOneCoordRing.ext (map_one _)
  smul_mul u x y := YOneCoordRing.ext (map_mul _ x.val y.val)

/-- Compatibility of `(ZMod N)ˣ` diamond action on `YOneCoordRing B N` with `Γ(B, ⊤)`-scalars. -/
instance instSMulCommClassBaseYOneCoordRing (B : Scheme.{u}) (N : ℕ) [NeZero N] [Fact (4 ≤ N)] :
    SMulCommClass (ZMod N)ˣ Γ(B, ⊤) (YOneCoordRing B N) where
  smul_comm u r x := YOneCoordRing.ext <| by
    change ((yOneDiamondAction B Fact.out (.op u)).asIso.hom).base.appTop
        ((yOne B N).structureMap.appTop r * x.val) =
      (yOne B N).structureMap.appTop r *
        ((yOneDiamondAction B Fact.out (.op u)).asIso.hom).base.appTop x.val
    rw [map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, yOneDiamondBase_structureMap]

/-- The coarse modular curve scheme `Y₀(N)_B := Y₁(N)_B / (ℤ/Nℤ)ˣ` (`4 ≤ N`). -/
abbrev coarseY0 (B : Scheme.{u}) (N : ℕ) [NeZero N] (h4 : 4 ≤ N) : Scheme.{u} :=
  have : Fact (4 ≤ N) := ⟨h4⟩
  TauCeti.AffineInvariantQuotient.quotient (YOneCoordRing B N) (ZMod N)ˣ

/-- Definitional unfolding of `coarseY0`. -/
theorem coarseY0_def (B : Scheme.{u}) (N : ℕ) [NeZero N] (h4 : 4 ≤ N) :
    coarseY0 B N h4 = (have : Fact (4 ≤ N) := ⟨h4⟩
      TauCeti.AffineInvariantQuotient.quotient (YOneCoordRing B N) (ZMod N)ˣ) := rfl

private def yOneToSpecCoordRing (B : Scheme.{u}) (N : ℕ) [NeZero N] :
    (yOne B N).base ⟶ Spec (.of (YOneCoordRing B N)) :=
  (yOne B N).base.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (yOneCoordRingEquiv B N).toRingHom)

/-- Canonical diamond quotient morphism `Y₁(N)_B ⟶ Y₀(N)_B` (`4 ≤ N`). -/
def yOneToCoarseY0 (B : Scheme.{u}) (N : ℕ) [NeZero N] (h4 : 4 ≤ N) :
    (yOne B N).base ⟶ coarseY0 B N h4 :=
  have : Fact (4 ≤ N) := ⟨h4⟩
  yOneToSpecCoordRing B N ≫ TauCeti.AffineInvariantQuotient.projection (YOneCoordRing B N) (ZMod N)ˣ

/-- Definitional unfolding of `yOneToCoarseY0`. -/
theorem yOneToCoarseY0_def (B : Scheme.{u}) (N : ℕ) [NeZero N] (h4 : 4 ≤ N) :
    yOneToCoarseY0 B N h4 = (have : Fact (4 ≤ N) := ⟨h4⟩
      ((yOne B N).base.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (yOneCoordRingEquiv B N).toRingHom)) ≫
        TauCeti.AffineInvariantQuotient.projection (YOneCoordRing B N) (ZMod N)ˣ) := by
  rw [yOneToCoarseY0, yOneToSpecCoordRing]

private lemma toSpecCoordRing_specComap_yOne (B : Scheme.{u}) (N : ℕ) [NeZero N] [Fact (4 ≤ N)]
    (u : (ZMod N)ˣ) :
    ((yOneDiamondAction B Fact.out (.op u)).asIso.hom).base ≫ yOneToSpecCoordRing B N =
      yOneToSpecCoordRing B N ≫
        TauCeti.AffineInvariantQuotient.specComap (YOneCoordRing B N) (ZMod N)ˣ u := by
  dsimp only [yOneToSpecCoordRing]
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, Category.assoc,
    TauCeti.AffineInvariantQuotient.specComap_def, ← Spec.map_comp, ← Spec.map_comp]
  congr 2

/-- Diamond invariance of the projection `Y₁(N)_B ⟶ Y₀(N)_B`. -/
@[reassoc (attr := simp)]
theorem yOneDiamond_comp_yOneToCoarseY0 (B : Scheme.{u}) (N : ℕ) [NeZero N] (h4 : 4 ≤ N)
    (u : (ZMod N)ˣ) :
    ((yOneDiamondAction B h4 (.op u)).asIso.hom).base ≫ yOneToCoarseY0 B N h4 =
      yOneToCoarseY0 B N h4 := by
  have : Fact (4 ≤ N) := ⟨h4⟩
  rw [yOneToCoarseY0, reassoc_of% toSpecCoordRing_specComap_yOne,
    TauCeti.AffineInvariantQuotient.specComap_projection]

private lemma yOneDiamond_comp_degeneracy_toCoarseY0 (B : Scheme.{u}) (N : ℕ) [NeZero N]
    {M : ℕ} [NeZero M] (h4 : 4 ≤ M) (h : M ∣ N) (u : (ZMod N)ˣ) :
    ((yOneDiamondAction B (le_trans h4 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h))
        (.op u)).asIso.hom).base ≫ (yOneDegeneracy B h4 h).base ≫ yOneToCoarseY0 B M h4 =
      (yOneDegeneracy B h4 h).base ≫ yOneToCoarseY0 B M h4 := by
  have heq := congrArg EllObj.Hom.base (yOneDiamondAction_hom_comp_yOneDegeneracy B h4 h u).symm
  rw [EllObj.comp_base, EllObj.comp_base] at heq
  rw [← Category.assoc, heq, Category.assoc, yOneDiamond_comp_yOneToCoarseY0]

section OverAffineBase

variable (B : Scheme.{u}) [IsAffine B] (N : ℕ) [NeZero N]

private lemma isIso_yOneToSpecCoordRing (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    IsIso (yOneToSpecCoordRing B N) := by
  have : IsAffine (yOne B N).base := isAffine_yOne_base B N hN
  let eRing : CommRingCat.of (YOneCoordRing B N) ≅ Γ((yOne B N).base, ⊤) :=
    (yOneCoordRingEquiv B N).toCommRingCatIso
  exact IsIso.comp_isIso' inferInstance (inferInstanceAs (IsIso (Spec.map eRing.hom)))

/-- Over an affine base `B` on which `N ≥ 4` is invertible, `yOneToCoarseY0` is surjective. -/
theorem surjective_yOneToCoarseY0 (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    Surjective (yOneToCoarseY0 B N h4) := by
  have : Fact (4 ≤ N) := ⟨h4⟩; have := isIso_yOneToSpecCoordRing B N hN
  rw [yOneToCoarseY0]
  exact ⟨(Surjective.surj (f := TauCeti.AffineInvariantQuotient.projection
    (YOneCoordRing B N) (ZMod N)ˣ)).comp (Surjective.surj (f := yOneToSpecCoordRing B N))⟩

/-- Over an affine base `B` on which `N ≥ 4` is invertible, `yOneToCoarseY0` is an epimorphism. -/
theorem epi_yOneToCoarseY0 (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    Epi (yOneToCoarseY0 B N h4) := by
  have : Fact (4 ≤ N) := ⟨h4⟩; have := isIso_yOneToSpecCoordRing B N hN
  rw [yOneToCoarseY0]; exact epi_comp _ _

/-- Over an affine base `B` on which `N ≥ 4` is invertible, `yOneToCoarseY0` is finite. -/
theorem isFinite_yOneToCoarseY0 (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    IsFinite (yOneToCoarseY0 B N h4) := by
  have : Fact (4 ≤ N) := ⟨h4⟩; have : IsAffine (yOne B N).base := isAffine_yOne_base B N hN
  have := smooth_yOne_structureMap B N hN h4; have := isIso_yOneToSpecCoordRing B N hN
  let eY := asIso (yOne B N).base.toSpecΓ
  have hSpecMap : LocallyOfFiniteType (Spec.map (yOne B N).structureMap.appTop) := by
    have heq : Spec.map (yOne B N).structureMap.appTop =
        eY.inv ≫ (yOne B N).structureMap ≫ B.toSpecΓ := by
      rw [Iso.eq_inv_comp]; exact (Scheme.toSpecΓ_naturality (yOne B N).structureMap).symm
    rw [heq]
    exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance
      (MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance inferInstance)
  have hft : RingHom.FiniteType (yOne B N).structureMap.appTop.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hSpecMap
  have : Algebra.FiniteType Γ(B, ⊤) (YOneCoordRing B N) := by
    let : Algebra Γ(B, ⊤) Γ((yOne B N).base, ⊤) := (yOne B N).structureMap.appTop.hom.toAlgebra
    exact Algebra.FiniteType.equiv hft { (yOneCoordRingEquiv B N).symm with commutes' _ := rfl }
  rw [yOneToCoarseY0]
  exact MorphismProperty.comp_mem @IsFinite _ _ inferInstance
    (TauCeti.AffineInvariantQuotient.isFinite_projection_of_finiteType
      (YOneCoordRing B N) (ZMod N)ˣ Γ(B, ⊤))

/-- Universal categorical quotient property of `coarseY0` in the category of all schemes. -/
theorem existsUnique_desc_coarseY0 (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N)
    {X : Scheme.{u}} (f : (yOne B N).base ⟶ X)
    (hf : ∀ u : (ZMod N)ˣ, ((yOneDiamondAction B h4 (.op u)).asIso.hom).base ≫ f = f) :
    ∃! h : coarseY0 B N h4 ⟶ X, yOneToCoarseY0 B N h4 ≫ h = f := by
  have : Fact (4 ≤ N) := ⟨h4⟩; have := isIso_yOneToSpecCoordRing B N hN
  let e : (yOne B N).base ≅ Spec (.of (YOneCoordRing B N)) := asIso (yOneToSpecCoordRing B N)
  have hf' : ∀ u : (ZMod N)ˣ,
      TauCeti.AffineInvariantQuotient.specComap (YOneCoordRing B N) (ZMod N)ˣ u ≫
        (e.inv ≫ f) = e.inv ≫ f := fun u ↦ by
    apply (cancel_epi e.hom).mp
    have he : e.hom = yOneToSpecCoordRing B N := rfl
    rw [← Category.assoc, he, ← toSpecCoordRing_specComap_yOne B N u, ← he]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hf u]
  obtain ⟨h, hh, huniq⟩ :=
    TauCeti.AffineInvariantQuotient.existsUnique_desc_of_finite (e.inv ≫ f) hf'
  refine ⟨h, ?_, fun h' hh' ↦ huniq h' ?_⟩
  · dsimp only; rw [yOneToCoarseY0, Category.assoc, hh]; exact e.hom_inv_id_assoc f
  · apply (cancel_epi e.hom).mp
    have he : e.hom = yOneToSpecCoordRing B N := rfl
    have hcomp : yOneToSpecCoordRing B N ≫
        TauCeti.AffineInvariantQuotient.projection (YOneCoordRing B N) (ZMod N)ˣ =
        yOneToCoarseY0 B N h4 := rfl
    rw [← Category.assoc, he, hcomp, hh', ← he, e.hom_inv_id_assoc]

/-- Descended `B`-structure morphism `Y₀(N)_B ⟶ B` of `coarseY0 B N h4`. -/
def coarseY0StructureMap (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    coarseY0 B N h4 ⟶ B :=
  (existsUnique_desc_coarseY0 B N hN h4 (yOne B N).structureMap
    (yOneDiamondBase_structureMap B N h4)).choose

@[reassoc (attr := simp)]
theorem yOneToCoarseY0_coarseY0StructureMap (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (h4 : 4 ≤ N) :
    yOneToCoarseY0 B N h4 ≫ coarseY0StructureMap B N hN h4 = (yOne B N).structureMap :=
  (existsUnique_desc_coarseY0 B N hN h4 (yOne B N).structureMap
    (yOneDiamondBase_structureMap B N h4)).choose_spec.1

/-- Domain-valued points of `coarseY0` are `(ZMod N)ˣ`-orbits of points of `Y₁(N)_B`. -/
theorem yOneToCoarseY0_comp_eq_iff (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N)
    {K : Type u} [CommRing K] [IsDomain K] (x₁ x₂ : Spec (.of K) ⟶ (yOne B N).base) :
    x₁ ≫ yOneToCoarseY0 B N h4 = x₂ ≫ yOneToCoarseY0 B N h4 ↔
      ∃ u : (ZMod N)ˣ, x₁ ≫ ((yOneDiamondAction B h4 (.op u)).asIso.hom).base = x₂ := by
  have : Fact (4 ≤ N) := ⟨h4⟩; have := isIso_yOneToSpecCoordRing B N hN
  refine ⟨fun h ↦ ?_, fun ⟨u, h⟩ ↦ by subst h; rw [Category.assoc, yOneDiamond_comp_yOneToCoarseY0]⟩
  rw [yOneToCoarseY0, ← Category.assoc, ← Category.assoc] at h
  obtain ⟨u, hu⟩ :=
    TauCeti.AffineInvariantQuotient.exists_comp_specComap_eq (YOneCoordRing B N) (ZMod N)ˣ h
  refine ⟨u, (cancel_mono (yOneToSpecCoordRing B N)).mp ?_⟩
  rw [Category.assoc, toSpecCoordRing_specComap_yOne, ← Category.assoc, hu]

/-- Coarse level-degeneracy morphism `Y₀(N)_B ⟶ Y₀(M)_B` (`4 ≤ M`, `M ∣ N`). -/
def coarseY0Degeneracy {M : ℕ} [NeZero M] (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (h4 : 4 ≤ M) (h : M ∣ N) :
    coarseY0 B N (le_trans h4 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h)) ⟶
      coarseY0 B M h4 :=
  (existsUnique_desc_coarseY0 B N hN _ ((yOneDegeneracy B h4 h).base ≫ yOneToCoarseY0 B M h4)
    (yOneDiamond_comp_degeneracy_toCoarseY0 B N h4 h)).choose

@[reassoc (attr := simp)]
theorem yOneToCoarseY0_coarseY0Degeneracy {M : ℕ} [NeZero M]
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ M) (h : M ∣ N) :
    yOneToCoarseY0 B N (le_trans h4 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h)) ≫
      coarseY0Degeneracy B N hN h4 h = (yOneDegeneracy B h4 h).base ≫ yOneToCoarseY0 B M h4 :=
  (existsUnique_desc_coarseY0 B N hN _ ((yOneDegeneracy B h4 h).base ≫ yOneToCoarseY0 B M h4)
    (yOneDiamond_comp_degeneracy_toCoarseY0 B N h4 h)).choose_spec.1

end OverAffineBase

end CoarseY0Diamond

section NonRigidityGammaZero

private def ratWitnessWeierstrass : WeierstrassCurve (AlgebraicClosure ℚ) := ⟨0, 0, 0, -1, 1⟩

private instance instIsEllipticRatWitness : ratWitnessWeierstrass.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [ratWitnessWeierstrass, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private lemma locallyOfFiniteType_of_lfp {A B : Scheme.{u}} (f : A ⟶ B)
    [LocallyOfFinitePresentation f] : LocallyOfFiniteType f := inferInstance

/-- Non-rigidity of `[Γ₀(N)]` at every level `N ≥ 1` over `Spec ℚ`: the negation involution `[-1]`
preserves every cyclic subgroup `⟨P⟩ = ⟨-P⟩` while acting nontrivially on elliptic curves, so
`Y₀(N)` is a coarse (never fine) moduli scheme for all `N ≥ 1`. -/
theorem not_isRigid_gammaZero_spec_rat (N : ℕ) [NeZero N] :
    ¬ (gammaZero (Spec (.of ℚ)) N).IsRigid := by
  intro hR
  let K := AlgebraicClosure ℚ; let W := ratWitnessWeierstrass
  let X : EllObj (Spec (.of ℚ)) := ⟨Spec (.of K), Spec.algebraMap ℚ K, W.toEllipticCurveGeom⟩
  have hneg_ne : negEnd X ≠ 𝟙 X := fun h ↦ by
    have heq : W.toAffine.Equation 0 1 := by
      rw [WeierstrassCurve.Affine.equation_iff]; norm_num [W, ratWitnessWeierstrass]
    have hp : W.projModelAffinePoint heq ≫ W.projModelNeg = W.projModelAffinePoint heq := by
      have := congrArg (fun f ↦ W.projModelAffinePoint heq ≫
        (WeierstrassCurve.toEllipticCurveGeomIso W).inv ≫ f ≫
          (WeierstrassCurve.toEllipticCurveGeomIso W).hom) (congrArg EllObj.Hom.total h)
      simpa [X, W, WeierstrassCurve.neg_toEllipticCurveGeomIso_hom] using this
    rw [WeierstrassCurve.projModelAffinePoint_projModelNeg,
      WeierstrassCurve.projModelAffinePoint_inj] at hp
    norm_num [W, ratWitnessWeierstrass, WeierstrassCurve.Affine.negY] at hp
  have hN_rat : ∀ b : (Spec (.of ℚ) : Scheme), (N : (Spec (.of ℚ)).residueField b) ≠ 0 :=
    fun b ↦ Spec.natCast_residueField_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)) b
  let D := gammaOneNaiveRelRepData (B := Spec (.of ℚ)) (N := N)
  have hl := hasProperty_lfp_gammaOneNaiveRelRepData (B := Spec (.of ℚ)) (M := N) hN_rat
  have hs := hasProperty_surjective_gammaOneNaiveRelRepData (B := Spec (.of ℚ)) (N := N) hN_rat
  let π : (D.rep X).left ⟶ Spec (.of K) := (D.rep X).hom
  have hlfp : LocallyOfFinitePresentation π := D.hasProperty_iff.mp hl X
  have : LocallyOfFiniteType π := locallyOfFiniteType_of_lfp π
  have hsurj : Surjective π := D.hasProperty_iff.mp hs X
  obtain ⟨y, -⟩ := Surjective.surj (f := π) (IsLocalRing.closedPoint K)
  obtain ⟨s, hsπ, -⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem π ⟨y, trivial⟩
  let k : Over.mk (𝟙 X.base) ⟶ D.rep X := Over.homMk s (by simpa [X, π] using hsπ)
  let α_naive : (gammaOneNaive (Spec (.of ℚ)) N).obj (op X) :=
    (gammaOneNaive (Spec (.of ℚ)) N).map (EllObj.isoBaseChange (𝟙 X)).hom.op
      ((D.representableBy X).homEquiv k)
  let α_one : (gammaOne (Spec (.of ℚ)) N).obj (op X) :=
    inv ((gammaOneToGammaOneNaive (Spec (.of ℚ)) N hN_rat).app (op X)) α_naive
  let α_zero : (gammaZero (Spec (.of ℚ)) N).obj (op X) :=
    (gammaOneToGammaZero (Spec (.of ℚ)) N).app (op X) α_one
  have hfix : (gammaZero (Spec (.of ℚ)) N).map (negEnd X).op α_zero = α_zero := by
    have hnat := ConcreteCategory.congr_hom
      ((gammaOneToGammaZero (Spec (.of ℚ)) N).naturality (negEnd X).op) α_one
    simp only [comp_apply] at hnat
    dsimp only [α_zero]; rw [← hnat]
    apply (gammaZeroEquiv X).injective; apply Subtype.ext
    rw [gammaZeroEquiv_gammaOneToGammaZero_app, gammaZeroEquiv_gammaOneToGammaZero_app]
    let _ : Group (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) := Hom.group
    let P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap := (gammaOneEquiv X α_one).1
    have hP : X.curve.IsOfExactOrder P N := (gammaOneEquiv X α_one).2
    have hpull : (gammaOneEquiv X ((gammaOne (Spec (.of ℚ)) N).map (negEnd X).op α_one)).1 =
        P⁻¹ := by
      rw [gammaOneEquiv_map]; symm
      rw [EllipticCurveGeom.eq_pointsPullback_iff, negEnd_total, negEnd_base, Category.id_comp,
        EllipticCurveGeom.hom_inv_left, Category.assoc, EllipticCurveGeom.neg_neg]; simp [P]
    have hpow : P⁻¹ = P ^ ((-1 : (ZMod N)ˣ) : ZMod N).val := by
      have hord : P ^ N = 1 := hP.pow_eq_one
      rcases eq_or_ne N 1 with rfl | hN1
      · have hval : ((-1 : (ZMod 1)ˣ) : ZMod 1).val = 0 := by decide
        rw [hval, _root_.pow_zero]; rw [pow_one] at hord; rw [hord, inv_one]
      · have hN0 : N ≠ 0 := NeZero.ne N; have : Fact (1 < N) := ⟨by omega⟩
        have hval : ((-1 : (ZMod N)ˣ) : ZMod N).val = N - 1 := by
          change (-1 : ZMod N).val = N - 1
          rw [ZMod.neg_val, ZMod.val_one, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 one_ne_zero]
        rw [hval]; apply mul_left_cancel (a := P)
        rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hN0), hord]
    rw [hpull, hpow]
    exact EllipticCurveGeom.multiplesDivisor_pow_unit X.curve hP.pow_eq_one (-1 : (ZMod N)ˣ)
  exact hneg_ne ((isRigid_iff _).mp hR (negEnd X) (negEnd_base X) α_zero hfix)

end NonRigidityGammaZero

section JLineAndLevelOne

/-- The affine $j$-line `Y(1)_B := 𝔸(PUnit; B)` over a base scheme `B`. -/
abbrev coarseY1 (B : Scheme.{u}) : Scheme.{u} := 𝔸(PUnit.{u + 1}; B)

/-- Definitional unfolding of `coarseY1`. -/
theorem coarseY1_def (B : Scheme.{u}) : coarseY1 B = 𝔸(PUnit.{u + 1}; B) := rfl

/-- Canonical classifying family `(E/S) ↦ j(E)` from `[Γ(1)]` to `coarseY1 B = 𝔸(PUnit; B)`. -/
def jLineClassifyingFamily (B : Scheme.{u}) :
    (𝟙_ (ModuliProblem B)).ClassifyingFamily (coarseY1 B ↘ B) where
  toSchemeHom {X} _ := AffineSpace.homOfVector X.structureMap (fun _ : PUnit.{u + 1} ↦ X.curve.j)
  comp_structureMap _ := AffineSpace.homOfVector_over _ _
  naturality f _ := by
    rw [AffineSpace.comp_homOfVector, f.base_structureMap]; congr 1; funext _
    exact (EllipticCurveGeom.appTop_j_of_isPullback f.isPullback f.zero_total).symm

@[simp, grind =]
theorem jLineClassifyingFamily_toSchemeHom (B : Scheme.{u}) {X : EllObj B}
    (α : (𝟙_ (ModuliProblem B)).obj (op X)) :
    (jLineClassifyingFamily B).toSchemeHom α =
      AffineSpace.homOfVector X.structureMap (fun _ : PUnit.{u + 1} ↦ X.curve.j) := by
  rw [jLineClassifyingFamily]

/-- Over any `B` and field `K`, every `K`-point of `coarseY1 B` is realized by an elliptic curve. -/
theorem surjective_toHom_jLineClassifyingFamily (B : Scheme.{u}) {K : Type u} [Field K]
    (xB : Spec (.of K) ⟶ B) :
    Function.Surjective (ModuliClass.toHom (sB := xB) (jLineClassifyingFamily B)) := by
  classical
  rintro ⟨f, hfB⟩
  let j₀ : K := (Scheme.ΓSpecIso (.of K)).hom (f.appTop (AffineSpace.coord B PUnit.unit))
  refine ⟨ModuliClass.mk (WeierstrassCurve.ofJ j₀).toEllipticCurveGeom PUnit.unit, Subtype.ext ?_⟩
  rw [ModuliClass.toHom_mk_coe, jLineClassifyingFamily_toSchemeHom]
  refine AffineSpace.hom_ext ((AffineSpace.homOfVector_over _ _).trans hfB.symm) fun i ↦ ?_
  cases i
  rw [AffineSpace.homOfVector_appTop_coord, WeierstrassCurve.j_toEllipticCurveGeom,
    WeierstrassCurve.ofJ_j]
  exact Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of K)) _

private lemma moduliClass_mk_eq_of_schemeHom (B : Scheme.{u}) {K : Type u} [Field K]
    (xB : Spec (.of K) ⟶ B) {E₁ E₂ : EllipticCurveGeom (Spec (.of K))}
    (α₁ : (𝟙_ (ModuliProblem B)).obj (op ⟨Spec (.of K), xB, E₁⟩))
    (α₂ : (𝟙_ (ModuliProblem B)).obj (op ⟨Spec (.of K), xB, E₂⟩))
    (t : E₁.carrier ⟶ E₂.carrier) [IsIso t]
    (hover : t ≫ E₂.structureMap = E₁.structureMap) (hzero : E₁.zero ≫ t = E₂.zero) :
    ModuliClass.mk E₁ α₁ = ModuliClass.mk E₂ α₂ :=
  ModuliClass.mk_eq_mk_iff.mpr <| isBaseIso_iff.mpr
    ⟨⟨𝟙 _, Category.id_comp _, t, IsPullback.of_horiz_isIso ⟨hover⟩, hzero⟩, rfl, PUnit.ext _ _⟩

/-- Over any `B` and separably closed field `K`, `jLineClassifyingFamily B` induces a bijection
between `K`-isomorphism classes of elliptic curves and `B`-points `Spec K ⟶ coarseY1 B`. -/
theorem bijective_toHom_jLineClassifyingFamily (B : Scheme.{u}) {K : Type u} [Field K]
    [IsSepClosed K] (xB : Spec (.of K) ⟶ B) :
    Function.Bijective (ModuliClass.toHom (sB := xB) (jLineClassifyingFamily B)) := by
  refine ⟨ModuliClass.ind fun E₁ α₁ ↦ ModuliClass.ind fun E₂ α₂ hEq ↦ ?_,
    surjective_toHom_jLineClassifyingFamily B xB⟩
  obtain ⟨W₁, hE₁, e₁, he₁_over, he₁_zero⟩ := E₁.exists_iso_toEllipticCurveGeom
  obtain ⟨W₂, hE₂, e₂, he₂_over, he₂_zero⟩ := E₂.exists_iso_toEllipticCurveGeom
  have hc₁ := moduliClass_mk_eq_of_schemeHom B xB PUnit.unit α₁ e₁.hom
    (by simpa using he₁_over) (by simpa using he₁_zero)
  have hc₂ := moduliClass_mk_eq_of_schemeHom B xB PUnit.unit α₂ e₂.hom
    (by simpa using he₂_over) (by simpa using he₂_zero)
  rw [← hc₁, ← hc₂] at hEq ⊢
  have hhom : (jLineClassifyingFamily B).toSchemeHom
      (X := ⟨Spec (.of K), xB, W₁.toEllipticCurveGeom⟩) PUnit.unit =
      (jLineClassifyingFamily B).toSchemeHom
        (X := ⟨Spec (.of K), xB, W₂.toEllipticCurveGeom⟩) PUnit.unit := by
    simpa only [Subtype.ext_iff, ModuliClass.toHom_mk_coe] using hEq
  have hcoord : W₁.j = W₂.j := by
    have h1 := congrArg (fun f : Spec (.of K) ⟶ coarseY1 B ↦
      (Scheme.ΓSpecIso (.of K)).hom (f.appTop (AffineSpace.coord B PUnit.unit))) hhom
    simpa only [jLineClassifyingFamily_toSchemeHom, AffineSpace.homOfVector_appTop_coord,
      WeierstrassCurve.j_toEllipticCurveGeom, Iso.inv_hom_id_apply] using h1
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq W₁ W₂ hcoord
  subst hC
  refine (moduliClass_mk_eq_of_schemeHom B xB PUnit.unit PUnit.unit
    ((WeierstrassCurve.toEllipticCurveGeomIso (C • W₁)).hom ≫
      (W₁.projModelVariableChangeIso C).hom ≫ (WeierstrassCurve.toEllipticCurveGeomIso W₁).inv)
    ?_ ?_).symm
  · rw [Category.assoc, Category.assoc, ← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver,
      Iso.inv_hom_id_assoc, WeierstrassCurve.projModelVariableChangeIso_hom_projModelOver,
      WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]
  · rw [← Category.assoc, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, ← Category.assoc,
      WeierstrassCurve.projModelZero_projModelVariableChangeIso_hom, Iso.comp_inv_eq,
      WeierstrassCurve.zero_toEllipticCurveGeomIso_hom]

/-- Over any field `K`, `X(1)_K = ℙ¹_K` is proper, smooth of relative dimension `1`, geometrically
integral, has genus `0 = g₀(1) = g₁(1) = g(1)`, and carries the cusp section `infinitySection K`. -/
theorem levelOneCompactified_properties (K : Type u) [Field K] :
    IsProper (projectiveLine K ↘ Spec (.of K)) ∧
      SmoothOfRelativeDimension 1 (projectiveLine K ↘ Spec (.of K)) ∧
      GeometricallyIntegral (projectiveLine K ↘ Spec (.of K)) ∧
      (projectiveLine K).genus K = 0 ∧ CongruenceSubgroup.gamma0Genus 1 = 0 ∧
      CongruenceSubgroup.gamma1Genus 1 = 0 ∧ CongruenceSubgroup.gammaGenus 1 = 0 ∧
      projectiveLine.infinitySection K ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
  have hgi : GeometricallyIntegral (projectiveLine K ↘ Spec (.of K)) := by
    rw [geometricallyIntegral_iff]; intro L _ y Z fst snd hpb
    let _ : Algebra K L := (Spec.preimage y).hom.toAlgebra
    have hy : Spec.map (CommRingCat.ofHom (algebraMap K L)) = y := Spec.map_preimage y
    have hpbL := projectiveLine.isPullback_baseChangeProjection K L
    rw [hy] at hpbL
    let e : Z ≅ projectiveLine L := hpb.isoPullback ≪≫ hpbL.isoPullback.symm
    have : Nonempty Z := e.hom.homeomorph.nonempty_congr.mpr inferInstance
    exact isIntegral_of_isOpenImmersion e.hom
  exact ⟨inferInstance, inferInstance, hgi, projectiveLine.genus_eq_zero (k := K),
    CongruenceSubgroup.gamma0Genus_one, CongruenceSubgroup.gamma1Genus_one,
    CongruenceSubgroup.gammaGenus_one, projectiveLine.infinitySection_over K⟩

end JLineAndLevelOne
end ModularCurve

/-! ### 2. Rational Tate Endomorphism Action and Eichler--Shimura Compatibility -/

namespace TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped Hom TensorProduct
section RatEndTate

variable {K : Type u} [Field K]

private def endTateRingHom (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime]
    (L : Type u) [Field L] [Algebra K L] :
    End A →+* Module.End ℚ_[ℓ] (rationalTateModule ℓ A L) where
  toFun x := (rationalTateIntertwiningMap ℓ L (End.toHom x)).toLinearMap
  map_one' := by
    rw [End.toHom_one, rationalTateIntertwiningMap_id,
      Representation.IntertwiningMap.toLinearMap_id, Module.End.one_eq_id]
  map_mul' x y := by
    rw [End.toHom_mul, rationalTateIntertwiningMap_comp,
      Representation.IntertwiningMap.comp_toLinearMap, Module.End.mul_eq_comp]
  map_zero' := by rw [End.toHom_zero, rationalTateIntertwiningMap_one]; rfl
  map_add' x y := by rw [End.toHom_add, rationalTateIntertwiningMap_mul]; rfl

private lemma ratEndTate_commute (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime]
    (L : Type u) [Field L] [Algebra K L] (q : ℚ) (y : End A) :
    Commute ((Algebra.ofId ℚ (Module.End ℚ_[ℓ] (rationalTateModule ℓ A L))).restrictScalars ℤ q)
      ((A.endTateRingHom ℓ L).toIntAlgHom y) :=
  Algebra.commutes q _

/-- Covariant `ℚ`-algebra homomorphism from `RatEnd A = ℚ ⊗[ℤ] End A` to `ℚ_[ℓ]`-linear
endomorphisms of the rational `ℓ`-adic Tate module `V_ℓ(A, L)`. -/
def ratEndTateAlgHom (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime]
    (L : Type u) [Field L] [Algebra K L] :
    RatEnd A →ₐ[ℚ] Module.End ℚ_[ℓ] (rationalTateModule ℓ A L) where
  toRingHom := (Algebra.TensorProduct.lift
    ((Algebra.ofId ℚ (Module.End ℚ_[ℓ] (rationalTateModule ℓ A L))).restrictScalars ℤ)
    (A.endTateRingHom ℓ L).toIntAlgHom (A.ratEndTate_commute ℓ L)).toRingHom
  commutes' q := by
    change Algebra.TensorProduct.lift _ _ (A.ratEndTate_commute ℓ L) (q ⊗ₜ[ℤ] (1 : End A)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl

/-- Evaluation of `ratEndTateAlgHom` on a pure tensor `q ⊗ₜ[ℤ] x`. -/
@[simp, grind =] theorem ratEndTateAlgHom_tmul (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime]
    (L : Type u) [Field L] [Algebra K L] (q : ℚ) (x : AbelianVariety.End A) :
    A.ratEndTateAlgHom ℓ L (q ⊗ₜ[ℤ] x) =
      q • (rationalTateIntertwiningMap ℓ L (End.toHom x)).toLinearMap := by
  change Algebra.TensorProduct.lift _ _ (A.ratEndTate_commute ℓ L) (q ⊗ₜ[ℤ] x) = _
  rw [Algebra.TensorProduct.lift_tmul, AlgHom.coe_restrictScalars', Algebra.ofId_apply,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; rfl

/-- Evaluation of `ratEndTateAlgHom` on an integral endomorphism `toRatEnd A x`. -/
@[grind =] theorem ratEndTateAlgHom_toRatEnd (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime]
    (L : Type u) [Field L] [Algebra K L] (x : AbelianVariety.End A) :
    A.ratEndTateAlgHom ℓ L (toRatEnd A x) =
      (rationalTateIntertwiningMap ℓ L (End.toHom x)).toLinearMap := by simp

end RatEndTate
end TauCeti.AlgebraicGeometry.AbelianVariety

namespace WeierstrassCurve
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped AbelianVariety.Hom TensorProduct
section RationalEllipticEndomorphism

private lemma exists_denom_smul_eq_toRatEnd {K : Type u} [Field K] (A : AbelianVariety K)
    (z : RatEnd A) :
    ∃ (d : ℕ) (_ : 0 < d) (f : AbelianVariety.End A), (d : ℚ) • z = toRatEnd A f := by
  induction z using TensorProduct.inductionOn with
  | tmul q f =>
    refine ⟨q.den, q.den_pos, q.num • f, ?_⟩
    rw [toRatEnd_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_comm (q.den : ℚ) q,
      Rat.mul_den_eq_num, ← Int.smul_one_eq_cast, TensorProduct.smul_tmul]
  | add x y ihx ihy =>
    obtain ⟨dx, hdx, fx, hfx⟩ := ihx; obtain ⟨dy, hdy, fy, hfy⟩ := ihy
    refine ⟨dx * dy, Nat.mul_pos hdx hdy, dy • fx + dx • fy, ?_⟩
    have hmul : ((dx * dy : ℕ) : ℚ) • (x + y) =
        (dy : ℚ) • ((dx : ℚ) • x) + (dx : ℚ) • ((dy : ℚ) • y) := by
      push_cast; rw [smul_add, mul_comm (dx : ℚ) (dy : ℚ), mul_smul, mul_comm (dy : ℚ) (dx : ℚ),
        mul_smul]
    rw [hmul, hfx, hfy, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul,
      ← map_nsmul, ← map_add]

private lemma isUnit_ratEnd_toAbelianVariety_of_ne_zero {K : Type u} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] {z : RatEnd W.toAbelianVariety} (hz : z ≠ 0) :
    IsUnit z := by
  obtain ⟨d, hd_pos, f, hdf⟩ := exists_denom_smul_eq_toRatEnd W.toAbelianVariety z
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hf_isog : IsIsogeny (AbelianVariety.End.toHom f) :=
    isIsogeny_of_ne_one_toAbelianVariety fun hf1 ↦ by
      rw [AbelianVariety.End.toHom_injective (hf1.trans AbelianVariety.End.toHom_zero.symm),
        map_zero] at hdf
      exact hz ((smul_eq_zero.mp hdf).resolve_left hdQ)
  have hdegQ : (degree (AbelianVariety.End.toHom f) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (IsIsogeny.degree_pos hf_isog).ne'
  let g : AbelianVariety.End W.toAbelianVariety :=
    AbelianVariety.End.ofHom (IsIsogeny.dual hf_isog)
  have hmul_eq : ∀ (a b : AbelianVariety.End W.toAbelianVariety),
      AbelianVariety.End.toHom b ≫ AbelianVariety.End.toHom a =
        W.toAbelianVariety.mulBy (degree (AbelianVariety.End.toHom f)) →
      toRatEnd W.toAbelianVariety a * toRatEnd W.toAbelianVariety b =
        algebraMap ℚ (RatEnd W.toAbelianVariety) (degree (AbelianVariety.End.toHom f) : ℚ) :=
    fun a b hcomp ↦ by
      rw [← map_mul, show a * b =
          (degree (AbelianVariety.End.toHom f) : AbelianVariety.End W.toAbelianVariety) from
        AbelianVariety.End.toHom_injective (by rw [AbelianVariety.End.toHom_mul,
          AbelianVariety.End.toHom_natCast, hcomp, mulBy_eq_zpow, zpow_natCast]),
        map_natCast, map_natCast]
  have hfg := hmul_eq f g (by
    rw [AbelianVariety.End.toHom_ofHom]; exact IsIsogeny.dual_comp hf_isog)
  have hgf := hmul_eq g f (by
    rw [AbelianVariety.End.toHom_ofHom]; exact IsIsogeny.comp_dual hf_isog)
  let inv_z : RatEnd W.toAbelianVariety :=
    ((d : ℚ) * (degree (AbelianVariety.End.toHom f) : ℚ)⁻¹) • toRatEnd W.toAbelianVariety g
  refine ⟨⟨z, inv_z, smul_right_injective (RatEnd W.toAbelianVariety) hdQ ?_,
    smul_right_injective (RatEnd W.toAbelianVariety) hdQ ?_⟩, rfl⟩
  · dsimp only; rw [← smul_mul_assoc, hdf]; dsimp only [inv_z]
    rw [mul_smul_comm, hfg, Algebra.algebraMap_eq_smul_one, smul_smul, mul_assoc,
      inv_mul_cancel₀ hdegQ, mul_one]
  · dsimp only; rw [← mul_smul_comm, hdf]; dsimp only [inv_z]
    rw [smul_mul_assoc, hgf, Algebra.algebraMap_eq_smul_one, smul_smul, mul_assoc,
      inv_mul_cancel₀ hdegQ, mul_one]

/-- Every elliptic curve `W / ℚ` is `ℚ`-simple with full rational endomorphism field `ℚ`. -/
theorem hasFullEndomorphismField_toAbelianVariety_rat (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    IsSimple W.toAbelianVariety ∧ HasFullEndomorphismField W.toAbelianVariety ℚ := by
  refine ⟨isSimple_toAbelianVariety W, (hasFullEndomorphismField_iff _ _).mpr
    ⟨by rw [W.dim_toAbelianVariety, Module.finrank_self, Nat.cast_one], ⟨?_⟩⟩⟩
  let τ : RatEnd W.toAbelianVariety →ₗ[ℚ] Module.End ℚ W.toAbelianVariety.TangentSpace :=
    (RatEnd.tangentAlgHom W.toAbelianVariety).toLinearMap
  have hfin_end : Module.finrank ℚ (Module.End ℚ W.toAbelianVariety.TangentSpace) = 1 := by
    have hfinT : Module.finrank ℚ W.toAbelianVariety.TangentSpace = 1 := by
      have h := finrank_tangentSpace_eq_dim W.toAbelianVariety
      rw [W.dim_toAbelianVariety] at h; exact_mod_cast h
    have : FiniteDimensional ℚ W.toAbelianVariety.TangentSpace :=
      Module.finite_of_finrank_pos (by omega)
    rw [Module.finrank_linearMap, hfinT, mul_one]
  have : FiniteDimensional ℚ (Module.End ℚ W.toAbelianVariety.TangentSpace) :=
    Module.finite_of_finrank_pos (by omega)
  have : Nontrivial (Module.End ℚ W.toAbelianVariety.TangentSpace) :=
    Module.nontrivial_of_finrank_pos (R := ℚ) (by omega)
  have hτ_inj : Function.Injective τ := by
    change Function.Injective (RatEnd.tangentAlgHom W.toAbelianVariety)
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro z hz; by_contra hzne
    have hu := (isUnit_ratEnd_toAbelianVariety_of_ne_zero W hzne).map
      (RatEnd.tangentAlgHom W.toAbelianVariety)
    rw [hz] at hu; exact not_isUnit_zero hu
  have : FiniteDimensional ℚ (RatEnd W.toAbelianVariety) := FiniteDimensional.of_injective τ hτ_inj
  have hle : Module.finrank ℚ (RatEnd W.toAbelianVariety) ≤ 1 := by
    rw [← hfin_end]; exact LinearMap.finrank_le_finrank_of_injective hτ_inj
  have : Nontrivial (RatEnd W.toAbelianVariety) :=
    nontrivial_ratEnd_of_dim_ne_zero (by rw [W.dim_toAbelianVariety]; exact one_ne_zero)
  have hpos : 0 < Module.finrank ℚ (RatEnd W.toAbelianVariety) := Module.finrank_pos
  let j0 : ℚ →ₐ[ℚ] RatEnd W.toAbelianVariety := Algebra.ofId ℚ (RatEnd W.toAbelianVariety)
  have hinj : Function.Injective j0.toLinearMap := RingHom.injective j0.toRingHom
  exact AlgEquiv.ofBijective j0 ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_self]; omega)).mp hinj⟩

/-- Product sharpness witness over `ℚ`: `W × W` is neither `ℚ`-simple nor has full endomorphism
field for any number field `F`. -/
theorem not_isSimple_prod_elliptic_rat (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ¬ IsSimple (W.toAbelianVariety.prod W.toAbelianVariety) ∧
    ∀ (F : Type*) [Field F] [NumberField F],
      ¬ HasFullEndomorphismField (W.toAbelianVariety.prod W.toAbelianVariety) F := by
  have hd : W.toAbelianVariety.dim ≠ 0 := by rw [W.dim_toAbelianVariety]; exact one_ne_zero
  refine ⟨not_isSimple_prod_of_dim_ne_zero hd hd, fun F _ _ hF ↦ ?_⟩
  obtain ⟨_, ⟨e⟩⟩ := (hasFullEndomorphismField_iff _ _).mp hF
  have : Nontrivial (RatEnd W.toAbelianVariety) := nontrivial_ratEnd_of_dim_ne_zero hd
  let j := matrixRatEndHom W.toAbelianVariety
  let e12 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![0, 0]]
  let e21 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 0], ![1, 0]]
  have hnc : e12 * e21 ≠ e21 * e12 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h
    simp [e12, e21, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hcomm : j (e12 * e21) = j (e21 * e12) := by
    rw [map_mul, map_mul, ← e.apply_symm_apply (j e12), ← e.apply_symm_apply (j e21),
      ← map_mul, mul_comm, map_mul]
  exact hnc (matrixRatEndHom_injective W.toAbelianVariety hcomm)

end RationalEllipticEndomorphism

end WeierstrassCurve

namespace HeckeRing.GL2.Newform

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety

local instance instNumberFieldCoefficientFieldModEll {N : ℕ} [NeZero N] (f : Newform N 2) :
    NumberField (CoefficientField f) := numberField_CoefficientField f le_rfl

section ShimuraFrobenius

variable {N : ℕ} [NeZero N] (f : Newform N 2)

/-- Local `ℚ_[ℓ]`-linear Tate action of `K_f` on `V_ℓ(A_{ℚ_v}, ℚ_v^{alg})` via `ι`. -/
@[expose]
def localTateEndAction (A : AbelianVariety ℚ) (ι : CoefficientField f →ₐ[ℚ] RatEnd A)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (ℓ : ℕ) [Fact ℓ.Prime] :
    CoefficientField f →ₐ[ℚ] Module.End ℚ_[ℓ]
      (rationalTateModule ℓ (A.baseChange (v.adicCompletion ℚ))
        (AlgebraicClosure (v.adicCompletion ℚ))) :=
  (((A.baseChange (v.adicCompletion ℚ)).ratEndTateAlgHom ℓ
    (AlgebraicClosure (v.adicCompletion ℚ))).comp
      (RatEnd.baseChange A (v.adicCompletion ℚ))).comp ι

/-- Local `ℚ_[ℓ]`-linear Tate action of `σ ∈ G_{ℚ_v}` on `V_ℓ(A_{ℚ_v}, ℚ_v^{alg})`. -/
@[expose]
def localGaloisTateAction (A : AbelianVariety ℚ)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (ℓ : ℕ) [Fact ℓ.Prime] (σ : Field.absoluteGaloisGroup (v.adicCompletion ℚ)) :
    Module.End ℚ_[ℓ] (rationalTateModule ℓ (A.baseChange (v.adicCompletion ℚ))
      (AlgebraicClosure (v.adicCompletion ℚ))) :=
  rationalGaloisTateRepresentation ℓ (A.baseChange (v.adicCompletion ℚ))
    (AlgebraicClosure (v.adicCompletion ℚ)) σ

/-- `p`-th Fourier coefficient `a_p(f)` viewed as an element of `CoefficientField f`. -/
@[expose]
def primeCoeffElement (p : ℕ) (hp : p.Prime) : CoefficientField f :=
  ⟨(qExpansion 1 f.toCuspForm).coeff p, coeff_mem_CoefficientField f ⟨p, hp.pos⟩⟩

/-- Nebentypus value `χ_f(p)` (`p ∤ N`) viewed as an element of `CoefficientField f`. -/
@[expose]
def primeCharElement (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) : CoefficientField f :=
  ⟨(f.χ (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hpN)) : ℂ),
    char_mem_CoefficientField f _⟩

/-- Eichler--Shimura Frobenius compatibility at `v` (`p = primesEquiv v ∤ N`) and `ℓ ≠ p`:
`Tr_{ℚ_ℓ}(ι(x) ∘ F_σ) = Tr_{K_f/ℚ}(x a_p(f))` and `F_σ² - ι(a_p(f)) F_σ + p ι(χ_f(p)) = 0`. -/
@[expose]
def IsShimuraFrobeniusCompatible (A : AbelianVariety ℚ) (ι : CoefficientField f →ₐ[ℚ] RatEnd A)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpN : ¬ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ N))
    (ℓ : ℕ) [Fact ℓ.Prime] (σ : Field.absoluteGaloisGroup (v.adicCompletion ℚ)) : Prop :=
  (∀ x : CoefficientField f,
    LinearMap.trace ℚ_[ℓ] _ (f.localTateEndAction A ι v ℓ x ∘ₗ localGaloisTateAction A v ℓ σ) =
      algebraMap ℚ ℚ_[ℓ] (Algebra.trace ℚ (CoefficientField f)
        (x * f.primeCoeffElement _ (Rat.HeightOneSpectrum.primesEquiv v).prop))) ∧
    localGaloisTateAction A v ℓ σ ∘ₗ localGaloisTateAction A v ℓ σ -
      f.localTateEndAction A ι v ℓ
        (f.primeCoeffElement _ (Rat.HeightOneSpectrum.primesEquiv v).prop) ∘ₗ
        localGaloisTateAction A v ℓ σ +
      ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℚ_[ℓ]) • f.localTateEndAction A ι v ℓ
        (f.primeCharElement _ (Rat.HeightOneSpectrum.primesEquiv v).prop hpN) = 0

@[grind =]
theorem isShimuraFrobeniusCompatible_iff (A : AbelianVariety ℚ)
    (ι : CoefficientField f →ₐ[ℚ] RatEnd A)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpN : ¬ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ N))
    (ℓ : ℕ) [Fact ℓ.Prime] (σ : Field.absoluteGaloisGroup (v.adicCompletion ℚ)) :
    f.IsShimuraFrobeniusCompatible A ι v hpN ℓ σ ↔
      (∀ x : CoefficientField f,
        LinearMap.trace ℚ_[ℓ] _ (f.localTateEndAction A ι v ℓ x ∘ₗ localGaloisTateAction A v ℓ σ) =
          algebraMap ℚ ℚ_[ℓ] (Algebra.trace ℚ (CoefficientField f)
            (x * f.primeCoeffElement _ (Rat.HeightOneSpectrum.primesEquiv v).prop))) ∧
        localGaloisTateAction A v ℓ σ ∘ₗ localGaloisTateAction A v ℓ σ -
          f.localTateEndAction A ι v ℓ
            (f.primeCoeffElement _ (Rat.HeightOneSpectrum.primesEquiv v).prop) ∘ₗ
            localGaloisTateAction A v ℓ σ +
          ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℚ_[ℓ]) • f.localTateEndAction A ι v ℓ
            (f.primeCharElement _ (Rat.HeightOneSpectrum.primesEquiv v).prop hpN) = 0 := Iff.rfl

end ShimuraFrobenius

end HeckeRing.GL2.Newform

/-! ### 3. Isogeny Equivalences, Manin Constants, Strong Multiplicity One, and Good Reduction -/

namespace TauCeti.Isogeny

open TauCeti.AlgebraicGeometry WeierstrassCurve WeierstrassCurve.Affine
open scoped AbelianVariety.Hom

section AbelianVarietyBridge

variable {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

open MonObj in
/-- Abelian-variety homomorphism `W₁.toAbelianVariety ⟶ W₂.toAbelianVariety` induced by an affine
function-field isogeny `φ : Isogeny W₁.toAffine W₂.toAffine`. -/
def toAbelianVarietyHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    W₁.toAbelianVariety ⟶ W₂.toAbelianVariety :=
  let fOver : Over.mk W₁.projModelOver ⟶ Over.mk W₂.projModelOver :=
    Over.homMk φ.toProjModelHom.hom (by
      dsimp only [Over.mk_left, Over.mk_hom]
      rw [← WeierstrassCurve.over_projModel, ← WeierstrassCurve.over_projModel]
      exact (Scheme.Hom.isOver_iff (f := φ.toProjModelHom.hom) (Spec (.of K))).mp inferInstance)
  let gOver : W₁.toAbelianVariety.toOver ⟶ W₂.toAbelianVariety.toOver :=
    eqToHom W₁.toAbelianVariety_toOver ≫ fOver ≫ eqToHom W₂.toAbelianVariety_toOver.symm
  have h1 : η[W₁.toAbelianVariety.toOver] ≫ gOver = η[W₂.toAbelianVariety.toOver] := by
    have hf1 : η[Over.mk W₁.projModelOver] ≫ fOver = η[Over.mk W₂.projModelOver] := by
      ext1; exact φ.projModelZero_comp_toProjModelHom
    simp only [gOver, ← Category.assoc]; rw [IsMonHom.one_hom, hf1, IsMonHom.one_hom]
  (AbelianVariety.Hom.equivPointed _ _).symm ⟨gOver, h1⟩

/-- Definitional underlying scheme morphism of `φ.toAbelianVarietyHom`. -/
theorem toSchemeHom_toAbelianVarietyHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    AbelianVariety.Hom.toSchemeHom φ.toAbelianVarietyHom =
      (eqToHom W₁.toAbelianVariety_toOver).left ≫ φ.toProjModelHom.hom ≫
        (eqToHom W₂.toAbelianVariety_toOver.symm).left := by
  simp [toAbelianVarietyHom, AbelianVariety.Hom.toSchemeHom]

private lemma eqToHom_conj_cancel {X₁ Y₁ X₂ Y₂ : Over (Spec (.of K))}
    (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) (m : Y₁.left ⟶ Y₂.left) :
    (eqToHom h₁.symm).left ≫ ((eqToHom h₁).left ≫ m ≫ (eqToHom h₂.symm).left) ≫
      (eqToHom h₂).left = m := by subst h₁; subst h₂; simp

open MonObj in
/-- Every affine function-field isogeny induces an abelian-variety isogeny. -/
theorem isIsogeny_toAbelianVarietyHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    AbelianVariety.IsIsogeny φ.toAbelianVarietyHom := by
  refine
    PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_of_ne_one_toAbelianVariety fun h1 ↦ ?_
  have hsch := congrArg AbelianVariety.Hom.toSchemeHom h1
  rw [toSchemeHom_toAbelianVarietyHom, AbelianVariety.Hom.toSchemeHom_one] at hsch
  have hzero : φ.toProjModelHom.hom = W₁.projModelOver ≫ W₂.projModelZero := by
    have hcomp := congrArg (fun m ↦ (eqToHom W₁.toAbelianVariety_toOver.symm).left ≫
      m ≫ (eqToHom W₂.toAbelianVariety_toOver).left) hsch
    rw [eqToHom_conj_cancel W₁.toAbelianVariety_toOver W₂.toAbelianVariety_toOver] at hcomp
    have hone2 : W₂.toAbelianVariety.zeroSection ≫ (eqToHom W₂.toAbelianVariety_toOver).left =
        W₂.projModelZero :=
      congrArg CommaMorphism.left (IsMonHom.one_hom (eqToHom W₂.toAbelianVariety_toOver))
    have hu : (eqToHom W₁.toAbelianVariety_toOver.symm).left ≫ W₁.toAbelianVariety.toOver.hom =
        W₁.projModelOver := by simpa [Over.mk_hom] using (eqToHom W₁.toAbelianVariety_toOver.symm).w
    rw [Category.assoc, hone2, ← Category.assoc, hu] at hcomp; exact hcomp
  have hrange : Set.range φ.toProjModelHom.hom ⊆ Set.range W₂.projModelZero := by
    rintro _ ⟨x, rfl⟩; rw [hzero, Scheme.Hom.comp_apply]; exact ⟨_, rfl⟩
  have huniv : Set.range W₂.projModelZero = Set.univ :=
    W₂.projModelZero.isClosedEmbedding.isClosed_range.closure_eq ▸
      Dense.closure_eq ((inferInstance : IsDominant _).denseRange.mono hrange)
  have hsub : Subsingleton W₂.projModel := ⟨fun a b ↦ by
    obtain ⟨xa, rfl⟩ : a ∈ Set.range W₂.projModelZero := huniv.symm ▸ trivial
    obtain ⟨xb, rfl⟩ : b ∈ Set.range W₂.projModelZero := huniv.symm ▸ trivial
    exact congrArg W₂.projModelZero (Subsingleton.elim xa xb)⟩
  have hsubAV : Subsingleton W₂.toAbelianVariety.toScheme :=
    @Eq.ndrec Scheme.{u} W₂.projModel (fun S ↦ Subsingleton S) hsub _
      (congrArg Comma.left W₂.toAbelianVariety_toOver).symm
  have hdim0 : W₂.toAbelianVariety.dim = 0 := by
    rw [AbelianVariety.dim_def, topologicalKrullDim_eq_zero_iff_subsingleton]; exact hsubAV
  rw [W₂.dim_toAbelianVariety] at hdim0; exact one_ne_zero hdim0

/-- Underlying projective-model morphism of any affine isogeny is surjective. -/
theorem surjective_toProjModelHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    Surjective φ.toProjModelHom.hom := by
  have hsurj := φ.isIsogeny_toAbelianVarietyHom.surjective
  have heq : φ.toProjModelHom.hom = (eqToHom W₁.toAbelianVariety_toOver.symm).left ≫
      AbelianVariety.Hom.toSchemeHom φ.toAbelianVarietyHom ≫
        (eqToHom W₂.toAbelianVariety_toOver).left := by
    rw [toSchemeHom_toAbelianVarietyHom]
    exact (eqToHom_conj_cancel W₁.toAbelianVariety_toOver W₂.toAbelianVariety_toOver _).symm
  rw [heq]
  exact ⟨(Surjective.surj (f := (eqToHom W₂.toAbelianVariety_toOver).left)).comp
    (hsurj.surj.comp (Surjective.surj (f := (eqToHom W₁.toAbelianVariety_toOver.symm).left)))⟩

end AbelianVarietyBridge

section DifferentialConstant

variable {F : Type u} [Field F]

/-- Unique pullback scalar `c_φ ∈ F` satisfying `φ^* ω_{W₂} = c_φ • ω_{W₁}`. -/
def differentialConstant {W₁ W₂ : WeierstrassCurve F} [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) : F :=
  (existsUnique_pullbackDifferential_invariantDifferential_eq_smul φ).choose

@[simp, grind =] theorem pullbackDifferential_eq_differentialConstant_smul
    {W₁ W₂ : WeierstrassCurve F} [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine) :
    φ.pullbackDifferential (invariantDifferential W₂.toAffine) =
      φ.differentialConstant • invariantDifferential W₁.toAffine :=
  (existsUnique_pullbackDifferential_invariantDifferential_eq_smul φ).choose_spec.1

/-- Uniqueness characterization of `differentialConstant`. -/
theorem eq_differentialConstant_of_pullbackDifferential_eq {W₁ W₂ : WeierstrassCurve F}
    [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine) {c : F}
    (hc : φ.pullbackDifferential (invariantDifferential W₂.toAffine) =
      c • invariantDifferential W₁.toAffine) : c = φ.differentialConstant :=
  (existsUnique_pullbackDifferential_invariantDifferential_eq_smul φ).choose_spec.2 c hc

@[simp, grind =] theorem differentialConstant_id (W : WeierstrassCurve F) [W.IsElliptic] :
    (Isogeny.id W.toAffine).differentialConstant = 1 :=
  (eq_differentialConstant_of_pullbackDifferential_eq (Isogeny.id W.toAffine) (by simp)).symm

@[simp, grind =] theorem differentialConstant_negIsogeny (W : WeierstrassCurve F) [W.IsElliptic] :
    (negIsogeny W.toAffine).differentialConstant = -1 :=
  (eq_differentialConstant_of_pullbackDifferential_eq (negIsogeny W.toAffine)
    (by rw [pullbackDifferential_negIsogeny_invariantDifferential, neg_one_smul])).symm

/-- Multiplicativity of `differentialConstant` under composition of isogenies. -/
@[simp, grind =] theorem differentialConstant_comp {W₁ W₂ W₃ : WeierstrassCurve F}
    [W₂.IsElliptic] [W₃.IsElliptic]
    (ψ : Isogeny W₂.toAffine W₃.toAffine) (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (ψ.comp φ).differentialConstant = ψ.differentialConstant * φ.differentialConstant := by
  symm; apply eq_differentialConstant_of_pullbackDifferential_eq
  rw [pullbackDifferential_comp, LinearMap.comp_apply,
    pullbackDifferential_eq_differentialConstant_smul, map_smul,
    pullbackDifferential_eq_differentialConstant_smul, smul_smul]

/-- In characteristic zero, `differentialConstant` is nonzero for every isogeny. -/
theorem differentialConstant_ne_zero [CharZero F] {W₁ W₂ : WeierstrassCurve F} [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) : φ.differentialConstant ≠ 0 :=
  ne_zero_of_pullbackDifferential_eq_smul φ φ.pullbackDifferential_eq_differentialConstant_smul

end DifferentialConstant
end TauCeti.Isogeny

namespace WeierstrassCurve
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open WeierstrassCurve.Affine
open scoped AbelianVariety.Hom
section IsogenyEquivAndPullback

private lemma over_eqToHom_conj_cancel {K : Type u} [Field K] {X₁ Y₁ X₂ Y₂ : Over (Spec (.of K))}
    (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) (m : Y₁.left ⟶ Y₂.left) :
    (eqToHom h₁.symm).left ≫ ((eqToHom h₁).left ≫ m ≫ (eqToHom h₂.symm).left) ≫
      (eqToHom h₂).left = m := by subst h₁; subst h₂; simp

open MonObj in
/-- Canonical equivalence between affine function-field isogenies and abelian-variety isogenies. -/
def equivAbelianVarietyIsogeny {K : Type u} [Field K] (W₁ W₂ : WeierstrassCurve K)
    [W₁.IsElliptic] [W₂.IsElliptic] :
    Isogeny W₁.toAffine W₂.toAffine ≃
      {f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety // AbelianVariety.IsIsogeny f} where
  toFun φ := ⟨φ.toAbelianVarietyHom, φ.isIsogeny_toAbelianVarietyHom⟩
  invFun f :=
    let gSch : W₁.projModel ⟶ W₂.projModel :=
      (eqToHom W₁.toAbelianVariety_toOver.symm).left ≫
        AbelianVariety.Hom.toSchemeHom f.1 ≫ (eqToHom W₂.toAbelianVariety_toOver).left
    have hgOver : gSch ≫ (W₂.projModel ↘ Spec (.of K)) = (W₁.projModel ↘ Spec (.of K)) := by
      have hw := (eqToHom W₁.toAbelianVariety_toOver.symm ≫
        AbelianVariety.Hom.toOverHom f.1 ≫ eqToHom W₂.toAbelianVariety_toOver).w
      simpa [gSch, WeierstrassCurve.over_projModel, AbelianVariety.Hom.toSchemeHom] using hw
    have hgSurj : Surjective gSch :=
      ⟨(Surjective.surj (f := (eqToHom W₂.toAbelianVariety_toOver).left)).comp
        ((f.2.surjective.surj).comp
          (Surjective.surj (f := (eqToHom W₁.toAbelianVariety_toOver.symm).left)))⟩
    have : IsDominant gSch := ⟨hgSurj.surj.denseRange⟩
    have : gSch.IsOver (Spec (.of K)) := ⟨hgOver⟩
    let gCurve : W₁.projModelCurve ⟶ W₂.projModelCurve := ⟨gSch⟩
    have hgZero : W₁.projModelZero ≫ gCurve.hom = W₂.projModelZero :=
      congrArg Over.Hom.left (show η[Over.mk W₁.projModelOver] ≫
          eqToHom W₁.toAbelianVariety_toOver.symm ≫ AbelianVariety.Hom.toOverHom f.1 ≫
          eqToHom W₂.toAbelianVariety_toOver = η[Over.mk W₂.projModelOver] by
        rw [← Category.assoc, ← Category.assoc, IsMonHom.one_hom, AbelianVariety.Hom.one_hom,
          IsMonHom.one_hom])
    Isogeny.equivProjModelHom.symm ⟨gCurve, hgZero⟩
  left_inv φ := by
    apply Isogeny.equivProjModelHom.injective; ext1; ext1
    rw [Equiv.apply_symm_apply, Isogeny.coe_equivProjModelHom_apply]
    dsimp only; rw [Isogeny.toSchemeHom_toAbelianVarietyHom]
    exact over_eqToHom_conj_cancel W₁.toAbelianVariety_toOver W₂.toAbelianVariety_toOver _
  right_inv f := by
    ext1; apply AbelianVariety.Hom.toOverHom_injective; ext1
    change AbelianVariety.Hom.toSchemeHom _ = AbelianVariety.Hom.toSchemeHom f.1
    rw [Isogeny.toSchemeHom_toAbelianVarietyHom]
    set p : {g : W₁.projModelCurve ⟶ W₂.projModelCurve //
        W₁.projModelZero ≫ g.hom = W₂.projModelZero} := _
    have hp : (Isogeny.equivProjModelHom.symm p).toProjModelHom.hom = p.1.hom := by
      rw [← Isogeny.coe_equivProjModelHom_apply, Equiv.apply_symm_apply]
    rw [hp]; dsimp only [p]
    exact over_eqToHom_conj_cancel W₁.toAbelianVariety_toOver.symm
      W₂.toAbelianVariety_toOver.symm _

@[simp, grind =] theorem coe_equivAbelianVarietyIsogeny_apply {K : Type u} [Field K]
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (W₁.equivAbelianVarietyIsogeny W₂ φ : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) =
      φ.toAbelianVarietyHom := by rfl

attribute [local instance high] Scheme.functionFieldBaseAlgebra in
/-- `F`-linear pullback on Kähler differentials along a dominant `π : C ⟶ W.projModel`. -/
def curvePullbackDifferential {F : Type u} [Field F] (W : WeierstrassCurve F)
    {C : Scheme.{u}} [AlgebraicGeometry.IsIntegral C] [C.Over (Spec (.of F))]
    (π : C ⟶ W.projModel) [IsDominant π] [π.IsOver (Spec (.of F))] :
    KaehlerDifferential F W.toAffine.FunctionField →ₗ[F] KaehlerDifferential F C.functionField :=
  let σ : W.toAffine.FunctionField →ₐ[F] C.functionField :=
    (π.functionFieldAlgHom F).comp W.projModelFunctionFieldBaseAlgEquiv.symm.toAlgHom
  { toFun := KaehlerDifferential.mapSemilinear σ
    map_add' := map_add _
    map_smul' c ω := by
      rw [RingHom.id_apply, ← algebraMap_smul W.toAffine.FunctionField c ω,
        KaehlerDifferential.mapSemilinear_smul, AlgHom.commutes, algebraMap_smul] }

attribute [local instance high] Scheme.functionFieldBaseAlgebra in
@[simp, grind =] theorem curvePullbackDifferential_apply {F : Type u} [Field F]
    (W : WeierstrassCurve F)
    {C : Scheme.{u}} [AlgebraicGeometry.IsIntegral C] [C.Over (Spec (.of F))]
    (π : C ⟶ W.projModel) [IsDominant π] [π.IsOver (Spec (.of F))]
    (ω : KaehlerDifferential F W.toAffine.FunctionField) :
    W.curvePullbackDifferential π ω =
      KaehlerDifferential.mapSemilinear
        ((π.functionFieldAlgHom F).comp W.projModelFunctionFieldBaseAlgEquiv.symm.toAlgHom) ω := by
  rfl

attribute [local instance high] Scheme.functionFieldBaseAlgebra in
/-- Composing `π : C ⟶ W₁.projModel` with `φ : W₁ → W₂` scales `π^*(ω_{W₁})` by `c_φ`. -/
theorem curvePullbackDifferential_comp_toProjModelHom {F : Type u} [Field F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine)
    {C : Scheme.{u}} [AlgebraicGeometry.IsIntegral C] [C.Over (Spec (.of F))]
    (π : C ⟶ W₁.projModel) [IsDominant π] [π.IsOver (Spec (.of F))] :
    W₂.curvePullbackDifferential (π ≫ φ.toProjModelHom.hom) (invariantDifferential W₂.toAffine) =
      φ.differentialConstant •
        W₁.curvePullbackDifferential π (invariantDifferential W₁.toAffine) := by
  have hpull : ((π ≫ φ.toProjModelHom.hom).functionFieldAlgHom F).comp
      W₂.projModelFunctionFieldBaseAlgEquiv.symm.toAlgHom =
      ((π.functionFieldAlgHom F).comp W₁.projModelFunctionFieldBaseAlgEquiv.symm.toAlgHom).comp
        φ.fieldPullback := by
    refine AlgHom.ext fun z ↦ ?_
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Scheme.Hom.functionFieldAlgHom_comp]
    congr 1; apply W₁.projModelFunctionFieldEquiv.injective
    simpa [Scheme.Hom.functionFieldAlgHom_apply] using
      φ.projModelFunctionFieldEquiv_functionFieldMap_toProjModelHom z
  rw [curvePullbackDifferential_apply, hpull, KaehlerDifferential.mapSemilinear_comp_apply,
    ← φ.pullbackDifferential_apply, ← W₁.curvePullbackDifferential_apply,
    φ.pullbackDifferential_eq_differentialConstant_smul, map_smul]

end IsogenyEquivAndPullback

end WeierstrassCurve

namespace TauCeti.Isogeny

open TauCeti.AlgebraicGeometry WeierstrassCurve WeierstrassCurve.Affine

/-- **Manin constant transformation law**: if `π^* ω_{E₁} = c₁ • ω_ref` and
`(π ≫ φ)^* ω_{E₂} = c₂ • ω_ref` with `ω_ref ≠ 0`, then `c₂ = c_φ * c₁` and `|c₂| = |c_φ| * |c₁|`. -/
theorem abs_maninScalar_comp_eq {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine)
    {C : Scheme} [AlgebraicGeometry.IsIntegral C] [C.Over (Spec (.of ℚ))]
    (π : C ⟶ E₁.projModel) [IsDominant π] [π.IsOver (Spec (.of ℚ))]
    {ω_ref : KaehlerDifferential ℚ C.functionField} (hω : ω_ref ≠ 0) {c₁ c₂ : ℚ}
    (hc₁ : E₁.curvePullbackDifferential π (invariantDifferential E₁.toAffine) = c₁ • ω_ref)
    (hc₂ : E₂.curvePullbackDifferential (π ≫ φ.toProjModelHom.hom)
      (invariantDifferential E₂.toAffine) = c₂ • ω_ref) :
    c₂ = φ.differentialConstant * c₁ ∧ |c₂| = |φ.differentialConstant| * |c₁| := by
  have hcomp := curvePullbackDifferential_comp_toProjModelHom φ π
  rw [hc₁, smul_smul] at hcomp
  have heq : c₂ = φ.differentialConstant * c₁ := smul_left_injective ℚ hω (hc₂.symm.trans hcomp)
  exact ⟨heq, by rw [heq, abs_mul]⟩

end TauCeti.Isogeny

namespace WeierstrassCurve

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

/-- Two elliptic curves over `K` admit an affine isogeny iff they are `K`-isogenous. -/
theorem nonempty_isogeny_iff_areIsogenous {K : Type u} [Field K]
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic] :
    Nonempty (TauCeti.Isogeny W₁.toAffine W₂.toAffine) ↔
      PaperLib.AlgebraicGeometry.AbelianVariety.AreIsogenous
        W₁.toAbelianVariety W₂.toAbelianVariety := by
  rw [PaperLib.AlgebraicGeometry.AbelianVariety.areIsogenous_iff]
  exact ⟨fun ⟨φ⟩ ↦ ⟨_, (W₁.equivAbelianVarietyIsogeny W₂ φ).2⟩,
    fun ⟨f, hf⟩ ↦ ⟨(W₁.equivAbelianVarietyIsogeny W₂).symm ⟨f, hf⟩⟩⟩

/-- Isogeny invariance of global `L`-functions over number fields (under standard Lean axioms). -/
theorem LFunction_eq_of_areIsogenous {K : Type*} [Field K] [NumberField K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (h : PaperLib.AlgebraicGeometry.AbelianVariety.AreIsogenous
      W₁.toAbelianVariety W₂.toAbelianVariety) :
    W₁.LFunction = W₂.LFunction :=
  let ⟨φ⟩ := (nonempty_isogeny_iff_areIsogenous W₁ W₂).mpr h; φ.LFunction_eq

private lemma hasGoodReduction_minimal_of_baseChange_smul {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (W₀ : WeierstrassCurve R) (C : VariableChange K)
    (hbc : W₀.baseChange K = C • W) (hu : IsUnit W₀.Δ) :
    (W.minimal R).HasGoodReduction R := by
  have : IsIntegral R (C • W) := hbc ▸ inferInstance
  have hu' : IsUnit ((C • W).integralModel R).Δ := by rwa [integralModel_eq_of_baseChange_eq hbc]
  exact (hasGoodReduction_minimal_smul_iff R C W).mp
    (((hasGoodReduction_iff_isUnit_integralModel_Δ R (C • W)).mpr hu').hasGoodReduction_minimal)

private lemma shortWeierstrass_Δ {R : Type*} [CommRing R] (a : R) :
    (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).Δ = -64 * a ^ 3 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; ring

/-- Sharpness counterexample under standard Lean axioms: `y² = x³ - x` (`Δ = 64`) and
`y² = x³ - 9x` (`Δ = 46656 = 2⁶ · 3⁶`) share `j = 1728` yet are not `ℚ`-isogenous (`12 ∤ 6`). -/
theorem exists_same_j_not_areIsogenous_rat :
    ∃ (W₁ W₂ : WeierstrassCurve ℚ) (_ : W₁.IsElliptic) (_ : W₂.IsElliptic),
      W₁.j = W₂.j ∧
        ¬ PaperLib.AlgebraicGeometry.AbelianVariety.AreIsogenous
          W₁.toAbelianVariety W₂.toAbelianVariety := by
  let W₁ : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩; let W₂ : WeierstrassCurve ℚ := ⟨0, 0, 0, -9, 0⟩
  have hΔ₁ : W₁.Δ = 64 := by dsimp only [W₁]; rw [shortWeierstrass_Δ]; norm_num
  have hΔ₂ : W₂.Δ = 46656 := by dsimp only [W₂]; rw [shortWeierstrass_Δ]; norm_num
  have hE₁ : W₁.IsElliptic := by rw [isElliptic_iff, hΔ₁]; norm_num
  have hE₂ : W₂.IsElliptic := by rw [isElliptic_iff, hΔ₂]; norm_num
  refine ⟨W₁, W₂, hE₁, hE₂, ?_, fun hisog ↦ ?_⟩
  · have hj₁ : W₁.j = 1728 := by
      rw [WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, coe_Δ', hΔ₁]; norm_num [W₁, c₄, b₂, b₄]
    have hj₂ : W₂.j = 1728 := by
      rw [WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, coe_Δ', hΔ₂]; norm_num [W₂, c₄, b₂, b₄]
    rw [hj₁, hj₂]
  · obtain ⟨φ⟩ := (nonempty_isogeny_iff_areIsogenous W₁ W₂).mpr hisog
    have : Fact (Nat.Prime 3) := ⟨by decide⟩; let R3 := 𝒪[ℚ_[3]]
    let W₁Z : WeierstrassCurve R3 := ⟨0, 0, 0, -1, 0⟩
    have hW₁_bc : W₁Z.baseChange ℚ_[3] = (1 : VariableChange ℚ_[3]) • W₁.baseChange ℚ_[3] := by
      rw [one_smul]; ext <;> simp [W₁Z, W₁]
    have hu64 : IsUnit (64 : R3) := by
      simpa using Padic.isUnit_intCast_integerRing (p := 3) (m := 64) (by decide)
    have hΔ₁Z : W₁Z.Δ = 64 := by dsimp only [W₁Z]; rw [shortWeierstrass_Δ]; norm_num
    have hgood₁ := hasGoodReduction_minimal_of_baseChange_smul (W₁.baseChange ℚ_[3]) W₁Z 1
      hW₁_bc (hΔ₁Z ▸ hu64)
    obtain ⟨C, hC⟩ := (W₂.baseChange ℚ_[3]).exists_smul_eq_minimal R3
    have huM : IsUnit (((W₂.baseChange ℚ_[3]).minimal R3).integralModel R3).Δ :=
      (hasGoodReduction_iff_isUnit_integralModel_Δ R3 _).mp
        ((φ.baseChange ℚ_[3]).hasGoodReduction_minimal_iff.mp hgood₁)
    have hΔM : ((W₂.baseChange ℚ_[3]).minimal R3).Δ = ((C.u : ℚ_[3])⁻¹) ^ 12 * (46656 : ℚ_[3]) := by
      rw [← hC, variableChange_Δ, WeierstrassCurve.baseChange, map_Δ, hΔ₂, map_ofNat,
        Units.val_inv_eq_inv_val]
    have hval_unit : ∀ {x : R3}, IsUnit x → Padic.valuation (algebraMap R3 ℚ_[3] x) = 0 :=
      fun {x} hx ↦ by
        rw [show algebraMap R3 ℚ_[3] x = (x : ℚ_[3]) from rfl,
          ← Padic.coe_integerRingEquiv_apply 3 x, PadicInt.valuation_coe,
          PadicInt.valuation_eq_zero_of_isUnit (hx.map (Padic.integerRingEquiv 3)), Nat.cast_zero]
    have hvalM : Padic.valuation (((W₂.baseChange ℚ_[3]).minimal R3).Δ) = 0 := by
      rw [← integralModel_Δ_eq R3]; exact hval_unit huM
    rw [hΔM, Padic.valuation_mul (pow_ne_zero 12 (inv_ne_zero (Units.ne_zero C.u))) (by norm_num),
      Padic.valuation_pow] at hvalM
    have hval46656 : Padic.valuation (46656 : ℚ_[3]) = 6 := by
      have hfact : (46656 : ℚ_[3]) = algebraMap R3 ℚ_[3] 64 * (3 : ℚ_[3]) ^ 6 := by
        rw [map_ofNat]; norm_num
      have hp3 : Padic.valuation (3 : ℚ_[3]) = 1 := by simp
      rw [hfact, Padic.valuation_mul (by rw [map_ofNat]; norm_num) (by norm_num),
        hval_unit hu64, zero_add, Padic.valuation_pow, hp3]; norm_num
    rw [hval46656] at hvalM; omega

/-- Strong-multiplicity-one bridge (under standard Lean axioms): weight-`2` newforms with `χ = 1`
matching `E₁.LFunction` and `E₂.LFunction` outside a finite set of primes coincide. -/
theorem level_eq_and_newform_eq_of_LFunction_prime_eq {E₁ E₂ : WeierstrassCurve ℚ}
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (f₁ : HeckeRing.GL2.Newform N₁ 2) (f₂ : HeckeRing.GL2.Newform N₂ 2)
    (hχ₁ : f₁.χ = 1) (hχ₂ : f₂.χ = 1)
    (hf₁ : ∀ n : ℕ, (qExpansion 1 f₁.toCuspForm).coeff n = (E₁.LFunction n : ℂ))
    (hf₂ : ∀ n : ℕ, (qExpansion 1 f₂.toCuspForm).coeff n = (E₂.LFunction n : ℂ))
    (S : Finset ℕ) (hS : ∀ p : ℕ, p.Prime → p ∉ S → E₁.LFunction p = E₂.LFunction p) :
    N₁ = N₂ ∧ ⇑f₁.toCuspForm = ⇑f₂.toCuspForm := by
  have hχ_compat : f₁.χ.comp (ZMod.unitsMap (Nat.dvd_lcm_left N₁ N₂)) =
      f₂.χ.comp (ZMod.unitsMap (Nat.dvd_lcm_right N₁ N₂)) := by rw [hχ₁, hχ₂]; ext; simp
  refine HeckeRing.GL2.Newform.level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq
    f₁ f₂ hχ_compat (S := S) fun p hp hpN₁ hpN₂ hpS ↦ ?_
  rw [(f₁.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN₁).symm,
    (f₂.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN₂).symm, PNat.mk_coe, hf₁ p, hf₂ p,
    hS p hp hpS]

/-- Non-degenerate good-reduction witness (under standard Lean axioms): for `K = ℚ` and the
nonempty finite set `S₂ = {v | 2 ∈ v.asIdeal}`, `W : y² = x³ - x` (`Δ = 64`) is elliptic and its
local minimal model has good reduction at every `v ∉ S₂`. -/
theorem exists_ellipticCurve_goodReduction_outside_two_rat :
    let S₂ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :=
      {v | (2 : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal}
    S₂.Finite ∧ S₂.Nonempty ∧
    ∃ (W : WeierstrassCurve ℚ) (_ : W.IsElliptic),
      ∀ v ∉ S₂, (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
        (Localization.AtPrime v.asIdeal) := by
  intro S₂
  have hS₂_fin : S₂.Finite :=
    Set.Finite.of_injOn (f := IsDedekindDomain.HeightOneSpectrum.asIdeal)
      (fun _ hv ↦ hv) (fun _ _ _ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h)
      (Ring.HasFiniteQuotients.finite_setOfPred_mem (2 : NumberField.RingOfIntegers ℚ)
        (OfNat.ofNat_ne_zero 2))
  let v₂ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
  have hv₂ : (2 : NumberField.RingOfIntegers ℚ) ∈ v₂.asIdeal := by
    have hgen : Rat.HeightOneSpectrum.natGenerator v₂ = 2 :=
      congrArg Subtype.val
        ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).apply_symm_apply
          ⟨2, Nat.prime_two⟩)
    rw [show (2 : NumberField.RingOfIntegers ℚ) =
        ((Rat.HeightOneSpectrum.natGenerator v₂ : ℕ) : NumberField.RingOfIntegers ℚ) by
        rw [hgen, Nat.cast_ofNat], Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator v₂]
    exact Ideal.subset_span rfl
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W.Δ = 64 := by dsimp only [W]; rw [shortWeierstrass_Δ]; norm_num
  refine ⟨hS₂_fin, ⟨v₂, hv₂⟩, W, by rw [isElliptic_iff, hΔ]; norm_num, fun v hv ↦ ?_⟩
  let R := Localization.AtPrime v.asIdeal; let W₀ : WeierstrassCurve R := ⟨0, 0, 0, -1, 0⟩
  have hbc : W₀.baseChange ℚ = (1 : VariableChange ℚ) • W := by rw [one_smul]; ext <;> simp [W₀, W]
  have hΔ₀ : W₀.Δ = (2 : R) ^ 6 := by dsimp only [W₀]; rw [shortWeierstrass_Δ]; ring
  have hu2 : IsUnit (2 : R) := by
    simpa [map_ofNat] using IsLocalization.map_units R (⟨2, hv⟩ : v.asIdeal.primeCompl)
  exact hasGoodReduction_minimal_of_baseChange_smul W W₀ 1 hbc (by rw [hΔ₀]; exact hu2.pow 6)

end WeierstrassCurve
