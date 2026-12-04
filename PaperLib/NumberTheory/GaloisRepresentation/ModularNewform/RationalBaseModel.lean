/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveAffine
public import TauCeti.FieldTheory.FunctionField.Basic

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.RingTheory.TensorProduct.IsDomain

import all TauCeti.AlgebraicGeometry.ModularCurve.YOne

/-!
# Algebraic $\mathbb{Q}$-Model of $Y_1(L)$ and Complex Base-Change Comparison

For every integer $L \ge 5$, this module constructs the algebraic $\mathbb{Q}$-model of the modular
curve $Y_1(L)$ from the fine moduli scheme `EllObj.yOne (Spec (.of ℚ)) L`, proves the cartesian
base-change pullback square along $\mathrm{Spec}\,\mathbb{C} \to \mathrm{Spec}\,\mathbb{Q}$, and
deduces integrality, exact constant field $\mathbb{Q}$, one-variable function-field structure, and
the complex meromorphic comparison isomorphism
$\mathrm{Frac}(\mathbb{C} \otimes_{\mathbb{Q}} \mathrm{Y1RatFunctionField}(L))
\simeq_{\mathbb{C}} \mathcal{M}(X_1(L))$.

## Main definitions

* `specQ`, `specCtoQ`: $\mathrm{Spec}\,\mathbb{Q}$ and the base-change morphism
  $\mathrm{Spec}\,\mathbb{C} \to \mathrm{Spec}\,\mathbb{Q}$.
* `baseChangeCoordEquivOfIsPullback`, `tensorFractionRingEquivOfBaseChange`: general affine
  base-change coordinate-ring and fraction-field tensor comparison equivalences over
  $\mathbb{C}/\mathbb{Q}$.
* `Y1RatCoordRing L`, `Y1RatFunctionField L`: coordinate ring and function field of $Y_1(L)$ over
  $\mathbb{Q}$.
* `y1RatUniversalA L`, `y1RatUniversalB L`, `y1RatUniversalJ L`: universal Tate normal form
  coordinates and $j$-invariant in `Y1RatCoordRing L`.
* `y1RatBaseChangeCoordEquiv`, `y1RatBaseChangeFuncEquiv`, `y1RatComplexEquiv`: complex base-change
  and meromorphic function field isomorphisms.

## Main results

* `isDomain_of_complex_baseChange`, `isIntegrallyClosedIn_of_isDomain_complex_tensorProduct`,
  `isFunctionField_of_complex_baseChange`: general $\mathbb{Q}$-descent criteria from complex
  base-change comparisons.
* `isPullback_yOne_baseChange`: $Y_1(L)_{\mathbb{C}} \cong \mathrm{Spec}\,\mathbb{C}
  \times_{\mathrm{Spec}\,\mathbb{Q}} Y_1(L)_{\mathbb{Q}}$.
* `isDomain_y1RatCoordRing`, `isDomain_complex_tensorProduct_y1Rat`,
  `isIntegrallyClosedIn_y1RatFunctionField`, `isFunctionField_y1RatFunctionField`.

All results are proved under standard Lean axioms.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapters 2 and 4.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, Chapter 7.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer, 2009, Chapter 1.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory WeierstrassCurve
  TauCeti TauCeti.AlgebraicGeometry
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveAffine

open scoped TensorProduct WeierstrassCurve

namespace PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel

/-! ### Section 1: Base Scheme `Spec ℚ` and General Base-Change Utilities -/

section BaseChangeUtilities

/-- The rational base scheme $\mathrm{Spec}\,\mathbb{Q}$. -/
abbrev specQ : Scheme.{0} := Spec (.of ℚ)

/-- The canonical base-change morphism $\mathrm{Spec}\,\mathbb{C} \to \mathrm{Spec}\,\mathbb{Q}$. -/
def specCtoQ : specC ⟶ specQ :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))

/-- Every positive integer is invertible in every residue field of $\mathrm{Spec}\,\mathbb{Q}$. -/
theorem natCast_residueField_specQ_ne_zero (N : ℕ) [NeZero N] (b : specQ) :
    (N : specQ.residueField b) ≠ 0 :=
  AlgebraicGeometry.Spec.natCast_residueField_ne_zero (K := ℚ)
    (Nat.cast_ne_zero.mpr (NeZero.ne N)) b

/-- The canonical $\mathbb{Q}$-algebra structure on $\Gamma(X, \top)$ for a scheme over
$\mathrm{Spec}\,\mathbb{Q}$. -/
@[expose, instance_reducible]
def algebraOfSpecQ {X : Scheme.{0}} (f : X ⟶ specQ) : Algebra ℚ Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appTop).hom.toAlgebra

/-- The `Spec R ⟶ X` morphism over `specQ` induced by a $\mathbb{Q}$-algebra homomorphism
`Γ(X, ⊤) →ₐ[ℚ] R` when `X` is affine. -/
def specOfAlgHomQ {X : Scheme.{0}} [IsAffine X] [Algebra ℚ Γ(X, ⊤)]
    {R : Type} [CommRing R] [Algebra ℚ R] (φ : Γ(X, ⊤) →ₐ[ℚ] R) : Spec (.of R) ⟶ X :=
  Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.isoSpec.inv

theorem specOfAlgHomQ_comp {X : Scheme.{0}} [IsAffine X] {f : X ⟶ specQ}
    [Algebra ℚ Γ(X, ⊤)] (hf : algebraMap ℚ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appTop).hom)
    {R : Type} [CommRing R] [Algebra ℚ R] (φ : Γ(X, ⊤) →ₐ[ℚ] R) :
    specOfAlgHomQ φ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℚ R)) := by
  dsimp only [specOfAlgHomQ]
  rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp_assoc, ← Spec.map_comp]
  congr 1
  ext c
  have h := congrArg (fun ρ : ℚ →+* Γ(X, ⊤) ↦ φ (ρ c)) hf
  simpa [φ.commutes c] using h.symm

/-- The $\mathbb{Q}$-algebra homomorphism `Γ(X, ⊤) →ₐ[ℚ] R` induced by a morphism
`g : Spec R ⟶ X` over `specQ`. -/
def algHomOfSpecQ {X : Scheme.{0}} {f : X ⟶ specQ}
    [Algebra ℚ Γ(X, ⊤)] (hf : algebraMap ℚ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appTop).hom)
    {R : Type} [CommRing R] [Algebra ℚ R] (g : Spec (.of R) ⟶ X)
    (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℚ R))) :
    Γ(X, ⊤) →ₐ[ℚ] R where
  toRingHom := (g.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom
  commutes' c := by
    change (g.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) (algebraMap ℚ Γ(X, ⊤) c) = algebraMap ℚ R c
    rw [hf]
    change ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appTop ≫ g.appTop ≫
      (Scheme.ΓSpecIso (.of R)).hom) c = algebraMap ℚ R c
    rw [← Scheme.Hom.comp_appTop_assoc, hg, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rfl

theorem algHomOfSpecQ_apply {X : Scheme.{0}} {f : X ⟶ specQ}
    [Algebra ℚ Γ(X, ⊤)] (hf : algebraMap ℚ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appTop).hom)
    {R : Type} [CommRing R] [Algebra ℚ R] (g : Spec (.of R) ⟶ X)
    (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℚ R))) (x : Γ(X, ⊤)) :
    algHomOfSpecQ hf g hg x = (Scheme.ΓSpecIso (.of R)).hom (g.appTop x) := by rfl

theorem algHomOfSpecQ_specOfAlgHomQ {X : Scheme.{0}} [IsAffine X] {f : X ⟶ specQ}
    [Algebra ℚ Γ(X, ⊤)] (hf : algebraMap ℚ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appTop).hom)
    {R : Type} [CommRing R] [Algebra ℚ R] (φ : Γ(X, ⊤) →ₐ[ℚ] R) :
    algHomOfSpecQ hf (specOfAlgHomQ φ) (specOfAlgHomQ_comp hf φ) = φ := by
  ext x
  change ((specOfAlgHomQ φ).appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) x = φ x
  dsimp only [specOfAlgHomQ]
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  have hinv : X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
    have h : X.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(X, ⊤)).hom = 𝟙 _ := by
      rw [← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop, Scheme.toSpecΓ_isoSpec_inv,
        Scheme.Hom.id_appTop]
    rw [← Category.comp_id X.isoSpec.inv.appTop, ← (Scheme.ΓSpecIso Γ(X, ⊤)).hom_inv_id,
      ← Category.assoc, h, Category.id_comp]
  rw [hinv]
  change ((Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫ (Scheme.ΓSpecIso Γ(X, ⊤)).hom ≫
    CommRingCat.ofHom φ.toRingHom) x = φ x
  rw [Iso.inv_hom_id_assoc]; rfl

theorem specOfAlgHomQ_algHomOfSpecQ {X : Scheme.{0}} [IsAffine X] {f : X ⟶ specQ}
    [Algebra ℚ Γ(X, ⊤)] (hf : algebraMap ℚ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appTop).hom)
    {R : Type} [CommRing R] [Algebra ℚ R] (g : Spec (.of R) ⟶ X)
    (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℚ R))) :
    specOfAlgHomQ (algHomOfSpecQ hf g hg) = g := by
  dsimp only [specOfAlgHomQ]
  have hhom : CommRingCat.ofHom (algHomOfSpecQ hf g hg).toRingHom =
      g.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom := rfl
  rw [hhom, Spec.map_comp, Category.assoc, Scheme.isoSpec_inv_naturality,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

theorem algHomOfSpecQ_congr_base {X : Scheme.{0}} {f : X ⟶ specQ}
    [Algebra ℚ Γ(X, ⊤)] (hf : algebraMap ℚ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appTop).hom)
    {R : Type} [CommRing R] [Algebra ℚ R] {g₁ g₂ : Spec (.of R) ⟶ X}
    (hg₁ : g₁ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℚ R)))
    (hg₂ : g₂ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℚ R))) (h : g₁ = g₂) :
    algHomOfSpecQ hf g₁ hg₁ = algHomOfSpecQ hf g₂ hg₂ := by
  subst h; rfl

theorem algHomOfSpecQ_comp_specMap {X : Scheme.{0}} {f : X ⟶ specQ}
    [Algebra ℚ Γ(X, ⊤)] (hf : algebraMap ℚ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ f.appTop).hom)
    {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (g : Spec (.of R) ⟶ X) (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℚ R)))
    (ρ : R →ₐ[ℚ] S) :
    algHomOfSpecQ hf (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ g) (by
      rw [Category.assoc, hg, ← Spec.map_comp]; congr 1; ext c; exact ρ.commutes c) =
      ρ.comp (algHomOfSpecQ hf g hg) := by
  ext x
  change ((Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ g).appTop ≫
    (Scheme.ΓSpecIso (.of S)).hom) x = ρ ((g.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) x)
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc]; rfl

/-- Restrict an object of `Ell/B'` to `Ell/B` by postcomposing the base structure morphism
with `f : B' ⟶ B`. -/
abbrev forgetBaseEllObj {B B' : Scheme.{0}} (f : B' ⟶ B) (X : EllObj B') : EllObj B where
  base := X.base
  structureMap := X.structureMap ≫ f
  curve := X.curve

/-- Restrict a morphism of `Ell/B'` to `Ell/B` along `f : B' ⟶ B`. -/
abbrev forgetBaseEllHom {B B' : Scheme.{0}} (f : B' ⟶ B) {X Y : EllObj B'} (k : X ⟶ Y) :
    forgetBaseEllObj f X ⟶ forgetBaseEllObj f Y where
  base := k.base
  base_structureMap := by simp [reassoc_of% k.base_structureMap]
  total := k.total
  isPullback := k.isPullback
  zero_total := k.zero_total

/-- Base-change arrow `forgetBaseEllObj f (universalTate B') ⟶ universalTate B`. -/
def universalTateBaseChange {B B' : Scheme.{0}} (f : B' ⟶ B) :
    forgetBaseEllObj f (EllObj.universalTate B') ⟶ EllObj.universalTate B :=
  (EllObj.homProdCurveEquiv (forgetBaseEllObj f (EllObj.universalTate B'))).symm
    (EllObj.homProdCurveEquiv (EllObj.universalTate B') (𝟙 (EllObj.universalTate B')))

theorem universalTateBaseChange_base_snd {B B' : Scheme.{0}} (f : B' ⟶ B) :
    (universalTateBaseChange f).base ≫ prod.snd =
      (prod.snd : B' ⨯ Spec (.of (ULift.{0} UniversalTate.Ring)) ⟶ _) := by
  rw [← EllObj.homProdCurveEquiv_apply_fst]
  dsimp only [universalTateBaseChange]
  rw [Equiv.apply_symm_apply, EllObj.homProdCurveEquiv_apply_fst]
  simp

theorem pointsPullback_universalTateBaseChange {B B' : Scheme.{0}} (f : B' ⟶ B) :
    EllipticCurveGeom.pointsPullback (universalTateBaseChange f).isPullback
        (universalTateBaseChange f).zero_total (EllObj.universalTatePoint B) =
      EllObj.universalTatePoint B' := by
  refine (EllObj.pointsPullback_prodCurvePoint_eq_iff (universalTateBaseChange f)
    UniversalTate.pointHom (EllObj.universalTatePoint B')).mpr ?_
  dsimp only [universalTateBaseChange]
  rw [Equiv.apply_symm_apply]
  exact (EllObj.pointsPullback_prodCurvePoint_eq_iff (𝟙 (EllObj.universalTate B'))
    UniversalTate.pointHom (EllObj.universalTatePoint B')).mp (by
      rw [EllipticCurveGeom.pointsPullback_id]; rfl)

/-- From a pullback square of affine schemes over `specCtoQ : Spec ℂ ⟶ Spec ℚ`, build the canonical
$\mathbb{C}$-algebra isomorphism `ℂ ⊗[ℚ] Γ(XQ, ⊤) ≃ₐ[ℂ] Γ(XC, ⊤)`. -/
def baseChangeCoordEquivOfIsPullback {XC XQ : Scheme.{0}} [IsAffine XC] [IsAffine XQ]
    {fC : XC ⟶ specC} {fQ : XQ ⟶ specQ} {p : XC ⟶ XQ}
    [Algebra ℂ Γ(XC, ⊤)] [Algebra ℚ Γ(XQ, ⊤)]
    (hfC : algebraMap ℂ Γ(XC, ⊤) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ fC.appTop).hom)
    (hfQ : algebraMap ℚ Γ(XQ, ⊤) = ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ fQ.appTop).hom)
    (hpb : IsPullback p fC fQ specCtoQ) :
    ℂ ⊗[ℚ] Γ(XQ, ⊤) ≃ₐ[ℂ] Γ(XC, ⊤) := by
  let _ : Algebra ℚ Γ(XC, ⊤) :=
    ((algebraMap ℂ Γ(XC, ⊤)).comp (algebraMap ℚ ℂ)).toAlgebra
  have _ : IsScalarTower ℚ ℂ Γ(XC, ⊤) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let pAlg : Γ(XQ, ⊤) →ₐ[ℚ] Γ(XC, ⊤) :=
    { toRingHom := p.appTop.hom
      commutes' := fun q ↦ by
        change p.appTop (algebraMap ℚ Γ(XQ, ⊤) q) = algebraMap ℂ Γ(XC, ⊤) (algebraMap ℚ ℂ q)
        rw [hfQ, hfC]
        have hw : (fC ≫ specCtoQ).appTop = (p ≫ fQ).appTop := congrArg Scheme.Hom.appTop hpb.w.symm
        change ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ fQ.appTop ≫ p.appTop) q =
          (CommRingCat.ofHom (algebraMap ℚ ℂ) ≫ (Scheme.ΓSpecIso (.of ℂ)).inv ≫ fC.appTop) q
        have hnat : (Scheme.ΓSpecIso (.of ℚ)).inv ≫ specCtoQ.appTop =
            CommRingCat.ofHom (algebraMap ℚ ℂ) ≫ (Scheme.ΓSpecIso (.of ℂ)).inv := by
          rw [specCtoQ, ← Category.comp_id ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ _),
            ← (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id, ← Category.assoc,
            Category.assoc (Scheme.ΓSpecIso (.of ℚ)).inv _ (Scheme.ΓSpecIso (.of ℂ)).hom,
            Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
        rw [← Scheme.Hom.comp_appTop, ← hw, Scheme.Hom.comp_appTop, ← Category.assoc, hnat,
          Category.assoc] }
  let fwd : ℂ ⊗[ℚ] Γ(XQ, ⊤) →ₐ[ℂ] Γ(XC, ⊤) :=
    Algebra.TensorProduct.lift (Algebra.ofId ℂ Γ(XC, ⊤)) pAlg (fun _ _ ↦ Commute.all _ _)
  let sQ : Spec (.of (ℂ ⊗[ℚ] Γ(XQ, ⊤))) ⟶ XQ :=
    specOfAlgHomQ (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := Γ(XQ, ⊤)))
  let sC : Spec (.of (ℂ ⊗[ℚ] Γ(XQ, ⊤))) ⟶ specC :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℂ ⊗[ℚ] Γ(XQ, ⊤))))
  have hs_comm : sQ ≫ fQ = sC ≫ specCtoQ := by
    rw [specOfAlgHomQ_comp hfQ, specCtoQ, ← Spec.map_comp]
    rfl
  let s : Spec (.of (ℂ ⊗[ℚ] Γ(XQ, ⊤))) ⟶ XC := hpb.lift sQ sC hs_comm
  have hs_C : s ≫ fC = sC := hpb.lift_snd sQ sC hs_comm
  have hs_Q : s ≫ p = sQ := hpb.lift_fst sQ sC hs_comm
  let bwd : Γ(XC, ⊤) →ₐ[ℂ] ℂ ⊗[ℚ] Γ(XQ, ⊤) := algHomOfSpec hfC s hs_C
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · have hcomp_alg : fwd.comp bwd =
        algHomOfSpec hfC (Spec.map (CommRingCat.ofHom fwd.toRingHom) ≫ s) (by
          rw [Category.assoc, hs_C, ← Spec.map_comp]; congr 1; ext c; exact fwd.commutes c) :=
      (algHomOfSpec_comp_specMap hfC s hs_C fwd).symm
    have hiso_C : XC.isoSpec.inv ≫ fC = Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(XC, ⊤))) := by
      rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
      congr 1; ext c; exact (congrArg (fun ρ : ℂ →+* Γ(XC, ⊤) ↦ ρ c) hfC).symm
    have hid_alg : AlgHom.id ℂ Γ(XC, ⊤) = algHomOfSpec hfC XC.isoSpec.inv hiso_C := by
      ext x
      rw [AlgHom.id_apply, algHomOfSpec_apply]
      have hinv : XC.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(XC, ⊤)).hom = 𝟙 _ := by
        rw [← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop, Scheme.toSpecΓ_isoSpec_inv,
          Scheme.Hom.id_appTop]
      exact (congrArg (fun φ : Γ(XC, ⊤) ⟶ Γ(XC, ⊤) ↦ φ x) hinv).symm
    have hspec : Spec.map (CommRingCat.ofHom fwd.toRingHom) ≫ s = XC.isoSpec.inv := by
      apply hpb.hom_ext
      · rw [Category.assoc, hs_Q]
        dsimp only [sQ, specOfAlgHomQ]
        rw [← Spec.map_comp_assoc]
        have hinc : CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := Γ(XQ, ⊤))).toRingHom ≫
            CommRingCat.ofHom fwd.toRingHom = p.appTop := by
          ext a
          change fwd ((1 : ℂ) ⊗ₜ[ℚ] a) = p.appTop a
          dsimp only [fwd]
          rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
          rfl
        rw [hinc, Scheme.isoSpec_inv_naturality]
      · rw [Category.assoc, hs_C, ← Spec.map_comp, hiso_C]
        congr 1; ext c; exact fwd.commutes c
    rw [hcomp_alg, hid_alg]
    exact algHomOfSpec_congr_base hfC _ _ hspec
  · apply Algebra.TensorProduct.ext'
    intro c a
    have htmul : c ⊗ₜ[ℚ] a = c • ((1 : ℂ) ⊗ₜ[ℚ] a) := by
      change c ⊗ₜ[ℚ] a = (c * 1) ⊗ₜ[ℚ] a
      rw [mul_one]
    rw [htmul, map_smul, map_smul]
    congr 1
    change algHomOfSpec hfC s hs_C (fwd ((1 : ℂ) ⊗ₜ[ℚ] a)) = (1 : ℂ) ⊗ₜ[ℚ] a
    have hfwd1 : fwd ((1 : ℂ) ⊗ₜ[ℚ] a) = p.appTop a := by
      dsimp only [fwd]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    rw [hfwd1, algHomOfSpec_apply]
    change ((s ≫ p).appTop ≫ (Scheme.ΓSpecIso (.of (ℂ ⊗[ℚ] Γ(XQ, ⊤)))).hom) a = _
    have hsQ_hom : (s ≫ p).appTop ≫ (Scheme.ΓSpecIso (.of (ℂ ⊗[ℚ] Γ(XQ, ⊤)))).hom =
        sQ.appTop ≫ (Scheme.ΓSpecIso (.of (ℂ ⊗[ℚ] Γ(XQ, ⊤)))).hom := by
      rw [hs_Q]
    rw [hsQ_hom]
    have hback := congrArg (fun ρ : Γ(XQ, ⊤) →ₐ[ℚ] ℂ ⊗[ℚ] Γ(XQ, ⊤) ↦ ρ a)
      (algHomOfSpecQ_specOfAlgHomQ hfQ
        (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := Γ(XQ, ⊤))))
    exact hback

theorem baseChangeCoordEquivOfIsPullback_tmul {XC XQ : Scheme.{0}} [IsAffine XC] [IsAffine XQ]
    {fC : XC ⟶ specC} {fQ : XQ ⟶ specQ} {p : XC ⟶ XQ}
    [Algebra ℂ Γ(XC, ⊤)] [Algebra ℚ Γ(XQ, ⊤)]
    (hfC : algebraMap ℂ Γ(XC, ⊤) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ fC.appTop).hom)
    (hfQ : algebraMap ℚ Γ(XQ, ⊤) = ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ fQ.appTop).hom)
    (hpb : IsPullback p fC fQ specCtoQ) (c : ℂ) (a : Γ(XQ, ⊤)) :
    baseChangeCoordEquivOfIsPullback hfC hfQ hpb (c ⊗ₜ[ℚ] a) =
      algebraMap ℂ Γ(XC, ⊤) c * p.appTop a := by
  unfold baseChangeCoordEquivOfIsPullback
  simp only [AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
  rfl

/-- From a base-change isomorphism `e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC` into an integral domain `AC`,
`AQ` is an integral domain. -/
theorem isDomain_of_complex_baseChange {AQ AC : Type*} [CommRing AQ] [CommRing AC]
    [Algebra ℚ AQ] [Algebra ℂ AC] [IsDomain AC] (e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC) :
    IsDomain AQ := by
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := AQ)) := by
    obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
      (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap ℚ ℂ)))
    let proj : ℂ ⊗[ℚ] AQ →ₗ[ℚ] AQ :=
      TensorProduct.lift ((LinearMap.lsmul ℚ AQ).comp f)
    intro a b hab
    have h1 := congrArg proj hab
    have hproj (x : AQ) : proj ((1 : ℂ) ⊗ₜ[ℚ] x) = x := by
      change (f 1) • x = x
      have hf1 : f 1 = 1 := by
        simpa using LinearMap.congr_fun hf 1
      rw [hf1, one_smul]
    simpa [hproj] using h1
  exact Function.Injective.isDomain (e.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := AQ)).toRingHom)
    (e.injective.comp hinj)

/-- For any $\mathbb{Q}$-field `F₀` such that `ℂ ⊗[ℚ] F₀` is an integral domain, $\mathbb{Q}$ is
integrally closed in `F₀`. -/
theorem isIntegrallyClosedIn_of_isDomain_complex_tensorProduct {F₀ : Type*} [Field F₀]
    [Algebra ℚ F₀] [IsDomain (ℂ ⊗[ℚ] F₀)] : IsIntegrallyClosedIn ℚ F₀ := by
  rw [isIntegrallyClosedIn_iff_forall_isAlgebraic]
  intro x hx_alg
  have hx : IsIntegral ℚ x := hx_alg.isIntegral
  let p : Polynomial ℚ := minpoly ℚ x
  have hp_monic : p.Monic := minpoly.monic hx
  have hp_splits : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hprod : p.map (algebraMap ℚ ℂ) =
      ((p.map (algebraMap ℚ ℂ)).roots.map fun r : ℂ ↦ Polynomial.X - Polynomial.C r).prod := by
    have h := hp_splits.eq_prod_roots
    rw [(hp_monic.map (algebraMap ℚ ℂ)).leadingCoeff, map_one, one_mul] at h
    exact h
  let incL : ℂ →+* ℂ ⊗[ℚ] F₀ := (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)
    (A := ℂ) (B := F₀)).toRingHom
  let incR : F₀ →+* ℂ ⊗[ℚ] F₀ := (Algebra.TensorProduct.includeRight (R := ℚ)
    (A := ℂ) (B := F₀)).toRingHom
  have heval0 : (p.map (algebraMap ℚ ℂ)).eval₂ incL ((1 : ℂ) ⊗ₜ[ℚ] x) = 0 := by
    rw [Polynomial.eval₂_map]
    have hcomp : incL.comp (algebraMap ℚ ℂ) = incR.comp (algebraMap ℚ F₀) := by
      ext q; simp [incL, incR]
    rw [hcomp]
    have hhom : Polynomial.eval₂ (incR.comp (algebraMap ℚ F₀)) (incR x) p =
        incR (Polynomial.aeval x p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    change Polynomial.eval₂ (incR.comp (algebraMap ℚ F₀)) (incR x) p = 0
    rw [hhom, minpoly.aeval ℚ x, map_zero]
  rw [hprod, Polynomial.eval₂_multiset_prod] at heval0
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp heval0)
  obtain ⟨r₀, -, rfl⟩ := Multiset.mem_map.mp hr
  have hsub0 : (1 : ℂ) ⊗ₜ[ℚ] x - r₀ ⊗ₜ[ℚ] (1 : F₀) = 0 := by
    simpa [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, incL] using hr0
  have heq : (1 : ℂ) ⊗ₜ[ℚ] x = r₀ ⊗ₜ[ℚ] (1 : F₀) := sub_eq_zero.mp hsub0
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap ℚ ℂ)))
  let proj : ℂ ⊗[ℚ] F₀ →ₗ[ℚ] F₀ := TensorProduct.lift ((LinearMap.lsmul ℚ F₀).comp f)
  have h1 := congrArg proj heq
  have hf1 : f 1 = 1 := by simpa using LinearMap.congr_fun hf 1
  refine ⟨f r₀, ?_⟩
  change (f 1) • x = (f r₀) • (1 : F₀) at h1
  rw [hf1, one_smul, Algebra.smul_def, mul_one] at h1
  exact h1.symm

private def baseChangeIncQ {AQ AC : Type*} [CommRing AQ] [CommRing AC]
    [Algebra ℚ AQ] [Algebra ℂ AC] [IsDomain AC] [CharZero (FractionRing AC)]
    (e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC) : AQ →ₐ[ℚ] FractionRing AC where
  toRingHom := ((algebraMap AC (FractionRing AC)).comp e.toRingHom).comp
    (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := AQ)).toRingHom
  commutes' q := by
    change algebraMap AC (FractionRing AC) (e ((1 : ℂ) ⊗ₜ[ℚ] algebraMap ℚ AQ q)) =
      algebraMap ℚ (FractionRing AC) q
    have h1 : (1 : ℂ) ⊗ₜ[ℚ] algebraMap ℚ AQ q = algebraMap ℚ ℂ q ⊗ₜ[ℚ] (1 : AQ) := by
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rw [h1]
    have h2 : e (algebraMap ℚ ℂ q ⊗ₜ[ℚ] (1 : AQ)) = algebraMap ℂ AC (algebraMap ℚ ℂ q) :=
      e.commutes (algebraMap ℚ ℂ q)
    rw [h2, ← IsScalarTower.algebraMap_apply ℂ AC (FractionRing AC)]
    simp

private theorem baseChangeIncQ_injective {AQ AC : Type*} [CommRing AQ] [CommRing AC]
    [Algebra ℚ AQ] [Algebra ℂ AC] [IsDomain AC] [CharZero (FractionRing AC)]
    (e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC) : Function.Injective (baseChangeIncQ e) := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap ℚ ℂ)))
  let proj : ℂ ⊗[ℚ] AQ →ₗ[ℚ] AQ := TensorProduct.lift ((LinearMap.lsmul ℚ AQ).comp f)
  have hinc : Function.Injective
      (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := AQ)) := fun a b hab ↦ by
    have hf1 : f 1 = 1 := by simpa using LinearMap.congr_fun hf 1
    simpa [proj, hf1] using congrArg proj hab
  exact (IsFractionRing.injective AC (FractionRing AC)).comp (e.injective.comp hinc)

/-- Canonical injective $\mathbb{C}$-algebra homomorphism
`ℂ ⊗[ℚ] FractionRing AQ →ₐ[ℂ] FractionRing AC` associated to `e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC`. -/
def tensorFractionRingMapOfBaseChange {AQ AC : Type*} [CommRing AQ] [CommRing AC]
    [Algebra ℚ AQ] [Algebra ℂ AC] [IsDomain AC] [IsDomain AQ] (e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC) :
    ℂ ⊗[ℚ] FractionRing AQ →ₐ[ℂ] FractionRing AC :=
  have _ : CharZero (FractionRing AC) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (FractionRing AC)).injective
  have _ : IsScalarTower ℚ ℂ (FractionRing AC) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  Algebra.TensorProduct.lift (Algebra.ofId ℂ (FractionRing AC))
    (IsFractionRing.liftAlgHom (g := baseChangeIncQ e) (baseChangeIncQ_injective e))
    (fun _ _ ↦ Commute.all _ _)

theorem tensorFractionRingMapOfBaseChange_tmul_algebraMap {AQ AC : Type*} [CommRing AQ]
    [CommRing AC] [Algebra ℚ AQ] [Algebra ℂ AC] [IsDomain AC] [IsDomain AQ]
    (e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC) (c : ℂ) (a : AQ) :
    tensorFractionRingMapOfBaseChange e (c ⊗ₜ[ℚ] algebraMap AQ (FractionRing AQ) a) =
      algebraMap AC (FractionRing AC) (e (c ⊗ₜ[ℚ] a)) := by
  have _ : CharZero (FractionRing AC) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (FractionRing AC)).injective
  have _ : IsScalarTower ℚ ℂ (FractionRing AC) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  unfold tensorFractionRingMapOfBaseChange
  rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
  have h1 : IsFractionRing.liftAlgHom (K := FractionRing AQ)
      (g := baseChangeIncQ e) (baseChangeIncQ_injective e) (algebraMap AQ (FractionRing AQ) a) =
      baseChangeIncQ e a :=
    IsFractionRing.lift_algebraMap (K := FractionRing AQ)
      (g := (baseChangeIncQ e).toRingHom) (baseChangeIncQ_injective e) a
  rw [h1]
  change algebraMap ℂ (FractionRing AC) c *
      algebraMap AC (FractionRing AC) (e ((1 : ℂ) ⊗ₜ[ℚ] a)) =
    algebraMap AC (FractionRing AC) (e (c ⊗ₜ[ℚ] a))
  rw [IsScalarTower.algebraMap_apply ℂ AC (FractionRing AC), ← map_mul, ← e.commutes c,
    ← map_mul]
  congr 2
  simp

theorem tensorFractionRingMapOfBaseChange_injective {AQ AC : Type*} [CommRing AQ] [CommRing AC]
    [Algebra ℚ AQ] [Algebra ℂ AC] [IsDomain AC] [IsDomain AQ] (e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC) :
    Function.Injective (tensorFractionRingMapOfBaseChange e) := by
  have hex : ∀ t : ℂ ⊗[ℚ] FractionRing AQ, ∃ (b : AQ) (_ : b ≠ 0) (t₀ : ℂ ⊗[ℚ] AQ),
      ((1 : ℂ) ⊗ₜ[ℚ] algebraMap AQ (FractionRing AQ) b) * t =
        Algebra.TensorProduct.map (AlgHom.id ℚ ℂ)
          (IsScalarTower.toAlgHom ℚ AQ (FractionRing AQ)) t₀ := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      obtain ⟨⟨a, ⟨b, hb⟩⟩, hx⟩ := IsLocalization.mk'_surjective (nonZeroDivisors AQ) x
      change IsLocalization.mk' (FractionRing AQ) a ⟨b, hb⟩ = x at hx
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      refine ⟨b, hb0, c ⊗ₜ[ℚ] a, ?_⟩
      change ((1 : ℂ) ⊗ₜ[ℚ] algebraMap AQ (FractionRing AQ) b) * (c ⊗ₜ[ℚ] x) =
        c ⊗ₜ[ℚ] algebraMap AQ (FractionRing AQ) a
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← hx,
        IsLocalization.mk'_spec' (FractionRing AQ) a ⟨b, hb⟩]
    | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨b₁, hb₁, s₁, hs₁⟩ := ih₁
      obtain ⟨b₂, hb₂, s₂, hs₂⟩ := ih₂
      refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂,
        ((1 : ℂ) ⊗ₜ[ℚ] b₂) * s₁ + ((1 : ℂ) ⊗ₜ[ℚ] b₁) * s₂, ?_⟩
      have hm (u : AQ) :
          (Algebra.TensorProduct.map (AlgHom.id ℚ ℂ)
            (IsScalarTower.toAlgHom ℚ AQ (FractionRing AQ))) ((1 : ℂ) ⊗ₜ[ℚ] u) =
            (1 : ℂ) ⊗ₜ[ℚ] algebraMap AQ (FractionRing AQ) u := rfl
      rw [map_add, map_mul, map_mul, map_mul, hm b₂, hm b₁, ← hs₁, ← hs₂, mul_add]
      have hmul : (1 : ℂ) ⊗ₜ[ℚ] (algebraMap AQ (FractionRing AQ) b₁ *
            algebraMap AQ (FractionRing AQ) b₂) =
          ((1 : ℂ) ⊗ₜ[ℚ] algebraMap AQ (FractionRing AQ) b₁) *
            ((1 : ℂ) ⊗ₜ[ℚ] algebraMap AQ (FractionRing AQ) b₂) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hmul]; ring
  have hcomp : ∀ s : ℂ ⊗[ℚ] AQ, tensorFractionRingMapOfBaseChange e
      (Algebra.TensorProduct.map (AlgHom.id ℚ ℂ)
        (IsScalarTower.toAlgHom ℚ AQ (FractionRing AQ)) s) =
      algebraMap AC (FractionRing AC) (e s) := fun s ↦ by
    induction s using TensorProduct.inductionOn with
    | tmul c a => exact tensorFractionRingMapOfBaseChange_tmul_algebraMap e c a
    | add s₁ s₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨b, hb0, t₀, ht₀⟩ := hex t
  have he0 : algebraMap AC (FractionRing AC) (e t₀) = 0 := by
    rw [← hcomp t₀, ← ht₀, map_mul, ht, mul_zero]
  have ht₀_eq : t₀ = 0 := e.injective ((IsFractionRing.injective AC (FractionRing AC))
    (he0.trans (map_zero (algebraMap AC (FractionRing AC))).symm) |>.trans (map_zero e).symm)
  rw [ht₀_eq, map_zero] at ht₀
  have hunit : IsUnit ((1 : ℂ) ⊗ₜ[ℚ] algebraMap AQ (FractionRing AQ) b) :=
    isUnit_iff_exists_inv.mpr ⟨(1 : ℂ) ⊗ₜ[ℚ] (algebraMap AQ (FractionRing AQ) b)⁻¹, by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective AQ _)).mpr hb0)]
      rfl⟩
  exact hunit.mul_right_eq_zero.mp ht₀

theorem isDomain_tensorFractionRing_of_baseChange {AQ AC : Type*} [CommRing AQ] [CommRing AC]
    [Algebra ℚ AQ] [Algebra ℂ AC] [IsDomain AC] [IsDomain AQ] (e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC) :
    IsDomain (ℂ ⊗[ℚ] FractionRing AQ) :=
  Function.Injective.isDomain (tensorFractionRingMapOfBaseChange e).toRingHom
    (tensorFractionRingMapOfBaseChange_injective e)

/-- The canonical isomorphism `FractionRing (ℂ ⊗[ℚ] FractionRing AQ) ≃ₐ[ℂ] FractionRing AC`
induced by a base-change equivalence `e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC` into an integral domain `AC`. -/
def tensorFractionRingEquivOfBaseChange {AQ AC : Type*} [CommRing AQ] [CommRing AC]
    [Algebra ℚ AQ] [Algebra ℂ AC] [IsDomain AC] [IsDomain AQ] (e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC) :
    let _ := isDomain_tensorFractionRing_of_baseChange e
    FractionRing (ℂ ⊗[ℚ] FractionRing AQ) ≃ₐ[ℂ] FractionRing AC := by
  let _ := isDomain_tensorFractionRing_of_baseChange e
  let φ : FractionRing (ℂ ⊗[ℚ] FractionRing AQ) →ₐ[ℂ] FractionRing AC :=
    IsFractionRing.liftAlgHom (g := tensorFractionRingMapOfBaseChange e)
      (tensorFractionRingMapOfBaseChange_injective e)
  refine AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, fun y ↦ ?_⟩
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hy⟩ := IsLocalization.mk'_surjective (nonZeroDivisors AC) y
  change IsLocalization.mk' (FractionRing AC) a ⟨b, hb⟩ = y at hy
  subst hy
  have hcomp : ∀ s : ℂ ⊗[ℚ] AQ, tensorFractionRingMapOfBaseChange e
      (Algebra.TensorProduct.map (AlgHom.id ℚ ℂ)
        (IsScalarTower.toAlgHom ℚ AQ (FractionRing AQ)) s) =
      algebraMap AC (FractionRing AC) (e s) := fun s ↦ by
    induction s using TensorProduct.inductionOn with
    | tmul c r => exact tensorFractionRingMapOfBaseChange_tmul_algebraMap e c r
    | add s₁ s₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  have him (x : AC) : ∃ t : ℂ ⊗[ℚ] FractionRing AQ,
      tensorFractionRingMapOfBaseChange e t = algebraMap AC (FractionRing AC) x :=
    ⟨Algebra.TensorProduct.map (AlgHom.id ℚ ℂ)
      (IsScalarTower.toAlgHom ℚ AQ (FractionRing AQ)) (e.symm x), by
      rw [hcomp, e.apply_symm_apply]⟩
  obtain ⟨ta, hta⟩ := him a
  obtain ⟨tb, htb⟩ := him b
  refine ⟨algebraMap (ℂ ⊗[ℚ] FractionRing AQ) _ ta /
    algebraMap (ℂ ⊗[ℚ] FractionRing AQ) _ tb, ?_⟩
  rw [map_div₀]
  have hlift (t : ℂ ⊗[ℚ] FractionRing AQ) :
      φ (algebraMap (ℂ ⊗[ℚ] FractionRing AQ) _ t) = tensorFractionRingMapOfBaseChange e t :=
    IsFractionRing.lift_algebraMap (K := FractionRing (ℂ ⊗[ℚ] FractionRing AQ))
      (g := (tensorFractionRingMapOfBaseChange e).toRingHom)
      (tensorFractionRingMapOfBaseChange_injective e) t
  rw [hlift ta, hlift tb, hta, htb, IsFractionRing.mk'_eq_div]

theorem tensorFractionRingEquivOfBaseChange_algebraMap_tmul {AQ AC : Type*} [CommRing AQ]
    [CommRing AC] [Algebra ℚ AQ] [Algebra ℂ AC] [IsDomain AC] [IsDomain AQ]
    (e : ℂ ⊗[ℚ] AQ ≃ₐ[ℂ] AC) (c : ℂ) (a : AQ) :
    let _ := isDomain_tensorFractionRing_of_baseChange e
    tensorFractionRingEquivOfBaseChange e
        (algebraMap (ℂ ⊗[ℚ] FractionRing AQ) _ (c ⊗ₜ[ℚ] algebraMap AQ (FractionRing AQ) a)) =
      algebraMap AC (FractionRing AC) (e (c ⊗ₜ[ℚ] a)) := by
  let _ := isDomain_tensorFractionRing_of_baseChange e
  change IsFractionRing.lift (K := FractionRing (ℂ ⊗[ℚ] FractionRing AQ))
      (g := (tensorFractionRingMapOfBaseChange e).toRingHom)
      (tensorFractionRingMapOfBaseChange_injective e)
      (algebraMap (ℂ ⊗[ℚ] FractionRing AQ) _ (c ⊗ₜ[ℚ] algebraMap AQ (FractionRing AQ) a)) = _
  rw [IsFractionRing.lift_algebraMap (K := FractionRing (ℂ ⊗[ℚ] FractionRing AQ))
      (g := (tensorFractionRingMapOfBaseChange e).toRingHom)
      (tensorFractionRingMapOfBaseChange_injective e),
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    tensorFractionRingMapOfBaseChange_tmul_algebraMap]

/-- **Linear-disjointness function-field descent**: if `F₀ / ℚ` is a field, `ℂ ⊗[ℚ] F₀` is a domain,
and `e : FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] M` maps `1 ⊗ₜ x₀` to a transcendental element `x_ℂ` over
which `M` is finite-dimensional (`FiniteDimensional (RatFunc ℂ) M`), then `F₀` is a one-variable
algebraic function field over `ℚ`. -/
theorem isFunctionField_of_complex_baseChange {F₀ M : Type*} [Field F₀] [Algebra ℚ F₀]
    [Field M] [Algebra ℂ M]
    (e : FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] M) (x₀ : F₀)
    (ratHom : RatFunc ℂ →ₐ[ℂ] M) (hrat_inj : Function.Injective ratHom)
    (hrat_X : ratHom RatFunc.X =
      e (algebraMap (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀)) ((1 : ℂ) ⊗ₜ[ℚ] x₀)))
    (hfd : let _ := ratHom.toRingHom.toAlgebra; FiniteDimensional (RatFunc ℂ) M) :
    IsFunctionField ℚ F₀ := by
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap ℂ M).injective
  have _ : IsScalarTower ℚ ℂ M := IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  let _ : Algebra (RatFunc ℂ) M := ratHom.toRingHom.toAlgebra
  have _ : IsScalarTower ℂ (RatFunc ℂ) M :=
    IsScalarTower.of_algebraMap_eq' ratHom.comp_algebraMap.symm
  have _ : FiniteDimensional (RatFunc ℂ) M := hfd
  let fMap : F₀ →ₐ[ℚ] M :=
    (e.toAlgHom.restrictScalars ℚ).comp
      ((IsScalarTower.toAlgHom ℚ (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀))).comp
        (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ) (B := F₀)))
  have haeval_C (Q : Polynomial ℂ) :
      ratHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) Q) = Polynomial.aeval (fMap x₀) Q := by
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow,
        map_pow, RatFunc.algebraMap_X, hrat_X, Polynomial.aeval_C, Polynomial.aeval_X]
      congr 1
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ)]
      exact ratHom.commutes c
  have htr : Transcendental ℚ x₀ := by
    intro halg
    obtain ⟨P, hP0, hPeval⟩ := halg
    have hPℂ : P.map (algebraMap ℚ ℂ) ≠ 0 := by
      intro h0
      exact hP0 (Polynomial.map_injective (algebraMap ℚ ℂ) (RingHom.injective _)
        (h0.trans (Polynomial.map_zero _).symm))
    have h0 : ratHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.map (algebraMap ℚ ℂ))) = 0 := by
      rw [haeval_C, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, hPeval,
        map_zero]
    exact hPℂ ((IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))
      ((hrat_inj (h0.trans (map_zero ratHom).symm)).trans
        (map_zero (algebraMap (Polynomial ℂ) (RatFunc ℂ))).symm))
  let K₀ := IntermediateField.adjoin ℚ ({x₀} : Set F₀)
  set d := Module.finrank (RatFunc ℂ) M
  have hli_bound : ∀ (v : Fin (d + 1) → F₀), ¬ LinearIndependent K₀ v := by
    intro v hv
    have hld : ¬ LinearIndependent (RatFunc ℂ) (fMap ∘ v) := fun hli ↦ by
      have hcard := hli.fintype_card_le_finrank
      simp [d] at hcard
    rw [Fintype.not_linearIndependent_iff] at hld
    obtain ⟨g, hgsum, i₀, hi₀⟩ := hld
    have hex_num (i : Fin (d + 1)) : ∃ (p q : Polynomial ℂ), q ≠ 0 ∧
        g i = algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q := by
      obtain ⟨⟨p, ⟨q, hq⟩⟩, hgi⟩ :=
        IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℂ)) (g i)
      change IsLocalization.mk' (RatFunc ℂ) p ⟨q, hq⟩ = g i at hgi
      exact ⟨p, q, nonZeroDivisors.ne_zero hq, by rw [← hgi, IsFractionRing.mk'_eq_div]⟩
    choose p q hq0 hg_eq using hex_num
    let D : Polynomial ℂ := ∏ i : Fin (d + 1), q i
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq0 i
    let P : Fin (d + 1) → Polynomial ℂ := fun i ↦
      p i * ∏ j ∈ Finset.univ.erase i, q j
    have hP_eq (i : Fin (d + 1)) :
        algebraMap (Polynomial ℂ) (RatFunc ℂ) D * g i =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (P i) := by
      have hqi_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) (q i) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hq0 i)
      have hD_split : D = q i * ∏ j ∈ Finset.univ.erase i, q j :=
        (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
      rw [hg_eq i, hD_split, map_mul]
      field_simp [hqi_ne]
      simp [P, map_mul, mul_comm]
    have hPi₀ : P i₀ ≠ 0 := by
      intro h0
      have h1 := hP_eq i₀
      rw [h0, map_zero] at h1
      rcases mul_eq_zero.mp h1 with hD' | hg'
      · exact hD0 ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp hD')
      · exact hi₀ hg'
    have hsumP : ∑ i : Fin (d + 1), Polynomial.aeval (fMap x₀) (P i) * fMap (v i) = 0 := by
      have hmul := congrArg (fun z : M ↦ algebraMap (RatFunc ℂ) M
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) * z) hgsum
      rw [mul_zero, Finset.mul_sum] at hmul
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmul
      have h1 : algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) (P i)) =
          Polynomial.aeval (fMap x₀) (P i) := haeval_C (P i)
      rw [← h1, ← hP_eq i, map_mul, mul_assoc]
      rfl
    have htensor0 : ∑ i : Fin (d + 1),
        ∑ k ∈ Finset.range ((P i).natDegree + 1),
          ((P i).coeff k) ⊗ₜ[ℚ] (x₀ ^ k * v i) = (0 : ℂ ⊗[ℚ] F₀) := by
      apply IsFractionRing.injective (ℂ ⊗[ℚ] F₀) (FractionRing (ℂ ⊗[ℚ] F₀))
      apply e.injective
      rw [map_zero, map_zero, map_sum, map_sum]
      rw [← hsumP]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, map_sum, Polynomial.aeval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsplit : ((P i).coeff k) ⊗ₜ[ℚ] (x₀ ^ k * v i) =
          algebraMap ℂ (ℂ ⊗[ℚ] F₀) ((P i).coeff k) * ((1 : ℂ) ⊗ₜ[ℚ] (x₀ ^ k * v i)) := by
        change ((P i).coeff k) ⊗ₜ[ℚ] (x₀ ^ k * v i) =
          ((P i).coeff k ⊗ₜ[ℚ] (1 : F₀)) * ((1 : ℂ) ⊗ₜ[ℚ] (x₀ ^ k * v i))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have htm : e (algebraMap (ℂ ⊗[ℚ] F₀) _ (((P i).coeff k) ⊗ₜ[ℚ] (x₀ ^ k * v i))) =
          (P i).coeff k • (fMap x₀ ^ k * fMap (v i)) := by
        rw [hsplit, map_mul, map_mul, ← IsScalarTower.algebraMap_apply ℂ (ℂ ⊗[ℚ] F₀),
          e.commutes, ← Algebra.smul_def, ← map_pow, ← map_mul]
        rfl
      rw [htm, smul_mul_assoc]
    set k₀ := (P i₀).natDegree
    have hk₀ : (P i₀).coeff k₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPi₀
    let l : ℚ →ₗ[ℚ] ℂ := LinearMap.toSpanSingleton ℚ ℂ ((P i₀).coeff k₀)
    have hl_inj : Function.Injective l := fun a b hab ↦ by
      change a • (P i₀).coeff k₀ = b • (P i₀).coeff k₀ at hab
      rw [Algebra.smul_def, Algebra.smul_def] at hab
      exact (RingHom.injective (algebraMap ℚ ℂ)) (mul_right_cancel₀ hk₀ hab)
    obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective l (LinearMap.ker_eq_bot.mpr hl_inj)
    have hf_val : f ((P i₀).coeff k₀) = 1 := by
      simpa [l] using LinearMap.congr_fun hf 1
    let proj : ℂ ⊗[ℚ] F₀ →ₗ[ℚ] F₀ := TensorProduct.lift ((LinearMap.lsmul ℚ F₀).comp f)
    have hproj0 := congrArg proj htensor0
    rw [map_zero, map_sum] at hproj0
    let Q : Fin (d + 1) → Polynomial ℚ := fun i ↦
      ∑ k ∈ Finset.range ((P i).natDegree + 1), Polynomial.monomial k (f ((P i).coeff k))
    have hQ_coeff (i : Fin (d + 1)) (k : ℕ) : (Q i).coeff k = f ((P i).coeff k) := by
      have hsum_c : (Q i).coeff k =
          ∑ b ∈ Finset.range ((P i).natDegree + 1),
            (Polynomial.monomial b (f ((P i).coeff b))).coeff k :=
        map_sum (Polynomial.lcoeff ℚ k) _ _
      rw [hsum_c]
      simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hk : k ∈ Finset.range ((P i).natDegree + 1)
      · rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd hk h)]; simp
      · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ k from fun h ↦ hk (h ▸ hb)]]
        have hgt : (P i).natDegree < k := by
          simp only [Finset.mem_range, not_lt] at hk; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    have hQi₀ : Q i₀ ≠ 0 := fun h0 ↦ by
      have := congrArg (fun R : Polynomial ℚ ↦ R.coeff k₀) h0
      rw [hQ_coeff, hf_val, Polynomial.coeff_zero] at this
      exact one_ne_zero this
    have hmem_K₀ (R : Polynomial ℚ) : Polynomial.aeval x₀ R ∈ K₀ := by
      induction R using Polynomial.induction_on' with
      | add R₁ R₂ ih₁ ih₂ => rw [map_add]; exact K₀.add_mem ih₁ ih₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X]
        exact K₀.mul_mem (K₀.algebraMap_mem c)
          (pow_mem (IntermediateField.subset_adjoin ℚ {x₀} (Set.mem_singleton x₀)) n)
    let aQ : Fin (d + 1) → K₀ := fun i ↦ ⟨Polynomial.aeval x₀ (Q i), hmem_K₀ (Q i)⟩
    have hrel : ∑ i : Fin (d + 1), aQ i • v i = 0 := by
      rw [← hproj0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Polynomial.aeval x₀ (Q i) * v i = _
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, mul_assoc]
      change (algebraMap ℚ F₀ (f ((P i).coeff k))) * (x₀ ^ k * v i) =
        f ((P i).coeff k) • (x₀ ^ k * v i)
      rw [Algebra.smul_def]
    have h0 : aQ i₀ = 0 := Fintype.linearIndependent_iff.mp hv aQ hrel i₀
    have h0' : Polynomial.aeval x₀ (Q i₀) = 0 := congrArg Subtype.val h0
    exact hQi₀ ((transcendental_iff_injective.mp htr) (h0'.trans (map_zero _).symm))
  have hfin_adj : FiniteDimensional K₀ F₀ := by
    let b := Module.Basis.ofVectorSpace K₀ F₀
    by_contra hinf
    have hinf_idx : Infinite (Module.Basis.ofVectorSpaceIndex K₀ F₀) := by
      by_contra hnot
      have _ : Finite (Module.Basis.ofVectorSpaceIndex K₀ F₀) := not_infinite_iff_finite.mp hnot
      exact hinf (Module.Finite.of_basis b)
    let emb : Fin (d + 1) ↪ Module.Basis.ofVectorSpaceIndex K₀ F₀ :=
      ⟨fun i : Fin (d + 1) ↦ Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex K₀ F₀) i.1,
        fun i j hij ↦ Fin.ext ((Infinite.natEmbedding _).injective hij)⟩
    exact hli_bound (fun i ↦ b (emb i)) (b.linearIndependent.comp emb emb.injective)
  let _ : FiniteDimensional K₀ F₀ := hfin_adj
  exact IsFunctionField.of_finiteDimensional_adjoin htr

end BaseChangeUtilities

/-! ### Section 2: Algebraic `ℚ`-Model `Y1RatCoordRing` / `Y1RatFunctionField` -/

section RationalYOneModel

open MonObj

/-- The coordinate ring $\Gamma(Y_1(L)_{\mathbb{Q}}, \mathcal{O})$ of the fine moduli scheme
$Y_1(L)$ over $\mathrm{Spec}\,\mathbb{Q}$. -/
abbrev Y1RatCoordRing (L : ℕ) [NeZero L] : Type :=
  Γ((EllObj.yOne specQ L).base, ⊤)

/-- The canonical $\mathbb{Q}$-algebra structure on `Y1RatCoordRing L`. -/
instance instAlgebraY1RatCoordRing (L : ℕ) [NeZero L] :
    Algebra ℚ (Y1RatCoordRing L) :=
  algebraOfSpecQ (EllObj.yOne specQ L).structureMap

theorem y1RatCoordRing_algebraMap_eq (L : ℕ) [NeZero L] :
    algebraMap ℚ (Y1RatCoordRing L) =
      ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (EllObj.yOne specQ L).structureMap.appTop).hom := rfl

/-- The affine instance on the base of `EllObj.yOne specQ L`. -/
instance isAffine_yOne_specQ (L : ℕ) [NeZero L] : IsAffine (EllObj.yOne specQ L).base :=
  EllObj.isAffine_yOne_base specQ L (natCast_residueField_specQ_ne_zero L)

/-- The universal Tate normal form parameter $A \in \mathrm{Y1RatCoordRing}(L)$. -/
def y1RatUniversalA (L : ℕ) [NeZero L] : Y1RatCoordRing L :=
  ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
    ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop) UniversalTate.curveULift.{0}.a₁

/-- The universal Tate normal form parameter $B \in \mathrm{Y1RatCoordRing}(L)$. -/
def y1RatUniversalB (L : ℕ) [NeZero L] : Y1RatCoordRing L :=
  ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
    ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop) UniversalTate.curveULift.{0}.a₃

theorem y1RatUniversalA_eq (L : ℕ) [NeZero L] :
    y1RatUniversalA L =
      ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
        ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop) UniversalTate.curveULift.{0}.a₁ := by rfl

theorem y1RatUniversalB_eq (L : ℕ) [NeZero L] :
    y1RatUniversalB L =
      ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
        ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop) UniversalTate.curveULift.{0}.a₃ := by rfl

/-- The universal $j$-invariant in `Y1RatCoordRing L`. -/
def y1RatUniversalJ (L : ℕ) [NeZero L] : Y1RatCoordRing L :=
  ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
    ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop) UniversalTate.curveULift.{0}.j

theorem specOfAlgHomQ_comp_yOneι_snd {L : ℕ} [NeZero L] {R : Type} [CommRing R] [Algebra ℚ R]
    (φ : Y1RatCoordRing L →ₐ[ℚ] R) :
    specOfAlgHomQ φ ≫ (EllObj.yOneι specQ L).base ≫ prod.snd =
      Spec.map (CommRingCat.ofHom (φ.toRingHom.comp
        (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
          ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop).hom))) := by
  dsimp only [specOfAlgHomQ]
  rw [Category.assoc, ← Scheme.isoSpec_inv_naturality,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, ← Spec.map_comp]; rfl

theorem map_universalTate_curveULift_yOneQ {L : ℕ} [NeZero L] {R : Type} [CommRing R] [Algebra ℚ R]
    (φ : Y1RatCoordRing L →ₐ[ℚ] R) :
    UniversalTate.curveULift.{0}.map (φ.toRingHom.comp
        (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
          ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop).hom)) =
      tateNormalForm (φ (y1RatUniversalA L)) (φ (y1RatUniversalB L)) := by
  simp [y1RatUniversalA, y1RatUniversalB]

theorem map_y1RatUniversalJ {L : ℕ} [NeZero L] {R : Type} [CommRing R] [Algebra ℚ R]
    (φ : Y1RatCoordRing L →ₐ[ℚ] R)
    (h : (tateNormalForm (φ (y1RatUniversalA L)) (φ (y1RatUniversalB L))).IsElliptic) :
    φ (y1RatUniversalJ L) = (tateNormalForm (φ (y1RatUniversalA L)) (φ (y1RatUniversalB L))).j := by
  let ψ : ULift.{0} UniversalTate.Ring →+* R :=
    φ.toRingHom.comp (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
      ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop).hom)
  change ψ UniversalTate.curveULift.{0}.j = _
  rw [← WeierstrassCurve.map_j]
  exact j_eq_of_eq (map_universalTate_curveULift_yOneQ φ)

/-- Two $\mathbb{Q}$-algebra homomorphisms out of `Y1RatCoordRing L` agree as soon as they agree
on `y1RatUniversalA L` and `y1RatUniversalB L`. -/
theorem y1RatCoordRing_algHom_ext {L : ℕ} [NeZero L] {R : Type} [CommRing R] [Algebra ℚ R]
    {φ₁ φ₂ : Y1RatCoordRing L →ₐ[ℚ] R}
    (hA : φ₁ (y1RatUniversalA L) = φ₂ (y1RatUniversalA L))
    (hB : φ₁ (y1RatUniversalB L) = φ₂ (y1RatUniversalB L)) : φ₁ = φ₂ := by
  have hspec : specOfAlgHomQ φ₁ = specOfAlgHomQ φ₂ := by
    rw [← cancel_mono (EllObj.yOneι specQ L).base]
    apply prod.hom_ext
    · rw [Category.assoc, ← EllObj.yOne_structureMap,
        specOfAlgHomQ_comp (y1RatCoordRing_algebraMap_eq L),
        Category.assoc, ← EllObj.yOne_structureMap,
        specOfAlgHomQ_comp (y1RatCoordRing_algebraMap_eq L)]
    · rw [Category.assoc, specOfAlgHomQ_comp_yOneι_snd φ₁, Category.assoc,
        specOfAlgHomQ_comp_yOneι_snd φ₂]
      congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun x ↦ ?_
      have hring_eq :
          (φ₁.toRingHom.comp (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
            ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop).hom)).comp
              (ULift.ringEquiv.symm : _ ≃+* ULift.{0} UniversalTate.Ring).toRingHom =
          (φ₂.toRingHom.comp (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
            ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop).hom)).comp
              (ULift.ringEquiv.symm : _ ≃+* ULift.{0} UniversalTate.Ring).toRingHom := by
        apply UniversalTate.Ring.ringHom_ext
        · have h0 : (ULift.ringEquiv.symm : UniversalTate.Ring ≃+*
              ULift.{0} UniversalTate.Ring).toRingHom
              (algebraMap (MvPolynomial (Fin 2) ℤ) UniversalTate.Ring (MvPolynomial.X 0)) =
              UniversalTate.curveULift.{0}.a₁ := by
            rw [UniversalTate.curveULift_a₁]
            simp [UniversalTate.curve, UniversalTate.polyCurve, WeierstrassCurve.baseChange,
              ULift.ringEquiv]
          rw [y1RatUniversalA] at hA
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, h0]
            using hA
        · have h1 : (ULift.ringEquiv.symm : UniversalTate.Ring ≃+*
              ULift.{0} UniversalTate.Ring).toRingHom
              (algebraMap (MvPolynomial (Fin 2) ℤ) UniversalTate.Ring (MvPolynomial.X 1)) =
              UniversalTate.curveULift.{0}.a₃ := by
            rw [UniversalTate.curveULift_a₃]
            simp [UniversalTate.curve, UniversalTate.polyCurve, WeierstrassCurve.baseChange,
              ULift.ringEquiv]
          rw [y1RatUniversalB] at hB
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, h1]
            using hB
      exact congrArg (fun f : UniversalTate.Ring →+* R ↦ f x.down) hring_eq
  rw [← algHomOfSpecQ_specOfAlgHomQ (y1RatCoordRing_algebraMap_eq L) φ₁,
    ← algHomOfSpecQ_specOfAlgHomQ (y1RatCoordRing_algebraMap_eq L) φ₂]
  exact algHomOfSpecQ_congr_base (y1RatCoordRing_algebraMap_eq L) _ _ hspec

theorem pointsPullback_yOneι_comp_gen {B : Scheme.{0}} {L : ℕ} (hL : 4 ≤ L) [NeZero L]
    {X Y : EllObj B} (f : X ⟶ Y) (g : Y ⟶ EllObj.yOne B L) :
    EllipticCurveGeom.pointsPullback ((f ≫ g) ≫ EllObj.yOneι B L).isPullback
        ((f ≫ g) ≫ EllObj.yOneι B L).zero_total (EllObj.universalTatePoint B) =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (EllipticCurveGeom.pointsPullback (g ≫ EllObj.yOneι B L).isPullback
          (g ≫ EllObj.yOneι B L).zero_total (EllObj.universalTatePoint B)) := by
  let R := ModuliProblem.gammaOneNaiveRepresentableBy (B := B) hL
  rw [← ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv hL (f ≫ g),
    R.homEquiv_comp, ModuliProblem.naiveLevelEquiv_map, MonoidHom.comp_apply,
    ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv hL g]

theorem pointsPullback_yOnePoint_gen {B : Scheme.{0}} {L : ℕ} (hL : 4 ≤ L) [NeZero L]
    {X : EllObj B} (k : X ⟶ EllObj.yOne B L) :
    EllipticCurveGeom.pointsPullback k.isPullback k.zero_total EllObj.yOnePoint =
      EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι B L).isPullback
        (k ≫ EllObj.yOneι B L).zero_total (EllObj.universalTatePoint B) := by
  let R := ModuliProblem.gammaOneNaiveRepresentableBy (B := B) hL
  have h := congrArg (fun α ↦ (ModuliProblem.naiveLevelEquiv X α).1 (.ofAdd 1))
    (R.homEquiv_comp k (𝟙 _))
  rw [Category.comp_id, ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv hL k,
    ModuliProblem.naiveLevelEquiv_map, MonoidHom.comp_apply,
    ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id hL] at h
  exact h.symm

/-- Canonical base-change arrow `forgetBaseEllObj specCtoQ (EllObj.yOne specC L) ⟶
EllObj.yOne specQ L`. -/
def yOneBaseChangeHom {L : ℕ} (hL : 4 ≤ L) [NeZero L] :
    forgetBaseEllObj specCtoQ (EllObj.yOne specC L) ⟶ EllObj.yOne specQ L :=
  (EllObj.existsUnique_hom_yOne (B := specQ) (N := L)
    (X := forgetBaseEllObj specCtoQ (EllObj.yOne specC L)) hL
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := specC) (N := L))).choose

theorem yOneBaseChangeHom_pullback_point {L : ℕ} (hL : 4 ≤ L) [NeZero L] :
    EllipticCurveGeom.pointsPullback ((yOneBaseChangeHom hL) ≫ EllObj.yOneι specQ L).isPullback
        ((yOneBaseChangeHom hL) ≫ EllObj.yOneι specQ L).zero_total
        (EllObj.universalTatePoint specQ) =
      EllObj.yOnePoint (B := specC) (N := L) :=
  (EllObj.existsUnique_hom_yOne (B := specQ) (N := L)
    (X := forgetBaseEllObj specCtoQ (EllObj.yOne specC L)) hL
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := specC) (N := L))).choose_spec.1

theorem yOneBaseChangeHom_comp_yOneι {L : ℕ} (hL : 4 ≤ L) [NeZero L] :
    yOneBaseChangeHom hL ≫ EllObj.yOneι specQ L =
      forgetBaseEllHom specCtoQ (EllObj.yOneι specC L) ≫ universalTateBaseChange specCtoQ := by
  have hord := EllObj.isOfNaiveExactOrder_yOnePoint (B := specC) (N := L)
  have hmul_ne (m : ℕ) (hm0 : 0 < m) (hmL : m < L) :
      ∀ s, ((EllObj.yOnePoint (B := specC) (N := L)).left ≫
        ((EllObj.yOne specC L).curve.mulBy m).left) s ≠
        (EllObj.yOne specC L).curve.zero s := fun s hs ↦ by
    have hnot := (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hord).2 m hm0 hmL
    rw [← Set.range_eq_empty_iff, EllipticCurveGeom.range_equalizer_ι_left_one,
      Set.eq_empty_iff_forall_notMem] at hnot
    refine hnot s ?_
    change ((EllObj.yOnePoint (B := specC) (N := L)) ^ m).left s = _
    rw [← zpow_natCast, ← EllipticCurveGeom.comp_mulBy, Over.comp_left]; exact hs
  have h1 : ∀ s, (EllObj.yOnePoint (B := specC) (N := L)).left s ≠
      (EllObj.yOne specC L).curve.zero s := fun s hs ↦ by
    have hnot := (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hord).2 1
      one_pos (by omega)
    rw [← Set.range_eq_empty_iff, EllipticCurveGeom.range_equalizer_ι_left_one,
      Set.eq_empty_iff_forall_notMem] at hnot
    exact hnot s (by simpa using hs)
  refine (EllObj.existsUnique_hom_universalTate
    (X := forgetBaseEllObj specCtoQ (EllObj.yOne specC L))
    (EllObj.yOnePoint (B := specC) (N := L)) h1 (hmul_ne 2 two_pos (by omega))
    (hmul_ne 3 three_pos (by omega))).unique (yOneBaseChangeHom_pullback_point hL) ?_
  have hcomp := EllipticCurveGeom.pointsPullback_comp
    (universalTateBaseChange specCtoQ).isPullback
    (universalTateBaseChange specCtoQ).zero_total
    (forgetBaseEllHom specCtoQ (EllObj.yOneι specC L)).isPullback
    (forgetBaseEllHom specCtoQ (EllObj.yOneι specC L)).zero_total
    (EllObj.universalTatePoint specQ)
  rw [hcomp, pointsPullback_universalTateBaseChange]
  rfl

/-- Pullback square identifying `Y₁(L)_ℂ` as the base change `Spec ℂ ×_{Spec ℚ} Y₁(L)_ℚ`. -/
theorem isPullback_yOne_baseChange {L : ℕ} (hL : 4 ≤ L) [NeZero L] :
    IsPullback (yOneBaseChangeHom hL).base (EllObj.yOne specC L).structureMap
      (EllObj.yOne specQ L).structureMap specCtoQ := by
  refine ⟨⟨(yOneBaseChangeHom hL).base_structureMap⟩,
    ⟨PullbackCone.isLimitAux' _ fun s ↦ ?_⟩⟩
  let g : s.pt ⟶ (EllObj.yOne specQ L).base := s.fst
  let h : s.pt ⟶ specC := s.snd
  have hcomm : g ≫ (EllObj.yOne specQ L).structureMap = h ≫ specCtoQ := s.condition
  let gObj := (EllObj.yOne specQ L).baseChangeFunctor.obj (Over.mk g)
  let gHom : gObj ⟶ EllObj.yOne specQ L := (EllObj.yOne specQ L).baseChangeFunctorHom (Over.mk g)
  have hgHom_base : gHom.base = g := EllObj.baseChangeFunctorHom_base _
  let Y : EllObj specC :=
    { base := s.pt
      structureMap := h
      curve := gObj.curve }
  let gHomY : forgetBaseEllObj specCtoQ Y ⟶ EllObj.yOne specQ L :=
    { base := gHom.base
      base_structureMap := by
        change gHom.base ≫ (EllObj.yOne specQ L).structureMap = h ≫ specCtoQ
        rw [hgHom_base]; exact hcomm
      total := gHom.total
      isPullback := gHom.isPullback
      zero_total := gHom.zero_total }
  have hgHomY_base : gHomY.base = g := hgHom_base
  let P_Y : 𝟙_ (Over Y.base) ⟶ Over.mk Y.curve.structureMap :=
    EllipticCurveGeom.pointsPullback gHomY.isPullback gHomY.zero_total
      (EllObj.yOnePoint (B := specQ) (N := L))
  have hP_Y : Y.curve.IsOfNaiveExactOrder P_Y L :=
    EllipticCurveGeom.IsOfNaiveExactOrder.pointsPullback gHomY.isPullback gHomY.zero_total
      (EllObj.isOfNaiveExactOrder_yOnePoint (B := specQ) (N := L))
  let hEx := EllObj.existsUnique_hom_yOne (B := specC) (N := L) (X := Y) hL hP_Y
  let k : Y ⟶ EllObj.yOne specC L := hEx.choose
  have hk : EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι specC L).isPullback
      (k ≫ EllObj.yOneι specC L).zero_total (EllObj.universalTatePoint specC) = P_Y :=
    hEx.choose_spec.1
  have hk_uniq := hEx.choose_spec.2
  have hk_base_Q : k.base ≫ (yOneBaseChangeHom hL).base = g := by
    have hk_comp : forgetBaseEllHom specCtoQ k ≫ yOneBaseChangeHom hL = gHomY := by
      refine (EllObj.existsUnique_hom_yOne (B := specQ) (N := L)
        (X := forgetBaseEllObj specCtoQ Y) hL hP_Y).unique ?_ ?_
      · rw [pointsPullback_yOneι_comp_gen hL, yOneBaseChangeHom_pullback_point hL]
        exact (pointsPullback_yOnePoint_gen (B := specC) hL k).trans hk
      · exact (pointsPullback_yOnePoint_gen (B := specQ) hL gHomY).symm
    have hbase := congrArg EllObj.Hom.base hk_comp
    simpa [hgHomY_base] using hbase
  refine ⟨k.base, hk_base_Q, k.base_structureMap, fun {m} hm₁ hm₂ ↦ ?_⟩
  let mQ : forgetBaseEllObj specCtoQ Y ⟶ forgetBaseEllObj specCtoQ (EllObj.yOne specC L) :=
    EllObj.Hom.lift (yOneBaseChangeHom hL) gHomY m (hm₁.trans hgHomY_base.symm)
  have hmQ_base : mQ.base = m := EllObj.Hom.lift_base _ _ _ _
  let mC : Y ⟶ EllObj.yOne specC L :=
    { base := mQ.base
      base_structureMap := hmQ_base.symm ▸ hm₂
      total := mQ.total
      isPullback := mQ.isPullback
      zero_total := mQ.zero_total }
  have hmC_pt : EllipticCurveGeom.pointsPullback (mC ≫ EllObj.yOneι specC L).isPullback
      (mC ≫ EllObj.yOneι specC L).zero_total (EllObj.universalTatePoint specC) = P_Y := by
    rw [← pointsPullback_yOnePoint_gen (B := specC) hL mC]
    change EllipticCurveGeom.pointsPullback mQ.isPullback mQ.zero_total
      (EllObj.yOnePoint (B := specC) (N := L)) = P_Y
    rw [← yOneBaseChangeHom_pullback_point hL, ← pointsPullback_yOneι_comp_gen hL,
      EllObj.Hom.lift_comp, ← pointsPullback_yOnePoint_gen (B := specQ) hL gHomY]
  have hmC_eq : mC = k := hk_uniq mC hmC_pt
  exact hmQ_base.symm.trans (congrArg EllObj.Hom.base hmC_eq)

/-- Base-change $\mathbb{C}$-algebra isomorphism
`ℂ ⊗[ℚ] Y1RatCoordRing L ≃ₐ[ℂ] Y1CoordRing L` for $L \ge 4$. -/
def y1RatBaseChangeCoordEquiv {L : ℕ} (hL : 4 ≤ L) [NeZero L] :
    ℂ ⊗[ℚ] Y1RatCoordRing L ≃ₐ[ℂ] Y1CoordRing L :=
  baseChangeCoordEquivOfIsPullback (y1CoordRing_algebraMap_eq L) (y1RatCoordRing_algebraMap_eq L)
    (isPullback_yOne_baseChange hL)

theorem y1RatBaseChangeCoordEquiv_tmul {L : ℕ} (hL : 4 ≤ L) [NeZero L] (c : ℂ)
    (a : Y1RatCoordRing L) :
    y1RatBaseChangeCoordEquiv hL (c ⊗ₜ[ℚ] a) =
      algebraMap ℂ (Y1CoordRing L) c * (yOneBaseChangeHom hL).base.appTop a :=
  baseChangeCoordEquivOfIsPullback_tmul (y1CoordRing_algebraMap_eq L)
    (y1RatCoordRing_algebraMap_eq L) (isPullback_yOne_baseChange hL) c a

@[simp]
theorem y1RatBaseChangeCoordEquiv_universalA {L : ℕ} (hL : 4 ≤ L) [NeZero L] :
    y1RatBaseChangeCoordEquiv hL ((1 : ℂ) ⊗ₜ[ℚ] y1RatUniversalA L) = y1UniversalA L := by
  rw [y1RatBaseChangeCoordEquiv_tmul, map_one, _root_.one_mul]
  have hsnd : (yOneBaseChangeHom hL).base ≫ (EllObj.yOneι specQ L).base ≫ prod.snd =
      (EllObj.yOneι specC L).base ≫ prod.snd := by
    rw [← Category.assoc, ← EllObj.comp_base, yOneBaseChangeHom_comp_yOneι hL,
      EllObj.comp_base, Category.assoc, universalTateBaseChange_base_snd]
  change ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
    ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop ≫ (yOneBaseChangeHom hL).base.appTop)
      UniversalTate.curveULift.{0}.a₁ = y1UniversalA L
  rw [← Scheme.Hom.comp_appTop, hsnd]
  have hmap := congrArg WeierstrassCurve.a₁
    (map_universalTate_curveULift_yOne (AlgHom.id ℂ (Y1CoordRing L)))
  simpa using hmap

@[simp]
theorem y1RatBaseChangeCoordEquiv_universalB {L : ℕ} (hL : 4 ≤ L) [NeZero L] :
    y1RatBaseChangeCoordEquiv hL ((1 : ℂ) ⊗ₜ[ℚ] y1RatUniversalB L) = y1UniversalB L := by
  rw [y1RatBaseChangeCoordEquiv_tmul, map_one, _root_.one_mul]
  have hsnd : (yOneBaseChangeHom hL).base ≫ (EllObj.yOneι specQ L).base ≫ prod.snd =
      (EllObj.yOneι specC L).base ≫ prod.snd := by
    rw [← Category.assoc, ← EllObj.comp_base, yOneBaseChangeHom_comp_yOneι hL,
      EllObj.comp_base, Category.assoc, universalTateBaseChange_base_snd]
  change ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
    ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop ≫ (yOneBaseChangeHom hL).base.appTop)
      UniversalTate.curveULift.{0}.a₃ = y1UniversalB L
  rw [← Scheme.Hom.comp_appTop, hsnd]
  have hmap := congrArg WeierstrassCurve.a₃
    (map_universalTate_curveULift_yOne (AlgHom.id ℂ (Y1CoordRing L)))
  simpa using hmap

theorem y1RatBaseChangeCoordEquiv_universalJ_toMeromorphic {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    y1CoordRingToMeromorphicX1 hL
      (y1RatBaseChangeCoordEquiv (by omega) ((1 : ℂ) ⊗ₜ[ℚ] y1RatUniversalJ L)) =
      jFuncX1 L := by
  have hsnd : (yOneBaseChangeHom (L := L) (by omega)).base ≫
      (EllObj.yOneι specQ L).base ≫ prod.snd = (EllObj.yOneι specC L).base ≫ prod.snd := by
    rw [← Category.assoc, ← EllObj.comp_base, yOneBaseChangeHom_comp_yOneι (by omega),
      EllObj.comp_base, Category.assoc, universalTateBaseChange_base_snd]
  rw [y1RatBaseChangeCoordEquiv_tmul, map_one, _root_.one_mul]
  have hval : (yOneBaseChangeHom (L := L) (by omega)).base.appTop (y1RatUniversalJ L) =
      ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
        ((EllObj.yOneι specC L).base ≫ prod.snd).appTop) UniversalTate.curveULift.{0}.j := by
    change ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
      ((EllObj.yOneι specQ L).base ≫ prod.snd).appTop ≫
        (yOneBaseChangeHom (L := L) (by omega)).base.appTop) UniversalTate.curveULift.{0}.j = _
    rw [← Scheme.Hom.comp_appTop, hsnd]
  rw [hval]
  let ψ : ULift.{0} UniversalTate.Ring →+* RiemannSurface.MeromorphicFunction (X1 L) :=
    (y1CoordRingToMeromorphicX1 hL).toRingHom.comp
      (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
        ((EllObj.yOneι specC L).base ≫ prod.snd).appTop).hom)
  change ψ UniversalTate.curveULift.{0}.j = jFuncX1 L
  have hmap : UniversalTate.curveULift.{0}.map ψ = tateCurveX1 L := by
    rw [map_universalTate_curveULift_yOne (y1CoordRingToMeromorphicX1 hL),
      y1CoordRingToMeromorphicX1_universalA, y1CoordRingToMeromorphicX1_universalB]
    rfl
  have _ : (tateCurveX1 L).IsElliptic := hmap ▸ inferInstance
  rw [← WeierstrassCurve.map_j, j_eq_of_eq hmap]
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun z ↦ ?_
  have hA : tateA L (.ofQuotient (Quotient.mk'' z)) =
      ((z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 : OnePoint ℂ) :=
    tateA_ofQuotient_mk (by omega) z
  have hB : tateB L (.ofQuotient (Quotient.mk'' z)) =
      ((z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 : OnePoint ℂ) :=
    tateB_ofQuotient_mk (by omega) z
  have hA_reg : tateA L ∈ ModularCurveSpan.RegAt (.ofQuotient (Quotient.mk'' z) : X1 L) := by
    rw [ModularCurveSpan.mem_RegAt, hA]; exact OnePoint.coe_ne_infty _
  have hB_reg : tateB L ∈ ModularCurveSpan.RegAt (.ofQuotient (Quotient.mk'' z) : X1 L) := by
    rw [ModularCurveSpan.mem_RegAt, hB]; exact OnePoint.coe_ne_infty _
  let pt : X1 L := .ofQuotient (Quotient.mk'' z)
  let Wreg : WeierstrassCurve (ModularCurveSpan.RegAt pt) :=
    tateNormalForm ⟨tateA L, hA_reg⟩ ⟨tateB L, hB_reg⟩
  have hWz_eq : Wreg.map (ModularCurveSpan.evalRegAt pt).toRingHom =
      tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
    rw [map_tateNormalForm]
    congr 1
    · exact (ModularCurveSpan.evalRegAt_apply pt _).trans
        (RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hA)
    · exact (ModularCurveSpan.evalRegAt_apply pt _).trans
        (RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hB)
  have hC := (ModularCurveIsogeny.tateVarChange_smul_curve (L := L) (by omega) z).symm
  have hT_ell : (tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2).IsElliptic := by
    rw [hC]; infer_instance
  have hWz_ell : (Wreg.map (ModularCurveSpan.evalRegAt pt).toRingHom).IsElliptic :=
    hWz_eq.symm ▸ hT_ell
  have hWreg_ell : Wreg.IsElliptic := by
    refine ⟨(ModularCurveSpan.isUnit_RegAt_iff pt Wreg.Δ).mpr ?_⟩
    have hΔ : ModularCurveSpan.evalRegAt pt Wreg.Δ =
        (Wreg.map (ModularCurveSpan.evalRegAt pt).toRingHom).Δ :=
      (WeierstrassCurve.map_Δ Wreg (ModularCurveSpan.evalRegAt pt).toRingHom).symm
    rw [hΔ]; exact hWz_ell.isUnit.ne_zero
  have hW_val : Wreg.map (ModularCurveSpan.RegAt pt).val.toRingHom = tateCurveX1 L := by
    dsimp only [Wreg]; rw [map_tateNormalForm]; rfl
  have hj_val : (tateCurveX1 L).j = (ModularCurveSpan.RegAt pt).val Wreg.j := by
    change (tateCurveX1 L).j = (ModularCurveSpan.RegAt pt).val.toRingHom Wreg.j
    rw [← WeierstrassCurve.map_j]
    exact (j_eq_of_eq hW_val).symm
  have hj_mem : (tateCurveX1 L).j ∈ ModularCurveSpan.RegAt pt := by
    rw [hj_val]; exact Wreg.j.2
  rw [← ModularCurveSpan.coe_evalRegAt pt ⟨(tateCurveX1 L).j, hj_mem⟩, jFuncX1_apply,
    jGamma1_ofQuotient_mk, OnePoint.coe_eq_coe]
  have h1 : ModularCurveSpan.evalRegAt pt ⟨(tateCurveX1 L).j, hj_mem⟩ =
      (Wreg.map (ModularCurveSpan.evalRegAt pt).toRingHom).j := by
    have hsub : (⟨(tateCurveX1 L).j, hj_mem⟩ : ModularCurveSpan.RegAt pt) = Wreg.j :=
      Subtype.ext hj_val
    rw [hsub]
    change (ModularCurveSpan.evalRegAt pt).toRingHom Wreg.j = _
    rw [← WeierstrassCurve.map_j]
  rw [h1, j_eq_of_eq hWz_eq, j_eq_of_eq hC, WeierstrassCurve.variableChange_j]
  exact UpperHalfPlane.weierstrassCurve_j_periodPair z

/-- `Y1RatCoordRing L` is an integral domain for $L \ge 5$. -/
theorem isDomain_y1RatCoordRing {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    IsDomain (Y1RatCoordRing L) :=
  let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
  isDomain_of_complex_baseChange (y1RatBaseChangeCoordEquiv (by omega))

/-- The rational function field $\mathbb{Q}(X_1(L)) = \mathrm{Frac}(\mathrm{Y1RatCoordRing}(L))$. -/
abbrev Y1RatFunctionField (L : ℕ) [NeZero L] : Type :=
  FractionRing (Y1RatCoordRing L)

/-- `ℂ ⊗[ℚ] Y1RatFunctionField L` is an integral domain for $L \ge 5$. -/
theorem isDomain_complex_tensorProduct_y1Rat {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    IsDomain (ℂ ⊗[ℚ] Y1RatFunctionField L) :=
  let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  isDomain_tensorFractionRing_of_baseChange (y1RatBaseChangeCoordEquiv (by omega))

/-- $\mathbb{Q}$ is integrally closed in `Y1RatFunctionField L` for $L \ge 5$. -/
theorem isIntegrallyClosedIn_y1RatFunctionField {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    IsIntegrallyClosedIn ℚ (Y1RatFunctionField L) :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (ℂ ⊗[ℚ] Y1RatFunctionField L) := isDomain_complex_tensorProduct_y1Rat hL
  isIntegrallyClosedIn_of_isDomain_complex_tensorProduct

/-- Base-change function field isomorphism
`FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L) ≃ₐ[ℂ] FractionRing (Y1CoordRing L)`. -/
def y1RatBaseChangeFuncEquiv {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    let _ : IsDomain (ℂ ⊗[ℚ] Y1RatFunctionField L) := isDomain_complex_tensorProduct_y1Rat hL
    FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L) ≃ₐ[ℂ] FractionRing (Y1CoordRing L) :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
  tensorFractionRingEquivOfBaseChange (y1RatBaseChangeCoordEquiv (by omega))

/-- Complex comparison isomorphism
`FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L) ≃ₐ[ℂ] ℳ(X1 L)` for $L \ge 5$. -/
def y1RatComplexEquiv {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (ℂ ⊗[ℚ] Y1RatFunctionField L) := isDomain_complex_tensorProduct_y1Rat hL
    FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L) :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
  (y1RatBaseChangeFuncEquiv hL).trans (y1FunctionFieldEquivMeromorphicX1 hL)

theorem y1RatComplexEquiv_algebraMap_tmul {L : ℕ} (hL : 5 ≤ L) [NeZero L] (c : ℂ)
    (a : Y1RatCoordRing L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (ℂ ⊗[ℚ] Y1RatFunctionField L) := isDomain_complex_tensorProduct_y1Rat hL
    y1RatComplexEquiv hL
        (algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L) _
          (c ⊗ₜ[ℚ] algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a)) =
      y1CoordRingToMeromorphicX1 hL (y1RatBaseChangeCoordEquiv (by omega) (c ⊗ₜ[ℚ] a)) := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
  change y1FunctionFieldEquivMeromorphicX1 hL (y1RatBaseChangeFuncEquiv hL _) = _
  rw [y1RatBaseChangeFuncEquiv, tensorFractionRingEquivOfBaseChange_algebraMap_tmul,
    y1FunctionFieldEquivMeromorphicX1_algebraMap]

/-- `Y1RatFunctionField L` is a one-variable algebraic function field over $\mathbb{Q}$ for
$L \ge 5$. -/
theorem isFunctionField_y1RatFunctionField {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    IsFunctionField ℚ (Y1RatFunctionField L) := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  let _ : IsDomain (ℂ ⊗[ℚ] Y1RatFunctionField L) := isDomain_complex_tensorProduct_y1Rat hL
  refine isFunctionField_of_complex_baseChange (y1RatComplexEquiv hL)
    (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) (y1RatUniversalJ L))
    (ratFuncHomX1 L) (ratFuncHomX1_injective L) ?_
    (finiteDimensional_ratFunc_meromorphicFunction_X1 hL)
  rw [y1RatComplexEquiv_algebraMap_tmul, y1RatBaseChangeCoordEquiv_universalJ_toMeromorphic hL]
  exact (jFuncX1_eq_algebraMap_X L).symm

end RationalYOneModel

end PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel
