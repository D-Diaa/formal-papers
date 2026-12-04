/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveAffine
public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero
public import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveIsogeny
import all TauCeti.AlgebraicGeometry.ModularCurve.YOne

/-!
# Simultaneous Level Structure Moduli `Y₁(L; Γ¹(ℓ))` and Deck Equivariance

For an integer $L \ge 5$ and an integer $\ell \ge 2$, this module constructs the fine moduli
object `yOneSim L ℓ` in `Ell/Spec ℂ` representing the simultaneous naive moduli problem
`[Γ₁(ℓ)]_naive ⊗ [Γ₁(L)]_naive`, its coordinate ring `Y1SimCoordRing L ℓ`, its classifying
homomorphism `yOneSimCoordToMeromorphicX1Upper1 : Y1SimCoordRing L ℓ →ₐ[ℂ] ℳ(X1Upper1 L ℓ)`,
injectivity for prime $\ell \nmid L$, and $(\mathbb{Z}/\ell\mathbb{Z})^\times$-deck equivariance
with `ModularCurveSpan.upper1DeckAut`.

All results are proved under standard Lean axioms.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapters 3–4.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer GTM 228, 2005, §§5.2, 7.7.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory MonObj WeierstrassCurve
  CongruenceSubgroup TauCeti TauCeti.AlgebraicGeometry UpperHalfPlane ModularGroup
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveIsogeny
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveAffine

open scoped Manifold ModularForm UpperHalfPlane WeierstrassCurve

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveLevel

/-! ### Section 2: Simultaneous Moduli Object `yOneSim L ℓ` and Coordinate Ring -/

section SimultaneousModuli

/-- The fine moduli object in `Ell/Spec ℂ` representing the simultaneous naive moduli problem
`[Γ₁(ℓ)]_naive ⊗ [Γ₁(L)]_naive` (elliptic curves with an $\ell$-torsion point `Q` and an
$L$-torsion point `P` of naive exact orders $\ell$ and $L$). -/
noncomputable def yOneSim (L ℓ : ℕ) [NeZero L] [NeZero ℓ] : EllObj specC :=
  (EllObj.yOne specC L).baseChangeFunctor.obj
    ((ModuliProblem.gammaOneNaiveRelRepData (B := specC) (N := ℓ)).rep (EllObj.yOne specC L))

/-- The forgetful morphism `yOneSim L ℓ ⟶ EllObj.yOne specC L` forgetting the $\ell$-torsion
point `Q`. -/
noncomputable def yOneSimForget (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    yOneSim L ℓ ⟶ EllObj.yOne specC L :=
  (EllObj.yOne specC L).baseChangeFunctorHom
    ((ModuliProblem.gammaOneNaiveRelRepData (B := specC) (N := ℓ)).rep (EllObj.yOne specC L))

/-- Representability of `gammaOneNaive specC ℓ ⊗ gammaOneNaive specC L` by `yOneSim L ℓ` for
$L \ge 4$. -/
noncomputable def yOneSimRepresentableBy {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    (ModuliProblem.gammaOneNaive specC ℓ ⊗ ModuliProblem.gammaOneNaive specC L).RepresentableBy
      (yOneSim L ℓ) :=
  (ModuliProblem.gammaOneNaiveRelRepData (B := specC) (N := ℓ)).tensorRepresentableBy
    (ModuliProblem.gammaOneNaiveRepresentableBy hL)

/-- The universal $\ell$-torsion point `Q` on `yOneSim L ℓ`. -/
noncomputable def yOneSimUniversalQ (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    𝟙_ (Over (yOneSim L ℓ).base) ⟶ Over.mk (yOneSim L ℓ).curve.structureMap :=
  (ModuliProblem.naiveLevelEquiv (yOneSim L ℓ)
    ((ModuliProblem.gammaOneNaiveRelRepData (B := specC) (N := ℓ)).universal
      (EllObj.yOne specC L))).1 (.ofAdd 1)

/-- The universal $L$-torsion point `P` on `yOneSim L ℓ` (pullback of `EllObj.yOnePoint`). -/
noncomputable def yOneSimUniversalP (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    𝟙_ (Over (yOneSim L ℓ).base) ⟶ Over.mk (yOneSim L ℓ).curve.structureMap :=
  EllipticCurveGeom.pointsPullback (yOneSimForget L ℓ).isPullback (yOneSimForget L ℓ).zero_total
    EllObj.yOnePoint

/-- The universal cyclic subgroup `⟨Q⟩` of order $\ell$ on `yOneSim L ℓ`, packaged as a
`[Γ₀(ℓ)]`-structure via `ModuliProblem.gammaOneToGammaZero`. -/
noncomputable def yOneSimUniversalSubgroup (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    (ModuliProblem.gammaZero specC ℓ).obj (op (yOneSim L ℓ)) :=
  (ModuliProblem.gammaOneToGammaZero specC ℓ).app (op (yOneSim L ℓ))
    ((inv (ModuliProblem.gammaOneToGammaOneNaive specC ℓ
      (natCast_residueField_specC_ne_zero ℓ))).app (op (yOneSim L ℓ))
      ((ModuliProblem.gammaOneNaiveRelRepData (B := specC) (N := ℓ)).universal
        (EllObj.yOne specC L)))

theorem isOfNaiveExactOrder_yOneSimUniversalQ (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    (yOneSim L ℓ).curve.IsOfNaiveExactOrder (yOneSimUniversalQ L ℓ) ℓ :=
  EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
    (ModuliProblem.naiveLevelEquiv (yOneSim L ℓ)
      ((ModuliProblem.gammaOneNaiveRelRepData (B := specC) (N := ℓ)).universal
        (EllObj.yOne specC L))).2

theorem isOfNaiveExactOrder_yOneSimUniversalP (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    (yOneSim L ℓ).curve.IsOfNaiveExactOrder (yOneSimUniversalP L ℓ) L :=
  EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback
    (yOneSimForget L ℓ).isPullback (yOneSimForget L ℓ).zero_total

/-- Functoriality of `EllipticCurveGeom.pointsPullback` along composable arrows in
`EllObj specC`. -/
theorem pointsPullback_comp_ellObj {X Y Z : EllObj specC} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : 𝟙_ (Over Z.base) ⟶ Over.mk Z.curve.structureMap) :
    EllipticCurveGeom.pointsPullback (f ≫ g).isPullback (f ≫ g).zero_total P =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (EllipticCurveGeom.pointsPullback g.isPullback g.zero_total P) :=
  EllipticCurveGeom.pointsPullback_comp g.isPullback g.zero_total f.isPullback f.zero_total P

/-- Congruence of `EllipticCurveGeom.pointsPullback` in the morphism of `EllObj specC`. -/
theorem pointsPullback_congr_hom {X Y : EllObj specC} {f g : X ⟶ Y} (h : f = g)
    (P : 𝟙_ (Over Y.base) ⟶ Over.mk Y.curve.structureMap) :
    EllipticCurveGeom.pointsPullback f.isPullback f.zero_total P =
      EllipticCurveGeom.pointsPullback g.isPullback g.zero_total P := by
  subst h; rfl

private theorem pointsPullback_yOneSimUniversalQ {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ]
    {X : EllObj specC} (f : X ⟶ yOneSim L ℓ) :
    (ModuliProblem.naiveLevelEquiv X ((yOneSimRepresentableBy (ℓ := ℓ) hL).homEquiv f).1).1
        (.ofAdd 1) =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total (yOneSimUniversalQ L ℓ) := by
  dsimp only [yOneSimRepresentableBy]
  have h := congrArg (fun p : (ModuliProblem.gammaOneNaive specC ℓ).obj (op X) ×
        (ModuliProblem.gammaOneNaive specC L).obj (op X) ↦
      (ModuliProblem.naiveLevelEquiv X p.1).1 (.ofAdd 1))
    (ModuliProblem.RelRepData.tensorRepresentableBy_homEquiv
      (ModuliProblem.gammaOneNaiveRelRepData (B := specC) (N := ℓ))
      (ModuliProblem.gammaOneNaiveRepresentableBy (B := specC) hL) f)
  dsimp only at h
  have h2 := congrArg (fun ρ : Multiplicative (ZMod ℓ) →*
        (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) ↦ ρ (.ofAdd 1))
    (ModuliProblem.naiveLevelEquiv_map f
      ((ModuliProblem.gammaOneNaiveRelRepData (B := specC) (N := ℓ)).universal
        (EllObj.yOne specC L)))
  exact h.trans h2

private theorem pointsPullback_yOneSimUniversalP {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ]
    {X : EllObj specC} (f : X ⟶ yOneSim L ℓ) :
    (ModuliProblem.naiveLevelEquiv X ((yOneSimRepresentableBy (ℓ := ℓ) hL).homEquiv f).2).1
        (.ofAdd 1) =
      EllipticCurveGeom.pointsPullback (f ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
        (f ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
        (EllObj.universalTatePoint specC) := by
  dsimp only [yOneSimRepresentableBy]
  have h := congrArg (fun p : (ModuliProblem.gammaOneNaive specC ℓ).obj (op X) ×
        (ModuliProblem.gammaOneNaive specC L).obj (op X) ↦
      (ModuliProblem.naiveLevelEquiv X p.2).1 (.ofAdd 1))
    (ModuliProblem.RelRepData.tensorRepresentableBy_homEquiv
      (ModuliProblem.gammaOneNaiveRelRepData (B := specC) (N := ℓ))
      (ModuliProblem.gammaOneNaiveRepresentableBy (B := specC) hL) f)
  dsimp only at h
  rw [ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv hL] at h
  exact h.trans (pointsPullback_congr_hom (Category.assoc f (yOneSimForget L ℓ)
    (EllObj.yOneι specC L)) (EllObj.universalTatePoint specC))

theorem pointsPullback_yOneSim_comp_Q {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ]
    {X Y : EllObj specC} (f : X ⟶ Y) (g : Y ⟶ yOneSim L ℓ) :
    EllipticCurveGeom.pointsPullback (f ≫ g).isPullback (f ≫ g).zero_total
        (yOneSimUniversalQ L ℓ) =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (EllipticCurveGeom.pointsPullback g.isPullback g.zero_total (yOneSimUniversalQ L ℓ)) := by
  rw [← pointsPullback_yOneSimUniversalQ hL (f ≫ g),
    (yOneSimRepresentableBy (ℓ := ℓ) hL).homEquiv_comp,
    Functor.Monoidal.tensorObj_map_apply_fst, ModuliProblem.naiveLevelEquiv_map,
    MonoidHom.comp_apply, pointsPullback_yOneSimUniversalQ hL g]

theorem pointsPullback_yOneSim_comp_P {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ]
    {X Y : EllObj specC} (f : X ⟶ Y) (g : Y ⟶ yOneSim L ℓ) :
    EllipticCurveGeom.pointsPullback ((f ≫ g) ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
        ((f ≫ g) ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
        (EllObj.universalTatePoint specC) =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (EllipticCurveGeom.pointsPullback (g ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
          (g ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
          (EllObj.universalTatePoint specC)) := by
  rw [← pointsPullback_yOneSimUniversalP hL (f ≫ g),
    (yOneSimRepresentableBy (ℓ := ℓ) hL).homEquiv_comp,
    Functor.Monoidal.tensorObj_map_apply_snd, ModuliProblem.naiveLevelEquiv_map,
    MonoidHom.comp_apply, pointsPullback_yOneSimUniversalP hL g]

theorem pointsPullback_yOneSimForget_yOneι {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    EllipticCurveGeom.pointsPullback (yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
        (yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
        (EllObj.universalTatePoint specC) =
      yOneSimUniversalP L ℓ := by
  let R := ModuliProblem.gammaOneNaiveRepresentableBy (B := specC) hL
  have h := congrArg (fun α ↦ (ModuliProblem.naiveLevelEquiv (yOneSim L ℓ) α).1 (.ofAdd 1))
    (R.homEquiv_comp (yOneSimForget L ℓ) (𝟙 _))
  rw [Category.comp_id, ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv hL,
    ModuliProblem.naiveLevelEquiv_map, MonoidHom.comp_apply,
    ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id hL] at h
  exact h

/-- **Point-level universal property of `yOneSim L ℓ`**: for $L \ge 4$, an arrow
`f : X ⟶ yOneSim L ℓ` is uniquely determined by pulling back
`(yOneSimUniversalQ, yOneSimUniversalP)` to a pair `(Q, P)` of points of naive exact orders
`(\ell, L)`. -/
theorem existsUnique_hom_yOneSim {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ]
    {X : EllObj specC}
    {Q P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap}
    (hQ : X.curve.IsOfNaiveExactOrder Q ℓ) (hP : X.curve.IsOfNaiveExactOrder P L) :
    ∃! f : X ⟶ yOneSim L ℓ,
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total (yOneSimUniversalQ L ℓ) = Q ∧
      EllipticCurveGeom.pointsPullback (f ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
        (f ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
        (EllObj.universalTatePoint specC) = P := by
  let R := yOneSimRepresentableBy (L := L) (ℓ := ℓ) hL
  let αQ : (ModuliProblem.gammaOneNaive specC ℓ).obj (op X) :=
    (ModuliProblem.naiveLevelEquiv X).symm
      ⟨(zmodMonoidHomEquiv ℓ _).symm ⟨Q, hQ.pow_eq_one⟩,
        EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mpr (by
          rw [zmodMonoidHomEquiv_symm_apply_ofAdd_one]; exact hQ)⟩
  let αP : (ModuliProblem.gammaOneNaive specC L).obj (op X) :=
    (ModuliProblem.naiveLevelEquiv X).symm
      ⟨(zmodMonoidHomEquiv L _).symm ⟨P, hP.pow_eq_one⟩,
        EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mpr (by
          rw [zmodMonoidHomEquiv_symm_apply_ofAdd_one]; exact hP)⟩
  have hαQ : (ModuliProblem.naiveLevelEquiv X αQ).1 (.ofAdd 1) = Q := by
    dsimp only [αQ]
    rw [Equiv.apply_symm_apply, zmodMonoidHomEquiv_symm_apply_ofAdd_one]
  have hαP : (ModuliProblem.naiveLevelEquiv X αP).1 (.ofAdd 1) = P := by
    dsimp only [αP]
    rw [Equiv.apply_symm_apply, zmodMonoidHomEquiv_symm_apply_ofAdd_one]
  let α : (ModuliProblem.gammaOneNaive specC ℓ ⊗ ModuliProblem.gammaOneNaive specC L).obj (op X) :=
    (αQ, αP)
  refine ⟨R.homEquiv.symm α, ?_, fun f ⟨hfQ, hfP⟩ ↦ R.homEquiv.injective ?_⟩
  · constructor
    · rw [← pointsPullback_yOneSimUniversalQ hL]
      have heq := R.homEquiv.apply_symm_apply α
      have h1 := congrArg (fun p : (ModuliProblem.gammaOneNaive specC ℓ).obj (op X) ×
            (ModuliProblem.gammaOneNaive specC L).obj (op X) ↦
          (ModuliProblem.naiveLevelEquiv X p.1).1 (.ofAdd 1)) heq
      exact h1.trans hαQ
    · rw [← pointsPullback_yOneSimUniversalP hL]
      have heq := R.homEquiv.apply_symm_apply α
      have h2 := congrArg (fun p : (ModuliProblem.gammaOneNaive specC ℓ).obj (op X) ×
            (ModuliProblem.gammaOneNaive specC L).obj (op X) ↦
          (ModuliProblem.naiveLevelEquiv X p.2).1 (.ofAdd 1)) heq
      exact h2.trans hαP
  · rw [R.homEquiv.apply_symm_apply α]
    refine Prod.ext ?_ ?_
    · refine (ModuliProblem.naiveLevelEquiv X).injective (Subtype.ext
        ((zmodMonoidHomEquiv ℓ _).injective (Subtype.ext ?_)))
      rw [coe_zmodMonoidHomEquiv_apply, coe_zmodMonoidHomEquiv_apply,
        pointsPullback_yOneSimUniversalQ hL, hfQ, hαQ]
    · refine (ModuliProblem.naiveLevelEquiv X).injective (Subtype.ext
        ((zmodMonoidHomEquiv L _).injective (Subtype.ext ?_)))
      rw [coe_zmodMonoidHomEquiv_apply, coe_zmodMonoidHomEquiv_apply,
        pointsPullback_yOneSimUniversalP hL, hfP, hαP]

/-- The coordinate ring $\Gamma(Y_1(L; \Gamma^1(\ell))_{\mathbb{C}}, \mathcal{O})$ of
`yOneSim L ℓ`. -/
noncomputable abbrev Y1SimCoordRing (L ℓ : ℕ) [NeZero L] [NeZero ℓ] : Type :=
  Γ((yOneSim L ℓ).base, ⊤)

/-- The canonical $\mathbb{C}$-algebra structure on `Y1SimCoordRing L ℓ`. -/
noncomputable instance instAlgebraY1SimCoordRing (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    Algebra ℂ (Y1SimCoordRing L ℓ) :=
  algebraOfSpecC (yOneSim L ℓ).structureMap

theorem y1SimCoordRing_algebraMap_eq (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    algebraMap ℂ (Y1SimCoordRing L ℓ) =
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (yOneSim L ℓ).structureMap.appTop).hom := rfl

instance isFinite_yOneSimForget_base (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    IsFinite (yOneSimForget L ℓ).base := by
  rw [yOneSimForget, EllObj.baseChangeFunctorHom_base]
  exact (ModuliProblem.RelRepData.hasProperty_iff _).mp
    (ModuliProblem.hasProperty_isFinite_gammaOneNaiveRelRepData (B := specC) (N := ℓ)
      (natCast_residueField_specC_ne_zero ℓ))
    (EllObj.yOne specC L)

instance etale_yOneSimForget_base (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    Etale (yOneSimForget L ℓ).base := by
  rw [yOneSimForget, EllObj.baseChangeFunctorHom_base]
  exact (ModuliProblem.RelRepData.hasProperty_iff _).mp
    (ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData (B := specC) (N := ℓ)
      (natCast_residueField_specC_ne_zero ℓ))
    (EllObj.yOne specC L)

instance isAffine_yOneSim_base (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    IsAffine (yOneSim L ℓ).base :=
  isAffine_of_isAffineHom (yOneSimForget L ℓ).base

theorem smooth_yOneSim_structureMap {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    Smooth (yOneSim L ℓ).structureMap := by
  have h1 : Smooth (EllObj.yOne specC L).structureMap :=
    EllObj.smooth_yOne_structureMap specC L (natCast_residueField_specC_ne_zero L) hL
  rw [← (yOneSimForget L ℓ).base_structureMap]
  infer_instance

theorem isReduced_y1SimCoordRing {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    IsReduced (Y1SimCoordRing L ℓ) := by
  have hsm := smooth_yOneSim_structureMap (ℓ := ℓ) hL
  have hred : AlgebraicGeometry.IsReduced (yOneSim L ℓ).base :=
    (yOneSim L ℓ).structureMap.isReduced_of_smooth
  exact AlgebraicGeometry.IsReduced.component_reduced ⊤

theorem finiteType_y1SimCoordRing {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    Algebra.FiniteType ℂ (Y1SimCoordRing L ℓ) := by
  have hsm := smooth_yOneSim_structureMap (ℓ := ℓ) hL
  have hft : (yOneSim L ℓ).structureMap.appTop.hom.FiniteType := by
    have h := (yOneSim L ℓ).structureMap.finiteType_appLE (isAffineOpen_top _)
      (isAffineOpen_top _) le_top
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; exact h
  rw [← RingHom.finiteType_algebraMap]
  change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (yOneSim L ℓ).structureMap.appTop).hom.FiniteType
  exact hft.comp (RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2)

/-- The $\mathbb{C}$-algebra homomorphism `Y1CoordRing L →ₐ[ℂ] Y1SimCoordRing L ℓ` induced by
`yOneSimForget L ℓ`. -/
noncomputable def yOneSimForgetCoord (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    Y1CoordRing L →ₐ[ℂ] Y1SimCoordRing L ℓ where
  toRingHom := (yOneSimForget L ℓ).base.appTop.hom
  commutes' c := by
    change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (EllObj.yOne specC L).structureMap.appTop ≫
      (yOneSimForget L ℓ).base.appTop) c =
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (yOneSim L ℓ).structureMap.appTop) c
    rw [← Scheme.Hom.comp_appTop, (yOneSimForget L ℓ).base_structureMap]

theorem isIntegral_yOneSimForgetCoord (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    (yOneSimForgetCoord L ℓ).toRingHom.IsIntegral :=
  RingHom.Finite.to_isIntegral ((yOneSimForget L ℓ).base.finite_appTop)

theorem specOfAlgHom_comp_yOneSimForget {L ℓ : ℕ} [NeZero L] [NeZero ℓ] {R : Type} [CommRing R]
    [Algebra ℂ R] (ψ : Y1SimCoordRing L ℓ →ₐ[ℂ] R) :
    specOfAlgHom ψ ≫ (yOneSimForget L ℓ).base =
      specOfAlgHom (ψ.comp (yOneSimForgetCoord L ℓ)) := by
  have hg : specOfAlgHom ψ ≫ (yOneSim L ℓ).structureMap =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) :=
    specOfAlgHom_comp (y1SimCoordRing_algebraMap_eq L ℓ) ψ
  have hcomp_eq : algHomOfSpec (y1CoordRing_algebraMap_eq L)
      (specOfAlgHom ψ ≫ (yOneSimForget L ℓ).base)
      (by rw [Category.assoc, (yOneSimForget L ℓ).base_structureMap, hg]) =
      ψ.comp (yOneSimForgetCoord L ℓ) := by
    refine AlgHom.ext fun x ↦ ?_
    have h := congrArg (fun ρ : Y1SimCoordRing L ℓ →ₐ[ℂ] R ↦ ρ (yOneSimForgetCoord L ℓ x))
      (algHomOfSpec_specOfAlgHom (y1SimCoordRing_algebraMap_eq L ℓ) ψ)
    rw [algHomOfSpec_apply] at h ⊢
    rw [Scheme.Hom.comp_appTop]
    exact h
  rw [← hcomp_eq]
  exact (specOfAlgHom_algHomOfSpec (y1CoordRing_algebraMap_eq L)
    (specOfAlgHom ψ ≫ (yOneSimForget L ℓ).base) _).symm

end SimultaneousModuli

/-! ### Section 3: Classifying Map on `X1Upper1`, Injectivity, and Deck Equivariance -/

section Upper1Comparison

/-- If a variable change `U` carries an elliptic Tate normal form `tateNormalForm a₁ b₁` to
`tateNormalForm a₂ b₂` (with `b₁ ≠ 0`, `b₂ ≠ 0`) and maps `(0, 0)` to `(0, 0)`, then `U = 1`. -/
private theorem variableChange_eq_one_of_tateNormalForm {a₁ b₁ a₂ b₂ : ℂ} (hb₁ : b₁ ≠ 0)
    (hb₂ : b₂ ≠ 0) (U : VariableChange ℂ) (hW : U • tateNormalForm a₁ b₁ = tateNormalForm a₂ b₂)
    (h0 : Affine.Point.equivVariableChange (tateNormalForm a₁ b₁).toAffine U
      (.some 0 0 (hW.symm ▸ nonsingular_tateNormalForm_zero a₂ hb₂)) =
      .some 0 0 (nonsingular_tateNormalForm_zero a₁ hb₁)) :
    U = 1 := by
  rw [Affine.Point.equivVariableChange_some, Affine.Point.some.injEq] at h0
  have hr : U.r = 0 := by simpa using h0.1
  have ht : U.t = 0 := by simpa using h0.2
  have ha₄ : (U • tateNormalForm a₁ b₁).a₄ = 0 := by rw [hW, tateNormalForm_a₄]
  rw [variableChange_a₄, tateNormalForm_a₄, tateNormalForm_a₃, tateNormalForm_a₂,
    tateNormalForm_a₁, hr, ht] at ha₄
  have hs : U.s = 0 := by
    have hmul : (U.u : ℂ)⁻¹ ^ 4 * (-(U.s * b₁)) = 0 := by simpa using ha₄
    have hneg : -(U.s * b₁) = 0 := (mul_eq_zero.mp hmul).resolve_left
      (pow_ne_zero 4 (inv_ne_zero (Units.ne_zero U.u)))
    exact (mul_eq_zero.mp (neg_eq_zero.mp hneg)).resolve_right hb₁
  have ha23 : (U • tateNormalForm a₁ b₁).a₂ = (U • tateNormalForm a₁ b₁).a₃ := by
    rw [hW, tateNormalForm_a₂, tateNormalForm_a₃]
  rw [variableChange_a₂, variableChange_a₃, tateNormalForm_a₂, tateNormalForm_a₃, hr, ht, hs]
    at ha23
  have huinv : (U.u : ℂ)⁻¹ = 1 := by
    have h23 : (U.u : ℂ)⁻¹ ^ 2 * b₁ = (U.u : ℂ)⁻¹ ^ 3 * b₁ := by simpa using ha23
    have hpow : (U.u : ℂ)⁻¹ ^ 2 = (U.u : ℂ)⁻¹ ^ 2 * (U.u : ℂ)⁻¹ := by
      have := mul_right_cancel₀ hb₁ h23; rwa [pow_succ] at this
    exact (mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero (Units.ne_zero U.u)))
      (by simpa using hpow)).symm
  have hu : U.u = 1 := by
    apply Units.ext; change (U.u : ℂ) = 1
    have h1 : (U.u : ℂ) * (U.u : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero U.u)
    simpa [huinv] using h1
  cases U
  change VariableChange.mk _ _ _ _ = VariableChange.mk 1 0 0 0
  congr

/-- The canonical `EllObj` morphism induced by an equality of elliptic Weierstrass curves over
the same $\mathbb{C}$-algebra. -/
noncomputable def ellObjOfWeierstrassEq {R : Type} [CommRing R] [Algebra ℂ R]
    {W₁ W₂ : WeierstrassCurve R} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) :
    ellObjOfWeierstrass W₂ ⟶ ellObjOfWeierstrass W₁ where
  base := 𝟙 _
  base_structureMap := Category.id_comp _
  total := (toEllipticCurveGeomIso W₂).hom ≫ eqToHom (congrArg projModel h.symm) ≫
    (toEllipticCurveGeomIso W₁).inv
  isPullback := IsPullback.of_horiz_isIso ⟨by
    simp only [Category.assoc, ← toEllipticCurveGeomIso_hom_projModelOver,
      Iso.inv_hom_id_assoc, Category.comp_id]
    rw [eqToHom_projModel_over h.symm, toEllipticCurveGeomIso_hom_projModelOver]⟩
  zero_total := by
    change W₂.toEllipticCurveGeom.zero ≫ (toEllipticCurveGeomIso W₂).hom ≫
        eqToHom (congrArg projModel h.symm) ≫ (toEllipticCurveGeomIso W₁).inv =
      𝟙 (Spec (.of R)) ≫ W₁.toEllipticCurveGeom.zero
    rw [zero_toEllipticCurveGeomIso_hom_assoc, Category.id_comp,
      eqToHom_projModel_zero_assoc h.symm, ← zero_toEllipticCurveGeomIso_hom,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[simp]
theorem ellObjOfWeierstrassEq_base {R : Type} [CommRing R] [Algebra ℂ R]
    {W₁ W₂ : WeierstrassCurve R} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) :
    (ellObjOfWeierstrassEq h).base = 𝟙 _ := by rfl

theorem pointsPullback_ellObjOfWeierstrassEq_affineSection {R : Type} [CommRing R] [Algebra ℂ R]
    {W₁ W₂ : WeierstrassCurve R} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂)
    {x₁ y₁ x₂ y₂ : R} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h1 : W₁.toAffine.Equation x₁ y₁) (h2 : W₂.toAffine.Equation x₂ y₂) :
    EllipticCurveGeom.pointsPullback (ellObjOfWeierstrassEq h).isPullback
        (ellObjOfWeierstrassEq h).zero_total (affineSection W₁ h1) =
      affineSection W₂ h2 := by
  subst h; subst hx; subst hy
  symm
  rw [EllipticCurveGeom.eq_pointsPullback_iff]
  simp [ellObjOfWeierstrassEq]

/-- Pullback of a section along `ellObjOfWeierstrassEq hW ≫ ellObjMapOfAlgHom W φ ≫ k` when the
pullback along `k` is an affine section of `W`. -/
theorem pointsPullback_comp_map_eq_affineSection {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (W : WeierstrassCurve R) [W.IsElliptic] (φ : R →ₐ[ℂ] S)
    {W₂ : WeierstrassCurve S} [W₂.IsElliptic] (hW : W.map φ.toRingHom = W₂)
    {Z : EllObj specC} (k : ellObjOfWeierstrass W ⟶ Z)
    (P : 𝟙_ (Over Z.base) ⟶ Over.mk Z.curve.structureMap)
    {x y : R} {x₂ y₂ : S} (hx : φ x = x₂) (hy : φ y = y₂)
    (h1 : W.toAffine.Equation x y) (h2 : W₂.toAffine.Equation x₂ y₂)
    (hk : EllipticCurveGeom.pointsPullback k.isPullback k.zero_total P = affineSection W h1) :
    EllipticCurveGeom.pointsPullback
        (ellObjOfWeierstrassEq hW ≫ ellObjMapOfAlgHom W φ ≫ k).isPullback
        (ellObjOfWeierstrassEq hW ≫ ellObjMapOfAlgHom W φ ≫ k).zero_total P =
      affineSection W₂ h2 := by
  rw [pointsPullback_comp_ellObj (ellObjOfWeierstrassEq hW) (ellObjMapOfAlgHom W φ ≫ k),
    pointsPullback_comp_ellObj (ellObjMapOfAlgHom W φ) k, hk,
    pointsPullback_ellObjMapOfAlgHom_affineSection]
  exact pointsPullback_ellObjOfWeierstrassEq_affineSection hW hx hy _ h2

theorem tateCurveUpper1_isOfNaiveExactOrder_Q {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] :
    let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 hL
    (tateCurveUpper1 L ℓ).toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection (tateCurveUpper1 L ℓ) (nonsingular_xQFunc_yQFunc (L := L) (ℓ := ℓ) hL hℓ).1)
      ℓ := by
  classical
  intro _
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
    ← orderOf_injective (tateCurveUpper1 L ℓ).toEllipticCurveGeomPointsMulEquiv.toMonoidHom
      (tateCurveUpper1 L ℓ).toEllipticCurveGeomPointsMulEquiv.injective]
  have heq := toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection (tateCurveUpper1 L ℓ)
    (nonsingular_xQFunc_yQFunc (L := L) (ℓ := ℓ) hL hℓ)
  rw [show (tateCurveUpper1 L ℓ).toEllipticCurveGeomPointsMulEquiv.toMonoidHom _ =
      .ofAdd (meromorphicPointQ (L := L) (ℓ := ℓ) hL hℓ) from
      Multiplicative.toAdd.injective heq, orderOf_ofAdd_eq_addOrderOf]
  exact addOrderOf_meromorphicPointQ hL hℓ

theorem tateCurveUpper1_isOfNaiveExactOrder_P {L ℓ : ℕ} (hL : 4 ≤ L)
    [NeZero L] [NeZero ℓ] :
    let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 hL
    (tateCurveUpper1 L ℓ).toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection (tateCurveUpper1 L ℓ)
        (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) hL).1)
      L := by
  classical
  intro _
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
    ← orderOf_injective (tateCurveUpper1 L ℓ).toEllipticCurveGeomPointsMulEquiv.toMonoidHom
      (tateCurveUpper1 L ℓ).toEllipticCurveGeomPointsMulEquiv.injective]
  have heq := toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection (tateCurveUpper1 L ℓ)
    (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) hL)
  rw [show (tateCurveUpper1 L ℓ).toEllipticCurveGeomPointsMulEquiv.toMonoidHom _ =
      .ofAdd (meromorphicPointP (L := L) (ℓ := ℓ) hL) from
      Multiplicative.toAdd.injective heq, orderOf_ofAdd_eq_addOrderOf]
  exact addOrderOf_meromorphicPointP hL

/-- The classifying morphism `ellObjOfWeierstrass (tateCurveUpper1 L ℓ) ⟶ yOneSim L ℓ`. -/
noncomputable def tateCurveUpper1ToYOneSim {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] :
    let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
    ellObjOfWeierstrass (tateCurveUpper1 L ℓ) ⟶ yOneSim L ℓ :=
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
  (existsUnique_hom_yOneSim (L := L) (ℓ := ℓ) (X := ellObjOfWeierstrass (tateCurveUpper1 L ℓ))
    (by omega) (tateCurveUpper1_isOfNaiveExactOrder_Q (by omega) hℓ)
    (tateCurveUpper1_isOfNaiveExactOrder_P (by omega))).choose

theorem tateCurveUpper1ToYOneSim_spec {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] :
    let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
    EllipticCurveGeom.pointsPullback (tateCurveUpper1ToYOneSim hL hℓ).isPullback
        (tateCurveUpper1ToYOneSim hL hℓ).zero_total (yOneSimUniversalQ L ℓ) =
      affineSection (tateCurveUpper1 L ℓ) (nonsingular_xQFunc_yQFunc (L := L) (ℓ := ℓ)
        (by omega) hℓ).1 ∧
    EllipticCurveGeom.pointsPullback
        (tateCurveUpper1ToYOneSim hL hℓ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
        (tateCurveUpper1ToYOneSim hL hℓ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
        (EllObj.universalTatePoint specC) =
      affineSection (tateCurveUpper1 L ℓ)
        (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega)).1 := by
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
  exact (existsUnique_hom_yOneSim (L := L) (ℓ := ℓ) (X := ellObjOfWeierstrass (tateCurveUpper1 L ℓ))
    (by omega) (tateCurveUpper1_isOfNaiveExactOrder_Q (by omega) hℓ)
    (tateCurveUpper1_isOfNaiveExactOrder_P (by omega))).choose_spec.1

/-- The canonical $\mathbb{C}$-algebra homomorphism
`Y1SimCoordRing L ℓ →ₐ[ℂ] ℳ(X1Upper1 L ℓ)` classifying `(tateCurveUpper1 L ℓ, Q, P)`. -/
noncomputable def yOneSimCoordToMeromorphicX1Upper1 {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] :
    Y1SimCoordRing L ℓ →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
  algHomOfSpec (y1SimCoordRing_algebraMap_eq L ℓ) (tateCurveUpper1ToYOneSim hL hℓ).base
    (tateCurveUpper1ToYOneSim hL hℓ).base_structureMap

theorem yOneSimCoordToMeromorphicX1Upper1_eq {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] :
    let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
    yOneSimCoordToMeromorphicX1Upper1 hL hℓ =
      algHomOfSpec (y1SimCoordRing_algebraMap_eq L ℓ) (tateCurveUpper1ToYOneSim hL hℓ).base
        (tateCurveUpper1ToYOneSim hL hℓ).base_structureMap := by rfl

private theorem map_tateCurveX1_eq_upper1 {L ℓ : ℕ} [NeZero L] [NeZero ℓ] :
    (tateCurveX1 L).map (comapUpper1ToX1 L ℓ).toRingHom = tateCurveUpper1 L ℓ := by
  rw [tateCurveX1_eq, map_tateNormalForm, tateCurveUpper1_eq]; rfl

private theorem algHomOfSpec_yOneSim_forget_eval_AB {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ]
    {R : Type} [CommRing R] [Algebra ℂ R] (a b : R) {W : WeierstrassCurve R} [W.IsElliptic]
    (hW : W = tateNormalForm a b) (f : ellObjOfWeierstrass W ⟶ yOneSim L ℓ)
    (hfP : EllipticCurveGeom.pointsPullback
        (f ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
        (f ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
        (EllObj.universalTatePoint specC) =
      affineSection W (hW.symm ▸ equation_tateNormalForm_zero a b)) :
    algHomOfSpec (y1SimCoordRing_algebraMap_eq L ℓ) f.base f.base_structureMap
        (yOneSimForgetCoord L ℓ (y1UniversalA L)) = a ∧
    algHomOfSpec (y1SimCoordRing_algebraMap_eq L ℓ) f.base f.base_structureMap
        (yOneSimForgetCoord L ℓ (y1UniversalB L)) = b := by
  let _ : (tateNormalForm a b).IsElliptic := hW ▸ inferInstance
  let k : ellObjOfWeierstrass (tateNormalForm a b) ⟶ EllObj.yOne specC L :=
    ellObjOfWeierstrassEq hW ≫ f ≫ yOneSimForget L ℓ
  have hk_pb : EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι specC L).isPullback
      (k ≫ EllObj.yOneι specC L).zero_total (EllObj.universalTatePoint specC) =
      affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b) := by
    rw [pointsPullback_congr_hom (show k ≫ EllObj.yOneι specC L =
      ellObjOfWeierstrassEq hW ≫ (f ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L) by
      simp [k, Category.assoc]),
      pointsPullback_comp_ellObj (ellObjOfWeierstrassEq hW)
        (f ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L), hfP]
    exact pointsPullback_ellObjOfWeierstrassEq_affineSection hW rfl rfl _ _
  have hord : (tateNormalForm a b).toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b)) L := by
    rw [← hk_pb]
    let R_rep := ModuliProblem.gammaOneNaiveRepresentableBy (B := specC) (N := L) hL
    have heq := congrArg (fun α ↦ (ModuliProblem.naiveLevelEquiv _ α).1 (.ofAdd 1))
      (R_rep.homEquiv_comp k (𝟙 _))
    rw [Category.comp_id, ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv hL,
      ModuliProblem.naiveLevelEquiv_map, MonoidHom.comp_apply,
      ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id hL] at heq
    rw [heq]
    exact EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback k.isPullback k.zero_total
  have hAB := algHomOfSpec_yOne_tate_universalA_B (L := L) hL inferInstance hord k hk_pb
  have hkbase : k.base = f.base ≫ (yOneSimForget L ℓ).base := by simp [k]
  have hcomp_app (u : Y1CoordRing L) :
      algHomOfSpec (y1SimCoordRing_algebraMap_eq L ℓ) f.base f.base_structureMap
          (yOneSimForgetCoord L ℓ u) =
        algHomOfSpec (y1CoordRing_algebraMap_eq L) k.base k.base_structureMap u := by
    rw [algHomOfSpec_apply, algHomOfSpec_apply, hkbase, Scheme.Hom.comp_appTop]; rfl
  exact ⟨(hcomp_app (y1UniversalA L)).trans hAB.1, (hcomp_app (y1UniversalB L)).trans hAB.2⟩

theorem yOneSimCoordToMeromorphicX1Upper1_forgetCoord {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] (x : Y1CoordRing L) :
    yOneSimCoordToMeromorphicX1Upper1 hL hℓ (yOneSimForgetCoord L ℓ x) =
      comapUpper1ToX1 L ℓ (y1CoordRingToMeromorphicX1 hL x) := by
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
  have hAB := algHomOfSpec_yOneSim_forget_eval_AB (L := L) (ℓ := ℓ) (by omega)
    (comapUpper1ToX1 L ℓ (tateA L)) (comapUpper1ToX1 L ℓ (tateB L))
    (rfl : tateCurveUpper1 L ℓ = tateNormalForm _ _)
    (tateCurveUpper1ToYOneSim hL hℓ) (tateCurveUpper1ToYOneSim_spec hL hℓ).2
  have hcomp : (yOneSimCoordToMeromorphicX1Upper1 hL hℓ).comp (yOneSimForgetCoord L ℓ) =
      (comapUpper1ToX1 L ℓ).comp (y1CoordRingToMeromorphicX1 hL) := by
    apply y1CoordRing_algHom_ext
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, y1CoordRingToMeromorphicX1_universalA]
      exact hAB.1
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, y1CoordRingToMeromorphicX1_universalB]
      exact hAB.2
  exact congrArg (fun ρ : Y1CoordRing L →ₐ[ℂ]
    RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) ↦ ρ x) hcomp

private theorem pow_affineSection_eq_one_of_eq' {R : Type} [CommRing R]
    {W₁ W₂ : WeierstrassCurve R} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂)
    {x y : R} (h1 : W₁.toAffine.Equation x y) (h2 : W₂.toAffine.Equation x y) {N : ℕ}
    (hp : affineSection W₂ h2 ^ N = 1) : affineSection W₁ h1 ^ N = 1 := by
  subst h; exact hp

/-- For every `z : ℍ`, `yOneSimCoordToMeromorphicX1Upper1 hL hℓ` factors through
`RegAt (.ofQuotient (Quotient.mk'' z))`, and its evaluation via `evalRegAt` classifies
`(tatePointQ z, (0, 0))` on the specialized complex curve. -/
theorem exists_yOneSimCoord_factor_regAt {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] (z : ℍ) :
    let pt : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
    let Wz : WeierstrassCurve ℂ := tateNormalForm
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2
    ∃ (φr : Y1SimCoordRing L ℓ →ₐ[ℂ] RegAt pt) (hWz : Wz.IsElliptic)
      (kz : ellObjOfWeierstrass Wz ⟶ yOneSim L ℓ),
      (RegAt pt).val.comp φr = yOneSimCoordToMeromorphicX1Upper1 hL hℓ ∧
      (evalRegAt pt).comp φr = algHomOfSpec (y1SimCoordRing_algebraMap_eq L ℓ)
        kz.base kz.base_structureMap ∧
      EllipticCurveGeom.pointsPullback kz.isPullback kz.zero_total (yOneSimUniversalQ L ℓ) =
        Wz.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (tatePointQ (L := L) (ℓ := ℓ)
          (by omega) z)) ∧
      EllipticCurveGeom.pointsPullback (kz ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
        (kz ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
        (EllObj.universalTatePoint specC) =
        affineSection Wz (equation_tateNormalForm_zero _ _) := by
  classical
  intro pt Wz
  let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) (by omega) z
  have hWval : Wreg.map (RegAt pt).val.toRingHom = tateCurveUpper1 L ℓ :=
    map_val_tateCurveUpper1RegAt (by omega) z
  have hWev : Wreg.map (evalRegAt pt).toRingHom = Wz :=
    map_evalRegAt_tateCurveUpper1RegAt (by omega) z
  obtain ⟨hb, hmem⟩ := (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff).mp
    (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder (N := L)
      (by omega) z)
  have hWz_ell : Wz.IsElliptic := by
    simpa [Wz, PointedWeierstrassCurve.tateNormalForm_def] using
      ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).1
  have hWreg_ell : Wreg.IsElliptic := ⟨(isUnit_RegAt_iff pt Wreg.Δ).mpr (by
    change (evalRegAt pt).toRingHom Wreg.Δ ≠ 0; rw [← map_Δ, hWev]; exact hWz_ell.isUnit.ne_zero)⟩
  have hordPz : addOrderOf (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero _ hb) :
      Wz.toAffine.Point) = L :=
    (congrArg (fun X : PointedWeierstrassCurve ℂ ↦ addOrderOf X.point)
      (PointedWeierstrassCurve.tateNormalForm_def _ hb)).symm.trans
        ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).2
  have hxQ_mem : xQFunc (L := L) (ℓ := ℓ) (by omega) hℓ ∈ RegAt pt := by
    rw [mem_RegAt, xQFunc_ofQuotient_mk]; exact OnePoint.coe_ne_infty _
  have hyQ_mem : yQFunc (L := L) (ℓ := ℓ) (by omega) hℓ ∈ RegAt pt := by
    rw [mem_RegAt, yQFunc_ofQuotient_mk]; exact OnePoint.coe_ne_infty _
  let xQr : RegAt pt := ⟨xQFunc (L := L) (ℓ := ℓ) (by omega) hℓ, hxQ_mem⟩
  let yQr : RegAt pt := ⟨yQFunc (L := L) (ℓ := ℓ) (by omega) hℓ, hyQ_mem⟩
  have hevxQ : evalRegAt pt xQr = xQUhp L ℓ (by omega) z :=
    OnePoint.coe_injective (by
      rw [coe_evalRegAt]; exact xQFunc_ofQuotient_mk (L := L) (ℓ := ℓ) (by omega) hℓ z)
  have hevyQ : evalRegAt pt yQr = yQUhp L ℓ (by omega) z :=
    OnePoint.coe_injective (by
      rw [coe_evalRegAt]; exact yQFunc_ofQuotient_mk (L := L) (ℓ := ℓ) (by omega) hℓ z)
  obtain ⟨hnsQ_z, hQz_some⟩ := tatePointQ_eq_some (L := L) (ℓ := ℓ) (by omega) hℓ z
  have hQreg_eq : Wreg.toAffine.Equation xQr yQr := by
    rw [WeierstrassCurve.Affine.equation_iff]
    apply Subtype.ext
    have hval := (nonsingular_xQFunc_yQFunc (L := L) (ℓ := ℓ) (by omega) hℓ).1
    rw [WeierstrassCurve.Affine.equation_iff] at hval
    have h1 : (Wreg.a₁ : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) =
        (tateCurveUpper1 L ℓ).a₁ := by
      have := congrArg WeierstrassCurve.a₁ hWval; rwa [WeierstrassCurve.map_a₁] at this
    have h2 : (Wreg.a₂ : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) =
        (tateCurveUpper1 L ℓ).a₂ := by
      have := congrArg WeierstrassCurve.a₂ hWval; rwa [WeierstrassCurve.map_a₂] at this
    have h3 : (Wreg.a₃ : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) =
        (tateCurveUpper1 L ℓ).a₃ := by
      have := congrArg WeierstrassCurve.a₃ hWval; rwa [WeierstrassCurve.map_a₃] at this
    have h4 : (Wreg.a₄ : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) =
        (tateCurveUpper1 L ℓ).a₄ := by
      have := congrArg WeierstrassCurve.a₄ hWval; rwa [WeierstrassCurve.map_a₄] at this
    have h6 : (Wreg.a₆ : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) =
        (tateCurveUpper1 L ℓ).a₆ := by
      have := congrArg WeierstrassCurve.a₆ hWval; rwa [WeierstrassCurve.map_a₆] at this
    simpa [xQr, yQr, h1, h2, h3, h4, h6] using hval
  have hord_Preg : Wreg.toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection Wreg (equation_tateNormalForm_zero _ _)) L := by
    apply isOfNaiveExactOrder_affineSection_regAt pt Wreg (equation_tateNormalForm_zero _ _) L
    · let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
      exact pow_affineSection_eq_one_of_eq' hWval _ _
        (tateCurveUpper1_isOfNaiveExactOrder_P (L := L) (ℓ := ℓ) (by omega)).pow_eq_one
    · intro k hk hkL hψ
      rw [hWev, map_zero] at hψ
      have hz0 := WeierstrassCurve.zsmul_eq_zero_of_evalEval_ψ_eq_zero Wz
        (nonsingular_tateNormalForm_zero _ hb) (k : ℤ) hψ
      rw [WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul] at hz0
      exact nsmul_ne_zero_of_lt_addOrderOf hk.ne' (by rw [hordPz]; exact hkL) hz0
  have hord_Qreg : Wreg.toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection Wreg hQreg_eq) ℓ := by
    apply isOfNaiveExactOrder_affineSection_regAt pt Wreg hQreg_eq ℓ
    · let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
      exact pow_affineSection_eq_one_of_eq' hWval _ _
        (tateCurveUpper1_isOfNaiveExactOrder_Q (L := L) (ℓ := ℓ) (by omega) hℓ).pow_eq_one
    · intro k hk hkℓ hψ
      rw [hWev, hevxQ, hevyQ] at hψ
      have hz0 := WeierstrassCurve.zsmul_eq_zero_of_evalEval_ψ_eq_zero Wz hnsQ_z (k : ℤ) hψ
      rw [WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul,
        ← hQz_some] at hz0
      exact nsmul_ne_zero_of_lt_addOrderOf hk.ne'
        (by rw [addOrderOf_tatePointQ (L := L) (ℓ := ℓ) (by omega) hℓ z]; exact hkℓ) hz0
  obtain ⟨kreg, ⟨hkQ, hkP⟩, -⟩ := existsUnique_hom_yOneSim (L := L) (ℓ := ℓ)
    (X := ellObjOfWeierstrass Wreg) (by omega) hord_Qreg hord_Preg
  let φr : Y1SimCoordRing L ℓ →ₐ[ℂ] RegAt pt :=
    algHomOfSpec (y1SimCoordRing_algebraMap_eq L ℓ) kreg.base kreg.base_structureMap
  -- Show `(RegAt pt).val.comp φr = yOneSimCoordToMeromorphicX1Upper1 hL hℓ`
  -- via `existsUnique_hom_yOneSim`
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
  have hval_hom : ellObjOfWeierstrassEq hWval ≫ ellObjMapOfAlgHom Wreg (RegAt pt).val ≫ kreg =
      tateCurveUpper1ToYOneSim hL hℓ := by
    refine (existsUnique_hom_yOneSim (L := L) (ℓ := ℓ)
      (X := ellObjOfWeierstrass (tateCurveUpper1 L ℓ)) (by omega)
      (tateCurveUpper1_isOfNaiveExactOrder_Q (by omega) hℓ)
      (tateCurveUpper1_isOfNaiveExactOrder_P (by omega))).unique ?_
      (tateCurveUpper1ToYOneSim_spec hL hℓ)
    refine ⟨?_, ?_⟩
    · exact pointsPullback_comp_map_eq_affineSection Wreg (RegAt pt).val hWval kreg
        (yOneSimUniversalQ L ℓ) rfl rfl hQreg_eq _ hkQ
    · rw [pointsPullback_congr_hom (show (ellObjOfWeierstrassEq hWval ≫
            ellObjMapOfAlgHom Wreg (RegAt pt).val ≫ kreg) ≫
            yOneSimForget L ℓ ≫ EllObj.yOneι specC L =
          ellObjOfWeierstrassEq hWval ≫ ellObjMapOfAlgHom Wreg (RegAt pt).val ≫
            (kreg ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L) by
          rw [Category.assoc, Category.assoc])]
      exact pointsPullback_comp_map_eq_affineSection Wreg (RegAt pt).val hWval
        (kreg ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L) (EllObj.universalTatePoint specC)
        (map_zero _) (map_zero _) (equation_tateNormalForm_zero _ _) _ hkP
  have hval_alg : (RegAt pt).val.comp φr = yOneSimCoordToMeromorphicX1Upper1 hL hℓ := by
    rw [← algHomOfSpec_comp_specMap (y1SimCoordRing_algebraMap_eq L ℓ) kreg.base
      kreg.base_structureMap (RegAt pt).val]
    have hbeq : Spec.map (CommRingCat.ofHom (RegAt pt).val.toRingHom) ≫ kreg.base =
        (tateCurveUpper1ToYOneSim hL hℓ).base := by
      have h := congrArg EllObj.Hom.base hval_hom
      rw [EllObj.comp_base, EllObj.comp_base, ellObjOfWeierstrassEq_base, Category.id_comp,
        ellObjMapOfAlgHom_base] at h
      exact h
    exact algHomOfSpec_congr_base (y1SimCoordRing_algebraMap_eq L ℓ) _ _ hbeq
  -- Similarly specialize along `evalRegAt pt` to obtain `kz : ellObjOfWeierstrass Wz ⟶ yOneSim L ℓ`
  let kz : ellObjOfWeierstrass Wz ⟶ yOneSim L ℓ :=
    ellObjOfWeierstrassEq hWev ≫ ellObjMapOfAlgHom Wreg (evalRegAt pt) ≫ kreg
  refine ⟨φr, hWz_ell, kz, hval_alg, ?_, ?_, ?_⟩
  · rw [← algHomOfSpec_comp_specMap (y1SimCoordRing_algebraMap_eq L ℓ) kreg.base
      kreg.base_structureMap (evalRegAt pt)]
    have hbeq : Spec.map (CommRingCat.ofHom (evalRegAt pt).toRingHom) ≫ kreg.base = kz.base := by
      dsimp only [kz]
      rw [EllObj.comp_base, EllObj.comp_base, ellObjOfWeierstrassEq_base, Category.id_comp,
        ellObjMapOfAlgHom_base]
    exact algHomOfSpec_congr_base (y1SimCoordRing_algebraMap_eq L ℓ) _ _ hbeq
  · rw [pointsPullback_comp_map_eq_affineSection Wreg (evalRegAt pt) hWev kreg
      (yOneSimUniversalQ L ℓ) hevxQ hevyQ hQreg_eq hnsQ_z.1 hkQ]
    refine Wz.toEllipticCurveGeomPointsMulEquiv.injective (Multiplicative.toAdd.injective ?_)
    rw [MulEquiv.apply_symm_apply, toAdd_ofAdd, hQz_some,
      toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection]
  · rw [pointsPullback_congr_hom (show kz ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L =
        ellObjOfWeierstrassEq hWev ≫ ellObjMapOfAlgHom Wreg (evalRegAt pt) ≫
          (kreg ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L) by
        dsimp only [kz]; rw [Category.assoc, Category.assoc])]
    exact pointsPullback_comp_map_eq_affineSection Wreg (evalRegAt pt) hWev
      (kreg ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L) (EllObj.universalTatePoint specC)
      (map_zero _) (map_zero _) (equation_tateNormalForm_zero _ _) _ hkP

/-- **Injectivity on `X1Upper1`**: for $L \ge 5$ and prime $\ell \nmid L$, the classifying map
`Y1SimCoordRing L ℓ →ₐ[ℂ] ℳ(X1Upper1 L ℓ)` is injective. -/
theorem yOneSimCoordToMeromorphicX1Upper1_injective {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) :
    Function.Injective (yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le) := by
  classical
  have _ : IsReduced (Y1SimCoordRing L ℓ) := isReduced_y1SimCoordRing (by omega)
  have _ : Algebra.FiniteType ℂ (Y1SimCoordRing L ℓ) := finiteType_y1SimCoordRing (by omega)
  rw [injective_iff_map_eq_zero]; intro f hf
  apply ModularCurveSpan.nullstellensatz_eq_zero; intro ψ
  let g : specC ⟶ (yOneSim L ℓ).base := specOfAlgHom ψ
  have _hg : g ≫ (yOneSim L ℓ).structureMap = 𝟙 specC := by
    simpa using specOfAlgHom_comp (y1SimCoordRing_algebraMap_eq L ℓ) ψ
  let ψ₁ : Y1CoordRing L →ₐ[ℂ] ℂ := ψ.comp (yOneSimForgetCoord L ℓ)
  let aψ : ℂ := ψ₁ (y1UniversalA L)
  let bψ : ℂ := ψ₁ (y1UniversalB L)
  have hg₁ : g ≫ (yOneSimForget L ℓ).base = specOfAlgHom ψ₁ :=
    specOfAlgHom_comp_yOneSimForget ψ
  let φψ : ULift.{0} UniversalTate.Ring →+* ℂ :=
    ψ₁.toRingHom.comp (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
      ((EllObj.yOneι specC L).base ≫ prod.snd).appTop).hom)
  have hψ_tate : specOfAlgHom ψ₁ ≫ (EllObj.yOneι specC L).base ≫ prod.snd =
      Spec.map (CommRingCat.ofHom φψ) :=
    specOfAlgHom_comp_yOneι_snd ψ₁
  have hWψ_map : UniversalTate.curveULift.{0}.map φψ = tateNormalForm aψ bψ :=
    map_universalTate_curveULift_yOne ψ₁
  have hWψ_ell : (tateNormalForm aψ bψ).IsElliptic := by rw [← hWψ_map]; infer_instance
  have hbψ : bψ ≠ 0 := (isUnit_of_isUnit_tateNormalForm_Δ hWψ_ell.isUnit).ne_zero
  -- Lift `g` to an arrow `kψ : ellObjOfWeierstrass (tateNormalForm aψ bψ) ⟶ yOneSim L ℓ`
  let kψ_yOne : ellObjOfWeierstrass (tateNormalForm aψ bψ) ⟶ EllObj.yOne specC L := by
    have htot : (toUniversalTateOfTate hWψ_ell).base =
        specOfAlgHom ψ₁ ≫ (EllObj.yOneι specC L).base := by
      apply prod.hom_ext
      · rw [Category.assoc, ← EllObj.yOne_structureMap,
          specOfAlgHom_comp (y1CoordRing_algebraMap_eq L) ψ₁]
        exact (toUniversalTateOfTate hWψ_ell).base_structureMap
      · rw [toUniversalTateOfTate_base_snd, Category.assoc, hψ_tate]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x
        have hlift := UniversalTate.eq_lift hWψ_ell.isUnit (f := φψ.comp
          (ULift.ringEquiv.symm : UniversalTate.Ring ≃+* ULift.{0} UniversalTate.Ring).toRingHom)
          (by rw [← map_map, ← UniversalTate.curveULift_eq, hWψ_map])
        exact congrArg (fun ρ : UniversalTate.Ring →+* ℂ ↦ ρ x.down) hlift.symm
    exact EllObj.Hom.lift (EllObj.yOneι specC L) (toUniversalTateOfTate hWψ_ell)
      (specOfAlgHom ψ₁) htot.symm
  let kψ : ellObjOfWeierstrass (tateNormalForm aψ bψ) ⟶ yOneSim L ℓ :=
    EllObj.Hom.lift (yOneSimForget L ℓ) kψ_yOne g (by
      rw [EllObj.Hom.lift_base]; exact hg₁)
  have hkψ_P : EllipticCurveGeom.pointsPullback
        (kψ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
        (kψ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
        (EllObj.universalTatePoint specC) =
      affineSection (tateNormalForm aψ bψ) (equation_tateNormalForm_zero aψ bψ) := by
    have hcomp : kψ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L = toUniversalTateOfTate hWψ_ell := by
      rw [← Category.assoc, EllObj.Hom.lift_comp, EllObj.Hom.lift_comp]
    have hpb : EllipticCurveGeom.pointsPullback
          (kψ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
          (kψ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
          (EllObj.universalTatePoint specC) =
        EllipticCurveGeom.pointsPullback (toUniversalTateOfTate hWψ_ell).isPullback
          (toUniversalTateOfTate hWψ_ell).zero_total (EllObj.universalTatePoint specC) := by
      rw [hcomp]
    rw [hpb, pointsPullback_toUniversalTateOfTate]
  let Pψ : (tateNormalForm aψ bψ).toAffine.Point :=
    .some 0 0 (nonsingular_tateNormalForm_zero aψ hbψ)
  let Qψ : (tateNormalForm aψ bψ).toAffine.Point :=
    ((tateNormalForm aψ bψ).toEllipticCurveGeomPointsMulEquiv
      (EllipticCurveGeom.pointsPullback kψ.isPullback kψ.zero_total
        (yOneSimUniversalQ L ℓ))).toAdd
  have hordPψ : addOrderOf Pψ = L := by
    have hnaive : (tateNormalForm aψ bψ).toEllipticCurveGeom.IsOfNaiveExactOrder
        (affineSection (tateNormalForm aψ bψ) (equation_tateNormalForm_zero aψ bψ)) L := by
      have h1 : EllipticCurveGeom.pointsPullback (kψ ≫ yOneSimForget L ℓ).isPullback
          (kψ ≫ yOneSimForget L ℓ).zero_total EllObj.yOnePoint =
          EllipticCurveGeom.pointsPullback
            (kψ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
            (kψ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
            (EllObj.universalTatePoint specC) := by
        let R := ModuliProblem.gammaOneNaiveRepresentableBy (B := specC) (N := L) (by omega)
        have h := congrArg (fun α ↦ (ModuliProblem.naiveLevelEquiv _ α).1 (.ofAdd 1))
          (R.homEquiv_comp (kψ ≫ yOneSimForget L ℓ) (𝟙 _))
        rw [Category.comp_id, ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv,
          ModuliProblem.naiveLevelEquiv_map, MonoidHom.comp_apply,
          ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id] at h
        simpa [Category.assoc] using h.symm
      rw [← hkψ_P, ← h1]
      exact EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback
        (kψ ≫ yOneSimForget L ℓ).isPullback (kψ ≫ yOneSimForget L ℓ).zero_total
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
      ← orderOf_injective (tateNormalForm aψ bψ).toEllipticCurveGeomPointsMulEquiv.toMonoidHom
        (tateNormalForm aψ bψ).toEllipticCurveGeomPointsMulEquiv.injective] at hnaive
    have he := toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection (tateNormalForm aψ bψ)
      (nonsingular_tateNormalForm_zero aψ hbψ)
    rw [show (tateNormalForm aψ bψ).toEllipticCurveGeomPointsMulEquiv.toMonoidHom _ = .ofAdd Pψ
      from Multiplicative.toAdd.injective he, orderOf_ofAdd_eq_addOrderOf] at hnaive
    exact hnaive
  have hordQψ : addOrderOf Qψ = ℓ := by
    have hnaive := (isOfNaiveExactOrder_yOneSimUniversalQ L ℓ).pointsPullback
      kψ.isPullback kψ.zero_total
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
      ← orderOf_injective (tateNormalForm aψ bψ).toEllipticCurveGeomPointsMulEquiv.toMonoidHom
        (tateNormalForm aψ bψ).toEllipticCurveGeomPointsMulEquiv.injective] at hnaive
    rw [show (tateNormalForm aψ bψ).toEllipticCurveGeomPointsMulEquiv.toMonoidHom _ = .ofAdd Qψ
      from rfl, orderOf_ofAdd_eq_addOrderOf] at hnaive
    exact hnaive
  -- Realize `(tateNormalForm aψ bψ, Pψ, Qψ)` via `exists_smul_triple_eq_uhp`
  obtain ⟨z, V, hV_W, hV_P, hV_Q⟩ := exists_smul_triple_eq_uhp (by omega) hℓ hcop hordPψ hordQψ
  set Cz := tateVarChange (L := L) (by omega) z
  have hCz_W := tateVarChange_smul_curve (L := L) (by omega) z
  obtain ⟨hbz, hCz_pt⟩ := tateVarChange_smul_pointed (L := L) (by omega) z
  let Wz : WeierstrassCurve ℂ := tateNormalForm
    (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
    (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2
  -- Show `V * Cz⁻¹ = 1`, hence `Wz = tateNormalForm aψ bψ` and `tatePointQ z = Qψ`
  let U : VariableChange ℂ := V * Cz⁻¹
  have hU_W : U • Wz = tateNormalForm aψ bψ := by
    dsimp only [Wz]
    rw [← hCz_W, ← mul_smul, show U * Cz = V from inv_mul_cancel_right V Cz, hV_W]
  have hU_eq_one : U = 1 := by
    apply variableChange_eq_one_of_tateNormalForm hbz hbψ U hU_W
    have hCzP : (Affine.Point.equivVariableChange z.periodPair.weierstrassCurve Cz).symm
        (z.periodPair.weierstrassPoint (1 / (L : ℂ))) =
        Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hCz_W.symm)
          (.some 0 0 (nonsingular_tateNormalForm_zero _ hbz)) := by
      conv_lhs at hCz_pt => rw [UpperHalfPlane.pointedWeierstrassCurve_def]
      rw [PointedWeierstrassCurve.tateNormalForm_def] at hCz_pt
      have htr : ∀ {X Y : PointedWeierstrassCurve ℂ} (h : X = Y),
          X.point = Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
            (congrArg PointedWeierstrassCurve.curve h.symm)) Y.point := by rintro X _ rfl; rfl
      exact htr hCz_pt
    have hcast_zero : ∀ {A B : WeierstrassCurve ℂ} (h : A = B),
        Equiv.cast (congrArg (fun K : WeierstrassCurve ℂ ↦ K.toAffine.Point) h)
          (0 : A.toAffine.Point) = 0 := by rintro _ _ rfl; rfl
    have hcast_some : ∀ {A B : WeierstrassCurve ℂ} (h : A = B) {x₀ y₀ : ℂ}
        (h₁ : A.toAffine.Nonsingular x₀ y₀),
        Equiv.cast (congrArg (fun K : WeierstrassCurve ℂ ↦ K.toAffine.Point) h)
          (.some x₀ y₀ h₁) = .some x₀ y₀ (h ▸ h₁) := by rintro _ _ rfl _ _ _; rfl
    have hcomp_vc : ∀ {E W0 : WeierstrassCurve ℂ} (hE : Cz • W0 = E)
        (hV : V • W0 = U • E) (x : W0.toAffine.Point),
        Affine.Point.equivVariableChange E.toAffine U
          (Equiv.cast (congrArg (fun K : WeierstrassCurve ℂ ↦ K.toAffine.Point) hV)
            ((Affine.Point.equivVariableChange W0.toAffine V).symm x)) =
        Equiv.cast (congrArg (fun K : WeierstrassCurve ℂ ↦ K.toAffine.Point) hE)
          ((Affine.Point.equivVariableChange W0.toAffine Cz).symm x) := by
      rintro _ W0 rfl hV x
      apply (Affine.Point.equivVariableChange W0.toAffine Cz).injective
      rw [Equiv.cast_refl, Equiv.refl_apply, Equiv.apply_symm_apply]
      have hU_Cz : V = U * Cz := (inv_mul_cancel_right V Cz).symm
      have hmul : ∀ (y : (U • (Cz • W0)).toAffine.Point),
          Affine.Point.equivVariableChange W0.toAffine Cz
              (Affine.Point.equivVariableChange (Cz • W0).toAffine U y) =
            Affine.Point.equivVariableChange W0.toAffine V
              (Equiv.cast (congrArg (fun K : WeierstrassCurve ℂ ↦ K.toAffine.Point)
                hV.symm) y) := by
        intro y
        cases y with
        | zero =>
          change Affine.Point.equivVariableChange W0.toAffine Cz
              (Affine.Point.equivVariableChange (Cz • W0).toAffine U 0) =
            Affine.Point.equivVariableChange W0.toAffine V
              (Equiv.cast (congrArg (fun K : WeierstrassCurve ℂ ↦ K.toAffine.Point) hV.symm) 0)
          rw [hcast_zero hV.symm, Affine.Point.equivVariableChange_zero,
            Affine.Point.equivVariableChange_zero, Affine.Point.equivVariableChange_zero]
        | some x₀ y₀ h₀ =>
          rw [hcast_some hV.symm]
          simp only [Affine.Point.equivVariableChange_some, Affine.Point.some.injEq,
            hU_Cz, VariableChange.mul_def, Units.val_mul]
          constructor <;> ring
      rw [hmul, Equiv.cast_apply, Equiv.cast_apply, cast_cast, cast_eq,
        Equiv.apply_symm_apply]
    have hV_UE : V • z.periodPair.weierstrassCurve = U • Wz := hV_W.trans hU_W.symm
    have h1 := hcomp_vc hCz_W hV_UE (z.periodPair.weierstrassPoint (1 / (L : ℂ)))
    rw [hCzP] at h1
    have hP_cast : Equiv.cast (congrArg (fun K : WeierstrassCurve ℂ ↦ K.toAffine.Point) hV_UE)
        ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve V).symm
          (z.periodPair.weierstrassPoint (1 / (L : ℂ)))) =
        .some 0 0 (hU_W.symm ▸ nonsingular_tateNormalForm_zero aψ hbψ) := by
      have hcast2 : ∀ {A B C : WeierstrassCurve ℂ} (h1 : A = B) (h2 : B = C)
          (p : A.toAffine.Point) (q : C.toAffine.Point),
          Equiv.cast (congrArg (fun K : WeierstrassCurve ℂ ↦ K.toAffine.Point) (h1.trans h2)) p =
            q →
          Equiv.cast (congrArg (fun K : WeierstrassCurve ℂ ↦ K.toAffine.Point) h1) p =
            Equiv.cast (congrArg (fun K : WeierstrassCurve ℂ ↦ K.toAffine.Point) h2.symm) q := by
        rintro _ _ _ rfl rfl p q h; exact h
      have h2 := hcast2 hV_UE hU_W _ Pψ hV_P
      rw [h2]
      exact hcast_some hU_W.symm (nonsingular_tateNormalForm_zero aψ hbψ)
    rw [hP_cast] at h1
    simpa using h1
  have hWz_eq : Wz = tateNormalForm aψ bψ := by rw [← hU_W, hU_eq_one, one_smul]
  have hV_eq_Cz : V = Cz := by
    calc V = U * Cz := (inv_mul_cancel_right V Cz).symm
      _ = 1 * Cz := by rw [hU_eq_one]
      _ = Cz := one_mul Cz
  have hQz_eq : Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hWz_eq)
      (tatePointQ (L := L) (ℓ := ℓ) (by omega) z) = Qψ := by
    rw [← hV_Q]
    have htr : ∀ (V' : VariableChange ℂ) (_hV' : V' = Cz)
        {E₁ E₂ E₃ : WeierstrassCurve ℂ} (h12 : E₁ = E₂) (h23 : E₂ = E₃) (_h13 : E₁ = E₃)
        (hE1 : Cz • z.periodPair.weierstrassCurve = E₁)
        (hW' : V' • z.periodPair.weierstrassCurve = E₃),
        Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h23)
          (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h12)
            (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hE1)
              ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve Cz).symm
                (z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)))))) =
        Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hW')
          ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve V').symm
            (z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)))) := by
      rintro _ rfl _ _ _ rfl rfl _ rfl _; rfl
    exact htr V hV_eq_Cz rfl hWz_eq hWz_eq hCz_W hV_W
  -- Compare `kz` (from `exists_yOneSimCoord_factor_regAt`) with `kψ` via `existsUnique_hom_yOneSim`
  obtain ⟨φr, hWz_ell, kz, hval, hev, hkzQ, hkzP⟩ :=
    exists_yOneSimCoord_factor_regAt hL hℓ.two_le z
  have hψ_eq : (evalRegAt (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' z) :
      X1Upper1 L ℓ)).comp φr = ψ := by
    rw [hev]
    have hbase_eq : kz.base = kψ.base := by
      have hcmp : ∀ {W₁ W₂ : WeierstrassCurve ℂ} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂)
          (k₁ : ellObjOfWeierstrass W₁ ⟶ yOneSim L ℓ) (k₂ : ellObjOfWeierstrass W₂ ⟶ yOneSim L ℓ)
          (Q₁ : W₁.toAffine.Point) (Q₂ : W₂.toAffine.Point)
          (hEq₁ : W₁.toAffine.Equation 0 0) (hEq₂ : W₂.toAffine.Equation 0 0),
          Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) Q₁ = Q₂ →
          EllipticCurveGeom.pointsPullback k₁.isPullback k₁.zero_total (yOneSimUniversalQ L ℓ) =
            W₁.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd Q₁) →
          EllipticCurveGeom.pointsPullback k₂.isPullback k₂.zero_total (yOneSimUniversalQ L ℓ) =
            W₂.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd Q₂) →
          EllipticCurveGeom.pointsPullback
            (k₁ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
            (k₁ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
            (EllObj.universalTatePoint specC) = affineSection W₁ hEq₁ →
          EllipticCurveGeom.pointsPullback
            (k₂ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
            (k₂ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
            (EllObj.universalTatePoint specC) = affineSection W₂ hEq₂ →
          k₁.base = k₂.base := by
        rintro W₁ _ _ _ rfl k₁ k₂ Q₁ _ hEq₁ hEq₂ rfl hQ₁ hQ₂ hP₁ hP₂
        have hP_ord : W₁.toEllipticCurveGeom.IsOfNaiveExactOrder (affineSection W₁ hEq₁) L := by
          rw [← hP₁]
          have hP1 := (isOfNaiveExactOrder_yOneSimUniversalP L ℓ).pointsPullback
            k₁.isPullback k₁.zero_total
          rw [← pointsPullback_yOneSimForget_yOneι (by omega),
            ← pointsPullback_comp_ellObj k₁ (yOneSimForget L ℓ ≫ EllObj.yOneι specC L)] at hP1
          exact hP1
        have hQ_ord : W₁.toEllipticCurveGeom.IsOfNaiveExactOrder
            (W₁.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd Q₁)) ℓ := by
          rw [← hQ₁]
          exact (isOfNaiveExactOrder_yOneSimUniversalQ L ℓ).pointsPullback
            k₁.isPullback k₁.zero_total
        have hk_eq : k₁ = k₂ := (existsUnique_hom_yOneSim (L := L) (ℓ := ℓ)
          (X := ellObjOfWeierstrass W₁) (by omega) hQ_ord hP_ord).unique
          ⟨hQ₁, hP₁⟩ ⟨hQ₂, hP₂⟩
        exact congrArg EllObj.Hom.base hk_eq
      exact hcmp hWz_eq kz kψ _ Qψ (equation_tateNormalForm_zero _ _)
        (equation_tateNormalForm_zero aψ bψ) hQz_eq hkzQ
        (by dsimp only [Qψ]; rw [ofAdd_toAdd, MulEquiv.symm_apply_apply]) hkzP hkψ_P
    have hψ_base : kψ.base = specOfAlgHom ψ := EllObj.Hom.lift_base _ _ _ _
    rw [← algHomOfSpec_specOfAlgHom (y1SimCoordRing_algebraMap_eq L ℓ) ψ]
    exact algHomOfSpec_congr_base (y1SimCoordRing_algebraMap_eq L ℓ) _ _ (hbase_eq.trans hψ_base)
  have hφrf : φr f = 0 := Subtype.ext (by
    have h := congrArg (fun ρ : Y1SimCoordRing L ℓ →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) ↦ ρ f) hval
    simpa [hf] using h)
  rw [← hψ_eq, AlgHom.comp_apply, hφrf, map_zero]

/-- `Y1SimCoordRing L ℓ` is an integral domain for $L \ge 5$ and prime $\ell \nmid L$. -/
theorem isDomain_y1SimCoordRing {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) : IsDomain (Y1SimCoordRing L ℓ) :=
  (yOneSimCoordToMeromorphicX1Upper1_injective hL hℓ hcop).isDomain

/-- The algebraic deck endomorphism of `yOneSim L ℓ` sending `(E, Q, P) ↦ (E, c • Q, P)` for
`c : (ZMod ℓ)ˣ`. -/
noncomputable def yOneSimDeckEndo {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ] (c : (ZMod ℓ)ˣ) :
    yOneSim L ℓ ⟶ yOneSim L ℓ :=
  (existsUnique_hom_yOneSim (L := L) (ℓ := ℓ) (X := yOneSim L ℓ) (by omega)
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimUniversalQ L ℓ) c)
    (isOfNaiveExactOrder_yOneSimUniversalP L ℓ)).choose

theorem yOneSimDeckEndo_spec {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ] (c : (ZMod ℓ)ˣ) :
    EllipticCurveGeom.pointsPullback (yOneSimDeckEndo hL c).isPullback
        (yOneSimDeckEndo hL c).zero_total (yOneSimUniversalQ L ℓ) =
      yOneSimUniversalQ L ℓ ^ (c : ZMod ℓ).val ∧
    EllipticCurveGeom.pointsPullback
        (yOneSimDeckEndo hL c ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
        (yOneSimDeckEndo hL c ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
        (EllObj.universalTatePoint specC) =
      yOneSimUniversalP L ℓ := by
  exact (existsUnique_hom_yOneSim (L := L) (ℓ := ℓ) (X := yOneSim L ℓ) (by omega)
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimUniversalQ L ℓ) c)
    (isOfNaiveExactOrder_yOneSimUniversalP L ℓ)).choose_spec.1

theorem yOneSimDeckEndo_comp_forget {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ] (c : (ZMod ℓ)ˣ) :
    yOneSimDeckEndo hL c ≫ yOneSimForget L ℓ = yOneSimForget L ℓ := by
  exact (EllObj.existsUnique_hom_yOne (B := specC) (N := L) (X := yOneSim L ℓ) (by omega)
    (isOfNaiveExactOrder_yOneSimUniversalP L ℓ)).unique
    (by simpa [Category.assoc] using (yOneSimDeckEndo_spec hL c).2)
    (pointsPullback_yOneSimForget_yOneι (by omega))

theorem yOneSimDeckEndo_one {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    yOneSimDeckEndo (L := L) (ℓ := ℓ) hL 1 = 𝟙 (yOneSim L ℓ) := by
  refine (existsUnique_hom_yOneSim (L := L) (ℓ := ℓ) (X := yOneSim L ℓ) (by omega)
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimUniversalQ L ℓ) 1)
    (isOfNaiveExactOrder_yOneSimUniversalP L ℓ)).unique (yOneSimDeckEndo_spec hL 1) ⟨?_, ?_⟩
  · have h1 : ((1 : (ZMod ℓ)ˣ) : ZMod ℓ).val = 1 := by
      simpa using ZMod.val_one'' (n := ℓ) (by omega)
    rw [h1, pow_one]; symm; rw [EllipticCurveGeom.eq_pointsPullback_iff]; simp
  · rw [Category.id_comp]; exact pointsPullback_yOneSimForget_yOneι (by omega)

theorem yOneSimDeckEndo_mul {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ] (c₁ c₂ : (ZMod ℓ)ˣ) :
    yOneSimDeckEndo (L := L) (ℓ := ℓ) hL (c₁ * c₂) =
      yOneSimDeckEndo hL c₁ ≫ yOneSimDeckEndo hL c₂ := by
  refine (existsUnique_hom_yOneSim (L := L) (ℓ := ℓ) (X := yOneSim L ℓ) (by omega)
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimUniversalQ L ℓ) (c₁ * c₂))
    (isOfNaiveExactOrder_yOneSimUniversalP L ℓ)).unique
    (yOneSimDeckEndo_spec hL (c₁ * c₂)) ⟨?_, ?_⟩
  · rw [pointsPullback_yOneSim_comp_Q (by omega), (yOneSimDeckEndo_spec hL c₂).1, map_pow,
      (yOneSimDeckEndo_spec hL c₁).1, ← pow_mul, Units.val_mul, ZMod.val_mul]
    have hdiv := (Nat.div_add_mod ((c₁ : ZMod ℓ).val * (c₂ : ZMod ℓ).val) ℓ).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul,
      (isOfNaiveExactOrder_yOneSimUniversalQ L ℓ).pow_eq_one, one_pow, _root_.one_mul]
  · rw [pointsPullback_congr_hom (show (yOneSimDeckEndo hL c₁ ≫ yOneSimDeckEndo hL c₂) ≫
        yOneSimForget L ℓ ≫ EllObj.yOneι specC L =
      yOneSimForget L ℓ ≫ EllObj.yOneι specC L by
      rw [Category.assoc, ← Category.assoc (yOneSimDeckEndo hL c₂),
        yOneSimDeckEndo_comp_forget, ← Category.assoc, yOneSimDeckEndo_comp_forget])]
    exact pointsPullback_yOneSimForget_yOneι (by omega)

/-- The algebraic deck $\mathbb{C}$-algebra automorphism of `Y1SimCoordRing L ℓ` for
`c : (ZMod ℓ)ˣ`. -/
noncomputable def yOneSimDeckAut {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    (c : (ZMod ℓ)ˣ) : Y1SimCoordRing L ℓ ≃ₐ[ℂ] Y1SimCoordRing L ℓ := by
  let mkHom (v : (ZMod ℓ)ˣ) : Y1SimCoordRing L ℓ →ₐ[ℂ] Y1SimCoordRing L ℓ :=
    { toRingHom := (yOneSimDeckEndo hL v).base.appTop.hom
      commutes' a := by
        change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (yOneSim L ℓ).structureMap.appTop ≫
          (yOneSimDeckEndo hL v).base.appTop) a =
          ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (yOneSim L ℓ).structureMap.appTop) a
        rw [← Scheme.Hom.comp_appTop, (yOneSimDeckEndo hL v).base_structureMap] }
  have hcomp (v₁ v₂ : (ZMod ℓ)ˣ) (h : v₁ * v₂ = 1) :
      (mkHom v₁).comp (mkHom v₂) = AlgHom.id ℂ _ := by
    ext x
    change ((yOneSimDeckEndo hL v₂).base.appTop ≫ (yOneSimDeckEndo hL v₁).base.appTop) x = x
    rw [← Scheme.Hom.comp_appTop, ← EllObj.comp_base, ← yOneSimDeckEndo_mul, h,
      yOneSimDeckEndo_one hL hℓ, EllObj.id_base, Scheme.Hom.id_appTop]; rfl
  exact AlgEquiv.ofAlgHom (mkHom c) (mkHom c⁻¹) (hcomp c c⁻¹ (mul_inv_cancel c))
    (hcomp c⁻¹ c (inv_mul_cancel c))

/-- The group action `(ZMod ℓ)ˣ →* (Y1SimCoordRing L ℓ ≃ₐ[ℂ] Y1SimCoordRing L ℓ)`. -/
noncomputable def yOneSimDeckAction {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    (ZMod ℓ)ˣ →* (Y1SimCoordRing L ℓ ≃ₐ[ℂ] Y1SimCoordRing L ℓ) where
  toFun c := yOneSimDeckAut hL hℓ c
  map_one' := by
    ext x
    change (yOneSimDeckEndo hL 1).base.appTop x = x
    rw [yOneSimDeckEndo_one hL hℓ, EllObj.id_base, Scheme.Hom.id_appTop]; rfl
  map_mul' c₁ c₂ := by
    ext x
    change (yOneSimDeckEndo hL (c₁ * c₂)).base.appTop x =
      ((yOneSimDeckEndo hL c₂).base.appTop ≫ (yOneSimDeckEndo hL c₁).base.appTop) x
    rw [← Scheme.Hom.comp_appTop, ← EllObj.comp_base, ← yOneSimDeckEndo_mul]

@[simp]
theorem yOneSimDeckAction_apply {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    (c : (ZMod ℓ)ˣ) : yOneSimDeckAction hL hℓ c = yOneSimDeckAut hL hℓ c := by
  rfl

theorem yOneSimDeckAut_forgetCoord {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    (c : (ZMod ℓ)ˣ) (x : Y1CoordRing L) :
    yOneSimDeckAut hL hℓ c (yOneSimForgetCoord L ℓ x) = yOneSimForgetCoord L ℓ x := by
  change ((yOneSimForget L ℓ).base.appTop ≫ (yOneSimDeckEndo hL c).base.appTop) x =
    (yOneSimForget L ℓ).base.appTop x
  rw [← Scheme.Hom.comp_appTop, ← EllObj.comp_base, yOneSimDeckEndo_comp_forget]

/-- **Deck equivariance on `X1Upper1`**: `yOneSimCoordToMeromorphicX1Upper1` intertwines
`yOneSimDeckAut hL hℓ c` with `ModularCurveSpan.upper1DeckAut hcop c`. -/
theorem yOneSimCoordToMeromorphicX1Upper1_deckAut {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] (hcop : Nat.Coprime ℓ L) (c : (ZMod ℓ)ˣ) (x : Y1SimCoordRing L ℓ) :
    yOneSimCoordToMeromorphicX1Upper1 hL hℓ (yOneSimDeckAut hL hℓ c x) =
      upper1DeckAut hcop c (yOneSimCoordToMeromorphicX1Upper1 hL hℓ x) := by
  classical
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
  have hfix : (tateCurveUpper1 L ℓ).map (upper1DeckAut hcop c).toAlgHom.toRingHom =
      tateCurveUpper1 L ℓ :=
    map_upper1DeckAut_tateCurveUpper1 hcop c
  have hhom_eq : tateCurveUpper1ToYOneSim hL hℓ ≫ yOneSimDeckEndo hL c =
      ellObjOfWeierstrassEq hfix ≫
        ellObjMapOfAlgHom (tateCurveUpper1 L ℓ) (upper1DeckAut hcop c).toAlgHom ≫
        tateCurveUpper1ToYOneSim hL hℓ := by
    have hxy := upper1DeckAut_xQFunc_yQFunc (L := L) (ℓ := ℓ) (by omega) hℓ hcop c
    have hmc_ne : (c : ZMod ℓ).val • meromorphicPointQ (L := L) (ℓ := ℓ) (by omega) hℓ ≠ 0 := by
      have : Fact (1 < ℓ) := ⟨by omega⟩
      exact nsmul_ne_zero_of_lt_addOrderOf
        (fun h0 ↦ c.ne_zero ((ZMod.val_eq_zero _).mp h0))
        (by rw [addOrderOf_meromorphicPointQ]; exact ZMod.val_lt _)
    obtain ⟨xc, yc, hns_c, hmc_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hmc_ne
    rw [hmc_eq, Affine.Point.xCoord_some, Affine.Point.yCoord_some] at hxy
    refine (existsUnique_hom_yOneSim (L := L) (ℓ := ℓ)
      (X := ellObjOfWeierstrass (tateCurveUpper1 L ℓ)) (by omega)
      (isOfNaiveExactOrder_pow_unit (tateCurveUpper1_isOfNaiveExactOrder_Q (by omega) hℓ) c)
      (tateCurveUpper1_isOfNaiveExactOrder_P (by omega))).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [pointsPullback_comp_ellObj (tateCurveUpper1ToYOneSim hL hℓ) (yOneSimDeckEndo hL c),
        (yOneSimDeckEndo_spec hL c).1, map_pow, (tateCurveUpper1ToYOneSim_spec hL hℓ).1]
    · rw [pointsPullback_congr_hom (show (tateCurveUpper1ToYOneSim hL hℓ ≫ yOneSimDeckEndo hL c) ≫
          yOneSimForget L ℓ ≫ EllObj.yOneι specC L =
        tateCurveUpper1ToYOneSim hL hℓ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L by
        rw [Category.assoc, ← Category.assoc (yOneSimDeckEndo hL c),
          yOneSimDeckEndo_comp_forget])]
      exact (tateCurveUpper1ToYOneSim_spec hL hℓ).2
    · rw [pointsPullback_comp_map_eq_affineSection (tateCurveUpper1 L ℓ)
        (upper1DeckAut hcop c).toAlgHom hfix (tateCurveUpper1ToYOneSim hL hℓ)
        (yOneSimUniversalQ L ℓ) hxy.1 hxy.2
        (nonsingular_xQFunc_yQFunc (L := L) (ℓ := ℓ) (by omega) hℓ).1 hns_c.1
        (tateCurveUpper1ToYOneSim_spec hL hℓ).1]
      refine (tateCurveUpper1 L ℓ).toEllipticCurveGeomPointsMulEquiv.injective
        (Multiplicative.toAdd.injective ?_)
      rw [map_pow, toAdd_pow,
        toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection (tateCurveUpper1 L ℓ) hns_c,
        toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection (tateCurveUpper1 L ℓ)
          (nonsingular_xQFunc_yQFunc (L := L) (ℓ := ℓ) (by omega) hℓ),
        ← meromorphicPointQ_eq, ← hmc_eq]
    · rw [pointsPullback_congr_hom (show (ellObjOfWeierstrassEq hfix ≫
            ellObjMapOfAlgHom (tateCurveUpper1 L ℓ) (upper1DeckAut hcop c).toAlgHom ≫
              tateCurveUpper1ToYOneSim hL hℓ) ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L =
          ellObjOfWeierstrassEq hfix ≫
            ellObjMapOfAlgHom (tateCurveUpper1 L ℓ) (upper1DeckAut hcop c).toAlgHom ≫
            (tateCurveUpper1ToYOneSim hL hℓ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L) by
          rw [Category.assoc, Category.assoc])]
      exact pointsPullback_comp_map_eq_affineSection (tateCurveUpper1 L ℓ)
        (upper1DeckAut hcop c).toAlgHom hfix
        (tateCurveUpper1ToYOneSim hL hℓ ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L)
        (EllObj.universalTatePoint specC) (map_zero _) (map_zero _)
        (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega)).1 _
        (tateCurveUpper1ToYOneSim_spec hL hℓ).2
  have hbase_eq : (tateCurveUpper1ToYOneSim hL hℓ).base ≫ (yOneSimDeckEndo hL c).base =
      Spec.map (CommRingCat.ofHom (upper1DeckAut hcop c).toAlgHom.toRingHom) ≫
        (tateCurveUpper1ToYOneSim hL hℓ).base := by
    have h := congrArg EllObj.Hom.base hhom_eq
    rw [EllObj.comp_base, EllObj.comp_base, EllObj.comp_base, ellObjOfWeierstrassEq_base,
      Category.id_comp, ellObjMapOfAlgHom_base] at h
    exact h
  have halg_eq := algHomOfSpec_comp_specMap (y1SimCoordRing_algebraMap_eq L ℓ)
    (tateCurveUpper1ToYOneSim hL hℓ).base (tateCurveUpper1ToYOneSim hL hℓ).base_structureMap
    (upper1DeckAut hcop c).toAlgHom
  have hx := congrArg (fun ρ : Y1SimCoordRing L ℓ →ₐ[ℂ]
    RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) ↦ ρ x) halg_eq
  have happ : (tateCurveUpper1ToYOneSim hL hℓ).base.appTop ((yOneSimDeckEndo hL c).base.appTop x) =
      ((tateCurveUpper1ToYOneSim hL hℓ).base ≫ (yOneSimDeckEndo hL c).base).appTop x := by
    rw [Scheme.Hom.comp_appTop]; rfl
  rw [algHomOfSpec_apply] at hx
  rw [yOneSimCoordToMeromorphicX1Upper1_eq, algHomOfSpec_apply]
  change (Scheme.ΓSpecIso (.of _)).hom
      ((tateCurveUpper1ToYOneSim hL hℓ).base.appTop ((yOneSimDeckEndo hL c).base.appTop x)) = _
  rw [happ, hbase_eq]
  simpa [yOneSimCoordToMeromorphicX1Upper1_eq] using hx

end Upper1Comparison

end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveLevel
